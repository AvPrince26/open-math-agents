import Mathlib

/-!
# The algorithmic threshold of the symmetric binary perceptron

Source: problem `g-symmetric-binary-perceptron-algorithmic-threshold` of Left to Solve.

For the Gaussian symmetric binary perceptron with margin `kap`, is the density up to which a
polynomial-time algorithm can find a solution of the order of `kap` squared, up to polylogarithmic
factors in one over `kap`, as the margin tends to zero? Algorithms are known that reach a density
of that scale, and there is overlap-gap evidence against going further for restricted families.

Encoding of the problem. The disorder is a matrix of independent standard Gaussians, one row per
constraint, so the law of an instance is a product of copies of `gaussianReal 0 1`. A candidate is
an assignment of signs to the coordinates, given as Booleans read as plus or minus one, and it is
a SOLUTION when every row has absolute inner product with it at most the margin times the square
root of the dimension, which is the symmetric perceptron condition. The density is the ratio of
constraints to coordinates, so the number of constraints is the ceiling of the density times the
dimension.

Encoding of the algorithmic threshold. Rather than defining a supremum, which would need an
artificial cap to exist, the threshold is pinned between two densities by `Alg`: the property that
SOME polynomial-time algorithm solves a random instance at that density, for every large
dimension, with probability at least two thirds. The algorithm is a real random-access machine,
since the disorder is real: a configuration is a line number, a word memory of naturals and a real
memory; the instructions set constants, do word and real arithmetic, load and store at computed
addresses, take square roots, compare two reals into a word cell, jump and halt, each at unit
cost. The disorder sits in the real cells, row after row, the dimension and the number of
constraints in word cells, and the answer is read off the word cells, a cell being non-zero
exactly when that coordinate is plus one.

`main` asserts both halves at once, with one pair of constants: below `kap` squared divided by a
polylogarithmic factor every density is solvable, and above `kap` squared times a polylogarithmic
factor none is. That is what it means for the threshold to be `kap` squared up to polylogarithmic
factors, and a proof of its negation says that the threshold is of a different order.
-/

namespace OMA.S_g_symmetric_binary_perceptron_algorithmic_threshold

/-- An instruction of a real random-access machine. -/
inductive Instr where
  | nset : ℕ → ℕ → Instr
  | nadd : ℕ → ℕ → ℕ → Instr
  | nsub : ℕ → ℕ → ℕ → Instr
  | nmul : ℕ → ℕ → ℕ → Instr
  | ndiv : ℕ → ℕ → ℕ → Instr
  | nload : ℕ → ℕ → Instr
  | nstore : ℕ → ℕ → Instr
  | rload : ℕ → ℕ → Instr
  | rstore : ℕ → ℕ → Instr
  | rset : ℕ → ℝ → Instr
  | radd : ℕ → ℕ → ℕ → Instr
  | rsub : ℕ → ℕ → ℕ → Instr
  | rmul : ℕ → ℕ → ℕ → Instr
  | rdiv : ℕ → ℕ → ℕ → Instr
  | rsqrt : ℕ → ℕ → Instr
  | rcmp : ℕ → ℕ → Instr
  | jnz : ℕ → ℕ → Instr
  | jmp : ℕ → Instr
  | halt : Instr

/-- A configuration: the line number, the word memory and the real memory. -/
structure Conf where
  pc : ℕ
  nm : ℕ → ℕ
  rm : ℕ → ℝ

/-- One step of the machine. -/
noncomputable def stepC (P : List Instr) (c : Conf) : Conf :=
  match P[c.pc]? with
  | none => c
  | some (.nset a v) => { c with pc := c.pc + 1, nm := Function.update c.nm a v }
  | some (.nadd a b d) => { c with pc := c.pc + 1, nm := Function.update c.nm a (c.nm b + c.nm d) }
  | some (.nsub a b d) => { c with pc := c.pc + 1, nm := Function.update c.nm a (c.nm b - c.nm d) }
  | some (.nmul a b d) => { c with pc := c.pc + 1, nm := Function.update c.nm a (c.nm b * c.nm d) }
  | some (.ndiv a b d) => { c with pc := c.pc + 1, nm := Function.update c.nm a (c.nm b / c.nm d) }
  | some (.nload a b) => { c with pc := c.pc + 1, nm := Function.update c.nm a (c.nm (c.nm b)) }
  | some (.nstore a b) => { c with pc := c.pc + 1, nm := Function.update c.nm (c.nm a) (c.nm b) }
  | some (.rload a b) => { c with pc := c.pc + 1, rm := Function.update c.rm a (c.rm (c.nm b)) }
  | some (.rstore a b) => { c with pc := c.pc + 1, rm := Function.update c.rm (c.nm a) (c.rm b) }
  | some (.rset a v) => { c with pc := c.pc + 1, rm := Function.update c.rm a v }
  | some (.radd a b d) => { c with pc := c.pc + 1, rm := Function.update c.rm a (c.rm b + c.rm d) }
  | some (.rsub a b d) => { c with pc := c.pc + 1, rm := Function.update c.rm a (c.rm b - c.rm d) }
  | some (.rmul a b d) => { c with pc := c.pc + 1, rm := Function.update c.rm a (c.rm b * c.rm d) }
  | some (.rdiv a b d) => { c with pc := c.pc + 1, rm := Function.update c.rm a (c.rm b / c.rm d) }
  | some (.rsqrt a b) =>
      { c with pc := c.pc + 1, rm := Function.update c.rm a (Real.sqrt (c.rm b)) }
  | some (.rcmp a b) =>
      { c with pc := c.pc + 1, nm := Function.update c.nm a (if 0 ≤ c.rm b then 1 else 0) }
  | some (.jnz a t) => if c.nm a ≠ 0 then { c with pc := t } else { c with pc := c.pc + 1 }
  | some (.jmp t) => { c with pc := t }
  | some .halt => c

/-- The configuration after `t` steps. -/
noncomputable def runC (P : List Instr) : ℕ → Conf → Conf
  | 0, c => c
  | t + 1, c => runC P t (stepC P c)

/-- The machine has halted. -/
def Halted (P : List Instr) (c : Conf) : Prop := P[c.pc]? = some Instr.halt

/-- The law of the disorder: independent standard Gaussians. -/
noncomputable def gmeas (m n : ℕ) : MeasureTheory.Measure (Fin m × Fin n → ℝ) :=
  MeasureTheory.Measure.pi fun _ : Fin m × Fin n => ProbabilityTheory.gaussianReal 0 1

/-- The assignment satisfies every constraint with margin `kap`. -/
def IsSol {m n : ℕ} (kap : ℝ) (g : Fin m × Fin n → ℝ) (x : Fin n → Bool) : Prop :=
  ∀ a : Fin m, |∑ i : Fin n, g (a, i) * (if x i then 1 else -1)| ≤ kap * Real.sqrt n

/-- The input configuration: the sizes in word cells and the disorder in the real cells. -/
noncomputable def inputConf (m n : ℕ) (g : Fin m × Fin n → ℝ) : Conf :=
  { pc := 0,
    nm := fun a => if a = 0 then n else if a = 1 then m else 0,
    rm := fun a =>
      if h : a < n * m ∧ 0 < n then
        g (⟨a / n, Nat.div_lt_of_lt_mul (by omega)⟩, ⟨a % n, Nat.mod_lt _ h.2⟩)
      else 0 }

/-- Some polynomial-time algorithm solves a random instance of density `al` and margin `kap`, in
every large dimension, with probability at least two thirds. -/
noncomputable def Alg (kap al : ℝ) : Prop :=
  ∃ (P : List Instr) (C c n0 : ℕ), 1 ≤ C ∧ ∀ n : ℕ, n0 ≤ n →
    (2 : ℝ) / 3 ≤ ((gmeas ⌈al * n⌉₊ n)
      {g : Fin ⌈al * n⌉₊ × Fin n → ℝ |
        Halted P (runC P (C * (n + 2) ^ c) (inputConf ⌈al * n⌉₊ n g)) ∧
          IsSol kap g fun i : Fin n =>
            (runC P (C * (n + 2) ^ c) (inputConf ⌈al * n⌉₊ n g)).nm i.val ≠ 0}).toReal

/-- The algorithmic threshold of the symmetric binary perceptron is the square of the margin, up to
polylogarithmic factors. -/
theorem main :
    ∃ (C b : ℕ), 1 ≤ C ∧ ∃ k0 : ℝ, 0 < k0 ∧
      ∀ kap : ℝ, 0 < kap → kap < k0 →
        (∀ al : ℝ, 0 < al → al ≤ kap ^ 2 / ((C : ℝ) * (Real.log (1 / kap) + 2) ^ b) → Alg kap al) ∧
          ∀ al : ℝ, al ≤ 1 →
            (C : ℝ) * kap ^ 2 * (Real.log (1 / kap) + 2) ^ b ≤ al → ¬ Alg kap al := by
  sorry

end OMA.S_g_symmetric_binary_perceptron_algorithmic_threshold
