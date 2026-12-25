import Mathlib

/-!
# Depth-first search in deterministic NC

Source: problem `e-dfs-nc` of Left to Solve.

Is there a logspace-uniform family of polynomial-size, polylogarithmic-depth deterministic
circuits that outputs a depth-first search forest of every undirected graph, the roots and the
order of the neighbours being free? A randomized construction is known through matching, and
uniform circuits are known for restricted classes.

Encoding of the circuits. A gate is an input bit, a constant, or a negation, conjunction or
disjunction of earlier gates; `gateVal` is its value and `gateDepth` its depth. The input bits are
indexed by pairs of vertices, so the input is the adjacency matrix, and the outputs are selected
gates, `L` bits for each vertex, read as the parent of that vertex: zero for a root and the vertex
plus one otherwise, `L` being large enough for a vertex index.

Encoding of logspace uniformity. The family is written by a machine with CONSTANTLY MANY
REGISTERS, each holding a number bounded by a polynomial in the number of vertices, that is `O(log
n)` bits each, and with read-only access to its input, which is the standard characterization of
logarithmic space. Its instructions set a constant, add, subtract, multiply or divide two
registers, read a bit of the input at the index held in a register, append a bit to the output,
jump on a non-zero register, jump or halt. The input is the number of vertices in unary, so the
machine learns it by scanning, and the space bound is the condition that every register stays
within the polynomial bound AT EVERY STEP of the run.

Encoding of the problem. `IsDFS` is the classical characterization of the depth-first search
forests of an undirected graph: the parent links are edges of the graph, a depth function
witnesses that they have no cycles, and EVERY edge joins an ancestor to a descendant, the ancestor
relation being the reflexive transitive closure of the parent relation. The last condition is what
distinguishes a depth-first forest from an arbitrary spanning forest, and it also forces each tree
to span a connected component.

`main` asserts that such a family exists; a proof of its negation says that no logspace-uniform
family of polynomial-size polylogarithmic-depth circuits computes a depth-first search forest.
-/

namespace OMA.S_e_dfs_nc

/-- `j` in binary, prefixed by its length in unary; a prefix-free code of length `O(log j)`. -/
def code (j : ℕ) : List Bool := List.replicate (Nat.bits j).length true ++ false :: Nat.bits j

/-- A gate: an input bit, a constant, or a negation, conjunction or disjunction of earlier gates. -/
inductive BGate (I : Type) (k : ℕ) where
  | var : I → BGate I k
  | const : Bool → BGate I k
  | neg : Fin k → BGate I k
  | conj : Fin k → Fin k → BGate I k
  | disj : Fin k → Fin k → BGate I k

/-- A Boolean circuit with `m + 1` gates over the input bits `I`. -/
abbrev BCircuit (I : Type) (m : ℕ) := (i : Fin (m + 1)) → BGate I i.val

/-- The value of gate `i` on the input `x`. -/
def gateVal {I : Type} {m : ℕ} (C : BCircuit I m) (x : I → Bool) (i : Fin (m + 1)) : Bool :=
  match C i with
  | .var a => x a
  | .const b => b
  | .neg a => !gateVal C x ⟨a.val, a.isLt.trans i.isLt⟩
  | .conj a b =>
      gateVal C x ⟨a.val, a.isLt.trans i.isLt⟩ && gateVal C x ⟨b.val, b.isLt.trans i.isLt⟩
  | .disj a b =>
      gateVal C x ⟨a.val, a.isLt.trans i.isLt⟩ || gateVal C x ⟨b.val, b.isLt.trans i.isLt⟩
termination_by i.val
decreasing_by
  · exact a.isLt
  · exact a.isLt
  · exact b.isLt
  · exact a.isLt
  · exact b.isLt

/-- The depth of gate `i`. -/
def gateDepth {I : Type} {m : ℕ} (C : BCircuit I m) (i : Fin (m + 1)) : ℕ :=
  match C i with
  | .var _ => 0
  | .const _ => 0
  | .neg a => gateDepth C ⟨a.val, a.isLt.trans i.isLt⟩ + 1
  | .conj a b =>
      max (gateDepth C ⟨a.val, a.isLt.trans i.isLt⟩) (gateDepth C ⟨b.val, b.isLt.trans i.isLt⟩) + 1
  | .disj a b =>
      max (gateDepth C ⟨a.val, a.isLt.trans i.isLt⟩) (gateDepth C ⟨b.val, b.isLt.trans i.isLt⟩) + 1
termination_by i.val
decreasing_by
  · exact a.isLt
  · exact a.isLt
  · exact b.isLt
  · exact a.isLt
  · exact b.isLt

/-- The code of a gate. -/
def gCode {n k : ℕ} : BGate (Fin n × Fin n) k → List Bool
  | .var a => false :: false :: (code a.1.val ++ code a.2.val)
  | .const b => false :: true :: [b]
  | .neg a => true :: false :: false :: code a.val
  | .conj a b => true :: false :: true :: (code a.val ++ code b.val)
  | .disj a b => true :: true :: (code a.val ++ code b.val)

/-- The code of a circuit with its output gates. -/
def circCode {n L sz : ℕ} (D : BCircuit (Fin n × Fin n) sz)
    (outs : Fin n × Fin L → Fin (sz + 1)) : List Bool :=
  code sz ++ (List.ofFn fun i : Fin (sz + 1) => gCode (D i)).flatten ++
    (List.ofFn fun v : Fin n =>
      (List.ofFn fun j : Fin L => code (outs (v, j)).val).flatten).flatten

/-- An instruction of a machine with constantly many registers and a read-only input. -/
inductive LInstr (K : ℕ) where
  | set : Fin K → ℕ → LInstr K
  | add : Fin K → Fin K → Fin K → LInstr K
  | sub : Fin K → Fin K → Fin K → LInstr K
  | mul : Fin K → Fin K → Fin K → LInstr K
  | div : Fin K → Fin K → Fin K → LInstr K
  | rd : Fin K → Fin K → LInstr K
  | out : Fin K → LInstr K
  | jnz : Fin K → ℕ → LInstr K
  | jmp : ℕ → LInstr K
  | halt : LInstr K

/-- A configuration: the line number, the registers and the output written so far. -/
structure LConf (K : ℕ) where
  pc : ℕ
  rg : Fin K → ℕ
  ou : List Bool

/-- One step of the machine. -/
def lstep {K : ℕ} (x : List Bool) (P : List (LInstr K)) (c : LConf K) : LConf K :=
  match P[c.pc]? with
  | none => c
  | some (.set a v) => { c with pc := c.pc + 1, rg := Function.update c.rg a v }
  | some (.add a b d) => { c with pc := c.pc + 1, rg := Function.update c.rg a (c.rg b + c.rg d) }
  | some (.sub a b d) => { c with pc := c.pc + 1, rg := Function.update c.rg a (c.rg b - c.rg d) }
  | some (.mul a b d) => { c with pc := c.pc + 1, rg := Function.update c.rg a (c.rg b * c.rg d) }
  | some (.div a b d) => { c with pc := c.pc + 1, rg := Function.update c.rg a (c.rg b / c.rg d) }
  | some (.rd a b) =>
      { c with
        pc := c.pc + 1,
        rg := Function.update c.rg a (if x.getD (c.rg b) false then 1 else 0) }
  | some (.out a) => { c with pc := c.pc + 1, ou := c.ou ++ [decide (c.rg a ≠ 0)] }
  | some (.jnz a t) => if c.rg a ≠ 0 then { c with pc := t } else { c with pc := c.pc + 1 }
  | some (.jmp t) => { c with pc := t }
  | some .halt => c

/-- The configuration after `t` steps. -/
def lrun {K : ℕ} (x : List Bool) (P : List (LInstr K)) : ℕ → LConf K → LConf K
  | 0, c => c
  | t + 1, c => lrun x P t (lstep x P c)

/-- The machine has halted. -/
def LHalted {K : ℕ} (P : List (LInstr K)) (c : LConf K) : Prop := P[c.pc]? = some LInstr.halt

/-- The initial configuration: all registers zero and no output. -/
def linit (K : ℕ) : LConf K := { pc := 0, rg := fun _ => 0, ou := [] }

/-- The parent of `v` read off the output gates. -/
def parOf {n L sz : ℕ} (adj : Fin n → Fin n → Bool) (D : BCircuit (Fin n × Fin n) sz)
    (outs : Fin n × Fin L → Fin (sz + 1)) (v : Fin n) : ℕ :=
  ∑ j : Fin L,
    if gateVal D (fun q : Fin n × Fin n => adj q.1 q.2) (outs (v, j)) then 2 ^ j.val else 0

/-- The parent array is a depth-first search forest: parent links are edges, a depth function
witnesses that they have no cycles, and every edge joins an ancestor to a descendant. -/
def IsDFS {n : ℕ} (adj : Fin n → Fin n → Bool) (par : Fin n → ℕ) : Prop :=
  ∃ dep : Fin n → ℕ,
    (∀ v : Fin n, par v ≠ 0 → ∃ u : Fin n, par v = u.val + 1 ∧ adj v u = true ∧ dep u < dep v) ∧
      ∀ u v : Fin n, adj u v = true →
        Relation.ReflTransGen (fun a b : Fin n => par a = b.val + 1) u v ∨
          Relation.ReflTransGen (fun a b : Fin n => par a = b.val + 1) v u

/-- A logspace-uniform family of polynomial-size polylogarithmic-depth circuits computes a
depth-first search forest. -/
theorem main :
    ∃ (K : ℕ) (Q : List (LInstr K)) (C c : ℕ), 1 ≤ C ∧ 1 ≤ c ∧
      ∀ n : ℕ, 1 ≤ n →
        ∃ (t sz : ℕ) (D : BCircuit (Fin n × Fin n) sz)
          (outs : Fin n × Fin (Nat.log 2 (n + 2) + 2) → Fin (sz + 1)),
          LHalted Q (lrun (List.replicate n true) Q t (linit K)) ∧
          (lrun (List.replicate n true) Q t (linit K)).ou = circCode D outs ∧
          (∀ (s : ℕ) (i : Fin K),
            (lrun (List.replicate n true) Q s (linit K)).rg i ≤ C * (n + 2) ^ c) ∧
          sz + 1 ≤ C * (n + 2) ^ c ∧
          (∀ i : Fin (sz + 1), gateDepth D i ≤ C * (Nat.log 2 (n + 2) + 2) ^ c) ∧
          ∀ adj : Fin n → Fin n → Bool, (∀ a b : Fin n, adj a b = adj b a) →
            (∀ a : Fin n, adj a a = false) → IsDFS adj (parOf adj D outs) := by
  sorry

end OMA.S_e_dfs_nc
