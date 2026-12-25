import Mathlib

/-!
# PPAD-hardness of clearing a financial network with credit default swaps at accuracy 0.27

Source: problem `finance-cds-clearing-hardness-point` of Left to Solve.

A network has banks with external assets, ordinary debts and credit default swaps, every swap
having a writer, a holder and a reference bank, all three distinct, and a positive notional. Given
recovery rates for the banks, the liability of one bank to another is its ordinary debt plus, for
each reference bank, the swap notional scaled by one minus that bank's recovery rate; a bank's
assets are its external assets plus what it recovers from the others; and the clearing map sends
the rates to each bank's assets over its liabilities, capped at one, with the value one when it
owes nothing. The search problem at a given accuracy asks for rational rates in the unit interval
within that accuracy of their image under the clearing map. The entry asks whether the problem at
accuracy twenty-seven hundredths is PPAD-hard, under the standing assumption that PPAD is not
contained in FP - without that assumption the question is empty, since a polynomial-time algorithm
would answer it negatively. Hardness is known below about 0.25299 and the problem is
polynomial-time solvable above about 0.28336; twenty-seven hundredths lies in the open window, and
the known gadget family stops exactly at the lower threshold, so an answer needs a new
construction.

Encoding. PPAD-hardness is written, as everywhere in this area, as a polynomial-time many-one
reduction FROM End-of-Line, which generates the class: a pair of polynomial-time functions, one
turning the code of an End-of-Line instance into the code of a network, the other turning any
approximate clearing vector of that network back into a solution of the original instance. The
successor and predecessor functions are given succinctly by Boolean circuits, as the class
requires, and all data - the external assets, the debts, the notionals and the rates - are
rationals written in binary, as the entry demands, through an explicit prefix-free code for
integers and rationals. The promise is the usual one: the all-zero vertex is a source.

Note on the clearing map. The case distinction on whether a bank owes anything is kept exactly as
the entry states it, since the quotient would otherwise be the junk value of division by zero, and
the liabilities are NOT assumed non-negative: with large notionals they can be whatever the data
make them, and the entry's definition is taken as is.

`main` asserts the reduction exists. Prove or disprove.
-/

namespace OMA.S_finance_cds_clearing_hardness_point

/-- `k` in binary, prefixed by its length in unary; a prefix-free code of length `O(log k)`. -/
def code (k : ℕ) : List Bool := List.replicate (Nat.bits k).length true ++ false :: Nat.bits k

/-- A pairing of two strings, with the first one's length in front. -/
def pair (x w : List Bool) : List Bool := code x.length ++ x ++ w

/-- A gate number `k` of a Boolean circuit. -/
inductive BGate (n k : ℕ) where
  | var : Fin n → BGate n k
  | const : Bool → BGate n k
  | not : Fin k → BGate n k
  | and : Fin k → Fin k → BGate n k
  | or : Fin k → Fin k → BGate n k

/-- A Boolean circuit with `n` inputs and `m + 1` gates. -/
abbrev BCircuit (n m : ℕ) := (i : Fin (m + 1)) → BGate n i.val

/-- The value of gate `i` on the input `x`. -/
def gateVal {n m : ℕ} (C : BCircuit n m) (x : Fin n → Bool) (i : Fin (m + 1)) : Bool :=
  match C i with
  | .var j => x j
  | .const b => b
  | .not a => !gateVal C x ⟨a.val, a.isLt.trans i.isLt⟩
  | .and a b =>
      gateVal C x ⟨a.val, a.isLt.trans i.isLt⟩ && gateVal C x ⟨b.val, b.isLt.trans i.isLt⟩
  | .or a b =>
      gateVal C x ⟨a.val, a.isLt.trans i.isLt⟩ || gateVal C x ⟨b.val, b.isLt.trans i.isLt⟩
termination_by i.val
decreasing_by
  · exact a.isLt
  · exact a.isLt
  · exact b.isLt
  · exact a.isLt
  · exact b.isLt

/-- The output of the circuit on the input `x`. -/
def output {n m : ℕ} (C : BCircuit n m) (x : Fin n → Bool) : Bool := gateVal C x (Fin.last m)

/-- The value of a succinctly given function from `n` bits to `w` bits. -/
def mval {n w m : ℕ} (C : Fin w → BCircuit n m) (x : Fin n → Bool) : Fin w → Bool :=
  fun j => output (C j) x

/-- The number a `w`-bit output stands for, least significant bit first. -/
def natOf {w : ℕ} (y : Fin w → Bool) : ℕ := ∑ j : Fin w, if y j then 2 ^ j.val else 0

/-- The code of one gate. -/
def gateCode {n k : ℕ} : BGate n k → List Bool
  | .var j => false :: false :: code j.val
  | .const b => false :: true :: [b]
  | .not a => true :: false :: code a.val
  | .and a b => true :: true :: false :: (code a.val ++ code b.val)
  | .or a b => true :: true :: true :: (code a.val ++ code b.val)

/-- The code of one circuit: its number of gates, then its gates. -/
def circCode {n m : ℕ} (C : BCircuit n m) : List Bool :=
  code m ++ (List.ofFn fun i => gateCode (C i)).flatten

/-- The code of a succinctly given function from `n` bits to `w` bits. -/
def funCode {n w m : ℕ} (C : Fin w → BCircuit n m) : List Bool :=
  code w ++ (List.ofFn fun j => circCode (C j)).flatten

/-- The all-zero point. -/
def zero (n : ℕ) : Fin n → Bool := fun _ => false

/-- The promise of an End-of-Line instance: the all-zero point is a source. -/
def EolPromise {n m : ℕ} (S P : Fin n → BCircuit n m) : Prop :=
  mval P (mval S (zero n)) = zero n ∧ mval S (zero n) ≠ zero n

/-- `x` solves the End-of-Line instance: another endpoint of the graph. -/
def EolSol {n m : ℕ} (S P : Fin n → BCircuit n m) (x : Fin n → Bool) : Prop :=
  (x ≠ zero n ∧ mval S (mval P x) ≠ x) ∨ mval P (mval S x) ≠ x

/-- The code of an integer: its sign, then its absolute value. -/
def intCode (a : ℤ) : List Bool := (if a < 0 then true else false) :: code a.natAbs

/-- The code of a rational: its numerator, then its denominator. -/
def ratCode (x : ℚ) : List Bool := intCode x.num ++ code x.den

/-- The code of a vector of rationals. -/
def vecCode (n : ℕ) (r : Fin n → ℚ) : List Bool :=
  code n ++ (List.ofFn fun i => ratCode (r i)).flatten

/-- The code of an End-of-Line instance. -/
def eolCode {n m : ℕ} (S P : Fin n → BCircuit n m) : List Bool :=
  code n ++ funCode S ++ funCode P

/-- The code of a financial network: the banks, the external assets, the debts, the notionals. -/
def netCode (n : ℕ) (e : Fin n → ℚ) (c : Fin n → Fin n → ℚ) (s : Fin n → Fin n → Fin n → ℚ) :
    List Bool :=
  code n ++ (List.ofFn fun i => ratCode (e i)).flatten ++
    (List.ofFn fun i => (List.ofFn fun j => ratCode (c i j)).flatten).flatten ++
    (List.ofFn fun i =>
      (List.ofFn fun j => (List.ofFn fun k => ratCode (s i j k)).flatten).flatten).flatten

/-- The data are a financial network: assets, debts and notionals as the entry requires. -/
def IsNet (n : ℕ) (e : Fin n → ℚ) (c : Fin n → Fin n → ℚ) (s : Fin n → Fin n → Fin n → ℚ) :
    Prop :=
  (∀ i, 0 ≤ e i) ∧ (∀ i j, 0 ≤ c i j) ∧ (∀ i, c i i = 0) ∧ (∀ i j k, 0 ≤ s i j k) ∧
    ∀ i j k, (i = j ∨ j = k ∨ i = k) → s i j k = 0

/-- The liability of one bank to another at the given recovery rates. -/
def liab {n : ℕ} (c : Fin n → Fin n → ℚ) (s : Fin n → Fin n → Fin n → ℚ) (r : Fin n → ℚ)
    (i j : Fin n) : ℚ :=
  c i j + ∑ k : Fin n, s i j k * (1 - r k)

/-- The total liability of a bank. -/
def tot {n : ℕ} (c : Fin n → Fin n → ℚ) (s : Fin n → Fin n → Fin n → ℚ) (r : Fin n → ℚ)
    (i : Fin n) : ℚ :=
  ∑ j : Fin n, liab c s r i j

/-- The assets of a bank: its external assets plus what it recovers from the others. -/
def ass {n : ℕ} (e : Fin n → ℚ) (c : Fin n → Fin n → ℚ) (s : Fin n → Fin n → Fin n → ℚ)
    (r : Fin n → ℚ) (i : Fin n) : ℚ :=
  e i + ∑ j : Fin n, r j * liab c s r j i

/-- The clearing map: the capped ratio of assets to liabilities, and one when nothing is owed. -/
def clr {n : ℕ} (e : Fin n → ℚ) (c : Fin n → Fin n → ℚ) (s : Fin n → Fin n → Fin n → ℚ)
    (r : Fin n → ℚ) (i : Fin n) : ℚ :=
  if 0 < tot c s r i then min 1 (ass e c s r i / tot c s r i) else 1

/-- The rates are an approximate clearing vector within the given accuracy. -/
def IsClear {n : ℕ} (E : ℚ) (e : Fin n → ℚ) (c : Fin n → Fin n → ℚ)
    (s : Fin n → Fin n → Fin n → ℚ) (r : Fin n → ℚ) : Prop :=
  (∀ i, 0 ≤ r i ∧ r i ≤ 1) ∧ ∀ i, |r i - clr e c s r i| ≤ E

/-- Clearing with credit default swaps to accuracy twenty-seven hundredths is PPAD-hard. -/
theorem main :
    ∃ f g : List Bool → List Bool,
      Nonempty (Turing.TM2ComputableInPolyTime id id f) ∧
      Nonempty (Turing.TM2ComputableInPolyTime id id g) ∧
      ∀ (n m : ℕ) (S P : Fin n → BCircuit n m), EolPromise S P →
        ∃ (n' : ℕ) (e : Fin n' → ℚ) (c : Fin n' → Fin n' → ℚ) (s : Fin n' → Fin n' → Fin n' → ℚ),
          IsNet n' e c s ∧ f (eolCode S P) = netCode n' e c s ∧
            ∀ r : Fin n' → ℚ, IsClear (27 / 100) e c s r →
              ∃ x : Fin n → Bool, EolSol S P x ∧
                g (pair (eolCode S P) (vecCode n' r)) = List.ofFn x := by
  sorry

end OMA.S_finance_cds_clearing_hardness_point
