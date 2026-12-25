import Mathlib

/-!
# Recognizing Boolean attribute models, in the number of voters

Source: problem `boolean-attribute-model-voter-fpt` of Left to Solve.

Each voter ranks some of the alternatives, and a Boolean attribute model explains those rankings
by giving every alternative a set of attributes out of `k` and every voter a set of attributes it
CARES about, so that each voter prefers the alternative sharing more attributes with its own set.
Deciding whether a profile admits such a model with `k` attributes is the question; it is solvable
in linear time for at most two attributes and complete for nondeterministic polynomial time for
every fixed number of attributes from three on, and it is fixed-parameter tractable in the number
of ALTERNATIVES. The entry asks for the remaining parameter, the number of VOTERS: is there an
algorithm whose running time is a computable function of the number of voters times a fixed power
of the input size?

Encoding of the profile. A profile is a list of voters, each a list of DISTINCT alternatives from
best to worst, so that the alternatives a voter leaves out are exactly those not on its list;
voters are indexed by position, not by their list, because two voters with the same ranking may
care about different attributes. The size is the entry's: the number of alternatives plus the
number of voters plus the total length of the rankings.

Encoding of the model. The two maps send alternatives and voters to subsets of the first `k`
numbers, and the condition is that along each voter's list - EARLIER meaning preferred - the
number of shared attributes strictly decreases. Quantifying over positions `i` before `j` in the
list is the same as quantifying over ranked pairs, since the list is strictly ordered.

Encoding of tractability. The algorithm is a Turing machine with a read-only input tape and a work
tape, one step being one bit operation, which must halt within a computable function of the number
of voters times a fixed power of the size and the number of attributes, and answer whether a model
exists. The function of the number of voters is required to be COMPUTABLE, as the entry demands,
which is what keeps the statement from being trivially true by hard-wiring the answers.

`main` asserts fixed-parameter tractability in the number of voters; a proof of its negation rules
it out, which is the other horn of the entry's question.
-/

namespace OMA.S_boolean_attribute_model_voter_fpt

/-- `j` in binary, prefixed by its length in unary; a prefix-free code of length `O(log j)`. -/
def code (j : ℕ) : List Bool := List.replicate (Nat.bits j).length true ++ false :: Nat.bits j

/-- A move of a head. -/
inductive Mv where
  | lft : Mv
  | rgt : Mv
  | stay : Mv

/-- The action of a transition: the next state, the bit written and a move for each head. -/
structure Act (Q : ℕ) where
  st : Fin Q
  wr : Bool
  mi : Mv
  mw : Mv

/-- A configuration: the state, the two head positions and the work tape. -/
structure SConf (Q : ℕ) where
  st : Fin Q
  ip : ℕ
  wp : ℕ
  wt : ℕ → Bool

/-- The new position of a head. -/
def mvp : Mv → ℕ → ℕ
  | .lft, p => p - 1
  | .rgt, p => p + 1
  | .stay, p => p

/-- One step of the machine. -/
def sstep {Q : ℕ} (tr : Fin Q → Bool → Bool → Act Q) (x : List Bool) (c : SConf Q) : SConf Q :=
  let v := tr c.st (x.getD c.ip false) (c.wt c.wp)
  { st := v.st,
    ip := mvp v.mi c.ip,
    wp := mvp v.mw c.wp,
    wt := Function.update c.wt c.wp v.wr }

/-- The configuration after `t` steps. -/
def srun {Q : ℕ} (tr : Fin Q → Bool → Bool → Act Q) (x : List Bool) : ℕ → SConf Q → SConf Q
  | 0, c => c
  | t + 1, c => srun tr x t (sstep tr x c)

/-- The initial configuration. -/
def sinit (Q : ℕ) (h : 0 < Q) : SConf Q :=
  { st := ⟨0, h⟩, ip := 0, wp := 0, wt := fun _ => false }

/-- A profile is well formed: the rankings name distinct alternatives below the bound. -/
def WF (m : ℕ) (P : List (List ℕ)) : Prop :=
  ∀ l ∈ P, l.Nodup ∧ ∀ a ∈ l, a < m

/-- The size of a profile, as in the entry. -/
def psize (m : ℕ) (P : List (List ℕ)) : ℕ := m + P.length + (P.map List.length).sum

/-- The profile admits a Boolean attribute model with `k` attributes. -/
def HasBAM (P : List (List ℕ)) (k : ℕ) : Prop :=
  ∃ hs cs : ℕ → Finset ℕ, (∀ c : ℕ, hs c ⊆ Finset.range k) ∧ (∀ v : ℕ, cs v ⊆ Finset.range k) ∧
    ∀ (v : Fin P.length) (i j : ℕ), i < j → j < (P.get v).length →
      ((hs ((P.get v).getD j 0) ∩ cs v.val).card <
        (hs ((P.get v).getD i 0) ∩ cs v.val).card)

/-- The code of a profile: the number of alternatives, the number of attributes and the rankings. -/
def pcode (m : ℕ) (P : List (List ℕ)) (k : ℕ) : List Bool :=
  code m ++ code k ++ code P.length ++
    (P.map fun l => code l.length ++ (l.map code).flatten).flatten

/-- Deciding whether a profile admits a Boolean attribute model is fixed-parameter tractable in the
number of voters. -/
theorem main :
    ∃ (Q : ℕ) (hQ : 0 < Q) (tr : Fin Q → Bool → Bool → Act Q) (ans hl : Fin Q → Bool)
      (f : ℕ → ℕ) (c : ℕ), Computable f ∧ 1 ≤ c ∧
      ∀ (m k : ℕ) (P : List (List ℕ)), 1 ≤ m → 1 ≤ P.length → WF m P → k ≤ m * (m - 1) →
        ∃ t : ℕ, t ≤ f P.length * (psize m P + k + 2) ^ c ∧
          hl (srun tr (pcode m P k) t (sinit Q hQ)).st = true ∧
          (ans (srun tr (pcode m P k) t (sinit Q hQ)).st = true ↔ HasBAM P k) := by
  sorry

end OMA.S_boolean_attribute_model_voter_fpt
