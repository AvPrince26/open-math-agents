import OMAReductions.R_Erdos1029_erdos_1029_R2

/-!
# Signed edge labels and random orientations

Give each unordered pair an index and a Boolean sign. Choose one bit per index.
An edge is red when its sign agrees with that bit and blue otherwise. Edges with
the same index and opposite signs necessarily receive different colors.

The construction problem is to cover most k-sets by such conflicts. On each
uncovered set, d distinct indices allow a factor of 2^(d-1) in the budget.
The extension count and the averaging step use only finite cardinalities.
-/

namespace OMA.R_Erdos1029_erdos_1029_R2_H1_R3

open Finset SimpleGraph
open scoped Classical

/-- Find signed edge classes with few conflict-free k-sets. On each of these
sets at least d different classes must occur. The diagonal labels are unused. -/
def H1 : Prop :=
  ∀ a K : ℕ, ∃ k : ℕ, K ≤ k ∧
    let n := ⌊(a : ℝ) * ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2))⌋₊
    ∃ m d : ℕ, k ≤ d ∧ d ≤ m ∧
      ∃ L : Sym2 (Fin (2 * n)) → Fin m × Bool,
        let T := fun S : Finset (Fin (2 * n)) => S.offDiag.image (fun p => L s(p.1, p.2))
        let B := ((univ : Finset (Fin (2 * n))).powersetCard k).filter
          (fun S => Set.InjOn Prod.fst (T S : Set (Fin m × Bool)))
        B.card * 2 ≤ n * 2 ^ d ∧ ∀ S ∈ B, d ≤ ((T S).image Prod.fst).card

/-- A prescribed orientation of a signed family leaves only the unused bits free. -/
def H2 : Prop :=
  ∀ (m : ℕ) (T : Finset (Fin m × Bool)) (g : Bool → Bool),
    (univ.filter (fun f : Fin m → Bool => ∀ p ∈ T, f p.1 = g p.2)).card ≤
      2 ^ (m - (T.image Prod.fst).card)

lemma count_extensions : H2 := by
  intro m T g
  let U := T.image Prod.fst
  let F := univ.filter (fun f : Fin m → Bool => ∀ p ∈ T, f p.1 = g p.2)
  have bound : F.card ≤ Fintype.card (↥(Uᶜ) → Bool) := by
    rw [← card_univ]
    apply card_le_card_of_injOn (fun f (i : ↥(Uᶜ)) => f i.val)
    · intro f _
      exact mem_univ _
    · intro f hf h hh he
      funext i
      by_cases hi : i ∈ U
      · obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
        exact ((mem_filter.mp hf).2 p hp).trans ((mem_filter.mp hh).2 p hp).symm
      · exact congrFun he ⟨i, mem_compl.mpr hi⟩
  simp [Fintype.card_fun, Finset.card_compl] at bound
  exact bound

/-- For a single set the two possible colors contribute at most two families
of assignments. -/
lemma count_constant (h : H2) {m d : ℕ} (T : Finset (Fin m × Bool))
    (hd : d ≤ (T.image Prod.fst).card) :
    (univ.filter (fun f : Fin m → Bool =>
      (∀ p ∈ T, f p.1 = p.2) ∨ (∀ p ∈ T, f p.1 = !p.2))).card ≤ 2 * 2 ^ (m - d) := by
  rw [filter_or, two_mul]
  have hp : 2 ^ (m - (T.image Prod.fst).card) ≤ (2 : ℕ) ^ (m - d) :=
    Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hd m)
  exact (card_union_le _ _).trans
    (Nat.add_le_add ((h m T id).trans hp) ((h m T Bool.not).trans hp))

/-- A constant color rules out opposite signs on a common index. -/
lemma no_conflict {m : ℕ} {T : Finset (Fin m × Bool)} {f : Fin m → Bool}
    (hc : (∀ p ∈ T, f p.1 = p.2) ∨ (∀ p ∈ T, f p.1 = !p.2)) :
    Set.InjOn Prod.fst (T : Set (Fin m × Bool)) := by
  intro p hp q hq he
  refine Prod.ext he ?_
  rcases hc with h | h
  · exact (h p hp).symm.trans ((congrArg f he).trans (h q hq))
  · exact Bool.not_inj ((h p hp).symm.trans ((congrArg f he).trans (h q hq)))

/-- Double count incidences between bit assignments and uncovered sets.
This works for any finite family, independently of the graph interpretation. -/
lemma choose_bits (h : H2) {α : Type*} {m d n : ℕ} (hd : d ≤ m)
    (B : Finset α) (T : α → Finset (Fin m × Bool))
    (hB : B.card * 2 ≤ n * 2 ^ d) (hT : ∀ S ∈ B, d ≤ ((T S).image Prod.fst).card) :
    ∃ f : Fin m → Bool, (B.filter (fun S =>
      (∀ p ∈ T S, f p.1 = p.2) ∨ (∀ p ∈ T S, f p.1 = !p.2))).card ≤ n := by
  let r := fun (f : Fin m → Bool) (S : α) =>
    (∀ p ∈ T S, f p.1 = p.2) ∨ (∀ p ∈ T S, f p.1 = !p.2)
  by_contra! hall
  have hcount : (univ : Finset (Fin m → Bool)).card * (n + 1) ≤
      B.card * (2 * 2 ^ (m - d)) :=
    card_mul_le_card_mul r (fun f _ => hall f)
      (fun S hS => count_constant h (T S) (hT S hS))
  simp only [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcount
  apply Nat.not_succ_le_self n
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (2 : ℕ) ^ m by positivity)
  calc
    _ ≤ B.card * (2 * 2 ^ (m - d)) := hcount
    _ = B.card * 2 * 2 ^ (m - d) := (Nat.mul_assoc _ _ _).symm
    _ ≤ n * 2 ^ d * 2 ^ (m - d) := Nat.mul_le_mul_right _ hB
    _ = 2 ^ m * n := by rw [Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le hd, Nat.mul_comm]

theorem main : H1 → H2 → OMA.R_Erdos1029_erdos_1029_R2.H1 := by
  intro h1 h2 a K
  obtain ⟨k, hk, m, d, _, hd, L, hB, hT⟩ := h1 a K
  refine ⟨k, hk, ?_⟩
  let n := ⌊(a : ℝ) * ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2))⌋₊
  let T := fun S : Finset (Fin (2 * n)) => S.offDiag.image (fun p => L s(p.1, p.2))
  let B := ((univ : Finset (Fin (2 * n))).powersetCard k).filter
    (fun S => Set.InjOn Prod.fst (T S : Set (Fin m × Bool)))
  obtain ⟨f, hf⟩ := choose_bits (n := n) h2 hd B T hB hT
  let G : SimpleGraph (Fin (2 * n)) :=
    { Adj := fun x y => x ≠ y ∧ f (L s(x, y)).1 = (L s(x, y)).2
      symm := ⟨by
        intro x y h
        exact ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  refine ⟨G, le_trans (card_le_card ?_) hf⟩
  intro S hS
  simp only [mem_filter] at hS
  obtain ⟨hs, hc⟩ := hS
  have mono : (∀ p ∈ T S, f p.1 = p.2) ∨ (∀ p ∈ T S, f p.1 = !p.2) := by
    rcases hc with hc | hc
    · left
      intro p hp
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
      obtain ⟨hx, hy, hxy⟩ := mem_offDiag.mp hq
      exact (hc hx hy hxy).2
    · right
      intro p hp
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
      obtain ⟨hx, hy, hxy⟩ := mem_offDiag.mp hq
      exact Bool.eq_not_of_ne (fun he =>
        ((G.compl_adj _ _).mp (hc hx hy hxy)).2 ⟨hxy, he⟩)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs, no_conflict mono⟩, mono⟩

end OMA.R_Erdos1029_erdos_1029_R2_H1_R3
