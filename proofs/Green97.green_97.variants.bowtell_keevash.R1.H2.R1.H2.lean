import OMAReductions.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1

/-!
# Counting ordered partial placements near toroidal solutions

Credit: @ihor-sokoliuk

Encode a history by a nearby solution, an ordered list of distinct rows,
and a list of at most r exceptional squares. Pad unused positions with
a square of the solution itself, which the decoder ignores.
-/

open Green97

namespace HistoryCounting

lemma encode {n t r : ℕ} (hn : 0 < n) (ρ : Fin t ↪ Fin n) (c : Fin t → Fin n)
    (σ : Equiv.Perm (Fin n))
    (hr : (Finset.univ.filter fun i => c i ≠ σ (ρ i)).card ≤ r) :
    ∃ f : Fin r → Fin n × Fin n, ∀ i x, x ≠ σ (ρ i) →
      ((ρ i, x) ∈ Set.range f ↔ x = c i) := by
  let E := Finset.univ.filter fun i => c i ≠ σ (ρ i)
  have hc : Fintype.card E ≤ Fintype.card (Fin r) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    exact hr
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le hc
  let g (a : E) := (ρ a, c a)
  let z : Fin n := ⟨0, hn⟩
  let pad (_ : Fin r) := (z, σ z)
  refine ⟨Function.extend u g pad, ?_⟩
  intro i x hx
  constructor
  · rintro ⟨j, hj⟩
    by_cases h : ∃ a, u a = j
    · obtain ⟨a, rfl⟩ := h
      rw [u.injective.extend_apply] at hj
      have he : (a : Fin t) = i := ρ.injective (congrArg Prod.fst hj)
      have hv : c a = x := congrArg Prod.snd hj
      rwa [← he, eq_comm]
    rw [Function.extend_apply' g pad j h] at hj
    have hz : z = ρ i := congrArg Prod.fst hj
    have hv : σ z = x := congrArg Prod.snd hj
    exact (hx (by rw [← hv, hz])).elim
  rintro rfl
  let a : E := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  exact ⟨u a, u.injective.extend_apply g pad a⟩

end HistoryCounting

theorem OMA.solution : OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1.H2 := by
  classical
  intro n t r hn H near
  let S := Finset.univ.filter fun σ : Equiv.Perm (Fin n) => IsToroidalQueens σ
  have code (h : H) : ∃ σ : S, ∃ f : Fin r → Fin n × Fin n,
      ∀ i x, x ≠ σ.val (h.val.1 i) →
        ((h.val.1 i, x) ∈ Set.range f ↔ x = h.val.2 i) := by
    obtain ⟨σ, good, hr⟩ := near _ h.property
    exact ⟨⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, good⟩⟩,
      HistoryCounting.encode hn _ _ σ hr⟩
  choose σ f spec using code
  let pack (h : H) := (σ h, h.val.1, f h)
  have inj : Function.Injective pack := by
    intro a b hab
    have hs : σ a = σ b := congrArg Prod.fst hab
    have hr : a.val.1 = b.val.1 := congrArg (fun z => z.2.1) hab
    have hf : f a = f b := congrArg (fun z => z.2.2) hab
    have ha := spec a
    rw [hs, hr, hf] at ha
    apply Subtype.ext
    refine Prod.ext hr (funext fun i => ?_)
    by_cases h : a.val.2 i = (σ b).val (b.val.1 i)
    · by_cases h' : b.val.2 i = (σ b).val (b.val.1 i)
      · exact h.trans h'.symm
      exact ((ha i _ h').mp ((spec b i _ h').mpr rfl)).symm
    exact (spec b i _ h).mp ((ha i _ h).mpr rfl)
  have bound := Fintype.card_le_of_injective pack inj
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_embedding_eq,
    Fintype.card_fin] at bound
  rw [mul_assoc, pow_mul, sq]
  exact bound

