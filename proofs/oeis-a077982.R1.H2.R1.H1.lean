import OMAReductions.R_oeis_a077982_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a077982_R1_H2_R1.H1 := by
  intro u v hu hv
  have hsub : (u * v).divisors ⊆
      (u.divisors ×ˢ v.divisors).image (fun p => p.1 * p.2) := by
    intro d hd
    have hdvd : d ∣ u * v := Nat.dvd_of_mem_divisors hd
    obtain ⟨a, b, hau, hbv, rfl⟩ := Nat.dvd_mul.mp hdvd
    exact Finset.mem_image.mpr ⟨(a, b),
      Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hau, by omega⟩,
        Nat.mem_divisors.mpr ⟨hbv, by omega⟩⟩, rfl⟩
  calc (u * v).divisors.card
      ≤ ((u.divisors ×ˢ v.divisors).image (fun p => p.1 * p.2)).card :=
        Finset.card_le_card hsub
    _ ≤ (u.divisors ×ˢ v.divisors).card := Finset.card_image_le
    _ = u.divisors.card * v.divisors.card := Finset.card_product _ _
