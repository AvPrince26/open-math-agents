import OMAReductions.R_Erdos490_erdos_490_variants_limit_R1

open Filter Finset

namespace OMA.R_Erdos490_erdos_490_variants_limit_R1_H1_R1

/-- Uniform tail estimate for the smaller of the two marginal masses at each prime. -/
def H1 : Prop :=
  let admissible := fun (n : ℕ) (A B : Finset ℕ) =>
    A ⊆ Icc 1 n ∧ B ⊆ Icc 1 n ∧
      ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ A, ∀ d ∈ B, a*b = c*d → a = c ∧ b = d
  let mass := fun (n : ℕ) (A B : Finset ℕ) =>
    (A.card * B.card : ℝ) * Real.log n / (n : ℝ)^2
  let multiples := fun (A : Finset ℕ) (d : ℕ) => A.filter (d ∣ ·)
  let primes := fun (Y n : ℕ) => (Icc Y n).filter Nat.Prime
  ∀ δ : ℝ, 0 < δ → ∀ᶠ Y : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    ∀ A B : Finset ℕ, admissible n A B →
      (∑ p ∈ primes Y n, min (mass n (multiples A p) B)
        (mass n A (multiples B p))) ≤ δ

/-- Tightness of the valuation at a single fixed prime. -/
def H2 : Prop :=
  let admissible := fun (n : ℕ) (A B : Finset ℕ) =>
    A ⊆ Icc 1 n ∧ B ⊆ Icc 1 n ∧
      ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ A, ∀ d ∈ B, a*b = c*d → a = c ∧ b = d
  let mass := fun (n : ℕ) (A B : Finset ℕ) =>
    (A.card * B.card : ℝ) * Real.log n / (n : ℝ)^2
  let multiples := fun (A : Finset ℕ) (d : ℕ) => A.filter (d ∣ ·)
  let primes := fun (Y n : ℕ) => (Icc Y n).filter Nat.Prime
  ∀ p : ℕ, p.Prime → ∀ δ : ℝ, 0 < δ → ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    ∀ A B : Finset ℕ, admissible n A B →
      mass n (multiples A (p^k)) B + mass n A (multiples B (p^k)) ≤ δ

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos490_erdos_490_variants_limit_R1.H1 := by
  let admissible := fun (n : ℕ) (A B : Finset ℕ) =>
    A ⊆ Icc 1 n ∧ B ⊆ Icc 1 n ∧
      ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ A, ∀ d ∈ B, a*b = c*d → a = c ∧ b = d
  let mass := fun (n : ℕ) (A B : Finset ℕ) =>
    (A.card * B.card : ℝ) * Real.log n / (n : ℝ)^2
  let multiples := fun (A : Finset ℕ) (d : ℕ) => A.filter (d ∣ ·)
  let primes := fun (Y n : ℕ) => (Icc Y n).filter Nat.Prime
  have mono_mass (n : ℕ) {a b A B : Finset ℕ} (ha : a ⊆ A) (hb : b ⊆ B) :
      mass n a b ≤ mass n A B := by
    simp only [mass]
    have h := Real.log_natCast_nonneg n
    have h₁ := card_le_card ha
    have h₂ := card_le_card hb
    gcongr

  have trim (n : ℕ) (A B S : Finset ℕ) (L R : ℕ → Finset ℕ) :
      ∃ a b : Finset ℕ, a ⊆ A ∧ b ⊆ B ∧
        (∀ p ∈ S, (∀ x ∈ a, x ∉ L p) ∧ (∀ y ∈ b, y ∉ R p)) ∧
        mass n A B ≤ mass n a b + ∑ p ∈ S, (mass n (L p) B + mass n A (R p)) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨A,B,Subset.rfl,Subset.rfl,by simp,by simp⟩
    | @insert p S hp ih =>
      obtain ⟨a,b,ha,hb,hd,he⟩ := ih
      refine ⟨a \ L p,b \ R p,sdiff_subset.trans ha,sdiff_subset.trans hb,?_,?_⟩
      · intro q hq
        rcases mem_insert.mp hq with rfl | hq
        · exact ⟨fun _ h => (mem_sdiff.mp h).2,fun _ h => (mem_sdiff.mp h).2⟩
        exact ⟨fun x h => (hd q hq).1 x (mem_sdiff.mp h).1,
          fun y h => (hd q hq).2 y (mem_sdiff.mp h).1⟩
      rw [sum_insert hp]
      have hl := mono_mass n (inter_subset_right (s₁ := a) (s₂ := L p)) hb
      have hr := mono_mass n (sdiff_subset.trans ha : a \ L p ⊆ A)
        (inter_subset_right (s₁ := b) (s₂ := R p))
      have eq : mass n a b = mass n (a \ L p) (b \ R p) +
          mass n (a ∩ L p) b + mass n (a \ L p) (b ∩ R p) := by
        have ea : (a.card : ℝ) = (a \ L p).card + ((a ∩ L p).card : ℝ) := by
          exact_mod_cast (card_sdiff_add_card_inter a (L p)).symm
        have eb : (b.card : ℝ) = (b \ R p).card + ((b ∩ R p).card : ℝ) := by
          exact_mod_cast (card_sdiff_add_card_inter b (R p)).symm
        simp only [mass]
        rw [ea,eb]
        ring
      linarith only [he,hl,hr,eq]

  have smooth (Y k z : ℕ) (hz : 0 < z) (h : ∀ p ∈ primes 0 Y, ¬ p^k ∣ z) :
      ∃ u : ℕ, u ≤ Y.factorial^k ∧ u ∣ z ∧
        ∀ p : ℕ, p.Prime → p ∣ z / u → Y ≤ p := by
    let K := Y.factorial^k
    let g := Nat.gcd z K
    have hg : g ∣ K := Nat.gcd_dvd_right _ _
    have hgz : g ∣ z := Nat.gcd_dvd_left _ _
    refine ⟨g,Nat.le_of_dvd (pow_pos (Nat.factorial_pos _) _) hg,hgz,?_⟩
    intro p hp hd
    by_contra! hlt
    have co : Nat.Coprime (z/g) (K/g) :=
      Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left K hz)
    have cp : Nat.Coprime p (K/g) := co.of_dvd_left hd
    apply h p (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,hlt.le⟩,hp⟩)
    apply dvd_trans _ hgz
    apply (cp.pow_left k).dvd_of_dvd_mul_left
    rw [Nat.div_mul_cancel hg]
    exact pow_dvd_pow_of_dvd (hp.dvd_factorial.mpr hlt.le) k
  intro tail power
  simp only [H1] at tail
  simp only [H2] at power
  intro ε hε
  have he := half_pos hε
  filter_upwards [tail _ he] with Y hy
  let S := primes 0 Y
  let δ := ε / 2 / ((S.card : ℝ) + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have hh := (Filter.eventually_all_finset S).mpr
    (fun p hp => power p (mem_filter.mp hp).2 δ hd)
  obtain ⟨k,hk⟩ := hh.exists
  refine ⟨Y.factorial ^ k, ?_⟩
  filter_upwards [hy,(Filter.eventually_all_finset S).mpr hk] with n hn hn'
  intro A B hab
  change admissible n A B at hab
  let P := fun p => mass n (multiples A p) B ≤ mass n A (multiples B p)
  let L := fun p => if P p then multiples A p else ∅
  let R := fun p => if P p then ∅ else multiples B p
  obtain ⟨a,b,ha,hb,hs,hm⟩ := trim n A B (primes Y n) L R
  have cost : (∑ p ∈ primes Y n, (mass n (L p) B + mass n A (R p))) ≤ ε/2 := by
    apply le_trans _ (hn A B hab)
    apply sum_le_sum
    intro p _
    by_cases h : P p
    · rw [min_eq_left h]
      simp [L,R,h,mass]
    · rw [min_eq_right (le_of_not_ge h)]
      simp [L,R,h,mass]
  have small : admissible n a b :=
    ⟨ha.trans hab.1,hb.trans hab.2.1,fun x hx y hy' z hz w hw =>
      hab.2.2 x (ha hx) y (hb hy') z (ha hz) w (hb hw)⟩
  obtain ⟨c,d,hc,hd',ht,hv⟩ := trim n a b S (fun p => multiples a (p^k))
    (fun p => multiples b (p^k))
  refine ⟨c,d,hc.trans ha,hd'.trans hb,⟨?_,?_⟩,?_⟩
  · intro x hx y hy' p hp hY hpx hpy
    have hx' := mem_Icc.mp (small.1 (hc hx))
    have hps : p ∈ primes Y n :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hY,(Nat.le_of_dvd hx'.1 hpx).trans hx'.2⟩,hp⟩
    by_cases h : P p
    · apply (hs p hps).1 x (hc hx)
      simpa only [L,if_pos h] using (show x ∈ multiples A p from mem_filter.mpr ⟨ha (hc hx),hpx⟩)
    · apply (hs p hps).2 y (hd' hy')
      simpa only [R,if_neg h] using (show y ∈ multiples B p from mem_filter.mpr ⟨hb (hd' hy'),hpy⟩)
  · intro z hz
    rcases mem_union.mp hz with hz | hz
    · exact smooth Y k z (mem_Icc.mp (small.1 (hc hz))).1 fun p hp h =>
        (ht p hp).1 z hz (mem_filter.mpr ⟨hc hz,h⟩)
    · exact smooth Y k z (mem_Icc.mp (small.2.1 (hd' hz))).1 fun p hp h =>
        (ht p hp).2 z hz (mem_filter.mpr ⟨hd' hz,h⟩)
  · have bound := sum_le_sum (s := S) (fun p hp => hn' p hp a b small)
    rw [sum_const,nsmul_eq_mul] at bound
    have eq : ((S.card : ℝ) + 1) * δ = ε/2 := by
      unfold δ
      exact mul_div_cancel₀ _ (by positivity)
    change mass n A B ≤ mass n c d + ε
    linarith only [hm,cost,hv,bound,eq,hd]

end OMA.R_Erdos490_erdos_490_variants_limit_R1_H1_R1
