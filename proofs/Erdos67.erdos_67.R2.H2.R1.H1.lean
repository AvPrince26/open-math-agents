import OMAReductions.R_Erdos67_erdos_67_R2_H2_R1

open Filter Finset Topology

namespace OMA

private abbrev SeqR := ℕ → ℝ
private abbrev MeanR := SeqR →ₗ[ℝ] ℝ

private theorem limitMap : ∃ L : MeanR, ∀ (f : SeqR) (a b : ℝ),
    (∀ᶠ n in atTop, f n ∈ Set.Icc a b) → L f ∈ Set.Icc a b := by
  let u := Ultrafilter.of (atTop : Filter ℕ)
  let F : Filter ℕ := u
  haveI : F.NeBot := inferInstanceAs (NeBot (u : Filter ℕ))
  let S : Submodule ℝ SeqR :=
    { carrier := {f | ∃ x, Tendsto f F (𝓝 x)}
      zero_mem' := ⟨0, tendsto_const_nhds⟩
      add_mem' := by
        rintro f g ⟨x,hx⟩ ⟨y,hy⟩
        exact ⟨x+y, hx.add hy⟩
      smul_mem' := by
        rintro c f ⟨x,hx⟩
        exact ⟨c*x, tendsto_const_nhds.mul hx⟩ }
  have ht (f : S) : Tendsto (f : SeqR) F (𝓝 (limUnder F f.val)) :=
    tendsto_nhds_limUnder f.property
  let l : S →ₗ[ℝ] ℝ :=
    { toFun := fun f => limUnder F f.val
      map_add' := fun f g => ((ht f).add (ht g)).limUnder_eq
      map_smul' := fun c f => (tendsto_const_nhds.mul (ht f)).limUnder_eq }
  obtain ⟨L,hL⟩ := l.exists_extend
  refine ⟨L, fun f a b h => ?_⟩
  obtain ⟨x,hx,htx⟩ := isCompact_Icc.ultrafilter_le_nhds' (s := Set.Icc a b)
    (u.map f) (by
      change Set.Icc a b ∈ (u.map f : Filter ℝ)
      rw [Ultrafilter.coe_map]
      exact (h.filter_mono (Ultrafilter.of_le atTop)))
  rw [Ultrafilter.coe_map] at htx
  have t : Tendsto f F (𝓝 x) := htx
  have e : L f = limUnder F f := DFunLike.congr_fun hL (⟨f,x,t⟩ : S)
  rwa [e, t.limUnder_eq]

private def Good (L : MeanR) : Prop :=
  ∀ (f : SeqR) (a b : ℝ), (∀ d : ℕ, 0 < d → a ≤ f d ∧ f d ≤ b) →
    a ≤ L f ∧ L f ≤ b

private def shiftR (r : ℕ) (f : SeqR) : SeqR := fun d => f (r*d)

private theorem avgBounds (n : ℕ) (hn : 0 < n) (f : SeqR) (a b : ℝ)
    (h : ∀ i, a ≤ f i ∧ f i ≤ b) :
    a ≤ (∑ i ∈ range n, f i) / n ∧ (∑ i ∈ range n, f i) / n ≤ b := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hn', div_le_iff₀ hn']
  constructor
  · simpa [mul_comm] using sum_le_sum (s := range n) (fun i _ => (h i).1)
  · simpa [mul_comm] using sum_le_sum (s := range n) (fun i _ => (h i).2)

private theorem approxMean (n : ℕ) (hn : 0 < n) (s : Finset ℕ) :
    ∃ L : MeanR, Good L ∧ ∀ r ∈ s, 0 < r → ∀ f : SeqR, (∀ d, |f d| ≤ 1) →
      L (shiftR r f) - L f ≤ 2 / n := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨LinearMap.proj 1, fun _ _ _ h => h 1 Nat.one_pos, by simp⟩
  | @insert r s _ ih =>
    obtain ⟨L,hL,hi⟩ := ih
    by_cases hr : 0 < r
    · let A (f : SeqR) (i : ℕ) := L (shiftR (r^i) f)
      let M : MeanR :=
        { toFun := fun f => (∑ i ∈ range n, A f i) / n
          map_add' := by
            intro f g
            have e (i : ℕ) : A (f+g) i = A f i + A g i := map_add L _ _
            simp only [e, sum_add_distrib, add_div]
          map_smul' := by
            intro c f
            have e (i : ℕ) : A (c • f) i = c * A f i := L.map_smul c (shiftR (r^i) f)
            simp only [e, ← mul_sum, RingHom.id_apply, smul_eq_mul, mul_div_assoc] }
      have bound (f : SeqR) (a b : ℝ) (h : ∀ d : ℕ, 0 < d → a ≤ f d ∧ f d ≤ b)
          (i : ℕ) : a ≤ A f i ∧ A f i ≤ b :=
        hL _ a b fun d hd => h _ (Nat.mul_pos (pow_pos hr i) hd)
      refine ⟨M, fun f a b h => avgBounds n hn _ a b (bound f a b h), ?_⟩
      intro t ht hpos f hf
      change (∑ i ∈ range n, A (shiftR t f) i) / n - (∑ i ∈ range n, A f i) / n ≤ _
      rw [← sub_div, ← sum_sub_distrib]
      rcases mem_insert.mp ht with rfl | ht
      · have e (i : ℕ) : A (shiftR t f) i = A f (i+1) := by
          unfold A
          apply congrArg L
          funext d
          simp [shiftR, pow_succ', Nat.mul_assoc]
        simp only [e, sum_range_sub]
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hb := bound f (-1) 1 (fun d _ => abs_le.mp (hf d))
        linarith [(hb n).2, (hb 0).1]
      · apply (avgBounds n hn (fun i => A (shiftR t f) i - A f i) (-2) (2/n) ?_).2
        intro i
        constructor
        · have hb := bound f (-1) 1 (fun d _ => abs_le.mp (hf d)) i
          have hc := bound (shiftR t f) (-1) 1 (fun d _ => abs_le.mp (hf (t*d))) i
          linarith
        · have he := hi t ht hpos (shiftR (r^i) f) (fun d => hf _)
          have eq : shiftR t (shiftR (r^i) f) = shiftR (r^i) (shiftR t f) := by
            funext d
            exact congrArg f (Nat.mul_left_comm _ _ _)
          rw [eq] at he
          exact he
    · refine ⟨L,hL,fun t ht hp => ?_⟩
      rcases mem_insert.mp ht with rfl | ht
      · exact (hr hp).elim
      exact hi t ht hp

end OMA

open OMA

theorem OMA.solution : OMA.R_Erdos67_erdos_67_R2_H2_R1.H1 := by
  obtain ⟨U,hU⟩ := limitMap
  choose M hM hi using fun n : ℕ => approxMean (n+1) (Nat.succ_pos n) (range n)
  let L : MeanR :=
    { toFun := fun f => U (fun n => M n f)
      map_add' := by
        intro f g
        simp only [map_add]
        exact U.map_add (fun n => M n f) (fun n => M n g)
      map_smul' := by
        intro c f
        exact (congrArg U (funext fun n => (M n).map_smul c f)).trans
          (U.map_smul c (fun n => M n f)) }
  refine ⟨L, fun f a b h => hU _ a b (Eventually.of_forall fun n => hM n f a b h), ?_⟩
  intro f r hr hf
  have upper (g : SeqR) (hg : ∀ d, |g d| ≤ 1) : L (shiftR r g) - L g ≤ 0 := by
    rw [← map_sub]
    apply le_of_forall_pos_le_add
    intro ε hε
    apply (hU (fun n => M n (shiftR r g - g)) (-2) (0+ε) ?_).2
    have ht := (tendsto_add_atTop_iff_nat 1).2 (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
    filter_upwards [eventually_gt_atTop r, ht.eventually (gt_mem_nhds hε)] with n hn he
    rw [map_sub]
    constructor
    · have a := hM n g (-1) 1 (fun d _ => abs_le.mp (hg d))
      have b := hM n (shiftR r g) (-1) 1 (fun d _ => abs_le.mp (hg (r*d)))
      linarith
    · rw [zero_add]
      exact (hi n r (mem_range.mpr hn) hr g hg).trans (le_of_lt he)
  have h := upper (-f) (by simpa using hf)
  change L (-shiftR r f) - L (-f) ≤ 0 at h
  rw [map_neg, map_neg] at h
  change L (shiftR r f) = L f
  linarith [upper f hf]
