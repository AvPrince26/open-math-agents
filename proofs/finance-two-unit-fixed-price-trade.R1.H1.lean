import OMAReductions.R_finance_two_unit_fixed_price_trade_R1

open MeasureTheory Set
open OMA.S_finance_two_unit_fixed_price_trade

private lemma unitGain_meas_fst (z : ℝ) :
    Measurable (fun x : (ℝ × ℝ) × (ℝ × ℝ) => unitGain x.1.1 x.2.1 z) := by
  unfold unitGain
  exact Measurable.ite
    ((measurableSet_le (measurable_fst.comp measurable_snd) measurable_const).inter
      (measurableSet_le measurable_const (measurable_fst.comp measurable_fst)))
    ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd))
    measurable_const

private lemma unitGain_meas_snd (z : ℝ) :
    Measurable (fun x : (ℝ × ℝ) × (ℝ × ℝ) => unitGain x.1.2 x.2.2 z) := by
  unfold unitGain
  exact Measurable.ite
    ((measurableSet_le (measurable_snd.comp measurable_snd) measurable_const).inter
      (measurableSet_le measurable_const (measurable_snd.comp measurable_fst)))
    ((measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd))
    measurable_const

theorem OMA.solution : OMA.R_finance_two_unit_fixed_price_trade_R1.H1 := by
  intro I s hValid hSeller
  rcases hValid with ⟨hBprob, hSprob, hBsupp, hSsupp, hB1int, hB2int, _, _⟩
  haveI : IsProbabilityMeasure I.buyer := hBprob
  haveI : IsProbabilityMeasure I.seller := hSprob
  have hs_meas : MeasurableSet {t : ℝ × ℝ | 0 < t.1 ∧ t.1 ≤ t.2} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_snd)
  have hs : 0 < s.1 ∧ s.1 ≤ s.2 := by
    rw [hSeller] at hSsupp
    exact (ae_dirac_iff hs_meas).mp hSsupp
  have hs1 : 0 < s.1 := hs.1
  have hs12 : s.1 ≤ s.2 := hs.2
  have hs2 : 0 < s.2 := lt_of_lt_of_le hs1 hs12
  have hjoint : I.joint = I.buyer.prod (Measure.dirac s) := by
    simp [Instance.joint, hSeller]
  have hSW : I.sellerWelfare = s.1 + s.2 := by
    simp [Instance.sellerWelfare, hSeller, integral_dirac]
  have h_dirac_prod : ∀ g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ,
      Integrable g I.joint →
      ∫ x, g x ∂I.joint = ∫ b, g (b, s) ∂I.buyer := by
    intro g hg
    rw [hjoint, integral_prod g (hjoint ▸ hg)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
    simp only [integral_dirac]
  have h_int_joint : ∀ g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ,
      Measurable g → Integrable (fun b => g (b, s)) I.buyer →
      Integrable g I.joint := by
    intro g hgm hgi
    rw [hjoint, integrable_prod_iff hgm.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun b => ?_, ?_⟩
    · exact integrable_dirac (by simp)
    · simpa [integral_dirac] using hgi.norm
  -- Decompose buyer surplus above seller costs (s.1, s.2).
  let fL : ℝ × ℝ → ℝ := fun b => if s.1 ≤ b.1 ∧ b.1 < s.2 then b.1 - s.1 else 0
  let fH : ℝ × ℝ → ℝ := fun b => if s.2 ≤ b.1 then b.1 - s.1 else 0
  let fG2 : ℝ × ℝ → ℝ := fun b => if s.2 ≤ b.2 then b.2 - s.2 else 0
  have hmeasL : Measurable fL :=
    Measurable.ite
      ((measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_const))
      (measurable_fst.sub measurable_const) measurable_const
  have hmeasH : Measurable fH :=
    Measurable.ite (measurableSet_le measurable_const measurable_fst)
      (measurable_fst.sub measurable_const) measurable_const
  have hmeasG2 : Measurable fG2 :=
    Measurable.ite (measurableSet_le measurable_const measurable_snd)
      (measurable_snd.sub measurable_const) measurable_const
  have hintL : Integrable fL I.buyer := by
    refine hB1int.mono' hmeasL.aestronglyMeasurable (hBsupp.mono fun b hb => ?_)
    dsimp [fL]
    split_ifs with h
    · rw [Real.norm_of_nonneg (by linarith)]
      linarith
    · simp; linarith
  have hintH : Integrable fH I.buyer := by
    refine hB1int.mono' hmeasH.aestronglyMeasurable (hBsupp.mono fun b hb => ?_)
    dsimp [fH]
    split_ifs with h
    · rw [Real.norm_of_nonneg (by linarith)]
      linarith
    · simp; linarith
  have hintG2 : Integrable fG2 I.buyer := by
    refine hB2int.mono' hmeasG2.aestronglyMeasurable (hBsupp.mono fun b hb => ?_)
    dsimp [fG2]
    split_ifs with h
    · rw [Real.norm_of_nonneg (by linarith)]
      linarith
    · simp; linarith
  have hint_ug_buyer : ∀ z : ℝ,
      Integrable (fun b : ℝ × ℝ => unitGain b.1 s.1 z + unitGain b.2 s.2 z) I.buyer := by
    intro z
    have h1 : Integrable (fun b : ℝ × ℝ => unitGain b.1 s.1 z) I.buyer := by
      refine hB1int.mono' ((unitGain_meas_fst z).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (hBsupp.mono fun b hb => ?_)
      dsimp [unitGain]
      split_ifs with h
      · rw [Real.norm_of_nonneg (by linarith)]; linarith
      · simp; linarith
    have h2 : Integrable (fun b : ℝ × ℝ => unitGain b.2 s.2 z) I.buyer := by
      refine hB2int.mono' ((unitGain_meas_snd z).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (hBsupp.mono fun b hb => ?_)
      dsimp [unitGain]
      split_ifs with h
      · rw [Real.norm_of_nonneg (by linarith)]; linarith
      · simp; linarith
    exact h1.add h2
  have hint_opt_buyer :
      Integrable (fun b : ℝ × ℝ => max b.1 s.1 + max b.2 s.2) I.buyer := by
    have h1 : Integrable (fun b : ℝ × ℝ => max b.1 s.1) I.buyer :=
      hB1int.sup (integrable_const s.1)
    have h2 : Integrable (fun b : ℝ × ℝ => max b.2 s.2) I.buyer :=
      hB2int.sup (integrable_const s.2)
    exact h1.add h2
  have hint_opt_joint :
      Integrable (fun x : (ℝ × ℝ) × (ℝ × ℝ) => max x.1.1 x.2.1 + max x.1.2 x.2.2) I.joint :=
    h_int_joint _
      (((measurable_fst.comp measurable_fst).max (measurable_fst.comp measurable_snd)).add
        ((measurable_snd.comp measurable_fst).max (measurable_snd.comp measurable_snd)))
      hint_opt_buyer
  have hint_ug_joint : ∀ z : ℝ,
      Integrable (fun x : (ℝ × ℝ) × (ℝ × ℝ) =>
        unitGain x.1.1 x.2.1 z + unitGain x.1.2 x.2.2 z) I.joint := fun z =>
    h_int_joint _ ((unitGain_meas_fst z).add (unitGain_meas_snd z)) (hint_ug_buyer z)
  let S : ℝ := s.1 + s.2
  let L : ℝ := ∫ b, fL b ∂I.buyer
  let H : ℝ := ∫ b, fH b ∂I.buyer
  let G2 : ℝ := ∫ b, fG2 b ∂I.buyer
  -- Rewrite optimalWelfare = S + L + H + G2.
  have hOW : I.optimalWelfare = S + L + H + G2 := by
    rw [Instance.optimalWelfare, h_dirac_prod _ hint_opt_joint]
    dsimp only
    have hpt : ∀ b : ℝ × ℝ,
        max b.1 s.1 + max b.2 s.2 = S + fL b + fH b + fG2 b := by
      intro b
      dsimp [S, fL, fH, fG2]
      by_cases h1 : b.1 < s.1
      · have h1a : ¬ (s.1 ≤ b.1 ∧ b.1 < s.2) := by intro h; linarith
        have h1b : ¬ s.2 ≤ b.1 := by linarith
        simp only [h1a, h1b, if_false, max_eq_right h1.le]
        by_cases h2 : s.2 ≤ b.2
        · simp [h2]; ring
        · have h2' : b.2 < s.2 := not_le.mp h2
          simp [h2, max_eq_right h2'.le]
      · have h1' : s.1 ≤ b.1 := not_lt.mp h1
        by_cases h12 : b.1 < s.2
        · simp only [show s.1 ≤ b.1 ∧ b.1 < s.2 from ⟨h1', h12⟩, not_le.mpr h12,
            if_false, max_eq_left h1']
          by_cases h2 : s.2 ≤ b.2
          · simp [h2]; ring
          · have h2' : b.2 < s.2 := not_le.mp h2
            simp [h2, max_eq_right h2'.le]; ring
        · have h12' : s.2 ≤ b.1 := not_lt.mp h12
          simp only [show ¬ (s.1 ≤ b.1 ∧ b.1 < s.2) from fun h => by linarith,
            h12', if_false, if_true, max_eq_left h1']
          by_cases h2 : s.2 ≤ b.2
          · simp [h2]; ring
          · have h2' : b.2 < s.2 := not_le.mp h2
            simp [h2, max_eq_right h2'.le]; ring
    simp_rw [hpt]
    have hintSL : Integrable (fun b : ℝ × ℝ => S + fL b) I.buyer :=
      (integrable_const S).add hintL
    have hintSLH : Integrable (fun b : ℝ × ℝ => S + fL b + fH b) I.buyer :=
      hintSL.add hintH
    calc ∫ b, (S + fL b + fH b + fG2 b) ∂I.buyer
        = ∫ b, (S + fL b + fH b) ∂I.buyer + ∫ b, fG2 b ∂I.buyer :=
          integral_add hintSLH hintG2
      _ = (∫ b, (S + fL b) ∂I.buyer + ∫ b, fH b ∂I.buyer) + G2 := by
          rw [integral_add hintSL hintH]
      _ = ((∫ _b, S ∂I.buyer + ∫ b, fL b ∂I.buyer) + H) + G2 := by
          rw [integral_add (integrable_const S) hintL]
      _ = S + L + H + G2 := by simp [L]
  -- Key structural bounds: L ≤ S and G2 ≤ H.
  have hLS : L ≤ S := by
    calc L = ∫ b, fL b ∂I.buyer := rfl
      _ ≤ ∫ _b, S ∂I.buyer := by
        refine integral_mono hintL (integrable_const S) fun b => ?_
        dsimp [fL, S]
        split_ifs with h <;> linarith
      _ = S := by simp
  have hG2H : G2 ≤ H := by
    refine integral_mono_ae hintG2 hintH (hBsupp.mono fun b hb => ?_)
    dsimp [fG2, fH]
    by_cases h2 : s.2 ≤ b.2
    · have h1 : s.2 ≤ b.1 := le_trans h2 hb.2
      simp only [h2, h1, if_true]
      linarith
    · simp only [h2, if_false]
      split_ifs with h1 <;> linarith
  -- Lower bound priceGain at s.1 and s.2.
  have hpg1 : L + H ≤ I.priceGain s.1 := by
    rw [Instance.priceGain, h_dirac_prod _ (hint_ug_joint s.1)]
    dsimp only
    have hpt : ∀ b : ℝ × ℝ,
        fL b + fH b ≤ unitGain b.1 s.1 s.1 + unitGain b.2 s.2 s.1 := by
      intro b
      have h2_nn : 0 ≤ unitGain b.2 s.2 s.1 := by
        dsimp [unitGain]
        split_ifs with h <;> linarith
      have h1_eq : fL b + fH b = unitGain b.1 s.1 s.1 := by
        dsimp [fL, fH, unitGain]
        by_cases h1 : s.1 ≤ b.1
        · by_cases h12 : b.1 < s.2
          · simp [h1, h12, not_le.mpr h12]
          · have h12' : s.2 ≤ b.1 := not_lt.mp h12
            simp [h1, h12', not_lt.mpr h12']
        · simp [h1, show ¬ s.2 ≤ b.1 from fun h => h1 (le_trans hs12 h)]
      linarith
    calc L + H = ∫ b, (fL b + fH b) ∂I.buyer := (integral_add hintL hintH).symm
      _ ≤ ∫ b, (unitGain b.1 s.1 s.1 + unitGain b.2 s.2 s.1) ∂I.buyer :=
        integral_mono (hintL.add hintH) (hint_ug_buyer s.1) hpt
  have hpg2 : H + G2 ≤ I.priceGain s.2 := by
    rw [Instance.priceGain, h_dirac_prod _ (hint_ug_joint s.2)]
    dsimp only
    have hpt : ∀ b : ℝ × ℝ,
        fH b + fG2 b = unitGain b.1 s.1 s.2 + unitGain b.2 s.2 s.2 := by
      intro b
      dsimp [fH, fG2, unitGain]
      simp [hs12]
    apply le_of_eq
    calc H + G2 = ∫ b, (fH b + fG2 b) ∂I.buyer := (integral_add hintH hintG2).symm
      _ = ∫ b, (unitGain b.1 s.1 s.2 + unitGain b.2 s.2 s.2) ∂I.buyer := by
        simp_rw [hpt]
  -- Show the set of gains is bounded above by optimalWelfare.
  have hBdd : BddAbove (I.priceGain '' Set.Ici 0) := by
    refine ⟨I.optimalWelfare, ?_⟩
    rintro _ ⟨z, _, rfl⟩
    rw [Instance.priceGain, Instance.optimalWelfare,
        h_dirac_prod _ (hint_ug_joint z), h_dirac_prod _ hint_opt_joint]
    dsimp only
    refine integral_mono_ae (hint_ug_buyer z) hint_opt_buyer (hBsupp.mono fun b hb => ?_)
    have h1 : unitGain b.1 s.1 z ≤ max b.1 s.1 := by
      dsimp [unitGain]
      split_ifs with h
      · exact (by linarith : b.1 - s.1 ≤ b.1).trans (le_max_left _ _)
      · exact (by linarith : (0 : ℝ) ≤ s.1).trans (le_max_right _ _)
    have h2 : unitGain b.2 s.2 z ≤ max b.2 s.2 := by
      dsimp [unitGain]
      split_ifs with h
      · exact (by linarith : b.2 - s.2 ≤ b.2).trans (le_max_left _ _)
      · exact (by linarith : (0 : ℝ) ≤ s.2).trans (le_max_right _ _)
    linarith
  have hBG1 : L + H ≤ I.bestGain :=
    hpg1.trans (le_csSup hBdd ⟨s.1, hs1.le, rfl⟩)
  have hBG2 : H + G2 ≤ I.bestGain :=
    hpg2.trans (le_csSup hBdd ⟨s.2, hs2.le, rfl⟩)
  have hL_nn : 0 ≤ L := integral_nonneg fun b => by
    dsimp [fL]; split_ifs with h <;> linarith
  have hG2_nn : 0 ≤ G2 := integral_nonneg fun b => by
    dsimp [fG2]; split_ifs with h <;> linarith
  have hH_nn : 0 ≤ H := integral_nonneg fun b => by
    dsimp [fH]; split_ifs with h <;> linarith
  have hOW_pos : 0 < I.optimalWelfare := by linarith
  rw [Instance.bestRatio, le_div_iff₀ hOW_pos, hSW, hOW]
  by_cases hcmp : L ≤ G2
  · linarith
  · linarith
