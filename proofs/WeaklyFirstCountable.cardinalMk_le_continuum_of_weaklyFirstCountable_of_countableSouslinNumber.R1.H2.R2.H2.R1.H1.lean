import OMAReductions.R_WeaklyFirstCountable_cardinalMk_le_continuum_of_weaklyFirstCountable_of_countableSouslinNumber_R1_H2_R2_H2_R1

/-!
# Proof of WeaklyFirstCountable.cardinalMk_le_continuum_of_weaklyFirstCountable_of_countableSouslinNumber.R1.H2.R2.H2.R1.H1

We prove the Hajnal-Juhasz theorem (1967): every first-countable Hausdorff space
with countable Souslin number has cardinality at most `𝔠`.

Assuming `𝔠 < #X`, we extract a countable open neighborhood basis `U x : ℕ → Set X`
at each point, choose a `T2` separation coloring `color : X → X → ℕ × ℕ`, and apply
an `ω₁`-stage Erdős-Rado closure construction to build an uncountable monochromatic
subset of color `(m, n)`. Intersecting the `m`-th and `n`-th basic open neighborhoods
around each point in this subset produces an uncountable cellular family, contradicting
`HasCountableSouslinNumber X`.
-/

-- Credit: @ordinarybob

open TopologicalSpace Topology Filter Set
open scoped Cardinal

private lemma cellularFamily_mk_le_aleph0 (X : Type) [TopologicalSpace X]
    (hccc : WeaklyFirstCountable.HasCountableSouslinNumber X)
    (F : Set (Set X)) (hF : WeaklyFirstCountable.IsCellularFamily X F) :
    #F ≤ ℵ₀ := by
  have hbdd : BddAbove (Set.range fun G : {G : Set (Set X) // WeaklyFirstCountable.IsCellularFamily X G} =>
      #(G.1 : Set (Set X))) := by
    refine ⟨#(Set X), ?_⟩
    rintro c ⟨G, rfl⟩
    exact Cardinal.mk_set_le G.1
  have hle : #F ≤ WeaklyFirstCountable.souslinNumber X :=
    le_ciSup (f := fun G : {G : Set (Set X) // WeaklyFirstCountable.IsCellularFamily X G} =>
      #(G.1 : Set (Set X))) hbdd ⟨F, hF⟩
  exact hle.trans hccc.souslinNumber_le

private lemma exists_countable_open_basis (X : Type) [TopologicalSpace X]
    [FirstCountableTopology X] :
    ∃ U : X → ℕ → Set X,
      (∀ x n, IsOpen (U x n) ∧ x ∈ U x n) ∧
      (∀ x s, IsOpen s → x ∈ s → ∃ n, U x n ⊆ s) := by
  have hpoint : ∀ x : X, ∃ u : ℕ → Set X,
      (∀ n, IsOpen (u n) ∧ x ∈ u n) ∧
      (∀ s, IsOpen s → x ∈ s → ∃ n, u n ⊆ s) := by
    intro x
    obtain ⟨b, hb⟩ := Filter.exists_antitone_basis (𝓝 x)
    refine ⟨fun n => interior (b n), ?_, ?_⟩
    · intro n
      exact ⟨isOpen_interior, mem_interior_iff_mem_nhds.mpr (hb.mem n)⟩
    · intro s hs hxs
      obtain ⟨n, _, hn⟩ := hb.toHasBasis.mem_iff.mp (hs.mem_nhds hxs)
      exact ⟨n, interior_subset.trans hn⟩
  choose U hU1 hU2 using hpoint
  exact ⟨U, hU1, hU2⟩

theorem OMA.solution :
    OMA.R_WeaklyFirstCountable_cardinalMk_le_continuum_of_weaklyFirstCountable_of_countableSouslinNumber_R1_H2_R2_H2_R1.H1 := by
  intro X t ht2 hfc hccc
  classical
  let : TopologicalSpace X := t
  have : T2Space X := ht2
  have : FirstCountableTopology X := hfc
  by_contra hlt_not
  have hgt : 𝔠 < #X := lt_of_not_ge hlt_not
  have hneX : Nonempty X := by
    rw [← Cardinal.mk_ne_zero_iff]
    exact (Cardinal.aleph0_pos.trans_le Cardinal.aleph0_le_continuum |>.trans hgt).ne'
  obtain ⟨x₀⟩ := hneX
  -- Step 1: Open countable neighborhood basis at each point
  obtain ⟨U, hU_open_mem, hU_basis⟩ := exists_countable_open_basis X
  -- Step 2: T2 separation coloring color : X → X → ℕ × ℕ
  have hsep : ∀ x y : X, x ≠ y → ∃ c : ℕ × ℕ, Disjoint (U x c.1) (U y c.2) := by
    intro x y hxy
    obtain ⟨u, v, hu, hv, hxu, hyv, hdisj⟩ := t2_separation hxy
    obtain ⟨m, hm⟩ := hU_basis x u hu hxu
    obtain ⟨n, hn⟩ := hU_basis y v hv hyv
    exact ⟨(m, n), hdisj.mono hm hn⟩
  let color : X → X → ℕ × ℕ := fun x y => if h : x ≠ y then (hsep x y h).choose else (0, 0)
  have hcolor : ∀ x y : X, x ≠ y → Disjoint (U x (color x y).1) (U y (color x y).2) := by
    intro x y hxy
    dsimp only [color]
    rw [dif_pos hxy]
    exact (hsep x y hxy).choose_spec
  -- Step 3: Omega1 infrastructure
  let Omega1 : Type := (ℵ₁ : Cardinal.{0}).ord.ToType
  have mk_omega1 : #Omega1 = ℵ₁ := Cardinal.mk_ord_toType ℵ₁
  have hne_omega1 : Nonempty Omega1 := by
    rw [← Cardinal.mk_ne_zero_iff, mk_omega1]
    exact (Cardinal.aleph0_pos.trans Cardinal.aleph0_lt_aleph_one).ne'
  have countable_Iio_omega1 : ∀ i : Omega1, (Set.Iio i).Countable := by
    intro i
    rw [← Cardinal.le_aleph0_iff_set_countable, ← Cardinal.lt_aleph_one_iff]
    have hlt : #(Set.Iio i) < #Omega1 := by
      refine Cardinal.mk_Iio_lt i ?_
      rw [mk_omega1]
      exact (Ordinal.type_toType _).symm
    rwa [mk_omega1] at hlt
  have exists_gt_of_seq_omega1 : ∀ g : ℕ → Omega1, ∃ j : Omega1, ∀ n : ℕ, g n < j := by
    intro g
    let B : Set Omega1 := ⋃ n : ℕ, Set.Iic (g n)
    have hB_count : B.Countable := by
      refine Set.countable_iUnion fun n => ?_
      have hsub : Set.Iic (g n) ⊆ insert (g n) (Set.Iio (g n)) := by
        intro x hx
        rcases lt_or_eq_of_le (Set.mem_Iic.mp hx) with hlt | rfl
        · exact Or.inr hlt
        · exact Or.inl rfl
      exact ((countable_Iio_omega1 (g n)).insert (g n)).mono hsub
    have hB_lt : #B < ℵ₁ :=
      Cardinal.lt_aleph_one_iff.mpr (Cardinal.le_aleph0_iff_set_countable.mpr hB_count)
    have hex : ∃ j : Omega1, j ∉ B := by
      by_contra hall
      have huniv : B = Set.univ := Set.eq_univ_of_forall fun j =>
        by_contra fun hj => hall ⟨j, hj⟩
      rw [huniv, Cardinal.mk_univ, mk_omega1] at hB_lt
      exact lt_irrefl _ hB_lt
    obtain ⟨j, hj⟩ := hex
    refine ⟨j, fun n => ?_⟩
    have hnot : j ∉ Set.Iic (g n) := fun hmem => hj (Set.mem_iUnion.mpr ⟨n, hmem⟩)
    exact lt_of_not_ge hnot
  -- Step 4: One-step Erdos-Rado closure operator preserving cardinality ≤ 𝔠
  let witnessSet (B : Set X) (u : ℕ → B) (c : ℕ → ℕ × ℕ) : Set X :=
    {x : X | x ∉ B ∧ ∀ k : ℕ, color (u k).1 x = c k}
  let pick (B : Set X) (p : (ℕ → B) × (ℕ → ℕ × ℕ)) : Set X :=
    if h : (witnessSet B p.1 p.2).Nonempty then {h.choose} else ∅
  let step (B : Set X) : Set X :=
    B ∪ ⋃ p : (ℕ → B) × (ℕ → ℕ × ℕ), pick B p
  have mk_step_le : ∀ B : Set X, #B ≤ 𝔠 → #(step B) ≤ 𝔠 := by
    intro B hB
    have hidx1 : #(ℕ → B) ≤ 𝔠 := by
      calc #(ℕ → B) = #B ^ #ℕ := (Cardinal.power_def B ℕ).symm
        _ = #B ^ ℵ₀ := by simp
        _ ≤ 𝔠 ^ ℵ₀ := Cardinal.power_le_power_right hB
        _ = 𝔠 := Cardinal.continuum_power_aleph0
    have hidx2 : #(ℕ → ℕ × ℕ) ≤ 𝔠 := by
      have hpair : #(ℕ × ℕ) = ℵ₀ := by
        rw [Cardinal.mk_prod, Cardinal.mk_nat, Cardinal.lift_id]
        exact Cardinal.mul_eq_self le_rfl
      calc #(ℕ → ℕ × ℕ) = #(ℕ × ℕ) ^ #ℕ := (Cardinal.power_def (ℕ × ℕ) ℕ).symm
        _ = ℵ₀ ^ ℵ₀ := by rw [hpair, Cardinal.mk_nat]
        _ ≤ 𝔠 ^ ℵ₀ := Cardinal.power_le_power_right Cardinal.aleph0_le_continuum
        _ = 𝔠 := Cardinal.continuum_power_aleph0
    have hidx : #((ℕ → B) × (ℕ → ℕ × ℕ)) ≤ 𝔠 := by
      rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
      exact Cardinal.mul_le_of_le Cardinal.aleph0_le_continuum hidx1 hidx2
    have hpick_le : ∀ p : (ℕ → B) × (ℕ → ℕ × ℕ), #(pick B p) ≤ 1 := by
      intro p
      dsimp only [pick]
      split_ifs
      · simp
      · simp
    have hunion_le : #(⋃ p : (ℕ → B) × (ℕ → ℕ × ℕ), pick B p) ≤ 𝔠 := by
      have hsum : #(⋃ p : (ℕ → B) × (ℕ → ℕ × ℕ), pick B p) ≤
          Cardinal.sum (fun p : (ℕ → B) × (ℕ → ℕ × ℕ) => #(pick B p)) :=
        Cardinal.mk_iUnion_le_sum_mk
      have hle : Cardinal.sum (fun p : (ℕ → B) × (ℕ → ℕ × ℕ) => #(pick B p)) ≤
          #((ℕ → B) × (ℕ → ℕ × ℕ)) * 1 := by
        calc Cardinal.sum (fun p : (ℕ → B) × (ℕ → ℕ × ℕ) => #(pick B p))
          _ ≤ Cardinal.sum (fun _ : (ℕ → B) × (ℕ → ℕ × ℕ) => (1 : Cardinal)) :=
              Cardinal.sum_le_sum _ _ hpick_le
          _ = #((ℕ → B) × (ℕ → ℕ × ℕ)) * 1 := Cardinal.sum_const' _ _
      simpa using hsum.trans (hle.trans (by simpa using hidx))
    calc #(step B) ≤ #B + #(⋃ p : (ℕ → B) × (ℕ → ℕ × ℕ), pick B p) := Cardinal.mk_union_le _ _
      _ ≤ 𝔠 := Cardinal.add_le_of_le Cardinal.aleph0_le_continuum hB hunion_le
  -- Step 5: Transfinite chain A : Omega1 → Set X
  let A : Omega1 → Set X :=
    WellFoundedLT.fix fun i rec =>
      step (insert x₀ (⋃ j : Set.Iio i, rec j.1 j.2))
  have A_eq : ∀ i : Omega1, A i = step (insert x₀ (⋃ j : Set.Iio i, A j.1)) :=
    fun i => WellFoundedLT.fix_eq _ i
  have x₀_mem_A : ∀ i : Omega1, x₀ ∈ A i := by
    intro i
    rw [A_eq]
    exact Or.inl (Set.mem_insert x₀ _)
  have A_mono : ∀ {i j : Omega1}, i < j → A i ⊆ A j := by
    intro i j hij x hx
    rw [A_eq j]
    exact Or.inl (Set.mem_insert_of_mem x₀ (Set.mem_iUnion.mpr ⟨⟨i, hij⟩, hx⟩))
  have mk_A_le : ∀ i : Omega1, #(A i) ≤ 𝔠 := by
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      rw [A_eq]
      apply mk_step_le
      let W : Set X := ⋃ j : Set.Iio i, A j.1
      have hW_le : #W ≤ 𝔠 := by
        have hsum : #W ≤ Cardinal.sum fun j : Set.Iio i => #(A j.1) :=
          Cardinal.mk_iUnion_le_sum_mk
        have hle : (Cardinal.sum fun j : Set.Iio i => #(A j.1)) ≤ #(Set.Iio i) * 𝔠 := by
          calc (Cardinal.sum fun j : Set.Iio i => #(A j.1))
            _ ≤ Cardinal.sum fun _ : Set.Iio i => 𝔠 := Cardinal.sum_le_sum _ _ (fun j => ih j.1 j.2)
            _ = #(Set.Iio i) * 𝔠 := Cardinal.sum_const' _ _
        have hi_le : #(Set.Iio i) ≤ 𝔠 :=
          (Cardinal.le_aleph0_iff_set_countable.mpr (countable_Iio_omega1 i)).trans
            Cardinal.aleph0_le_continuum
        exact hsum.trans (hle.trans (Cardinal.mul_le_of_le Cardinal.aleph0_le_continuum hi_le le_rfl))
      have hins : #(insert x₀ W : Set X) ≤ #({x₀} : Set X) + #W := by
        rw [Set.insert_eq]
        exact Cardinal.mk_union_le {x₀} W
      have h1 : #({x₀} : Set X) ≤ 𝔠 := by
        simp only [Cardinal.mk_singleton]
        exact le_trans (by norm_num : (1 : Cardinal) ≤ ℵ₀) Cardinal.aleph0_le_continuum
      exact hins.trans (Cardinal.add_le_of_le Cardinal.aleph0_le_continuum h1 hW_le)
  let A_tot : Set X := ⋃ i : Omega1, A i
  have mk_Atot_le : #A_tot ≤ 𝔠 := by
    have hsum : #A_tot ≤ Cardinal.sum fun i : Omega1 => #(A i) := Cardinal.mk_iUnion_le_sum_mk
    have hle : (Cardinal.sum fun i : Omega1 => #(A i)) ≤ #Omega1 * 𝔠 := by
      calc (Cardinal.sum fun i : Omega1 => #(A i))
        _ ≤ Cardinal.sum fun _ : Omega1 => 𝔠 := Cardinal.sum_le_sum _ _ mk_A_le
        _ = #Omega1 * 𝔠 := Cardinal.sum_const' _ _
    have hI_le : #Omega1 ≤ 𝔠 := by
      rw [mk_omega1]
      exact Cardinal.aleph_one_le_continuum
    exact hsum.trans (hle.trans (Cardinal.mul_le_of_le Cardinal.aleph0_le_continuum hI_le le_rfl))
  have hex_z : ∃ z : X, z ∉ A_tot := by
    by_contra hall
    have huniv : A_tot = Set.univ := Set.eq_univ_of_forall fun z => by_contra fun hz => hall ⟨z, hz⟩
    rw [huniv, Cardinal.mk_univ] at mk_Atot_le
    exact not_lt_of_ge mk_Atot_le hgt
  obtain ⟨z, hz_not⟩ := hex_z
  -- Step 6: Build transfinite sequence seq : Omega1 → A_tot matching z on all predecessors
  have hnext : ∀ (i : Omega1) (prev : ∀ j : Omega1, j < i → A_tot),
      ∃ x : A_tot, ∀ (j : Omega1) (hj : j < i),
        (prev j hj).1 ≠ x.1 ∧ color (prev j hj).1 x.1 = color (prev j hj).1 z := by
    intro i prev
    -- Find a single stage α such that all prev j hj lie in A α
    have hstage_each : ∀ j : Set.Iio i, ∃ α : Omega1, (prev j.1 j.2).1 ∈ A α :=
      fun j => Set.mem_iUnion.mp (prev j.1 j.2).2
    choose st hst using hstage_each
    have hbound : ∃ α : Omega1, ∀ j : Set.Iio i, (prev j.1 j.2).1 ∈ A α := by
      obtain ⟨i₀⟩ := hne_omega1
      by_cases hemp : (Set.Iio i).Nonempty
      · have hcount : Countable (Set.Iio i) :=
          Set.countable_coe_iff.mpr (countable_Iio_omega1 i)
        have : Nonempty (Set.Iio i) := hemp.to_subtype
        obtain ⟨e, he⟩ := exists_surjective_nat (Set.Iio i)
        obtain ⟨α, hα⟩ := exists_gt_of_seq_omega1 (fun k => st (e k))
        refine ⟨α, fun j => ?_⟩
        obtain ⟨k, rfl⟩ := he j
        exact A_mono (hα k) (hst (e k))
      · refine ⟨i₀, fun j => (hemp ⟨j.1, j.2⟩).elim⟩
    obtain ⟨α, hα⟩ := hbound
    obtain ⟨α', hα'⟩ := exists_gt_of_seq_omega1 (fun _ : ℕ => α)
    have hα_lt : α < α' := hα' 0
    let B : Set X := insert x₀ (⋃ l : Set.Iio α', A l.1)
    have hprev_B : ∀ j : Set.Iio i, (prev j.1 j.2).1 ∈ B := fun j =>
      Set.mem_insert_of_mem x₀ (Set.mem_iUnion.mpr ⟨⟨α, hα_lt⟩, hα j⟩)
    have hx₀_B : x₀ ∈ B := Set.mem_insert x₀ _
    -- Build u : ℕ → B covering all prev j hj
    have hex_u : ∃ u : ℕ → B, ∀ j : Set.Iio i, ∃ k : ℕ, (u k).1 = (prev j.1 j.2).1 := by
      by_cases hemp : (Set.Iio i).Nonempty
      · have hcount : Countable (Set.Iio i) :=
          Set.countable_coe_iff.mpr (countable_Iio_omega1 i)
        have : Nonempty (Set.Iio i) := hemp.to_subtype
        obtain ⟨e, he⟩ := exists_surjective_nat (Set.Iio i)
        refine ⟨fun k => ⟨(prev (e k).1 (e k).2).1, hprev_B (e k)⟩, fun j => ?_⟩
        obtain ⟨k, rfl⟩ := he j
        exact ⟨k, rfl⟩
      · exact ⟨fun _ => ⟨x₀, hx₀_B⟩, fun j => (hemp ⟨j.1, j.2⟩).elim⟩
    obtain ⟨u, hu⟩ := hex_u
    let c : ℕ → ℕ × ℕ := fun k => color (u k).1 z
    have hz_not_B : z ∉ B := by
      intro hzB
      apply hz_not
      refine Set.mem_iUnion.mpr ⟨α', ?_⟩
      rw [A_eq α']
      exact Or.inl hzB
    have hne_wit : (witnessSet B u c).Nonempty := ⟨z, hz_not_B, fun _ => rfl⟩
    let x : X := hne_wit.choose
    have hx_wit : x ∈ witnessSet B u c := hne_wit.choose_spec
    have hx_Atot : x ∈ A_tot := by
      refine Set.mem_iUnion.mpr ⟨α', ?_⟩
      rw [A_eq α']
      refine Or.inr (Set.mem_iUnion.mpr ⟨(u, c), ?_⟩)
      dsimp only [pick]
      rw [dif_pos hne_wit]
      exact Set.mem_singleton x
    refine ⟨⟨x, hx_Atot⟩, fun j hj => ?_⟩
    constructor
    · intro heq
      dsimp only at heq
      apply hx_wit.1
      rw [← heq]
      exact hprev_B ⟨j, hj⟩
    · obtain ⟨k, hk⟩ := hu ⟨j, hj⟩
      have hck := hx_wit.2 k
      dsimp only [c] at hck
      rwa [hk] at hck
  let seq : Omega1 → A_tot :=
    WellFoundedLT.fix fun i rec => (hnext i rec).choose
  have seq_spec : ∀ (i j : Omega1), j < i →
      (seq j).1 ≠ (seq i).1 ∧ color (seq j).1 (seq i).1 = color (seq j).1 z := by
    intro i j hij
    have hfix : seq i = (hnext i (fun l _ => seq l)).choose := WellFoundedLT.fix_eq _ i
    rw [hfix]
    exact (hnext i (fun l _ => seq l)).choose_spec j hij
  -- Step 7: Countable pigeonhole on color (seq i) z ∈ ℕ × ℕ
  let ψ : Omega1 → ℕ × ℕ := fun i => color (seq i).1 z
  have hex_uncount : ∃ p : ℕ × ℕ, ¬ ({i : Omega1 | ψ i = p}).Countable := by
    by_contra hall
    push Not at hall
    have huniv_count : (Set.univ : Set Omega1).Countable := by
      have heq : (Set.univ : Set Omega1) = ⋃ p : ℕ × ℕ, {i : Omega1 | ψ i = p} := by
        ext i; simp
      rw [heq]
      exact Set.countable_iUnion hall
    have hle : #Omega1 ≤ ℵ₀ := by
      rw [← Cardinal.mk_univ]
      exact Cardinal.le_aleph0_iff_set_countable.mpr huniv_count
    rw [mk_omega1] at hle
    exact not_lt_of_ge hle Cardinal.aleph0_lt_aleph_one
  obtain ⟨⟨m, n⟩, huncount⟩ := hex_uncount
  -- Step 8: Build an uncountable cellular family contradicting HasCountableSouslinNumber X
  let I : Set Omega1 := {i : Omega1 | ψ i = (m, n)}
  let W : I → Set X := fun i => U (seq i.1).1 m ∩ U (seq i.1).1 n
  have hW_disj : ∀ a b : I, a ≠ b → Disjoint (W a) (W b) := by
    intro a b hab
    have hne : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt'
    · obtain ⟨hseq_ne, hcol⟩ := seq_spec b.1 a.1 hlt
      have hψa : ψ a.1 = (m, n) := a.2
      dsimp only [ψ] at hψa
      rw [hψa] at hcol
      have hdisj := hcolor (seq a.1).1 (seq b.1).1 hseq_ne
      rw [hcol] at hdisj
      exact hdisj.mono Set.inter_subset_left Set.inter_subset_right
    · obtain ⟨hseq_ne, hcol⟩ := seq_spec a.1 b.1 hgt'
      have hψb : ψ b.1 = (m, n) := b.2
      dsimp only [ψ] at hψb
      rw [hψb] at hcol
      have hdisj := hcolor (seq b.1).1 (seq a.1).1 hseq_ne
      rw [hcol] at hdisj
      exact (hdisj.mono Set.inter_subset_left Set.inter_subset_right).symm
  have hW_nonempty : ∀ a : I, (W a).Nonempty := fun a =>
    ⟨(seq a.1).1, (hU_open_mem (seq a.1).1 m).2, (hU_open_mem (seq a.1).1 n).2⟩
  have hW_open : ∀ a : I, IsOpen (W a) := fun a =>
    (hU_open_mem (seq a.1).1 m).1.inter (hU_open_mem (seq a.1).1 n).1
  have hW_inj : Function.Injective W := by
    intro a b hab
    by_contra hne
    have hdisj := hW_disj a b hne
    rw [hab] at hdisj
    obtain ⟨y, hy⟩ := hW_nonempty b
    exact Set.disjoint_left.mp hdisj hy hy
  let F : Set (Set X) := Set.range W
  have hF_cell : WeaklyFirstCountable.IsCellularFamily X F := by
    refine ⟨?_, ?_⟩
    · rintro u ⟨a, rfl⟩ v ⟨b, rfl⟩ huv
      exact hW_disj a b fun hab => huv (congrArg W hab)
    · rintro u ⟨a, rfl⟩
      exact ⟨hW_open a, hW_nonempty a⟩
  have hF_le : #F ≤ ℵ₀ := cellularFamily_mk_le_aleph0 X hccc F hF_cell
  have hI_le : #I ≤ ℵ₀ := by
    have hmk : #I = #F := (Cardinal.mk_range_eq W hW_inj).symm
    rwa [hmk]
  exact huncount (Cardinal.le_aleph0_iff_set_countable.mp hI_le)
