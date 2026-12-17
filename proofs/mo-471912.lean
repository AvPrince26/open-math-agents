import OMAStatements.S_mo_471912
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.Torsion
import Mathlib.Order.Zorn
import Mathlib.Topology.Algebra.OpenSubgroup

open scoped Pointwise BigOperators
universe u
namespace OMA

lemma center_pow {G : Type u} [Group G] [Group.FG G]
    (ht : ∀ z ∈ Subgroup.center G, IsOfFinOrder z) (x : G)
    (hx : QuotientGroup.mk' (Subgroup.center G) x ∈ Subgroup.center (G ⧸ Subgroup.center G)) :
    IsOfFinOrder x := by
  classical
  let Z := Subgroup.center G
  let q := QuotientGroup.mk' Z
  let c (y : G) := y * x * y⁻¹ * x⁻¹
  have hc (y : G) : c y ∈ Z := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q (c y) = 1
    have h := Subgroup.mem_center_iff.mp hx (q y)
    change q y * q x = q x * q y at h
    simp only [c, map_mul, map_inv]
    rw [h]
    simp [mul_assoc]
  obtain ⟨S, hS, hf⟩ := Group.fg_iff.mp (show Group.FG G from inferInstance)
  let m := ∏ y ∈ hf.toFinset, orderOf (c y)
  have hm : 0 < m := Finset.prod_pos fun y _ => (ht _ (hc y)).orderOf_pos
  have hgen : Subgroup.closure S ≤ Subgroup.centralizer ({x ^ m} : Set G) := by
    apply (Subgroup.closure_le _).mpr
    intro y hy
    have hcy : c y ^ m = 1 := orderOf_dvd_iff_pow_eq_one.mp
      (Finset.dvd_prod_of_mem _ (hf.mem_toFinset.mpr hy))
    have hcomm : Commute (c y) x := (Subgroup.mem_center_iff.mp (hc y) x).symm
    have hconj : y * x * y⁻¹ = c y * x := by dsimp [c]; group
    have e : y * x ^ m * y⁻¹ = x ^ m := calc
      _ = (y * x * y⁻¹) ^ m := by simpa using (map_pow (MulAut.conj y) x m).symm
      _ = x ^ m := by rw [hconj, hcomm.mul_pow, hcy, one_mul]
    apply Subgroup.mem_centralizer_iff.mpr
    intro a ha
    have ha' : a = x ^ m := by simpa using ha
    subst a
    have ee := congrArg (· * y) e
    simpa [mul_assoc] using ee.symm
  rw [hS] at hgen
  have hxm : x ^ m ∈ Z := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    exact (Subgroup.mem_centralizer_iff.mp (hgen (Subgroup.mem_top y)) _ (Set.mem_singleton _)).symm
  exact (ht _ hxm).of_pow hm.ne'

lemma finite_comm_of_torsion {A : Type u} [CommGroup A] [Group.FG A]
    (h : ∀ a : A, IsOfFinOrder a) : Finite A := by
  classical
  obtain ⟨S, hS, hf⟩ := Group.fg_iff.mp (show Group.FG A from inferInstance)
  let m := ∏ a ∈ hf.toFinset, orderOf a
  have hm : 0 < m := Finset.prod_pos fun a _ => (h a).orderOf_pos
  let f : A →* A := ⟨⟨fun a => a ^ m, one_pow _⟩, fun a b => mul_pow a b m⟩
  have hle : Subgroup.closure S ≤ f.ker := (Subgroup.closure_le _).mpr fun a ha =>
    orderOf_dvd_iff_pow_eq_one.mp (Finset.dvd_prod_of_mem _ (hf.mem_toFinset.mpr ha))
  rw [hS] at hle
  have hd := card_dvd_exponent_pow_rank' A (fun a => show a ^ m = 1 from hle (Subgroup.mem_top a))
  exact Nat.finite_of_card_ne_zero (fun hz => (pow_pos hm (Group.rank A)).ne' (by simpa [hz] using hd))

lemma finite_nil_of_torsion_center (n : ℕ) (G : Type u) [Group G] [Group.FG G]
    [Group.IsNilpotent G] (hn : Group.nilpotencyClass G ≤ n)
    (ht : ∀ z ∈ Subgroup.center G, IsOfFinOrder z) : Finite G := by
  induction n generalizing G with
  | zero =>
    rcases subsingleton_or_nontrivial G with hs | hs
    · infer_instance
    · have he := Group.nilpotencyClass_eq_quotient_center_plus_one (G := G)
      omega
  | succ n ih =>
    let Z := Subgroup.center G
    have hq : Group.nilpotencyClass (G ⧸ Z) ≤ n := by
      rw [Group.nilpotencyClass_quotient_center]
      omega
    have fq : Finite (G ⧸ Z) := ih (G ⧸ Z) hq (by
      intro z hz
      obtain ⟨x, rfl⟩ := (QuotientGroup.mk'_surjective Z) z
      exact (QuotientGroup.mk' Z).isOfFinOrder (center_pow ht x hz))
    have hi : Z.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    letI : CommGroup Z := { (inferInstance : Group Z) with
      mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp b.2 a) }
    have fz : Finite Z := finite_comm_of_torsion fun z =>
      (Z.subtype_injective.isOfFinOrder_iff).mp (ht z z.2)
    exact (Subgroup.finite_iff_finite_and_finiteIndex Z).mpr ⟨fz, hi⟩

lemma normal_zpowers_center {G : Type u} [Group G] {z : G} (hz : z ∈ Subgroup.center G) :
    (Subgroup.zpowers z).Normal := by
  constructor
  intro x hx g
  have hxz : x ∈ Subgroup.center G := Subgroup.zpowers_le.mpr hz hx
  simpa [← mul_assoc, Subgroup.mem_center_iff.mp hxz g] using hx

lemma monolithic_torsion {G : Type u} [Group G] (a : G) (ha : a ≠ 1)
    (h : ∀ H : Subgroup G, H.Normal → H ≠ ⊥ → a ∈ H) :
    ∀ z ∈ Subgroup.center G, IsOfFinOrder z := by
  intro z hz
  by_contra ht
  have inj := injective_zpow_iff_not_isOfFinOrder.mpr ht
  have hn (k : ℤ) (hk : k ≠ 0) : Subgroup.zpowers (z ^ k) ≠ ⊥ := by
    intro e
    have hzk : z ^ k = 1 := Subgroup.mem_bot.mp (e ▸ Subgroup.mem_zpowers (z ^ k))
    exact hk (inj (by simpa using hzk : z ^ k = z ^ (0 : ℤ)))
  have hz1 : Subgroup.zpowers z ≠ ⊥ := by simpa using hn 1 one_ne_zero
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (h _ (normal_zpowers_center hz) hz1)
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact ha (by simpa using hk.symm)
  have hk2 : 2 * k ≠ 0 := mul_ne_zero (by norm_num) hk0
  obtain ⟨l, hl⟩ := Subgroup.mem_zpowers_iff.mp
    (h _ (normal_zpowers_center ((Subgroup.center G).zpow_mem hz (2 * k))) (hn _ hk2))
  have e : (2 * k) * l = k := inj (by change z ^ ((2 * k) * l) = z ^ k; rw [zpow_mul, hl, hk])
  have ee : k * (2 * l) = k * 1 := by nlinarith only [e]
  have ff : 2 * l = 1 := mul_left_cancel₀ hk0 ee
  omega

lemma nil_separate {G : Type u} [Group G] [Group.FG G] [Group.IsNilpotent G]
    (g : G) (hg : g ≠ 1) : ∃ H : Subgroup G, H.Normal ∧ H.FiniteIndex ∧ g ∉ H := by
  classical
  let S : Set (Subgroup G) := {H | H.Normal ∧ g ∉ H}
  obtain ⟨H, -, hm⟩ := zorn_le_nonempty₀ S (by
    intro c hcs hc J hJ
    let U : Subgroup G := {
      carrier := {x | ∃ P ∈ c, x ∈ P}
      one_mem' := ⟨J, hJ, J.one_mem⟩
      mul_mem' := by
        rintro x y ⟨P, hP, hx⟩ ⟨Q, hQ, hy⟩
        rcases hc.total hP hQ with h | h
        · exact ⟨Q, hQ, Q.mul_mem (h hx) hy⟩
        · exact ⟨P, hP, P.mul_mem hx (h hy)⟩
      inv_mem' := by
        rintro x ⟨P, hP, hx⟩
        exact ⟨P, hP, P.inv_mem hx⟩ }
    have hn : U.Normal := by
      constructor
      rintro x ⟨P, hP, hx⟩ y
      exact ⟨P, hP, (hcs hP).1.conj_mem x hx y⟩
    exact ⟨U, ⟨hn, fun ⟨P, hP, hx⟩ => (hcs hP).2 hx⟩, fun P hP x hx => ⟨P, hP, hx⟩⟩)
    (⊥ : Subgroup G) ⟨inferInstance, by simpa using hg⟩
  have hH : H.Normal := hm.prop.1
  have hng : g ∉ H := hm.prop.2
  let q := QuotientGroup.mk' H
  have hq : q g ≠ 1 := fun e => hng ((QuotientGroup.eq_one_iff _).mp e)
  have mono (J : Subgroup (G ⧸ H)) (hj : J.Normal) (hj0 : J ≠ ⊥) : q g ∈ J := by
    let P := J.comap q
    have hle : H ≤ P := by
      intro x hx
      change q x ∈ J
      have e : q x = 1 := (QuotientGroup.eq_one_iff _).mpr hx
      rw [e]
      exact J.one_mem
    by_contra hnot
    have hPH : P ≤ H := hm.2 (show P ∈ S from ⟨inferInstance, hnot⟩) hle
    apply hj0
    refine le_antisymm ?_ bot_le
    intro y hy
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective H y
    exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff _).mpr (hPH hy))
  have hfin : Finite (G ⧸ H) := finite_nil_of_torsion_center _ _ le_rfl
    (monolithic_torsion (q g) hq mono)
  exact ⟨H, hH, Subgroup.finiteIndex_of_finite_quotient, hng⟩

lemma compact_cut {G : Type u} [Group G] [TopologicalSpace G] [T2Space G]
    [IsTopologicalGroup G] (L : Subgroup G) [DiscreteTopology L]
    {K : Set G} (hK : IsCompact K) : {x : L | (x : G) ∈ K}.Finite := by
  have he : Topology.IsClosedEmbedding (fun x : L => (x : G)) :=
    Topology.IsClosedEmbedding.subtypeVal (Subgroup.isClosed_of_discrete (H := L))
  exact (he.isCompact_preimage hK).finite_of_discrete

lemma lattice_fg {G : Type u} [Group G] [TopologicalSpace G] [T2Space G]
    [IsTopologicalGroup G] [ConnectedSpace G] [LocallyCompactSpace G]
    (L : Subgroup G) [DiscreteTopology L] [CompactSpace (G ⧸ L)] : Group.FG L := by
  classical
  let q : G → G ⧸ L := QuotientGroup.mk
  have hq : IsOpenMap q := QuotientGroup.isOpenMap_coe
  have hc (x : G) : ∃ C : Set G, IsCompact C ∧ x ∈ interior C := by
    obtain ⟨C, hC, hCx, _⟩ := exists_compact_subset isOpen_univ (Set.mem_univ x)
    exact ⟨C, hC, hCx⟩
  choose C hC hxC using hc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => q '' interior (C x))
    (fun x => hq _ isOpen_interior) (by
      rintro y -
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective (s := L) y
      exact Set.mem_iUnion.mpr ⟨x, x, hxC x, rfl⟩)
  let D := C 1 ∪ ⋃ i ∈ t, C i
  have hD : IsCompact D := (hC _).union (t.isCompact_biUnion fun i _ => hC i)
  have h1 : (1 : G) ∈ interior D := interior_mono Set.subset_union_left (hxC 1)
  have hcover (x : G) : ∃ y ∈ interior D, ∃ a : L, y * (a : G) = x := by
    obtain ⟨i, hi, y, hy, hyx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ (q x)))
    refine ⟨y, interior_mono ?_ hy, ⟨y⁻¹ * x, QuotientGroup.eq.mp hyx⟩, by simp⟩
    intro z hz
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨i, hi, hz⟩)
  let S : Set L := {a | (a : G) ∈ D⁻¹ * D}
  have hS : S.Finite := compact_cut L (hD.inv.mul hD)
  let H := Subgroup.closure S
  let V : Set G := {x | ∃ y ∈ interior D, ∃ a : L, a ∈ H ∧ y * (a : G) = x}
  have hopen (P : L → Prop) : IsOpen {x : G | ∃ y ∈ interior D, ∃ a : L, P a ∧ y * (a : G) = x} := by
    have e : {x : G | ∃ y ∈ interior D, ∃ a : L, P a ∧ y * (a : G) = x} =
        ⋃ a : {a : L // P a}, (fun y : G => y * (a.1 : G)) '' interior D := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image]
      exact ⟨fun ⟨y, hy, a, ha, e⟩ => ⟨⟨a, ha⟩, y, hy, e⟩,
        fun ⟨a, y, hy, e⟩ => ⟨y, hy, a.1, a.2, e⟩⟩
    rw [e]
    exact isOpen_iUnion fun a => (Homeomorph.mulRight (a.1 : G)).isOpenMap _ isOpen_interior
  have hdiff {x y : G} {a b : L} (hx : x ∈ D) (hy : y ∈ D)
      (e : x * (a : G) = y * (b : G)) : a * b⁻¹ ∈ H := by
    apply Subgroup.subset_closure
    change (a : G) * (b : G)⁻¹ ∈ D⁻¹ * D
    have he : (a : G) * (b : G)⁻¹ = x⁻¹ * y := by
      calc
        _ = x⁻¹ * (x * (a : G)) * (b : G)⁻¹ := by group
        _ = _ := by rw [e]; group
    rw [he]
    exact Set.mul_mem_mul (Set.inv_mem_inv.mpr hx) hy
  have hclosed : IsClosed V := by
    rw [← isOpen_compl_iff]
    have e : Vᶜ = {x : G | ∃ y ∈ interior D, ∃ a : L, a ∉ H ∧ y * (a : G) = x} := by
      ext x
      change (¬ ∃ y ∈ interior D, ∃ a : L, a ∈ H ∧ y * (a : G) = x) ↔ _
      constructor
      · intro h
        obtain ⟨y, hy, a, rfl⟩ := hcover x
        exact ⟨y, hy, a, fun ha => h ⟨y, hy, a, ha, rfl⟩, rfl⟩
      · rintro ⟨y, hy, a, ha, e⟩ ⟨z, hz, b, hb, f⟩
        have hh := hdiff (interior_subset hy) (interior_subset hz) (e.trans f.symm)
        exact ha (by simpa using H.mul_mem hh hb)
    rw [e]
    exact hopen _
  have hv : V = Set.univ := (show IsClopen V from ⟨hclosed, hopen _⟩).eq_univ
    ⟨1, 1, h1, 1, H.one_mem, by simp⟩
  refine Group.fg_iff.mpr ⟨S, top_unique ?_, hS⟩
  intro a _
  have hmem : (a : G) ∈ V := by rw [hv]; trivial
  obtain ⟨y, hy, b, hb, he⟩ := hmem
  have hh := hdiff (interior_subset h1) (interior_subset hy) (by simpa using he.symm : (1 : G) * (a : G) = y * (b : G))
  simpa using H.mul_mem hh hb

lemma finite_avoid {G : Type u} [Group G] [Group.FG G] [Group.IsNilpotent G]
    (s : Set G) (hs : s.Finite) : ∃ H : Subgroup G, H.Normal ∧ H.FiniteIndex ∧
      ∀ x ∈ H, x ∈ s → x = 1 := by
  classical
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨⊤, inferInstance, inferInstance, by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨H, hH, hiH, h⟩ := ih
    by_cases ha : a = 1
    · exact ⟨H, hH, hiH, fun x hx hxs => (Set.mem_insert_iff.mp hxs).elim (·.trans ha) (h x hx)⟩
    · obtain ⟨J, hJ, hiJ, hj⟩ := nil_separate a ha
      refine ⟨H ⊓ J, inferInstance, inferInstance, ?_⟩
      intro x hx hxs
      rcases Set.mem_insert_iff.mp hxs with rfl | hs
      · exact (hj hx.2).elim
      · exact h x hx.1 hs

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_471912.main := by
  intro n N _ _ _ _ _ _ _ _ L _ _ K hK
  have : IsTopologicalGroup N := topologicalGroup_of_lieGroup (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) (↑(⊤ : ℕ∞))
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) N
  have : Group.FG L := OMA.lattice_fg L
  exact OMA.finite_avoid _ (OMA.compact_cut L hK)
