import OMAReductions.R_Erdos1020_erdos_1020_R2_H2_R1

/-! Packing petals by averaging over the first centre. -/
open Finset

private theorem packPetals {n d : ℕ} (T U : Finset (Fin n))
    (B : Finset (Fin n × Finset (Fin n)))
    (size : d * T.card ≤ U.card)
    (valid : ∀ b ∈ B, b.2 ∈ U.powersetCard d)
    (small : B.card < U.card.choose d) :
    ∃ f : Fin n → Finset (Fin n),
      (∀ x ∈ T, f x ∈ U.powersetCard d ∧ (x, f x) ∉ B) ∧
      (T : Set (Fin n)).Pairwise (fun x y => Disjoint (f x) (f y)) := by
  classical
  induction T using Finset.induction_on generalizing U B with
  | empty => exact ⟨fun _ => ∅, by simp, by simp⟩
  | @insert x T hx ih =>
    rw [card_insert_of_notMem hx, Nat.mul_add, Nat.mul_one] at size
    let S := U.powersetCard d
    let c := (U.card - d).choose d
    let w := fun (P : Finset (Fin n)) (b : Fin n × Finset (Fin n)) =>
      if b.1 = x then (if P = b.2 then c else 0)
      else if Disjoint P b.2 then 1 else 0
    have bound : ∑ P ∈ S, ∑ b ∈ B, w P b ≤ B.card * c := by
      rw [sum_comm, ← Nat.nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro b hb
      obtain ⟨hu, hd⟩ := mem_powersetCard.mp (valid b hb)
      by_cases h : b.1 = x
      · simp [w, h, S, valid b hb]
      · have eq : S.filter (fun P => Disjoint P b.2) = (U \ b.2).powersetCard d := by
          ext P
          simp [S, mem_powersetCard, subset_sdiff, and_left_comm, and_comm]
        simp only [w, h, if_false, ← card_filter, eq, card_powersetCard,
          card_sdiff_of_subset hu, hd, c, le_refl]
    have pick : ∃ P ∈ S, (x,P) ∉ B ∧
        (B.filter (fun b => b.1 ≠ x ∧ Disjoint P b.2)).card < c ∨
        P ∈ S ∧ (x,P) ∉ B ∧ T = ∅ := by
      by_cases hc : c = 0
      · have ht : T = ∅ := by
          by_contra hn
          have := Nat.mul_le_mul_left d (card_pos.mpr (nonempty_iff_ne_empty.mpr hn))
          exact (Nat.choose_pos (show d ≤ U.card - d by omega)).ne' hc
        by_contra! h
        have hh : S.image (fun P => (x,P)) ⊆ B := by
          intro a ha
          obtain ⟨P,hp,rfl⟩ := mem_image.mp ha
          exact Classical.byContradiction fun hn => ((h P hp).2 hp hn).ne_empty ht
        have := card_le_card hh
        rw [card_image_of_injective _ (fun _ _ e => congrArg Prod.snd e), card_powersetCard] at this
        omega
      have lt := bound.trans_lt (Nat.mul_lt_mul_of_pos_right small (Nat.pos_of_ne_zero hc))
      rw [← card_powersetCard, ← Nat.nsmul_eq_mul, ← sum_const] at lt
      obtain ⟨P,hp,hlt⟩ := exists_lt_of_sum_lt lt
      refine ⟨P,hp,Or.inl ⟨?_,?_⟩⟩
      · intro hb
        have := single_le_sum (f := w P) (fun _ _ => Nat.zero_le _) hb
        simp [w] at this
        exact hlt.not_ge this
      · apply lt_of_le_of_lt _ hlt
        rw [card_filter]
        apply sum_le_sum
        intro b _
        unfold w
        split_ifs <;> grind
    obtain ⟨P,hp,hgood⟩ := pick
    obtain ⟨hu,hd⟩ := mem_powersetCard.mp hp
    have hn : (x,P) ∉ B := hgood.elim And.left (fun h => h.2.1)
    rcases hgood with ⟨_,hs⟩ | ⟨_,_,rfl⟩
    · obtain ⟨f,hf,hpair⟩ := ih (U \ P) (B.filter (fun b => b.1 ≠ x ∧ Disjoint P b.2))
        (by rw [card_sdiff_of_subset hu, hd]; omega)
        (by
          intro b hb
          obtain ⟨hb,_,hdis⟩ := mem_filter.mp hb
          obtain ⟨h1,h2⟩ := mem_powersetCard.mp (valid b hb)
          exact mem_powersetCard.mpr ⟨subset_sdiff.mpr ⟨h1,hdis.symm⟩,h2⟩)
        (by rw [card_sdiff_of_subset hu, hd]; exact hs)
      have dis : ∀ y ∈ T, Disjoint P (f y) := fun y hy =>
        (subset_sdiff.mp (mem_powersetCard.mp (hf y hy).1).1).2.symm
      have ne : ∀ y ∈ T, y ≠ x := fun y hy e => hx (e ▸ hy)
      refine ⟨Function.update f x P, ?_, ?_⟩
      · intro y hy
        rcases mem_insert.mp hy with rfl | hy
        · rw [Function.update_self]; exact ⟨hp, hn⟩
        rw [Function.update_of_ne (ne y hy)]
        exact ⟨powersetCard_mono sdiff_subset (hf y hy).1,
          fun hb => (hf y hy).2 (mem_filter.mpr ⟨hb,ne y hy,dis y hy⟩)⟩
      · intro y hy z hz hne
        rcases mem_insert.mp hy with rfl | hyT <;> rcases mem_insert.mp hz with rfl | hz
        · exact (hne rfl).elim
        · simpa [ne z hz] using dis z hz
        · simpa [ne y hyT] using (dis y hyT).symm
        · simpa [ne y hyT, ne z hz] using hpair hyT hz hne
    · exact ⟨fun _ => P, by simpa [S] using And.intro hp hn, by simp⟩

theorem OMA.solution : OMA.R_Erdos1020_erdos_1020_R2_H2_R1.H1 := by
  classical
  intro n r s T E B hr hsize ht he het hb
  let U := Tᶜ \ E
  have cu : U.card = n - s - r := by
    unfold U
    rw [card_sdiff_of_subset het, card_compl, Fintype.card_fin, ht, he]
  have off : ∀ {P}, P ⊆ U → ∀ x ∈ T, x ∉ P :=
    fun h x hx hp => mem_compl.mp (mem_sdiff.mp (h hp)).1 hx
  let D := (T ×ˢ U.powersetCard (r-1)).filter (fun b => insert b.1 b.2 ∈ B)
  have info : ∀ b ∈ D, b.1 ∈ T ∧ b.2 ∈ U.powersetCard (r-1) :=
    fun _ h => mem_product.mp (mem_filter.mp h).1
  have dc : D.card ≤ B.card := by
    apply card_le_card_of_injOn (s := D) (t := B) (fun b => insert b.1 b.2)
      (fun _ h => (mem_filter.mp h).2)
    rintro ⟨x,P⟩ ha ⟨y,Q⟩ hb' eq
    obtain ⟨hx,hp⟩ := info _ ha
    obtain ⟨hy,hq⟩ := info _ hb'
    change insert x P = insert y Q at eq
    have e : x = y := (mem_insert.mp (eq ▸ mem_insert_self x P : x ∈ insert y Q)).resolve_right
      (off (mem_powersetCard.mp hq).1 x hx)
    subst y
    have := congrArg (fun A : Finset (Fin n) => A.erase x) eq
    rw [Prod.mk.injEq]
    exact ⟨rfl, by simpa [off (mem_powersetCard.mp hp).1 x hx, off (mem_powersetCard.mp hq).1 x hx] using this⟩
  obtain ⟨f,hf,hpair⟩ := packPetals (d := r-1) T U D
    (by rw [cu,ht,Nat.sub_mul,one_mul]; rw [Nat.mul_add, Nat.mul_one] at hsize; omega)
    (fun b h => (info b h).2) (by rw [cu]; exact dc.trans_lt hb)
  have sub := fun x hx => (mem_powersetCard.mp (hf x hx).1).1
  let g := fun x => insert x (f x)
  have inj : Set.InjOn g ↑T := by
    intro x hx y hy e
    have h : x ∈ g y := e ▸ (show x ∈ g x from mem_insert_self _ _)
    exact (mem_insert.mp h).resolve_right (off (sub y hy) x hx)
  refine ⟨T.image g, ?_, (card_image_iff.mpr inj).trans ht, ?_, ?_⟩
  · intro A ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩, ?_⟩
    · unfold g
      rw [card_insert_of_notMem (off (sub x hx) x hx), (mem_powersetCard.mp (hf x hx).1).2]
      omega
    · exact fun h => mem_compl.mp ((mem_powersetCard.mp h).1 (mem_insert_self _ _)) hx
    · exact fun h => (hf x hx).2 (mem_filter.mpr ⟨mem_product.mpr ⟨hx,(hf x hx).1⟩,h⟩)
  · intro A ha C hc hne
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hc
    have ne : x ≠ y := fun e => hne (congrArg g e)
    rw [show g x = insert x (f x) from rfl, show g y = insert y (f y) from rfl,
      disjoint_insert_left, disjoint_insert_right]
    exact ⟨by simp [ne, off (sub y hy) x hx], off (sub x hx) y hy, hpair hx hy ne⟩
  · intro A ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact disjoint_insert_right.mpr ⟨fun h => mem_compl.mp (het h) hx,
      (subset_sdiff.mp (sub x hx)).2.symm⟩
