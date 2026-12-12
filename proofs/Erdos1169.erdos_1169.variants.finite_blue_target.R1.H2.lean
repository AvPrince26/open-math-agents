import OMAReductions.R_Erdos1169_erdos_1169_variants_finite_blue_target_R1

open Set Ordinal

private noncomputable abbrev W := (ω_ (1 : Ordinal.{0})).ToType
private abbrev V := W × W

private lemma boundBelow (a : W) (ha : (Iio a).Nonempty)
    (s : Set W) (hs : s.Finite) :
    ∃ b < a, ∀ x ∈ s, x < a → x ≤ b := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    obtain ⟨b,hb⟩ := ha
    exact ⟨b,hb,by simp⟩
  | @insert x s _ _ ih =>
    obtain ⟨b,hb,h⟩ := ih
    by_cases hx : x < a
    · refine ⟨max x b, max_lt hx hb, ?_⟩
      rintro y (rfl | hy) hya
      · exact le_max_left _ _
      · exact (h y hy hya).trans (le_max_right _ _)
    · refine ⟨b,hb,?_⟩
      rintro y (rfl | hy) hya
      · exact (hx hya).elim
      · exact h y hy hya

theorem OMA.solution : OMA.R_Erdos1169_erdos_1169_variants_finite_blue_target_R1.H2 := by
  classical
  intro F hinj hdir μ ι hc Y tag _ hlim _
  cases isEmpty_or_nonempty ι with
  | inl he => exact ⟨∅, empty_subset _, by simp [Set.InjOn], by simp, isEmptyElim⟩
  | inr he =>
    obtain ⟨e,he'⟩ := exists_surjective_nat ι
    let Good := fun S : Set V => S.Finite ∧ S ⊆ ⋃ i, Y i ∧
      (∀ p ∈ S, p.2 < p.1) ∧ S.InjOn Prod.snd ∧
      ∀ p ∈ S, ∀ q ∈ S, p ∉ F q
    have step (S : Subtype Good) (i : ι) :
        ∃ T : Subtype Good, S.val ⊆ T.val ∧ (T.val ∩ Y i).Nonempty := by
      obtain ⟨hf,hs,hh,hi,hn⟩ := S.property
      obtain ⟨ha,hl⟩ := hlim i
      obtain ⟨b,hb,hmax⟩ := boundBelow _ ha _ (hf.image Prod.snd)
      obtain ⟨c,hbc,hc',ht⟩ := hl b hb
      let B := fun q : V => {t : W | (t,c) ∈ F q}
      have hB (q : V) : (B q).Finite := by
        apply Set.Subsingleton.finite
        intro x hx y hy
        exact congrArg Prod.fst (hinj q (show (x,c) ∈ F q from hx)
          (show (y,c) ∈ F q from hy) rfl)
      obtain ⟨d,hd,hm⟩ := boundBelow _ ha _ (hf.biUnion (fun q _ => hB q))
      obtain ⟨t,hdt,hta,hy⟩ := ht (max d c) (max_lt hd hc')
      have hct := (max_lt_iff.mp hdt).2
      have diff (p : V) (hp : p ∈ S.val) (hlt : p.2 < tag i) : p.2 < c :=
        lt_of_le_of_lt (hmax _ ⟨p,hp,rfl⟩ hlt) hbc
      refine ⟨⟨insert (t,c) S.val, hf.insert _, insert_subset (mem_iUnion.mpr ⟨i,hy⟩) hs,
        ?_, ?_, ?_⟩, subset_insert _ _, ⟨(t,c), mem_insert _ _, hy⟩⟩
      · rintro p (rfl | hp)
        · exact hct
        · exact hh p hp
      · rintro p (rfl | hp) q (rfl | hq) heq
        · rfl
        · change c = q.2 at heq
          exact ((diff q hq (heq ▸ hc')).ne heq.symm).elim
        · change p.2 = c at heq
          exact ((diff p hp (heq.symm ▸ hc')).ne heq).elim
        · exact hi hp hq heq
      · rintro p (rfl | hp) q (rfl | hq) h
        · exact (lt_irrefl _ ) (hdir _ _ h).1
        · exact (max_lt_iff.mp hdt).1.not_ge
            (hm t (mem_iUnion₂.mpr ⟨q,hq,h⟩) hta)
        · obtain ⟨hlt,hgt⟩ := hdir _ _ h
          exact (diff p hp ((hh p hp).trans (hlt.trans hta))).not_ge hgt.le
        · exact hn p hp q hq h
    choose nextS spec using step
    let start : Subtype Good := ⟨∅, finite_empty, empty_subset _, by simp,
      by simp [Set.InjOn], by simp⟩
    let A : ℕ → Subtype Good := Nat.rec start (fun n S => nextS S (e n))
    have mono : Monotone (fun n => (A n).val) :=
      monotone_nat_of_le_succ (fun n => (spec (A n) (e n)).1)
    refine ⟨⋃ n, (A n).val, iUnion_subset (fun n => (A n).property.2.1), ?_, ?_, ?_⟩
    · intro p hp q hq heq
      obtain ⟨n,hn⟩ := mem_iUnion.mp hp
      obtain ⟨m,hm⟩ := mem_iUnion.mp hq
      exact (A (max n m)).property.2.2.2.1 (mono (le_max_left n m) hn)
        (mono (le_max_right n m) hm) heq
    · intro p q hp hq
      obtain ⟨n,hn⟩ := mem_iUnion.mp hp
      obtain ⟨m,hm⟩ := mem_iUnion.mp hq
      exact (A (max n m)).property.2.2.2.2 p (mono (le_max_left n m) hn)
        q (mono (le_max_right n m) hm)
    · intro i
      obtain ⟨n,rfl⟩ := he' i
      obtain ⟨p,hp,hy⟩ := (spec (A n) (e n)).2
      exact ⟨p,mem_iUnion.mpr ⟨n+1,hp⟩,hy⟩
