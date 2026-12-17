import OMAStatements.S_mo_319596
import Mathlib

namespace OMA.S_mo_319596

lemma descend {G H L : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup L]
    (p : G →+ H) (hp : Function.Surjective p) (f : G →+ L) (hf : p.ker ≤ f.ker) :
    ∃ g : H →+ L, ∀ x, g (p x) = f x := by
  exact ⟨p.liftOfSurjective hp ⟨f,hf⟩, fun x => AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ x⟩

lemma sectionOfRetract {K M F : Type} [AddCommGroup K] [AddCommGroup M] [AddCommGroup F]
    (i : K →+ M) (p : M →+ F) (h : IsShortExact i p)
    (r : M →+ K) (hr : ∀ k, r (i k) = k) :
    ∃ s : F →+ M, (∀ x, p (s x) = x) ∧ (∀ m, s (p m) = m - i (r m)) := by
  let t := AddMonoidHom.id M - i.comp r
  have ht : p.ker ≤ t.ker := by
    intro x hx
    obtain ⟨k, rfl⟩ := (h.2.2 x).1 hx
    change i k - i (r (i k)) = 0
    rw [hr, sub_self]
  obtain ⟨s, hs⟩ := descend p h.2.1 t ht
  refine ⟨s, ?_, hs⟩
  intro x
  obtain ⟨m, rfl⟩ := h.2.1 x
  rw [hs]
  change p (m - i (r m)) = p m
  rw [map_sub, (h.2.2 _).2 ⟨_, rfl⟩, sub_zero]

lemma baerOfNatDiv (G : Type) [AddCommGroup G]
    (h : ∀ (n : ℕ), n ≠ 0 → Function.Surjective (fun (x : G) => n • x)) : Module.Baer ℤ G := by
  classical
  let : DivisibleBy G ℕ :=
    { div := fun x n => if hn : n = 0 then 0 else (h n hn x).choose
      div_zero := fun x => by simp
      div_cancel := fun x hn => by simpa [hn] using (h _ hn x).choose_spec }
  let : DivisibleBy G ℤ := AddGroup.divisibleByIntOfDivisibleByNat G
  exact Module.Baer.of_divisible G

lemma qBaer : Module.Baer ℤ QModZ := by
  apply baerOfNatDiv
  intro n hn x
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk'_surjective (Int.castAddHom ℚ).range x
  use qToQModZ (q / n)
  change n • qToQModZ (q / n) = qToQModZ q
  rw [← map_nsmul, nsmul_eq_mul, mul_div_cancel₀]
  exact_mod_cast hn

lemma qHomDiv (G : Type) [AddCommGroup G] [IsAddTorsionFree G] (n : ℕ) (hn : n ≠ 0) :
    Function.Surjective (fun (f : G →+ QModZ) => n • f) := by
  intro f
  obtain ⟨g, hg⟩ := qBaer.extension_property_addMonoidHom (nsmulAddMonoidHom (α := G) n)
    (nsmul_right_injective hn) f
  refine ⟨g, AddMonoidHom.ext fun a => ?_⟩
  have hh := DFunLike.congr_fun hg a
  change g (n • a) = f a at hh
  exact (map_nsmul g n a).symm.trans hh

lemma rationalKillsFiniteOrder {G : Type} [AddCommGroup G]
    (g : G →+ ℚ) (x : G) (hx : IsOfFinAddOrder x) : g x = 0 := by
  obtain ⟨n,hn,e⟩ := hx.exists_nsmul_eq_zero
  apply nsmul_right_injective hn.ne'
  change n • g x = n • (0 : ℚ)
  rw [← map_nsmul, e, map_zero, smul_zero]

-- Restriction to torsion has divisible kernel.
lemma torsionRestriction (B : Type) [AddCommGroup B] :
    ∃ (q : Ext1Z B →+ (AddCommGroup.torsion B →+ QModZ)),
      Function.Surjective q ∧ Module.Baer ℤ q.ker := by
  let T := AddCommGroup.torsion B
  let r : (B →+ QModZ) →+ (T →+ QModZ) :=
    { toFun := fun f => f.comp T.subtype
      map_zero' := rfl
      map_add' := fun f g => rfl }
  have hr : (pushQModZ B).range ≤ r.ker := by
    rintro _ ⟨g, rfl⟩
    change r (pushQModZ B g) = 0
    apply AddMonoidHom.ext
    intro t
    change qToQModZ (g t) = 0
    rw [rationalKillsFiniteOrder g t t.property, map_zero]
  let q : Ext1Z B →+ (T →+ QModZ) := QuotientAddGroup.lift _ r hr
  have hq (f : B →+ QModZ) : q (QuotientAddGroup.mk f) = r f := rfl
  have hmk := QuotientAddGroup.mk'_surjective (pushQModZ B).range
  refine ⟨q, ?_, ?_⟩
  · intro a
    obtain ⟨f,hf⟩ := qBaer.extension_property_addMonoidHom T.subtype Subtype.val_injective a
    exact ⟨QuotientAddGroup.mk f, hf⟩
  · apply baerOfNatDiv
    intro n hn x
    obtain ⟨f,hf⟩ := hmk (x : Ext1Z B)
    have hz : r f = 0 := (hq f).symm.trans ((congrArg q hf).trans x.property)
    have hf0 : T ≤ f.ker := by
      intro t ht
      exact DFunLike.congr_fun hz (⟨t,ht⟩ : T)
    let v : (B ⧸ T) →+ QModZ := QuotientAddGroup.lift T f hf0
    obtain ⟨w,hw⟩ := qHomDiv (B ⧸ T) n hn v
    let g := w.comp (QuotientAddGroup.mk' T)
    have hg : r g = 0 := by
      apply AddMonoidHom.ext
      intro t
      change w (QuotientAddGroup.mk (t : B)) = 0
      rw [(QuotientAddGroup.eq_zero_iff _).2 t.property, map_zero]
    have hy : n • g = f := by
      apply AddMonoidHom.ext
      intro b
      exact DFunLike.congr_fun hw ((QuotientAddGroup.mk b) : B ⧸ T)
    refine ⟨⟨QuotientAddGroup.mk g, hg⟩, Subtype.ext ?_⟩
    change n • (QuotientAddGroup.mk g : Ext1Z B) = (x : Ext1Z B)
    rw [← hf]
    exact ((QuotientAddGroup.mk' (pushQModZ B).range).map_nsmul n g).symm.trans (congrArg _ hy)

lemma homFlat (A : Type) [AddCommGroup A] : Module.Flat ℤ (A →+ ℤ) := by
  let : IsAddTorsionFree (A →+ ℤ) := ⟨fun n hn f g he => AddMonoidHom.ext fun a =>
    nsmul_right_injective hn (DFunLike.congr_fun he a)⟩
  let : Module.IsTorsionFree ℤ (A →+ ℤ) := Module.isTorsionFree_int_iff_isAddTorsionFree.mpr inferInstance
  infer_instance

open scoped TensorProduct

-- A flat cokernel makes the inclusion injective after tensoring.
lemma extendChar {K M F T : Type} [AddCommGroup K] [AddCommGroup M] [AddCommGroup F] [AddCommGroup T]
    [Module.Flat ℤ F] (i : K →+ M) (p : M →+ F) (h : IsShortExact i p)
    (f : K →+ (T →+ QModZ)) : ∃ g : M →+ (T →+ QModZ), ∀ k, g (i k) = f k := by
  have he : Function.Exact i.toIntLinearMap p.toIntLinearMap := by
    intro m
    exact h.2.2 m
  let j := LinearMap.lTensor T i.toIntLinearMap
  have hj : Function.Injective j :=
    LinearMap.lTensor_injective_of_exact_of_flat p.toIntLinearMap h.2.1 i.toIntLinearMap h.1 he T
  let b : T →ₗ[ℤ] K →ₗ[ℤ] QModZ :=
    ({ toFun := fun k => (f k).toIntLinearMap
       map_zero' := by ext t; change f 0 t = 0; rw [map_zero]; rfl
       map_add' := fun k l => by ext t; change f (k+l) t = f k t + f l t; rw [map_add]; rfl
     } : K →+ (T →ₗ[ℤ] QModZ)).toIntLinearMap.flip
  obtain ⟨u, hu⟩ := qBaer.extension_property j hj (TensorProduct.lift b)
  let v := (TensorProduct.curry u).flip
  let g : M →+ (T →+ QModZ) :=
    { toFun := fun m => (v m).toAddMonoidHom
      map_zero' := by rw [map_zero]; rfl
      map_add' := fun m n => by rw [map_add]; rfl }
  refine ⟨g, fun k => AddMonoidHom.ext fun t => ?_⟩
  change u (t ⊗ₜ[ℤ] i k) = f k t
  exact DFunLike.congr_fun hu (t ⊗ₜ[ℤ] k)

lemma splitting (A B M : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup M]
    (i : Ext1Z B →+ M) (p : M →+ (A →+ ℤ)) (h : IsShortExact i p) :
    ∃ s : (A →+ ℤ) →+ M, ∀ x, p (s x) = x := by
  let : Module.Flat ℤ (A →+ ℤ) := homFlat A
  obtain ⟨q, hq, hD⟩ := torsionRestriction B
  let j := q.ker.subtype
  have hje : IsShortExact j q := by
    refine ⟨Subtype.val_injective, hq, fun x => ?_⟩
    exact ⟨fun hx => ⟨⟨x,hx⟩, rfl⟩, by rintro ⟨y,rfl⟩; exact y.property⟩
  obtain ⟨d, hd⟩ := hD.extension_property_addMonoidHom j hje.1 (AddMonoidHom.id _)
  obtain ⟨l, _, hl⟩ := sectionOfRetract j q hje d (fun x => DFunLike.congr_fun hd x)
  obtain ⟨g, hg⟩ := extendChar i p h q
  obtain ⟨d', hd'⟩ := hD.extension_property_addMonoidHom i h.1 d
  let r := l.comp g + j.comp d'
  have hr (k : Ext1Z B) : r (i k) = k := by
    change l (g (i k)) + j (d' (i k)) = k
    have he : d' (i k) = d k := DFunLike.congr_fun hd' k
    rw [hg, hl, he, sub_add_cancel]
  obtain ⟨s, hs, _⟩ := sectionOfRetract i p h r hr
  exact ⟨s, hs⟩

lemma qmk_zero (x : ℚ) : qToQModZ x = 0 ↔ ∃ z : ℤ, (z : ℚ) = x := by
  exact QuotientAddGroup.eq_zero_iff x

lemma buildExact (A B I : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup I]
    (h : AndersonDualLES A B I) :
    ∃ (ι : Ext1Z B →+ I) (π : I →+ (A →+ ℤ)),
      (∀ f, ι (QuotientAddGroup.mk f) = h.delta f) ∧
      (∀ x a, ((π x a : ℤ) : ℚ) = h.alpha x a) ∧ IsShortExact ι π := by
  classical
  have hz (x : I) (a : A) : ∃ z : ℤ, (z : ℚ) = h.alpha x a := by
    have hh := (h.exact_push (h.alpha x)).2 ⟨x, rfl⟩
    exact (qmk_zero _).1 (DFunLike.congr_fun hh a)
  choose z hz using hz
  let p (x : I) : A →+ ℤ :=
    { toFun := z x
      map_zero' := by exact_mod_cast (hz x 0).trans (map_zero _)
      map_add' := fun a b => by
        apply Int.cast_injective (α := ℚ)
        push_cast
        rw [hz, hz, hz, map_add] }
  have hp (x : I) (a : A) : ((p x a : ℤ) : ℚ) = h.alpha x a := hz x a
  let π : I →+ A →+ ℤ :=
    { toFun := p
      map_zero' := by
        apply AddMonoidHom.ext
        intro a
        change p 0 a = 0
        apply Int.cast_injective (α := ℚ)
        rw [hp, map_zero]
        rfl
      map_add' := fun x y => by
        apply AddMonoidHom.ext
        intro a
        change p (x + y) a = p x a + p y a
        apply Int.cast_injective (α := ℚ)
        push_cast
        rw [hp, hp, hp, map_add]
        rfl }
  let ι : Ext1Z B →+ I := QuotientAddGroup.lift _ h.delta (fun f hf => (h.exact_delta f).2 hf)
  have hi (f : B →+ QModZ) : ι (QuotientAddGroup.mk f) = h.delta f := rfl
  have hpi (x : I) (a : A) : ((π x a : ℤ) : ℚ) = h.alpha x a := hp x a
  have hmk := QuotientAddGroup.mk'_surjective (pushQModZ B).range
  refine ⟨ι, π, hi, hpi, ?_, ?_, ?_⟩
  · intro u v huv
    apply sub_eq_zero.mp
    have hu : ι (u - v) = 0 := by rw [map_sub, huv, sub_self]
    obtain ⟨f,hf⟩ := hmk (u - v)
    rw [← hf] at hu ⊢
    exact (QuotientAddGroup.eq_zero_iff f).2 ((h.exact_delta f).1 hu)
  · intro φ
    let g : A →+ ℚ := (Int.castAddHom ℚ).comp φ
    have hg : pushQModZ A g = 0 := by
      apply AddMonoidHom.ext
      intro a
      exact (qmk_zero _).2 ⟨φ a, rfl⟩
    obtain ⟨x, hx⟩ := (h.exact_push g).1 hg
    refine ⟨x, AddMonoidHom.ext fun a => ?_⟩
    apply Int.cast_injective (α := ℚ)
    exact (hpi x a).trans (DFunLike.congr_fun hx a)
  · intro x
    have hh : π x = 0 ↔ h.alpha x = 0 := by
      constructor
      · intro hx
        apply AddMonoidHom.ext
        intro a
        rw [← hpi, hx]
        rfl
      · intro hx
        apply AddMonoidHom.ext
        intro a
        apply Int.cast_injective (α := ℚ)
        rw [hpi, hx]
        rfl
    rw [hh, h.exact_alpha]
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨QuotientAddGroup.mk f, hi f⟩
    · rintro ⟨u, rfl⟩
      obtain ⟨f, rfl⟩ := hmk u
      exact ⟨f, (hi f).symm⟩

lemma ext_has_nonzero : ∃ t : Ext1Z QModZ, t ≠ 0 := by
  refine ⟨QuotientAddGroup.mk (AddMonoidHom.id QModZ), ?_⟩
  intro ht
  obtain ⟨g, hg⟩ := (QuotientAddGroup.eq_zero_iff _).1 ht
  let u := qToQModZ (1/2)
  have hu : (2 : ℕ) • u = 0 := by
    change (2 : ℕ) • qToQModZ (1/2) = 0
    rw [← map_nsmul]
    exact (qmk_zero _).2 ⟨1, by norm_num [two_nsmul]⟩
  have hgu : g u = 0 := rationalKillsFiniteOrder g u
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by omega, hu⟩)
  have hc := DFunLike.congr_fun hg u
  change qToQModZ (g u) = u at hc
  rw [hgu, map_zero] at hc
  obtain ⟨z, hz⟩ := (qmk_zero _).1 hc.symm
  have hzz : 2 * z = 1 := by exact_mod_cast (show (2 : ℚ) * (z : ℚ) = 1 by rw [hz]; norm_num)
  omega

lemma diag (K H : Type) [AddCommGroup K] [AddCommGroup H] :
    IsShortExact (AddMonoidHom.inl K H) (AddMonoidHom.snd K H) := by
  refine ⟨fun x y h => congrArg Prod.fst h, fun y => ⟨(0,y), rfl⟩, ?_⟩
  rintro ⟨x,y⟩
  change y = 0 ↔ ∃ z : K, (z, (0 : H)) = (x, y)
  constructor
  · rintro rfl
    exact ⟨x,rfl⟩
  · rintro ⟨z, hz⟩
    exact (congrArg Prod.snd hz).symm

end OMA.S_mo_319596

open OMA.S_mo_319596

theorem OMA.solution : type_of% @OMA.S_mo_319596.main := by
  refine ⟨?_, splitting, ?_⟩
  · intro A B I _ _ _ h
    obtain ⟨i,p,hi,hp,he⟩ := buildExact A B I h
    exact ⟨i,p,hi,hp,he,splitting A B I i p he⟩
  · obtain ⟨t, ht⟩ := ext_has_nonzero
    let K := Ext1Z QModZ
    let H := ℤ →+ ℤ
    let M := K × H
    let f : M →+ M :=
      { toFun := fun v => ((v.2 1) • t, 0)
        map_zero' := by
          change (((0 : H) 1) • t, (0 : H)) = ((0 : K), (0 : H))
          rw [AddMonoidHom.zero_apply, zero_zsmul]
        map_add' := fun x y => by
          change (((x.2 + y.2) 1) • t, (0 : H)) = (x.2 1 • t + y.2 1 • t, (0 : H) + 0)
          rw [AddMonoidHom.add_apply, add_zsmul, add_zero] }
    refine ⟨ℤ, QModZ, M, ℤ, QModZ, M, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance,
      AddMonoidHom.inl K H, AddMonoidHom.snd K H,
      AddMonoidHom.inl K H, AddMonoidHom.snd K H, 0, 0, f,
      diag K H, diag K H, ?_, ?_, ?_⟩
    · intro g
      have hg : g.comp (0 : QModZ →+ QModZ) = 0 := by ext b; simp
      rw [hg]
      change ((0 : ℤ) • t, (0 : H)) = ((↑(0 : QModZ →+ QModZ) : K), (0 : H))
      simp
    · intro x
      change 0 = x.2.comp (0 : ℤ →+ ℤ)
      exact AddMonoidHom.ext fun a => by simp
    · intro s₁ s₂ hs₁ hs₂
      refine ⟨AddMonoidHom.id ℤ, fun he => ht ?_⟩
      have hf := congrArg Prod.fst he
      change ((s₁ (AddMonoidHom.id ℤ)).2 1) • t = (s₂ ((AddMonoidHom.id ℤ).comp 0)).1 at hf
      have hs : (s₁ (AddMonoidHom.id ℤ)).2 = AddMonoidHom.id ℤ := hs₁ _
      have hc : (AddMonoidHom.id ℤ).comp (0 : ℤ →+ ℤ) = 0 := rfl
      rw [hs, hc, map_zero] at hf
      change (1 : ℤ) • t = 0 at hf
      simpa using hf