import OMAReductions.R_Erdos490_erdos_490_variants_limit_R1_H2_R1

/-! Finite compression by maximal truncated fibres. -/
open Finset
namespace Compression490

def Small (Y u : ℕ) := ∀ p : ℕ, p.Prime → p ∣ u → p < Y
def Large (Y x : ℕ) := ∀ p : ℕ, p.Prime → p ∣ x → Y ≤ p

lemma splitSmall (Y u : ℕ) (hu : 0 < u) :
    ∃ v x : ℕ, 0 < v ∧ v ≤ u ∧ Small Y v ∧ Large Y x ∧ u = v*x := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    by_cases h : Small Y u
    · exact ⟨u,1,hu,le_rfl,h,fun p hp hd => (hp.not_dvd_one hd).elim, by simp⟩
    unfold Small at h
    push Not at h
    obtain ⟨p,hp,hd,hy⟩ := h
    obtain ⟨v,x,hv,hle,hs,hl,he⟩ := ih (u/p) (Nat.div_lt_self hu hp.one_lt)
      (Nat.div_pos (Nat.le_of_dvd hu hd) hp.pos)
    refine ⟨v,x*p,hv,hle.trans (Nat.div_le_self ..),hs,?_,?_⟩
    · intro q hq dq
      rcases hq.dvd_mul.mp dq with d|d
      · exact hl q hq d
      · rwa [(Nat.dvd_prime hp |>.mp d).resolve_left hq.ne_one]
    · rw [← mul_assoc, ← he, Nat.div_mul_cancel hd]

def cut (S : Finset ℕ) (t : ℕ) := S.filter (· ≤ t)

lemma step (S : Finset ℕ) (t : ℕ) :
    cut S t ⊆ cut S (t+1) ∧ cut S (t+1) ⊆ insert (t+1) (cut S t) := by
  simp only [cut, subset_iff, mem_filter, mem_insert]
  grind

lemma profile (K n : ℕ) (F : ℕ → Finset ℕ) (hf : ∀ i, F i ⊆ Icc 1 K) :
    ∃ U ⊆ Icc 1 K, ∀ t : ℕ, ∃ i ∈ Icc 1 (n+1),
      (cut U t).card = (cut (F i) t).card ∧
      ∀ j ∈ Icc 1 (n+1), (cut (F j) t).card ≤ (cut U t).card := by
  let T := Icc 1 (n+1)
  have ht : T.Nonempty := ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  choose i hi hm using fun t : ℕ => exists_max_image T (fun j => (cut (F j) t).card) ht
  let g := fun t => (cut (F (i t)) t).card
  let U := (Icc 1 K).filter fun x => g (x-1) < g x
  have eq (t : ℕ) : (cut U t).card = g t := by
    induction t with
    | zero =>
      have z (S : Finset ℕ) (h : S ⊆ Icc 1 K) : cut S 0 = ∅ := by
        apply eq_empty_of_forall_notMem
        intro x hx
        obtain ⟨hx,hl⟩ := mem_filter.mp hx
        have := (mem_Icc.mp (h hx)).1
        omega
      rw [z U (filter_subset ..)]
      simp [g,z _ (hf _)]
    | succ t ih =>
      have lo : g t ≤ g (t+1) :=
        (card_le_card (step _ t).1).trans (hm (t+1) _ (hi t))
      let S := F (i (t+1))
      have bound : (cut S t).card ≤ g t := hm t _ (hi _)
      have up : g (t+1) ≤ g t + 1 :=
        (card_le_card (step S t).2).trans ((card_insert_le ..).trans (Nat.add_le_add_right bound 1))
      by_cases h : g t < g (t+1)
      · have mem : t+1 ∈ S := by
          by_contra hn
          have sub : cut S (t+1) ⊆ cut S t := by
            simp only [cut,subset_iff,mem_filter]
            grind
          exact h.not_ge ((card_le_card sub).trans bound)
        have add : t+1 ∈ U := mem_filter.mpr ⟨hf _ mem,by simpa using h⟩
        have e : cut U (t+1) = insert (t+1) (cut U t) := by
          ext
          simp only [cut,mem_filter,mem_insert]
          grind
        rw [e,card_insert_of_notMem (by simp [cut]),ih]
        omega
      · have hn : t+1 ∉ U := by simp [U,h]
        have e : cut U (t+1) = cut U t := by
          ext
          simp only [cut,mem_filter]
          grind
        rw [e,ih]
        omega
  refine ⟨U,filter_subset ..,fun t => ⟨i t,hi t,eq t,?_⟩⟩
  rw [eq]
  exact hm t

def good (Y m : ℕ) (P : ℕ → Bool) :=
  (Icc 1 m).filter fun x => ∀ p ∈ x.primeFactors, Y ≤ p ∧ P p = true

def cnt (Y m : ℕ) (U : Finset ℕ) (P : ℕ → Bool) :=
  ∑ u ∈ U, (good Y (m/u) P).card

variable {Y K n m x u : ℕ} {P : ℕ → Bool}

lemma info (hx : x ∈ good Y m P) :
    0 < x ∧ x ≤ m ∧ ∀ p : ℕ, p.Prime → p ∣ x → Y ≤ p ∧ P p = true := by
  obtain ⟨h,hp⟩ := mem_filter.mp hx
  obtain ⟨a,b⟩ := mem_Icc.mp h
  exact ⟨a,b,fun p pr d => hp p (Nat.mem_primeFactors.mpr ⟨pr,d,by omega⟩)⟩

lemma swap (U : Finset ℕ) (hu : U ⊆ Icc 1 K) :
    cnt Y m U P = ∑ x ∈ good Y m P, (cut U (m/x)).card := by
  unfold cnt
  have e (u : ℕ) (h : u ∈ U) :
      good Y (m/u) P = (good Y m P).filter (fun x => u ≤ m/x) := by
    have a := (mem_Icc.mp (hu h)).1
    ext x
    simp only [good,mem_filter,mem_Icc]
    by_cases b : 0 < x
    · have d := Nat.div_le_self m u
      have equiv : x ≤ m/u ↔ u ≤ m/x := by
        rw [Nat.le_div_iff_mul_le (show 0 < u from a),Nat.le_div_iff_mul_le b,mul_comm]
      exact ⟨fun ⟨⟨l,r⟩,s⟩ => ⟨⟨⟨l,r.trans d⟩,s⟩,equiv.mp r⟩, fun ⟨⟨⟨l,_⟩,s⟩,r⟩ => ⟨⟨l,equiv.mpr r⟩,s⟩⟩
    · omega
  simp_rw [cut,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro u h
  rw [e u h,card_filter]

noncomputable def fam (Y K : ℕ) (A : Finset ℕ) (x : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 K).filter fun u => Small Y u ∧ u*x ∈ A

def pool (Y m : ℕ) (P : ℕ → Bool) (D : ℕ → Finset ℕ) :=
  (good Y m P).biUnion fun x => (D x).image (· * x)

lemma cop (hx : x ∈ good Y m P) (h : Small Y u) : x.Coprime u :=
  Nat.coprime_of_dvd fun p hp d e => (h p hp e).not_ge ((info hx).2.2 p hp d).1

lemma unique {z v : ℕ} (hx : x ∈ good Y m P) (hz : z ∈ good Y m P)
    (hu : Small Y u) (hv : Small Y v) (e : u*x = v*z) : x = z := by
  apply Nat.dvd_antisymm
  · exact (cop hx hv).dvd_of_dvd_mul_left (e ▸ (dvd_mul_left x u) : x ∣ v*z)
  · apply (cop hz hu).dvd_of_dvd_mul_left
    rw [e]
    exact dvd_mul_left .. 

lemma size (D : ℕ → Finset ℕ) (hd : ∀ x, ∀ u ∈ D x, Small Y u) :
    (pool Y m P D).card = ∑ x ∈ good Y m P, (D x).card := by
  unfold pool
  rw [card_biUnion]
  · apply sum_congr rfl
    intro x hx
    exact card_image_of_injective _ (fun _ _ e => Nat.eq_of_mul_eq_mul_right (info hx).1 e)
  · intro x hx z hz ne
    apply disjoint_left.mpr
    intro w hw hw'
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
    obtain ⟨v,hv,e⟩ := mem_image.mp hw'
    exact ne (unique hx hz (hd _ _ hu) (hd _ _ hv) e.symm)

lemma side (A : Finset ℕ) (ha : A ⊆ Icc 1 n)
    (hs : ∀ z ∈ A, ∃ u : ℕ, u ≤ K ∧ u ∣ z ∧ Large Y (z/u))
    (hc : ∀ z ∈ A, ∀ p : ℕ, p.Prime → Y ≤ p → p ∣ z → P p = true) :
    ∃ U ⊆ Icc 1 K, A.card ≤ cnt Y n U P ∧
      ∀ (m : ℕ) (Q : ℕ → Bool), ∃ (a : Finset ℕ) (i : ℕ → ℕ),
        a ⊆ Icc 1 m ∧ cnt Y m U Q ≤ a.card ∧
        ∀ w ∈ a, ∃ x ∈ good Y m Q, ∃ u : ℕ, Small Y u ∧ u*i x ∈ A ∧ u*x = w := by
  classical
  let F := fam Y K A
  have hf (x : ℕ) : F x ⊆ Icc 1 K := filter_subset ..
  have spec (x u : ℕ) (h : u ∈ F x) : Small Y u ∧ u*x ∈ A := (mem_filter.mp h).2
  obtain ⟨U,hu,h⟩ := profile K n F hf
  choose i hi he hm using h
  refine ⟨U,hu,?_,?_⟩
  · let D := fun x => cut (F x) (n/x)
    have sub : A ⊆ pool Y n P D := by
      intro z hz
      obtain ⟨zp,zn⟩ := mem_Icc.mp (ha hz)
      obtain ⟨u,hk,hd,hl⟩ := hs z hz
      obtain ⟨v,r,vp,vu,sv,lr,ev⟩ := splitSmall Y u (Nat.pos_of_dvd_of_pos hd zp)
      let x := r*(z/u)
      have e : v*x = z := by unfold x; rw [← mul_assoc,← ev,Nat.mul_div_cancel' hd]
      have xp : 0 < x := Nat.pos_of_dvd_of_pos (show x ∣ z by rw [← e]; exact dvd_mul_left ..) zp
      have xn : x ≤ n := (Nat.le_of_dvd zp (show x ∣ z by rw [← e]; exact dvd_mul_left ..)).trans zn
      apply mem_biUnion.mpr
      refine ⟨x,mem_filter.mpr ⟨mem_Icc.mpr ⟨xp,xn⟩,?_⟩,mem_image.mpr ⟨v,?_,e⟩⟩
      · intro p hp
        obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hp
        have y : Y ≤ p := (pr.dvd_mul.mp d).elim (lr p pr) (hl p pr)
        exact ⟨y,hc z hz p pr y (e ▸ dvd_mul_of_dvd_right d v)⟩
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨vp,vu.trans hk⟩,sv,e.symm ▸ hz⟩,
          (Nat.le_div_iff_mul_le xp).mpr (e.le.trans zn)⟩
    apply (card_le_card sub).trans
    rw [size D (fun x u h => (spec x u (mem_filter.mp h).1).1),swap U hu]
    apply sum_le_sum
    intro x hx
    exact hm _ x (mem_Icc.mpr ⟨(info hx).1,(info hx).2.1.trans (Nat.le_succ _)⟩)
  · intro m Q
    let j := fun x => i (m/x)
    let D := fun x => cut (F (j x)) (m/x)
    refine ⟨pool Y m Q D,j,?_,?_,?_⟩
    · intro w hw
      obtain ⟨x,hx,hw⟩ := mem_biUnion.mp hw
      obtain ⟨u,h,rfl⟩ := mem_image.mp hw
      obtain ⟨h,b⟩ := mem_filter.mp h
      have xp := (info hx).1
      exact mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp (hf _ h)).1 xp,(Nat.le_div_iff_mul_le xp).mp b⟩
    · rw [size D (fun x u h => (spec _ u (mem_filter.mp h).1).1),swap U hu]
      exact sum_le_sum fun x _ => (he (m/x)).le
    · intro w hw
      obtain ⟨x,hx,hw⟩ := mem_biUnion.mp hw
      obtain ⟨u,h,rfl⟩ := mem_image.mp hw
      have s := spec (j x) u (mem_filter.mp h).1
      exact ⟨x,hx,u,s.1,s.2,rfl⟩

lemma recover {R : ℕ → Bool} (diff : ∀ p, P p = true → R p = true → False)
    {y z w v a b : ℕ} (hx : x ∈ good Y m P) (hz : z ∈ good Y m P)
    (hy : y ∈ good Y m R) (hw : w ∈ good Y m R)
    (hu : Small Y u) (hv : Small Y v) (ha : Small Y a) (hb : Small Y b)
    (e : u*x*(v*y) = a*z*(b*w)) : x = z := by
  have aux {i j k l r : ℕ} (hi : i ∈ good Y m P) (hj : j ∈ good Y m R)
      (hk : Small Y k) (hl : Small Y l) (d : i ∣ k*r*(l*j)) : i ∣ r := by
    have c : i.Coprime j := Nat.coprime_of_dvd fun p hp di dj =>
      diff p ((info hi).2.2 p hp di).2 ((info hj).2.2 p hp dj).2
    exact (cop hi hk).dvd_of_dvd_mul_left (((cop hi hl).mul_right c).dvd_of_dvd_mul_right d)
  apply Nat.dvd_antisymm
  · apply aux hx hw ha hb
    rw [← e]
    exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  · apply aux hz hy hu hv
    rw [e]
    exact dvd_mul_of_dvd_left (dvd_mul_left ..) _

end Compression490

open Compression490

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos490_erdos_490_variants_limit_R1_H2_R1.H1 := by
  classical
  unfold OMA.R_Erdos490_erdos_490_variants_limit_R1_H2_R1.H1
  dsimp only
  rintro Y K n A B ⟨ha,hb,inj⟩ ⟨sep,hs⟩
  let P := fun p : ℕ => decide (∃ a ∈ A, p ∣ a)
  obtain ⟨U,hu,ca,ba⟩ := side (Y := Y) (K := K) (P := P) A ha
    (fun z h => hs z (mem_union_left _ h))
    (fun z h p _ _ d => decide_eq_true ⟨z,h,d⟩)
  have cb' (z : ℕ) (h : z ∈ B) (p : ℕ) (hp : p.Prime) (y : Y ≤ p) (d : p ∣ z) :
      (!P p) = true := by
    have hn : ¬ ∃ a ∈ A, p ∣ a := by
      rintro ⟨a,ha',da⟩
      exact sep a ha' z h p hp y da d
    simp [P,hn]
  obtain ⟨V,hv,cb,bb⟩ := side (Y := Y) (K := K) (P := fun p => !P p) B hb
    (fun z h => hs z (mem_union_right _ h)) cb'
  refine ⟨U,V,hu,hv,⟨P,ca,cb⟩,?_⟩
  intro m Q
  obtain ⟨a,i,sa,da,fa⟩ := ba m Q
  obtain ⟨b,j,sb,db,fb⟩ := bb m (fun p => !Q p)
  refine ⟨a,b,⟨sa,sb,?_⟩,da,db⟩
  intro r hr s hs' t ht w hw
  obtain ⟨x,hx,u,su,au,rfl⟩ := fa r hr
  obtain ⟨y,hy,v,sv,bv,rfl⟩ := fb s hs'
  obtain ⟨z,hz,c,sc,ac,rfl⟩ := fa t ht
  obtain ⟨l,hl,d,sd,bd,rfl⟩ := fb w hw
  intro e
  have ex := recover (fun p => by simp) hx hz hy hl su sv sc sd e
  have ey := recover (fun p => by simp) hy hl hx hz sv su sd sc
    (show v*y*(u*x) = d*l*(c*z) by rw [mul_comm (v*y),e,mul_comm (d*l)])
  subst z
  subst l
  have eq : u*v = c*d := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (info hx).1 (info hy).1)
    calc
      _ = u*x*(v*y) := by ac_rfl
      _ = _ := e
      _ = _ := by ac_rfl
  have orig : u*i x*(v*j y) = c*i x*(d*j y) := by
    rw [mul_mul_mul_comm u,eq,mul_mul_mul_comm c]
  obtain ⟨ea,eb⟩ := inj _ au _ bv _ ac _ bd orig
  have ip := Nat.pos_of_dvd_of_pos (dvd_mul_left (i x) u) (mem_Icc.mp (ha au)).1
  have jp := Nat.pos_of_dvd_of_pos (dvd_mul_left (j y) v) (mem_Icc.mp (hb bv)).1
  rw [Nat.eq_of_mul_eq_mul_right ip ea,Nat.eq_of_mul_eq_mul_right jp eb]
  exact ⟨rfl,rfl⟩
