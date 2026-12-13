import OMAReductions.R_Erdos813_erdos_813_R1_H2_R1

/-! Specialization of Bučić and Sudakov, Large Independent Sets from Local
Considerations, Theorem 1.2. We count incidences in expanding subsets. -/
namespace SevenBound
open Finset
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n))
abbrev V (m : ℕ) := Finset (Fin m)
def Good (S : V n) := ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y
noncomputable def near (S X : V n) := S.filter fun y => ∃ x ∈ X, ¬ G.Adj x y

lemma core (S : V n) (d a : ℕ) (bound : ∀ X, Good G X → X.card ≤ a) :
    ∃ T : V n, T ⊆ S ∧ S.card ≤ T.card + d*a ∧
      ∀ X ⊆ T, Good G X → d*X.card ≤ (near G T X).card := by
  let F := S.powerset.filter fun X => Good G X ∧ (near G S X).card ≤ d*X.card
  have emp : ∅ ∈ F := by
    apply mem_filter.mpr
    simp [Good, near]
  obtain ⟨X,hX,mx⟩ := exists_max_image F card ⟨_,emp⟩
  obtain ⟨hx,gx,bx⟩ := mem_filter.mp hX
  let T := S \ near G S X
  have sub : T ⊆ S := sdiff_subset
  have cross (x) (h : x ∈ X) (y) (k : y ∈ T) : G.Adj x y := by
    by_contra bad
    exact (mem_sdiff.mp k).2 (mem_filter.mpr ⟨sub k,x,h,bad⟩)
  have eq := card_sdiff_add_card_eq_card (show near G S X ⊆ S from filter_subset _ _)
  refine ⟨T, sub, eq.ge.trans (Nat.add_le_add_left (bx.trans (Nat.mul_le_mul_left d (bound X gx))) _), ?_⟩
  intro Y hy gy
  by_contra! bad
  have dis : Disjoint X Y := disjoint_left.mpr fun z hz kz => (cross z hz z (hy kz)).ne rfl
  have inc : near G S (X ∪ Y) ⊆ near G S X ∪ near G T Y := by
    intro z hz
    obtain ⟨hs,w,hw,hn⟩ := mem_filter.mp hz
    by_cases h : z ∈ near G S X
    · exact mem_union_left _ h
    apply mem_union_right
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hs,h⟩,w,(mem_union.mp hw).resolve_left
      (fun k => h (mem_filter.mpr ⟨hs,w,k,hn⟩)),hn⟩
  have hu : X ∪ Y ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset (mem_powerset.mp hx) (hy.trans sub)), ?_, ?_⟩
    · intro x h y k ne
      rcases mem_union.mp h with h|h <;> rcases mem_union.mp k with k|k
      · exact gx x h y k ne
      · exact cross x h y (hy k)
      · exact (cross y k x (hy h)).symm
      · exact gy x h y k ne
    · rw [card_union_of_disjoint dis, mul_add]
      exact (card_le_card inc).trans ((card_union_le _ _).trans (Nat.add_le_add bx bad.le))
  have h := mx _ hu
  rw [card_union_of_disjoint dis] at h
  have : Y.card = 0 := by omega
  simp [this] at bad

def Seven := ∀ S : V n, S.card = 7 → ∃ u ∈ S, ∃ v ∈ S, ∃ w ∈ S,
      G.Adj u v ∧ G.Adj v w ∧ G.Adj u w
def Anti (A : V n) := ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y

lemma forbid (h : Seven G) (v : Fin n) (A B : V n)
    (a : A.card = 3) (b : B.card = 3) (p : Anti G A) (q : Anti G B)
    (i : v ∉ A) (j : v ∉ B) (k : Disjoint A B)
    (c : ∀ x ∈ A, ∀ y ∈ B, G.Adj v x → G.Adj v y → ¬ G.Adj x y) : False := by
  obtain ⟨x,hx,y,hy,z,hz,e,f,g⟩ := h (insert v (A ∪ B)) (by
    rw [card_insert_of_notMem (by simp [i,j]), card_union_of_disjoint k,a,b])
  simp only [mem_insert,mem_union] at hx hy hz
  have sym : ∀ r s, G.Adj r s → G.Adj s r := fun _ _ l => l.symm
  have nv : ¬ G.Adj v v := fun l => l.ne rfl
  unfold Anti at p q
  grind

lemma count (S T : V n) (F : Fin n → V n) (h : ∀ x ∈ S, F x ⊆ T) :
    ∑ x ∈ S, (F x).card = ∑ y ∈ T, (S.filter fun x => y ∈ F x).card := by
  calc
    _ = ∑ x ∈ S, ∑ y ∈ T, if y ∈ F x then 1 else (0 : ℕ) := by
      apply sum_congr rfl
      intro x hx
      simp [inter_eq_right.mpr (h x hx)]
    _ = _ := by rw [sum_comm]; simp [sum_boole]

lemma triple {x y z : Fin n} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (p : ¬ G.Adj x y) (q : ¬ G.Adj x z) (r : ¬ G.Adj y z) :
    ({x,y,z} : V n).card = 3 ∧ Anti G {x,y,z} := by
  refine ⟨by simp [xy,xz,yz], ?_⟩
  intro a ha b hb e
  simp only [mem_insert,mem_singleton] at ha hb
  have f := e.symm
  have ne := e.ne
  grind

variable {a : ℕ}
lemma cover (h : Seven G) (bound : ∀ X, Good G X → X.card ≤ a) (v : Fin n) :
    ∃ B : V n, v ∈ B ∧ B.card ≤ 3*a+1 ∧
      ∀ A : V n, A.card = 3 → Anti G A → Disjoint A B →
        ∀ x ∈ A, (∀ y ∈ A, G.Adj v y → y = x) → False := by
  let P := fun (B X : V n) => v ∈ B ∧ B.card ≤ 3*X.card+1 ∧ Good G X ∧
    ∀ x ∈ X, ∃ A : V n, A ⊆ B ∧ A.card = 3 ∧ Anti G A ∧ v ∉ A ∧
      x ∈ A ∧ ∀ y ∈ A, G.Adj v y → y = x
  let F := (univ : Finset (V n)).filter fun X => ∃ B, P B X
  have emp : ∅ ∈ F := mem_filter.mpr ⟨mem_univ _,{v},by simp [P,Good]⟩
  obtain ⟨X,hX,mx⟩ := exists_max_image F card ⟨_,emp⟩
  obtain ⟨_,B,hv,hb,g,w⟩ := mem_filter.mp hX
  refine ⟨B,hv,by have := bound X g; omega,?_⟩
  intro A ca pa dis x hx ux
  have va := disjoint_left.mp dis
  have out : v ∉ A := fun l => va l hv
  have sub : X ⊆ B := by
    intro z hz
    obtain ⟨D,s,_,_,_,k,_⟩ := w z hz
    exact s k
  have e (z) (hz : z ∈ X) : G.Adj x z := by
    obtain ⟨D,s,c,p,i,_,u⟩ := w z hz
    by_contra bad
    apply forbid G h v A D ca c pa p out i (Disjoint.mono_right s dis)
    intro l hl m hm el em
    rwa [ux l hl el,u m hm em]
  have nx : x ∉ X := fun k => va hx (sub k)
  have big : insert x X ∈ F := by
    refine mem_filter.mpr ⟨mem_univ _, A ∪ B,mem_union_right _ hv,?_,?_,?_⟩
    · rw [card_insert_of_notMem nx]
      have := card_union_le A B
      omega
    · intro l hl m hm ne
      rcases mem_insert.mp hl with rfl|hlx <;> rcases mem_insert.mp hm with rfl|hmx
      · contradiction
      · exact e _ hmx
      · exact (e _ hlx).symm
      · exact g _ hlx _ hmx ne
    · intro z hz
      rcases mem_insert.mp hz with rfl|hz
      · exact ⟨A,subset_union_left,ca,pa,out,hx,ux⟩
      obtain ⟨D,s,t⟩ := w z hz
      exact ⟨D,s.trans subset_union_right,t⟩
  have := mx _ big
  rw [card_insert_of_notMem nx] at this
  omega

noncomputable def N (S : V n) (x : Fin n) := S.filter fun y => y ≠ x ∧ ¬ G.Adj x y

lemma deg {S : V n} {x : Fin n} {d : ℕ}
    (expan : ∀ X ⊆ S, Good G X → d*X.card ≤ (near G S X).card) (hx : x ∈ S) :
    d ≤ (N G S x).card + 1 := by
  have l := expan {x} (singleton_subset_iff.mpr hx) (by simp [Good])
  rw [card_singleton,mul_one] at l
  refine l.trans ((card_le_card ?_).trans (card_insert_le x (N G S x)))
  intro y hy
  simp only [near,N,mem_filter,mem_singleton,mem_insert] at *
  grind

lemma pair {S : V n} (bad : ¬ Good G S) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬ G.Adj x y := by
  unfold Good at bad
  push Not at bad
  exact bad

lemma common (h : Seven G) (bound : ∀ X, Good G X → X.card ≤ a)
    (U : V n) (hne : U.Nonempty) (large : ∀ x ∈ U, 2*a+10 ≤ (N G U x).card)
    (v s : Fin n) (vs : v ≠ s) (e : ¬ G.Adj v s) :
    Good G (N G (N G univ v) s) := by
  by_contra bad
  obtain ⟨x,hx,y,hy,xy,p⟩ := pair G bad
  simp only [N,mem_filter,mem_univ,true_and] at hx hy
  obtain ⟨ca,pa⟩ := triple G hx.2.1.symm hy.2.1.symm xy hx.2.2 hy.2.2 p
  have i : v ∉ ({s,x,y} : V n) := by simp; grind

  let W : V n := {v,s,x,y}
  have cw : W.card = 4 := by rw [show W = insert v {s,x,y} from rfl,card_insert_of_notMem i,ca]
  obtain ⟨u,hu⟩ := hne
  have pick (z) (hz : z ∈ U) : a < (N G U z \ W).card := by
    have : (N G U z).card ≤ (N G U z \ W).card + W.card := card_le_card_sdiff_add_card
    have := large z hz
    omega
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (N G U u \ W).card by have := pick u hu; omega)
  obtain ⟨hz,zw⟩ := mem_sdiff.mp hz
  have l := pick z (mem_filter.mp hz).1
  obtain ⟨r,hr,t,ht,rt,f⟩ := pair G (fun g => (bound _ g).not_gt l)
  obtain ⟨hr,rw'⟩ := mem_sdiff.mp hr
  obtain ⟨ht,tw⟩ := mem_sdiff.mp ht
  obtain ⟨_,rz,b⟩ := mem_filter.mp hr
  obtain ⟨_,tz,c⟩ := mem_filter.mp ht
  obtain ⟨cb,pb⟩ := triple G rz.symm tz.symm rt b c f
  simp only [W,mem_insert,mem_singleton] at zw rw' tw
  apply forbid G h v _ _ ca cb pa pb i
  · simp; grind
  · simp only [disjoint_left,mem_insert,mem_singleton]; grind
  · simp only [mem_insert,mem_singleton]; grind

lemma incidence (h : Seven G) (bound : ∀ X, Good G X → X.card ≤ a)
    (ha : 1 ≤ a) (d : ℕ) (hd : 2 ≤ d) (sq : 4*a < d*d)
    (U : V n) (hne : U.Nonempty) (large : ∀ x ∈ U, 12*d*a ≤ (N G U x).card) :
    False := by
  have da : 2*a ≤ d*a := Nat.mul_le_mul_right _ hd
  have co := common G h bound U hne (fun x hx => by
    have l := large x hx
    rw [mul_assoc] at l
    omega)
  choose T sub size ex using fun s => core G (N G U s) (3*d) a bound
  let S := fun v => U.filter fun s => v ∈ T s
  obtain ⟨v,hv,mx⟩ := exists_max_image U (fun v => (S v).card) hne
  have many : 9*d*a ≤ (S v).card := by
    apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr hne)
    calc
      _ = ∑ _s ∈ U, 9*d*a := by simp
      _ ≤ ∑ s ∈ U, (T s).card := by
        apply sum_le_sum
        intro s hs
        have l := large s hs
        have m := size s
        rw [mul_assoc] at l m ⊢
        omega
      _ = ∑ y ∈ U, (S y).card := count U U T (fun x _ => (sub x).trans (filter_subset _ _))
      _ ≤ ∑ _y ∈ U, (S v).card := sum_le_sum mx
      _ = _ := by simp
  obtain ⟨B,vb,cb,stop⟩ := cover G h bound v
  let L := S v \ B
  have cl : d*a ≤ L.card := by
    have l : (S v).card ≤ L.card + B.card := card_le_card_sdiff_add_card
    rw [mul_assoc] at many
    omega
  let F := fun s => N G (T s) v ∩ B
  have info (s) (hs : s ∈ L) : v ∈ T s ∧ v ≠ s ∧ ¬ G.Adj s v ∧ s ∉ B := by
    obtain ⟨k,l⟩ := mem_sdiff.mp hs
    have m := (mem_filter.mp k).2
    exact ⟨m,(mem_filter.mp (sub s m)).2.1,(mem_filter.mp (sub s m)).2.2,l⟩
  have low (s) (hs : s ∈ L) : d ≤ (F s).card := by
    obtain ⟨vt,vs,sv,sb⟩ := info s hs
    let X := N G (T s) v \ B
    have gx : Good G X := by
      apply fun (inc : X ⊆ N G (N G univ v) s) x hx y hy =>
        co v s vs (fun e => sv e.symm) x (inc hx) y (inc hy)
      intro x hx
      obtain ⟨xt,k⟩ := mem_filter.mp (mem_sdiff.mp hx).1
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,k⟩,(mem_filter.mp (sub s xt)).2⟩
    have small : near G (T s) X ⊆ B ∪ X := by
      intro y hy
      by_contra bad
      simp only [mem_union,not_or] at bad
      obtain ⟨yt,x,hx,p⟩ := mem_filter.mp hy
      obtain ⟨xv,xb⟩ := mem_sdiff.mp hx
      obtain ⟨xt,_,e⟩ := mem_filter.mp xv
      obtain ⟨_,xs,f⟩ := mem_filter.mp (sub s xt)
      obtain ⟨_,ys,g⟩ := mem_filter.mp (sub s yt)
      obtain ⟨ca,pa⟩ := triple G xs.symm ys.symm (fun eq => bad.2 (eq ▸ hx)) f g p
      apply stop _ ca pa _ y (by simp)
      · simp only [mem_insert,mem_singleton]
        have ne : ¬ G.Adj v s := fun l => sv l.symm
        grind
      · simp [sb,xb,bad.1]
    have b := (ex s X (sdiff_subset.trans (filter_subset _ _)) gx).trans
      ((card_le_card small).trans (card_union_le _ _))
    have dx : X.card < d := by
      by_contra! le
      have k := Nat.mul_le_mul le le
      have j := Nat.mul_le_mul_right X.card hd
      have k' := Nat.mul_le_mul_left d le
      rw [mul_assoc] at b
      omega
    have k := deg G (ex s) vt
    have m := card_inter_add_card_sdiff (N G (T s) v) B
    unfold F
    unfold X at dx
    omega
  have high (y) (_ : y ∈ B) : (L.filter fun s => y ∈ F s).card ≤ a := by
    apply bound
    intro s hs t ht ne
    obtain ⟨hs',ys⟩ := mem_filter.mp hs
    obtain ⟨ht',yt⟩ := mem_filter.mp ht
    obtain ⟨yst,yv,e⟩ := mem_filter.mp (mem_inter.mp ys).1
    obtain ⟨ytt,_,_⟩ := mem_filter.mp (mem_inter.mp yt).1
    have inc (r) (hr : r ∈ L) (yr : y ∈ T r) : r ∈ N G (N G univ v) y := by
      obtain ⟨_,vr,rv,_⟩ := info r hr
      obtain ⟨_,k,l⟩ := mem_filter.mp (sub r yr)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,vr.symm,fun z => rv z.symm⟩,
        k.symm,fun z => l z.symm⟩
    exact co v y yv.symm e s (inc s hs' yst) t (inc t ht' ytt) ne
  have l : L.card*d ≤ B.card*a := calc
    _ = ∑ _s ∈ L, d := by simp
    _ ≤ ∑ s ∈ L, (F s).card := sum_le_sum low
    _ = _ := count L B F (fun _ _ => inter_subset_right)
    _ ≤ ∑ _y ∈ B, a := sum_le_sum high
    _ = _ := by simp
  have k := (Nat.mul_le_mul_right d cl).trans l
  rw [mul_right_comm] at k
  exact (Nat.not_lt_of_ge (Nat.le_of_mul_le_mul_right k ha)) (by omega)

lemma estimate (h : Seven G) (bound : ∀ X, Good G X → X.card ≤ a)
    (ha : 1 ≤ a) : n^2 ≤ 2704*a^5 := by
  let r := Nat.sqrt (4*a)
  let d := r+2
  have sq : 4*a < d*d := (Nat.lt_succ_sqrt _).trans_le
    (Nat.mul_le_mul (by change r+1 ≤ r+2; omega) (by change r+1 ≤ r+2; omega))
  have up : d*d ≤ 16*a := by
    have k : r*r ≤ 4*a := Nat.sqrt_le _
    unfold d
    nlinarith [sq_nonneg ((r : ℤ) - 2), show 4*r ≤ r*r+4 by
      rcases le_total r 2 with l|l <;> nlinarith]
  obtain ⟨U,_,size,ex⟩ := core G univ (12*d*a+1) a bound
  have empty : U = ∅ := by
    by_contra bad
    apply incidence G h bound ha d (by unfold d; omega) sq U (nonempty_iff_ne_empty.mpr bad)
    intro x hx
    have := deg G ex hx
    omega
  rw [empty,card_empty,card_univ,Fintype.card_fin,zero_add] at size
  have l : 1 ≤ d*a := Nat.mul_pos (by unfold d; omega) ha
  have k : n ≤ 13*d*a*a := size.trans (Nat.mul_le_mul_right a (by
    rw [mul_assoc,mul_assoc]; omega))
  calc
    _ ≤ (13*d*a*a)^2 := Nat.pow_le_pow_left k _
    _ = 169*(d*d)*a^4 := by ring
    _ ≤ 169*(16*a)*a^4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ up)
    _ = _ := by ring

end SevenBound

open SevenBound Finset in
theorem OMA.solution : OMA.R_Erdos813_erdos_813_R1_H2_R1.H1 := by
  classical
  refine ⟨2704^8,?_⟩
  intro n hn G h
  have pos : 0 < n := lt_of_lt_of_le (by decide) hn
  let x : Fin n := ⟨0,pos⟩
  let F := (univ : Finset (V n)).filter (Good G)
  have single : {x} ∈ F := mem_filter.mpr ⟨mem_univ _,by simp [Good]⟩
  obtain ⟨C,hc,mx⟩ := exists_max_image F card ⟨_,single⟩
  refine ⟨C,(mem_filter.mp hc).2,?_⟩
  have l := estimate G h (a := C.card)
    (fun X g => mx X (mem_filter.mpr ⟨mem_univ _,g⟩)) (by simpa using mx _ single)
  have k : n*(n^3)^5 ≤ n*(C.card^8)^5 := calc
    _ = (n^2)^8 := by ring
    _ ≤ (2704*C.card^5)^8 := Nat.pow_le_pow_left l _
    _ = 2704^8*(C.card^8)^5 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hn
  exact le_of_pow_le_pow_left₀ (by decide : (5 : ℕ) ≠ 0) (by positivity)
    (Nat.le_of_mul_le_mul_left k pos)
