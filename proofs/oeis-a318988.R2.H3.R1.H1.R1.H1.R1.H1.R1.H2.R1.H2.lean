import OMAReductions.R_oeis_a318988_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

-- Credit: @AvPrince26

namespace Larch

structure State where
  a : Int
  p : Int
  c : Int
  r : Int
  t : Int
  e : Int

def start (D : Int) : State := ⟨2,-1,(D-1)/2,0,1,1⟩

def digit (n : Int) (z : State) := (n+z.p)/z.a

def advance (n : Int) (z : State) : State :=
  let d := digit n z
  ⟨z.c+2*z.p*d-z.a*d^2, z.a*d-z.p,z.a,z.r*d+z.t,z.r,-z.e⟩

def valid (D n m s : Int) (z : State) : Prop :=
  let d := digit n z
  0 < z.a ∧ z.p ≤ n ∧ z.p^2 + z.a*z.c = D ∧ 0 < d ∧
  z.a*d ≤ n+z.p ∧ n+z.p < z.a*(d+1) ∧ (z.e*z.a = s*m → z.p%m ≠ 0)

instance (D n m s : Int) (z : State) : Decidable (valid D n m s z) := by
  unfold valid
  infer_instance

def scan (D n m s W : Int) (z : State) : Nat → Bool
  | 0 => decide (W < z.r)
  | j+1 => decide (valid D n m s z) && scan D n m s W (advance n z) j

end Larch

namespace HazelLite

structure Form where
  F : Int
  p : Int
  C : Int

structure Mat where
  a : Int
  b : Int
  c : Int
  d : Int

def det (U : Mat) : Int := U.a*U.d-U.b*U.c
def one : Mat := ⟨1,0,0,1⟩
def front (k : Int) (V : Mat) : Mat := ⟨k*V.a+V.c,k*V.b+V.d,V.a,V.b⟩
def peel (k : Int) (U : Mat) : Mat := ⟨U.c,U.d,U.a-k*U.c,U.b-k*U.d⟩
def weight (U : Mat) : Nat := (U.a+U.b+U.c+U.d).toNat
def digit (n : Int) (z : Form) := (n+z.p)/z.F
def move (z : Form) (k : Int) : Form := ⟨z.C+2*z.p*k-z.F*k^2,z.F*k-z.p,z.F⟩
def step (n : Int) (z : Form) : Form := move z (digit n z)
def form (z : Form) (x y : Int) := z.F*x^2-2*z.p*x*y-z.C*y^2
def cross (z : Form) (U : Mat) := z.F*U.a*U.b-z.p*(U.a*U.d+U.b*U.c)-z.C*U.c*U.d

def pass (D n : Int) (z y : Form) (U : Mat) : Bool :=
  decide (
    (0 < z.F ∧ 0 < z.C ∧ n - z.F < z.p ∧ z.F ≤ n + z.p ∧
      z.p ≤ n ∧ z.p ^ 2 + z.F * z.C = D) ∧
    (0 < y.F ∧ 0 < y.C ∧ n - y.F < y.p ∧ y.F ≤ n + y.p ∧
      y.p ≤ n ∧ y.p ^ 2 + y.F * y.C = D) ∧
    0 ≤ U.a ∧ 0 ≤ U.b ∧ 0 < U.c ∧ 0 ≤ U.d ∧
    (det U = 1 ∨ det U = -1) ∧
    form z U.a U.c = det U * y.F ∧
    form z U.b U.d = -(det U) * y.C ∧
    cross z U = -(det U) * y.p)

structure Mask where
  p : Nat
  q : Nat
  u : Nat
  v : Nat

def mark (h : Mask) (x : Int) : Bool :=
  h.u.testBit (x.toNat % h.p) != h.v.testBit (x.toNat % h.q)

def watch (n : Int) (h : Mask) : Nat → Form → Bool
  | 0, _ => true
  | i+1, z => mark h z.F && watch n h i (step n z)

def goal (D n m : Int) : Form :=
  let p := m*(n/m)
  ⟨m,p,(D-p^2)/m⟩

def initial (D n : Int) : Form :=
  let v := Larch.advance n (Larch.start D)
  ⟨v.a,v.p,v.c⟩

structure Block where
  y : Form
  U : Mat
  gain : Nat

def scan (D n : Int) (bits : Nat) (h : Mask) : Form → List Block → Bool
  | _, [] => true
  | z, b::bs =>
    pass D n z b.y b.U && (decide (b.U.a < (2:Int)^bits) &&
    ((!mark h b.y.F) && (decide ((2:Int)^b.gain ≤ b.U.a) && scan D n bits h b.y bs)))

def total : List Block → Nat
  | [] => 0
  | b::bs => b.gain + total bs

def checked (a b n L bits : Nat) (h : Mask) (bs : List Block) : Bool :=
  let D : Int := ↑(a*b : Nat)
  let m : Int := ↑(min a b)
  let s : Int := if a<b then -1 else 1
  decide (a%8=5 ∧ b%8=7 ∧ L%2=0 ∧ min a b ≤ n ∧ n^2 < a*b ∧ a*b < (n+1)^2) &&
   (decide (Larch.valid D n m s (Larch.start D)) &&
   (watch n h (2*bits) (goal D n m) &&
   (scan D n bits h (initial D n) bs && decide (L/2 < total bs))))

end HazelLite

namespace JuniperShift
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma traceCutBelow (n A t z d q : ℤ)
    (pa : 0 < A) (small : A ≤ n) (nt : n ≤ t) (dt : t^2 < d)
    (norm : A*q = z^2-d) (bound : -n ≤ q)
    (left : A-t ≤ z) (right : z ≤ t-A) : False := by
  have ab := mul_le_mul_of_nonneg_left bound pa.le
  have sq := mul_nonneg (show 0 ≤ t-A-z by omega) (show 0 ≤ t-A+z by omega)
  have size := mul_nonneg pa.le (show 0 ≤ 2*t-A-n by omega)
  nlinarith only [ab,sq,size,dt,norm]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma traceCutAbove (n A t z d q : ℤ)
    (pa : 0 < A) (pn : 0 < n) (nt : n ≤ t) (dt : d < t^2)
    (norm : A*q = z^2-d) (bound : q ≤ n)
    (right : t+A ≤ z) : False := by
  have ab := mul_le_mul_of_nonneg_left bound pa.le
  have sq := mul_nonneg (show 0 ≤ z-t-A by omega) (show 0 ≤ z+t+A by omega)
  have size := mul_nonneg pa.le (show 0 ≤ 2*t+A-n by omega)
  nlinarith only [ab,sq,size,dt,norm]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma traceBracket (D n A p C b u v : ℤ)
    (pn : 0 < n) (lower : n^2 < D) (upper : D < (n+1)^2)
    (pa : 0 < A) (pp : p ≤ n) (dis : p^2+A*C = D)
    (lo : A*b ≤ n+p) (hi : n+p < A*(b+1))
    (vp : 0 < v) (uv : v ≤ u)
    (sm : -n ≤ (A*u^2-2*p*u*v-C*v^2)) (bg : (A*u^2-2*p*u*v-C*v^2) ≤ n) :
    0 ≤ u-b*v ∧ u-b*v ≤ v := by
  have id : A*(A*u^2-2*p*u*v-C*v^2) = (A*u-p*v)^2-D*v^2 := by
    rw [← dis]
    ring
  have nn := mul_le_mul_of_nonneg_left (show 1 ≤ v by omega) pn.le
  rw [mul_one] at nn
  have vv : 0 < v^2 := pow_pos vp _
  constructor
  · by_contra! h
    have big : 2 ≤ b := by
      by_contra! e
      have := mul_le_mul_of_nonneg_right (show b ≤ 1 by omega) vp.le
      linarith only [this,h,uv]
    have an : A ≤ n := by
      have := mul_le_mul_of_nonneg_left big pa.le
      linarith only [this,lo,pp]
    have dt : (n*v)^2 < D*v^2 := by rw [mul_pow]; exact mul_lt_mul_of_pos_right lower vv
    apply traceCutBelow n A (n*v) (A*u-p*v) (D*v^2) _ pa an nn dt id sm
    · linarith only [mul_le_mul_of_nonneg_right pp vp.le,
        mul_le_mul_of_nonneg_left (show 1 ≤ u by omega) pa.le]
    · linarith only [mul_le_mul_of_nonneg_right lo vp.le,
        mul_le_mul_of_nonneg_left (show u+1 ≤ b*v by omega) pa.le]
  · by_contra! h
    have dt : D*v^2 < ((n+1)*v)^2 := by rw [mul_pow]; exact mul_lt_mul_of_pos_right upper vv
    apply traceCutAbove n A ((n+1)*v) (A*u-p*v) (D*v^2) _ pa pn (by linarith only [nn,vp]) dt id bg
    linarith only [mul_le_mul_of_nonneg_right (show n+p+1 ≤ A*(b+1) by omega) vp.le,
      mul_le_mul_of_nonneg_left (show b*v+v+1 ≤ u by omega) pa.le]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma shiftedCover (D n : ℤ) (m : ℕ) (A p C r t e b h k : ℕ → ℤ)
    (pn : 2 ≤ n) (lo : n^2 < D) (hi : D < (n+1)^2)
    (init : A 0 = 2 ∧ p 0 = -1 ∧ C 0 = (D-1)/2 ∧ r 0 = 0 ∧ t 0 = 1 ∧ e 0 = 1 ∧ h 0 = 2 ∧ k 0 = 1)
    (run : ∀ i < m, 0 < A i ∧ p i ≤ n ∧ (p i)^2 + A i*C i = D ∧ 0 < b i ∧
      A i*b i ≤ n+p i ∧ n+p i < A i*(b i+1) ∧
      A (i+1) = C i+2*p i*b i-A i*(b i)^2 ∧ p (i+1) = A i*b i-p i ∧
      C (i+1) = A i ∧ r (i+1) = r i*b i+t i ∧ t (i+1) = r i ∧ e (i+1) = -e i ∧
      h (i+1) = h i*b i+k i ∧ k (i+1) = h i)
    (x y : ℤ) (yn : 0 < y) (yx : y ≤ x) (yw : y < r m)
    (bez : ∃ a b : ℤ, a*x+b*y=1) (sm : -n ≤ 2*x^2+2*x*y-((D-1)/2)*y^2) (bg : 2*x^2+2*x*y-((D-1)/2)*y^2 ≤ n) :
    ∃ j < m, 2*x^2+2*x*y-((D-1)/2)*y^2 = e j*A j ∧ y = r j ∧ 2*x+y = h j := by
  have descend : ∀ (z i : ℕ), i+z = m → 0 ≤ r i → 0 ≤ t i →
      ∀ u v : ℤ, 0 < u → 0 ≤ v → v ≤ u → (∃ c d : ℤ, c*u+d*v = 1) →
      r i*u+t i*v = y → h i*u+k i*v = 2*x+y →
      -n ≤ A i*u^2-2*p i*u*v-C i*v^2 → A i*u^2-2*p i*u*v-C i*v^2 ≤ n →
      ∃ j < m, e i*(A i*u^2-2*p i*u*v-C i*v^2) = e j*A j ∧ y = r j ∧ 2*x+y = h j := by
    intro z
    induction z with
    | zero =>
      intro i rem rn tn u v up vp _ _ lim _ _ _
      have low := mul_le_mul_of_nonneg_left (show 1 ≤ u by omega) rn
      rw [mul_one] at low
      have pos := mul_nonneg tn vp
      rw [show i = m by omega] at low lim pos
      omega
    | succ z ih =>
      intro i rem rn tn u v up vp uv prim lim top small large
      have im : i < m := by omega
      obtain ⟨pa,pp,dis,bp,bl,bh,anext,pnext,cnext,rnext,tnext,enext,hnext,knext⟩ := run i im
      obtain ⟨c,d,cd⟩ := prim
      by_cases zero : v = 0
      · subst v
        rw [mul_zero,add_zero] at cd
        have cp : 0 < c := by
          by_contra! h
          have := mul_nonpos_of_nonpos_of_nonneg h up.le
          omega
        have ue : u = 1 := by
          have := mul_le_mul_of_nonneg_right (show 1 ≤ c by omega) up.le
          rw [one_mul] at this
          omega
        simp only [ue, mul_one, mul_zero, add_zero] at lim top
        exact ⟨i,im,by simp [ue],lim.symm,top.symm⟩
      have step := traceBracket D n (A i) (p i) (C i) (b i) u v
        (by omega) lo hi pa pp dis bl bh (by omega) uv small large
      have nd : ∃ c' d' : ℤ, c'*v+d'*(u-b i*v) = 1 :=
        ⟨d+c*b i,c,by linarith only [cd]⟩
      have flip :
          A (i+1)*v^2-2*p (i+1)*v*(u-b i*v)-C (i+1)*(u-b i*v)^2 =
            -(A i*u^2-2*p i*u*v-C i*v^2) := by
        rw [anext,pnext,cnext]
        ring
      obtain ⟨j,hj,he,yr,hh⟩ := ih (i+1) (by omega)
        (by rw [rnext]; exact add_nonneg (mul_nonneg rn bp.le) tn)
        (by rw [tnext]; exact rn) v (u-b i*v) (by omega) step.1 step.2 nd
        (by rw [rnext,tnext]; linarith only [lim])
        (by rw [hnext,knext]; linarith only [top])
        (by rw [flip]; omega) (by rw [flip]; omega)
      rw [enext,flip,neg_mul_neg] at he
      exact ⟨j,hj,he,yr,hh⟩
  obtain ⟨a0,p0,c0,r0,t0,e0,h0,k0⟩ := init
  have val : A 0*x^2-2*p 0*x*y-C 0*y^2 = 2*x^2+2*x*y-((D-1)/2)*y^2 := by
    rw [a0,p0,c0]
    ring
  obtain ⟨j,hj,he,yr,hh⟩ := descend m 0 (by omega) (by simp [r0]) (by simp [t0])
    x y (by omega) yn.le yx bez (by simp [r0,t0]) (by simp [h0,k0])
    (by rwa [val]) (by rwa [val])
  rw [e0,one_mul,val] at he
  exact ⟨j,hj,he,yr,hh⟩

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma openShift (m M t q s : ℤ) (lo : 3 ≤ m) (gap : m < M)
    (odd : m%2=1) (odd' : M%2=1) (sign : s=1 ∨ s= -1)
    (tp : 0 < t) (qp : 0 < q) (hit : m*t^2-M*q^2=2*s) :
    ∃ x : ℤ, q ≤ x ∧ m ∣ 2*x+q ∧ (∃ h k : ℤ, h*x+k*q=1) ∧
      2*x^2+2*x*q-((m*M-1)/2)*q^2=s*m := by
  have tq : q ≤ t := by
    by_contra bad
    have lt : t^2 < q^2 := by
      have h := mul_pos (show 0 < q-t by omega) (show 0 < q+t by omega)
      rw [show (q-t)*(q+t) = q^2-t^2 by ring] at h
      omega
    have a := mul_le_mul_of_nonneg_left (show t^2+1 ≤ q^2 by omega)
      (show 0 ≤ m by omega)
    rw [mul_add, mul_one] at a
    have b := mul_le_mul_of_nonneg_right gap.le (sq_nonneg q)
    omega
  have rem (a z : ℤ) (ha : a%2=1) : (a*z)%2=z%2 := by
    rw [Int.mul_emod, ha, one_mul]
    omega
  have sqrem (z : ℤ) : (z^2)%2=z%2 := by
    rw [pow_two, Int.mul_emod]
    rcases (show z%2=0 ∨ z%2=1 by omega) with h | h <;> rw [h] <;> decide
  have ht := rem m (t^2) odd
  have hq := rem M (q^2) odd'
  rw [sqrem] at ht hq
  have mt := rem m t odd
  have Mq := rem M q odd'
  have mM := rem m M odd
  obtain ⟨x,hx⟩ : ∃ x : ℤ, 2*x+q=m*t := ⟨(m*t-q)/2, by omega⟩
  obtain ⟨y,hy⟩ : ∃ y : ℤ, 2*y+M*q=t := ⟨(t-M*q)/2, by omega⟩
  have hd : 2*((m*M-1)/2)+1=m*M := by omega
  refine ⟨x, ?_, ⟨t,hx⟩, ⟨s*t,s*y,?_⟩, ?_⟩
  · have := mul_le_mul_of_nonneg_right lo tp.le
    omega
  · have e : 2*(t*x+y*q)=2*s := by
      calc
        _ = (2*x+q)*t+(2*y+M*q)*q-t*q-M*q^2 := by ring
        _ = 2*s := by rw [hx, hy, ← hit]; ring
    have bez : t*x+y*q=s := by omega
    calc
      _ = s*(t*x+y*q) := by ring
      _ = 1 := by rw [bez]; rcases sign with h | h <;> rw [h] <;> decide
  · have e : 2*(2*x^2+2*x*q-((m*M-1)/2)*q^2)=2*(s*m) := by
      calc
        _ = (2*x+q)^2-(2*((m*M-1)/2)+1)*q^2 := by ring
        _ = m*(m*t^2-M*q^2) := by rw [hx, hd]; ring
        _ = 2*(s*m) := by rw [hit]; ring
    omega
end JuniperShift

namespace Larch
open JuniperShift (openShift shiftedCover)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma divAtMatch (m F p r t h k e s : ℤ)
    (odd : m%2=1) (sg : s=1 ∨ s= -1) (even : e=1 ∨ e= -1)
    (matchF : e*F=s*m) (hx : h=F*t+p*r) (det : h*t-k*r=2*e) :
    m ∣ h ↔ m ∣ p := by
  have ee : e*e = 1 := by
    rcases even with rfl | rfl <;> ring
  have mf : m ∣ F := by
    have eq : F = e*(s*m) := by
      rw [← matchF, ← mul_assoc, ee, one_mul]
    rw [eq]
    rcases sg with rfl | rfl
    · exact ⟨e, by ring⟩
    · exact ⟨-e, by ring⟩
  obtain ⟨u, hu⟩ := mf
  constructor
  · rintro ⟨v, hv⟩
    let w := (v*(p*t-k)+k*u*t)*e
    have two : p*2 = m*w := by
      calc
        p*2 = p*2*(e*e) := by rw [ee, mul_one]
        _ = p*(h*t-k*r)*e := by rw [det]; ring
        _ = (h*(p*t-k)+k*F*t)*e := by rw [hx]; ring
        _ = m*w := by unfold w; rw [hv, hu]; ring
    refine ⟨p-(m/2)*w, ?_⟩
    calc
      p = p*(m-2*(m/2)) := by rw [show m-2*(m/2) = 1 by omega, mul_one]
      _ = m*p-(m/2)*(p*2) := by ring
      _ = m*(p-(m/2)*w) := by rw [two]; ring
  · rintro ⟨v, hv⟩
    exact ⟨u*t+v*r, by rw [hx, hu, hv]; ring⟩

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma traceLink (F p C r t h k e : ℕ → ℤ) (d : ℕ → ℤ) (N : ℕ)
    (init : F 0 = 2 ∧ p 0 = -1 ∧ r 0 = 0 ∧ t 0 = 1 ∧
      h 0 = 2 ∧ k 0 = 1 ∧ e 0 = 1)
    (run : ∀ i < N, F (i+1) = C i+2*p i*d i-F i*(d i)^2 ∧
      p (i+1) = F i*d i-p i ∧ C (i+1) = F i ∧
      r (i+1) = r i*d i+t i ∧ t (i+1) = r i ∧ e (i+1) = -e i ∧
      h (i+1) = h i*d i+k i ∧ k (i+1) = h i) :
    ∀ i ≤ N, h i = F i*t i+p i*r i ∧ k i = C i*r i-p i*t i ∧
      h i*t i-k i*r i = 2*e i ∧ (e i = 1 ∨ e i = -1) := by
  intro i
  induction i with
  | zero =>
    intro _
    obtain ⟨f0,p0,r0,t0,h0,k0,e0⟩ := init
    simp [f0,p0,r0,t0,h0,k0,e0]
  | succ i ih =>
    intro hi
    have lt : i < N := hi
    obtain ⟨hh,kk,det,sign⟩ := ih lt.le
    obtain ⟨ff,pp,cc,rr,tt,ee,hu,ku⟩ := run i lt
    refine ⟨?_,?_,?_,?_⟩
    · rw [hu,ff,tt,pp,rr,hh,kk]
      ring
    · rw [ku,cc,rr,pp,tt,hh]
      ring
    · rw [hu,tt,ku,rr,ee]
      calc
        _ = -(h i*t i-k i*r i) := by ring
        _ = 2*(-e i) := by rw [det]; ring
    · rw [ee]
      rcases sign with q | q <;> simp [q]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma continuants (d : ℕ → ℤ) (x y : ℤ) :
    ∃ f g : ℕ → ℤ, f 0=x ∧ g 0=y ∧ (∀ i, f (i+1)=f i*d i+g i ∧ g (i+1)=f i) := by
  let h : ℕ → ℤ × ℤ := Nat.rec (motive := fun _ => ℤ × ℤ) (x,y)
    (fun i z => (z.1*d i+z.2,z.1))
  exact ⟨fun i => (h i).1, fun i => (h i).2, rfl, rfl, fun _ => ⟨rfl,rfl⟩⟩

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma firstDenominators (r t d : ℕ → ℤ) (r0 : r 0=0) (t0 : t 0=1)
    (run : ∀ i, r (i+1)=r i*d i+t i ∧ t (i+1)=r i) : r 1=1 ∧ t 1=0 := by
  simpa [r0, t0] using run 0

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma lowerTrace (N : ℕ) (r t d x y : ℕ → ℤ) (b : ℕ → ℕ)
    (init : r 1 = 1 ∧ t 1 = 0 ∧ x 1 = 1 ∧ y 1 = 0 ∧ b 1 = 0)
    (step : ∀ i : ℕ, 1 ≤ i → i < N →
      0 < d i ∧ r (i+1) = r i*d i+t i ∧ t (i+1) = r i ∧
      ((x (i+1) = x i*d i+y i ∧ y (i+1) = x i ∧ b (i+1) = b i) ∨
       (2^26 ≤ x i*d i+y i ∧ x (i+1) = 1 ∧ y (i+1) = 0 ∧ b (i+1) = b i+26))) :
    ∀ i : ℕ, 1 ≤ i → i ≤ N →
      1 ≤ x i ∧ 0 ≤ y i ∧ x i*2^(b i) ≤ r i ∧ y i*2^(b i) ≤ t i := by
  intro i
  induction i with
  | zero => intro h; omega
  | succ i ih =>
    intro lo hi
    by_cases zero : i = 0
    · subst i
      obtain ⟨hr,ht,hx,hy,hb⟩ := init
      change 1 ≤ x 1 ∧ 0 ≤ y 1 ∧ x 1*2^(b 1) ≤ r 1 ∧ y 1*2^(b 1) ≤ t 1
      simp [hr,ht,hx,hy,hb]
    obtain ⟨xp,yn,xr,yt⟩ := ih (by omega) (by omega)
    obtain ⟨dp,hr,ht,update⟩ := step i (by omega) (by omega)
    have scale : 0 ≤ (2 : ℤ)^(b i) := pow_nonneg (by decide) _
    have bound : (x i*d i+y i)*2^(b i) ≤ r (i+1) := by
      rw [hr,add_mul,mul_right_comm (x i) (d i)]
      exact add_le_add (mul_le_mul_of_nonneg_right xr dp.le) yt
    rcases update with ⟨hx,hy,hb⟩ | ⟨large,hx,hy,hb⟩
    · have pos : 0 < x i*d i := mul_pos (by omega) dp
      rw [hx,hy,hb,ht]
      exact ⟨by omega,by omega,bound,xr⟩
    · rw [hx,hy,hb,ht,one_mul,zero_mul,pow_add,mul_comm ((2 : ℤ)^(b i))]
      exact ⟨le_rfl,le_rfl,(mul_le_mul_of_nonneg_right large scale).trans bound,
        (mul_nonneg (by omega : 0 ≤ x i) scale).trans xr⟩

def path (D n : ℤ) : ℕ → State :=
  Nat.rec (motive := fun _ => State) (start D) (fun _ z => advance n z)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma pathFacts (D n m s W : ℤ) (N : ℕ)
    (test : scan D n m s W (start D) N = true) :
    W < (path D n N).r ∧ ∀ i<N, valid D n m s (path D n i) := by
  have aux (k i : ℕ) (size : i+k=N)
      (check : scan D n m s W (path D n i) k = true) :
      W < (path D n N).r ∧ ∀ j, i ≤ j → j < N → valid D n m s (path D n j) := by
    induction k generalizing i with
    | zero =>
      rw [scan] at check
      rw [show i=N by omega] at check
      exact ⟨of_decide_eq_true check, fun j l h => by omega⟩
    | succ k ih =>
      rw [scan, Bool.and_eq_true] at check
      obtain ⟨last,all⟩ := ih (i+1) (by omega) check.2
      refine ⟨last, ?_⟩
      intro j lo hi
      by_cases same : j=i
      · subst j
        exact of_decide_eq_true check.1
      · exact all j (by omega) hi
  obtain ⟨last,all⟩ := aux N 0 (by omega) test
  exact ⟨last,fun i hi => all i (Nat.zero_le _) hi⟩

-- The executable test retains only the reduced coefficients, the sign
-- and the two consecutive denominators. Reconstruct the numerator in proof.
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem exclude (m M s n W Z : ℤ) (N : ℕ)
    (low : 3 ≤ m) (gap : m < M) (odd : m%2=1) (odd' : M%2=1)
    (sign : s=1 ∨ s= -1) (mn : m ≤ n) (lo : n^2 < m*M) (hi : m*M < (n+1)^2)
    (wn : 0 ≤ W) (cut : Z < M*(W+1)^2+(2+s))
    (test : scan (m*M) n m s W (start (m*M)) N = true)
    (t q : ℤ) (tp : 0<t) (qp : 0<q) (height : M*q^2+(2+s) ≤ Z) :
    m*t^2-M*q^2 ≠ 2*s := by
  intro hit
  let D := m*M
  let z := path D n
  let F := fun i => (z i).a
  let p := fun i => (z i).p
  let C := fun i => (z i).c
  let r := fun i => (z i).r
  let v := fun i => (z i).t
  let e := fun i => (z i).e
  let d := fun i => digit n (z i)
  obtain ⟨last,all⟩ := pathFacts D n m s W N test
  obtain ⟨h,k,h0,k0,both⟩ := continuants d 2 1
  have move (i : ℕ) :
      F (i+1)=C i+2*p i*d i-F i*(d i)^2 ∧ p (i+1)=F i*d i-p i ∧
      C (i+1)=F i ∧ r (i+1)=r i*d i+v i ∧ v (i+1)=r i ∧ e (i+1)= -e i ∧
      h (i+1)=h i*d i+k i ∧ k (i+1)=h i :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,both i⟩
  have link := traceLink F p C r v h k e d N ⟨rfl,rfl,rfl,rfl,h0,k0,rfl⟩ (fun i _ => move i)
  have below : q < r N := by
    have le : q < W+1 := by
      by_contra! hle
      have small : (W+1)^2 ≤ q^2 := by
        rw [sq,sq]
        exact mul_le_mul hle hle (by omega) qp.le
      have comp := mul_le_mul_of_nonneg_left small (show 0 ≤ M by omega)
      omega
    exact lt_of_le_of_lt (by omega : q ≤ W) last
  obtain ⟨x,xy,dv,bez,val⟩ := openShift m M t q s low gap odd odd' sign tp qp hit
  have range : -n ≤ s*m ∧ s*m ≤ n := by
    rcases sign with i | i <;> rw [i] <;> omega
  have rule (i : ℕ) (lt : i < N) :
      0 < F i ∧ p i ≤ n ∧ (p i)^2+F i*C i=D ∧ 0 < d i ∧
      F i*d i ≤ n+p i ∧ n+p i < F i*(d i+1) ∧
      F (i+1)=C i+2*p i*d i-F i*(d i)^2 ∧ p (i+1)=F i*d i-p i ∧
      C (i+1)=F i ∧ r (i+1)=r i*d i+v i ∧ v (i+1)=r i ∧ e (i+1)= -e i ∧
      h (i+1)=h i*d i+k i ∧ k (i+1)=h i := by
    obtain ⟨a,b,c,u,l,w,_⟩ := all i lt
    exact ⟨a,b,c,u,l,w,move i⟩
  obtain ⟨i,lt,eq,_,num⟩ := shiftedCover D n N F p C r v e d h k
    (by omega) lo hi ⟨rfl,rfl,rfl,rfl,rfl,rfl,h0,k0⟩ rule x q qp xy below bez
    (by rw [val]; exact range.1) (by rw [val]; exact range.2)
  have matchF := eq.symm.trans val
  obtain ⟨hx,_,det,esign⟩ := link i lt.le
  have dvd := (divAtMatch m (F i) (p i) (r i) (v i) (h i) (k i) (e i) s
    odd sign esign matchF hx det).mp (num ▸ dv)
  obtain ⟨_,_,_,_,_,_,skip⟩ := all i lt
  exact skip matchF (Int.emod_eq_zero_of_dvd dvd)
end Larch

namespace Myrtle

-- w = p + 1 makes even the initial p = -1 representable in ℕ.
-- The shifted form has complementary coefficient (D-p²)/F.
def walk (D n m W F w r t : Nat) (sg : Bool) : Nat → Bool
  | 0 => decide (W < r)
  | j+1 =>
    let u := n+w-1
    let d := u/F
    let p := n-u%F
    (if F == m then (!sg || !((w+m-1)%m == 0)) else true) &&
      walk D n m W ((D-p*p)/F) (p+1) (r*d+t) r (!sg) j

def check (D n m W N : Nat) (sg : Bool) := walk D n m W 2 0 0 1 sg N

end Myrtle

namespace Myrtle

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma naturalFloor (n F w : ℕ) (p : ℤ)
    (_nn : 3 ≤ n) (fp : 0 < F) (pp : p + 1 = (w : ℤ))
    (bound : (F : ℤ) ≤ (n : ℤ) + p) :
    let d := (((n + w - 1) / F : ℕ) : ℤ)
    0 < d ∧ (F : ℤ) * d ≤ (n : ℤ) + p ∧
      (n : ℤ) + p < (F : ℤ) * (d + 1) ∧
      ((n : ℤ) + p) / (F : ℤ) = d ∧
      (0 ≤ (F : ℤ) * d - p →
        ((n - (n + w - 1) % F : ℕ) : ℤ) = (F : ℤ) * d - p) := by
  intro d
  have num : ((n + w - 1 : ℕ) : ℤ) = (n : ℤ) + p := by omega
  have rem := Nat.mod_lt (n + w - 1) fp
  have split : (F : ℤ) * d + (((n + w - 1) % F : ℕ) : ℤ) = (n : ℤ) + p := by
    unfold d
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod, num]
  refine ⟨?_, by omega, ?_, ?_, ?_⟩
  · have pos : 0 < (n + w - 1) / F := Nat.div_pos (by omega) fp
    unfold d
    omega
  · rw [mul_add, mul_one]
    omega
  · exact congrArg (fun z : ℤ => z / (F : ℤ)) num.symm
  · intro nonneg
    omega

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma reducedStep (D n F p C d : ℤ)
    (nn : 3 ≤ n) (lo : n^2 < D) (hi : D < (n+1)^2)
    (fp : 0 < F) (bound : F ≤ n+p) (pp : p ≤ n)
    (disc : p^2+F*C=D) (dp : 0<d) (floor : F*d ≤ n+p)
    (next : n+p < F*(d+1)) :
    0 < F*d-p ∧ F*d-p ≤ n ∧ 0 < C+2*p*d-F*d^2 ∧
    C+2*p*d-F*d^2 ≤ n+(F*d-p) ∧ (F*d-p)^2+(C+2*p*d-F*d^2)*F = D := by
  rw [mul_add, mul_one] at next
  have gap : n-(F*d-p) < F := by omega
  have pos : 0 < F*d-p := by
    have first := mul_le_mul_of_nonneg_left (show 1 ≤ d by omega) fp.le
    rw [mul_one] at first
    omega
  have up : F*d-p ≤ n := by omega
  have eq : (F*d-p)^2+(C+2*p*d-F*d^2)*F = D := by
    rw [← disc]
    ring
  have positive : 0 < C+2*p*d-F*d^2 := by
    have sq := mul_nonneg (sub_nonneg.mpr up)
      (show 0 ≤ n+(F*d-p) by linarith only [fp, bound, pp, pos])
    by_contra! h
    have nonpos := mul_nonpos_of_nonpos_of_nonneg h fp.le
    linarith only [eq, lo, sq, nonpos]
  have cap : C+2*p*d-F*d^2 ≤ n+(F*d-p) := by
    by_contra! h
    have left := mul_le_mul_of_nonneg_left (show n+1-(F*d-p) ≤ F by omega)
      (show 0 ≤ n+1+(F*d-p) by linarith only [nn, pos])
    have right := mul_le_mul_of_nonneg_right
      (show n+1+(F*d-p) ≤ C+2*p*d-F*d^2 by omega) fp.le
    linarith only [left, right, eq, hi]
  exact ⟨pos, up, positive, cap, eq⟩

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma naturalDivide (D F p : ℕ) (g : ℤ) (fp : 0 < F) (gp : 0 < g)
    (disc : (p : ℤ)^2 + g*F = D) : (((D-p*p)/F : ℕ) : ℤ) = g := by
  have hg : (g.toNat : ℤ) = g := Int.toNat_of_nonneg gp.le
  have h : (D : ℤ) = (p : ℤ)*p + (g.toNat : ℤ)*F := by
    rw [hg, ← sq]
    exact disc.symm
  have hd : D = p*p + g.toNat*F := by exact_mod_cast h
  rw [hd, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ fp, hg]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma matchTest (F w m : ℕ) (s e p : ℤ) (sg : Bool) (fp : 0 < F) (mp : 3 ≤ m)
    (off : p+1=(w:ℤ)) (es : e=1 ∨ e= -1) (ss : s=1 ∨ s= -1)
    (mode : sg=true ↔ e=s)
    (ok : (if F == m then (!sg || !((w+m-1)%m == 0)) else true) = true) :
    e*(F:ℤ) = s*m → p%(m:ℤ) ≠ 0 := by
  intro hit hp
  have pair : F=m ∧ e=s := by
    rcases es with rfl | rfl <;> rcases ss with rfl | rfl <;>
      simp only [neg_mul, one_mul] at hit <;> omega
  have shift : ((w+m-1:ℕ):ℤ) = p+(m:ℤ) := by omega
  have div : (m:ℤ) ∣ ((w+m-1:ℕ):ℤ) := by
    rw [shift]
    exact dvd_add (Int.dvd_of_emod_eq_zero hp) (dvd_refl _)
  have dn : m ∣ w+m-1 := by exact_mod_cast div
  simp [pair.1, mode.mpr pair.2, Nat.mod_eq_zero_of_dvd dn] at ok

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma nextMode (s e : ℤ) (sg : Bool) (es : e=1 ∨ e= -1) (ss : s=1 ∨ s= -1)
    (mode : sg=true ↔ e=s) : (!sg)=true ↔ -e=s := by
  have flip : (!sg)=true ↔ ¬ sg=true := by cases sg <;> decide
  rw [flip, mode]
  omega

-- The executable recurrence is over naturals. Lift it to the full signed
-- trace by proving the range and the discriminant invariant at each step.
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma toLarch (D n m W : ℕ) (s : ℤ)
    (nn : 3 ≤ n) (mp : 3 ≤ m) (lo : (n:ℤ)^2 < D) (hi : (D:ℤ) < (n+1:ℤ)^2)
    (sgn : s=1 ∨ s= -1) (N : ℕ) :
    ∀ (F w r t : ℕ) (sg : Bool) (z : Larch.State),
    z.a = F → z.p+1 = w → z.r = r → z.t = t →
    0 < F → (F:ℤ) ≤ n+z.p → z.p ≤ n → z.p^2 + (F:ℤ)*z.c = D →
    (z.e = 1 ∨ z.e = -1) → (sg=true ↔ z.e=s) →
    walk D n m W F w r t sg N = true → Larch.scan D n m s W z N = true := by
  induction N with
  | zero =>
    intro F w r t sg z _ _ zr _ _ _ _ _ _ _ test
    rw [walk] at test
    rw [Larch.scan]
    have lt := of_decide_eq_true test
    exact decide_eq_true (by omega)
  | succ N ih =>
    intro F w r t sg z aeq off zr zt fp bound pp disc es mode test
    rw [walk, Bool.and_eq_true] at test
    let d := (((n+w-1)/F : ℕ) : ℤ)
    let p' := n-(n+w-1)%F
    obtain ⟨dp,floor,next,de,rem⟩ := naturalFloor n F w z.p nn fp off bound
    have digit : Larch.digit n z = d := by
      unfold Larch.digit
      rw [aeq]
      exact de
    have step := reducedStep D n F z.p z.c d (by omega) lo hi
      (by omega) bound pp disc dp floor next
    obtain ⟨pos,upper,positive,cap,eq⟩ := step
    have peq : (p':ℤ) = (F:ℤ)*d-z.p := rem pos.le
    have exactQuot := naturalDivide D F p' _ fp positive (by rw [peq]; exact eq)
    rw [Larch.scan, Bool.and_eq_true]
    constructor
    · apply decide_eq_true
      unfold Larch.valid
      rw [digit, aeq]
      exact ⟨by omega, pp, disc, dp, floor, next, matchTest F w m s z.e z.p sg
        fp mp off es sgn mode test.1⟩
    · refine ih ((D-p'*p')/F) (p'+1) (r*((n+w-1)/F)+t) r (!sg) (Larch.advance n z)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ test.2
      · simp only [Larch.advance, digit, aeq]
        exact exactQuot.symm
      · simp only [Larch.advance, digit, aeq, Nat.cast_add, Nat.cast_one, peq]
      · simp only [Larch.advance, digit, zr, zt, Nat.cast_add, Nat.cast_mul]
        rfl
      · exact zr
      · omega
      · simp only [Larch.advance, digit, aeq, exactQuot]
        exact cap
      · simp only [Larch.advance, digit, aeq]
        exact upper
      · simp only [Larch.advance, digit, aeq, exactQuot]
        exact eq
      · change -z.e=1 ∨ -z.e= -1
        omega
      · exact nextMode s z.e sg es sgn mode

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem checkSound (D n m W N : ℕ) (s : ℤ)
    (nn : 3 ≤ n) (mp : 3 ≤ m) (lo : (n:ℤ)^2 < D) (hi : (D:ℤ) < (n+1:ℤ)^2)
    (odd : D%2=1) (sgn : s=1 ∨ s= -1)
    (test : check D n m W N (decide (1=s)) = true) :
    Larch.scan D n m s W (Larch.start D) N = true := by
  refine toLarch D n m W s nn mp lo hi sgn N 2 0 0 1 (decide (1=s))
    (Larch.start D) rfl (by change (-1:ℤ)+1=0; decide) rfl rfl (by decide) ?_ ?_ ?_ (Or.inl rfl) ?_ test
  · change (2:ℤ) ≤ n+(-1)
    omega
  · change (-1:ℤ) ≤ n
    omega
  · change (-1:ℤ)^2 + 2*((D-1:ℤ)/2) = D
    rw [show (-1:ℤ)^2=1 by decide]
    omega
  · simp [Larch.start]
end Myrtle

namespace Myrtle

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem smallLeft (a b n W Z N : ℕ)
    (low : 3 ≤ a) (gap : a < b)
    (odd : a%2=1) (odd' : b%2=1) (mn : a ≤ n)
    (lo : n^2 < a*b) (hi : a*b < (n+1)^2)
    (cut : Z < b*(W+1)^2+1)
    (test : check (a*b) n a W N false = true)
    (u v : ℕ) (up : 0 < u) (vp : 0 < v) (height : b*v^2+1 ≤ Z) :
    a*u^2+2 ≠ b*v^2 := by
  intro hit
  have eq : (a:ℤ)*(u:ℤ)^2+2=(b:ℤ)*(v:ℤ)^2 := by exact_mod_cast hit
  have hc : b*v^2+1 ≤ Z := by exact height
  have hw : (b:ℤ)*(v:ℤ)^2+1 ≤ (Z:ℤ) := by exact_mod_cast hc
  have lower : (n:ℤ)^2 < ((a*b:ℕ):ℤ) := by exact_mod_cast lo
  have upper : ((a*b:ℕ):ℤ) < (n+1:ℤ)^2 := by exact_mod_cast hi
  have wc : (Z:ℤ)<(b:ℤ)*(W+1:ℤ)^2+1 := by exact_mod_cast cut
  have ax := checkSound (a*b) n a W N (-1) (by omega) low lower upper
    (by rw [Nat.mul_mod,odd,odd']) (by decide)
    (by rw [show decide ((1:ℤ)=(-1))=false by decide]; exact test)
  rw [Nat.cast_mul] at ax lower upper
  exact Larch.exclude a b (-1) n W Z N (by omega) (by omega) (by omega)
    (by omega) (by decide) (by omega) lower upper (by omega) (by rw [show (2:ℤ)+(-1)=1 by decide]; exact wc) ax
    u v (by omega) (by omega) (by rw [show (2:ℤ)+(-1)=1 by decide]; exact hw) (by linarith only [eq])

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem smallRight (a b n W Z N : ℕ)
    (low : 3 ≤ b) (gap : b < a)
    (odd : b%2=1) (odd' : a%2=1) (mn : b ≤ n)
    (lo : n^2 < b*a) (hi : b*a < (n+1)^2)
    (cut : Z < a*(W+1)^2+3)
    (test : check (b*a) n b W N true = true)
    (u v : ℕ) (up : 0 < u) (vp : 0 < v) (height : b*v^2+1 ≤ Z) :
    a*u^2+2 ≠ b*v^2 := by
  intro hit
  have eq : (a:ℤ)*(u:ℤ)^2+2=(b:ℤ)*(v:ℤ)^2 := by exact_mod_cast hit
  have hc : a*u^2+3 ≤ Z := by rw [← hit, Nat.add_assoc] at height; exact height
  have hw : (a:ℤ)*(u:ℤ)^2+3 ≤ (Z:ℤ) := by exact_mod_cast hc
  have lower : (n:ℤ)^2 < ((b*a:ℕ):ℤ) := by exact_mod_cast lo
  have upper : ((b*a:ℕ):ℤ) < (n+1:ℤ)^2 := by exact_mod_cast hi
  have wc : (Z:ℤ)<(a:ℤ)*(W+1:ℤ)^2+3 := by exact_mod_cast cut
  have ax := checkSound (b*a) n b W N (1) (by omega) low lower upper
    (by rw [Nat.mul_mod,odd,odd']) (by decide)
    (by rw [show decide ((1:ℤ)=(1))=true by decide]; exact test)
  rw [Nat.cast_mul] at ax lower upper
  exact Larch.exclude b a (1) n W Z N (by omega) (by omega) (by omega)
    (by omega) (by decide) (by omega) lower upper (by omega) (by rw [show (2:ℤ)+(1)=3 by decide]; exact wc) ax
    v u (by omega) (by omega) (by rw [show (2:ℤ)+(1)=3 by decide]; exact hw) (by linarith only [eq])

end Myrtle

namespace Oak

-- The full reduction inequality is automatic after the first digit.
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma lower (D n F p C : ℤ)
    (lo : n^2 < D) (fp : 0 < F) (bound : F ≤ n+p) (other : C ≤ n+p)
    (disc : p^2+F*C=D) : n-F < p := by
  by_contra! h
  have a := mul_le_mul_of_nonneg_left other fp.le
  have b := mul_le_mul_of_nonneg_right (show F ≤ n-p by omega)
    (show 0 ≤ n+p by omega)
  linarith only [lo,disc,a,b]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma afterStep (D n F p C d : ℤ)
    (nn : 3 ≤ n) (lo : n^2 < D) (hi : D < (n+1)^2)
    (fp : 0 < F) (bound : F ≤ n+p) (pp : p ≤ n)
    (disc : p^2+F*C=D) (dp : 0<d) (floor : F*d ≤ n+p)
    (next : n+p < F*(d+1)) :
    n-(C+2*p*d-F*d^2) < F*d-p := by
  obtain ⟨_,_,pos,cap,eq⟩ :=
    Myrtle.reducedStep D n F p C d nn lo hi fp bound pp disc dp floor next
  refine lower _ _ _ _ _ lo pos cap ?_ eq
  have h := mul_le_mul_of_nonneg_left (show 1 ≤ d by omega) fp.le
  rw [mul_one] at h
  omega

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma target (n F p m : ℤ) (mp : 0 < m) (gap : n-F < p) (top : p ≤ n) :
    (F=m ∧ m ∣ p) ↔ (F=m ∧ p=m*(n/m)) := by
  constructor
  · rintro ⟨me,k,ke⟩
    subst m
    subst p
    have r := Int.emod_nonneg n (ne_of_gt mp)
    have h := Int.emod_lt_of_pos n mp
    have e := Int.emod_add_mul_ediv n F
    have hk : k = n/F := by
      by_contra ne
      rcases lt_or_gt_of_ne ne with a | b
      · have d := mul_le_mul_of_nonneg_left (show k+1 ≤ n/F by omega) mp.le
        rw [mul_add,mul_one] at d
        omega
      · have d := mul_le_mul_of_nonneg_left (show n/F+1 ≤ k by omega) mp.le
        rw [mul_add,mul_one] at d
        omega
    exact ⟨rfl,congrArg (F*·) hk⟩
  · rintro ⟨e,h⟩
    exact ⟨e,n/m,h⟩

variable {α : Type} (step : α → α) (digit : α → ℕ)

-- First column of the product of digit matrices, front digit on the left.
def col : ℕ → α → ℕ × ℕ
  | 0, _ => (1,0)
  | j+1, z =>
    let w := col j (step z)
    (digit z * w.1 + w.2, w.1)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma more (pos : ∀ z, 1 ≤ digit z) (n : ℕ) (z : α) :
    (col step digit n (step z)).1 ≤ (col step digit (n+1) z).1 := by
  rw [col]
  dsimp only
  exact le_trans (Nat.le_mul_of_pos_left _ (pos z)) (Nat.le_add_right _ _)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma suffix (pos : ∀ z, 1 ≤ digit z) (i j : ℕ) (z : α) :
    (col step digit j (step^[i] z)).1 ≤ (col step digit (i+j) z).1 := by
  induction i generalizing z with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply, Nat.succ_add]
    exact (ih (step z)).trans (more step digit pos (i+j) z)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma growth (pos : ∀ z, 1 ≤ digit z) (k : ℕ) (z : α) :
    2^k ≤ (col step digit (2*k) z).1 := by
  induction k generalizing z with
  | zero => simp [col]
  | succ k ih =>
    rw [pow_succ, Nat.mul_succ 2 k]
    have h := ih (step (step z))
    have p := more step digit pos (2*k) (step z)
    have b := Nat.le_mul_of_pos_left (col step digit (2*k+1) (step z)).1 (pos z)
    rw [col]
    dsimp only
    have e : (col step digit (2*k+1) (step z)).2 =
        (col step digit (2*k) (step (step z))).1 := by rw [col]
    omega

-- A bounded table at the target, independent of how many digits preceded the hit.
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem clear (pos : ∀ z, 1 ≤ digit z) (z goal : α) (N bits : ℕ)
    (cut : (col step digit N z).1 < 2^bits)
    (tab : ∀ j, j < 2*bits → (col step digit j goal).1 ≤ (col step digit N z).1 →
      step^[j] goal ≠ step^[N] z) :
    ∀ i, i ≤ N → step^[i] z ≠ goal := by
  intro i hi he
  let j := N-i
  have ij : i+j=N := by unfold j; omega
  have small := suffix step digit pos i j z
  rw [he,ij] at small
  have short : j < 2*bits := by
    by_contra! h
    have h₁ := growth step digit pos bits (step^[j-2*bits] goal)
    have h₂ := suffix step digit pos (j-2*bits) (2*bits) goal
    rw [Nat.sub_add_cancel h] at h₂
    exact (not_le_of_gt cut) (h₁.trans (h₂.trans small))
  apply tab j short small
  rw [← he, ← Function.iterate_add_apply, Nat.add_comm j i, ij]

end Oak

namespace Pine

structure Form where
  F : ℤ
  p : ℤ
  C : ℤ

structure Mat where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def det (U : Mat) : ℤ := U.a*U.d-U.b*U.c
def one : Mat := ⟨1,0,0,1⟩
def front (k : ℤ) (V : Mat) : Mat := ⟨k*V.a+V.c,k*V.b+V.d,V.a,V.b⟩
def peel (k : ℤ) (U : Mat) : Mat := ⟨U.c,U.d,U.a-k*U.c,U.b-k*U.d⟩
def weight (U : Mat) : ℕ := (U.a+U.b+U.c+U.d).toNat
def digit (n : ℤ) (z : Form) := (n+z.p)/z.F
def move (z : Form) (k : ℤ) : Form := ⟨z.C+2*z.p*k-z.F*k^2,z.F*k-z.p,z.F⟩
def step (n : ℤ) (z : Form) : Form := move z (digit n z)
def form (z : Form) (x y : ℤ) := z.F*x^2-2*z.p*x*y-z.C*y^2
def cross (z : Form) (U : Mat) := z.F*U.a*U.b-z.p*(U.a*U.d+U.b*U.c)-z.C*U.c*U.d

structure Base (D n : ℤ) : Prop where
  nn : 3 ≤ n
  lo : n^2 < D
  hi : D < (n+1)^2

structure Red (D n : ℤ) (z : Form) : Prop where
  fp : 0 < z.F
  cp : 0 < z.C
  gap : n-z.F < z.p
  cap : z.F ≤ n+z.p
  top : z.p ≤ n
  disc : z.p^2+z.F*z.C=D

structure Jump (z y : Form) (U : Mat) : Prop where
  aa : 0 ≤ U.a
  bb : 0 ≤ U.b
  cc : 0 ≤ U.c
  dd : 0 ≤ U.d
  unit : det U = 1 ∨ det U = -1
  left : form z U.a U.c = det U*y.F
  right : form z U.b U.d = -(det U)*y.C
  mid : cross z U = -(det U)*y.p

def path (n : ℤ) : ℕ → Form → Mat
  | 0, _ => one
  | i+1, z => front (digit n z) (path n i (step n z))

variable {D n : ℤ} {z y : Form} {U : Mat}

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma digitFacts (rz : Red D n z) :
    0 < digit n z ∧ z.F*digit n z ≤ n+z.p ∧ n+z.p < z.F*(digit n z+1) := by
  have lo := Int.emod_nonneg (n+z.p) (ne_of_gt rz.fp)
  have hi := Int.emod_lt_of_pos (n+z.p) rz.fp
  rw [Int.emod_def] at lo hi
  unfold digit
  refine ⟨?_, by linarith only [lo], by linarith only [hi]⟩
  by_contra! h
  have nonpos := mul_nonpos_of_nonneg_of_nonpos rz.fp.le h
  linarith only [nonpos, hi, rz.cap]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma redStep (base : Base D n) (rz : Red D n z) : Red D n (step n z) := by
  obtain ⟨dp, floor, next⟩ := digitFacts rz
  obtain ⟨_, top, fp, cap, disc⟩ :=
    Myrtle.reducedStep D n z.F z.p z.C (digit n z) base.nn base.lo base.hi
      rz.fp rz.cap rz.top rz.disc dp floor next
  have gap := Oak.afterStep D n z.F z.p z.C (digit n z) base.nn base.lo base.hi
    rz.fp rz.cap rz.top rz.disc dp floor next
  exact ⟨fp, rz.fp, gap, cap, top, disc⟩

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma columnGT (base : Base D n) (rz : Red D n z) (x v k : ℤ)
    (hx : 0 ≤ x) (hv : 0 < v) (floor : z.F*k ≤ n+z.p)
    (h : 0 < form z x v) : k*v < x := by
  apply lt_of_not_ge
  intro le
  have up : 0 ≤ n*v - (z.F*x-z.p*v) := by
    linarith only [mul_le_mul_of_nonneg_left le rz.fp.le,
      mul_le_mul_of_nonneg_right floor hv.le]
  have lo : 0 ≤ n*v + (z.F*x-z.p*v) := by
    linarith only [mul_le_mul_of_nonneg_right rz.top hv.le, mul_nonneg rz.fp.le hx]
  have norm : z.F * form z x v = (z.F*x-z.p*v)^2-D*v^2 := by
    rw [← rz.disc]
    unfold form
    ring
  have pos := mul_pos rz.fp h
  rw [norm] at pos
  linarith only [mul_nonneg up lo, mul_lt_mul_of_pos_right base.lo (pow_pos hv 2), pos]

-- Strictly opposite remainders would give a determinant of magnitude at least two.
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma noSplit (k : ℤ) (j : Jump z y U) (hc : 0 < U.c) (hd : 0 < U.d)
    (h : k*U.c < U.a ∨ k*U.d < U.b) : k*U.c ≤ U.a ∧ k*U.d ≤ U.b := by
  have large (a b c d : ℤ) (cp : 0 < c) (dp : 0 < d)
      (left : k*c < a) (right : b < k*d) : 1 < a*d-b*c := by
    have l := mul_le_mul_of_nonneg_right (show 1 ≤ a-k*c by omega) dp.le
    have r := mul_le_mul_of_nonneg_right (show 1 ≤ k*d-b by omega) cp.le
    rw [one_mul] at l r
    rw [show a*d-b*c = (a-k*c)*d + (k*d-b)*c by ring]
    omega
  have unit := j.unit
  unfold det at unit
  rcases h with ha | hb
  · refine ⟨ha.le, ?_⟩
    apply le_of_not_gt
    intro hbad
    have := large U.a U.b U.c U.d hc hd ha hbad
    omega
  · refine ⟨?_, hb.le⟩
    apply le_of_not_gt
    intro hbad
    have := large U.b U.a U.d U.c hd hc hb hbad
    omega

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma zeroC (rz : Red D n z) (ry : Red D n y) (j : Jump z y U)
    (c0 : U.c = 0) : U = one ∧ y = z := by
  have da : det U = U.a*U.d := by rw [det, c0, mul_zero, sub_zero]
  have du : det U = 1 := by
    have nn := mul_nonneg j.aa j.dd
    have unit := j.unit
    omega
  have ad : U.a*U.d = 1 := da.symm.trans du
  have dp : 1 ≤ U.d := by
    have dn := j.dd
    by_contra bad
    rw [show U.d = 0 by omega, mul_zero] at ad
    omega
  have ha : U.a = 1 := by
    have ub := mul_le_mul_of_nonneg_left dp j.aa
    rw [mul_one, ad] at ub
    have an := j.aa
    by_contra bad
    rw [show U.a = 0 by omega, zero_mul] at ad
    omega
  have hd : U.d = 1 := by
    rw [ha, one_mul] at ad
    exact ad
  have hf : z.F = y.F := by
    simpa [form, ha, c0, du] using j.left
  have mid : z.F*U.b-z.p = -y.p := by
    simpa [cross, ha, c0, hd, du] using j.mid
  have hb : U.b = 0 := by
    have bn := j.bb
    by_contra bad
    have lower := mul_le_mul_of_nonneg_left (show 1 ≤ U.b by omega) rz.fp.le
    rw [mul_one] at lower
    have gap := ry.gap
    have top := rz.top
    omega
  have hp : y.p = z.p := by
    rw [hb, mul_zero] at mid
    omega
  have hc : y.C = z.C := by
    have eq : -z.C = -y.C := by
      simpa [form, hb, hd, du] using j.right
    omega
  constructor
  · calc
      U = (⟨U.a,U.b,U.c,U.d⟩ : Mat) := rfl
      _ = one := by rw [ha, hb, c0, hd]; rfl
  · calc
      y = (⟨y.F,y.p,y.C⟩ : Form) := rfl
      _ = z := by rw [← hf, hp, hc]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma zeroD (base : Base D n) (rz : Red D n z) (ry : Red D n y)
    (j : Jump z y U) (d0 : U.d = 0) :
    U = front (digit n z) one ∧ y = step n z := by
  have bc : U.b * U.c = 1 := by
    have unit := j.unit
    unfold det at unit
    rw [d0, mul_zero] at unit
    have := mul_nonneg j.bb j.cc
    omega
  have bp : 1 ≤ U.b := by
    have := j.bb
    by_contra h
    rw [show U.b = 0 by omega, zero_mul] at bc
    omega
  have cp : 1 ≤ U.c := by
    have := j.cc
    by_contra h
    rw [show U.c = 0 by omega, mul_zero] at bc
    omega
  have b1 : U.b = 1 := by
    linarith only [bp, bc, mul_le_mul_of_nonneg_left cp j.bb]
  have c1 : U.c = 1 := by simpa [b1] using bc
  have dt : det U = -1 := by simp [det, b1, c1, d0]
  have right : z.F = y.C := by simpa [form, dt, b1, d0] using j.right
  have mid : z.F*U.a-z.p = y.p := by simpa [cross, dt, b1, c1, d0] using j.mid
  have left : z.F*U.a^2-2*z.p*U.a-z.C = -y.F := by
    simpa [form, dt, c1] using j.left
  have gap : n-y.p < y.C := by
    have bound := mul_le_mul_of_nonneg_left ry.cap (sub_nonneg.mpr ry.top)
    by_contra! h
    have low := mul_le_mul_of_nonneg_right h ry.fp.le
    linarith only [low, bound, ry.disc, base.lo]
  have digitEq : digit n z = U.a := by
    obtain ⟨_,lower,upper⟩ := digitFacts rz
    by_contra bad
    rcases lt_or_gt_of_ne bad with l | g
    · have h := mul_le_mul_of_nonneg_left (show digit n z + 1 ≤ U.a by omega) rz.fp.le
      linarith only [h,upper,mid,ry.top]
    · have h := mul_le_mul_of_nonneg_left (show U.a + 1 ≤ digit n z by omega) rz.fp.le
      linarith only [h,lower,mid,gap,right]
  constructor
  · rw [digitEq]
    calc
      U = (⟨U.a, 1, 1, 0⟩ : Mat) := by
        change Mat.mk U.a U.b U.c U.d = _
        rw [b1, c1, d0]
      _ = front U.a one := by simp [front, one]
  · have yf : y.F = z.C+2*z.p*U.a-z.F*U.a^2 := by linarith only [left]
    unfold step move
    rw [digitEq]
    change Form.mk y.F y.p y.C = _
    rw [yf, ← mid, ← right]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma peelJump (k : ℤ) (j : Jump z y U) (l : k*U.c ≤ U.a) (r : k*U.d ≤ U.b) :
    Jump (move z k) y (peel k U) := by
  have flip : det (peel k U) = -(det U) := by
    simp only [det, peel]
    ring
  refine ⟨j.cc, j.dd, sub_nonneg.mpr l, sub_nonneg.mpr r, ?_, ?_, ?_, ?_⟩
  · rw [flip]
    rcases j.unit with e | e <;> rw [e] <;> decide
  · calc
      _ = -(form z U.a U.c) := by
        simp only [form, move, peel]
        ring
      _ = _ := by rw [j.left, flip]; ring
  · calc
      _ = -(form z U.b U.d) := by
        simp only [form, move, peel]
        ring
      _ = _ := by rw [j.right, flip]; ring
  · calc
      _ = -(cross z U) := by
        simp only [cross, move, peel]
        ring
      _ = _ := by rw [j.mid, flip]; ring

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma peelWeight (k : ℤ) (j : Jump z y U) (pos : 0 < k)
    (hc : 0 < U.c) (hd : 0 < U.d) : weight (peel k U) < weight U := by
  have ha := j.aa
  have hb := j.bb
  have pc := mul_pos pos hc
  have pd := mul_pos pos hd
  simp only [weight, peel]
  omega

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma detPath (n : ℤ) (i : ℕ) (z : Form) :
    det (path n i z) = (-1 : ℤ)^i := by
  induction i generalizing z with
  | zero => simp [path, one, det]
  | succ i ih =>
    rw [path, pow_succ, ← ih (step n z)]
    simp only [det, front]
    ring

def advance (n : ℤ) : ℕ → Form → ℤ → ℤ → ℤ × ℤ
  | 0, _, r, t => (r, t)
  | i+1, z, r, t => advance n i (step n z) (r * digit n z + t) r

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma denomPath (n : ℤ) (i : ℕ) (z : Form) (r t : ℤ) :
    advance n i z r t =
      (r*(path n i z).a+t*(path n i z).c,
       r*(path n i z).b+t*(path n i z).d) := by
  induction i generalizing z r t with
  | zero => simp [advance, path, one]
  | succ i ih =>
    rw [advance, path, ih]
    apply Prod.ext <;> simp only [front] <;> ring

-- A nonempty block has a positive lower-left entry.
def pass (D n : ℤ) (z y : Form) (U : Mat) : Bool :=
  decide (
    (0 < z.F ∧ 0 < z.C ∧ n - z.F < z.p ∧ z.F ≤ n + z.p ∧
      z.p ≤ n ∧ z.p ^ 2 + z.F * z.C = D) ∧
    (0 < y.F ∧ 0 < y.C ∧ n - y.F < y.p ∧ y.F ≤ n + y.p ∧
      y.p ≤ n ∧ y.p ^ 2 + y.F * y.C = D) ∧
    0 ≤ U.a ∧ 0 ≤ U.b ∧ 0 < U.c ∧ 0 ≤ U.d ∧
    (det U = 1 ∨ det U = -1) ∧
    form z U.a U.c = det U * y.F ∧
    form z U.b U.d = -(det U) * y.C ∧
    cross z U = -(det U) * y.p)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma passSound (h : pass D n z y U = true) :
    Red D n z ∧ Red D n y ∧ Jump z y U := by
  unfold pass at h
  obtain ⟨⟨zf, zc, zg, zh, zt, zd⟩, ⟨yf, yc, yg, yh, yt, yd⟩,
    ha, hb, hc, hd, hu, hl, hr, hm⟩ := of_decide_eq_true h
  exact ⟨⟨zf, zc, zg, zh, zt, zd⟩, ⟨yf, yc, yg, yh, yt, yd⟩,
    ⟨ha, hb, le_of_lt hc, hd, hu, hl, hr, hm⟩⟩

end Pine

namespace Pine
variable {D n : ℤ} {z y : Form} {U : Mat}

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma attach (k : ℤ) (U : Mat) : front k (peel k U) = U := by
  simp [front, peel]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma cutColumns (base : Base D n) (rz : Red D n z) (ry : Red D n y)
    (j : Jump z y U) (hc : 0 < U.c) (hd : 0 < U.d) :
    digit n z*U.c ≤ U.a ∧ digit n z*U.d ≤ U.b := by
  apply noSplit _ j hc hd
  have floor := (digitFacts rz).2.1
  rcases j.unit with eq | eq
  · left
    apply columnGT base rz _ _ _ j.aa hc floor
    rw [j.left, eq, one_mul]
    exact ry.fp
  · right
    apply columnGT base rz _ _ _ j.bb hd floor
    rw [j.right, eq, neg_neg, one_mul]
    exact ry.cp

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem decompose (base : Base D n) (rz : Red D n z) (ry : Red D n y)
    (j : Jump z y U) :
    ∃ i : ℕ, y = (step n)^[i] z ∧ U = path n i z := by
  suffices aux : ∀ N : ℕ, ∀ (x : Form) (V : Mat), weight V < N → Red D n x →
      Jump x y V → ∃ i : ℕ, y = (step n)^[i] x ∧ V = path n i x from
    aux (weight U+1) z U (Nat.lt_succ_self _) rz j
  intro N
  induction N with
  | zero =>
    intro x V bound
    omega
  | succ N ih =>
    intro x V bound rx h
    by_cases c0 : V.c = 0
    · obtain ⟨eq,target⟩ := zeroC rx ry h c0
      exact ⟨0,target,eq⟩
    by_cases d0 : V.d = 0
    · obtain ⟨eq,target⟩ := zeroD base rx ry h d0
      exact ⟨1,target,eq⟩
    have hc : 0 < V.c := lt_of_le_of_ne h.cc (Ne.symm c0)
    have hd : 0 < V.d := lt_of_le_of_ne h.dd (Ne.symm d0)
    obtain ⟨l,r⟩ := cutColumns base rx ry h hc hd
    have small := peelWeight _ h (digitFacts rx).1 hc hd
    obtain ⟨i,fin,vu⟩ := ih (step n x) (peel (digit n x) V) (by omega)
      (redStep base rx) (peelJump _ h l r)
    refine ⟨i+1, ?_, ?_⟩
    · rw [Function.iterate_succ_apply, ← fin]
    · rw [path, ← vu, attach]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem jumpFacts (base : Base D n) (rz : Red D n z) (ry : Red D n y)
    (j : Jump z y U) :
    ∃ i : ℕ, y = (step n)^[i] z ∧ U = path n i z ∧ det U = (-1:ℤ)^i ∧
      ∀ r t : ℤ, advance n i z r t = (r*U.a+t*U.c,r*U.b+t*U.d) := by
  obtain ⟨i,eq,rfl⟩ := decompose base rz ry j
  exact ⟨i,eq,rfl,detPath n i z,denomPath n i z⟩

end Pine

namespace Pine
variable {D n : ℤ} {z y : Form} {U : Mat}

def natDigit (n : ℤ) (z : Form) := max 1 (digit n z).toNat

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma asInt (rz : Red D n z) : (natDigit n z : ℤ) = digit n z := by
  have pos := (digitFacts rz).1
  unfold natDigit
  rw [max_eq_right (by omega : 1 ≤ (digit n z).toNat)]
  omega

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma firstCol (base : Base D n) (i : ℕ) (rz : Red D n z) :
    ((Oak.col (step n) (natDigit n) i z).1 : ℤ) = (path n i z).a ∧
    ((Oak.col (step n) (natDigit n) i z).2 : ℤ) = (path n i z).c := by
  induction i generalizing z with
  | zero => simp [Oak.col,path,one]
  | succ i ih =>
    obtain ⟨a,c⟩ := ih (redStep base rz)
    rw [Oak.col, path]
    simp only [front, Nat.cast_add, Nat.cast_mul, asInt rz, a, c, and_self]

def book (n : ℤ) : ℕ → Form → List ℤ
  | 0, _ => []
  | i+1, z => z.F :: book n i (step n z)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma inBook (n : ℤ) (z : Form) (i j : ℕ) (le : j < i) :
    ((step n)^[j] z).F ∈ book n i z := by
  induction i generalizing j z with
  | zero => omega
  | succ i ih =>
    rw [book]
    cases j with
    | zero => exact List.mem_cons_self ..
    | succ j =>
      rw [Function.iterate_succ_apply]
      exact List.mem_cons.mpr (Or.inr (ih (step n z) j (by omega)))

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem clearForm (base : Base D n) (rz : Red D n z) (tgt : Form)
    (i bits : ℕ) (cut : (path n i z).a < (2:ℤ)^bits)
    (off : ((step n)^[i] z).F ∉ book n (2*bits) tgt) :
    ∀ j, j ≤ i → (step n)^[j] z ≠ tgt := by
  have natCut : (Oak.col (step n) (natDigit n) i z).1 < 2^bits := by
    rw [← (firstCol base i rz).1] at cut
    exact_mod_cast cut
  refine Oak.clear (step n) (natDigit n) (fun _ => le_max_left _ _) z tgt i bits natCut ?_
  intro j hj _ eq
  apply off
  rw [← eq]
  exact inBook n tgt _ j hj

def goal (D n m : ℤ) : Form :=
  let p := m*(n/m)
  ⟨m,p,(D-p^2)/m⟩

def lift (z : Form) (r t e : ℤ) : Larch.State :=
  ⟨z.F,z.p,z.C,r,t,e⟩

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma validOfAway (m s r t e : ℤ) (mp : 0 < m)
    (sg : s = 1 ∨ s = -1) (es : e = 1 ∨ e = -1)
    (rz : Red D n z) (away : z ≠ goal D n m) :
    Larch.valid D n m s (lift z r t e) := by
  obtain ⟨pos,lo,hi⟩ := digitFacts rz
  refine ⟨rz.fp,rz.top,rz.disc,pos,lo,hi,?_⟩
  change e*z.F = s*m → z.p % m ≠ 0
  intro hit rem
  have eqF : z.F = m := by
    have fp := rz.fp
    rcases es with rfl | rfl <;> rcases sg with rfl | rfl <;>
      simp only [neg_mul,one_mul] at hit <;> omega
  have div : m ∣ z.p := by
    refine ⟨z.p/m,?_⟩
    simpa [rem] using (Int.emod_add_mul_ediv z.p m).symm
  have eqp := ((Oak.target n z.F z.p m mp rz.gap rz.top).mp ⟨eqF,div⟩).2
  have eqC : z.C = (D-(m*(n/m))^2)/m := by
    rw [← eqp,← rz.disc,add_sub_cancel_left,eqF,Int.mul_ediv_cancel_left _ mp.ne']
  apply away
  calc
    z = ⟨z.F,z.p,z.C⟩ := rfl
    _ = goal D n m := by
      change (⟨z.F,z.p,z.C⟩ : Form) = ⟨m,m*(n/m),(D-(m*(n/m))^2)/m⟩
      rw [eqF,eqp,eqC]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma extendScan (base : Base D n) (m s W : ℤ) (mp : 0 < m) (sg : s=1 ∨ s= -1)
    (i : ℕ) (rz : Red D n z)
    (away : ∀ j, j ≤ i → (step n)^[j] z ≠ goal D n m) (r t : ℤ)
    (tail : ∃ K : ℕ, ∀ e : ℤ, e=1 ∨ e= -1 →
      Larch.scan D n m s W
        (lift ((step n)^[i] z) (advance n i z r t).1 (advance n i z r t).2 e) K = true) :
    ∃ K : ℕ, ∀ e : ℤ, e=1 ∨ e= -1 →
      Larch.scan D n m s W (lift z r t e) K = true := by
  induction i generalizing z r t with
  | zero => exact tail
  | succ i ih =>
    have nextAway : ∀ j, j ≤ i → (step n)^[j] (step n z) ≠ goal D n m := by
      intro j hj
      simpa only [Function.iterate_succ_apply] using away (j+1) (Nat.succ_le_succ hj)
    rw [Function.iterate_succ_apply, advance] at tail
    obtain ⟨K, rest⟩ := ih (z := step n z) (r := r*digit n z+t) (t := r)
      (redStep base rz) nextAway tail
    refine ⟨K+1, ?_⟩
    intro e es
    have val := validOfAway m s r t e mp sg es rz (away 0 (Nat.zero_le _))
    rw [Larch.scan, Bool.and_eq_true]
    exact ⟨decide_eq_true val, rest (-e) (by omega)⟩

end Pine

namespace Pine
variable {D n : ℤ} {z : Form}

def run (D n W : ℤ) (bits : ℕ) (xs : List ℤ) :
    List (Form × Mat) → Form → ℤ → ℤ → Bool
  | [], _, r, _ => decide (W < r)
  | (y,U) :: tail, z, r, t =>
    pass D n z y U && (decide (U.a < (2:ℤ)^bits) &&
    (decide (y.F ∉ xs) && run D n W bits xs tail y (r*U.a+t*U.c) (r*U.b+t*U.d)))

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem runSound (base : Base D n) (m s W : ℤ) (mp : 0 < m) (sg : s=1 ∨ s= -1)
    (bits : ℕ) (jumps : List (Form × Mat)) (r t : ℤ)
    (ok : run D n W bits (book n (2*bits) (goal D n m)) jumps z r t = true) :
    ∃ K : ℕ, ∀ e : ℤ, e=1 ∨ e= -1 →
      Larch.scan D n m s W (lift z r t e) K = true := by
  induction jumps generalizing z r t with
  | nil => exact ⟨0,fun _ _ => ok⟩
  | cons pair tail ih =>
    obtain ⟨y,U⟩ := pair
    rw [run, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at ok
    obtain ⟨check,small,miss,next⟩ := ok
    obtain ⟨rz,ry,h⟩ := passSound check
    obtain ⟨i,eq,mat,_,growth⟩ := jumpFacts base rz ry h
    have cap := of_decide_eq_true small
    have off := of_decide_eq_true miss
    rw [mat] at cap
    rw [eq] at off
    have safe := clearForm base rz (goal D n m) i bits cap off
    apply extendScan base m s W mp sg i rz safe r t
    rw [← eq, growth]
    exact ih (z:=y) _ _ next

def initial (D n : ℤ) : Form :=
  let v := Larch.advance n (Larch.start D)
  ⟨v.a,v.p,v.c⟩

def good (D n m s W : ℤ) (bits : ℕ) (jumps : List (Form × Mat)) :=
  decide (Larch.valid D n m s (Larch.start D)) &&
  run D n W bits (book n (2*bits) (goal D n m)) jumps (initial D n) 1 0

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem goodSound (base : Base D n) (m s W : ℤ) (mp : 0 < m) (sg : s=1 ∨ s= -1)
    (bits : ℕ) (jumps : List (Form × Mat))
    (ok : good D n m s W bits jumps = true) :
    ∃ K : ℕ, Larch.scan D n m s W (Larch.start D) K = true := by
  rw [good, Bool.and_eq_true] at ok
  obtain ⟨K,h⟩ := runSound base m s W mp sg bits jumps 1 0 ok.2
  have eq : Larch.advance n (Larch.start D) = lift (initial D n) 1 0 (-1) := by
    simp [initial,lift,Larch.advance,Larch.start]
  refine ⟨K+1, ?_⟩
  rw [Larch.scan,Bool.and_eq_true,eq]
  exact ⟨ok.1,h (-1) (Or.inr rfl)⟩

end Pine

namespace Pine

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem smallLeft (a b n W Z bits : ℕ) (js : List (Form × Mat))
    (low : 3 ≤ a) (gap : a < b)
    (odd : a%2=1) (odd' : b%2=1) (mn : a ≤ n)
    (lo : n^2 < a*b) (hi : a*b < (n+1)^2)
    (cut : Z < b*(W+1)^2+1)
    (test : good ↑(a*b:ℕ) n a (-1) W bits js = true)
    (u v : ℕ) (up : 0 < u) (vp : 0 < v) (height : b*v^2+1 ≤ Z) :
    a*u^2+2 ≠ b*v^2 := by
  intro hit
  have eq : (a:ℤ)*(u:ℤ)^2+2=(b:ℤ)*(v:ℤ)^2 := by exact_mod_cast hit
  have hc : b*v^2+1 ≤ Z := by exact height
  have hw : (b:ℤ)*(v:ℤ)^2+1 ≤ (Z:ℤ) := by exact_mod_cast hc
  have lower : (n:ℤ)^2 < ((a*b:ℕ):ℤ) := by exact_mod_cast lo
  have upper : ((a*b:ℕ):ℤ) < (n+1:ℤ)^2 := by exact_mod_cast hi
  have wc : (Z:ℤ)<(b:ℤ)*(W+1:ℤ)^2+1 := by exact_mod_cast cut
  have base : Base ((a*b:ℕ):ℤ) n := ⟨by omega,lower,upper⟩
  obtain ⟨N,ax⟩ := goodSound base a (-1) W (by omega) (by decide) bits js test
  rw [Nat.cast_mul] at ax lower upper
  exact Larch.exclude a b (-1) n W Z N (by omega) (by omega) (by omega)
    (by omega) (by decide) (by omega) lower upper (by omega) (by rw [show (2:ℤ)+(-1)=1 by decide]; exact wc) ax
    u v (by omega) (by omega) (by rw [show (2:ℤ)+(-1)=1 by decide]; exact hw) (by linarith only [eq])

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem smallRight (a b n W Z bits : ℕ) (js : List (Form × Mat))
    (low : 3 ≤ b) (gap : b < a)
    (odd : b%2=1) (odd' : a%2=1) (mn : b ≤ n)
    (lo : n^2 < b*a) (hi : b*a < (n+1)^2)
    (cut : Z < a*(W+1)^2+3)
    (test : good ↑(b*a:ℕ) n b (1) W bits js = true)
    (u v : ℕ) (up : 0 < u) (vp : 0 < v) (height : b*v^2+1 ≤ Z) :
    a*u^2+2 ≠ b*v^2 := by
  intro hit
  have eq : (a:ℤ)*(u:ℤ)^2+2=(b:ℤ)*(v:ℤ)^2 := by exact_mod_cast hit
  have hc : a*u^2+3 ≤ Z := by rw [← hit, Nat.add_assoc] at height; exact height
  have hw : (a:ℤ)*(u:ℤ)^2+3 ≤ (Z:ℤ) := by exact_mod_cast hc
  have lower : (n:ℤ)^2 < ((b*a:ℕ):ℤ) := by exact_mod_cast lo
  have upper : ((b*a:ℕ):ℤ) < (n+1:ℤ)^2 := by exact_mod_cast hi
  have wc : (Z:ℤ)<(a:ℤ)*(W+1:ℤ)^2+3 := by exact_mod_cast cut
  have base : Base ((b*a:ℕ):ℤ) n := ⟨by omega,lower,upper⟩
  obtain ⟨N,ax⟩ := goodSound base b (1) W (by omega) (by decide) bits js test
  rw [Nat.cast_mul] at ax lower upper
  exact Larch.exclude b a (1) n W Z N (by omega) (by omega) (by omega)
    (by omega) (by decide) (by omega) lower upper (by omega) (by rw [show (2:ℤ)+(1)=3 by decide]; exact wc) ax
    v u (by omega) (by omega) (by rw [show (2:ℤ)+(1)=3 by decide]; exact hw) (by linarith only [eq])

end Pine

namespace Pine
variable {D n : ℤ} {z : Form}

-- Any function which marks all the book values can certify absence.
def thin (D n W : ℤ) (bits : ℕ) (marked : ℤ → Bool) :
    List (Form × Mat) → Form → ℤ → ℤ → Bool
  | [], _, r, _ => decide (W < r)
  | (y,U) :: tail, z, r, t =>
    pass D n z y U && (decide (U.a < (2:ℤ)^bits) &&
    (!marked y.F && thin D n W bits marked tail y (r*U.a+t*U.c) (r*U.b+t*U.d)))

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem thinSound (W : ℤ) (bits : ℕ) (marked : ℤ → Bool) (xs : List ℤ)
    (all : xs.all marked = true)
    (jumps : List (Form × Mat)) (r t : ℤ)
    (ok : thin D n W bits marked jumps z r t = true) :
    run D n W bits xs jumps z r t = true := by
  induction jumps generalizing z r t with
  | nil => exact ok
  | cons pair tail ih =>
    obtain ⟨y,U⟩ := pair
    rw [thin, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at ok
    obtain ⟨check,small,miss,next⟩ := ok
    rw [run, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨check,small,decide_eq_true ?_,ih (z:=y) _ _ next⟩
    intro mem
    have found := List.all_eq_true.mp all y.F mem
    simp [found] at miss

def mark (size mask : ℕ) (x : ℤ) : Bool :=
  ((mask / 2^(x.toNat%size)) % 2 == 1)

def quick (D n m s W : ℤ) (bits size mask : ℕ) (jumps : List (Form × Mat)) :=
  decide (Larch.valid D n m s (Larch.start D)) &&
  ((book n (2*bits) (goal D n m)).all (mark size mask) &&
   thin D n W bits (mark size mask) jumps (initial D n) 1 0)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem quickSound (D n m s W : ℤ) (bits size mask : ℕ) (jumps : List (Form × Mat))
    (ok : quick D n m s W bits size mask jumps = true) :
    good D n m s W bits jumps = true := by
  rw [quick, Bool.and_eq_true, Bool.and_eq_true] at ok
  rw [good, Bool.and_eq_true]
  exact ⟨ok.1,thinSound W bits _ _ ok.2.1 jumps 1 0 ok.2.2⟩

end Pine

namespace Hazel

structure Block where
  y : Pine.Form
  U : Pine.Mat
  gain : ℕ

def view (z : HazelLite.Form) : Pine.Form := ⟨z.F,z.p,z.C⟩
def liftMat (u : HazelLite.Mat) : Pine.Mat := ⟨u.a,u.b,u.c,u.d⟩
def convertBlock (b : HazelLite.Block) : Block := ⟨view b.y,liftMat b.U,b.gain⟩

def safeBlocks (D n : ℤ) (bits : ℕ) (xs : List ℤ) (z : Pine.Form)
    (bs : List Block) : Prop :=
  match bs with
  | [] => True
  | b :: tail =>
    Pine.pass D n z b.y b.U = true ∧ b.U.a < (2:ℤ)^bits ∧ b.y.F ∉ xs ∧
      (2:ℤ)^b.gain ≤ b.U.a ∧ safeBlocks D n bits xs b.y tail

def totalGain : List Block → ℕ
  | [] => 0
  | b :: tail => b.gain + totalGain tail

-- A suffix multiplies the first coordinate by at least its certified power.
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma runWithGain (D n W : ℤ) (bits : ℕ) (xs : List ℤ) (z : Pine.Form)
    (bs : List Block) (r t : ℤ) (ok : safeBlocks D n bits xs z bs)
    (rn : 0 ≤ r) (tn : 0 ≤ t) (large : W < r * (2:ℤ)^totalGain bs) :
    Pine.run D n W bits xs (bs.map (fun b => (b.y,b.U))) z r t = true := by
  induction bs generalizing z r t with
  | nil =>
    rw [totalGain, pow_zero, mul_one] at large
    exact decide_eq_true large
  | cons b tail ih =>
    rw [safeBlocks] at ok
    obtain ⟨check,small,miss,gain,rest⟩ := ok
    have jump := (Pine.passSound check).2.2
    rw [List.map_cons, Pine.run, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨check, decide_eq_true small, decide_eq_true miss, ?_⟩
    refine ih (z := b.y) (r := r*b.U.a+t*b.U.c) (t := r*b.U.b+t*b.U.d) rest ?_ ?_ ?_
    · exact add_nonneg (mul_nonneg rn jump.aa) (mul_nonneg tn jump.cc)
    · exact add_nonneg (mul_nonneg rn jump.bb) (mul_nonneg tn jump.dd)
    · rw [totalGain, pow_add, ← mul_assoc] at large
      have step : r*(2:ℤ)^b.gain ≤ r*b.U.a+t*b.U.c :=
        (mul_le_mul_of_nonneg_left gain rn).trans (le_add_of_nonneg_right (mul_nonneg tn jump.cc))
      exact lt_of_lt_of_le large
        (mul_le_mul_of_nonneg_right step (pow_nonneg (by decide : (0:ℤ) ≤ 2) _))

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem runFrom (D n : ℤ) (bits : ℕ) (xs : List ℤ) (z : Pine.Form) (bs : List Block)
    (Wexp : ℕ) (ok : safeBlocks D n bits xs z bs) (large : Wexp < totalGain bs) :
    Pine.run D n ((2:ℤ)^Wexp) bits xs (bs.map (fun b => (b.y,b.U))) z 1 0 = true := by
  refine runWithGain D n _ bits xs z bs 1 0 ok (by decide) (by decide) ?_
  rw [one_mul]
  exact pow_lt_pow_right₀ (by decide : (1:ℤ) < 2) large

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban (a b n L bits : ℕ) (js : List (Pine.Form × Pine.Mat))
    (am : a%8=5) (bm : b%8=7) (even : L%2=0) (mn : min a b ≤ n)
    (lo : n^2 < a*b) (hi : a*b < (n+1)^2)
    (test : Pine.good ↑(a*b:ℕ) n (min a b) (if a<b then (-1:ℤ) else 1)
      ↑(2^(L/2):ℕ) bits js = true)
    (u v : ℕ) (up : 0<u) (vp : 0<v) (height : b*v^2+1 ≤ 2^L) :
    a*u^2+2 ≠ b*v^2 := by
  let W : ℕ := 2^(L/2)
  have cut (m : ℕ) (pos : 0 < m) : 2^L ≤ m*(W+1)^2 := by
    calc
      2^L = W^2 := by
        unfold W
        rw [← pow_mul, show L/2*2 = L by omega]
      _ ≤ (W+1)^2 := Nat.pow_le_pow_left (Nat.le_succ W) 2
      _ ≤ m*(W+1)^2 := by
        simpa only [one_mul] using Nat.mul_le_mul_right ((W+1)^2) (show 1 ≤ m by omega)
  by_cases lt : a < b
  · rw [min_eq_left lt.le] at mn
    rw [if_pos lt] at test
    first
    | rw [min_eq_left lt.le] at test
    | rw [min_eq_left (show (a:ℤ) ≤ b by omega)] at test
    exact Pine.smallLeft a b n W (2^L) bits js (by omega) lt (by omega) (by omega)
      mn lo hi (Nat.lt_succ_of_le (cut b (by omega))) test u v up vp height
  · have gt : b < a := by omega
    rw [min_eq_right gt.le] at mn
    rw [if_neg lt] at test
    first
    | rw [min_eq_right gt.le] at test
    | rw [min_eq_right (show (b:ℤ) ≤ a by omega)] at test
    rw [Nat.mul_comm a b] at lo hi test
    have hc := cut a (by omega)
    exact Pine.smallRight a b n W (2^L) bits js (by omega) gt (by omega) (by omega)
      mn lo hi (by omega) test u v up vp height

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem watchSound (n : ℤ) (h : HazelLite.Mask) (count : ℕ) (z : HazelLite.Form)
    (ok : HazelLite.watch n h count z = true) :
    (Pine.book n count (view z)).all (HazelLite.mark h) = true := by
  induction count generalizing z with
  | zero => rfl
  | succ i ih =>
    rw [HazelLite.watch, Bool.and_eq_true] at ok
    change (HazelLite.mark h z.F &&
      (Pine.book n i (view (HazelLite.step n z))).all (HazelLite.mark h)) = true
    rw [Bool.and_eq_true]
    exact ⟨ok.1, ih (HazelLite.step n z) ok.2⟩

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem totalEq (bs : List HazelLite.Block) :
    totalGain (bs.map convertBlock) = HazelLite.total bs := by
  induction bs with
  | nil => rfl
  | cons b tail ih =>
    rw [List.map_cons, totalGain, HazelLite.total, ih]
    rfl

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem scanSound (D n : ℤ) (bits : ℕ) (h : HazelLite.Mask)
    (xs : List ℤ) (marked : xs.all (HazelLite.mark h) = true)
    (z : HazelLite.Form) (bs : List HazelLite.Block)
    (ok : HazelLite.scan D n bits h z bs = true) :
    safeBlocks D n bits xs (view z) (bs.map convertBlock) := by
  induction bs generalizing z with
  | nil => exact True.intro
  | cons b tail ih =>
    rw [HazelLite.scan, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true, Bool.and_eq_true] at ok
    obtain ⟨valid,small,miss,gain,next⟩ := ok
    rw [List.map_cons,safeBlocks]
    refine ⟨valid,of_decide_eq_true small,?_,of_decide_eq_true gain,ih b.y next⟩
    intro mem
    have present := List.all_eq_true.mp marked b.y.F mem
    simp [present] at miss

def Excluded (a b L : ℕ) : Prop :=
  ∀ u v : ℕ, 0 < u → 0 < v → b*v^2+1 ≤ 2^L → a*u^2+2 ≠ b*v^2

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem sound (a b n L bits : ℕ) (h : HazelLite.Mask) (bs : List HazelLite.Block)
    (ok : HazelLite.checked a b n L bits h bs = true) : Excluded a b L := by
  unfold HazelLite.checked at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨arith,start,book,steps,high⟩ := ok
  obtain ⟨am,bm,even,mn,lo,hi⟩ := of_decide_eq_true arith
  let D : ℤ := ↑(a*b : ℕ)
  let m : ℤ := ↑(min a b)
  have memo := watchSound n h (2*bits) (HazelLite.goal D n m) book
  have certified := scanSound D n bits h _ memo (HazelLite.initial D n) bs steps
  have lower : L/2 < totalGain (bs.map convertBlock) := by
    rw [totalEq]
    exact of_decide_eq_true high
  have proof := runFrom D n bits _ _ _ (L/2) certified lower
  refine ban a b n L bits ((bs.map convertBlock).map (fun b => (b.y,b.U))) am bm even mn lo hi ?_
  have cm : min (a:ℤ) b = ↑(min a b : ℕ) := by omega
  rw [Pine.good, Bool.and_eq_true, Nat.cast_pow, Nat.cast_ofNat, cm]
  exact ⟨start,proof⟩

end Hazel

namespace Fir
abbrev Pair := ℕ × ℕ
def UnitP (D : ℕ) (u : Pair) : Prop :=
  0 < u.1 ∧ 0 < u.2 ∧ u.1^2 = 1 + D*u.2^2

def mul (D : ℕ) (x y : Pair) : Pair :=
  (x.1*y.1+D*x.2*y.2,x.1*y.2+x.2*y.1)

def power (D : ℕ) (x : Pair) : ℕ → Pair
  | 0 => (1,0)
  | j+1 => mul D (power D x j) x

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem powerOne (D : ℕ) (x : Pair) : power D x 1 = x := by
  simp [power,mul]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem assocMul (D : ℕ) (x y z : Pair) :
    mul D (mul D x y) z = mul D x (mul D y z) := by
  apply Prod.ext <;> simp only [mul] <;> ring

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem addPower (D : ℕ) (x : Pair) (i j : ℕ) :
    power D x (i+j) = mul D (power D x i) (power D x j) := by
  induction j with
  | zero => simp [power,mul]
  | succ j ih => rw [Nat.add_succ, power, ih, assocMul, power]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem mulPower (D : ℕ) (x : Pair) (i j : ℕ) :
    power D x (i*j) = power D (power D x i) j := by
  induction j with
  | zero => simp [power]
  | succ j ih =>
    rw [Nat.mul_succ, addPower, ih]
    rfl

-- The first coordinate dominates every product of first coordinates.
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem growth (D b : ℕ) (w : Pair) (unit : UnitP D w)
    (floorD : (2^b)^2 ≤ D) (n : ℕ) :
    2^(b*n) ≤ (power D w n).1 := by
  have lower : 2^b ≤ w.1 := by
    have ge : 1 ≤ w.2^2 := Nat.pow_pos unit.2.1
    have h := Nat.le_trans floorD (Nat.le_mul_of_pos_right D ge)
    have ht := unit.2.2
    by_contra fail
    have tr := Nat.mul_self_lt_mul_self (Nat.lt_of_not_ge fail)
    rw [← pow_two,← pow_two] at tr
    omega
  induction n with
  | zero => simp [power]
  | succ n ih =>
    rw [Nat.mul_succ, pow_add, power]
    exact Nat.le_trans (Nat.mul_le_mul ih lower) (Nat.le_add_right _ _)

end Fir

namespace Fir

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem sqStrict {x y : ℕ} (px : 0 < x) (h : x < y) : x^2 < y^2 := by
  rw [pow_two, pow_two]
  exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_left h px)
    (Nat.mul_lt_mul_of_pos_right h (Nat.lt_trans px h))

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem sameUnit (D : ℕ) (u v : Pair) (dp : 0 < D)
    (hu : UnitP D u) (hv : UnitP D v) (eq : u.1 = v.1) : u = v := by
  have h : 1 + D*u.2^2 = 1 + D*v.2^2 := by
    rw [← hu.2.2, ← hv.2.2, eq]
  have s : u.2^2 = v.2^2 := Nat.eq_of_mul_eq_mul_left dp (Nat.add_left_cancel h)
  refine Prod.ext eq ?_
  rcases lt_trichotomy u.2 v.2 with l | e | g
  · exact ((ne_of_lt (sqStrict hu.2.1 l)) s).elim
  · exact e
  · exact ((ne_of_lt (sqStrict hv.2.1 g)) s.symm).elim

-- For x > c, the quotient (x + y√D)/(c + d√D) has two positive
-- coordinates. Establish the strict comparisons before subtracting.
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem unitQuotient (D : ℕ) (u v : Pair) (dp : 0 < D)
    (hu : UnitP D u) (hv : UnitP D v) (lt : v.1 < u.1) :
    ∃ q : Pair, UnitP D q ∧ q.1 < u.1 ∧ u = mul D q v := by
  obtain ⟨x,y⟩ := u
  obtain ⟨c,d⟩ := v
  change c < x at lt
  change 0 < x ∧ 0 < y ∧ x^2 = 1 + D*y^2 at hu
  change 0 < c ∧ 0 < d ∧ c^2 = 1 + D*d^2 at hv
  obtain ⟨xp,_,hx⟩ := hu
  obtain ⟨cp,dp',hc⟩ := hv
  have gap : d^2 < y^2 := by
    have cmp := sqStrict cp lt
    by_contra bad
    have rev := Nat.mul_le_mul_left D (le_of_not_gt bad)
    omega
  have hr : D*y*d < x*c := by
    have diff : (x*c)^2 = (D*y*d)^2 + (x^2 + D*d^2) := by
      calc
        _ = (1 + D*y^2)*(1 + D*d^2) := by rw [Nat.mul_pow x, hx, hc]
        _ = _ := by rw [hx]; ring
    by_contra bad
    have rev := Nat.pow_le_pow_left (le_of_not_gt bad) 2
    have pos := Nat.mul_pos xp xp
    rw [← pow_two] at pos
    omega
  have hs : x*d < c*y := by
    have diff : (c*y)^2 + d^2 = (x*d)^2 + y^2 := by
      rw [Nat.mul_pow c, Nat.mul_pow x, hc, hx]
      ring
    by_contra bad
    have rev := Nat.pow_le_pow_left (le_of_not_gt bad) 2
    omega
  let r := x*c - D*y*d
  let s := c*y - x*d
  have rp : 0 < r := Nat.sub_pos_of_lt hr
  have sp : 0 < s := Nat.sub_pos_of_lt hs
  have er : r + D*y*d = x*c := Nat.sub_add_cancel hr.le
  have es : s + x*d = c*y := Nat.sub_add_cancel hs.le
  have ex : r*c + D*s*d = x := by
    have e : r*c + D*s*d + (D*y*d*c + D*(x*d)*d) =
        x + (D*y*d*c + D*(x*d)*d) := by
      calc
        _ = (r + D*y*d)*c + D*(s + x*d)*d := by ring
        _ = x*c*c + D*(c*y)*d := by rw [er, es]
        _ = x*c^2 + D*(c*y)*d := by ring
        _ = _ := by rw [hc]; ring
    exact Nat.add_right_cancel e
  have ey : r*d + s*c = y := by
    have e : r*d + s*c + (D*y*d*d + x*d*c) =
        y + (D*y*d*d + x*d*c) := by
      calc
        _ = (r + D*y*d)*d + (s + x*d)*c := by ring
        _ = x*c*d + c*y*c := by rw [er, es]
        _ = x*c*d + c^2*y := by ring
        _ = _ := by rw [hc]; ring
    exact Nat.add_right_cancel e
  have norm : r^2 = 1 + D*s^2 := by
    have e : (r*c + D*s*d)^2 + D*s^2 = r^2 + D*(r*d + s*c)^2 := by
      calc
        _ = r^2*c^2 + 2*r*c*D*s*d + D^2*s^2*d^2 + D*s^2 := by ring
        _ = r^2 + 2*r*c*D*s*d + D*r^2*d^2 + D*s^2*c^2 := by rw [hc]; ring
        _ = _ := by ring
    rw [ex, ey, hx] at e
    omega
  have small : r < x := by
    have bound : r ≤ r*c := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left r (show 1 ≤ c from cp)
    have pos := Nat.mul_pos (Nat.mul_pos dp sp) dp'
    omega
  refine ⟨(r,s), ⟨rp,sp,norm⟩, small, ?_⟩
  change (x,y) = (r*c + D*s*d, r*d + s*c)
  rw [ex, ey]

private abbrev CommonBase (D : ℕ) (u v : Pair) : Prop :=
  ∃ w : Pair, UnitP D w ∧ ∃ i j : ℕ, 0 < i ∧ 0 < j ∧
    u = power D w i ∧ v = power D w j

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem sharedBound (D : ℕ) (dp : 0 < D) (N : ℕ) :
    ∀ u v : Pair, UnitP D u → UnitP D v → u.1 + v.1 ≤ N → CommonBase D u v := by
  induction N with
  | zero =>
    intro u v hu hv bound
    have pos := hu.1
    omega
  | succ N ih =>
    have down (u v : Pair) (hu : UnitP D u) (hv : UnitP D v)
        (bound : u.1 + v.1 ≤ N+1) (lt : v.1 < u.1) : CommonBase D u v := by
      obtain ⟨q,hq,small,eq⟩ := unitQuotient D u v dp hu hv lt
      obtain ⟨w,hw,i,j,hi,hj,qi,vj⟩ := ih q v hq hv (by omega)
      refine ⟨w,hw,i+j,j,by omega,hj,?_,vj⟩
      rw [addPower, ← qi, ← vj]
      exact eq
    intro u v hu hv bound
    rcases lt_trichotomy v.1 u.1 with lt | eq | gt
    · exact down u v hu hv bound lt
    · have h := sameUnit D v u dp hv hu eq
      exact ⟨u,hu,1,1,by decide,by decide,(powerOne D u).symm,
        h.trans (powerOne D u).symm⟩
    · obtain ⟨w,hw,i,j,hi,hj,vi,uj⟩ := down v u hv hu (by omega) gt
      exact ⟨w,hw,j,i,hj,hi,uj,vi⟩

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem common (D : ℕ) (u v : Pair) (dp : 0 < D)
    (hu : UnitP D u) (hv : UnitP D v) :
    ∃ w : Pair, UnitP D w ∧ ∃ i j : ℕ, 0 < i ∧ 0 < j ∧
      u = power D w i ∧ v = power D w j :=
  sharedBound D dp (u.1 + v.1) u v hu hv (le_refl _)

end Fir

namespace Fir

def reduce (p : ℕ) (u : Pair) : Pair := (u.1%p, u.2%p)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem addmod (a b p : ℕ) : (a%p+b%p)%p = (a+b)%p :=
  (Nat.add_mod a b p).symm

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem mulmod (a b p : ℕ) : (a%p*(b%p))%p = (a*b)%p :=
  (Nat.mul_mod a b p).symm

def advance (D p : ℕ) (x y : Pair) : Pair :=
  (((x.1*y.1)%p + (D%p*((x.2*y.2)%p))%p)%p,
   ((x.1*y.2)%p + (x.2*y.1)%p)%p)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem reduceMul (D p : ℕ) (x y : Pair) :
    advance D p (reduce p x) (reduce p y) = reduce p (mul D x y) := by
  simp only [advance, reduce, mul, mulmod, addmod, Nat.mul_assoc]

def walk (D p : ℕ) (z : Pair) : ℕ → Pair
  | 0 => reduce p (1,0)
  | j+1 => advance D p (walk D p z j) z

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem walkPower (D p : ℕ) (x : Pair) (n : ℕ) :
    walk D p (reduce p x) n = reduce p (power D x n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walk, ih, reduceMul, power]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem reduceId (D p : ℕ) (x : Pair) :
    advance D p (reduce p x) (reduce p (1,0)) = reduce p x := by
  rw [reduceMul]
  simp [mul]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem period (D p t : ℕ) (x : Pair)
    (test : walk D p (reduce p x) t = reduce p (1,0)) (n : ℕ) :
    walk D p (reduce p x) (n%t) = reduce p (power D x n) := by
  rw [walkPower] at test ⊢
  have rep (k : ℕ) : reduce p (power D x (t*k)) = reduce p (1,0) := by
    induction k with
    | zero => simp [power]
    | succ k ih => rw [Nat.mul_succ, addPower, ← reduceMul, ih, test, reduceId]
  calc
    _ = reduce p (mul D (power D x (n%t)) (power D x (t*(n/t)))) := by
      rw [← reduceMul, rep, reduceId]
    _ = _ := by rw [← addPower, Nat.mod_add_div]

def test (D p e : ℕ) (z : Pair) : Bool :=
  decide (0 < e) && decide (walk D p z (2*e) = reduce p (1,0)) &&
    (List.range (2*e)).all (fun n => decide (n%e=0 ∨ (walk D p z n).2 ≠ 0))

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem forced (D p e : ℕ) (x : Pair)
    (ok : test D p e (reduce p x) = true) (n : ℕ)
    (zero : p ∣ (power D x n).2) : e ∣ n := by
  unfold test at ok
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at ok
  have lt := Nat.mod_lt n (show 0 < 2*e by have := ok.1.1; omega)
  have pick := List.all_eq_true.mp ok.2 _ (List.mem_range.mpr lt)
  have z : (walk D p (reduce p x) (n%(2*e))).2 = 0 := by
    rw [period D p (2*e) x ok.1.2]
    exact Nat.mod_eq_zero_of_dvd zero
  have divides : e ∣ n%(2*e) := Nat.dvd_of_mod_eq_zero
    ((of_decide_eq_true pick).resolve_right (fun h => h z))
  rw [← Nat.mod_add_div n (2*e)]
  exact Nat.dvd_add divides (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left e 2) _)

end Fir

namespace IrisGrow

abbrev Pair := Nat × Nat

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem unit (A B x y z t : Int) (e : A*x^2+2 = B*y^2) (f : A*z^2+2 = B*t^2) :
    A*((A*x^2+1)*z+B*(x*y)*t)^2+2 = B*(A*(x*y)*z+(A*x^2+1)*t)^2 := by
  have n : (A*x^2+1)^2 - A*B*(x*y)^2 = 1 := by
    calc
      _ = 1 + A*x^2*(A*x^2+2-B*y^2) := by grind only
      _ = 1 := by rw [e,Int.sub_self,Int.mul_zero,Int.add_zero]
  have prod (c d : Int) :
      B*(A*d*z+c*t)^2-A*(c*z+B*d*t)^2 =
       (c^2-A*B*d^2)*(B*t^2-A*z^2) := by grind only
  have h := prod (A*x^2+1) (x*y)
  rw [n,show B*t^2-A*z^2 = 2 by omega] at h
  omega

private def plus (m x y : Nat) := (x+y)%m
private def times (m x y : Nat) := (x*y)%m
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem pa (m x y : Nat) : plus m (x%m) (y%m) = (x+y)%m := (Nat.add_mod x y m).symm
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem pm (m x y : Nat) : times m (x%m) (y%m) = (x*y)%m := (Nat.mul_mod x y m).symm

-- On residues this multiplies the second point by the norm-one unit of the first.
def step (A B m : Nat) (r s : Pair) : Pair :=
  let c := plus m (times m (A%m) (times m r.1 r.1)) (1%m)
  let d := times m r.1 r.2
  (plus m (times m c s.1) (times m (times m (B%m) d) s.2),
   plus m (times m (times m (A%m) d) s.1) (times m c s.2))

def Realizes (A B L m : Nat) (r : Pair) : Prop :=
  ∃ x y : Nat, 0 < x ∧ 0 < y ∧ A*x^2+2 = B*y^2 ∧ 2^L < B*y^2+1 ∧ (x%m,y%m) = r

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem grow {A B L m : Nat} {r s : Pair} (hr : Realizes A B L m r) (hs : Realizes A B L m s) :
    Realizes A B L m (step A B m r s) := by
  obtain ⟨x,y,xp,yp,e,_,rfl⟩ := hr
  obtain ⟨z,t,zp,tp,f,top,rfl⟩ := hs
  have cp : 0 < A*x^2+1 := Nat.succ_pos _
  have lt := Nat.mul_pos cp zp
  have rt := Nat.mul_pos cp tp
  have mono : t ≤ A*(x*y)*z+(A*x^2+1)*t := by
    have := Nat.le_mul_of_pos_left t cp
    omega
  refine ⟨(A*x^2+1)*z+B*(x*y)*t,A*(x*y)*z+(A*x^2+1)*t,by omega,by omega,?_,?_,?_⟩
  · have e' := congrArg (fun n : Nat => (n:Int)) e
    have f' := congrArg (fun n : Nat => (n:Int)) f
    simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow] at e' f'
    apply Int.ofNat_inj.mp
    simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
    exact unit A B x y z t e' f'
  · exact Nat.lt_of_lt_of_le top
      (Nat.add_le_add_right (Nat.mul_le_mul_left B (Nat.pow_le_pow_left mono 2)) 1)
  · simp only [step,pa,pm,Nat.pow_two]

def walk (A B m : Nat) (r : Pair) : List Bool → Pair
  | [] => r
  | b::bs =>
    let s := walk A B m r bs
    if b then step A B m s r else step A B m r s

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem path {A B L m : Nat} {r : Pair} (h : Realizes A B L m r) (bs : List Bool) :
    Realizes A B L m (walk A B m r bs) := by
  induction bs with
  | nil => exact h
  | cons b bs ih =>
    cases b
    · exact grow h ih
    · exact grow ih h

def Above (a b L : Nat) : Prop :=
  ∃ u v : Nat, 0 < u ∧ 0 < v ∧ a*u^2+2 = b*v^2 ∧ 2^L < b*v^2+1

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem lift (A B h k L : Nat) (r : Pair) (bs : List Bool)
    (seed : Realizes A B L (h*k) r)
    (ok : let s := walk A B (h*k) r bs
          h ∣ s.1 ∧ k ∣ s.2) : Above (A*h^2) (B*k^2) L := by
  obtain ⟨x,y,xp,yp,eq,top,vals⟩ := path seed bs
  have dh : h ∣ x%(h*k) := by have w := ok.1; rw [← vals] at w; exact w
  have dk : k ∣ y%(h*k) := by have w := ok.2; rw [← vals] at w; exact w
  have helper (q s a : Nat) (div : q ∣ s) (d : q ∣ a%s) : q ∣ a := by
    rw [← Nat.mod_add_div a s]
    exact Nat.dvd_add d (Nat.dvd_mul_right_of_dvd div _)
  obtain ⟨u,ux⟩ := helper h (h*k) x (Nat.dvd_mul_right h k) dh
  obtain ⟨v,vy⟩ := helper k (h*k) y (Nat.dvd_mul_left k h) dk
  subst x
  subst y
  have up : 0 < u := Nat.pos_of_ne_zero (by intro hu; rw [hu,Nat.mul_zero] at xp; omega)
  have vp : 0 < v := Nat.pos_of_ne_zero (by intro hv; rw [hv,Nat.mul_zero] at yp; omega)
  refine ⟨u,v,up,vp,?_,?_⟩
  · simpa only [Nat.mul_pow,Nat.mul_assoc] using eq
  · simpa only [Nat.mul_pow,Nat.mul_assoc] using top

end IrisGrow

namespace Fir

def multiple : List Pair → ℕ
  | [] => 1
  | (_,e)::cs => Nat.lcm e (multiple cs)

def checks (D m : ℕ) (u : Pair) (cs : List Pair) : Bool :=
  cs.all (fun c => decide (c.1 ∣ m) && test D c.1 c.2 (reduce c.1 u))

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem allForced (D m : ℕ) (x : Pair) (cs : List Pair)
    (ok : checks D m (reduce m x) cs = true) (n : ℕ)
    (zero : m ∣ (power D x n).2) : multiple cs ∣ n := by
  induction cs with
  | nil => exact one_dvd _
  | cons c tail ih =>
    obtain ⟨p,e⟩ := c
    unfold checks at ok
    rw [List.all_cons, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
    have d : p ∣ m := ok.1.1
    have r : reduce p (reduce m x) = reduce p x := by
      simp only [reduce, Nat.mod_mod_of_dvd _ d]
    rw [multiple]
    refine Nat.lcm_dvd ?_ (ih ok.2)
    apply forced D p e x _ n (Nat.dvd_trans d zero)
    rw [← r]
    exact ok.1.2

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem stays (D m : ℕ) (y : Pair) (z : m ∣ y.2) (i : ℕ) :
    m ∣ (power D y i).2 := by
  induction i with
  | zero => exact dvd_zero m
  | succ i ih =>
    rw [power]
    exact Nat.dvd_add (Nat.dvd_mul_left_of_dvd z _) (Nat.dvd_mul_right_of_dvd ih _)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem estimate (D b m : ℕ) (x y : Pair) (cs : List Pair) (dp : 0 < D)
    (hx : UnitP D x) (hy : UnitP D y) (z : m ∣ y.2)
    (floorD : (2^b)^2 ≤ D)
    (ok : checks D m (reduce m x) cs = true) :
    2^(b*multiple cs) ≤ y.1 := by
  obtain ⟨w,hw,i,j,_,jp,hi,hj⟩ := common D x y dp hx hy
  have eq : power D x j = power D y i := by
    rw [hi,hj,← mulPower,← mulPower,Nat.mul_comm i j]
  have zero : m ∣ (power D x j).2 := by rw [eq]; exact stays D m y z i
  have low := Nat.le_of_dvd jp (allForced D m x cs ok j zero)
  rw [hj]
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.mul_le_mul_left b low)) (growth D b w hw floorD j)

def point (a x y : ℕ) : Pair := (a*x^2+1,x*y)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem isUnit (a b x y : ℕ) (xp : 0 < x) (yp : 0 < y)
    (eq : a*x^2+2=b*y^2) : UnitP (a*b) (point a x y) := by
  refine ⟨Nat.succ_pos _,Nat.mul_pos xp yp,?_⟩
  change (a*x^2+1)^2=1+a*b*(x*y)^2
  calc
    _ = 1+a*x^2*(a*x^2+2) := by ring
    _ = _ := by rw [eq]; ring

def initial (a m : ℕ) (r : Pair) : Pair :=
  (((a%m*((r.1*r.1)%m))%m + 1%m)%m,(r.1*r.2)%m)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem initialPoint (a m x y : ℕ) :
    initial a m (x%m,y%m) = reduce m (point a x y) := by
  have mm (c d : ℕ) : (c%m*(d%m))%m = (c*d)%m := (Nat.mul_mod _ _ _).symm
  have ad (c d : ℕ) : (c%m+d%m)%m = (c+d)%m := (Nat.add_mod _ _ _).symm
  simp only [initial,reduce,point,Nat.pow_two,mm,ad]

def Excludes (a b L : ℕ) : Prop :=
  ∀ u v : ℕ, 0 < u → 0 < v → b*v^2+1 ≤ 2^L → a*u^2+2 ≠ b*v^2

-- A witness for the unscaled equation puts a lower bound on *all*
-- positive solutions of the scaled one. No minimality of the seed is needed.
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem amplify (a b h k L B M : ℕ) (r : Pair) (cs : List Pair)
    (seed : IrisGrow.Realizes a b L (h*k) r)
    (ok : 0 < a*b ∧ 0 < h ∧ 0 < k ∧ (2^B)^2 ≤ a*b ∧ M ≤ B*multiple cs)
    (testOK : checks (a*b) (h*k) (initial a (h*k) r) cs = true) :
    Excludes (a*h^2) (b*k^2) M := by
  obtain ⟨x,y,xp,yp,e,_,rfl⟩ := seed
  obtain ⟨dp,hp,kp,floorD,cap⟩ := ok
  rw [initialPoint] at testOK
  intro u v up vp top hit
  have e' : a*(h*u)^2+2=b*(k*v)^2 := by
    simpa only [Nat.mul_pow,Nat.mul_assoc] using hit
  have l := isUnit a b x y xp yp e
  have r := isUnit a b (h*u) (k*v) (Nat.mul_pos hp up) (Nat.mul_pos kp vp) e'
  have div : h*k ∣ (point a (h*u) (k*v)).2 := ⟨u*v, by simp only [point]; ac_rfl⟩
  have big := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) cap)
    (estimate _ _ _ _ _ _ dp l r div floorD testOK)
  change 2^M ≤ a*(h*u)^2+1 at big
  rw [Nat.mul_pow, ← Nat.mul_assoc] at big
  omega

end Fir

namespace Spruce

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem cancelSquare (p w z : Nat) (hw : 0 < w) (eq : p*w^2 = z^2) :
    ∃ m : Nat, p = m^2 := by
  have hd : w^2 ∣ z^2 := ⟨p,eq.symm.trans (Nat.mul_comm _ _)⟩
  have div : w ∣ z := (Nat.pow_dvd_pow_iff (by decide : (2 : Nat) ≠ 0)).mp hd
  obtain ⟨m,hm⟩ := div
  refine ⟨m,Nat.mul_right_cancel (Nat.pow_pos (n := 2) hw) ?_⟩
  rw [eq, hm, Nat.mul_pow w m, Nat.mul_comm (w^2)]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem trans (a b c : ℕ) (hb : 0 < b) (h1 : ∃ t : ℕ, a*b=t^2)
    (h2 : ∃ t : ℕ, b*c=t^2) : ∃ t : ℕ, a*c=t^2 := by
  obtain ⟨u,hu⟩ := h1
  obtain ⟨v,hv⟩ := h2
  apply cancelSquare (a*c) b (u*v) hb
  calc
    (a*c)*b^2 = a*b*(b*c) := by ring
    _ = (u*v)^2 := by rw [hu,hv,Nat.mul_pow]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem symm {a b : ℕ} (h : ∃ t : ℕ, a*b=t^2) : ∃ t : ℕ, b*a=t^2 := by
  rw [Nat.mul_comm]
  exact h

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem mult {a b c d : ℕ} (h : ∃ t : ℕ, a*b=t^2) (g : ∃ t : ℕ, c*d=t^2) :
    ∃ t : ℕ, (a*c)*(b*d)=t^2 := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,ht⟩ := g
  exact ⟨s*t,by rw [Nat.mul_mul_mul_comm a c,hs,ht,Nat.mul_pow]⟩

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem scale (a b : ℕ) : ∃ t : ℕ, a*(a*b^2)=t^2 :=
  ⟨a*b,by ring⟩

end Spruce

namespace Spruce

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem flipSquare {a b : ℕ} (h : ∃ t : ℕ, a*b = t^2) :
    ∃ t : ℕ, b*a = t^2 := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, (Nat.mul_comm b a).trans ht⟩

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem natSquare (n : ℕ) (z : ℤ) (h : (n : ℤ) = z^2) :
    ∃ t : ℕ, n = t^2 := by
  have e : (n : ℤ) = (z.natAbs : ℤ)^2 := by
    rw [pow_two, Int.natAbs_mul_self', h, pow_two]
  exact ⟨z.natAbs, by exact_mod_cast e⟩

-- Dividing the larger unit by the square of the smaller one eliminates
-- the common discriminant. Each of the last three identities has the
-- same polynomial remainder (x²-1)(c²-1)-z².
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem shrink (x c z : ℤ) (hc : 1 < c) (lt : c < x) (hz : 0 ≤ z)
    (prod : (x^2-1)*(c^2-1) = z^2) :
    ∃ r : ℤ, 0 < r ∧ r < x ∧
      (x-1)*(r-1) = ((x-1)*c-z)^2 ∧
      (x+1)*(r+1) = ((x+1)*c-z)^2 ∧
      (r^2-1)*(c^2-1) = ((2*c^2-1)*z-2*x*c*(c^2-1))^2 := by
  let r := x*(2*c^2-1) - 2*c*z
  have cp : 0 < c := by omega
  have xp : 0 < x := by omega
  have cp2 : 0 < c^2-1 := by
    nlinarith only [mul_pos (sub_pos.mpr hc) (show 0 < c+1 by omega)]
  have gap : 0 < x^2-c^2 := by
    nlinarith only [mul_pos (sub_pos.mpr lt) (add_pos xp cp)]
  have rp : 0 < r := by
    have eq : r * (x*(2*c^2-1) + 2*c*z) = x^2 + 4*c^2*(c^2-1) := by
      dsimp [r]
      linear_combination 4*c^2*prod
    have pos : 0 < x^2 + 4*c^2*(c^2-1) :=
      add_pos (pow_pos xp 2) (mul_pos (mul_pos (by decide) (pow_pos cp 2)) cp2)
    have nonneg : 0 ≤ x*(2*c^2-1) + 2*c*z :=
      add_nonneg (mul_nonneg xp.le (by linarith only [cp2]))
        (mul_nonneg (mul_nonneg (by decide) cp.le) hz)
    by_contra bad
    have nope := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt bad) nonneg
    rw [eq] at nope
    exact (not_le_of_gt pos) nope
  have cmp : (x*(c^2-1))^2 < (c*z)^2 := by
    calc
      _ < (x*(c^2-1))^2 + (c^2-1)*(x^2-c^2) :=
        lt_add_of_pos_right _ (mul_pos cp2 gap)
      _ = c^2*z^2 := by rw [← prod]; ring
      _ = (c*z)^2 := by ring
  have root : x*(c^2-1) < c*z := by
    by_contra bad
    rw [pow_two (x*(c^2-1)), pow_two (c*z)] at cmp
    exact (not_le_of_gt cmp) (mul_self_le_mul_self (mul_nonneg cp.le hz) (le_of_not_gt bad))
  have small : r < x := by
    dsimp [r]
    linarith only [root]
  refine ⟨r, rp, small, ?_, ?_, ?_⟩
  all_goals
    dsimp [r]
    linear_combination prod

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem step (X C : ℕ) (hc : 1 < C) (lt : C < X)
    (hprod : ∃ t : ℕ, (X^2-1)*(C^2-1) = t^2)
    (nx : ¬ ∃ t : ℕ, 2*(X+1) = t^2) :
    ∃ R : ℕ, 1 < R ∧ R < X ∧
      (∃ t : ℕ, (R^2-1)*(C^2-1) = t^2) ∧
      (¬ ∃ t : ℕ, 2*(R+1) = t^2) ∧
      (∃ t : ℕ, (X-1)*(R-1) = t^2) ∧
      (∃ t : ℕ, (X+1)*(R+1) = t^2) := by
  obtain ⟨Z,hZ⟩ := hprod
  have hx2 : 1 ≤ X^2 := Nat.succ_le_iff.mpr (pow_pos (show 0 < X by omega) 2)
  have hc2 : 1 ≤ C^2 := Nat.succ_le_iff.mpr (pow_pos (show 0 < C by omega) 2)
  have prod := congrArg (fun n : ℕ => (n : ℤ)) hZ
  simp only [Nat.cast_mul, Nat.cast_sub hx2, Nat.cast_sub hc2,
    Nat.cast_one, Nat.cast_pow] at prod
  obtain ⟨r,rp,small,minus,plus,hnext⟩ :=
    shrink X C Z (by exact_mod_cast hc) (by exact_mod_cast lt) (by omega) prod
  let R := r.toNat
  have castR : (R : ℤ) = r := Int.toNat_of_nonneg rp.le
  have posR : 1 ≤ R := by omega
  have up : ∃ t : ℕ, (X+1)*(R+1) = t^2 := by
    apply natSquare _ (((X : ℤ)+1)*C-Z)
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, castR] using plus
  have nr : ¬ ∃ t : ℕ, 2*(R+1) = t^2 :=
    fun h => nx (Spruce.trans 2 (R+1) (X+1) (by omega) h (flipSquare up))
  have large : 1 < R := by
    by_contra bad
    have e : R = 1 := by omega
    exact nr ⟨2, by rw [e]; decide⟩
  refine ⟨R, large, by omega, ?_, nr, ?_, up⟩
  · have hr2 : 1 ≤ R^2 := Nat.succ_le_iff.mpr (pow_pos (show 0 < R by omega) 2)
    apply natSquare _ ((2*(C : ℤ)^2-1)*Z-2*X*C*((C : ℤ)^2-1))
    simpa only [Nat.cast_mul, Nat.cast_sub hr2, Nat.cast_sub hc2,
      Nat.cast_one, Nat.cast_pow, castR] using hnext
  · have posX : 1 ≤ X := by omega
    apply natSquare _ (((X : ℤ)-1)*C-Z)
    simpa only [Nat.cast_mul, Nat.cast_sub posX, Nat.cast_sub posR,
      Nat.cast_one, castR] using minus

private abbrev PellRelated (X C : ℕ) : Prop :=
  (∃ t : ℕ, (X-1)*(C-1) = t^2) ∧ (∃ t : ℕ, (X+1)*(C+1) = t^2)

private abbrev Claim (X C : ℕ) : Prop :=
  1 < X → 1 < C → (∃ t : ℕ, (X^2-1)*(C^2-1) = t^2) →
  (¬ ∃ t : ℕ, 2*(X+1) = t^2) → (¬ ∃ t : ℕ, 2*(C+1) = t^2) → PellRelated X C

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem bounded (N : ℕ) : ∀ X C : ℕ, X+C ≤ N → Claim X C := by
  induction N with
  | zero =>
    intro X C bound hx
    omega
  | succ N ih =>
    have down (X C : ℕ) (bound : X+C ≤ N+1) (lt : C < X) : Claim X C := by
      intro _ hc prod nx nc
      obtain ⟨R,hr,rx,prodR,nr,lo,hi⟩ := step X C hc lt prod nx
      have recR := ih R C (by omega) hr hc prodR nr nc
      exact ⟨Spruce.trans (X-1) (R-1) (C-1) (by omega) lo recR.1,
        Spruce.trans (X+1) (R+1) (C+1) (by omega) hi recR.2⟩
    intro X C bound hx hc prod nx nc
    rcases lt_trichotomy C X with lt | eq | gt
    · exact down X C bound lt hx hc prod nx nc
    · subst C
      exact ⟨⟨X-1, (pow_two _).symm⟩, ⟨X+1, (pow_two _).symm⟩⟩
    · have rev := down C X (by omega) gt hc hx (flipSquare prod) nc nx
      exact ⟨flipSquare rev.1, flipSquare rev.2⟩

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem pell (X C : ℕ) (hx : 1 < X) (hc : 1 < C)
    (hprod : ∃ t : ℕ, (X^2 - 1)*(C^2 - 1) = t^2)
    (nx : ¬ ∃ t : ℕ, 2*(X+1) = t^2)
    (nc : ¬ ∃ t : ℕ, 2*(C+1) = t^2) :
    (∃ t : ℕ, (X-1)*(C-1) = t^2) ∧ (∃ t : ℕ, (X+1)*(C+1) = t^2) :=
  bounded (X+C) X C (le_refl _) hx hc hprod nx nc

end Spruce

namespace Spruce

def Related (a b : ℕ) := ∃ t : ℕ, a*b = t^2
def Soluble (a b : ℕ) := ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ a*u^2+2=b*v^2

-- A positive solution gives a Pell numerator, without choosing a
-- distinguished representative of the square class of a*b.
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem point (a b : ℕ) (ap : 0 < a) (sol : Soluble a b) :
    ∃ X : ℕ, 1 < X ∧ Related a (X-1) ∧ Related b (X+1) ∧ Related (a*b) (X^2-1) := by
  obtain ⟨u,v,hu,hv,eq⟩ := sol
  let X := a*u^2+1
  have pos := Nat.mul_pos ap (Nat.pow_pos (n:=2) hu)
  have hx : 1 < X := by unfold X; omega
  have h1 : Related a (X-1) := by
    unfold X
    rw [Nat.add_sub_cancel]
    exact scale a u
  have h2 : Related b (X+1) := by
    have e : X+1 = b*v^2 := eq
    rw [e]
    exact scale b v
  refine ⟨X,hx,h1,h2,?_⟩
  have factor : X^2-1 = (X-1)*(X+1) := by
    unfold X
    rw [Nat.add_sub_cancel]
    apply Nat.sub_eq_of_eq_add
    ring
  rw [factor]
  exact mult h1 h2

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem pass {x y u v : ℕ} (ux : Related u x) (vy : Related v y)
    (hu : 0 < u) (hv : 0 < v) (uv : Related u v) : Related x y :=
  trans x u y hu (symm ux) (trans u v y hv uv vy)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem test {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (xy : Related x y) :
    Related 2 x ↔ Related 2 y :=
  ⟨fun h => trans 2 x y hx h xy, fun h => trans 2 y x hy h (symm xy)⟩

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem left {a b c d : ℕ} (bp : 0 < b) (dp : 0 < d)
    (prod : Related (a*b) (c*d)) (bd : Related b d) : Related a c := by
  obtain ⟨s,hs⟩ := prod
  obtain ⟨t,ht⟩ := bd
  apply cancelSquare (a*c) (b*d) (s*t) (Nat.mul_pos bp dp)
  calc
    (a*c)*(b*d)^2 = (a*b*(c*d))*(b*d) := by ring
    _ = (s*t)^2 := by rw [hs,ht,Nat.mul_pow]

-- Separate rescaling of the two coordinates is possible exactly when
-- the two right-hand coefficients have the same exceptional status.
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem diagonal (a b c d : ℕ) (ap : 0 < a) (bp : 0 < b) (cp : 0 < c) (dp : 0 < d)
    (ab : Soluble a b) (cd : Soluble c d) (prod : Related (a*b) (c*d)) :
    Related a c ∧ Related b d ↔ (Related 2 b ↔ Related 2 d) := by
  constructor
  · intro h
    exact test bp dp h.2
  intro agree
  suffices bd : Related b d from ⟨left bp dp prod bd,bd⟩
  by_cases exceptional : Related 2 b
  · exact trans b 2 d (by decide) (symm exceptional) (agree.mp exceptional)
  obtain ⟨X,hx,_,xb,xp⟩ := point a b ap ab
  obtain ⟨C,hc,_,yd,yp⟩ := point c d cp cd
  have xx := pass xp yp (Nat.mul_pos ap bp) (Nat.mul_pos cp dp) prod
  have nx : ¬ Related 2 (X+1) := fun h => exceptional ((test bp (by omega) xb).mpr h)
  have nc : ¬ Related 2 (C+1) := fun h =>
    exceptional (agree.mpr ((test dp (by omega) yd).mpr h))
  have same := (pell X C hx hc xx nx nc).2
  exact pass (symm xb) (symm yd) (by omega) (by omega) same

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem oddRight (b : ℕ) (odd : b%2=1) : ¬ Related 2 b := by
  rintro ⟨t,eq⟩
  have good : ∀ i ∈ List.range 4, i^2%4 ≠ 2 := by decide
  apply good (t%4) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [← Nat.pow_mod, ← eq]
  omega

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem diagonalOdd (a b c d : ℕ) (ap : 0 < a) (cp : 0 < c)
    (bo : b%2=1) (od : d%2=1) (ab : Soluble a b) (cd : Soluble c d)
    (prod : Related (a*b) (c*d)) : Related a c ∧ Related b d := by
  apply (diagonal a b c d ap (by omega) cp (by omega) ab cd prod).mpr
  exact iff_of_false (oddRight b bo) (oddRight d od)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem exception :
    Soluble 1 6 ∧ Soluble 3 2 ∧ Related (1*6) (3*2) ∧ ¬ Related 6 2 := by
  refine ⟨⟨2,1,by decide,by decide,by decide⟩,⟨4,5,by decide,by decide,by decide⟩,
    ⟨6,by decide⟩,?_⟩
  rintro ⟨m,e⟩
  by_cases h : m ≤ 3
  · have := Nat.pow_le_pow_left h 2
    omega
  · have := Nat.pow_le_pow_left (show 4 ≤ m by omega) 2
    omega

end Spruce

namespace Fir

def Rad (a : ℕ) : Prop := ∀ n : ℕ, a ∣ n^2 → a ∣ n

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem radOne : Rad 1 := fun n _ => one_dvd n

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem radPrime (p : ℕ) (hp : Nat.Prime p) : Rad p := by
  intro n hn
  rw [pow_two] at hn
  exact (hp.dvd_mul.mp hn).elim id id

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem radPush (p a : ℕ) (ok : Nat.Prime p ∧ Nat.Coprime p a)
    (ra : Rad a) : Rad (p*a) := by
  intro n hn
  have hl : p ∣ p*a := ⟨a,rfl⟩
  have hr : a ∣ p*a := ⟨p,Nat.mul_comm p a⟩
  exact ok.2.mul_dvd_of_dvd_of_dvd (radPrime p ok.1 n (dvd_trans hl hn))
    (ra n (dvd_trans hr hn))

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem splitRad {a c : ℕ} (ap : 0 < a) (cp : 0 < c)
    (ra : Rad a) (rel : Spruce.Related a c) :
    ∃ u : ℕ, 0 < u ∧ a * u^2 = c := by
  obtain ⟨z,hz⟩ := rel
  obtain ⟨u,hu⟩ := ra z ⟨c,hz.symm⟩
  have eq : a * u^2 = c := by
    apply Nat.mul_left_cancel ap
    rw [hz,hu]
    ring
  refine ⟨u,?_,eq⟩
  by_contra bad
  rw [← eq,show u = 0 by omega] at cp
  simp at cp

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem staysLong (D m : ℕ) (y : Pair) (z : m ∣ y.2) (i : ℕ) :
    m ∣ (power D y i).2 := by
  induction i with
  | zero => exact dvd_zero m
  | succ i ih =>
    rw [power]
    exact Nat.dvd_add (Nat.dvd_mul_left_of_dvd z _) (Nat.dvd_mul_right_of_dvd ih _)

-- The seed forces the common generator to have even first coordinate.
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem oddSeed (a b x y : ℕ) (ha : a%4=1) (hb : b%4=3)
    (e : a*x^2+2=b*y^2) : ¬ 2 ∣ x*y := by
  have E := congrArg (· % 4) e
  change (a*x^2+2)%4=(b*y^2)%4 at E
  rw [Nat.add_mod, Nat.mul_mod, Nat.mul_mod b, Nat.pow_mod, Nat.pow_mod y,ha,hb] at E
  have test4 : ∀ i ∈ List.range 4, ∀ j ∈ List.range 4,
      ((1*(i^2%4))%4+2%4)%4=(3*(j^2%4))%4 → i%2=1 ∧ j%2=1 := by decide
  obtain ⟨ox,oy⟩ := test4 (x%4) (List.mem_range.mpr (by omega))
    (y%4) (List.mem_range.mpr (by omega)) E
  intro d
  have h := Nat.mod_eq_zero_of_dvd d
  rw [Nat.mul_mod,show x%2=1 by omega,show y%2=1 by omega] at h
  contradiction

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem floorUnit (a b x y B : ℕ) (w : Pair) (i : ℕ)
    (ap : 0 < a) (bp : 0 < b) (ha : a%4=1) (hb : b%4=3)
    (xp : 0 < x) (yp : 0 < y) (e : a*x^2+2=b*y^2)
    (ra : Rad a) (rb : Rad b) (ban : Excludes a b (B+2))
    (hw : UnitP (a*b) w) (hi : point a x y = power (a*b) w i) :
    2^B ≤ w.1 := by
  have oy : w.2%2=1 := by
    by_contra bad
    have d := staysLong (a*b) 2 w (Nat.dvd_of_mod_eq_zero (by omega)) i
    rw [← hi] at d
    exact oddSeed a b x y ha hb e d
  have h := hw.2.2
  have even : w.1%2=0 := by
    have E := congrArg (· % 2) h
    change w.1^2%2=(1+a*b*w.2^2)%2 at E
    rw [Nat.pow_mod, Nat.add_mod, Nat.mul_mod, Nat.mul_mod a, Nat.pow_mod w.2,
      show a%2=1 by omega,show b%2=1 by omega,oy] at E
    by_contra bad
    rw [show w.1%2=1 by omega] at E
    contradiction
  have p := hw.1
  have gt : 1 < w.1 := by omega
  have fact : (w.1-1)*(w.1+1)=a*b*w.2^2 := by
    have k : (w.1-1)*(w.1+1)+1=w.1^2 := by
      conv => rhs; rw [show w.1=w.1-1+1 by omega]
      have t : w.1+1 = w.1-1+2 := by omega
      rw [t]
      ring
    omega
  have prod : Spruce.Related (a*b) ((w.1-1)*(w.1+1)) := by
    rw [fact]
    exact Spruce.scale _ _
  have small : Spruce.Soluble (w.1-1) (w.1+1) :=
    ⟨1,1,by decide,by decide,by simp; omega⟩
  obtain ⟨left,right⟩ := Spruce.diagonalOdd a b (w.1-1) (w.1+1) ap (by omega)
    (by omega) (by omega) ⟨x,y,xp,yp,e⟩ small prod
  obtain ⟨u,up,eu⟩ := splitRad ap (by omega) ra left
  obtain ⟨v,vp,ev⟩ := splitRad bp (by omega) rb right
  by_contra fail
  apply ban u v up vp
  · rw [ev,pow_add]
    omega
  · rw [eu,ev]
    omega

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem growthLong (D b : ℕ) (w : Pair) (lower : 2^b ≤ w.1) (n : ℕ) :
    2^(b*n) ≤ (power D w n).1 := by
  induction n with
  | zero => simp [power]
  | succ n ih =>
    rw [Nat.mul_succ, pow_add, power]
    exact Nat.le_trans (Nat.mul_le_mul ih lower) (Nat.le_add_right _ _)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem estimateLong (D b m : ℕ) (x y : Pair) (cs : List Pair) (dp : 0 < D)
    (hx : UnitP D x) (hy : UnitP D y) (z : m ∣ y.2)
    (large : ∀ w i, UnitP D w → x=power D w i → 2^b ≤ w.1)
    (ok : checks D m (reduce m x) cs = true) :
    2^(b*multiple cs) ≤ y.1 := by
  obtain ⟨w,hw,i,j,_,jp,hi,hj⟩ := common D x y dp hx hy
  have eq : power D x j = power D y i := by
    rw [hi,hj,← mulPower,← mulPower,Nat.mul_comm i j]
  have zero : m ∣ (power D x j).2 := by rw [eq]; exact staysLong D m y z i
  have low := Nat.le_of_dvd jp (allForced D m x cs ok j zero)
  rw [hj]
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.mul_le_mul_left b low)) (growthLong D b w (large w i hw hi) j)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem amplifyLong (a b h k L B M : ℕ) (r : Pair) (cs : List Pair)
    (seed : IrisGrow.Realizes a b L (h*k) r)
    (ra : Rad a) (rb : Rad b) (ban : Excludes a b (B+2))
    (ok : 0 < a ∧ 0 < b ∧ 0 < h ∧ 0 < k ∧ a%4=1 ∧ b%4=3 ∧ M ≤ B*multiple cs)
    (testOK : checks (a*b) (h*k) (initial a (h*k) r) cs = true) :
    Excludes (a*h^2) (b*k^2) M := by
  obtain ⟨x,y,xp,yp,e,_,rfl⟩ := seed
  obtain ⟨ap,bp,hp,kp,ha,hb,cap⟩ := ok
  rw [initialPoint] at testOK
  intro u v up vp top hit
  have e' : a*(h*u)^2+2=b*(k*v)^2 := by
    simpa only [Nat.mul_pow,Nat.mul_assoc] using hit
  have l := isUnit a b x y xp yp e
  have r := isUnit a b (h*u) (k*v) (Nat.mul_pos hp up) (Nat.mul_pos kp vp) e'
  have div : h*k ∣ (point a (h*u) (k*v)).2 := ⟨u*v, by simp only [point]; ac_rfl⟩
  have big := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) cap)
    (estimateLong _ _ _ _ _ _ (Nat.mul_pos ap bp) l r div
      (fun w i => floorUnit a b x y B w i ap bp ha hb xp yp e ra rb ban) testOK)
  change 2^M ≤ a*(h*u)^2+1 at big
  rw [Nat.mul_pow, ← Nat.mul_assoc] at big
  omega

end Fir

namespace JadeSignature

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem pair (D a b c d : Int) :
    (a*c-D*b*d)^2-D*(b*c-a*d)^2 =
    (a^2-D*b^2)*(c^2-D*d^2) := by grind only

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem identityNorm (D a b c d : Int) :
    (a*(c^2+D*d^2)-2*D*b*c*d)^2-D*(b*(c^2+D*d^2)-2*a*c*d)^2 =
      (a^2-D*b^2)*(c^2-D*d^2)^2 := by
  have sq : (c^2+D*d^2)^2-D*(2*c*d)^2 = (c^2-D*d^2)^2 := by grind only
  have x : 2*D*b*c*d = D*b*(2*c*d) := by grind only
  have y : 2*a*c*d = a*(2*c*d) := by grind only
  rw [x,y,pair,sq]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem identityPos (D a b c d : Int) :
    (a*(c^2+D*d^2)-2*D*b*c*d)*(a*(c^2+D*d^2)+2*D*b*c*d) =
    a^2*(c^2-D*d^2)^2 + 4*D*c^2*d^2*(a^2-D*b^2) := by grind only

private def Good (D a b : Int) : Prop :=
  1 < a ∧ 0 < b ∧ a^2-D*b^2 = 1 ∧ ¬(2*D ∣ a-1)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem subDiv {m x y : Int} (a : m ∣ x) (b : m ∣ y) : m ∣ x-y := by
  obtain ⟨r,rfl⟩ := a
  obtain ⟨s,rfl⟩ := b
  exact ⟨r-s, by grind only⟩

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem lower {D a b c d : Int} (dp : 0 < D)
    (left : Good D a b) (right : Good D c d) (big : c < a) :
    ∃ r s : Int, Good D r s ∧ r < a ∧ 2*D ∣ a-r := by
  obtain ⟨ha,hb,ea,fa⟩ := left
  obtain ⟨hc,hd,ec,_⟩ := right
  have ap : 0 < a := by omega
  have cp : 0 < c := by omega
  have gt : c^2 < a^2 := by
    have pos := Int.mul_pos (Int.sub_pos.mpr big) (show 0 < a+c by omega)
    rw [show (a-c)*(a+c) = a^2-c^2 by grind only] at pos
    omega
  have bc : a*d < b*c := by
    have e : D * ((b*c)^2 - (a*d)^2) = a^2 - c^2 := by
      calc
        _ = a^2*(c^2-D*d^2) - c^2*(a^2-D*b^2) := by grind only
        _ = _ := by rw [ea,ec]; grind only
    by_cases h : b*c ≤ a*d
    · have lo := Int.mul_nonneg (Int.sub_nonneg.mpr h) (Int.add_nonneg
        (Int.le_of_lt (Int.mul_pos ap hd)) (Int.le_of_lt (Int.mul_pos hb cp)))
      rw [show (a*d-b*c)*(a*d+b*c) = (a*d)^2-(b*c)^2 by grind only] at lo
      have non : (b*c)^2 - (a*d)^2 ≤ 0 := by omega
      have hh := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt dp) non
      omega
    · omega
  have two : 0 < 2*D := Int.mul_pos (by decide) dp
  have four : 0 < 4*D := Int.mul_pos (by decide) dp
  let r := a*(c^2 + D*d^2) - 2*D*b*c*d
  let t := b*(c^2 + D*d^2) - 2*a*c*d
  have nr : r^2 - D*t^2 = 1 := by
    calc
      _ = (a^2-D*b^2)*(c^2-D*d^2)^2 := identityNorm D a b c d
      _ = _ := by rw [ea,ec] <;> grind only
  have rp : 0 < r := by
    let j := a*(c^2 + D*d^2) + 2*D*b*c*d
    have eq : r*j = a^2 + 4*D*c^2*d^2 := by
      calc
        _ = a^2*(c^2-D*d^2)^2 +
            4*D*c^2*d^2*(a^2-D*b^2) := identityPos D a b c d
        _ = _ := by rw [ea,ec]; grind only
    have jp : 0 ≤ j := by
      have cp2 : 0 < c^2 := Int.pow_pos cp
      have dp2 : 0 < d^2 := Int.pow_pos hd
      unfold j
      exact Int.add_nonneg
        (Int.mul_nonneg (by omega) (Int.add_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))))
        (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)) (by omega))
    have pos : 0 < r*j := by
      rw [eq]
      have g : 0 < a^2 := Int.pow_pos ap
      have e : 0 < 4*D*c^2*d^2 :=
        Int.mul_pos (Int.mul_pos four (Int.pow_pos cp)) (Int.pow_pos hd)
      omega
    by_cases h : r ≤ 0
    · have hh := Int.mul_nonpos_of_nonpos_of_nonneg h jp
      omega
    · omega
  have diff : r = a - (2*D)*(d*(b*c-a*d)) := by
    calc
      _ = a*(c^2-D*d^2) - (2*D)*(d*(b*c-a*d)) := by unfold r; grind only
      _ = _ := by rw [ec]; grind only
  have less : r < a := by
    rw [diff]
    have diffPos := Int.mul_pos two (Int.mul_pos hd (Int.sub_pos.mpr bc))
    omega
  -- Dividing by a square preserves the full first residue modulo 2D.
  have keep : 2*D ∣ a-r := ⟨d*(b*c-a*d), by rw [diff, Int.sub_sub_self]⟩
  have fr : ¬(2*D ∣ r-1) := by
    intro bad
    apply fa
    rw [show a-1 = (a-r) - (0-(r-1)) by omega]
    exact subDiv keep (subDiv ⟨0,by simp⟩ bad)
  have hr : 1 < r := by
    by_cases h : r=1
    · rw [h] at fr
      exact False.elim (fr ⟨0,by simp⟩)
    · omega
  have ht : t ≠ 0 := by
    intro ht
    rw [ht] at nr
    have pow : 1 < r^2 := by
      rw [show r^2 = r*r by grind only]
      have step := Int.mul_lt_mul_of_pos_left hr rp
      rw [Int.mul_one] at step
      omega
    simp at nr
    omega
  let s := if 0 < t then t else -t
  have sp : 0 < s := by unfold s; split <;> omega
  have ss : s^2 = t^2 := by unfold s; split <;> grind only
  exact ⟨r,s,⟨hr,sp,by rw [ss]; exact nr,fr⟩,less,keep⟩

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem bound {D : Int} (dp : 0 < D)
    (n : Nat) : ∀ a b c d : Int, Good D a b → Good D c d →
      a+c ≤ (n:Int) → 2*D ∣ a-c := by
  induction n with
  | zero =>
    intro a b c d ha hc le
    have l := ha.1
    have r := hc.1
    omega
  | succ n ih =>
    intro a b c d ha hc le
    rcases Int.lt_trichotomy c a with lt | eq | gt
    · obtain ⟨r,s,ok,small,keep⟩ := lower dp ha hc lt
      have ih' := ih c d r s hc ok (by omega)
      rw [show a-c = a-r-(c-r) by omega]
      exact subDiv keep ih'
    · subst c
      exact ⟨0,by simp⟩
    · obtain ⟨r,s,ok,small,keep⟩ := lower dp hc ha gt
      have ih' := ih a b r s ha ok (by omega)
      rw [show a-c = a-r-(c-r) by omega]
      exact subDiv ih' keep

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem agree (D a b c d : Int) (dp : 0 < D)
    (ha : 1 < a) (hb : 0 < b) (hc : 1 < c) (hd : 0 < d)
    (ea : a^2-D*b^2 = 1) (ec : c^2-D*d^2 = 1)
    (fa : ¬(2*D ∣ a-1)) (fc : ¬(2*D ∣ c-1)) : 2*D ∣ a-c :=
  bound dp (a+c).toNat a b c d ⟨ha,hb,ea,fa⟩ ⟨hc,hd,ec,fc⟩ (by omega)

end JadeSignature

namespace JadeEnd

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem point (A B x y : Int) (ap : 0 < A)
    (hn : (A*x)^2 - A*B*y^2 = -(2*A)) : A*x^2 + 2 = B*y^2 := by
  have h : A * (A*x^2 + 2) = A * (B*y^2) := by
    calc
      _ = ((A*x)^2 - A*B*y^2) + 2*A + A * (B*y^2) := by grind only
      _ = A * (B*y^2) := by rw [hn]; grind only
  rw [Int.mul_eq_mul_left_iff] at h <;> omega

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem norm (A B x y : Int) (eq : A*x^2 + 2 = B*y^2) :
    (A*x^2 + 1)^2 - A*B*(x*y)^2 = 1 := by
  calc
    _ = 1 + A*x^2 * ((A*x^2 + 2) - B*y^2) := by grind only
    _ = 1 := by rw [eq]; grind only

end JadeEnd

namespace JadeClose

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem exclude (A B a b X Y : Int) (ap : 0 < A) (bp : 0 < B) (nt : ¬B ∣ 2)
    (ha : 1 < a) (hb : 0 < b) (ea : a^2-A*B*b^2 = 1)
    (fa : ¬(2*(A*B) ∣ a-1)) (bad : ¬(A ∣ a-1) ∨ ¬(B ∣ a+1))
    (xp : 0 < X) (yp : 0 < Y) : A*X^2+2 ≠ B*Y^2 := by
  intro hit
  have hc : 1 < A*X^2+1 := by
    have pos := Int.mul_pos ap (Int.pow_pos (m:=2) xp)
    omega
  have fc : ¬(2*(A*B) ∣ A*X^2+1-1) := by
    intro div
    obtain ⟨k,hk⟩ := div
    apply nt
    refine ⟨Y^2-2*A*k, ?_⟩
    calc
      2 = B*Y^2 - (A*X^2+1-1) := by omega
      _ = B*(Y^2-2*A*k) := by rw [hk]; grind only
  obtain ⟨k,hk⟩ := JadeSignature.agree (A*B) a b (A*X^2+1) (X*Y)
    (Int.mul_pos ap bp) ha hb hc (Int.mul_pos xp yp)
    ea (JadeEnd.norm A B X Y hit) fa fc
  have sum : a = 2*(A*B)*k + (A*X^2+1) := by omega
  rcases bad with left | right
  · apply left
    exact ⟨2*B*k+X^2, by rw [sum]; grind only⟩
  · apply right
    refine ⟨2*A*k+Y^2, ?_⟩
    calc
      a+1 = 2*(A*B)*k + B*Y^2 := by omega
      _ = B*(2*A*k+Y^2) := by grind only

end JadeClose

namespace JadeZero

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem productNorm (D g h s t : Int) :
    (g*s+D*h*t)^2-D*(h*s+g*t)^2 = (g^2-D*h^2)*(s^2-D*t^2) := by
  grind only

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem squareNorm (D x y : Int) :
    (x^2+D*y^2)^2-D*(2*x*y)^2 = (x^2-D*y^2)^2 := by
  grind only

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem jumpNorm (D g h x y : Int) :
    (g*(x^2+D*y^2)+D*h*(2*x*y))^2-D*(h*(x^2+D*y^2)+g*(2*x*y))^2 =
      (g^2-D*h^2)*(x^2-D*y^2)^2 := by
  rw [productNorm, squareNorm]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem scaleNorm (D q X Y : Int) :
    (q*X)^2-D*(q*Y)^2 = q^2*(X^2-D*Y^2) := by
  grind only

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem cancelPositive (a b c : Int) (hp : 0 < a) (e : a*b = a*c) :
    b = c := by
  by_cases lt : b < c
  · have h := Int.mul_lt_mul_of_pos_left lt hp
    omega
  by_cases gt : c < b
  · have h := Int.mul_lt_mul_of_pos_left gt hp
    omega
  omega

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem restore (D g h x y q X Y n k : Int) (qp : 0 < q)
    (e : x^2-D*y^2 = n) (w : (g^2-D*h^2)*n^2 = q^2*k)
    (u : g*(x^2+D*y^2)+D*h*(2*x*y) = q*X)
    (v : h*(x^2+D*y^2)+g*(2*x*y) = q*Y) :
    X^2-D*Y^2 = k := by
  have step := jumpNorm D g h x y
  rw [u, v, e, w, scaleNorm] at step
  exact cancelPositive (q^2) _ _ (Int.pow_pos qp) step

end JadeZero

namespace Jade

structure Term where
  a : Int
  b : Int
  m : Int
  n : Int
  e : Nat

def State (D : Int) (s : Term) : Prop :=
  ∃ x y : Int, 2^s.e ≤ x ∧ 2^s.e ≤ y ∧
    x^2-D*y^2 = s.n ∧ s.m ∣ x-s.a ∧ s.m ∣ y-s.b

def C (m x r : Int) : Prop := m ∣ x-r

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ca {m x r y s : Int} (a : C m x r) (b : C m y s) : C m (x+y) (r+s) := by
  obtain ⟨i,u⟩ := a
  obtain ⟨j,v⟩ := b
  refine ⟨i+j,?_⟩
  rw [Int.mul_add,← u,← v]
  omega

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem cm {m x r y s : Int} (a : C m x r) (b : C m y s) : C m (x*y) (r*s) := by
  obtain ⟨i,u⟩ := a
  obtain ⟨j,v⟩ := b
  refine ⟨i*y+r*j,?_⟩
  calc
    _ = (x-r)*y+r*(y-s) := by grind only
    _ = _ := by rw [u,v]; grind only

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem cr {m x : Int} : C m x x := ⟨0,by simp⟩

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem cs {m x r : Int} (a : C m x r) : C m (x^2) (r^2) := by
  rw [show x^2=x*x by grind only,show r^2=r*r by grind only]
  exact cm a a

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem cq {m q X x r : Int} (h : C (q*m) X x) (w : q*m ∣ x-q*r) :
    ∃ t : Int, X=q*t ∧ m ∣ t-r := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := w
  refine ⟨r + m*(i+j),?_,i+j,?_⟩
  · have hq : X-q*r=q*m*(i+j) := by rw [Int.mul_add,← hi,← hj]; omega
    rw [Int.mul_add q r, ← Int.mul_assoc, ← hq]
    omega
  · omega

def beginOK (D x y : Int) (s : Term) : Bool :=
  decide (2^s.e ≤ x ∧ 2^s.e ≤ y ∧ x^2-D*y^2 = s.n ∧ s.m ∣ x-s.a ∧ s.m ∣ y-s.b)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem beginState (D x y : Int) (s : Term) (ok : beginOK D x y s = true) : State D s :=
  ⟨x,y,of_decide_eq_true ok⟩

def good (D g h q : Int) (d : Nat) (s t : Term) : Bool :=
  decide (0 < D ∧ 0 < g ∧ 0 ≤ h ∧ 0 < q ∧ q ≤ 2^d ∧ t.e+d ≤ 2*s.e ∧ s.m = q*t.m ∧
    (g^2-D*h^2)*s.n^2 = q^2*t.n ∧
    q*t.m ∣ g*(s.a^2+D*s.b^2)+D*h*(2*s.a*s.b)-q*t.a ∧
    q*t.m ∣ h*(s.a^2+D*s.b^2)+g*(2*s.a*s.b)-q*t.b)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem powerMono {i j : Nat} (h : i ≤ j) : (2:Int)^i ≤ 2^j := by
  have t := Nat.pow_le_pow_right (by decide : 0 < 2) h
  have t' : ((2^i:Nat):Int) ≤ ((2^j:Nat):Int) := by omega
  simpa only [Int.natCast_pow,show ((2:Nat):Int)=2 by decide] using t'

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem down {e f d : Nat} {q X : Int} (qp : 0 < q) (qd : q ≤ 2^d)
    (le : f+d ≤ 2*e) (ge : (2:Int)^(2*e) ≤ q*X) : 2^f ≤ X := by
  have h : q*2^f ≤ q*X := by
    calc
      _ ≤ 2^d * 2^f := Int.mul_le_mul_of_nonneg_right qd (Int.le_of_lt (Int.pow_pos (by decide)))
      _ = 2^(f+d) := by rw [← Int.pow_add,Nat.add_comm d]
      _ ≤ 2^(2*e) := powerMono le
      _ ≤ _ := ge
  by_cases lt : X < 2^f
  · have := Int.mul_lt_mul_of_pos_left lt qp
    omega
  · omega

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem jump (D g h q : Int) (d : Nat) (s t : Term) (live : State D s)
    (ok : good D g h q d s t = true) : State D t := by
  unfold good at ok
  obtain ⟨dp,gp,hp,qp,qd,le,mm,nm,uc,vc⟩ := of_decide_eq_true ok
  obtain ⟨x,y,xl,yl,n,cx,cy⟩ := live
  rw [mm] at cx cy
  have xx : C (q*t.m) x s.a := cx
  have yy : C (q*t.m) y s.b := cy
  have sum := ca (cs xx) (cm (cr (x:=D)) (cs yy))
  have cross := cm (cm (cr (x:=2)) xx) yy
  obtain ⟨X,hx,ax⟩ := cq (ca (cm (cr (x:=g)) sum) (cm (cr (x:=D*h)) cross)) uc
  obtain ⟨Y,hy,ay⟩ := cq (ca (cm (cr (x:=h)) sum) (cm (cr (x:=g)) cross)) vc
  have ep : (0:Int) < 2^s.e := Int.pow_pos (by decide)
  have xp : 0 ≤ x := by omega
  have yp : 0 ≤ y := by omega
  have gg : 1 ≤ g := by omega
  have sq : (2:Int)^(2*s.e) ≤ x*x := by
    rw [show 2*s.e=s.e+s.e by omega,Int.pow_add]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right xl (by omega)) (Int.mul_le_mul_of_nonneg_left xl xp)
  have prod : (2:Int)^(2*s.e) ≤ x*y := by
    rw [show 2*s.e=s.e+s.e by omega,Int.pow_add]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right xl (by omega)) (Int.mul_le_mul_of_nonneg_left yl xp)
  have pos := Int.mul_nonneg (Int.le_of_lt dp) (Int.mul_nonneg yp yp)
  have x2 : (2:Int)^(2*s.e) ≤ x^2+D*y^2 := by
    rw [show x^2=x*x by grind only,show y^2=y*y by grind only]
    omega
  have xy : (2:Int)^(2*s.e) ≤ 2*x*y := by
    rw [Int.mul_assoc]
    have := Int.mul_nonneg xp yp
    omega
  have base : (0:Int) < 2^(2*s.e) := Int.pow_pos (by decide)
  have p := Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt dp) hp)
    (show 0 ≤ 2*x*y by omega)
  have r := Int.mul_nonneg hp (show 0 ≤ x^2+D*y^2 by omega)
  have m1 := Int.mul_le_mul_of_nonneg_right gg (show 0 ≤ x^2+D*y^2 by omega)
  have m2 := Int.mul_le_mul_of_nonneg_right gg (show 0 ≤ 2*x*y by omega)
  rw [Int.one_mul] at m1 m2
  exact ⟨X,Y,down qp qd le (by omega),down qp qd le (by omega),
    JadeZero.restore D g h x y q X Y s.n t.n qp n nm hx hy,ax,ay⟩

end Jade

namespace IrisDescent

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem pair (D a b c d : Int) :
    (a*c-D*b*d)^2-D*(b*c-a*d)^2 =
    (a^2-D*b^2)*(c^2-D*d^2) := by grind only

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem identityNorm (D a b c d : Int) :
    (a*(c^2+D*d^2)-2*D*b*c*d)^2-D*(b*(c^2+D*d^2)-2*a*c*d)^2 =
      (a^2-D*b^2)*(c^2-D*d^2)^2 := by
  have sq : (c^2+D*d^2)^2-D*(2*c*d)^2 = (c^2-D*d^2)^2 := by grind only
  have x : 2*D*b*c*d = D*b*(2*c*d) := by grind only
  have y : 2*a*c*d = a*(2*c*d) := by grind only
  rw [x,y,pair,sq]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem identityPos (D a b c d : Int) :
    (a*(c^2+D*d^2)-2*D*b*c*d)*(a*(c^2+D*d^2)+2*D*b*c*d) =
    a^2*(c^2-D*d^2)^2 + 4*D*c^2*d^2*(a^2-D*b^2) := by grind only

private def Good (D m p a b : Int) : Prop :=
  1 < a ∧ 0 < b ∧ a^2-D*b^2 = 1 ∧ m ∣ a+1 ∧ p ∣ b

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem subDiv {m x y : Int} (a : m ∣ x) (b : m ∣ y) : m ∣ x-y := by
  obtain ⟨r,rfl⟩ := a
  obtain ⟨s,rfl⟩ := b
  exact ⟨r-s, by grind only⟩

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem lower {D m p a b c d : Int} (dp : 0 < D) (md : m ∣ D) (nt : ¬m ∣ 2)
    (left : Good D m p a b) (right : Good D m p c d) (big : c < a) :
    ∃ r s : Int, Good D m p r s ∧ r < a ∧ p ∣ a-r := by
  obtain ⟨ha,hb,ea,fa,bz⟩ := left
  obtain ⟨hc,hd,ec,_,dz⟩ := right
  have ap : 0 < a := by omega
  have cp : 0 < c := by omega
  have gt : c^2 < a^2 := by
    have pos := Int.mul_pos (Int.sub_pos.mpr big) (show 0 < a+c by omega)
    rw [show (a-c)*(a+c) = a^2-c^2 by grind only] at pos
    omega
  have bc : a*d < b*c := by
    have e : D * ((b*c)^2 - (a*d)^2) = a^2 - c^2 := by
      calc
        _ = a^2*(c^2-D*d^2) - c^2*(a^2-D*b^2) := by grind only
        _ = _ := by rw [ea,ec]; grind only
    by_cases h : b*c ≤ a*d
    · have lo := Int.mul_nonneg (Int.sub_nonneg.mpr h) (Int.add_nonneg
        (Int.le_of_lt (Int.mul_pos ap hd)) (Int.le_of_lt (Int.mul_pos hb cp)))
      rw [show (a*d-b*c)*(a*d+b*c) = (a*d)^2-(b*c)^2 by grind only] at lo
      have non : (b*c)^2 - (a*d)^2 ≤ 0 := by omega
      have hh := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt dp) non
      omega
    · omega
  have two : 0 < 2*D := Int.mul_pos (by decide) dp
  have four : 0 < 4*D := Int.mul_pos (by decide) dp
  let r := a*(c^2 + D*d^2) - 2*D*b*c*d
  let t := b*(c^2 + D*d^2) - 2*a*c*d
  have nr : r^2 - D*t^2 = 1 := by
    calc
      _ = (a^2-D*b^2)*(c^2-D*d^2)^2 := identityNorm D a b c d
      _ = _ := by rw [ea,ec] <;> grind only
  have rp : 0 < r := by
    let j := a*(c^2 + D*d^2) + 2*D*b*c*d
    have eq : r*j = a^2 + 4*D*c^2*d^2 := by
      calc
        _ = a^2*(c^2-D*d^2)^2 +
            4*D*c^2*d^2*(a^2-D*b^2) := identityPos D a b c d
        _ = _ := by rw [ea,ec]; grind only
    have jp : 0 ≤ j := by
      have cp2 : 0 < c^2 := Int.pow_pos cp
      have dp2 : 0 < d^2 := Int.pow_pos hd
      unfold j
      exact Int.add_nonneg
        (Int.mul_nonneg (by omega) (Int.add_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))))
        (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)) (by omega))
    have pos : 0 < r*j := by
      rw [eq]
      have g : 0 < a^2 := Int.pow_pos ap
      have e : 0 < 4*D*c^2*d^2 :=
        Int.mul_pos (Int.mul_pos four (Int.pow_pos cp)) (Int.pow_pos hd)
      omega
    by_cases h : r ≤ 0
    · have hh := Int.mul_nonpos_of_nonpos_of_nonneg h jp
      omega
    · omega
  have diff : r = a - (2*D)*(d*(b*c-a*d)) := by
    calc
      _ = a*(c^2-D*d^2) - (2*D)*(d*(b*c-a*d)) := by unfold r; grind only
      _ = _ := by rw [ec]; grind only
  have less : r < a := by
    rw [diff]
    have diffPos := Int.mul_pos two (Int.mul_pos hd (Int.sub_pos.mpr bc))
    omega

  have sub : a-r = (2*D)*(d*(b*c-a*d)) := by rw [diff, Int.sub_sub_self]
  have mr : m ∣ a-r := by
    rw [sub]
    exact Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_right md)
  have pr : p ∣ a-r := by
    rw [sub]
    exact Int.dvd_mul_of_dvd_right (Int.dvd_mul_of_dvd_left dz)
  have fr : m ∣ r+1 := by
    rw [show r+1 = a+1-(a-r) by omega]
    exact subDiv fa mr
  have hr : 1 < r := by
    by_cases h : r=1
    · rw [h] at fr
      exact False.elim (nt fr)
    · omega
  have ht : t ≠ 0 := by
    intro ht
    rw [ht] at nr
    have pow : 1 < r^2 := by
      rw [show r^2 = r*r by grind only]
      have step := Int.mul_lt_mul_of_pos_left hr rp
      rw [Int.mul_one] at step
      omega
    simp at nr
    omega
  have zero : p ∣ t := subDiv (Int.dvd_mul_of_dvd_left bz) (Int.dvd_mul_of_dvd_right dz)
  let s := if 0 < t then t else -t
  have sp : 0 < s := by unfold s; split <;> omega
  have ss : s^2 = t^2 := by unfold s; split <;> grind only
  have pw : p ∣ s := by
    unfold s
    split
    · exact zero
    · obtain ⟨v,hv⟩ := zero
      exact ⟨-v,by rw [hv]; grind only⟩
  exact ⟨r,s,⟨hr,sp,by rw [ss]; exact nr,fr,pw⟩,less,pr⟩

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem bound {D m p : Int} (dp : 0 < D) (md : m ∣ D) (nt : ¬m ∣ 2)
    (n : Nat) : ∀ a b c d : Int, Good D m p a b → Good D m p c d →
      a+c ≤ (n:Int) → p ∣ a-c := by
  induction n with
  | zero =>
    intro a b c d ha hc le
    have l := ha.1
    have r := hc.1
    omega
  | succ n ih =>
    intro a b c d ha hc le
    rcases Int.lt_trichotomy c a with lt | eq | gt
    · obtain ⟨r,s,ok,small,keep⟩ := lower dp md nt ha hc lt
      have ih' := ih c d r s hc ok (by omega)
      rw [show a-c = a-r-(c-r) by omega]
      exact subDiv keep ih'
    · subst c
      exact ⟨0,by simp⟩
    · obtain ⟨r,s,ok,small,keep⟩ := lower dp md nt hc ha gt
      have ih' := ih a b r s ha ok (by omega)
      rw [show a-c = a-r-(c-r) by omega]
      exact subDiv ih' keep

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem agree (D m p a b c d : Int) (dp : 0 < D) (md : m ∣ D)
    (nt : ¬m ∣ 2) (ha : 1 < a) (hb : 0 < b) (hc : 1 < c) (hd : 0 < d)
    (ea : a^2-D*b^2 = 1) (ec : c^2-D*d^2 = 1) (fa : m ∣ a+1) (fc : m ∣ c+1)
    (bz : p ∣ b) (dz : p ∣ d) : p ∣ a-c :=
  bound dp md nt (a+c).toNat a b c d ⟨ha,hb,ea,fa,bz⟩ ⟨hc,hd,ec,fc,dz⟩ (by omega)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem eqNorm (A B X Y : Int) (eq : A*X^2+2 = B*Y^2) :
    (A*X^2+1)^2 - A*B*(X*Y)^2 = 1 := by
  calc
    _ = 1 + A*X^2*(A*X^2+2-B*Y^2) := by grind only
    _ = 1 := by rw [eq,Int.sub_self,Int.mul_zero,Int.add_zero]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem exclude (A B m p a b X Y : Int) (ap : 0 < A) (bp : 0 < B) (mb : m ∣ B)
    (nt : ¬m ∣ 2) (ha : 1 < a) (hb : 0 < b) (ea : a^2-A*B*b^2 = 1)
    (fa : m ∣ a+1) (bz : p ∣ b) (xp : 0 < X) (yp : 0 < Y)
    (bad : (p ∣ X ∧ ¬p ∣ a-1) ∨ (p ∣ Y ∧ ¬p ∣ a+1)) :
    A*X^2+2 ≠ B*Y^2 := by
  intro hit
  have hc : 1 < A*X^2+1 := by
    have g := Int.mul_pos ap (Int.pow_pos (m:=2) xp)
    omega
  have fc : m ∣ A*X^2+1+1 := by
    rw [show A*X^2+1+1 = B*Y^2 by omega]
    exact Int.dvd_mul_of_dvd_left mb
  have dz : p ∣ X*Y := by
    rcases bad with h|h
    · exact Int.dvd_mul_of_dvd_left h.1
    · exact Int.dvd_mul_of_dvd_right h.1
  have line := agree (A*B) m p a b (A*X^2+1) (X*Y) (Int.mul_pos ap bp)
    (Int.dvd_mul_of_dvd_right mb) nt ha hb hc (Int.mul_pos xp yp) ea (eqNorm A B X Y hit) fa fc bz dz
  rcases bad with ⟨hx,ex⟩|⟨hy,ey⟩
  · have u : p ∣ A*X^2 := by
      rw [show X^2 = X*X by grind only]
      exact Int.dvd_mul_of_dvd_right (Int.dvd_mul_of_dvd_left hx)
    apply ex
    rw [show a-1 = a-(A*X^2+1) - (0-A*X^2) by omega]
    exact subDiv line (subDiv ⟨0,by simp⟩ u)
  · have u : p ∣ B*Y^2 := by
      rw [show Y^2 = Y*Y by grind only]
      exact Int.dvd_mul_of_dvd_right (Int.dvd_mul_of_dvd_left hy)
    apply ey
    rw [show a+1 = a-(A*X^2+1) - (0-B*Y^2) by omega]
    exact subDiv line (subDiv ⟨0,by simp⟩ u)

end IrisDescent

namespace Jade

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem residue (m r : Nat) (x : Int) (xp : 0 < x)
    (dx : (m:Int) ∣ x-r) : x.toNat % m = r % m := by
  obtain ⟨j,hj⟩ := dx
  have e : x = (r:Int) + (m:Int)*j := by omega
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod,Int.natCast_emod,Int.toNat_of_nonneg (by omega),e]
  rw [Int.add_emod,Int.mul_emod (m:Int)]
  simp

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem positive {a x : Int} (ap : 0 < a) (ax : 0 < a*x) : 0 < x := by
  by_cases le : x ≤ 0
  · have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt ap) le
    omega
  · omega

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem big {e L : Nat} {t a : Int} (ap : 0 < a)
    (lt : L ≤ 2*e) (te : (2:Int)^e ≤ t) : (2:Int)^L ≤ a*t^2 := by
  have ep : (0:Int) < 2^e := Int.pow_pos (by decide)
  have nt : 0 ≤ t := by omega
  have sq : (2:Int)^(2*e) ≤ t*t := by
    rw [show 2*e=e+e by omega,Int.pow_add]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right te (by omega)) (Int.mul_le_mul_of_nonneg_left te nt)
  have g := Int.mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) (Int.mul_nonneg nt nt)
  rw [Int.one_mul] at g
  rw [show t^2=t*t by grind only]
  exact Int.le_trans (powerMono lt) (Int.le_trans sq g)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem convert (A B m L rx ry : Nat) (x y : Int)
    (xp : 0 < x) (yp : 0 < y)
    (eq : (A:Int)*x^2+2 = (B:Int)*y^2) (top : (2:Int)^L ≤ (B:Int)*y^2)
    (hx : (m:Int) ∣ x-rx) (hy : (m:Int) ∣ y-ry) :
    IrisGrow.Realizes A B L m (rx%m,ry%m) := by
  refine ⟨x.toNat,y.toNat,by omega,by omega,?_,?_,?_⟩
  · apply Int.ofNat_inj.mp
    simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow,
      Int.toNat_of_nonneg (Int.le_of_lt xp),Int.toNat_of_nonneg (Int.le_of_lt yp)]
    exact eq
  · have h : ((2^L:Nat):Int) ≤ ((B*y.toNat^2:Nat):Int) := by
      simp only [Int.natCast_mul,Int.natCast_pow,Int.toNat_of_nonneg (Int.le_of_lt yp)]
      exact top
    omega
  · rw [residue m rx x xp hx,residue m ry y yp hy]

def checked (A B m L rx ry : Nat) (s : Term) : Bool :=
  let a := (A:Int)
  let b := (B:Int)
  let M := (m:Int)
  decide (0 < a ∧ 0 < b ∧ L ≤ 2*s.e ∧
    ((s.n = -(2*a) ∧ a*M ∣ s.m ∧ a*M ∣ s.a-a*rx ∧ M ∣ s.b-ry) ∨
     (s.n = 2*b ∧ b*M ∣ s.m ∧ b*M ∣ s.a-b*ry ∧ M ∣ s.b-rx)))

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem seed (A B m L rx ry : Nat) (s : Term) (live : State ((A:Int)*B) s)
    (ok : checked A B m L rx ry s = true) :
    IrisGrow.Realizes A B L m (rx%m,ry%m) := by
  unfold checked at ok
  obtain ⟨ap,bp,le,sides⟩ := of_decide_eq_true ok
  obtain ⟨p,q,hp,hq,n,pr,qr⟩ := live
  have sp : (0:Int) < 2^s.e := Int.pow_pos (by decide)
  rcases sides with ⟨N,da,db,dc⟩|⟨N,da,db,dc⟩
  · have pc : C ((A:Int)*m) p s.a := Int.dvd_trans da pr
    obtain ⟨x,hx,xm⟩ := cq pc db
    rw [hx,N] at n
    have xp := positive ap (show 0 < (A:Int)*x by omega)
    have qc := Int.dvd_trans (Int.dvd_trans (Int.dvd_mul_left (A:Int) (m:Int)) da) qr
    have ym : (m:Int) ∣ q-ry := by
      rw [show q-ry=q-s.b+(s.b-ry) by omega]
      exact Int.dvd_add qc dc
    exact convert A B m L rx ry x q xp (by omega)
      (JadeEnd.point A B x q ap n) (big bp le hq) xm ym
  · have pc : C ((B:Int)*m) p s.a := Int.dvd_trans da pr
    obtain ⟨y,hy,ym⟩ := cq pc db
    rw [hy,N] at n
    have yp := positive bp (show 0 < (B:Int)*y by omega)
    have qc := Int.dvd_trans (Int.dvd_trans (Int.dvd_mul_left (B:Int) (m:Int)) da) qr
    have xm : (m:Int) ∣ q-rx := by
      rw [show q-rx=q-s.b+(s.b-rx) by omega]
      exact Int.dvd_add qc dc
    have id : (B:Int)*((A:Int)*q^2+2) = (B:Int)*((B:Int)*y^2) := by
      have g : ((B:Int)*y)^2 - (A:Int)*B*q^2 = 2*B := n
      grind only
    have eq : (A:Int)*q^2+2 = (B:Int)*y^2 := by
      rw [Int.mul_eq_mul_left_iff] at id <;> omega
    have hi := big ap le hq
    exact convert A B m L rx ry q y (by omega) yp eq (by omega) xm ym

end Jade

namespace Ivy28

-- Allocate each prime to the divisor or to its complementary factor.
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma primeDivisorSubset (P : Finset ℕ) (f : ℕ)
    (pr : ∀ p ∈ P, Nat.Prime p) (dv : f ∣ ∏ p ∈ P, p) :
    ∃ S : Finset ℕ, S ⊆ P ∧ f = ∏ p ∈ S, p := by
  induction P using Finset.induction_on generalizing f with
  | empty =>
    refine ⟨∅, Finset.empty_subset _, ?_⟩
    rw [Finset.prod_empty] at dv ⊢
    exact Nat.eq_one_of_dvd_one dv
  | @insert p P fresh ih =>
    have hp : Nat.Prime p := pr p (Finset.mem_insert_self _ _)
    have rest : ∀ q ∈ P, Nat.Prime q :=
      fun q h => pr q (Finset.mem_insert.mpr (Or.inr h))
    rw [Finset.prod_insert fresh] at dv
    obtain ⟨k, hk⟩ := dv
    have pk : p ∣ f*k := ⟨∏ q ∈ P, q, hk.symm⟩
    rcases hp.dvd_mul.mp pk with ⟨r, hr⟩ | ⟨r, hr⟩
    · have rd : r ∣ ∏ q ∈ P, q := by
        refine ⟨k, Nat.eq_of_mul_eq_mul_left hp.pos ?_⟩
        rw [hk, hr, mul_assoc p r k]
      obtain ⟨S, sub, eq⟩ := ih r rest rd
      refine ⟨insert p S, ?_, ?_⟩
      · intro q hq
        rcases Finset.mem_insert.mp hq with h | h
        · exact Finset.mem_insert.mpr (Or.inl h)
        · exact Finset.mem_insert.mpr (Or.inr (sub h))
      · rw [Finset.prod_insert (show p ∉ S from fun h => fresh (sub h)), hr, eq]
    · have fd : f ∣ ∏ q ∈ P, q := by
        refine ⟨r, Nat.eq_of_mul_eq_mul_left hp.pos ?_⟩
        rw [hk, hr, mul_left_comm f p r]
      obtain ⟨S, sub, eq⟩ := ih f rest fd
      exact ⟨S, fun _ h => Finset.mem_insert.mpr (Or.inr (sub h)), eq⟩

-- All characters below are computed by powers in ℕ. The table checks
-- only primes that can occur in P or Q and all their nonzero residues.
def oddPrimes : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,
  61,67,71,73,79,83,89,97,101,103,107,109,113]

def alpha (p : ℕ) : Bool := decide (p%4=3)
def beta (p : ℕ) : Bool := decide (p%8=3 ∨ p%8=5)
def symbol (p x : ℕ) : Bool := decide (x^((p-1)/2)%p = p-1)
def HasSign (p x : ℕ) (b : Bool) : Prop :=
  x^((p-1)/2)%p = if b then p-1 else 1

instance (p x : ℕ) (b : Bool) : Decidable (HasSign p x b) := by
  unfold HasSign
  infer_instance

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem inOddPrimes (p : ℕ) (pr : p.Prime) (low : 2 < p) (high : p ≤ 113) :
    p ∈ oddPrimes := by
  have t : (List.range 114).all (fun n => decide (n.Prime → 2 < n → n ∈ oddPrimes)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp t p (List.mem_range.mpr (by omega))) pr low

def checkRow (p : ℕ) : Bool :=
  decide (2 < p ∧ (p-1)*(p-1)%p = 1 ∧ HasSign p (p-1) (alpha p) ∧ HasSign p 2 (beta p)) &&
  (List.range p).all (fun w => decide (0 < w → HasSign p (w^2) false)) &&
  oddPrimes.all (fun q => decide (q ≠ p → HasSign p q (symbol p q) ∧
    Bool.xor (symbol p q) (symbol q p) = (alpha p && alpha q)))

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem allCharacters : oddPrimes.all checkRow = true := by
  decide +kernel

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem characterRow (p : ℕ) (hp : p ∈ oddPrimes) :
    (2 < p ∧ (p-1)*(p-1)%p = 1 ∧ HasSign p (p-1) (alpha p) ∧ HasSign p 2 (beta p)) ∧
    (∀ w : ℕ, w < p → 0 < w → HasSign p (w^2) false) ∧
    (∀ q ∈ oddPrimes, q ≠ p → HasSign p q (symbol p q) ∧
      Bool.xor (symbol p q) (symbol q p) = (alpha p && alpha q)) := by
  have row := List.all_eq_true.mp allCharacters p hp
  unfold checkRow at row
  rw [Bool.and_eq_true, Bool.and_eq_true] at row
  exact ⟨of_decide_eq_true row.1.1,
    fun w hw => of_decide_eq_true (List.all_eq_true.mp row.1.2 w (List.mem_range.mpr hw)),
    fun q hq => of_decide_eq_true (List.all_eq_true.mp row.2 q hq)⟩

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem signMul {p x y : ℕ} {a b : Bool} (hp : p ∈ oddPrimes)
    (hx : HasSign p x a) (hy : HasSign p y b) :
    HasSign p (x*y) (Bool.xor a b) := by
  obtain ⟨⟨low, sqr, _, _⟩, _, _⟩ := characterRow p hp
  have one : 1%p = 1 := Nat.mod_eq_of_lt (by omega)
  have neg : (p-1)%p = p-1 := Nat.mod_eq_of_lt (by omega)
  unfold HasSign at *
  rw [Nat.mul_pow, Nat.mul_mod, hx, hy]
  cases a <;> cases b <;> simp [sqr, one, neg]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem signUnique {p x y : ℕ} {a b : Bool} (hp : p ∈ oddPrimes)
    (hx : HasSign p x a) (hy : HasSign p y b) (eq : x%p = y%p) : a = b := by
  have low := (characterRow p hp).1.1
  unfold HasSign at hx hy
  rw [Nat.pow_mod, eq, ← Nat.pow_mod] at hx
  cases a <;> cases b <;> simp at hx hy ⊢ <;> omega

-- A product of primes has sign equal to the parity of the selected bits.
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem productSign {p : ℕ} (hp : p ∈ oddPrimes) (S : Finset ℕ)
    (hs : ∀ q ∈ S, q ∈ oddPrimes ∧ q ≠ p) :
    HasSign p (∏ q ∈ S, q) (decide ((∑ q ∈ S, (symbol p q).toNat)%2 = 1)) := by
  induction S using Finset.induction_on with
  | empty =>
    have low := (characterRow p hp).1.1
    simp [HasSign, Nat.mod_eq_of_lt (show 1 < p by omega)]
  | @insert q S fresh ih =>
    obtain ⟨inv, ne⟩ := hs q (Finset.mem_insert_self _ _)
    have hq := ((characterRow p hp).2.2 q inv ne).1
    have hS := ih (fun r hr => hs r (Finset.mem_insert.mpr (Or.inr hr)))
    have join := signMul hp hq hS
    have flip (b : Bool) (k : ℕ) :
        decide ((b.toNat+k)%2=1) = Bool.xor b (decide (k%2=1)) := by
      have alt : k%2=0 ∨ k%2=1 := by omega
      rcases alt with h | h
      · have hk : (1+k)%2=1 := by omega
        cases b <;> simp [h, hk]
      · have hk : (1+k)%2=0 := by omega
        cases b <;> simp [h, hk]
    rw [Finset.prod_insert fresh, Finset.sum_insert fresh, flip]
    exact join

-- Translate the two local conditions into prescribed parity bits.
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem positiveTwo {p x w : ℕ} {a : Bool} (hp : p ∈ oddPrimes)
    (hx : HasSign p x a) (lt : w < p) (hit : x*w^2%p = 2%p) : a = beta p := by
  obtain ⟨⟨low, _, _, two⟩, units, _⟩ := characterRow p hp
  have pos : 0 < w := by
    by_contra h
    rw [show w = 0 by omega, Nat.mod_eq_of_lt low] at hit
    simp at hit
  have hv := signMul hp hx (units w lt pos)
  simpa using signUnique hp hv two hit

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem negativeTwo {p x w : ℕ} {a : Bool} (hp : p ∈ oddPrimes)
    (hx : HasSign p x a) (lt : w < p) (hit : (x*w^2+2)%p = 0) :
    a = Bool.xor (alpha p) (beta p) := by
  obtain ⟨⟨low, _, neg, two⟩, units, _⟩ := characterRow p hp
  have pos : 0 < w := by
    by_contra h
    simp [show w = 0 by omega, Nat.mod_eq_of_lt low] at hit
  have hv := signMul hp hx (units w lt pos)
  have both : Nat.ModEq p (x*w^2+2) ((p-1)*2+2) := by
    change (x*w^2+2)%p = ((p-1)*2+2)%p
    rw [hit, show (p-1)*2+2 = p*2 by omega, Nat.mul_mod_right]
  have eq : Nat.ModEq p (x*w^2) ((p-1)*2) := Nat.ModEq.add_right_cancel' 2 both
  simpa using signUnique hp hv (signMul hp neg two) eq

def dot (p : ℕ) (S : Finset ℕ) : Bool :=
  decide ((∑ q ∈ S, (symbol p q).toNat)%2 = 1)

def rootTest (neg : Bool) (x p : ℕ) : Prop :=
  ∃ w : ℕ, w < p ∧ (if neg then (x*w^2+2)%p = 0 else x*w^2%p = 2%p)

def requiredBit (neg : Bool) (p : ℕ) : Bool :=
  if neg then Bool.xor (alpha p) (beta p) else beta p

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem rootBit {p x : ℕ} {a neg : Bool} (hp : p ∈ oddPrimes)
    (hx : HasSign p x a) (hit : rootTest neg x p) : a = requiredBit neg p := by
  obtain ⟨w, lt, h⟩ := hit
  cases neg
  · exact positiveTwo hp hx lt h
  · exact negativeTwo hp hx lt h

-- The prime factors in S are precisely the extra copies contributed by f.
-- They disappear from the parity calculation.
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem doubledFactors {p : ℕ} (hp : p ∈ oddPrimes) (P S : Finset ℕ)
    (pr : ∀ q ∈ P, q ∈ oddPrimes ∧ q ≠ p) (sub : S ⊆ P) :
    HasSign p ((∏ q ∈ P, q)*(∏ q ∈ S, q)) (dot p (P \ S)) := by
  have hs : HasSign p (∏ q ∈ S, q) (dot p S) :=
    productSign hp S (fun q h => pr q (sub h))
  have hr : HasSign p (∏ q ∈ P \ S, q) (dot p (P \ S)) :=
    productSign hp _ (fun q h => pr q (Finset.mem_sdiff.mp h).1)
  have both := signMul hp (signMul hp hr hs) hs
  rw [Finset.prod_sdiff sub] at both
  have cancel (a b : Bool) : Bool.xor (Bool.xor a b) b = a := by
    cases a <;> cases b <;> rfl
  rw [cancel] at both
  exact both

-- neg = false corresponds to a*u²+2=b*v². The other sign swaps the local tests.
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem supportBits (P Q : Finset ℕ) (dis : Disjoint P Q) (three : 3 ∈ P)
    (pr : ∀ p ∈ P ∪ Q, Nat.Prime p ∧ 2 < p ∧ p ≤ 113)
    (f g : ℕ) (fd : f ∣ ∏ p ∈ P, p) (gd : g ∣ ∏ p ∈ Q, p)
    (neg : Bool)
    (rp : ∀ p ∈ P, rootTest neg ((∏ q ∈ Q, q)*g) p)
    (rq : ∀ q ∈ Q, rootTest (!neg) (3*(∏ p ∈ P, p)*f) q) :
    ∃ S T : Finset ℕ, S ⊆ P ∧ T ⊆ Q ∧ f = (∏ p ∈ S, p) ∧ g = (∏ p ∈ T, p) ∧
      (∀ p ∈ P, dot p (Q \ T) = requiredBit neg p) ∧
      (∀ q ∈ Q, Bool.xor (symbol q 3) (dot q (P \ S)) = requiredBit (!neg) q) := by
  have lp (p : ℕ) (h : p ∈ P) := pr p (Finset.mem_union.mpr (Or.inl h))
  have lq (q : ℕ) (h : q ∈ Q) := pr q (Finset.mem_union.mpr (Or.inr h))
  have mp (p : ℕ) (h : p ∈ P) : p ∈ oddPrimes :=
    inOddPrimes p (lp p h).1 (lp p h).2.1 (lp p h).2.2
  have mq (q : ℕ) (h : q ∈ Q) : q ∈ oddPrimes :=
    inOddPrimes q (lq q h).1 (lq q h).2.1 (lq q h).2.2
  have sep (p q : ℕ) (h : p ∈ P) (k : q ∈ Q) : p ≠ q := by
    rintro rfl
    exact Finset.disjoint_left.mp dis h k
  obtain ⟨S, sub, fs⟩ := primeDivisorSubset P f (fun p h => (lp p h).1) fd
  obtain ⟨T, inc, gt⟩ := primeDivisorSubset Q g (fun q h => (lq q h).1) gd
  refine ⟨S,T,sub,inc,fs,gt,?_,?_⟩
  · intro p h
    have rhs := doubledFactors (mp p h) Q T
      (fun q k => ⟨mq q k, (sep p q h k).symm⟩) inc
    rw [← gt] at rhs
    exact rootBit (mp p h) rhs (rp p h)
  · intro q k
    have lhs := doubledFactors (mq q k) P S (fun p h => ⟨mp p h, sep p q h k⟩) sub
    rw [← fs] at lhs
    have h3 := ((characterRow q (mq q k)).2.2 3 (mp 3 three) (sep 3 q three k)).1
    have coeff := signMul (mq q k) h3 lhs
    rw [← Nat.mul_assoc] at coeff
    exact rootBit (mq q k) coeff (rq q k)

def B (a : Bool) : ZMod 2 := if a then 1 else 0

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma xorSum (a b : Bool) : B (Bool.xor a b) = B a + B b := by
  cases a <;> cases b <;> decide

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma dotSum (p : ℕ) (S : Finset ℕ) :
    B (dot p S) = ∑ q ∈ S, B (symbol p q) := by
  have step (a : Bool) (n : ℕ) :
      B (decide ((a.toNat + n) % 2 = 1)) = B a + B (decide (n % 2 = 1)) := by
    rw [Nat.add_mod]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> cases a <;> decide
  unfold dot
  induction S using Finset.induction_on with
  | empty => simp [B]
  | @insert q s h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h, step, ih]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma oddAlpha (u v : ℕ) (hu : u % 2 = 1) (hv : v % 2 = 1) :
    alpha (u*v) = Bool.xor (alpha u) (alpha v) := by
  have residues (x : ℕ) (hx : x % 2 = 1) : x % 4 = 1 ∨ x % 4 = 3 := by
    have parity : x % 4 % 2 = 1 := (Nat.mod_mod_of_dvd x (by decide : 2 ∣ 4)).trans hx
    omega
  unfold alpha
  rw [Nat.mul_mod u v 4]
  rcases residues u hu with a | a <;>
    rcases residues v hv with b | b <;> rw [a,b] <;> decide

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma oddBeta (u v : ℕ) (hu : u % 2 = 1) (hv : v % 2 = 1) :
    beta (u*v) = Bool.xor (beta u) (beta v) := by
  have residues (x : ℕ) (hx : x % 2 = 1) :
      x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by
    have parity : x % 8 % 2 = 1 := (Nat.mod_mod_of_dvd x (by decide : 2 ∣ 8)).trans hx
    omega
  unfold beta
  rw [Nat.mul_mod u v 8]
  rcases residues u hu with a | a | a | a <;>
    rcases residues v hv with b | b | b | b <;> rw [a,b] <;> decide

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma oddSelected (P : Finset ℕ) (h : ∀ p ∈ P, p % 2 = 1) :
    (∏ p ∈ P, p) % 2 = 1 := by
  revert h
  refine Finset.induction_on P ?_ ?_
  · intro _
    simp
  · intro p T fresh ih odd
    have hp : p % 2 = 1 := odd p (by simp)
    have ht : ∀ q ∈ T, q % 2 = 1 := fun q hq => odd q (by simp [hq])
    calc
      _ = (p % 2 * ((∏ q ∈ T, q) % 2)) % 2 := by
        rw [Finset.prod_insert fresh, Nat.mul_mod]
      _ = 1 := by simp [hp, ih ht]

-- Each element of S occurs twice, so only the complement contributes.
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma bitsSelected (P S : Finset ℕ) (h : ∀ p ∈ P, p % 2 = 1) (sub : S ⊆ P)
    (c : ℕ → Bool)
    (mul : ∀ u v : ℕ, u % 2 = 1 → v % 2 = 1 → c (u*v) = Bool.xor (c u) (c v)) :
    B (c ((∏ p ∈ P, p) * (∏ p ∈ S, p))) = ∑ p ∈ P \ S, B (c p) := by
  have cancel (b : Bool) : Bool.xor b b = false := by cases b <;> rfl
  have one : c 1 = false := by
    have eq := mul 1 1 (by decide) (by decide)
    rw [one_mul, cancel] at eq
    exact eq
  have eval : ∀ T : Finset ℕ, (∀ p ∈ T, p % 2 = 1) →
      B (c (∏ p ∈ T, p)) = ∑ p ∈ T, B (c p) := by
    intro T
    refine Finset.induction_on T ?_ ?_
    · intro _
      simp [one, B]
    · intro p U fresh ih odd
      have hp : p % 2 = 1 := odd p (by simp)
      have hu : ∀ q ∈ U, q % 2 = 1 := fun q hq => odd q (by simp [hq])
      rw [Finset.prod_insert fresh, mul p _ hp (oddSelected U hu), xorSum,
        ih hu, Finset.sum_insert fresh]
  have hs : ∀ p ∈ S, p % 2 = 1 := fun p hp => h p (sub hp)
  have splitSum : (∑ p ∈ P \ S, B (c p)) + (∑ p ∈ S, B (c p)) =
      ∑ p ∈ P, B (c p) := Finset.sum_sdiff sub
  rw [mul _ _ (oddSelected P h) (oddSelected S hs), xorSum, eval P h,
    ← splitSum, add_assoc, ← eval S hs, ← xorSum, cancel]
  simp [B]

end Ivy28

namespace Quince
open Ivy28

def coeff (q p : ℕ) : Bool :=
  if q = 0 then alpha p else if q = 1 then beta p else symbol q p

def rhs (q : ℕ) : Bool :=
  if q = 0 then true else if q = 1 then false else
  Bool.xor (symbol q 3) (Bool.xor (alpha q) (beta q))

def permitted (Q : Finset ℕ) (q : ℕ) : Prop := q = 0 ∨ q = 1 ∨ q ∈ Q

def Necessary (P Q S : Finset ℕ) : Prop :=
  ∀ q, permitted Q q → (∑ p ∈ P \ S, B (coeff q p)) = B (rhs q)

def parity (f : ℕ → Bool) : List ℕ → Bool
  | [] => false
  | q :: qs => Bool.xor (f q) (parity f qs)

def allows (qs : List ℕ) (p : ℕ) : Bool := !(parity (fun q => coeff q p) qs)

def tagged (m p : ℕ) : Bool := (m / 2^p) % 2 == 1

structure Rule where
  qs : List ℕ
  ok : ℕ

def valid (r : Rule) : Bool :=
  parity rhs r.qs &&
  oddPrimes.all (fun p => !(tagged r.ok p) || allows r.qs p)

def matchesRule (P Q : List ℕ) (r : Rule) : Bool :=
  P.all (tagged r.ok) && r.qs.all (fun q => q == 0 || q == 1 || Q.contains q)

variable {P Q S : Finset ℕ}

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma necessary (sub : S ⊆ P) (odd : ∀ p ∈ P, p%2 = 1)
    (res : ((∏ p ∈ P, p)*(∏ p ∈ S, p))%8 = 7)
    (loc : ∀ q ∈ Q, Bool.xor (symbol q 3) (dot q (P \ S)) =
      Bool.xor (alpha q) (beta q)) : Necessary P Q S := by
  intro q hq
  by_cases q0 : q = 0
  · subst q
    change (∑ p ∈ P \ S, B (alpha p)) = B true
    rw [← bitsSelected P S odd sub alpha oddAlpha]
    have rem : ((∏ p ∈ P, p)*(∏ p ∈ S, p))%4 = 3 := by
      rw [← Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 8), res]
    unfold alpha
    rw [rem]
    decide
  by_cases q1 : q = 1
  · subst q
    change (∑ p ∈ P \ S, B (beta p)) = B false
    rw [← bitsSelected P S odd sub beta oddBeta]
    unfold beta
    rw [res]
    decide
  unfold permitted at hq
  have mem : q ∈ Q := (hq.resolve_left q0).resolve_left q1
  have cancel (b : Bool) : B b + B b = 0 := by
    rw [← xorSum]
    cases b <;> decide
  simp only [coeff, rhs, if_neg q0, if_neg q1]
  rw [← dotSum, ← loc q mem, xorSum, xorSum, ← add_assoc, cancel, zero_add]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma paritySum (h : Necessary P Q S) (qs : List ℕ)
    (ok : ∀ q ∈ qs, permitted Q q) :
    (∑ p ∈ P \ S, B (parity (fun q => coeff q p) qs)) = B (parity rhs qs) := by
  induction qs with
  | nil => simp [parity, B]
  | cons q qs ih =>
    have hd : permitted Q q := ok q (List.mem_cons.mpr (Or.inl rfl))
    have tl : ∀ u ∈ qs, permitted Q u :=
      fun u hu => ok u (List.mem_cons.mpr (Or.inr hu))
    simp only [parity, xorSum, Finset.sum_add_distrib]
    rw [h q hd, ih tl]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma impossible (h : Necessary P Q S) (qs : List ℕ)
    (ok : ∀ q ∈ qs, permitted Q q) (allowed : ∀ p ∈ P, allows qs p = true)
    (bad : parity rhs qs = true) : False := by
  have eq := paritySum h qs ok
  have zero : (∑ p ∈ P \ S, B (parity (fun q => coeff q p) qs)) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro p hp
    have bit : parity (fun q => coeff q p) qs = false := by
      simpa [allows] using allowed p (Finset.mem_sdiff.mp hp).1
    simp [bit, B]
  rw [zero, bad] at eq
  exact (by decide : (0 : ZMod 2) ≠ B true) eq

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma ruleSound (r : Rule) (test : valid r = true) (h : Necessary P Q S)
    (cover : ∀ p ∈ P, tagged r.ok p = true)
    (domain : ∀ p ∈ P, p ∈ oddPrimes)
    (places : ∀ q ∈ r.qs, permitted Q q) : False := by
  rw [valid, Bool.and_eq_true] at test
  refine impossible h r.qs places ?_ test.1
  intro p hp
  have check := List.all_eq_true.mp test.2 p (domain p hp)
  simpa [cover p hp] using check

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma listSound (r : Rule) (test : valid r = true) (X Y : List ℕ)
    (h : Necessary X.toFinset Y.toFinset S)
    (domain : ∀ p ∈ X, p ∈ oddPrimes)
    (hit : matchesRule X Y r = true) : False := by
  rw [matchesRule, Bool.and_eq_true] at hit
  refine ruleSound r test h ?_ ?_ ?_
  · intro p hp
    exact List.all_eq_true.mp hit.1 p (List.mem_toFinset.mp hp)
  · intro p hp
    exact domain p (List.mem_toFinset.mp hp)
  · intro q hq
    have check := List.all_eq_true.mp hit.2 q hq
    simpa [permitted, or_assoc] using check

end Quince

namespace Quince
open Ivy28

def A (P : Finset ℕ) := ∏ p ∈ P, p
def T (P : Finset ℕ) := ∏ p ∈ P, (p-1)

def lastFour : List (List ℕ) := [[67, 71, 73, 79], [67, 71, 73, 83], [67, 71, 73, 89], [67, 71, 73, 97], [67, 71, 73, 101], [67, 71, 73, 103], [67, 71, 73, 107], [67, 71, 73, 109], [67, 71, 73, 113], [67, 71, 79, 83], [67, 71, 79, 89], [67, 71, 79, 97], [67, 71, 79, 101], [67, 71, 79, 103], [67, 71, 83, 89], [67, 71, 83, 97], [67, 73, 79, 83], [67, 73, 79, 89], [67, 73, 79, 97], [67, 73, 79, 101], [67, 73, 83, 89], [71, 73, 79, 83], [71, 73, 79, 89], [71, 73, 83, 89]]

def core : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

variable {P Q S R U : Finset ℕ}

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma fromMain (dis : Disjoint P Q) (eq : P ∪ Q = U) :
    A U = A P * A Q ∧ T U = T P * T Q := by
  rw [← eq]
  unfold A T
  exact ⟨Finset.prod_union dis, Finset.prod_union dis⟩

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma fromList (ls : List ℕ) (nd : ls.Nodup) :
    A ls.toFinset = ls.prod ∧ T ls.toFinset = (ls.map (fun p => p-1)).prod := by
  induction ls with
  | nil => simp [A, T]
  | cons p ls ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nd
    have miss : p ∉ ls.toFinset := by simpa using fresh
    obtain ⟨a, t⟩ := ih rest
    unfold A at a
    unfold T at t
    simp [A, T, Finset.prod_insert miss, a, t]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma factors {p : ℕ} (fresh : p ∉ P) :
    A (insert p P) = p*A P ∧ T (insert p P) = (p-1)*T P := by
  unfold A T
  exact ⟨Finset.prod_insert fresh, Finset.prod_insert fresh⟩

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma ratio (sub : R ⊆ P) (pos : ∀ p ∈ P, 2 < p)
    (strict : 2*T Q < A Q) : 2*(T P*T Q)*A R < (A P*A Q)*T R := by
  have cutT : T (P \ R) * T R = T P := by
    unfold T
    exact Finset.prod_sdiff sub
  have cutA : A (P \ R) * A R = A P := by
    unfold A
    exact Finset.prod_sdiff sub
  have le : T (P \ R) ≤ A (P \ R) := by
    unfold T A
    exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p _ => Nat.sub_le p 1)
  have bound : T P * A R ≤ A P * T R := by
    rw [← cutT, ← cutA]
    calc
      _ ≤ A (P \ R) * T R * A R := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ le)
      _ = _ := by ac_rfl
  have tp : 0 < T P := by
    unfold T
    refine Finset.prod_pos ?_
    intro p hp
    have := pos p hp
    omega
  have ar : 0 < A R := by
    unfold A
    refine Finset.prod_pos ?_
    intro p hp
    have := pos p (sub hp)
    omega
  calc
    _ = (2*T Q) * (T P*A R) := by ac_rfl
    _ < A Q * (T P*A R) := mul_lt_mul_of_pos_right strict (mul_pos tp ar)
    _ ≤ A Q * (A P*T R) := Nat.mul_le_mul_left _ bound
    _ = _ := by ac_rfl

end Quince

namespace Rose
open Quince

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma member (p : ℕ) (hp : Nat.Prime p) (S : Finset ℕ)
    (primes : ∀ q ∈ S, Nat.Prime q) (dv : p ∣ ∏ q ∈ S, q) : p ∈ S := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at dv
    exact False.elim (hp.ne_one (Nat.eq_one_of_dvd_one dv))
  | @insert q S fresh ih =>
    rw [Finset.prod_insert fresh] at dv
    apply Finset.mem_insert.mpr
    rcases hp.dvd_mul.mp dv with h | h
    · have hq := primes q (Finset.mem_insert_self _ _)
      exact Or.inl (((Nat.dvd_prime hq).mp h).resolve_left hp.ne_one)
    · exact Or.inr (ih (fun r hr => primes r (Finset.mem_insert.mpr (Or.inr hr))) h)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma uniqueSupport (P R : Finset ℕ)
    (pp : ∀ p ∈ P, Nat.Prime p) (pr : ∀ p ∈ R, Nat.Prime p)
    (eq : Quince.A P = Quince.A R) : P = R := by
  ext p
  constructor
  · intro h
    apply member p (pp p h) R pr
    change p ∣ Quince.A R
    rw [← eq]
    exact Finset.dvd_prod_of_mem (fun q : ℕ => q) h
  · intro h
    apply member p (pr p h) P pp
    change p ∣ Quince.A P
    rw [eq]
    exact Finset.dvd_prod_of_mem (fun q : ℕ => q) h

end Rose

namespace Sage
open Ivy28 Quince

def rhsR (q : ℕ) : Bool :=
  if q = 0 then true else if q = 1 then false else beta q

def NecessaryR (Q P R : Finset ℕ) : Prop :=
  ∀ p, permitted P p → (∑ q ∈ Q \ R, B (coeff p q)) = B (rhsR p)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma necessaryR {Q P R : Finset ℕ} (sub : R ⊆ Q) (odd : ∀ q ∈ Q, q%2 = 1)
    (res : ((∏ q ∈ Q, q)*(∏ q ∈ R, q))%8 = 7)
    (loc : ∀ p ∈ P, dot p (Q \ R) = beta p) : NecessaryR Q P R := by
  intro p hp
  by_cases p0 : p = 0
  · subst p
    change (∑ q ∈ Q \ R, B (alpha q)) = B true
    rw [← bitsSelected Q R odd sub alpha oddAlpha]
    have rem : ((∏ q ∈ Q, q)*(∏ q ∈ R, q))%4 = 3 := by
      rw [← Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 8), res]
    unfold alpha
    rw [rem]
    decide
  by_cases p1 : p = 1
  · subst p
    change (∑ q ∈ Q \ R, B (beta q)) = B false
    rw [← bitsSelected Q R odd sub beta oddBeta]
    unfold beta
    rw [res]
    decide
  unfold permitted at hp
  have mem : p ∈ P := (hp.resolve_left p0).resolve_left p1
  simp only [coeff, rhsR, if_neg p0, if_neg p1]
  rw [← dotSum, loc p mem]

def validR (r : Rule) : Bool :=
  parity rhsR r.qs &&
  oddPrimes.all (fun p => !(tagged r.ok p) || allows r.qs p)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma paritySumR {P Q S : Finset ℕ} (h : NecessaryR P Q S) (qs : List ℕ)
    (ok : ∀ q ∈ qs, permitted Q q) :
    (∑ p ∈ P \ S, B (parity (fun q => coeff q p) qs)) = B (parity rhsR qs) := by
  induction qs with
  | nil => simp [parity, B]
  | cons q qs ih =>
    have hd : permitted Q q := ok q (List.mem_cons.mpr (Or.inl rfl))
    have tl : ∀ u ∈ qs, permitted Q u :=
      fun u hu => ok u (List.mem_cons.mpr (Or.inr hu))
    simp only [parity, xorSum, Finset.sum_add_distrib]
    rw [h q hd, ih tl]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma impossibleR {P Q S : Finset ℕ} (h : NecessaryR P Q S) (qs : List ℕ)
    (ok : ∀ q ∈ qs, permitted Q q) (allowed : ∀ p ∈ P, allows qs p = true)
    (bad : parity rhsR qs = true) : False := by
  have eq := paritySumR h qs ok
  have zero : (∑ p ∈ P \ S, B (parity (fun q => coeff q p) qs)) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro p hp
    have bit : parity (fun q => coeff q p) qs = false := by
      simpa [allows] using allowed p (Finset.mem_sdiff.mp hp).1
    simp [bit, B]
  rw [zero, bad] at eq
  exact (by decide : (0 : ZMod 2) ≠ B true) eq

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma ruleSoundR {P Q S : Finset ℕ} (r : Rule) (test : validR r = true)
    (h : NecessaryR P Q S) (cover : ∀ p ∈ P, tagged r.ok p = true)
    (domain : ∀ p ∈ P, p ∈ oddPrimes)
    (places : ∀ q ∈ r.qs, permitted Q q) : False := by
  rw [validR, Bool.and_eq_true] at test
  refine impossibleR h r.qs places ?_ test.1
  intro p hp
  have check := List.all_eq_true.mp test.2 p (domain p hp)
  simpa [cover p hp] using check

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma listSoundR {S : Finset ℕ} (r : Rule) (test : validR r = true) (X Y : List ℕ)
    (h : NecessaryR X.toFinset Y.toFinset S)
    (domain : ∀ p ∈ X, p ∈ oddPrimes)
    (hit : matchesRule X Y r = true) : False := by
  rw [matchesRule, Bool.and_eq_true] at hit
  refine ruleSoundR r test h ?_ ?_ ?_
  · intro p hp
    exact List.all_eq_true.mp hit.1 p (List.mem_toFinset.mp hp)
  · intro p hp
    exact domain p (List.mem_toFinset.mp hp)
  · intro q hq
    have check := List.all_eq_true.mp hit.2 q hq
    simpa [permitted, or_assoc] using check

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma isolate (X H : Finset ℕ) (p : ℕ) (c : ℕ → Bool) (b : Bool)
    (hp : p ∉ H) (cp : c p = true)
    (off : ∀ q ∈ X, q ∉ H → q ≠ p → c q = false)
    (eq : (∑ q ∈ X, B (c q)) = B b) :
    (p ∈ X ↔ Bool.xor b (decide ((∑ q ∈ X ∩ H, (c q).toNat) % 2 = 1)) = true) := by
  have bits (L : Finset ℕ) :
      B (decide ((∑ q ∈ L, (c q).toNat) % 2 = 1)) = ∑ q ∈ L, B (c q) := by
    have step (a : Bool) (n : ℕ) :
        B (decide ((a.toNat + n) % 2 = 1)) = B a + B (decide (n % 2 = 1)) := by
      rw [Nat.add_mod]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> cases a <;> decide
    induction L using Finset.induction_on with
    | empty => simp [B]
    | @insert q s h ih =>
      rw [Finset.sum_insert h, Finset.sum_insert h, step, ih]
  have vanish (q : ℕ) (hq : q ∈ X \ (X ∩ H)) (ne : q ≠ p) : B (c q) = 0 := by
    obtain ⟨hx,miss⟩ := Finset.mem_sdiff.mp hq
    have nh : q ∉ H := fun h => miss (Finset.mem_inter.mpr ⟨hx,h⟩)
    simp [off q hx nh ne, B]
  have outside : (∑ q ∈ X \ (X ∩ H), B (c q)) = B (decide (p ∈ X)) := by
    by_cases hx : p ∈ X
    · have mem : p ∈ X \ (X ∩ H) :=
        Finset.mem_sdiff.mpr ⟨hx, fun h => hp (Finset.mem_inter.mp h).2⟩
      rw [Finset.sum_eq_single_of_mem p mem vanish, cp, decide_eq_true hx]
    · have zero : (∑ q ∈ X \ (X ∩ H), B (c q)) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro q hq
        exact vanish q hq (fun e => hx (e ▸ (Finset.mem_sdiff.mp hq).1))
      rw [zero]
      simp [hx, B]
  have sub : X ∩ H ⊆ X := fun _ h => (Finset.mem_inter.mp h).1
  have total : (∑ q ∈ X \ (X ∩ H), B (c q)) + (∑ q ∈ X ∩ H, B (c q)) =
      ∑ q ∈ X, B (c q) := Finset.sum_sdiff sub
  rw [outside, ← bits (X ∩ H), eq] at total
  have solve : ∀ u v w : Bool, B u + B v = B w →
      (u = true ↔ Bool.xor w v = true) := by decide
  simpa only [decide_eq_true_eq] using solve _ _ _ total

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma freeChoice (X : Finset ℕ) (free : List ℕ) :
    ∃ d ∈ free.sublists, d.toFinset = X ∩ free.toFinset := by
  refine ⟨free.filter (fun p => decide (p ∈ X)), ?_, ?_⟩
  · apply List.mem_sublists.mpr
    apply List.filter_sublist
  · ext p
    simp [and_comm]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma prodMask (S : Finset ℕ) (ps : List ℕ) (b : ℕ → Bool) (nd : ps.Nodup)
    (sub : S ⊆ ps.toFinset) (ok : ∀ p ∈ ps, (p ∈ ps.toFinset \ S ↔ b p = true)) :
    A S = (ps.filter (fun p => !(b p))).prod := by
  have eq : S = (ps.filter (fun p => !(b p))).toFinset := by
    ext p
    rw [List.mem_toFinset, List.mem_filter]
    constructor
    · intro hp
      have mem := List.mem_toFinset.mp (sub hp)
      refine ⟨mem, ?_⟩
      have no : ¬ b p = true := fun h => (Finset.mem_sdiff.mp ((ok p mem).mpr h)).2 hp
      simpa using no
    · rintro ⟨mem, bit⟩
      by_contra miss
      have yes := (ok p mem).mp (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr mem, miss⟩)
      simp [yes] at bit
  rw [eq]
  have nd' : (ps.filter (fun p => !(b p))).Nodup := by
    apply List.Nodup.filter
    exact nd
  exact (Quince.fromList _ nd').1

def which (rows : List (ℕ × List ℕ)) (p : ℕ) := (rows.lookup p).getD []

def color (ids : List ℕ) (p : ℕ) := parity (fun q => coeff q p) ids

def predict (rows : List (ℕ × List ℕ)) (right : ℕ → Bool) (free d : List ℕ) (p : ℕ) :=
  if p ∈ free then decide (p ∈ d.toFinset) else
  Bool.xor (parity right (which rows p))
    (decide ((∑ q ∈ d.toFinset, (color (which rows p) q).toNat)%2 = 1))

def checkPivots (ps qs free : List ℕ) (rows : List (ℕ × List ℕ)) : Bool :=
  ps.all (fun p => free.contains p ||
    (((which rows p).all (fun q => q == 0 || q == 1 || qs.contains q)) &&
     color (which rows p) p &&
     ps.all (fun x => free.contains x || x == p || !(color (which rows p) x))))

def checkProducts (ps free : List ℕ) (rows : List (ℕ × List ℕ))
    (right : ℕ → Bool) (out : List ℕ) : Bool :=
  free.sublists.all (fun d => out.contains
    (ps.filter (fun p => !(predict rows right free d p))).prod)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma byPivots (ps qs free : List ℕ) (rows : List (ℕ × List ℕ))
    (right : ℕ → Bool) (out : List ℕ) (S : Finset ℕ)
    (sub : S ⊆ ps.toFinset) (nd : ps.Nodup)
    (c : checkPivots ps qs free rows = true)
    (u : checkProducts ps free rows right out = true)
    (law : ∀ ids : List ℕ, (∀ q ∈ ids, permitted qs.toFinset q) →
        (∑ p ∈ ps.toFinset \ S, B (color ids p)) = B (parity right ids)) :
    A S ∈ out := by
  obtain ⟨d,hd,de⟩ := freeChoice (ps.toFinset \ S) free
  have res := List.all_eq_true.mp u d hd
  rw [prodMask S ps (predict rows right free d) nd sub]
  · simpa using res
  intro p hp
  unfold predict
  by_cases fr : p ∈ free
  · rw [if_pos fr, decide_eq_true_eq, de, Finset.mem_inter]
    simp [fr]
  rw [if_neg fr,de]
  have h := List.all_eq_true.mp c p hp
  rw [Bool.or_eq_true] at h
  have triple := h.resolve_left (by simpa using fr)
  rw [Bool.and_eq_true, Bool.and_eq_true] at triple
  refine isolate _ _ _ _ _ (by simpa using fr) triple.1.2 ?_ (law (which rows p) ?_)
  · intro q hq nf ne
    have mem := List.mem_toFinset.mp (Finset.mem_sdiff.mp hq).1
    have nf' : q ∉ free := by simpa using nf
    have ok := List.all_eq_true.mp triple.2 q mem
    simpa [nf',ne] using ok
  · intro q hq
    have ok := List.all_eq_true.mp triple.1.1 q hq
    simpa [permitted, or_assoc] using ok

end Sage

namespace JuniperSupport

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma jointRatio (P Q : Finset ℕ) (dis : Disjoint P Q)
    (pos : 0 < ∏ p ∈ Q, p)
    (ra : 2*(∏ p ∈ P, (p-1)) < (∏ p ∈ P, p))
    (rb : 2*100000000000000*(∏ p ∈ Q, (p-1)) ≤ 100000000000001*(∏ p ∈ Q, p)) :
    400000000000000*(∏ p ∈ P ∪ Q, (p-1)) < 100000000000001*(∏ p ∈ P ∪ Q, p) := by
  rw [Finset.prod_union dis, Finset.prod_union dis]
  calc
    _ = (2*(∏ p ∈ P, (p-1)))*(2*100000000000000*(∏ p ∈ Q, (p-1))) := by ring
    _ ≤ (2*(∏ p ∈ P, (p-1)))*(100000000000001*(∏ p ∈ Q, p)) := Nat.mul_le_mul_left _ rb
    _ < (∏ p ∈ P, p)*(100000000000001*(∏ p ∈ Q, p)) :=
      Nat.mul_lt_mul_of_pos_right ra (Nat.mul_pos (by decide) pos)
    _ = _ := by ring

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma splitSupport (U : Finset ℕ) (size : U.card = 21)
    (req : ∀ p : ℕ, p.Prime → 2 < p → p ≤ 61 → p ∈ U)
    (allow : ∀ p ∈ U, Nat.Prime p ∧ 2 < p ∧ p ≤ 113)
    (ratio : 400000000000000*(∏ p ∈ U, (p-1)) < 100000000000001*(∏ p ∈ U, p)) :
    ∃ R : Finset ℕ, R ⊆ ({67,71,73,79,83,89,97,101,103,107,109,113} : Finset ℕ) ∧
      R.card = 4 ∧
      616421759385600000000000000000 * (∏ p ∈ R, (p-1)) < 585563269111738555632691117327 * (∏ p ∈ R, p) ∧
      U = {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61} ∪ R := by
  let B : Finset ℕ := {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61}
  let T : Finset ℕ := {67,71,73,79,83,89,97,101,103,107,109,113}
  have small : ∀ p ∈ B, Nat.Prime p ∧ 2 < p ∧ p ≤ 61 := by
    unfold B
    decide +kernel
  have sub : B ⊆ U := by
    intro p hp
    obtain ⟨prime,gt,le⟩ := small p hp
    exact req p prime gt le
  have classify : ∀ i : Fin 114, Nat.Prime i.val → 2 < i.val → i.val ∈ B ∨ i.val ∈ T := by
    unfold B T
    decide +kernel
  let R := U \ B
  have rest : R ⊆ T := by
    intro p hp
    obtain ⟨pu,pb⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨prime,gt,le⟩ := allow p pu
    exact (classify ⟨p,Nat.lt_succ_of_le le⟩ prime gt).resolve_left pb
  have bc : B.card = 17 := by
    unfold B
    decide +kernel
  have rc : R.card = 4 := by
    calc
      R.card = U.card - B.card := Finset.card_sdiff_of_subset sub
      _ = 4 := by simp [size, bc]
  have back : U = B ∪ R := by
    ext p
    simp only [R, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · intro pu
      by_cases pb : p ∈ B
      · exact Or.inl pb
      · exact Or.inr ⟨pu,pb⟩
    · rintro (pb | ⟨pu,_⟩)
      · exact sub pb
      · exact pu
  refine ⟨R,rest,rc,?_,back⟩
  have left : 400000000000000*(∏ p ∈ B, (p-1)) = 10015005*616421759385600000000000000000 := by
    unfold B
    decide +kernel
  have right : 100000000000001*(∏ p ∈ B, p) = 10015005*585563269111738555632691117327 := by
    unfold B
    decide +kernel
  have pred : (∏ p ∈ R, (p-1)) * (∏ p ∈ B, (p-1)) = ∏ p ∈ U, (p-1) :=
    Finset.prod_sdiff sub
  have orig : (∏ p ∈ R, p) * (∏ p ∈ B, p) = ∏ p ∈ U, p :=
    Finset.prod_sdiff sub
  have scaled :
      10015005 * (616421759385600000000000000000 * (∏ p ∈ R, (p-1))) <
      10015005 * (585563269111738555632691117327 * (∏ p ∈ R, p)) := by
    calc
      _ = 400000000000000*(∏ p ∈ U, (p-1)) := by
        rw [← Nat.mul_assoc, ← left, Nat.mul_assoc, Nat.mul_comm (∏ p ∈ B, (p-1)), pred]
      _ < 100000000000001*(∏ p ∈ U, p) := ratio
      _ = _ := by
        rw [← orig, ← Nat.mul_assoc 10015005, ← right]
        ring
  exact lt_of_not_ge (fun h => (not_lt_of_ge (Nat.mul_le_mul_left 10015005 h)) scaled)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
lemma tailList (R : Finset ℕ)
    (sub : R ⊆ ({67,71,73,79,83,89,97,101,103,107,109,113} : Finset ℕ))
    (card : R.card = 4)
    (good : 616421759385600000000000000000 * (∏ p ∈ R, (p-1)) < 585563269111738555632691117327 * (∏ p ∈ R, p)) :
    ∃ L ∈ ([[67,71,73,79], [67,71,73,83], [67,71,73,89], [67,71,73,97],
        [67,71,73,101], [67,71,73,103], [67,71,73,107], [67,71,73,109],
        [67,71,73,113], [67,71,79,83], [67,71,79,89], [67,71,79,97],
        [67,71,79,101], [67,71,79,103], [67,71,83,89], [67,71,83,97],
        [67,73,79,83], [67,73,79,89], [67,73,79,97], [67,73,79,101],
        [67,73,83,89], [71,73,79,83], [71,73,79,89], [71,73,83,89]] : List (List ℕ)),
      R = L.toFinset := by
  let pool : List ℕ := [67,71,73,79,83,89,97,101,103,107,109,113]
  let T := pool.filter (fun p => decide (p ∈ R))
  have eq : T.toFinset = R := by
    ext p
    simp only [T, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact And.right
    · intro hp
      exact ⟨by simpa [pool] using sub hp, hp⟩
  have ht : List.Sublist T pool := by
    unfold T
    apply List.filter_sublist
  have hn : T.Nodup := by
    have h : pool.Nodup := by
      unfold pool
      decide +kernel
    exact h.sublist ht
  have len : T.length = 4 := by
    rw [← List.toFinset_card_of_nodup hn, eq, card]
  have mem : T ∈ pool.sublistsLen 4 := by
    rw [List.mem_sublistsLen]
    simp [ht, len]
  have prodEq (f : ℕ → ℕ) (l : List ℕ) (h : l.Nodup) :
      (∏ p ∈ l.toFinset, f p) = (l.map f).prod := by
    induction l with
    | nil => simp
    | cons a l ih =>
      obtain ⟨ha, hl⟩ := List.nodup_cons.mp h
      have ha' : a ∉ l.toFinset := by simpa using ha
      simp only [List.toFinset_cons, Finset.prod_insert ha', ih hl, List.map_cons,
        List.prod_cons]
  let valid := fun L : List ℕ => decide
    (616421759385600000000000000000 * (L.map (fun p => p-1)).prod <
     585563269111738555632691117327 * (L.map (fun p => p)).prod)
  have accept : valid T = true := by
    rw [← eq, prodEq (fun p => p-1) T hn, prodEq (fun p => p) T hn] at good
    exact decide_eq_true good
  have byCheck (rows : List (List ℕ))
      (h : ((pool.sublistsLen 4).filter valid).all (fun L => decide (L ∈ rows)) = true) :
      T ∈ rows := by
    exact of_decide_eq_true (List.all_eq_true.mp h T (List.mem_filter.mpr ⟨mem, accept⟩))
  refine ⟨T, byCheck _ ?_, eq.symm⟩
  dsimp only [pool, valid]
  decide +kernel

def lastFour : List (List ℕ) := [[67,71,73,79], [67,71,73,83], [67,71,73,89], [67,71,73,97],
        [67,71,73,101], [67,71,73,103], [67,71,73,107], [67,71,73,109],
        [67,71,73,113], [67,71,79,83], [67,71,79,89], [67,71,79,97],
        [67,71,79,101], [67,71,79,103], [67,71,83,89], [67,71,83,97],
        [67,73,79,83], [67,73,79,89], [67,73,79,97], [67,73,79,101],
        [67,73,83,89], [71,73,79,83], [71,73,79,89], [71,73,83,89]]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem cover (P Q : Finset ℕ) (dis : Disjoint P Q) (size : (P ∪ Q).card = 21)
    (req : ∀ p : ℕ, p.Prime → 2 < p → p ≤ 61 → p ∈ P ∪ Q)
    (allow : ∀ p ∈ P ∪ Q, Nat.Prime p ∧ 2 < p ∧ p ≤ 113)
    (ra : 2*(∏ p ∈ P, (p-1)) < (∏ p ∈ P, p))
    (rb : 2*100000000000000*(∏ p ∈ Q, (p-1)) ≤ 100000000000001*(∏ p ∈ Q, p)) :
    (∃ L ∈ lastFour, P ∪ Q = {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61} ∪ L.toFinset) := by
  have pos : 0 < ∏ p ∈ Q, p := by
    exact Finset.prod_pos fun p hp => (allow p (Finset.mem_union.mpr (Or.inr hp))).1.pos
  obtain ⟨R,sub,nr,test,hu⟩ :=
    splitSupport (P ∪ Q) size req allow (jointRatio P Q dis pos ra rb)
  obtain ⟨L,hl,rfl⟩ := tailList R sub nr test
  exact ⟨L,hl,hu⟩
end JuniperSupport

namespace JuniperHalf

variable {α β : Type}

-- Structural recursion for kernel evaluation. Running out of fuel preserves
-- every candidate. Any resulting order defect is caught by adjacent.
def mergeRows (cmp : α → α → Bool) : Nat → List α → List α → List α
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, x :: xs, [] => x :: xs
  | n+1, x :: xs, y :: ys =>
    if cmp x y then x :: mergeRows cmp n xs (y :: ys)
    else y :: mergeRows cmp n (x :: xs) ys

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem mem_mergeRows (cmp : α → α → Bool) (n : Nat) (xs ys : List α) (a : α) :
    a ∈ mergeRows cmp n xs ys ↔ a ∈ xs ∨ a ∈ ys := by
  induction n generalizing xs ys with
  | zero => simp [mergeRows]
  | succ n ih =>
    cases xs with
    | nil => simp [mergeRows]
    | cons x xs =>
      cases ys with
      | nil => simp [mergeRows]
      | cons y ys =>
        rw [mergeRows]
        split <;> simp only [List.mem_cons, ih, or_assoc, or_left_comm]

-- A branch sends k to P or to Q. In both cases the remaining choices are
-- identical. Each merge has linear cost and we check the final order once.
def choices (cmp : α → α → Bool) (p q : Nat → α → α) (seed : α) : List Nat → List α
  | [] => [seed]
  | k :: ks =>
    let tail := choices cmp p q seed ks
    mergeRows cmp 1024 (tail.map (p k)) (tail.map (q k))

def choose (owner : Nat → Bool) (p q : Nat → α → α) (seed : α) : List Nat → α
  | [] => seed
  | k :: ks =>
    let z := choose owner p q seed ks
    if owner k then p k z else q k z

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem choices_mem (cmp : α → α → Bool) (owner : Nat → Bool)
    (p q : Nat → α → α) (seed : α) (ls : List Nat) :
    choose owner p q seed ls ∈ choices cmp p q seed ls := by
  induction ls with
  | nil => simp [choose, choices]
  | cons k ks ih =>
    simp only [choose, choices, mem_mergeRows]
    split
    · exact Or.inl (List.mem_map.mpr ⟨_,ih,rfl⟩)
    · exact Or.inr (List.mem_map.mpr ⟨_,ih,rfl⟩)

def adjacent (cmp : α → α → Bool) : List α → Bool
  | [] => true
  | x :: xs => (match xs with
      | [] => true
      | y :: _ => cmp x y) && adjacent cmp xs

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ordered (cmp : α → α → Bool)
    (step : ∀ x y z, cmp x y = true → cmp y z = true → cmp x z = true)
    {xs : List α} (h : adjacent cmp xs = true) :
    xs.Pairwise (fun x y => cmp x y = true) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      rw [adjacent, Bool.and_eq_true] at h
      have tail := ih h.2
      refine List.pairwise_cons.mpr ⟨?_,tail⟩
      intro z hz
      have xy : cmp x y = true := h.1
      rcases List.mem_cons.mp hz with rfl | mem
      · exact xy
      · exact step x y z xy ((List.pairwise_cons.mp tail).1 z mem)

def trim (keep : β → Bool) : List β → List β
  | [] => []
  | y :: ys => if keep y then y :: ys else trim keep ys

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem trim_mem (keep : β → Bool) {ys : List β} {y : β}
    (mem : y ∈ ys) (yes : keep y = true) : y ∈ trim keep ys := by
  induction ys with
  | nil => simp at mem
  | cons z zs ih =>
    rw [trim]
    split
    · exact mem
    · rename_i no
      rcases List.mem_cons.mp mem with rfl | h
      · exact (no yes).elim
      · exact ih h

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem trim_order (keep : β → Bool) {r : β → β → Prop} {ys : List β}
    (h : ys.Pairwise r) : (trim keep ys).Pairwise r := by
  induction ys with
  | nil => exact .nil
  | cons y ys ih =>
    rw [trim]
    split
    · exact h
    · exact ih (List.pairwise_cons.mp h).2

def row (upper ok : β → Bool) : List β → Bool
  | [] => true
  | y :: ys => if upper y then ok y && row upper ok ys else true

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem row_sound {r : β → β → Prop} (upper ok : β → Bool)
    (mono : ∀ y z, r y z → upper z = true → upper y = true)
    {ys : List β} (ord : ys.Pairwise r) (check : row upper ok ys = true)
    {y : β} (mem : y ∈ ys) (yes : upper y = true) : ok y = true := by
  induction ys with
  | nil => simp at mem
  | cons z zs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ord
    have hit : upper z = true := by
      rcases List.mem_cons.mp mem with rfl | h
      · exact yes
      · exact mono z y (first y h) yes
    rw [row, if_pos hit, Bool.and_eq_true] at check
    rcases List.mem_cons.mp mem with rfl | h
    · exact check.1
    · exact ih tail check.2 h

-- Each discarded right record fails the lower test for all future left
-- records. The row check stops just before the first failed upper test.
def sweep (lower upper ok : α → β → Bool) : List α → List β → Bool
  | [], _ => true
  | x :: xs, ys =>
    let zs := trim (lower x) ys
    row (upper x) (ok x) zs && sweep lower upper ok xs zs

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem sweep_sound {l : α → α → Prop} {r : β → β → Prop}
    (lower upper ok : α → β → Bool)
    (lo : ∀ x z y, l x z → lower z y = true → lower x y = true)
    (hi : ∀ x y z, r y z → upper x z = true → upper x y = true)
    {xs : List α} {ys : List β} (left : xs.Pairwise l) (right : ys.Pairwise r)
    (check : sweep lower upper ok xs ys = true)
    {x : α} {y : β} (mx : x ∈ xs) (my : y ∈ ys)
    (a : lower x y = true) (b : upper x y = true) : ok x y = true := by
  induction xs generalizing ys with
  | nil => simp at mx
  | cons z zs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp left
    have sorted := trim_order (lower z) right
    simp only [sweep, Bool.and_eq_true] at check
    rcases List.mem_cons.mp mx with rfl | h
    · exact row_sound _ _ (hi _) sorted check.1 (trim_mem _ my a) b
    · exact ih tail sorted check.2 h (trim_mem _ my (lo z x y (first x h) a))

abbrev Ratio := Nat × Nat

def before (x y : Ratio) : Bool :=
  decide (x.1*y.2 ≤ y.1*x.2 ∧ 0 < x.2 ∧ 0 < y.2)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem trans (x y z : Ratio) (xy : before x y = true) (yz : before y z = true) :
    before x z = true := by
  unfold before at *
  obtain ⟨h,hx,hy⟩ := of_decide_eq_true xy
  obtain ⟨k,_,hz⟩ := of_decide_eq_true yz
  apply decide_eq_true
  refine ⟨Nat.le_of_mul_le_mul_right ?_ hy,hx,hz⟩
  calc
    _ = x.1*y.2*z.2 := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ ≤ y.1*x.2*z.2 := Nat.mul_le_mul_right _ h
    _ = y.1*z.2*x.2 := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ ≤ z.1*y.2*x.2 := Nat.mul_le_mul_right _ k
    _ = _ := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

def lower (x y : Ratio) : Bool := decide (2*(x.2*y.2) < x.1*y.1)
def upper (X Y : Nat) (x y : Ratio) : Bool :=
  decide (2*100000000000000*Y*(x.1*y.1) ≤ 100000000000001*X*(x.2*y.2))

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem lower_mono (x z y : Ratio) (h : before z x = true)
    (a : lower z y = true) : lower x y = true := by
  unfold before at h
  unfold lower at *
  obtain ⟨k,_,hx⟩ := of_decide_eq_true h
  apply decide_eq_true
  have lt : 2*(x.2*y.2)*z.2 < x.1*y.1*z.2 := by
    calc
      _ = 2*(z.2*y.2)*x.2 := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ < z.1*y.1*x.2 := Nat.mul_lt_mul_of_pos_right (of_decide_eq_true a) hx
      _ = z.1*x.2*y.1 := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ x.1*z.2*y.1 := Nat.mul_le_mul_right _ k
      _ = _ := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  exact Nat.lt_of_mul_lt_mul_right lt

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem upper_mono (X Y : Nat) (x y z : Ratio) (h : before y z = true)
    (a : upper X Y x z = true) : upper X Y x y = true := by
  unfold before at h
  unfold upper at *
  obtain ⟨k,_,hz⟩ := of_decide_eq_true h
  apply decide_eq_true
  refine Nat.le_of_mul_le_mul_right ?_ hz
  calc
    _ = (2*100000000000000*Y*x.1)*(y.1*z.2) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ ≤ (2*100000000000000*Y*x.1)*(z.1*y.2) := Nat.mul_le_mul_left _ k
    _ = 2*100000000000000*Y*(x.1*z.1)*y.2 := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ ≤ 100000000000001*X*(x.2*z.2)*y.2 :=
      Nat.mul_le_mul_right _ (of_decide_eq_true a)
    _ = _ := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

def check (X Y : Nat) (f : α → Ratio) (g : β → Ratio)
    (ok : α → β → Bool) (xs : List α) (ys : List β) : Bool :=
  adjacent (fun x z => before (f z) (f x)) xs &&
    (adjacent (fun y z => before (g y) (g z)) ys &&
      sweep (fun x y => lower (f x) (g y)) (fun x y => upper X Y (f x) (g y)) ok xs ys)

-- B,V need not be fields of either record. They are the products on the
-- complementary support. Both Alder branches have exactly these inequalities.
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem sound (X Y : Nat) (f : α → Ratio) (g : β → Ratio)
    (ok : α → β → Bool) {xs : List α} {ys : List β}
    (pass : check X Y f g ok xs ys = true)
    {x : α} {y : β} (mx : x ∈ xs) (my : y ∈ ys)
    (B V : Nat) (top : (f x).1*(g y).1*B = X) (bot : (f x).2*(g y).2*V = Y)
    (ra : 2*((f x).2*(g y).2) < (f x).1*(g y).1)
    (rb : 2*100000000000000*V ≤ 100000000000001*B) :
    ok x y = true := by
  simp only [check, Bool.and_eq_true] at pass
  have l := ordered (fun u v => before (f v) (f u))
    (fun u v w a b => trans (f w) (f v) (f u) b a) pass.1
  have r := ordered (fun u v => before (g u) (g v))
    (fun u v w a b => trans (g u) (g v) (g w) a b) pass.2.1
  refine sweep_sound (l := fun u v => before (f v) (f u) = true)
    (r := fun u v => before (g u) (g v) = true)
    (fun u v => lower (f u) (g v)) (fun u v => upper X Y (f u) (g v))
    ok (fun u v w => lower_mono (f u) (f v) (g w))
    (fun u v w => upper_mono X Y (f u) (g v) (g w))
    l r pass.2.2 mx my (decide_eq_true ra) ?_
  unfold upper
  apply decide_eq_true
  rw [← top, ← bot]
  calc
    _ = (2*100000000000000*V)*((f x).1*(g y).1*((f x).2*(g y).2)) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ ≤ (100000000000001*B)*((f x).1*(g y).1*((f x).2*(g y).2)) :=
      Nat.mul_le_mul_right _ rb
    _ = _ := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

def product : List Nat → Nat
  | [] => 1
  | p :: ps => p * product ps

def predProd (ps : List Nat) : Nat := product (ps.map (fun p => p-1))

def firstTen : List Nat := [5,7,11,13,17,19,23,29,31,37]
def lastTen (L : List Nat) : List Nat := [41,43,47,53,59,61] ++ L
def primeList (L : List Nat) : List Nat := 3 :: (firstTen ++ lastTen L)
def wholeA (L : List Nat) := product (primeList L)
def wholeT (L : List Nat) := predProd (primeList L)

def inP (p : Nat) (r : Ratio) : Ratio := (p*r.1,(p-1)*r.2)
def inQ (_ : Nat) (r : Ratio) : Ratio := r

-- Every right ratio is at most 61/51. Every feasible combined
-- ratio lies strictly between 2 and 227/113.
def window (x : Ratio) : Bool :=
  decide (102*x.2 < 61*x.1 ∧ 113*x.1 < 227*x.2)

def leftRows : List Ratio :=
  (choices (fun x z => before z x) inP inQ (3,2) firstTen).filter window

def rightRows (L : List Nat) : List Ratio :=
  choices before inP inQ (1,1) (lastTen L)

def checkTail (L : List Nat) (ok : Ratio → Ratio → Bool) : Bool :=
  check (wholeA L) (wholeT L) id id ok leftRows (rightRows L)

def Checked (ok : List Nat → Ratio → Ratio → Bool) : Prop :=
  ∀ L ∈ JuniperSupport.lastFour, checkTail L (ok L) = true

def strictTest (L : List Nat) (x y : Ratio) : Bool :=
  decide (2*wholeT L*(x.1*y.1) < wholeA L*(x.2*y.2))

end JuniperHalf

namespace JuniperScope

abbrev Candidate := Nat × Nat

def fits (ab : Candidate) (A B : Nat) : Bool :=
  decide (ab.1 = A ∧ ab.2 = B)

def location (pairs : List Candidate) (i A B : Nat) : Bool :=
  match pairs[i]? with
  | none => false
  | some ab => fits ab A B

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem found {pairs : List Candidate} {i A B : Nat}
    (hit : location pairs i A B = true) : (A,B) ∈ pairs := by
  cases h : pairs[i]? with
  | none => simp [location, h] at hit
  | some ab =>
    have ok : fits ab A B = true := by
      simpa only [location, h] using hit
    unfold fits at ok
    have eq := of_decide_eq_true ok
    rw [← eq.1, ← eq.2]
    exact List.mem_of_getElem? h

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem foundFiltered {pairs : List Candidate} {keep : Candidate → Bool}
    {i A B : Nat} (hit : location (pairs.filter keep) i A B = true) :
    (A,B) ∈ pairs ∧ keep (A,B) = true :=
  List.mem_filter.mp (found hit)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem foundWhen {pairs : List Candidate} {i A B : Nat} {active : Bool}
    (selected : active = true)
    (check : (if active then location pairs i A B else true) = true) :
    (A,B) ∈ pairs := by
  rw [if_pos selected] at check
  exact found check

end JuniperScope

namespace JuniperHalf

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem windowCancel {a b k : Nat} (h : a*k < b*k) : a < b := by
  apply Nat.lt_of_not_ge
  intro bad
  exact Nat.not_lt_of_ge (Nat.mul_le_mul_right k bad) h

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem windowCollect (a x y b z : Nat) :
    a*x*y*(b*z) = a*(b*(x*y*z)) := by
  rw [Nat.mul_assoc a x y, Nat.mul_assoc a (x*y) (b*z),
      Nat.mul_left_comm (x*y) b z]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem inWindow (x y : Ratio) (B V X Y : Nat)
    (top : x.1*y.1*B = X) (bot : x.2*y.2*V = Y)
    (ra : 2*(x.2*y.2) < x.1*y.1) (rb : 2*100000000000000*V ≤ 100000000000001*B)
    (right : y.2 ≤ y.1 ∧ 51*y.1 ≤ 61*y.2)
    (band : 113*(100000000000001*X) < 454*(100000000000000*Y)) :
    window x = true := by
  unfold window
  apply decide_eq_true
  constructor
  · have h : 102*x.2*y.2 < 61*x.1*y.2 := by
      calc
        102*x.2*y.2 = 51*(2*(x.2*y.2)) := by
          rw [Nat.mul_assoc 102, ← Nat.mul_assoc 51 2, show 51*2 = (102 : Nat) by decide]
        _ < 51*(x.1*y.1) := Nat.mul_lt_mul_of_pos_left ra (by decide)
        _ = x.1*(51*y.1) := Nat.mul_left_comm 51 x.1 y.1
        _ ≤ x.1*(61*y.2) := Nat.mul_le_mul_left _ right.2
        _ = 61*x.1*y.2 := by rw [Nat.mul_left_comm x.1 61 y.2, Nat.mul_assoc 61]
    exact windowCancel h
  · have h : 113*x.1*y.1*(2*100000000000000*V) <
        227*x.2*y.1*(2*100000000000000*V) := by
      calc
        _ ≤ 113*x.1*y.1*(100000000000001*B) := Nat.mul_le_mul_left _ rb
        _ = 113*(100000000000001*X) := by
          rw [← top, windowCollect 113 x.1 y.1 100000000000001 B]
        _ < 454*(100000000000000*Y) := band
        _ = 227*x.2*y.2*(2*100000000000000*V) := by
          rw [← bot, windowCollect 227 x.2 y.2 (2*100000000000000) V,
              Nat.mul_assoc 2 100000000000000, ← Nat.mul_assoc 227 2,
              show 227*2 = (454 : Nat) by decide]
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ right.1)
    exact windowCancel (windowCancel h)

end JuniperHalf

namespace JuniperHalf

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem bounds : ∀ L ∈ JuniperSupport.lastFour,
    (primeList L).Nodup ∧ 0 < predProd (lastTen L) ∧
    51*product (lastTen L) ≤ 61*predProd (lastTen L) ∧
    113*(100000000000001*wholeA L) < 454*(100000000000000*wholeT L) := by
  decide +kernel

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem pred_cons (p : Nat) (ps : List Nat) :
    predProd (p :: ps) = (p-1)*predProd ps := by
  simp [predProd, product]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem pred_le (ps : List Nat) : predProd ps ≤ product ps := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    rw [pred_cons, product]
    exact Nat.mul_le_mul (Nat.sub_le _ _) ih

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem ratio_filter (keep : Nat → Bool) (ps : List Nat) :
    product (ps.filter keep) * predProd ps ≤ product ps * predProd (ps.filter keep) := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    cases h : keep p with
    | false =>
      rw [show (p :: ps).filter keep = ps.filter keep by simp [List.filter_cons, h],
        pred_cons, product]
      calc
        _ = (p-1)*(product (ps.filter keep) * predProd ps) := by grind only
        _ ≤ p*(product ps * predProd (ps.filter keep)) :=
          Nat.mul_le_mul (Nat.sub_le _ _) ih
        _ = _ := by grind only
    | true =>
      rw [show (p :: ps).filter keep = p :: ps.filter keep by simp [List.filter_cons, h],
        pred_cons, pred_cons, product, product]
      calc
        _ = (p*(p-1))*(product (ps.filter keep) * predProd ps) := by grind only
        _ ≤ (p*(p-1))*(product ps * predProd (ps.filter keep)) :=
          Nat.mul_le_mul_left _ ih
        _ = _ := by grind only

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem chosen (keep : Nat → Bool) (seed : Ratio) (ps : List Nat) :
    choose keep inP inQ seed ps =
      (seed.1*product (ps.filter keep), seed.2*predProd (ps.filter keep)) := by
  induction ps with
  | nil => simp [choose, predProd, product]
  | cons p ps ih =>
    simp only [choose, ih]
    cases h : keep p <;>
      simp [List.filter_cons, h, inP, inQ, pred_cons, product, Nat.mul_left_comm]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem rightBounds (keep : Nat → Bool) (ps : List Nat)
    (pos : 0 < predProd ps) (cap : 51*product ps ≤ 61*predProd ps) :
    let y := choose keep inP inQ (1,1) ps
    y.2 ≤ y.1 ∧ 51*y.1 ≤ 61*y.2 := by
  dsimp only
  rw [chosen]
  simp only [Nat.one_mul]
  refine ⟨pred_le _, Nat.le_of_mul_le_mul_right ?_ pos⟩
  calc
    _ = 51*(product (ps.filter keep) * predProd ps) := by grind only
    _ ≤ 51*(product ps * predProd (ps.filter keep)) := Nat.mul_le_mul_left _ (ratio_filter keep ps)
    _ = 51*product ps*predProd (ps.filter keep) := by grind only
    _ ≤ 61*predProd ps*predProd (ps.filter keep) := Nat.mul_le_mul_right _ cap
    _ = _ := by grind only

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ownerPass (ok : List Nat → Ratio → Ratio → Bool) (pass : Checked ok)
    (keep : Nat → Bool) (L : List Nat) (hl : L ∈ JuniperSupport.lastFour) (B V : Nat) :
    let x := choose keep inP inQ (3,2) firstTen
    let y := choose keep inP inQ (1,1) (lastTen L)
    x.1*y.1*B = wholeA L → x.2*y.2*V = wholeT L →
    2*(x.2*y.2) < x.1*y.1 → 2*100000000000000*V ≤ 100000000000001*B →
    ok L x y = true := by
  intro x y top bot lo hi
  obtain ⟨_,pos,cap,band⟩ := bounds L hl
  have wx := inWindow x y B V (wholeA L) (wholeT L) top bot lo hi
    (rightBounds keep (lastTen L) pos cap) band
  have mx : x ∈ leftRows := List.mem_filter.mpr
    ⟨choices_mem (fun a b => before b a) keep inP inQ (3,2) firstTen, wx⟩
  have my : y ∈ rightRows L := choices_mem before keep inP inQ (1,1) (lastTen L)
  exact sound (wholeA L) (wholeT L) id id (ok L) (pass L hl) mx my B V top bot lo hi

def free (L : List Nat) := firstTen ++ lastTen L
def left (keep : Nat → Bool) (L : List Nat) := 3 :: (free L).filter keep
def right (keep : Nat → Bool) (L : List Nat) := (free L).filter (fun p => !(keep p))

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem append_product (a b : List Nat) : product (a ++ b) = product a * product b := by
  induction a with
  | nil => simp [product]
  | cons p ps ih => rw [List.cons_append, product, ih, product, Nat.mul_assoc]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem append_pred (a b : List Nat) : predProd (a ++ b) = predProd a * predProd b := by
  simp only [predProd,List.map_append,append_product]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem splitFactors (ps : List Nat) (keep : Nat → Bool) :
    product (ps.filter keep) * product (ps.filter (fun p => !(keep p))) = product ps ∧
    predProd (ps.filter keep) * predProd (ps.filter (fun p => !(keep p))) = predProd ps := by
  induction ps with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    rw [product, pred_cons, ← ih.1, ← ih.2]
    cases h : keep p <;>
      simp [List.filter_cons,h,pred_cons,product,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem product_cons (p : Nat) (ps : List Nat) : product (p :: ps) = p * product ps := rfl

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem total (keep : Nat → Bool) (L : List Nat) :
    product (left keep L) * product (right keep L) = wholeA L ∧
    predProd (left keep L) * predProd (right keep L) = wholeT L := by
  have h := splitFactors (free L) keep
  change product (3 :: _) * product _ = product (3 :: free L) ∧
    predProd (3 :: _) * predProd _ = predProd (3 :: free L)
  rw [product_cons 3 _, product_cons 3 (free L),pred_cons,pred_cons 3 (free L),Nat.mul_assoc,Nat.mul_assoc]
  exact ⟨congrArg (3*·) h.1,congrArg ((3-1)*·) h.2⟩

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem scale (keep : Nat → Bool) (L : List Nat) :
    let x := choose keep inP inQ (3,2) firstTen
    let y := choose keep inP inQ (1,1) (lastTen L)
    x.1*y.1 = product (left keep L) ∧ x.2*y.2 = predProd (left keep L) := by
  dsimp only
  rw [chosen,chosen]
  unfold left free
  rw [List.filter_append,product,pred_cons,append_product,append_pred]
  simp [Nat.mul_assoc]

end JuniperHalf

namespace HazelLite.JuniperBase
def code152 : Mask := ⟨511,529,0x7a40a1d08842a100d6f06458e00f2170024bd62224702780b04035bd511622134800289afd088b0801242c340c3d50058e04c0061a200de9208702390105011b,0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def part152_0 : List Block := [
  ⟨⟨2609460997,2079972037,4272022178⟩,⟨0xebec556b2b8460a3b6370b93073ea3bb,0xa798ae3547d31436cb5bf82269776a12,0xcbfba1c44f7c6fb42e15b787fb165ee,0x90e811ecc72a18879275ade7e1bdbe7⟩,127⟩,
  ⟨⟨1039871545,3304775260,4377867083⟩,⟨0x85082bec78a1f771063475c75937321b,0x50755c7148130371f780c0fb56a7d22f,0x39b9b692a501b79c0f01779c21836712,0x22e9a48a6cfbc738fd948705f9bc3ddd⟩,127⟩]
def data152 : List Block := part152_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done152 : checked 1749106645 8846778423 3933695327 506 128 code152 data152 = true := by
  decide +kernel

def code1724 : Mask := ⟨511,529,0x50c8b0c01c42a0408678205820072021224bc4b22c74248008d130e558041211c058689aa528881d00a026344d3ac6008604320510262fcb20c742780b05124c,0x100000000000000000000000000080000400000⟩
def part1724_0 : List Block := [
  ⟨⟨2622604197,45377937192,52047849119⟩,⟨0x3db3bfd98a2133d1a778d41eb19f09eb,0x22d16748662810247b6b3f46945cfb69,0x3d3b12e5b065076f070c4108ff9949d6,0x228d4ea8d3b020f13f54eaa77e5fbf95⟩,125⟩]
def data1724 : List Block := part1724_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done1724 : checked 5102775801605461 430287 46857849836 248 128 code1724 data1724 = true := by
  decide +kernel

def code1997 : Mask := ⟨1029,1051,0x81804606060016011bb08c6f08202a201b93007a80c2748610a6a27e310f80880d454228620d61586a0ac3d4442662b1b4140780087c0061f42a0b91500b1887a8442682a098109809040d094478220e6310cb120e10c40706a255110180ac2d45603c28115211fc18cb30463620029c1401a0281d8443662a1bc110169000904,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def part1997_0 : List Block := [
  ⟨⟨18939564633,23497086162,4121799791⟩,⟨0x866935ae857c417136c21645cfb0a0b2b60450289aca9f9809ccb6bb7c16c66f,0xb663e2b063ea56feaef889cb8787ba983418162132c7178cdc3d30a4334e147,0x85e9d0a0ab78cd4050fafefa897a1ecf4bd3ae85dfde9741c63c31f58e59a677,0xb5b7041ce9cb7d614ca9777abb7dfc86d0a3336346ebd48200d2e6cfbb40f1e⟩,255⟩,
  ⟨⟨432021842,24856348363,28563596809⟩,⟨0x43bd47c1f088889e3d81f9e02c83a1a669d4ad5661b9b4d1ace6d4aa080d159,0x26ba940fcd3efef907b4f20ed581b820cbee300d4ef2b0b19dc8dee9932cd99,0x1a65e3524d65982a227c5a095e3807ab96c1791947e9929762f24d80c7d0c1d,0xf17b4c0cbbabf961cde0cba8cb14d4c27a7e7ac3526ee4a69200376c322a74⟩,250⟩,
  ⟨⟨10271695583,24760414376,1664772037⟩,⟨0x40f42f4dde43c146344fb7d6366c92eab18473170ef011f04b14ff0c13d4ba38,0x22b27c766b0464c201e18d613a09f400e9419a85cf9ca91a5e3cf052caba9b3,0x8fca6a23c3d17209de9bf05a244acdab415ffd8bec97559c2a1cea4994b25d,0x4ccf7b30f157dd5472455045520fafe3d99569e4a13d393314b2f5fa8a2f7⟩,254⟩,
  ⟨⟨26560784426,9373172501,20418139021⟩,⟨0xb5792eca37ff69fb1dcd19c067738d2ead87845a4b203d985fd8f8d31734336f,0x6b797bc5f033a09aeac6fe3498f69aeb019332a6b66c8dd7b931b4c5186f06ec,0x2561f4ce5c4c95957d9e9af31e02fe158f457aa03e057630db7435555f078fbf,0x1623a532da8664ca53a860a4d5bd8f9ccc7ded212014ea80ff7217b4c73a54bb⟩,255⟩]
def data1997 : List Block := part1997_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done1997 : checked 1464553081200181 430287 25103349410 2026 256 code1997 data1997 = true := by
  decide +kernel

def code5819 : Mask := ⟨511,529,0x7a8011508e40e204d73c240060430111a203961020740110b8d1202e19041a1388580880ff24031c08e02624454bd605888430061204944b22050019038c121c,0x2⟩
def part5819_0 : List Block := [
  ⟨⟨728235155,1867612915,1186112662⟩,⟨0x4c81480f16f15c1296984fda5cb20297,0x16f39a1f7f99eefae9d1a45651d1ec7e,0x21b9ed4d2cf808d4c721bca1eda20a3d,0xa1e2f939a26f65ed147223cd1cebbc3⟩,126⟩]
def data5819 : List Block := part5819_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done5819 : checked 10113591483205 430287 2086084115 250 128 code5819 data5819 = true := by
  decide +kernel

def code2556 : Mask := ⟨511,529,0x5a4890101e40e340c78d0058e84e20602249d4822c100390a85111cb081202024040488257840b0c014426144c02d2450280f2170a26a9ca22c142380288111e,0x0⟩
def part2556_0 : List Block := [
  ⟨⟨15571631823,33468044808,52144781437⟩,⟨0x43f5f9493919465cb5f47304d02b2f73,0x2dc588efebaa453d8609ca13849ab915,0x1dee822dafcb5b131c28acd51fc00e39,0x1428b304eb035f40f36ede365a2eb2a4⟩,126⟩]
def data2556 : List Block := part2556_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done2556 : checked 4490234102582845 430287 43955538459 250 128 code2556 data2556 = true := by
  decide +kernel

def code3000 : Mask := ⟨511,529,0x72ccc97047db066a30a392ec8d1f2655f92046c000164808b34a0aa906d1280044523220a40af582088736259143a4de8c3e5049e2640c013ad042c780043618,0x0⟩
def part3000_0 : List Block := [
  ⟨⟨1525752677,3098344454,2281778507⟩,⟨0x4d869844db2c8d334ca45b85b4b29b25,0x1a57cd3cd19ffc909f46e9d324777249,0x1a1d377b555dca6ce0febd99744788da,0x8df9cd733788d8fe7203d1c4a98070f⟩,126⟩]
def data3000 : List Block := part3000_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done3000 : checked 198632103085 65856263 3616789739 250 128 code3000 data3000 = true := by
  decide +kernel

def code4411 : Mask := ⟨261,283,0x1f40f458f52a7652af9b6eb033fcf85f67be4fc357327c54366abfdfe7d743d17c,0x80000000000000000000000000000000000000000⟩
def part4411_0 : List Block := [
  ⟨⟨92450,294562267,375607945⟩,⟨0x3c7897515f04789e225beb5d50b72a,0x268cf7e2cce8baa7c7c8c856783e57,0x2af9c4f44c6376c648cd9c0ed494af,0x1b65b167311dd1829061576f9f12cc⟩,117⟩]
def data4411 : List Block := part4411_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done4411 : checked 493966837 175723647 294621204 232 128 code4411 data4411 = true := by
  decide +kernel

def code4798 : Mask := ⟨511,529,0x7280b0c08e42c24456254018080920212029c2b024502790b8c121bb19042011480c48923ea40b1908c00e300d5ac4018e00f0060a2404ab20c142680009135e,0x0⟩
def part4798_0 : List Block := [
  ⟨⟨217943447,740319205,166871710⟩,⟨0x6488d1cd21a94c8861743ea997766801,0xb2604e57258bc6ae4425036045f8990,0x48d97cbe9898c19404de49ef5cc264a,0x8141662e6332b51cc40e0d13c68b9f⟩,126⟩]
def data4798 : List Block := part4798_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done4798 : checked 241983863485 2415207 764487489 250 128 code4798 data4798 = true := by
  decide +kernel

def code6265 : Mask := ⟨511,529,0xa4a1481414c3c3d991e3106c61e382ef27001672840a9c5d1136a0208e39008580e09552f24b5128384da12738a7229d3318bd692605501cd7841a14a4d2c4,0x10000000000000000000000000⟩
def part6265_0 : List Block := [
  ⟨⟨132984026,424593611,376418057⟩,⟨0x3ecd73d1e122c9ffdfd4055b786c261c,0x1a229b5d6d80b49389261c72b8cc71c7,0x6788bbe1b49d9adb5c85f2740fff18b,0x2b15e76728137d125cdb5b3f8752125⟩,125⟩]
def data6265 : List Block := part6265_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done6265 : checked 3497576581 65856263 479934707 248 128 code6265 data6265 = true := by
  decide +kernel

def code6661 : Mask := ⟨511,529,0x724890009442e140c7b46010684c0131a0429cb024500310a8d034b811163a108844200aedac031509c02c10417900058600321118220569024700390b081347,0x20000000000000000⟩
def part6661_0 : List Block := [
  ⟨⟨11501336334,55308207783,27846325151⟩,⟨0x40903414310dd0862700a544db0570c0,0xfd938508e44603fedd2898071467b43,0x94bf9e8d0c55587b3077331bce5ee15,0x2483802acc87eb1e5073045db75c05e⟩,126⟩]
def data6661 : List Block := part6661_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done6661 : checked 7853520555803629 430287 58131469957 250 128 code6661 data6661 = true := by
  decide +kernel

def code8101 : Mask := ⟨511,529,0x4c2ca14644eef89ba541138023812db6184472007c23201175643faeb86830e749910fd3827944028f450200a68554141be583d00076068511146409243bd8e5,0x0⟩
def part8101_0 : List Block := [
  ⟨⟨57180818,295959951,232440873⟩,⟨0x60f98f8a57f7ecabc6278dc1a8a35b1a,0x24bc93ea8456f87769609c22cafce803,0x464405d5be32bfc1013cf6aa182bbda1,0x1a9e568220763f7d449ae2e9c86bfb75⟩,126⟩]
def data8101 : List Block := part8101_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done8101 : checked 10542805 9568938423 317621554 250 128 code8101 data8101 = true := by
  decide +kernel

def code8820 : Mask := ⟨511,529,0x3709949b4fbd01832602b28207159400002f1001881e2a34ea38a50fca8a0bd38f097a42f3171c1a6e745207703a203a1acdc74a641ac9c1c263441651954080,0x800000000000⟩
def part8820_0 : List Block := [
  ⟨⟨24175347,43521298,47363813⟩,⟨0x59ea164716ee786ff0ff010330931fe9,0x2b2b78f1da2c472e555b7dd9a426a113,0x17feac4e05e73e2139db33a4beea8a14,0xb853a50f1db554eeb5774a374533dc3⟩,126⟩]
def data8820 : List Block := part8820_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done8820 : checked 1577135440645 1927 55128395 250 128 code8820 data8820 = true := by
  decide +kernel

def code8921 : Mask := ⟨523,549,0x3d3120e73a5a69494148095f10162493c1e0425805068002167d3887a2c020428b0cc46f1c444e9c80e79800800a1ae5fc8a3a204408a60542453001822abeac240,0x0⟩
def part8921_0 : List Block := [
  ⟨⟨63842454067,108951847460,35132099385⟩,⟨0xd94d222356a33d60c4c02a05c7a520d5,0x218521f190f4f36bdf3e0d11e358381b,0x9bbff2de2b42f3faa19973e489925076,0x18067dabb57e96d5fa837c58a2b6eb2d⟩,127⟩]
def data8921 : List Block := part8921_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done8921 : checked 146847910885 96109126927 118799934790 252 128 code8921 data8921 = true := by
  decide +kernel

def code10529 : Mask := ⟨511,529,0x58c8104014424140c2256450e04d0171a06956a224642790885020af00121812485c48925f24081801642c344d7056408e84b2171a04922b20870028030c1214,0x0⟩
def part10529_0 : List Block := [
  ⟨⟨6013870595,12992024554,29991697909⟩,⟨0x7ead2946fe9985607a3a98fd492542d1,0x77ef0c83c3a5c4c473e45560a3635d23,0x217b22f0e068a2c6f9eb0b5cfd642e60,0x1fb2eb4f8128701ad1ae753e3f1df6ef⟩,126⟩,
  ⟨⟨2886651411,18038492100,8235041761⟩,⟨0x429018d068024ab2703f207d3dcb2838,0xeed10d26ac697da96744d6e73212b8d,0xca2f97f343f556b81bbbe45d5d7cd2b,0x2d568dde4c70b8a6125d7bdbd24d79a⟩,126⟩,
  ⟨⟨5368036610,13536170269,30910926781⟩,⟨0x659c8dc43cece6f0740d36482261c103,0x617a29ba92d4d7ec2cc549e6751da792,0x7fcac6bd69bd4d7fc1904c34f5ec80f,0x7a97b005d9e18cdd5b365256e658985⟩,126⟩]
def data10529 : List Block := part10529_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done10529 : checked 4263547237 81893989383 18685793859 754 128 code10529 data10529 = true := by
  decide +kernel
end HazelLite.JuniperBase

namespace Juniper
open Jade
namespace C48
private def s0 : Term := ⟨0x285c264772bade34a9038b3683e3712b0480f64901d,0x22d7b154815b010c9458815c8474ee714ba43aa7ad5,0x41e610aecf20f2257eac1be9fe91ca96c2114615bf0,15889318,2748⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 206046195398043 s0 :=
  beginState 206046195398043 0x133d9306c32173af47a4019ac6563d10f08ecba3292e30d2316d6e1b27cc7db74b8692e3cbe66ac47ac76a677684975d586d5132b44f3c84f5b5d16c19567063f2d9a772adda6b22ed94f60ba269f5885ffd0d2fff8de12486ba026ed99e8f683904ef7dd5ed231ab2cb694ecc310e6cc4ba9242c3da84defea3080ac4d14264be9520f9714785a58f6cdd72e37283d8b9d5964928213a236d73920508276b9eddeff4a46abba8410c4edd61f6f705232bc96d727f3204ce2b4ec18062f52994872fb7e538ed6ffeb47e2f0702d7f68a8055d4c65148b8285df984bf14f25e0f4f7cb4d609882bc7c141ab36d21640be6c4e4b0dea9b7b20b5b28cf7ee8730ff4f694538cf0c9347283d1addcc04aa56b264b69d7b043b0d2324f355e8338dc4b5e8d4ee792123f10cb614c48aa7c782093a3472900ee34838fe8a588661a2bc9fe3b2efc5c352bc66c6e7848220a6ae425caf4184d5a45e1a233d 0x167cfa09b7e57d9d85a8bae59752d7d026509b391ba135d732b51b4d374927ad1579324d1172be7989b0512af97c6a1cba1f12f95ab0a12e9b1dfd1edba3870ec105d92fcb4cedb9d055f316499145f4a50d3415f8089f9e5a481f38f3cc2db85945b31a382aafc818e481f107c15d8a5a165176fddbf14debad53b483adb79e231859dd68837f2ee21290ab9ecc99d520fc3b668ceacfcb467e80d6de5be1ba15185107e563f80ad0c51ea6101e55f846ecfdff0708727538c1070d826c13063fc1b6e6e4199d05230d7e9a9a9595ea27526ca8d5742dddbcab55f0563c98f55661472d44beaba80084f8b65f2ad859dcc781494f54c0aa1f907d85a39831ae232305677e0de3ff0c167455ce9bd819de1b889c4a392767920e4bbded366310da6796367008908b70c36cbd183ae6af8f64b1f932f928a988955d19adfc501a4db890fe546f9df8b1ce4b11fead425d97c954373aaba4a5 s0 (by decide +kernel)
private def s1 : Term := ⟨0x31475573b23a7e0f062a4c2edf8ca51,0x144b503642c34a645911efbaffc0d8d,0x497825f10629dea9dbfaa8e6244ad9c,-24608282,5448⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 206046195398043 s1 :=
  jump 206046195398043 772392995449739291671540902600597422281449194404669258203306526553855230 53809136995778512070481255355234927828655356927821537464143139826 252470426505124 48 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0x1b8bb6b45cce01880c6,0x165c6cb6862cc9ddc2a,0x222640187fc41061b8f,860574,10846⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 206046195398043 s2 :=
  jump 206046195398043 6693929706996148076604366927995507701512044074849456516088943805640826 466335897355125120871472057021974941147428307516702677413022750 605567542991524 50 s1 s2 l1 (by decide +kernel)
end C48

namespace C152
private def s0 : Term := ⟨0x9d23648c0c6178a42c00715fa333fb9622634c3a83331118fd1411d910c37ce2d35ee7fab144f8c2591cd3a85b44313a0c2cf9ea96ce5bb8bf2327b70cf08,0xb3cef10be50247b042a012a933118b4b7f2c3e241aba00bf47a4dda73c1d04ee9782095e011be91d43b4bd366b76aadca8bcc6c84a59dbccb1192ccf72c8d,0x18c7caf17f29ded0c87ad88124aa364a0ac0d565e79d6118ce17f46315748e43d0490b4cc75f65dcbfb4ead5d8ef4d1cf9ac4cd01581bda816ed03f72587d0,132028549,2330⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 15473958926511920835 s0 :=
  beginState 15473958926511920835 0x45e885596600a972eeedc20b068b280d2e29dc2b1a4e7627ea846219b5ae56f85dfcbddc1ec596672429d5d0d0c3e34a19464a8c20e6e36c89a0c34601af0cae1908fcb23042975020f8ccc30ad0a5f0cd197fcafb07d9d63388bd05d6b245fe4c83cf4ecb842d751e4bf6e421a169606d78bd018b725c8336c547d0be5967038cb845a83461e0345d4c29a10c74f637b47445e77f9643facdafdfee608f96dceb3b68bcdb9845d035c8859035e0f4b803949ee2511a7e0b41ed1898325c2057520ae56bcead37e2b42fb5bd25a175590430dcf0f73aa81aeafb04827f60f346aec5a70089fed808652505cf2e93064be12c57dab1ac4972fe4d45e2094dbb8d39475fafe4aded7e8e3bff09fc0ea5ab5f166e38d7c02b54d7b27c58da07670e0743f86351ef308 0x4c5424c96c905901747cc2225647baac839219b3c41d8578fe2885a724a6506a1774d89958cdd2de765e28783372bb178a4455991df94f1db48d5dea993fa580db166cdbc3560e299556d2b95ec019ffad4c65bf0557010b268481ee40bf3e7fcc336e631a2af6dc9e6bbbe6915394fb0144c85d7324d82fac6bea7570b19b05048e782d24c86a8879f52d2819f6989319ddb7603ca6b72ae792e13ae7b8f5dab750905e6c97748589ddc2c3238f531defee7b80d52b4e1099d469b6e442696df8162a305dbd51198534f23a3edd021b75c4d112ea2acb1f559b50e9527581534fdf8340a06a9c0e8c449897aac597480e246da1a8ec2a45c67a36ea7f768719c7da0db9c62663e876f5d3a8157f63fdc8fb3657b14bcd76e39c8236fddbc71fc5de38d s0 (by decide +kernel)
private def s1 : Term := ⟨0x589fc51b4a4fbd1cade00a1bb22780c8ff3ef2bcd3928ebf3d885c186a7996a20179edd9b1245df1da4b18c1d91db0aa411f426a882dc29f,0x3bca7a45b9d3db9c0595224ab7654ded4013b5ad1d4847edd15e79c2a7a08ddb2c2e73a29e4a41966dfda758e39ea8a30c224d27a052793a,0x666fa4e514a0504341b7e2b441c9271bb3417495cd6483bbd3b9ba41a6410e69670f5f790d361cba7057249d55bbf38f3f87d65817ca7050,807678421,4606⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 15473958926511920835 s1 :=
  jump 15473958926511920835 54941036903203783701679523825455515473025501381144113838023816554245352709 13966774834998373199815884145605707703537784693905452629554588046 17431537751045401 54 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0x678c6def2d890bf191c12e5056cd99b1deb3b7129b2090edd43cf0e3d4a99b16e846002d73ecd4193ab6bb5cf03941b06,0x622f5ba34fa3b7744d30fd97b2d8fd40a2704e31daa755cc9a6cb0ccc79726f20f484dfbf2ace942d9622149ee7678777,0xb50a6166eb1c20db7af6ddc75340efb8f3de06fcd8d08e1f700af7a62094b526eb2176962678fadff15283820a072e2d0,-4098932015,9152⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 15473958926511920835 s2 :=
  jump 15473958926511920835 7462144839061232958344282237560580187044239579235560065814033974279828770 1896980884014511521705083313915891364567798634593569107163523603 652344431749053241 60 s1 s2 l1 (by decide +kernel)
private def s3 : Term := ⟨0x8e2213c0b775f3d880e87f3d0d6627cb6eaca6b9281a52b0e6a5de4713f2c214198481f0fa2276c70,0x7456454ee7d84861a39587011514f06d2ceec3fce0976dc8879f71df9e6cd168ada1a420c5557d261,0xc6c5820e670355234c56100345da8c1126e7532e68d4282ad03dc6195f5d2e56b8bd3359cbd1900d0,1341411549,18240⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l3 : State 15473958926511920835 s3 :=
  jump 15473958926511920835 172443628042416389482095004194874073717278724263182392929196805763516839432420 43837565877068383665798270564849010575368386122305466465642691036135 16801243663591960225 64 s2 s3 l2 (by decide +kernel)
private def s4 : Term := ⟨0x3ac8ee96f9ce2f2fe0975fb68440ad2a8afee342858c568bfe7de058043429e495,0x4101280b9894514e9424d8af3eb765ae9e15b89f4b4b82f05384010c220ff7d56b,0x7f5beaa0a33a5df36c9b1f407143be1e6a22e901f82ac6385d31141b8e499f5250,-6212898194,36419⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l4 : State 15473958926511920835 s4 :=
  jump 15473958926511920835 732187347230362470943746757242419959556331628676954468558214475682098863039 186132195390089463175851747284369230167935490510312746270381766417 1799384943790579401 61 s3 s4 l3 (by decide +kernel)
private def s5 : Term := ⟨0x1fc2ce259bb0893746256a332235e51cce7a472ea003a9c31d,0xde681ec2e7ab80dd4ab7005a66d25f68d6312e6f41a3a16cf,0x3cdd34493e9c97bbddf4e4fc06ad17ede7836861e2176cdc54,5386345990,72772⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l5 : State 15473958926511920835 s5 :=
  jump 15473958926511920835 48052774638254487140940696975705635942330803723777099332940540066187092053710 12215682873838961371462610371516006128043171393733542448103306289526 38600103969008461636 66 s4 s5 l4 (by decide +kernel)
private def s6 : Term := ⟨0xdcb34ba3a1595ac327f387f6aa62616bc,0x16b9494a7ae0e02649a9c1ac4fa1ba3d07,0x26b2c61ba005691fc56f2c64e54f4727ad,4912966041,145479⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l6 : State 15473958926511920835 s6 :=
  jump 15473958926511920835 45585479525633146941565374704690486939554340858861034112537056793923551116590 11588462179948767756496014623152753573709206247363718487855820535080 29012723123989080100 65 s5 s6 l5 (by decide +kernel)
private def s7 : Term := ⟨0x121f76360cd8e06844,0xd290f8e7f7dfc2190,0x1d9331fd73f5f8bffd,-3498213290,290893⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l7 : State 15473958926511920835 s7 :=
  jump 15473958926511920835 21858709579766939810660523088026489182781762411294887662930957020247347475875 5556787641669427878592685382734813116252928830164193921263569719737 24137235320019213681 65 s6 s7 l6 (by decide +kernel)
end C152

namespace C443
private def s0 : Term := ⟨0x1ce1951fa1ca23fd101984eed6403295705f0a34d36477de84a500075dbeeaf490529119d5ab960f204528840546325fc61d3433c17f4bd2684ed020863f1,0xd8e45c7358d3ed70691f9106ddfaaac82e4d06ba897aa4d5f3a16a767b2a383124d1b0c6a337313a0c2cc215953726fcef67dca91cdd7b0c1ced70323fdc,0x251c176f456555fbba9ff1f5467b59e226db1b47dcfd3d010af1633cbcd92e18c2e4890f98e819862eb2ac70e9d2728fc5e808fe0df9d0b6a9ecebd62e1c0,4218102321,3595⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 10484725939956210891 s0 :=
  beginState 10484725939956210891 0x8627646c2d5c3870fdc4403ad43b27faf26e9c9a66dd732f2ba091fe2fad84ab587a508b5dc00866716edebf1253013ebb73588367311e8d06eb68eead802dc568263ba11cf95fdda5d5099d7549b09878bd17c0f9b1d3b6fcb4da50b96af4d33884386110671829f12fcf268d891b961039071120d67d70f3ce3969defcc5d7ec12c3af95f03fff16d52a691328833590cdf88c00f94bacbbc8b24efcd9fbbf62381d00146b4fa7964ff9f1fbdcee9021cc0565a08f5e984d232eeead6b6d58febf500428ed8a82b307bc82c55c040f89fb5d9ecb8decc007de8d5a9a47e15ebc7ceb706905a0814709b85b33cf7340cab32adbe75053eb6031db0f99bd30353c3ac2d7fb069881e122d3bec67537d4a8de05ebafc8600c0a0d899e160cbd831b0d2d926786c666b6547d0125a703d4ff8921b0eafb0869a3b322b41fb0b531dd01f5daa32bf1a1b9ffe61034c480b74042f4889c149026fbff179aec5bc22036675044b4c4365035560ca4da1c4198a3887d3d8d055f398f5fe777b5267f77c6f0bed2e39101567e8e172cd1feea68e2974733593f59f56d46efa426e25e894552c7cd7596fa725205cfdc284c0b685d8bf9609ff07ae44849214f2a040a28d2b00b57b71 0xb1f1ca1a13b965940da8fbd3053eca36ac0ae81d890a6748223982c1aa6d3c649ed13dd9e36f22729410b2ccd1e90bcbed2bcfee0f2c869ca2c10197701bb3a12ea13024713555019d6814107e42ec92e02781d9238d8c62fbab55211e8bb2fc9d9d65df4bf258905f70aab8d73fb4e49a7196401c9f2ec82339389a239e011fc18e63b2b2ca31152c3ae9869c75e86df1a091a4bf10d8ba589119191363350175d28783f97f944d2d166c62a5c15b9ca9a88c466d2d4625efd8c27cb4333f54dd9604d441bf486314d1faf453a43742da99d966c5b241bfc3658341f9ef99403b51179befd4668b4cabbd61234fe1211fa2b26cc9bebb235e12dc9d806eac51e2136d64d1781c11e27ce51bbcfeee25aa5b4a5f2a684391d78eac7e7af6ecaaccb595e4d33a465a036e743c1c181c4e9eea400d99906fa0c32a1cd53b1f5ace40795d734d1c2b7d594f39ee5bc5cf8dd548c725975d4bb069759f2409a6f7a8fec2b720431954b6a7eecddb239c477e9dad2eb604296006c640c8957f4d3a2acaeceb0974be2b5f2e9a46fbad0fb06d71811be8518d36f2ea0aeacadb30de9574d7f7929e8b34d704b7ece8068cce510a77dad8d619c65fac0a02156406e292b1c s0 (by decide +kernel)
private def s1 : Term := ⟨0x5aae64037d08c55a0b08915c43db7309dfb7fd04f54d67cabb85239715ed009fbe354b8153c11a0f0df5d57a2b78006450f6fa1ec42b,0x14d4ccd117f30c689232ba4bcb0132247546b12dd80cd93a63e2aed0afbbba0e09a4a3e13e8efd4e4a390679f1318f48ec0d2eab45759,0x26797ad0ed8d76ca8de6bd7555c41cf03103ce4756341e3d5f619d0b2fef0c3436418b9abb4f95352d411956afc0c24adb318828679c0,788181406,7126⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 10484725939956210891 s1 :=
  jump 10484725939956210891 21469029747853857851833654885906214640870894798694866900480265304897426055411 6630310641009817307545921101092150984422842085262253871337825788545 17792387190425587041 64 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0x3b0b4de9acf4122d5c03b4a0e32f29e224605ff924b703ddc3777f15de84d205eb42ed5ffd4938c8ba6620abd1031,0x39a4e407fd8aedb8d8ca94f515886ce14196595f7c6ed271feab9cfcbcd8c894bb49c6d36cb4e646d349f9bc1c979d,0x476758a8907fb35def87cedfa19aa875d038265f3438ed5db68fb2a30acdee4e347f0acc6a7d3c8dea35de2303e470,-5800371170,14192⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 10484725939956210891 s2 :=
  jump 10484725939956210891 13470449575631681329939122572748826769660677179532491424499896688427429443194 4160097880968518196204289613693751170183771817901567850656608332254 621229928764136836 60 s1 s2 l1 (by decide +kernel)
private def s3 : Term := ⟨0x26bf1baf6a9febb40660051c87e318e8d6614262f96327452007575f636502a34f7ff6f77b0bca,0xd6e6665f8cbac045241cab32de4b7200a1f1421f00fbc7942e16f3b579da4c245171d0693a15b,0x272655283b79288a73444df69f39f54df6352a607da764929ce17f2610a9e3555000ae6c43809c,-3486450135,28319⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l3 : State 10484725939956210891 s3 :=
  jump 10484725939956210891 730766510072438643856958189519221757741581253304019976503926048318198921990 225683648713153745171614303291836304297806298194471168097260321760 33644305709767168900 65 s2 s3 l2 (by decide +kernel)
private def s4 : Term := ⟨0x25f749aa6df944774542bb74a196179822c964c763a86806d55418281a1fa3,0x1628cf221ada69853fc61fbae5456fc55766de945e9f52db8f6a2928a452e3,0x3b69bbe8af3019ba89a7cec97ac92d8662d198615cc93fa9885f3579840cdc,2174507494,56574⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l4 : State 10484725939956210891 s4 :=
  jump 10484725939956210891 28270371548778360541727572870889091988819321765936873214164632492174609108501 8730778591608400249389092917930458107864008750322499262442125119669 12155334543841518225 64 s3 s4 l3 (by decide +kernel)
private def s5 : Term := ⟨0x17f79c7398fb12123195d27c5c0a4876b9c9f6ffd241bb,0x1ceb3dc19cfbdb6f791e67bdf0e3220cebe38bb27ecde3,0xe7c82c040f76fd03be14ebcb13ad1e21d1b6c9e08c6edf,3807374685,113085⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l5 : State 10484725939956210891 s5 :=
  jump 10484725939956210891 6275444833473918542391231475749090305021470279607152739147037379790309142192 1938054450765831344648045594265916997212627013273326670557067473138 4728482841462160036 63 s4 s5 l4 (by decide +kernel)
private def s6 : Term := ⟨0x1c51dbc98d1ce2c1b4972eb51c6914,0x345eba2a499f94ed749c0629f03836,0x126f32368268dd027b70c5b13a27167,-1173655031,226106⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l6 : State 10484725939956210891 s6 :=
  jump 10484725939956210891 17207203830915894858398727296252115482263302485579325900957298483572208956009 5314124951247571791463308239718287584208477089756470937860236329104 14496101991978849225 64 s5 s6 l5 (by decide +kernel)
private def s7 : Term := ⟨0xcab01a27426452b,0x610d9199e53543d,0xf6de81e42be4437,4830414,452151⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l7 : State 10484725939956210891 s7 :=
  jump 10484725939956210891 4212513475376841492199759682121126367713481117151736045537658310397022519323 1300956459105021113534300655914817079195263386285505300125245586735 1377466131791610961 61 s6 s7 l6 (by decide +kernel)
end C443

namespace C884
private def s0 : Term := ⟨0x16dc45825fd520dfc9b6d310896d5541ac139ec7dfd7db8cfb8cab047a2de8b154e215be6fdfb5c97ef4e31ce792e8e1206de3050a0cd6a62811a8ac58af657bf3b8e1801314ad68f7630ae7f,0x7b21eb6426027ed766975750acc59d656e0f7fee58c9004d14e012da7012d69a778f74d9b6e13a5b68aea18f54ea21930f00a199fa95b1d3db6c58ca55f59ba0130f9f41c02c797bb1a1fd97,0x2310ef885a11030b9592af7e4297a6077c01ba1dfb1863b3708f5f5fc69e5f7ccaa14bf69c533842505cf8195bfa087a378d3ba0f7fa63538252bde39376cb186f725705c357e30af3ecf4000,26224158,2295⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 21633965632366982323 s0 :=
  beginState 21633965632366982323 0x9130486d251b8b3bc6e8458ed89efd0bd6145b8b47c7d0a0f76986c69dda1f07f57d69b4e7690d193171b8985c61e338594889ddd591f16fd458612031a6cc7c8dd9fb5e0ce39094d094f03eea2083c6714588ad76af26bf8244648e89baf86e42b8c05d5bb8df4f834950d41107d9aa751e53bd7f5cca6d821ea02df6375f8dd4b908be8486aeffb55fbcf110aea4704c685e1d6a2f1a2733dc862138ee9522f64f6252feac0e3eaca5613f8ba7c3ff8fa5a2a6db6d6dd5c0af3a3130d724444c23168ac01194e691ce74a6d13cb97125720e4fd8e188dddbd291aae2020b3a864caf28083c9778573f6a4d73c864195892b0de09274cfb4a1bcb9234b1877325d65e6b2fe29c1ccd08481eaafe879165de27974dc0b61910ac3c2a5003b34e3e2e7f 0x8611582d1d4926562f4bf96eb20befc9d0c88f2f07efb0b30dca1209c635acb95ae40ebca4eeef74460b786a05b55858312a628ddebe932b12bded16821a64c725db2b10a67385dc759d92df02601dc30f56e37e1b4ff4000d13a66527cbea75d88730bf11f115d03b439756fbe6601c24a0089d0283be619c0107389c3df0dc275fee235f32ff3b6af1c08c771abd57dafca525462a413b95ddcd5798043f13fc3caf4c1a1c1b3e13a5a6d79c06d0eae719438a90aa10cff52b156df806bc5a5991ca530a3a90f718292445894d84389f733b5bc28a18e6e935e4c2fcde82e6941e05fc585a1ecf964a600be2d2cc58966513f021f418af5c8f20c988419ab6ffc9bb3202ed3e3a04f1107f8281010c97a864a0a86caef9fb5612fa733d97 s0 (by decide +kernel)
private def s1 : Term := ⟨0xbceab31702f72e1f3693926c2a9e8a8a9476d3eebc38abddd2e1c5dbae2620c02efaf7bce729297912b1fd08621a4f8a481385874fbd6129ba026913f5bb6ab29d08b0b633f,0x675f160966b6dd7dff3bb15ea4cfb6161cd63ae95164a7ef7033284625805ea2988551115142afd89728f5ad97d7b34857d7124d3377a90e07114fc7dba4c80e96e360a70bbf,0xe5a378bb5f87e3df5984fdb070c67a6deab7b4c0b826a6c18273f3246827da30c45b1f74908a20d338f76342bc9afd1f60f425316692a038dc81a4b78947ebdda91bf07dd000,-873122994,4540⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 21633965632366982323 s1 :=
  jump 21633965632366982323 15404579550987566242493132979927042363169327641277588702738404398195702386 3311934823210283563809250499452318389500096737543195268639050862 687706462808964 50 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0x36feb1c3518cb017ff465b826bc12136ee1711e44a73a5897ec266a0ac4907c920e795add535a79402440f49505ca1bdb78e88226f6089000077905b8d1df,0xd33b4daf4846ea2835b59e688d4440baecb877613b2f9e7a590b386cece3220780d4edd792ff4665815fd17fbbccc0cbe1c90f50d472ba65fe4867f858b8b,0x15b4a8838ec758b98584e635b0e7ecb111986a7604ba8563ec836816baf3494ebdc9f3d2da95e6305d583acfc89aea439718bc1cdcaf48b7342bf24b4eb400,5516648614,9020⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 21633965632366982323 s2 :=
  jump 21633965632366982323 34182427595523980197136877403167507830106132804521525522743161268888548202 7349111471739084059525008943975769368993702351418545707364950270 762343762651524036 60 s1 s2 l1 (by decide +kernel)
private def s3 : Term := ⟨0x502138635328829e4f39010712f283a7551a071285ff39892a567fb57725fb6ff13a107aa03c8bf4b2e9fa9a74b6e1f332d0b2d19d4e1,0x8b8a58cc8077f59a2e2fb9ba376f3483fdfc314d643544f56efea713babc67dab2df2d779777c21f9fc4acc1c5717b398cf0820c6ffc7,0xd281535a2cda8f8d5a894f01faf7089517ccd1bce27d1994ca5eccb2418d7fbc2e5d814934ca09f65cf4dc85acabe367704a00bd02500,-1989447682,17975⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l3 : State 21633965632366982323 s3 :=
  jump 21633965632366982323 2864297229703312434946602761907167230224462706324206386026334595485367185994 615814648344036581166033936054756739608786013036728777427946568986 30433411930348120996 65 s2 s3 l2 (by decide +kernel)
private def s4 : Term := ⟨0x1711e5bef75d11894478c5fe589686f8df6376a73990180e9fee0a5bda4afa423a9daf7b1f03b4ca1ab2cc2539a5bf,0xfa4ec237c5eb5e55728fb8b6fcc670fe04322be94c2febecd10599ece98015215b0f99f19ab19cba45c2a16913dc7,0x3d51c05274d0deafad144f85e4bb6f9ef00650c3f2c9e49c7ab7a8a15d20eb7d140127e02774608e6dcb6fd4c00940,-358750146,35888⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l4 : State 21633965632366982323 s4 :=
  jump 21633965632366982323 9668038585245066070163618312181218311590133252825572151621823826398231879222 2078597053339314647756012288859320838650445585949951111438744749034 3957902079415173124 62 s3 s4 l3 (by decide +kernel)
private def s5 : Term := ⟨0x16ede91e0b2430c71cdc789d6df727ab4f16c8b7b7facb0ed60ec3e835017d77b3dffe57e225d59f,0x18a4f4ac8e78289162f086d5c66b8f5a28c000409480cafa3c93dcf3e6b7563b6fe0552c4ed58a91,0x2254dea697415fd7e74a0b08510f928f236f223c9f86b8d242148cb1f5a49d5264953d032e44d650,6569148366,71719⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l5 : State 21633965632366982323 s5 :=
  jump 21633965632366982323 404835839930525367747738619458366233965029574025044921763605699654557426758 87038397348763407585803029574323519409349086089816740157049927414 128701667255021316 57 s4 s5 l4 (by decide +kernel)
private def s6 : Term := ⟨0x60e6398728d58d20c133b83817b57de08a85e7358e80fe54e95ab0f685728b7,0x84c1938298c4ce6e3089c6f13fbbe4fd1d968940f6fde314d05357d89537800,0xeacf169dd0b77ec8755eb7ebd1fc060d42a4b63caa60ab22c3ca4a2859b30d4,-3826112703,143372⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l6 : State 21633965632366982323 s6 :=
  jump 21633965632366982323 253837750849473742448541208481390440510635711941974493673537441687306762957700 54574296150124531839736120469638130865988727005718813684478297165854 43153710254520469956 66 s5 s6 l5 (by decide +kernel)
private def s7 : Term := ⟨0xc093fa38fd30ec0450209eb7fdf3279321934b352d3577c,0x194b607cb8650830d7dcf6e96018865e3c2ac0faba5b685,0x127e1d780e2759cacf32489af5c77950204a219b5867eed4,853155757,286680⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l7 : State 21633965632366982323 s7 :=
  jump 21633965632366982323 13480921933224221368929463696075113194412576494298489062374775971737228919960 2898354651734865331884024526859864056899042546449091723746156933137 14639138416057966209 64 s6 s7 l6 (by decide +kernel)
private def s8 : Term := ⟨0x1058a64cffc85c81204ec491683396305,0x1c2f8dc5968a511906f5da16536320bb,0x1d4aa12e01e5eae219871181f14940bb4,3370632798,573300⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l8 : State 21633965632366982323 s8 :=
  jump 21633965632366982323 40685838418690458357376617786286048873302884623870994678898559415209128316735 8747323782798679793297392496596218528651682490169589113793271320801 727874745702243049 60 s7 s8 l7 (by decide +kernel)
private def s9 : Term := ⟨0xe196d6e4ec27371,0x4c358ab05d8073a3,0x2f8f461e5158308cd,-17767178,1146536⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l9 : State 21633965632366982323 s9 :=
  jump 21633965632366982323 21829659946171711078668555989667267816933970269638447641507906142711359234 4693306345380251760054429298042625121501569777332080709254722054 11361165458953308804 64 s8 s9 l8 (by decide +kernel)
end C884

namespace C1139
private def s0 : Term := ⟨0xfd1b9cc1d1a1e1dcd790cc46117e9be,0xf1d98800569b03c11b7c6e0804be0c1,0x1148b41b3ce433a890bb4dd7e8c85cff,-7769627,3113⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 21105591210627 s0 :=
  beginState 21105591210627 0xdef1f3e8e14101445e2739155a4c9aff352c330f11b6187960690c32d66dbde3d4374fad4599a01cf8dc88baf838d66d471d533351acedd8a593f0b11f646be689c4ad0eaa285fe81a5d2d9b1f30c15bf32342cff4345705d173562932c335a24481fccaa1da5dc135d180082255ffbf6a107f067bcf53bf615f7d8cbe5d75b3f8990d6035f4e54c205c95c4628b4327d9898d8822de039cc6fd1d831703cf442d6eb73b927b5388bd90720f4b87c130d6a8013d1996b66d2c75f58caab6027a32a29b9f8ed2654ec67ffa61289850a52442efbe6f1bf435f1ce38746ceb9547fed491785b05ec39f25fa3721a296a5596262a12428484b7b2a402129ff82deb893759f13744ba6366b562d912f4ae9c1ca0b5a5f9f7098da486caed675d33b24640b1b4eab779ea4cf7876ec40136f33c9a230e940626542711c41a4c3fa987f22989f3df493ea36ad3c056ed2100322c854c6055b6da1cae68e1d732170eebb16b7206cc502c508e8a905551df460e4eee02f7c12ffbc6ec9a11cb927cf84d6c261de7247604b7 0x32e2d73ad51af16c73a746620351fa177e78b38200d0b17af030e49527c3b232f5fada44e9fb34b6ea1ad047fad6edf0525b323be89a0f16b20583472ed74ca0038afc61ebef291b5f6bd61dac40d1e0e95128e06053c47d7c8d8bfc30330540092c4dc6f3e730e55176ec834c9d694632b874c7a5f88b58defb36270ae469b746de4659b6d8d2687be36a39dadbd2f318a95d879ce4071289a684d77c96e2fbde76d6eb39d524f589fae89d2227ce7a6d8fe30ae467efbd134d8b5c25ba38fc1992891c5737d53c0a83d4286d7f1eb2d89a9ef243f951434048062860aca3b9c8312d419d4de326159a5de9f57bc4d5b66b2cc01ee305113e2756b5d3c0353940c4b746f92f6d2c958e28aec153678d41d9e78d5315fde2df447ad3c17c3df37d4706fc1861b3ceb8f78b4c1ce243b896bad0364b1da46fb9e421292b19ae7cd39dbd642f479baa72c163323a00ead3ff07f12a36423d58934309050c69269f58177b52ad9c280104091f73ac55eb13d2f1f7960e0108f25a14b2bb220ed262f3894635c5a s0 (by decide +kernel)
private def s1 : Term := ⟨0x16c8016766cd162cdfd7,0x45fbf5a0925b2edb6e6f,0x509728c0002a15c5fb97,3328446,6180⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 21105591210627 s1 :=
  jump 21105591210627 4736697512950785401157154793604331092809454320312252082900705557262897 1031043266603105984908939850574669565591781700569664006394239065 60367103719129 46 s0 s1 l0 (by decide +kernel)
end C1139

namespace C1470
private def s0 : Term := ⟨0x8be6d10c33f92cf0817bfe0c1fa7fb20502203795c78a5274d3,0x3bf100fe8e1aa9c01b97ff0051be8ab7ef3b8854ffd400dce67,0xe2279a30d2edb63380a202e604756a953b61d5c58020a349350,26573654,2633⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 490817279149795 s0 :=
  beginState 490817279149795 0x2aa0ba2b475684681d560d4d72b2983555723756c7623cd176634068364a5e61b3d1f226b0f8de0f27e27755c400d9ed631d724b2449c2028fc88f334d10fc21ab0c982b692dd1cf0ac746ca7a38136bd44f3f46bd841f63cd794527a339c79c9bf0d4d52e41682b6f641117f4b930188448d8b3e5aafa5e014be2c709bd947cfcadffac5f56a07254d82869b9adcb1f4383f329139c18924a23ce4d255c32cd4053136272b518560021d1d6d334327bd28537655fa1d6f2ab970a321929c1d331f52b88eef14037b1d5fa1d5e958a2a12bb274449cbbb8ca724989a2fca944655464fbe2b397ddcab93c7a64a734d9c152a95401577b041e6af599e228a3ce6f0609fcf584bf4f3d27dbce4f612be3ffe01d2801950ed763f37585adc5609c24f49c549dbe60cabf046b9685a25ae0a8f3041f34a3c9bc7e35c5706f64702c6ae292fcd48e32ee435456e023 0x20480e71d3f774a9fdd7d3949e061e1b0e6d4e25c57588f088fbb1f1e1bf1129a910f63b7dc4cdfb1671f6e47d47ba67c9f074e98ca144bce639632e64fe0a89187fc9ef06c2dd9e95ec37c4cd52cef94551efa5be70280c7a2eb83cf731f509a1831d8cc02370280f126843547628a9d2d8bdee241d28279aa32acaa036e71f15586dde83e531dd251ce143b62131bce6260cc981709c095643ee6a1b955f937f3a8ddc56e2365918536ae002528ed08578c52da5ce3dc106c7aeb7a5dfdf335444ffa565499c6ccdd0ae5af425e71154c264424b07644525707ef239b6dc09cf8fd80d5c63c18587212c18bc7c71350aae3a51090efe7dfbf393bce7219270dae0f99825ab39e76df5e3c5b6c7edfe54079c435befcbe80a0eaadc80813f4d79af9f44552437031d4fdd7fc765cd3a310623774ed28f7546f70834be640fee8fd8b85d914b2ddec07 s0 (by decide +kernel)
private def s1 : Term := ⟨0x59e15fca220428b454238b9de79e10f3c30147f,0x2fcc06460f6db03337a1b435c02a6379b35f42f,0x5a252f269dc00a2eaffde6daa3845b603f8a374,1406726,5216⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 490817279149795 s1 :=
  jump 490817279149795 121647882077393168975452979230556900886481766268280614069958191821915106 5490913855994679482355545907832720222695691397360034830533330774 706159086911716 50 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0x421214248b7bed9c2e7c475594e5,0x23ce12e401373f9480f8ac84d4ef0,0x32163b443001c4dcc14a646858e35,63309,10391⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 490817279149795 s2 :=
  jump 490817279149795 37138537369066830542105723404947411591585424484087588666364407317868098 1676350676631157114528807759894627026298145220135947422290826756 1978878039076 41 s1 s2 l1 (by decide +kernel)
private def s3 : Term := ⟨0x28c86be7b871d558c2d9d,0x1bc70ce305b72d528f7db,0x35ac2f42a4710331aee2d,-334970,20750⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l3 : State 490817279149795 s3 :=
  jump 490817279149795 253568852573998907008156096052686462269353166583000218203491763855 11445531991764860770967842307411175350851589921585779260571 4008029481 32 s2 s3 l2 (by decide +kernel)
end C1470

namespace C1724
private def s0 : Term := ⟨0x2465c4fac1fc4d10d22595ffa493f44e505bad95c0d1c127edb96ac25a226d9e3514c3ed3b84ade103c1338524dc9ea330e840e8be0db38b4ec4ed0f3aa0c20b5fdde446,0x23f0d2688a85d77c83f757a1264bc44ba22f4568a33dbf6ef75c7719a07a3cc5f491c35890063077415dcced6b54826c975461d5bb7e961bc05156736954d1c21d850ab9,0x259ed19bbefbc0fd55c55e8169d1a38737c3603a4cea51b66204d874653341bee61e1d653b3fd89fe935d23f6ebe813591e4a9b0e0df0f6d6343374a9784e796976dbcb0,22304635417,3072⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 2195658091345408997307 s0 :=
  beginState 2195658091345408997307 0x12edd0fe3616a57be8194be6e8304c41a93e0b466b1787597b401fed7fd74ed14b5922bf9a72a7195b5a2196a97a48f95f20bbde656ddb266e8a06778b90155fcd93913f5872a07c3fef1a36032ef18bbb269265fcd22931d8de3c08eaf8a00fe5b019513b54caff30de535a3cc2bf77fe41c51391d1d652ac9f45beefb6530b19becaccc5d82f4fc7f0454da1a5b4db24aeb563dce8b466ee9bed18274d6952e63c54589987e01c70f5b9e1353a753c29f47741650e2ca86f4cacb773489ee015e776a73d63d6e856c5e1bf4cc304f2701ce5397846e7d66d4726117a1bd0c5c6328f39af69945b8ecfdedd203eb10de95eb8f5a765d8a3980a8994e316bf2688d27327b4a96e2d6a66a4d825766dabd86c59fef2943817dd25d7d9aba21bb0ebbc0f7d1119d33ff4c77f87011f79259e12ec7cd4cc6c14a8c427667be1c03f5dde181575cc06a252f8a49ffb1edffaf86a5ffa5dd0a08506f415c1991b634a5074c5f8a4e6785b8a81fd17a242f7bce8de3d009e02bf472958bb159eae708ef323968d06 0x1bc2a45d3e7b343271587772e8aa122ba9fbff880629a45699acd0551a84bb4c46c4d8a7c5afca2e0987e72dd077e2b9abc6ef0eeaaee8c5c5f6bf96d77c2e7e94fcfea3539aa241f6c2f11a398b1e9bbbd8c448c33571ebaf21dddf8aea3dffdb5256aaba21b95312fac37bb69440c73888ce47b7fbcba38348b6a30b86487472fb8be2df7dd387803b23eb35af27fc990c3d4876b037a50fd98a5cb0f467ec6b9a4ab110b4724a0491249273a3cfd62ba1253ef579bc36805c7e1ad567197ce9d3ac3673a43f72f90a5d7e0d481d5cd8128f5e1774b628d4b627d36f798bc13a5c133fe1827510ab683d176838ee7b8fadd0e3e7aae10a7cac5ced4bd58f3d19cb632bb96ae91f57fa84ee3bbd57d9bac591cc48f3ec73de20ef1de60c5ea3561320c1d80581fa90c9f1eb5f07604b67ce5c2c50c0664c3eddf0ed50a954e64093fef5d06f59f49606922b27c38fbd5e8f5f711164f7896217313a7c35666e78cd1425768bfd0883106184d34b3a496467259b1e8c6cb1bd47ee88100c4b5d9 s0 (by decide +kernel)
private def s1 : Term := ⟨0xd594546a09215384763fe3953de0752ea72359d8a3effca94b94722076f8afd86cd52954043367fd0ff733d83031b84a5e28209657695af62fd7b2,0x8438536c4334f1302696d46920b5cb6cf409f36204f46565593fecd4a95c937dcd87660f660c5726d0bf468b31f857dacb683e1e3e625cc6b35bbd,0x1651a31df1125e97b37954f9a498e383a92f349ef4e13d8b267d528893f5f41b27538d64a86f38b35728657dc3c0d416f103d8b725aa579a894bfb0,34998204913,6075⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 2195658091345408997307 s1 :=
  jump 2195658091345408997307 10402464217709159169825422125861353979386204871238162977568541423390851575902202 222000459984797130126921404480814795447441458164462334559679180622011 497496761085290763889 69 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0x12a527fec2030d477d76460b4cef93cb15c6e9220fd82aae5c8ca79d73a6220f2922bd199ffeb1e235ecb9526cf04b3ebd125,0x98c0cad3ea6fede95ae859e19548b415ced9103e08d0b712237d830e12cc2b071d3a7f289e245e62e916e69a617c8ba7998e,0x560c4a8645d6afc5844937e3a036bfbdbd89a34b23fff7c34b87677d08d0cee48797b10e41574f1ace6cea2712180d63805b0,-44423347283,12079⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 2195658091345408997307 s2 :=
  jump 2195658091345408997307 92162445737676046571677322710232908083538377753299484445677910547501427173035 1966851788084663307133726015661711005466565437140949270295569409806 1224874347132337337569 71 s1 s2 l1 (by decide +kernel)
private def s3 : Term := ⟨0x8fbc88f44a5baded3287b38a97ecba61efc74bbc0d155a489838a1786d4a681f0c152d34fd3ed189b37,0x1d634e3b9868bf2e5d94997e54fa69a8a0436abd3d12b095dc8f39b6b99d2c7d4f8869c382b3a99fc1d,0xcde9064d0ad44055bdf3cea6243f1963b480e24588a26005635562c1baa65d3c22b5bf9811a8ef36a30,58725527358,24087⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l3 : State 2195658091345408997307 s3 :=
  jump 2195658091345408997307 2936161349696921194501602737554351409789226623349129185045886249000793400232255 62661034595305317315401191149023181190975599329295668380423454891453 1973433783826023482089 71 s2 s3 l2 (by decide +kernel)
private def s4 : Term := ⟨0xb2fb2ce836cf18509d635b213c0e7b7fa47f246a311254c0a8d5c36c6bf975675,0x52f13cbd9c2422db0df3b51c7d1d6d89155b48bbf3e172554a18042a76924d34a,0x119f525627534be28cdac53590676380fad7bdac4424321a461a7986bbe9f9418c,-70249677923,48102⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l4 : State 2195658091345408997307 s4 :=
  jump 2195658091345408997307 33772714898332112894080069445640130264727383080301790096103691178167427177732136 720748284776725692447764855273036398919866092498446898853833966832218 3448687563475206460164 72 s3 s4 l3 (by decide +kernel)
private def s5 : Term := ⟨0xd9e42e2ba8126060804e72d49fe96eac98d01f36281af1d,0xa32ba6ce39315783220c18bdf6b1feec05fd8dc7c43f7d9,0x10dced9027b674dbf91a81bf8c5ba75cf3bcc8c2a4f2252c,-26506742226,96131⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l5 : State 2195658091345408997307 s5 :=
  jump 2195658091345408997307 1097315394635508189342268449030969829360212314014105624958418938794044747540489 23417963019067114182006621472075891814551119043913904455926822067885 4935017248285233593929 73 s4 s5 l4 (by decide +kernel)
private def s6 : Term := ⟨0xe75f5844fb214b10a67161d40d893,0x2f3e5537413544be92a10a832e1d38,0x7156f26fde706598836eb3c7e39b9b,24335133397,192192⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l6 : State 2195658091345408997307 s6 :=
  jump 2195658091345408997307 3981293557134391162570206579582485087276464923028711072661493891480325559712312 84965348836641912746697787276343329334762860862067624213983217019986 702607383435611435076 70 s5 s6 l5 (by decide +kernel)
private def s7 : Term := ⟨0x150383c2aad2f,0xc815406c9572,0x387cdb5532b73,860574,384314⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l7 : State 2195658091345408997307 s7 :=
  jump 2195658091345408997307 137308726698350412668830305714863690882975514099613168882462392371378298651621 2930324954645553609125369692381645776124747988243218314624899205065 592198717449784759609 70 s6 s7 l6 (by decide +kernel)
end C1724

namespace C1997
private def s0 : Term := ⟨0x1f359c62dd9ed2c640e7afe36fe04c48b82a556ab32d7ea0d82ce9da03047b9b0b0dd92442a702c65ccffb4a36d174859,0xd70728884602801777030e18ef37eac2b999a44ff360bdaf0bcadc0442cc14746a845efd933ce753011f1ef79b7de2dc,0x2203fe7d0e502924a41093ab271f5cae9d3b107fd63fcb76880acb7b9ef14a99c1def8278ed1b52a55b7630077c6822c0,29656214977,2510⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 630178151650382281947 s0 :=
  beginState 630178151650382281947 0x21f29a2e293d1d460dcbfc94c0baaabc914b0dd1f91035f00f1d55905108229cdd5a3d0794d1cfeb01d5d5ffb750f9cf1836242c0c7387cab9c484d5747554bd9cf26aa56d715d14fa9604a55ac21326142e9956f4698edd45fa9633bc22f859255cbe99c010fd6b4e1de83aea29094f71b69070efd744fe8555772b150fbad52da024b61d562df7d40ac08fb90b8056823d8047548e15787e5e40d242207359e059b3fdfa532483ec6f592214e5a5a26786857863e2ac5e8545d7c4781de2a57522e0bc217a60724524deb02683ebe99101be2330ca28fa03f388732704a6cf943460f9a8171f9a2fba72883d092c9d369f9576fc1e54d6b6d807c80b6013d7ece197c5f6e655673124953f7e15002064a88f9946b1f36a26722789bd8e87705f469e9c77e0237806ab7984a7a802eae78e7aad1328bdac9f8a49b97e319 0x5cee328f19a10931237ee1dfe0afac0f5368c07c92b5d4aeee2c2dc8781882b63b38504689c1a362816e760019c0afac92c02cda24f66d801cdc1873740765a8ff49cc861783d2467b9032bd03b821e6be3ab2284be7144771c5f2f1fed5d06de26ba589f7d7440c7c333294a5eb78b64540345839f03b142da5560cf994c39e758d758814f043f290ecb7852101f897ebeb7c0b2874d126f7ebab35f8d67dda7ac7b2cedb059da0c3a880b7847b225f47319a25f66a7fd1a58f3273cbd645ab6bb8a88aad3457fc2b85d9dd52107099bd7f340d76c36204180a736cc481c02f4505a26ae0adf248e0fed4e9edbe43839ebb1f756e4d55638dff1a1104af7419ad21b2ee2c504b9cbe65e64b249f75cc42a3a861b5fc8db1aff34ac95aaf12fa19a05c0cd88e4b31def0e5773b97eb25b4ba5bff0e3bce67a79c s0 (by decide +kernel)
private def s1 : Term := ⟨0x184050f7226df7600562c6df828276025a8b896c4adad0632630eb95479b7c5cccec36ca232df53,0x2c6184646cf26897bc1574781804867935dc391f39cfff85414512deb02d815a930112789dc9b31,0xb6a4f8a34256da5067c2b9c162829541ac447eaa2c2f2266774243a4093caf8a0212e57322082c0,23136292078,4950⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 630178151650382281947 s1 :=
  jump 630178151650382281947 476982450222532761656012294991346595846482043040544071650359729340574802858955 19000749358715662593759949188767213791057974329813595829542009365673 879491086762039110529 70 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0x4f1ad0a2f318875c76e7746c78910e06512cca891ca4b4f2fabebf05e2ee7,0x3bbecc733bc9d10d7eb2e52d2dded6023797c990d4e2728462cd7f7df5898e,0x64b4edc754fcf2aa774130cb186d4636bec57415fe15048cbf9ad9581289b0,-1058541371,9831⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 630178151650382281947 s2 :=
  jump 630178151650382281947 362167017377346454894321342439845527554368274112505825875566189993905312849408 14427039653073380178009089727041138145463942332779802634246106195918 535288011118525558084 69 s1 s2 l1 (by decide +kernel)
private def s3 : Term := ⟨0x42a8c534570b5fe32158fcb88db7778d8cebd05caba313,0x3d5466c7a36297ac111ebae90ca47645f902b469b596eb7,0x679ea9d7119200ecbf3c7ade2cfa907a5b3b562dc032530,9294866526,19602⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l3 : State 630178151650382281947 s3 :=
  jump 630178151650382281947 4278656126422354926663505752055777255162030424294219625172796328643945204083 170441643319068766077055190464229733880074364584881905354478069647 1120509834118559641 60 s2 s3 l2 (by decide +kernel)
private def s4 : Term := ⟨0x3846a074aa1647bdb2d00f6475bd0f,0x6a2a57aa498d80e950f631f2634973,0x161fe7ed4a699ca381588af6b5929cc,-23040407906,39137⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l4 : State 630178151650382281947 s4 :=
  jump 630178151650382281947 214922234427727027445170740367653489610737500667950730226457099315211785788986 8561496352897592333967693895541438724338266225569471268543547679246 86394543736155308676 67 s3 s4 l3 (by decide +kernel)
private def s5 : Term := ⟨0xa300c8abe7594,0xc4283b0257e3e,0xc4d051b9d9553,860574,78205⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l5 : State 630178151650382281947 s5 :=
  jump 630178151650382281947 686898053734609032606001578246753317840423273917506717740141591322690997847454 27362804958362280975777351778253194601467071024890969726287407911146 530860396474867304836 69 s4 s5 l4 (by decide +kernel)
end C1997

namespace C2399
private def s0 : Term := ⟨0x397bc12296db7b18c3817e74a9d017d873fc799902534cd42fd13402d756689bcb6ff48afbb497f7f79a776629f17b8ab6bd658214bc8,0x44f7efd70b36ec8abec643560a3eab69863e0acca8ca2287431d072a43d534fcf479d55adcfa891b29af548ce07e611bdc9156bebd73d,0x470f3ccb4e393b468269a98ca14801787abc7f8e1831dac21a915b0d300a514fbabd413c9f0b54498fc0713766a23f96f953b734b3c10,-1353071139,2934⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 4351746938533829835 s0 :=
  beginState 4351746938533829835 0x28abc1704bac7bb7d3e23777c138e7eb2239153baba42804b9d5c3a324dd12a84e36f041fffaed76edfafa967b51a4d3525d511636e40cb49d4435d9be6a0a47f08e823aa3d38a359a0846006a1cc5d019ca0c27b3312f323fbdf4d3101b5773ba423af3bde9b7bcd86be53b55e02c1d033e7cee8a9cf5f4a06a1411b9cec7d9f82ff55a1a911d177a8ee56031269d0e0cc4da46239f0be3f14690c5fdb4aa07c1afe1209ac5463c5a1976ffac56eaf7adf36c821aaca604726d5785d2965f9a2fcc1000a3a788e3366e290117c842bb058f683ae7a24829e509473fd00a52f111a659ec5c60cc5946a2ee9358fcf26ce534f962d022b6ff4e683490c328b5f2095489776d377ed955864e2c9f8df0476f30a040da51a4e1462364bb96de3b8ee8bda7244de0471a0e03797a42ee389952df6dbf83f44a77f8c3d30556b6a16a98c92006042a121b80e0d8711222619e75e25f7f2cf41384a0383ae83131edc557907d3ae418a91322ab5abed63a28c95756f8 0x53bc6867b467e6115758c92850cf89519b4bc21ef04cb36e62df74a18c5476714d99240f1822600538429c3a6d3d1a6ef9771f4247c95e0fd7c3d10ef6965166f7f645f328f6034c528e82086dbe14401460ba6e68641f96b6a7fc3df3a8f9aa523a8b81af91ed7e679c390b024c3e2f7ff1a787e29942143273139baca5c75a7b295280a1fcd901bcc3de496e78513c373b888ffa94e1031ce9a33dc77c692398abc2d5d7f1fe7be52d53f79ac24253af1ff9190b1b091f2c38247d76161e2bc252fca7085a03249dee4cf6bd3e10880b968d28152e4fe344b1bedb5c1db5960be0e1bbfa10b3b58851519a82379b9fa46619db4f3c439174a200a6dc01303128b670688304a35eba32610ac753f75773a25c1d4688d2cdd1cbee34ebf04b51e3c50718652af49df601b5cce1d5ed4c2196f63ee05b8b922b399468db717423a0aea92ba78c30e27a1bb7275afecb3c028c2a9db4315a48742c4ec1357da85f65ef781040465744b1a9020b68de5d s0 (by decide +kernel)
private def s1 : Term := ⟨0x12707e5c87ca4e8c5abfe6ba81474863a94b98d765375d46ecf33d1ab657d8101a1cd895051fee942e09913231847b,0x2b752479e10a6d42bf66a1f6e5cba776734184066112032ddfbbbe7a4d1c86eea5134e6bb813ae8a54446a0b044625,0x2cbfad0e32998e56dc1814d30f4bfeeed6c077f31e8ea6854f62fc4057ea95fcf853114894511e5a871fed048ef390,-1680985946,5807⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 4351746938533829835 s1 :=
  jump 4351746938533829835 833104687139472071641390445131800108285001343732335359429296354356578452913 399362940735188778884297330082781616237891224259723083051858941471 1830801507194757321 61 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0xe5ebb771a39f6e923d858749f167eb5375cd2c29bce20b15e7df8c03df2a302ed9dca482480a68,0x4887a696580b912f5312aa5faef9f52cf3393fbb77b8fc7c8441dcd2dcd433bfd63c76788dbaeb,0x124209e3309ceedf31525b223440e7014a1314f7891f50d33667ad8b6cc8962f2b5beaba74b3f44,-276908051,11552⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 4351746938533829835 s2 :=
  jump 4351746938533829835 6153014703625500516049452550975442999032283066242237182199607956680555806818 2949552540466448856075878948590113821884135160613437832704489285052 2825713750649514916 62 s1 s2 l1 (by decide +kernel)
private def s3 : Term := ⟨0x894f8e803b722f2104e7fe92757a2697843ce76728128cbb620398a10b76d2e9,0x2b3d2c436caef49d27c381aba7329f96e0591d11c4ad2a1b9ee4e3e5b1398db8,0x112863d319c6a50cd1df89676d56facfdd33ed8eeba88468931bcdfd67c01d8a4,1853544729,23047⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l3 : State 4351746938533829835 s3 :=
  jump 4351746938533829835 230873013952017867807421950588168377645090637794853510049013695003356513063 110672916875377443211552173599439613404127030691574200714533165348 76678068708618601 57 s2 s3 l2 (by decide +kernel)
private def s4 : Term := ⟨0x1a0fe0572e988535cb8d135aa9066a7a12e65573579989c3b,0x1cfd2b4bd3214ba7c527afc1372fded11d037eb86ff3233ff,0x5c1fd6565b391f1b3e41b48b1cc381d4d98aa9d4a7fb4a4e4,-3023589026,46032⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l4 : State 4351746938533829835 s4 :=
  jump 4351746938533829835 9656853285437462287405692484189409072335775177965268854099842496543036862403 4629177324115730666430971226549090277072811966958498197038452571935 3435628062403683441 62 s3 s4 l3 (by decide +kernel)
private def s5 : Term := ⟨0xab5cdcddd4b4e0b6fe6b6d2a021a2c5d1,0x78d61239e8d8c0a48f1cf2dad245d1391,0xb9e309a7f0234fadc92166cb189469a99,870597289,92001⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l5 : State 4351746938533829835 s5 :=
  jump 4351746938533829835 81687200565611473488065585092039412475225503294750657104909199214362960110058 39158152801085256037476874249076225474311088077593497252341468561320 9142090598147628676 63 s4 s5 l4 (by decide +kernel)
private def s6 : Term := ⟨0x5b34560353100b9810,0x32a7c37ba5b81d7f42,0x11ac1de59b03dbd8289,860574,183942⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l6 : State 4351746938533829835 s6 :=
  jump 4351746938533829835 104855593492804103141217208876795515517551615850108176769181124720132369423 50264317097533389316377616238646131200056818826396667968852054365 757939639614149521 60 s5 s6 l5 (by decide +kernel)
end C2399

namespace C2556
private def s0 : Term := ⟨0xe51e5067939fa25a6ef9a275530e01c8f3ad1f9d046e6b04ed17b39c4666a4b6ec9b6c13d288e1b60c5306bf00854181fe90d44a9b5d0b8a154f72fef20c5a6d4d7b7f1b235bf7f3d6dea5952b4b65c3ec4c8a934814362dd68b21c8,0xc365bad30613543d6a36fad8ec27b9295a9e8be3d16baeb5945cdf998826ee043e92960bea7f5de6a7829ae90bf309c0952c884db3b858b2ca01ba862cb84b20053bd2b6c82fb2d4ec5603e50633ff6f08af1934ac7cb39ed1eb29f5,0x14ddabd8a64e999928f6f5d5761e4c21d6c777c552eff92968c83c3d93a6021df96c4d6900ffc1aeb39950ce407840dec29ad34c63f6ed6903c3558183a92059dc639cece6aa2af103ea78851b5ab68edcbb8224dd1b630de5469cc00,-38544564731,2220⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 1932089361298064626515 s0 :=
  beginState 1932089361298064626515 0xecceedc163b876ea9d168da601d5bce2a95d477f97c41d38986c5e5e0010acfc6d780186db5e30218a9b4d3c21e59527a78a7d238b50d242bc8be928ce12b4bc450e555f2e6a116d8bc37fe20410881652636954329ce110235b42e4a92a5786c707a95a912100110be3ade89a710c4b76ca67e97875b909154c33c3d0ed8a89957a70258508287776f5911a16e97e33b572f7219f4b3e421115ac88b4025c9acc73b94f656a6ff6d49ba01e6c233f60858ca4b8b18dc3a398c2ec85a82e70c13f5fcfb314c363c76b554badad143739dc80cc01083d8c94d3712a2f782119587e5d4f90d5e4167892a0fb4404653a3905fb35839727baa4a8e4cda7c655aa85e340cd003c598ea197b72a39c440bcebbe4ec8dacebff95595c8 0x172390ae72cdb7853e1c32bda4f06dc938238ac0e0b2bff68b485fae302610357bc83f9e07909010fcee7a27faf74754df417f927bb2fb825944d7f14df45cc46de7e4d4d0798c1490028543f9a79d3f00b2a7ddc5ed295e69ca4ec0cc063aef5820325adca5c8835fb8d01c5ba0d0d8491d25fde89fb1b395354ccaadb4d06e71b106d78d130d6ef879a8ee87b52e001063276dd9f3e1a5541e58c0af962acd1ed3aa48ba60af6b201bc6ca9a8aec47e60607d870e97760459af40ecf2e91d019f726a50394d50fd0ad3f3fb505088bd7331fb25f566e604d681bad92d7b6b62df5998d819ec9fdfa8fb61f44f82f1ab1b6055fac6ffb6d5c8f4c19a7352e9eecc55f2249049d117be0d06d2f60df481edc0e34a9f5 s0 (by decide +kernel)
private def s1 : Term := ⟨0x38b39c6ca7f3cf76ee392273018e7debc4115a5da26168825c6d0ac78712cf83d2c1ff31917ac9f9a14e65fe94fcf5ae58ba6bd5951b110153fe8a43682b090fa025735fc7c7c0ff6691e4b48ffd61173553147,0x1a77176caf57a2054429d13e0d276565c5b6c8cf6b7a2287a36b7aa503f3d9d310d6339fc64c8bb4a8d5b7da0e20d5ea1675d9a40df336c44e04b5c374d7a99164caafaa683db82c9d977c69943c08ba1f43533,0x4252f072cc67479ed049b3c8a99e10d3304821d0dd1e95d1fc2378bb7ae1243e10f13c88a8cc434b8b6dea2baa55d8ac9aae29e1285e33c87c7b9dd523c183fd313ccdf664f0a84a719e9937ef81819be31ac00,-54167045786,4369⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 1932089361298064626515 s1 :=
  jump 1932089361298064626515 3696250136869377127876543155914975547962430823924759701198932399648639682003917 84090657659512527163849990270828894638843418234083280125291546220497 1485683470302249102361 71 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0x25b433ab477f9be146402af1f762bf33a9e97f30949f2b09daad705312a8f35ea3696603548aacf9a6430835438e5046f91024ba5049af9375eefec6e9529e0dee135a7d5841e4ce8c6b9,0x5002905066a1ede64530a08ed7edf41e33ecde9f808ad34469ecff14e2054538658b12e23328d19d22cd3bea458d58462e23c4aac9844abe582d2b93263f8f224ae703539b0da20236b12,0x6abf809ff1f8abca4efd9c6d6b8bf028e86650abce9ed555b61c4975d19dfbbfc53320015a1f1a549a7785fc81572fa2f29fa87cb2729e38ffce247d340546107c96c3dce5a6fc1a37300,1154689189,8666⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 1932089361298064626515 s2 :=
  jump 1932089361298064626515 199817476151320591023517293664627554215958346321029224441084607814795218506048 4545899860462367588142170347951053549567086897264571299355950675518 2934068849182620357796 72 s1 s2 l1 (by decide +kernel)
private def s3 : Term := ⟨0x3e9fd3ec97be06c43268dd853ddd8e778daae47034e9cb5b3247cf6255b3b4355f1d7c13f997b97484a23902af7d2acca1884e953f9b156bfedf89f68512f2fef5426b,0xdee97b8831e0a046aed3bdbc2a028adf8c27c1c53520fb57e06d205ad93e488f96dd82e6b15685e18853a803ec8c9a23f360ed4d6361c062b3571ee9d67bb5dbcf678,0x5c4e503d82754ad17821232c21bbf04b4591706c74dc0e4c967f6565b7658bfd27899014cf0e8fcc999415514a2f7e58495183a2cc25982a32d60944b9f85eb97aab00,48478235641,17271⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l3 : State 1932089361298064626515 s3 :=
  jump 1932089361298064626515 5543959271831385578306984856577290584341963905997804860012532314339967897439 126126523893945115100609576150784287741616778546733917927585231852 1333307123193477721 61 s2 s3 l2 (by decide +kernel)
private def s4 : Term := ⟨0x735e450565a57ebba49229b0c3763e1249ab603439e29bb78f340e22c207bc25ab404426fd51b454b35a53df13d662612a51438013fc92333821,0x4adf4d1a367f842ff0cf47d77fd9dd50f30fca642a66dce8b57575305fed2e69db9f1b9284a8b7af1075640d0c88991f58ad515700148513b42b,0xb97ab77cb0eb5f0f5d86747c3a88a03484d19a3f93f09d082d9f151938efa4b913a97cd53e0551d5e44be3cfc214b56af9c6c6d0154e99659b00,45483897286,34471⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l4 : State 1932089361298064626515 s4 :=
  jump 1932089361298064626515 11519258749073239662747551660691489609803305450828038232958048563514769757915721 262066150312027474739753052881527290132240805076385773147823343514115 2350139330864322680881 71 s3 s4 l3 (by decide +kernel)
private def s5 : Term := ⟨0x7c9f2676c39ca8622f87fca0d257b21730aa675996e3c50a27d86cbbd9bd6d2d393c30fed27985cffc11a479d40c4c8637,0x96c630e708d4d008405b1b5577e3df321497db01d3fa13d0b5a952e22f233154af9b2d0fc9692fa0356744ae1a74fffdbb,0x1a763ad372451a27bdf546edad2626ea1658e4d2cc246ac045106fab976cb9c116ff65c698ea33c5fba61ab7c3207d2f0c0,-69069570506,68871⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l5 : State 1932089361298064626515 s5 :=
  jump 1932089361298064626515 63955566674615688951441135579626691930183787471089105186055380540096128033422 1455005874469932540846866781962013478005615250531159896053362038682 2068784912323398165796 71 s4 s5 l4 (by decide +kernel)
private def s6 : Term := ⟨0x12e1f49c33dff0b955f1bf077d314e10e9170669c081a8a06708dd1811bc8b4416aa77bd2773dacd,0x129e3a9b09642f3ffb98a9bcb254c302e88ca1bd8a663fe57ca26a51446a500bc10358fc6a20f116f,0x1a31bb07f0f9732a2263d45e73ffe5d67bc8883b2def2babc63041ea5e46dd33445819b1473c2bfb0,-18678249834,137669⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l6 : State 1932089361298064626515 s6 :=
  jump 1932089361298064626515 44266940097037962284242294410861230779361900094780679519253852072742571527145194 1007084468716981694198084647573063844437856321945567828168409878548738 4770605569883305096036 73 s5 s6 l5 (by decide +kernel)
private def s7 : Term := ⟨0x5b7b8a7295db93fd7ac9ef62aace6629c6244d49b7bd2b31349da1c837e7573,0x13faca64e1fed725a67e00cd7f8c87d4347f56addcfe2b3676ec9eed2989ff96,0x162902373cfc45d2c65dc6b3bf7b6c1be7d10fed3384f2e32677ed7fb843a24c,-4704797171,275269⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l7 : State 1932089361298064626515 s7 :=
  jump 1932089361298064626515 107501276772814781082884226767044925817303932994219795422469341546219510014368 2445682172018742742345062462815855328911396862909084048168421579830 348877016861321027556 69 s6 s7 l6 (by decide +kernel)
private def s8 : Term := ⟨0x9a9657b684bc569056da950d37319358b7045672e7e034d,0x4e415df3ddeb925f009682d820ba943d04060d812d8af04,0x1277b73c2d87261b58524c6e8a20e09d23c8c8f31d5ed36c,-48615235071,550473⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l8 : State 1932089361298064626515 s8 :=
  jump 1932089361298064626515 53632397979399047545388483091091881618183943219478363041550410855391939502693 1220151085814827889114385934743031484677611236927380908729904132868 22135116420249603241 65 s7 s8 l7 (by decide +kernel)
private def s9 : Term := ⟨0x5255082d407377d1f4d7ee92d911d,0xf94c54fba8de3e50828804d694775,0x24e66608e0f87e5ece01f91cc0236c,13025284606,1100874⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l9 : State 1932089361298064626515 s9 :=
  jump 1932089361298064626515 23736257443824390482293707556190473287459792605200479299231880633748263896001069 540006066937138638757773912821703060679182491771272236773698381776381 2363441081008588375041 72 s8 s9 l8 (by decide +kernel)
private def s10 : Term := ⟨0x28a57a9d408fb,0x3fe4c6da7ebc0,0x40318e21a6edb,860574,2201680⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l10 : State 1932089361298064626515 s10 :=
  jump 1932089361298064626515 46592198461427407137438676713141181341462811305434064632434621257115708030302 1059984704861552129302035616762648945668148912088761389692593534546 169658039067300575236 68 s9 s10 l9 (by decide +kernel)
end C2556

namespace C2948
private def s0 : Term := ⟨0x8dcb1ff93abc81710516c611b676ebf268496aad529db1f6ba997039875dd629444f401af580adadf6dab88eaf8b3a3db64c592408dc77c,0x1ee48112c47e37e616eea513f1f1982c3b374e1be36e242cfbd89eadfa0ea25ba780b88af8f7eccd39e1436c2ded5014473597abe4520127,0x4241affe569acd848c09bc331820ad4cba8120f6c3f9a6eed3f77081fdb4433fe06b4690e429e9db8ccc43244e921ae1331d9887485c7f10,-488591619,2930⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 18002471121416021955 s0 :=
  beginState 18002471121416021955 0x48569e7d528bf38486c54e0a3e0e83b02705e639e92f6a74764f9d69073b0da92408f9d12d141a683c7b81680e825b27fdba3e363b5303f5c10a8812ff1ce7ac0eacfdbfbf0b7a5ad9475b31ba7bf238004527cd5cbb31828fbc9ad5a57031f53cabc875a1d35ff413de3d5abd2af08d6b9902c66b615c5b09b00a4ea55e4d311477e810fe1f63416c87db36792ef1f0eefece16004d49e2c9611a8caa00566d230ef352b3d51178ffe74a767cad06882544a5999dc96e92a59d7f96c06a11352f9a4bf2480bd5be726a34176c05ed5bad64bc5c73f010922e7e9fe924f0694efb650fd881c851ac3b549c7dd713f7e6d27f4d673de6638f0be8ea0abb8047cd56e6d255ef985910127e2c639d555c08a7b832d0689fd108a83d85f30d5660148cc60821ae236540aa7bb15545556910e02db471f6a64488256e4a7e1542132584aaf6ff019141c55bd852facd586d8c2b1cc6d6c26ab9b80e881da1e7b3d47b76f2a29d7577f3069f5355a70480392dda94c 0x4939bb5621d9bafc8b8422bf16df2186d953fad208d979c4f8d56fd815b006b4e144acebc87279be692676d34dffa13578698a11d2fd1b111fc6e6450c862afe395bedc381ea6f9986220ac9c3552a2e2cab087901cfa8cd273d82808a23716faeddde3d1ec4af94ff9e99011680b8c68001dc24aaf5edea3709c19a720f28f5e8070a32de9ed5b7dcc408ec9cfbd207f09d6d8609c7837ac8ac390e3047dcdab0eb1935ddc85409c387cbcff20bd2295b821550502f786df64bea2567d9729153582f962a50a3bab892b1e310cf474748133e816eb3566ce6189985ff7c08823eecf2ffb34c6ec16185e2b30ef46a718d753e2c1edbab8b530563cb81ebe16b510959cdc87ec36c103eb1c9d86351e416f79e4ce0cf25e7f88a6740c978e2d71d59b0bbfa6004fc54638269498234402099d9dfa323cb1abf61eb962d7a1d20090be569c4ba3fcb7c12d6a98a5c5e0c4a53be66fe35c3fbc0b96c24d1e7d92f7e7f0b27d6bcd1cb72cd1c9b97d27 s0 (by decide +kernel)
private def s1 : Term := ⟨0x19425bce89dadc0ccca50e6cb07fbc5799849158d601d4246fcda2d9d09c557b30d2fc32a1d7c273c1b2073745fef3816,0x3cfc5d3874ec917699e31480dbc29cb306124f3b4cd2a689c0850e7527effe259f1d1b8560576549bb7ed7d4b18fc845b,0x13ffd83e67d046cdbc3fa717054f69d8666ddb93a81634b5add26153a23580a97f1ed19aa5bc4472dd37c2be8f97d8ca90,-2794452359,5802⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 18002471121416021955 s1 :=
  jump 18002471121416021955 327821428121071789187219941485022859911075277085926921325791804731725428586 77262948292727176506477429042652837227515228440440767370306324177 238721770157041161 58 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0xfe77166919ba91aedd6b4e996b036e550e28be9a76d1841548c5775ca17e85656a0a833871c92f07d,0x2a1e72a3d9db45444bf4868b4e2653e3bc352ed3d133a5e36f02ac37c37b079f9236431b740101bc7f,0x2f3e5d93d21a13b19fcc5ffbc424c5f77a83cdcb8ae7cd5635ac5cff0ab483fb3cbe8f351d20b98f90,-3207602906,11541⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 18002471121416021955 s2 :=
  jump 18002471121416021955 15055453417682490166566973130277014949477901983717053625661166517766553495087 3548360842673037506043291448277158861161441230939245187909573492669 7808963986720664881 63 s1 s2 l1 (by decide +kernel)
private def s3 : Term := ⟨0x441f1c09a7e5e7bb54543f91932a5b6be13448f004d5b190a6116e600dd4c627d2,0x3b955173ee42cb8726ba9288f85f754ac4ac6ec2adcc9d0add963847ed49c4e5b7,0x54b41c591c1380a7e9c33084e725de5c3b70f33d7d357349841383d8cba3236844,6318617881,23018⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l3 : State 18002471121416021955 s3 :=
  jump 18002471121416021955 16800523013226437481926474232096193973467025904677661367327843830227846006194 3959649460078263621618177797863592659239095091106874035851523341608 10288716402579644836 64 s2 s3 l2 (by decide +kernel)
private def s4 : Term := ⟨0x2075fc285cc5202d825e760c5fb0a2b55c0bbde17989a73fd1,0x92063240acbf4560e69ab85b8197968df3c24d2d8296187ed,0x2722d5593c25d04dda0936152e3c93e7c4b9262cb94cf89e84,3957679246,45970⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l4 : State 18002471121416021955 s4 :=
  jump 18002471121416021955 257773674355369849554841542588183263754972600298048846838390204842832224725799 60753667589995608352559383991099960044747943049155436203465302390207 39924931926092930161 66 s3 s4 l3 (by decide +kernel)
private def s5 : Term := ⟨0x1750ba57341f5256afd109778d3ca356ac,0x254d22ba64b744fc595dbaf3ce855b9b0a,0x2e1748f3e4425692214eff8f95e7bd42f1,-2126777199,91876⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l5 : State 18002471121416021955 s5 :=
  jump 18002471121416021955 4309396060055592475533898058813239499482815736869119907600200269177775547396 1015664677166829741147154218064409163034591712136478150883512648450 15663225014219128516 64 s4 s5 l4 (by decide +kernel)
private def s6 : Term := ⟨0x185a66eeee0308b7db,0x67fc1b922fea946b00,0xbbf8a4983dc2ad8ed1,-276632330,183690⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l6 : State 18002471121416021955 s6 :=
  jump 18002471121416021955 4809682807274036275843956503309843175360677516214405302810207511683490577365 1133575300958022685235489930814952148724918925594030384232170928289 4523181254186285601 62 s5 s6 l5 (by decide +kernel)
end C2948

namespace C3000
private def s0 : Term := ⟨0x95fe95a76f9fcba35c1c8b2ed95ac377f16e0fc7bb9b214321723d05605d668afb2286f6ab732b5b8cd8c88a04c2df7,0x22e0f8427cdd918ff8998d9b7c224f72974653e6727e3a8063daceea2458af9c457f82f46bdfd028bcd8698ff75adef,0xc3b2e7c23d187f57b7683ea250cdd3e1bd518cef7dd06943095e7d1c71cec4c3c93e5c2267139a779411e46e441ede4,-4940496226,3766⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 13081168021008871355 s0 :=
  beginState 13081168021008871355 0x3e243236f294ec570509b631e5ce2ee8b602bfa6f695eca41cc1633ae7727d431f093f5250f12ffe7f8afa2f8eb5ea1223f2a3a59939afe46002a6d8927bee507b4705bdcd85b64ec52bbc4e9515c820b9edc4d50b061f3f3aa0bf6b64bfb94d2a2e1a8444a7f18709eb875c30e2e277d93c63258b85dba916d7504606756d93c8ab8eecda9460bf0a4b17b538a05379ea3ec883b7d371f894b50893a367f54297566e2a67029c5d8cd752dcd14ca8ef5b26fdef1d32b2d0c3a7c6101044403b7f3efa5cc7029fe0797380b47cbd370286ca2c89f30a84dbd69602f9fd698f4fe40ee9ed9174d796bc72ddeed8c262611dae1b39b60db3b3039dad79fe3bbb2de316e808d68f57d92bdda696365ef7de853e1710fa2f13ed47081a9ea3e8ae994a2c77179da80650f4ca440513ec6b3fc76d116faa5716a511af426c1a9fb787935a2d4f941ae8c78d47a74734c04121b491453c63f686efa9088029948a37124c261dae90c88de2257c001d5ab655933ce0d58d1e0705e83d0a568243fdead0bf87daed1e5d0b08a6053551f2b571afa839d3895d79a689ba5f550d8f476d5f5be820a82f80fb1d44f23a661cfc6cbe0e2330201911bf57eeef341d6f93379e98e5f509a5f8a8a077a7e638bb622d37c3b7aa75283db5dd59405f 0x49cb1cd30fe5952fa80ea6d01d67ac56868dc6f35e241cd3e090d5a3a797d3ab60d273007b3acdc68381cf2ebb026e4063bef25e98af343e3f5cc397cefd100d5659080b7c5578680025de71037f993e330da5fa3a500b83c862146db09ff39c7651d560a9e01eae7e4f59dfbcd4c73d99127122c7b740fc826a7849fbac4f67173d0651b4514ef4449377cb2fa841ee52113e2b2423ae54f2631c6eda0f094ed3f06e3f7ff74fc096931c80e7f814d63e3bbf4ab5527434fb74e89999770dfef0abfc78d076125659c074c8caca0143324b578d232f35446aa01531785fbed4b07326cfb43812ee2d813af1fafaeffd171fa7e2125c0a2aed00e80c2015fc12666111e4019b09fa9fadf3fdcdaff0a399e8b092b5b9bd0ac01babd62b951503a3a515977546e46804887c161a0103b091ee7f6485b004b4051b0c72966f5408d52b0245bce00905cf109f06cb3e9eb61378a72ae015ed785697f6aef3b2086d5bd07d4faab3f741c0d174dbdf304d6959f9ef9e11df9304a8cb16133d2f702fbe911cd86cf6a3166310c2aa52e0b40dcc8c0144e4137f744a3a00887266d1859b3b03fbc2082f27f9ee548293b52814813f30009a901dbdf51081e20698aa9f98212c75fe06243c00527fc6fd1e32c403d137db9cf5ab s0 (by decide +kernel)
private def s1 : Term := ⟨0xf04fcab0ef085902738f3d80e6a0302f379f76514871c3ba4c9c9a3385fe24b53fb21b0d3074e7,0x427aa239a2df8990f536e89447720fbf6ce68e1f243d9deefa4fb06d560f1e85f8b2bfbd3cfa311,0x93e648d88ca71c97e532cb0755b4c2ea5e03cf159fa99a6a9d6a97b012c55e38f3f9a9ef7a32c19,-5750379491,7467⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 13081168021008871355 s1 :=
  jump 13081168021008871355 9063871463662608345384206379120069730894651382666177958112572132911442889752 2506054295675026251802355080636333238155366025748120233419134742022 24408502959120243076 65 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0x26331261c5635171e96e56ccf4654ff58af60ae83f720ac4b50caf3c699613d,0x265509df5134d099e52dea90af53702c9d544e928c603e31bb0a5b95d4fc979,0x5281ed275a583a94ad44b267c9ea9d699085ac722f7e92832ffc535297b5a51,-2997931595,14869⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 13081168021008871355 s2 :=
  jump 13081168021008871355 19227156222015778391977361301256755072913564110252517826497004686003009937085 5316083490037348614272902572513981874932187609625049191971288612802 33066864290513419081 65 s1 s2 l1 (by decide +kernel)
private def s3 : Term := ⟨0x5307fc064b3ab60a1aad82f579d2d9961e280e0b316e7c9,0x1ea81141e95648ab7c62a1c86d883b21599aa170f57e99e,0xa9581124319464533cd9d87821d808968f02e8d3e58e919,1112955749,29675⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l3 : State 13081168021008871355 s3 :=
  jump 13081168021008871355 74304744197178684364768274012546956648624124278620834303664026633406984827860 20544391448058726357184172757382999715803320701112388945024639732765 8987593848299244025 63 s2 s3 l2 (by decide +kernel)
private def s4 : Term := ⟨0x337b3da209b2ff64ddb9a739a744f250,0x1350d35e118f2cecd7bde0e51a6e3aa8,0x9d9ef2f830386ed85adbfbfdb7534541,-4961943379,59289⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l4 : State 13081168021008871355 s4 :=
  jump 13081168021008871355 5935673526737636193121172247701022538754022309906315648130749152484740201 1641144206318490477197686646727466462291455881153261936930839906 1238670499232151001 61 s3 s4 l3 (by decide +kernel)
private def s5 : Term := ⟨0x6597c4ed5e49c492,0x72c70d48c7d4cbba,0x761835461ce2f699,131712526,118513⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l5 : State 13081168021008871355 s5 :=
  jump 13081168021008871355 9675573644092154150253439624869154609927923264561022344107897427136829280989 2675182783770309967059991642574243325467270530761107789680103209689 24620882096401937641 65 s4 s5 l4 (by decide +kernel)
end C3000

namespace C3133
private def s0 : Term := ⟨0x9ac2bf22fab1aab15f0704a30f00bff0a21e2e6d9f7569d6ff5ab28f,0x536e057a9d1aa6d8523a1a64553232c67db75e8d8ad605eaa92f9341,0x232f6c8310662473632c8a3494dd071360ee49069fe9bdeeab157d814,-27631490,2813⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 769788673940715 s0 :=
  beginState 769788673940715 0x66a39ab7b40141fd60d6bc5f9eb695eb00ff864f259a2a514d2c9c7b20932cf5f11355b529cb9c41dbebede9320e30bbf413a8e61b912ad32319ea47c1d22dd319d56918500030bfbaf23a7c33874661e487740d55bdc8ef7ddc97934d13553766ccfed1f74542e2aaf3329043a49754b0c54bdfeb2c97b2db22db0995382525e71376229aa10c69cfe7b9d7807888b76301e01b14fb215a264d05e8c0156e8e4b6d191879cadb581cab0fbbbe18d5857b0fb8b4000ce4e32e1fe026a999a90d2ec7f816558a5864e0937ea42a0b9185126ed1b1295c6fc084fa47ca4bc1fd45f6d71918b04b22e7ef64a43ad765790ae4c1d565409d8ee9e9e701bf49ae6f0594eca8f2403718ff53f84d5d39aec28dc85243a38425d055112bc4f796b6bc5df7fe009080df0902bfabcd100bf95849413cec90b6856bd67c0461066fb51739d66bd25fbab1976d9164df1f5c4e8b4454f92f4f32016254711c47a8faa53f3a5dc433 0x3e10a5063c49aa53d2d081f6727c24a3119d421c989f6da93b7fd4e6a044d0bcc439703481892c9c1e33bfa887e89fb06182b2effcd63d645ca26d217e4d9d94583398fafb6167b50c045fb30cb0e70db494a8b1a875c2b0e0e8abb0a2031a3687097dfe8ec25a5d33acb1d0a0cda9cd8a5af5ca43f07f93a733418574a82bd8d978f0b808310ed9846fc8830fe6287f04b06ccd803524129616b13919b66aa7cff4470fcc70c502a0e5f94bddf5ab8e8bf8872ee5a8b6679932b159fc913a6a10a2188051f931450d0b5806d77f9bf333b63944c917b21189ebc9df10690e8b532c8a6907db64e10218a780943b493e5b0a3db15841a42e1dd32fd3218fc14cefd616aa0f0673f0e4c8dc9ce682e5c64a99886b503090d5af70d40a9b3b900e43615f503e43130d646015efb7f8a2c7b31bfa716e7b495811887b35709ad16408673341a196abdaf1e24ff1ba9f584fcbea3c698fc9d3e364c787ee76dcdd21 s0 (by decide +kernel)
private def s1 : Term := ⟨0x185172be226624a4da2793fb30e87f44fc59c2fd4691,0x92c67e1f6f8209a84d94fe6630705dc5e15e7a1069d5,0xcf8b764305143855ef8de120a82340216e70bcadc885,12061729,5576⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 769788673940715 s1 :=
  jump 769788673940715 1429496513545590618347902249572548690832228462230615052141679060078987870 51522549126063064936381612952953494566514577596685238438174745760 763499239620100 50 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0x2be5680fb574d3ada18d5dafe57b7a09,0xd1707c47a226e48d1de38145072e3ed9,0x1918b1a49a19dda6ce19748601d086b45,22266685,11104⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 769788673940715 s2 :=
  jump 769788673940715 391823173036278537909279111014677008144276972657636794161760299057622800 14122265070391671896930809371565011654439590070949211421369343709 145485306469441 48 s1 s2 l1 (by decide +kernel)
private def s3 : Term := ⟨0xc58caa0840eb017c991c,0x8d4ec807a6ad1899adb3,0xe3f6179b407dd19be1dd,-3236090,22159⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l3 : State 769788673940715 s3 :=
  jump 769788673940715 1529917597429777738108407200937651692660468543015407059089908876567504375 55141970494837546500333710858001332126359539989593434901071766185 495805260889225 49 s2 s3 l2 (by decide +kernel)
end C3133

namespace C3136
private def s0 : Term := ⟨0x3472ff8eabf5351dc255b617202f9a9c4cb47da9103c2984b0b1,0x41c627949cda4df82ccb927b843cd0279fd1f19019138ea8dc61,0x57c668005f20177ac911f4d515c3305e65b13c739672e373d690,-5150834,2536⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 2324925699045235 s0 :=
  beginState 2324925699045235 0x35e4e6eaf9f021c5111ea73ca8d3b0fb0d0e52ebd1f820bed048a587b11a6820a835957fcd3e88feb6702717b2b019121cc0769d0a6a822fe2e38ee22b6bc5bcfeefffbbaad600c967cbfbda3fcd3dafafced8815b30cdaaa7f9c38f1e4cd42985dd47870bac28b413a26698f3d2dfa03dddc00ed3465123eaa2c7e1ee9726eea917632a2b6e5586d1ea7bb4fa1f55130a0d524caf29c3961fe41a47aa97f162b5e4f69a059a6d88d22194dcbe457833234fec7626be12d942454ccb9fe4e55c06e19f0d267a005cf0b058ca2622cdcc10bbdf86202a4b94f2f771f171f8d77a44e65143e7b451e60795af5384b9bb994d4cf07918c6c43e8f390a0ba71cd7403fb6048d74600db6620d1900e94842687e1b09d7a1e479e68dc2a75349ea036c4db4b854c034424996b25f1b6641656e72f7790bf960513c14baac05d3eb23f11 0x12c09d9b9c65f32f54d2d0891e8c6ce3e748f9bbb48b378f49c08cac2b92f6a1924598f5589538502ef01796949e662aee01cf1a8228d45720eb65a06aeb350b7ffe05f89cece3b8fa1db9999140d1c5aa0def9894bef360853e5a06319b1a373873ac3dab004882600bf5eb2d11490a74facf22958a1e4ec2469901801bd81aa89a8c245e8ef3261125b191b41cb35a2c447edbc1c124013b14c6683bd8ff945bd32781526e19303b4bc3c2989a54614b88586b80670d33929680b485a0c58137b40574aa7874dd44409ea326e991eedf5bded09e0656cf29f9121a1d406c57be305079e74dadf2b80b9adf93411d48856010369b6e7d25b1e743073eb94e1794d64c044f2f83c6848b296a5cfc35b034df37d85023fcec340a1af85d25738796351cbb40be0c3d4eb04863bb5f8b44a817be4311e426a30d31a2fe731 s0 (by decide +kernel)
private def s1 : Term := ⟨0x173dc4e8c59bb76832d7c3eaeaa97e574f91a7bc9,0x35bec6674d1248870c2ca597046b8812b734d22b3,0x3a33a28792cc9de30a2bd05c1fd57aa8bcf7bc8e4,17896486,5027⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 2324925699045235 s1 :=
  jump 2324925699045235 86999943082708936592508216364569503689379113760728667804021460645569626 1804323599397060508882054031489126707123964655959566457259066066 26531090895556 45 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0x29c0d05a8f7d6f34c90083c5fa75a,0xa5af0108ff55ec1a3a6a595451b8,0x33263a48d8c7a97181f948f78a451,-49370151,10005⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 2324925699045235 s2 :=
  jump 2324925699045235 3820169685589261732718621171849347300280665301723599624281931497273342692 79227894561460790578517047244436777126634574565060542517390918194 320284211148196 49 s1 s2 l1 (by decide +kernel)
private def s3 : Term := ⟨0x32d17f4f125f9d1e,0x3ea4c935984b7596,0x5e822bdad7868c61,18734,19958⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l3 : State 2324925699045235 s3 :=
  jump 2324925699045235 363200105569525419688693000962224265497697268102408418018888045943400493 7532539661084492015229813943130376209065351015078376809380970453 2437411809762801 52 s2 s3 l2 (by decide +kernel)
end C3136

namespace C3273
private def s0 : Term := ⟨0x2fb19e3a9b24b21a55c4f,0x1acf459b1f027394e3078,0x3ec0ef1f3f7393ffad7ab,113646,322⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 60769527819 s0 :=
  beginState 60769527819 0x10f90c7d3e58bd3abcef158c87832f7b806ce767e65acbab6fc969efe573465fae7fca6263a6a24c84a283 0x48321d20501f34a20d99c9ac78ae23fbcd8b9a3e819e9e0e4a5d2b1beadfb225b15ed2334dbe51979 s0 (by decide +kernel)
end C3273

namespace C4411
private def s0 : Term := ⟨0xc0b215906c96a0b60d16231dcf487f4e7ddb3bc12752f7ccd9b97aeaa3e944ca396b457,0xaca68c82cb4e065187fbabe0700c7c2a962ec93b5175ad81bb71911bff7a5e5139961ae,0xc9662ee9151b40e508c98db4a837d9dc8d4e6e73c15249d358c8843cf26267e9e697804,-84962939,3831⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 86801654094694539 s0 :=
  beginState 86801654094694539 0x10f021fcaff6b1365defa8e87cfcc12a45f97b49421ab75bbc8b7e8576a5c43411e448223f01ed1ae2f8080b54acc75e2a34a92f6e3a1d1367002194d59c6ba054e577d2d8d7b5d6f601eac610010564aca6f32fd9b265b40715907066221964addc0c32a0b8f1e6245334b3f045dfc80e76f3c21e5263750a406137e6975c9d597c90ae9705b7407c7bd1d61b8fba8cdc8e026c86493a574e787c0d844fff31394ed6e523427e1eaa9cb85ff7c17c04423a3ae59d9a780615a38650e02caca864533eceaabbf312bc084252f169c1ba1f8cd236c8b20173915cbe6b76f5f53f1e294511910073eadc4fc5a41243d8846cbca1f6ee5cc7499233fb92b5860fb587ed8e46da437499c4d430bf7f63736e33c5493a2c777012e88a4f0a8a5bbae3a5e543d486aee4a9a868405ab33dfc7365ef09b6ccd5926a887f658dfd603654607dda484c4f2cccc9b505b2d5ceb75cc751f97c003bd24b81874f5a532f001d67ef6687b6d041256f7b856f07edab3d637922521f2a187c81db0a361add7c25aa2da797475eba468424ce9a084cdc916e871e433bd30646fd95247d7aacb119df8c5f9ad3372efb010a35c20ee5dc7dc7f1890d6f04aafc3c13184173c5bcb2cc9c607bc4c4c480a4d8d93fd0bbd4151dcb9fb4f1712384f46faa6f448f9e2f0ee337 0xf6ebd703643a4fd9a4c4b76d65c39a7d36fab5fbd74fe2c15d6912d3adbdca25da0d5753a60cfd85780fe000603bff9bae5fa27956821424e844dc31e46c4587f6b4e4082c130b2afa462cdf7ee72a5684d5ce6c6ceef98d5c2e38243fa4b8b66088ee174e660e5194ca23513f53dd012a3cc47719feb1f68da835362fe27a9ea84f77ee6cc20c374fdccc5f55fe1b9c14aee4a0c4fe10cee785e5dd93387d41bb4bf6900ec763557524b653abb69b5af59963bbb74c57bf573291ddb7088b59d76b71f402213f163a305009ddf6483b97e4b17ab5c78cc8ea80a5ddb7b4d1d9091093a463c93cb7fde451cebdc6de39ad411ea1c8569bef6c0ec95b44eda8b84624e81e4368214630ce5c747ccc76a2156e8c71cb789093e83058f5e499ecfba67e779e187f1233f53fab61b85e59842dfce9b5d94a790ae7e4d6e8b17d83a221e89b41b6aeb9cf85728623fee16f8d9b2ac19a599899f8c3d187c0376e7e3c93a21df4f0548f9ce2f8c24bf59f752dc0aac75bb04f4dd404dbeb1ee4e4218c9b6197fbb1ed7e5348188bead5e67bcbf26a1909d536178a2f9fc796dc8e8066de0d446b46c57440630ec861cfeaa53505177e9030c9b8449f9dacebcfe7c98f4dc20fcf1be1696815fa8455386879e6f03c211dc5feab41c5afd7fd66df76 s0 (by decide +kernel)
private def s1 : Term := ⟨0x4e8283ba04bf5c52baf8ccf18e4d9a9ae1c878fdec04a6d998c2da7ae6,0x774f11e8136164a179ec909f30cf383f21881ebda3c4e3bf00dfcb09c9,0x7da6180ea5e4daa4c62c89fa93c66f3370e849ba5ed0308afa20042ca4,34441345,7609⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 86801654094694539 s1 :=
  jump 86801654094694539 23124113664198127627479117723080497462432355015191681880165627688725763398 78487608214126899782591043819452111421616848949971689549618394241 7218701003517721 53 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0x9343e52fe76cb98593a5ccc8cba4f5420e553c3f81e05,0xfa7e2a67266ea49a6c851e468f8e332b7188187a29228,0x1dd0b1ef986a7972badeb3ef97b42dd07021deff9c48a4,-59408879,15167⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 86801654094694539 s2 :=
  jump 86801654094694539 1661994048535388826535451968996257623348984749843427931797988901070573983 5641121628701337945909120150154577665691337963213903520605104924 1186206245409025 51 s1 s2 l1 (by decide +kernel)
private def s3 : Term := ⟨0x2025980877d41e7d8e9adaa2b0666e8cb,0xe44f840344e290e7622759ad02e417db,0x260b764b295b6a5f93759b4954fe3b024,-271119026,30282⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l3 : State 86801654094694539 s3 :=
  jump 86801654094694539 12458619285076420751514190223361499347017158058833803170007744220112500495 42286906366923559533019593042397191709486847327102648587581538587 3529414904036641 52 s2 s3 l2 (by decide +kernel)
private def s4 : Term := ⟨0x11b599eb4f442b73a98,0x22323012fa5a7da2b89,0x254b9c88c4025bedc99,351447294,60507⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l4 : State 86801654094694539 s4 :=
  jump 86801654094694539 106497500560258096526741415406074226029135603442204140287418492089723602938 361472626416756216075537075444844405802490521199124526527932529630 73505526259188676 57 s3 s4 l3 (by decide +kernel)
end C4411

namespace C4798
private def s0 : Term := ⟨0x3596e7ea61dfc4bd904204e0f2af892556cd91f93758eda1281cef85ecf68bce73a666214642ac81ab6754cc7e5ef6cbab1f7f,0x193983434f4b39be2762c706d107213670f85a2830b63ee46e3bf6c50d9536d7a8bbfdc8d4a35f40fe5d66c4924d546ad26c771,0x24e0b8fbd2bbe0199a4803fa128ee6cdd556d3bf8a856da35889e85d70aefb56f70cba8c2d6a42643f4b420e99fbf8dfc015d39,-533522811,2039⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 584441120976016395 s0 :=
  beginState 584441120976016395 0x18aaa23cbc4361ebfb20de0ecfe2e64c43c2ada7e4c4b35a94792684d7b9b1ec8c7f07fa5cb1d1ffa073603fa925b110f556f886c3dcf82b45b5a20b3b496b1468dce8bb0b9ca08de03a0ee16612cf8e7dbf0f230a496f8ae23c14787a824336ebf80b298702df7e20f3f330041480efa3e09d9a4b717dcab1334ff9d3e0c6f29b9c1e881c1432964e9493c61b98f72eb5b03c339f848ede529af867b09ff6282b024a96f169703eed90096d1e050257ba90f788fec0ddd5e9ad997e76db23ae47020166cab0bdcc85fce19c6fc9eebf984c398928bf8653bfbce1234466c9896ab9a6c407f5d2618e210b5e81e94824f9066fa99223eaaaa0eb99688be6876be7a7ec 0x8a943eb2a6da53fd73e4f3e55abd9f2801dadcacc2eb8fb3e7b729d9c3afdfb727fcf79ac40d3fb9ef8f4719379a344727cc33e05ac44d2c70ebf13117b4277ca6709612a944230b6ab1bcc17cd6715a4de16d8300b3a6145cd777fbbd31015ec21ff8669f6d339378177898da09c184925772ac2b999363d356b1251b4bae248c9fb2e8de998a7060c812a65d1e173adaf3fa4422ed6b6c9b94386b28c9f1d50c2fe0755523135ba2aa6be00cd4e35791fd83a18ed337e7ccb1e8aaba63cb8a94159574b58bd2a91813ce8e078a57bb69f7d5468a366d553ab7b9bbf503377a593518851a574bb4802e146eabd286095efbeca32eaed8b66022e9ae887281 s0 (by decide +kernel)
private def s1 : Term := ⟨0x69607659db0e340929e9081e036402eb2030873f97078fe9ae8cfef144415652e428a77cc6419b14193ab6b9,0x5ad39cac027743e8a49ded3414ad3438a7ee9a1ae2f183d283b571c9f9a19c3e926c71f9ddaa7a16d0fbf90a,0x955e56270717ee1c7ca6230598a7d727ac42afe9db110eb10d8e0ce77622d48abbe7d633786fbee3883b0121,-677629511,4020⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 584441120976016395 s1 :=
  jump 584441120976016395 970670063478362213318319211812009395209153703375134408244419453314356541207 1269700390562382997134535412505276177578536296192548128502101967808 284646589857341721 58 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0x326b5cb44720dac5ddcb0fbee35b61838f71d65ef9b9efc1c061de74472ff6a5a19b24590,0x11dcca06b59975faba5fca58760e55aafef74da377ae9b004dda8b92570d03ea206f3053cd,0x177097a59013c56af3323db5de5be749d02ade229057e06f9a14ec01469ae2f97e00580c71,-1047009239,7981⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 584441120976016395 s2 :=
  jump 584441120976016395 325129049598841987186900806798991811040352624539863353499192988355694926606 425290216306365363689539341202231907545154011038764211504018822767 459181754178099121 59 s1 s2 l1 (by decide +kernel)
private def s3 : Term := ⟨0x160108ec1c307d3fea3f1eccd222a5d70d809de188ab45407c14f3fd090,0x155f1b7813be5f9e500f293e1dd316c2ad8989324fb72d507bb57a02831,0x18a6ec1fc71b81d43cf96876862f2bed39395935977161afc9bd86607e1,-538762691,15902⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l3 : State 584441120976016395 s3 :=
  jump 584441120976016395 701417229430601229439483729969297853468871686386099450328943121866885162088 917499945309760396025484242830115838031256083982541301875945445707 1096228346551359121 60 s2 s3 l2 (by decide +kernel)
private def s4 : Term := ⟨0x1ffe62d5bca020244d0bb9368c750d046b61ae32eb8b,0x3a97133a77ee35a10b05153a376c9b63cdf0b2eb11c1,0x61eab8ea782682a3047c075f40ca76bcf11c31292499,508769745,31745⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l4 : State 584441120976016395 s4 :=
  jump 584441120976016395 12438898267204479061492661019115911457096940483328477240886554672020925041085 16270898405416149306743088263789784980984381634659063382511124741188 290265237213561481 59 s3 s4 l3 (by decide +kernel)
private def s5 : Term := ⟨0x3c694587727f111e93c966096c51b,0x17cd6f6004b6d4c3dfe9d8b5fc822b,0x1b420f949aaba322d81daf7a9774f9,76020961,63432⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l5 : State 584441120976016395 s5 :=
  jump 584441120976016395 13182914393692631905194425173243451439387463186894265377325634531598822830 17244120514483261159161377692366591603904397663215761331550693555 258846653427365025 58 s4 s5 l4 (by decide +kernel)
private def s6 : Term := ⟨0x5afbfaaa6c60a32d,0x144572f755474e971,0x153ddb805b0e37539,4830414,126811⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l6 : State 584441120976016395 s6 :=
  jump 584441120976016395 1513877273811073508255709455646740942508790317728742360340555219768173663 1980251208050451956177599899145489047920762375315477128944516245 5779186511363521 53 s5 s6 l5 (by decide +kernel)
end C4798

namespace C6265
private def s0 : Term := ⟨0x4a145195d1e624693c396737bf2d262fde700102ebd4329f3c6d58963645b5,0x162c59b3fb7b20a2aef9beb973e7e19b470a4466308ed837e604d2d980e7b6,0x4d52a4f120c15700a6871ff24f0848ca8deed2ade00cf4448ddef986d36d94,626902981,3659⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 230337323180976803 s0 :=
  beginState 230337323180976803 0x119bf9cf495648f57e9fa737aa9f24389a8da5aa182188c7c0e2d85bb35ef3597b5e47bd6c7a7f66d24d07cbf39c0210da784e989faee8fda0eb29dd442342939846519eb2d9ff441ce90ae288ffcc9006b7f5fe7bfa7efac74d9626202bcfae00bb40aa67bb4fe90308c919325cb88d9e79f7d74b3cd70cdc995381ada311ebad760dbed3a677941251bee325380befdd5aa3bb85f639c0c807c204a57c57404b19841db321475a1184b47c2d3d28f028c2cf671b6177897357cbf67ecfed0a0f7c7534363ff8a83776607880d63b832023760ab2bbc487068978c11a27dd83f41d341f0ec572c0803df987bb10646a470082ddfca823599d629eadd01b69773d03648b8f99197f3ad90f22a7b3fbc906b36817c5263a321a5e780701316c7c4e54d8e19b45825518091ecfe5bfed81c50975d153eda68289399d7b0836201168bdce722d0a9acc35913fb347fd458cb912173719159806c1e83445d4d29ce5c9d0666624da7abdbc31a7729456e4c888463844ab590283f5f33b8c1b2f3e17bdc7398e801ca866c6d99ffad9d3ecfd89c7975ee9fab4e16b9c8e640d24bbe23f31b060868d27421c942926f0f1cc3751c9905c0211c920af8879132e7b7b2d728bed53d5734e57103e401c479 0x9d962c248df7b0f96de844bfbf13febca200d44fd88d5de2398d5eddda6c08ea08769c84c0e56e84fcc9b3f133511a1c0d5c6c51d9b9bf6c7c87c13f993e87e29b003eb9b55937a0f798dfc285fedec482624c73f2f77ff86bc616bad017ea1198c0d056b6f5b5a1062150e7aadf653770addc12229b29d0070490320fd334194c398d7da04a15ec45a65459a50ed438051928288dac60a3fe3e1cecd9f5e6254ba52290152768a03cba1b302766a566136c937699da7a4cb42df84cf1a7208ec0f184309c390fa4e08532655aebdbae3a28f6e3035e1744245e236b0d0703dff7183c981a6711fa9944cd5f93b9f61fdb758a1e0d795d31e8f524c2e365f396250da980bdd0600613c2eee5756373f1e8392f42d86ac1aff8ff4b5958bcc031a83438374585f81dd66d96e2e520d0591cd48acdbc98f9c913de584f5401abe132a2a9362b29cb4016466f307008e72182d5c8d2e4156ba8f152c003911466e8c6e1c87db71f87778a16e9f0d5c82632769703ab86dcbe8b634f73f19930e98d9a7eb4d74845158adb2e57964c4ec25538de61952dbd76d485dfe7ceb708243a6afe84695685cd268b186bc8f0051a7fca10a7eacae9d4ed16bbe809f2b609b6a57c43cf1593d6722a6 s0 (by decide +kernel)
private def s1 : Term := ⟨0xcabf194cfb6d9cf6ae9933e15631535cb1acf418563744a,0x7680127fdb052ac6710ca3d34efc91efad7c3ef6c9c0427,0xe2d553013079384171d5f6f713eacabb3c0671dfe074eb4,-390813583,7259⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 230337323180976803 s1 :=
  jump 230337323180976803 435795234394836140329887304943357151744797340228242990122221550033983895870 908030254639862329839749006854059099521243904055180510171007421539 393007347586686361 59 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0x9c4d9a2fa1773d0cdeba36ac5563fb05,0x50ec5969beb6c0aaea53dbc6682181051,0x6b04012c966ac17c84c4a7d218eb48d34,190183966,14460⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 230337323180976803 s2 :=
  jump 230337323180976803 820305069053535175842184347197767220300150177329741135893421295188346402343 1709201390807768489246144197912642462455109868711860827115819491575 152735256657297889 58 s1 s2 l1 (by decide +kernel)
private def s3 : Term := ⟨0x852a3da9fb78120d2d0,0x73bcb95775f3d409526,0xd532328ac9ea72e45ed,131712526,28864⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l3 : State 230337323180976803 s3 :=
  jump 230337323180976803 38651334633950967018488466570922749656009270214617633792444911150008327282 80534568668640071404225674578441312797641099767662784410282688834 36169940923489156 56 s2 s3 l2 (by decide +kernel)
end C6265

namespace C6290
private def s0 : Term := ⟨0x39dea452e6756c02a972b783fe194dcb9abf43b476715da5db9311d6010b55a01a972357ac099980bd08f779314ad3f2855cbcd5f8c4348beb794766b172d65d7bc630adb4,0x5d4f25f8c9134488207f56ff9a5b6e4efba546a3b4c60ad86ec4fab3d31227f9e7b8f8d157ced4cddc3e46177d63fa505c4bd0a6a5ada606233e4d761e499e312a121bf597,0x98ab8fe101a6fce58fdfb240c2ffa720de4c4cc688d5e2ba61083e79fe314c00ee3674dc1208dec1bc76bbb69ce1920f39324d41e4c11dfa85fb2b83e773c2a6b44e928f7c,-2372349243,2057⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 4733990754474373483 s0 :=
  beginState 4733990754474373483 0x126cf6541106cd9a143502525218f6ea2eaa5c3d8df811a8dfcd828d59456ad2fc2b5aa1b4d3de663f8d2f4c0accd5f1e0a2a042e7e1812f14892c154a9cace33682e937035a216f7278a460384f6c7803a5fe882709dd134ac5f537619d028049e548d28b667b5c6a61e29312cd051aeb7584c42fdfb08654b79b7479f5bee6a67c84993650e8c94894e1132804b56b24117f776444163e6980fc0308746c01d1d2230bc5f44c1acfd3d981092e1287b2cb6cfd22717511a6fae5ec763648e55ed6bf9e592e01cfc44b96f23efe4393ac2b7d716ccf66a5ddb33b58372b17a060458a4cebea0c7c2b3a18a3a09a60efb1d2348a3638b99e4e283be4ac8f55077a7180a15ec 0x245f431fa5524e94edfc5054489f20183da461da05c3747d64ab2270b724edeb68884d4a48a56f420d6477bda1c5cf230d9fede1876a5013f53d9138df6d7d1faae3d4778b5d6eaa1bc168a7532b61a7e58844119b80d63cfe38bc6009383ba60f45b53a5ee0e3c7fa0ae75eff01b0d30def84c692357401d4f7bb531e57fb94cfe23c4a4aac8522444783bd213c6bf4b3d846db6a4d03280979d9bc967ec9f50599c8982aeb41c7f20fabc2777d67c881adf01fac5ab987305d87b88ddb4fef8b339fb822c839b6bbefbb80fa3b94fa24841bfd71472d798c45af1ec1c539c7f9cac1ed037c5f8e15827a6561d96106b37d1400a549978e8a6ef7bf00c877dc86f s0 (by decide +kernel)
private def s1 : Term := ⟨0x19ee1c917b42f1204a55129bb3bdb44d195f7aef42df4abc5f89b80e73eff06374c3aa020fff191d2271841792b213ddbe845dc0e1c39569b7384452296,0xedab77525603644ca7cd9f06eefc2d4f09d0347d57654f51c243d419735d23f202c494d1a4c64c0e4aaabf6b299d42776246b9e89eb31f8c2f20701967,0x1f4663513e812c774cbe0678a255aab74d0a569a1a52aac8e644e0e05f61529d3f4a823d4f065aa294db9606d1ecf29d3851719eba1f4929982809b58dc,2411253777,4051⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 4733990754474373483 s1 :=
  jump 4733990754474373483 14927716046618746679377556430769030483190556107234381873915458897209070238210 6860877461192608176222297381324390391400967071739241550149036156937 5628040930762673049 63 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0x41cf9e3ea4ea29d1d076bfea0fc4b8176aa0012f24e03c26e5b17e4fdddd546d8cc095c4c1a93a004be4c29c6642dca1fc5e6852293,0x187b77b740f2b340b0c413e6f948a23b27f3af3a0e7a143ddaf81c1d5787e4669604b21380989032690d2dc47db4c5c9031ad1e8c05,0x633a26ec3f931d368dd30b95fe98f6689e4c5c6dcd20ef9084de942c43b2a524d500fb9ae2a769576d9390219e577aaaa808432515c,-897296858,8039⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 4733990754474373483 s2 :=
  jump 4733990754474373483 73273099398007583012321269693227768380740321581256248160493272986706880865341 33676803243144867793178521929524346044343417805300271615738030054131 5814144777096765729 63 s1 s2 l1 (by decide +kernel)
private def s3 : Term := ⟨0x454d98f1c932318149ed4bdfff768c0dada870bea4fd9f9b8607d8e2408973187924899d585c72c37c2199faa214,0x217fde46f014da2c29b7f13be403e3e0bb73da3f6a9f1242e28b50b8a752361e830345824db457687ae849aac4b1,0x8e1693d37edda6519095d0bd50881df32f123e4af91ee05fe6437dfa20e7910da5711d5f84080ee00451039a01bf,1304346521,16018⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l3 : State 4733990754474373483 s3 :=
  jump 4733990754474373483 12485817329983059325629547636373366862684727161796747737433318111266075726 5738564589273010878090500101717050276422154329298671747435389352 805141651376672164 60 s2 s3 l2 (by decide +kernel)
private def s4 : Term := ⟨0x32100548ccf4f4c3b796c5a703d1cf9bf86020ccce57c0e9752a28dd2b4bb7eb180ba008292a,0x5ae7680b94f15b913807c44113b4867857f04fffc0cf08e9040e111cfe1ea978cba1b38c3492a,0x6049b483787ddbc3f3cfe180fe25ec59038635702864bbc398daa7d9548cb6b336d2c7b67462f,3724433493,31975⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l4 : State 4733990754474373483 s4 :=
  jump 4733990754474373483 11853374218610212950155439474399977491465547538971606381810932820793996914951 5447889533909311474435086093731457829631507538232117579358513343106 1701319846844803441 61 s3 s4 l3 (by decide +kernel)
private def s5 : Term := ⟨0x38b0c24248b6594ddb276e030a6b0703857c8f2ddb7727406489881b2c171,0x61eed2a0a599fa9f3567badecd841eb361949f5b18e5a7f29f26b71391fed,0x800c27b3be3452391676cfa155c848992d640240d2b80abcaa4769e0a35a7,-3455116899,63886⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l5 : State 4733990754474373483 s5 :=
  jump 4733990754474373483 6565307108023185841560130870356065256080386235888618391748496137536385398016 3017458760775845028811655344524831330289509656782106675493408299377 13871404843780181049 64 s4 s5 l4 (by decide +kernel)
private def s6 : Term := ⟨0x51925bf5ab1c5931038072431a017f68be4d8b918fe5a,0xa6be181ab29ba86c16b1b89da6458ba7efd4752980195,0xc5dd01e03ceda4af5f3f6ef2b26d9a7687a2d7c7dc06f,533080097,127708⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l6 : State 4733990754474373483 s6 :=
  jump 4733990754474373483 9728329033063134010292470957287477155741961737013302390578183114566515226043 4471204649764677912880463653028025605533454983907649265732022420588 11937832785755376201 64 s5 s6 l5 (by decide +kernel)
private def s7 : Term := ⟨0x243cbccf90d718fed803354f303719d,0xda2627cf1e6891b1bdea48f8f26608,0x322bfe2d3b014c71f08362df75028af,2757468893,255358⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l7 : State 4733990754474373483 s7 :=
  jump 4733990754474373483 2281819944240605268845876276966889341783060135866258823096535549130929436788 1048739604709067124762275163193357792128155484729571305486442988923 284174389817529409 58 s6 s7 l6 (by decide +kernel)
private def s8 : Term := ⟨0x1145068a5416d77,0x504a89dca40b7fb,0x79b813f1b51c3b7,2523326,510653⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l8 : State 4733990754474373483 s8 :=
  jump 4733990754474373483 2030426539002733865606113305162359422340757297390258060539738831363194953261 933197525632633411518505098598286868239789072536013965927602155303 7603634695862645449 63 s7 s8 l7 (by decide +kernel)
end C6290

namespace C6661
private def s0 : Term := ⟨0xd289028576d0768747053e6a1377a6f6c58cf50f812d2d2af8b2367bcfc71f1173ef66fce519c2d559b48473739689da7efdadd66e6ec1903ecca7dc3d20eaef48921a9d5ce83e16a2702db88d,0x2252adabf7f9cb349f69f8bbebe57fe2bfbd4f19851c6f9a74927ff4f47d83df4f3753601a4dbd16be0434d34910142138300997925400f6062c6d78b51498c28f6e02cce6d5d2f2c8e58d8fc03,0x31bce35ed66cf21538b31754c7f8231b4b4591d0e6afaf9fe9362e6e7220d3dc54e613d1d897a5947d0a84e26e977205bfad492b9e864769e02de0b2e390572cb5a8bd19b72c6407590477571c0,46214021998,2950⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 3379267799395076111523 s0 :=
  beginState 3379267799395076111523 0x384215275fc340fe0853d330f5ba48ef7692ea124f865e66e09800218ee0aeacaa3299e1f0b3825bc5d0fe2a55c146b90e9d820a0d4975ab1a5373dc03bcccf4b39b92cfa5b6059bb7aa24e45de558e432b3cdaa89f3388654a24d58e4b0dfccc0bd06c68e074f33bffb85bd9bd2e7bbbac19412ca5255ede82ee1d80beced52f08db140a31b5030c1c5d0719ec93ce75355318ddda2ddd599bb711bafd84c15d1235b4fc1ee7c2d61578d8e31d240f363c7cd31ca8db95a55007fe333623410147b259e7784910154be4ccc9af2033a759c2e6a228f7e563cb08ebf3ae204b55f32f714238b45cdf360b0112acd31fec910c5953a0fa439187e47ce18765120db8dd2766d57137d3a1879653a95f177830c37fabd2e99947a13a671cb2eb3deb2424c0cfa07e309c9ca5923bb2f6e4dd2b62502af8bdb63785e899c635328285026f6bd03f6d1ce71e3bf2e48f1b8cab8fad022755ab80202886a2007590be8ea5b469acd081976b8dda52c9d23f30a2e062417ecd 0x428143680456530929951db0fd6b157f447b12e16371d27df49f6e928c094fc300486d56743911abdef369c10710da4a357cfe2407e4d933ff1c25cb9df5eb05e8ff7220fc374481e3a24a9d85a4dad187db9df5c8e6f8caf9b417e53659ff317d5bd0534857d181eeb9f8609ecaa46b59d762f09507bc397532b48f0dbb246f7558ea400d178e3d9e253deb53e7005ef979d5a4902495e031511c569bc952999971049ac7fe801e9ccd3f484e55c68e1e9f5a3c491fc98772e97ffceeedcadf4270e2e73332a34225cb23e7b89e60b039f11554dcfbe41b9fdff711868a28563ea95bb6559e8fc60954245431cfb9e738278657b01d7c8805ca9eb9238fb1f508873520add970e9320b4c0a7f9b18acf856f926bc47220b3c5c9f8e1e7cea74d964fe9bdde56381dd6cebd4191ed80e100ebb97cf724321bb66e3e4beac8f8eebaf74d6c33977c7a29b3e861bce04ce427c7d9772b590691db87ac7b786370b31e998864ceb845b96e6dab02974020983 s0 (by decide +kernel)
private def s1 : Term := ⟨0x6472f10d51c889b5483da0ce3953d7bc75e82b1f1eab2569ec2bcd5653c8045d284277a205e7778556f98549a9996ad01598662bed3d874fecee87929ddf97384bc4db09b,0x569bd20cd2228f2912bb813c6538a0fca8f66225b0846f6f54f8d5dce4c7e94e27f208b72539729ebe6c3840f926d3d5bd528e84bfa93354ac05273a4e45e8bd6b382b843,0x6df9eef38f50fb1bedcc541d6ed6790ab779258a6a05ebd5f8725e31f8b6813c13bb1c73feff44963ea3cbc3ba371f046fc74762f4e54213daf2421df7d56f711fa9c3170,-81122380962,5829⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 3379267799395076111523 s1 :=
  jump 3379267799395076111523 31919485673479033131331895250231615630470923094286169859282745140010013079598 549091321739013778918534179619745241958392440492867904724333670482 2135735829231627912004 71 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0x1cff717e1fa3fc31774538fdd422f0f284ed5639e66b56d733b9be125215144eb99a88fd842f3141f28bfb6f608d8453a8fec4a9a7691f5600756a0,0x4140b7d2467fdc0ebc0c24f2463a422651bdadce11bb58c1477935bc577b12496e07d412472834b891fbb0b3a02dae3363e1e8da9cf18b832181e7d,0x4eeb122a26fb204806234cb0518bdca9ad0fb10965b2a8beae3fd00ce7d3445660788632a78ff7ee4de71cccae9027ef65ea09a20953a911c82f6dc,76988117077,11585⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 3379267799395076111523 s2 :=
  jump 3379267799395076111523 15141866159875955536861680856924664033794413743005008977224359886588364629795746 260476230361995300822384067608199019215289317350128514038627357715756 6580840692943860045444 73 s1 s2 l1 (by decide +kernel)
private def s3 : Term := ⟨0x2af1450289b1f1cb2ab0efb4394abd306c751c768837b7611e5988a9bbbd35edf5cc025250c54190f4bd9291977e2ea3881cc,0x107d031cf9574cec1aa5d5d986c3df1c6e0d61a4d9455f970f759c243f0ba39e0e27eaf50d17268203c94e48b56fc918e27c5,0x3ee06f2d0e1a20203c4d827167e428457eb2d1d1b839f1a6b210f493587705ecc3dae46f60bf75bc8955fb60bd0f765dfa5bc,72671886109,23097⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l3 : State 3379267799395076111523 s3 :=
  jump 3379267799395076111523 363421543476344203477815198571103851768770234611111858610861533682438385531156 6251717765667505691005464507838931078881225478261148515126742011955 5927170171061859023929 73 s2 s3 l2 (by decide +kernel)
private def s4 : Term := ⟨0x3662d843e3032a39bb3a7409051f20620c1073dc03f2bbbc00b04a9ac05b56be241f313c86d2dca2c33,0x1e907541a2d9094124c16369b51796568529e42d57cf72751327e4fc47f3fc223dad59ace73348a9777,0x38392bf150c8ece079e26ad5caa5202e54e760bc8871fd5b736985e0b19f00c53099d681ef3913cb3dc,-17989312442,46121⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l4 : State 3379267799395076111523 s4 :=
  jump 3379267799395076111523 24029610711655223183876085883642592190584090469124531347683836650086557664610161 413366645111691543080395483025786900552937542168104995376921504690949 5281203030639467159881 73 s3 s4 l3 (by decide +kernel)
private def s5 : Term := ⟨0x254c42b9393045588769c674ae66f23392b66009b0d3673b095a39364a148cc7ac,0x96ac610507567d0c6c497bf377c9a5edaa3f91848fa158eb0b22a3e0ae8fa9674,0x33470c57c6703ee894bdc14909faf5951306e5d8aa366f6dd9ac1dc9d06af4e3bf,-36629850039,92173⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l5 : State 3379267799395076111523 s5 :=
  jump 3379267799395076111523 23428555489698165306623330335037150466569529440700609207594625138618874090115054 403027061020687439805488935864181875542724597332682145784877991965088 323615362135896003364 69 s4 s5 l4 (by decide +kernel)
private def s6 : Term := ⟨0x64ed00ae94bb9ea0ffa0d36de4057d9cc6810b1673332300,0x5c76747f6b91ff35ff0dcf04f02a624f463cd7397f4f9408,0xb4798b317cb3dbcde1053905dc70d0f9a70bc2cd2cfb038f,29164875301,184275⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l6 : State 3379267799395076111523 s6 :=
  jump 3379267799395076111523 3050707105285156921464188504246931857669204678592623650169034617092647580239 52479441987733311887050105055134267147356573637740310778712224790 1341745913879628301521 71 s5 s6 l5 (by decide +kernel)
private def s7 : Term := ⟨0xc4112a721f11b100ff7908747b9c26,0x27085db7e24c86c1a3504e10e3bda84,0x3e9f90dddebe82c9afe12adde16b727,-80578686971,368480⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l7 : State 3379267799395076111523 s7 :=
  jump 3379267799395076111523 672991042059367816643819488789207213311761023655458577420176522386684001501 11577051854251182270768995129794441020709255324545862118433323042 850589951322879840601 70 s6 s7 l6 (by decide +kernel)
private def s8 : Term := ⟨0x52764e808ca8,0x2c2ed1d69866,0x2d8be9617793f,860574,736887⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l8 : State 3379267799395076111523 s8 :=
  jump 3379267799395076111523 19047240219579826950983062679180201589287498512204661410409139883921071470551353 327657983422314249277057434038360915080668736574001965651932590707825 6492924793970405154841 73 s7 s8 l7 (by decide +kernel)
end C6661

namespace C6945
private def s0 : Term := ⟨0x62c14e37e97dc7c990,0x6c625b8804020ee5d8,0x855552617effc6ec3f,860574,3008⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 1100878527591843 s0 :=
  beginState 1100878527591843 0x2af0b4ef13b39b055ca2ef687a5d500aab6346d4556dab10b041777beea5258aab168e87ea5152dfe8ee022d912096994481e4f60f6eac22b99f23053be1368ed752ef7d3f0feff52402a1164d7883e910ef35a7ecc31085b7ef59979b643bb2a75de6ec714080fac5416e9a68f22d0b23e8c0afead7f40fae8bed99cfcca0ae5fbb0d73aad4fda2f71465be98be069f2c00973cdbef82d83b798d7cc95c704f002ba220074c9e9914114d0ae2cab91e3fced0c49d0970d976fec87e3baf24e8cf197a8d33009249591884fa7cfbd54dd39474d159a1e474fa9c171c65be1d6e62a0446137cfb2eaa6a943bc262b527c628e5d940dc7946a636b99ae93180d20e93b8f5c88f6ccf1da59bcc34be417586a18cb4cc7568558ccae1a586b1cef06e59d936ae8177f9a43cf4c753caae01f3bb55f790368694b865b51b96d6b6249a5168c7b08e5621b1886ea9720cecfa7d3b336bf0e305115859ac43da4b0944aeefa216b47aadcbd50b407d00da5697e6a1ae97fef052f31e483e89 0x15b676eba3c2f3f4540d4908183df4dcf8a06861b2d9a942cbccd362f5b39e598842bcaea5b7b5058494967c08efeb7f8469471d6f30744aa198c953eaeae23a95d359280099f485fd610f642f6811cb2af7bdf43ca53d0e9f40c336b18cdf8ac1820c4d201a1a0cb6bfd90f8cd4a6925768ec4e21d931b5e9b9be9b121de148f7761a2a890410a7826964e7b2943a852bea12a74dfbb589e73c22f7eb53652753396decbd338a2a4066c770a514f34344bc0573d11dc47d4e13f75a590a6655bba916d93f16839b473aa8dd5707adb3fdbc78d48a53a3c4f9b6804661696f1d530b435bf8400fa3304d1ca9e27f23df09a486c439e1d3be227eb83720e4827d67a12aa4afc74c1df047627c2dd314737b6a41856fd60a3ab8e97e3746a36b2843679167ab40a1cd09e160bd1f603fddb527b3a3b6cf02fedc8ece62cb728f942f27975fba53d72a2ce06d4b58a15e1863ced1389ed860a8b4f6bf30b74699efc56fadd4e287d934490cef7f3f3616b163e8d0f3b179d10c7 s0 (by decide +kernel)
end C6945

namespace C7416
private def s0 : Term := ⟨0x1d43d1e373a652d222997738a0e35dac7cb46399827066f69d8ed4139c8927235ef57,0x87cf3b24dd38b6047fe7dc05ada3baec53dec4c82618cd97be6aa5ba6db3527763282,0xc83df65e65103acdf5a36a3eb67916ec5f320b95dfecdad50dc025b0cfff9314a87dc,63342277,2022⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 16990745491268043 s0 :=
  beginState 16990745491268043 0x1f3a8c8e61689639f4d3775c459a5d5551044728b23b57ddf7db11f60ccbba08fb53003eed4a09adbbcee4a4bed42283d9a4d2d0e399894d641edd6d9b9d132c4bbd46f3412c7a33e280727726b6109a48a4ab4664a9e60f1f807dba080fe1e63fa88c038cdb019dd0b51ca179ae7415e07bc31fb16c0e60ec4edd18dd0f33316502b52d01408e0da8aa769a62dab439ffaba5553afc3cb8124bf7b61949347e2bbeecaf667051b1efcf5ce7a1738ce8c4f76184a14fd8db7f373aea79edeef180074233b354c8a0ef4d82a9ee96e8448d6b32a2af49d09b76482029489ab36e739b487ea2f43dc70c945321c5b1719581d3b415666da0e421c0edb91eddd34b7 0x404fb5084fa91e0b2e630072b205f45f8ddcb06b3e96066db3717ff8148abd74ed8d83aaab56b2f4a2541f6d1733bf843c61de64a570f5c050b10ca11ffd674da297dd19d05c2b3602c810462cb05044b5f0ebcaf7019e9aecdcbf5a23e0fc6c4068ad7f8147f75db8fd77fc0df0fadabbcbd1a3a0cc7d2552652f16de466021acb8d124fed90d4ecef3bb9232c47c10470a1cbe6f501c5374f5d14849215580e01273935fe7f6f0fef73693f6e94e78578925f556a1496e3adb37fd1694eedbc5d882dbcc06395070d65b36b09fd99555e1fae42f9a3ea961d2d422fd7805da0ad6f8a2eae89f8ee4719fd35aa38e437d17be8eb9d3a0a2d181c365e6 s0 (by decide +kernel)
private def s1 : Term := ⟨0x2bcdd13e57e09773a0b4f6f12cfef94715a5af96a5df510091e172b5,0xbce9b1bf0210e14a3a7acc39fa6e858605a02142a72aff27bee436b6,0xe0c3b5751a3d8a4b986080359ebb79185fa0d277c68c3c7ef46e703c,-52386059,3992⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 16990745491268043 s1 :=
  jump 16990745491268043 476375057915278463040799875349214845410848970472884514974827910726748758901 3654624802793895890175566804060432958580539684797388248153370365978 4012244055544729 52 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0x3832b51e7d06817e7941db61edbcff74cbf6e2183db,0x11918e03f17a957ad8145dbe133d7685dff02f6fa3a6,0x170daf42141405f3ac8057b99b6cfc70a5fac143531c,-217976019,7932⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 16990745491268043 s2 :=
  jump 16990745491268043 25022427369323128331912093767018766008397974103264471526090694851486327 191965515764472989145222606833541792370971940583685037450495526 2744299177551481 52 s1 s2 l1 (by decide +kernel)
private def s3 : Term := ⟨0x6c7f7553a8cb34e7eea0cbcc3441b,0x1965655ca861657d68436e07fd0631,0x22f650a3c0e3a43a705c4ed5655cbc,-17161674,15808⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l3 : State 16990745491268043 s3 :=
  jump 16990745491268043 832162282782944712467485001411555891774518569694824848106647510251301367 6384131301746303772839871949959025847251451261907219618403276689 47513544859088361 56 s2 s3 l2 (by decide +kernel)
private def s4 : Term := ⟨0x1de48b293d1b6fad70,0x9ca2fddf74709c98f,0x2169cb694db748ab47,3328446,31567⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l4 : State 16990745491268043 s4 :=
  jump 16990745491268043 260469372008931929784290656610093116627367959192131051784454707947230022 1998252871335862035343172874421088532941169458330449789359788946 294523054482276 49 s3 s4 l3 (by decide +kernel)
end C7416

namespace C8101
private def s0 : Term := ⟨0x1b512677b166e33b5ceed101a84f34365bafcf030f33072648688c0551d,0x702ff1355f4ec5a0284f70e17d345378a37e43e02fac4036c4bd3db12,0x240bc87a3888bcc95daa7762940fa770a0efae6a41a2fedadb67740ebac,-40906115,3345⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 100883451850696515 s0 :=
  beginState 100883451850696515 0x38ecd0b0b52d5dd6f1789305a66bfb31a7be6a2a954d17143d54e70b9367162a2c435627fa6b250e9f27732833be75ae9bda7d9f6819ee1a64f11fed4b80f96df650cbb04d08628a5c7bc8f13fe3078f1544224bf819173b3e7995ec69f4b1065cb0cef9b09d459a4ec1be13cfe676022b8571f73da3880eb069a45e826bc6d40a84368a920684a6efbdccddc4033203c4f64e1d6809244d26ee608ad38fbdb86e0a949db27fb87aaac1116393f7d3bc5a23f82209792651b71443e5a4fb77c54f97ef07ab2d6d1b64429c2ac75d950128df9d39c403df25a7dd37b34387ba426ae1010258e08401d17ba2946e25da85b83c3af5e7fa692f2c50d1b77bc67764556e03e974e57d5d3c256839c789fa8de6b8847938412c5d4ad3f93f3a9be44a2821c542aa8c1ef3de82ee69ba729f2aec3d2740520c66be3c70260036765c90562eeed7cf74cac0a097d4c9ba5e2287d040249086d254c63935dbf8284e787cd7c5e7adcefaeceb81bfe9d6b47eb43f228ecfcd25a12cc88163396eccf3b3f4da16fe2ad30542623ee74dbbad375c31a29846cf32d88816d3504f45e215ceca750f2a6e473d 0x301c1ac805107e0b0545b7eb4e002188065615c206988415e521c36ccdba64df10a8431e3a702f96f64afcf87b649c6f330452fa558b2ba518e788f0c78b48c82c559e92a6dc36b70a2feba2b94a4bfe19101a5077790190d4b0793612d65e15faac00bcae9fa654e217eb5ac3ac0e6c38fe825989cc01b7c5de64de3226a04dd2e3a7ee05ece2a5b5473ecf570adf36bf467f7888347d295fa91a47ff75bdc32785d279fff4106f2e3fc182cb91e3c2c639f00e502ec259160572d6edaa14bc0f97b0987999dd4fd686c7522ae2ce682a01e365f4a39a16d51271a06ecd0ec5a6a2d707fe0b32857c66edc004579c8773f89e7da11f544ce1d6b869bd932b613b6e90b0de2ed02723901cd552a52865f404288adba2534cd32adf7d1c4b8721b32f5def8385bf0e93224d51e3cdc6460e37ac55f8cded618e4eeded205ebeca84f5f6defc799fc0f5bd430b5d14503c77b0204ebc59f9f3bb9883cd72fd4f0579dcd82af6e1eb2c272e3c0fe20d0526da1354ce84e25b9d179c1e38212021a7a8c90576306a7c6fbe2ed4e82571b8d51cd256b2afa936ee92da38bafb9121d8135c2 s0 (by decide +kernel)
private def s1 : Term := ⟨0x3b7b6b68143395a0f6fd6d6d652939b46fc84312c4ed75,0x3d068276e4080d91134cdb14e1f6a8d199ac355254fb69,0x6103f1d407865bd51036ce0b6df087b6ace451d61e354c,-363399890,6639⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 100883451850696515 s1 :=
  jump 100883451850696515 7490461583279644044210356008177252943808728175893975363877970382462247325 23582976275870969948895887074266019028480297276237699977096552565 1673310244393225 51 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0x21188e67e84a93dd80a4b4aef98712bc,0x2f6f2c7ccdcc44c23dcf94b1b080cf2d,0x34ef9bdc9117c5c7d904081f26825c23,312296209,13221⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 100883451850696515 s2 :=
  jump 100883451850696515 185706598969376258463169548198695202247307554045882431241062014236898248930 584678830413271564762290550425903040643555656534323875214534052880 132059480052012100 57 s1 s2 l1 (by decide +kernel)
private def s3 : Term := ⟨0x104f1fd881af2a6c36,0x1eddb7ccf64f122a68,0x271c607cf8177d8ec3,-21085610,26385⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l3 : State 100883451850696515 s3 :=
  jump 100883451850696515 21495403842293753370752393386395724511927078138815159367269856092187224435 67676149622694626659311248069424730142076975000025461153501744153 97528922155771681 57 s2 s3 l2 (by decide +kernel)
end C8101

namespace C8673
private def s0 : Term := ⟨0x860809f5975119a548d675febe19a904f0521bb4b88eb44911fd911274bfcf1fb41352a6292413b,0x134c05712196f04ef1a60af81a9e86556f4e43bb696e30f507078f30c5a05bf0ca32e5d209197167,0x13b9c3a61033f24323f8f46c7cadb4e508182b365bf1bfd27689158249d26a202603db39b233d474,-3117375026,3348⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 8390899142180564555 s0 :=
  beginState 8390899142180564555 0x10b1ac62ceca3565e046a1c2d04edb89a1ce80964d520b6b81dd461497b06c4d50d2696006542c1809b962d2976079b61adbea93b4610fa4c9c0e9f0f1725d322379e9b194a283c6bc2683c2392cac562a866154e2ca885260b127745d0b369e9b61f8bf3dbaf9c91d7aa795a61f44a8e5f54234dc860ae73a03771cc53dc998a95183adbdd85d276e9a227ca49199118236397790ed703d4cf955615641fde8c9f02ae4e9659631d5171cb4e0aa2f6cf7ddbda6a5bb5a92400ffdd0872eb03617ceb08d82b98c21570af38a1585c81681ceea896e019354af6611f2ef7aaff85c32f44f8046467749db63c386d7d4e02b77b74cb84fdf48856e8fa454fcd103acc0836ee2f328ece0ada01ca800c23dc03dcc1c1e8d827eb1f3b7b76420a66ebf41b0ea340305acb32cf1cc5cfbf81971b51b21636f7143fedb2344ce01b1fbb110e2b83ff65799c3d33a455fab8c5b8b7f0d73b4e1ff908c58b120dfebb93bb7c2870aa08c305d2c5c8d56f556ed265895da146b923bfd236f4cf8a5cca56dc436ff3bccd22fc5a281726c7a9c6646f799da8b7478ad92ffba18629eb4a7f13b9a3253de68cb 0x18c09c030c145bdf2659e50faf990bbf42a05235f47085302b9ad0027a8429f15ba06402ff79fef1779b6c34dcd51f3d0b8de7c6f62372034c21a12266fa600898516450647198a81927d9f44cba9916738ccd2d68b1dff3ffc18e71a81aaf4c8a3248baf9712cfbc583742677ae16fd83ee6ea28abb80ab6da3f862746e1a620080e936b8346dfb139a50d84d894d943fc9cf898acd574d95128e2c08a018d6203844be30a96a591d7535a5d72dbf28f36c51209ab8169ef8c4f3336100cf9785802138a73e2b9962b7c1d66d8da5d0b33f1bf69ae4e9696f99017bdf3caae69cbb391ca4b3fdcdf5731f481a7675497cf00ac06f850b668cf72374a48137b830ed516f450cba5fd7b485a36cc3a3cde6df227ffa7a673a2ed6b5a574589b704e6981a92b2cc96da03e34deaa5f9ce76a126d53192f6d7e787ae043a1a66f3584c274b0cb962eb7658c99348d2d2da1a86a223c4c629b7fcb5bf1bff6fe955487ae66fc9dd4b094426a9f4bad6ef2e22a21afee1f036956ff067f811788070c502ac2098d2dcc26fa1757d24f1f40dd554985f753268088393c38bec30c3f49c6f92f s0 (by decide +kernel)
private def s1 : Term := ⟨0x20c9ed5e1e6fe78ffdc13048b73cac23132d048495590d20bb2e6a5c00c372ae,0x23eb0fc9b04310d7cf6900ca23bfeff272ff012251adba345eef506b6fd5dee8,0x2571746c0960dbdadfc568897a51e5c91645ba47f00b92a87d6f4149dadb256d,-2058357731,6632⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 8390899142180564555 s1 :=
  jump 8390899142180564555 249804397926483195209546626169418800007140709951399763988070601467888413418 86237434798246504788028583749655941520054357893678749197331030596 9718027052728500676 64 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0x11d821ddabd7bae4bdb81f137dff22f679e4031b1f01cde5,0x44d99936b303ddeab5471cd971a1c81604e66a810bc402d1,0xa30611cb88f780cd9fe482e919c4ea05d58dab05cebe4505,-1402714655,13202⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 8390899142180564555 s2 :=
  jump 8390899142180564555 25904614646543471745898607124260325085528160962188081410058915432484842145090 8942786976922796998822000834844826400258699012141685133607810633401 4236836548767468361 62 s1 s2 l1 (by decide +kernel)
private def s3 : Term := ⟨0xd5efe58da3c75bb80b179d7fe579ee1b,0x2ff2db0af3661ae960505a3fa4f4598b8,0x5f861b5d347079251054e997b3c748645,2500145729,26343⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l3 : State 8390899142180564555 s3 :=
  jump 8390899142180564555 822502803676531072310438176673891578176203447940456974971066151239312372210 283944287979687494137843788097600908195883744570513266650815328365 1967608403351769025 61 s2 s3 l2 (by decide +kernel)
private def s4 : Term := ⟨0x6e44752eeacbcd2be,0xa6b3fadd66f664b54,0x119e75ed72b89c5fc5,-2981781530,52623⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l4 : State 8390899142180564555 s4 :=
  jump 8390899142180564555 16156499800402210158748645061748645574620401418805942651218675609557890095 5577544309348434704096900924541917814781684066779402453308352521 6250728666236941441 63 s3 s4 l3 (by decide +kernel)
end C8673

namespace C8820
private def s0 : Term := ⟨0x35b092e094966a92bbda0e5b2463f795b258dc88766ed3fd84d2e2340e3eab22e08ee74dbf5b99,0x547702dfb30ee3ba26fb9627597457a097e132c639067fd673ad47c13448237e63e0540b1fdec1,0x84ef452679324a3555baba48811fe723fb8e2368249a4636da4faa2bb3383ac90be1a0b745a9c0,95038286,3570⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 3039139994122915 s0 :=
  beginState 3039139994122915 0x15581585f7f545f52502025932bdbb23ac24b68e31cdb2de6da1c59cb81fe846cb802d32e19c6a11da85827811ea64d32121e82f5c96c5ad4edfe6b463df15a786b8bf8d314fab0c970212fb285bf42c20754b6d87dc433e18a23a61615e2fd10e1c0f2f01bf5d18470e5985563515697d6a3bed6e6d6459c58dd2379590cb480f78856353f21c04e1de24800049d4071c030df7b6d0a851d6f4c605837470e14550e0a29c8c8fb5f5545e730a7e9a2797fbea9e6f48012a1e7dd1340f4df994a48c1e8d0a0ebe8e72b92833673620aebc3fbafd6d2e9ad35fcbfa8f884b4fdbe32ffe3d29732084482b1642b40bfbf6ae2469b3fb708898bd2dcea62d3950fe82c26c1f4c0be7a30b7c1caf4f18564f2e009c42ac8483445206ac687316be7cd767b94c5eb91608ac99cda45a31660e28eac7531e2ae6242bcdb900805d596a0fe3ef1eae9df1d0e030cc7e2d74f76abafdc8389ba9d930d07f583a099bc7b83bb83eba9204d2f18e42fab1c1922c278696caac8928f2434d8b692076fd31c3530a379e74ab7ae78f60177bc441294bd935b4ca449da56d6c67fb1f7fb5eb640721d9ac3fa4d702e9bbabf7ea59fdb749adfe6583c0af2e5c49fd459193b40fc219 0x67ee24431095e4265124dbae0b06e45e9f25e9a1096cd7060b338cd2bda3d58e3ffada3ede421820608321509388ad030122ec1ebc731be847524d06f8006754096ff9a6ab6ff9bad64283f9d80498260b9d896549c8d82a1b82b4883b1545a7738653f4cf45c4146fa2263443e3ed6ee0d4906cf6be0a8c313c89aee0b620689e3426fba3c81bbee12ede5a5826adb435cb6574aac74d82b174efa537820066bb85caf48d29b0de64d4def04d59fc4234a77cbe16936fddc43cc0dd3e24be12dfb0e280e0c08772ddbe1b998d4060fe08887788b90487ebc77194e8b273f994b793a350a1549b2edcb4fa6ce89f5d997c9c6d14b15810c907062cb6d60545714ea330519c45a5ec6a5226f002ddfba967e6cf1819971f05242b3eb6f9ad0b9173e9165d25d0653c47a9b0d02f0057495b1297688f3f247dfd163f94d59ae9f5520ab396cf26cf8068598018cad31a3564a33277373674c8939e4dede2d84bcf0071741a17cd4837fbc787fab7bb742a9a4e593ffad4c49677ef729abdc53e3344d521dc4369783a751ba7f74bb91c914448c64dc3bf6b8ce816936b423aa516674a44c2223ebb90147c94b96a99ab588601c217e52ed62f0186935a07ac1 s0 (by decide +kernel)
private def s1 : Term := ⟨0x1fec8e7a4e5aa34e66fe6c0f0467e82af44feb3ee0da9cb3fd85d59ec14e1e0d6,0x1eda927c5a3ce8daedb5b7c0fd2a51a0d53b2139f6e208c46c45eb1330e4f87c3,0x424864e33c2f73532c59857496a9752709588563868f97568be1a7a877b053170,11081481,7086⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 3039139994122915 s1 :=
  jump 3039139994122915 44444843034940784048445124237870014811956963487722427741633580701230375254 806205996105053867590149338774883147948837173049463439426824070896 9032275805817796 54 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0x169a1cc2c7bb05394992d347a7439a46126456bb7525078c994a1,0x83bb8c30336291950509739396b54e2248581fccd30b9da4bd995,0x97ee35009bf220357153928677e714d3361b529acd24c267f8e70,18282390,14125⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 3039139994122915 s2 :=
  jump 3039139994122915 12214128073360779561118579407113179310012755899517927492614242973163795 221557837029531754873485519148028331933375539241931511202201703 122799221153361 47 s1 s2 l1 (by decide +kernel)
private def s3 : Term := ⟨0x11147440d4d526bb54e024730fe5026d62ee87bd6,0x5c85e8901f6fe9fdbdae05cc05e2e567d08126bbb,0x7ff194792e85560e81598df0d8acf8a2ed3f48b7c,33062449,28201⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l3 : State 3039139994122915 s3 :=
  jump 3039139994122915 205686582392998753454394014027125684888442153331934688920547791427042870 3731046049892135295497776602402029518867817030014027085625517240 334245784112100 49 s2 s3 l2 (by decide +kernel)
private def s4 : Term := ⟨0x6aa255b31ca4f752f48a05c18513,0xd46de7c4aef794efdc5c9135c6ff,0x20f1e6cd8850aad70e0bb1be840fc,-96010090,56352⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l4 : State 3039139994122915 s4 :=
  jump 3039139994122915 36325160873961452953064106114809341709262956397022129784367682760737683565845 658919247010170947597446911157902258685618485162458484943709580204641 1093125533877601 50 s3 s4 l3 (by decide +kernel)
private def s5 : Term := ⟨0xb1c1accea6aef13,0x79398b1bf900acd,0x10188b3f6a0c05f7,3854,112650⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l5 : State 3039139994122915 s5 :=
  jump 3039139994122915 242721047397135510670997514683165935401065342441703712973307997470 4402831699475937739031811474040711334084518898652467752930 9217937381808100 54 s4 s5 l4 (by decide +kernel)
end C8820

namespace C8921
private def s0 : Term := ⟨0x3527a1f2051ba7accf6763344ca2a73b27db3a95a83ad7a8f3fb7727cab62fd7ddd397aa5113cc780ebd1473eef52f80676fca7a155b5b4948f4014afc7a0dd8dc4806261a8c2084ff51721415d9eedb32a8,0x4d4618929db87601f979006500a7b79e2d30bf749200bde2884dba2cdd5c60b86cb5cd76464c8199350eae98b0ec143f9398a4ce97bd95b0ac3982b1fc9ca5bf2aeb6543529bee3a015ed3dbb43242223d5,0x481a9763d40cac0240a4a64c785b592634e89b32cad6d5800ccbd062697772bbc33112a19f90b97fa6c324778bcb45b18d7179d33fb60a03e5bb816fa19acd25f6801ff065dcdb84b815a6dac840d2351954,-170705424699,2068⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 14113424506211249900395 s0 :=
  beginState 14113424506211249900395 0x2746267a050532b639d92b4988d0b36c72d47c7591ef34addc72d2d191eeef9f493307bcdbc14ad9d14359ffc71283b09338f59e2e7e640355761b36e6779ef458c4f4aa469db1146a5a0d63363e231228a5c86d51976a00fb423c72d139060298391df17995dc1d9807396ae6564cff28b5c1a5ed35d08563dcf414a1f2f21fef7c19f2148437621a09d653d4f4298adba2af1c3b937a92cbfc4d1e2ed74296a7152b50e1dd7194972117ddf25225f7f08177dfbf088825f1602d36bebfa6b4b4409b611e36da2898f1aa96c59f3721ffa18f6bbdfbf4e08090de23c38f4c1775561ffe39210cf2310a1fb5add87458a9a1c0406e7c13f0b9386218177949675b2b3f528144348 0x16b7cb436321bb79ced4db626cbfd078727bcd6f43eef7519688c3db22e0bc3117957a0931267d23501520812980d398db94f3d4003a5a37c6090da5bc263c9f8b3347530494f679899d37e55ba925782e656f70043e0066816407435fac8e0892628d093acbf6254e3feae828765c4b730dd15b4da1b356b73066ebbb2bc9233aa85dabf87fcafd907f7b8508c2f7fa598c0dfccda8db68e2ad47752041c904b298f22441f8745be5f12438cdbf1181e348b829bb92cd749fd48693146fa7098922cafa387ff42618ab198f08e03b19719d2564f1f5c87b9e7e85e398832d2e2e7286f980da3c4de8d63ae632d6641cc2a3aa40dc86cf31035a76ac183acd6cb760f9 s0 (by decide +kernel)
private def s1 : Term := ⟨0xb6984d72019133640c78ee82ba836c1e04ab1372825d06b54c83f78412f6fded4bb469ec1ad436247c16acaa72e3edb76c895f0f411654a78f2787c86c13fcd51e66f9736d9bea548,0xf45086cc707073837edf5248d9c42cb906abf4d8360c2cf05cd7908acc906c657118b408cc6e62ff3ce164031b612e14d526210d6f25fd2d41ee1e36119a95cde8657065aa04415,0xbaf533249ca6f46b5775785273ca3b61375a23ca9147277aac43508e550ac574f3a52e4962c6cb3a1229d73de24cc58015ae40021bf1e30c305a576872371b92a31cf63e6a108b874,-31043987139,4061⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 14113424506211249900395 s1 :=
  jump 14113424506211249900395 101844959850109611119916266018519594744123439295681690159158233286092573103884844 857281277382576472843943442164734876107006141604811606568542188185495 29140342021665959240601 75 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0x9b8484b9c7a68404cf27d009ecfbc136736553c166ea1d3a04371b023d2a635b664a0ad3c9fa0779183ac51661d820c2c5f60e34ce9e7da5f6f02137b40683,0x4fb19926ad16f201e80915a7e6ae3f91dde3546446dfd9a84b1419875475a29e3f8f4846a78e3d6c9ce084c28c145bac6b0c5ca1fb889fcc09444dff4b21666,0x3941c8861c5b4dc87bd330c20dd6a916bf9fde390fc404ecf58b394a3d49965ac701435bd130031e95a09a02afc1d9319db7538be76dd84d4ae9a9f249e9efd4,-152071139739,8052⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 14113424506211249900395 s2 :=
  jump 14113424506211249900395 4095933876145008919091002585112334502311453124536982414484575010655816204195909 34477576804821941248639294080487212870349280458555042964993458328550 963729137486397405321 70 s1 s2 l1 (by decide +kernel)
private def s3 : Term := ⟨0x617b4d9045616f862b7d4492a4fea140c660600f2cd33ac77d4f6be8362dd76f64421f98d618838ca0a37cf9d0195ab3f9659a1870e99,0xad78c67d7be3214bac8108dfc5d56b9ad460945e205ec71be59dc0a029f038b0d8e9b32affda22eaf4cc12782c0006378db86953200e7,0xbb130cfb42b6e76b7478f218464cbc8f33fd6cd8b67748925464d7ad2b75c1efbd006a6b59fad58fb18695277ca1a9522cb9fadda8df4,88532455774,16029⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l3 : State 14113424506211249900395 s3 :=
  jump 14113424506211249900395 25376882685138214347194993213702060503932029641587718072196415516414319243321493 213610240863378979758036062020023741340561477142741926118110453542799 23125631541518464988121 75 s2 s3 l2 (by decide +kernel)
private def s4 : Term := ⟨0x3f0c9431d6b6601f61352d0435f5a58a1a22eca30bfdf4968bd4f6a369466efa537fc0512a1a3847ac615da25b1,0x28ae0415485948da0a558f58660e20de222088fe4004d38f66fa6b77284c26e320c336a8bb58e7146713b77a6a5,0x70b633156b1154d0a28960d8e49a11f82253eca3d35c8ee2baa2549f00341691e68eb60495b6ca4885621233e5d,-119784245851,31985⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l4 : State 14113424506211249900395 s4 :=
  jump 14113424506211249900395 242481036190795253847898047728264167465375106286010793415310358515202335967232 2041087283579227456081954370674781436134578194898940999450557317170 7837995725375265939076 73 s3 s4 l3 (by decide +kernel)
private def s5 : Term := ⟨0x2248697f875fec97b9061813cca82d88f56be9b6ce7808406c3481cbfc72b68977b27d555,0x1f918d2d35b4dd9d2beb7d323aa8d44650276dbcccd3e55cecd94c4438b785264f9b2df7b,0x2518a0220ea229624b1640208123ea3779220dafa64094d4fd40e9aa9c0be0b3c1d5601a5,47834873069,63896⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l5 : State 14113424506211249900395 s5 :=
  jump 14113424506211249900395 16375973386919017835997075312329331051591979107949546693660036723004182869214992 137844969492674442861024878346196527727189446827107323338879390992471 14348265554092810714201 74 s4 s5 l4 (by decide +kernel)
private def s6 : Term := ⟨0x46effaa56adeaf4078a822c2d69461911f08c6867e2d06fb3e5572e,0x3cf657a719f6920c7c4a994c128767031929878a2982c5b8ea0d005,0x4c8f436c123acb0776087c2eb98c818128d1935caa9f07b7781e0dd,-42031682811,127721⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l6 : State 14113424506211249900395 s6 :=
  jump 14113424506211249900395 14622082369400704445443788535903988535454230574552310788521524189182653405059372 123081568985660464390580161416354061768598176075317359294764792394653 2288175081527341478761 71 s5 s6 l5 (by decide +kernel)
private def s7 : Term := ⟨0x458459869675d75c5cbad7b60587fe04c9b0f,0x9997ebc88ff694cfe9675686315ed50a07c65,0xcca5b23d98a64c7e611baca67dbcc2bea5965,46916496641,255371⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l7 : State 14113424506211249900395 s7 :=
  jump 14113424506211249900395 15899664660496047849458562274948611648896580701135575917390610099596710182052131 133835634577944124991082913293470313809159121358587018702220522354660 1766662359924512861721 71 s6 s7 l6 (by decide +kernel)
private def s8 : Term := ⟨0xd654573cd811296c36d,0xc349c3ada6ff92f1502,0x1b70cec0c55c024c5765,192218253854,510671⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l8 : State 14113424506211249900395 s8 :=
  jump 14113424506211249900395 48378584653266858391102563201563520666097544598150930228935699683193500839687 407227367073964104600371232578036006142633189284399865087565900469 2201157657064964282881 71 s7 s8 l7 (by decide +kernel)
end C8921

namespace C9022
private def s0 : Term := ⟨0x9757f656b95a3b534eaebfb19390fb286767331d6ca8cbad8ca222a635ea329497b4854eaf90deb3209b1ba99262cbb24258334a37de959be9168db36e,0x1b6fe54674080c2c2b4519a15f838ee68ce72b37e4c4c7e54202f5851d589463b15d09a7c359e2196e323a5c927e844d232bc5aa060a8b26da1a1664a67,0x2c6f5adde2d0871787a4eac71780ef1bf5b8584a898a90bd3b307282d172d696b7ed1edd137e8a7fbe82e52200967a128effb8b8ffaaa3b30e0d22ac6fc,-1044523471,3609⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 541465701402326155 s0 :=
  beginState 541465701402326155 0x7da6960b2bd52e0122ae1d985e2a29410a708fadff9146dc500d644b78d62a589465bb70809d7fb2f0bb76ed7dfe1b57965553001b957adb24083af8cec9e7640040e263af0cd7ae84cdc451b3b87ab01f054948bfda15c982390fd530451b6803d07f0fb58ac16e0f9c5f7c53851c5a37fcaf5d2ca8ac037b87795081cdf49403c732e51ded3f18c50ce9b9b1957815c8a180c77aaa2c5a336306d3d71e68db320a8a648df9b9ebccc0bd5741395c20b16323df95ef7eda4ddfe849d993452549c43f450eeded44b6756fc0469547ab5932d7adc10ed90ac6544cca472027f01e2fc9a7daff2b22364fe6e3a6424c067c0f028b60e41ad050fa8e95733d5394aa256e6efcde48ebab0c4a729692ad41d16e53febf8090ab83170640926c1f5a847f3ae87359868c0bab32521378ee75f495a2d84149c8080e8eabb9d1108c64067b350ef1e33e66bb011dddc431f92f387f65a93cfb29b7aa2fd064e314720d208789957ee65f35a517dba1472e1e795b3fa0df58ef26423b3628b40551743d60b2d35c1e5d6cbfffcfa15009a19963b2c29db82eac9acaea79af7b9521f8078998549757622231e361966243bc79ecc67064ed30db0db17da48d804a254432246001dd6784c2 0x2dd65bec516a31b07ca7b41014b6c7fa690e2c8a56f5bb6ea00db5ae4d9463ad01da3a81ceb83b066a1c76e93843087b73c99adf0d10efb3222ea874f8ad9705ed72e05cb0e7f6bbe11446cdbf7fa08d1b305292c4899fb202521f9dc0b44b468a8c74ec06a2f3a87b20588c4a93d2a281ca33518f13e7a6ea191e6138c19e27be4216192e2b025f4f8389ade3da520280c32033022cb7ec1de59d48539860078a684bb0626528c55ddb49f8caaf61c40017831f2562b6b38de5110fc83244f8bd53c739af3db18f1c08f99da0e8a2909b3bc32fbc55c115cc19ea25b55b5ec23a05f4b8d879cc001ddc526c1ef36454ca62d4204c9588e9f07ddd78d4a4b1a80c90d40987579034038dcfa15b0ec8329a3bfbbd9f513feeaf783cf9184800e8ecd063b2a9d157afd726723afe1ef5896b17b3aab2e15c7671b8b2e56f91b72d6b563217ff088e69dc8f5419808343e0d3e94017d722750429e86f111fe3efe1cceef9c5b05b1c912f7d0014459942dceeb2765d0ec14eaa04648db517d45f4a616a5c0eaef282aeb9e7adfd15f4a2aa97ad612dd3e44e9d7f07807bf217ffda008a55f3d220cd363e39f03f085116f7a792109419f87ab486d5d356d542ad8ccfad29b s0 (by decide +kernel)
private def s1 : Term := ⟨0xad7fe4c11c7bf4ed79b1f6668a648e214eae022aa306980f53008f4379a1b3b5d7aa955c5bd9210e08252982fbfb738518a9802cf93,0x1d0fba446789ed4487452ee6d6cb1f0bfa82f4aaf113d64bb4357b5dbf5e1ee28da57f1ac881d5f18a028d3037a6e7c4efa4040dd1b8,0x2ef4a8cbb24b45d10e55f30caac801c080b93bf29cc3dd851f340f0f1370bb2ea234edf98ec958f665605e6c1be7ab9a9e8dc1cb6c7c,-1400816119,7158⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 541465701402326155 s1 :=
  jump 541465701402326155 58576498723524650535221049025918989636623314906680277628910194898181403723589 79604557618988178792811815753673823990930180208845872691525041122700 1091029281469887841 60 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0x16ed6728460e497d2d2f183f08e6ca3e4141e1f1203b6133e8dab9849b82c03f08504ad8c95a6406e6b4a65e4ae07,0x172c66da1c87b4797aa003151e8ca97af4ffb56b0185a2f7824ae3fbce0cfd69fabca098bc667fe853e986703042e,0x1b969e6ce90e72b886b9685e7174c02bf08f90ca7095648f3c0eca7a60c28a5f101693528aa093dc875e8771a51bc,1018554861,14255⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 541465701402326155 s2 :=
  jump 541465701402326155 14662707215796512534622173590404265410526068687671269617296334141988462579 19926392782869860937883004819453692264708667570006965302163267102 1962285799250222161 61 s1 s2 l1 (by decide +kernel)
private def s3 : Term := ⟨0xe0046e35ef507c81757f9cc223736da3dfc3e789eafa5ca6f5eda835dab819f794b1c9cbe73d1,0xd6465431382101d77a78f6c70a5c701b82f8ad4c6bfcca318ae7be8fc760abf7690775ef7bf45,0x1ea8ae3d9fdcee52cc4e24074af1ff0346735ae445913e078e5f6824f030e5bbf7ec15bd76605c,-426737666,28450⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l3 : State 541465701402326155 s3 :=
  jump 541465701402326155 1926163779379476811436192400995196971525860030440489404223020944010852847217 2617626845246092517900952637489579559633432871514442200248840032885 1037454004866729321 60 s2 s3 l2 (by decide +kernel)
private def s4 : Term := ⟨0x40a81b09e9410423c13795b1117c63b3a8403f2e2a46dfd63a17043aa456275,0xde4b362ef3fbe1f6153a5356f224e119f5feaaeac69600f5801a7389dc37b8,0xc21a9f802e0bce681fb7fc765e8936158cdbfaf5844d2f1c2cf20dfc2591817,813381689,56842⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l4 : State 541465701402326155 s4 :=
  jump 541465701402326155 259709381072578532412486569216890925115294311114238568491263277536949559548 352941040183424638456197074390229835221377875769878287843740882882 182105035583127556 58 s3 s4 l3 (by decide +kernel)
private def s5 : Term := ⟨0x16d7d97f74abacbd62e31eeca82a5a783d4e162f549f412b,0x32de3243c3e58a827e0e6a7f663853147d14ada49da2943a,0x152418567cb958c1576f3a935f914adbc131054764e75f347,-1310172031,113624⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l5 : State 541465701402326155 s5 :=
  jump 541465701402326155 2342835466839517062066172860323353081978094279071661000943050706057660949113 3183877237048581145416018201365510700308172564664665935103241332448 661589772000492721 60 s4 s5 l4 (by decide +kernel)
private def s6 : Term := ⟨0x97338ce4fa2e7fdf24323dedd33a9adea,0x927a35d1c85b33a59d817bd9f0b9b2e00,0xe3308c55ca8971928124bc640ecc8e447,-227023391,227187⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l6 : State 541465701402326155 s6 :=
  jump 541465701402326155 3796656824885691756984267996830076861649860815179777349678989039758918343802 5159598022453329411956572235904867180373252007444507348003418538419 1716550750814664961 61 s5 s6 l5 (by decide +kernel)
private def s7 : Term := ⟨0x12a34c80df367e32fb54,0x18a3d587e3ad4640dc5,0x13da251fa731ac3e3607,623611886,454318⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l7 : State 541465701402326155 s7 :=
  jump 541465701402326155 26604444503910294328666177900146299441593159535644239635267319723481166211 36155029433026968655952762672245295847123766378478268636409888519 51539620061138881 56 s6 s7 l6 (by decide +kernel)
end C9022

namespace C9181
private def s0 : Term := ⟨0x18f69e3a39ed56f678c4be5f2265174fcf5d2a8781dc805f68b0ce2fb47fed58260c7e882739394020476d7502a7589e75f5572cb33730fd09bbea1ee6a9a23,0x1fc4ec602b14c5523f3fcc237669410a6a236c77fd8e9c5d0a9113c1fbca119542c8683b075c80b16c8dbd8c094a02531b6d01c11245c15d0c9a3cb2504cd33,0x4bfcccc0e2504c718f10100f79d2cd7bec6223765975791b5a5857a33b52b9657493db0681ab852a2ae55a116aaaff0f9c2a962263b233ba873a01e35dff500,2249962510,3336⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 11934174712147369539 s0 :=
  beginState 11934174712147369539 0x12a80c544504995b3de1a2b9d196e60738616de0def5c7a5085b5d8fadd9ed775f5b903d4befdf72978c547b22d5bfaf33d52e5d9d036f3b48313e01684385632066b986c1a4797e64cfd5f7769724f2a60115cf5c44c17e0f6a20d81614c716b90e5515d43b39822c24bb26b15b7c49b44696e884d5c5bcef4eb7466dc1cf3e9a88257c05849c07d1e06a63571b5f49fd43216806833d9bf2ff2c92fb9f9d54c4fbf7e0519e6947896c55d389030ff06642725648f8451582b116fc1040bca004c37579e98c522bfc5ef166dd97c106f1b4e8aedd2a0e958087dbe838f7d957e792c764764f4b138cd4ba93151b50d7c90b224f066f8e9d3bf94630d8130f8cbfeada98b86c676b5979c57c3e1cb0dfdc2e08ddbf1ab223ac9ee4433484a468f122833c8283bbc4a178331ef0fab5026c7ac91b18f1c44be9c5ac665e27bdb7c3654e5e720f25e29f7bea2392d1dfb1b5f799b944f7ed3055788cca49b6df7ec9268dbb7b673b3fb1ead3ea9e99ea7364559fc950db00c47ae338d1136980538214846356d30f7cdc10e53840db36316bee78b9935f9869d328dfd308bc638cb3aae034d23 0x1731e497b49f639a690ba8b75a79bbffe0fd9b2e91fa08117e283d262574e31a5a0a7e73a2f35302da09a9bee6658ca735c78c8954720fce92bb33d0168c415b9de915a32b8f9e9a5874442fa43791465311284abc218609b49e00aa924d51007e875a74ebe04ccfdb613c2f495ebf8eccd3f74bb8d9aa3ec7a0f0672c4c621a5963f3c698b30a2c903ef420404746330fcad31cd32dd233ad8ef08f36753f6a818c9e83d76ed71617323ac6f160ac8038aaa2cbebab4b2da2a3ef162b0bea554bcef49093c573003e61479a563754d08bf3c36fed67a2cb0e163437c4914eb4f91b952727960e7c8c3ece9bf140ec9b24f3c7190cece1e23e04604d47e63187f26e7468e46b1cf6bfb52b9a2f9f9332266197625228ab1b4144b16eb2be01f6ad268f0636bb8159d87d338534f7cb32c6f5052080cbe24d88c6ab329512450112aacd8fbd5560b4871a2a268cff82248bc89e3e8219be4806ab5485c53cda3876c952e55807412c112bc27c53c0d071da7cae01c86768ae4f2579bd4cb4f344f27ade9a8d2f3b90f3520f172252a9e2b73996bf745729318b733ccaa0412587433 s0 (by decide +kernel)
private def s1 : Term := ⟨0x350d7ac181423d377352a58aae164662e524aaf9ed06fbed6faf417fa34bf8c0a470f7731eb3994e4a0aa3f2269eec837e1870a20599ed4,0xbd50add21f998df7f7b924d69ea554f7bedd385ce6a067fd7169e9a4fbd39c578e4e163a0a283f53d67e023c448f219c1de28798a748b07,0x114e47fd8f12136b3b19b0d5b54fdd8958f6498380ae62b8bff881b111995632a3e0adfb286f56356b3a6b6a7b86372929503535acacc140,-5341487811,6609⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 11934174712147369539 s1 :=
  jump 11934174712147369539 2344826499219783517252408420899791156802176326016590415489398260401182653558 678757306733314875965346745759123308866403652601047313887642025524 5062331296405500100 63 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0x81e8f7a803e04ac49286cac5f200ad95d26162114a5aa920770d97ec045b92d6778700a3f5d89ed9ccc5139c248783b,0x67e4a7b76850fd94bf0f8951b7a24c4d05b199fa6f84bba28aef598c6c437ac710e82c05d1d14abd6adb01814c57ca3,0xb305a5baf0eb30ee9b9d90a601d64c8a5b73de6c2c2db9590c07256bb682036794aad25a771a766e770d03c53b1e740,3416184190,13153⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 11934174712147369539 s2 :=
  jump 11934174712147369539 43748891885443148921333932175295026801456980769319282428095569363169154812089 12663998824054157620881418701025442821558691324364220656377127673473 28531492035061571721 65 s1 s2 l1 (by decide +kernel)
private def s3 : Term := ⟨0x38d4c3ee662d9e53eec0741430897267dae86f67e779f01c04821643759ae7de5d83d33d5f3aeb1,0xd6a574a3d8fd97fd863e877f75d12543d727a9ede1613251b2cf9600ad341c846dd072c53777577,0x11af8dfbd8b6294fba7f02b75046ea5b99c815f4af824c81cfe2bf6488a77b4419616cb607c271d0,-1697701682,26242⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l3 : State 11934174712147369539 s3 :=
  jump 11934174712147369539 17040673852274281532225460662958176089671922923669564990122277401446731895018 4932766621640935379226035955038537793449003140940309739491119102954 11670314420005956100 64 s2 s3 l2 (by decide +kernel)
private def s4 : Term := ⟨0x62272fc68c8ddf164e714798393f22575f1faf3e684802a2269bda89ba0b92c9,0x1bc5d4684f186f3bed358a730bbc090eb04ba1b0688c59f634b0321248076749,0x71317bb5afca83729e8f40fd6926fe58401b8ac3ac0df8173d07bc36926d09b4,-1635227090,52422⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l4 : State 11934174712147369539 s4 :=
  jump 11934174712147369539 176597114925960662161547065699545433287976551953182107592065316635447639418 51119595477065399474593283258365445417571128082927043789140494566 2882191001065629124 62 s3 s4 l3 (by decide +kernel)
private def s5 : Term := ⟨0x1a1e8911fb5021aee39108eb4b83b1a0a4689067c0abcef71,0xde85521a010ef9d86ab8a777cf6e369cdd3f160b92ec709c,0x30ce144a4def7d74dc81ef8813b124241bf894e8ebaa8d09d,1610915593,104782⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l5 : State 11934174712147369539 s5 :=
  jump 11934174712147369539 38703698036690872820313984211462799620201491615147449145391122218753444952172 11203565743028317947506182407396050018849258684734787002356371953866 2673967635869868100 62 s4 s5 l4 (by decide +kernel)
private def s6 : Term := ⟨0x46a81b7121e8319d4bbaf7b2a7174936a,0x131fe5d008cd0c34b507bb26d1dcbd95bd,0x15aed61ce2b04615849653f7cfeabcee8d,4047523093,209502⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l6 : State 11934174712147369539 s6 :=
  jump 11934174712147369539 14922144891147910585488374601742179474777433562683614123297800434148071289 4319515699933452310053265717291926449022269658806760646319659874 2595049047770541649 62 s5 s6 l5 (by decide +kernel)
private def s7 : Term := ⟨0xf5906a9cf9b3b9cae,0xa8f309feed634cc1e,0x186a47b24b3a157375,-1826859386,418940⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l7 : State 11934174712147369539 s7 :=
  jump 11934174712147369539 30112918768629426070830837620904774749767567758208011076004195830668940329781 8716791476075087956504605505736941208415732037377733187934267348945 16382443188368286649 64 s6 s7 l6 (by decide +kernel)
end C9181

namespace C10529
private def s0 : Term := ⟨0x1be37339cdcf2f22589c699d6b43f96c5ac510e309318f87b646cf189a546115f8bf049b67bbf97570e9204dde37dd5f0e0f4be20727f8db0158dc3cdce465df686b028ef133ce37bfdef832b158e8c4455be24dd63453c6c558bb336,0x18fec6efabca975e6dda6332ab7ca5d1112b1650e83534ec6f2ce34044251ce29418ac6375cf244dc7fc7056420b29dec6355ecfe01b5191151587257f343571a868c366ae311f69084f9d82adf0d120364fb2dcea2d5ad04bd33eee1,0x5360920e088b51a5a4672389cacf02b074875b8657bcb2aae3e58abffcceacb7bfb39804a5a5fc20265966f4baff059b33ea9b5e40dd5113ab853fd0f4200c19b0495172b8de93309295ac26f775840434958682f7a2bd2660be08400,19209532513,3668⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 349158892160796984771 s0 :=
  beginState 349158892160796984771 0x68ef7e526ded0521b214bdc49c555830d0dfe5f25a09302b3d0ea4201201f792e26bc3c063dad906230732b87a83dbb925bcb6d2a634d5245e9b40ac4b76f9b77e27c98de0224e0365957a47fcd68e27b3225964fb2cbfb2abf90a3f2e69193ecc25f7bb4f06534d7438e7f85383c9236fe053158ac1869260d68d42c586e3919e011c4630a2ce32660df3e57e91172dc7af822b13a6fcbc211277ab7e9b42a81d5af3f1839e938ef735af83021fc3c9be0749afd2be2afc385c09f8fb1abba45800cc843bffc7033a8c783541d2e685ea76c4a4589e84b7323fce04cc4d83141b772fb0134c30e46d2192deae047639997f6964fe2193aa53391431e1a4f86036b11c00fffe5107de4c0d1edd2a6e5f837645085a8365406d9719270af55a1c2078e1b95ccfd83e52009e3fda98cc6e53c40c6655025fb364b7dee1c2b65767da7aff8fb5e74f5f5e4b75ba38fc29a3c9dc4d2f5262dbb3d5abf62f5193370cfcdc9e3dd6274372129e0f363d4833aed05ff67fd5f89c087aebe515c20001b4b11636afd53c6f88aee6fb9389827a8e3c2adc2a09103b2df61a7d58c24adfceffddf793e2882fd3a8bf2f41772c345fd5b7f6919f2b4b81c9f5b1820f39f0227605cd814e39c92a7fe2a3e916f736 0x181ea0c408d5519c2a094caf21b918814079f380be35df92b2fc3c61d0ddc6419e2b342277b50955c3733c022c3878423f77b19594a00bc52e1fdc351754cb472e40d1d6b8a8256ae093b9c8e47adfa51214479247e7639e9a4f7a2f7c734fb5f9b9fa055b77b285c62444da7ecbef18fd324f364f058d714981af7fcf44c08e2864a349965d111c5ff7f66366c6d96677f7bda8e939eb32cdd26d185a1a7acbaf849c5c13242019731a956c9c9733dccf24453d1d89cc608b911a66fbb0ee53417e1a6e5f31b3c9ae6a3c10a1548ffd3d875145aa2a96ba197e4f36252e4c6a4cdf44fdd09b9434dcbdcc198f93968d311b4e4d9aca954456da09e5c1918b18bf33eb9b64f26150bfc04c46712d5f95436de52bb9f2b80af37be4fd11ed222ee9a3245c1cb203c943e974b21457af7358ec3d153bd682742ad6e784fe0dc633965bb00e5a1795f07e1eb9a39bbaf50ba1cb2684d2aff49a1288589b5b815fdc6a09f8d055ecaabb9f9d4649be842b5ac674e87bb773e334f2dbcd1fa82180ffeb70dd8dc1d8430c457485b0cb6ae8c3b75bcbd42f8dfe246e85f2d3ce36364980a15d4c9b9978f33b141e2d9a0bc682d1de8bf11a0487f261773ad396909399b402e1a7a73df03cc186e1 s0 (by decide +kernel)
private def s1 : Term := ⟨0x14041e16f6e1697709175a6961a48e2c2ea2c59d3505010e18517acf12002cf65b7b38b9302707944022472063d00698f55936228559950a88fe26930ebe6708082fec501c120f7871271d3b01f48696f97146a7,0x35c090ff4d2d25a53b3929acafd1f93799f6f691f52fc4a165dd543787460da049e5a6df5b08115561962ddd0eef85e11dc6ac14598c148ce708783aad2f95c0887046c5e00222bd669d7433319988be764688e2,0x42b05be64030d4f764d629e94f58329e80b88f859594ce22c6da824cbf5e379081c4838f1bab8213ef5647165aeaad33f4abbb81995c5b8af16b4aedbc58749c86e7f975619f9e7d74e9a5dc430b5a2a518d8400,29142174565,7267⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 349158892160796984771 s1 :=
  jump 349158892160796984771 2797158412941346977888787833380662055034279456845674900056624511354867890547753 149694384620162555026179831007280897470326854412447175556476226111738 369006139368004095169 69 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0x7d96f02341c10367dd72ccc9d5a8c5168dfe832964880be98c9a34f03a3b934284e3cd0a2d096933f9d388fb2d368fd3ba05b06f2f58e12c7b17988cb66e9804d6a7c8f97944307b0ace19,0xf9077eeb0091bc4230354c41ec2a6767e07c228125f9e4ee43de422a207d6c9e2721759feb1d1ced467cb03a2d307bf041e59a7cb9a7f8791d2c2a29adc640cfc97c623575ce82a78c0928,0x172d34641a8854b91b366ceefc2cbe89af111ee7a86203b0c1b406e826c474702b3ac65f1d25ae7761e1cedb7cde59a24e53d6176c4292645dd232f201c7379e227a1e1af2d23121d732400,-23425745999,14464⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 349158892160796984771 s2 :=
  jump 349158892160796984771 70024322894344929146292155288228550540307094125427534871690578722639049915669 3747463095266719271076425728255791851198553574561099296398182345996 849266338376932939225 70 s1 s2 l1 (by decide +kernel)
private def s3 : Term := ⟨0x7612d4bf01ad080a2bf5bffa3dad20595b8e5ad01f2d9e7f771fbe2e4b63049edbcfddab46341bec14e13765402734d1a1a39d4249bd502db8414f55cfe89bec33773,0x94c923f5a1634a68d9656077e76afe67e29d1dc6cd8c8d3d7e02af71cbab4840d5c8dd031c3c4f8c697142a2f8e1d92f24231a0fca496ec7a0bc14e1e311a8cc099ed,0xc771ce90464df506d2b176604f0e59a5c281d1bcb216992856feeb4d11246455c0c6bc2809c9a3d05631de7b1dcd42794e4c4a70793a6cce320410633527d2515a400,-14138437202,28859⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l3 : State 349158892160796984771 s3 :=
  jump 349158892160796984771 1785681910522118659860441785173264369351929774363401341682252939310902512490323 95563609656944310420926347775510884088602593136499879286945528057581 548765575609664508001 69 s2 s3 l2 (by decide +kernel)
private def s4 : Term := ⟨0xf02ebb82c1b5b1a607558748b563b104b05e6a67a6766f229c17a3849a500d13528631ae5d27d0e64135395c0bd598d0059a959d59ea886c4aeb,0xe4d2d4c25f2513b6c5e0d9b686cacb903c5129de01b78f93d23cd1e70568d8df38ebd97dccb9dbb1c0531d10d37329e561984a7a2d1d79498277,0x1267b72ebe0b8c790eb8d55e472e5cb9965f687357fcc974e58c0aa9a6c0ba4d8506eb2f87d5975a048c439902f7f7bc819fb26a009bc419f5900,31845438982,57650⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l4 : State 349158892160796984771 s4 :=
  jump 349158892160796984771 933185412792896918197729394588590887191245255945021444207644835684063898872358 49940902688329171339479382210038051657048199957060612997120286142146 199895406514897588804 68 s3 s4 l3 (by decide +kernel)
private def s5 : Term := ⟨0xec59710cf3523fa2aa192b065d1c7e11eeb9d74fe3e7293d7fddc0e8860bebadcc38a9325ea8104babdb6c1c499e72412e,0x1d77d8573aa3758af2ba5bd904fe1718f6e3e7ced30fe0e59f2c07d7543168658f339eaab0c8e9bdc603ae4971549191415,0x55b462ed572104cd49558f1de673815490a1f1b2aca42e1f0624c25f370919b82053f47fcf919f707cac7b44e226611b440,8248921561,115230⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l5 : State 349158892160796984771 s5 :=
  jump 349158892160796984771 43962919806235353022751724419377614624594357005003867043289516683921107446370 2352745627867288346011412854558732058936824403053548539211350710896 1014131983956285196324 70 s4 s5 l4 (by decide +kernel)
private def s6 : Term := ⟨0x6bdb427373b38d05758b6d8287e443648e40032afb14eef4bc9c66c666f945e5fc8c949323b42ee19d,0x103f4e3ee0e6b1f585459171181e41412b24960b0b3d6142a691830897f76203203bb20c89e4e43c169,0x173bfb65c593536a2755c51d74ac002392b8cb117c36c040955492591f18f7079b717c3ed617a3cb840,-4219206698,230394⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l6 : State 349158892160796984771 s6 :=
  jump 349158892160796984771 57323252928039550172239710680134724775760039896146952985084723658123968729039 3067745120114777107297542352870251122055099125499734618092845483243 68044706919530676721 66 s5 s6 l5 (by decide +kernel)
private def s7 : Term := ⟨0xadab212cdc779bc0ca3bdf8827cbc5da25b477f6d294308e335e69e78d10254d47,0xbbe60470884ec4d4f7f38fd66520d2e3b3428faab08ccc3508a0484fa6b0bb4c4f,0x18138153fd5d6c4c7830e60b24346108e1617122342be7c084ae0d9bf39b9942690,7508687278,460724⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l7 : State 349158892160796984771 s7 :=
  jump 349158892160796984771 182810545860373413946036569573672364722855195402588536543856622803134154739586 9783397335679761243962535490269973233873015123002291166289215387902 17801705160448063204 64 s6 s7 l6 (by decide +kernel)
private def s8 : Term := ⟨0x1be306b804f42889390fcdca85d66b2abad3168c17fd9db035,0x737f6a5bdce3f6e8464ed028303b176906a5b472d9a5a90c53,0x7e0993b9a3e5a4a70cc9daea7ceed294602411df92c5e2d164,15446813254,921382⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l8 : State 349158892160796984771 s8 :=
  jump 349158892160796984771 29245770914040678824380117461734323377694018718144880957110206291389701972306 1565133980065135559863980380702680199595082604819623183051271255850 56380384638799049284 66 s7 s8 l7 (by decide +kernel)
private def s9 : Term := ⟨0x962f939b5c6066397609d943eb3f22bfe,0x38ff492cc48f475c3fd4af5fa9ebdee28,0x9be7cd9eb771e9cfe5fb592393ef69d11,-6937322559,1842696⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l9 : State 349158892160796984771 s9 :=
  jump 349158892160796984771 224877917653890769744399263279893149362029077306515344313724724638219037312634 12034699694560573845005294002809752431912052474750590926240849431680 238604039703950068516 68 s8 s9 l8 (by decide +kernel)
private def s10 : Term := ⟨0x30cc7193c2f22cc33,0x2933862da0bc8acb3,0x3bc217cd208191d91,-8527094474,3685326⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l10 : State 349158892160796984771 s10 :=
  jump 349158892160796984771 54591365411831354776841483075878987295887822507913818827571034814777985137855 2921543811422981782742586278432751766666837123301851234038239592933 48126444287610308481 66 s9 s10 l9 (by decide +kernel)
end C10529

namespace C10735
private def s0 : Term := ⟨0x3171bdf98a0075d60c41afa7af0fba8eac915e740c045f5630b1f9354d60de1025c5c30e46ca3bbb36684f6cb7a055df,0x865b6f97ec636b2253028a5a03c17d84c6de013c5cc33c72a7c2fbe284bd3329991f19bfbb0adb05eaa7b275e2f7625d,0x35def3abb9b185b3bf8ca25df13f258c80a56569eb523df67e74430a12e72b133f1ef9dfb5cd844a99f89f06d919303b0,7592017470,3403⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 24739087434692317995 s0 :=
  beginState 24739087434692317995 0xb5edc1e435410d054ef4f8cf8cdf236327154500819985c36147cfc43dbed8e80aeff579f52b03abdbe21e0dfffc883f582624655ea251847fe9a890f13196206d64f14bc1081e3d66cf149a7f63cc488ca7fae94d5f09931ba4a374425de3a5415497b69259d3fc748707137e1759c217ee2ae5fa3cc2ac43574c1ccef4066cc8e8d8e121741338d9dcf1ff85791c64377b9e6b90e3204f3029ebf4ff0ef811954f0730356cd8cee52fb4bf209b436be7ed63cb3dcecd5e67432a91176088c02d13c0e3628362aa0d2d6ae06bbf5e57b9aae3574512d6e9ec09bff566e3fec740f90c4179abf79aba04e2cec3924cb1d042f2d4f5d87ba59b4c5263868d0c6b79dac8980d731fe9ba973a6f674c2abd44df6e15d67b611ae3f5928f82113446f1c91fa46262051475bb11ddf91c2c71ca3c3ac593523e3d753f10fdab8a762fd645f421e8f9971369e403594178654eeaf84103642507d38d36f1550052e8f0efc48c15c30b29ca850da5df5ccd31e51da5f3b2dacdbe6b54cce559139f07020eb131fb68bd14a57eb996f060d045f02867c569a888012c2377f8a39a3740ff25942ee7faa99e4a4086db0107f 0x9d18f733c1640778ab461072525d3233269a6d1170c9a5d143a3d405cd1265f32ede9394bb2b3ba443440fa23a64e20728326d5ace3afe90012c482ef79e85817be89058c6cbb7b83cdc1a96c84c514e324d4809297a26cf28af74a83629c6a1476ee78e9640f9576296d47196d753a605cf3c06f169031f0e7e433b4eb508209511b012dc37375043a6fd777c00ef9f852e9ae20416ff7436353be0beddd35249c8d92eb9591058bdfe52621557143c926dd695cfe941089bab0bf0a1430030e566b33aa8f8a3d71b89c5e98062b3ad6706055e5a088e5f600ef40ed6cadeabea8d9984212b96e029dde673b99c57e3826a76ce73aa3d40f909c8352dc3f2f8c2662e35aa889b0caa2bd9eafd4c6e62eb3990b4c6f4ed24bf1ade8903990a23fea0257e6b20a5fdfa3bbcf872c72f3dbc0738aa66aa4dde704c5cbe8e91df71555ab09a6fa80a8942173cd01b5db044c500010aec5e60dd58538894dd28ef0f7965cbfb9f64b3125c5a830c84458bc9535299b202c2779ad6b669f8454b5574466cbbe0478cb4310a02aa72d6a7790ed6b1810e3bdccaf3bcd672db000075cfea29fc8160b71afebdd s0 (by decide +kernel)
private def s1 : Term := ⟨0x5105832ae4a3be054b698e04ca05e0f3e5955d410014e63b220d5189835ba85a5496cbae930548be,0x1bf9ce582316989fa6d9b6ae52c7e613412ec113030d3234e5f286e9cf271c631e24a1b524579bad,0x113daac297d27932a569256b870339b4508137aee023fd62d6bfe89b42f20ff7f92e7db5e19a533ec,4651695745,6740⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 24739087434692317995 s1 :=
  jump 24739087434692317995 7533383020463011794458633639641445178370818298354860637907768415626866812750 1514600901944580582956834399531485808791490494052780024751833516040 57638729264785200900 66 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0x67ff54a6b44ef3da31ba692ad57d10fa3e0bc79734f869474b7a3dfa4435ae79,0x81888041f4e2e68468646996aeb7a84315ad3b241d611240b1e779ebe1eb7526,0xeb2acc129267ddbf3184887c8981cc6eac809ca889dc21816735a7c3e33bf7ec,4876954069,13415⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 24739087434692317995 s2 :=
  jump 24739087434692317995 76706377181599002953244885473494067042014815360996623365289453398708076098415 15421962184661426465369697034903813964072427769152436928017175649130 21638273304051105025 65 s1 s2 l1 (by decide +kernel)
private def s3 : Term := ⟨0x48edabf85eda8795a4b3a0a6cf89cd828bae647768169d1,0x338a752ac8a8642575b76eb21c73b3df4d926d6463a2ab33,0xb663a200d4c0e7a89a61215ce2cc550235ffa4dbf4163b4c,-2872467314,26765⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l3 : State 24739087434692317995 s3 :=
  jump 24739087434692317995 88184082519002643044908898040367182340945455742249810428219882939113109147401 17729576547168276304955143148169053434563522109620806411347420435643 23784680991135656761 65 s2 s3 l2 (by decide +kernel)
private def s4 : Term := ⟨0x9a40a8f213ee2eba1c44e6f0527d1d60,0x1595388ceb77d6b1e036d34592363aebf,0x197c385eea1d1a2357bf42e6349ca1fc3,2778032161,53467⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l4 : State 24739087434692317995 s4 :=
  jump 24739087434692317995 43601941859174038804071869622275742323314696952125115412722125592357752563074 8766252862366910886121676674926028998986469257359001984390318420936 8251068469998374596 63 s3 s4 l3 (by decide +kernel)
private def s5 : Term := ⟨0x19995150cf9f1302c,0x21e9a70f7da6df9f8,0x3cea9582217c6e303,615882894,106871⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l5 : State 24739087434692317995 s5 :=
  jump 24739087434692317995 918170238570305362544551763364189110311724629295137322654815130904090575073 184599862730965100916584341140310169920983992925936987989679027397 7717462687550329921 63 s4 s5 l4 (by decide +kernel)
end C10735

namespace C12503
private def s0 : Term := ⟨0x15855af8ce0546b9b7b4d6be0726c20a57764701a8e620162c6b471ff,0xb3a4420bba11b9865546d61e80e77d41a180e65e659c803ac0049659,0x1901b825592e13e9431c634c2d01c90779ecb8ee6f12c154cdab78dd0,-28481834,4014⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 1475609283554395 s0 :=
  beginState 1475609283554395 0xce132bf232c3148c8641b2b2d1615a806136fd09c3ef68c85ec5f59d0b639734b4f7afda93a557c5526f9a179f92d56e9a2f05fd521afd54cef86de55417d8f5307920e85218e4ebee13f1fc1682573187b02c651a5a29a70e17a3f7e35d344c7465337fa1cc9b277d1b0cc38ead884c82ac475a634e14c43d3b14501519327596dd7818a92da71665f3e743723b95a64426190a4c8ebf4c19b4abb5548ae01e147c590f3b61a8429e2b3d2dfc4b3b5f50621e1374550cdfa70dc20ddfafab8f77bf182551cbc41316e69f6a1e096843c5835bd5d7c68fa2c0840703ecef4744fe12181370550505bb4df8c8227cad0cffdf6398ac2598688b45cb9351a10f360ad471b7b97cf8d515067941810f522fd72db723fac9fcac2d93f3a9b4ed0db0ce842c9907e652996b2c7168ddc632219fe4b3dbc0a5c966ae7cbd467d35b9013869394f94721d03e8a6bc255badb1c73f19e0073830693542d253cc904a16481c2c72e4611c0a8ad2074bc81f79bd32760186712dc6e6a9cd42de171e7ee6da180456f70bf9b30a447defd4596308376b2d746eb241bc34439cd68a92206ab5fa574509e869f9b4647ea9ce72067640a6177a534119bd1ada1b6f163b81c9239ff9ac135eda0dd980a2e52d74f82beb09c827d12ff68d0fff290de556dd3dc175cce9d25e7247d7dc47cd77e6077140b3c67e5d2d306218ef 0x5a00e3cae7714de14fc9a209d348dcd0931a91c1b1f9bb425720b4bacad491d4a95e49b91658577f51ffe3a3463a48d8916881e86367c1942211c63abdf5e75fb19295c2e1f7d3c4a564ebf00f94a08d3eb76c06dcd6ad5fd64d384f027d41bb17b865adf9510373ff2a94c71f873ba5cc625e74203980d18c551a85998ba5d381b98d261a47d9e4cd8340758eb88fabcd59830d1c5502672967af922120d13708e84845b02d1e29f78042923f427bc49571ab7c6684b64fe1a5976b19d820bf877844564df796f7892e5012e6411d70066df83b3e27a077c512f79186032dfc64d7a08782286c008416ac31a7f244437969e10ce66c44e49011790058413ddc028578226e492da82122d44da05311dd589e384d4e371f9da8f17218e266a9bf3eb5581704c038bde81e766ad468e2c79023ab9a8f05faac99397aea5f20c11911a7a872b273415e17e1643f11247f5c578e34f079cdb73c3f8e44385670e476739e0d9d3f5f09e1d6cc4264bdeb9e11d25d539813fc997df108b02e83a1355b11d43e2030b4fd94f1ace54d5446c3e2c0949252b7ac4cee143626ebe2ef77eb97735ac9b11ed20f0a9273abd5f7d8930178a8a9f125a22b66d9af7f95b5da46ba378faa68bc1342d053d75781ed7fa5667401323c9dcbbd2e8282358f4a10176b1a933fdf6ed9daacec6617320234f2982336c97949 s0 (by decide +kernel)
private def s1 : Term := ⟨0x2e446a2bbb578050235266e3e73b2636924ea805e628,0x21dbe07f04e701b71c27a328d55e2e821d444131a57f,0x8ad4407bb01429aa5a7802e9e3454ad69ae99abd2514,74715645,7978⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 1475609283554395 s1 :=
  jump 1475609283554395 682852028700696166069068039603583806276256253013212255440453586211823010 17776281318359484068659059714152968157014390877732788321449633268 811214868003556 50 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0x40a41919c32009e2950a20df0a11df,0xad03445a3c3f59044d4f220857cf3d,0x6ffff24753405d7f18d39e328ebc974,-66407626,15903⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 1475609283554395 s2 :=
  jump 1475609283554395 45710046536665341319093661398016735651881427227149184729013538779270611765 1189942494360254867362566205028393666310030850570742980262144204275 5582427607766025 53 s1 s2 l1 (by decide +kernel)
private def s3 : Term := ⟨0x322af6e979c7b9b78e,0x4c26742bfa8865a564,0x7260ac0cbcdeee6425,3124286,31754⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l3 : State 1475609283554395 s3 :=
  jump 1475609283554395 200868422494211482274560920401229637278232921321682416694838600596537046 5229088347333998656980395626405622406119311432270426940969892302 4409972790955876 52 s2 s3 l2 (by decide +kernel)
end C12503

namespace C8606
private def s0 : Term := ⟨0x1dec8c9c580251c3380d9f547ff7ee6ca992449b5a172f9459d5497261e091df1cbb84b66d026e5fc98fd9788b24e7485817f640993410b48e1fc064960ae6f5270ed74127bb48cd0ad817f17652b35a43f30c92c164efe0d49a8384500759e1fdd2af2fb9eff63e2a5e21b89e0c44d8fa,0x1ed63ed44f710f6b42f825a5c974c94753b43af2cfd230d270af9c244a67ee401a8298b1d75c66d4a353e6f13b09ec98eb088eaba0d17978ee3a3bcf43a0aaf15528731180543daa09f80b552cf1c0360981dd34d6ecefb9b51e325ed09df3ff8ffecc2465239aeee33e4b372ceae96afb,0x1ffb3cceb6253ea356cba6b1fb608de02167cde5f0902fc6f7e6fe6a9ea70b859241f6a306877c5c4c16d03f2d895d7e146e3adf2c4c69cf36f824e88a3f6fd00a87d47abe28b9383130d857539610ed04e82e44c1d53ef011c248ff07dbd5661618dc9fcd3b3f59af5b7982f645555bc0,-14783161511,2723⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 279530712784582936872195 s0 :=
  beginState 279530712784582936872195 0x443a47d9ed0df72e74bc2efdcc5f9467210725f75f21e473f0bc67031fcdd4c0fb69d6d37800b7d569b785186687bc3f84269323d4abe52e43220a7a52836b79cf514fdcf01b74a5646c71cb874bd20b7cb439cce8fd6c12ada40849bfbd1727c3d1b77a815840a80e72fbcee13778124fc8810ececb6269edd4ff597d218443e622ee38c19243d25b1ee2de55658a96079ca0b2587b9c93d6e5613ba1d89ae32fd8ef7dcf9c332fa0b640e0dd131ae11cc549e24522666cd7ed84f1c2e71cbeb5422938d30e7a30a8ec6d20b40940eac2f66b01ff0aa78fe1e5a3af77fe3c81ae018986658dc4b0bb49859e382cc54fda0b3ea1573bc64a666a49318ea9cbb7c9530446e04adc85d5cc9d4c93613d2a53d01deba2763b157279be299555256432d88740f3cceb424eb0b1c0a6b9ee8d80850e765de0190d40712324e598b5965760cb31d25469028ded89e61a2c3db3006a02355c2e0ec5d7a 0x8de35107e4d8a01e017db3b5767a2d72fb40782a4481643a97c97a4d2bf56a8ba61ce1455bcc7a85898ae3e66d7e7f3aad87843c1f80f72d1e47c5b58bb32356eae71d9691cf68c9c50005affb85129551e7d21ae3177e5abb84a11b1ee76ab1cde3209f009d0693921d5ca7b7d2103dbe6c6e19eb9aa9c387c495540b3efc50a243e3c50ec8f693defef753c5fda4d43b46e6710ff6080e95acf413805bf2606d7b26ad7ffef7a94b1112fad186d5c4a02d08e0d3fb0b657efad5f1871733f0026cdab46b528bba90db5c5b52df3e045e153fb262ea881ce286c73ff7d8a3bb89bd302a36d12c1469fdd42b992f62c4f818d729115737cff0d714f35105f82131b618280620f196e99f0debab3929d0f78b58da81fd62eb5e9435cefc72451da19b367c460712979d5fd25ccd58ea483f735b9472793201f8bc8711d0909b05129cb70f8f5e753967b599beac19ef9b6d2a436bb s0 (by decide +kernel)
private def s1 : Term := ⟨0x23ea5be7f3160073b401da461b7ef738d7f449b57c828fda83177beeb494d5d19d6b9ffaf0ffb8e2eceb1223137e6d213bfc55471ce048cc4d3bc2f49509400ca9832be320e68f23b6f86e02729679b5af6c5b644fbb13baeedbdf55154270a843931e542f22707bb,0x22e06fd4cba63ce823070763e0b515d81e9da573aff61791a6c8fba7ef65468305fae6704d0bae115d3078686aa0e6e8e85ce1ee746fdae9a10bc082bdc93eeb16ec122e246faa56ce5495f5a357ffc7f4a69e67b26e9a6be3912cbc5bbd86b7923bb6a773264461,0x2b3121845dde06a87982d63c1a7a73c7458cc63854cd1c6dfee580165bfd9ca77fd154d221603edccfb1e3bc12765a4fabb7fbc7f52afb06b21f10324edb83e94cf0052e7f17c00b99b25b7230187156fd423fa6f7dcbdba62316f4cd7f0e39353f5799a598b817c0,-304693346474,5378⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 279530712784582936872195 s1 :=
  jump 279530712784582936872195 1515527286398507070274406371787605976240368692710293986052098636088037230191649 2866480515639029745691644635212457974699295882891967986128496894843 218541864260311803121 68 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0x18fad134d9f022f56bb2c4f0357b998b38eb9c170895dc5e2528df442f47f55abd86086dd42b489feb09b0161567d97d5efc73ac421a608633149bef8b023db1336abddb9c7f59946c16798610c8006d2024a4357fa81579d0b68094ab908b,0x158b3a20b56429f508e5b939b11e0a1c6d5c748f879e2f0ba03035b282ef567ff2f6d3d9026ab27aef343f6c3b112deb7c689e87526c81dedf185853e172920c958285c957e44f872371fc05ade878f93e65c4f93e22e058b86492c3755c81,0x23270a3bda3314878baa1c62a82f317c3066ae9c87fbfb5634e03511f74a3514f1e76ac364a0c7e3e54325dc087e49ae02596ad33648494cbf1514993493232b5e5fba717068996e918e5e380e708f3f31fe1e7fa443eb7492a02f07711570,-823279369706,10679⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 279530712784582936872195 s2 :=
  jump 279530712784582936872195 166668328411173681487642886266753524586364740201651661445439955432458121911644242 315237818713302787878314481693608367742474800854797441772208127187626 92838035385525008232676 77 s1 s2 l1 (by decide +kernel)
private def s3 : Term := ⟨0x217cd00a512057b3f5dcc8cc25ebf0359c68b76a760dd2cf8618371b579e90d3182c7224a883389ec0eec07189d8ccd256848ac5a494f7229f6529b9a866e8fe5f923415438d9a9c00d8b5a7a8b0b6977741b6f7bc,0x38e2c535c34d5793c15a8daf641c23c3279ba2bd1abfdfdfc4364a7cfe23652a8c5d4f26d42d52414f890c783b7429e7d29190d3d981d34c53a74a11a59095f42fda1ae5377d2b25d29a3d9a43dfbeb3e5c0679875,0x3eb2f92198b1b9f2dee5ab6a60d26a3da1d2247b0933562d9dcb655952059ad0e7ed679605e89cdd161fc1871b314b26615aaeedd2bb32ac067360194793f773be848ce7c04c36f0f2fce578b1f5ae21adffabc93c,379412143405,21278⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l3 : State 279530712784582936872195 s3 :=
  jump 279530712784582936872195 168042859916396634677243296073053457713887145291191245556579900784653228275701390 317837618672838154437066425846473355769223778448581911542266258871156 677788920583508630526436 80 s2 s3 l2 (by decide +kernel)
private def s4 : Term := ⟨0x103bb44a9f1957d7231140aa1129c427c24bee1e5fc770e1301253e388a8d8ed4ec72cf1736beacd26bee6be7faa475e3ef88cab2a7fc81a37a9b2afd5f90863d62a062dfd192ce199f20e4,0x2b8b8de5c6520e85511aa2df2f1507552f18829f71ae012f136287c9e310d939592d6eb33564374193f651bbda88362d514bd550feccd19e48575eb073b255944867761330327437cb5683,0x20e8c7c3af2d19a3a95e58710e372f83c8a109a812fcbc4180d9a2c3906117212a2f5f5d7cb5608dde579059881696b28b5fa84129fcb8a4074dae9dc5ac8fc95d57fad217b7aeb5613bddc,-906972942851,42479⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l4 : State 279530712784582936872195 s4 :=
  jump 279530712784582936872195 521736592359208460537548122579920962626749227762983039832710846232746759047248540 986816792885061038654995901042703069468638746039534403474644996569925 143953574563176284994025 77 s3 s4 l3 (by decide +kernel)
private def s5 : Term := ⟨0x29d092c8c95831e4edd3be559e6cd99edf79bacd0b54f12e24d5ef88fcb813634b94bc6132fcc10b1c1e4e2529b64526d8418591442cb32a79a2d397fa898be7917,0x2d57f76b46ea3b5cfcd7518a46e7736cbbc582874b262cd129d74df7fbf3987c320fc1a856c258d74544f0c368e563817563b8af17a3ac4b87337251b74ac0846d4,0x305d6519f4c5a2f92b6787e71126ed11c6da40225ceca83b179074d2d7b6b136e2e81f9d58eafea532a61ae63a17b94cda046788ff4e5eb2029266abc3e1d937dfc,207349169329,84878⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l5 : State 279530712784582936872195 s5 :=
  jump 279530712784582936872195 252789644694749631340568358907607902044536911261242366701276740361991961082793197 478128369958147693473359647565405131145592338717636594098627017285732 822599919063803312008201 80 s4 s5 l4 (by decide +kernel)
private def s6 : Term := ⟨0x3f28966bae97f7a591bedf7b95c43a1b8fa9d04e9dbb20f9d940c12ce61f8838e195124a8e3bc7b553ecf627138c0f9a8459aa1596443de8,0x4cfa026dd4f50884d182788e23cd4bcb85eb9c11cbd5540543e69ab0a39c2f6c10af0e44f70eb82bd92316bbedc1505d6652b9adef2db14b,0x54ff494d3cc48e31935e92be52c6f47f2bdfaaf7b042d156891a9d1f96c310f23e2ea911ce2bd538d1733b2189dc6af6e37076827da5777c,-725567745419,169680⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l6 : State 279530712784582936872195 s6 :=
  jump 279530712784582936872195 528385155684561014118804279925923730627457641353648851831588515378813337859776576 999391939106548498827442999245374305152722258519715301537093357241003 42993678021426314310241 76 s5 s6 l5 (by decide +kernel)
private def s7 : Term := ⟨0x82dbc53753658dfdda0b7cbb6df5c864b453f3151ef6e3249601818d2a927a3bf92023b6a8b20b270aba463b4852,0xbdafce628376d33e7c84dd38311635cd327fb63361a8dcbeb7d09227478a6356aee71db66b3926c8b18629bd633b,0xc32f95e0087f9bda3ddf434ff9f6da623c2957ff099380175a28ca26155d9249c7c8a104e89fe684b4b62ed7105c,545081614609,339281⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l7 : State 279530712784582936872195 s7 :=
  jump 279530712784582936872195 155691685264181044022662358538906396545043845632069512526754737337486714877620662 294476507458558709125110698037734280754004180302697012477701940868061 526448553192410795485561 79 s6 s7 l6 (by decide +kernel)
private def s8 : Term := ⟨0x6b74bc1e19e0d0e5bfc0f8d47c08cf8e311454f8ca70d7b05928b422bf5c4222db92b733,0xae0e4bf494bb90b77b53c3ab60d2dc7e44f12407686eca0e19b0818c6a72cd5e36fbc3de,0x31a30e82353e04b7c12e1c471f39e7774dc44f17ba53d38a3c065539b579a106bc0b3e0dc,-339081161891,678484⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l8 : State 279530712784582936872195 s8 :=
  jump 279530712784582936872195 592420709887344572106928597880335437842025168025401230353372153468888815377035453 1120509302071770575454657696523180669653348627704524754997544780892382 297113966584754402222881 78 s7 s8 l7 (by decide +kernel)
private def s9 : Term := ⟨0xb9ccbf558b16ff82280dd41a8840fdfaae63e1e8a089514552589,0xa214309562c6f8766e605cde6b5d3d58ea72d353115442af0c77d,0x209e97c88cae0ecc297bce8d06d0b4a2f8a1fada2210e9cfa29ffc,-764269344354,1356891⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l9 : State 279530712784582936872195 s9 :=
  jump 279530712784582936872195 196101498624155661590129818689219399376075998612888472736374131878980134742366509 370907953910601356877316783442539163011347324433970415734802328963613 114976034349350550695881 77 s8 s9 l8 (by decide +kernel)
private def s10 : Term := ⟨0x4017b5f040b86a2b9eb5442ff70b1743e0,0x402b6ddec4fc3ec8586f56b1dc52d8026d,0x4383327c052903fb7b721e31446276a35f,-261492606359,2713703⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l10 : State 279530712784582936872195 s10 :=
  jump 279530712784582936872195 129075923215121371831285755208850721823833855170380961596077958887669243151836906 244135240754071979511612477922993750838173015541227811597318842799448 584107630719293031677316 79 s9 s10 l9 (by decide +kernel)
private def s11 : Term := ⟨0xd3754f11595a4d,0xe283d1ef3716c2,0x4a99deab40a9b6f,-34227854570,5427330⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l11 : State 279530712784582936872195 s11 :=
  jump 279530712784582936872195 173113964434702136091495621432588818581370441409022162317057801008008028099760725 327429146601731858009467282007059652297126353453684412167849229303841 68378383180422927236881 76 s10 s11 l10 (by decide +kernel)
end C8606

open C48 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize48 : IrisGrow.Realizes 478857589 430287 0 (2410641074845*9717) (20708315563920083,18894534013544538) :=
  Jade.seed 478857589 430287 23424199324268865 0 20708315563920083 18894534013544538 s2 l2 (by decide +kernel)

open C152 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize152 : IrisGrow.Realizes 1749106645 8846778423 0 (2417899273*129) (191130971444,228855294031) :=
  Jade.seed 1749106645 8846778423 311909006217 0 191130971444 228855294031 s7 l7 (by decide +kernel)

open C443 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize443 : IrisGrow.Realizes 4341129327613 2415207 0 (5577565*82533) (139957415150,377949031581) :=
  Jade.seed 4341129327613 2415207 460333172145 0 139957415150 377949031581 s7 l7 (by decide +kernel)

open C884 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize884 : IrisGrow.Realizes 8883589 2435273134807 0 (5143915*14457) (39998504042,73720797912) :=
  Jade.seed 8883589 2435273134807 74365579155 0 39998504042 73720797912 s9 l9 (by decide +kernel)

open C884 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize2929 : IrisGrow.Realizes 8883589 2435273134807 0 (5143915*15189) (36233158262,47363377452) :=
  Jade.seed 8883589 2435273134807 78130924935 0 36233158262 47363377452 s9 l9 (by decide +kernel)

open C1139 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize1139 : IrisGrow.Realizes 12681949 1664223 0 (1198863015965*190749) (6533991298179743,64643688135797769) :=
  Jade.seed 12681949 1664223 228681921432307785 0 6533991298179743 64643688135797769 s1 l1 (by decide +kernel)

open C1470 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize1470 : IrisGrow.Realizes 167485 2930514847 0 (1737066145661*1887) (3215206457303197,992557171518237) :=
  Jade.seed 167485 2930514847 3277843816862307 0 3215206457303197 992557171518237 s3 l3 (by decide +kernel)

open C1470 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize3282 : IrisGrow.Realizes 167485 2930514847 0 (1825018861897*1887) (1638522089698543,660623620443573) :=
  Jade.seed 167485 2930514847 3443810592399639 0 1638522089698543 660623620443573 s3 l3 (by decide +kernel)

open C1470 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize4437 : IrisGrow.Realizes 167485 2930514847 0 (1956947936251*1887) (1140621763086547,1739407661436231) :=
  Jade.seed 167485 2930514847 3692760755705637 0 1140621763086547 1739407661436231 s3 l3 (by decide +kernel)

open C1724 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize1724 : IrisGrow.Realizes 5102775801605461 430287 0 (252155*9159) (1045614266,859141537) :=
  Jade.seed 5102775801605461 430287 2309487645 0 1045614266 859141537 s7 l7 (by decide +kernel)

open C1997 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize1997 : IrisGrow.Realizes 1464553081200181 430287 0 (751535*10707) (4069920535,6664343084) :=
  Jade.seed 1464553081200181 430287 8046685245 0 4069920535 6664343084 s5 l5 (by decide +kernel)

open C2399 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize2399 : IrisGrow.Realizes 10113591483205 430287 0 (13393604507*87) (1054281362222,614130495665) :=
  Jade.seed 10113591483205 430287 1165243592109 0 1054281362222 614130495665 s6 l6 (by decide +kernel)

open C2399 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize5819 : IrisGrow.Realizes 10113591483205 430287 0 (16298241629*87) (268092914534,726443131049) :=
  Jade.seed 10113591483205 430287 1417947021723 0 268092914534 726443131049 s6 l6 (by decide +kernel)

open C2399 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize6872 : IrisGrow.Realizes 10113591483205 430287 0 (16620979087*87) (998125044530,1400318943353) :=
  Jade.seed 10113591483205 430287 1446025180569 0 998125044530 1400318943353 s6 l6 (by decide +kernel)

open C2556 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize2556 : IrisGrow.Realizes 4490234102582845 430287 0 (30167123*87) (1775837500,1661818901) :=
  Jade.seed 4490234102582845 430287 2624539701 0 1775837500 1661818901 s10 l10 (by decide +kernel)

open C2948 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize2948 : IrisGrow.Realizes 138316165 130154498727 0 (19196821*14673) (149467851592,271534110629) :=
  Jade.seed 138316165 130154498727 281674954533 0 149467851592 271534110629 s6 l6 (by decide +kernel)

open C2948 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize4065 : IrisGrow.Realizes 138316165 130154498727 0 (20584543*14673) (227522357065,257959414025) :=
  Jade.seed 138316165 130154498727 302036999439 0 227522357065 257959414025 s6 l6 (by decide +kernel)

open C3000 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize3000 : IrisGrow.Realizes 198632103085 65856263 0 (10199*12669369) (60458349763,111159302238) :=
  Jade.seed 198632103085 65856263 129214894431 0 60458349763 111159302238 s5 l5 (by decide +kernel)

open C3133 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize3133 : IrisGrow.Realizes 1618045 475752327 0 (35051149*187934529) (3463655877022369,1184870393843644) :=
  Jade.seed 1618045 475752327 6587321178223821 0 3463655877022369 1184870393843644 s3 l3 (by decide +kernel)

open C3133 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize6426 : IrisGrow.Realizes 1618045 475752327 0 (42652603*187934529) (7431921647036719,1264235709243931) :=
  Jade.seed 1618045 475752327 8015896855428987 0 7431921647036719 1264235709243931 s3 l3 (by decide +kernel)

open C3136 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize3136 : IrisGrow.Realizes 248203875205 9367 0 (217*3350350851999) (575713199086550,390930708830610) :=
  Jade.seed 248203875205 9367 727026134883783 0 575713199086550 390930708830610 s3 l3 (by decide +kernel)

open C3273 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize3273 : IrisGrow.Realizes 1069453 56823 0 (34964285*2386546179441) (80117410414466016545,63418742408365194857) :=
  Jade.seed 1069453 56823 83443880783636264685 0 80117410414466016545 63418742408365194857 s0 l0 (by decide +kernel)

open C4411 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize4411 : IrisGrow.Realizes 493966837 175723647 0 (4345795*14414349) (6774366056065,29744923122024) :=
  Jade.seed 493966837 175723647 62641805812455 0 6774366056065 29744923122024 s4 l4 (by decide +kernel)

open C4798 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize4798 : IrisGrow.Realizes 241983863485 2415207 0 (107174533*94611) (2324142115070,2714512376139) :=
  Jade.seed 241983863485 2415207 10139889741663 0 2324142115070 2714512376139 s6 l6 (by decide +kernel)

open C6265 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize6265 : IrisGrow.Realizes 3497576581 65856263 0 (579215*15416943) (273335486774,7443549781614) :=
  Jade.seed 3497576581 65856263 8929724639745 0 273335486774 7443549781614 s3 l3 (by decide +kernel)

open C6265 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize7707 : IrisGrow.Realizes 3497576581 65856263 0 (579215*16332801) (4428751903289,812566138239) :=
  Jade.seed 3497576581 65856263 9460203331215 0 4428751903289 812566138239 s3 l3 (by decide +kernel)

open C6290 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize6290 : IrisGrow.Realizes 3752183233141 1261663 0 (137005*3171309) (270209795564,61645228521) :=
  Jade.seed 3752183233141 1261663 434485189545 0 270209795564 61645228521 s8 l8 (by decide +kernel)

open C6661 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize6661 : IrisGrow.Realizes 7853520555803629 430287 0 (191995*9699) (1445612687,210715352) :=
  Jade.seed 7853520555803629 430287 1862159505 0 1445612687 210715352 s8 l8 (by decide +kernel)

open C6945 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize6945 : IrisGrow.Realizes 2558474989 430287 0 (65702339581015*87) (2799316047222988,4233709248471408) :=
  Jade.seed 2558474989 430287 5716103543548305 0 2799316047222988 4233709248471408 s0 l0 (by decide +kernel)

open C7416 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize7416 : IrisGrow.Realizes 10209416341 1664223 0 (1941622445*190749) (288924379452205,331340138877072) :=
  Jade.seed 10209416341 1664223 370362539761305 0 288924379452205 331340138877072 s4 l4 (by decide +kernel)

open C8101 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize8101 : IrisGrow.Realizes 10542805 9568938423 0 (22652182291*3021) (28535993872990,12291575098553) :=
  Jade.seed 10542805 9568938423 68432242701111 0 28535993872990 12291575098553 s3 l3 (by decide +kernel)

open C8673 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize8673 : IrisGrow.Realizes 1490890765 5628111287 0 (47641*4575873) (85270949942,206965612995) :=
  Jade.seed 1490890765 5628111287 217999165593 0 85270949942 206965612995 s4 l4 (by decide +kernel)

open C8820 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize8820 : IrisGrow.Realizes 1577135440645 1927 0 (322553*1865999577) (39297297490066,415435548092181) :=
  Jade.seed 1577135440645 1927 601883761560081 0 39297297490066 415435548092181 s5 l5 (by decide +kernel)

open C8921 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize8921 : IrisGrow.Realizes 146847910885 96109126927 0 (22631*5727) (114496151,50482461) :=
  Jade.seed 146847910885 96109126927 129607737 0 114496151 50482461 s8 l8 (by decide +kernel)

open C8921 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize9808 : IrisGrow.Realizes 146847910885 96109126927 0 (22631*6969) (137919236,52044000) :=
  Jade.seed 146847910885 96109126927 157715439 0 137919236 52044000 s8 l8 (by decide +kernel)

open C8921 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize9934 : IrisGrow.Realizes 146847910885 96109126927 0 (22631*7107) (139480775,47359383) :=
  Jade.seed 146847910885 96109126927 160838517 0 139480775 47359383 s8 l8 (by decide +kernel)

open C9022 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize9022 : IrisGrow.Realizes 1736547085 311805943 0 (1385359*2614821) (2064061445932,3344831702493) :=
  Jade.seed 1736547085 311805943 3622465805739 0 2064061445932 3344831702493 s7 l7 (by decide +kernel)

open C9022 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize9961 : IrisGrow.Realizes 1736547085 311805943 0 (1385359*2747217) (3072849391834,639445847574) :=
  Jade.seed 1736547085 311805943 3805881795903 0 3072849391834 639445847574 s7 l7 (by decide +kernel)

open C9181 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize9181 : IrisGrow.Realizes 913429693 13065236223 0 (36295*13584927) (309948499270,428157579228) :=
  Jade.seed 913429693 13065236223 493064925465 0 309948499270 428157579228 s7 l7 (by decide +kernel)

open C10529 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize10529 : IrisGrow.Realizes 4263547237 81893989383 0 (13042315*1239) (13195811255,2464213218) :=
  Jade.seed 4263547237 81893989383 16159428285 0 13195811255 2464213218 s10 l10 (by decide +kernel)

open C10735 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize10735 : IrisGrow.Realizes 80336985085 307941447 0 (33449*6818397) (68500915357,95841333364) :=
  Jade.seed 80336985085 307941447 228068561253 0 68500915357 95841333364 s5 l5 (by decide +kernel)

open C12503 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize12503 : IrisGrow.Realizes 944605765 1562143 0 (290966767*4641909) (1156720532715377,592412552620722) :=
  Jade.seed 944605765 1562143 1350641254438203 0 1156720532715377 592412552620722 s3 l3 (by decide +kernel)

open C8606 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize8606 : IrisGrow.Realizes 17113927285 16333522290327 0 (1739*11289) (3477881,7854524) :=
  Jade.seed 17113927285 16333522290327 19631571 0 3477881 7854524 s11 l11 (by decide +kernel)
end Juniper

namespace Juniper
open Fir HazelLite.JuniperBase
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban48 : Excludes 2782732620203724810509943544325725 40627736835543 246230985 :=
  amplify 478857589 430287 2410641074845 9717 0 23 246230985 (20708315563920083,18894534013544538)
    [(5,3),(23,11),(47,23),(53,13),(61,31),(71,35)] realize48
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban152 : Excludes 10225691800193601504828975205 147219239737143 9049320 :=
  amplifyLong 1749106645 8846778423 2417899273 129 0 504 9049320 (191130971444,228855294031)
    [(37,19),(43,21),(53,27),(61,5)] realize152
    (radPush 73 23960365 (by decide +kernel) (radPush 47 509795 (by decide +kernel) (radPush 31 16445 (by decide +kernel) (radPush 23 715 (by decide +kernel) (radPush 13 55 (by decide +kernel) (radPush 11 5 (by decide +kernel) (radPrime 5 (by decide +kernel))))))))
    (radPush 79 111984537 (by decide +kernel) (radPush 71 1577247 (by decide +kernel) (radPush 67 23541 (by decide +kernel) (radPush 59 399 (by decide +kernel) (radPush 19 21 (by decide +kernel) (radPush 7 3 (by decide +kernel) (radPrime 3 (by decide +kernel))))))))
    (Hazel.sound 1749106645 8846778423 3933695327 506 128 code152 data152 done152)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban443 : Excludes 135049196482795798486389925 16451656076025423 15467295 :=
  amplify 4341129327613 2415207 5577565 82533 0 31 15467295 (139957415150,377949031581)
    [(37,3),(41,5),(59,29),(61,31),(73,37)] realize443
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban884 : Excludes 235058534804779210525 508983893814093679143 25804896 :=
  amplify 8883589 2435273134807 5143915 14457 0 32 25804896 (39998504042,73720797912)
    [(47,23),(59,29),(61,31),(79,39)] realize884
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban2929 : Excludes 235058534804779210525 561831444397579130847 81384672 :=
  amplify 8883589 2435273134807 5143915 15189 0 32 81384672 (36233158262,47363377452)
    [(5,3),(47,23),(59,29),(61,31),(83,41)] realize2929
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban1139 : Excludes 18227416937860477221295606507525 60553055081027223 378888510 :=
  amplify 12681949 1664223 1198863015965 190749 0 22 378888510 (6533991298179743,64643688135797769)
    [(23,11),(31,15),(41,21),(53,13),(61,31),(73,37)] realize1139
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban1470 : Excludes 505369037080345690141722363685 10434886421237343 4566842280 :=
  amplify 167485 2930514847 1737066145661 1887 0 24 4566842280 (3215206457303197,992557171518237)
    [(11,5),(29,7),(37,19),(47,23),(59,29),(67,11),(79,39)] realize1470
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban3282 : Excludes 557841258844175846721090428365 10434886421237343 62413511160 :=
  amplify 167485 2930514847 1825018861897 1887 0 24 62413511160 (1638522089698543,660623620443573)
    [(11,5),(29,7),(37,19),(47,23),(53,13),(59,29),(67,11),(83,41)] realize3282
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban4437 : Excludes 641408130542127577569713642485 10434886421237343 13700526840 :=
  amplify 167485 2930514847 1956947936251 1887 0 24 13700526840 (1140621763086547,1739407661436231)
    [(29,7),(37,19),(47,23),(53,13),(59,29),(67,11),(89,45)] realize4437
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban1724 : Excludes 324445425944963247528520525 36095606479647 24832962 :=
  amplifyLong 5102775801605461 430287 252155 9159 0 246 24832962 (1045614266,859141537)
    [(3,3),(29,7),(37,19),(43,11),(47,23)] realize1724
    (radPush 83 61479226525367 (by decide +kernel) (radPush 73 842181185279 (by decide +kernel) (radPush 67 12569868437 (by decide +kernel) (radPush 61 206063417 (by decide +kernel) (radPush 53 3887989 (by decide +kernel) (radPush 41 94829 (by decide +kernel) (radPush 31 3059 (by decide +kernel) (radPush 23 133 (by decide +kernel) (radPush 19 7 (by decide +kernel) (radPrime 7 (by decide +kernel)))))))))))
    (radPush 59 7293 (by decide +kernel) (radPush 17 429 (by decide +kernel) (radPush 13 33 (by decide +kernel) (radPush 11 3 (by decide +kernel) (radPrime 3 (by decide +kernel))))))
    (Hazel.sound 5102775801605461 430287 46857849836 248 128 code1724 data1724 done1724)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban1997 : Excludes 827186692461148980148976725 49328036706663 7013160 :=
  amplifyLong 1464553081200181 430287 751535 10707 0 2024 7013160 (4069920535,6664343084)
    [(29,5),(43,11),(73,9),(83,7)] realize1997
    (radPush 67 21859001211943 (by decide +kernel) (radPush 61 358344282163 (by decide +kernel) (radPush 53 6761212871 (by decide +kernel) (radPush 47 143855593 (by decide +kernel) (radPush 41 3508673 (by decide +kernel) (radPush 37 94829 (by decide +kernel) (radPush 31 3059 (by decide +kernel) (radPush 23 133 (by decide +kernel) (radPush 19 7 (by decide +kernel) (radPrime 7 (by decide +kernel)))))))))))
    (radPush 59 7293 (by decide +kernel) (radPush 17 429 (by decide +kernel) (radPush 13 33 (by decide +kernel) (radPush 11 3 (by decide +kernel) (radPrime 3 (by decide +kernel))))))
    (Hazel.sound 1464553081200181 430287 25103349410 2026 256 code1997 data1997 done1997)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban2399 : Excludes 1814263438778996657898919157842045 3256842303 7361550 :=
  amplify 10113591483205 430287 13393604507 87 0 30 7361550 (1054281362222,614130495665)
    [(19,9),(29,7),(37,19),(61,15),(83,41)] realize2399
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban5819 : Excludes 2686500412104012905679615957199405 3256842303 25232760 :=
  amplifyLong 10113591483205 430287 16298241629 87 0 248 25232760 (268092914534,726443131049)
    [(19,9),(29,7),(37,19),(61,15),(101,17)] realize5819
    (radPush 73 138542349085 (by decide +kernel) (radPush 67 2067796255 (by decide +kernel) (radPush 47 43995665 (by decide +kernel) (radPush 43 1023155 (by decide +kernel) (radPush 41 24955 (by decide +kernel) (radPush 31 805 (by decide +kernel) (radPush 23 35 (by decide +kernel) (radPush 7 5 (by decide +kernel) (radPrime 5 (by decide +kernel))))))))))
    (radPush 59 7293 (by decide +kernel) (radPush 17 429 (by decide +kernel) (radPush 13 33 (by decide +kernel) (radPush 11 3 (by decide +kernel) (radPrime 3 (by decide +kernel))))))
    (Hazel.sound 10113591483205 430287 2086084115 250 128 code5819 data5819 done5819)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban6872 : Excludes 2793949894325210559391730780308645 3256842303 25232760 :=
  amplifyLong 10113591483205 430287 16620979087 87 0 248 25232760 (998125044530,1400318943353)
    [(19,9),(29,7),(37,19),(61,15),(103,51)] realize6872
    (radPush 73 138542349085 (by decide +kernel) (radPush 67 2067796255 (by decide +kernel) (radPush 47 43995665 (by decide +kernel) (radPush 43 1023155 (by decide +kernel) (radPush 41 24955 (by decide +kernel) (radPush 31 805 (by decide +kernel) (radPush 23 35 (by decide +kernel) (radPush 7 5 (by decide +kernel) (radPrime 5 (by decide +kernel))))))))))
    (radPush 59 7293 (by decide +kernel) (radPush 17 429 (by decide +kernel) (radPush 13 33 (by decide +kernel) (radPush 11 3 (by decide +kernel) (radPrime 3 (by decide +kernel))))))
    (Hazel.sound 10113591483205 430287 2086084115 250 128 code5819 data5819 done5819)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban2556 : Excludes 4086361388634734755306719152005 3256842303 7265160 :=
  amplifyLong 4490234102582845 430287 30167123 87 0 248 7265160 (1775837500,1661818901)
    [(29,7),(31,15),(53,27),(61,31)] realize2556
    (radPush 83 54099206055215 (by decide +kernel) (radPush 73 741085014455 (by decide +kernel) (radPush 71 10437817105 (by decide +kernel) (radPush 67 155788315 (by decide +kernel) (radPush 47 3314645 (by decide +kernel) (radPush 41 80845 (by decide +kernel) (radPush 37 2185 (by decide +kernel) (radPush 23 95 (by decide +kernel) (radPush 19 5 (by decide +kernel) (radPrime 5 (by decide +kernel)))))))))))
    (radPush 59 7293 (by decide +kernel) (radPush 17 429 (by decide +kernel) (radPush 13 33 (by decide +kernel) (radPush 11 3 (by decide +kernel) (radPrime 3 (by decide +kernel))))))
    (Hazel.sound 4490234102582845 430287 43955538459 250 128 code2556 data2556 done2556)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban2948 : Excludes 50971987711229090452765 28021863871457509383 25563189 :=
  amplify 138316165 130154498727 19196821 14673 0 31 25563189 (149467851592,271534110629)
    [(3,3),(37,19),(47,23),(67,17),(73,37)] realize2948
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban4065 : Excludes 58607797163687853894085 28021863871457509383 127815945 :=
  amplify 138316165 130154498727 20584543 14673 0 31 127815945 (227522357065,257959414025)
    [(3,3),(37,19),(47,23),(67,17),(73,37),(89,5)] realize4065
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban3000 : Excludes 20661632108692569085 10570780472370606512343 13296024 :=
  amplifyLong 198632103085 65856263 10199 12669369 0 248 13296024 (60458349763,111159302238)
    [(17,9),(41,21),(47,23),(73,37)] realize3000
    (radPush 67 2964658255 (by decide +kernel) (radPush 61 48600955 (by decide +kernel) (radPush 59 823745 (by decide +kernel) (radPush 29 28405 (by decide +kernel) (radPush 23 1235 (by decide +kernel) (radPush 19 65 (by decide +kernel) (radPush 13 5 (by decide +kernel) (radPrime 5 (by decide +kernel)))))))))
    (radPush 71 927553 (by decide +kernel) (radPush 53 17501 (by decide +kernel) (radPush 43 407 (by decide +kernel) (radPush 37 11 (by decide +kernel) (radPrime 11 (by decide +kernel))))))
    (Hazel.sound 198632103085 65856263 3616789739 250 128 code3000 data3000 done3000)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban3133 : Excludes 1987902655021365127045 16803280644071455537184007 1021731480 :=
  amplify 1618045 475752327 35051149 187934529 0 24 1021731480 (3463655877022369,1184870393843644)
    [(3,3),(19,5),(23,11),(29,7),(59,29),(61,31),(83,41)] realize3133
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban6426 : Excludes 2943619536053555764405 16803280644071455537184007 423644760 :=
  amplify 1618045 475752327 42652603 187934529 0 24 423644760 (7431921647036719,1264235709243931)
    [(19,5),(23,11),(29,7),(59,29),(61,31),(101,51)] realize6426
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban3136 : Excludes 11687672279528245 105143177738570812869906641367 77875875 :=
  amplify 248203875205 9367 217 3350350851999 0 25 77875875 (575713199086550,390930708830610)
    [(31,15),(37,9),(41,7),(59,29),(61,31),(67,33)] realize3136
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban3273 : Excludes 1307407603180128759925 323641230324463740173651587863 157897149795 :=
  amplify 1069453 56823 34964285 2386546179441 0 17 157897149795 (80117410414466016545,63418742408365194857)
    [(37,19),(53,27),(61,31),(67,33),(71,35),(73,37),(83,41)] realize3273
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban4411 : Excludes 9329025171685071504925 36510709630320732812247 13306650 :=
  amplifyLong 493966837 175723647 4345795 14414349 0 230 13306650 (6774366056065,29744923122024)
    [(31,15),(37,19),(43,7),(59,29)] realize4411
    (radPush 73 6766669 (by decide +kernel) (radPush 61 110929 (by decide +kernel) (radPush 53 2093 (by decide +kernel) (radPush 23 91 (by decide +kernel) (radPush 13 7 (by decide +kernel) (radPrime 7 (by decide +kernel)))))))
    (radPush 89 1974423 (by decide +kernel) (radPush 67 29469 (by decide +kernel) (radPush 47 627 (by decide +kernel) (radPush 19 33 (by decide +kernel) (radPush 11 3 (by decide +kernel) (radPrime 3 (by decide +kernel)))))))
    (Hazel.sound 493966837 175723647 294621204 232 128 code4411 data4411 done4411)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban4798 : Excludes 2779518736600260046375330165 21619100697168447 11416680 :=
  amplifyLong 241983863485 2415207 107174533 94611 0 248 11416680 (2324142115070,2714512376139)
    [(11,5),(43,11),(53,27),(61,31)] realize4798
    (radPush 97 2494679005 (by decide +kernel) (radPush 73 34173685 (by decide +kernel) (radPush 67 510055 (by decide +kernel) (radPush 59 8645 (by decide +kernel) (radPush 19 455 (by decide +kernel) (radPush 13 35 (by decide +kernel) (radPush 7 5 (by decide +kernel) (radPrime 5 (by decide +kernel)))))))))
    (radPush 71 34017 (by decide +kernel) (radPush 29 1173 (by decide +kernel) (radPush 23 51 (by decide +kernel) (radPush 17 3 (by decide +kernel) (radPrime 3 (by decide +kernel))))))
    (Hazel.sound 241983863485 2415207 764487489 250 128 code4798 data4798 done4798)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban6265 : Excludes 1173402023907870026725 15652856960176013504487 9748242 :=
  amplifyLong 3497576581 65856263 579215 15416943 0 246 9748242 (273335486774,7443549781614)
    [(19,9),(41,21),(67,17),(73,37)] realize6265
    (radPush 61 57337321 (by decide +kernel) (radPush 59 971819 (by decide +kernel) (radPush 47 20677 (by decide +kernel) (radPush 31 667 (by decide +kernel) (radPush 29 23 (by decide +kernel) (radPrime 23 (by decide +kernel)))))))
    (radPush 71 927553 (by decide +kernel) (radPush 53 17501 (by decide +kernel) (radPush 43 407 (by decide +kernel) (radPush 37 11 (by decide +kernel) (radPrime 11 (by decide +kernel))))))
    (Hazel.sound 3497576581 65856263 479934707 248 128 code6265 data6265 done6265)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban7707 : Excludes 1173402023907870026725 17567842303407036429063 58806468 :=
  amplify 3497576581 65856263 579215 16332801 0 28 58806468 (4428751903289,812566138239)
    [(19,9),(41,21),(67,17),(73,37),(107,53)] realize7707
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban6290 : Excludes 70429867687657412998525 12688798099472358903 84672315 :=
  amplify 3752183233141 1261663 137005 3171309 0 31 84672315 (270209795564,61645228521)
    [(11,5),(19,9),(41,7),(47,23),(53,13),(59,29)] realize6290
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban6661 : Excludes 289497103206015850383410725 40477356692487 23357880 :=
  amplifyLong 7853520555803629 430287 191995 9699 0 248 23357880 (1445612687,210715352)
    [(19,9),(43,21),(47,23),(53,13),(61,15)] realize6661
    (radPush 103 76247772386443 (by decide +kernel) (radPush 73 1044490032691 (by decide +kernel) (radPush 71 14711127221 (by decide +kernel) (radPush 67 219569063 (by decide +kernel) (radPush 41 5355343 (by decide +kernel) (radPush 37 144739 (by decide +kernel) (radPush 31 4669 (by decide +kernel) (radPush 29 161 (by decide +kernel) (radPush 23 7 (by decide +kernel) (radPrime 7 (by decide +kernel)))))))))))
    (radPush 59 7293 (by decide +kernel) (radPush 17 429 (by decide +kernel) (radPush 13 33 (by decide +kernel) (radPush 11 3 (by decide +kernel) (radPrime 3 (by decide +kernel))))))
    (Hazel.sound 7853520555803629 430287 58131469957 250 128 code6661 data6661 done6661)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban6945 : Excludes 11044418248072605752560101436674142525 3256842303 13894345080 :=
  amplify 2558474989 430287 65702339581015 87 0 24 13894345080 (2799316047222988,4233709248471408)
    [(29,7),(31,15),(37,19),(43,11),(47,23),(61,31),(73,37)] realize6945
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban7416 : Excludes 38488455375519881967255706525 60553055081027223 13809510 :=
  amplify 10209416341 1664223 1941622445 190749 0 26 13809510 (288924379452205,331340138877072)
    [(17,9),(59,29),(67,11),(71,5),(73,37)] realize7416
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban8101 : Excludes 5409738466643012718192090205 87330351950142543 48981240 :=
  amplifyLong 10542805 9568938423 22652182291 3021 0 248 48981240 (28535993872990,12291575098553)
    [(37,19),(41,21),(53,27),(67,33),(71,5)] realize8101
    (radPush 47 224315 (by decide +kernel) (radPush 29 7735 (by decide +kernel) (radPush 17 455 (by decide +kernel) (radPush 13 35 (by decide +kernel) (radPush 7 5 (by decide +kernel) (radPrime 5 (by decide +kernel)))))))
    (radPush 113 84680871 (by decide +kernel) (radPush 61 1388211 (by decide +kernel) (radPush 59 23529 (by decide +kernel) (radPush 31 759 (by decide +kernel) (radPush 23 33 (by decide +kernel) (radPush 11 3 (by decide +kernel) (radPrime 3 (by decide +kernel))))))))
    (Hazel.sound 10542805 9568938423 317621554 250 128 code8101 data8101 done8101)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban8673 : Excludes 3383822410727723965 117844848167366193700023 15317379 :=
  amplify 1490890765 5628111287 47641 4575873 0 31 15317379 (85270949942,206965612995)
    [(17,9),(23,11),(47,23),(61,31),(83,7)] realize8673
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban8820 : Excludes 164085861728795933346805 6709726169968772796183 15337560 :=
  amplifyLong 1577135440645 1927 322553 1865999577 0 248 15337560 (39297297490066,415435548092181)
    [(13,7),(37,19),(59,15),(61,31)] realize8820
    (radPush 83 19001631815 (by decide +kernel) (radPush 79 240526985 (by decide +kernel) (radPush 67 3589955 (by decide +kernel) (radPush 53 67735 (by decide +kernel) (radPush 31 2185 (by decide +kernel) (radPush 23 95 (by decide +kernel) (radPush 19 5 (by decide +kernel) (radPrime 5 (by decide +kernel)))))))))
    (radPush 47 41 (by decide +kernel) (radPrime 41 (by decide +kernel)))
    (Hazel.sound 1577135440645 1927 55128395 250 128 code8820 data8820 done8820)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban8921 : Excludes 75209943377197022485 3152237986679890383 15221250 :=
  amplifyLong 146847910885 96109126927 22631 5727 0 250 15221250 (114496151,50482461)
    [(23,11),(53,27),(61,5),(83,41)] realize8921
    (radPush 79 1858834315 (by decide +kernel) (radPush 71 26180765 (by decide +kernel) (radPush 43 608855 (by decide +kernel) (radPush 29 20995 (by decide +kernel) (radPush 19 1105 (by decide +kernel) (radPush 17 65 (by decide +kernel) (radPush 13 5 (by decide +kernel) (radPrime 5 (by decide +kernel)))))))))
    (radPush 67 1434464581 (by decide +kernel) (radPush 59 24312959 (by decide +kernel) (radPush 47 517297 (by decide +kernel) (radPush 41 12617 (by decide +kernel) (radPush 37 341 (by decide +kernel) (radPush 31 11 (by decide +kernel) (radPrime 11 (by decide +kernel))))))))
    (Hazel.sound 146847910885 96109126927 118799934790 252 128 code8921 data8921 done8921)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban9808 : Excludes 75209943377197022485 4667728219207658847 6311250 :=
  amplifyLong 146847910885 96109126927 22631 6969 0 250 6311250 (137919236,52044000)
    [(23,11),(53,27),(61,5),(101,17)] realize9808
    (radPush 79 1858834315 (by decide +kernel) (radPush 71 26180765 (by decide +kernel) (radPush 43 608855 (by decide +kernel) (radPush 29 20995 (by decide +kernel) (radPush 19 1105 (by decide +kernel) (radPush 17 65 (by decide +kernel) (radPush 13 5 (by decide +kernel) (radPrime 5 (by decide +kernel)))))))))
    (radPush 67 1434464581 (by decide +kernel) (radPush 59 24312959 (by decide +kernel) (radPush 47 517297 (by decide +kernel) (radPush 41 12617 (by decide +kernel) (radPush 37 341 (by decide +kernel) (radPush 31 11 (by decide +kernel) (radPrime 11 (by decide +kernel))))))))
    (Hazel.sound 146847910885 96109126927 118799934790 252 128 code8921 data8921 done8921)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban9934 : Excludes 75209943377197022485 4854419044953833223 6311250 :=
  amplifyLong 146847910885 96109126927 22631 7107 0 250 6311250 (139480775,47359383)
    [(23,11),(53,27),(61,5),(103,17)] realize9934
    (radPush 79 1858834315 (by decide +kernel) (radPush 71 26180765 (by decide +kernel) (radPush 43 608855 (by decide +kernel) (radPush 29 20995 (by decide +kernel) (radPush 19 1105 (by decide +kernel) (radPush 17 65 (by decide +kernel) (radPush 13 5 (by decide +kernel) (radPrime 5 (by decide +kernel)))))))))
    (radPush 67 1434464581 (by decide +kernel) (radPush 59 24312959 (by decide +kernel) (radPush 47 517297 (by decide +kernel) (radPush 41 12617 (by decide +kernel) (radPush 37 341 (by decide +kernel) (radPush 31 11 (by decide +kernel) (radPrime 11 (by decide +kernel))))))))
    (Hazel.sound 146847910885 96109126927 118799934790 252 128 code8921 data8921 done8921)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban9022 : Excludes 3332815130449786411885 2131907301192090909663 30667065 :=
  amplify 1736547085 311805943 1385359 2614821 0 29 30667065 (2064061445932,3344831702493)
    [(11,5),(23,11),(31,3),(59,29),(67,17),(79,13)] realize9022
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban9961 : Excludes 3332815130449786411885 2353262201235749763927 96719205 :=
  amplify 1736547085 311805943 1385359 2747217 0 29 96719205 (3072849391834,639445847574)
    [(11,5),(23,11),(31,3),(59,29),(67,17),(83,41)] realize9961
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban9181 : Excludes 1203285620026353325 2411192501454693758402367 25528965 :=
  amplify 913429693 13065236223 36295 13584927 0 31 25528965 (309948499270,428157579228)
    [(7,3),(23,11),(47,23),(61,31),(71,35)] realize9181
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban10529 : Excludes 725237829221511463611325 125717182875620343 6869520 :=
  amplifyLong 4263547237 81893989383 13042315 1239 0 752 6869520 (13195811255,2464213218)
    [(13,7),(17,9),(29,5),(59,29)] realize10529
    (radPush 83 51368039 (by decide +kernel) (radPush 61 842099 (by decide +kernel) (radPush 47 17917 (by decide +kernel) (radPush 41 437 (by decide +kernel) (radPush 23 19 (by decide +kernel) (radPrime 19 (by decide +kernel)))))))
    (radPush 79 1036632777 (by decide +kernel) (radPush 73 14200449 (by decide +kernel) (radPush 67 211947 (by decide +kernel) (radPush 53 3999 (by decide +kernel) (radPush 43 93 (by decide +kernel) (radPush 31 3 (by decide +kernel) (radPrime 3 (by decide +kernel))))))))
    (Hazel.sound 4263547237 81893989383 18685793859 754 128 code10529 data10529 done10529)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban10735 : Excludes 89883878990104011085 14316363435628574444223 20864736 :=
  amplify 80336985085 307941447 33449 6818397 0 32 20864736 (68500915357,95841333364)
    [(37,19),(53,27),(61,31),(83,41)] realize10735
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban12503 : Excludes 79971891636686148651546085 33659993801247414183 153066375 :=
  amplify 944605765 1562143 290966767 4641909 0 25 153066375 (1156720532715377,592412552620722)
    [(13,7),(31,5),(37,19),(43,11),(53,27),(61,31)] realize12503
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban8606 : Excludes 51754586895041485 2081568923966676467367 22667190 :=
  amplify 17113927285 16333522290327 1739 11289 0 38 22667190 (3477881,7854524)
    [(3,3),(37,19),(47,23),(53,13),(71,35)] realize8606
    (by decide +kernel) (by decide +kernel)

abbrev Row := Nat × Nat × Nat × Nat
def bounds : List (Row × Nat) := [
  ((48,2782732620203724810509943544325725,40627736835543,143360),246230985),
  ((152,10225691800193601504828975205,147219239737143,5504),9049320),
  ((443,135049196482795798486389925,16451656076025423,671744),15467295),
  ((884,235058534804779210525,508983893814093679143,819200),25804896),
  ((1139,18227416937860477221295606507525,60553055081027223,167936),378888510),
  ((1470,505369037080345690141722363685,10434886421237343,2064384),4566842280),
  ((1724,324445425944963247528520525,36095606479647,35840),24832962),
  ((1997,827186692461148980148976725,49328036706663,35840),7013160),
  ((2399,1814263438778996657898919157842045,3256842303,28672),7361550),
  ((2556,4086361388634734755306719152005,3256842303,28672),7265160),
  ((2929,235058534804779210525,561831444397579130847,819200),81384672),
  ((2948,50971987711229090452765,28021863871457509383,884736),25563189),
  ((3000,20661632108692569085,10570780472370606512343,458752),13296024),
  ((3133,1987902655021365127045,16803280644071455537184007,409600),1021731480),
  ((3136,11687672279528245,105143177738570812869906641367,409600),77875875),
  ((3273,1307407603180128759925,323641230324463740173651587863,819200),157897149795),
  ((3282,557841258844175846721090428365,10434886421237343,2064384),62413511160),
  ((4065,58607797163687853894085,28021863871457509383,884736),127815945),
  ((4411,9329025171685071504925,36510709630320732812247,221184),13306650),
  ((4437,641408130542127577569713642485,10434886421237343,3080192),13700526840),
  ((4798,2779518736600260046375330165,21619100697168447,167936),11416680),
  ((5819,2686500412104012905679615957199405,3256842303,28672),25232760),
  ((6265,1173402023907870026725,15652856960176013504487,458752),9748242),
  ((6290,70429867687657412998525,12688798099472358903,385024),84672315),
  ((6426,2943619536053555764405,16803280644071455537184007,835584),423644760),
  ((6661,289497103206015850383410725,40477356692487,143360),23357880),
  ((6872,2793949894325210559391730780308645,3256842303,28672),25232760),
  ((6945,11044418248072605752560101436674142525,3256842303,28672),13894345080),
  ((7416,38488455375519881967255706525,60553055081027223,167936),13809510),
  ((7707,1173402023907870026725,17567842303407036429063,458752),58806468),
  ((8101,5409738466643012718192090205,87330351950142543,393216),48981240),
  ((8606,51754586895041485,2081568923966676467367,983040),22667190),
  ((8673,3383822410727723965,117844848167366193700023,208896),15317379),
  ((8820,164085861728795933346805,6709726169968772796183,258048),15337560),
  ((8921,75209943377197022485,3152237986679890383,221184),15221250),
  ((9022,3332815130449786411885,2131907301192090909663,1769472),30667065),
  ((9181,1203285620026353325,2411192501454693758402367,1966080),25528965),
  ((9808,75209943377197022485,4667728219207658847,442368),6311250),
  ((9934,75209943377197022485,4854419044953833223,221184),6311250),
  ((9961,3332815130449786411885,2353262201235749763927,1769472),96719205),
  ((10529,725237829221511463611325,125717182875620343,102400),6869520),
  ((10735,89883878990104011085,14316363435628574444223,884736),20864736),
  ((12503,79971891636686148651546085,33659993801247414183,48128),153066375)]

def Certified (xs : List (Row × Nat)) :=
  ∀ i a b L N : Nat, ((i,a,b,L),N) ∈ xs →
    Fir.Excludes a b N

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem push {i a b L N : Nat} {xs : List (Row × Nat)}
    (safe : Fir.Excludes a b N)
    (tail : Certified xs) : Certified (((i,a,b,L),N)::xs) := by
  intro j c d M K mem
  rcases List.mem_cons.mp mem with e|ht
  · have eq : j=i ∧ c=a ∧ d=b ∧ M=L ∧ K=N := by
      simpa only [Prod.mk.injEq, and_assoc] using e
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := eq
    exact safe
  · exact tail _ _ _ _ _ ht

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem certified : Certified bounds := by
  unfold bounds
  apply push ban48
  apply push ban152
  apply push ban443
  apply push ban884
  apply push ban1139
  apply push ban1470
  apply push ban1724
  apply push ban1997
  apply push ban2399
  apply push ban2556
  apply push ban2929
  apply push ban2948
  apply push ban3000
  apply push ban3133
  apply push ban3136
  apply push ban3273
  apply push ban3282
  apply push ban4065
  apply push ban4411
  apply push ban4437
  apply push ban4798
  apply push ban5819
  apply push ban6265
  apply push ban6290
  apply push ban6426
  apply push ban6661
  apply push ban6872
  apply push ban6945
  apply push ban7416
  apply push ban7707
  apply push ban8101
  apply push ban8606
  apply push ban8673
  apply push ban8820
  apply push ban8921
  apply push ban9022
  apply push ban9181
  apply push ban9808
  apply push ban9934
  apply push ban9961
  apply push ban10529
  apply push ban10735
  apply push ban12503
  intro i a b L N mem
  simp at mem

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem boost (i a b L : Nat) (yes : (i,a,b,L) ∈ bounds.map Prod.fst) :
    Fir.Excludes a b (L+5467706) := by
  have checked : ∀ x ∈ bounds, x.1.2.2.2 + 5467706 ≤ x.2 := by decide +kernel
  obtain ⟨⟨row,N⟩,inside,e⟩ := List.mem_map.mp yes
  change row = (i,a,b,L) at e
  subst row
  have le : L+5467706 ≤ N := checked _ inside
  have ban := certified _ _ _ _ _ inside
  intro u v up vp top
  exact ban u v up vp (Nat.le_trans top (Nat.pow_le_pow_right (by decide : 0 < 2) le))
end Juniper

namespace Juniper

-- A,B,T,V,a,b in the public convention. The height is a*u^2+1.
abbrev PublicRow := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
private abbrev HeightCode := PublicRow × ℕ × ℕ × ℕ × ℕ

private def codes : List HeightCode := [
  ((1393699593,1154353773044645248705,694886400,576267865386909696000,40627736835543,2782732620203724810509943544325725),48,143360,12,35),
  ((380411472189,4229163685344969085,189612783360,2111886631895040000,147219239737143,10225691800193601504828975205),152,5504,7,43),
  ((66444759777,24212930998167802345,33116160000,12092002889658531840,16451656076025423,135049196482795798486389925),443,671744,14,41),
  ((35206743709904799,45696426710935,17575143505920000,22784491192320,508983893814093679143,235058534804779210525),884,819200,14,50),
  ((105816291009,15203919626454315785,52881776640,7572376116264960000,60553055081027223,18227416937860477221295606507525),1139,167936,12,41),
  ((5529881516289,290932523406032585,2759049216000,145137208895078400,10434886421237343,505369037080345690141722363685),1470,2064384,15,63),
  ((1313666211,1286690432253825018455,654796800,642911087914647552000,36095606479647,324445425944963247528520525),1724,35840,10,35),
  ((1535694303,1100662899879778027835,767047680,548826538463723520000,49328036706663,827186692461148980148976725),1997,35840,10,35),
  ((12478323,135457444471411302804935,6236160,67505664231037992960000,3256842303,1814263438778996657898919157842045),2399,28672,10,28),
  ((12478323,135457444471411302804935,6236160,67505664231037992960000,3256842303,4086361388634734755306719152005),2556,28672,10,28),
  ((36989363644583523,45696426710935,18476432916480000,22784491192320,561831444397579130847,235058534804779210525),2929,819200,14,50),
  ((636585653273757,2655230660911465,317827141632000,1324544281804800,28021863871457509383,50971987711229090452765),2948,884736,14,54),
  ((834357296908047,2025848819363915,415919702016000,1012157204889600,10570780472370606512343,20661632108692569085),3000,458752,13,56),
  ((29803429831799661,56714336383705,14885867578982400,28280254464000,16803280644071455537184007,1987902655021365127045),3133,409600,13,50),
  ((31382736430674633,53860240919485,15682435743744000,26843797094400,105143177738570812869906641367,11687672279528245),3136,409600,13,50),
  ((45203571184791981,37392659486105,22548789559296000,18669566361600,323641230324463740173651587863,1307407603180128759925),3273,819200,14,50),
  ((5529881516289,305663284084819045,2759049216000,152580142684569600,10434886421237343,557841258844175846721090428365),3282,2064384,15,63),
  ((636585653273757,2847175046037595,317827141632000,1421462156083200,28021863871457509383,58607797163687853894085),4065,884736,14,54),
  ((844313991803601,2146678610400415,421732168704000,1071246842265600,36510709630320732812247,9329025171685071504925),4411,221184,12,54),
  ((5529881516289,327759425102998735,2759049216000,163744543368806400,10434886421237343,641408130542127577569713642485),4437,3080192,16,47),
  ((76168383159,25934507562540627505,38083584000,12941273995621171200,21619100697168447,2779518736600260046375330165),4798,167936,12,41),
  ((12478323,164833757730271585340945,6236160,82323980769558528000000,3256842303,2686500412104012905679615957199405),5819,28672,10,28),
  ((1015302252864009,2025848819363915,507219148800000,1012157204889600,15652856960176013504487,1173402023907870026725),6265,458752,13,56),
  ((4001123226867,514067863856482705,2000310681600,256652889292800000,12688798099472358903,70429867687657412998525),6290,385024,13,47),
  ((29803429831799661,69013831021135,14885867578982400,34488115200000,16803280644071455537184007,2943619536053555764405),6426,835584,14,51),
  ((1391117871,1507836679111517749855,694886400,753581054736728064000,40477356692487,289497103206015850383410725),6661,143360,12,35),
  ((12478323,168097792536811616733835,6236160,83970460384949698560000,3256842303,2793949894325210559391730780308645),6872,28672,10,28),
  ((12478323,168097792536811616733835,6236160,83970460384949698560000,3256842303,11044418248072605752560101436674142525),6945,28672,10,28),
  ((105816291009,19822831918035373745,52881776640,9902337998192640000,60553055081027223,38488455375519881967255706525),7416,167936,12,41),
  ((1075617238182663,2025848819363915,537652297728000,1012157204889600,17567842303407036429063,1173402023907870026725),7707,458752,13,56),
  ((9635920991961,238817540718466255,4815562752000,119402821110988800,87330351950142543,5409738466643012718192090205),8101,393216,13,48),
  ((61463044378500501,29761119548615,30675134730240000,14867333775360,2081568923966676467367,51754586895041485),8606,983040,14,60),
  ((25753522479178551,71027526935365,12861161452339200,35460052992000,117844848167366193700023,3383822410727723965),8673,208896,12,51),
  ((3595781184879,508709767786366685,1794775449600,254102799734784000,6709726169968772796183,164085861728795933346805),8820,258048,12,63),
  ((550416969910929,3323315071238435,274460617728000,1661649931468800,3152237986679890383,75209943377197022485),8921,221184,12,54),
  ((815316727681203,2405741133128515,407231225856000,1201841838489600,2131907301192090909663,3332815130449786411885),9022,1769472,15,54),
  ((59163426775736907,33152930707435,29564986997145600,16554295296000,2411192501454693758402367,1203285620026353325),9181,1966080,15,60),
  ((669784505554263,3323315071238435,334708070400000,1661649931468800,4667728219207658847,75209943377197022485),9808,442368,13,54),
  ((683047565070189,3323315071238435,341402231808000,1661649931468800,4854419044953833223,75209943377197022485),9934,221184,12,54),
  ((856598587310631,2405741133128515,428114878464000,1201841838489600,2353262201235749763927,3332815130449786411885),9961,1769472,15,54),
  ((33822217615179,55606526082333655,16902625259520,27752356380672000,125717182875620343,725237829221511463611325),10529,102400,11,50),
  ((699889012800153,2687191814108165,349709488128000,1341363891732480,14316363435628574444223,89883878990104011085),10735,884736,14,54),
  ((7251325650987,274848885531611755,3624300288000,137272631073177600,33659993801247414183,79971891636686148651546085),12503,48128,10,47)]

def rows : List PublicRow := codes.map Prod.fst

private def toResidual : HeightCode → Row
  | ((_,_,_,_,a,b),i,L,_,_) => (i,b,a,L)

-- A single active upper bound suffices for each row.
private def validHeight : HeightCode → Bool
  | ((A,B,T,V,_,_),_,L,j,e) =>
    decide (j ≤ 17 ∧ L = e * 2^j ∧
      ((¬ 2^(j+2) ∣ T) ∧ 18*A ≤ 2^e ∨
       (¬ 2^(j+3) ∣ V) ∧ 18*B ≤ 2^e))

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem alignment :
    codes.map toResidual = bounds.map Prod.fst ∧
    codes.all validHeight = true ∧ rows.length = 43 := by
  decide +kernel

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem rowsLength : rows.length = 43 := alignment.2.2

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem byRow (A B T V a b : ℕ) (mem : (A,B,T,V,a,b) ∈ rows)
    (u v : ℕ) (up : 0 < u) (vp : 0 < v)
    (ta : ∀ j : ℕ, j ≤ 17 → ¬ 2^(j+2) ∣ T → a*u^2+1 ≤ (18*A)^(2^j))
    (tb : ∀ j : ℕ, j ≤ 17 → ¬ 2^(j+3) ∣ V → a*u^2+1 ≤ (18*B)^(2^j)) :
    a*u^2 ≠ b*v^2+2 := by
  unfold rows at mem
  obtain ⟨⟨row,i,L,j,e⟩,hc,eq⟩ := List.mem_map.mp mem
  change row = (A,B,T,V,a,b) at eq
  subst row
  have hr : (i,b,a,L) ∈ codes.map toResidual := List.mem_map.mpr ⟨_,hc,rfl⟩
  rw [alignment.1] at hr
  have ban := boost i b a L hr
  have ok := List.all_eq_true.mp alignment.2.1 _ hc
  change decide (j ≤ 17 ∧ L = e * 2^j ∧
    ((¬ 2^(j+2) ∣ T) ∧ 18*A ≤ 2^e ∨
     (¬ 2^(j+3) ∣ V) ∧ 18*B ≤ 2^e)) = true at ok
  obtain ⟨hj,hL,side⟩ := of_decide_eq_true ok
  have top : a*u^2+1 ≤ 2^L := by
    rw [hL, Nat.pow_mul]
    rcases side with ⟨active,small⟩ | ⟨active,small⟩
    · exact Nat.le_trans (ta j hj active) (Nat.pow_le_pow_left small (2^j))
    · exact Nat.le_trans (tb j hj active) (Nat.pow_le_pow_left small (2^j))
  intro hit
  exact ban v u vp up (Nat.le_trans top
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right L 5467706))) hit.symm

def PublicGoal (tags : List ℕ) : Prop :=
  ∀ P Q : Finset ℕ, Disjoint P Q → 3 ∈ P → (P ∪ Q).card = 21 →
    (∀ p : ℕ, p.Prime → 2 < p → p ≤ 61 → p ∈ P ∪ Q) →
    (∀ p ∈ P ∪ Q, p.Prime ∧ 2 < p ∧ p ≤ 113) →
    let A := ∏ p ∈ P, p
    let B := ∏ p ∈ Q, p
    let T := ∏ p ∈ P, (p-1)
    let V := ∏ p ∈ Q, (p-1)
    2*T < A → 2*100000000000000*V ≤ 100000000000001*B →
    ∀ f g : ℕ, f ∣ A → g ∣ B → (A*f)%8 = 5 → (B*g)%8 = 5 →
      let a := 3*A*f
      let b := B*g
      (∀ p ∈ P, ∃ w : ℕ, w < p ∧ (b*w^2+2)%p = 0) →
      (∀ p ∈ Q, ∃ w : ℕ, w < p ∧ a*w^2%p = 2%p) →
      (256*(A%12289) + A*B%256)*1187 + (a+b)%1187 ∈ tags →
      ∀ u v : ℕ, 0 < u → 0 < v →
        let K := a*u^2+1
        K ≤ (2^108)^(2^17) →
        (∀ i : ℕ, i ≤ 17 → ¬ 2^(i+2) ∣ T → K ≤ (18*A)^(2^i)) →
        (∀ i : ℕ, i ≤ 17 → ¬ 2^(i+3) ∣ V → K ≤ (18*B)^(2^i)) →
        a*u^2 ≠ b*v^2+2

def Covered (tags : List ℕ) : Prop :=
  ∀ P Q : Finset ℕ, Disjoint P Q → 3 ∈ P → (P ∪ Q).card = 21 →
    (∀ p : ℕ, p.Prime → 2 < p → p ≤ 61 → p ∈ P ∪ Q) →
    (∀ p ∈ P ∪ Q, p.Prime ∧ 2 < p ∧ p ≤ 113) →
    let A := ∏ p ∈ P, p
    let B := ∏ p ∈ Q, p
    let T := ∏ p ∈ P, (p-1)
    let V := ∏ p ∈ Q, (p-1)
    2*T < A → 2*100000000000000*V ≤ 100000000000001*B →
    ∀ f g : ℕ, f ∣ A → g ∣ B → (A*f)%8 = 5 → (B*g)%8 = 5 →
      let a := 3*A*f
      let b := B*g
      (∀ p ∈ P, ∃ w : ℕ, w < p ∧ (b*w^2+2)%p = 0) →
      (∀ p ∈ Q, ∃ w : ℕ, w < p ∧ a*w^2%p = 2%p) →
      (256*(A%12289) + A*B%256)*1187 + (a+b)%1187 ∈ tags →
      ∀ u v : ℕ, 0 < u → 0 < v →
        a*u^2 = b*v^2+2 → (A,B,T,V,a,b) ∈ rows

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem viaRows (tags : List ℕ) (member : Covered tags) : PublicGoal tags := by
  intro P Q dis three card req pr A B T V ra rb f g fd gd af bg a b rp rq tag
  intro u v up vp K _maxK ta tb hit
  have mem := member P Q dis three card req pr ra rb f g fd gd af bg rp rq tag u v up vp hit
  exact byRow A B T V a b mem u v up vp ta tb hit

def tags2 : List ℕ := [264503744,264608384,455142503,537800898,673196646,933326171,1000771265,1091201575,1132043792,1132169082,1247025910,1306039060,1429957232,1494562807,1515833534,1515834510,1515848574,1515848724,1515907595,1525757275,1528430597,1545079036,1602437529,1665211427,1821113519,1945627220,1993962327,1994202041,2351916085,2608675932,2728283347,2740077632,3040360098,3040433127,3053580714,3059221812,3060850038,3272214187,3272333184,3272339536,3356842517,3557549498,3609642945]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem viaH2 : Covered tags2 → PublicGoal tags2 := viaRows tags2
end Juniper

namespace JuniperScope
open JuniperHalf

def key (a X : Nat) := 256*(a%12289) + X%256

def tags := Juniper.tags2

def pairs : List Candidate := [
  (12478323,135457444471411302804935),
  (12478323,164833757730271585340945),
  (12478323,168097792536811616733835),
  (1313666211,1286690432253825018455),
  (1391117871,1507836679111517749855),
  (1393699593,1154353773044645248705),
  (1535694303,1100662899879778027835),
  (66444759777,24212930998167802345),
  (76168383159,25934507562540627505),
  (105816291009,15203919626454315785),
  (105816291009,19822831918035373745),
  (380411472189,4229163685344969085),
  (3595781184879,508709767786366685),
  (3848732083443,418013607803823955),
  (4001123226867,514067863856482705),
  (5529881516289,290932523406032585),
  (5529881516289,305663284084819045),
  (5529881516289,327759425102998735),
  (6625931465361,255101000320525205),
  (6625931465361,310424108823771635),
  (7236767721711,284222037981311885),
  (7251325650987,274848885531611755),
  (9635920991961,238817540718466255),
  (33822217615179,55606526082333655),
  (33978194275263,57726463402394215),
  (385697552881719,4171201947355135),
  (476949288546627,3373151868142595),
  (529725907364043,3190861012027535),
  (550416969910929,3323315071238435),
  (636585653273757,2655230660911465),
  (636585653273757,2847175046037595),
  (669784505554263,3323315071238435),
  (683047565070189,3323315071238435),
  (699889012800153,2687191814108165),
  (815316727681203,2405741133128515),
  (834357296908047,2025848819363915),
  (844313991803601,2146678610400415),
  (856598587310631,2405741133128515),
  (1015302252864009,2025848819363915),
  (1075617238182663,2025848819363915),
  (25753522479178551,71027526935365),
  (29803429831799661,56714336383705),
  (29803429831799661,69013831021135),
  (31382736430674633,53860240919485),
  (35206743709904799,45696426710935),
  (36456324476211267,44130131240195),
  (36989363644583523,45696426710935),
  (45203571184791981,37392659486105),
  (59163426775736907,33152930707435),
  (61463044378500501,29761119548615)]

abbrev Full := Nat × Nat × Nat × Nat
def records : List Full := [
  (12478323,135457444471411302804935,6236160,67505664231037992960000),
  (12478323,164833757730271585340945,6236160,82323980769558528000000),
  (12478323,168097792536811616733835,6236160,83970460384949698560000),
  (1313666211,1286690432253825018455,654796800,642911087914647552000),
  (1391117871,1507836679111517749855,694886400,753581054736728064000),
  (1393699593,1154353773044645248705,694886400,576267865386909696000),
  (1535694303,1100662899879778027835,767047680,548826538463723520000),
  (66444759777,24212930998167802345,33116160000,12092002889658531840),
  (76168383159,25934507562540627505,38083584000,12941273995621171200),
  (105816291009,15203919626454315785,52881776640,7572376116264960000),
  (105816291009,19822831918035373745,52881776640,9902337998192640000),
  (380411472189,4229163685344969085,189612783360,2111886631895040000),
  (3595781184879,508709767786366685,1794775449600,254102799734784000),
  (3848732083443,418013607803823955,1916964403200,208893134241792000),
  (4001123226867,514067863856482705,2000310681600,256652889292800000),
  (5529881516289,290932523406032585,2759049216000,145137208895078400),
  (5529881516289,305663284084819045,2759049216000,152580142684569600),
  (5529881516289,327759425102998735,2759049216000,163744543368806400),
  (6625931465361,255101000320525205,3310859059200,127150118903808000),
  (6625931465361,310424108823771635,3310859059200,155061120614400000),
  (7236767721711,284222037981311885,3614847160320,142021361664000000),
  (7251325650987,274848885531611755,3624300288000,137272631073177600),
  (9635920991961,238817540718466255,4815562752000,119402821110988800),
  (33822217615179,55606526082333655,16902625259520,27752356380672000),
  (33978194275263,57726463402394215,16966236672000,28847147109580800),
  (385697552881719,4171201947355135,192489666969600,2080323108864000),
  (476949288546627,3373151868142595,238291556106240,1680465346560000),
  (529725907364043,3190861012027535,264673292083200,1590550069248000),
  (550416969910929,3323315071238435,274460617728000,1661649931468800),
  (636585653273757,2655230660911465,317827141632000,1324544281804800),
  (636585653273757,2847175046037595,317827141632000,1421462156083200),
  (669784505554263,3323315071238435,334708070400000,1661649931468800),
  (683047565070189,3323315071238435,341402231808000,1661649931468800),
  (699889012800153,2687191814108165,349709488128000,1341363891732480),
  (815316727681203,2405741133128515,407231225856000,1201841838489600),
  (834357296908047,2025848819363915,415919702016000,1012157204889600),
  (844313991803601,2146678610400415,421732168704000,1071246842265600),
  (856598587310631,2405741133128515,428114878464000,1201841838489600),
  (1015302252864009,2025848819363915,507219148800000,1012157204889600),
  (1075617238182663,2025848819363915,537652297728000,1012157204889600),
  (25753522479178551,71027526935365,12861161452339200,35460052992000),
  (29803429831799661,56714336383705,14885867578982400,28280254464000),
  (29803429831799661,69013831021135,14885867578982400,34488115200000),
  (31382736430674633,53860240919485,15682435743744000,26843797094400),
  (35206743709904799,45696426710935,17575143505920000,22784491192320),
  (36456324476211267,44130131240195,18149025742848000,22064032972800),
  (36989363644583523,45696426710935,18476432916480000,22784491192320),
  (45203571184791981,37392659486105,22548789559296000,18669566361600),
  (59163426775736907,33152930707435,29564986997145600,16554295296000),
  (61463044378500501,29761119548615,30675134730240000,14867333775360)]

def active (n : Nat) : Bool :=
  decide (((0x20040000010002000800400000001000004020000010080000020040c1000200101200000000040800020000000002080000000000203004002080800001101000000500000408040000000001100000000000000000008800000000002010000000000008000000200800000001008100000040000010000000000400200200081000000000400100000010000140000008200044000000000000200400008000080000000140000c0000090000020408000200000208002 : Nat) >>> (n%1543)) % 2 = 1) &&
  decide (((0x90000008008000000400000000000000000000080000c000000000000000000000010000010000000018200000001004006000000000000000002000000000041000000000000010001004400000040000000000000000000000000000000010000000000000000000000000000000400080100000000000004008000002a0000010400000000000000000000000000100000000010000000001000000000000000003000200000000020000000040008000000000000000020040000000000000000000000000000040000000000000000000000800000000000400000c8000000040000400200000004000004000000000000000000000000000000800210000008210000000000040000000000020000000000000000000000040200100042000000080080000800000000000000000000800000000008000000000000200000000010000000000000208040020000020000000000002000000000000200080002002000000000000000000000000000 : Nat) >>> (n%2957)) % 2 = 1) &&
  decide (((0xe0000000100201000400200000080050000002000000808004000001014040020000100040400000000040010000000000020088008000000001200220800040010000000000100040000000400000000000000044100000004100104040004402000000004044080c0000060022080080080a0000000402002000000828008000043000140084082 : Nat) >>> (n%1097)) % 2 = 1)

def hint (X A : Nat) : Nat :=
  ((0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000310000000000000000000000000000000000000000000000050000000000000000000000000013000000000000000000000000000027000000000000000000000000000012000000000000000000000000002500000000000030000000000000000000000000000000000000000000000000000000000000000000000000000007000000000e0000001f0000000000000000000000000000000000002d000014000000000000000000000000000000000000260000000000000000000000002203000000001500000000000000002800000000001c001900060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e0000000000000000001d00000000000000000000000000000000210000000000000000000000000000000000002400000000000000000000002a00000000000000000000000000000000000000000000001b0000000000290000000000000011000000002000000004100000000000000000000000000000000000000000000000000000000a00000000000000000000000000000000002b000000000000000000000000000000002f00000000090000010000000000000000000000000000000000000000000000002c1700000000000c0000000000000000000000000000001800000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000002300000000000000000000000000000b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a000000000f2e000000000000000000000000000000001600000000000000000000000d000000000000000000000000000000000000 : Nat) >>> (8*((A+3*X)%739)))%256

def locate (i A B T V : Nat) : Bool :=
  match records[i]? with
  | none => false
  | some r => decide (r = (A,B,T,V))

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem located {i A B T V : Nat}
    (hit : locate i A B T V = true) : (A,B,T,V) ∈ records := by
  cases h : records[i]? with
  | none => simp [locate,h] at hit
  | some r =>
    have ok : decide (r = (A,B,T,V)) = true := by simpa only [locate,h] using hit
    rw [← of_decide_eq_true ok]
    exact List.mem_of_getElem? h

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem project : records.map (fun r => (r.1,r.2.1)) = pairs := by decide +kernel

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem positive : ∀ L ∈ JuniperSupport.lastFour, 0 < wholeT L := by decide +kernel

def inspect (L : List Nat) (x y : Ratio) : Bool :=
  let X := wholeA L
  let a := x.1*y.1
  let t := x.2*y.2
  if active (key a X) then locate (hint X a) a (X/a) t (wholeT L/t)
  else true

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem hits : tags.all (fun z => active (z/1187)) = true := by decide +kernel

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem count : tags.length = 43 ∧ pairs.length = 50 := by decide +kernel

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem selected (A B n : Nat)
    (tag : (256*(A%12289)+A*B%256)*1187+n%1187 ∈ tags) :
    active (key A (A*B)) = true := by
  have t := List.all_eq_true.mp hits _ tag
  have h : ((256*(A%12289)+A*B%256)*1187+n%1187)/1187 = key A (A*B) := by
    unfold key
    omega
  change active (((256*(A%12289)+A*B%256)*1187+n%1187)/1187) = true at t
  rw [h] at t
  exact t

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem extract (L : List Nat) (hl : L ∈ JuniperSupport.lastFour) (x y : Ratio) (A B T V n : Nat)
    (ha : 0 < A) (eq : x.1*y.1 = A) (top : wholeA L = A*B)
    (et : x.2*y.2 = T) (bot : wholeT L = T*V)
    (tag : (256*(A%12289)+A*B%256)*1187+n%1187 ∈ tags)
    (tested : inspect L x y = true) : (A,B,T,V) ∈ records := by
  have good := selected A B n tag
  have hp := positive L hl
  rw [bot] at hp
  have tp : 0 < T := by
    cases T with
    | zero => simp at hp
    | succ t => exact Nat.succ_pos t
  simp only [inspect,eq,et,top,bot,if_pos good,Nat.mul_div_cancel_left B ha,
    Nat.mul_div_cancel_left V tp] at tested
  exact located tested

end JuniperScope

namespace JuniperUnsorted
open JuniperHalf

def allRows (seed : Ratio) (ps : List Nat) : List Ratio :=
  match ps with
  | [] => [seed]
  | p :: rest => allRows (inP p seed) rest ++ allRows (inQ p seed) rest

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem commute (p q : Nat) (z : Ratio) :
    inP p (inP q z) = inP q (inP p z) := by
  exact Prod.ext (Nat.mul_left_comm p q z.1)
    (Nat.mul_left_comm (p-1) (q-1) z.2)

-- choose processes the tail first, whereas allRows updates the seed first.
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem slide (p : Nat) (keep : Nat → Bool) (seed : Ratio) (ps : List Nat) :
    inP p (choose keep inP inQ seed ps) =
      choose keep inP inQ (inP p seed) ps := by
  induction ps with
  | nil => rfl
  | cons q rest ih =>
    by_cases h : keep q = true
    · simp only [choose, if_pos h]
      exact (commute p q _).trans (congrArg (inP q) ih)
    · simp only [choose, if_neg h]
      exact ih

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem mem (seed : Ratio) (ps : List Nat) (keep : Nat → Bool) :
    choose keep inP inQ seed ps ∈ allRows seed ps := by
  induction ps generalizing seed with
  | nil => simp [choose, allRows]
  | cons p rest ih =>
    simp only [choose, allRows, List.mem_append]
    by_cases h : keep p = true
    · rw [if_pos h, slide]
      exact Or.inl (ih (inP p seed))
    · rw [if_neg h]
      exact Or.inr (ih seed)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem left (keep : Nat → Bool)
    (win : window (choose keep inP inQ (3,2) firstTen) = true) :
    choose keep inP inQ (3,2) firstTen ∈ (allRows (3,2) firstTen).filter window :=
  List.mem_filter.mpr ⟨mem (3,2) firstTen keep, win⟩

end JuniperUnsorted

namespace JuniperInvert

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem recover (a b k i : Nat) (inv : a*i%12289 = 1) (hit : a*b%12289 = k) :
    b%12289 = k*i%12289 := by
  calc
    b%12289 = (a*i%12289 * (b%12289))%12289 := by
      rw [inv, Nat.one_mul, Nat.mod_mod]
    _ = a*i*b%12289 := (Nat.mul_mod (a*i) b 12289).symm
    _ = a*b*i%12289 := by
      rw [Nat.mul_assoc a i b, Nat.mul_comm i b, Nat.mul_assoc a b i]
    _ = k*i%12289 := by
      rw [← hit, Nat.mul_mod (a*b) i 12289, Nat.mul_mod (a*b%12289) i 12289,
          Nat.mod_mod]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem components (a b X z n : Nat)
    (tag : (256*(a*b%12289)+X%256)*1187+n%1187 = z) :
    z/1187%256 = X%256 ∧ z/1187/256 = a*b%12289 := by
  have strip (q : Nat) : (q*1187+n%1187)/1187 = q := by omega
  have unpack (r : Nat) : (256*r+X%256)%256 = X%256 ∧ (256*r+X%256)/256 = r := by
    omega
  rw [← tag, strip]
  exact unpack (a*b%12289)

end JuniperInvert

namespace JuniperBack
open JuniperHalf JuniperScope

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem pred_cons (p : Nat) (ps : List Nat) :
    predProd (p :: ps) = (p-1)*predProd ps := by
  simp [predProd, product]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem pred_le (ps : List Nat) : predProd ps ≤ product ps := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    rw [pred_cons, product]
    exact Nat.mul_le_mul (Nat.sub_le _ _) ih

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem ratio_filter (keep : Nat → Bool) (ps : List Nat) :
    product (ps.filter keep) * predProd ps ≤ product ps * predProd (ps.filter keep) := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    cases h : keep p with
    | false =>
      rw [show (p :: ps).filter keep = ps.filter keep by simp [List.filter_cons, h],
        pred_cons, product]
      calc
        _ = (p-1)*(product (ps.filter keep) * predProd ps) := by grind only
        _ ≤ p*(product ps * predProd (ps.filter keep)) :=
          Nat.mul_le_mul (Nat.sub_le _ _) ih
        _ = _ := by grind only
    | true =>
      rw [show (p :: ps).filter keep = p :: ps.filter keep by simp [List.filter_cons, h],
        pred_cons, pred_cons, product, product]
      calc
        _ = (p*(p-1))*(product (ps.filter keep) * predProd ps) := by grind only
        _ ≤ (p*(p-1))*(product ps * predProd (ps.filter keep)) :=
          Nat.mul_le_mul_left _ ih
        _ = _ := by grind only

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem rightBounds (keep : Nat → Bool) (ps : List Nat)
    (pos : 0 < predProd ps) (cap : 51*product ps ≤ 61*predProd ps) :
    let y := choose keep inP inQ (1,1) ps
    y.2 ≤ y.1 ∧ 51*y.1 ≤ 61*y.2 := by
  dsimp only
  rw [chosen]
  simp only [Nat.one_mul]
  refine ⟨pred_le _, Nat.le_of_mul_le_mul_right ?_ pos⟩
  calc
    _ = 51*(product (ps.filter keep) * predProd ps) := by grind only
    _ ≤ 51*(product ps * predProd (ps.filter keep)) := Nat.mul_le_mul_left _ (ratio_filter keep ps)
    _ = 51*product ps*predProd (ps.filter keep) := by grind only
    _ ≤ 61*predProd ps*predProd (ps.filter keep) := Nat.mul_le_mul_right _ cap
    _ = _ := by grind only

abbrev Entry := Ratio × Nat

inductive Tree where
  | leaf (ys : List Ratio)
  | node (mid : Nat) (l r : Tree)

def Tree.atKey : Tree → Nat → List Ratio
  | .leaf ys, _ => ys
  | .node mid l r, k => if k < mid then l.atKey k else r.atKey k

def invite (L ks : List Nat) (z : Nat) : Bool :=
  if z/1187%256 = wholeA L%256 then decide (z/1187/256 ∈ ks) else true

def arrivals (L : List Nat) (mask : Nat) (t : Tree) : Bool :=
  (JuniperUnsorted.allRows (1,1) (lastTen L)).all (fun y =>
    if mask.testBit (y.1%12289) then decide (y ∈ t.atKey (y.1%12289)) else true)

def attempt (L : List Nat) (x : Ratio) (r : Nat) (y : Ratio) : Bool :=
  if decide (y.1%12289 = r) && lower x y && upper (wholeA L) (wholeT L) x y then
    inspect L x y
  else true

def queries (L : List Nat) (xs : List Entry) (ks : List Nat) (mask : Nat) (t : Tree) : Bool :=
  xs.all (fun e => ks.all (fun k =>
    let r := k*e.2%12289
    mask.testBit r && (t.atKey r).all (attempt L e.1 r)))

def LeftOK (xs : List Entry) : Prop :=
  xs.map Prod.fst = (JuniperUnsorted.allRows (3,2) firstTen).filter window ∧
  xs.all (fun e => decide (e.1.1*e.2%12289 = 1)) = true

def Done (L : List Nat) : Prop :=
  ∀ (keep : Nat → Bool) (n : Nat),
    let A := product (left keep L)
    let B := product (right keep L)
    let T := predProd (left keep L)
    let V := predProd (right keep L)
    2*T < A → 2*100000000000000*V ≤ 100000000000001*B →
    (256*(A%12289)+A*B%256)*1187+n%1187 ∈ tags →
    (A,B,T,V) ∈ records

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem reach (L : List Nat) (xs : List Entry) (ks : List Nat) (mask : Nat) (t : Tree)
    (lx : LeftOK xs) (tz : tags.all (invite L ks) = true)
    (ar : arrivals L mask t = true) (q : queries L xs ks mask t = true)
    (x y : Ratio) (n : Nat)
    (mx : x ∈ (JuniperUnsorted.allRows (3,2) firstTen).filter window)
    (my : y ∈ JuniperUnsorted.allRows (1,1) (lastTen L))
    (tag : (256*(x.1*y.1%12289)+wholeA L%256)*1187+n%1187 ∈ tags)
    (lo : lower x y = true) (hi : upper (wholeA L) (wholeT L) x y = true) :
    inspect L x y = true := by
  rw [← lx.1] at mx
  obtain ⟨⟨z,i⟩,mi,h⟩ := List.mem_map.mp mx
  change z = x at h
  subst z
  have inv : x.1*i%12289 = 1 := of_decide_eq_true (List.all_eq_true.mp lx.2 _ mi)
  have it := List.all_eq_true.mp tz _ tag
  have cp := JuniperInvert.components x.1 y.1 (wholeA L) _ n rfl
  rw [invite,if_pos cp.1] at it
  rw [cp.2] at it
  have mem : x.1*y.1%12289 ∈ ks := of_decide_eq_true it
  have atx := List.all_eq_true.mp (List.all_eq_true.mp q _ mi) _ mem
  change (mask.testBit (x.1*y.1%12289*i%12289) &&
    (t.atKey (x.1*y.1%12289*i%12289)).all (attempt L x (x.1*y.1%12289*i%12289))) = true at atx
  rw [← JuniperInvert.recover x.1 y.1 _ i inv rfl,Bool.and_eq_true] at atx
  have aty := List.all_eq_true.mp ar y my
  change (if mask.testBit (y.1%12289) then decide (y ∈ t.atKey (y.1%12289)) else true) = true at aty
  rw [if_pos atx.1] at aty
  have test := List.all_eq_true.mp atx.2 y (of_decide_eq_true aty)
  simpa [attempt,lo,hi] using test

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem complete (L : List Nat) (hl : L ∈ JuniperSupport.lastFour)
    (xs : List Entry) (ks : List Nat) (mask : Nat) (t : Tree)
    (lx : LeftOK xs) (tz : tags.all (invite L ks) = true)
    (ar : arrivals L mask t = true) (q : queries L xs ks mask t = true) : Done L := by
  intro keep n A B T V ra rb tag
  let x := choose keep inP inQ (3,2) firstTen
  let y := choose keep inP inQ (1,1) (lastTen L)
  have st : x.1*y.1 = A ∧ x.2*y.2 = T := scale keep L
  have ht : A*B = wholeA L ∧ T*V = wholeT L := total keep L
  apply extract L hl x y A B T V n (Nat.lt_of_le_of_lt (Nat.zero_le _) ra) st.1 ht.1.symm st.2 ht.2.symm tag
  have top : x.1*y.1*B = wholeA L := by rw [st.1,ht.1]
  have bot : x.2*y.2*V = wholeT L := by rw [st.2,ht.2]
  have lo : 2*(x.2*y.2) < x.1*y.1 := by rw [st.1,st.2]; exact ra
  obtain ⟨_,pos,cap,band⟩ := bounds L hl
  have wx := inWindow x y B V (wholeA L) (wholeT L) top bot lo rb
    (rightBounds keep (lastTen L) pos cap) band
  have tg : (256*(x.1*y.1%12289)+wholeA L%256)*1187+n%1187 ∈ tags := by
    rw [st.1,← ht.1]
    exact tag
  refine reach L xs ks mask t lx tz ar q x y n (JuniperUnsorted.left keep wx)
    (JuniperUnsorted.mem (1,1) (lastTen L) keep) tg (decide_eq_true lo) ?_
  · unfold upper
    apply decide_eq_true
    rw [st.1,st.2,← ht.1,← ht.2]
    calc
      _ = (2*100000000000000*V)*(A*T) := by grind only
      _ ≤ (100000000000001*B)*(A*T) := Nat.mul_le_mul_right _ rb
      _ = _ := by grind only

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem empty (L : List Nat) (no : tags.all (invite L []) = true) : Done L := by
  intro keep n A B T V ra rb tag
  have h := List.all_eq_true.mp no _ tag
  have top : A*B = wholeA L := (total keep L).1
  have cp := JuniperInvert.components 1 A (A*B) _ n rfl
  rw [Nat.one_mul,top] at cp
  rw [top] at h
  simp [invite,cp.1] at h

end JuniperBack

namespace JuniperBack

def xs : List Entry := [
  ((255,128),1253),
  ((285,144),7589),
  ((345,176),9475),
  ((13485,6720),9114),
  ((16095,8064),9961),
  ((435,224),12176),
  ((17205,8640),6147),
  ((465,240),6237),
  ((555,288),6222),
  ((15,8),9012),
  ((6699,3360),3823),
  ((7161,3600),405),
  ((8547,4320),2000),
  ((231,120),266),
  ((5187,2592),6629),
  ((6279,3168),1736),
  ((7917,4032),9852),
  ((8463,4320),1288),
  ((10101,5184),747),
  ((273,144),3061),
  ((6783,3456),6515),
  ((254541,126720),5103),
  ((303807,152064),622),
  ((8211,4224),10725),
  ((320943,161280),6166),
  ((383061,193536),9816),
  ((10353,5376),6811),
  ((409479,207360),2840),
  ((11067,5760),6768),
  ((13209,6912),2017),
  ((357,192),895),
  ((266133,133056),4680),
  ((284487,142560),7153),
  ((339549,171072),8318),
  ((9177,4752),541),
  ((358701,181440),2283),
  ((428127,217728),4902),
  ((11571,6048),9328),
  ((457653,233280),5775),
  ((12369,6480),4762),
  ((14763,7776),6979),
  ((399,216),154),
  ((434217,221760),7229),
  ((518259,266112),6721),
  ((14007,7392),2897),
  ((554001,285120),10648),
  ((14973,7920),728),
  ((17871,9504),10574),
  ((483,264),10279),
  ((698523,362880),10140),
  ((18879,10080),6510),
  ((22533,12096),7115),
  ((609,336),5186),
  ((24087,12960),11413),
  ((651,360),4455),
  ((777,432),9711),
  ((21,12),2926),
  ((138567,69120),8397),
  ((167739,84480),525),
  ((211497,107520),6349),
  ((226083,115200),10300),
  ((269841,138240),9294),
  ((7293,3840),12075),
  ((187473,95040),8878),
  ((8746023,4354560),4279),
  ((236379,120960),10855),
  ((9349197,4665600),1228),
  ((252681,129600),8569),
  ((301587,155520),1201),
  ((8151,4320),7570),
  ((8870433,4435200),11096),
  ((10587291,5322240),329),
  ((286143,147840),12173),
  ((11317449,5702400),9029),
  ((305877,158400),2270),
  ((365079,190080),9541),
  ((9867,5280),8925),
  ((14269827,7257600),10551),
  ((385671,201600),9428),
  ((460317,241920),7567),
  ((12441,6720),9621),
  ((492063,259200),11043),
  ((13299,7200),3054),
  ((15873,8640),10530),
  ((429,240),8651),
  ((7109553,3548160),3001),
  ((7599867,3801600),7168),
  ((9070809,4561920),2020),
  ((245157,126720),1006),
  ((9582441,4838400),7380),
  ((11437107,5806080),10501),
  ((309111,161280),7578),
  ((12225873,6220800),7445),
  ((330429,172800),5107),
  ((394383,207360),9593),
  ((10659,5760),10849),
  ((11599797,5913600),3425),
  ((13844919,7096320),3866),
  ((374187,197120),7863),
  ((14799741,7603200),4013),
  ((399993,211200),1013),
  ((477411,253440),1513),
  ((12903,7040),6825),
  ((18660543,9676800),4454),
  ((504339,268800),5041),
  ((601953,322560),2895),
  ((16269,8960),8803),
  ((643467,345600),6276),
  ((17391,9600),11010),
  ((20757,11520),10221),
  ((561,320),9507),
  ((479685723,239500800),2198),
  ((12964479,6652800),7592),
  ((15473733,7983360),6693),
  ((418209,221760),1861),
  ((16540887,8553600),2297),
  ((447051,237600),11255),
  ((533577,285120),9762),
  ((14421,7920),4813),
  ((20855901,10886400),1398),
  ((563673,302400),2570),
  ((672771,362880),6471),
  ((18183,10080),5936),
  ((719169,388800),3675),
  ((19437,10800),796),
  ((23199,12960),3324),
  ((627,360),98),
  ((25246617,13305600),4895),
  ((682341,369600),9069),
  ((814407,443520),4277),
  ((22011,12320),10781),
  ((870573,475200),6776),
  ((23529,13200),4932),
  ((28083,15840),1143),
  ((759,440),5424),
  ((1097679,604800),1984),
  ((29667,16800),11963),
  ((35409,20160),59),
  ((957,560),2183),
  ((37851,21600),8380),
  ((1023,600),2835),
  ((1221,720),1711),
  ((8402199,4257792),1594),
  ((8981661,4561920),2284),
  ((10720047,5474304),10217),
  ((289731,152064),9359),
  ((419014011,209018880),10746),
  ((11324703,5806080),4354),
  ((13516581,6967296),1323),
  ((365313,193536),12084),
  ((14448759,7464960),4409),
  ((390507,207360),3376),
  ((466089,248832),1500),
  ((12597,6912),6344),
  ((507227487,255467520),5137),
  ((13708851,7096320),5734),
  ((16362177,8515584),11779),
  ((442221,236544),5708),
  ((17490603,9123840),1505),
  ((472719,253440),6529),
  ((564213,304128),9788),
  ((15249,8448),5775),
  ((22053369,11612160),7550),
  ((596037,322560),8992),
  ((711399,387072),559),
  ((19227,10752),8394),
  ((760461,414720),10037),
  ((20553,11520),2699),
  ((24531,13824),3922),
  ((663,384),9935),
  ((566901309,287400960),8477),
  ((15321657,7983360),6424),
  ((18287139,9580032),4718),
  ((494247,266112),2520),
  ((19548321,10264320),53),
  ((528333,285120),1961),
  ((630591,342144),1643),
  ((17043,9504),11635),
  ((24647883,13063680),10636),
  ((666159,362880),284),
  ((795093,435456),10202),
  ((21489,12096),8804),
  ((849927,466560),1219),
  ((22971,12960),8236),
  ((27417,15552),922),
  ((741,432),9536),
  ((29836911,15966720),1306),
  ((806403,443520),11455),
  ((962481,532224),3619),
  ((26013,14784),11013),
  ((1028859,570240),1007),
  ((27807,15840),392),
  ((33189,19008),6639),
  ((897,528),12152),
  ((1297257,725760),5460),
  ((35061,20160),5396),
  ((41847,24192),9503),
  ((1131,672),7519),
  ((44733,25920),10872),
  ((1209,720),9016),
  ((741332481,383201280),2868),
  ((20036013,10644480),7804),
  ((23913951,12773376),2885),
  ((646323,354816),8433),
  ((25563189,13685760),9438),
  ((690897,380160),5114),
  ((824619,456192),9931),
  ((22287,12672),11066),
  ((32231847,17418240),4519),
  ((871131,483840),7446),
  ((1039737,580608),4910),
  ((28101,16128),9624),
  ((1111443,622080),8161),
  ((30039,17280),7021),
  ((35853,20736),7211),
  ((969,576),8738),
  ((39017499,21288960),5336),
  ((1054527,591360),808),
  ((1258629,709632),5659),
  ((34017,19712),470),
  ((1345431,760320),7276),
  ((36363,21120),11143),
  ((43401,25344),4354),
  ((1696413,967680),12127),
  ((45849,26880),6295),
  ((54723,32256),7267),
  ((58497,34560),7591),
  ((43607793,23950080),11889),
  ((1178589,665280),9778),
  ((1406703,798336),12178),
  ((38019,22176),8182),
  ((1503717,855360),689),
  ((40641,23760),915),
  ((48507,28512),9070),
  ((1895991,1088640),3089),
  ((51243,30240),3692),
  ((61161,36288),9736),
  ((65379,38880),3558),
  ((2295147,1330560),4689),
  ((62031,36960),1447)]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem left_ok : LeftOK xs := by
  unfold LeftOK
  decide +kernel

end JuniperBack

namespace JuniperBack
open JuniperScope

def ks01 : List Nat := [
  870,
  4103,
  4705,
  6402,
  8584,
  10768]
def mask01 : Nat := 0x1c10400010000000a0482042401080000004800501900081008040881000141040000802230010a0000c02042100000800008000020000020000504100200001080902006820004101005020000008000010000840300084401000002400804010040100000000801000118080201008800600000400080040540104052000820000040000220205034004000020c010200080040004400000c00000a800410800028002000040002000120000080001860040108000100000c8000400001110000141200000280008400020080a00000010400008020008200800000080044200000000260091104108110400c50001002001240006204000000002000400080000042008081020000080048000000801200440200081c0400080001a15088041004008002224000000010000818082008000000004420000108400090c0400000100300002860000042200401000120000800000548004000000800010888230040004000002080c80111804800108102051200080000040000000092082002800500000080042002811000010004c0004000c2d0800020001000442020000804006400808000486301000840040000c1000000088400000081000404a28040002484860100440021d40007800040020000096000048004004080008020900020111000100800028a000000421110044014080080104042018011000004000008e00000008026040000040088000c000802000608040000021100000120010420205104180000000012010400180100000000000080240084c0000008001020100010002000030a002000080120050001001141010800000222204408a00400a00000200040200000004000900000800000923022c00304221010211010100454000000400004001100000094a0400048000388122080020800000610000000008008030200208000085000010800002004280002012111001109c04006241804000806028004000009001000020a1200000e0000308420083800000850208200000410200001010000004000200062004a220e00202081501009050001a1c0000000000100102000200010000080000008302102002310042020000080cb00000240040800000441080080040000040256000104000000000010202008427001400242a0210020000080009600010400001000001005200c2085480000c00000414010000000000000c00040420401080000000000001100000010080200c0050001009280800020004002000360002122000d10024000241002004001004800000c00000881040100000080000000000020080d0140800900200040011280008011000000001000000008000104040008000082041300400034000000000001b8008002080004800000740000a10a04500000200800000020200440a00a0000002800a602000100211400800000020800220803008002000c008001040080000a100100400410220a004010000100a1203009080000022880200401480028008000004040004001010000300000008810210104000800810008808148041280200008002040120008022618048008000e00008004001002a560008000410000000010000000300044100a108001032090000000000002300110101200020008440110a900060080002a00911308200000016240220184a0180402042500a94140000000202006a800141800000044800040000000080480000401024820000800001102000002000060002200000e008000012002401400000004040028000000280010000000e0020000000902800440040100220000000c00210048020080040002048410300204000020080004140002302000102104040110800081004208000c000201c086041000000002110002800901c002806040000001044301830000122052000021000100044220012000008008004000000000000000000080400a02001a011008d000a00000000000000000000819212802008000104020020100004008080051808c001420004208244900002000000040000a840080e0042301400100200400401000100140008028000080218000002080000000838120000402000010080120010000010c024801011004002010402101020000004
def tree01 : Tree := (.node 5525 (.node 2747 (.node 1475 (.node 691 (.node 261 (.node 73 (.leaf [
  (617829533,564595200)]) (.node 259 (.leaf [
  (73,72)]) (.leaf [
  (196883,186760)]))) (.node 541 (.node 502 (.leaf [
  (40414982029,36324288000)]) (.leaf [
  (801722573,735920640)])) (.node 543 (.leaf [
  (30168930247,26983756800)]) (.leaf [
  (52766656211,47740492800)])))) (.node 748 (.node 696 (.leaf [
  (271049,258336)]) (.node 711 (.leaf [
  (2203383893657,1944746496000)]) (.leaf [
  (12068509,11254320)]))) (.node 1276 (.node 1232 (.leaf [
  (14022497,13115520)]) (.leaf [
  (476974189,434004480)])) (.node 1467 (.leaf [
  (6969139,6431040)]) (.leaf [
  (2733432808937,2422830009600)]))))) (.node 1923 (.node 1679 (.node 1485 (.leaf [
  (16321267,15301440)]) (.node 1601 (.leaf [
  (30062655919,26920333440)]) (.leaf [
  (402441773,364815360)]))) (.node 1839 (.node 1797 (.leaf [
  (804660821,739569600)]) (.leaf [
  (617720671,564205824)])) (.node 1873 (.leaf [
  (45418867783,40920422400)]) (.leaf [
  (30909491297,27689485824)])))) (.node 2217 (.node 2173 (.leaf [
  (627060437,573281280)]) (.node 2201 (.leaf [
  (2173,2080),
  (696911363,638426880)]) (.leaf [
  (247981,235872)]))) (.node 2491 (.node 2487 (.leaf [
  (10128353,9409920)]) (.leaf [
  (7108224804079793,6047383703961600)])) (.node 2494 (.leaf [
  (2491,2392)]) (.leaf [
  (26566669919,23712998400)])))))) (.node 3965 (.node 3121 (.node 2784 (.node 2772 (.leaf [
  (2747,2640),
  (881001157,810311040)]) (.node 2777 (.leaf [
  (701938163,643104000)]) (.leaf [
  (743192341,682007040)]))) (.node 3076 (.node 2940 (.leaf [
  (31231353407,27969177600)]) (.leaf [
  (17539343,16467360)])) (.node 3082 (.leaf [
  (1124778379,1037836800)]) (.leaf [
  (599866039,547223040)])))) (.node 3433 (.node 3183 (.leaf [
  (6319667,5826912)]) (.node 3233 (.leaf [
  (8752951,8114400)]) (.leaf [
  (3233,3120)]))) (.node 3679 (.node 3599 (.leaf [
  (17948604071,15913497600)]) (.leaf [
  (3599,3480)])) (.node 3886 (.leaf [
  (574612741,524422080)]) (.leaf [
  (41394578711,37263283200)]))))) (.node 5143 (.node 4443 (.node 4017 (.leaf [
  (8999513,8346240)]) (.node 4208 (.leaf [
  (144871938873661,125987160499200)]) (.leaf [
  (9331559,8648640)]))) (.node 4815 (.node 4544 (.leaf [
  (55231391107,49994904960)]) (.leaf [
  (33584280841,30097267200)])) (.node 5067 (.leaf [
  (176861,167440)]) (.leaf [
  (2455456591079,2172192422400)])))) (.node 5425 (.node 5291 (.leaf [
  (20478617,19274112)]) (.node 5356 (.leaf [
  (226493,215280)]) (.leaf [
  (3382043983939,3007651046400)]))) (.node 5446 (.node 5430 (.leaf [
  (10180717,9472320)]) (.leaf [
  (386389,370656)])) (.node 5456 (.leaf [
  (18033409,16937856)]) (.leaf [
  (647967559,592824960)]))))))) (.node 8675 (.node 7013 (.node 6631 (.node 6183 (.node 5854 (.leaf [
  (177571,168000)]) (.node 6153 (.leaf [
  (631132027,576864288)]) (.leaf [
  (35447012203,31814939520)]))) (.node 6269 (.node 6249 (.leaf [
  (369364367,334414080)]) (.leaf [
  (1979310955319,1743565824000)])) (.node 6397 (.leaf [
  (2801822942089,2482505625600)]) (.leaf [
  (227599,216216)])))) (.node 6704 (.node 6662 (.leaf [
  (461335691,419537664)]) (.node 6665 (.leaf [
  (761740327,699229440)]) (.leaf [
  (88692890227,80951270400)]))) (.node 6766 (.node 6732 (.leaf [
  (44034234151,39626496000)]) (.leaf [
  (16756639,15724800)])) (.node 7007 (.leaf [
  (191101,180960)]) (.leaf [
  (106092907523579,91627025817600)]))))) (.node 8232 (.node 7613 (.node 7265 (.leaf [
  (953412211,877836960)]) (.node 7465 (.leaf [
  (827327323,760700160)]) (.leaf [
  (450497627,409248000)]))) (.node 8029 (.node 7731 (.leaf [
  (358870991,324576000)]) (.leaf [
  (677893549,620006400)])) (.node 8134 (.leaf [
  (687651313,629306496)]) (.leaf [
  (103559043001879,89458338816000)])))) (.node 8341 (.node 8244 (.leaf [
  (779757571,715478400)]) (.node 8253 (.leaf [
  (8622833,7983360)]) (.leaf [
  (20186791,19000800)]))) (.node 8459 (.node 8424 (.leaf [
  (229543,218400)]) (.leaf [
  (10982501,10221120)])) (.node 8526 (.leaf [
  (19980521513,17749670400)]) (.leaf [
  (62521217701,56665889280)])))))) (.node 10412 (.node 9231 (.node 8884 (.node 8787 (.leaf [
  (229877,218592)]) (.node 8827 (.leaf [
  (1009623871,931582080)]) (.leaf [
  (26753579653,23870246400)]))) (.node 9171 (.node 8938 (.leaf [
  (50478268417,45570470400)]) (.leaf [
  (316163,302400)])) (.node 9211 (.leaf [
  (43413826453,39126447360)]) (.leaf [
  (2061697151621,1817996544000)])))) (.node 9601 (.node 9379 (.leaf [
  (107543,100800)]) (.node 9551 (.leaf [
  (19917559,18738720)]) (.leaf [
  (30921861709,27665164800)]))) (.node 10077 (.node 9806 (.leaf [
  (6471667358938319,5497621549056000)]) (.leaf [
  (15407923,14414400)])) (.node 10368 (.leaf [
  (12962683,12096000)]) (.leaf [
  (524099351,476985600)]))))) (.node 11157 (.node 10651 (.node 10424 (.leaf [
  (145591,137280),
  (46693061321,42136174080)]) (.node 10447 (.leaf [
  (4048077386021,3611672064000)]) (.leaf [
  (10628143,9884160)]))) (.node 10828 (.node 10683 (.leaf [
  (2273177103959,2005100697600)]) (.leaf [
  (138663803341499,120306041856000)])) (.node 10991 (.leaf [
  (52243757257,47221574400)]) (.leaf [
  (112070745166417,96913200384000)])))) (.node 11992 (.node 11202 (.leaf [
  (638965423,584236800)]) (.node 11865 (.leaf [
  (109689277270141,94786578432000)]) (.leaf [
  (298216739,268934400)]))) (.node 12198 (.node 12030 (.leaf [
  (171749,162400)]) (.leaf [
  (10199611,9472320),
  (3271157295941,2907396011520)])) (.node 12276 (.leaf [
  (2451652501393,2167003238400)]) (.leaf [
  (5232880523393,4695173683200)]))))))))

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem arr01 : arrivals [
  67,
  71,
  73,
  79] mask01 tree01 = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ask01 : queries [
  67,
  71,
  73,
  79] xs ks01 mask01 tree01 = true := by decide +kernel

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done01 : Done [
  67,
  71,
  73,
  79] :=
  complete _ (by decide +kernel) xs ks01 mask01 tree01
    left_ok (by decide +kernel) arr01 ask01

end JuniperBack

namespace JuniperBack
open JuniperScope

def ks02 : List Nat := [
  2215,
  3293,
  3725,
  4918,
  4988,
  5273,
  8978,
  10005,
  10768,
  11707]
def mask02 : Nat := 0x100008600530410230201c16130440410001008000d00100420c600200209002802018502204010020600054430050000380a000000020080481004102200b2080000210482024630021b10400000420e012058058a042922000008c148200000080014001300008820000008000010182928181011440061102001d001c2081103200174220100a9142100050680012254219200200400162c0100302020c28056d008400100000011802011008004002424048601c20030c0c086a001000050680402200000a900000a12204481010082100028040100800028108a0001442204404d8380801028408210400210224000d0120430625d5084108000001014a00000024080010300294500000535040010486000042000840000020b40d00800120600510003400010000420284808120010111008844980000400030004500c0012000004005000890020c0a600a400050040101560004c22001c2002443a200180c00002000000084084e0082002170224004088101200002140004418000006020440100104041021900108a90102434432c20250438448010050000384024418406820600040220120000144002021003900482404040201080004c88200059b4002c0000424250000080084100220001004000100000000002002201a4020080002000440018826018e0300709d0010048422100a00000080030000000241420082000101088000063400aa0501084050c4122040200400000000b001a0000051801200090003023240021c0808068000460453001a42c0401203b03920a000044020000000e000c0201010802c012894098181460100202000400010601000800080010004300810728c028000012010302841401000a008061000100400100460000000a41d200808c000209c0248a028a020900310008130102114005012404aa00320000042d810210040020c0cac010a0000500100204002206000008000404a442408008201b20082190004000800090a11280a826048048900a004140500028024c3001010000a144830001003885000051013200400300600461c120b1008403a0418c2001009201208b11d3609802430022000702400950a02281010085a140c00c2000228800410a182c400020251001002a010495008002000008804a820a08000422105d00010001060102022021200660b244e03204101006048b400400084110148a0091224001800840020e100110000001040288201040281400620008502011080200268112000008000210010000000426001810d0210680120158830048200100000500802d808124628430281030240040802820009011028600810820080030108000eb422200240c017802046340b40614008055802e0080000a4000004242140410204020200000900880801041584901000944020241680046002532400300204900020004882001008310070090134110400494302040100104a08284008a0244c3022210c09002601081202411059000120020739d00008440913400020c0200ea0188100840004000106046331cc48419008110162802c50100a09001020e018006220140a04800040922040006a05000408002011004000000500400020000a044200500002000011410044421140804204141408020228c804202220100e2000005340480208101000004060014000000200609000004410a002900002105180940002818c024281002660c621044080c080200a128020320008000504001e1d04010908740809200110000f2a124006100800000201003002000090684000046c108100100000242d0943000800030105e4204c001200380a03020008d018504308d000020000000e0a80420683000b010228818240640c005012000020118402000281c090a4e09040121104411c80010410440e00040004050a000ac446086230020813400800082809042004000c209a00400b58000ad0402004090a000000810c04c82064380c00602c000008808c0c002c800114442a00818084601008045000004020000480000a80a00008840000440088060242000800108000800008880410c000013040900d000081021200141420a29008c20020000025024028411010c40290028048000208021c0
def tree02 : Tree := (.node 6829 (.node 3062 (.node 1505 (.node 815 (.node 312 (.node 61 (.node 59 (.leaf [
  (47,46)]) (.leaf [
  (59,58)])) (.node 91 (.leaf [
  (61,60)]) (.node 232 (.leaf [
  (147559,139200)]) (.leaf [
  (3539702951579,3153524774400)])))) (.node 631 (.node 543 (.leaf [
  (17389247,16322592)]) (.leaf [
  (52766656211,47740492800)])) (.node 667 (.leaf [
  (27186611239,24257882880)]) (.node 791 (.leaf [
  (18557057,17426640)]) (.leaf [
  (7251301,6697600)]))))) (.node 1143 (.node 929 (.node 834 (.leaf [
  (222017,211120)]) (.leaf [
  (68668167809,62377413120)])) (.node 1052 (.leaf [
  (369599,354240)]) (.node 1100 (.leaf [
  (42461310233,38187072000)]) (.leaf [
  (357481,342432)])))) (.node 1163 (.node 1154 (.leaf [
  (11675693,10863360)]) (.leaf [
  (259223,247104)])) (.node 1485 (.leaf [
  (7989013,7395696)]) (.node 1503 (.leaf [
  (30062655919,26920333440)]) (.leaf [
  (42226013201,37968860160)])))))) (.node 2283 (.node 1679 (.node 1613 (.node 1583 (.leaf [
  (11897257,11088000)]) (.leaf [
  (394831,378840)])) (.node 1658 (.leaf [
  (321127,307008)]) (.node 1675 (.leaf [
  (210571,199752)]) (.leaf [
  (24751989337,22052620800)])))) (.node 1947 (.node 1838 (.leaf [
  (804660821,739569600)]) (.leaf [
  (40448372819,36386824320)])) (.node 2126 (.leaf [
  (1623143165167,1423534694400)]) (.node 2173 (.leaf [
  (284773,271584)]) (.leaf [
  (2173,2080),
  (696911363,638426880)]))))) (.node 2529 (.node 2316 (.node 2310 (.leaf [
  (125173,117600)]) (.leaf [
  (680776043,623226240)])) (.node 2397 (.leaf [
  (162073,153120)]) (.node 2419 (.leaf [
  (23876374231,21280896000)]) (.leaf [
  (2419,2320)])))) (.node 2784 (.node 2689 (.leaf [
  (164282809291477,142972397568000)]) (.node 2747 (.leaf [
  (1569925356473,1376083537920)]) (.leaf [
  (2747,2640),
  (881001157,810311040)]))) (.node 2826 (.leaf [
  (31231353407,27969177600)]) (.node 2850 (.leaf [
  (12844831,11985120)]) (.leaf [
  (48275876959,43589145600)]))))))) (.node 4479 (.node 3599 (.node 3361 (.node 3245 (.node 3209 (.leaf [
  (3099675647009,2749469184000)]) (.leaf [
  (8580931,7948800)])) (.node 3256 (.leaf [
  (1233351863,1140652800)]) (.node 3270 (.leaf [
  (30470885981,27280281600)]) (.leaf [
  (511582051,465696000)])))) (.node 3475 (.node 3419 (.leaf [
  (419525243,380217600)]) (.leaf [
  (12611933,11768640)])) (.node 3551 (.leaf [
  (50814354869,45824486400)]) (.node 3577 (.leaf [
  (3551,3432)]) (.leaf [
  (6416284931905151,5449290810163200)]))))) (.node 3912 (.node 3820 (.node 3813 (.leaf [
  (3599,3480)]) (.leaf [
  (35143668187,31535247744)])) (.node 3848 (.leaf [
  (1131980477,1045598400)]) (.node 3882 (.leaf [
  (679941929,622702080)]) (.leaf [
  (14738393,13776000)])))) (.node 4086 (.node 3953 (.leaf [
  (464663291,422611200)]) (.leaf [
  (3953,3828)])) (.node 4397 (.leaf [
  (43848348119,39556408320)]) (.node 4470 (.leaf [
  (754598153,691891200)]) (.leaf [
  (237961,226320)])))))) (.node 6066 (.node 5660 (.node 4562 (.node 4544 (.leaf [
  (179564931086033,156588816384000)]) (.leaf [
  (2166086880817,1911227136000)])) (.node 5406 (.leaf [
  (1833822011059,1615220006400)]) (.node 5417 (.leaf [
  (20890998181,18565747200)]) (.leaf [
  (28664392853,25638412800)])))) (.node 5893 (.node 5830 (.leaf [
  (2575786805261,2278131609600)]) (.leaf [
  (40116573811,36116720640)])) (.node 5928 (.leaf [
  (5893,5740)]) (.node 5992 (.leaf [
  (43657403479,39278131200)]) (.leaf [
  (688865887,630074880)]))))) (.node 6610 (.node 6200 (.node 6087 (.leaf [
  (320589209,289336320)]) (.leaf [
  (22234837879,19771315200)])) (.node 6234 (.leaf [
  (18427411,17311840)]) (.node 6412 (.leaf [
  (776806213,712258560)]) (.leaf [
  (190747,180960)])))) (.node 6643 (.node 6613 (.leaf [
  (166367,157248)]) (.node 6618 (.leaf [
  (276971,264040)]) (.leaf [
  (14372459,13446720)]))) (.node 6743 (.leaf [
  (10771807,10022400)]) (.node 6763 (.leaf [
  (1060744067,979355520)]) (.leaf [
  (21173388469,18825408000)])))))))) (.node 9512 (.node 8441 (.node 7741 (.node 7416 (.node 7207 (.node 7039 (.leaf [
  (720535477,660441600)]) (.leaf [
  (14237701,13305600)])) (.node 7265 (.leaf [
  (2379144606799,2102349849600)]) (.node 7403 (.leaf [
  (827327323,760700160)]) (.leaf [
  (12910853,12055680)])))) (.node 7553 (.node 7465 (.leaf [
  (93439,87360)]) (.leaf [
  (450497627,409248000)])) (.node 7563 (.leaf [
  (12247397,11414400)]) (.node 7709 (.leaf [
  (595655393,543711168)]) (.leaf [
  (37241797631,33446474880)]))))) (.node 8068 (.node 7912 (.node 7893 (.leaf [
  (612221143,558835200)]) (.leaf [
  (13452059,12555840)])) (.node 7914 (.leaf [
  (6877463,6336960)]) (.node 8050 (.leaf [
  (13808461,12894336)]) (.leaf [
  (26097432299,23307648000)])))) (.node 8140 (.node 8081 (.leaf [
  (40196429971,36104140800)]) (.leaf [
  (180127,170520)])) (.node 8180 (.leaf [
  (1015288453,935193600)]) (.node 8341 (.leaf [
  (156494754436711,136232270254080)]) (.leaf [
  (229543,218400)])))))) (.node 8973 (.node 8873 (.node 8638 (.node 8595 (.leaf [
  (132776517098591,115172209152000)]) (.leaf [
  (30183341009,27010368000)])) (.node 8687 (.leaf [
  (119239,112056)]) (.node 8774 (.leaf [
  (27911817763,24929049600)]) (.leaf [
  (4253043329617,3796886016000)])))) (.node 8898 (.node 8889 (.leaf [
  (49696651139,44872289280)]) (.leaf [
  (980400731,902603520)])) (.node 8938 (.leaf [
  (25879893269,23066534400)]) (.node 8957 (.leaf [
  (316163,302400)]) (.leaf [
  (230159,218776)]))))) (.node 9150 (.node 9111 (.node 9092 (.leaf [
  (9987641,9273600)]) (.leaf [
  (10368719,9646560)])) (.node 9131 (.leaf [
  (1342948196501,1174705459200)]) (.node 9144 (.leaf [
  (42020819107,37804492800)]) (.leaf [
  (18946493,17806464)])))) (.node 9242 (.node 9205 (.leaf [
  (612972181,559305600)]) (.node 9231 (.leaf [
  (3553286717303,3161889561600)]) (.leaf [
  (107543,100800)]))) (.node 9258 (.leaf [
  (31081729001,27848620800)]) (.node 9340 (.leaf [
  (895447243,823804800)]) (.leaf [
  (30657242461,27421954560)]))))))) (.node 10908 (.node 10241 (.node 9932 (.node 9736 (.node 9674 (.leaf [
  (145127821014739,126140990976000)]) (.leaf [
  (937672663,862928640)])) (.node 9802 (.leaf [
  (1064814719,981953280)]) (.node 9863 (.leaf [
  (427826759,388460800)]) (.leaf [
  (1234636537,1142581440)])))) (.node 9976 (.node 9973 (.leaf [
  (603707057,551315520)]) (.leaf [
  (173677556296327,151369189171200)])) (.node 10013 (.leaf [
  (152207226917897,132448040524800)]) (.node 10129 (.leaf [
  (12348169,11525760)]) (.leaf [
  (206753,196144)]))))) (.node 10506 (.node 10408 (.node 10329 (.leaf [
  (19020162523,16877952000)]) (.leaf [
  (225411296469701,197438072832000)])) (.node 10433 (.leaf [
  (692704471,633696000)]) (.node 10467 (.leaf [
  (15371683,14382144)]) (.leaf [
  (9546731,8867040)])))) (.node 10752 (.node 10527 (.leaf [
  (663088079,606447072)]) (.node 10619 (.leaf [
  (182573,172800)]) (.leaf [
  (8072203,7470400)]))) (.node 10816 (.leaf [
  (34600415303,31061923200)]) (.node 10899 (.leaf [
  (327549533,295827840),
  (1035641713,954676800)]) (.leaf [
  (575627659,525062400)])))))) (.node 11383 (.node 11196 (.node 11013 (.node 11000 (.leaf [
  (36713336963,32952192000)]) (.leaf [
  (540837601,493046400)])) (.node 11137 (.leaf [
  (7468134920742061,6357505945190400)]) (.node 11157 (.leaf [
  (8465969,7843920)]) (.leaf [
  (638965423,584236800)])))) (.node 11324 (.node 11284 (.leaf [
  (10641181,9892480)]) (.leaf [
  (2952731215787,2619851351040)])) (.node 11342 (.leaf [
  (525992813,479001600)]) (.node 11352 (.leaf [
  (5497836499261,4935951820800)]) (.leaf [
  (33509078969,30033569280)]))))) (.node 11824 (.node 11423 (.node 11391 (.leaf [
  (43482843689,39147204096)]) (.leaf [
  (2143763759407,1892114864640)])) (.node 11494 (.leaf [
  (618811729,564894720)]) (.node 11748 (.leaf [
  (2335742603533,2064125306880)]) (.leaf [
  (582350591,532022400)])))) (.node 11918 (.node 11834 (.leaf [
  (1354665161,1254718080)]) (.node 11853 (.leaf [
  (25828479029,23074571520)]) (.leaf [
  (932943577,859921920)]))) (.node 11942 (.leaf [
  (26608904347,23725578240)]) (.node 12248 (.leaf [
  (890485171,819097344)]) (.leaf [
  (43935632759,39542630400)])))))))))

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem arr02 : arrivals [
  67,
  71,
  73,
  83] mask02 tree02 = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ask02 : queries [
  67,
  71,
  73,
  83] xs ks02 mask02 tree02 = true := by decide +kernel

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done02 : Done [
  67,
  71,
  73,
  83] :=
  complete _ (by decide +kernel) xs ks02 mask02 tree02
    left_ok (by decide +kernel) arr02 ask02

end JuniperBack

namespace JuniperBack
open JuniperScope

def ks03 : List Nat := [
  1497,
  3725,
  10768]
def mask03 : Nat := 0x200000024000000020000000000000000d00000000040000000100080000840020000000000004041000000100080001000200000800000000000008200020008200040000000000000002000100000400000002010020004000080001000400000000000600000800000000002804000000008000000050018018000000000002000000140000000200010204000000010020000c0100000000008010000000000008000000000000000000200400000080000020400020000000000824020000008800800800000080000000000000040000000000000000000002008000030000100a0082000000100004000000400062041000000000000000200400000080010200000000000000040010404010000000800000000240400800500000000002c000000004282000090000000000000140000000000000000000000000000000000000002044800080000000000000000040000004000000002010900004000000000800020008200001120000004800100000004000a208000000020400000080000000000000000100804800820010010000000041000004100400480000500400022000000000000020000000080000000801000004800000048000020000052001200040800000020000000000000000002004000020100020000000000c0010800001000200000400100580002000000000080300000000004000000000000000000000080004000000040010000000000000000020010000005100000000000802100200120200000000420000000000c04000000010008000000020000040000000200000800000001000010002000020000000001000000080000000000000000200400000000100101028400000000000061010002400000000000000001100000080000000000001081020800200000100000000100000000200000000000000000000000000000000000041100000004000002000000000004a000400000000100000080004000000000800010800000044080000041010000080000000000000020000000000020800000000100000000000004004020000000010010802000008000000100832010000220030002000008008800800000800000000820002000104000102400000001000300021100000080000000008002000000010000100100000000000000000000000440a04440000400000000010400000000000482000020c080000000000000211000000000000020000000140020001900200000000002011210000004000000000400040000000440000000020008800000000100001400002000800060840000100000000000000000001002000001008000000000000040000000000401500004034000000000801080240000000448000000400004100000000000008000c0101000584000040004000200400000002000400000200000020008800001000010412004130000000180000000020100208004000000410a920200908000000081400000040000020a001285040004000020000600000008010002000000400010000208144000010000008200000400008000010208000000200100000000000822000060201000080000010000002000000000000000004400000010002000141000002004000040410100000020088000002101000000000614000020000000000004400200000000000000000000000008000000000820400000080020400000600420000010000000002020020200000000800000a000010080000000000020000000800000200000000400000004000000000000020680000000000000008900100080000000080200c0010000000010000084000100100900000000000080000000001000008000800000000880010108002000100000002008010002000020200044110800000124006080000000100008000000000800008004400100000000400100000001a00000a00802890008004000000000001000084002028000020000000000000000000000004400000000000000008040000004000000000000a802001000400000000020000420000000000000000080000014040004000820400000102000004002022900880000000000502000801011000020000002004000000080
def tree03 : Tree := (.node 5406 (.node 2747 (.node 1679 (.node 1223 (.node 997 (.leaf [
  (52766656211,47740492800)]) (.node 1094 (.leaf [
  (581516477,530449920)]) (.leaf [
  (13924531,13029120)]))) (.node 1294 (.node 1229 (.leaf [
  (417409397,378892800),
  (133869006807307,116295840460800)]) (.leaf [
  (7374629,6800640)])) (.node 1373 (.leaf [
  (51168091553,46166630400)]) (.leaf [
  (66144118349,60016619520)])))) (.node 2063 (.node 1761 (.leaf [
  (804660821,739569600)]) (.node 1820 (.leaf [
  (675798449,617379840)]) (.leaf [
  (488488005839863243,409361358422016000)]))) (.node 2325 (.node 2173 (.leaf [
  (1692794464547,1485259776000)]) (.leaf [
  (2173,2080),
  (696911363,638426880)])) (.node 2665 (.leaf [
  (47111702597,42435993600)]) (.leaf [
  (6048853,5564160)]))))) (.node 3953 (.node 3059 (.node 2784 (.leaf [
  (2747,2640),
  (881001157,810311040)]) (.node 2900 (.leaf [
  (31231353407,27969177600)]) (.leaf [
  (21004801,19768320)]))) (.node 3551 (.node 3289 (.leaf [
  (1267289143177,1107579432960)]) (.leaf [
  (46634398801,42040627200)])) (.node 3912 (.leaf [
  (3551,3432)]) (.leaf [
  (464663291,422611200)])))) (.node 4694 (.node 4082 (.leaf [
  (3953,3828)]) (.node 4420 (.leaf [
  (29151908437,26032849920)]) (.leaf [
  (2124997306559,1872718848000)]))) (.node 5092 (.node 5090 (.leaf [
  (58246313173,52741877760)]) (.leaf [
  (287737,274560)])) (.node 5184 (.leaf [
  (928697111,854613760)]) (.leaf [
  (435299,418176)])))))) (.node 9802 (.node 8292 (.node 6618 (.node 5813 (.leaf [
  (20890998181,18565747200)]) (.node 6071 (.leaf [
  (156216183511309,135729893376000)]) (.leaf [
  (3013999900291,2673467596800)]))) (.node 7432 (.node 7403 (.leaf [
  (14372459,13446720)]) (.leaf [
  (12910853,12055680)])) (.node 8087 (.leaf [
  (6691616518354291,5685574422528000)]) (.leaf [
  (27215933,25724160)])))) (.node 8938 (.node 8341 (.leaf [
  (1174013329,1084702080)]) (.node 8912 (.leaf [
  (229543,218400)]) (.leaf [
  (735124603,673263360)]))) (.node 9231 (.node 9092 (.leaf [
  (316163,302400)]) (.leaf [
  (10368719,9646560)])) (.node 9361 (.leaf [
  (107543,100800)]) (.leaf [
  (62222706437,56404508160)]))))) (.node 10785 (.node 10241 (.node 9894 (.leaf [
  (427826759,388460800)]) (.node 10013 (.leaf [
  (1084329809,1000276992)]) (.leaf [
  (12348169,11525760)]))) (.node 10643 (.node 10582 (.leaf [
  (19020162523,16877952000)]) (.leaf [
  (14401001,13453440)])) (.node 10725 (.leaf [
  (48909247523,44142658560)]) (.leaf [
  (2331584828527,2056513536000)])))) (.node 11157 (.node 10809 (.leaf [
  (1442444449,1337656320)]) (.node 11000 (.leaf [
  (1328967847,1229437440)]) (.leaf [
  (540837601,493046400)]))) (.node 11572 (.node 11377 (.leaf [
  (638965423,584236800)]) (.leaf [
  (2560921041169,2262164889600)])) (.node 11853 (.leaf [
  (3199151276351,2839947264000)]) (.leaf [
  (932943577,859921920)])))))))

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem arr03 : arrivals [
  67,
  71,
  73,
  89] mask03 tree03 = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ask03 : queries [
  67,
  71,
  73,
  89] xs ks03 mask03 tree03 = true := by decide +kernel

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done03 : Done [
  67,
  71,
  73,
  89] :=
  complete _ (by decide +kernel) xs ks03 mask03 tree03
    left_ok (by decide +kernel) arr03 ask03

end JuniperBack

namespace JuniperBack
open JuniperScope

def ks04 : List Nat := [
  5993]
def mask04 : Nat := 0x4000000100001000000000000001404000000100000000000080000000000000008000002000000000000008000000000000000000000000000000000000000000002000000000000000000000001000004000000200000000000000000000000000900000100000000010000000000000002000000000000000040000000000000000100000000000000000000000000080000000004400000000000004000080000400400000000000000000800000000000000000040200000000000000000000000000010000000000000000000000408000000000000000000000000000000012000001001000000000000800000000000000000004000000000000000040000000000000000000000000000004000000000000000000000000000000100000000000000020100000000000000100000000000000000000000880080010000000000060000000000100000008000000200000000000018000008000000000000000200002008000000000000000000000000000000080000000000002008000000001000000000000000000000000001000000000000009000000000000000010000000000002000040000080000000000000000000000000000000000000000000000000000100000000008000000108000000804000004000000000000000000000000000000400000080000000000000000000000000000000000000000000004000000000000000000000040400000000000400001000000000000054004000000000080000000000040200020020000001000000000000000000000000000000000000000000000000000000000010008000000000000000000080000000000410000000000000000000001000800000800000000000000000000000000008084000000000000000000000000000010000000000201000000000000000000400000000000000000020002000000000000000000900000002020000000002000000000004000000000000000000000000000000000400000000000020000000000000000000000000000002010000000000040000000000000400000000000020000000000000000000000000000010000000000000000000002000000000000000022000000010000000081001000080010000000000000000000400400000000000000000000000000000000200000000000000400000000000000000000000000020000000000040000000000400000000000080000000000000000000000000000400000020000400000000000000000000000000000000000000000000000000000000000000000000000000050000000000000000000000000000000080000000000000000000000000060000000000000000040880000000000020020000000020000002000000000000200000000000000000000080800000000000000000000020008000000000000000000220000000000000000004000000000000000080400000000001000000000000800000100100000000800000000008000000000000000020800000000000200800000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000008000000000000000000000028000000800000000000000000002000000040000000000020000000000000000020000200800000000000000000000080000000000800000000000044040000010000080080000600000000000000000000000000000000000100000000020000000400000000000000000000000000000000100000000000000000000000008800000000000000000000000000800000000000080100000000002000000000000000000018000000000000000000000000000000000000000000000000000000000000800000000000080000000000000000000400000000000000100000000000000000000000000000000000000000000000010000000002000000000002000000000000000000000000000004000000000000000000000000000000100000000000400000000000000000000000000000000021800000200000000000802400022000000000080000000000800002000000000002000000080000000000
def tree04 : Tree := (.node 4087 (.node 1787 (.node 309 (.node 73 (.leaf [
  (43,42)]) (.leaf [
  (17155517,16074240),
  (73,72)])) (.node 1573 (.leaf [
  (246089,233856)]) (.node 1679 (.leaf [
  (56570201053,51119050752)]) (.leaf [
  (804660821,739569600)])))) (.node 2275 (.node 2026 (.leaf [
  (122927046888169,106327625564160)]) (.leaf [
  (36121047437,32412441600),
  (16407841,15367680)])) (.node 3289 (.leaf [
  (40819488767,36723456000)]) (.node 3742 (.leaf [
  (9023678645299321,7699586678784000)]) (.leaf [
  (5054521,4636800)]))))) (.node 7479 (.node 6232 (.node 4355 (.leaf [
  (4087,3960)]) (.leaf [
  (9884711,9180864)])) (.node 6641 (.leaf [
  (39254377973,35223552000)]) (.node 6933 (.leaf [
  (15294157,14332032)]) (.leaf [
  (203557,193200)])))) (.node 9405 (.node 7769 (.leaf [
  (13918627,12983040)]) (.leaf [
  (1797782272879,1582256332800)])) (.node 10794 (.leaf [
  (1005765743,926069760)]) (.node 11204 (.leaf [
  (45072339227,40570675200)]) (.leaf [
  (18653617,17539200)]))))))

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem arr04 : arrivals [
  67,
  71,
  73,
  97] mask04 tree04 = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ask04 : queries [
  67,
  71,
  73,
  97] xs ks04 mask04 tree04 = true := by decide +kernel

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done04 : Done [
  67,
  71,
  73,
  97] :=
  complete _ (by decide +kernel) xs ks04 mask04 tree04
    left_ok (by decide +kernel) arr04 ask04

end JuniperBack

namespace JuniperBack
open JuniperScope

def ks05 : List Nat := [
  4988,
  5084,
  6562,
  10005]
def mask05 : Nat := 0x182004204100100004121004000000000000000000000100000000001002000400000004010020000014300010000104202000000000040000404300081000000200000020030020c001000180006421040000220080000000801400000000000000013008088000000080000501288000080000400411030000000024011020400210000010000210000048000200001000000048002000001302000028000c0084000000010000000010080000002200404000000004080102000000200000400400200000000000220c00101000001000800008004001100080001200006402100000102104000006012000000005010002000024000108005000004000000000080010100084000000000000000080004000000000000020a0002000000040049000100005000820808400002800020000884000000000001000010000000000004014000810000002308044000000000056000080a000020000030000000400402000040000080000000000900200022000020040000000000100000c00000000000040400202001000440020004200000400002008100100000080600180060000021000200000000042000000019000002000602000a0028080000000100000000000024000000000000040080100004000000000000000000024000000000000040010006008602000080001000040a0000000800800400000008410200200001000c800042000080000180004000000000200440102000100000000000801002010003000200000400040640100000110018000600100040182000040000000000000080800010100000000800080101000000000080001000400000400110000100100200028202200000200080000100000820000410000000001004400000002004204008000020800248002080005000000000200000040050004008800000080000990000000000040c02000000004001002040001000000100004048c01000018000b000041100000008000a0010090a0220c0000200200004040002002401000004000800000000000080400000000a000000200600120244000000840240004150048140000820011000806001000801000000950002080000000a000000008000000000008080a0000008010000008010004200000020009000001000000040242060000000012000000020020000002408452009000022081480400080000002800000000000008400000020100000000008000002000000000000000004000081001202400000800200010000000000800001000001000001301000200002000000001004100000520420020000000200200000820009000008400c00840000020000000020020000000003802000040200010000041102800001000000000400400000001408230001000000000000400100000010010000003000080210000024001c0200000840800020480000200000000104100101020001080000000041002000340004000401000001010002500001000000000410800002000101000020084000000080000002040000040042307000018000000051000c10004a00001000002200600000000000800002000000e80000000000000300400004000040000000110000000040060000100100400110000040000000000200084000200800020820002002000002080000000000400040800000000010040000000002000000000100000000028800088110a04004400400008090000800800010000000400400801880010000400005000000010020100000100800000001000000000010080000040402a00000000000250110000800000001a02004000200282800000008001000400008001000800020020002048200000000008002001400004000000000128400800001400020410000120104000400008000040000040000050a00008406080000020002000800002008002004000400a00040004020880000000808020000008000004a002000100040280000084084080004000110002204808000600000000200002200000000400020080008040000400000040800000a0000000000000080040380022000020081000081001200000100000000021000000000801000000000000010028048000a0800000
def tree05 : Tree := (.node 5904 (.node 2428 (.node 1163 (.node 791 (.node 61 (.node 59 (.leaf [
  (47,46)]) (.leaf [
  (59,58)])) (.node 291 (.leaf [
  (61,60)]) (.leaf [
  (211342568505169,184596572160000)]))) (.node 845 (.node 816 (.leaf [
  (7251301,6697600)]) (.leaf [
  (639630977,585224640)])) (.node 847 (.leaf [
  (46466159947,41953766400)]) (.node 961 (.leaf [
  (53125274113,47900160000)]) (.leaf [
  (37266983333,33384960000)]))))) (.node 1679 (.node 1485 (.node 1190 (.leaf [
  (7989013,7395696)]) (.leaf [
  (727743481,665280000)])) (.node 1499 (.leaf [
  (30062655919,26920333440)]) (.leaf [
  (176040507205163,153222451200000)]))) (.node 1944 (.node 1761 (.leaf [
  (804660821,739569600)]) (.leaf [
  (1260238711,1164240000)])) (.node 2065 (.leaf [
  (40646619073,36481536000)]) (.node 2283 (.leaf [
  (1921036414823,1687795200000)]) (.leaf [
  (125173,117600)])))))) (.node 3965 (.node 3201 (.node 3091 (.node 2850 (.leaf [
  (951920657,874368000)]) (.leaf [
  (48275876959,43589145600)])) (.node 3139 (.leaf [
  (11849687,11051040)]) (.leaf [
  (3139,3024)]))) (.node 3362 (.node 3270 (.leaf [
  (2608676381929,2307457152000)]) (.leaf [
  (511582051,465696000)])) (.node 3881 (.leaf [
  (2169427177303,1909619712000)]) (.node 3913 (.leaf [
  (3630497515859,3227212800000)]) (.leaf [
  (6345037,5846400)]))))) (.node 5020 (.node 4336 (.node 4216 (.leaf [
  (8999513,8346240)]) (.leaf [
  (722830907,663062400)])) (.node 4562 (.leaf [
  (45500260327,40924800000)]) (.leaf [
  (1833822011059,1615220006400)]))) (.node 5492 (.node 5417 (.leaf [
  (17934671,16800000)]) (.leaf [
  (28664392853,25638412800)])) (.node 5672 (.leaf [
  (140671,132480)]) (.node 5811 (.leaf [
  (48913728037,44029440000)]) (.leaf [
  (251591,239200)]))))))) (.node 7990 (.node 6767 (.node 6332 (.node 6066 (.node 6046 (.leaf [
  (100555325987,91808640000)]) (.leaf [
  (385499687,349614720)])) (.node 6157 (.leaf [
  (320589209,289336320)]) (.leaf [
  (732381401,669760000)]))) (.node 6434 (.node 6401 (.leaf [
  (30119890639,26893440000)]) (.leaf [
  (2895103678153,2563841280000)])) (.node 6610 (.leaf [
  (166122732151351,144466882560000)]) (.node 6618 (.leaf [
  (166367,157248)]) (.leaf [
  (14372459,13446720)]))))) (.node 7305 (.node 7089 (.node 6774 (.leaf [
  (6767,6600)]) (.leaf [
  (34203943607,30602880000)])) (.node 7217 (.leaf [
  (277447,264000),
  (88981116857,81031104000)]) (.leaf [
  (908950813,834624000)]))) (.node 7688 (.node 7459 (.leaf [
  (42765186589,38457619200)]) (.leaf [
  (3113232716449,2768948582400)])) (.node 7698 (.leaf [
  (60474238133,54722304000)]) (.node 7976 (.leaf [
  (216611,205920)]) (.leaf [
  (13562743,12678336)])))))) (.node 10628 (.node 10013 (.node 8741 (.node 8341 (.leaf [
  (73005921607,66306240000)]) (.leaf [
  (229543,218400)])) (.node 8765 (.leaf [
  (44893421623,40360320000)]) (.leaf [
  (42936865379,38586240000)]))) (.node 10505 (.node 10482 (.leaf [
  (12348169,11525760)]) (.leaf [
  (608598629,554944000)])) (.node 10527 (.leaf [
  (32379510109,28933632000)]) (.node 10540 (.leaf [
  (182573,172800)]) (.leaf [
  (7617431,7043520)]))))) (.node 11324 (.node 11040 (.node 10792 (.leaf [
  (16342709,15288000)]) (.leaf [
  (594196231,540960000)])) (.node 11137 (.leaf [
  (21160409,19905600)]) (.node 11204 (.leaf [
  (8465969,7843920)]) (.leaf [
  (18653617,17539200)])))) (.node 11834 (.node 11695 (.leaf [
  (525992813,479001600)]) (.leaf [
  (691120477,631488000),
  (221651962090787,193826400768000)])) (.node 11877 (.leaf [
  (25828479029,23074571520)]) (.node 11965 (.leaf [
  (18764891,17608800)]) (.leaf [
  (218506723369751,190961971200000)]))))))))

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem arr05 : arrivals [
  67,
  71,
  73,
  101] mask05 tree05 = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ask05 : queries [
  67,
  71,
  73,
  101] xs ks05 mask05 tree05 = true := by decide +kernel

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done05 : Done [
  67,
  71,
  73,
  101] :=
  complete _ (by decide +kernel) xs ks05 mask05 tree05
    left_ok (by decide +kernel) arr05 ask05

end JuniperBack

namespace JuniperBack
open JuniperScope

def ks06 : List Nat := [
  870,
  3071,
  4988]
def mask06 : Nat := 0xa004204100100004020004000000000000000008000080000000008200000200000104000000008004400000088000200000000000000000000280000108010800100000030080c0002000000020000400040000800010000010008040000410000020000890000000000000010008000004000804011000004428a01500200000000000000000000000400002000010000004010020400000020000200002108400000000000002001000000000004040400000000400000400000104000001400010001000c00021040010100000000088000000000000008000104000000010000010000400500400a0000000050204020000040101080000000000000004200000101000000000800000800000800000000000000000008000080000000004100000000100000000040000040000000082c00020000010110001000001002000420400400000000870004000000000004680008000000010000202000004000400000004001810008040020002002000000000000000000820000008000000000000004088004010000010a000401004000000000010110000080220001004000000000020000000000000000000900080000040000008000080010002084800120440004800000800000000000080000008400000000000000000000010000000840030000008600000002000000008000004000000000000400000080000000000604000002400800220000024100000000200401000004000220000000801000000000000200000000000001000000100000004000100402002040000000000000000000000031028000000800080801000000002040000200202010000000000000100010008002000000200000008001000020101000800000801004400000000010200488008000200200010010800000005000000000000000004000000000000004881000000004040020000200004100102000000000180401000208000000200000001000011000000000180010000002084001110000000000108200a0000200000008000000000000004800008002000104000200000001000000000000000008000000840020000021800001100000000000154002008200000a80000001080080000000008014000100010000002020000000021001808046800000200200100000000204002000001000000000000100010000000820080400400000000000800800000000000010000000000000104008020000000000000000000000000000000020100020000400000000000000000801022000000001010800200000000200001000000000100220020800004000000900822008000008000800000000120000000020000001840000000002000000010800041000000000000080000080000000000002020000000000100000000000000010008800000000002010000020000002000022400000000000040001000000840200810100010400000000000000000001003005000000100000020000000008009004008040000000000000000000000000a00000000a0000004082a00008210000800040200c0000020200080080084040000000000000000040004020400010000000010040240040000010800001010000040000000010000040043002080008000008020000400000001002000000000200000000000000000420004489004004001000000008000200000000000010000100000004000000400e0800000080801002008000800000800004000c088000080000000400000000002030000000000010044100800000801000000004000002000000000001000004041200000000020004022002080020000800040040000000000020840000800000800200080040800000000200000000000010040080000040012000000010010003000000000260400004010009020000040028001000000208000020200020200410840080004000010000000080040002000000000000080020000000c008000008008440000000080c0022040000002002020200000020002000400800000000001103000000002400000010000000000000208000000000800020000100000080080000000000a01002200000002006004800010000002000c428000000a0084
def tree06 : Tree := (.node 4815 (.node 2251 (.node 1191 (.node 551 (.node 73 (.node 59 (.leaf [
  (47,46)]) (.leaf [
  (59,58)])) (.node 259 (.leaf [
  (73,72)]) (.leaf [
  (196883,186760)]))) (.node 711 (.node 703 (.leaf [
  (3702388555777,3291757056000)]) (.leaf [
  (164770858568131,143262991872000)])) (.node 791 (.leaf [
  (12068509,11254320)]) (.leaf [
  (7251301,6697600)])))) (.node 1679 (.node 1519 (.node 1285 (.leaf [
  (888151799,814302720)]) (.leaf [
  (24308927,22913280)])) (.node 1601 (.leaf [
  (102546520561,93644812800)]) (.leaf [
  (402441773,364815360)]))) (.node 1806 (.node 1757 (.leaf [
  (804660821,739569600)]) (.leaf [
  (896558041,822939264)])) (.node 2163 (.leaf [
  (25968463,24504480)]) (.leaf [
  (12028272675473563,10314935414784000)]))))) (.node 3689 (.node 2850 (.node 2283 (.node 2272 (.leaf [
  (8437743518615783,7189197410304000)]) (.leaf [
  (14318957,13366080)])) (.node 2291 (.leaf [
  (125173,117600)]) (.leaf [
  (2660333339987,2353606295040)]))) (.node 3270 (.node 3194 (.leaf [
  (48275876959,43589145600)]) (.leaf [
  (279727271522641,245593700352000)])) (.node 3433 (.leaf [
  (511582051,465696000)]) (.leaf [
  (17948604071,15913497600)])))) (.node 4283 (.node 3819 (.node 3812 (.leaf [
  (446093,428400)]) (.leaf [
  (1278072101,1180738944)])) (.node 3965 (.leaf [
  (102131,95680),
  (32754834061,29367636480)]) (.leaf [
  (8999513,8346240)]))) (.node 4671 (.node 4397 (.leaf [
  (4585692975781,4093228339200)]) (.leaf [
  (754598153,691891200)])) (.node 4677 (.leaf [
  (764798297,701568000)]) (.leaf [
  (215527569861707,188288503603200)])))))) (.node 9092 (.node 7519 (.node 6420 (.node 5673 (.node 5412 (.leaf [
  (176861,167440)]) (.leaf [
  (67737821353,61398425088)])) (.node 6412 (.leaf [
  (3201418087103,2840559321600)]) (.leaf [
  (190747,180960)]))) (.node 7000 (.node 6782 (.leaf [
  (644822539,588107520)]) (.leaf [
  (118841458008673,102702820147200)])) (.node 7465 (.leaf [
  (850762181,780373440)]) (.leaf [
  (450497627,409248000)])))) (.node 8518 (.node 8134 (.node 7693 (.leaf [
  (7519,7344)]) (.leaf [
  (43612021967,39226771584)])) (.node 8349 (.leaf [
  (103559043001879,89458338816000)]) (.leaf [
  (990231391,910435680)]))) (.node 8675 (.node 8627 (.leaf [
  (1011012259,930279168)]) (.leaf [
  (61868217209,56038245120)])) (.node 8957 (.leaf [
  (229877,218592)]) (.leaf [
  (14092151,13137600)]))))) (.node 11069 (.node 10412 (.node 9764 (.node 9674 (.leaf [
  (10368719,9646560)]) (.leaf [
  (57411723007,51819264000)])) (.node 10283 (.leaf [
  (840024359,771724800)]) (.leaf [
  (86522508977,78715929600)]))) (.node 10661 (.node 10527 (.leaf [
  (145591,137280),
  (46693061321,42136174080)]) (.leaf [
  (182573,172800)])) (.node 11013 (.leaf [
  (39334174879,35286451200)]) (.leaf [
  (883835893,810777600)])))) (.node 11330 (.node 11137 (.node 11080 (.leaf [
  (68443178743,62018611200)]) (.leaf [
  (44235261989,39728102400)])) (.node 11158 (.leaf [
  (8465969,7843920)]) (.leaf [
  (844818463,775232640)]))) (.node 11799 (.node 11500 (.leaf [
  (77962398161,70844336640)]) (.leaf [
  (9314273,8648640)])) (.node 11992 (.leaf [
  (760676321,695721600)]) (.node 12232 (.leaf [
  (171749,162400)]) (.leaf [
  (21579427,20303712)]))))))))

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem arr06 : arrivals [
  67,
  71,
  73,
  103] mask06 tree06 = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ask06 : queries [
  67,
  71,
  73,
  103] xs ks06 mask06 tree06 = true := by decide +kernel

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done06 : Done [
  67,
  71,
  73,
  103] :=
  complete _ (by decide +kernel) xs ks06 mask06 tree06
    left_ok (by decide +kernel) arr06 ask06

end JuniperBack

namespace JuniperBack
open JuniperScope

def ks07 : List Nat := [
  5021]
def mask07 : Nat := 0x100000400000000100000001000000000000000000000000100000000000000000000400080000000000000000000000000000000000000000000000000000000000000040000000001000000000000000000000000000000000000000000000000000040000000010080001000000000008000000800010000000000000000800000000000008000000001000000000000000000002000000000000000100000000020000000000000000010000400000000000020000000001000000000002001000000000000000000080000000000000100000000000000000004000000000000100000000000000000000000000800010000000400204000000000000000000000000000000800000006000000000000000002000000000000000001010000000008000000020000000000000080000020400000000000000000000000000000080001000000000000000000000000080000008000000000000000000000001000000000000000000400000000000000000200000000000000800000000000000000000000000000000000800000000000200000000000000000000000000000000000020000000000000000000000000400000002000000000008090000000001000000000000000000000000300000000000000000000000400100000100000040000000000000000000000000000000008000000000000000000000000000400010008000000000002000080040000000000002000000000280000000000400000000000000000000000000000800000000080000000000040020004000000008000000000000000000000000100800000003200000000006000000000000200000000000400000000000000000000000000000000000000000400000000000000000001000080000100004000000000000000000008000000000000000000000000800000808000000000000000108000000000000020000000001000020100000000100004004000000000001000004000000000100000000000000000000100000000040040000000800000800000000000000080000000000000000000000000000000000000040000000080000000040000000001000000000000080000000000100800000000200000000000010000020000000000000000000000000000000000080000000000000000100010000000000000000000100008000000000000000000000800000000000000000001000000000000000000000000000000000000000000000000000000000000080800000000000000000000000000000000001000000000000000000000040000000000000000000000000000000000000000002000000002100000000200000000000000000000000000000000800000000001000080000000000000000000000000000000000000000000800000000000000000000000000000200001002008002000000000000000000000000000000048000080000200000000020000100400008000000000000008000000000000000000000000000000000000000800000000000000000010000001000000000000000000000000000000000000000000000082c00000000000000080000000000000000000000000000000080000000010080000000000000000000000010000000000000000000000000110080000000400000002000000000000000000000000000040000000000000800800100000000000000000000000000000000000800000000000000000000000000000000100100000001000000000000000001000000008000000000002000004000000000010010000000000108000000008001000000000000004000000040000000000000000000010000000000000000000000000100000080400000000080000000000000012000200000000000000104800000000000000800000400000000000000000000000000000000000100000000000000000000000000000000008200010000000000000000000020008000001000000000000000400000080000010000041100008000000100000000000000400000000800000000080010000000000000000000000000000000000000010000000000000000000000010000000000
def tree07 : Tree := (.node 7293 (.node 2327 (.node 1154 (.node 471 (.leaf [
  (10728737,9988992)]) (.node 777 (.leaf [
  (2763647256103,2445904581120)]) (.leaf [
  (51819494059,46671206400)]))) (.node 1303 (.node 1160 (.leaf [
  (259223,247104)]) (.leaf [
  (223897572574783,195672366489600)])) (.node 2036 (.leaf [
  (19000097,17808000)]) (.leaf [
  (3067090035271,2717671756800)])))) (.node 3841 (.node 2839 (.leaf [
  (22417463,21099936)]) (.node 3256 (.leaf [
  (1335104377,1234094400)]) (.leaf [
  (30470885981,27280281600)]))) (.node 5183 (.node 4441 (.leaf [
  (485837167,442041600)]) (.leaf [
  (865027151,795674880)])) (.node 6222 (.leaf [
  (5183,5040)]) (.leaf [
  (24044356397,21422016000)]))))) (.node 8949 (.node 7810 (.node 7346 (.leaf [
  (64066767131,58005642240)]) (.node 7539 (.leaf [
  (56281230991,50774169600)]) (.leaf [
  (404684309,366912000)]))) (.node 8469 (.node 8468 (.leaf [
  (167567,158400),
  (53741070577,48618662400)]) (.leaf [
  (266537,253552)])) (.node 8801 (.leaf [
  (45305692723,40765076352)]) (.leaf [
  (107113,100464)])))) (.node 10364 (.node 10034 (.node 9348 (.leaf [
  (15812603,14826240)]) (.leaf [
  (5551687,5100480)])) (.node 10067 (.leaf [
  (34303045363,30669649920)]) (.leaf [
  (1905112557827,1678150656000)]))) (.node 11335 (.node 11243 (.leaf [
  (231487320797657,202419689472000)]) (.leaf [
  (28141477151,25172259840)])) (.node 12084 (.leaf [
  (2408349837253,2129960448000)]) (.leaf [
  (7176571,6630624)]))))))

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem arr07 : arrivals [
  67,
  71,
  73,
  107] mask07 tree07 = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ask07 : queries [
  67,
  71,
  73,
  107] xs ks07 mask07 tree07 = true := by decide +kernel

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done07 : Done [
  67,
  71,
  73,
  107] :=
  complete _ (by decide +kernel) xs ks07 mask07 tree07
    left_ok (by decide +kernel) arr07 ask07

end JuniperBack

namespace JuniperBack
open JuniperScope

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done08 : Done [
  67,
  71,
  73,
  109] := empty _ (by decide +kernel)
end JuniperBack

namespace JuniperBack
open JuniperScope

def ks09 : List Nat := [
  10067]
def mask09 : Nat := 0x1000000000000000800400000000000000000005000000000000000000100004000000000000000000000002000000800000000400000020000000000000000000000000000000000000040040001000000000020000000000000000400000001000000410000011001200000020000000080000000000000000004004000001004000000000000000280000000000000000000000000000000000000000000000000000000000000000100000000000000800000000000000000100000000040000000000002000000000000002000000000000040020000000000000000000000000001000000000000000000000040000000000000000040000000000000000000020000000000000000000000480000000000000000000080000000000008100000000000000002180008040000000980000000000004000000200000060004000000100000008000000000020000000000000500000000000000010000000000004000000400000000000040000000000020004000000000000000001000020000000000000000000000000000000000000000000000000000000000000000002000000400000040000000000400000000000800000000000000000000000000004000000000000000040000000000000000000000000000000000000000000000000000000000400008000000100000000000100000100000400000000000800000000000000000000000100001000000000000000000004000020000040000000000080000000000800100000000000000000000000000001000000000000000000000002000000000000000000008000000000000000000000000000000000100000000400000008000080000000000000000000000000000008000000000400000000000000000000000000000400000000000000000000000010800000000000000000000004004000000000000000000000000000000000000000201000002000000000000000000400000000000020400000000100000000800000004000000000000800000000000000000000000000000000000000008000040000000000000040000000000000000000100000000000008000000000004000000200000200000000000000000004000000000000000000000008000000000000000000000008000000000000002010000000000000000000000000000204108000000000200000000000000000000080000000001000000000000000001000000000000040000000000000000100000000008002000000000000400400000000000000000000800002000000000000000000000400000000000000000010100000000000100000000000000000000000100000060001000000000000000000000000000000000000000000000001000000000000000002200000000000000200000100000000000000000000000000020000000020000040000000400000000010000200008000000000000000000000000000002888000000000002000000020000000000004000000000000000243000000000000000008000000000000001040000000000000800000000800000000021044000000000000000000000000000000000000000000000000010000000000000000000000000000002000280000000000000000000000004010000100084600000000000000800000000000000000000000000000000000000000000000000020000402000000000000000001000000000000000000000010004000000000008000000000000400000000000000000000000000100000000000000000000800000000000000000000000000000000400000000000420000000010000000000000000000000000080000000000000000000000200009000000400000000000000000000040000000000000000000000000000001000000000000000000000000000000000000000000010000000000000030000000000400000000002000000010000000000000000000000000000000000000000000000100000000000000000000000000000010000000000001000000000000000000000000000200040000000000000300200000000000000000000000000010000000000001000000000000000
def tree09 : Tree := (.node 7316 (.node 3240 (.node 1354 (.node 596 (.leaf [
  (17487541,16369920)]) (.leaf [
  (209509,199056)])) (.node 2067 (.leaf [
  (44521291027,40129689600)]) (.leaf [
  (2149278365099,1890330624000)]))) (.node 6251 (.node 6066 (.leaf [
  (983602511,903619584)]) (.leaf [
  (320589209,289336320)])) (.node 6406 (.leaf [
  (1128603433,1038643200)]) (.node 6946 (.leaf [
  (338209,322560)]) (.leaf [
  (117547,110400),
  (37698959957,33885734400)]))))) (.node 10712 (.node 9767 (.node 9764 (.leaf [
  (13930753,12983040)]) (.leaf [
  (840024359,771724800)])) (.node 9807 (.leaf [
  (356882327,322721280)]) (.node 10674 (.leaf [
  (20630749,19353600)]) (.leaf [
  (18284417,17122560)])))) (.node 11364 (.node 11333 (.leaf [
  (24627154423,21975782400)]) (.leaf [
  (79001863229,71787555840)])) (.node 11376 (.leaf [
  (9363293,8655360)]) (.node 11794 (.leaf [
  (22660003,21288960)]) (.leaf [
  (21554411,20267520)]))))))

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem arr09 : arrivals [
  67,
  71,
  73,
  113] mask09 tree09 = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ask09 : queries [
  67,
  71,
  73,
  113] xs ks09 mask09 tree09 = true := by decide +kernel

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done09 : Done [
  67,
  71,
  73,
  113] :=
  complete _ (by decide +kernel) xs ks09 mask09 tree09
    left_ok (by decide +kernel) arr09 ask09

end JuniperBack

namespace JuniperBack
open JuniperScope

def ks10 : List Nat := [
  1769,
  7739,
  10072,
  11878]
def mask10 : Nat := 0x4800802000022000400200000200000000342000002000022080050820004010000100000080000000100004000040000000800104200000105008000880802802001000a0080004602000004400000000080000080000028002a000004100400200000000002000000401800080100000320805000100000000000020000200000000000000220040000008040100201200001200008000a100844048000000080000c00000c00404004020000010121204820100006020000100100000000008021000001200000001000000000080000540000208008002002020040000000018000900104414000000000000000000001000000007000000000800a04c2010202500088002900208003000000080910000000000100040052000040021800000000002002000000004000008000000008030020010181000010800080000000000108090800004010200000102002110410000220080801000400002010000000000001000304000000008000010000010100400000007012010000000002000020000000900000000004000000020024000800a0910400000000000001200010004000900c00404000003000000000001200010401070040000100022000401000280030040011920000000002000040080000000002040021000000000000810004300000000040800200000800048004d0020a021080000000000821851000000000002148200000410008820000008082021400000300004808180012040002200001000010420800000800840004000000200440000808058030000000840008000000a0004000040101172002200000000150000021001004002008000000000001000600480000804008000000020000000044000010000400000892001080000000204220002084000000482400000820000040000400000002040000000000010120000008010000002900020000080000000002080a060800000801000009202000480006600008118000020000000000000100010000208800002000000021080200800500000040a2000010010080004400010040002010000000001080000208080000003280610000040400000000000008100010200000000004005000108000000040008000800048000000c00204000000000000580004200080010001000004000000000000802000000000810c0000000120000000420004420000000000002001000040010000800800000000040000420002200080001000000000000000200280844000020000000400200000014014000020420000082c01140000800000000820020040001000000008208088004000024000800400200000020000000004020000040010000000042040090101000100000000000004404200000180000000000000010000000010000004000202000194508080008080000100400000001000000068131100000002000004004080001050094040020001009010004000000020000048010608884080c0200000000000100080800004000080080300000000c00000080002000900000000004000000001804008002808000000020010000004000040008000000000000400000000040040200408000020080020204000000020001000000000002004000120080841000810002200000c0000020001004000840000000000000000000001088890000000200001100800100000000004000a4000020204040000000500028000512008100040000004004000080804140002000800104000000000000000100000640000220080010080010d80080208000a90000440209000000004000000000000000004000a09000002000000400000220600000040000004001000005010000000410a000108020000301001000000802410020048000002000210000000000800004000001000080e00000010000880000046000000400000041200020020000000140020800080048040000400408200002000000000020004000000080040000000004000000200000400000000021240004d0001010020020000002220000000800008800400084000880000040020018010000340040800000d2002000000000000a100040002000000c8001000000000000400040120000000000000
def tree10 : Tree := (.node 6624 (.node 3551 (.node 2301 (.node 810 (.node 194 (.node 151 (.leaf [
  (171956472963749,149723871897600),
  (53,52)]) (.leaf [
  (33798313961,30299942400)])) (.node 314 (.leaf [
  (423417689,384576192)]) (.node 779 (.leaf [
  (43500246133,39112819200)]) (.leaf [
  (499253693,454499136)])))) (.node 1057 (.node 889 (.leaf [
  (29636067187,26522496000)]) (.leaf [
  (2071764734503,1825900876800)])) (.node 1505 (.leaf [
  (50066321021,45130176000)]) (.node 2021 (.leaf [
  (11897257,11088000)]) (.leaf [
  (2021,1932)]))))) (.node 2769 (.node 2310 (.node 2304 (.leaf [
  (632246773,577568640)]) (.leaf [
  (3238451636551,2879305228800)])) (.node 2327 (.leaf [
  (680776043,623226240)]) (.node 2747 (.leaf [
  (1981739061173,1745033472000)]) (.leaf [
  (2747,2640)])))) (.node 3233 (.node 2773 (.leaf [
  (760839337,697065600)]) (.node 2858 (.leaf [
  (2773,2668)]) (.leaf [
  (24421871113,21748446720)]))) (.node 3267 (.leaf [
  (10489344850788689,8983432313856000),
  (3233,3120)]) (.node 3530 (.leaf [
  (2271749655491,2006788492800)]) (.leaf [
  (754191749,691629120)])))))) (.node 5358 (.node 4655 (.node 3819 (.node 3742 (.leaf [
  (3551,3432)]) (.leaf [
  (5054521,4636800)])) (.node 4071 (.leaf [
  (102131,95680)]) (.node 4084 (.leaf [
  (55511358733,50169712320)]) (.leaf [
  (7635553,7056000)])))) (.node 4819 (.node 4661 (.leaf [
  (1578461199527,1384474291200)]) (.leaf [
  (4661,4524)])) (.node 5007 (.leaf [
  (4819,4680)]) (.node 5277 (.leaf [
  (860603677,791017920)]) (.leaf [
  (743489777,681408000)]))))) (.node 5893 (.node 5432 (.node 5426 (.leaf [
  (8202121,7600320)]) (.leaf [
  (661313383,605404800)])) (.node 5836 (.leaf [
  (8890379,8238048)]) (.node 5850 (.leaf [
  (59994965281,54371116800)]) (.leaf [
  (1672697689051,1468381824000)])))) (.node 6331 (.node 5923 (.leaf [
  (5893,5740)]) (.node 6311 (.leaf [
  (1058967640189,922982860800)]) (.leaf [
  (9739199,9041760)]))) (.node 6341 (.leaf [
  (70740332197,64256774400)]) (.node 6600 (.leaf [
  (252121,240240),
  (1581109081,1469033280)]) (.leaf [
  (2250449442349,1985727744000)]))))))) (.node 9751 (.node 8172 (.node 7590 (.node 7013 (.node 6635 (.leaf [
  (16977733,15911280)]) (.leaf [
  (11238781,10455984)])) (.node 7061 (.leaf [
  (953412211,877836960)]) (.node 7302 (.leaf [
  (649112041,593548800)]) (.leaf [
  (45611994881,41132931840)])))) (.node 7696 (.node 7605 (.leaf [
  (2220547111199,1957360204800)]) (.leaf [
  (47056776047,42409471104)])) (.node 7698 (.leaf [
  (241187,229320)]) (.node 7893 (.leaf [
  (216611,205920)]) (.leaf [
  (13452059,12555840)]))))) (.node 8844 (.node 8753 (.node 8490 (.leaf [
  (15553757,14567280)]) (.leaf [
  (669672967,611969280)])) (.node 8770 (.leaf [
  (13428341,12540528),
  (866088317,796344640)]) (.node 8796 (.leaf [
  (42726170479,38457619200)]) (.leaf [
  (217709,206640)])))) (.node 9512 (.node 8878 (.leaf [
  (1526913702871,1337858995200)]) (.node 9498 (.leaf [
  (26224870057,23408985600)]) (.leaf [
  (487329793,443741760)]))) (.node 9683 (.leaf [
  (145127821014739,126140990976000)]) (.node 9735 (.leaf [
  (745485001,682581120)]) (.leaf [
  (11610551,10821408)])))))) (.node 10991 (.node 10594 (.node 10171 (.node 9863 (.leaf [
  (63568204859,57686428800)]) (.leaf [
  (1234636537,1142581440)])) (.node 10217 (.leaf [
  (280529,267696)]) (.node 10529 (.leaf [
  (16551211,15526368)]) (.leaf [
  (1455765469,1350323520)])))) (.node 10619 (.node 10596 (.leaf [
  (32975342363,29553638400)]) (.node 10598 (.leaf [
  (1945545199417,1714111027200)]) (.leaf [
  (543319577,494282880)]))) (.node 10851 (.leaf [
  (8072203,7470400)]) (.node 10854 (.leaf [
  (540579383,492560640)]) (.leaf [
  (465547,447720)]))))) (.node 11571 (.node 11150 (.node 11057 (.leaf [
  (112070745166417,96913200384000)]) (.leaf [
  (93141735875131,80271539712000)])) (.node 11403 (.leaf [
  (146329,137760)]) (.node 11555 (.leaf [
  (735827567,674593920)]) (.leaf [
  (28350808289,25316928000)])))) (.node 11757 (.node 11689 (.leaf [
  (134461,126672)]) (.node 11729 (.leaf [
  (46329369643,41772931200)]) (.leaf [
  (1232568892679,1076813337600)]))) (.node 11787 (.leaf [
  (6229991,5740800)]) (.node 11807 (.leaf [
  (156557385832667,136112610816000)]) (.leaf [
  (7385207,6820800)]))))))))

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem arr10 : arrivals [
  67,
  71,
  79,
  83] mask10 tree10 = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ask10 : queries [
  67,
  71,
  79,
  83] xs ks10 mask10 tree10 = true := by decide +kernel

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done10 : Done [
  67,
  71,
  79,
  83] :=
  complete _ (by decide +kernel) xs ks10 mask10 tree10
    left_ok (by decide +kernel) arr10 ask10

end JuniperBack

namespace JuniperBack
open JuniperScope

def ks11 : List Nat := [
  5029,
  6561]
def mask11 : Nat := 0x40080000421000040000000000002000000000080000000000120081000000000080008000000000000000020020000000000004801802000000010000800a0000000000002000000000000400000000000000012000000004000000010080000000000000180100000100040002000000000080000000000888000000040000001002000000000200000000200000100000000000000000000040000080002000804000000004000000110402010001100000010000001200200000100002000000000c0001000000001000080000000200000440042000000c2000001040080000021400000000008000000008400000000100004002005200402080002000000000000800080000000000000001000000020000200020040000000000000000000000000000001000000000000000000000000000010000000104000000000000000000020000000300000000400200002080800000000000210000000001000000004000002400000000000850400000000004000000000000000000120000080000000400000000000002010100800001000000000000000000000000000000000080100000000000000080000880800000160000000000004044000020010000002000b0000000000000880000000400000000000100000000000810000080000010000000004000040008000100800000010200000000000808000000000000000000008004000410000008280002004000000000000200000000000200000040200000800008000000000000000000140000201088020000000102000000020000040000000400009000000000000000000000000100008000000000000010002800000000000000001000000000008002000000004000000000020000000000040280000001100000800008000000000400000000200002000000000000000000000000008020000000000000800100000000000000808000100000000000000080000100040000010002000000000000800100000800000000000000800000400000012080000a0800040010480000000000000000010000000000008020040000000000200600000000400000000000c000000000000008000400010000000000000000000000000000000000000004000000000000008062040000000002018000000000200000020000002400200000000000000000002000000040020000000020000000000040000000000000004c44000010000000000000010000002020004c000000000000000000410820400100000400400001000001000000000000000000100020004000008100000000000000000020000000000000000000000000000004000000800008080000000200000000000020000000000c00000000000000008400000000000010280000240000002000000000000000000800000000000010000000040000000000200000000000010000804010000582208200000400000000004010400000800000200400008200001000100082000000400a20000000000000000000200000080000000001000000000000000000a000000000002000000000000200000000001000210000000001000004000000000000008000021000000002000000000000000000000008000080000001020000000000000000100010000800000001000000000000000800000000040400003000082000000000400000000000220000011000000000000810008002000400080000000010000000040000800008000000000040100003002000000000000000004008004000000000008800000000810000000020000000000100080000000001000002000000000008000000000000000020000200000000000a100000000000000200000000000000000080000000090000800000000002400004100010400080000000000600000100284000000000a00000000120000000020000401000000000000000010000040000000004004000010000000000000000000000000008000000000000200000002004000000000002000000000000000800000000000000000010000204000000000000000040000080090000000080000000004000004100000000000202000000000000000000000000000000080
def tree11 : Tree := (.node 5449 (.node 2397 (.node 1387 (.node 711 (.node 259 (.leaf [
  (423417689,384576192)]) (.leaf [
  (196883,186760)])) (.node 842 (.leaf [
  (12068509,11254320)]) (.node 916 (.leaf [
  (1599717073477,1404539136000)]) (.leaf [
  (21985937,20701824)])))) (.node 2057 (.node 1527 (.leaf [
  (222589,211200)]) (.node 1775 (.leaf [
  (907765379,833564160)]) (.leaf [
  (2710448299297,2399755438080)]))) (.node 2098 (.leaf [
  (296993,283360)]) (.node 2255 (.leaf [
  (2752045692101,2434534502400)]) (.leaf [
  (5176074893519,4634979148800)]))))) (.node 4039 (.node 3136 (.node 2401 (.leaf [
  (23876374231,21280896000)]) (.node 3121 (.leaf [
  (44016963803,39576176640)]) (.leaf [
  (6319667,5826912)]))) (.node 3233 (.leaf [
  (15278363,14277120)]) (.node 3984 (.leaf [
  (3233,3120)]) (.leaf [
  (659321123,602784000)])))) (.node 5150 (.node 4744 (.leaf [
  (20256311,19027008)]) (.node 5068 (.leaf [
  (231960379530491,203056229376000)]) (.leaf [
  (700932761,641203200)]))) (.node 5154 (.leaf [
  (4649694395873,4155498547200)]) (.node 5162 (.leaf [
  (1073584483,989404416)]) (.leaf [
  (54986828437,49684377600)])))))) (.node 8025 (.node 6428 (.node 5609 (.node 5547 (.leaf [
  (14875139,13933920)]) (.node 5548 (.leaf [
  (423373,406560)]) (.leaf [
  (2939015088481,2608429824000)]))) (.node 5854 (.leaf [
  (5609,5460)]) (.node 6013 (.leaf [
  (631132027,576864288)]) (.leaf [
  (52193846813,47128435200)])))) (.node 7133 (.node 6493 (.leaf [
  (8965109,8324160)]) (.node 6901 (.leaf [
  (1453327500323,1272597580800)]) (.leaf [
  (3154784086067,2799714677760)]))) (.node 7539 (.leaf [
  (375803,360360)]) (.node 7613 (.leaf [
  (404684309,366912000)]) (.leaf [
  (358870991,324576000)]))))) (.node 9637 (.node 8779 (.node 8175 (.leaf [
  (24632669497,21941337600)]) (.node 8609 (.leaf [
  (35931422027,32231147520)]) (.leaf [
  (494100143,448842240)]))) (.node 8787 (.leaf [
  (622176271,568339200)]) (.node 9020 (.leaf [
  (1009623871,931582080)]) (.leaf [
  (73367071769,66659873280)])))) (.node 11420 (.node 10717 (.leaf [
  (790413539,724838400)]) (.node 11396 (.leaf [
  (1418617027423,1242476928000)]) (.leaf [
  (2381068589117,2100581683200)]))) (.node 11500 (.leaf [
  (26541289771,23666227200)]) (.node 11689 (.leaf [
  (9314273,8648640)]) (.leaf [
  (46329369643,41772931200)])))))))

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem arr11 : arrivals [
  67,
  71,
  79,
  89] mask11 tree11 = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ask11 : queries [
  67,
  71,
  79,
  89] xs ks11 mask11 tree11 = true := by decide +kernel

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done11 : Done [
  67,
  71,
  79,
  89] :=
  complete _ (by decide +kernel) xs ks11 mask11 tree11
    left_ok (by decide +kernel) arr11 ask11

end JuniperBack

namespace JuniperBack
open JuniperScope

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done12 : Done [
  67,
  71,
  79,
  97] := empty _ (by decide +kernel)
end JuniperBack

namespace JuniperBack
open JuniperScope

def ks13 : List Nat := [
  11046]
def mask13 : Nat := 0x400000000400001000010000000000840000c00000000000008100000000000000480000080000000000008000000000000008000000040000000400000000000000000000000000000000208000000000000000000000000000000000000000000000000000000100000000028000000000000000080000000000000000000000080000000000080000000000000000000000000000000000000000008000000000000000000000000000010000000000000000000000000000000000000008000000000004100000000000000010000000000000000000101000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010400000000000000000000000000020000000000000000000000000002000000080000000020000000000001020000002000000000000000000000000000000004000001000000000000000000040000000000000000000040000000000000000000000000000000000000000000000010100080000000000000028000002010000000000000000000000000000008800000100000000000000000000000000000000000000000000080000040000080000000000000000000080010000000000000000000000000000000002000000000000a0000000000000000000000000010800000000080040000000001000000000000001000000000000800040100000000000042000000000000000004080000000000000000000000000040000400000020040000000000000000000000200000000000000000000000000040000100000100800000000000004400000000010000000100000000000020000000040008000000000000000000000008000000000080000000001000000000000000000040000000000000000004000004000000000000000000000000000000000000000000000000000000100008000000000008000021000000000004000000000000080000000000000000000000000000000000000000000000000120000000000000000000080010002000001000200000000020000000020000000000048000000000000000000000400000050000020000000001000000000000000000000401001300000200000000000000000001080000000000000000000080000001000000000000000002000000000000001000000000000000000040000000000000000000000000000000004000000000001000000200000000000000000000000000000001000000006020000000000c08000004010000000400000000000000000200000000000000002000000000010008040040000000040000000000000040000000000000000000100000000000000000000000000000000000000040090000000000000000000000000000000104000020000000400000000000000000001004000000000000800000000080000000000000000008000000000000000000000000000000000000000000000000008000000000001100011000000000200040000000000000100000000000000000100000001000000000000000000000000000000000000006000100000000000000000000000000000000000000000000000000600000400000000000000000000000000000000000000000000000000000000400000000000000000000000000000800000010001004000000000001820002000000000000000000060000000000101000000400040000800000000000000000000000000000000000000000000000000000000000000000001000000000000000002010010000080000000000200000000000000000000000000000000000000000000000000000000000040000800000000000000000000008000000000000000000000010000000000000008802400000200000000010000100020010000000000000040000000000000000000000000000002000000000000000000080000000000000000000000000100000000001040000000000000000020000000400008000000000000000004000000002000000010000000000000040400000000044000000000000000000001000000000000000000000000000000010000000000
def tree13 : Tree := (.node 6097 (.node 3763 (.node 1175 (.node 990 (.leaf [
  (67549966651,61182576000)]) (.leaf [
  (1858051614337,1631535360000)])) (.node 2818 (.leaf [
  (3940766449297,3511347840000)]) (.node 3037 (.leaf [
  (86081609059,78361920000)]) (.leaf [
  (33449997431,29996942976)])))) (.node 5842 (.node 4774 (.leaf [
  (3763,3640)]) (.leaf [
  (2738498719003,2421619200000)])) (.node 5981 (.leaf [
  (15379381,14414400)]) (.node 6017 (.leaf [
  (17112269,16061760)]) (.leaf [
  (178063,168000)]))))) (.node 7686 (.node 6854 (.node 6543 (.leaf [
  (9886453,9187200)]) (.leaf [
  (2606296399219,2307457152000)])) (.node 7095 (.leaf [
  (264923,252000)]) (.node 7370 (.leaf [
  (8461927,7836192)]) (.leaf [
  (814903249,746304000)])))) (.node 9633 (.node 9502 (.leaf [
  (769360531,704352000)]) (.leaf [
  (176601324367333,153830476800000)])) (.node 9789 (.leaf [
  (1502389039,1393392000)]) (.node 11031 (.leaf [
  (1924000207,1791504000)]) (.leaf [
  (57261860009,51718867200)]))))))

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem arr13 : arrivals [
  67,
  71,
  79,
  101] mask13 tree13 = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ask13 : queries [
  67,
  71,
  79,
  101] xs ks13 mask13 tree13 = true := by decide +kernel

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done13 : Done [
  67,
  71,
  79,
  101] :=
  complete _ (by decide +kernel) xs ks13 mask13 tree13
    left_ok (by decide +kernel) arr13 ask13

end JuniperBack

namespace JuniperBack
open JuniperScope

def ks14 : List Nat := [
  10048]
def mask14 : Nat := 0x10400200000000000000000000008200000041000021400000000000000000000000000000000800000000000000000000000000040000000400001000000000000000000000000000000000000000080000100000000000000400000440000000000000000000000000000000000000004008000000000000000080000000000000100000000000000000000000000100000400000000000000400000000000000000000004000400000000000000000008000000000000010000000000000000000000000000000008000000000000000000000200000100000000000000000000000204000008000080000400008002000002000000000000010000000000000000000000000000000000000000000080000000000040000000000000000000000000000000000000800040000080000000000000000000000000400002000000000000000000000000000000000400000800001000000000000000000008000000000000000000000000000000000000000000000000000000000000000000020000800080000000080000080000000000000400480000000000000001000000000000000000000000400000000000000000000000008000001000000001000000000000008000000000002000800000000000000000050000000000000000000000000000000000000004000000000000000040000000000000000000000100000000000000000000000001000000000000000000000000000000000000000000000000000200020000000800000208000000000000000000000000000000400000000000000000000000000000000080100000000200000000000000000000000000000000400004000000100000000000100000000000000000008000000800000000000000000100000000000000000000000000400400000000100000040000000000001010000000400000008040000000000000000200000100000000002000000000000004010010000000000000000000000000880002000040000000100000000000000000000000000000001000000000020000000000000000000000020008000000000000004000000000000000000000000000000000100000000000000000000000000000000000000000040000000000000001000000000000080000000000008000000000000000000000000000000010000000000000000000000000000000000003000000001000000000900800000000000000000000000000000000000020000100000000000800000000000000000200000000000000000000000000000020000014000000000000040000000000000000004000002000000000200000200000000000000000001010000400020000000000000000000000000000000004002000000100008000000000000200000000000000000000000000000000110000040020800000000000000000000000000000002100000000000000000000000000000000000000000000000000000010001000000000000000200002000000000000000000000000000000000000030000000000000000000000000008800000000000000000000000000000000000040000000000000000000200008010000000000000040010000000000000000000000000001000000000000000000000008000000000000000000000001000000820000000000000000000400000000000000c008000002000000000000000000000000000000800000000000000000000800000000020000000000080000000000000000000200080100000000000000200000008000000000002000001000000020800000100000000000000000000000000000000000000001000200000000000004080000008030000008080000000000000000000000000000000000000000004000000000200004000000200000000008000000100000000400000000080000000001000000a00000000000000200000000000000000000000000100200008000000000000000400020008000000000004000000001000200004000000000000000000000000000200000000800000000000000000000008120000000000000000000000000010400000100010000000000000000000008008200000100
def tree14 : Tree := (.node 6524 (.node 2683 (.node 2377 (.node 614 (.leaf [
  (600662303,549394560)]) (.leaf [
  (1962099221,1827334080)])) (.node 2415 (.leaf [
  (223579,212520)]) (.node 2474 (.leaf [
  (4018801428491,3581574796800)]) (.leaf [
  (14712407,13759200)])))) (.node 3984 (.node 3219 (.leaf [
  (68887589753,62406227520)]) (.leaf [
  (58395758227,52753244544)])) (.node 4188 (.leaf [
  (659321123,602784000)]) (.node 6512 (.leaf [
  (784595393,718439040)]) (.leaf [
  (10808543,10046400)]))))) (.node 8310 (.node 6808 (.node 6770 (.leaf [
  (87786195377,79929158400)]) (.leaf [
  (180098380295399,156907086336000)])) (.node 7302 (.leaf [
  (1042101719,961440480)]) (.node 8242 (.leaf [
  (2792726416409,2470051584000)]) (.leaf [
  (1532139317,1421259840)])))) (.node 9543 (.node 8611 (.leaf [
  (1894844715611,1664166067200)]) (.node 8731 (.leaf [
  (831039947,761230080)]) (.leaf [
  (492404383,448224000)]))) (.node 11078 (.leaf [
  (181589,171360)]) (.node 12100 (.leaf [
  (583431353,532022400)]) (.leaf [
  (270169,257040)]))))))

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem arr14 : arrivals [
  67,
  71,
  79,
  103] mask14 tree14 = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ask14 : queries [
  67,
  71,
  79,
  103] xs ks14 mask14 tree14 = true := by decide +kernel

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done14 : Done [
  67,
  71,
  79,
  103] :=
  complete _ (by decide +kernel) xs ks14 mask14 tree14
    left_ok (by decide +kernel) arr14 ask14

end JuniperBack

namespace JuniperBack
open JuniperScope

def ks15 : List Nat := [
  9017]
def mask15 : Nat := 0x40001000040001000000000000000800210001000000000000000000000000000100000000000000000000000140000000000000000400000000040000008000000002000000000000000000000000000000000000000000000000001000000000000000000000000000000080200000000000000010000000000000000000000000000000000000000000000000080000000000000080000000000000000200000000000000000000000080000000040000000004200000000000000000000a000000000000000000000000010000000000400100006000400000000200000000000000000000000000000000000000000000000820000000200820000000040000000040000000200000000100000000080400000000000000000000040000028008000008000000000000000000000000000004000000100000000000000000000200010000000000080000008000000008000000002000000000040000000000000000004000000000004000000000000000000000000000802000020024000000020000020000000000000020000000000000800000000400000000040001000000200000000000000000001000000000000000000000000000000000000000000000000000008000000000000010000000000000000000100000000000000000010040000000000002020000004000000000002000020000000000003000000000000000001040000000000000000000000000000000000000000000000000000000000800000000000000000000000100000000000008024000010008000000000000000000010000000000000400000000000000000000000000020000002000000080000000004000000000000000000200000000000000000000000004800000800000000000000000000000000000000000080000000010000000000000000000000000000000080000000009000000000000000000004000000040008010000000000000000002000000000000000000000000000000000000200000000004000001080020400000800000000000000800000040000000400100000000000000000000000000002000000020000000000000000002000000000000000010000000000000000000008080000000040000000000000000000000000000000000010000000000020000000000400000000000000040000000010000000020000000000008000000000000000000100000000001000000000000000000000000100000000000000000000002000000040001000000000000000000002000000000000000004000000000000000001040100004000090000010000004000000000020000000000000040002000000000000000000000008000000000000008000000000000000000000000000000000100000008000010000000020000000000000000000000000000004000000000000000000000000000000000000000000000000000020000000008000000000000000000080008000000000000021000000000002000000004000008000000000000000000004000000000010000000000000002800000000000010000000000000000000000000008000014000000000002000000000000000000000080180000000000000000000000000080001000000000000000000000000010000000000100000000000000000000000000000000000200000000000000000000000000000000018000000000000000000000000000000000000001000000000000080000000000000020000000800001404000000200100000000000000000800000000000000000040000000100000000000000000000100000000000000000000000020000000040082000080000018000000000000000000010000000000000000000000000004000080000000000000040000000000000020001000000000000000020000000000000400000040000000000000000100000000000000000080000000000000080000000000800010001008000000000000040000000000000000000000000000000000000000200000000180800000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def tree15 : Tree := (.node 6317 (.node 3037 (.node 2052 (.node 1456 (.leaf [
  (7251301,6697600)]) (.leaf [
  (185791,176088)])) (.node 2379 (.leaf [
  (161809,152880)]) (.node 2517 (.leaf [
  (653678867,597484800)]) (.leaf [
  (16051951,15009280)])))) (.node 3471 (.node 3340 (.leaf [
  (2686317349801,2376912384000)]) (.leaf [
  (3087825979037,2742195456000)])) (.node 3576 (.leaf [
  (953728183,876311040)]) (.node 4993 (.leaf [
  (2847686187869,2522819819520)]) (.leaf [
  (12957599,12080640)]))))) (.node 9615 (.node 8118 (.node 7433 (.leaf [
  (1523719427,1414828800)]) (.leaf [
  (1545051147161,1353708195840),
  (4885121960221,4368601036800)])) (.node 8844 (.leaf [
  (23099149,21763456)]) (.node 9498 (.leaf [
  (1526913702871,1337858995200)]) (.leaf [
  (487329793,443741760)])))) (.node 10206 (.node 9688 (.leaf [
  (1127943191,1040143104)]) (.node 9818 (.leaf [
  (21281947,20002752)]) (.leaf [
  (13638319,12751200)]))) (.node 10573 (.leaf [
  (3314519989159,2943289789440)]) (.node 12286 (.leaf [
  (2501629024009,2208303820800)]) (.leaf [
  (810140033,743142400)]))))))

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem arr15 : arrivals [
  67,
  71,
  83,
  89] mask15 tree15 = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ask15 : queries [
  67,
  71,
  83,
  89] xs ks15 mask15 tree15 = true := by decide +kernel

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done15 : Done [
  67,
  71,
  83,
  89] :=
  complete _ (by decide +kernel) xs ks15 mask15 tree15
    left_ok (by decide +kernel) arr15 ask15

end JuniperBack

namespace JuniperBack
open JuniperScope

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done16 : Done [
  67,
  71,
  83,
  97] := empty _ (by decide +kernel)
end JuniperBack

namespace JuniperBack
open JuniperScope

def ks17 : List Nat := [
  3590,
  4297]
def mask17 : Nat := 0x10000100000880102000000c000000001001000000800000004000200000000080080000000000000000002800000000000000001040000400000040000000800000000000000004000001008000000080801000804210080000100000200000040801000000000000000000008820000000000800002000000000000200030100000000800000010000000000000000200000000000000000000001000000000044000000000000000000000000004000008000000000000000000000000000000001220000000004080000000000000000000000000080000000000000008000020000000001000020100000000002400004002000000000000080000000000008040800000000400000000000000001000000000020004001800000000000040000000000000000000000004020000000000000108000000020080000000201000000000000000000020010000200000000000040400060000080000000000080000000000000101000008000200080008000000000000000000000000000000000000000050000000000000300000218000400200000002000000000880000000000000400001000200800002000000000000000001000000000000010400000a000a000400000200000000000000000008000000000000000000000001000010400000000000000000000000400000000100000002010000008000000000000020100000000100000040000880080000000000a000010080000008000000000000000100000080000000000040000000040010000808801400000000000000000000000000000000000001000002001040000000000000000000000000000200000000000008000010000200010100000000080000020010000080010000002000000000000000000080000008040000010000001020004000000000000000001002000014001000100040000000000004040040000080000000000008000080000000040010000014000000800000000008000400000000000800008000001000000000000400400100000000000000001000000400000000000000000200000000008002040010000000400218000808001000020084080000024000000000000000000000000000020200000000000020000000000004010001000900020000000000000000000000001000000000000a020000000000000002000000800000000000200000000010000040040000000000000000000001000000000000084100800000000000000004000000000000020200000000010000000000600040001000000000000010000000000800000000004010024480000000000800040000000000000002000000000004014002100200000000000000000000080000000000000000820000000000080000000000400010000002001000000000000000060000020000000800000280010050000c0000800040000800000000110108000800000000000000000030000004c80009000000000000000000008100002000200000000c20001000000000000080800202004000100040000000a800080000100000100000100000001000000000000004000200008000000000000000000000000000000000000000a002000800200000006004808000000000400000200200800000000080201000000000000084000002000010040000000400020080000000080200000000000000000004004000004000000004000000010000100000000000000000000000000200000001000004200402000012400010001000000000001000000000000000000002080002000000080000008018000200000000000801000010400200000200000001010800000000000000020a00080000000480004000004000000000000000000200044008044008000004022000004040000000003000000040000008000000001000200040000000006000000000080004000000a000000002004000000000000000000000000008200000800000000000000000100000800001000000008000000052000000000000000102001001000810001400000002000000000000000000001000003100002800000000100000000000004000000000002020000000030004020000042000100000000000000
def tree17 : Tree := (.node 6643 (.node 2645 (.node 1031 (.node 503 (.node 110 (.leaf [
  (73,72)]) (.leaf [
  (756916487,694552320)])) (.node 541 (.leaf [
  (712959127,652903680)]) (.node 985 (.leaf [
  (30168930247,26983756800)]) (.leaf [
  (3024978125887,2683362898944)])))) (.node 2093 (.node 1390 (.leaf [
  (3021804245903,2682956390400)]) (.leaf [
  (9563896407934093,8173936215244800)])) (.node 2126 (.leaf [
  (69688733651,63219087360)]) (.node 2358 (.leaf [
  (284773,271584)]) (.leaf [
  (13950373,13029120)]))))) (.node 3280 (.node 2929 (.node 2747 (.leaf [
  (56265164567,50840524800)]) (.leaf [
  (2747,2640)])) (.node 3149 (.leaf [
  (33920420243,30428006400)]) (.node 3256 (.leaf [
  (3149,3036)]) (.leaf [
  (30470885981,27280281600)])))) (.node 3577 (.node 3429 (.leaf [
  (3464019501401,3085399848960)]) (.leaf [
  (347521,332592)])) (.node 3848 (.leaf [
  (6416284931905151,5449290810163200)]) (.node 5935 (.leaf [
  (679941929,622702080)]) (.leaf [
  (70630738499,64103270400)])))))) (.node 10412 (.node 7987 (.node 7195 (.node 6810 (.leaf [
  (10771807,10022400)]) (.leaf [
  (6107066380969963,5183471746252800)])) (.node 7359 (.leaf [
  (79887084917,72701950464)]) (.node 7739 (.leaf [
  (66754961369,60584958720)]) (.leaf [
  (12198427,11376352)])))) (.node 9045 (.node 8687 (.leaf [
  (570905771,521164800)]) (.leaf [
  (27911817763,24929049600)])) (.node 9162 (.leaf [
  (182793548366573,159312100147200)]) (.node 9396 (.leaf [
  (51954251329,46951736832)]) (.leaf [
  (169153,160080)]))))) (.node 11679 (.node 10728 (.node 10421 (.leaf [
  (145591,137280)]) (.leaf [
  (47692857503,43002610560)])) (.node 11564 (.leaf [
  (1218231587,1126258848)]) (.node 11601 (.leaf [
  (3603347595599,3208368683520)]) (.leaf [
  (20755433,19543680)])))) (.node 12086 (.node 11862 (.leaf [
  (478661,460512)]) (.leaf [
  (30625342739,27375667200)])) (.node 12195 (.leaf [
  (294733,281424)]) (.node 12228 (.leaf [
  (17978713,16885440)]) (.leaf [
  (1013498347,934053120)])))))))

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem arr17 : arrivals [
  67,
  73,
  79,
  83] mask17 tree17 = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ask17 : queries [
  67,
  73,
  79,
  83] xs ks17 mask17 tree17 = true := by decide +kernel

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done17 : Done [
  67,
  73,
  79,
  83] :=
  complete _ (by decide +kernel) xs ks17 mask17 tree17
    left_ok (by decide +kernel) arr17 ask17

end JuniperBack

namespace JuniperBack
open JuniperScope

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done18 : Done [
  67,
  73,
  79,
  89] := empty _ (by decide +kernel)
end JuniperBack

namespace JuniperBack
open JuniperScope

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done19 : Done [
  67,
  73,
  79,
  97] := empty _ (by decide +kernel)
end JuniperBack

namespace JuniperBack
open JuniperScope

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done20 : Done [
  67,
  73,
  79,
  101] := empty _ (by decide +kernel)
end JuniperBack

namespace JuniperBack
open JuniperScope

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done21 : Done [
  67,
  73,
  83,
  89] := empty _ (by decide +kernel)
end JuniperBack

namespace JuniperBack
open JuniperScope

def ks22 : List Nat := [
  5479]
def mask22 : Nat := 0x80002000000010080000000080080000008000020000000004000080000000000000000000002000040000004000080000002000000000008004000000000000000000002000000000000000000400000000000000000000000000002000000000000020000000000000000000002000000000000000000000000008000000000000000000000400800000000000000000000000000000000000000200000000000000c00000000000000100000000000000002000000000000000010000000000020000000000000000000001000000000000100000000000000000400000100000000000408000000000000000000000080000000000000000000000000000000000000000000040000000000202000800040000001000000004000000000000000000000000000000000000000000080000000000200000000000000000000000000000000000000008000000002000000000008000000004000080004000000010810000000000000040000000008000000010000100000000000000000000000000020000000000000000080000000000000000004800000000002000000000000000000008000000000000040000000001000000000000000000000000000000000000000000000000000000000400004000000080028000000000000000160000000200000000000000100000000200000000000200000000000000000000020000000080004000000000482000001000000000000000000000000000020000000010000080000000000000000000000000000001000000000000000000000000000005010040000000010020002000000000001010004000000000000000012000008000000000000010000000000000000004000000020000000000000000000000000000000100000000000002000000000008000000020000000000000000004500000000000000000000000000000020200004004000000040004000000000000020000000000000020000800000000000000021000000000040004000000000100000000000100020000010000000000000000000000000800000200000000000000000000000000000000000000400080008400000080400010000000040000001000000000000002000000000000000000000001000000000000100000000008000000000000000000001000000000000000000000880000000001020000000000000100000000000000000000010000000000000000000402080000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000020000000000000010000010000000000000000000000200000000000000000000000000000000000000000000000000000000000400000000000000400000000000004000000000000000000000000000000000000000000000010000000010004000000200200000000040000200000000000000008002000000000000000000000000000000000080000000000000000000000000200000110000000000000000000010000000000100000000040000000200000000000000000000000000000000000000000000000040000000000000000018000000000000000000002000000000000000000000000010080000000000000000000001000004000000000000002100000000000000010000000000000044000000000000000000000000002000000000000001010000000000000000000000000400000000000800100000000000000000000000000000040000000000000000000000040000000000000004000000000000000000000000000000000000010000000100400000000000000000000400000000000000000000000000200000800000000000100000000000000000080000020000000200000002000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000040480210000000000000000040000002008000000000004000000090000800000000000001088000000000000400000000000000000000000020000400000000000000000000000000000100000010000000004000000000001000000000000000000000000000000000000000
def tree22 : Tree := (.node 7553 (.node 3595 (.node 844 (.node 571 (.leaf [
  (2805260058763,2484595276800)]) (.node 652 (.leaf [
  (22761833839,20253542400),
  (142744722506479,123847518412800)]) (.leaf [
  (6821047,6289920)]))) (.node 2905 (.leaf [
  (1214362957,1121807232)]) (.node 3460 (.leaf [
  (416083867,377395200)]) (.leaf [
  (3994826684257,3558836736000)])))) (.node 6386 (.node 5395 (.leaf [
  (347687,332920)]) (.node 5850 (.leaf [
  (12245239,11406528)]) (.leaf [
  (1672697689051,1468381824000)]))) (.node 6533 (.leaf [
  (54420405073,49145840640)]) (.node 6729 (.leaf [
  (8633411,7990080)]) (.leaf [
  (399977,383760)]))))) (.node 10351 (.node 8429 (.node 7622 (.leaf [
  (12247397,11414400)]) (.node 8253 (.leaf [
  (18133897,17035200)]) (.leaf [
  (20186791,19000800)]))) (.node 8796 (.leaf [
  (7455563,6888960)]) (.node 9601 (.leaf [
  (217709,206640)]) (.leaf [
  (6471667358938319,5497621549056000)])))) (.node 10780 (.node 10450 (.leaf [
  (36509892011,32763893760)]) (.node 10496 (.leaf [
  (876719999,806803200)]) (.leaf [
  (869150021,798220800),
  (278748516238651,245002699468800)]))) (.node 11911 (.leaf [
  (7273579,6723360)]) (.node 12232 (.leaf [
  (40869563789,36754368000)]) (.leaf [
  (25326547511,22568232960)]))))))

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem arr22 : arrivals [
  71,
  73,
  79,
  83] mask22 tree22 = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ask22 : queries [
  71,
  73,
  79,
  83] xs ks22 mask22 tree22 = true := by decide +kernel

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done22 : Done [
  71,
  73,
  79,
  83] :=
  complete _ (by decide +kernel) xs ks22 mask22 tree22
    left_ok (by decide +kernel) arr22 ask22

end JuniperBack

namespace JuniperBack
open JuniperScope

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done23 : Done [
  71,
  73,
  79,
  89] := empty _ (by decide +kernel)
end JuniperBack

namespace JuniperBack
open JuniperScope

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done24 : Done [
  71,
  73,
  83,
  89] := empty _ (by decide +kernel)
end JuniperBack

namespace JuniperBack

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem allTails : ∀ L ∈ JuniperSupport.lastFour, Done L := by
  intro L h
  simp only [JuniperSupport.lastFour,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact done01
  · exact done02
  · exact done03
  · exact done04
  · exact done05
  · exact done06
  · exact done07
  · exact done08
  · exact done09
  · exact done10
  · exact done11
  · exact done12
  · exact done13
  · exact done14
  · exact done15
  · exact done16
  · exact done17
  · exact done18
  · exact done19
  · exact done20
  · exact done21
  · exact done22
  · exact done23
  · exact done24

end JuniperBack

namespace JuniperPrime

def primes : List Nat :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
   59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113]

-- Only one residue per check. The second factor is never enumerated.
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem residues : ∀ p ∈ primes, 0 < p ∧
    ∀ r ∈ List.range p, r = 0 ∨ Nat.gcd r p = 1 := by
  decide +kernel

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem good : ∀ p ∈ primes, 0 < p ∧
    ∀ x y : Nat, p ∣ x*y → p ∣ x ∨ p ∣ y := by
  intro p hp
  obtain ⟨pos, check⟩ := residues p hp
  refine ⟨pos, ?_⟩
  intro x y h
  have hr : x % p ∈ List.range p := List.mem_range.mpr (Nat.mod_lt x pos)
  cases check (x % p) hr with
  | inl hz => exact Or.inl (Nat.dvd_of_mod_eq_zero hz)
  | inr hc =>
    have hg : Nat.gcd p x = 1 := (Nat.gcd_rec p x).trans hc
    have hd : p ∣ Nat.gcd p x * y := Nat.dvd_gcd_mul_iff_dvd_mul.mpr h
    rw [hg, Nat.one_mul] at hd
    exact Or.inr hd

end JuniperPrime

namespace JuniperEq

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem squareMod (c w p : Nat) :
    c*(w%p)^2 % p = c*w^2 % p := by
  have sq : (w%p)^2 % p = w^2 % p := by
    rw [Nat.pow_two, Nat.pow_two]
    exact (Nat.mul_mod w w p).symm
  rw [Nat.mul_mod c ((w%p)^2) p, sq, ← Nat.mul_mod c (w^2) p]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem left {A B f g u v p : Nat} (hp : 0 < p) (dv : p ∣ A)
    (hit : 3*A*f*u^2 = B*g*v^2+2) :
    ∃ w : Nat, w < p ∧ (B*g*w^2+2)%p = 0 := by
  have da : p ∣ 3*A := Nat.dvd_trans dv (Nat.dvd_mul_left _ _)
  have df : p ∣ 3*A*f := Nat.dvd_trans da (Nat.dvd_mul_right _ _)
  have du : p ∣ 3*A*f*u^2 := Nat.dvd_trans df (Nat.dvd_mul_right _ _)
  refine ⟨v%p, Nat.mod_lt _ hp, ?_⟩
  rw [Nat.add_mod, squareMod, ← Nat.add_mod, ← hit]
  exact Nat.mod_eq_zero_of_dvd du

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem right {A B f g u v p : Nat} (hp : 0 < p) (dv : p ∣ B)
    (hit : 3*A*f*u^2 = B*g*v^2+2) :
    ∃ w : Nat, w < p ∧ 3*A*f*w^2%p = 2%p := by
  have dg : p ∣ B*g := Nat.dvd_trans dv (Nat.dvd_mul_right _ _)
  have dv' : p ∣ B*g*v^2 := Nat.dvd_trans dg (Nat.dvd_mul_right _ _)
  refine ⟨u%p, Nat.mod_lt _ hp, ?_⟩
  rw [squareMod, hit, Nat.add_mod, Nat.mod_eq_zero_of_dvd dv', Nat.zero_add, Nat.mod_mod]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem dvdProduct (ps : List Nat) : ∀ p ∈ ps, p ∣ JuniperHalf.product ps := by
  induction ps with
  | nil =>
    intro p h
    cases h
  | cons q qs ih =>
    intro p h
    change p ∣ q * JuniperHalf.product qs
    rcases List.mem_cons.mp h with eq | inside
    · subst p
      exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih p inside) (Nat.dvd_mul_left _ _)

end JuniperEq

namespace JuniperFactors
open JuniperHalf

def divisors : List Nat → List Nat
  | [] => [1]
  | p :: ps =>
    let ds := divisors ps
    ds ++ ds.map (fun d => p*d)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem covers (ps : List Nat) (f : Nat)
    (pr : ∀ p ∈ ps, 0 < p ∧ ∀ x y : Nat, p ∣ x*y → p ∣ x ∨ p ∣ y)
    (dv : f ∣ product ps) : f ∈ divisors ps := by
  induction ps generalizing f with
  | nil =>
    change f ∣ 1 at dv
    have le : f ≤ 1 := Nat.le_of_dvd (by decide : 0 < 1) dv
    have ne : f ≠ 0 := by
      intro zero
      obtain ⟨k,hk⟩ := dv
      rw [zero, Nat.zero_mul] at hk
      contradiction
    have one : f = 1 := by omega
    change f ∈ [1]
    exact List.mem_cons.mpr (Or.inl one)
  | cons p ps ih =>
    obtain ⟨pos,prime⟩ := pr p (List.mem_cons.mpr (Or.inl rfl))
    have tail : ∀ q ∈ ps, 0 < q ∧ ∀ x y : Nat, q ∣ x*y → q ∣ x ∨ q ∣ y :=
      fun q hq => pr q (List.mem_cons.mpr (Or.inr hq))
    change f ∣ p * product ps at dv
    obtain ⟨k,hk⟩ := dv
    have factor : p ∣ f*k := ⟨product ps,hk.symm⟩
    change f ∈ divisors ps ++ (divisors ps).map (fun d => p*d)
    apply List.mem_append.mpr
    rcases prime f k factor with ⟨d,hd⟩ | ⟨d,hd⟩
    · have dd : d ∣ product ps := by
        refine ⟨k,Nat.eq_of_mul_eq_mul_left pos ?_⟩
        rw [hk,hd,Nat.mul_assoc]
      exact Or.inr (List.mem_map.mpr ⟨d,ih d tail dd,hd.symm⟩)
    · have fd : f ∣ product ps := by
        refine ⟨d,Nat.eq_of_mul_eq_mul_left pos ?_⟩
        rw [hk,hd,Nat.mul_left_comm f p d]
      exact Or.inl (ih f tail fd)

end JuniperFactors

namespace JuniperFold

def visit (test : Nat → Bool) : List Nat → Nat → Bool
  | [], a => test a
  | p :: ps, a => visit test ps a && visit test ps (a*p)

def check (ps : List Nat) (test : Nat → Bool) : Bool :=
  visit test ps 1

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem visit_spec (test : Nat → Bool) (ps : List Nat) (a : Nat) :
    visit test ps a = true ↔
      ∀ d ∈ JuniperFactors.divisors ps, test (a*d) = true := by
  induction ps generalizing a with
  | nil => simp [visit, JuniperFactors.divisors]
  | cons p ps ih =>
    rw [visit, Bool.and_eq_true, ih a, ih (a*p)]
    change _ ↔ ∀ d ∈ JuniperFactors.divisors ps ++
      (JuniperFactors.divisors ps).map (fun n => p*n), test (a*d) = true
    constructor
    · intro h d hd
      rcases List.mem_append.mp hd with left | right
      · exact h.1 d left
      · obtain ⟨n,hn,rfl⟩ := List.mem_map.mp right
        rw [← Nat.mul_assoc]
        exact h.2 n hn
    · intro h
      constructor
      · exact fun d hd => h d (List.mem_append.mpr (Or.inl hd))
      · intro n hn
        rw [Nat.mul_assoc]
        exact h (p*n) (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨n,hn,rfl⟩)))

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem same_bool (x y : Bool) (h : x = true ↔ y = true) : x = y := by
  cases x <;> cases y <;> simp_all

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem check_eq (ps : List Nat) (test : Nat → Bool) :
    check ps test = (JuniperFactors.divisors ps).all test := by
  apply same_bool
  simpa only [check, List.all_eq_true, Nat.one_mul] using visit_spec test ps 1

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem sound {ps : List Nat} {test : Nat → Bool} (h : check ps test = true) :
    ∀ d ∈ JuniperFactors.divisors ps, test d = true := by
  rw [check_eq] at h
  exact List.all_eq_true.mp h

end JuniperFold

namespace JuniperSquare

-- A single pass through the nonzero residues suffices for each mask.
def covers (p k mask : Nat) : Bool :=
  (List.range p).all (fun z => z == 0 || mask.testBit (z*z*k % p))

-- If c*w^2*k = 1 modulo p, set z = c*w modulo p. Then z*w*k = 1
-- and z^2*k = c modulo p. No inverse operation or primality is needed.
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem marked {p k mask c w : Nat} (hp : 0 < p)
    (ok : covers p k mask = true) (unit : c*w^2*k % p = 1) :
    mask.testBit (c % p) = true := by
  let z := c*w % p
  have one : z*(w*k) % p = 1 := by
    unfold z
    rw [Nat.mod_mul_mod, Nat.mul_assoc c w (w*k), ← Nat.mul_assoc w w k,
      ← Nat.pow_two w, ← Nat.mul_assoc c (w^2) k]
    exact unit
  have nz : z ≠ 0 := by
    intro eq
    rw [eq, Nat.zero_mul, Nat.zero_mod] at one
    exact Nat.zero_ne_one one
  have image : z*z*k % p = c % p := by
    calc
      _ = z*(z*k) % p := by rw [Nat.mul_assoc]
      _ = c*w*(z*k) % p := Nat.mod_mul_mod (c*w) (z*k) p
      _ = c*(z*(w*k)) % p := by rw [Nat.mul_assoc c w (z*k), Nat.mul_left_comm w z k]
      _ = c*(z*(w*k) % p) % p := (Nat.mul_mod_mod c (z*(w*k)) p).symm
      _ = c % p := by rw [one, Nat.mul_one]
  have mem : z ∈ List.range p := List.mem_range.mpr (Nat.mod_lt (c*w) hp)
  unfold covers at ok
  have test := List.all_eq_true.mp ok z mem
  rw [Bool.or_eq_true, image] at test
  exact test.resolve_left (fun h => nz (beq_iff_eq.mp h))

def check (p pos neg : Nat) : Bool :=
  decide (1 < p) && (decide (2*(p/2)+1 = p) &&
    (decide (2*((p+1)/2) % p = 1) &&
      (covers p ((p+1)/2) pos && covers p (p/2) neg)))

-- Both conclusions are independent of any bound on w. The masks may
-- contain extra residues, since only necessity is used by the search.
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem positive {p pos neg a w : Nat} (ok : check p pos neg = true)
    (hit : a*w^2 % p = 2 % p) : pos.testBit (a % p) = true := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  have hp : 0 < p := Nat.lt_trans Nat.zero_lt_one ok.1
  apply marked (c := a) (w := w) hp ok.2.2.2.1
  rw [← Nat.mod_mul_mod (a*w^2) ((p+1)/2) p, hit, Nat.mod_mul_mod]
  exact ok.2.2.1

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem negative {p pos neg b w : Nat} (ok : check p pos neg = true)
    (hit : (b*w^2+2) % p = 0) : neg.testBit (b % p) = true := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  have hp : 0 < p := Nat.lt_trans Nat.zero_lt_one ok.1
  apply marked (c := b) (w := w) hp ok.2.2.2.2
  let k := p/2
  have odd : 2*k+1 = p := ok.2.1
  have zero : (b*w^2+2)*k % p = 0 := by
    rw [← Nat.mod_mul_mod (b*w^2+2) k p, hit, Nat.zero_mul, Nat.zero_mod]
  calc
    b*w^2*k % p = (b*w^2*k + p) % p := (Nat.add_mod_right _ _).symm
    _ = ((b*w^2+2)*k + 1) % p := by rw [Nat.add_mul, Nat.add_assoc, odd]
    _ = ((b*w^2+2)*k % p + 1) % p := (Nat.mod_add_mod _ _ _).symm
    _ = 1 := by rw [zero, Nat.zero_add, Nat.mod_eq_of_lt ok.1]

def primes : List Nat := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113]

def table : Nat → Nat × Nat
  | 3 => (0x4, 0x2)
  | 5 => (0xc, 0xc)
  | 7 => (0x16, 0x68)
  | 11 => (0x5c4, 0x23a)
  | 13 => (0x9e4, 0x9e4)
  | 17 => (0x1a316, 0x1a316)
  | 19 => (0x4f50c, 0x30af2)
  | 23 => (0x5335e, 0x7acca0)
  | 29 => (0xc2edd0c, 0xc2edd0c)
  | 31 => (0x121d47b6, 0x6de2b848)
  | 37 => (0x9a1dee164, 0x9a1dee164)
  | 41 => (0x1b382b50736, 0x1b382b50736)
  | 43 => (0x4a77c5c11ac, 0x35883a3ee52)
  | 47 => (0x4351b2753de, 0x7bcae4d8ac20)
  | 53 => (0xd228fccfc512c, 0xd228fccfc512c)
  | 59 => (0x5d49de7c1846d44, 0x22b62183e7b92ba)
  | 61 => (0x8ec196bf5a60dc4, 0x8ec196bf5a60dc4)
  | 67 => (0x4a63d7e45d81439ac, 0x359c281ba27ebc652)
  | 71 => (0x1164729716b1d977e, 0x7ee9b8d68e94e26880)
  | 73 => (0x1eb22c742790b8d135e, 0x1eb22c742790b8d135e)
  | 79 => (0x130b409e755186fd2f36, 0x6cf4bf618aae7902d0c8)
  | 83 => (0x5978c57f4ec8d015ce164, 0x26873a80b1372fea31e9a)
  | 89 => (0x1b3c3b902a6b59502770f36, 0x1b3c3b902a6b59502770f36)
  | 97 => (0x1eb628b476067981b8b451b5e, 0x1eb628b476067981b8b451b5e)
  | 101 => (0xc6e480f2cfaad57cd3c049d8c, 0xc6e480f2cfaad57cd3c049d8c)
  | 103 => (0x16380e9115bd964257768fe396, 0x69c7f16eea4269bda889701c68)
  | 107 => (0x587e91567de9ccc6841957681e4, 0x27816ea9821633397be6a897e1a)
  | 109 => (0x8ad9c60b17a4ffc97a3418e6d44, 0x8ad9c60b17a4ffc97a3418e6d44)
  | 113 => (0x1a75e89ae2121f33e1211d645eb96, 0x1a75e89ae2121f33e1211d645eb96)
  | _ => (0, 0)

def plus (p a : Nat) : Bool := (table p).1.testBit (a % p)
def minus (p b : Nat) : Bool := (table p).2.testBit (b % p)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem verified :
    primes.all (fun p => check p (table p).1 (table p).2) = true := by
  decide +kernel

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem plus_of_mem {p a w : Nat} (hp : p ∈ primes)
    (hit : a*w^2 % p = 2 % p) : plus p a = true :=
  positive (List.all_eq_true.mp verified p hp) hit

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem minus_of_mem {p b w : Nat} (hp : p ∈ primes)
    (hit : (b*w^2+2) % p = 0) : minus p b = true :=
  negative (List.all_eq_true.mp verified p hp) hit

-- At primes of P the coefficient b has the negative sign. At primes of Q
-- the coefficient a has the positive sign, including its factor of three.
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem roots (P Q : List Nat) (a b : Nat)
    (dp : ∀ p ∈ P, p ∈ primes) (dq : ∀ q ∈ Q, q ∈ primes)
    (rp : ∀ p ∈ P, ∃ w : Nat, w < p ∧ (b*w^2+2) % p = 0)
    (rq : ∀ q ∈ Q, ∃ w : Nat, w < q ∧ a*w^2 % q = 2 % q) :
    P.all (fun p => minus p b) = true ∧ Q.all (fun q => plus q a) = true := by
  constructor
  · apply List.all_eq_true.mpr
    intro p hp
    obtain ⟨w,_,hit⟩ := rp p hp
    exact minus_of_mem (dp p hp) hit
  · apply List.all_eq_true.mpr
    intro q hq
    obtain ⟨w,_,hit⟩ := rq q hq
    exact plus_of_mem (dq q hq) hit

end JuniperSquare

namespace JuniperDirect
open JuniperHalf JuniperScope

def wanted (n : Nat) : Bool :=
  decide (((0x400001000000000804000000000000000000000008040020001201200001004000080000000000200000010010000808008000000000000002000212000100000000400008010000080000000000000000000040041000000000000000000004000100000000000000100000000000040000020000000000000000000001000000200080000400000020000000010 : Nat) >>> (n%1181)) % 2 = 1) &&
  decide (((0x1000020000081000000000080000002000000000000000000002000000000000000082200240300000800000000000020010000200000000400000200000000002000100000000010000444000010000010000008010000000000000000010004000000000000000000000004080000408000000000000010000000000020000000000800008802020000000000000000000000 : Nat) >>> (n%1187)) % 2 = 1) &&
  decide (((0x400800000000100042000000000020040008080000000000101000000100080000000420000001000000000008000000000800000000100100000000000000000800000000000000000008021000002100000001000800000000000000000000000000000000000800000000000000000000002020000000000100000040000000100008080000841800020000000000000400010 : Nat) >>> (n%1193)) % 2 = 1)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem wantedTags : tags.all wanted = true := by decide +kernel

abbrev Item := List Nat × List Nat × List Nat × List Nat

def recordOf (e : Item) : Full :=
  (product e.1, product e.2.1, predProd e.1, predProd e.2.1)

def leftTest (A : Nat) (qs fs : List Nat) (f : Nat) : Bool :=
  if decide (A*f%8 = 5) && qs.all (fun q => JuniperSquare.plus q (3*A*f)) then
    decide (f ∈ fs)
  else true

def rightTest (B : Nat) (ps gs : List Nat) (g : Nat) : Bool :=
  if decide (B*g%8 = 5) && ps.all (fun p => JuniperSquare.minus p (B*g)) then
    decide (g ∈ gs)
  else true

def testRow (A B T V f g : Nat) : Bool :=
  if wanted (key A (A*B)*1187+(3*A*f+B*g)%1187) then
    decide ((A,B,T,V,3*A*f,B*g) ∈ Juniper.rows)
  else true

def verify (e : Item) : Bool :=
  let (ps,qs,fs,gs) := e
  decide (∀ p ∈ ps, p ∈ JuniperPrime.primes) &&
    (decide (∀ q ∈ qs, q ∈ JuniperPrime.primes) &&
    (JuniperFold.check ps (leftTest (product ps) qs fs) &&
    (JuniperFold.check qs (rightTest (product qs) ps gs) &&
    fs.all (fun f => gs.all (fun g =>
      testRow (product ps) (product qs) (predProd ps) (predProd qs) f g)))))

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem itemSound (ps qs fs gs : List Nat) (ok : verify (ps,qs,fs,gs) = true)
    (f g u v : Nat) (fd : f ∣ product ps) (gd : g ∣ product qs)
    (af : product ps*f%8 = 5) (bg : product qs*g%8 = 5)
    (tag : key (product ps) (product ps*product qs)*1187+
      (3*product ps*f+product qs*g)%1187 ∈ tags)
    (eq : 3*product ps*f*u^2 = product qs*g*v^2+2) :
    (product ps,product qs,predProd ps,predProd qs,3*product ps*f,product qs*g) ∈
      Juniper.rows := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨lp,lq,ff,gg,grid⟩ := ok
  obtain ⟨minus,plus⟩ := JuniperSquare.roots ps qs (3*product ps*f) (product qs*g) lp lq
    (fun p hp => JuniperEq.left (JuniperPrime.good p (lp p hp)).1
      (JuniperEq.dvdProduct ps p hp) eq)
    (fun q hq => JuniperEq.right (JuniperPrime.good q (lq q hq)).1
      (JuniperEq.dvdProduct qs q hq) eq)
  have ftest := JuniperFold.sound ff f (JuniperFactors.covers ps f
    (fun p hp => JuniperPrime.good p (lp p hp)) fd)
  have gtest := JuniperFold.sound gg g (JuniperFactors.covers qs g
    (fun p hp => JuniperPrime.good p (lq p hp)) gd)
  have mf : f ∈ fs := by simpa [leftTest,af,plus] using ftest
  have mg : g ∈ gs := by simpa [rightTest,bg,minus] using gtest
  have h := List.all_eq_true.mp (List.all_eq_true.mp grid f mf) g mg
  rw [testRow,if_pos (List.all_eq_true.mp wantedTags _ tag)] at h
  exact of_decide_eq_true h

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem decode (es : List Item) (good : es.all verify = true)
    (link : es.map recordOf = records)
    (A B T V f g u v : Nat) (mem : (A,B,T,V) ∈ records)
    (fd : f ∣ A) (gd : g ∣ B) (af : A*f%8 = 5) (bg : B*g%8 = 5)
    (tag : key A (A*B)*1187+(3*A*f+B*g)%1187 ∈ tags)
    (eq : 3*A*f*u^2 = B*g*v^2+2) :
    (A,B,T,V,3*A*f,B*g) ∈ Juniper.rows := by
  rw [← link] at mem
  obtain ⟨⟨ps,qs,fs,gs⟩,inside,h⟩ := List.mem_map.mp mem
  simp only [recordOf,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h
  exact itemSound ps qs fs gs (List.all_eq_true.mp good _ inside) f g u v fd gd af bg tag eq

end JuniperDirect

namespace JuniperBits

def primes : List Nat := [3,7,11,13,17,19,23,29,31]

def sqMask : Nat → Nat
  | 3 => 0x2
  | 7 => 0x16
  | 11 => 0x23a
  | 13 => 0x161a
  | 17 => 0x1a316
  | 19 => 0x30af2
  | 23 => 0x5335e
  | 29 => 0x13d122f2
  | 31 => 0x121d47b6
  | _ => 0

def sq (p x : Nat) : Bool := (sqMask p).testBit (x % p)

def pairOK (p x y : Nat) : Bool :=
  if sq p (x*y) then sq p x == sq p y else true

def compat (p : Nat) : Bool :=
  decide (0 < p) && (primes.contains p &&
    (List.range p).all (fun x => (List.range p).all (pairOK p x)))

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem sq_mod (p x : Nat) : sq p (x % p) = sq p x := by
  unfold sq
  rw [Nat.mod_mod]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem sq_mul_mod (p x y : Nat) :
    sq p ((x % p)*(y % p)) = sq p (x*y) := by
  unfold sq
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem sound {p x y : Nat} (ok : compat p = true)
    (hit : sq p (x*y) = true) : sq p x = sq p y := by
  rw [compat, Bool.and_eq_true, Bool.and_eq_true] at ok
  have hp : 0 < p := of_decide_eq_true ok.1
  have row := List.all_eq_true.mp ok.2.2 (x % p) (List.mem_range.mpr (Nat.mod_lt x hp))
  have h := List.all_eq_true.mp row (y % p) (List.mem_range.mpr (Nat.mod_lt y hp))
  rw [pairOK, sq_mul_mod, if_pos hit, sq_mod p x, sq_mod p y] at h
  exact beq_iff_eq.mp h

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem verified : primes.all compat = true := by decide +kernel

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem of_mem {p x y : Nat} (hp : p ∈ primes) (hit : sq p (x*y) = true) :
    sq p x = sq p y :=
  sound (List.all_eq_true.mp verified p hp) hit

end JuniperBits

namespace JuniperConnect

def primes : List Nat := [3,7,11,13,17,19,23,29,31]

def test (p r : Nat) : Bool :=
  decide ((JuniperSquare.plus p (3*r) = true → JuniperBits.sq p (6*r) = true) ∧
    (JuniperSquare.minus p r = true → JuniperBits.sq p ((p-2)*r) = true))

def consist (p : Nat) : Bool :=
  decide (2 < p) && (List.range p).all (test p)

-- At p = 3 the first implication has a false premise for every residue.
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem verified : primes.all consist = true := by decide +kernel

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem of_mem {p : Nat} (hp : p ∈ primes) : consist p = true :=
  List.all_eq_true.mp verified p hp

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem sound {p : Nat} (ok : consist p = true) (x : Nat) :
    (JuniperSquare.plus p (3*x) = true → JuniperBits.sq p (6*x) = true) ∧
    (JuniperSquare.minus p x = true → JuniperBits.sq p ((p-2)*x) = true) := by
  rw [consist, Bool.and_eq_true] at ok
  have hp : 2 < p := of_decide_eq_true ok.1
  have pos : 0 < p := Nat.lt_trans (by decide : 0 < 2) hp
  have row := List.all_eq_true.mp ok.2 (x % p) (List.mem_range.mpr (Nat.mod_lt x pos))
  unfold test at row
  have both := of_decide_eq_true row
  simp only [JuniperSquare.plus, JuniperSquare.minus, JuniperBits.sq,
    Nat.mul_mod_mod, Nat.mod_mod] at both ⊢
  exact both

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem plus {p x : Nat} (ok : consist p = true)
    (hit : JuniperSquare.plus p (3*x) = true) : JuniperBits.sq p (6*x) = true :=
  (sound ok x).1 hit

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem minus {p x : Nat} (ok : consist p = true)
    (hit : JuniperSquare.minus p x = true) : JuniperBits.sq p ((p-2)*x) = true :=
  (sound ok x).2 hit

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem minus_mod {p c x : Nat} (ok : consist p = true) (res : c % p = p-2)
    (hit : JuniperSquare.minus p x = true) : JuniperBits.sq p (c*x) = true := by
  unfold JuniperBits.sq
  rw [← Nat.mod_mul_mod c x p, res]
  exact minus ok hit

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem residue {p c : Nat} (hp : 2 < p) (div : p ∣ c+2) : c % p = p-2 := by
  have lt := Nat.mod_lt c (Nat.lt_trans (by decide : 0 < 2) hp)
  have zero : (c % p + 2) % p = 0 := by
    rw [Nat.mod_add_mod]
    exact Nat.mod_eq_zero_of_dvd div
  have lo : p ≤ c % p + 2 := by
    apply Nat.le_of_not_gt
    intro small
    rw [Nat.mod_eq_of_lt small] at zero
    omega
  have hi : c % p + 2 - p < p := by omega
  rw [Nat.mod_eq_sub_mod lo, Nat.mod_eq_of_lt hi] at zero
  omega

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem minus_dvd {p c x : Nat} (ok : consist p = true) (hp : 2 < p)
    (div : p ∣ c+2) (hit : JuniperSquare.minus p x = true) :
    JuniperBits.sq p (c*x) = true :=
  minus_mod ok (residue hp div) hit

end JuniperConnect

namespace JuniperCombine
open JuniperFactors

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem split (xs ys : List Nat) (d : Nat) (hd : d ∈ divisors (xs ++ ys)) :
    ∃ a ∈ divisors xs, ∃ b ∈ divisors ys, d = a*b := by
  induction xs generalizing d with
  | nil =>
    change d ∈ divisors ys at hd
    refine ⟨1, ?_, d, hd, (Nat.one_mul d).symm⟩
    change 1 ∈ [1]
    exact List.mem_cons.mpr (Or.inl rfl)
  | cons p xs ih =>
    change d ∈ divisors (xs ++ ys) ++
      (divisors (xs ++ ys)).map (fun t => p*t) at hd
    rcases List.mem_append.mp hd with old | scaled
    · obtain ⟨a,ha,b,hb,eq⟩ := ih d old
      refine ⟨a, ?_, b, hb, eq⟩
      change a ∈ divisors xs ++ (divisors xs).map (fun t => p*t)
      exact List.mem_append.mpr (Or.inl ha)
    · obtain ⟨t,ht,et⟩ := List.mem_map.mp scaled
      obtain ⟨a,ha,b,hb,eq⟩ := ih t ht
      refine ⟨p*a, ?_, b, hb, ?_⟩
      · change p*a ∈ divisors xs ++ (divisors xs).map (fun t => p*t)
        exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨a,ha,rfl⟩))
      · change p*t = d at et
        rw [← et, eq, Nat.mul_assoc]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem leftResidue (A x y : Nat) (hit : A*x*y%8 = 5) (odd : y%2 = 1) :
    (A*x)%8 = (5*y)%8 := by
  have table : ∀ r ∈ List.range 8, r%2 = 1 → r*r%8 = 1 := by decide
  have sq : (y*y)%8 = 1 := by
    rw [Nat.mul_mod]
    exact table (y%8) (List.mem_range.mpr (Nat.mod_lt _ (by decide))) (by omega)
  calc
    (A*x)%8 = ((A*x)%8 * ((y*y)%8))%8 := by rw [sq, Nat.mul_one, Nat.mod_mod]
    _ = (A*x*(y*y))%8 := (Nat.mul_mod _ _ _).symm
    _ = (A*x*y*y)%8 := by rw [Nat.mul_assoc (A*x) y y]
    _ = (5*y)%8 := by
      rw [Nat.mul_mod (A*x*y) y 8, Nat.mul_mod 5 y 8, hit, show 5%8 = 5 by decide]

end JuniperCombine

namespace JuniperOdd

def color (ps : List Nat) (x : Nat) : Nat :=
  match ps with
  | [] => 0
  | p :: qs => (if JuniperBits.sq p x then 1 else 0) + 2 * color qs x

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem colorEq (ps : List Nat) (u v : Nat)
    (ok : ∀ p ∈ ps, JuniperBits.compat p = true)
    (sq : ∀ p ∈ ps, JuniperBits.sq p (u*v) = true) :
    color ps u = color ps v := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp : p ∈ p :: ps := List.mem_cons.mpr (Or.inl rfl)
    have headEq := JuniperBits.sound (ok p hp) (sq p hp)
    have tailEq := ih (fun q h => ok q (List.mem_cons.mpr (Or.inr h)))
      (fun q h => sq q (List.mem_cons.mpr (Or.inr h)))
    simp only [color, headEq, tailEq]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem residues : ∀ a ∈ List.range 8, ∀ b ∈ List.range 8,
    a*b%8 = 5 → b%2 = 1 ∧ a = (5*b)%8 := by
  decide +kernel

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem splitResidues (u y : Nat) (hit : u*y%8 = 5) :
    y%2 = 1 ∧ u%8 = (5*y)%8 := by
  rw [Nat.mul_mod] at hit
  have h := residues (u%8) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    (y%8) (List.mem_range.mpr (Nat.mod_lt _ (by decide))) hit
  rw [Nat.mod_mod_of_dvd y (by decide : 2 ∣ 8), Nat.mul_mod_mod] at h
  exact h

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem odd (A x y : Nat) (hit : A*x*y%8 = 5) : y%2 = 1 :=
  (splitResidues (A*x) y hit).1

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem keyEq (ps : List Nat) (A x y c : Nat) (hit : A*x*y%8 = 5)
    (ok : ∀ p ∈ ps, JuniperBits.compat p = true)
    (sq : ∀ p ∈ ps, JuniperBits.sq p ((A*x)*(c*y)) = true) :
    (A*x)%8 + 8*color ps (A*x) = (5*y)%8 + 8*color ps (c*y) := by
  rw [(splitResidues (A*x) y hit).2, colorEq ps (A*x) (c*y) ok sq]

end JuniperOdd

namespace JuniperPair
open JuniperFactors

inductive Tree where
  | leaf (ys : List Nat)
  | node (mid : Nat) (l r : Tree)

def Tree.atKey : Tree → Nat → List Nat
  | .leaf ys, _ => ys
  | .node mid l r, k => if k < mid then l.atKey k else r.atKey k

-- Membership is checked directly. No ordering or uniqueness of leaves
-- is assumed, and a leaf may serve several different keys.
def arrivals (ys : List Nat) (keyR : Nat → Nat) (tree : Tree) : Bool :=
  (divisors ys).all (fun b => decide (b ∈ tree.atKey (keyR b)))

def queries (xs : List Nat) (keyL keyR : Nat → Nat) (tree : Tree)
    (test : Nat → Bool) : Bool :=
  (divisors xs).all (fun a =>
    let k := keyL a
    (tree.atKey k).all (fun b => test (a*b)))

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem reach (xs ys : List Nat) (keyL keyR : Nat → Nat) (tree : Tree)
    (test : Nat → Bool) (ar : arrivals ys keyR tree = true)
    (q : queries xs keyL keyR tree test = true)
    (a b : Nat) (ha : a ∈ divisors xs) (hb : b ∈ divisors ys)
    (same : keyR b = keyL a) : test (a*b) = true := by
  unfold arrivals at ar
  unfold queries at q
  have inside : b ∈ tree.atKey (keyR b) :=
    of_decide_eq_true (List.all_eq_true.mp ar b hb)
  rw [same] at inside
  have row := List.all_eq_true.mp q a ha
  exact List.all_eq_true.mp row b inside

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem sound (xs ys : List Nat) (keyL keyR : Nat → Nat) (tree : Tree)
    (test : Nat → Bool) (ar : arrivals ys keyR tree = true)
    (q : queries xs keyL keyR tree test = true)
    (d : Nat) (hd : d ∈ divisors (xs ++ ys))
    (same : ∀ a ∈ divisors xs, ∀ b ∈ divisors ys, d = a*b → keyR b = keyL a) :
    test d = true := by
  obtain ⟨a,ha,b,hb,eq⟩ := JuniperCombine.split xs ys d hd
  have h := reach xs ys keyL keyR tree test ar q a b ha hb (same a ha b hb eq)
  rw [eq]
  exact h

end JuniperPair

namespace JuniperFast
open JuniperOdd JuniperDirect JuniperHalf JuniperPair

def keyL (ks : List Nat) (A x : Nat) := (A*x)%8 + 8*color ks (A*x)
def keyR (ks : List Nat) (c y : Nat) := (5*y)%8 + 8*color ks (c*y)

def allowed (ks others : List Nat) : Bool :=
  decide (∀ p ∈ ks, p ∈ others ∧ p ∈ JuniperBits.primes)

def trial (xs ys ks : List Nat) (A c : Nat) (t : Tree) (test : Nat → Bool) : Bool :=
  arrivals ys (keyR ks c) t && queries xs (keyL ks A) (keyR ks c) t test

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem trialSound (xs ys ks : List Nat) (A c : Nat) (t : Tree) (test : Nat → Bool)
    (ok : trial xs ys ks A c t test = true)
    (ap : ∀ p ∈ ks, p ∈ JuniperBits.primes)
    (necessary : ∀ d : Nat, test d ≠ true → A*d%8 = 5 ∧
      ∀ p ∈ ks, JuniperBits.sq p (c*(A*d)) = true) :
    JuniperFold.check (xs ++ ys) test = true := by
  rw [JuniperFold.check_eq]
  apply List.all_eq_true.mpr
  intro d hd
  apply Classical.byContradiction
  intro bad
  obtain ⟨hit,squares⟩ := necessary d bad
  rw [trial,Bool.and_eq_true] at ok
  apply bad
  refine JuniperPair.sound xs ys (keyL ks A) (keyR ks c) t test ok.1 ok.2 d hd ?_
  intro x _ y _ eq
  have res : A*x*y%8 = 5 := by rw [Nat.mul_assoc,← eq]; exact hit
  apply Eq.symm
  refine keyEq ks A x y c res (fun p hp => List.all_eq_true.mp JuniperBits.verified p (ap p hp)) ?_
  intro p hp
  have reorder : (A*x)*(c*y) = c*(A*d) := by
    rw [eq,Nat.mul_left_comm (A*x) c y,Nat.mul_assoc A x y]
  rw [reorder]
  exact squares p hp

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem leftFast (xs ys qs fs ks : List Nat) (A : Nat) (t : Tree)
    (sub : allowed ks qs = true) (ok : trial xs ys ks A 6 t (leftTest A qs fs) = true) :
    JuniperFold.check (xs ++ ys) (leftTest A qs fs) = true := by
  unfold allowed at sub
  have mem := of_decide_eq_true sub
  refine trialSound xs ys ks A 6 t _ ok (fun p hp => (mem p hp).2) ?_
  intro d bad
  unfold leftTest at bad
  split at bad
  · rename_i h
    rw [Bool.and_eq_true] at h
    refine ⟨of_decide_eq_true h.1,?_⟩
    intro p hp
    have root := List.all_eq_true.mp h.2 p (mem p hp).1
    rw [Nat.mul_assoc] at root
    exact JuniperConnect.plus (JuniperConnect.of_mem (mem p hp).2) root
  · exact False.elim (bad rfl)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem rightFast (xs ys ps gs ks : List Nat) (B c : Nat) (t : Tree)
    (sub : allowed ks ps = true) (res : ∀ p ∈ ks, c%p = p-2)
    (ok : trial xs ys ks B c t (rightTest B ps gs) = true) :
    JuniperFold.check (xs ++ ys) (rightTest B ps gs) = true := by
  unfold allowed at sub
  have mem := of_decide_eq_true sub
  refine trialSound xs ys ks B c t _ ok (fun p hp => (mem p hp).2) ?_
  intro d bad
  unfold rightTest at bad
  split at bad
  · rename_i h
    rw [Bool.and_eq_true] at h
    refine ⟨of_decide_eq_true h.1,?_⟩
    intro p hp
    exact JuniperConnect.minus_mod (JuniperConnect.of_mem (mem p hp).2) (res p hp)
      (List.all_eq_true.mp h.2 p (mem p hp).1)
  · exact False.elim (bad rfl)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem join (ps qs fs gs : List Nat)
    (f : JuniperFold.check ps (leftTest (product ps) qs fs) = true)
    (g : JuniperFold.check qs (rightTest (product qs) ps gs) = true)
    (p : ∀ i ∈ ps, i ∈ JuniperPrime.primes)
    (q : ∀ i ∈ qs, i ∈ JuniperPrime.primes)
    (grid : fs.all (fun a => gs.all (fun b =>
      testRow (product ps) (product qs) (predProd ps) (predProd qs) a b)) = true) :
    verify (ps,qs,fs,gs) = true := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨p,q,f,g,grid⟩
end JuniperFast

namespace JuniperDirect

def l01_0 : JuniperPair.Tree := (.node 7 (.node 3 (.leaf []) (.node 5 (.leaf [39,143]) (.leaf [1,33]))) (.node 11 (.node 9 (.leaf []) (.leaf [13,429])) (.node 15 (.leaf []) (.leaf [3,11]))))
def r01_0 : JuniperPair.Tree := (.node 129 (.node 59 (.node 25 (.node 15 (.node 11 (.node 9 (.leaf []) (.leaf [805,589])) (.node 13 (.leaf [703,923335]) (.leaf [27265,29233]))) (.node 19 (.node 17 (.leaf [34891,31272955]) (.leaf [24605,26381])) (.node 21 (.leaf [23,20615]) (.node 23 (.leaf [1221185,893513]) (.leaf [779,1023155]))))) (.node 47 (.node 43 (.node 41 (.leaf []) (.leaf [80845,8029])) (.node 45 (.leaf [7,67735]) (.leaf [7585,143855593]))) (.node 51 (.node 49 (.leaf [125419,6355]) (.leaf [5,94829])) (.node 53 (.leaf [113183,5735]) (.node 55 (.leaf [89585,8897]) (.leaf [10619,102753995])))))) (.node 95 (.node 71 (.node 67 (.node 65 (.leaf []) (.leaf [1517,719277965])) (.node 69 (.leaf [627095,1271]) (.leaf [16169,40145]))) (.node 89 (.node 75 (.leaf [35,13547]) (.leaf [])) (.node 91 (.leaf [17917,44485]) (.node 93 (.leaf [53095,20550799]) (.leaf [1,474145]))))) (.node 105 (.node 99 (.node 97 (.leaf [565915,1147]) (.leaf [5453,146165])) (.node 101 (.leaf [174455,6254591]) (.node 103 (.leaf [161,2945]) (.leaf [3515,184667])))) (.node 123 (.node 121 (.leaf []) (.leaf [244237,4467565])) (.node 125 (.leaf [3895,204631]) (.node 127 (.leaf [4921,131905]) (.leaf [115,4123]))))))) (.node 193 (.node 161 (.node 139 (.node 133 (.node 131 (.leaf [5957,108965]) (.leaf [95,4991])) (.node 135 (.leaf [201761,5408105]) (.leaf [4715,169043]))) (.node 155 (.node 153 (.leaf []) (.leaf [133,3565])) (.node 157 (.leaf [4255,152551]) (.node 159 (.leaf [6601,120745]) (.leaf [144115,7571347]))))) (.node 169 (.node 165 (.node 163 (.leaf [437,1085]) (.leaf [1295,501239])) (.node 167 (.leaf [41,19439945]) (.leaf [23202515,47027]))) (.node 187 (.node 185 (.leaf []) (.leaf [37,17543365])) (.node 189 (.leaf [15295,31]) (.node 191 (.leaf [662929,1645945]) (.leaf [1435,555427])))))) (.node 217 (.node 207 (.node 203 (.node 201 (.leaf []) (.leaf [205,3887989])) (.node 205 (.leaf [4640503,235135]) (.leaf [2185,217]))) (.node 211 (.node 209 (.leaf [259,2506195]) (.leaf [3314645,329189])) (.node 213 (.leaf [287,2777135]) (.node 215 (.leaf [185,3508673]) (.leaf [3059,155]))))) (.node 241 (.node 235 (.node 233 (.leaf []) (.leaf [1008805,1081621])) (.node 237 (.leaf [943,845215]) (.node 239 (.leaf [29785,21793]) (.leaf [19,24955])))) (.node 245 (.node 243 (.leaf [33005,24149]) (.leaf [28823,37856735])) (.node 247 (.leaf [665,713]) (.node 251 (.leaf [851,762755]) (.leaf []))))))))

def item01_0 : Item := ([17,29,59,3,11,13],[43,47,53,61,67,71,73,83,5,7,19,23,31,37,41],[87],[2747,4715,62651,89723,116795,169043,377363,957395,1147715,1306835,1691291,2213747,3708251,3799715,5766635,11891435,15069755,18009131,22680995,26545835,30167123,30593339,30911195,33640955,35996219,38421059,43202579,45206339,49156667,52510955,55023107,68607371,71625155,76795091,80419115,136613435,176971187,226285307,273673715,286766411,295069139,303756515,353725763,384406283,400236443,402475499,447620411,482725955,487149659,624738443,629254955,658440155,690816155,767657123,790258355,791717339,801423515,999245051,1065942731,1118537195,1302476315,1317620435,1362974291,1777276907,1829603195,2232017267,2907581915,2921865779,3664940267,3669464699,3963028307,4644498491,5015142755,5706319115,6118203803,6519688595,6990282659,8181426347,9099451235,9534773819,9819329027,10368142331,11172608171,11531535155,12782101955,13031397155,13393604507,14554221395,15593475323,16365656555,18157762091,18278115995,21284944379,21767333147,22074872771,22331541179,24785171243,28572073955,30625342739,32447720579,32509816715,36533859755,36713336963,42104260667,55693848755,84346238963,89112968435,105927366203,108958782611,115048611083,143020661915,144894108035,167831861435,173155898867,179946040907,181670105267,184464273707,195440921627,197471496635,219436676291,232437682715,243557625011,245447127587,264471752195,296034259595,297207886115,317045939315,325263751955,335458298315,376645041395,378752119235,503462997443,528619793555,638027624339,664098350627,1059813190211,1139870303315,1296964815995,1510321084379,1542855116435,1554787703915,1701559334459,1743528290435,1758687551243,1996745551451,2209535196755,2592342159755,2620953204515,2646064576715,2859555332123,2920586917355,2961850410515,2965506865955,3083821793315,3193717519307,3323096024915,3753488122595,3939443822531,4457433265691,4482369632363,4947403862411,5633315349659,6383525959643,7333048006235,7693619518235,8549397378851,8801107299635,9293011050155,9716624153123,10248927154067,10501716912155,12286666118867,12648408077795,13561375878899,14674338784595,15430376000027,15436409509595,17591442130115,20015857452395,21089053786115,22097965329371,22341855154163,24124799098715,26148905747579,28273225505795,30535133105435,38347960339235,40866828352763,41650045054835,44656364096387,44882450163755,49874821711283,51725779694267,54865657625555,58525712922299,68138435754011,72060012778595,81683636107787,85606037265635,86084945957555,92941101953651,92977443325235,103197722726435,106188776022203,116766981063035,120147727363715,134570708951819,141524743099835,182264317053035,197524387801355,230979575066555,235968265803995,282876261299915,321861668927795,399724556289659,408876433756931,479185570346603,649936076201099,839527420017755,852439731694355,913969216087331,949915170269555,992451129460595,1024178194878803,1039930519042763,1189739917222115,1421297228912435,1613685681185795,1784955368506235,1891170118057835,2712501269747507,3898239369576419,6168887266828139,7435263082223963,8459975303564099,9466460240320355,10141728915996083,12470180183179715,14520853132983155,15384924473929955,16909595680196051,17407445154321635,24607593486260435,34344523312149155,35987583563627387,118891047080208035,246105039873204827,292763855477076851,314878912458038915,497337926941462019,716111190552880955,2305070100764252579,3150392922097153355,3584573406848852915,3843309532455988163,3956463605789388755])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item01_0OK : verify item01_0 = true := by
  unfold item01_0
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [17,29,59] [3,11,13] [43,47,53,61,67,71,73,83,5,7,19,23,31,37,41] [87]
      [31] 12478323 l01_0 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [43,47,53,61,67,71,73,83] [5,7,19,23,31,37,41] [17,29,59,3,11,13] [2747,4715,62651,89723,116795,169043,377363,957395,1147715,1306835,1691291,2213747,3708251,3799715,5766635,11891435,15069755,18009131,22680995,26545835,30167123,30593339,30911195,33640955,35996219,38421059,43202579,45206339,49156667,52510955,55023107,68607371,71625155,76795091,80419115,136613435,176971187,226285307,273673715,286766411,295069139,303756515,353725763,384406283,400236443,402475499,447620411,482725955,487149659,624738443,629254955,658440155,690816155,767657123,790258355,791717339,801423515,999245051,1065942731,1118537195,1302476315,1317620435,1362974291,1777276907,1829603195,2232017267,2907581915,2921865779,3664940267,3669464699,3963028307,4644498491,5015142755,5706319115,6118203803,6519688595,6990282659,8181426347,9099451235,9534773819,9819329027,10368142331,11172608171,11531535155,12782101955,13031397155,13393604507,14554221395,15593475323,16365656555,18157762091,18278115995,21284944379,21767333147,22074872771,22331541179,24785171243,28572073955,30625342739,32447720579,32509816715,36533859755,36713336963,42104260667,55693848755,84346238963,89112968435,105927366203,108958782611,115048611083,143020661915,144894108035,167831861435,173155898867,179946040907,181670105267,184464273707,195440921627,197471496635,219436676291,232437682715,243557625011,245447127587,264471752195,296034259595,297207886115,317045939315,325263751955,335458298315,376645041395,378752119235,503462997443,528619793555,638027624339,664098350627,1059813190211,1139870303315,1296964815995,1510321084379,1542855116435,1554787703915,1701559334459,1743528290435,1758687551243,1996745551451,2209535196755,2592342159755,2620953204515,2646064576715,2859555332123,2920586917355,2961850410515,2965506865955,3083821793315,3193717519307,3323096024915,3753488122595,3939443822531,4457433265691,4482369632363,4947403862411,5633315349659,6383525959643,7333048006235,7693619518235,8549397378851,8801107299635,9293011050155,9716624153123,10248927154067,10501716912155,12286666118867,12648408077795,13561375878899,14674338784595,15430376000027,15436409509595,17591442130115,20015857452395,21089053786115,22097965329371,22341855154163,24124799098715,26148905747579,28273225505795,30535133105435,38347960339235,40866828352763,41650045054835,44656364096387,44882450163755,49874821711283,51725779694267,54865657625555,58525712922299,68138435754011,72060012778595,81683636107787,85606037265635,86084945957555,92941101953651,92977443325235,103197722726435,106188776022203,116766981063035,120147727363715,134570708951819,141524743099835,182264317053035,197524387801355,230979575066555,235968265803995,282876261299915,321861668927795,399724556289659,408876433756931,479185570346603,649936076201099,839527420017755,852439731694355,913969216087331,949915170269555,992451129460595,1024178194878803,1039930519042763,1189739917222115,1421297228912435,1613685681185795,1784955368506235,1891170118057835,2712501269747507,3898239369576419,6168887266828139,7435263082223963,8459975303564099,9466460240320355,10141728915996083,12470180183179715,14520853132983155,15384924473929955,16909595680196051,17407445154321635,24607593486260435,34344523312149155,35987583563627387,118891047080208035,246105039873204827,292763855477076851,314878912458038915,497337926941462019,716111190552880955,2305070100764252579,3150392922097153355,3584573406848852915,3843309532455988163,3956463605789388755]
      [3,11,13,17,29] 135457444471411302804935 211495 r01_0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def page01 : List Item := [item01_0]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem page01OK : page01.all verify = true := by
  simp [page01,item01_0OK]

end JuniperDirect

namespace JuniperDirect

def l02_0 : JuniperPair.Tree := (.node 7 (.node 3 (.leaf []) (.node 5 (.leaf [39,143]) (.leaf [1,33]))) (.node 11 (.node 9 (.leaf []) (.leaf [13,429])) (.node 15 (.leaf []) (.leaf [3,11]))))
def r02_0 : JuniperPair.Tree := (.node 129 (.node 57 (.node 25 (.node 15 (.node 11 (.node 9 (.leaf []) (.leaf [805,589])) (.node 13 (.leaf [703,923335]) (.leaf [27265,29233]))) (.node 19 (.node 17 (.leaf [34891,31272955]) (.leaf [24605,26381])) (.node 21 (.leaf [23,20615]) (.node 23 (.leaf [1221185,893513]) (.leaf [779,1023155]))))) (.node 47 (.node 43 (.node 41 (.leaf []) (.leaf [80845,8029])) (.node 45 (.leaf [7,67735]) (.leaf [7585,143855593]))) (.node 51 (.node 49 (.leaf [125419,6355]) (.leaf [5,94829])) (.node 53 (.leaf [113183,5735]) (.node 55 (.leaf [89585,8897]) (.leaf [10619,102753995])))))) (.node 95 (.node 71 (.node 67 (.node 65 (.leaf []) (.leaf [1517,719277965])) (.node 69 (.leaf [627095,1271]) (.leaf [16169,40145]))) (.node 89 (.node 73 (.leaf [35,13547]) (.leaf [])) (.node 91 (.leaf [17917,44485]) (.node 93 (.leaf [53095,20550799]) (.leaf [1,474145]))))) (.node 105 (.node 99 (.node 97 (.leaf [565915,1147]) (.leaf [5453,146165])) (.node 101 (.leaf [174455,6254591]) (.node 103 (.leaf [161,2945]) (.leaf [3515,184667])))) (.node 123 (.node 121 (.leaf []) (.leaf [244237,4467565])) (.node 125 (.leaf [3895,204631]) (.node 127 (.leaf [4921,131905]) (.leaf [115,4123]))))))) (.node 193 (.node 161 (.node 137 (.node 133 (.node 131 (.leaf [5957,108965]) (.leaf [95,4991])) (.node 135 (.leaf [201761,5408105]) (.leaf [4715,169043]))) (.node 155 (.node 153 (.leaf []) (.leaf [133,3565])) (.node 157 (.leaf [4255,152551]) (.node 159 (.leaf [6601,120745]) (.leaf [144115,7571347]))))) (.node 169 (.node 165 (.node 163 (.leaf [437,1085]) (.leaf [1295,501239])) (.node 167 (.leaf [41,19439945]) (.leaf [23202515,47027]))) (.node 187 (.node 185 (.leaf []) (.leaf [37,17543365])) (.node 189 (.leaf [15295,31]) (.node 191 (.leaf [662929,1645945]) (.leaf [1435,555427])))))) (.node 217 (.node 207 (.node 203 (.node 201 (.leaf []) (.leaf [205,3887989])) (.node 205 (.leaf [4640503,235135]) (.leaf [2185,217]))) (.node 211 (.node 209 (.leaf [259,2506195]) (.leaf [3314645,329189])) (.node 213 (.leaf [287,2777135]) (.node 215 (.leaf [185,3508673]) (.leaf [3059,155]))))) (.node 241 (.node 235 (.node 233 (.leaf []) (.leaf [1008805,1081621])) (.node 237 (.leaf [943,845215]) (.node 239 (.leaf [29785,21793]) (.leaf [19,24955])))) (.node 245 (.node 243 (.leaf [33005,24149]) (.leaf [28823,37856735])) (.node 247 (.leaf [665,713]) (.node 249 (.leaf [851,762755]) (.leaf []))))))))

def item02_0 : Item := ([17,29,59,3,11,13],[43,47,53,61,67,71,73,101,5,7,19,23,31,37,41],[87],[40565,43493,109181,229877,236645,394565,402005,633485,1590245,2058077,3270365,3989669,4782773,7437605,9219845,10736549,12432581,12502133,14146013,18428405,24030797,25272605,27599765,52571813,59817149,66955829,72933989,87343277,97859405,109691237,110688221,123897941,139009301,140973293,149917565,152223365,166240445,181083245,189987245,241969085,275359229,348956717,467771501,484381541,509536541,544694717,592796573,660698381,765719885,874577645,934136981,961639685,975226205,995110085,1007926493,1146836789,1215948797,1265818133,1374815813,1603369445,1658559077,1690461365,1811046629,1968451205,2292269861,2359758485,2560140149,2635515365,2825748053,2841556229,2878778141,3069068933,3215186669,3854331773,4394270405,4822480229,5267804885,5993802605,6426437981,7055122445,7624346429,7789016861,7933596965,8506247573,10624250501,11602556093,11948822069,13595583437,15857483285,16298241629,17710558565,18235653845,18436916285,19914835085,22242044765,25157851373,25900956413,27174526013,30160268621,30740399645,31355509829,36851265965,37266983333,41157634685,41930029445,43181386685,44456865485,44675265461,46915241093,51235305149,52279941413,53265742901,58899586085,58919140733,93602466245,108995030165,111050263205,132588398117,161450216765,174037191005,176316926645,185157290885,210707780549,221068441349,224468574029,267025353077,296377350917,306692928197,312475994069,361662608405,395802878885,411625026677,458327098565,460891133045,479156092205,479315171909,513741795101,521000192693,521643376421,536339392805,761468711885,812265835493,845170981085,858170093285,1071066664205,1289652195317,1548146585237,1847289962861,2070572202173,2121642859445,2688711504485,3094398254213,3219909906605,3479699861981,3553967212685,3604179415205,3608628836885,3886330957229,4043767452005,4243639359533,4567497594965,5090681025605,6854998196573,6981329677805,7482760928645,7767905083421,10403483557397,10709781171845,11823843848981,12471586054949,12779197688285,13954114276445,17856725508965,18152852431397,18784064583965,21406453676405,24356645815565,24773013284645,24894713846477,26890295159837,27187076753861,29356683240605,29697626310965,32060952156317,37157210164445,42729732721565,45070583267885,46664385473045,49758956806973,50682584946245,54340876791989,60691048106501,66764233978085,71218036206653,104171201973845,104753970382085,113141226215045,118322277829637,125577951751445,129217667207741,142089940811645,147675907617581,149947229912501,163754718122093,172216856061245,203090476871765,221791518341645,241594203232445,257372111043845,281071531105085,287142106580765,344222920377005,391662994719365,410412549052205,466974737928965,497548431439157,790886068630253,1021593607491485,1037306179531685,1112179407527957,1155920869846085,1246289128707941,1265457619558061,1729530362893445,1798071064111805,1963641612045365,2172054123122045,3062032521121637,3171570830546285,3300754557162629,4019262215323805,7506718240357133,9047729774754461,10294668742891253,11519427521353685,11928469439251085,12341140006212101,15174556608447605,17669953812425285,20576736912045797,21182553742005845,29944180025449445,32697241265201765,43792119758148989,44599169329380365,299477217195104669,356254812086563397,554165501959258301,605194344832381493,695956248729217781,2804964821411921813,3833610664238704685,4361950772189568005,4676798346723551861,4814491857647328485,10136754057577737245])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item02_0OK : verify item02_0 = true := by
  unfold item02_0
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [17,29,59] [3,11,13] [43,47,53,61,67,71,73,101,5,7,19,23,31,37,41] [87]
      [31] 12478323 l02_0 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [43,47,53,61,67,71,73,101] [5,7,19,23,31,37,41] [17,29,59,3,11,13] [40565,43493,109181,229877,236645,394565,402005,633485,1590245,2058077,3270365,3989669,4782773,7437605,9219845,10736549,12432581,12502133,14146013,18428405,24030797,25272605,27599765,52571813,59817149,66955829,72933989,87343277,97859405,109691237,110688221,123897941,139009301,140973293,149917565,152223365,166240445,181083245,189987245,241969085,275359229,348956717,467771501,484381541,509536541,544694717,592796573,660698381,765719885,874577645,934136981,961639685,975226205,995110085,1007926493,1146836789,1215948797,1265818133,1374815813,1603369445,1658559077,1690461365,1811046629,1968451205,2292269861,2359758485,2560140149,2635515365,2825748053,2841556229,2878778141,3069068933,3215186669,3854331773,4394270405,4822480229,5267804885,5993802605,6426437981,7055122445,7624346429,7789016861,7933596965,8506247573,10624250501,11602556093,11948822069,13595583437,15857483285,16298241629,17710558565,18235653845,18436916285,19914835085,22242044765,25157851373,25900956413,27174526013,30160268621,30740399645,31355509829,36851265965,37266983333,41157634685,41930029445,43181386685,44456865485,44675265461,46915241093,51235305149,52279941413,53265742901,58899586085,58919140733,93602466245,108995030165,111050263205,132588398117,161450216765,174037191005,176316926645,185157290885,210707780549,221068441349,224468574029,267025353077,296377350917,306692928197,312475994069,361662608405,395802878885,411625026677,458327098565,460891133045,479156092205,479315171909,513741795101,521000192693,521643376421,536339392805,761468711885,812265835493,845170981085,858170093285,1071066664205,1289652195317,1548146585237,1847289962861,2070572202173,2121642859445,2688711504485,3094398254213,3219909906605,3479699861981,3553967212685,3604179415205,3608628836885,3886330957229,4043767452005,4243639359533,4567497594965,5090681025605,6854998196573,6981329677805,7482760928645,7767905083421,10403483557397,10709781171845,11823843848981,12471586054949,12779197688285,13954114276445,17856725508965,18152852431397,18784064583965,21406453676405,24356645815565,24773013284645,24894713846477,26890295159837,27187076753861,29356683240605,29697626310965,32060952156317,37157210164445,42729732721565,45070583267885,46664385473045,49758956806973,50682584946245,54340876791989,60691048106501,66764233978085,71218036206653,104171201973845,104753970382085,113141226215045,118322277829637,125577951751445,129217667207741,142089940811645,147675907617581,149947229912501,163754718122093,172216856061245,203090476871765,221791518341645,241594203232445,257372111043845,281071531105085,287142106580765,344222920377005,391662994719365,410412549052205,466974737928965,497548431439157,790886068630253,1021593607491485,1037306179531685,1112179407527957,1155920869846085,1246289128707941,1265457619558061,1729530362893445,1798071064111805,1963641612045365,2172054123122045,3062032521121637,3171570830546285,3300754557162629,4019262215323805,7506718240357133,9047729774754461,10294668742891253,11519427521353685,11928469439251085,12341140006212101,15174556608447605,17669953812425285,20576736912045797,21182553742005845,29944180025449445,32697241265201765,43792119758148989,44599169329380365,299477217195104669,356254812086563397,554165501959258301,605194344832381493,695956248729217781,2804964821411921813,3833610664238704685,4361950772189568005,4676798346723551861,4814491857647328485,10136754057577737245]
      [3,11,13,17,29] 164833757730271585340945 211495 r02_0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def page02 : List Item := [item02_0]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem page02OK : page02.all verify = true := by
  simp [page02,item02_0OK]

end JuniperDirect

namespace JuniperDirect

def l03_0 : JuniperPair.Tree := (.node 7 (.node 3 (.leaf []) (.node 5 (.leaf [39,143]) (.leaf [1,33]))) (.node 11 (.node 9 (.leaf []) (.leaf [13,429])) (.node 15 (.leaf []) (.leaf [3,11]))))
def r03_0 : JuniperPair.Tree := (.node 129 (.node 59 (.node 25 (.node 15 (.node 11 (.node 9 (.leaf []) (.leaf [805,589])) (.node 13 (.leaf [703,923335]) (.leaf [27265,29233]))) (.node 19 (.node 17 (.leaf [34891,31272955]) (.leaf [24605,26381])) (.node 21 (.leaf [23,20615]) (.node 23 (.leaf [1221185,893513]) (.leaf [779,1023155]))))) (.node 47 (.node 43 (.node 41 (.leaf []) (.leaf [80845,8029])) (.node 45 (.leaf [7,67735]) (.leaf [7585,143855593]))) (.node 51 (.node 49 (.leaf [125419,6355]) (.leaf [5,94829])) (.node 53 (.leaf [113183,5735]) (.node 55 (.leaf [89585,8897]) (.leaf [10619,102753995])))))) (.node 95 (.node 71 (.node 67 (.node 65 (.leaf []) (.leaf [1517,719277965])) (.node 69 (.leaf [627095,1271]) (.leaf [16169,40145]))) (.node 89 (.node 75 (.leaf [35,13547]) (.leaf [])) (.node 91 (.leaf [17917,44485]) (.node 93 (.leaf [53095,20550799]) (.leaf [1,474145]))))) (.node 105 (.node 99 (.node 97 (.leaf [565915,1147]) (.leaf [5453,146165])) (.node 101 (.leaf [174455,6254591]) (.node 103 (.leaf [161,2945]) (.leaf [3515,184667])))) (.node 123 (.node 121 (.leaf []) (.leaf [244237,4467565])) (.node 125 (.leaf [3895,204631]) (.node 127 (.leaf [4921,131905]) (.leaf [115,4123]))))))) (.node 193 (.node 161 (.node 139 (.node 133 (.node 131 (.leaf [5957,108965]) (.leaf [95,4991])) (.node 135 (.leaf [201761,5408105]) (.leaf [4715,169043]))) (.node 155 (.node 153 (.leaf []) (.leaf [133,3565])) (.node 157 (.leaf [4255,152551]) (.node 159 (.leaf [6601,120745]) (.leaf [144115,7571347]))))) (.node 169 (.node 165 (.node 163 (.leaf [437,1085]) (.leaf [1295,501239])) (.node 167 (.leaf [41,19439945]) (.leaf [23202515,47027]))) (.node 187 (.node 185 (.leaf []) (.leaf [37,17543365])) (.node 189 (.leaf [15295,31]) (.node 191 (.leaf [662929,1645945]) (.leaf [1435,555427])))))) (.node 217 (.node 207 (.node 203 (.node 201 (.leaf []) (.leaf [205,3887989])) (.node 205 (.leaf [4640503,235135]) (.leaf [2185,217]))) (.node 211 (.node 209 (.leaf [259,2506195]) (.leaf [3314645,329189])) (.node 213 (.leaf [287,2777135]) (.node 215 (.leaf [185,3508673]) (.leaf [3059,155]))))) (.node 241 (.node 235 (.node 233 (.leaf []) (.leaf [1008805,1081621])) (.node 237 (.leaf [943,845215]) (.node 239 (.leaf [29785,21793]) (.leaf [19,24955])))) (.node 245 (.node 243 (.leaf [33005,24149]) (.leaf [28823,37856735])) (.node 247 (.leaf [665,713]) (.node 251 (.leaf [851,762755]) (.leaf []))))))))

def item03_0 : Item := ([17,29,59,3,11,13],[43,47,53,61,67,71,73,103,5,7,19,23,31,37,41],[87],[31,8911,13135,15295,106855,111343,135415,238855,345247,1046455,1621735,2025343,2098831,3476335,4048207,5551687,9529015,12997615,28146295,30777895,32932711,32973367,33439231,41358991,41734903,41995111,52413343,53612839,57395695,61001647,68281687,99797215,169532335,193433623,249115783,280811887,322517431,328598887,332012935,341635903,355866751,366173767,477034303,555480751,564013015,602402695,604535119,641744095,682853647,763411735,780882655,952634743,980682055,994537615,1240026991,1635119335,1691401831,2205558271,2319532015,2660128135,2673196351,3357169831,3628425535,4005864943,4588322095,4917974887,5220674935,5597505607,6079498327,6258489895,6710230519,7494375271,7635020287,8090697895,8674688119,9485747239,9945911815,10434959815,11654369335,11832309679,12185432407,12938597599,13864802911,13971134695,16171492855,16620979087,17044031167,18061262695,19846856239,20221092703,20309188255,22208040655,22682481295,26413846639,27712635439,30455974855,30757501663,33715208191,35466113191,38004943399,45337199455,45559924183,52249865647,60874671895,81528886015,97735966255,105257239927,135213910951,138655496791,144754438255,155202878911,177483472015,179808350935,180665411815,183444127615,196685207503,197785530079,214880211847,225446034247,228913496287,254059792735,272312983831,289073775655,302246209351,323572330255,368824244215,403640559655,467402882695,470017690135,491069336695,583727400991,714879767023,813402983479,1315189862551,1381783119751,1396139449255,1422465346135,1600060742119,1609012014967,1928866585639,2111573631919,2154270259351,2163655589335,2182489323679,2260563671095,2371717295095,2632304632615,2741953316455,2821368874735,2864762804935,3283670498815,3548604809743,3591876629047,3624342801055,3675549304615,3680086833655,3697628057095,3963288005887,4123842055015,4305903712999,4510906896607,4657943091895,4899334249327,5407627477519,6990740735119,7921724986063,8409305054815,8502116492695,9386531450311,10609493132791,10921856046535,12057979370743,12718548155047,13032251107855,16993826478055,18210324033895,19156026258895,21830343848215,23305232548255,24838955633695,25866993547855,27422776252111,27725434709383,29938003700815,37892996504335,43991780290087,44613317870191,47588432710135,51686200489735,55416933758167,56537480130943,57744161463055,58827831311335,61892851039303,65702339581015,68086298017255,72628294349359,74731837290103,78763269781255,85031220936319,106233998052535,106828306429255,115381646536135,128064643865335,131324260141735,131776432895023,144903603005935,155803519276615,166997385807679,175627090834735,226183429595935,286637303998255,292828088889295,351039215830015,394986102608167,399418697585095,438403819678807,496048644853327,507400875626071,640749843355615,677961220894615,806547178900159,1041823183877455,1057846895958055,1068340602774655,1088485456181935,1134202762132471,1178810392021255,1270968121355623,1290516186281983,1763778488891335,2002525604363095,2215065095857135,3366116033542087,7655366126304799,9226892740591183,10498523569483159,11747534997024055,12585519016236103,15475042877921815,16816080238946695,18019853887918855,20984197048917991,21602010251748535,30537134085359335,44659290446429167,305407459119760207,363309362820950791,617178391264705879,655165557314337895,2860508679261662839,3822054808594884535,3909523746698877055,4448326035005203015,4769408214975503383,4909828330075988455])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item03_0OK : verify item03_0 = true := by
  unfold item03_0
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [17,29,59] [3,11,13] [43,47,53,61,67,71,73,103,5,7,19,23,31,37,41] [87]
      [31] 12478323 l03_0 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [43,47,53,61,67,71,73,103] [5,7,19,23,31,37,41] [17,29,59,3,11,13] [31,8911,13135,15295,106855,111343,135415,238855,345247,1046455,1621735,2025343,2098831,3476335,4048207,5551687,9529015,12997615,28146295,30777895,32932711,32973367,33439231,41358991,41734903,41995111,52413343,53612839,57395695,61001647,68281687,99797215,169532335,193433623,249115783,280811887,322517431,328598887,332012935,341635903,355866751,366173767,477034303,555480751,564013015,602402695,604535119,641744095,682853647,763411735,780882655,952634743,980682055,994537615,1240026991,1635119335,1691401831,2205558271,2319532015,2660128135,2673196351,3357169831,3628425535,4005864943,4588322095,4917974887,5220674935,5597505607,6079498327,6258489895,6710230519,7494375271,7635020287,8090697895,8674688119,9485747239,9945911815,10434959815,11654369335,11832309679,12185432407,12938597599,13864802911,13971134695,16171492855,16620979087,17044031167,18061262695,19846856239,20221092703,20309188255,22208040655,22682481295,26413846639,27712635439,30455974855,30757501663,33715208191,35466113191,38004943399,45337199455,45559924183,52249865647,60874671895,81528886015,97735966255,105257239927,135213910951,138655496791,144754438255,155202878911,177483472015,179808350935,180665411815,183444127615,196685207503,197785530079,214880211847,225446034247,228913496287,254059792735,272312983831,289073775655,302246209351,323572330255,368824244215,403640559655,467402882695,470017690135,491069336695,583727400991,714879767023,813402983479,1315189862551,1381783119751,1396139449255,1422465346135,1600060742119,1609012014967,1928866585639,2111573631919,2154270259351,2163655589335,2182489323679,2260563671095,2371717295095,2632304632615,2741953316455,2821368874735,2864762804935,3283670498815,3548604809743,3591876629047,3624342801055,3675549304615,3680086833655,3697628057095,3963288005887,4123842055015,4305903712999,4510906896607,4657943091895,4899334249327,5407627477519,6990740735119,7921724986063,8409305054815,8502116492695,9386531450311,10609493132791,10921856046535,12057979370743,12718548155047,13032251107855,16993826478055,18210324033895,19156026258895,21830343848215,23305232548255,24838955633695,25866993547855,27422776252111,27725434709383,29938003700815,37892996504335,43991780290087,44613317870191,47588432710135,51686200489735,55416933758167,56537480130943,57744161463055,58827831311335,61892851039303,65702339581015,68086298017255,72628294349359,74731837290103,78763269781255,85031220936319,106233998052535,106828306429255,115381646536135,128064643865335,131324260141735,131776432895023,144903603005935,155803519276615,166997385807679,175627090834735,226183429595935,286637303998255,292828088889295,351039215830015,394986102608167,399418697585095,438403819678807,496048644853327,507400875626071,640749843355615,677961220894615,806547178900159,1041823183877455,1057846895958055,1068340602774655,1088485456181935,1134202762132471,1178810392021255,1270968121355623,1290516186281983,1763778488891335,2002525604363095,2215065095857135,3366116033542087,7655366126304799,9226892740591183,10498523569483159,11747534997024055,12585519016236103,15475042877921815,16816080238946695,18019853887918855,20984197048917991,21602010251748535,30537134085359335,44659290446429167,305407459119760207,363309362820950791,617178391264705879,655165557314337895,2860508679261662839,3822054808594884535,3909523746698877055,4448326035005203015,4769408214975503383,4909828330075988455]
      [3,11,13,17,29] 168097792536811616733835 211495 r03_0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def page03 : List Item := [item03_0]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem page03OK : page03.all verify = true := by
  simp [page03,item03_0OK]

end JuniperDirect

namespace JuniperDirect

def l04_0 : JuniperPair.Tree := (.node 15 (.node 9 (.leaf [39,143]) (.node 13 (.leaf []) (.leaf [1,33]))) (.node 23 (.leaf []) (.node 25 (.leaf [3,11]) (.leaf [13,429]))))
def r04_0 : JuniperPair.Tree := (.node 61 (.node 29 (.node 13 (.node 5 (.node 3 (.leaf [29,13750205,5957,108965]) (.leaf [95,4991,16411535,33263])) (.node 9 (.leaf []) (.node 11 (.leaf [805,589,5365,101751517]) (.leaf [88711,4495,703,923335])))) (.node 21 (.node 17 (.leaf []) (.node 19 (.leaf [63365,6293,24605,26381]) (.leaf [23,20615,7511,72679655]))) (.node 25 (.leaf []) (.node 27 (.leaf [133,3565,468901,1164205]) (.leaf [1015,392863,4255,152551]))))) (.node 45 (.node 37 (.node 33 (.leaf []) (.node 35 (.leaf [437,1085,142709,3825245]) (.leaf [3335,119567,1295,501239]))) (.node 41 (.leaf []) (.node 43 (.leaf [19285,20677,80845,8029]) (.leaf [7,67735,24679,22119895])))) (.node 53 (.node 49 (.leaf []) (.node 51 (.leaf [5,94829,863765,631997]) (.leaf [551,723695,113183,5735]))) (.node 57 (.leaf []) (.node 59 (.leaf [4669,85405,37,17543365]) (.leaf [15295,31,101935,5355343])))))) (.node 97 (.node 81 (.node 73 (.node 69 (.leaf []) (.node 71 (.leaf [3857,103385,16169,40145]) (.leaf [35,13547,123395,4423979]))) (.node 77 (.leaf []) (.node 79 (.leaf [2185,217,713545,765049]) (.leaf [667,597835,259,2506195])))) (.node 89 (.node 85 (.leaf []) (.node 87 (.leaf [23345,17081,185,3508673]) (.leaf [3059,155,20387,26776715]))) (.node 93 (.leaf []) (.node 95 (.leaf [1,474145,172753,3159985]) (.leaf [2755,144739,565915,1147]))))) (.node 113 (.node 105 (.node 101 (.leaf []) (.node 103 (.leaf [161,2945,1073,508757585]) (.leaf [443555,899,3515,184667]))) (.node 109 (.leaf []) (.node 111 (.leaf [145,2750041,29785,21793]) (.leaf [19,24955,3282307,166315])))) (.node 121 (.node 117 (.leaf []) (.node 119 (.leaf [665,713,2344505,232841]) (.leaf [203,1964315,851,762755]))) (.node 125 (.leaf []) (.node 127 (.leaf [12673,31465,4921,131905]) (.leaf [115,4123,37555,14535931])))))))

def item04_0 : Item := ([17,43,59,71,3,11,13],[41,47,53,61,67,73,83,5,7,19,23,29,31,37],[9159],[22043,112955,216611,252155,547883,2091539,3487283,11241995,13517987,13675163,116050019,121415315,130379387,132043787,361946483,441526883,529027715,791982947,1172354435,1345395443,1751105531,1954700195,3213551915,3909078971,4338773291,7848665219,9059676995,11893052819,13532128187,16561519955,19684888307,25134579995,28134183395,37269268379,43943543987,63311847851,73080565355,114836198531,120145376435,146628193835,174281082059,200321834195,213296798435,242692911755,293438806091,426331822715,489258942827,1648307064995,1934255087555,3709272973931,4724156021723,7974548044715,19007436772235,42431235618635,89920519806515,140449298349059,910724311327355,1010833075198955,2274731381438579,5268204376297715,8949458050216835,29925121107375515,34049337962206595,288949120200724235])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item04_0OK : verify item04_0 = true := by
  unfold item04_0
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [17,43,59,71] [3,11,13] [41,47,53,61,67,73,83,5,7,19,23,29,31,37] [9159]
      [29,31] 1313666211 l04_0 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [41,47,53,61,67,73,83] [5,7,19,23,29,31,37] [17,43,59,71,3,11,13] [22043,112955,216611,252155,547883,2091539,3487283,11241995,13517987,13675163,116050019,121415315,130379387,132043787,361946483,441526883,529027715,791982947,1172354435,1345395443,1751105531,1954700195,3213551915,3909078971,4338773291,7848665219,9059676995,11893052819,13532128187,16561519955,19684888307,25134579995,28134183395,37269268379,43943543987,63311847851,73080565355,114836198531,120145376435,146628193835,174281082059,200321834195,213296798435,242692911755,293438806091,426331822715,489258942827,1648307064995,1934255087555,3709272973931,4724156021723,7974548044715,19007436772235,42431235618635,89920519806515,140449298349059,910724311327355,1010833075198955,2274731381438579,5268204376297715,8949458050216835,29925121107375515,34049337962206595,288949120200724235]
      [3,11,13,17] 1286690432253825018455 7291 r04_0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def page04 : List Item := [item04_0]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem page04OK : page04.all verify = true := by
  simp [page04,item04_0OK]

end JuniperDirect

namespace JuniperDirect

def l05_0 : JuniperPair.Tree := (.node 15 (.node 5 (.node 3 (.leaf []) (.leaf [39,143])) (.node 13 (.leaf []) (.leaf [1,33]))) (.node 25 (.node 23 (.leaf []) (.leaf [3,11])) (.node 27 (.leaf [13,429]) (.leaf []))))
def r05_0 : JuniperPair.Tree := (.node 61 (.node 29 (.node 13 (.node 5 (.node 3 (.leaf [29,13750205,5957,108965]) (.leaf [95,4991,16411535,33263])) (.node 9 (.leaf []) (.node 11 (.leaf [805,589,5365,101751517]) (.leaf [88711,4495,703,923335])))) (.node 21 (.node 17 (.leaf []) (.node 19 (.leaf [63365,6293,24605,26381]) (.leaf [23,20615,7511,72679655]))) (.node 25 (.leaf []) (.node 27 (.leaf [133,3565,468901,1164205]) (.leaf [1015,392863,4255,152551]))))) (.node 45 (.node 37 (.node 33 (.leaf []) (.node 35 (.leaf [437,1085,142709,3825245]) (.leaf [3335,119567,1295,501239]))) (.node 41 (.leaf []) (.node 43 (.leaf [19285,20677,80845,8029]) (.leaf [7,67735,24679,22119895])))) (.node 53 (.node 49 (.leaf []) (.node 51 (.leaf [5,94829,863765,631997]) (.leaf [551,723695,113183,5735]))) (.node 57 (.leaf []) (.node 59 (.leaf [4669,85405,37,17543365]) (.leaf [15295,31,101935,5355343])))))) (.node 97 (.node 81 (.node 73 (.node 69 (.leaf []) (.node 71 (.leaf [3857,103385,16169,40145]) (.leaf [35,13547,123395,4423979]))) (.node 77 (.leaf []) (.node 79 (.leaf [2185,217,713545,765049]) (.leaf [667,597835,259,2506195])))) (.node 89 (.node 85 (.leaf []) (.node 87 (.leaf [23345,17081,185,3508673]) (.leaf [3059,155,20387,26776715]))) (.node 93 (.leaf []) (.node 95 (.leaf [1,474145,172753,3159985]) (.leaf [2755,144739,565915,1147]))))) (.node 113 (.node 105 (.node 101 (.leaf []) (.node 103 (.leaf [161,2945,1073,508757585]) (.leaf [443555,899,3515,184667]))) (.node 109 (.leaf []) (.node 111 (.leaf [145,2750041,29785,21793]) (.leaf [19,24955,3282307,166315])))) (.node 121 (.node 117 (.leaf []) (.node 119 (.leaf [665,713,2344505,232841]) (.leaf [203,1964315,851,762755]))) (.node 125 (.leaf []) (.node 127 (.leaf [12673,31465,4921,131905]) (.leaf [115,4123,37555,14535931])))))))

def item05_0 : Item := ([17,53,59,61,3,11,13],[41,43,47,67,71,73,103,5,7,19,23,29,31,37],[9699],[1435,191995,480907,1239907,2947531,5623555,20806195,22370467,24185995,29363755,43641955,56138635,106589563,137111011,174781627,542271667,1242176395,2278915555,2489999323,2885715259,6185790499,8499482491,10834675987,11550942643,11767633507,12623956555,13937137339,17166516115,18940808947,19323797563,25224982027,25756402171,27189594235,29233789291,29898196915,33010367515,48506401747,65960772571,91323465667,97969014955,106008864955,108160037659,134612694595,144154717315,232026852115,670344349339,946180310395,1148739459355,1198116776851,1264784918035,1535551233715,3168019586851,3253938129379,15621819102715,112892066647339,193436466891715,323603643706315,423863359287427,671571276934915,1501175961370915,27262049198349595,35068415915331715,127297313559435859,1268155323054262195])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item05_0OK : verify item05_0 = true := by
  unfold item05_0
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [17,53,59,61] [3,11,13] [41,43,47,67,71,73,103,5,7,19,23,29,31,37] [9699]
      [29,31] 1391117871 l05_0 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [41,43,47,67,71,73,103] [5,7,19,23,29,31,37] [17,53,59,61,3,11,13] [1435,191995,480907,1239907,2947531,5623555,20806195,22370467,24185995,29363755,43641955,56138635,106589563,137111011,174781627,542271667,1242176395,2278915555,2489999323,2885715259,6185790499,8499482491,10834675987,11550942643,11767633507,12623956555,13937137339,17166516115,18940808947,19323797563,25224982027,25756402171,27189594235,29233789291,29898196915,33010367515,48506401747,65960772571,91323465667,97969014955,106008864955,108160037659,134612694595,144154717315,232026852115,670344349339,946180310395,1148739459355,1198116776851,1264784918035,1535551233715,3168019586851,3253938129379,15621819102715,112892066647339,193436466891715,323603643706315,423863359287427,671571276934915,1501175961370915,27262049198349595,35068415915331715,127297313559435859,1268155323054262195]
      [3,11,13,17] 1507836679111517749855 7291 r05_0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def page05 : List Item := [item05_0]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem page05OK : page05.all verify = true := by
  simp [page05,item05_0OK]

end JuniperDirect

namespace JuniperDirect

def l06_0 : JuniperPair.Tree := (.node 15 (.node 5 (.node 3 (.leaf []) (.leaf [39,143])) (.node 13 (.leaf []) (.leaf [1,33]))) (.node 25 (.node 23 (.leaf []) (.leaf [3,11])) (.node 27 (.leaf [13,429]) (.leaf []))))
def r06_0 : JuniperPair.Tree := (.node 61 (.node 31 (.node 13 (.node 7 (.node 3 (.leaf [29,13750205,5957,108965]) (.leaf [95,4991,16411535,33263])) (.node 9 (.leaf []) (.node 11 (.leaf [805,589,5365,101751517]) (.leaf [88711,4495,703,923335])))) (.node 21 (.node 17 (.leaf []) (.node 19 (.leaf [63365,6293,24605,26381]) (.leaf [23,20615,7511,72679655]))) (.node 25 (.leaf []) (.node 27 (.leaf [133,3565,468901,1164205]) (.leaf [1015,392863,4255,152551]))))) (.node 47 (.node 37 (.node 33 (.leaf []) (.node 35 (.leaf [437,1085,142709,3825245]) (.leaf [3335,119567,1295,501239]))) (.node 41 (.leaf []) (.node 43 (.leaf [19285,20677,80845,8029]) (.leaf [7,67735,24679,22119895])))) (.node 55 (.node 49 (.leaf []) (.node 51 (.leaf [5,94829,863765,631997]) (.leaf [551,723695,113183,5735]))) (.node 57 (.leaf []) (.node 59 (.leaf [4669,85405,37,17543365]) (.leaf [15295,31,101935,5355343])))))) (.node 99 (.node 83 (.node 75 (.node 69 (.leaf []) (.node 71 (.leaf [3857,103385,16169,40145]) (.leaf [35,13547,123395,4423979]))) (.node 77 (.leaf []) (.node 79 (.leaf [2185,217,713545,765049]) (.leaf [667,597835,259,2506195])))) (.node 89 (.node 85 (.leaf []) (.node 87 (.leaf [23345,17081,185,3508673]) (.leaf [3059,155,20387,26776715]))) (.node 93 (.leaf []) (.node 95 (.leaf [1,474145,172753,3159985]) (.leaf [2755,144739,565915,1147]))))) (.node 113 (.node 105 (.node 101 (.leaf []) (.node 103 (.leaf [161,2945,1073,508757585]) (.leaf [443555,899,3515,184667]))) (.node 109 (.leaf []) (.node 111 (.leaf [145,2750041,29785,21793]) (.leaf [19,24955,3282307,166315])))) (.node 123 (.node 117 (.leaf []) (.node 119 (.leaf [665,713,2344505,232841]) (.leaf [203,1964315,851,762755]))) (.node 125 (.leaf []) (.node 127 (.leaf [12673,31465,4921,131905]) (.leaf [115,4123,37555,14535931])))))))

def item06_0 : Item := ([17,41,59,79,3,11,13],[43,47,53,61,67,71,73,5,7,19,23,29,31,37],[9717],[14413,133285,931165,1024765,2887069,3814573,7159285,8415133,22197301,27293605,39703405,46667989,54155605,141578317,193113397,246658021,358807981,676987765,860010277,1234772005,1571984701,2065674205,2227165693,2520011173,3511693981,4128820045,4314533965,5036937877,10669847269,19693922845,22380497461,23181116605,24533642389,25271730565,31619136805,31986822085,82035383101,117698697301,156356198509,194302321885,203856313885,326797193605,502123143157,620547415453,780842745445,904929328429,1206058639405,2410641074845,2501968624765,4050414071053,5524781174773,15945382130965,35325592291045,72094999648357,80672156029765,144101755723093,329081511955381,362311040993773,514134486935965,563423438672605,2097280680670861,9349340911845445,33716557322330965,259230580068413485])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item06_0OK : verify item06_0 = true := by
  unfold item06_0
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [17,41,59,79] [3,11,13] [43,47,53,61,67,71,73,5,7,19,23,29,31,37] [9717]
      [29,31] 1393699593 l06_0 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [43,47,53,61,67,71,73] [5,7,19,23,29,31,37] [17,41,59,79,3,11,13] [14413,133285,931165,1024765,2887069,3814573,7159285,8415133,22197301,27293605,39703405,46667989,54155605,141578317,193113397,246658021,358807981,676987765,860010277,1234772005,1571984701,2065674205,2227165693,2520011173,3511693981,4128820045,4314533965,5036937877,10669847269,19693922845,22380497461,23181116605,24533642389,25271730565,31619136805,31986822085,82035383101,117698697301,156356198509,194302321885,203856313885,326797193605,502123143157,620547415453,780842745445,904929328429,1206058639405,2410641074845,2501968624765,4050414071053,5524781174773,15945382130965,35325592291045,72094999648357,80672156029765,144101755723093,329081511955381,362311040993773,514134486935965,563423438672605,2097280680670861,9349340911845445,33716557322330965,259230580068413485]
      [3,11,13,17] 1154353773044645248705 7291 r06_0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def page06 : List Item := [item06_0]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem page06OK : page06.all verify = true := by
  simp [page06,item06_0OK]

end JuniperDirect

namespace JuniperDirect

def l07_0 : JuniperPair.Tree := (.node 15 (.node 5 (.leaf [39,143]) (.node 13 (.leaf []) (.leaf [1,33]))) (.node 25 (.node 23 (.leaf []) (.leaf [3,11])) (.node 29 (.leaf [13,429]) (.leaf []))))
def r07_0 : JuniperPair.Tree := (.node 61 (.node 29 (.node 13 (.node 5 (.node 3 (.leaf [29,13750205,5957,108965]) (.leaf [95,4991,16411535,33263])) (.node 9 (.leaf []) (.node 11 (.leaf [805,589,5365,101751517]) (.leaf [88711,4495,703,923335])))) (.node 21 (.node 17 (.leaf []) (.node 19 (.leaf [63365,6293,24605,26381]) (.leaf [23,20615,7511,72679655]))) (.node 25 (.leaf []) (.node 27 (.leaf [133,3565,468901,1164205]) (.leaf [1015,392863,4255,152551]))))) (.node 45 (.node 37 (.node 33 (.leaf []) (.node 35 (.leaf [437,1085,142709,3825245]) (.leaf [3335,119567,1295,501239]))) (.node 41 (.leaf []) (.node 43 (.leaf [19285,20677,80845,8029]) (.leaf [7,67735,24679,22119895])))) (.node 53 (.node 49 (.leaf []) (.node 51 (.leaf [5,94829,863765,631997]) (.leaf [551,723695,113183,5735]))) (.node 57 (.leaf []) (.node 59 (.leaf [4669,85405,37,17543365]) (.leaf [15295,31,101935,5355343])))))) (.node 97 (.node 81 (.node 73 (.node 69 (.leaf []) (.node 71 (.leaf [3857,103385,16169,40145]) (.leaf [35,13547,123395,4423979]))) (.node 77 (.leaf []) (.node 79 (.leaf [2185,217,713545,765049]) (.leaf [667,597835,259,2506195])))) (.node 89 (.node 85 (.leaf []) (.node 87 (.leaf [23345,17081,185,3508673]) (.leaf [3059,155,20387,26776715]))) (.node 93 (.leaf []) (.node 95 (.leaf [1,474145,172753,3159985]) (.leaf [2755,144739,565915,1147]))))) (.node 113 (.node 105 (.node 101 (.leaf []) (.node 103 (.leaf [161,2945,1073,508757585]) (.leaf [443555,899,3515,184667]))) (.node 109 (.leaf []) (.node 111 (.leaf [145,2750041,29785,21793]) (.leaf [19,24955,3282307,166315])))) (.node 121 (.node 117 (.leaf []) (.node 119 (.leaf [665,713,2344505,232841]) (.leaf [203,1964315,851,762755]))) (.node 125 (.leaf []) (.node 127 (.leaf [12673,31465,4921,131905]) (.leaf [115,4123,37555,14535931])))))))

def item07_0 : Item := ([17,43,59,83,3,11,13],[41,47,53,61,67,71,73,5,7,19,23,29,31,37],[10707],[47,22631,28823,184295,364343,468671,751535,2137367,12983327,22055663,52975895,89940599,112953119,118260695,127583879,148519295,309616871,377691671,1162118015,1198042055,2414970215,2642166239,3283964495,3711480767,5898237599,7908897599,8020638407,10173575303,14167083335,18709273295,23731303055,24066590615,30657785711,32270690615,71513620535,88999868951,149083817183,196026666815,207604779935,478768578359,493568539583,799375463495,874579259327,1018090185335,1149962888735,1480993329935,1952366279807,2273425371119,2840064151127,3862022718911,4850173521191,6821601339455,18513584409455,26006241185615,120143375696183,490221254985455,779053326557135,2810358615276023,4506536273700455,7655560500787895,8914487846178215,19900249505139815,25598597573779055,32148345353850455])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item07_0OK : verify item07_0 = true := by
  unfold item07_0
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [17,43,59,83] [3,11,13] [41,47,53,61,67,71,73,5,7,19,23,29,31,37] [10707]
      [29,31] 1535694303 l07_0 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [41,47,53,61,67,71,73] [5,7,19,23,29,31,37] [17,43,59,83,3,11,13] [47,22631,28823,184295,364343,468671,751535,2137367,12983327,22055663,52975895,89940599,112953119,118260695,127583879,148519295,309616871,377691671,1162118015,1198042055,2414970215,2642166239,3283964495,3711480767,5898237599,7908897599,8020638407,10173575303,14167083335,18709273295,23731303055,24066590615,30657785711,32270690615,71513620535,88999868951,149083817183,196026666815,207604779935,478768578359,493568539583,799375463495,874579259327,1018090185335,1149962888735,1480993329935,1952366279807,2273425371119,2840064151127,3862022718911,4850173521191,6821601339455,18513584409455,26006241185615,120143375696183,490221254985455,779053326557135,2810358615276023,4506536273700455,7655560500787895,8914487846178215,19900249505139815,25598597573779055,32148345353850455]
      [3,11,13,17] 1100662899879778027835 7291 r07_0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def page07 : List Item := [item07_0]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem page07OK : page07.all verify = true := by
  simp [page07,item07_0OK]

end JuniperDirect

namespace JuniperDirect

def l08_0 : JuniperPair.Tree := (.node 17 (.node 9 (.node 5 (.node 3 (.leaf [69]) (.leaf [12903])) (.node 7 (.leaf [33]) (.leaf [51]))) (.node 13 (.node 11 (.leaf [253]) (.leaf [391])) (.node 15 (.leaf [1]) (.leaf [187])))) (.node 25 (.node 21 (.node 19 (.leaf [1173]) (.leaf [759])) (.node 23 (.leaf [561]) (.leaf [3]))) (.node 29 (.node 27 (.leaf [4301]) (.leaf [23])) (.node 31 (.leaf [17]) (.leaf [11])))))
def r08_0 : JuniperPair.Tree := (.node 129 (.node 67 (.node 33 (.node 15 (.node 7 (.node 5 (.leaf []) (.leaf [319865])) (.node 9 (.leaf [74555]) (.node 11 (.leaf [8029]) (.leaf [703])))) (.node 21 (.node 17 (.leaf []) (.node 19 (.leaf [24605]) (.leaf [5735]))) (.node 29 (.leaf []) (.node 31 (.leaf [104377]) (.leaf [9139]))))) (.node 47 (.node 39 (.node 37 (.leaf []) (.leaf [2945])) (.node 41 (.leaf [35]) (.node 43 (.leaf [13]) (.leaf [53599])))) (.node 53 (.node 49 (.leaf []) (.node 51 (.leaf [38285]) (.leaf [455]))) (.node 61 (.leaf []) (.node 63 (.leaf [1]) (.leaf [4123])))))) (.node 99 (.node 77 (.node 71 (.node 69 (.leaf []) (.leaf [65])) (.node 73 (.leaf [267995]) (.node 75 (.leaf [589]) (.leaf [7])))) (.node 87 (.node 81 (.leaf []) (.node 83 (.leaf [5]) (.leaf [20615]))) (.node 93 (.leaf []) (.node 95 (.leaf [7657]) (.leaf [91]))))) (.node 109 (.node 103 (.node 101 (.leaf []) (.leaf [40145])) (.node 105 (.leaf [3515]) (.node 107 (.leaf [63973]) (.leaf [14911])))) (.node 119 (.node 113 (.leaf []) (.node 115 (.leaf [521885]) (.leaf [45695]))) (.node 125 (.leaf []) (.node 127 (.leaf [4921]) (.leaf [1147]))))))) (.node 193 (.node 161 (.node 145 (.node 133 (.node 131 (.leaf [1085]) (.leaf [95])) (.node 141 (.leaf []) (.node 143 (.leaf [1729]) (.leaf [403])))) (.node 153 (.node 149 (.leaf []) (.node 151 (.leaf [14105]) (.leaf [1235]))) (.node 155 (.leaf [133]) (.node 159 (.leaf [31]) (.leaf []))))) (.node 177 (.node 165 (.node 163 (.leaf [2405]) (.leaf [9915815])) (.node 173 (.leaf []) (.node 175 (.leaf [21793]) (.leaf [259])))) (.node 185 (.node 181 (.leaf []) (.node 183 (.leaf [185]) (.leaf [762755]))) (.node 187 (.leaf [283309]) (.node 191 (.leaf [3367]) (.leaf [])))))) (.node 225 (.node 211 (.node 199 (.node 195 (.leaf [108965]) (.leaf [1295])) (.node 205 (.leaf []) (.node 207 (.leaf [481]) (.leaf [1983163])))) (.node 217 (.node 213 (.leaf []) (.node 215 (.leaf [1416545]) (.leaf [16835]))) (.node 219 (.leaf [37]) (.node 221 (.leaf [152551]) (.leaf []))))) (.node 243 (.node 231 (.node 227 (.leaf [8645]) (.leaf [2015])) (.node 237 (.leaf []) (.node 239 (.leaf [217]) (.leaf [19])))) (.node 249 (.node 245 (.leaf []) (.node 247 (.leaf [665]) (.leaf [155]))) (.node 251 (.leaf [2821]) (.node 253 (.leaf [247]) (.leaf []))))))))

def item08_0 : Item := ([29,41,61,71,3,11,17,23],[43,47,53,59,67,73,79,5,7,13,19,31,37],[82533],[7285,2545933,5577565,6101485,23777341,26010829,151340605,154004101,475955605,2080952965,4303214293,19565092837,73529606605,255800547205,3022579342237,43991117446549])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item08_0OK : verify item08_0 = true := by
  unfold item08_0
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [29,41,61,71] [3,11,17,23] [43,47,53,59,67,73,79,5,7,13,19,31,37] [82533]
      [19,31] 66444759777 l08_0 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [43,47,53,59,67,73,79] [5,7,13,19,31,37] [29,41,61,71,3,11,17,23] [7285,2545933,5577565,6101485,23777341,26010829,151340605,154004101,475955605,2080952965,4303214293,19565092837,73529606605,255800547205,3022579342237,43991117446549]
      [3,11,17,23,29] 24212930998167802345 374185 r08_0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def page08 : List Item := [item08_0]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem page08OK : page08.all verify = true := by
  simp [page08,item08_0OK]

end JuniperDirect

namespace JuniperDirect

def l09_0 : JuniperPair.Tree := (.node 17 (.node 9 (.node 5 (.node 3 (.leaf [69]) (.leaf [12903])) (.node 7 (.leaf [33]) (.leaf [51]))) (.node 13 (.node 11 (.leaf [253]) (.leaf [391])) (.node 15 (.leaf [1]) (.leaf [187])))) (.node 25 (.node 21 (.node 19 (.leaf [1173]) (.leaf [759])) (.node 23 (.leaf [561]) (.leaf [3]))) (.node 29 (.node 27 (.leaf [4301]) (.leaf [23])) (.node 31 (.leaf [17]) (.leaf [11])))))
def r09_0 : JuniperPair.Tree := (.node 129 (.node 65 (.node 33 (.node 13 (.node 7 (.node 5 (.leaf []) (.leaf [319865])) (.node 9 (.leaf [74555]) (.node 11 (.leaf [8029]) (.leaf [703])))) (.node 21 (.node 17 (.leaf []) (.node 19 (.leaf [24605]) (.leaf [5735]))) (.node 29 (.leaf []) (.node 31 (.leaf [104377]) (.leaf [9139]))))) (.node 45 (.node 39 (.node 37 (.leaf []) (.leaf [2945])) (.node 41 (.leaf [35]) (.node 43 (.leaf [13]) (.leaf [53599])))) (.node 53 (.node 49 (.leaf []) (.node 51 (.leaf [38285]) (.leaf [455]))) (.node 61 (.leaf []) (.node 63 (.leaf [1]) (.leaf [4123])))))) (.node 97 (.node 77 (.node 71 (.node 69 (.leaf []) (.leaf [65])) (.node 73 (.leaf [267995]) (.node 75 (.leaf [589]) (.leaf [7])))) (.node 85 (.node 81 (.leaf []) (.node 83 (.leaf [5]) (.leaf [20615]))) (.node 93 (.leaf []) (.node 95 (.leaf [7657]) (.leaf [91]))))) (.node 109 (.node 103 (.node 101 (.leaf []) (.leaf [40145])) (.node 105 (.leaf [3515]) (.node 107 (.leaf [63973]) (.leaf [14911])))) (.node 117 (.node 113 (.leaf []) (.node 115 (.leaf [521885]) (.leaf [45695]))) (.node 125 (.leaf []) (.node 127 (.leaf [4921]) (.leaf [1147]))))))) (.node 193 (.node 161 (.node 145 (.node 133 (.node 131 (.leaf [1085]) (.leaf [95])) (.node 141 (.leaf []) (.node 143 (.leaf [1729]) (.leaf [403])))) (.node 153 (.node 149 (.leaf []) (.node 151 (.leaf [14105]) (.leaf [1235]))) (.node 155 (.leaf [133]) (.node 157 (.leaf [31]) (.leaf []))))) (.node 177 (.node 165 (.node 163 (.leaf [2405]) (.leaf [9915815])) (.node 173 (.leaf []) (.node 175 (.leaf [21793]) (.leaf [259])))) (.node 185 (.node 181 (.leaf []) (.node 183 (.leaf [185]) (.leaf [762755]))) (.node 187 (.leaf [283309]) (.node 189 (.leaf [3367]) (.leaf [])))))) (.node 225 (.node 209 (.node 197 (.node 195 (.leaf [108965]) (.leaf [1295])) (.node 205 (.leaf []) (.node 207 (.leaf [481]) (.leaf [1983163])))) (.node 217 (.node 213 (.leaf []) (.node 215 (.leaf [1416545]) (.leaf [16835]))) (.node 219 (.leaf [37]) (.node 221 (.leaf [152551]) (.leaf []))))) (.node 241 (.node 229 (.node 227 (.leaf [8645]) (.leaf [2015])) (.node 237 (.leaf []) (.node 239 (.leaf [217]) (.leaf [19])))) (.node 249 (.node 245 (.leaf []) (.node 247 (.leaf [665]) (.leaf [155]))) (.node 251 (.leaf [2821]) (.node 253 (.leaf [247]) (.leaf []))))))))

def item09_0 : Item := ([29,47,61,71,3,11,17,23],[41,43,53,59,67,73,97,5,7,13,19,31,37],[94611],[14965,2752645,2766229,3632941,27480973,59122189,97263565,107174533,19929934765,939586997845,1874657964205,2711485800373,3237489373573,3332806991605,47118953429821,603170164489165])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item09_0OK : verify item09_0 = true := by
  unfold item09_0
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [29,47,61,71] [3,11,17,23] [41,43,53,59,67,73,97,5,7,13,19,31,37] [94611]
      [19,31] 76168383159 l09_0 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [41,43,53,59,67,73,97] [5,7,13,19,31,37] [29,47,61,71,3,11,17,23] [14965,2752645,2766229,3632941,27480973,59122189,97263565,107174533,19929934765,939586997845,1874657964205,2711485800373,3237489373573,3332806991605,47118953429821,603170164489165]
      [3,11,17,23,29] 25934507562540627505 374185 r09_0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def page09 : List Item := [item09_0]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem page09OK : page09.all verify = true := by
  simp [page09,item09_0OK]

end JuniperDirect

namespace JuniperDirect

def l10_0 : JuniperPair.Tree := (.node 13 (.node 5 (.node 3 (.leaf []) (.leaf [143,319])) (.node 7 (.leaf [33,12441]) (.node 11 (.leaf []) (.leaf [39,87])))) (.node 25 (.node 17 (.leaf [1,377]) (.node 23 (.leaf [429,957]) (.leaf [11,4147]))) (.node 27 (.leaf [13,29]) (.node 31 (.leaf []) (.leaf [3,1131])))))
def r10_0 : JuniperPair.Tree := (.node 67 (.node 33 (.node 15 (.node 7 (.node 3 (.leaf [2261,60605]) (.leaf [])) (.node 9 (.leaf [35,13547]) (.node 11 (.leaf [805,589]) (.leaf [])))) (.node 21 (.node 19 (.leaf [52003,2635]) (.leaf [23,20615])) (.node 27 (.leaf [37145,3689]) (.node 29 (.leaf [1615,84847]) (.leaf [1,474145]))))) (.node 45 (.node 37 (.node 35 (.leaf []) (.leaf [260015,527])) (.node 39 (.leaf [161,2945]) (.node 43 (.leaf []) (.leaf [7,67735])))) (.node 55 (.node 47 (.leaf [11305,12121]) (.node 49 (.leaf []) (.leaf [5,94829]))) (.node 57 (.leaf [323,424235]) (.node 63 (.leaf [7429,18445]) (.leaf [115,4123])))))) (.node 97 (.node 83 (.node 75 (.node 69 (.leaf [95,4991]) (.leaf [17,8060465])) (.node 77 (.leaf [391,350455]) (.node 81 (.leaf [2185,217]) (.leaf [13685,10013])))) (.node 89 (.node 87 (.leaf []) (.leaf [3059,155])) (.node 91 (.leaf [133,3565]) (.node 95 (.leaf []) (.leaf [595,230299]))))) (.node 115 (.node 105 (.node 103 (.leaf [437,1085]) (.leaf [1955,70091])) (.node 111 (.leaf [85,1612093]) (.node 113 (.leaf [19,24955]) (.leaf [])))) (.node 123 (.node 117 (.leaf [119,1151495]) (.node 119 (.leaf [665,713]) (.leaf []))) (.node 125 (.leaf [15295,31]) (.node 127 (.leaf [2737,50065]) (.leaf [])))))))

def item10_0 : Item := ([37,47,67,73,3,11,13,29],[41,43,53,59,61,71,79,5,7,17,19,23,31],[67821,190749],[60605,134261,1445045,1983101,8904749,11525645,12757157,28273805,89416565,106044149,381201149,551008493,706537685,1749527885,2074863821,2426111093,5965599917,6303950285,10435909085,13965426437,16336801445,21112304045,72495489101,116723153093,206276216717,311839113845,489413909789,919040062685,1198863015965,30283977783773,897886944218645,50511360885230285])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item10_0OK : verify item10_0 = true := by
  unfold item10_0
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [37,47,67,73] [3,11,13,29] [41,43,53,59,61,71,79,5,7,17,19,23,31] [67821,190749]
      [23,31] 105816291009 l10_0 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [41,43,53,59,61,71,79] [5,7,17,19,23,31] [37,47,67,73,3,11,13,29] [60605,134261,1445045,1983101,8904749,11525645,12757157,28273805,89416565,106044149,381201149,551008493,706537685,1749527885,2074863821,2426111093,5965599917,6303950285,10435909085,13965426437,16336801445,21112304045,72495489101,116723153093,206276216717,311839113845,489413909789,919040062685,1198863015965,30283977783773,897886944218645,50511360885230285]
      [3,11,13,29] 15203919626454315785 12439 r10_0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def l10_1 : JuniperPair.Tree := (.node 13 (.node 5 (.node 3 (.leaf []) (.leaf [143,319])) (.node 7 (.leaf [33,12441]) (.node 11 (.leaf []) (.leaf [39,87])))) (.node 25 (.node 17 (.leaf [1,377]) (.node 23 (.leaf [429,957]) (.leaf [11,4147]))) (.node 27 (.leaf [13,29]) (.node 31 (.leaf []) (.leaf [3,1131])))))
def r10_1 : JuniperPair.Tree := (.node 67 (.node 33 (.node 15 (.node 7 (.node 3 (.leaf [2261,60605]) (.leaf [])) (.node 9 (.leaf [35,13547]) (.node 11 (.leaf [805,589]) (.leaf [])))) (.node 21 (.node 19 (.leaf [52003,2635]) (.leaf [23,20615])) (.node 27 (.leaf [37145,3689]) (.node 29 (.leaf [1615,84847]) (.leaf [1,474145]))))) (.node 45 (.node 37 (.node 35 (.leaf []) (.leaf [260015,527])) (.node 39 (.leaf [161,2945]) (.node 43 (.leaf []) (.leaf [7,67735])))) (.node 55 (.node 47 (.leaf [11305,12121]) (.node 49 (.leaf []) (.leaf [5,94829]))) (.node 57 (.leaf [323,424235]) (.node 63 (.leaf [7429,18445]) (.leaf [115,4123])))))) (.node 97 (.node 83 (.node 75 (.node 69 (.leaf [95,4991]) (.leaf [17,8060465])) (.node 77 (.leaf [391,350455]) (.node 81 (.leaf [2185,217]) (.leaf [13685,10013])))) (.node 89 (.node 87 (.leaf []) (.leaf [3059,155])) (.node 91 (.leaf [133,3565]) (.node 95 (.leaf []) (.leaf [595,230299]))))) (.node 115 (.node 105 (.node 103 (.leaf [437,1085]) (.leaf [1955,70091])) (.node 111 (.leaf [85,1612093]) (.node 113 (.leaf [19,24955]) (.leaf [])))) (.node 123 (.node 117 (.leaf [119,1151495]) (.node 119 (.leaf [665,713]) (.leaf []))) (.node 125 (.leaf [15295,31]) (.node 127 (.leaf [2737,50065]) (.leaf [])))))))

def item10_1 : Item := ([37,47,67,73,3,11,13,29],[41,43,53,59,61,71,103,5,7,17,19,23,31],[67821,190749],[1829,54653,8023757,16632749,34514165,100523669,118514837,138260093,451382981,497009093,791490605,921182045,1941622445,2705202197,3003783533,3163157501,6563782085,6667148621,7777934069,13606311845,15486335045,21299880365,23650812485,27526168565,94519435157,152183351501,369250903805,406575047165,462752689565,1198242107045,1170662724740765,65856584445300245])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item10_1OK : verify item10_1 = true := by
  unfold item10_1
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [37,47,67,73] [3,11,13,29] [41,43,53,59,61,71,103,5,7,17,19,23,31] [67821,190749]
      [23,31] 105816291009 l10_1 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [41,43,53,59,61,71,103] [5,7,17,19,23,31] [37,47,67,73,3,11,13,29] [1829,54653,8023757,16632749,34514165,100523669,118514837,138260093,451382981,497009093,791490605,921182045,1941622445,2705202197,3003783533,3163157501,6563782085,6667148621,7777934069,13606311845,15486335045,21299880365,23650812485,27526168565,94519435157,152183351501,369250903805,406575047165,462752689565,1198242107045,1170662724740765,65856584445300245]
      [3,11,13,29] 19822831918035373745 12439 r10_1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def page10 : List Item := [item10_0,item10_1]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem page10OK : page10.all verify = true := by
  simp [page10,item10_0OK,item10_1OK]

end JuniperDirect

namespace JuniperDirect

def l11_0 : JuniperPair.Tree := (.node 15 (.node 9 (.node 7 (.leaf [133,17157]) (.leaf [19,2451])) (.node 11 (.leaf []) (.node 13 (.leaf [7,903]) (.leaf [1,129])))) (.node 23 (.node 17 (.leaf []) (.node 19 (.leaf [21,301]) (.leaf []))) (.node 27 (.leaf [3,43]) (.node 29 (.leaf [399,5719]) (.leaf [57,817])))))
def r11_0 : JuniperPair.Tree := (.node 31 (.node 17 (.node 7 (.node 3 (.leaf [221,16445,29,623645]) (.node 5 (.leaf []) (.leaf [65,55913,2465,7337]))) (.node 13 (.node 11 (.leaf []) (.leaf [2431,1495,319,56695])) (.node 15 (.leaf []) (.leaf [715,5083,27115,667])))) (.node 23 (.node 19 (.leaf []) (.node 21 (.leaf [143,25415,5423,3335]) (.leaf []))) (.node 27 (.node 25 (.leaf [12155,299,1595,11339]) (.leaf [13,279565,493,36685])) (.node 29 (.leaf []) (.leaf [1105,3289,145,124729]))))) (.node 47 (.node 39 (.node 35 (.leaf []) (.node 37 (.leaf [935,23,20735,147407]) (.leaf []))) (.node 43 (.node 41 (.leaf [11,1955,70499,43355]) (.leaf [85,253,1885,1621477])) (.node 45 (.leaf []) (.leaf [1,21505,6409,476905])))) (.node 55 (.node 51 (.node 49 (.leaf []) (.leaf [5,4301,32045,95381])) (.node 53 (.leaf []) (.leaf [17,1265,377,8107385]))) (.node 61 (.node 59 (.leaf []) (.leaf [55,391,352495,8671])) (.node 63 (.leaf []) (.leaf [187,115,4147,737035]))))))

def item11_0 : Item := ([59,67,71,79,3,7,19,43],[31,37,41,47,53,61,73,5,11,13,17,23,29],[129],[114985,3212065,14061073,91815769,541898929,597491401,646551505,1727513905,1923855505,2417899273,3538482937,5946962593,24065880289,208090315345,10817686412665,111915205095265])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item11_0OK : verify item11_0 = true := by
  unfold item11_0
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [59,67,71,79] [3,7,19,43] [31,37,41,47,53,61,73,5,11,13,17,23,29] [129]
      [29,31] 380411472189 l11_0 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [31,37,41,47,53,61,73] [5,11,13,17,23,29] [59,67,71,79,3,7,19,43] [114985,3212065,14061073,91815769,541898929,597491401,646551505,1727513905,1923855505,2417899273,3538482937,5946962593,24065880289,208090315345,10817686412665,111915205095265]
      [3,7,19] 4229163685344969085 397 r11_0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def l11_1 : JuniperPair.Tree := (.node 31 (.node 17 (.node 7 (.leaf [221,493]) (.leaf [51,19227])) (.node 27 (.leaf []) (.node 29 (.leaf [39,87]) (.leaf [1,377])))) (.node 45 (.node 43 (.leaf []) (.leaf [663,1479])) (.node 49 (.leaf [17,6409]) (.node 55 (.leaf [13,29]) (.leaf [3,1131])))))
def r11_1 : JuniperPair.Tree := (.node 65 (.node 29 (.node 15 (.node 7 (.node 5 (.leaf [23,20615]) (.leaf [209,274505])) (.node 9 (.leaf []) (.node 11 (.leaf [805,589]) (.leaf [])))) (.node 23 (.node 17 (.leaf [7315,7843]) (.node 21 (.leaf [5,94829]) (.leaf []))) (.node 25 (.leaf [24035,2387]) (.node 27 (.leaf []) (.leaf [7,67735]))))) (.node 47 (.node 39 (.node 33 (.leaf [33649,1705]) (.node 35 (.leaf [168245,341]) (.leaf []))) (.node 43 (.leaf [35,13547]) (.node 45 (.leaf [4807,11935]) (.leaf [1,474145])))) (.node 57 (.node 51 (.leaf []) (.node 53 (.leaf [1463,39215]) (.leaf [161,2945]))) (.node 61 (.leaf [1045,54901]) (.node 63 (.leaf []) (.leaf [115,4123])))))) (.node 97 (.node 81 (.node 73 (.node 67 (.leaf []) (.node 69 (.leaf [95,4991]) (.leaf [1265,45353]))) (.node 77 (.leaf [133,3565]) (.node 79 (.leaf []) (.leaf [1771,32395])))) (.node 91 (.node 83 (.leaf [437,1085]) (.node 87 (.leaf []) (.leaf [11,5215595]))) (.node 93 (.leaf [15295,31]) (.node 95 (.leaf [385,149017]) (.leaf []))))) (.node 115 (.node 105 (.node 101 (.leaf [77,745085]) (.node 103 (.leaf []) (.leaf [3059,155]))) (.node 107 (.leaf []) (.node 109 (.leaf [55,1043119]) (.leaf [2185,217])))) (.node 121 (.node 117 (.leaf [8855,6479]) (.node 119 (.leaf [665,713]) (.leaf []))) (.node 123 (.leaf [253,226765]) (.node 127 (.leaf []) (.leaf [19,24955])))))))

def item11_1 : Item := ([37,41,43,47,61,3,13,17,29],[53,59,67,71,79,83,5,7,11,19,23,31],[621999859],[7049,322553,6852065,9563345,67775393,222093641,727512185,7278827345])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item11_1OK : verify item11_1 = true := by
  unfold item11_1
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [37,41,43,47,61] [3,13,17,29] [53,59,67,71,79,83,5,7,11,19,23,31] [621999859]
      [19,23,31] 3595781184879 l11_1 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [53,59,67,71,79,83] [5,7,11,19,23,31] [37,41,43,47,61,3,13,17,29] [7049,322553,6852065,9563345,67775393,222093641,727512185,7278827345]
      [3,13,17,29] 508709767786366685 19225 r11_1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def page11 : List Item := [item11_0,item11_1]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem page11OK : page11.all verify = true := by
  simp [page11,item11_0OK,item11_1OK]

end JuniperDirect

namespace JuniperDirect

def l12_0 : JuniperPair.Tree := (.node 37 (.node 21 (.node 9 (.node 3 (.leaf [69]) (.leaf [247])) (.node 13 (.leaf []) (.node 15 (.leaf [897]) (.leaf [19])))) (.node 25 (.node 23 (.leaf [5681]) (.leaf [3])) (.node 27 (.leaf [437]) (.node 29 (.leaf [39]) (.leaf []))))) (.node 49 (.node 41 (.node 39 (.leaf [1]) (.leaf [17043])) (.node 43 (.leaf [13]) (.node 45 (.leaf [1311]) (.leaf [])))) (.node 57 (.node 51 (.leaf [741]) (.leaf [23])) (.node 61 (.leaf []) (.node 63 (.leaf [57]) (.leaf [299]))))))
def r12_0 : JuniperPair.Tree := (.node 61 (.node 31 (.node 15 (.node 7 (.node 5 (.leaf []) (.leaf [2233,268345])) (.node 13 (.leaf [1595,7667]) (.leaf [2465,41]))) (.node 21 (.node 17 (.leaf [3451,1435]) (.leaf [])) (.node 23 (.leaf [1,101065]) (.node 29 (.leaf [35,141491]) (.leaf [6545,91553]))))) (.node 45 (.node 35 (.node 33 (.leaf [187,65395]) (.leaf [493,205])) (.node 41 (.leaf [17255,287]) (.node 43 (.leaf [11165,53669]) (.leaf [319,38335])))) (.node 51 (.node 49 (.leaf []) (.leaf [1309,457765])) (.node 57 (.leaf [935,13079]) (.node 59 (.leaf [5,20213]) (.leaf [7,707455])))))) (.node 93 (.node 77 (.node 67 (.node 65 (.leaf []) (.leaf [29,3485])) (.node 73 (.leaf [1015,4879]) (.node 75 (.leaf [189805,3157]) (.leaf [5423,2255])))) (.node 83 (.node 81 (.leaf []) (.leaf [77,7782005])) (.node 89 (.leaf [55,222343]) (.node 91 (.leaf [85,1189]) (.leaf [119,41615]))))) (.node 113 (.node 103 (.node 101 (.leaf []) (.leaf [37961,15785])) (.node 109 (.leaf [27115,451]) (.node 111 (.leaf [145,697]) (.leaf [203,24395])))) (.node 119 (.node 117 (.leaf []) (.leaf [17,5945])) (.node 125 (.leaf [595,8323]) (.node 127 (.leaf [385,1556401]) (.leaf [11,1111715])))))))

def item12_0 : Item := ([31,37,47,59,71,3,13,19,23],[43,53,61,67,73,79,5,7,11,17,29,41],[],[5729791,1462692343])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item12_0OK : verify item12_0 = true := by
  unfold item12_0
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [31,37,47,59,71] [3,13,19,23] [43,53,61,67,73,79,5,7,11,17,29,41] []
      [11,17,29] 3848732083443 l12_0 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [43,53,61,67,73,79] [5,7,11,17,29,41] [31,37,47,59,71,3,13,19,23] [5729791,1462692343]
      [13,19,23,31] 418013607803823955 176109 r12_0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def l12_1 : JuniperPair.Tree := (.node 35 (.node 19 (.node 11 (.node 3 (.leaf [69]) (.node 7 (.leaf []) (.leaf [19]))) (.node 13 (.leaf [39]) (.node 15 (.leaf [5681]) (.leaf [])))) (.node 25 (.node 21 (.leaf [1311]) (.node 23 (.leaf [1]) (.leaf []))) (.node 27 (.leaf [741]) (.node 31 (.leaf []) (.leaf [299]))))) (.node 49 (.node 41 (.node 37 (.leaf [247]) (.node 39 (.leaf [897]) (.leaf []))) (.node 43 (.leaf [437]) (.node 47 (.leaf []) (.leaf [3])))) (.node 59 (.node 51 (.leaf [13]) (.node 55 (.leaf []) (.leaf [17043]))) (.node 61 (.leaf [23]) (.node 63 (.leaf [57]) (.leaf []))))))
def r12_1 : JuniperPair.Tree := (.node 65 (.node 33 (.node 17 (.node 9 (.node 5 (.node 3 (.leaf [29]) (.leaf [202895])) (.node 7 (.leaf [3689]) (.leaf [1595]))) (.node 13 (.node 11 (.leaf [5797]) (.leaf [1015])) (.node 15 (.leaf [2233]) (.leaf [2635])))) (.node 25 (.node 21 (.node 19 (.leaf [1085]) (.leaf [5423])) (.node 23 (.leaf [2465]) (.leaf [2387]))) (.node 29 (.node 27 (.leaf [189805]) (.leaf [31])) (.node 31 (.leaf [1705]) (.leaf [3451]))))) (.node 49 (.node 41 (.node 37 (.node 35 (.leaf [77]) (.leaf [76415])) (.node 39 (.leaf [168113]) (.leaf [35]))) (.node 45 (.node 43 (.leaf [106981]) (.leaf [55])) (.node 47 (.leaf [1]) (.leaf [5883955])))) (.node 57 (.node 53 (.node 51 (.leaf [49445]) (.leaf [119])) (.node 55 (.leaf [6545]) (.leaf [899]))) (.node 61 (.node 59 (.leaf [85]) (.leaf [69223])) (.node 63 (.leaf [31465]) (.leaf [187])))))) (.node 97 (.node 81 (.node 73 (.node 69 (.node 67 (.leaf [341]) (.leaf [17255])) (.node 71 (.leaf [37961]) (.leaf [155]))) (.node 77 (.node 75 (.leaf [493]) (.leaf [11935])) (.node 79 (.leaf [217]) (.leaf [27115])))) (.node 89 (.node 85 (.node 83 (.leaf [11165]) (.leaf [527])) (.node 87 (.leaf [28985]) (.leaf [203]))) (.node 93 (.node 91 (.leaf [18445]) (.leaf [319])) (.node 95 (.leaf [145]) (.leaf [40579]))))) (.node 113 (.node 105 (.node 101 (.node 99 (.leaf [6293]) (.leaf [935])) (.node 103 (.leaf [17]) (.leaf [346115]))) (.node 109 (.node 107 (.leaf [1309]) (.leaf [4495])) (.node 111 (.leaf [9889]) (.leaf [595])))) (.node 121 (.node 117 (.node 115 (.leaf [5]) (.leaf [1176791])) (.node 119 (.leaf [534905]) (.leaf [11]))) (.node 125 (.node 123 (.leaf [840565]) (.leaf [7])) (.node 127 (.leaf [385]) (.leaf [15283])))))))

def item12_1 : Item := ([37,41,43,59,61,3,13,19,23],[47,53,67,71,73,101,5,7,11,17,29,31],[1057103],[137005,696493,32233645,66226357813])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item12_1OK : verify item12_1 = true := by
  unfold item12_1
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [37,41,43,59,61] [3,13,19,23] [47,53,67,71,73,101,5,7,11,17,29,31] [1057103]
      [17,29,31] 4001123226867 l12_1 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [47,53,67,71,73,101] [5,7,11,17,29,31] [37,41,43,59,61,3,13,19,23] [137005,696493,32233645,66226357813]
      [3,13,19,23] 514067863856482705 17041 r12_1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def page12 : List Item := [item12_0,item12_1]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem page12OK : page12.all verify = true := by
  simp [page12,item12_0OK,item12_1OK]

end JuniperDirect

namespace JuniperDirect

def l13_0 : JuniperPair.Tree := (.node 41 (.node 9 (.node 3 (.leaf [221,69]) (.node 7 (.leaf []) (.leaf [3,5083]))) (.node 29 (.node 27 (.leaf []) (.leaf [39,391])) (.node 31 (.leaf [17,897]) (.leaf [])))) (.node 49 (.node 43 (.leaf [13,1173]) (.node 47 (.leaf []) (.leaf [51,299]))) (.node 53 (.node 51 (.leaf []) (.leaf [663,23])) (.node 55 (.leaf [1,15249]) (.leaf [])))))
def r13_0 : JuniperPair.Tree := (.node 65 (.node 33 (.node 17 (.node 9 (.node 5 (.node 3 (.leaf [133]) (.leaf [95])) (.node 7 (.leaf [2233]) (.leaf [1595]))) (.node 13 (.node 11 (.leaf [248501]) (.leaf [8697535])) (.node 15 (.leaf [41]) (.leaf [1435])))) (.node 25 (.node 21 (.node 19 (.leaf [6061]) (.leaf [212135])) (.node 23 (.leaf [1]) (.leaf [35]))) (.node 29 (.node 27 (.leaf [5453]) (.leaf [3895])) (.node 31 (.leaf [91553]) (.leaf [65395]))))) (.node 49 (.node 41 (.node 37 (.node 35 (.leaf [457765]) (.leaf [13079])) (.node 39 (.leaf [27265]) (.leaf [779]))) (.node 45 (.node 43 (.leaf [5]) (.leaf [7])) (.node 47 (.leaf [30305]) (.leaf [42427])))) (.node 57 (.node 53 (.node 51 (.leaf [205]) (.leaf [287])) (.node 55 (.leaf [1242505]) (.leaf [1739507]))) (.node 61 (.node 59 (.leaf [11165]) (.leaf [319])) (.node 63 (.leaf [665]) (.leaf [19])))))) (.node 97 (.node 81 (.node 73 (.node 69 (.node 67 (.leaf [29]) (.leaf [1015])) (.node 71 (.leaf [209]) (.leaf [7315]))) (.node 77 (.node 75 (.leaf [3157]) (.leaf [2255])) (.node 79 (.leaf [158137]) (.leaf [112955])))) (.node 89 (.node 85 (.node 83 (.leaf [77]) (.leaf [55])) (.node 87 (.leaf [3857]) (.leaf [2755]))) (.node 93 (.node 91 (.leaf [1189]) (.leaf [41615])) (.node 95 (.leaf [8569]) (.leaf [299915]))))) (.node 113 (.node 105 (.node 101 (.node 99 (.leaf [42845]) (.leaf [59983])) (.node 103 (.leaf [5945]) (.leaf [8323]))) (.node 109 (.node 107 (.leaf [19285]) (.leaf [551])) (.node 111 (.leaf [385]) (.leaf [11])))) (.node 121 (.node 117 (.node 115 (.leaf [790685]) (.leaf [22591])) (.node 119 (.leaf [15785]) (.leaf [451]))) (.node 125 (.node 123 (.leaf [1045]) (.leaf [1463])) (.node 127 (.leaf [145]) (.leaf [203])))))))

def item13_0 : Item := ([31,37,61,71,73,3,13,17,23],[43,47,53,59,67,79,5,7,11,19,29,41],[629],[29309,152693,1789445,31466885,493996085,2015973773,126106570205,1737066145661])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item13_0OK : verify item13_0 = true := by
  unfold item13_0
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [31,37,61,71,73] [3,13,17,23] [43,47,53,59,67,79,5,7,11,19,29,41] [629]
      [11,19,29] 5529881516289 l13_0 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [43,47,53,59,67,79] [5,7,11,19,29,41] [31,37,61,71,73,3,13,17,23] [29309,152693,1789445,31466885,493996085,2015973773,126106570205,1737066145661]
      [13,17,23,31] 290932523406032585 157571 r13_0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def l13_1 : JuniperPair.Tree := (.node 41 (.node 9 (.node 3 (.leaf [221,69]) (.node 7 (.leaf []) (.leaf [3,5083]))) (.node 29 (.node 27 (.leaf []) (.leaf [39,391])) (.node 31 (.leaf [17,897]) (.leaf [])))) (.node 49 (.node 43 (.leaf [13,1173]) (.node 47 (.leaf []) (.leaf [51,299]))) (.node 53 (.node 51 (.leaf []) (.leaf [663,23])) (.node 55 (.leaf [1,15249]) (.leaf [])))))
def r13_1 : JuniperPair.Tree := (.node 65 (.node 33 (.node 17 (.node 9 (.node 5 (.node 3 (.leaf [133]) (.leaf [95])) (.node 7 (.leaf [2233]) (.leaf [1595]))) (.node 13 (.node 11 (.leaf [248501]) (.leaf [8697535])) (.node 15 (.leaf [41]) (.leaf [1435])))) (.node 25 (.node 21 (.node 19 (.leaf [6061]) (.leaf [212135])) (.node 23 (.leaf [1]) (.leaf [35]))) (.node 29 (.node 27 (.leaf [5453]) (.leaf [3895])) (.node 31 (.leaf [91553]) (.leaf [65395]))))) (.node 49 (.node 41 (.node 37 (.node 35 (.leaf [457765]) (.leaf [13079])) (.node 39 (.leaf [27265]) (.leaf [779]))) (.node 45 (.node 43 (.leaf [5]) (.leaf [7])) (.node 47 (.leaf [30305]) (.leaf [42427])))) (.node 57 (.node 53 (.node 51 (.leaf [205]) (.leaf [287])) (.node 55 (.leaf [1242505]) (.leaf [1739507]))) (.node 61 (.node 59 (.leaf [11165]) (.leaf [319])) (.node 63 (.leaf [665]) (.leaf [19])))))) (.node 97 (.node 81 (.node 73 (.node 69 (.node 67 (.leaf [29]) (.leaf [1015])) (.node 71 (.leaf [209]) (.leaf [7315]))) (.node 77 (.node 75 (.leaf [3157]) (.leaf [2255])) (.node 79 (.leaf [158137]) (.leaf [112955])))) (.node 89 (.node 85 (.node 83 (.leaf [77]) (.leaf [55])) (.node 87 (.leaf [3857]) (.leaf [2755]))) (.node 93 (.node 91 (.leaf [1189]) (.leaf [41615])) (.node 95 (.leaf [8569]) (.leaf [299915]))))) (.node 113 (.node 105 (.node 101 (.node 99 (.leaf [42845]) (.leaf [59983])) (.node 103 (.leaf [5945]) (.leaf [8323]))) (.node 109 (.node 107 (.leaf [19285]) (.leaf [551])) (.node 111 (.leaf [385]) (.leaf [11])))) (.node 121 (.node 117 (.node 115 (.leaf [790685]) (.leaf [22591])) (.node 119 (.leaf [15785]) (.leaf [451]))) (.node 125 (.node 123 (.leaf [1045]) (.leaf [1463])) (.node 127 (.leaf [145]) (.leaf [203])))))))

def item13_1 : Item := ([31,37,61,71,73,3,13,17,23],[43,47,53,59,67,83,5,7,11,19,29,41],[629],[30793,33060145,519008545,1825018861897])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item13_1OK : verify item13_1 = true := by
  unfold item13_1
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [31,37,61,71,73] [3,13,17,23] [43,47,53,59,67,83,5,7,11,19,29,41] [629]
      [11,19,29] 5529881516289 l13_1 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [43,47,53,59,67,83] [5,7,11,19,29,41] [31,37,61,71,73,3,13,17,23] [30793,33060145,519008545,1825018861897]
      [13,17,23,31] 305663284084819045 157571 r13_1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def l13_2 : JuniperPair.Tree := (.node 41 (.node 9 (.node 3 (.leaf [221,69]) (.node 7 (.leaf []) (.leaf [3,5083]))) (.node 29 (.node 27 (.leaf []) (.leaf [39,391])) (.node 31 (.leaf [17,897]) (.leaf [])))) (.node 49 (.node 43 (.leaf [13,1173]) (.node 47 (.leaf []) (.leaf [51,299]))) (.node 53 (.node 51 (.leaf []) (.leaf [663,23])) (.node 55 (.leaf [1,15249]) (.leaf [])))))
def r13_2 : JuniperPair.Tree := (.node 65 (.node 33 (.node 17 (.node 9 (.node 5 (.node 3 (.leaf [133]) (.leaf [95])) (.node 7 (.leaf [2233]) (.leaf [1595]))) (.node 13 (.node 11 (.leaf [248501]) (.leaf [8697535])) (.node 15 (.leaf [41]) (.leaf [1435])))) (.node 25 (.node 21 (.node 19 (.leaf [6061]) (.leaf [212135])) (.node 23 (.leaf [1]) (.leaf [35]))) (.node 29 (.node 27 (.leaf [5453]) (.leaf [3895])) (.node 31 (.leaf [91553]) (.leaf [65395]))))) (.node 49 (.node 41 (.node 37 (.node 35 (.leaf [457765]) (.leaf [13079])) (.node 39 (.leaf [27265]) (.leaf [779]))) (.node 45 (.node 43 (.leaf [5]) (.leaf [7])) (.node 47 (.leaf [30305]) (.leaf [42427])))) (.node 57 (.node 53 (.node 51 (.leaf [205]) (.leaf [287])) (.node 55 (.leaf [1242505]) (.leaf [1739507]))) (.node 61 (.node 59 (.leaf [11165]) (.leaf [319])) (.node 63 (.leaf [665]) (.leaf [19])))))) (.node 97 (.node 81 (.node 73 (.node 69 (.node 67 (.leaf [29]) (.leaf [1015])) (.node 71 (.leaf [209]) (.leaf [7315]))) (.node 77 (.node 75 (.leaf [3157]) (.leaf [2255])) (.node 79 (.leaf [158137]) (.leaf [112955])))) (.node 89 (.node 85 (.node 83 (.leaf [77]) (.leaf [55])) (.node 87 (.leaf [3857]) (.leaf [2755]))) (.node 93 (.node 91 (.leaf [1189]) (.leaf [41615])) (.node 95 (.leaf [8569]) (.leaf [299915]))))) (.node 113 (.node 105 (.node 101 (.node 99 (.leaf [42845]) (.leaf [59983])) (.node 103 (.leaf [5945]) (.leaf [8323]))) (.node 109 (.node 107 (.leaf [19285]) (.leaf [551])) (.node 111 (.leaf [385]) (.leaf [11])))) (.node 121 (.node 117 (.node 115 (.leaf [790685]) (.leaf [22591])) (.node 119 (.leaf [15785]) (.leaf [451]))) (.node 125 (.node 123 (.leaf [1045]) (.leaf [1463])) (.node 127 (.leaf [145]) (.leaf [203])))))))

def item13_2 : Item := ([31,37,61,71,73,3,13,17,23],[43,47,53,59,67,89,5,7,11,19,29,41],[629],[33019,35450035,286566835,556527235,1198181971,4544483251,5801512915,1956947936251])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item13_2OK : verify item13_2 = true := by
  unfold item13_2
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [31,37,61,71,73] [3,13,17,23] [43,47,53,59,67,89,5,7,11,19,29,41] [629]
      [11,19,29] 5529881516289 l13_2 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [43,47,53,59,67,89] [5,7,11,19,29,41] [31,37,61,71,73,3,13,17,23] [33019,35450035,286566835,556527235,1198181971,4544483251,5801512915,1956947936251]
      [13,17,23,31] 327759425102998735 157571 r13_2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def page13 : List Item := [item13_0,item13_1,item13_2]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem page13OK : page13.all verify = true := by
  simp [page13,item13_0OK,item13_1OK,item13_2OK]

end JuniperDirect

namespace JuniperDirect

def l14_0 : JuniperPair.Tree := (.node 39 (.node 23 (.node 11 (.node 7 (.leaf [221]) (.leaf [19])) (.node 13 (.leaf [39]) (.node 17 (.leaf [969]) (.leaf [741])))) (.node 33 (.node 27 (.leaf [51]) (.node 29 (.leaf [4199]) (.leaf [1]))) (.node 35 (.leaf []) (.node 37 (.leaf [247]) (.leaf [17]))))) (.node 51 (.node 43 (.node 41 (.leaf []) (.leaf [12597])) (.node 47 (.leaf []) (.node 49 (.leaf [3]) (.leaf [])))) (.node 57 (.node 53 (.leaf [663]) (.node 55 (.leaf [57]) (.leaf []))) (.node 59 (.leaf [13]) (.node 63 (.leaf []) (.leaf [323]))))))
def r14_0 : JuniperPair.Tree := (.node 65 (.node 33 (.node 17 (.node 9 (.node 5 (.node 3 (.leaf [29]) (.leaf [4991])) (.node 7 (.leaf [274505]) (.leaf [1595]))) (.node 13 (.node 11 (.leaf [3565]) (.leaf [1015])) (.node 15 (.leaf [2233]) (.leaf [7843])))) (.node 25 (.node 21 (.node 19 (.leaf [1085]) (.leaf [3335])) (.node 23 (.leaf [7337]) (.leaf [2387]))) (.node 29 (.node 27 (.leaf [4669]) (.leaf [31])) (.node 31 (.leaf [1705]) (.leaf [256795]))))) (.node 49 (.node 41 (.node 37 (.node 35 (.leaf [341]) (.leaf [51359])) (.node 39 (.leaf [23345]) (.leaf [155]))) (.node 45 (.node 43 (.leaf [36685]) (.leaf [11935])) (.node 47 (.leaf [217]) (.leaf [667])))) (.node 57 (.node 53 (.node 51 (.leaf [11165]) (.leaf [39215])) (.node 55 (.leaf [713]) (.leaf [203]))) (.node 61 (.node 59 (.leaf [54901]) (.leaf [319])) (.node 63 (.leaf [145]) (.leaf [24955])))))) (.node 97 (.node 81 (.node 73 (.node 69 (.node 67 (.leaf [6293]) (.leaf [23])) (.node 71 (.leaf [1265]) (.leaf [346115]))) (.node 77 (.node 75 (.leaf [805]) (.leaf [4495])) (.node 79 (.leaf [9889]) (.leaf [1771])))) (.node 89 (.node 85 (.node 83 (.leaf [5]) (.leaf [723695])) (.node 87 (.leaf [1592129]) (.leaf [11]))) (.node 93 (.node 91 (.leaf [20677]) (.leaf [7])) (.node 95 (.leaf [385]) (.leaf [1137235]))))) (.node 113 (.node 105 (.node 101 (.node 99 (.leaf [77]) (.leaf [227447])) (.node 103 (.leaf [103385]) (.leaf [35]))) (.node 109 (.node 107 (.leaf [7960645]) (.leaf [55])) (.node 111 (.leaf [1]) (.leaf [144739])))) (.node 121 (.node 117 (.node 115 (.leaf [49445]) (.leaf [8855])) (.node 119 (.leaf [161]) (.leaf [899]))) (.node 125 (.node 123 (.leaf [253]) (.leaf [69223])) (.node 127 (.leaf [31465]) (.leaf [115])))))))

def item14_0 : Item := ([41,43,61,67,73,3,13,17,19],[37,47,53,59,71,83,5,7,11,23,29,31],[],[])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item14_0OK : verify item14_0 = true := by
  unfold item14_0
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [41,43,61,67,73] [3,13,17,19] [37,47,53,59,71,83,5,7,11,23,29,31] []
      [23,29,31] 6625931465361 l14_0 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [37,47,53,59,71,83] [5,7,11,23,29,31] [41,43,61,67,73,3,13,17,19] []
      [3,13,17,19] 255101000320525205 12595 r14_0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def l14_1 : JuniperPair.Tree := (.node 39 (.node 23 (.node 11 (.node 7 (.leaf [221]) (.leaf [19])) (.node 13 (.leaf [39]) (.node 17 (.leaf [969]) (.leaf [741])))) (.node 33 (.node 27 (.leaf [51]) (.node 29 (.leaf [4199]) (.leaf [1]))) (.node 35 (.leaf []) (.node 37 (.leaf [247]) (.leaf [17]))))) (.node 51 (.node 43 (.node 41 (.leaf []) (.leaf [12597])) (.node 47 (.leaf []) (.node 49 (.leaf [3]) (.leaf [])))) (.node 57 (.node 53 (.leaf [663]) (.node 55 (.leaf [57]) (.leaf []))) (.node 59 (.leaf [13]) (.node 63 (.leaf []) (.leaf [323]))))))
def r14_1 : JuniperPair.Tree := (.node 65 (.node 33 (.node 17 (.node 9 (.node 5 (.node 3 (.leaf [29]) (.leaf [4991])) (.node 7 (.leaf [274505]) (.leaf [1595]))) (.node 13 (.node 11 (.leaf [3565]) (.leaf [1015])) (.node 15 (.leaf [2233]) (.leaf [7843])))) (.node 25 (.node 21 (.node 19 (.leaf [1085]) (.leaf [3335])) (.node 23 (.leaf [7337]) (.leaf [2387]))) (.node 29 (.node 27 (.leaf [4669]) (.leaf [31])) (.node 31 (.leaf [1705]) (.leaf [256795]))))) (.node 49 (.node 41 (.node 37 (.node 35 (.leaf [341]) (.leaf [51359])) (.node 39 (.leaf [23345]) (.leaf [155]))) (.node 45 (.node 43 (.leaf [36685]) (.leaf [11935])) (.node 47 (.leaf [217]) (.leaf [667])))) (.node 57 (.node 53 (.node 51 (.leaf [11165]) (.leaf [39215])) (.node 55 (.leaf [713]) (.leaf [203]))) (.node 61 (.node 59 (.leaf [54901]) (.leaf [319])) (.node 63 (.leaf [145]) (.leaf [24955])))))) (.node 97 (.node 81 (.node 73 (.node 69 (.node 67 (.leaf [6293]) (.leaf [23])) (.node 71 (.leaf [1265]) (.leaf [346115]))) (.node 77 (.node 75 (.leaf [805]) (.leaf [4495])) (.node 79 (.leaf [9889]) (.leaf [1771])))) (.node 89 (.node 85 (.node 83 (.leaf [5]) (.leaf [723695])) (.node 87 (.leaf [1592129]) (.leaf [11]))) (.node 93 (.node 91 (.leaf [20677]) (.leaf [7])) (.node 95 (.leaf [385]) (.leaf [1137235]))))) (.node 113 (.node 105 (.node 101 (.node 99 (.leaf [77]) (.leaf [227447])) (.node 103 (.leaf [103385]) (.leaf [35]))) (.node 109 (.node 107 (.leaf [7960645]) (.leaf [55])) (.node 111 (.leaf [1]) (.leaf [144739])))) (.node 121 (.node 117 (.node 115 (.leaf [49445]) (.leaf [8855])) (.node 119 (.leaf [161]) (.leaf [899]))) (.node 125 (.node 123 (.leaf [253]) (.leaf [69223])) (.node 127 (.leaf [31465]) (.leaf [115])))))))

def item14_1 : Item := ([41,43,61,67,73,3,13,17,19],[37,47,53,59,71,101,5,7,11,23,29,31],[],[])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item14_1OK : verify item14_1 = true := by
  unfold item14_1
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [41,43,61,67,73] [3,13,17,19] [37,47,53,59,71,101,5,7,11,23,29,31] []
      [23,29,31] 6625931465361 l14_1 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [37,47,53,59,71,101] [5,7,11,23,29,31] [41,43,61,67,73,3,13,17,19] []
      [3,13,17,19] 310424108823771635 12595 r14_1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def page14 : List Item := [item14_0,item14_1]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem page14OK : page14.all verify = true := by
  simp [page14,item14_0OK,item14_1OK]

end JuniperDirect

namespace JuniperDirect

def l15_0 : JuniperPair.Tree := (.node 33 (.node 15 (.node 7 (.node 3 (.leaf [69]) (.leaf [])) (.node 9 (.leaf [627]) (.node 13 (.leaf [253]) (.leaf [])))) (.node 23 (.node 19 (.leaf [19]) (.node 21 (.leaf [4807]) (.leaf [1]))) (.node 27 (.leaf []) (.node 29 (.leaf [1311]) (.leaf [33]))))) (.node 49 (.node 41 (.node 37 (.leaf [14421]) (.node 39 (.leaf []) (.leaf [3]))) (.node 43 (.leaf [437]) (.node 47 (.leaf []) (.leaf [11])))) (.node 59 (.node 51 (.leaf []) (.node 53 (.leaf [23]) (.leaf [209]))) (.node 61 (.leaf [759]) (.node 63 (.leaf [57]) (.leaf []))))))
def r15_0 : JuniperPair.Tree := (.node 65 (.node 33 (.node 19 (.node 7 (.node 3 (.leaf [29,1085]) (.leaf [])) (.node 9 (.leaf [1547,993395]) (.node 15 (.leaf [13,409045]) (.leaf [3451,2635])))) (.node 27 (.node 21 (.leaf [455,11687]) (.node 25 (.leaf [2465,3689]) (.leaf []))) (.node 29 (.leaf [1015,31]) (.node 31 (.leaf [1105,1390753]) (.leaf []))))) (.node 49 (.node 41 (.node 39 (.leaf [32045,47957]) (.leaf [35,899])) (.node 43 (.leaf [85,106981]) (.node 47 (.leaf []) (.leaf [13195,403])))) (.node 55 (.node 51 (.leaf []) (.node 53 (.leaf [119,76415]) (.leaf [377,14105]))) (.node 59 (.leaf []) (.node 61 (.leaf [44863,34255]) (.leaf [1,31465])))))) (.node 99 (.node 77 (.node 69 (.node 67 (.leaf []) (.leaf [17255,527])) (.node 71 (.leaf [65,81809]) (.node 75 (.leaf []) (.leaf [7735,198679])))) (.node 89 (.node 81 (.leaf [145,217]) (.node 87 (.leaf [221,6953765]) (.leaf [203,155]))) (.node 91 (.leaf [493,18445]) (.node 95 (.leaf []) (.leaf [91,58435]))))) (.node 111 (.node 105 (.node 101 (.leaf [2639,2015]) (.leaf [17,534905])) (.node 107 (.leaf []) (.node 109 (.leaf [7,4495]) (.leaf [6409,239785])))) (.node 119 (.node 113 (.leaf []) (.node 115 (.leaf [5,6293]) (.leaf []))) (.node 121 (.leaf [224315,6851]) (.node 127 (.leaf [1885,2821]) (.leaf [595,15283])))))))

def item15_0 : Item := ([37,47,59,67,73,3,11,19,23],[41,43,53,61,71,101,5,7,13,17,29,31],[],[7682129,193855865])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item15_0OK : verify item15_0 = true := by
  unfold item15_0
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [37,47,59,67,73] [3,11,19,23] [41,43,53,61,71,101,5,7,13,17,29,31] []
      [13,29,31] 7236767721711 l15_0 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [41,43,53,61,71,101] [5,7,13,17,29,31] [37,47,59,67,73,3,11,19,23] [7682129,193855865]
      [3,11,19,23] 284222037981311885 14419 r15_0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def l15_1 : JuniperPair.Tree := (.node 33 (.node 17 (.node 11 (.node 9 (.leaf []) (.leaf [1653])) (.node 13 (.leaf [319]) (.node 15 (.leaf [33]) (.leaf [19])))) (.node 27 (.node 25 (.leaf []) (.leaf [957])) (.node 29 (.leaf [551]) (.node 31 (.leaf [57]) (.leaf [11]))))) (.node 49 (.node 37 (.node 35 (.leaf [6061]) (.leaf [87])) (.node 39 (.leaf [1]) (.node 45 (.leaf [627]) (.leaf [])))) (.node 53 (.node 51 (.leaf [29]) (.leaf [18183])) (.node 55 (.leaf [209]) (.node 57 (.leaf [3]) (.leaf []))))))
def r15_1 : JuniperPair.Tree := (.node 65 (.node 33 (.node 17 (.node 9 (.node 5 (.node 3 (.leaf [561085]) (.leaf [1495])) (.node 7 (.leaf [112217]) (.leaf [299]))) (.node 13 (.node 11 (.leaf [2093]) (.leaf [16031])) (.node 15 (.leaf [10465]) (.leaf [80155])))) (.node 25 (.node 21 (.node 19 (.leaf [9061]) (.leaf [7])) (.node 23 (.leaf [45305]) (.leaf [35]))) (.node 29 (.node 27 (.leaf [5]) (.leaf [317135])) (.node 31 (.leaf [1]) (.leaf [63427]))))) (.node 49 (.node 41 (.node 37 (.node 35 (.leaf [205]) (.leaf [7735])) (.node 39 (.leaf [41]) (.leaf [1547]))) (.node 45 (.node 43 (.leaf [221]) (.leaf [287])) (.node 47 (.leaf [1105]) (.leaf [1435])))) (.node 57 (.node 53 (.node 51 (.leaf [85813]) (.leaf [391])) (.node 55 (.leaf [429065]) (.leaf [1955]))) (.node 61 (.node 59 (.leaf [13685]) (.leaf [61295])) (.node 63 (.leaf [2737]) (.leaf [12259])))))) (.node 97 (.node 81 (.node 73 (.node 69 (.node 67 (.leaf [13]) (.leaf [4879])) (.node 71 (.leaf [65]) (.leaf [24395]))) (.node 77 (.node 75 (.leaf [3485]) (.leaf [455])) (.node 79 (.leaf [697]) (.leaf [91])))) (.node 89 (.node 85 (.node 83 (.leaf [805]) (.leaf [1042015])) (.node 87 (.leaf [161]) (.leaf [208403]))) (.node 93 (.node 91 (.leaf [1458821]) (.leaf [23])) (.node 95 (.leaf [7294105]) (.leaf [115]))))) (.node 113 (.node 105 (.node 101 (.node 99 (.leaf [35581]) (.leaf [943])) (.node 103 (.leaf [177905]) (.leaf [4715]))) (.node 109 (.node 107 (.leaf [33005]) (.leaf [25415])) (.node 111 (.leaf [6601]) (.leaf [5083])))) (.node 121 (.node 117 (.node 115 (.leaf [85]) (.leaf [18655])) (.node 119 (.leaf [17]) (.leaf [3731]))) (.node 125 (.node 123 (.leaf [533]) (.leaf [119])) (.node 127 (.leaf [2665]) (.leaf [595])))))))

def item15_1 : Item := ([31,37,59,71,83,3,11,19,29],[43,47,53,61,73,79,5,7,13,17,23,41],[1547303],[18242335,290966767,522604327,12257127415])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item15_1OK : verify item15_1 = true := by
  unfold item15_1
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [31,37,59,71,83] [3,11,19,29] [43,47,53,61,73,79,5,7,13,17,23,41] [1547303]
      [13,17,23] 7251325650987 l15_1 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [43,47,53,61,73,79] [5,7,13,17,23,41] [31,37,59,71,83,3,11,19,29] [18242335,290966767,522604327,12257127415]
      [11,19,29,31] 274848885531611755 187889 r15_1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def l15_2 : JuniperPair.Tree := (.node 31 (.node 13 (.node 7 (.node 3 (.leaf [69]) (.leaf [])) (.node 9 (.leaf [627]) (.leaf [253]))) (.node 17 (.node 15 (.leaf []) (.leaf [19])) (.node 23 (.leaf [14421]) (.node 25 (.leaf [3]) (.leaf [437]))))) (.node 51 (.node 37 (.node 35 (.leaf [11]) (.leaf [4807])) (.node 43 (.leaf [1]) (.node 45 (.leaf [1311]) (.leaf [33])))) (.node 55 (.node 53 (.leaf [23]) (.leaf [209])) (.node 59 (.leaf []) (.node 61 (.leaf [759]) (.leaf [57]))))))
def r15_2 : JuniperPair.Tree := (.node 65 (.node 35 (.node 17 (.node 7 (.node 3 (.leaf [629,237133]) (.leaf [])) (.node 11 (.leaf [1547,3451]) (.node 13 (.leaf [22015,8299655]) (.leaf [1105,2465])))) (.node 27 (.node 19 (.leaf [2405,5365]) (.node 23 (.leaf []) (.leaf [35,13195]))) (.node 29 (.leaf [3367,7511]) (.node 33 (.leaf [1,377]) (.leaf []))))) (.node 49 (.node 39 (.node 37 (.leaf [7735,17255]) (.leaf [3145,1185665])) (.node 41 (.leaf []) (.node 47 (.leaf [221,493]) (.leaf [4403,1659931])))) (.node 55 (.node 51 (.leaf []) (.node 53 (.leaf [7,2639]) (.leaf [481,1073]))) (.node 57 (.leaf []) (.node 63 (.leaf [5,1885]) (.leaf [16835,37555])))))) (.node 99 (.node 81 (.node 71 (.node 67 (.leaf [13,29]) (.leaf [])) (.node 75 (.leaf [259,97643]) (.node 77 (.leaf [455,1015]) (.leaf [185,69745])))) (.node 91 (.node 83 (.leaf [85,32045]) (.node 87 (.leaf []) (.leaf [286195,638435]))) (.node 93 (.leaf [119,44863]) (.node 97 (.leaf [8177,18241]) (.leaf []))))) (.node 113 (.node 103 (.node 101 (.leaf [1295,488215]) (.leaf [65,145])) (.node 105 (.leaf []) (.node 111 (.leaf [37,13949]) (.leaf [91,203])))) (.node 119 (.node 115 (.leaf []) (.node 117 (.leaf [57239,127687]) (.leaf [17,6409]))) (.node 121 (.leaf []) (.node 127 (.leaf [40885,91205]) (.leaf [595,224315])))))))

def item15_2 : Item := ([31,53,59,61,113,3,11,19,23],[41,43,47,67,71,73,5,7,13,17,29,37],[3021],[17155,1145443,22652182291,16569592778635])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item15_2OK : verify item15_2 = true := by
  unfold item15_2
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [31,53,59,61,113] [3,11,19,23] [41,43,47,67,71,73,5,7,13,17,29,37] [3021]
      [13,17,29] 9635920991961 l15_2 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [41,43,47,67,71,73] [5,7,13,17,29,37] [31,53,59,61,113,3,11,19,23] [17155,1145443,22652182291,16569592778635]
      [11,19,23,31] 238817540718466255 149015 r15_2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def page15 : List Item := [item15_0,item15_1,item15_2]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem page15OK : page15.all verify = true := by
  simp [page15,item15_0OK,item15_1OK,item15_2OK]

end JuniperDirect

namespace JuniperDirect

def l16_0 : JuniperPair.Tree := (.node 33 (.node 17 (.node 7 (.node 3 (.leaf [21]) (.node 5 (.leaf []) (.leaf [217]))) (.node 13 (.node 11 (.leaf []) (.leaf [3999])) (.node 15 (.leaf []) (.leaf [43])))) (.node 25 (.node 21 (.node 19 (.leaf []) (.leaf [31])) (.node 23 (.leaf []) (.leaf [3]))) (.node 29 (.node 27 (.leaf [301]) (.leaf [])) (.node 31 (.leaf [27993]) (.leaf []))))) (.node 49 (.node 39 (.node 35 (.leaf [1333]) (.node 37 (.leaf []) (.leaf [129]))) (.node 45 (.node 43 (.leaf []) (.leaf [7])) (.node 47 (.leaf []) (.leaf [651])))) (.node 57 (.node 53 (.node 51 (.leaf []) (.leaf [903])) (.node 55 (.leaf []) (.leaf [9331]))) (.node 61 (.node 59 (.leaf [93]) (.leaf [])) (.node 63 (.leaf [1]) (.leaf []))))))
def r16_0 : JuniperPair.Tree := (.node 33 (.node 17 (.node 9 (.node 5 (.node 3 (.leaf [221,2717]) (.leaf [935,95])) (.node 7 (.leaf [55913,5681]) (.leaf [1955,24035]))) (.node 13 (.node 11 (.leaf [253,7429]) (.leaf [1495,5311735])) (.node 15 (.leaf [1,3553]) (.leaf [715,20995])))) (.node 25 (.node 21 (.node 19 (.leaf [5,17765]) (.leaf [143,4199])) (.node 23 (.leaf [1265,37145]) (.leaf [299,1062347]))) (.node 29 (.node 27 (.leaf [279565,28405]) (.leaf [391,4807])) (.node 31 (.leaf [1105,13585]) (.leaf [187,19]))))) (.node 49 (.node 41 (.node 37 (.node 35 (.leaf [16445,482885]) (.leaf [23,81719])) (.node 39 (.leaf [65,230945]) (.leaf [11,323]))) (.node 45 (.node 43 (.leaf [85,1045]) (.leaf [2431,247])) (.node 47 (.leaf [21505,2185]) (.leaf [5083,62491])))) (.node 57 (.node 53 (.node 51 (.leaf [4301,437]) (.leaf [25415,312455])) (.node 55 (.leaf [17,209]) (.leaf [12155,1235]))) (.node 61 (.node 59 (.leaf [13,46189]) (.leaf [55,1615])) (.node 63 (.leaf [3289,96577]) (.leaf [115,408595]))))))

def item16_0 : Item := ([53,59,67,73,79,3,7,31,43],[29,37,41,47,61,83,5,11,13,17,19,23],[1239],[13042315,149544835,162243835,369685315])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item16_0OK : verify item16_0 = true := by
  unfold item16_0
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [53,59,67,73,79] [3,7,31,43] [29,37,41,47,61,83,5,11,13,17,19,23] [1239]
      [19,23,29] 33822217615179 l16_0 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [29,37,41,47,61,83] [5,11,13,17,19,23] [53,59,67,73,79,3,7,31,43] [13042315,149544835,162243835,369685315]
      [3,7,31] 55606526082333655 649 r16_0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def l16_1 : JuniperPair.Tree := (.node 33 (.node 17 (.node 7 (.node 3 (.leaf [21]) (.node 5 (.leaf []) (.leaf [217]))) (.node 13 (.node 11 (.leaf []) (.leaf [3999])) (.node 15 (.leaf []) (.leaf [43])))) (.node 25 (.node 21 (.node 19 (.leaf []) (.leaf [31])) (.node 23 (.leaf []) (.leaf [3]))) (.node 29 (.node 27 (.leaf [301]) (.leaf [])) (.node 31 (.leaf [27993]) (.leaf []))))) (.node 49 (.node 39 (.node 35 (.leaf [1333]) (.node 37 (.leaf []) (.leaf [129]))) (.node 45 (.node 43 (.leaf []) (.leaf [7])) (.node 47 (.leaf []) (.leaf [651])))) (.node 57 (.node 53 (.node 51 (.leaf []) (.leaf [903])) (.node 55 (.leaf []) (.leaf [9331]))) (.node 61 (.node 59 (.leaf [93]) (.leaf [])) (.node 63 (.leaf [1]) (.leaf []))))))
def r16_1 : JuniperPair.Tree := (.node 33 (.node 17 (.node 9 (.node 5 (.node 3 (.leaf [221,2717]) (.leaf [935,95])) (.node 7 (.leaf [55913,5681]) (.leaf [1955,24035]))) (.node 13 (.node 11 (.leaf [253,7429]) (.leaf [1495,5311735])) (.node 15 (.leaf [1,3553]) (.leaf [715,20995])))) (.node 25 (.node 21 (.node 19 (.leaf [5,17765]) (.leaf [143,4199])) (.node 23 (.leaf [1265,37145]) (.leaf [299,1062347]))) (.node 29 (.node 27 (.leaf [279565,28405]) (.leaf [391,4807])) (.node 31 (.leaf [1105,13585]) (.leaf [187,19]))))) (.node 49 (.node 41 (.node 37 (.node 35 (.leaf [16445,482885]) (.leaf [23,81719])) (.node 39 (.leaf [65,230945]) (.leaf [11,323]))) (.node 45 (.node 43 (.leaf [85,1045]) (.leaf [2431,247])) (.node 47 (.leaf [21505,2185]) (.leaf [5083,62491])))) (.node 57 (.node 53 (.node 51 (.leaf [4301,437]) (.leaf [25415,312455])) (.node 55 (.leaf [17,209]) (.leaf [12155,1235]))) (.node 61 (.node 59 (.leaf [13,46189]) (.leaf [55,1615])) (.node 63 (.leaf [3289,96577]) (.leaf [115,408595]))))))

def item16_1 : Item := ([47,61,67,71,89,3,7,31,43],[29,37,41,53,59,79,5,11,13,17,19,23],[],[451,29322346339])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item16_1OK : verify item16_1 = true := by
  unfold item16_1
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [47,61,67,71,89] [3,7,31,43] [29,37,41,53,59,79,5,11,13,17,19,23] []
      [19,23,29] 33978194275263 l16_1 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [29,37,41,53,59,79] [5,11,13,17,19,23] [47,61,67,71,89,3,7,31,43] [451,29322346339]
      [3,7,31] 57726463402394215 649 r16_1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def page16 : List Item := [item16_0,item16_1]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem page16OK : page16.all verify = true := by
  simp [page16,item16_0OK,item16_1OK]

end JuniperDirect

namespace JuniperDirect

def l17_0 : JuniperPair.Tree := (.node 37 (.node 21 (.node 9 (.node 7 (.leaf [1653,30381]) (.leaf [19,293683])) (.node 15 (.leaf [741,67773]) (.node 19 (.leaf [7163,779]) (.leaf [87,1599])))) (.node 29 (.node 27 (.leaf [1,15457]) (.leaf [39,3567])) (.node 33 (.leaf [377,41]) (.node 35 (.leaf []) (.leaf [247,22591]))))) (.node 49 (.node 43 (.node 39 (.leaf [21489,2337]) (.leaf [])) (.node 45 (.leaf [551,10127]) (.node 47 (.leaf [57,881049]) (.leaf [])))) (.node 57 (.node 51 (.leaf [13,1189]) (.node 55 (.leaf []) (.leaf [1131,123]))) (.node 59 (.leaf [29,533]) (.node 63 (.leaf []) (.leaf [3,46371]))))))
def r17_0 : JuniperPair.Tree := (.node 65 (.node 47 (.node 39 (.node 35 (.leaf []) (.node 37 (.leaf [935,23]) (.leaf []))) (.node 43 (.node 41 (.leaf [35,30107]) (.leaf [1309,805])) (.node 45 (.leaf []) (.leaf [1,21505])))) (.node 55 (.node 51 (.node 49 (.leaf []) (.leaf [5,4301])) (.node 53 (.leaf []) (.leaf [6545,161]))) (.node 61 (.node 59 (.leaf []) (.leaf [7,150535])) (.node 63 (.leaf []) (.leaf [187,115]))))) (.node 113 (.node 103 (.node 99 (.node 97 (.leaf []) (.leaf [77,13685])) (.node 101 (.leaf []) (.leaf [17,1265]))) (.node 109 (.node 107 (.leaf []) (.leaf [55,391])) (.node 111 (.leaf []) (.leaf [595,1771])))) (.node 121 (.node 117 (.node 115 (.leaf []) (.leaf [119,8855])) (.node 119 (.leaf []) (.leaf [11,1955]))) (.node 125 (.node 123 (.leaf [85,253]) (.leaf [])) (.node 127 (.leaf [385,2737]) (.leaf []))))))

def item17_0 : Item := ([43,47,53,61,67,3,13,19,29,41],[31,37,59,71,73,79,5,7,11,17,23],[],[40579])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item17_0OK : verify item17_0 = true := by
  unfold item17_0
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [43,47,53,61,67] [3,13,19,29,41] [31,37,59,71,73,79,5,7,11,17,23] []
      [17,23,31] 385697552881719 l17_0 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [31,37,59,71,73,79] [5,7,11,17,23] [43,47,53,61,67,3,13,19,29,41] [40579]
      [3,13,19,29] 4171201947355135 21487 r17_0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def page17 : List Item := [item17_0]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem page17OK : page17.all verify = true := by
  simp [page17,item17_0OK]

end JuniperDirect

namespace JuniperDirect

def l18_0 : JuniperPair.Tree := (.node 33 (.node 17 (.node 9 (.node 5 (.node 3 (.leaf [1653]) (.leaf [111])) (.node 7 (.leaf [1073]) (.leaf [19]))) (.node 13 (.node 11 (.leaf [741]) (.leaf [41847])) (.node 15 (.leaf [481]) (.leaf [7163])))) (.node 25 (.node 21 (.node 19 (.leaf [2109]) (.leaf [87])) (.node 23 (.leaf [1]) (.leaf [20387]))) (.node 29 (.node 27 (.leaf [795093]) (.leaf [39])) (.node 31 (.leaf [377]) (.leaf [9139]))))) (.node 49 (.node 41 (.node 37 (.node 35 (.leaf [13949]) (.leaf [247])) (.node 39 (.leaf [21489]) (.leaf [1443]))) (.node 45 (.node 43 (.leaf [37]) (.leaf [551])) (.node 47 (.leaf [57]) (.leaf [3219])))) (.node 57 (.node 53 (.node 51 (.leaf [13]) (.leaf [265031])) (.node 55 (.leaf [27417]) (.leaf [1131]))) (.node 61 (.node 59 (.leaf [29]) (.leaf [703])) (.node 63 (.leaf [61161]) (.leaf [3]))))))
def r18_0 : JuniperPair.Tree := (.node 67 (.node 47 (.node 41 (.node 35 (.leaf []) (.node 39 (.leaf [935,23]) (.leaf [35,30107]))) (.node 43 (.leaf [1309,805]) (.node 45 (.leaf []) (.leaf [1,21505])))) (.node 57 (.node 49 (.leaf []) (.node 53 (.leaf [5,4301]) (.leaf [6545,161]))) (.node 61 (.node 59 (.leaf []) (.leaf [7,150535])) (.node 63 (.leaf []) (.leaf [187,115]))))) (.node 111 (.node 101 (.node 97 (.leaf []) (.node 99 (.leaf [77,13685]) (.leaf []))) (.node 103 (.leaf [17,1265]) (.node 107 (.leaf []) (.leaf [55,391])))) (.node 117 (.node 113 (.leaf [595,1771]) (.node 115 (.leaf []) (.leaf [119,8855]))) (.node 121 (.node 119 (.leaf []) (.leaf [11,1955])) (.node 125 (.leaf [85,253]) (.leaf [385,2737]))))))

def item18_0 : Item := ([41,43,59,73,79,3,13,19,29,37],[31,47,53,61,67,71,5,7,11,17,23],[],[2702735])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item18_0OK : verify item18_0 = true := by
  unfold item18_0
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [41,43,59,73,79] [3,13,19,29,37] [31,47,53,61,67,71,5,7,11,17,23] []
      [17,23,31] 476949288546627 l18_0 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [31,47,53,61,67,71] [5,7,11,17,23] [41,43,59,73,79,3,13,19,29,37] [2702735]
      [3,13,19,29] 3373151868142595 21487 r18_0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def l18_1 : JuniperPair.Tree := (.node 33 (.node 17 (.node 9 (.node 5 (.node 3 (.leaf [69]) (.leaf [559])) (.node 7 (.leaf [732849]) (.leaf [19]))) (.node 13 (.node 11 (.leaf [989]) (.leaf [39])) (.node 15 (.leaf [5681]) (.leaf [2451])))) (.node 25 (.node 21 (.node 19 (.leaf [10621]) (.leaf [1311])) (.node 23 (.leaf [1]) (.leaf [38571]))) (.node 29 (.node 27 (.leaf [741]) (.leaf [18791])) (.node 31 (.leaf [129]) (.leaf [299]))))) (.node 49 (.node 41 (.node 37 (.node 35 (.leaf [56373]) (.leaf [247])) (.node 39 (.leaf [897]) (.leaf [43]))) (.node 45 (.node 43 (.leaf [437]) (.leaf [31863])) (.node 47 (.leaf [12857]) (.leaf [3])))) (.node 57 (.node 53 (.node 51 (.leaf [13]) (.leaf [2967])) (.node 55 (.leaf [817]) (.leaf [17043]))) (.node 61 (.node 59 (.leaf [1677]) (.leaf [23])) (.node 63 (.leaf [57]) (.leaf [244283]))))))
def r18_1 : JuniperPair.Tree := (.node 65 (.node 33 (.node 15 (.node 9 (.node 3 (.leaf [29]) (.node 7 (.leaf []) (.leaf [1595]))) (.node 11 (.leaf []) (.node 13 (.leaf [1015]) (.leaf [2233])))) (.node 23 (.node 19 (.leaf []) (.node 21 (.leaf [5423]) (.leaf [2465]))) (.node 27 (.node 25 (.leaf []) (.leaf [189805])) (.node 31 (.leaf []) (.leaf [3451]))))) (.node 47 (.node 41 (.node 35 (.leaf [77]) (.node 39 (.leaf []) (.leaf [35]))) (.node 43 (.leaf []) (.node 45 (.leaf [55]) (.leaf [1])))) (.node 55 (.node 51 (.leaf []) (.node 53 (.leaf [119]) (.leaf [6545]))) (.node 59 (.node 57 (.leaf []) (.leaf [85])) (.node 63 (.leaf []) (.leaf [187])))))) (.node 95 (.node 79 (.node 71 (.node 67 (.leaf []) (.node 69 (.leaf [17255]) (.leaf [37961]))) (.node 73 (.leaf []) (.node 75 (.leaf [493]) (.leaf [])))) (.node 87 (.node 81 (.leaf [27115]) (.node 83 (.leaf [11165]) (.leaf []))) (.node 91 (.node 89 (.leaf [203]) (.leaf [])) (.node 93 (.leaf [319]) (.leaf [145]))))) (.node 113 (.node 103 (.node 99 (.leaf []) (.node 101 (.leaf [935]) (.leaf [17]))) (.node 107 (.node 105 (.leaf []) (.leaf [1309])) (.node 111 (.leaf []) (.leaf [595])))) (.node 121 (.node 115 (.leaf [5]) (.node 119 (.leaf []) (.leaf [11]))) (.node 125 (.node 123 (.leaf []) (.leaf [7])) (.node 127 (.leaf [385]) (.leaf [])))))))

def item18_1 : Item := ([47,53,61,67,71,3,13,19,23,43],[31,37,41,59,73,83,5,7,11,17,29],[],[95486603])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item18_1OK : verify item18_1 = true := by
  unfold item18_1
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [47,53,61,67,71] [3,13,19,23,43] [31,37,41,59,73,83,5,7,11,17,29] []
      [17,29,31] 529725907364043 l18_1 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [31,37,41,59,73,83] [5,7,11,17,29] [47,53,61,67,71,3,13,19,23,43] [95486603]
      [3,13,19,23] 3190861012027535 17041 r18_1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def l18_2 : JuniperPair.Tree := (.node 33 (.node 17 (.node 9 (.node 5 (.node 3 (.leaf [69]) (.leaf [79143])) (.node 7 (.leaf [713]) (.leaf [851]))) (.node 13 (.node 11 (.leaf [37]) (.leaf [31])) (.node 15 (.leaf [3441]) (.leaf [3])))) (.node 25 (.node 21 (.node 19 (.leaf [253]) (.leaf [290191])) (.node 23 (.leaf [23529]) (.leaf [28083]))) (.node 29 (.node 27 (.leaf [1221]) (.leaf [1023])) (.node 31 (.leaf [12617]) (.leaf [11]))))) (.node 49 (.node 41 (.node 37 (.node 35 (.leaf [341]) (.leaf [407])) (.node 39 (.leaf [33]) (.leaf [37851]))) (.node 45 (.node 43 (.leaf [870573]) (.leaf [759])) (.node 47 (.leaf [9361]) (.leaf [7843])))) (.node 57 (.node 53 (.node 51 (.leaf [93]) (.leaf [111])) (.node 55 (.leaf [1]) (.leaf [1147]))) (.node 61 (.node 59 (.leaf [26381]) (.leaf [23])) (.node 63 (.leaf [2553]) (.leaf [2139]))))))
def r18_2 : JuniperPair.Tree := (.node 55 (.node 29 (.node 7 (.node 3 (.leaf []) (.node 5 (.leaf [95,4199]) (.leaf []))) (.node 25 (.node 9 (.leaf [35,1547]) (.leaf [])) (.node 27 (.leaf [133,146965]) (.leaf [])))) (.node 47 (.node 43 (.node 31 (.leaf [1,1105]) (.leaf [])) (.node 45 (.leaf [7,7735]) (.leaf []))) (.node 51 (.node 49 (.leaf [19,20995]) (.leaf [5,221])) (.node 53 (.leaf []) (.leaf [665,29393]))))) (.node 89 (.node 79 (.node 75 (.node 73 (.leaf []) (.leaf [13,85])) (.node 77 (.leaf []) (.leaf [1729,11305]))) (.node 85 (.node 83 (.leaf []) (.leaf [455,119])) (.node 87 (.leaf []) (.leaf [1235,323])))) (.node 103 (.node 99 (.node 97 (.leaf []) (.leaf [8645,2261])) (.node 101 (.leaf []) (.leaf [65,17]))) (.node 125 (.node 123 (.leaf []) (.leaf [247,1615])) (.node 127 (.leaf []) (.leaf [91,595]))))))

def item18_2 : Item := ([41,47,59,67,83,3,11,23,31,37],[29,43,53,61,71,79,5,7,13,17,19],[1909],[22631])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item18_2OK : verify item18_2 = true := by
  unfold item18_2
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [41,47,59,67,83] [3,11,23,31,37] [29,43,53,61,71,79,5,7,13,17,19] [1909]
      [17,19,29] 550416969910929 l18_2 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [29,43,53,61,71,79] [5,7,13,17,19] [41,47,59,67,83,3,11,23,31,37] [22631]
      [3,11,23,31] 3323315071238435 23527 r18_2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def page18 : List Item := [item18_0,item18_1,item18_2]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem page18OK : page18.all verify = true := by
  simp [page18,item18_0OK,item18_1OK,item18_2OK]

end JuniperDirect

namespace JuniperDirect

def l19_0 : JuniperPair.Tree := (.node 35 (.node 17 (.node 11 (.node 3 (.leaf [69,341]) (.node 7 (.leaf []) (.leaf [667,29667]))) (.node 13 (.leaf [319,62031]) (.node 15 (.leaf [33,713]) (.leaf [])))) (.node 25 (.node 21 (.leaf [29,682341]) (.node 23 (.leaf []) (.leaf [3,7843]))) (.node 27 (.leaf []) (.node 29 (.leaf [759,31]) (.leaf [7337,2697]))))) (.node 49 (.node 41 (.node 37 (.leaf [87,227447]) (.node 39 (.leaf [1,23529]) (.leaf []))) (.node 43 (.leaf [253,93]) (.node 47 (.leaf []) (.leaf [22011,899])))) (.node 57 (.node 51 (.leaf []) (.node 53 (.leaf [23,1023]) (.leaf [2001,9889]))) (.node 61 (.leaf [957,20677]) (.node 63 (.leaf []) (.leaf [11,2139]))))))
def r19_0 : JuniperPair.Tree := (.node 65 (.node 33 (.node 15 (.node 7 (.node 3 (.leaf []) (.leaf [4199])) (.node 9 (.leaf [35]) (.node 13 (.leaf [146965]) (.leaf [1])))) (.node 23 (.node 19 (.leaf []) (.leaf [7])) (.node 25 (.leaf [20995]) (.node 29 (.leaf [5]) (.leaf [29393]))))) (.node 47 (.node 39 (.node 35 (.leaf []) (.leaf [95])) (.node 41 (.leaf [1547]) (.node 45 (.leaf [133]) (.leaf [1105])))) (.node 55 (.node 51 (.leaf []) (.leaf [7735])) (.node 57 (.leaf [19]) (.node 61 (.leaf [221]) (.leaf [665])))))) (.node 97 (.node 83 (.node 75 (.node 69 (.leaf [13]) (.leaf [11305])) (.node 79 (.leaf [455]) (.node 81 (.leaf [323]) (.leaf [2261])))) (.node 91 (.node 85 (.leaf []) (.leaf [65])) (.node 93 (.leaf [1615]) (.node 95 (.leaf []) (.leaf [91]))))) (.node 115 (.node 107 (.node 101 (.leaf [85]) (.leaf [1729])) (.node 111 (.leaf [119]) (.node 113 (.leaf [1235]) (.leaf [8645])))) (.node 123 (.node 117 (.leaf []) (.leaf [17])) (.node 125 (.leaf [247]) (.node 127 (.leaf []) (.leaf [595])))))))

def item19_0 : Item := ([53,59,61,67,73,3,11,23,29,31],[37,41,43,47,71,83,5,7,13,17,19],[14673],[19196821,32044395565])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item19_0OK : verify item19_0 = true := by
  unfold item19_0
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [53,59,61,67,73] [3,11,23,29,31] [37,41,43,47,71,83,5,7,13,17,19] [14673]
      [13,17,19] 636585653273757 l19_0 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [37,41,43,47,71,83] [5,7,13,17,19] [53,59,61,67,73,3,11,23,29,31] [19196821,32044395565]
      [11,23,29,31] 2655230660911465 227445 r19_0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def l19_1 : JuniperPair.Tree := (.node 35 (.node 17 (.node 11 (.node 3 (.leaf [69,341]) (.node 7 (.leaf []) (.leaf [667,29667]))) (.node 13 (.leaf [319,62031]) (.node 15 (.leaf [33,713]) (.leaf [])))) (.node 25 (.node 21 (.leaf [29,682341]) (.node 23 (.leaf []) (.leaf [3,7843]))) (.node 27 (.leaf []) (.node 29 (.leaf [759,31]) (.leaf [7337,2697]))))) (.node 49 (.node 41 (.node 37 (.leaf [87,227447]) (.node 39 (.leaf [1,23529]) (.leaf []))) (.node 43 (.leaf [253,93]) (.node 47 (.leaf []) (.leaf [22011,899])))) (.node 57 (.node 51 (.leaf []) (.node 53 (.leaf [23,1023]) (.leaf [2001,9889]))) (.node 61 (.leaf [957,20677]) (.node 63 (.leaf []) (.leaf [11,2139]))))))
def r19_1 : JuniperPair.Tree := (.node 61 (.node 29 (.node 11 (.node 5 (.node 3 (.leaf []) (.leaf [4199])) (.node 7 (.leaf []) (.node 9 (.leaf [35]) (.leaf [146965])))) (.node 19 (.node 13 (.leaf []) (.node 15 (.leaf [1]) (.leaf []))) (.node 23 (.leaf [7]) (.node 25 (.leaf [20995]) (.leaf [5]))))) (.node 43 (.node 37 (.node 33 (.leaf [29393]) (.node 35 (.leaf []) (.leaf [95]))) (.node 39 (.leaf []) (.node 41 (.leaf [1547]) (.leaf [133])))) (.node 51 (.node 45 (.leaf []) (.node 47 (.leaf [1105]) (.leaf []))) (.node 55 (.leaf [7735]) (.node 57 (.leaf [19]) (.leaf [221])))))) (.node 95 (.node 81 (.node 69 (.node 65 (.leaf [665]) (.leaf [13])) (.node 75 (.leaf [11305]) (.node 79 (.leaf [455]) (.leaf [323])))) (.node 87 (.node 83 (.leaf [2261]) (.node 85 (.leaf []) (.leaf [65]))) (.node 91 (.leaf []) (.node 93 (.leaf [1615]) (.leaf []))))) (.node 115 (.node 107 (.node 97 (.leaf [91]) (.node 101 (.leaf [85]) (.leaf [1729]))) (.node 111 (.leaf [119]) (.node 113 (.leaf [1235]) (.leaf [8645])))) (.node 123 (.node 117 (.leaf []) (.node 119 (.leaf [17]) (.leaf []))) (.node 125 (.leaf [247]) (.node 127 (.leaf []) (.leaf [595])))))))

def item19_1 : Item := ([53,59,61,67,73,3,11,23,29,31],[37,41,43,47,71,89,5,7,13,17,19],[14673,408007833],[20584543,34360857895])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item19_1OK : verify item19_1 = true := by
  unfold item19_1
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [53,59,61,67,73] [3,11,23,29,31] [37,41,43,47,71,89,5,7,13,17,19] [14673,408007833]
      [13,17,19] 636585653273757 l19_1 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [37,41,43,47,71,89] [5,7,13,17,19] [53,59,61,67,73,3,11,23,29,31] [20584543,34360857895]
      [11,23,29,31] 2847175046037595 227445 r19_1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def l19_2 : JuniperPair.Tree := (.node 33 (.node 17 (.node 9 (.node 5 (.node 3 (.leaf [69]) (.leaf [79143])) (.node 7 (.leaf [713]) (.leaf [851]))) (.node 13 (.node 11 (.leaf [37]) (.leaf [31])) (.node 15 (.leaf [3441]) (.leaf [3])))) (.node 25 (.node 21 (.node 19 (.leaf [253]) (.leaf [290191])) (.node 23 (.leaf [23529]) (.leaf [28083]))) (.node 29 (.node 27 (.leaf [1221]) (.leaf [1023])) (.node 31 (.leaf [12617]) (.leaf [11]))))) (.node 49 (.node 41 (.node 37 (.node 35 (.leaf [341]) (.leaf [407])) (.node 39 (.leaf [33]) (.leaf [37851]))) (.node 45 (.node 43 (.leaf [870573]) (.leaf [759])) (.node 47 (.leaf [9361]) (.leaf [7843])))) (.node 57 (.node 53 (.node 51 (.leaf [93]) (.leaf [111])) (.node 55 (.leaf [1]) (.leaf [1147]))) (.node 61 (.node 59 (.leaf [26381]) (.leaf [23])) (.node 63 (.leaf [2553]) (.leaf [2139]))))))
def r19_2 : JuniperPair.Tree := (.node 55 (.node 29 (.node 7 (.node 3 (.leaf []) (.node 5 (.leaf [95,4199]) (.leaf []))) (.node 25 (.node 9 (.leaf [35,1547]) (.leaf [])) (.node 27 (.leaf [133,146965]) (.leaf [])))) (.node 47 (.node 43 (.node 31 (.leaf [1,1105]) (.leaf [])) (.node 45 (.leaf [7,7735]) (.leaf []))) (.node 51 (.node 49 (.leaf [19,20995]) (.leaf [5,221])) (.node 53 (.leaf []) (.leaf [665,29393]))))) (.node 89 (.node 79 (.node 75 (.node 73 (.leaf []) (.leaf [13,85])) (.node 77 (.leaf []) (.leaf [1729,11305]))) (.node 85 (.node 83 (.leaf []) (.leaf [455,119])) (.node 87 (.leaf []) (.leaf [1235,323])))) (.node 103 (.node 99 (.node 97 (.leaf []) (.leaf [8645,2261])) (.node 101 (.leaf []) (.leaf [65,17]))) (.node 125 (.node 123 (.leaf []) (.leaf [247,1615])) (.node 127 (.leaf []) (.leaf [91,595]))))))

def item19_2 : Item := ([41,47,59,67,101,3,11,23,31,37],[29,43,53,61,71,79,5,7,13,17,19],[2323],[22631])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item19_2OK : verify item19_2 = true := by
  unfold item19_2
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [41,47,59,67,101] [3,11,23,31,37] [29,43,53,61,71,79,5,7,13,17,19] [2323]
      [17,19,29] 669784505554263 l19_2 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [29,43,53,61,71,79] [5,7,13,17,19] [41,47,59,67,101,3,11,23,31,37] [22631]
      [3,11,23,31] 3323315071238435 23527 r19_2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def l19_3 : JuniperPair.Tree := (.node 33 (.node 17 (.node 9 (.node 5 (.node 3 (.leaf [69]) (.leaf [79143])) (.node 7 (.leaf [713]) (.leaf [851]))) (.node 13 (.node 11 (.leaf [37]) (.leaf [31])) (.node 15 (.leaf [3441]) (.leaf [3])))) (.node 25 (.node 21 (.node 19 (.leaf [253]) (.leaf [290191])) (.node 23 (.leaf [23529]) (.leaf [28083]))) (.node 29 (.node 27 (.leaf [1221]) (.leaf [1023])) (.node 31 (.leaf [12617]) (.leaf [11]))))) (.node 49 (.node 41 (.node 37 (.node 35 (.leaf [341]) (.leaf [407])) (.node 39 (.leaf [33]) (.leaf [37851]))) (.node 45 (.node 43 (.leaf [870573]) (.leaf [759])) (.node 47 (.leaf [9361]) (.leaf [7843])))) (.node 57 (.node 53 (.node 51 (.leaf [93]) (.leaf [111])) (.node 55 (.leaf [1]) (.leaf [1147]))) (.node 61 (.node 59 (.leaf [26381]) (.leaf [23])) (.node 63 (.leaf [2553]) (.leaf [2139]))))))
def r19_3 : JuniperPair.Tree := (.node 55 (.node 29 (.node 7 (.node 3 (.leaf []) (.node 5 (.leaf [95,4199]) (.leaf []))) (.node 25 (.node 9 (.leaf [35,1547]) (.leaf [])) (.node 27 (.leaf [133,146965]) (.leaf [])))) (.node 47 (.node 43 (.node 31 (.leaf [1,1105]) (.leaf [])) (.node 45 (.leaf [7,7735]) (.leaf []))) (.node 51 (.node 49 (.leaf [19,20995]) (.leaf [5,221])) (.node 53 (.leaf []) (.leaf [665,29393]))))) (.node 89 (.node 79 (.node 75 (.node 73 (.leaf []) (.leaf [13,85])) (.node 77 (.leaf []) (.leaf [1729,11305]))) (.node 85 (.node 83 (.leaf []) (.leaf [455,119])) (.node 87 (.leaf []) (.leaf [1235,323])))) (.node 103 (.node 99 (.node 97 (.leaf []) (.leaf [8645,2261])) (.node 101 (.leaf []) (.leaf [65,17]))) (.node 125 (.node 123 (.leaf []) (.leaf [247,1615])) (.node 127 (.leaf []) (.leaf [91,595]))))))

def item19_3 : Item := ([41,47,59,67,103,3,11,23,31,37],[29,43,53,61,71,79,5,7,13,17,19],[2369],[22631])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item19_3OK : verify item19_3 = true := by
  unfold item19_3
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [41,47,59,67,103] [3,11,23,31,37] [29,43,53,61,71,79,5,7,13,17,19] [2369]
      [17,19,29] 683047565070189 l19_3 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [29,43,53,61,71,79] [5,7,13,17,19] [41,47,59,67,103,3,11,23,31,37] [22631]
      [3,11,23,31] 3323315071238435 23527 r19_3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def l19_4 : JuniperPair.Tree := (.node 33 (.node 17 (.node 9 (.node 5 (.node 3 (.leaf [7733]) (.leaf [4551])) (.node 7 (.leaf [1353]) (.leaf [19]))) (.node 13 (.node 11 (.leaf [2109]) (.leaf [16687])) (.node 15 (.leaf [41]) (.leaf [627])))) (.node 25 (.node 21 (.node 19 (.leaf [317053]) (.leaf [111])) (.node 23 (.leaf [33]) (.leaf [779]))) (.node 29 (.node 27 (.leaf [86469]) (.leaf [407])) (.node 31 (.leaf [1]) (.leaf [25707]))))) (.node 49 (.node 41 (.node 37 (.node 35 (.leaf [37]) (.leaf [951159])) (.node 39 (.leaf [2337]) (.leaf [11]))) (.node 45 (.node 43 (.leaf [1221]) (.leaf [28823])) (.node 47 (.leaf [8569]) (.leaf [3])))) (.node 57 (.node 53 (.node 51 (.leaf [1517]) (.leaf [23199])) (.node 55 (.leaf [57]) (.leaf [451]))) (.node 61 (.node 59 (.leaf [50061]) (.leaf [703])) (.node 63 (.leaf [209]) (.leaf [123]))))))
def r19_4 : JuniperPair.Tree := (.node 33 (.node 13 (.node 7 (.node 5 (.leaf []) (.leaf [65,177905])) (.node 9 (.leaf [1547,299]) (.node 11 (.leaf [13,35581]) (.leaf [7735,1495])))) (.node 21 (.node 17 (.leaf []) (.node 19 (.leaf [221,2093]) (.leaf [455,25415]))) (.node 29 (.leaf []) (.node 31 (.leaf [1105,10465]) (.leaf [91,5083]))))) (.node 45 (.node 39 (.node 37 (.leaf []) (.leaf [17,161])) (.node 41 (.leaf [35,1955]) (.node 43 (.leaf [85,805]) (.leaf [7,391])))) (.node 53 (.node 49 (.leaf []) (.node 51 (.leaf [5,13685]) (.leaf [119,23]))) (.node 61 (.leaf []) (.node 63 (.leaf [1,2737]) (.leaf [595,115]))))))

def item19_4 : Item := ([43,53,61,67,79,3,11,19,37,41],[29,31,47,59,73,83,5,7,13,17,23],[6818397],[33449,1425565949129])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item19_4OK : verify item19_4 = true := by
  unfold item19_4
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [43,53,61,67,79] [3,11,19,37,41] [29,31,47,59,73,83,5,7,13,17,23] [6818397]
      [23,29,31] 699889012800153 l19_4 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [29,31,47,59,73,83] [5,7,13,17,23] [43,53,61,67,79,3,11,19,37,41] [33449,1425565949129]
      [3,11,19] 2687191814108165 625 r19_4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def l19_5 : JuniperPair.Tree := (.node 33 (.node 21 (.node 9 (.node 7 (.leaf [1353,5289]) (.leaf [2091,989043])) (.node 13 (.leaf []) (.node 15 (.leaf [41,19393]) (.leaf [7667,29971])))) (.node 25 (.node 23 (.leaf [33,129]) (.leaf [51,24123])) (.node 29 (.leaf []) (.node 31 (.leaf [1,473]) (.leaf [187,731]))))) (.node 49 (.node 39 (.node 37 (.leaf []) (.leaf [17,8041])) (.node 45 (.leaf [11,43]) (.node 47 (.leaf [561,2193]) (.leaf [3,1419])))) (.node 55 (.node 53 (.leaf []) (.leaf [697,329681])) (.node 61 (.leaf [451,1763]) (.node 63 (.leaf [23001,89913]) (.leaf [123,58179]))))))
def r19_5 : JuniperPair.Tree := (.node 33 (.node 17 (.node 9 (.node 5 (.node 3 (.leaf [437]) (.leaf [95])) (.node 7 (.leaf [65]) (.leaf [299]))) (.node 13 (.node 11 (.leaf [805]) (.leaf [7])) (.node 15 (.leaf [1729]) (.leaf [198835])))) (.node 25 (.node 21 (.node 19 (.leaf [5]) (.leaf [23])) (.node 23 (.leaf [5681]) (.leaf [1235]))) (.node 29 (.node 27 (.leaf [133]) (.leaf [15295])) (.node 31 (.leaf [10465]) (.leaf [91]))))) (.node 49 (.node 41 (.node 37 (.node 35 (.leaf [8645]) (.leaf [39767])) (.node 39 (.leaf [161]) (.leaf [35]))) (.node 45 (.node 43 (.leaf [13]) (.leaf [1495])) (.node 47 (.leaf [2185]) (.leaf [19])))) (.node 57 (.node 53 (.node 51 (.leaf [2093]) (.leaf [455])) (.node 55 (.leaf [665]) (.leaf [3059]))) (.node 61 (.node 59 (.leaf [28405]) (.leaf [247])) (.node 63 (.leaf [1]) (.leaf [115]))))))

def item19_5 : Item := ([47,53,59,71,79,3,11,17,41,43],[29,31,37,61,67,89,5,7,13,19,23],[871607],[1385359])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item19_5OK : verify item19_5 = true := by
  unfold item19_5
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [47,53,59,71,79] [3,11,17,41,43] [29,31,37,61,67,89,5,7,13,19,23] [871607]
      [23,29,31] 815316727681203 l19_5 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [29,31,37,61,67,89] [5,7,13,19,23] [47,53,59,71,79,3,11,17,41,43] [1385359]
      [3,11,17] 2405741133128515 559 r19_5 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def l19_6 : JuniperPair.Tree := (.node 33 (.node 17 (.node 9 (.node 5 (.node 3 (.leaf [851037]) (.leaf [4551])) (.node 7 (.leaf [1353]) (.leaf [2091]))) (.node 13 (.node 11 (.leaf [25789]) (.leaf [16687])) (.node 15 (.leaf [41]) (.leaf [7667])))) (.node 25 (.node 21 (.node 19 (.leaf [20757]) (.leaf [111])) (.node 23 (.leaf [33]) (.leaf [51]))) (.node 29 (.node 27 (.leaf [629]) (.leaf [407])) (.node 31 (.leaf [1]) (.leaf [187]))))) (.node 49 (.node 41 (.node 37 (.node 35 (.leaf [37]) (.leaf [6919])) (.node 39 (.leaf [17]) (.leaf [11]))) (.node 45 (.node 43 (.leaf [1221]) (.leaf [1887])) (.node 47 (.leaf [561]) (.leaf [3])))) (.node 57 (.node 53 (.node 51 (.leaf [1517]) (.leaf [283679])) (.node 55 (.leaf [697]) (.leaf [451]))) (.node 61 (.node 59 (.leaf [50061]) (.leaf [77367])) (.node 63 (.leaf [23001]) (.leaf [123]))))))
def r19_6 : JuniperPair.Tree := (.node 33 (.node 17 (.node 9 (.node 5 (.node 3 (.leaf [437]) (.leaf [95])) (.node 7 (.leaf [65]) (.leaf [299]))) (.node 13 (.node 11 (.leaf [805]) (.leaf [7])) (.node 15 (.leaf [1729]) (.leaf [198835])))) (.node 25 (.node 21 (.node 19 (.leaf [5]) (.leaf [23])) (.node 23 (.leaf [5681]) (.leaf [1235]))) (.node 29 (.node 27 (.leaf [133]) (.leaf [15295])) (.node 31 (.leaf [10465]) (.leaf [91]))))) (.node 49 (.node 41 (.node 37 (.node 35 (.leaf [8645]) (.leaf [39767])) (.node 39 (.leaf [161]) (.leaf [35]))) (.node 45 (.node 43 (.leaf [13]) (.leaf [1495])) (.node 47 (.leaf [2185]) (.leaf [19])))) (.node 57 (.node 53 (.node 51 (.leaf [2093]) (.leaf [455])) (.node 55 (.leaf [665]) (.leaf [3059]))) (.node 61 (.node 59 (.leaf [28405]) (.leaf [247])) (.node 63 (.leaf [1]) (.leaf [115]))))))

def item19_6 : Item := ([43,53,71,73,83,3,11,17,37,41],[29,31,47,59,61,67,5,7,13,19,23],[4223123],[10199,75464660807])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item19_6OK : verify item19_6 = true := by
  unfold item19_6
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [43,53,71,73,83] [3,11,17,37,41] [29,31,47,59,61,67,5,7,13,19,23] [4223123]
      [23,29,31] 834357296908047 l19_6 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [29,31,47,59,61,67] [5,7,13,19,23] [43,53,71,73,83,3,11,17,37,41] [10199,75464660807]
      [3,11,17] 2025848819363915 559 r19_6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def page19 : List Item := [item19_0,item19_1,item19_2,item19_3,item19_4,item19_5,item19_6]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem page19OK : page19.all verify = true := by
  simp [page19,item19_0OK,item19_1OK,item19_2OK,item19_3OK,item19_4OK,item19_5OK,item19_6OK]

end JuniperDirect

namespace JuniperDirect

def l20_0 : JuniperPair.Tree := (.node 33 (.node 17 (.node 9 (.node 5 (.node 3 (.leaf [7733]) (.leaf [1767])) (.node 7 (.leaf [719169]) (.leaf [19]))) (.node 13 (.node 11 (.leaf [37]) (.leaf [1023])) (.node 15 (.leaf [3441]) (.leaf [11])))) (.node 25 (.node 21 (.node 19 (.leaf [2109]) (.leaf [6479])) (.node 23 (.leaf [21793]) (.leaf [627]))) (.node 29 (.node 27 (.leaf [1221]) (.leaf [31])) (.node 31 (.leaf [12617]) (.leaf [3]))))) (.node 49 (.node 41 (.node 37 (.node 35 (.leaf [341]) (.leaf [111])) (.node 39 (.leaf [33]) (.leaf [1147]))) (.node 45 (.node 43 (.leaf [589]) (.leaf [23199])) (.node 47 (.leaf [57]) (.leaf [239723])))) (.node 57 (.node 53 (.node 51 (.leaf [93]) (.leaf [407])) (.node 55 (.leaf [1]) (.leaf [37851]))) (.node 61 (.node 59 (.leaf [19437]) (.leaf [703])) (.node 63 (.leaf [209]) (.leaf [65379]))))))
def r20_0 : JuniperPair.Tree := (.node 63 (.node 39 (.node 17 (.node 7 (.leaf []) (.node 11 (.leaf [1547,299]) (.leaf [7735,1495]))) (.node 19 (.leaf [221,2093]) (.node 29 (.leaf []) (.leaf [1105,10465])))) (.node 45 (.node 41 (.leaf [35,1955]) (.node 43 (.leaf []) (.leaf [7,391]))) (.node 57 (.node 49 (.leaf []) (.leaf [5,13685])) (.node 61 (.leaf []) (.leaf [1,2737]))))) (.node 95 (.node 73 (.node 69 (.leaf []) (.node 71 (.leaf [65,177905]) (.leaf []))) (.node 83 (.node 81 (.leaf [13,35581]) (.leaf [])) (.node 85 (.leaf [455,25415]) (.leaf [])))) (.node 107 (.node 101 (.leaf [91,5083]) (.node 105 (.leaf [17,161]) (.leaf [85,805]))) (.node 121 (.node 115 (.leaf []) (.leaf [119,23])) (.node 127 (.leaf []) (.leaf [595,115]))))))

def item20_0 : Item := ([47,59,67,71,89,3,11,19,31,37],[29,41,43,53,61,73,5,7,13,17,23],[14414349],[4345795])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item20_0OK : verify item20_0 = true := by
  unfold item20_0
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [47,59,67,71,89] [3,11,19,31,37] [29,41,43,53,61,73,5,7,13,17,23] [14414349]
      [17,23,29] 844313991803601 l20_0 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [29,41,43,53,61,73] [5,7,13,17,23] [47,59,67,71,89,3,11,19,31,37] [4345795]
      [3,11,19,31] 2146678610400415 19435 r20_0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def l20_1 : JuniperPair.Tree := (.node 33 (.node 21 (.node 9 (.node 7 (.leaf [1353,5289]) (.leaf [2091,989043])) (.node 13 (.leaf []) (.node 15 (.leaf [41,19393]) (.leaf [7667,29971])))) (.node 25 (.node 23 (.leaf [33,129]) (.leaf [51,24123])) (.node 29 (.leaf []) (.node 31 (.leaf [1,473]) (.leaf [187,731]))))) (.node 49 (.node 39 (.node 37 (.leaf []) (.leaf [17,8041])) (.node 45 (.leaf [11,43]) (.node 47 (.leaf [561,2193]) (.leaf [3,1419])))) (.node 55 (.node 53 (.leaf []) (.leaf [697,329681])) (.node 61 (.leaf [451,1763]) (.node 63 (.leaf [23001,89913]) (.leaf [123,58179]))))))
def r20_1 : JuniperPair.Tree := (.node 33 (.node 17 (.node 9 (.node 5 (.node 3 (.leaf [437]) (.leaf [95])) (.node 7 (.leaf [65]) (.leaf [299]))) (.node 13 (.node 11 (.leaf [805]) (.leaf [7])) (.node 15 (.leaf [1729]) (.leaf [198835])))) (.node 25 (.node 21 (.node 19 (.leaf [5]) (.leaf [23])) (.node 23 (.leaf [5681]) (.leaf [1235]))) (.node 29 (.node 27 (.leaf [133]) (.leaf [15295])) (.node 31 (.leaf [10465]) (.leaf [91]))))) (.node 49 (.node 41 (.node 37 (.node 35 (.leaf [8645]) (.leaf [39767])) (.node 39 (.leaf [161]) (.leaf [35]))) (.node 45 (.node 43 (.leaf [13]) (.leaf [1495])) (.node 47 (.leaf [2185]) (.leaf [19])))) (.node 57 (.node 53 (.node 51 (.leaf [2093]) (.leaf [455])) (.node 55 (.leaf [665]) (.leaf [3059]))) (.node 61 (.node 59 (.leaf [28405]) (.leaf [247])) (.node 63 (.leaf [1]) (.leaf [115]))))))

def item20_1 : Item := ([47,53,59,71,83,3,11,17,41,43],[29,31,37,61,67,89,5,7,13,19,23],[915739],[1385359,2960407])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item20_1OK : verify item20_1 = true := by
  unfold item20_1
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [47,53,59,71,83] [3,11,17,41,43] [29,31,37,61,67,89,5,7,13,19,23] [915739]
      [23,29,31] 856598587310631 l20_1 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [29,31,37,61,67,89] [5,7,13,19,23] [47,53,59,71,83,3,11,17,41,43] [1385359,2960407]
      [3,11,17] 2405741133128515 559 r20_1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def l20_2 : JuniperPair.Tree := (.node 33 (.node 17 (.node 9 (.node 5 (.node 3 (.leaf [851037]) (.leaf [4551])) (.node 7 (.leaf [1353]) (.leaf [2091]))) (.node 13 (.node 11 (.leaf [25789]) (.leaf [16687])) (.node 15 (.leaf [41]) (.leaf [7667])))) (.node 25 (.node 21 (.node 19 (.leaf [20757]) (.leaf [111])) (.node 23 (.leaf [33]) (.leaf [51]))) (.node 29 (.node 27 (.leaf [629]) (.leaf [407])) (.node 31 (.leaf [1]) (.leaf [187]))))) (.node 49 (.node 41 (.node 37 (.node 35 (.leaf [37]) (.leaf [6919])) (.node 39 (.leaf [17]) (.leaf [11]))) (.node 45 (.node 43 (.leaf [1221]) (.leaf [1887])) (.node 47 (.leaf [561]) (.leaf [3])))) (.node 57 (.node 53 (.node 51 (.leaf [1517]) (.leaf [283679])) (.node 55 (.leaf [697]) (.leaf [451]))) (.node 61 (.node 59 (.leaf [50061]) (.leaf [77367])) (.node 63 (.leaf [23001]) (.leaf [123]))))))
def r20_2 : JuniperPair.Tree := (.node 33 (.node 17 (.node 9 (.node 5 (.node 3 (.leaf [437]) (.leaf [95])) (.node 7 (.leaf [65]) (.leaf [299]))) (.node 13 (.node 11 (.leaf [805]) (.leaf [7])) (.node 15 (.leaf [1729]) (.leaf [198835])))) (.node 25 (.node 21 (.node 19 (.leaf [5]) (.leaf [23])) (.node 23 (.leaf [5681]) (.leaf [1235]))) (.node 29 (.node 27 (.leaf [133]) (.leaf [15295])) (.node 31 (.leaf [10465]) (.leaf [91]))))) (.node 49 (.node 41 (.node 37 (.node 35 (.leaf [8645]) (.leaf [39767])) (.node 39 (.leaf [161]) (.leaf [35]))) (.node 45 (.node 43 (.leaf [13]) (.leaf [1495])) (.node 47 (.leaf [2185]) (.leaf [19])))) (.node 57 (.node 53 (.node 51 (.leaf [2093]) (.leaf [455])) (.node 55 (.leaf [665]) (.leaf [3059]))) (.node 61 (.node 59 (.leaf [28405]) (.leaf [247])) (.node 63 (.leaf [1]) (.leaf [115]))))))

def item20_2 : Item := ([43,53,71,73,101,3,11,17,37,41],[29,31,47,59,61,67,5,7,13,19,23],[5138981],[579215,2644655])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item20_2OK : verify item20_2 = true := by
  unfold item20_2
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [43,53,71,73,101] [3,11,17,37,41] [29,31,47,59,61,67,5,7,13,19,23] [5138981]
      [23,29,31] 1015302252864009 l20_2 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [29,31,47,59,61,67] [5,7,13,19,23] [43,53,71,73,101,3,11,17,37,41] [579215,2644655]
      [3,11,17] 2025848819363915 559 r20_2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def l20_3 : JuniperPair.Tree := (.node 33 (.node 17 (.node 9 (.node 5 (.node 3 (.leaf [851037]) (.leaf [4551])) (.node 7 (.leaf [1353]) (.leaf [2091]))) (.node 13 (.node 11 (.leaf [25789]) (.leaf [16687])) (.node 15 (.leaf [41]) (.leaf [7667])))) (.node 25 (.node 21 (.node 19 (.leaf [20757]) (.leaf [111])) (.node 23 (.leaf [33]) (.leaf [51]))) (.node 29 (.node 27 (.leaf [629]) (.leaf [407])) (.node 31 (.leaf [1]) (.leaf [187]))))) (.node 49 (.node 41 (.node 37 (.node 35 (.leaf [37]) (.leaf [6919])) (.node 39 (.leaf [17]) (.leaf [11]))) (.node 45 (.node 43 (.leaf [1221]) (.leaf [1887])) (.node 47 (.leaf [561]) (.leaf [3])))) (.node 57 (.node 53 (.node 51 (.leaf [1517]) (.leaf [283679])) (.node 55 (.leaf [697]) (.leaf [451]))) (.node 61 (.node 59 (.leaf [50061]) (.leaf [77367])) (.node 63 (.leaf [23001]) (.leaf [123]))))))
def r20_3 : JuniperPair.Tree := (.node 33 (.node 17 (.node 9 (.node 5 (.node 3 (.leaf [437]) (.leaf [95])) (.node 7 (.leaf [65]) (.leaf [299]))) (.node 13 (.node 11 (.leaf [805]) (.leaf [7])) (.node 15 (.leaf [1729]) (.leaf [198835])))) (.node 25 (.node 21 (.node 19 (.leaf [5]) (.leaf [23])) (.node 23 (.leaf [5681]) (.leaf [1235]))) (.node 29 (.node 27 (.leaf [133]) (.leaf [15295])) (.node 31 (.leaf [10465]) (.leaf [91]))))) (.node 49 (.node 41 (.node 37 (.node 35 (.leaf [8645]) (.leaf [39767])) (.node 39 (.leaf [161]) (.leaf [35]))) (.node 45 (.node 43 (.leaf [13]) (.leaf [1495])) (.node 47 (.leaf [2185]) (.leaf [19])))) (.node 57 (.node 53 (.node 51 (.leaf [2093]) (.leaf [455])) (.node 55 (.leaf [665]) (.leaf [3059]))) (.node 61 (.node 59 (.leaf [28405]) (.leaf [247])) (.node 63 (.leaf [1]) (.leaf [115]))))))

def item20_3 : Item := ([43,53,71,73,107,3,11,17,37,41],[29,31,47,59,61,67,5,7,13,19,23],[5444267],[579215,2644655])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item20_3OK : verify item20_3 = true := by
  unfold item20_3
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [43,53,71,73,107] [3,11,17,37,41] [29,31,47,59,61,67,5,7,13,19,23] [5444267]
      [23,29,31] 1075617238182663 l20_3 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [29,31,47,59,61,67] [5,7,13,19,23] [43,53,71,73,107,3,11,17,37,41] [579215,2644655]
      [3,11,17] 2025848819363915 559 r20_3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def l20_4 : JuniperPair.Tree := (.node 55 (.node 25 (.node 15 (.node 9 (.leaf []) (.node 11 (.leaf [69,493]) (.leaf []))) (.node 17 (.leaf [3,11339]) (.node 23 (.leaf [1173,29]) (.leaf [51,667])))) (.node 49 (.node 43 (.leaf []) (.node 45 (.leaf [31,1054527]) (.leaf [713,45849]))) (.node 51 (.leaf []) (.node 53 (.leaf [527,62031]) (.leaf [12121,2697]))))) (.node 97 (.node 71 (.node 67 (.leaf []) (.node 69 (.leaf [23,1479]) (.leaf [1,34017]))) (.node 91 (.leaf []) (.node 93 (.leaf [391,87]) (.leaf [17,2001])))) (.node 121 (.node 103 (.leaf [93,351509]) (.node 105 (.leaf [2139,15283]) (.leaf []))) (.node 123 (.leaf [1581,20677]) (.node 127 (.leaf []) (.leaf [36363,899]))))))
def r20_4 : JuniperPair.Tree := (.node 33 (.node 17 (.node 9 (.node 5 (.node 3 (.leaf [2717]) (.leaf [95095])) (.node 7 (.leaf [1]) (.leaf [35]))) (.node 13 (.node 11 (.leaf [5]) (.leaf [7])) (.node 15 (.leaf [13585]) (.leaf [19019])))) (.node 25 (.node 21 (.node 19 (.leaf [133]) (.leaf [95])) (.node 23 (.leaf [1001]) (.leaf [715]))) (.node 29 (.node 27 (.leaf [5005]) (.leaf [143])) (.node 31 (.leaf [665]) (.leaf [19]))))) (.node 49 (.node 41 (.node 37 (.node 35 (.leaf [13]) (.leaf [455])) (.node 39 (.leaf [209]) (.leaf [7315]))) (.node 45 (.node 43 (.leaf [1045]) (.leaf [1463])) (.node 47 (.leaf [65]) (.leaf [91])))) (.node 57 (.node 53 (.node 51 (.leaf [77]) (.leaf [55])) (.node 55 (.leaf [1729]) (.leaf [1235]))) (.node 61 (.node 59 (.leaf [8645]) (.leaf [247])) (.node 63 (.leaf [385]) (.leaf [11]))))))

def item20_4 : Item := ([41,43,47,53,67,83,3,17,23,29,31],[37,59,61,71,79,5,7,11,13,19],[731,1525291],[47641])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item20_4OK : verify item20_4 = true := by
  unfold item20_4
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [41,43,47,53,67,83] [3,17,23,29,31] [37,59,61,71,79,5,7,11,13,19] [731,1525291]
      [7,11,13,19] 25753522479178551 l20_4 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [37,59,61,71,79] [5,7,11,13,19] [41,43,47,53,67,83,3,17,23,29,31] [47641]
      [23,29,31] 71027526935365 20675 r20_4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def page20 : List Item := [item20_0,item20_1,item20_2,item20_3,item20_4]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem page20OK : page20.all verify = true := by
  simp [page20,item20_0OK,item20_1OK,item20_2OK,item20_3OK,item20_4OK]

end JuniperDirect

namespace JuniperDirect

def l21_0 : JuniperPair.Tree := (.node 65 (.node 35 (.node 17 (.node 7 (.node 3 (.leaf [493]) (.leaf [11951])) (.node 13 (.leaf []) (.node 15 (.leaf [1039737]) (.leaf [51])))) (.node 21 (.node 19 (.leaf [1653]) (.leaf [111])) (.node 29 (.leaf []) (.node 31 (.leaf [1073]) (.leaf [19]))))) (.node 45 (.node 39 (.node 37 (.leaf []) (.leaf [1])) (.node 41 (.leaf [20387]) (.node 43 (.leaf [2109]) (.leaf [87])))) (.node 57 (.node 53 (.leaf []) (.node 55 (.leaf [969]) (.leaf [54723]))) (.node 59 (.leaf [629]) (.node 63 (.leaf [9367]) (.leaf [])))))) (.node 99 (.node 81 (.node 71 (.node 67 (.leaf [35853]) (.leaf [1479])) (.node 77 (.leaf []) (.node 79 (.leaf [17]) (.leaf [346579])))) (.node 85 (.node 83 (.leaf [37]) (.leaf [551])) (.node 93 (.leaf []) (.node 95 (.leaf [57]) (.leaf [3219]))))) (.node 109 (.node 103 (.node 101 (.leaf []) (.leaf [61161])) (.node 105 (.leaf [3]) (.node 107 (.leaf [29]) (.leaf [703])))) (.node 121 (.node 117 (.leaf []) (.node 119 (.leaf [18241]) (.leaf [323]))) (.node 123 (.leaf [28101]) (.node 127 (.leaf [1887]) (.leaf [])))))))
def r21_0 : JuniperPair.Tree := (.node 33 (.node 13 (.node 7 (.node 5 (.leaf []) (.leaf [65,10465])) (.node 9 (.leaf [91,299]) (.node 11 (.leaf [13,2093]) (.leaf [455,1495])))) (.node 21 (.node 17 (.leaf []) (.node 19 (.leaf [5,805]) (.leaf [7,23]))) (.node 29 (.leaf []) (.node 31 (.leaf [1,161]) (.leaf [35,115]))))) (.node 49 (.node 37 (.node 35 (.leaf [5005,16445]) (.leaf [143,23023])) (.node 45 (.leaf []) (.node 47 (.leaf [1001,3289]) (.leaf [715,115115])))) (.node 57 (.node 53 (.leaf []) (.node 55 (.leaf [385,1265]) (.leaf [11,1771]))) (.node 59 (.leaf [77,253]) (.node 61 (.leaf [55,8855]) (.leaf []))))))

def item21_0 : Item := ([41,47,53,59,67,71,3,17,19,29,37],[31,43,61,73,83,5,7,11,13,23],[187934529],[35051149])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item21_0OK : verify item21_0 = true := by
  unfold item21_0
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [41,47,53,59,67,71] [3,17,19,29,37] [31,43,61,73,83,5,7,11,13,23] [187934529]
      [11,13,23,31] 29803429831799661 l21_0 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [31,43,61,73,83] [5,7,11,13,23] [41,47,53,59,67,71,3,17,19,29,37] [35051149]
      [17,19,29] 56714336383705 9365 r21_0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def l21_1 : JuniperPair.Tree := (.node 65 (.node 35 (.node 17 (.node 7 (.node 3 (.leaf [493]) (.leaf [11951])) (.node 13 (.leaf []) (.node 15 (.leaf [1039737]) (.leaf [51])))) (.node 21 (.node 19 (.leaf [1653]) (.leaf [111])) (.node 29 (.leaf []) (.node 31 (.leaf [1073]) (.leaf [19]))))) (.node 45 (.node 39 (.node 37 (.leaf []) (.leaf [1])) (.node 41 (.leaf [20387]) (.node 43 (.leaf [2109]) (.leaf [87])))) (.node 57 (.node 53 (.leaf []) (.node 55 (.leaf [969]) (.leaf [54723]))) (.node 59 (.leaf [629]) (.node 63 (.leaf [9367]) (.leaf [])))))) (.node 99 (.node 81 (.node 71 (.node 67 (.leaf [35853]) (.leaf [1479])) (.node 77 (.leaf []) (.node 79 (.leaf [17]) (.leaf [346579])))) (.node 85 (.node 83 (.leaf [37]) (.leaf [551])) (.node 93 (.leaf []) (.node 95 (.leaf [57]) (.leaf [3219]))))) (.node 109 (.node 103 (.node 101 (.leaf []) (.leaf [61161])) (.node 105 (.leaf [3]) (.node 107 (.leaf [29]) (.leaf [703])))) (.node 121 (.node 117 (.leaf []) (.node 119 (.leaf [18241]) (.leaf [323]))) (.node 123 (.leaf [28101]) (.node 127 (.leaf [1887]) (.leaf [])))))))
def r21_1 : JuniperPair.Tree := (.node 33 (.node 13 (.node 7 (.node 5 (.leaf []) (.leaf [65,10465])) (.node 9 (.leaf [91,299]) (.node 11 (.leaf [13,2093]) (.leaf [455,1495])))) (.node 21 (.node 17 (.leaf []) (.node 19 (.leaf [5,805]) (.leaf [7,23]))) (.node 29 (.leaf []) (.node 31 (.leaf [1,161]) (.leaf [35,115]))))) (.node 49 (.node 37 (.node 35 (.leaf [5005,16445]) (.leaf [143,23023])) (.node 45 (.leaf []) (.node 47 (.leaf [1001,3289]) (.leaf [715,115115])))) (.node 57 (.node 53 (.leaf []) (.node 55 (.leaf [385,1265]) (.leaf [11,1771]))) (.node 59 (.leaf [77,253]) (.node 61 (.leaf [55,8855]) (.leaf []))))))

def item21_1 : Item := ([41,47,53,59,67,71,3,17,19,29,37],[31,43,61,73,101,5,7,11,13,23],[6641241,187934529],[1771,42652603])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item21_1OK : verify item21_1 = true := by
  unfold item21_1
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [41,47,53,59,67,71] [3,17,19,29,37] [31,43,61,73,101,5,7,11,13,23] [6641241,187934529]
      [11,13,23,31] 29803429831799661 l21_1 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [31,43,61,73,101] [5,7,11,13,23] [41,47,53,59,67,71,3,17,19,29,37] [1771,42652603]
      [17,19,29] 69013831021135 9365 r21_1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def l21_2 : JuniperPair.Tree := (.node 65 (.node 33 (.node 17 (.node 5 (.node 3 (.leaf [493]) (.leaf [11951])) (.node 13 (.leaf []) (.node 15 (.leaf [1039737]) (.leaf [51])))) (.node 21 (.node 19 (.leaf [1653]) (.leaf [111])) (.node 29 (.leaf []) (.node 31 (.leaf [1073]) (.leaf [19]))))) (.node 45 (.node 39 (.node 37 (.leaf []) (.leaf [1])) (.node 41 (.leaf [20387]) (.node 43 (.leaf [2109]) (.leaf [87])))) (.node 57 (.node 53 (.leaf []) (.node 55 (.leaf [969]) (.leaf [54723]))) (.node 59 (.leaf [629]) (.node 61 (.leaf [9367]) (.leaf [])))))) (.node 97 (.node 81 (.node 69 (.node 67 (.leaf [35853]) (.leaf [1479])) (.node 77 (.leaf []) (.node 79 (.leaf [17]) (.leaf [346579])))) (.node 85 (.node 83 (.leaf [37]) (.leaf [551])) (.node 93 (.leaf []) (.node 95 (.leaf [57]) (.leaf [3219]))))) (.node 109 (.node 103 (.node 101 (.leaf []) (.leaf [61161])) (.node 105 (.leaf [3]) (.node 107 (.leaf [29]) (.leaf [703])))) (.node 121 (.node 117 (.leaf []) (.node 119 (.leaf [18241]) (.leaf [323]))) (.node 123 (.leaf [28101]) (.node 125 (.leaf [1887]) (.leaf [])))))))
def r21_2 : JuniperPair.Tree := (.node 33 (.node 17 (.node 9 (.node 5 (.node 3 (.leaf [2093]) (.leaf [455])) (.node 7 (.leaf [65]) (.leaf [299]))) (.node 13 (.node 11 (.leaf [13]) (.leaf [1495])) (.node 15 (.leaf [10465]) (.leaf [91])))) (.node 25 (.node 21 (.node 19 (.leaf [5]) (.leaf [23])) (.node 23 (.leaf [161]) (.leaf [35]))) (.node 29 (.node 27 (.leaf [805]) (.leaf [7])) (.node 31 (.leaf [1]) (.leaf [115]))))) (.node 49 (.node 41 (.node 37 (.node 35 (.leaf [16445]) (.leaf [143])) (.node 39 (.leaf [1001]) (.leaf [115115]))) (.node 45 (.node 43 (.leaf [5005]) (.leaf [23023])) (.node 47 (.leaf [3289]) (.leaf [715])))) (.node 57 (.node 53 (.node 51 (.leaf [77]) (.leaf [8855])) (.node 55 (.leaf [1265]) (.leaf [11]))) (.node 61 (.node 59 (.leaf [253]) (.leaf [55])) (.node 63 (.leaf [385]) (.leaf [1771]))))))

def item21_2 : Item := ([41,43,59,61,67,71,3,17,19,29,37],[31,47,53,73,83,5,7,11,13,23],[2600382237,1116783617333],[217])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item21_2OK : verify item21_2 = true := by
  unfold item21_2
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [41,43,59,61,67,71] [3,17,19,29,37] [31,47,53,73,83,5,7,11,13,23] [2600382237,1116783617333]
      [11,13,23,31] 31382736430674633 l21_2 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [31,47,53,73,83] [5,7,11,13,23] [41,43,59,61,67,71,3,17,19,29,37] [217]
      [3,19,29] 53860240919485 1651 r21_2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def l21_3 : JuniperPair.Tree := (.node 65 (.node 31 (.node 15 (.node 7 (.node 3 (.leaf []) (.node 5 (.leaf [1479]) (.leaf [17081]))) (.node 9 (.leaf []) (.node 11 (.leaf [493]) (.leaf [])))) (.node 23 (.node 17 (.leaf [51243]) (.node 19 (.leaf [589]) (.leaf []))) (.node 27 (.node 25 (.leaf [51]) (.leaf [])) (.node 29 (.leaf [1767]) (.leaf [17]))))) (.node 47 (.node 39 (.node 33 (.leaf []) (.node 35 (.leaf [1653]) (.leaf []))) (.node 43 (.node 41 (.leaf [15283]) (.leaf [])) (.node 45 (.leaf [551]) (.leaf [45849])))) (.node 55 (.node 51 (.leaf []) (.node 53 (.leaf [527]) (.leaf [57]))) (.node 59 (.node 57 (.leaf []) (.leaf [1581])) (.node 63 (.leaf []) (.leaf [19])))))) (.node 95 (.node 79 (.node 71 (.node 67 (.leaf []) (.node 69 (.leaf [30039]) (.leaf [1]))) (.node 73 (.leaf []) (.node 75 (.leaf [10013]) (.leaf [])))) (.node 87 (.node 81 (.leaf [3]) (.node 83 (.leaf [29]) (.leaf []))) (.node 91 (.node 89 (.leaf [871131]) (.leaf [])) (.node 93 (.leaf [87]) (.leaf [290377]))))) (.node 111 (.node 103 (.node 97 (.leaf []) (.node 99 (.leaf [93]) (.leaf []))) (.node 107 (.node 105 (.leaf [323]) (.leaf [])) (.node 109 (.leaf [31]) (.leaf [969])))) (.node 119 (.node 115 (.leaf []) (.node 117 (.leaf [9367]) (.leaf [2697]))) (.node 123 (.node 121 (.leaf []) (.leaf [28101])) (.node 127 (.leaf []) (.leaf [899])))))))
def r21_3 : JuniperPair.Tree := (.node 33 (.node 17 (.node 9 (.node 5 (.node 3 (.leaf [2093]) (.leaf [1495])) (.node 7 (.leaf [10465]) (.leaf [299]))) (.node 13 (.node 11 (.leaf [5]) (.leaf [7])) (.node 15 (.leaf [1]) (.leaf [35])))) (.node 25 (.node 21 (.node 19 (.leaf [5005]) (.leaf [143])) (.node 23 (.leaf [1001]) (.leaf [715]))) (.node 29 (.node 27 (.leaf [253]) (.leaf [8855])) (.node 31 (.leaf [1265]) (.leaf [1771]))))) (.node 49 (.node 41 (.node 37 (.node 35 (.leaf [13]) (.leaf [455])) (.node 39 (.leaf [65]) (.leaf [91]))) (.node 45 (.node 43 (.leaf [805]) (.leaf [23])) (.node 47 (.leaf [161]) (.leaf [115])))) (.node 57 (.node 53 (.node 51 (.leaf [16445]) (.leaf [23023])) (.node 55 (.leaf [3289]) (.leaf [115115]))) (.node 61 (.node 59 (.leaf [77]) (.leaf [55])) (.node 63 (.leaf [385]) (.leaf [11]))))))

def item21_3 : Item := ([41,43,61,67,71,79,3,17,19,29,31],[37,47,53,59,73,5,7,11,13,23],[4819],[5143915])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item21_3OK : verify item21_3 = true := by
  unfold item21_3
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [41,43,61,67,71,79] [3,17,19,29,31] [37,47,53,59,73,5,7,11,13,23] [4819]
      [7,11,13,23] 35206743709904799 l21_3 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [37,47,53,59,73] [5,7,11,13,23] [41,43,61,67,71,79,3,17,19,29,31] [5143915]
      [19,29,31] 45696426710935 17079 r21_3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def l21_4 : JuniperPair.Tree := (.node 17 (.node 11 (.node 9 (.leaf []) (.leaf [69,437,1581,10013])) (.node 13 (.leaf [391,22287,31,1767]) (.node 15 (.leaf [17,969,713,40641]) (.leaf [3,19,36363,230299])))) (.node 21 (.node 19 (.leaf [1173,7429,93,589]) (.leaf [23,1311,527,30039])) (.node 23 (.leaf [1,57,12121,690897]) (.node 25 (.leaf [51,323,2139,13547]) (.leaf [])))))
def r21_4 : JuniperPair.Tree := (.node 33 (.node 15 (.node 7 (.node 5 (.leaf []) (.leaf [1001,2233])) (.node 9 (.leaf [715,1595]) (.node 13 (.leaf []) (.leaf [1,377])))) (.node 19 (.node 17 (.leaf [35,13195]) (.leaf [5005,11165])) (.node 25 (.leaf [143,319]) (.node 27 (.leaf [5,1885]) (.leaf [7,2639]))))) (.node 53 (.node 41 (.node 35 (.leaf [13,29]) (.leaf [455,1015])) (.node 43 (.leaf [77,29029]) (.node 49 (.leaf [55,20735]) (.leaf [])))) (.node 57 (.node 55 (.leaf [65,145]) (.leaf [91,203])) (.node 61 (.leaf []) (.node 63 (.leaf [385,145145]) (.leaf [11,4147]))))))

def item21_4 : Item := ([47,53,61,67,71,73,3,17,19,23,31],[37,41,43,59,79,5,7,11,13,29],[],[])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item21_4OK : verify item21_4 = true := by
  unfold item21_4
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [47,53,61,67,71,73] [3,17,19,23,31] [37,41,43,59,79,5,7,11,13,29] []
      [7,29] 36456324476211267 l21_4 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [37,41,43,59,79] [5,7,11,13,29] [47,53,61,67,71,73,3,17,19,23,31] []
      [19,23,31] 44130131240195 13545 r21_4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def l21_5 : JuniperPair.Tree := (.node 57 (.node 29 (.node 15 (.node 5 (.node 3 (.leaf []) (.leaf [1479])) (.node 7 (.leaf [17081]) (.node 9 (.leaf []) (.leaf [493])))) (.node 23 (.node 17 (.leaf [51243]) (.leaf [589])) (.node 25 (.leaf [51]) (.node 27 (.leaf []) (.leaf [1767]))))) (.node 43 (.node 33 (.node 31 (.leaf [17]) (.leaf [])) (.node 39 (.leaf [1653]) (.node 41 (.leaf [15283]) (.leaf [])))) (.node 51 (.node 45 (.leaf [551]) (.node 47 (.leaf [45849]) (.leaf []))) (.node 53 (.leaf [527]) (.node 55 (.leaf [57]) (.leaf [])))))) (.node 93 (.node 75 (.node 67 (.node 63 (.leaf [1581]) (.leaf [19])) (.node 69 (.leaf [30039]) (.node 73 (.leaf [1]) (.leaf [10013])))) (.node 83 (.node 79 (.leaf []) (.node 81 (.leaf [3]) (.leaf [29]))) (.node 87 (.leaf []) (.node 91 (.leaf [871131]) (.leaf [87]))))) (.node 109 (.node 99 (.node 97 (.leaf [290377]) (.leaf [93])) (.node 103 (.leaf []) (.node 107 (.leaf [323]) (.leaf [31])))) (.node 121 (.node 115 (.leaf [969]) (.node 117 (.leaf [9367]) (.leaf [2697]))) (.node 123 (.leaf [28101]) (.node 127 (.leaf []) (.leaf [899])))))))
def r21_5 : JuniperPair.Tree := (.node 33 (.node 17 (.node 9 (.node 5 (.node 3 (.leaf [2093]) (.leaf [1495])) (.node 7 (.leaf [10465]) (.leaf [299]))) (.node 13 (.node 11 (.leaf [5]) (.leaf [7])) (.node 15 (.leaf [1]) (.leaf [35])))) (.node 25 (.node 21 (.node 19 (.leaf [5005]) (.leaf [143])) (.node 23 (.leaf [1001]) (.leaf [715]))) (.node 29 (.node 27 (.leaf [253]) (.leaf [8855])) (.node 31 (.leaf [1265]) (.leaf [1771]))))) (.node 49 (.node 41 (.node 37 (.node 35 (.leaf [13]) (.leaf [455])) (.node 39 (.leaf [65]) (.leaf [91]))) (.node 45 (.node 43 (.leaf [805]) (.leaf [23])) (.node 47 (.leaf [161]) (.leaf [115])))) (.node 57 (.node 53 (.node 51 (.leaf [16445]) (.leaf [23023])) (.node 55 (.leaf [3289]) (.leaf [115115]))) (.node 61 (.node 59 (.leaf [77]) (.leaf [55])) (.node 63 (.leaf [385]) (.leaf [11]))))))

def item21_5 : Item := ([41,43,61,67,71,83,3,17,19,29,31],[37,47,53,59,73,5,7,11,13,23],[3567,5063],[5143915])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item21_5OK : verify item21_5 = true := by
  unfold item21_5
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [41,43,61,67,71,83] [3,17,19,29,31] [37,47,53,59,73,5,7,11,13,23] [3567,5063]
      [7,11,13,23] 36989363644583523 l21_5 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [37,47,53,59,73] [5,7,11,13,23] [41,43,61,67,71,83,3,17,19,29,31] [5143915]
      [19,29,31] 45696426710935 17079 r21_5 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def page21 : List Item := [item21_0,item21_1,item21_2,item21_3,item21_4,item21_5]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem page21OK : page21.all verify = true := by
  simp [page21,item21_0OK,item21_1OK,item21_2OK,item21_3OK,item21_4OK,item21_5OK]

end JuniperDirect

namespace JuniperDirect

def l22_0 : JuniperPair.Tree := (.node 65 (.node 25 (.node 9 (.node 5 (.node 3 (.leaf [69]) (.leaf [79143])) (.node 7 (.leaf [713]) (.leaf [851]))) (.node 19 (.node 17 (.leaf []) (.leaf [37])) (.node 21 (.leaf [31]) (.node 23 (.leaf [3441]) (.leaf [3]))))) (.node 49 (.node 43 (.node 41 (.leaf []) (.leaf [9269])) (.node 45 (.leaf [11063]) (.node 47 (.leaf [897]) (.leaf [1028859])))) (.node 59 (.node 57 (.leaf []) (.leaf [44733])) (.node 61 (.leaf [39]) (.node 63 (.leaf [481]) (.leaf [403])))))) (.node 97 (.node 81 (.node 75 (.node 73 (.leaf []) (.leaf [13])) (.node 77 (.leaf [14911]) (.node 79 (.leaf [1209]) (.leaf [1443])))) (.node 91 (.node 89 (.leaf []) (.leaf [33189])) (.node 93 (.leaf [27807]) (.node 95 (.leaf [342953]) (.leaf [299]))))) (.node 113 (.node 101 (.node 99 (.leaf [93]) (.leaf [111])) (.node 103 (.leaf [1]) (.node 105 (.leaf [1147]) (.leaf [])))) (.node 117 (.node 115 (.leaf [26381]) (.leaf [23])) (.node 119 (.leaf [2553]) (.node 121 (.leaf [2139]) (.leaf [])))))))
def r22_0 : JuniperPair.Tree := (.node 33 (.node 17 (.node 9 (.node 5 (.node 3 (.leaf [133]) (.leaf [95])) (.node 7 (.leaf [1]) (.leaf [35]))) (.node 13 (.node 11 (.leaf [17765]) (.leaf [24871])) (.node 15 (.leaf [6545]) (.leaf [187])))) (.node 25 (.node 21 (.node 19 (.leaf [1309]) (.leaf [935])) (.node 23 (.leaf [3553]) (.leaf [124355]))) (.node 29 (.node 27 (.leaf [5]) (.leaf [7])) (.node 31 (.leaf [665]) (.leaf [19]))))) (.node 49 (.node 41 (.node 37 (.node 35 (.leaf [77]) (.leaf [55])) (.node 39 (.leaf [209]) (.leaf [7315]))) (.node 45 (.node 43 (.leaf [85]) (.leaf [119])) (.node 47 (.leaf [11305]) (.leaf [323])))) (.node 57 (.node 53 (.node 51 (.leaf [2261]) (.leaf [1615])) (.node 55 (.leaf [17]) (.leaf [595]))) (.node 61 (.node 59 (.leaf [1045]) (.leaf [1463])) (.node 63 (.leaf [385]) (.leaf [11]))))))

def item22_0 : Item := ([41,47,53,71,73,83,3,13,23,31,37],[29,43,59,61,67,5,7,11,17,19],[2386546179441],[34964285])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item22_0OK : verify item22_0 = true := by
  unfold item22_0
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [41,47,53,71,73,83] [3,13,23,31,37] [29,43,59,61,67,5,7,11,17,19] [2386546179441]
      [11,17,19,29] 45203571184791981 l22_0 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [29,43,59,61,67] [5,7,11,17,19] [41,47,53,71,73,83,3,13,23,31,37] [34964285]
      [13,23,31] 37392659486105 9267 r22_0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def l22_1 : JuniperPair.Tree := (.node 65 (.node 29 (.node 13 (.node 7 (.node 5 (.leaf [11687]) (.leaf [])) (.node 9 (.leaf [1131]) (.node 11 (.leaf [69]) (.leaf [])))) (.node 23 (.node 19 (.leaf [713]) (.node 21 (.leaf [62031]) (.leaf []))) (.node 25 (.leaf [667]) (.node 27 (.leaf [13]) (.leaf []))))) (.node 47 (.node 37 (.node 33 (.leaf [1209]) (.leaf [26013])) (.node 39 (.leaf [268801]) (.node 43 (.leaf []) (.leaf [31])))) (.node 55 (.node 49 (.leaf [3]) (.node 53 (.leaf [29]) (.leaf [2697]))) (.node 59 (.leaf []) (.node 63 (.leaf [27807]) (.leaf [299])))))) (.node 95 (.node 79 (.node 69 (.node 67 (.leaf [93]) (.leaf [])) (.node 75 (.leaf [1]) (.node 77 (.leaf [8671]) (.leaf [])))) (.node 85 (.node 81 (.leaf [806403]) (.node 83 (.leaf [9269]) (.leaf []))) (.node 91 (.leaf [897]) (.node 93 (.leaf [87]) (.leaf []))))) (.node 111 (.node 103 (.node 97 (.leaf [899]) (.node 99 (.leaf []) (.leaf [23]))) (.node 105 (.leaf [2139]) (.node 109 (.leaf [35061]) (.leaf [377])))) (.node 121 (.node 115 (.leaf []) (.node 119 (.leaf [39]) (.leaf [403]))) (.node 125 (.leaf [20677]) (.node 127 (.leaf [2001]) (.leaf [])))))))
def r22_1 : JuniperPair.Tree := (.node 35 (.node 15 (.node 7 (.node 5 (.leaf []) (.leaf [1,6545])) (.node 9 (.leaf [35,187]) (.node 11 (.leaf [5,1309]) (.leaf [7,935])))) (.node 21 (.node 17 (.leaf []) (.node 19 (.leaf [133,17765]) (.leaf [95,24871]))) (.node 29 (.leaf []) (.node 31 (.leaf [665,3553]) (.leaf [19,124355]))))) (.node 47 (.node 39 (.node 37 (.leaf []) (.leaf [209,11305])) (.node 41 (.leaf [7315,323]) (.node 43 (.leaf [1045,2261]) (.leaf [1463,1615])))) (.node 53 (.node 49 (.leaf []) (.node 51 (.leaf [77,85]) (.leaf [55,119]))) (.node 61 (.leaf []) (.node 63 (.leaf [385,17]) (.leaf [11,595]))))))

def item22_1 : Item := ([47,53,59,71,79,89,3,13,23,29,31],[37,41,43,61,67,5,7,11,17,19],[13584927],[36295])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item22_1OK : verify item22_1 = true := by
  unfold item22_1
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [47,53,59,71,79,89] [3,13,23,29,31] [37,41,43,61,67,5,7,11,17,19] [13584927]
      [7,11,17,19] 59163426775736907 l22_1 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [37,41,43,61,67] [5,7,11,17,19] [47,53,59,71,79,89,3,13,23,29,31] [36295]
      [23,29,31] 33152930707435 20675 r22_1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def l22_2 : JuniperPair.Tree := (.node 81 (.node 51 (.node 9 (.node 3 (.leaf [341,39237]) (.node 7 (.leaf []) (.leaf [29667,451]))) (.node 13 (.node 11 (.leaf []) (.leaf [319,41943])) (.node 15 (.leaf [33,405449]) (.leaf [])))) (.node 57 (.node 53 (.leaf [1023,13079]) (.node 55 (.leaf [9889,1353]) (.leaf []))) (.node 63 (.node 59 (.leaf [957,13981]) (.leaf [])) (.node 65 (.leaf [11,1216347]) (.leaf []))))) (.node 99 (.node 89 (.node 83 (.leaf [29,3813]) (.node 87 (.leaf []) (.leaf [3,36859]))) (.node 93 (.node 91 (.leaf []) (.leaf [31,3567])) (.node 95 (.leaf [2697,41]) (.leaf [])))) (.node 105 (.node 101 (.leaf [87,1271]) (.node 103 (.leaf [1,110577]) (.leaf []))) (.node 111 (.node 107 (.leaf [93,1189]) (.leaf [])) (.node 113 (.leaf [899,123]) (.leaf []))))))
def r22_2 : JuniperPair.Tree := (.node 33 (.node 19 (.node 7 (.node 3 (.leaf []) (.node 5 (.leaf [7,4199]) (.leaf []))) (.node 9 (.leaf [35,20995]) (.node 13 (.leaf [5,146965]) (.leaf [1,29393])))) (.node 27 (.node 23 (.leaf [7735,95]) (.node 25 (.leaf [1547,19]) (.leaf [221,133]))) (.node 29 (.leaf []) (.node 31 (.leaf [1105,665]) (.leaf []))))) (.node 49 (.node 39 (.node 35 (.leaf [13,2261]) (.node 37 (.leaf []) (.leaf [65,11305]))) (.node 43 (.leaf []) (.node 47 (.leaf [455,1615]) (.leaf [91,323])))) (.node 59 (.node 53 (.leaf [85,8645]) (.node 57 (.leaf [17,1729]) (.leaf []))) (.node 61 (.leaf [119,247]) (.node 63 (.leaf []) (.leaf [595,1235]))))))

def item22_2 : Item := ([43,53,59,67,71,79,3,11,29,31,41],[23,37,47,61,83,5,7,13,17,19],[11289,334235649],[1739])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item22_2OK : verify item22_2 = true := by
  unfold item22_2
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [43,53,59,67,71,79] [3,11,29,31,41] [23,37,47,61,83,5,7,13,17,19] [11289,334235649]
      [13,17,19,23] 61463044378500501 l22_2 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [23,37,47,61,83] [5,7,13,17,19] [43,53,59,67,71,79,3,11,29,31,41] [1739]
      [11,29,31] 29761119548615 9887 r22_2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def page22 : List Item := [item22_0,item22_1,item22_2]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem page22OK : page22.all verify = true := by
  simp [page22,item22_0OK,item22_1OK,item22_2OK]

end JuniperDirect

namespace JuniperDirect
open JuniperScope
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem both {l r : List Item} (a : l.all verify = true) (b : r.all verify = true) :
    (l ++ r).all verify = true := by simp [List.all_append,a,b]

def items : List Item := ((((page01 ++ page02) ++ (page03 ++ (page04 ++ page05))) ++ ((page06 ++ (page07 ++ page08)) ++ (page09 ++ (page10 ++ page11)))) ++ (((page12 ++ page13) ++ (page14 ++ (page15 ++ page16))) ++ ((page17 ++ (page18 ++ page19)) ++ (page20 ++ (page21 ++ page22)))))

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem verified : items.all verify = true := (both (both (both (both page01OK page02OK) (both page03OK (both page04OK page05OK))) (both (both page06OK (both page07OK page08OK)) (both page09OK (both page10OK page11OK)))) (both (both (both page12OK page13OK) (both page14OK (both page15OK page16OK))) (both (both page17OK (both page18OK page19OK)) (both page20OK (both page21OK page22OK)))))
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem alignment : items.map recordOf = records := by decide +kernel

end JuniperDirect

namespace JuniperOwner

abbrev A (P : Finset ℕ) : ℕ := ∏ p ∈ P, p
abbrev T (P : Finset ℕ) : ℕ := ∏ p ∈ P, (p-1)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem primeSet (L : List ℕ) :
    (JuniperHalf.primeList L).toFinset =
      {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61} ∪ L.toFinset := by
  change (([3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61] : List ℕ) ++ L).toFinset = _
  rw [List.toFinset_append]
  simp

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem products (ps : List ℕ) (nd : ps.Nodup) :
    A ps.toFinset = JuniperHalf.product ps ∧
    T ps.toFinset = JuniperHalf.predProd ps := by
  induction ps with
  | nil => simp [A, T, JuniperHalf.product, JuniperHalf.predProd]
  | cons p ps ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have h : p ∉ ps.toFinset := by simpa using fresh
    obtain ⟨a,t⟩ := ih tail
    constructor
    · change (∏ x ∈ (p :: ps).toFinset, x) = p * JuniperHalf.product ps
      rw [List.toFinset_cons, Finset.prod_insert h]
      exact congrArg (p * ·) a
    · change (∏ x ∈ (p :: ps).toFinset, (x-1)) = (p-1) * JuniperHalf.predProd ps
      rw [List.toFinset_cons, Finset.prod_insert h]
      exact congrArg ((p-1) * ·) t

-- The two filtered lists recover the sets themselves, including ownership of 3.
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem splitOwners (P Q : Finset ℕ) (dis : Disjoint P Q) (three : 3 ∈ P)
    (L : List ℕ) (hl : L ∈ JuniperSupport.lastFour)
    (span : P ∪ Q = (JuniperHalf.primeList L).toFinset) :
    ∃ keep : ℕ → Bool,
      (JuniperHalf.left keep L).toFinset = P ∧
      (JuniperHalf.right keep L).toFinset = Q ∧
      (JuniperHalf.left keep L).Nodup ∧ (JuniperHalf.right keep L).Nodup := by
  let keep : ℕ → Bool := fun p => decide (p ∈ P)
  let other : ℕ → Bool := fun p => !(keep p)
  have yes : keep 3 = true := decide_eq_true three
  have no : other 3 = false := by simp [other, yes]
  have other_iff (p : ℕ) : other p = true ↔ p ∉ P := by simp [other, keep]
  have l : (JuniperHalf.primeList L).filter keep = JuniperHalf.left keep L := by
    change (3 :: JuniperHalf.free L).filter keep = 3 :: (JuniperHalf.free L).filter keep
    simp [List.filter_cons, yes]
  have r : (JuniperHalf.primeList L).filter other = JuniperHalf.right keep L := by
    change (3 :: JuniperHalf.free L).filter other = (JuniperHalf.free L).filter other
    simp [List.filter_cons, no]
  have nd := (JuniperHalf.bounds L hl).1
  refine ⟨keep, ?_⟩
  rw [← l, ← r]
  refine ⟨?_, ?_, nd.filter keep, nd.filter other⟩
  · ext p
    simp only [List.mem_toFinset, List.mem_filter, keep, decide_eq_true_eq]
    refine ⟨fun h => h.2, fun hp => ⟨?_,hp⟩⟩
    apply List.mem_toFinset.mp
    rw [← span]
    exact Finset.mem_union.mpr (Or.inl hp)
  · ext p
    simp only [List.mem_toFinset, List.mem_filter, other_iff]
    constructor
    · rintro ⟨hp,hn⟩
      have hu := List.mem_toFinset.mpr hp
      rw [← span] at hu
      exact (Finset.mem_union.mp hu).resolve_left hn
    · intro hq
      refine ⟨?_, fun hp => Finset.disjoint_left.mp dis hp hq⟩
      apply List.mem_toFinset.mp
      rw [← span]
      exact Finset.mem_union.mpr (Or.inr hq)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem translate (P Q : Finset ℕ) (dis : Disjoint P Q) (three : 3 ∈ P)
    (card : (P ∪ Q).card = 21)
    (req : ∀ p : ℕ, p.Prime → 2 < p → p ≤ 61 → p ∈ P ∪ Q)
    (pr : ∀ p ∈ P ∪ Q, p.Prime ∧ 2 < p ∧ p ≤ 113)
    (ra : 2*T P < A P) (rb : 2*100000000000000*T Q ≤ 100000000000001*A Q) :
    ∃ L ∈ JuniperSupport.lastFour, ∃ keep : ℕ → Bool,
      A P = JuniperHalf.product (JuniperHalf.left keep L) ∧
      A Q = JuniperHalf.product (JuniperHalf.right keep L) ∧
      T P = JuniperHalf.predProd (JuniperHalf.left keep L) ∧
      T Q = JuniperHalf.predProd (JuniperHalf.right keep L) := by
  obtain ⟨L,hl,hu⟩ := JuniperSupport.cover P Q dis card req pr ra rb
  obtain ⟨keep,hP,hQ,ndP,ndQ⟩ := splitOwners P Q dis three L hl (hu.trans (primeSet L).symm)
  obtain ⟨a,t⟩ := products (JuniperHalf.left keep L) ndP
  obtain ⟨b,v⟩ := products (JuniperHalf.right keep L) ndQ
  rw [hP] at a t
  rw [hQ] at b v
  exact ⟨L,hl,keep,a,b,t,v⟩

end JuniperOwner

theorem OMA.solution : OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  refine Juniper.viaH2 ?_
  intro P Q dis three card req pr A B T V ra rb f g fd gd af bg a b rp rq tag
  intro u v up vp eq
  obtain ⟨L,hl,keep,hA,hB,hT,hV⟩ :=
    JuniperOwner.translate P Q dis three card req pr ra rb
  have work := JuniperBack.allTails L hl keep (a+b)
  dsimp only at work
  rw [← hA,← hB,← hT,← hV] at work
  have mem : (A,B,T,V) ∈ JuniperScope.records := work ra rb tag
  exact JuniperDirect.decode JuniperDirect.items JuniperDirect.verified JuniperDirect.alignment
    A B T V f g u v mem fd gd af bg tag eq
