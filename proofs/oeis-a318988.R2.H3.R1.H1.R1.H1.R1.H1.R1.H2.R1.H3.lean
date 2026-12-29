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
def code149 : Mask := ⟨511,529,0x6010d7601d94a2d4862a82c0c684a287f41e0008b0220d3893631ce74488a14ce30b8082444a8966be872d8ea8408e554244b9c84363d888b5c146258e56c89a,0x0⟩
def part149_0 : List Block := [
  ⟨⟨829696098,2385361503,724854637⟩,⟨0xa2b2111e1c57231594539e51c904e668,0x18194eba3b32d2b0a3a985ffc76626f3,0x3341a05cc54dccba49c6b11fd0b5bcbb,0x7979b5019d09a31a57b556838a9f0b0⟩,127⟩]
def data149 : List Block := part149_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done149 : checked 711146845 8846778423 2508258073 252 128 code149 data149 = true := by
  decide +kernel

def code154 : Mask := ⟨2047,2065,0x2069cee7a0194d4c1013854bc2224b3b850394f31020ac482cecb324555076e40b1863c5eb64a27a22913c131a29e5390130c2c2b448852848ba11c95b874480e8996a758481db71f26ba170248b00c14938b21975a217540d599a3500030ca6ed38360fc24c494a2b944b8b9a29407042d0c1a6041c8a26152018e102d82304100a920016d3d4942790034010bbd5a0b481a98108ac928f18e31a7d3f4ebd004430980904385270c6d0591192a042a16140060106027846219120d8087487f1ee0408402bb04815721302743a24a57e2f916290404504eb9919011c9e39c5121486a694046ab846d03c7814853551b84ccf01500245e0393c696880b50faa0b,0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000400000000000000000000000⟩
def part154_0 : List Block := [
  ⟨⟨78700173251,503274979382,916135076629⟩,⟨0xe7cd5815adb56bd255f8d2cfe717a5d2e5e9094866b791419aec68716b44424899aa3292f0875cc165287fdb9649be53a85c633b4f76e61b53b6e29a78a2e9a9,0xc5c8fdcc9c460e84815b8847ff846c22b99d11e8f24425773e61870d67d4418ec95ad373232d112b9147fa119be346da6f0ea87724335c6f422abccca7ef3c75,0xd0c388d6fd81adade7e1723ef12b569704a96cfda7167852a07fca47edeb02d1457396e98980173d469f047daf91bb736806b0b7bea186363339b7cfd6cb26d,0xb220afbaa1f0901415a48c50cb12231906704ea659985dee00a984b8bf460253c774c6b132f5a0b8e9fd90a71ef7b7006df04d666dd20cc21d17a88573a5b50⟩,511⟩,
  ⟨⟨184455506877,389314689414,942339806891⟩,⟨0x87b124c61bca41d50781a7521660b5fccb4b8d2d429ffea63a164475a7d7f730dcc7ec7b7e52a70dd64c2e8696f6f72d1fda80485dbc046e3ebcebccaf242ba0,0x853b55b77695b52454cd0e416918d95332e05eb579f367184c695c9e607def5b1cad9a46855855e4193066c0971732843096a3bdd6affc1a5b95939c32794beb,0x9f22a2848ade6c9a46ea1bd5fc95902546dc389835781bcfdfb57154c32941e41d154f6602f61ca0e65de178c9ee3994c67eb12c39684665231b22e7c76b543,0x9c4003c7bbc87c6c9bf12fb1de43375d0b977f04a9c816d177e665de0fe500f7cd16c64c05f0638a1c4777328cfd20408b4d37f77f8b3cf265fa7a2a318d21c⟩,511⟩,
  ⟨⟨112190823094,487547074679,781557186923⟩,⟨0x26f33b7a3a9bdde6939ac993cf4840ecce1b098b73c82ce53606669e6b2597c1ac029f1f0893a417c9bab15dcaca96a3ecb65e7d93554143d39f6b93c2010ac7,0x1cc60e627221e3470213dd4cf84742b4bc9ded437c02cad80ac1c67c66a9d1456789a0ac6372a875f2645aad86014beec88670610eec93bc5113cbd2fc9f4345,0x77c66e62a4b0b0ee9ba7fd18a1332307f240d9fab5bff93b04697e4ac8cc9908f5140121b529a9557d3b760936653fc930b04b794deb9b495ffdd433139c92f,0x587b4814353e23afa81e5931e21e4d3c26eb727db6f7097a24d5b869177fa7ceaac43a04e1c13459494d1488951ca67c7d66be7971cbf6690ff19fc847fb7f4⟩,509⟩,
  ⟨⟨481713399733,479974182926,197234450819⟩,⟨0xbafd7e31fba2920f180dead8604dbc2ed1fc9ff3cb2138bd00fdcdf44ae9f016f09225121d9d08a4674873a3e74260aed407e450328fd5390043388c9231cd9b,0x231c7e13ddb2b5b479670f8b7df210b599367948af9ba66ad975e3a688f44fa8a0a4696b8ca55e33b8686da1c522ccb6af0983ae4c137d1d47c4867432aa8878,0x13d43bc7c61292b0b5b13de1f1a0b7c606c8d97a08848c425927258cacd118746c3c13ad4119a0960caac79307419088fbe6a26f0ccbe5e48fca83579d5ae90f,0x3b92b1aae3beb5e235d1d6982d51b096b7c74aa4fca13d3913c5547294641c578e5c84f4738f27c8db2d0a7fa288a57788421f7bd3558d52a239c07b0a2ea2b⟩,511⟩,
  ⟨⟨240665909079,418043096496,625870378453⟩,⟨0xa2482d1f088097e3d389980173c723adc39dea530b670ae4b2aecb481145d9dde22e5231bb44ba67d6e5be2db75cf5e00e7f79f282f3b53baeee6c55bc81ec6b,0x66c09681b0dc40b9db86dd9a53cb8db8f808b99f547a5bda9d7a8c45734c76bcb9562ff0afeb7a6ac95c51d1c828640ebbef8da941e696d1891241e53a35e854,0x4a6c2806342a1a548a214582ca4a6f7d1879ebb8f5f41c23e6150c7535cba953b160290c05bd8266438377c515efe73ea866a367951898228fa06c49bd131e16,0x2f1f483db00b9880afc43ad6c9b1fdef60b13b376a3d28bf1c9718850604b9bb592705f2d9f42426deac160a8f8e78a6836d5f5080677db4ec09a1455442db65⟩,511⟩,
  ⟨⟨1714011119,569839262454,390259481073⟩,⟨0x65cb1218b23347c9ad713e3ad506b1d537f3a27eec4b8a7c3319adb81357d17cd1a1b927ebf7394cd33bbc9876f09dc554278a806e510e944ecf2f9646e2a4ad,0x22d6cd60ed81684a337d5994dc27eadabba6931ec9f9d4ccd3b567f2ab3d927dddea36a5336751709fa717fc905934235fc1874c690da06562cb08f54a7a7026,0x18c8b0cf2ca49b7e8850f561fadd5361faa436ee7f89b74006082a52b036182a1dd8bae703e0447041ff042bba2c313d6b75200142c9dfc5e7552111291bcaa8,0x87b7dbc1581781df935d2d6e6ee64605cc4b51e6572d27025931627713d86cc056f15a96df983b0b74843b0d07c6a12e416b433045020dcc934fd206001f5d5⟩,510⟩,
  ⟨⟨259149645839,346608226790,792007376977⟩,⟨0xaa9b3934ec3c1246e6ff25f95f67d274ebac7ce3469288986bfbc2d482a179d9f5db716384fa0e58ba73b205a3430292fbfde0664cf41d4a9e2892bc6d11a23f,0x93589fc7217f989045ce7578f6bfe07e638d2f3acd0c270b68aa23b5ec572acef62271646972eb54ec3b260670423127417c2ba4eb3787a9c4caa1b312eeeb28,0x41a6b786441799e75bb127508689b00895a1dfcce92d8ac28bf424093fd868e35701365b196368c495ee564e4aa548e7f84c499946c286a2a21955ec190ae8,0x38b351f4bf9d4a62b791d706316bc4cfa577245bfd6a8a17fa962bdb89019184b024a84df92d111762a4084a9779d8e01184ecf196727ea3590708af29117f⟩,511⟩,
  ⟨⟨136089085967,511567003322,467964751057⟩,⟨0x45b27045c78f8066916cde36530b6090a6a9c316dd9689f64cce45a1184683b1f6293dbcd55cce45c1138c6aee53b593641003d2cedae21412007f21d1a419ef,0x1e24e6b9b38b7f618414c4f17777d8c06ed173903e8fd8fabdea91e751018d9f904e4db2dcd3e3d07f88922b2074d2262766f36d920336f132d8c0209bedb464,0x13b231072a30e536f1c1acfedb3a0d65b09dbe1e8c3f579fa29199c287147f1d875570d0dcff85f7ccebd93cc539647b5311fa9c262810878c788528cf02d948,0x884c2d0b51a7db1f9d14bfe3081c3e978d4d15046bcea242d928e7b478e59652543be79703455964cd4cc831028c8eb99dc521cbd4ce90a45443eccda6f56ef⟩,510⟩,
  ⟨⟨137089754027,514417434748,443216178937⟩,⟨0x45507cd280118e09b6831480f853af12180e39befd2e5740a41264fac6cca8d427566c11212b9f2dd4a8a78e8eed87a4c1dc646dd7cc48fb347294ad15e847ce,0x1c51911090058852141053262710986467cc6e67922412bdb77f0bafdce73ba56d9b413de643abeaf9955d68cc9eab11170a2505b7c9123101f2656d46943793,0x8b7d61ce23041fa1303c49773d5b4ad39c2884e88e63979ed599b51b1dda367d922062f9e1d349ed729dadff8fc5575fc8351113a5dadca05f4679c4c823abd,0x38fd2e662d1ce95414cc6da4cf44742f24b21b52340cc03a530fff03e256c653eacccbc33e1b8edf0c82081608999ee05c4c43e11e43fedc696a55bfa8d269c⟩,510⟩]
def data154 : List Block := part154_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done154 : checked 36780133803061 8846778423 570425888371 9186 512 code154 data154 = true := by
  decide +kernel

def code647 : Mask := ⟨511,529,0x10d808230052e38e38032a562820a8924830815645cbaca45188cd0dcc5067430067401840ec0149c5391ad38ab0fa302031323b408004db117c645c425c7a00,0x800000000000000000000000000000000000000000000000000000⟩
def part647_0 : List Block := [
  ⟨⟨5932598015,5612813400,11205296637⟩,⟨0x7506cf8bc4a406a260f3b7a1a42e4293,0x548a1af74185961d4fd90f8f9fb3bb7d,0x6f50964665af8b9a83bf968bb27fddba,0x5069cd3e722de0a7c10d91c81463948b⟩,126⟩]
def data647 : List Block := part647_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done647 : checked 353059534765 277517487 9898494574 250 128 code647 data647 = true := by
  decide +kernel

def code1720 : Mask := ⟨511,529,0x68c830d01c42e300d7dd645820472161a24a2c322074068020c020a658162801c058081aff28830901842a24014b1205860470130a24a52220c542290b841150,0x40000000000000000000001000000004000000000000000000000000000000000000010⟩
def part1720_0 : List Block := [
  ⟨⟨196508317,164947119,172529466⟩,⟨0xfbeec423586578ff2d7e9c4c7da3dbe1,0x6975d1cb9f6656df6b60e2d93355d78c,0x9c4a2978b0376844e0afc1778ac9118f,0x416c72455ede6b34cb87d6d0e2b9e1d5⟩,127⟩,
  ⟨⟨53577402,204589443,359371417⟩,⟨0x68f3acad958517e20e4518eb4158c4f0,0x537b51c602f9186633b3acea4e3eff79,0x320a155306a00effc584c9956d791f19,0x27cd8206555695cd1bb9037c25ad4453⟩,126⟩,
  ⟨⟨278258,247162257,78509073⟩,⟨0x215744f7ef192336d80aa9a1ccf0fc5d,0x54b754977ccfef03062ea6a6d2c79cb,0x3f42d65fd59a779e8dbb0eb5b95865c,0xa0bd95a4333cd2f4e659a6f376cb79⟩,125⟩,
  ⟨⟨178006047,139702290,233667889⟩,⟨0xc56fa0de07d382bcbce5a72eb451727c,0x773d1658c5971b8acef67d1080d47d87,0x1c72e0ec1b5dc9890a35498a799785,0x112e63695f1a30cc16cf8614764457⟩,127⟩]
def data1720 : List Block := part1720_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done1720 : checked 142023874909 430287 247206446 1008 128 code1720 data1720 = true := by
  decide +kernel

def code2215 : Mask := ⟨511,529,0x65c98516344211a583a602032090c4b3472f509a015241054895c0ee0d06a49a0c38e18a8663921378b1914005a30c60ca569ac60a0321e071c5072840ea4224,0x800000000000000000000000000800000000⟩
def part2215_0 : List Block := [
  ⟨⟨2403664217,1333759416,4442057147⟩,⟨0xe0b275fd11fea6604351b8589abede21,0xcd3e658b0e92d118a605a1d8a2605239,0x51dcb71fb50639efd5db6daf823294fe,0x4ac65deabfefa05a21aad9be318cb0af⟩,127⟩]
def data2215 : List Block := part2215_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done2215 : checked 278891137765 44663047 3529324013 252 128 code2215 data2215 = true := by
  decide +kernel

def code2438 : Mask := ⟨511,529,0x3a4030c09202434057302048604e2160a06a92a00824279008d1048610063a118850008aee2c8a0c09a42834443d50010484e2171802a02922824219028d131b,0x8000000000000000000000⟩
def part2438_0 : List Block := [
  ⟨⟨7933598809,16735710596,18473584019⟩,⟨0x64731a7bedc01748e92b7e1894fe6fbd,0x31a0e4134101caaaec2fc71a98e7b41d,0x2d3ad017e7c5e30c3d243617691a44d9,0x1658aadbc0294c677a35ba982b77794e⟩,126⟩,
  ⟨⟨6130388607,14805083028,33840518629⟩,⟨0x628caf7fc2ab7b25cc5dc7f24f5e3513,0x5e0c23afc15708d1e88a1bc23790f188,0x14e8fd391eb10bfe0fbbb1159ad25cb8,0x13f47184ff9e01dfef215699b1cfba25⟩,126⟩,
  ⟨⟨10892770689,13675377303,21999000602⟩,⟨0x48ecee8c2b4d90f26cf5810229362dea,0x2ebaf5b41a31ab41d0d12da3c62421b3,0xc9b7939f4b6f41bf6a5f133cbd5db1d,0x814263109463ffb34b2ee602c25d0b7⟩,126⟩,
  ⟨⟨6610056214,18937756641,10288473279⟩,⟨0xd83364a3d5af4c57282a9c4fe31b23b8,0x382e48a445aa90c4cddd8bbaa0209199,0x449919fad44b94436c212c4d723cc617,0x11d355fbe19c1a01a6ceb1bf234b4b68⟩,127⟩]
def data2438 : List Block := part2438_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done2438 : checked 991538236860901 430287 20655411235 1008 128 code2438 data2438 = true := by
  decide +kernel

def code2625 : Mask := ⟨511,529,0x228800c08a022344d7202418284a2130206062b20820240038d1116c4816121148540898e7ac020d08a02e144127d645068452101a0621a9224240510b8d0217,0x0⟩
def part2625_0 : List Block := [
  ⟨⟨5954943387,2905168938,5866265965⟩,⟨0xc1e8123b755dc1d7d5d90af8ef4d0053,0x77d9dd994dda4b4810eee1ed8347e6b1,0x81db7895912200a38eefb9c56d34d8b9,0x504358891829f831b75cd6c1952c9d78⟩,127⟩]
def data2625 : List Block := part2625_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done2625 : checked 17958414443557 2415207 6585839982 252 128 code2625 data2625 = true := by
  decide +kernel

def code3036 : Mask := ⟨261,283,0xfa9b8f3c7adb7dafd3ce47aa61e5e38bf5a529656279b35bbbfe9f3f3a8efd149,0x800000000⟩
def part3036_0 : List Block := [
  ⟨⟨35693,883559,1696482⟩,⟨0x108a827ad75e0446823d07fb31a62221,0xf95554fb3b93c9c311dd3351fe27caa,0x3386f10234503de8b6b369b8aa03fe4,0x308b30ee5add39cbc44fc36e1a4e249⟩,124⟩]
def data3036 : List Block := part3036_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done3036 : checked 13981 60169447 917185 246 128 code3036 data3036 = true := by
  decide +kernel

def code3204 : Mask := ⟨511,529,0x60b802220c700346658a899abcb1614e7d1007b8c59c30a434a40f41e662012096295f2c548493a061944c0e6d922a4217064034a3dc29e623c80842c0c697dc,0x0⟩
def part3204_0 : List Block := [
  ⟨⟨6695981,112572385,64822802⟩,⟨0x2dbbd356df87ba355bac4d987ec58f23,0xd0e7db7aafa30fb7804f51d295b3f30,0x1e47cfededafbcf0c059405d987766a8,0x8a514ab81f6dd8062d7221aa6005b0b⟩,125⟩]
def data3204 : List Block := part3204_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done3204 : checked 13248781 989267927 114484034 248 128 code3204 data3204 = true := by
  decide +kernel

def code5702 : Mask := ⟨1029,1051,0xa6ed601447f500014ff8c427423ab2a8310166c119141b0090858502c8a9cca8c5b43a4e33d0218489e99a18105642c907844551176ca176984a0c6d0181c4a7901740e5710bcd8a0439cb8011ac0252294e153d145000f0d9833e11a8222e5406aa2ab89a6291c224948824bcd822c28d6c172840118b218f1a21cdb82000841,0x20000000000008000000000000000000000000000000000000000000000000000000000000000000⟩
def part5702_0 : List Block := [
  ⟨⟨8745888409,45165395481,58514012754⟩,⟨0xd8c2ed7511dde95f54f933685b14db9f0b7d6f5f50353d56a9aefac17bc8cc13,0x849032ab1e8405859b9e4f04b68184a51d5887d2de82bd0b6a22bf3471faa7f0,0xac43c9b0cf6e3c8141390617c1b9c1963355312414815e2799ed092ba748a5c7,0x6959cc6353d5c7173eaa30c6db2582e16cadf74a9cccfc13f786ece6445e064b⟩,255⟩,
  ⟨⟨2559337662,49229800635,50050724531⟩,⟨0x1625cd2ca6f3839b7a4ae208d9107540f9c6f3c4c31c96bbf61cf8e845cf23b8,0xb1d106a304efe0b18623b7f179bc11fb8b2d8b8d9b23d48ece191d57b01af9f,0x20644367cd29b67867bd8840c28ac083116a3a7f9e5abd0dd99a43a9ee45391,0x1040fef52378a6f8579b57ac10acb9f376fc1e979ac2348f2bd0284c6a73fce⟩,252⟩]
def data5702 : List Block := part5702_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done5702 : checked 99018583204021 25769607 50514057200 1012 256 code5702 data5702 = true := by
  decide +kernel

def code6478 : Mask := ⟨511,529,0x684020d08840e044978d2058e8030120a2085aa2287423001890347d0112381348184898ceac881809c400300d73c6418680d0040a22a24902c60239030d1248,0x0⟩
def part6478_0 : List Block := [
  ⟨⟨520027497,10796398657,13258133818⟩,⟨0xf403a37b322766794a7232fa52efb2dd,0x93ac952a302972661475e6610298b56a,0x9cfaf7031a91d1e98d44560a3a198de5,0x5f009da3623a7714d961d3fad1fdcc6f⟩,127⟩,
  ⟨⟨3391867767,9383418743,10439166038⟩,⟨0x356b2660d1c4aa89d351e50422d1e8ed,0x1b359f4764d25a5b3c6974462fe25dc0,0x1449cd2f4d649f414125819c661996b,0xa55886be7a7612483e6655fcbe4f5b⟩,125⟩]
def data6478 : List Block := part6478_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done6478 : checked 2051819058685 60169447 11111112370 502 128 code6478 data6478 = true := by
  decide +kernel

def code10373 : Mask := ⟨511,529,0x50c0b1100640c140d7bd2458804d00712262dc820820231030d1046b001622104058481a2c208a1101e408004573d6448e84f2171a22b02b208640380b0c0358,0x80000000000000000000004000⟩
def part10373_0 : List Block := [
  ⟨⟨11708613217,435577793672,288839886563⟩,⟨0xa9ca077027b9ae2cc8394045cd4a757,0x380beafc0eea8bd790846ed05cca22f,0x1c058fc20e92baf115105af6ee68a0f,0x93ff4e6a38044c0f19b0c3ae3bd00e⟩,123⟩,
  ⟨⟨120905114010,366745222035,484742696353⟩,⟨0x5d6c8ae4070d159e4973664285feb01b,0x382c7aab81c95f7d0affa957c6be27a1,0x14006b89431b625eae0884dee301661,0xc06cb1e66826a434eb4128da002e00⟩,126⟩,
  ⟨⟨267148378297,209563373104,558465383387⟩,⟨0xbb6eb8b5e584266e7a4cf38ba2306954,0xa148cec94d80ea2285fd11cc1b07fda5,0x1c1c08d28dd9f97d01efd6547ca56b21,0x183023989da97140cf4c151cb248840d⟩,127⟩]
def data10373 : List Block := part10373_0
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done10373 : checked 448793314354316365 430287 439442748095 750 128 code10373 data10373 = true := by
  decide +kernel
end HazelLite.JuniperBase

namespace Juniper
open Jade
namespace C149
private def s0 : Term := ⟨0x18bc17c92ab4ff42f4ebb74af5edba14221498e40bd7a27b4fb00891e8c93f13e874a42c39d36a73040e3f5483473c60da7df6c5c6099ad81976623d479571f08de08e61c836,0x171b7b133e59e10bd29b6ce890451fd87d264a88d7c19acaaf1f13d353d728aaff98b8ba02d0bcffae35a6ea95cfde3b3adf707b1b36a781b8c2e6f851c61c72805bf7f3a411,0x2679695aad58c1de611f786c205a3eab6c96e532c55e2473d986d51c63706e4b44f692d5e2034010d1216dc265d767288ee584a363c8b695092b2b70906716bb314c1d3ed350,2674353865,1981⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 6291358563930525435 s0 :=
  beginState 6291358563930525435 0x12e890490c22265f0add8ead580a124d0d50d809beca591cd2bc4284f492688c9f207d1770fc607d187497855e589d609b66d10bfcc36bf5633ebaddfc706d2dad449f56ff340d7a0bb38007d461b6499dfb2a2236121c144aa363ddbb051b7d91a7d31abf676dab808f0de3c843de06e2ea6771c742d39b46e61f3c74f480efe40e793c77b6a02785d5c0ab4e8705196dd8ad1b29cc17be25f5b5351931dca31608b560d5d4caa53e4684fa2a4695d79d8933ebaa5876ec20560e89bec94ea9b83640a96d5657569fa5f11513f10111a557ae7f3a1755ebb93b35c8a63be4e9e764613155ebdf8dab63999431e8f0f86df23fa269b186de0aeac796 0x2060a54a91f2d4a167068b97e7dccdb681bc968d7183be44575016aab52bfcd79f1b154d804fc69d642831794c42736b28f9eb837403b1c4238193173a54464af36cfb41547df67249c1f170d8b9735cf6c076939d862957dae75852a2538a2c8d44db1c445f1ebc59ced2396955daacc0362d86084d06eac86c298d95caae748a171d7292538fbe8cd4834604219275a20cdefdf46e1828fa028774cdefa2eec713d3c8236d716453c094a663ebee4d2db1873427d134aa5744fa75135719d001e9400e3b3447317a974bad2a2948f74b3709c3dd6547588667b55883de190957ffb4e7ac2919484d1cf7ef2b2fca977b94bfef1ae2c7b1 s0 (by decide +kernel)
private def s1 : Term := ⟨0x6131162e5606dfced1d47515b1c564c49fff0e17b756497bdccd77d504737a5ffcb46118e438678fb85214ee9f1ab74b9e7b2b1a9fe12e3b3cd270318f81,0x75582e5947643855069ecd78ec5636a4999e68a85ad835c7853e264dcd2f63ad3ceb359998b8b63578f3900fe212f7e406ba840357787f6653c1ad10dde,0x633b6ca32a068c2e3f0c898872d30aecf88e0c76877f843240fae359870e3be561a20a97e6e37814b1e7ff74a2f0ff50d377122d754ba12f263806f22250,-4124671115,3899⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 6291358563930525435 s1 :=
  jump 6291358563930525435 104946483165282985678633501173434046880389225465509971145466890793599289500375 41840384874511202478666310730915157391309699115301211033578067897270 7152168595240438225 63 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0xc2f028d36db7318b444f2abff905dc5f16c41402540b9987c14b51b42c1640b9308efc6224e9d22a5a758e677f5a1f1cf5d6d51916d,0xf05eb4f7724967680cf34cc6f918bbfda54bbf5bc7847c6b06c35ef68895de9123ed15fb20ead4a8d2047cc660d2aeed6e14313687e,0x6b9866b2f7db79af7561ae2011fd804ea15852e2862c18e16303fa32634c253fab3fc69685f8a3d63bc75d7d81693d636685bbead0d0,-757349571,7734⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 6291358563930525435 s2 :=
  jump 6291358563930525435 6734778809166665590008586497509429201437995200180989547029161088886917746705 2685042213148236034316848853641975144612186788918236497501997496890 17012911806915343225 64 s1 s2 l1 (by decide +kernel)
private def s3 : Term := ⟨0xa34c039094bcc598e51a000aa739151d082b5582f97ee6a98f13074f5449e6e6a884356afd6cc9e2957b97e92c6e0,0x274aa54d3ba10990235983066bc36c9838f6ab66d352f037f5105fe179e9889ebe2003414cab24c5f6411fe162ed1,0xd845a3478c355f231dcfe8fc14285dd538069f4ebb9f0c47442355f9001a675025da4ef82a60126aea363e06f3650,-2612131931,15409⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l3 : State 6291358563930525435 s3 :=
  jump 6291358563930525435 26145004115734234768600972144184739232012567359239392304177636742832282549788 10423570202206404651724528524154468439615574237358519704552732184677 573578372693884041 59 s2 s3 l2 (by decide +kernel)
private def s4 : Term := ⟨0x172bd24484e97a354c60bc2b2b76e62efbaeae761e7a51406270cc86853adc4eac4a5beadd44c1,0x593b511268c0b8a57634aa4dc4112d437ea8b27486226acc56d24e54269b316cf0a0373150dea,0x248b214d85accc885125924ce26f6e943f166f3d32a0a7b116421f5414e7c764e499c8b1259ed0,2251675189,30755⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l4 : State 6291358563930525435 s4 :=
  jump 6291358563930525435 1033094689056022128657323522973694391125374049168321987370870985677196667 411877350228507648008115305136956762595277357439607926281657774 6823233224949788761 63 s3 s4 l3 (by decide +kernel)
private def s5 : Term := ⟨0xb2bcb8753c50bb90daf633a71eee17824816c5e4506a889c8d7cef903e4b0,0x42d97e2430f22a9ff79c1c9f8b29778f539b4926d646502f713283c4b2bb8b,0x84f588506270c9ed76e0907a261bf005db8ef3f95b991ead1037ca4f843950,-251569731,61447⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l5 : State 6291358563930525435 s5 :=
  jump 6291358563930525435 57993225446743520566809864241826464803340832981346123063176779536591991781772 23120916486401470572163083667848864342491080798755282610608222462431 5070041156758185721 63 s4 s5 l4 (by decide +kernel)
private def s6 : Term := ⟨0x451894757c518469c02fe24ded47b80f4dc51332a19dd7,0x34ba8658aa79d79089e2e1ef949ec8c16c6f4a8fa3d53065,0x97626742af88da9d47cb100f889a7bf25cd7a64be3a26ad0,2166591310,122838⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l6 : State 6291358563930525435 s6 :=
  jump 6291358563930525435 3005994226650209664168934421459149565365994678889335173120243180697290725 1198438971752124941779325608892231023095192636986118690583455183 63287329555412361 56 s5 s6 l5 (by decide +kernel)
private def s7 : Term := ⟨0x17d13a3b026139fbfb47875a52dc9ff7,0xde192890121b98763bfea1233324bdf,0x252e7663718aca17bb96d94bee8be2df4,-1203929474,245613⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l7 : State 6291358563930525435 s7 :=
  jump 6291358563930525435 12753588632729990260178277937568940278688264983520027562403204351277557649190 5084639721411240219208180119027003193250362989856247452772545491250 4694117904567516100 63 s6 s7 l6 (by decide +kernel)
private def s8 : Term := ⟨0x19ae53310e1f11ecbf,0x4d47fc93279817a83,0x1d9331fd73f5f8bffd,-1422293690,491165⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l8 : State 6291358563930525435 s8 :=
  jump 6291358563930525435 4230825771975361423917702543207438626206288055401995969698126626375613502370 1686758558242086142307115135961862667311449983965836373877802020642 1449446178365916676 61 s7 s8 l7 (by decide +kernel)
end C149

namespace C154
private def s0 : Term := ⟨0x65367f05010bec80420aa1a1e4c56ba9d12f21a4b588d69d97fc674b39e4f87767ef9a7ce877ff3facf8c5f75365c311f98a1026f4e7109be27af45d22d06150bf30ada23093aabea67078d1b95b1dd3285dc762de173d4ebbaaf287195018a38975a6f077effd34d919ea3f874b97c9,0x1d78908aaf00bbe100bf8b04811c2b2274cf44bfa9335d499636acb4503e25956810179dc0e6ea134a823b2ad4b672b0c127b4d64981ff6e18650ed0dada6c60c2d15583ad8d81b9a29445b1d78ef604a5c81ce7a60600fe73ff83db77977c27af98a1b825faae3d47ae1be3e3d2f1d3e,0x39be021e3cc3ab2025dedd80eb7b9d3d5bdaa18d811447d62e2ec0327f6f24ce360f63ef7e082d1cb34911dc263f57002336cfb528c9aa125e7c444c52c871928224197b6f221a6db09e197017506de192888847f31f7419b5b31fd403335dc1275b650d665fc4521e6659ab0285fb7c0,723988208581,2066⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 325385694123972986152803 s0 :=
  beginState 325385694123972986152803 0x42320d063de68099cdce64e1be09ef4619649e9eb0eff903ce49022319ef10b2213a7b8c31fdf3c047d3c23c44df48a6309d7259acdaa282ef068798627d66f93d8fcd56a75a8ecd67c1114f555643b3632239a3efe86fed9006451a5bbe8d5789d3c9c81cb7a6e03a39d5c2c8e0544d17db00a57a4b993eb87bea51e2b1f989bd245ccaa6e9f8ecab308279c534909347c895e70c294d0a5fcac6d9df3908c4858c814e71186306103ceea3260b3c9828b3191970180d59c27674edac34974b30a56f3ea84d5f2bcb376f55789ace0e859685cc8278842305ce7f9cf047352300f1990855f11cf1eb5f0ccd206c5443e458fe4352ae98dd011532d80c5c803ed3b1ba94ed24109 0x7f97faf54fa2f849cb3d4b8afec3e3bbe74fab902d2e1c98b1365cfbeac0ec421aee97f522277ebb00b303dd652b79d7188ad03aaac8a0819e6a97a3f99f73d483d668fd2bba49c724c1b8890b9979c767a0aac95d6a6e4ebbf94392008c6cccaf614851e53b69040be0fd759bbc8554c3025fe7c3ff7a42853e9f3444cee4dae024d0512f56886f706c83c8ee1f43b41ddd50784bd7f6ab24bacf3d2ba5101014b3683d30a3d78ed2645284da81fbf337d1c0ee09ed6a90427708335128287c26d5b12fa395982d503e0b40f07a9c003b0f168b71dc647219fe33497092e841e4e2a9fffe974d545183be4483bf8877c70c2579ac993e1c4071d9240e055bf65af3e s0 (by decide +kernel)
private def s1 : Term := ⟨0x7c263ed4b625fc7ed93b9b5db590fe48bcdc9e9c46e3608b41aeac80e94e3414d5c5b5e28b4d4617d0c49a18ccf8049d7e6e9666ba530ab1220461975bbd5d1488fa16f23418b3cfbd4927726ca7b32b9a1854c559c1ba6b163a06516e8a0eac66469f7c657ff,0x26f3ecf20a27299c0bd64f44afce25ed15206c974cfcbae60d766f3708aaf80bba5b70ebf13ae256e308efd15c80f0f2b8ed8c699fc27f146cd677cb1646338e387b015bb290d1ab8525a0219c8dd8286b0af1f020507a53870fa0e13e56a977c1e4019ff5321,0x852d6243fc3875237d57f0db76e316e788d1a0f1154fb467b219576eff7a1cff725e6740d719b95442724b4f4e8908b537d1a64a88f794634249cbbfc793ab7d687c902497cd0b2b86e1a463f0227cd800fc283df0fa5480a47d956bc1d1b950a8d0bdd48cdc0,464939042782,4053⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 325385694123972986152803 s1 :=
  jump 325385694123972986152803 161785939378799348285959266123266580033516419037463843754170381390344447725688847 283623065988097758823200591979606367893925601899630434737450275415513 524158926164325562033561 79 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0x6379679dc31f2d20bc89dd4bb51c01eb28bd662da897bacdae7abc6712238c512d72a415631e3a88457fd27da1e2a61c775df0dec28b5a879506812ebc8062899e162c561fb9505b40886d7586e224d50997e8e949bb30d749fff44ef,0x18ea69f8b120785d2c628d83d15e07176b4941dc54f9790ebff774687246644429dad6c63ca3b0b12c992001eec133e2379d49a2179824201cb7586cd081ca5ccded216a620494981c1275a1a50e639c66d5413e50f527fce63d3a295f,0x2e8cbf68b38e1fc63ded5216c56ab436b21ad237d9d1aeb057ea3ddf3b14e54130a25ad2ace8162a30aea7013d645097b0a85f4c6143a1b2129f60cbdc59ed313248ce86f1e49c5da63eb0d0a19a5a6d926712321df843b4813de19570,803968995454,8028⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 325385694123972986152803 s2 :=
  jump 325385694123972986152803 59124203093215829989532301915431919731284477895847655237758594089857468786913014 103649228231994789560433300268637150747070786259730237440189037082010 216168313503042426299524 78 s1 s2 l1 (by decide +kernel)
private def s3 : Term := ⟨0x2f187aaf25f6e376947f60b49623dd4770616c8c4fcac0557e91151404ecbc908f7825ba644f1a9f1d482a8dec277080a1543499ef05121f4a1d96754a4683ee5f657f54ca569947a6619e59daf382b59f0e44,0x5089a26ae8bbc3c97ca02afefd8f5f87bcfd599323444b9b5a5a2ac12877ec51741a1789dfa17e926574e45ffe718473da82d03b9d7d833d1f6aab6c813d6e0f237eb7fa512a2548369746d8880e41bbb6110f,0x5710651ed2d7c5821c1b5e3d2f8f0bc9c8d09c82e228e7b40265d513b2f35bf8e255a794b9dfd50eb68d4889de16c2cc46698b4619ff93796fffac80c7c4d2d9a77db715f21e57a7e7187b6e0438669ae5135c,95292113533,15976⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l3 : State 325385694123972986152803 s3 :=
  jump 325385694123972986152803 1086302075709355866052656575711135094386405104893244984140500456310878993562326470 1904370222065763127321532034858892980261391948182470673886916761519068 646366145651313872666116 80 s2 s3 l2 (by decide +kernel)
private def s4 : Term := ⟨0x253a59e43ef64f569f75ab4ca5691de6f91239f8f7fc0d6409092d16a0f3e830b8359b257c4efd9df32f01cff4ae63ba1c1a3c2f8a4e7188420dff5079b5dcb703f40af627c157c355dc,0xc406422baf1ece6eac6083f39317b9954fc2f9c74bd2e6e0138355e8132908a1d2db283dd1fe0cc83fc06a5507639966d093734f53bf3b97af331eaf2945e2b8cdf8ddc0265e418ff07,0x2d4718ffb63c2ea468d855fea0a43767a4ce96392f3857890e53c02a2d8c04c96d06d7d5b209178cb66c484a2858b42c44683f276cfd8641c4c7fc68de61960150265ba88295a1207b7c,421148591997,31879⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l4 : State 325385694123972986152803 s4 :=
  jump 325385694123972986152803 2736783160391086141536308007454472176836957104523001536419223392727142724981796 4797789189067390703693421843716308728864841305981502991789496766981 9080586901586161742089 73 s3 s4 l3 (by decide +kernel)
private def s5 : Term := ⟨0x124f16c2ac3da5d51fffc65d1b24b54600c675723de8846667679bead98535a2a5069c0127982d119a47ca9c3f342d052c1e0ff108b7d336a8434a3835a1f0595,0x102c8197073a31e6619228bbf7d5c19578643e695949e47df226ab6b4247bb9ea105c6efab325c92c5652bb5fcb90c92392beae02c1883fb00e2eb9d6a0cc4bb2,0x1349cce5da11350f0404fca40d0a875472e2be79dba6ab57ffdcfbd41bfb00f6edc64712d6696a7e5da7a75b96d2dbdad660f86a04642d0d3aa27dc909fd8529c,-758302711067,63680⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l5 : State 325385694123972986152803 s5 :=
  jump 325385694123972986152803 82644316000474298682716695389071889163511244692529237751115669923799189712729915 144881776380224260368644067538687611359893694868072475175785737286974 177366136541055572448009 78 s4 s5 l4 (by decide +kernel)
private def s6 : Term := ⟨0x104e071687b681b87036a4442aeaa7cc39e480c95efc123e538eace6796af93a1a29a795d948f0b0c81f199584b93efc2561936c8c336,0x288860b38d33f3b27184a469dd5d6b137e04f200a76e518727b863fe04f298a35d0eb7ff67854e1da818df502a617e4f170b03f1b10c1,0x288d35b0491e58ded9bcf4e56f1ad8bd3229d08f4975dcb3fe430d34a8d247a1c34e9f124e245a05268fbd0395d1da905292a562dc5fc,539635074001,127281⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l6 : State 325385694123972986152803 s6 :=
  jump 325385694123972986152803 472150592204358496247583276943386413603379254126909369082796908250243257674029366 827715925643933443739338902168311513007387685150828583779868251877533 575023001611562084278489 79 s5 s6 l5 (by decide +kernel)
private def s7 : Term := ⟨0x1e5e6258449b8d9763202a238acd93fe2d02feba0d84d6c0c2408f620b6f5136ba0789bee31df62a4ca76bc98,0xa5bcc2c26b648d698dffe2f3e9f8e6f06c7705acd19fbdfb3cad6305d1170919a2f12815303ed833af81abfbb,0xa85906165cf0c50af9f1c780dfae169563ca33ff3261c213e03b64534d4fd90521e24fe0293e2ba7b209ab87c,77745882229,254484⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l7 : State 325385694123972986152803 s7 :=
  jump 325385694123972986152803 512530085951500097838610211492697110468827954678205588621866215262534902925754284 898504251647943913089514045277101152665652873470595149471779732078653 291206013092064746148001 78 s6 s7 l6 (by decide +kernel)
private def s8 : Term := ⟨0x6878dd684bfaaacac160cf8b9a1065a090a428531c90f4f2eba4c4927cc9f760c0eeadd,0x4265fa76f3ba1e61cdbc2ecd27b46658fae877707e41d9da60ab30aed7e382e1db08bfe,0x8386b3ca111a7432772e8d00b51788ab76c8d7cf9a6f1194dff57916c2f3c0013a4e95c,392621174773,508895⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l8 : State 325385694123972986152803 s8 :=
  jump 325385694123972986152803 27316337365283168356170944221115418272176876244895453515542590845103055506326891 47887618570900959609098551550854964420334526775677717891067471641414 6044422203565538008441 73 s7 s8 l7 (by decide +kernel)
private def s9 : Term := ⟨0x9467fc643816586f842483259f6482e54390f78875f86f4b457,0x1758e57308d1c759f7742dc5e95a68cef2861901a495e9f8a79b,0x4077d13f0780dd157472d7ddca0a85c285a5d9edda709799753c,114684092902,1017712⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l9 : State 325385694123972986152803 s9 :=
  jump 325385694123972986152803 115436653064318464914568837910705319313685110531686462649048580068835685858191719 202369239225721633338238772453333722191593723176118717980107387662499 154151386880130611601529 78 s8 s9 l8 (by decide +kernel)
private def s10 : Term := ⟨0xc7a832beff544d9df4d5d28e5247c6958,0x738a987162ddcdbf6fc9100859f06bceb,0x1725ac7400807d6cc019fa908a833dd737,-244996894523,2035350⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l10 : State 325385694123972986152803 s10 :=
  jump 325385694123972986152803 22635099813667234859007582979659491906279425219737355628459412873914197208538016 39681052832828472720577221620238616381543650364416832185897280140046 13152441164754566781604 74 s9 s10 l9 (by decide +kernel)
private def s11 : Term := ⟨0x8c506dd982bd2f,0x13d50037aa74560,0x1d2344bd17c874f,17693556846,4070624⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l11 : State 325385694123972986152803 s11 :=
  jump 325385694123972986152803 184726897934433071888577020312045347597620077240591382151813142168608807467826281 323840312475880931872539882728153517672436126147251599818283911862903 60023478325913987397529 76 s10 s11 l10 (by decide +kernel)
end C154

namespace C647
private def s0 : Term := ⟨0x37c102fbdc91628b133ce0d6322022a45de4ce233dc98d7d985882ecbb459e0d6bf8bcbdcf9145fad98945bdd59581221049fb850380e857e1368083b40d99729ece6c3d50809aadf2f7,0x8870581911c3dee4119c5963af1ce91bbb68ffe09875c38b777fdcb925165fe50e11d780e6ca5365a652901f4bcb63e8d14749cacd8fe83f4161d4fb2f5bb374ffd685e1db1d742fb3ab,0xe80ed4e9fdabf48c9646f6b81c3f6e4915952166cf3b7a473ed94b74faaa5fa9571ddee81df0d514f8781b8b3546012f8f979d45439b94ba0860bc6af1309a37386aa2632e3886ecd2f0,5683580646,3517⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 97980194849371935555 s0 :=
  beginState 97980194849371935555 0x6d9daf62d0f58957e3a67f1fe7907dc744f66902c54f949a6180d045931405c2feaac38ef057328e9a3bfa32f93e0f1dcbf309bfe408fc2689a58577e0243bcb74d31ac9e9c732b3fadd33ba6c9cbc7525bbfa3c44b766eb677c7377472997fb1112d56a6f0fa79ec16c5d58c2a3521b7c5c2561c11efb8676ee0075132a5e99800d87a0a0424c7291366a0e754e6205068eb5cb7e4f391e8f364398c6db3a495d5589a9c5911bb92d8a2d4ec0d64942e6b5f33ef5846374650a31cb09209dcd991aa6da99fb63872648f791699782735f29e1fb54f3b82eb3625f126dd8b191489f5cb2e16a58b85c8bb0b20a43c3dfab4394c4981cb791e6824ed0a71c70c838ee7e572b5876ee66e3400b4e4d8b64a17931717eb51e05d764cb2a6688ca683b76586b15597b292cb3c1203133db62d1484d338296c490982d555f81ab0e16dffd0b45f4f0754dd5e262559341685a805f256b40cc6192599a6a14902fbaa5721d767c22902e57d099cdf0394f8faf70814c2365ab21e80942c867c25d9ae3bda81d18141831c11ce597de8d5726ae906cc4825585f5dc919c7a87d4f78ecd13d2aa47c4fd787f0649edb4896ccd921fbfc865d8c43d6a2bbd3f97 0x2f8ffeb3e2e4e478dfbd652c1af111aabdac1c1aace1f08e61a172b7f74f5602b7036997bf70c0a32cf45b209b967b359e512f8a841568708959389bc562a49aff18b912addf482f6eccaaa8ab2e61770ca8aa103f3be8def142c4478893ad0053f61e70973e9e7eb201e7be81162ad7d6b003f9d94157f0d48539bab1cca11c70206dacbb310740ecc3caedf43be4141c2f8b180ef038215818f112758e09acbcd8f590ad3d9677eb73ad1289eac3157de28b41bdbf6775973b8e929273b29acb721e7d33437e19fd3794ca086e8e3f3f0de2729866dbe835958daf2f3f60791c1b9c6a20a410d1f981eb6d74f8838aa548fc80592900b317316565413ba826d42adc22f724c854be531a9e58991a9c99ac873f43aeaec8f454d9cb7265d3b74b52e31e4ec0373209e5067cb317df2ddc7616f47f4d3e115a1cfd5c938d51065b3c53e2cb1c1364de32e274df00a5630ab9628d24edc0f9b40f35fb23883cb7aaf3fe274cb569fe068c24fd8525bc1d38a4cc3c2f09577f1969c339063c8e404c51ee3b0a1b1e92dfc6b4b0bfa12d4a7230bfe5fe5db4f443c3fb8b91e7647becbad35ad2690ef35451f96f1992d5b39bc9e5a272a9a0cb s0 (by decide +kernel)
private def s1 : Term := ⟨0x3b2fff256dd714326650a8cd4dba97ed1e5ed341db04f6ddcc4fe2a0e49ec8e200aaebab937ec5c534f35ee3e648a28ce5a835d2c6983f48e812baa2379d09c01d6d,0x12caf9eb2c9737ece70a7ab0a7b86213482eb5e85fcd6fcbde02a69d3f74268758010e30a93190e12a5ecb3c78ea9cb76093a12ae17b0b76442caf7eda733d7e6cc,0x84846418dd7c827e24a17e80eec5807b4d9fe4024f44210cf42642137fc576d9431183efe4e5c670613ca0070b50d1dbf4e8f73190d5a3bd00d1ee31ee9d41df2c5c,14667874321,6969⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 97980194849371935555 s1 :=
  jump 97980194849371935555 344999776707373811076883227034706062998513819511258712442067377711584584141116 34853762266246034908966555308913686154889917319987925176775573026742 32303088959585777316 65 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0xd63989d6aa710f91d8dafec3d356f0638dcf74f475e38729d9a2ad1e959ca9e4b19019bd5654227299f4a0606dcdbc97cd928b0eaf2be575e0,0x3069eb106f0f332c8d2047f8fa84ae454776fa5cba022880847bf18f012a0f1c4e00ed9a9f4d6629c8f1e10beb8a3f6e38a0a0ca2491d38d7bf,0xb5cb09d0e32895eccf8e643cb484571ac29c03f16c69b1c325234952a3a5bf0f7147b6071a1373bead37dd243b7efe1318f97eb0bbbb463b4dc,4633074069,13870⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 97980194849371935555 s2 :=
  jump 97980194849371935555 130641861564755014635321374842085809764578368931564107165448450022532019220672 13198154585647521100758100454508106867512452886495847296523661001371 215146537096651211041 68 s1 s2 l1 (by decide +kernel)
private def s3 : Term := ⟨0x5864f5d20703113dda37ab6e99048c30e661a14c78d5840be31093d2852ae733419613a31be6795bfb7c1458d4498ede019,0x69a4db3140d80780dc922d206cd4291937c7ae5b5925b14a2042247054e6a82b4bf5baee8fbaca39f353deb487b68d2b4b9,0x9c3a598d523daf1d5e30b4829b0d9144386898819584cf3fde248c66989d743891076a39e88e95c119681b349eaba4fd5bc,18610168630,27675⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l3 : State 97980194849371935555 s3 :=
  jump 97980194849371935555 207040747571725627043324854712767205251500565334430745690826389260955565578335 20916387437002499226422403189507086410255007696806221053174375660787 21465375328840216761 65 s2 s3 l2 (by decide +kernel)
private def s4 : Term := ⟨0x4ca0dc12f3546fd6d19831c60c02ddc7f1f6c50956307e2b5658890ec4cd85c64bcedd5c10fac09878,0x15da01095056f8dafcfc2303a1d7e495b28db60b8f475537bdb7855c0de4fb1311fcd3ca4551fc4148,0x8522fe496562d002a6020ea83673daf9121e12e2543d6529045fff33f64b74a1d23c602a00280c0e87,-9933330755,55281⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l4 : State 97980194849371935555 s4 :=
  jump 97980194849371935555 684554176024300746209434635667285271600698126205010441394999523302331230600 69157402759000005605331340096962207193973022287011903376124936070 346338376437036076900 69 s3 s4 l3 (by decide +kernel)
private def s5 : Term := ⟨0x1460dffc0612b0454f45f70f241bd999ab5395c3d66313a9daf1394f3669779295,0x836c9ba9c089fda26126d15a9831524ecc7727221a3b0f8f13dfd8e0912ec5f5,0x18e3e18b3f010f13a17e2d942b1254cf0da0a8781480262eb458020c029703f18f,-15914951855,110495⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l5 : State 97980194849371935555 s5 :=
  jump 97980194849371935555 1858367353568133566156381093666114155285893038378609110984682662279837083457150 187742422800333772604337018315568024605480509558769297133493415695605 98671059888228870025 67 s4 s5 l4 (by decide +kernel)
private def s6 : Term := ⟨0xf1e381a499a8299225beaae750655cf88c2c27fcc439badd,0x17d7a24d256054556f1d76288e03b771c3a9cf8064caab2fa,0x1d0101152965648bc4b2fa153e102237ce66cd0cc1dde532f,-9700448579,220922⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l6 : State 97980194849371935555 s6 :=
  jump 97980194849371935555 7538676632984795446414985515209484112627777236384391790338294965688388331420 761598299209972474530769856211326930837467738579388622570408765815 253285692546967941025 68 s5 s6 l5 (by decide +kernel)
private def s7 : Term := ⟨0xbc8bcdad327b5c537fe58e3af8644f7,0x241e8c78db6f6167a67f480221ff6818,0x5af91a8c6fc71d2a0bee5d4c64e13ef7,2974167609,441777⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l7 : State 97980194849371935555 s7 :=
  jump 97980194849371935555 186668805785072783202213063647244429861027547830371719844903926262584945424262 18858302580512718805524137228562911334973695133564142297459596640785 94098702633823119241 67 s6 s7 l6 (by decide +kernel)
private def s8 : Term := ⟨0x70f6174dc7fa9ce9,0x3b256bf7c2040e4a,0xbdb709bf48b73427,555034974,883491⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l8 : State 97980194849371935555 s8 :=
  jump 97980194849371935555 8348359359910101724805311773128208938744559960248677903849848528562857508707 843396871790721814945329430149640522852677041868721919582640051621 8845672966424776881 63 s7 s8 l7 (by decide +kernel)
end C647

namespace C1538
private def s0 : Term := ⟨0x67593f7ceb9f2dedb5c,0x2acf409ac0e04a8f95c,0x148fb71913859d3d426f,3774,513⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 93797042955 s0 :=
  beginState 93797042955 0xa1d0ab4e02ea281af1dc2bbb1b347531616508b5cbbc5b4f86fd92361a576a7c4fe4706b918497b1d5467723ff001907b8f1f8cdcc16358e7dfbef3e62ab00632f5df 0x22a04c973e38d290545af5c67209d7b18298e861713cb928a41e663b58d2d74f2c036eaf90a15d143b3fc324ff7c7903259fb36c115e17f6fe465bc8e0192dc6d s0 (by decide +kernel)
end C1538

namespace C1720
private def s0 : Term := ⟨0x15f2a9e0febfeae3515b,0x8c7e774739d19cde5c1,0x3528b10fc0c2624effad,860574,1608⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 61111027062968883 s0 :=
  beginState 61111027062968883 0x1a10eeb2a612dfbc3995a810be849a50fd8c6e83c84bf7804e020e6e893cdab77467daeb35304fd6929fb1b6e22e9b2ac8411f11bc1d138d880899b3d7af8b954c87c1afcf96f82856009f703c220bbc6c9108f4fdd6599e3a782f67c8a5856fa2926f29f86080a6c5ee62b2e758975ddef314a61f2a1f32966919020afae34c60abbe37b09373f7845c1f6ccd606b6c0d6e017d5fc8010964b5c8ebf36133289ac8c57c141bf13c48dac1bf0ffc555915a365f55cc04cafaaa123dc4aaa2c8ce803a3e453abcc80fae9180d35 0x1c4df985f91ec33421028914167c48c4a89102826a3ed6c311b2de9ca9f262315991700e711c58c2069ad6ed613bb926094e8211db509d8c2df79347a7f7c5847919071531a2af2d52fd2a8b73a467c41e9a1d1c6779ca6271dcdb4f085cd1a7315f4c87845e1c7d01d0c7ab48cdc69507001e90eb64ef19bed0cb8c9b8386159d6861f660a0b43d7cf70a660f683e28679c64da8e880b6ac4f0b32480c9b78f29f32c4376adb8b78e805a5629eeab75f1aa76568851c8230ed92727a594580739164e4781f565a3b55 s0 (by decide +kernel)
end C1720

namespace C1873
private def s0 : Term := ⟨0x5523c9ac813008c5f496b1df83dab08336b8ed22c71,0x50047a77a3962cf7f2419906977a993467807838dec0,0x5ba07d01aedd622f2db0a737cf2d2d39c0ac6687460c,136649929,2686⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 9003307221366315 s0 :=
  beginState 9003307221366315 0x19d4e11850e8691b62f79410af167a8ed3ea17d3c672092ab1ad050e0701f02de02ea83d4659171f7fe438711ccd073eafe119b20d0aa595dd84ca25c58131c5aebb78d55c9ef40bf7a86846bd690d9cf95cca56f320b929648691faebad6df0d9d1d0213a6ea953785587f246edd4f2b9c9f50b6d74281dd72de411a91e5abc225f527f00b1fe73aa64dd1bb5bb82ae005e32b04af844a1254f6cafc5219e94dc717bb785d21e10376f041e0c101ebdd055ee298854c6c75f1b454297c92e0d1967b15b7ab60c0a6088cfbf013599981dd169ee0f055ce3dcff382891af8bd8546b09c666b3ab7daab56f60c53e2e89a0fc8c2da39deb040239470022c52c71728e943bfc3b8e4e51510723c8dedd9c3bc3b519899aebfda62376ee38760e106bc70e5ea1d3cd3b9063583509f6d6ad6a69d4261766eb89330d812cc0b8eab8164d6e785850efb644ac5d25441f1107d929535 0x491416e71370247e0ffb8896b2e51d24ea94196fd2dee19b3cab33701a6135d23219ccd29b017845c7f04fa1f29fbe52c503024ab8b31f9f60cc88741e54e7fa3218b0096eedf1eb6fa96d34d8ce84b213481638cafbce1717919618e2bc6324d8231895b8adf172057d281480761573caf618272a42ba6de1a7d2ce29eed4b928af0f1d352d62a43f03b8e88d6898e53883c3239e93e22bf2a6c429a76bed8740a79c6661ad2b83f74106e29cd01d3969dadeb109d615150dfccc414320220cc4c15945cb10c8a47ab59ca90266d6c849be78c3e207f5e1ef1980eab3735f6ee268b0e5c454187c7841c742f5489534c4db80e2041b9934532baaac312930250c40abdbaabfbe8175b7b6c032a28532fe642ac51fbf2cb8cee37908b0d2657e89f54522c694974c0f94a920601352860e4919b7f01cc4c489053ffcf8a42ebb779f362cb5068a7b9a7deedaf6bcfaf4 s0 (by decide +kernel)
private def s1 : Term := ⟨0x13660dbaf1d2d5191f6a1e56b185f95,0x1765e685b5482444158cb12512c6f3,0x16193b40ea4f10fb4d11a725f3d0c4c,-87036914,5317⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 9003307221366315 s1 :=
  jump 9003307221366315 2926911124546112472846411520710724285275210051427658277536747498923631201 30846685127843214306775649792944411966183293225693203818267217035 18673203095705041 55 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0x71b07b6346a69c288,0x17ab3effac345a554,0xd233b3f816e1a2e83,860574,10581⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 9003307221366315 s2 :=
  jump 9003307221366315 15507043916848671423529969474503356714189802218775544167461599126594805202 163428570466363473373869743323951873308195755177762322221749936790 7575424398643396 53 s1 s2 l1 (by decide +kernel)
end C1873

namespace C2215
private def s0 : Term := ⟨0x1d265893b9190a6b163edeb626ecf288291fbdc61f01968787b526e5403f471b535ec38bbbf77ed95b8c7323607ac9ca867c2156b61a070a1fad50be4438b,0x27a02f7af13d9bb4f21cb7b7c5310f416009f0e7da21ba9c92088a84e266de43ed38805714c2dcc21364d39d17133b3b0ef2f36da10091a0e87ea149ca181,0x50bb0837464a83382381718e7f5d7c2563d75a2c385afa64de23369aa15ae54bb18f909b46ba901332f8adaa844e9ac0eab3978b7def84f0123eab6bc7c00,494764854,3799⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 12456127993881669955 s0 :=
  beginState 12456127993881669955 0xb631b08da879a27c05a082f823a3b516c67f1eb134b18c79707ac47a103b934eca5d7d5e4a897ac46cce9fefda37b54372ab2b0b575fc5e1b22e0fe662f609335aa0643b18239e22f5f5ff8f1e7388d0d521aed46db72854014d68e643c162db9fe9550e2003fc6e44bacc3b258380fddeec56681194b9f1da278d1450ffd6849fa40d9a6dd123dc5ebd9347fae4a963b90642005a96995859bd1c81b70512b6a93b6d331ffd51a62f61247725c858bc556a7849bbc289fbcf04a3404929a2e1fcfdc6eb5396029f61f74431f52f6b32018f8da83229220c80f7658be1f3bb226140970c18a2d1387235b6d8a7aaf3fe391f399f4d1131b7959435415f6522a6abb5e8e7bf686425038cf6e985e899960ec52b0ece4f69a346353438ebaba66f6493b8d5519724c21620bae48edf39b1ebddd7bf2e88d5216f7daa613bc88b9e0028c70d3f52db3c3b33fb27a7938ce9555eed81810f84ba998fd51a6dd1c1c8170bc37fdd094852b53931c86731e257c3a859fc41716c90b89ce631ad70a112494fc44701139046835883f84876a891ad0d7108915df35cce961a6f2c31c007b8ef49cf3fac7616e17744d9a9a686c4c69ae4416cb20f92f4929ac37944b9700979317e4116fd3f84d1a3e1c49b50d555895d9a500876907d0a4f7a6a4b8b 0xddb8074e082810885e930527c856e69189ff6920c13be8461e21d27d994488c0f784a461c01f723e0c95c98130fc156de7a95cce71766b1cac1d49f1d785f5d5d202e6bf4120da477946afd333f1c17662391153b39d1f65e3e0b80c6bb3628b3daa08ffd59ab5d0218a78e644ac60db831fb0a8136346d9d9804e7799bb7a05210238d88a865b7de99bf9f70a1ef36b50c673a56563e0c4901e7b758c15614c9dc1d3f9f50199fee197e49af60ebd44f27a9a311ebcf4650f111f238ffedb306c72818e1a456e7b9b3598b004bea180f4dfbe88d3bd28bd8001f413ea24d937ccbae733ad0e76ade4957035b135309ba80f4e4a0e26bb05359926185a9fcab810710ecc0deefa245b88c4f9343aff42c9379a5e7b252a6ee44f37522bff6d8df3c4645bd499068c26c2880a52f571c7e9c9a5d5ba4dff12845dad1c01aac98b2058d991cb703126a9f635b2b2d1649b1874c3d5442ef79be548d65291b9e0f151150c8d5479d0b22d869d6d04016251448df48c7b52478a42c59dbc9e4dd950a93dc43a2a1de526ef5b12233c4769b5656839934060732a409518db2083e070b20d1fbf9f94332f06aba1382f62a2ad484a0edd9d93cc7c651e1819e2828d7d8dd23b68477fa4ddbdf01333328bce64d21e07ce9798a3ccc58181 s0 (by decide +kernel)
private def s1 : Term := ⟨0x176114b22734745e295261cf3edf09cf169e8a962108232b03ab976bd19293fb02da307c6bb9688fc5ef2d26018c04d869845e5fd78d49,0x103ae7eb9252b76a5d73d74cd2cb77a820a3bed6394eddfdba810184349826ed154a809c95c86b465bfb30b89714e51767f2a5db6906392,0x17c397f0337c6ee138d180adf0de91c2d6768a80263b5dacdcff88a923f81413c397c7287a0e110d26b10fda1fb227ecbc1a872be17b700,-5131140091,7540⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 12456127993881669955 s1 :=
  jump 12456127993881669955 472261084142687168478734479414477003208448486505060641569601873107939581432 133810634077701148770601736337613237192994812606921572286714263794 244792260753641316 58 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0xcc7fd6f0c8e1e3f68ee0cd1a3ef8b54aa78351c0736e17466cd7fee8985a3542f3ba64b848082515075de0aea9533f,0xa9561da71140f1fcb647d1e4cf0933a32e02c7dd006f77bb19487a96816a0014b87eb5b87a2cb584cf708e2d9e4e9d,0x10a6614856894f556334ac2791363cb1b6d4c2786c31dbdc468ad29ab441b8a166a99e97bcf235885f15511f0784f00,152570214,15015⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 12456127993881669955 s2 :=
  jump 12456127993881669955 75071316282187890767584329039554060925038459686454287785939048489252149416327 21270735129494919633250165910247486941643982613415088038631246172557 26328598633467488281 65 s1 s2 l1 (by decide +kernel)
private def s3 : Term := ⟨0x165a2ab41cefacfa54ea36a74ac078ca844ea08756a9ad81335e8558b3cfb976248dc1149eacf167f,0x100716c524dc57052c3e691fa8184c38f0ee876ee9e87b9fac95201c636d0532b9441102dfb148008,0x338a7beb54add3b9e051812e67054fa54d9d18a61ba7e6d3f720f01cec2d846fad167103661e62dc0,1467008321,29975⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l3 : State 12456127993881669955 s3 :=
  jump 12456127993881669955 35695074402082890565481112239782935227753455682314476634366596204138494036 10113855872465479998706534540792782160846284040342236480543746854 23277670200005796 55 s2 s3 l2 (by decide +kernel)
private def s4 : Term := ⟨0x97e86d1ef9594a0b7ea83dd8d8cb4c8dde645c5fabe70b647d1f59ab57f607131,0xa904f2534e023e7432e715b4b05ee15efcbc6cbbda9461372801a6f80cdf88e15,0x1b9c7ee646090270d05d2099293df0519cb3d17c77c73bd5030176ab887759cdc0,-3452763786,59889⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l4 : State 12456127993881669955 s4 :=
  jump 12456127993881669955 4459359002734369057705116951998784402518976442119310261227904011921317503073 1263516465302704018132029048052057860882182373843986048559108721061 2152113413883239041 61 s3 s4 l3 (by decide +kernel)
private def s5 : Term := ⟨0xc57bf8183a9cb7b4d884cb68b7abfc5d0e320eb1fbf730acf,0x233916c77a09702f80491163812687c4b925f834c13a8a4c0d,0x2ab95f3d770dab0f7f71f537b12fa400a940234c8532e404f0,4844265286,119714⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l5 : State 12456127993881669955 s5 :=
  jump 12456127993881669955 45453050404483547496149760394647660520246070342437038416592058682945450616206 12878684481129152581714755505270248365333785300021005447464293709446 11921577761913053796 64 s4 s5 l4 (by decide +kernel)
private def s6 : Term := ⟨0x57f169428840e4fc6cbf6d4244a07961,0x421404a3b27c84f6574e07e76e1adf71f,0x219597bfaa8c69f734934b8c3e365ff55c,4885538454,239363⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l6 : State 12456127993881669955 s6 :=
  jump 12456127993881669955 235170687356957800551115765740574118777323485234930303276534559158981628671998 66633351441287963342734834252721464887834284196336691252842652403942 23466906161144661796 65 s5 s6 l5 (by decide +kernel)
private def s7 : Term := ⟨0xbc83a94a296c1ca79,0x1a36bfc5844069897,0x19f4a4e0a12d2713cf,89326094,478661⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l7 : State 12456127993881669955 s7 :=
  jump 12456127993881669955 807034228626926748956766157069737332258401086638132757105727155322082902978 228665383367370342819053849769167038099270799110339195610735525726 23868485985512710116 65 s6 s7 l6 (by decide +kernel)
end C2215

namespace C2438
private def s0 : Term := ⟨0x932129dca0a415b379a527741717a04a5f577d59672f9e4a56f85e20315361f5b9e4de3a1793a58d4bd32af4f9260e3a184896dfb3b450e1978155c000a48c92e3e4dee2394edd4554714,0x11edec9784e378c6949bb89a0f74ffbed3e7d2c8478ea4f4357eebc260ce594a62c59f87ef70db36435ccfdad04b0f87019e9d11730062abbcc87db16a56c3be40bbd8e8fb819ba0087dd7,0x12a4484130e2d9b5fb41452862d5a8758e021c666232b09ade626eb09b98fa1b2fb8e3db6149b0240f02f202b52768e1f4f3d29e29b86d500b62075360a804a9c523317db2c4fdf57431090,-19980030539,2140⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 426646013324166508587 s0 :=
  beginState 426646013324166508587 0x97b3bfaaef3784d251ae674f8b6a3e75de089b32f14c3784f61ce569c01b1f7d4804f3b58ddd0b52dc8a75b24eef8adeaae5b89709300ceea5ee8293f5e2f955bb10f2786efa5a1d17e1ca576c76a9ec04bfbe8d66c0c63a52f09f4edf93a4c8011141aac0a66e7b644a04bdb126bdd294ce5afcf555d047d011829b3df81f7218d6ea2dd0c1cb38d46f7e0ac0062fbd91d7ac3817da46663d90f31a7082a6905b8c27fe03b97b439210aef979ebca42775ba0b0f5537ad1353f959e1e826e51b6873f8ce670bc42bd1ab8c152024d9d32d820bf04a5df2a7c9e24625b100723d21b686053e4d68c0a77aea7f387acc3d7770be01d63e35c119090862a09b0492c4addcfee23968abf0af92647e56444 0x1f8b48314344798c4408e77c5db13e3666dc0effc402bd894c66e961c638e908193ccaf2b43eb51325783b7e72bad71547ff91d1c07a94de6af5cb9ed59ad760f71d1ecadfdcc25da846d66ff6776ff4feafbe5ac0b99df3b8b9c396409964088c42ea0fd6955fdaf5a83b9543061b38973a68b1b66288af5732ce67169ddbf34f87bd894df0d2dc71082d27f875ba7f88420f5cc4cef4d09ab3a5ce41ea1d0e7db2c4dcfdd488fc763c0e113c4c4d280624e84da263a2fc6c0075364231259f9d61febe4806f0c11b72de3c607a8e33d5cf7d5d143b3d2faedab249322f906bd2b050e0a0e48ce149f85f876a74284f2443b172356b450c10143369ea19c1ae9d4be8c9f46a25b1259860d7 s0 (by decide +kernel)
private def s1 : Term := ⟨0xc2bbf214764df7f36343b54c403269244067e68447e23426338d6fdbff59ea8fbb450190d85af38dc7c89e0118e5498393235d95c4196b10cf7c0b077b17ff27a0960,0x99855cc6145d59015a9dc2d4d78a5f28c2e142ee4cc0b69745ac3305618becce60f4fefdc953e9b96d0a3a1fa362f30bc87f52820f8ea68bf09229b52c2c33456690f,0xdc85d7e270db1fec7731321e0ea18730a74690f92f511098c3ec3c8c9cc5dfc20614f71c3ebbf4ebaa96463ba374eee7baf32ab3d1c228c9f433e2beb0c22180cb910,309968437,4211⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 426646013324166508587 s1 :=
  jump 426646013324166508587 174651460945868303871251397212155657167248151523684297702144212201852330371192 8455482147085596662952351847758132796522967201640827394570327105349 399201620339372630521 69 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0x53eac06bf206be84e09c7361641838fb36b356dcc2d0facd90e4b93fd6d50517a6ce3a3a466fd97abbbf343c32df52f1f9002d92a584df51e5a9db,0x40d4ad88c62e2782e4f3dcf7fd8485cbc6bd65502f438a94f713e171344bb565ecf789e36bae7851b21d24d994375cd59d947685403ce4e94836449,0xa562c7494f7d3bb0fe042f862d835ece2e434a318d29472600b80a15b24fe2847b66ce4d5e0cfa5e8b87a93dba926809c2b47c4ffbce4a228f67590,25680922942,8365⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 426646013324166508587 s2 :=
  jump 426646013324166508587 55086280618977567417257813621811153814286189724392756783291977655357738585 2666917641573447289167574544165758740926646461314651538224510611 96080431936222969 57 s1 s2 l1 (by decide +kernel)
private def s3 : Term := ⟨0x445e8835b8745ac2787c95abcc507a98ecf44cd86e13698617ec87c42e4df92f820c5e8e91b937f375a571545a4db444d37067,0x2471d73ace7ea41db0a37a5217ddcc6c396ac3cab6578c9c322512d4da9ceabf3ce25e46282e26ca8d07ee57157f597f3cef5e,0x4a03b641a0bd926935ce4f69f6d8c0daf29f89856df4459d1815e39fe03373af07fdbd4ebb21aaa17f8d704721f2a16c39aa64,13299882781,16660⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l3 : State 426646013324166508587 s3 :=
  jump 426646013324166508587 4997731709741088341217412081423896340335027897995255320362585857826126832787416 241957502209139364736575619208048976358998198426621559381457310299766 659509803152941935364 70 s2 s3 l2 (by decide +kernel)
private def s4 : Term := ⟨0x35a532466477be0f54b28d4a32b025a1cde509639c04bdfd08f3c18f463b649c77278c223925d123a26a7,0x1df23d46e44b4ca1cfdbb609f0255c1478f3849b4837a4fb5874627d785f18ecafd6a3a69eed90ef2a374,0x7b7f8edcb4ecc44e9a1ce24c6f27e24a0b6108f1af35e89375902473335e4acfe3434b63e2404eda13b44,-15074218511,33252⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l4 : State 426646013324166508587 s4 :=
  jump 426646013324166508587 6658643686198463118070457194028632645316497022062778783000152718216291231627 322368003723173318843202552634726441640475947000120301769090274040 176886881988340293961 68 s3 s4 l3 (by decide +kernel)
private def s5 : Term := ⟨0x29bcf1181d70be3867f0721fe53b4f3289edf4b37184c5e1059f123ec73f5ad768b1,0x67ce561f5a21f55ad8baa2bd75c7e249b84aa1bdfd139fb95fca8d7d2cc097e986c3,0xa068eaa22a7047771b181edbab382811a414ab85ae5e26879ac2d593137d0401ffc4,37004258086,66436⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l5 : State 426646013324166508587 s5 :=
  jump 426646013324166508587 4169160924787995941473413901138028700125700990679331062030207411055423400478009 201843520672282883634731837073216502089815137030623555342908789125455 227232063717375057121 68 s4 s5 l4 (by decide +kernel)
private def s6 : Term := ⟨0x3ec564fc2f4eafe3f59af56832d657d62a62d11a14144c2e8c,0x16ed4ac64aec8f5d59be9510ff56b6893934f0171b7b0a642d5,0x22934dc5c058210546c156509ba1c4cd011afe8609b3493e049,19089239701,132801⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l6 : State 426646013324166508587 s6 :=
  jump 426646013324166508587 1328040403459595077062217822646589197821135743368261114423614079783431208369414 64295035731429457515683086020756217698368402161523468153430349105820 1369315116495296383396 71 s5 s6 l5 (by decide +kernel)
private def s7 : Term := ⟨0x6bc53e00a9831f43dc47cd18b2db01445,0xa5f9ab2453734a0e7b866044521abf367,0x1c012ef22d093c56a2ed2ff2355d406211,13383504237,265533⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l7 : State 426646013324166508587 s7 :=
  jump 426646013324166508587 14324851419997015988988790591754234947590884852064311673143749734018955279287 693515672788902158837032393837033996769512084029103437853122708806 364399072362234569401 69 s6 s7 l6 (by decide +kernel)
private def s8 : Term := ⟨0x250818b1a1d67c4d6,0x426e7ae11b705927,0x2e2542374ddeff769,860574,530998⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l8 : State 426646013324166508587 s8 :=
  jump 426646013324166508587 274377943845927831642485798807957536152309204603740727013233774726198211291509 13283586596864255310442397049846738084077570309683996910862925619265 179118185661796952169 68 s7 s8 l7 (by decide +kernel)
end C2438

namespace C2507
private def s0 : Term := ⟨0x315e9fd979a232e211c30407540ef8e9e434c6b6,0x1531be8a156a651ab0c97a653936f923009e14275,0x343d9528eaf8ef1fc53328649e9cbdbe2a68dfe3b,2619409,2053⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 121634667269115 s0 :=
  beginState 121634667269115 0x1d36f126f90f9535eef10bb4c6df64f69548023aa3e922500393cf2d4a541123195b237a26615a5b42cfcfe7924c5da4f5bf45ddd59e3460ca050858eb7787406ffd102c4d8721ced43f3137d315ee832625a20ed0ba7ce2ba5ce7c1536ce1285ae8c3df1dd7cfae0b1b85b82cffc263bc5e34e68dd1455aa84b0ee5ed5502033140274909514239c3b3a53abd7014c9de28f6828dd25ec04d0153beb5927d3d5d1a85e04657fd664ef63a2e8fcac78d22f56b471d273af8ff7045a45002d37aae7ecefe4c8cea2dfd98c105e03d1c402920442d4c14f3f915feeb7566ebcca5e8b1c255823daabb79414b1a1a03aac21052839400d731924e37f46269b878bdfea2fc5a 0x2c7118427106d89003429db3c1b1a88d983ea5329500c4d2a766bccecc7a11fdefab2ba6bc448bc450524bbb0c4cad2327f964121d81244a7b0b013bc867b718b65ea8afe2154313d5a5c11a311620a68bf29ebcd455f314929db06d861b99a9f67024dcd3bbd9661b042a5d5ea4517bd8c6c723b853bd13eabf935c374283f98b1004471dbc965539985d57b2598042fa2ba92f2b13990521f7c77e34a1bd08a05cc73b51fecad751ef231670f5f02d617233fcdf2b917d7420948638fd5732e67dbdcc61120cc6c90d5ba8db53b14e5da5fc3e6eddfb6cfb7f0af1ccf155cc8c52c5e7a26006bc39816012b87660b3173084977a66667a30a3acd87e9bc9221d s0 (by decide +kernel)
private def s1 : Term := ⟨0x84adce173d2a28fddb6cf33a5f63ae,0x3af5720abe3bface68395aa89e9744,0x85f17bcd39d09d50a17486f963d7db,6226581,4063⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 121634667269115 s1 :=
  jump 121634667269115 7004186229337947886525712364026617578353365380886543316181949710181524 635080823097945877186857827611825423250316930010294915679313809 6861303509281 43 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0x2d80a0c202d10b65374,0x59adff50488d4d340e,0x3cc6fe1061c549dfd33,860574,8080⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 121634667269115 s2 :=
  jump 121634667269115 3789892326276960566452358210777279853280324561262000591134511384948127 343635628639198199192898180504638193830851605011904050086204701 38770310949561 46 s1 s2 l1 (by decide +kernel)
end C2507

namespace C2625
private def s0 : Term := ⟨0x9ba051e94087252c40b55b934f5f5cd78e189060b9f9f0a7f43231f5274dbdc7465dba711d64772cfc6fd9c5e0598c4daf81884ed84acb3f867a53fa07dcd50da073d85d0da1,0x66e3cb3c840fb560fe31d5f193ee3745588f1a96623c340a2ece2ad2a9feedc37ae9cc6f102867d424c9f9cfa48837caf72e0defefaa678d78ee19d028cac144970605d545dc,0x9e08854de01002e9630b1b33ed80dab72858647f263897421eee1838d62d4082d94bc13a05628481d4f82cab38271167e203c8c1fa8b672f25beadd44039286266ece9965300,5979139089,2810⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 43373288272979971299 s0 :=
  beginState 43373288272979971299 0x81a7ee93d6f73a020a889b44973475986efb73f6af0ff11edf2800c1de4627714c1aec438aae4e0fb226f8b0a919a01e2d01c0dea0cd8e292cdc830ab9e424454a980cce138e07671b0411d35a70d0e89ef93c6fe5161037bbb7446b9b80bec4b1248e2140e8093d315afce0a048a6694bd20af35e31056e1606a3f4855bb848a2d4ffdbcf4d12560e8ab919f980a51bbc041e424f3b188d105a3a5f1ac2ca7f409133a11987c95a0e73afdd699e5396d403858f79ab38cb5794383a34d8bdd0d0611106015f38b82330e97c8d25c3b0adccd39a78abbbdb34c40fc1c8afdafe9b08990902239f6bb6db6d77ac5584b858241a992ab8cb69391e1a252b684f43004402a661c614642b7dfa32e2cd16c863234f043827412b2a7728bcbf9e12707a8312c07f68870a9db390ebcc17eb90df05acf558ff4f698497d0586fff6cc01bbf57a790fb79de6cd6f704039593587c314b3d199da0c018d2142a6f30942490176a1 0x548e2d7a074107f69d642674b01c708bfc710cb62533c67448da22f01eeb30c4f17080d1e1adc860199520338fbcaa31bf05f2cd7c0adaa097053d9c1b3e2360385b0fcebf57fc58fb30792a6f25553f4a13d5ef05b9a242ef4030e62f591cbfeda1fc1a0c0dca51fee6ebee936579a5510a47c7db9ff2957654506c675256d18078677071eec6f6a9b3f60cf127d9b98f434d6d65a9f14e8075222ae2d01fa0a24585e51f87c588c9278626ebf63a4e4294825e619211df17048e0f911a3a37148bc500c5060e08bf4d48cf96fdb0a22e71fbc7f9cda1869873d3c1c08f686a00fd170c707a75c533bff9fba5ba9164f52d2fafd0846437d2ddd600dba56e698e1280adf48eae37d6104642497deb3bb8b22d7449eb67c47d0d15c6553dbea3331c2a1d971b9abd027375bb2821ca898af4cfab2df499c638ae21f7d7edbdce17e8696d963c1293da041cecbb9794ae93f0baf6b745b73048e5b23aabe00dc s0 (by decide +kernel)
private def s1 : Term := ⟨0x3ebbc33257ae4e8bf8a59f7b7c43cc26072deb1a94b46ff16ab47f2e600ac0bdf2c195655296b70e98a2766647b133b5e41929f85b658e0de2d1e36f0f7,0x4d4f78c7cfa47b8f2c48c13909f90197f6460c5d13ca3e5a3db91c4bb2261c8a68cf3dc1f482afae73b682c81d36259205c0a178c00f430ed35fa6e1f93a,0x518b36d5dc1f8748c9fa574df3a0b826275fa9b1ff5e9da191c18fe9ea65809eac6b72093abfc0d16a15d013775d2e6c0c7ce2dc83aca85e6626437cf300,1489559397,5555⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 43373288272979971299 s1 :=
  jump 43373288272979971299 108692129983458227427107237933348006776823213082494634044839052652707223902199 16503912982235759647208409982869500091007255013117548642906119909906 35750104245607749921 65 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0x1065a701ffdf453097a0fbd7289033ba98521a7dc4c565f1785c50fe0cfd4ce1cc26d6c58870b017775619ba6e780e7a3734258a30219,0xd3ce2f1ba216b034631312b1b8e0bd1b4c38413c0a51fe48f2454666872fb8615965ec91c393e79f9b773f3587b364e4c0c4cac96bc5,0x2a5f2274cf3e8c01be2bcc7419a149b763e04fafa5b3fc81103668cf7cef988d85b50e640792fbef0a77e520f5decf37e880a87d5ab00,8147067846,11049⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 43373288272979971299 s2 :=
  jump 43373288272979971299 54719237060771908737138886737987576890712667968669158697772276836852743413665 8308619281292480937843784737588645099047081035434366114454748252133 2218787197191003609 61 s1 s2 l1 (by decide +kernel)
private def s3 : Term := ⟨0x2c433f67c089e874c8b5f41778052218fd3ec8505360df73af11c269e56b3cd47db73c0fe7401e3ecf1a723aabc9,0x43479b1615d3f493b06cc011c02ca1fa3f35cf5511a3741dd9d54732f64ba2cfbc0f48e7470178ace0268e3a4a0d,0xbc69dd93143a34c94f4072d0cb38ae820cde4921f005cfae937b359ed1d4b8f50dbb2ca5289071621a3389fe54c0,-1278029450,22032⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l3 : State 43373288272979971299 s3 :=
  jump 43373288272979971299 438640620579524107660716030330791934834250320348336688739810359366695472038 66603595252205468482048760770916580494084883472820800396902578466 66374714487327079716 66 s2 s3 l2 (by decide +kernel)
private def s4 : Term := ⟨0xb19b937ca7c1531062338eb7f67272df512d324b87354e5e204812408e29fec8fe1c9e070f,0x30c6d91a7b5224077ea284ddb02c2eae7d555e6839d6acc1493c33f89795fa50f5d95fcae7011,0x84fe5014803c72051044d2421fa5b43c9596957062eba9c6acb02544e87effea56218ed018cb0,-276322178,44003⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l4 : State 43373288272979971299 s4 :=
  jump 43373288272979971299 613493181599634631163923402194222228506446041924122954159774596036080124918 93153368931644382118997832171691586702367807534570869700276666774 1633359275067302500 61 s3 s4 l3 (by decide +kernel)
private def s5 : Term := ⟨0x39197ec91e85b2dda7ce01a0aa37f6d8286a8b0eb8f4451fac468d91925925b,0x777c420da5ad56e17c77e3aa0222d863865e1a3b9e67e43606c0117e6bcdc04,0x7d829081e239c533d98655bab00489daf642771f75e5d717962b1569efb192c,-3063510551,87949⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l5 : State 43373288272979971299 s5 :=
  jump 43373288272979971299 196544303039616204471761783530624506691385668986553144690342683308079729596 29843467737854295512753008680691265311851013572599879225138264870 76353946054663684 57 s4 s5 l4 (by decide +kernel)
private def s6 : Term := ⟨0x55e2c028cf3d082b18673b2704381e1eff218fb3da3cc99,0x8b4d2293bc121acdf02edec631ba996e363c2f5a1d1393f,0xf6b1c675d8cf67d0c8f4e6cbc77a3165782bc116739aa6c,11028531886,175834⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l6 : State 43373288272979971299 s6 :=
  jump 43373288272979971299 164303530942849221947494701393242379419482597568653578383627464030566291535465 24947999250429154773278778413279059540949216209645783799414459035919 9385096896088323601 64 s5 s6 l5 (by decide +kernel)
private def s7 : Term := ⟨0xeaca2e556e991420854158ac6eb38d,0x790a14009b159ef48b67b29d17b641,0x256a31aff5c2d6e41dbffa5fbaa1d6b,3317839701,351601⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l7 : State 43373288272979971299 s7 :=
  jump 43373288272979971299 66395794102965081987508960493629277941508213800415390830354373493002356291890 10081598441658521356544637684919204762605443523544258033836356048164 121628515560518716996 67 s6 s7 l6 (by decide +kernel)
private def s8 : Term := ⟨0x3436e4282782d47,0x3bde6863bb5612f,0x3eb2a5c1abfecc3,4830414,703138⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l8 : State 43373288272979971299 s8 :=
  jump 43373288272979971299 1110475057124979912752028665352936285492420318253464549164636809399573302483 168615553992024564544345096951185647461075010949927503565587358315 11008060281531769401 64 s7 s8 l7 (by decide +kernel)
end C2625

namespace C3036
private def s0 : Term := ⟨0x30772052c6f8a18b954c33553d5e5,0x2f4fbaf4a448f77a3da4209b57ead,0x82bd1c3d7234ca8d06e3a1ab245bb,-1228939,3219⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 841229038507 s0 :=
  beginState 841229038507 0xd37f4b872480a69acd5bdb4e7fc370512d593b545d11d9bffc0cf8a2e936e65115d1e163c4061a6a18dd005a389eebfb3baa62cd5e6ea6bfc09d7c9170dfb7fb57afcbbade15d5a791d1526cb74f7c402349196afd0272eb3f47b0f0cad12d00993babf7672d8d422ec1898c8210ed420617a964b61a6ae6902a24943212334aaf27a69e2560ae485704e92e52ab6dea7e5e323980a1fbf1e3e4cf56906690d64368b40c5c233e23e11eaa7bc1ad9a0500cbed03036e06d98df20f2b6b0075d102792caeb54f6d8fd1b84b28addf7659c934b689a3c0c3d3705be3908b8e3412437f790c1fa3adbf9471687f494aa0db4708f12a5701800a8fa6dc3301a2bec89ace0e6cba24f4e8a06b59c8ae4ef4a28e29ea382c79eea2d9bdcd739de38986a2c45b84a1e96d7825af626f885310c397971cede30da612979d39e3b6d96c903b1dd765b0c17ad49f52f08db3f254a9c97166c3172d7939b08cc23e6dfc2419f744a6f1af50379f3e6c262a74042fe87d0dcd85de0a7988fd35df243bb598d33d85d95f575acee540357fd41bdbc6bb15c674ed21 0xf1cb8bec7a6179e2a8e0206ba13c631ea01ce796562469f25664d519478f9c0e21058b4677376cccd93238ca26507e49189b8e12a6d5b365061277d8ce62e8f99d9c886a0ed24d2c5c108dd8d3be8183d9887add2ccec35d7b55efcf16e2a8380e3b6221a310b2c368ddf4f5f1c6ab81289467eeba78235f49cb74c71ef4aefcef5e98e47c1f3a4b1201a3eb44dcdb4013288f6605abc4577b3de6a97b1f3c62a9fb6197232bca97aec54bc09121dada361c313d0f802dfd989e8105831179213921c3e5d8f6e38473060f067dc2bcfc3ccce311d4c9e0fa15a1db1f16d4b4e4bf54fb91ec61f9c7ce732a3705332ff0fc302a44dc64d2dc3d7d7e1bb6d2e96eb1c704f6c42c816d1bd43fcfe54c91e02c314bf07c5dd4c3283cb3fbf28256f958ce4809faae49f73251b19bdaad6a52b01c78ed1452a38dfc7538052db3af8bd4fff3bb6423e88fbc587da6641d73bc43af633d6f649361ab3c152c29647267abc58e7ae63440fc0a7217ecf5e6484c68e68be0937705ae40b7ee4b4e94c5638806845d77080c9ea833afa4de6311c7d0bf6 s0 (by decide +kernel)
private def s1 : Term := ⟨0x3ba7ae5f7453e99499d,0x3c40c3ea002f91c307a,0x5f2df317bdc8b65d9d3,-27962,6397⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 841229038507 s1 :=
  jump 841229038507 932719908215053844048182334027334180961380658714860915835482650483339 1016937163420492380620646220927959659870739500988056905628789517 1510291065721 41 s0 s1 l0 (by decide +kernel)
end C3036

namespace C3056
private def s0 : Term := ⟨0x1792333ed5372cfab4e4d,0xaaf261515326dd343b73,0x1b57a51597239fc72e253,-3770,1822⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 137260239155 s0 :=
  beginState 137260239155 0x2127bf60e80d65c577dbd64b8e498611b8943d2833c50190fbf70d6512bd892009b52b6c1e703e40d9bf4f8fb22e0ccac82b19cfd989fae6a776e7bc2eaa0200677e9ac47de24e78de1dbd4d528d99e146d49beab4baef4922a2e8e720d7136adfb268f722fdcf46a213cc36bfda7d3a122e1c8b5edacfdc684ea78970825470fbe981b1ec746c5a2398a3913cfc32c26e91c14175a21be046c2d5d3d81fe3b11b98f25c1d87ab814e22478878d944d1da12e8cf99cb96cab3952dcde6363d61850060de96047e13928d2d27dc75fe3dbf60498ec2a1d417dcfcb50ebe0b852dc61eed1fa8325 0x5dd6995b4532b297169d79b900820bafcdfd24fcda4dd8bdb00a4620135b98cc6f7dbd6efb63082c06db44ccb80efbb266099490cfb721c90192449319f5560ab1e371babd2b2df7c2ac3a4d120de59fb9aeb0754636ecc1a626638f31079f1991f1563c76ca30459d5ce869796e6af5acf997bdb5704ed5b2e3416b06204b580833e8984215e8030fa312a53d40ab0a57fdc60e07293fc4973453642971648091016cc9c66f07fa1ba4a198cd74e3169cfa090ed23ecc098b2923af1dc38fb2b9f11b57416480f2cc531337d7fe8f76220cfeb950845643a90ca107848646fd793efd51 s0 (by decide +kernel)
end C3056

namespace C3171
private def s0 : Term := ⟨0x129589de23f44df3e36d8,0xae5e966a5de694760eaf,0x14c172db3aa663413f46d,-27962,1198⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 1190441982587 s0 :=
  beginState 1190441982587 0x603d7b93e9dea4efffa07c8fd4b4bc46c146ef1b7c0cedaa609adf17263902047704d4438a7631cc2cad1792ae9796a3dc55baa4602be3e63038d0b3dc1135ad8a9468dcca95ff2ee63c5efc63530cf535f668bf82ae74f6e4403d940a8529d2ff470f9fb7e5e720bbd0f22f4a9a295bd8bf062917be7f9211fd2c71bb1608256ceef75556370ebd378b88eb5c908519d99e48b9ecdb75d53 0x5c7dd7b3339021cff04d42624cd64361d98aa168f18913a04c2e4001e6059ff9d3f374154d7d1396bfdfaffacec73a5e06e01b0544cca1a3d0cd6bfa3728bb368e937dbf0c3ca2080a2e7381c5ac6999545bab31a84e91d72c34705f56c3481a9805e9572f17a53453aa93db65836f3ebc67324cb95b12baf2f1eebaaa5de35313efa096d98903362d68868b7fc93ef2ce3f57ad9ef5 s0 (by decide +kernel)
end C3171

namespace C3204
private def s0 : Term := ⟨0x9675b0c35b33ae999680be0828ef8f6605a333c50631,0x21baf2db7537f1498584e11afee3129b7c6291cbec5b,0x149584f9bdee00c0b95af0f0391a0c6346feed1f9a5b0,-163110034,2170⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 13106594115146987 s0 :=
  beginState 13106594115146987 0x33794acff75918215c45a9a3183f4356940c10f7a1d5f2caee50e7bfd04c5abcaef93c3e7710bd4dafd7c38d2abdca667e637fd95f0cef98fb61038c49a8f605250825503d055ee21436cfae4f053b07ee1e0ae70d4a1f221abbd65766aab27acc6359c25a5facdf509f67ee5c88b96f7cf63931359bb4d166790fea51c52cc842515c3681eaa57107f7d25216fee78cee9484c2f1ab69f0652e4c13d278c0438fa800915db329370d4fd27533377d3aba7a21084d3fc528e54965ea10e37e2da31926ea8a7eb13e49cb6f3bd46c0fc8df33f1f7b2a3bece465fd322daf2dd4ea16698a973186e0c24e12641d1aff4db11a4c5df80ac582ecf573dbd00caf5c8d8219296eb812f17d6c9598fe5c34849a77891 0x78b157bfc02c296be013e20682ddbfd8ff1e47f5d6d8ed50adb90fec55308c7fde3f1add786c98e0398ef3af4b6eefe55f52307ab65087c354b6aecd6e366b04d2098c33c2a4381af325c3c658f80fbbd106cdabfd9b27c192b92eda71ca1ae558485e91c007280f856a2274e82ab3dcbd9e2c95819f18ba6f14b74ce5f74829d6b11ccb0fec35027eaca589fc19865a0b97e54bfc48fe186f4b7cad796990a66a2d5f8e42cf96784bef58665c079443f1661b4d543d185f961760b216c27b568b2324fb94241258368eb1b4836962e18ae9b33c19ee878697a835044d169c76c1410fa521e130d777e8e8bc01f16b82b07463aa2c7c43e6048ad350a3fc6cb0920aa78a8726fda14235ee91135f8db s0 (by decide +kernel)
private def s1 : Term := ⟨0x33dc090598dbbc2b67eedd4d23d118b,0xdc77d702e691c65389f446061b3101,0x37c0267bac124894b6fcc80bd478dac,-52064522,4285⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 13106594115146987 s1 :=
  jump 13106594115146987 29848328950612783676893752220239451153779572261871823076587952198705410794 260720450033098065249278694225146395498845486143108518840804351642 26604883191481156 55 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0x178b3b9d661f7c6473,0xa7b6871b64d19ce24,0x5c9fd94334b0300923,-26497562,8518⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 13106594115146987 s2 :=
  jump 13106594115146987 9756245616511325223772431877090368790361819207492722520379950596293850 85219268119800456031255792561985103298131982398546852505498122 2710714451088484 52 s1 s2 l1 (by decide +kernel)
end C3204

namespace C3327
private def s0 : Term := ⟨0x17fa1b20dfbd58944cb0f1cfc06e08ad5556f2af7cfdd5628d9f9550ce99e98b7ab49ef8d756d17eb15c4b5b97ece7bedb42c0cfc026021e9b5e61405fdee24abfbf,0xbebe8a309ff440ebce567d13c0e46d07ef78a556e3e556750836ca3b574a86f859422f590bd3168519909ca5ddd5528f988acb76a1d397199324d1215353e3adc505,0x4c148e7efdafda0f45a1b8cfead649fdce9a1d19ea716852049501c1f444543edfc07e5810310115e9a4aeb2f839ae9aa1b82b47abd7eb4430c5be25127224a943790,939511798,2272⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 320894848784724643 s0 :=
  beginState 320894848784724643 0x2e898849c156e6fd1c3fedbd117428f971d6c4ead3b66706c29cb8df91184fe549fa8a2ef1a5ef1c48bfb35617f4a52e1ffd1f059de01c29e0a7b3fa847600be931cc733cea0400f14dfe0563a47ca90b9ad6e3b818f7108fd29d6ecc236f1bea4ab969bee6cc1a3488d14bc97abb36a076d59b98114021dc7089b8874d8e3256d90db4c1cd4688dc5ca5214802d3e4bd6c4fbf1d9812440d9051d74d3e17856e98de2198c3d6903f49155b10e9326db6c974f69cf2bafc9493d8f3243cbd73cd51df3cd28b4b3647b16c81085708c704c4979013ea52d6361f52a39292ba45cc11fe8bf3719e2cffef6fc92f6abfd1a03ab4f4ad18dcd6892494d4000623116fc61ec5fd0044d62fb581e90e62d5512fadec90f4d9b387c2881e5638492e49f 0x160d74d47d80da1a282ffb28053077078209de1de14052383466e75b5bb46382c19f61c88fe291e76dfc4e95e23556d36b4d3924f41bffc5bf76a29db4b077467a0e306fef7f962826723a912fca5b49699d7484188aba1ba20467ce595ab5ffe0bb59fa866aa12267532e357ef399c4a669e091231ce511a84c0c4bf17321f290022dc1d2d89f72c5d9f670a14c3a7e4c6e92f0e2c9317bea5704aa25a07f820868877b79632defba4e300095a8505f74411a1117a08816c5cb2b126de0b277acc6d291e9b56394c274dc54d5a049745f77586caf61a348e4d6d6ef5c25ab220f0b42d418bc2698b2030aa0d3ca54c6c9ba84d9de144ab77b5a4ac1977cb7aa8c54839a284c69242944f4090d93c26c4e18740faf91426ff3b261815 s0 (by decide +kernel)
private def s1 : Term := ⟨0x50cb75d6023c9552d2bef91e8c3bb2b5a60e063614448b7bb280440967af42eeae44c8a647df2b6835d36b0a93c2772ed719e5924a2371d6073d25,0x221e4db67766b6cf0d546ede20dc1deb4118510ede81f498635114326fdabd0710734ec53d683ceff1e529cb1353169b401156ff19a3980e7a8e21,0x635f6f0ea1613a437d6a98a7059f031abb967a683f876f070b56d9e345e1a8b4be06303c506c4f8e99a26b69574a1298ea6927e84c2e3c06076984,568204686,4484⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 320894848784724643 s1 :=
  jump 320894848784724643 46222183169110762606099262061218814772370609916160805993642699844889312874 81596039864770687635491901969472972369892454680206132291968762982 882682418581192804 60 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0xaa07422fc1220d2e52c265699c9d149a1427825cc820e53f7cc81757b44d761a23524eb225bec47c5a2e3c3b7cc8ce257f6d3f,0xcf6cb0b8aa78e344620406c5699594e828af961256b797a59a9af2ab2373a671fe203e295f71afb41dc183968f43c4da500589d,0x162dc462d4ee3085cf9c1c40c9384a0210b65ce0ec83a2e470bf4e2bfc8e0fb82e90e728a2690f90f83d0f46a759bc8dff0702b1,635474453,8909⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 320894848784724643 s2 :=
  jump 320894848784724643 4398558706484596635206339958155053111489952131459335420387486660699082361336 7764777579820145646673656656761159640723587461164442249581323337066 322856565192358596 59 s1 s2 l1 (by decide +kernel)
private def s3 : Term := ⟨0x3ea70321f1f1a6ef18504ce57b48a13ac2f6f5c093770c90ca9de8f8e0f87939a3c6c96aaabb583f74cf4fa99,0x2db2c720c10ba482d0bd28452d32028a6556a59dccdc3ed87470b1a2025ebd9e7505788690c854a9ff60d302e,0x3f51edefae98eecc0ff79582b11be49c56bbad0674a11b7ae0beac26ff09a7bb2b663624c8860c147089df0b9,-447997099,17759⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l3 : State 320894848784724643 s3 :=
  jump 320894848784724643 26519808498167843408231553648941482304676038572804197308747250284058516096 46815429368742598070845887250432143451253857867422926983905880457 403827780415649209 59 s2 s3 l2 (by decide +kernel)
private def s4 : Term := ⟨0xa6abe101aeb76281b253f1268280a72a577a67798297d520d576a05810a0fedf05852857b3,0x21122499f68835db6c8d5e1f2f67aee4a9d936314d5d1d6fae28052d4508feeecc4d43401a,0x16bbd5184154486e1cf1b175e2d078062458dcd57328d9ba27ea413846a4ee7e47a6e0c1a81,824663541,35460⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l4 : State 320894848784724643 s4 :=
  jump 320894848784724643 716911131156808143879257335504946613556343186544518005273076242010996915179 1265563528735723079468934796571426577007174656860253541002535042070 200701400712415801 58 s3 s4 l3 (by decide +kernel)
private def s5 : Term := ⟨0x1adc3f6fe13be1d2edc83a9a221559b10ccf97cec69a6775a45589efa8aa,0x204c159e1c306094ba5685d11a798e05c3078183329a4df1c5637b135dde,0x268a5a3f545f2d75fba2fc42b790748907ff21e3d7956e4277f5341a0c49,587021413,70860⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l5 : State 320894848784724643 s5 :=
  jump 320894848784724643 356595092891962755705889451317634034434241334571183441787736350351663857155 629497471132841174698829002584738166492806576431194058458044563602 680069955854658681 60 s4 s5 l4 (by decide +kernel)
private def s6 : Term := ⟨0x73fc42b6187ec08170a52199be7841a5800fde1f06baf,0x247d75af22721565372e7139ac5c8040c299db0173256,0x80f2398c4345bfda2d617851f3868337883e5bba899f1,691146589,141661⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l6 : State 320894848784724643 s6 :=
  jump 320894848784724643 175047777104426497120646018499348797076243504108133997407845061226663406904 309011916347504341788665134872090742191537345535099913087041092795 344594139320516569 59 s5 s6 l5 (by decide +kernel)
private def s7 : Term := ⟨0x9b04dd57d826cd0e93bdcc76b7639e,0x10a7be29ceb7136b8026e6ccbc1e6ce,0x1373865a50c6b4be5f905f47a1f64e9,443154481,283263⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l7 : State 320894848784724643 s7 :=
  jump 320894848784724643 4945310853612928886304260689315057209672724338528861902078241904448445938227 8729959380731836386122050076114965711759290327728966751044626561236 477683607486334921 59 s6 s7 l6 (by decide +kernel)
private def s8 : Term := ⟨0x175ada12fba583f7,0x4eb93eefaad1d404,0x7231444f3ca26089,3124286,566468⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l8 : State 320894848784724643 s8 :=
  jump 320894848784724643 5947637035904264452768142106004967374332398711434385994327712386122980293 10499366222215750891298394743382940162255393162985894885815098061 196385894030379361 58 s7 s8 l7 (by decide +kernel)
end C3327

namespace C4462
private def s0 : Term := ⟨0xd27d8ae3768e7cb88514aca6c32a5ed00e1be32a35144b9fc86cdd68a286d5394a9427db0cab115b459030411141657b8e6868200b86aa910f81131e3e939ab8f18a13bce4bb6b5,0x597e792885406b3a7abf34e748d38919dc897fc46ea70826acb2a2683a05b8a15015a0649f32eeed780cdbfba8f47e1edd0a0acfc0d43b3806a8aa2358de5241c954375cb6846c2,0xd2a4c6912ad23b9e6d6664aee14ca349b94944e2c222af78e4fa58b070238bea466dccbf02f67d963d6e3f9f8241a05feec3508b959aff3d50382d2de4dbcfa84a7ef1f16c36900,-1930814291,1993⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 25083639401363509395 s0 :=
  beginState 25083639401363509395 0x4831adc610cd111e87b4e048f7866d8dfad2e16d35d3e26add5353bd2cd07af15189d7e7e05e20d937bd0baf6b6bf018236fc060791c513cb4a450669e9050cdd8076905c774b00fba44413ea23fda17c5efe9972d8accfaff2717685be7144440a982e4c085b0252ae8e0346240dbad54e75562c0343498913e925541ea5169f234e709f9fc844f1a17badb48ed8d56e478031487bc97c640205af2f55cabe4eb268a334ec0dcd362b98bf7285d011703e26b582a856e1aa086b968e4354fc36d916b57cd1219d309af6aa6998b7a3922f9ec93fcba1609a40a9d7ca092fb33aed046c83f722a92f0409c28812b5d136309e8acfaa51572f1c0f0db0b5 0x3de926acd5eaed225b006d815e3217e83e62003fdf090a751bfbdbd08d33c6ba6a239face30170390c4a8fa96e3e3008f79f4feab5aa7e0d253ebe377a72a8cf50742b5a4b3c8cb92b0f1a2f62901115db6f9a54a64f4ff8e6df0376dbde301cbd7a6e9f0020e399a009c6d21539bd456b5b64c7b6a7e433f18728e4124b51f8170c1bb0e442f7248c9c10a8b90f9e4db1fff856a19e7b1122245c9fadada46a2aacc4c1d733e3d2888d30fd12755b2e5aaaaba324ce7568d4b6fc7a6648b28b150aa445fe9361fca2e42c200dd5b84682db18d43279a39ddcb443cd046fe64d483d93a9b44388adc2082517c231ac8ae742f96de7cddd5c2c2 s0 (by decide +kernel)
private def s1 : Term := ⟨0xf1e894b15f5704d93517671002b2dacd170d58c72f6d3a4a6cf0c7c309cf15e51fa0adace2ffb24d6824f464cb2b9d82103cdf16a3462b0e063deea5d28f923,0x15570816882dab2c4575e538c3e7f828493f894f8fbc6015da95982a9588fca39f6e8a65a407cc2ff37f196afed533a76da121ad822a5bf373d9a616a36a0726,0x412495544b211c3ab6f74cffd57f3eb4c96d635d206f74816c989d59f3de8079cbcb75ee27ef63a438bf6fa756d69bd49a00c19c101cdad5b474d75b9cb28100,5616555421,3924⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 25083639401363509395 s1 :=
  jump 25083639401363509395 18619625588017553338656784845353541884630830789164197320689337174459238834311 3717711367343288885729992223895928314761648380669892487046130137026 3728043826329832681 62 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0xefdbd2403f102bb7f1e71a9973ddd503de3e8d0deba03e335a97d18e397cf65c6a296eeaf76c2a748410abc94f96474ca2811049e82e2ba,0x86480fccab80b23561e041e4a2f714a0e02e41a4c2cd3cb5c1abd6039e2e8a540009f742ee8f801f66a65876a2df2188aafb19ed1931e57,0x2617d7d1f34c8337bdb24625486946112017742a5e4bd3a8db44914db92b875e6b6a7a8c87fc190b478456fbeb4754ce2b365393100e7900,9059329249,7783⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 25083639401363509395 s2 :=
  jump 25083639401363509395 3248085259385968240601211847946645560663121400787757126845409385128737585742 648533099327754603650309643608871542375410964551079011966515227547 31545694797164487241 65 s1 s2 l1 (by decide +kernel)
private def s3 : Term := ⟨0x5c94bbcabf11c3c48e4acddbd749dec25ae4f6fdf05ce91097b87566dfa4d71b5afdde0367ec725ddd5b0ae00211f77,0x6f14091f97a94004685f38e08b3e188570d17dc389609378b5c244a158604fdc6ac9aeb2576694583d1cca005cc6e75,0x88fde21e6b4174cdceeeafe29d11344c2f4eae8874424d6233dc0d93a207d5bcb1187411376faeeac138557b91eb900,-4610441514,15499⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l3 : State 25083639401363509395 s3 :=
  jump 25083639401363509395 27498304019439662175243484624015020513055093451253308502666025021836854621709 5490484056861052863605030339489293488806525102143423957577808288479 82071446441786904001 67 s2 s3 l2 (by decide +kernel)
private def s4 : Term := ⟨0x25c732b1e7e69e0bf95867b80e8200d435de1969539baeeaa195c839f2eb4b77f234560f4ed5d1,0x4c70d4f12069b8b99fc37afa6912ca42cb5154636b9285754575cbcfa24cb7043a11c438acdeddf,0x76e2b2e73f474da48dc25dc2b003e934ba377bd04eb3c9b4b6f7d7424b524f40d0cbd798d120040,-3240808754,30933⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l4 : State 25083639401363509395 s4 :=
  jump 25083639401363509395 54973975422255751096414037727390307033793637669447882310690730201261436073086 10976449143364918239302937170894903836165302150860095472523654971022 21256170954014612196 65 s3 s4 l3 (by decide +kernel)
private def s5 : Term := ⟨0x190d0765945941841cbff6d0025cf4601de1807e56aaca289cc812a02e2516b,0x4eab7a1182374627f2db4381e4bd3b058e012591ced701302de6240d9bcd8e1,0xd0ce360bed771f3b295a0f440389cab8be42b0d266437e44eb9b9be3d77d910,881144614,61802⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l5 : State 25083639401363509395 s5 :=
  jump 25083639401363509395 4088426184900438680207893767306874767699957050528553759660158142309182254402 816320845459418738439039402272388315078072873855255899954503457258 10502841380003032516 64 s4 s5 l4 (by decide +kernel)
private def s6 : Term := ⟨0x101f90385faae095daffeed849937ed2cea8f718e0e0ac0e5,0x9cf78c147136f384660d17b1ffc84caf1b884c409c726408,0x1360fa5d49eade26b7cc184ded745da2a9adcdc2a6f2193a4,-7297420511,123544⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l6 : State 25083639401363509395 s6 :=
  jump 25083639401363509395 2895018381288165970924632551822743810242168471345895380128159364251236332388 578037549353789716929361337568931091484384424303699152022283194410 776415830781208996 60 s5 s6 l5 (by decide +kernel)
private def s7 : Term := ⟨0x2e79635a9d5d874635ef3a5198aac09,0x51c7560675f9c366d51590bc0c451b5f,0x6b67eb936e24d9d64f65c827baca02a4,-1657576586,247022⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l7 : State 25083639401363509395 s7 :=
  jump 25083639401363509395 77079295701916642281966284733271406637234842577369650962072226547783392645617 15390136201355289140510400749095210158962130720968518190712850386531 53252346114363501121 66 s6 s7 l6 (by decide +kernel)
private def s8 : Term := ⟨0x1f16acc5eb84a5156,0x1de7283da8d4d116e,0x2d11bdbce46e80c91,479411934,493982⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l8 : State 25083639401363509395 s8 :=
  jump 25083639401363509395 4974623801734498791683206705629890182807022560176497488701662998457652295062 993264626538278725851806056750567795661249076219017064064562688218 2747560138455415396 62 s7 s8 l7 (by decide +kernel)
end C4462

namespace C5702
private def s0 : Term := ⟨0x137ab27f2ecbe3ac281ed0ceadc1bb2e1baf30a46162ec099da4501719e45855772ebe766ca69b601e46333f5e69996357e1007926961e9329bd928157c5b5611e7d0a04d5c6ab9e1017500ba73bc003d7a2f5fdaab656680e64a579d2229c8f9ab09abc47dcf1,0xcdfd7d2b349c16ad3470be50e31a0dedf33c8602459aaef84676c0a05be41d82d605644bf52da293a771bb673b922c0dabdf525eee9786a55520d3303ecd2f2a66ef6b5890340d18507f4c9c321acb80899e4233478c201a637c732436d6bf8b62a3b34eca12d,0x2040d847500d5a62bf343abc167f5642f932cd92a3a9446be8f710d05c9a5d560e9d1563436f97d7dfb673fc8ba126ff6e71b1f1b3d7b94e21344a9431c35a8d7549f5d04e183c1597707a7a84506c66649f3495bf29319fd2f0ec2137a1361f79e01771f79400,-40934655434,1971⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 2551669974864421989747 s0 :=
  beginState 2551669974864421989747 0x93d85792a094354e902af48121d569f936c81cf5a90436a049fbbe92180d02f776371a4bb0e0337aa62819632443f1011f41db38fa1e307a1ea3e6a178ca4ce97eb8cc92fe67c9ca8925dcee7bdb1d3defb9634755a1e99c73a116018eb3eeb09a5d2bab043041da0525ce4721c7a98bbad9a10cf6b19897a99c5964471881a18a277e68ece97c96381704fdb6696dd1ad89d2a03120b18bc199c3635bf373cfbf559447e49b61f2e0423241d6a1bccc0049daae7ef1af1350d9ccf4cc42d85ac52e1d70dc8223d51cd090c5d34a75bee9f87e529725b4a69bb5e7605ca4c216f12bc6f2e723cb9dc1fae70ec8876139d42fc18a073fcc3104f4f1 0xc920ffdb979ab54dd07ac839ec7f9aa5d591172e5f32205701de319200e196c5329c95899091666f9f323b13e88acc35dc99024cdd6a743639ad711ab5ebe8d573e0f8940f25ad8fde9099fc1d1602b20adb44f177299269820ea5a1e765be8caf2ee6564956db70886acde469ee815a57c84bf66f58bef10de73b954d670541cfe97ec09647cef5e913f047864b83aa03948820379b2c4a3caedc23409cc7d107d8bc41e6ccac082d30cf5acb3367b79d12f1e7776c30dd08850697f90c4c129acf1e789f913c4804ad01e9993bb22f459e7c1b06cf8f2e6833668714ed4d846b026a2cc8367092e863f955fac7c95b8884c1e36312d s0 (by decide +kernel)
private def s1 : Term := ⟨0x2b6f72df41c81683cf455f9908b432a47977bd893cbc771ea558e8c51683ed1011c37640e35438b1b92c4cf4cf190aa34b41550894c3680ec6de9550a8b72cd3801f16ab0095468bd4a0f0f9cfa0ae6df6044155689e1c76883ef50b1f73,0x5a734419e73c36366fe6b1bbe958d0eae7a45a505f53a9d4fe42fbed6e7a305f7b3a742b0bc1ea80763d0ecad33634368b6cfdac57df7a55174f44cc97c688585a1fd3ab53578b068278832a7823302112fbf24bb0d0108d7813617c6a68,0x5ae5bd78aa3c86cd7752a74fddb233c29d1c145f02ee09090306f77f8789781765f635db667b4aaf828efa3e2ad72d47900cfa3ddb6c0f80908311101567dd3c75e5c60f82b58087d8f65ea097bd5b4ae6309110c729cb5c2682451ded00,2055351529,3871⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 2551669974864421989747 s1 :=
  jump 2551669974864421989747 57040918285374065423870092552606313919358716651541828530197995089059302339636 1129208807339840107756791858129299247353875945545509655923307903826 1675646015500305728356 71 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0x18c12c93efc9a584d6ecec56116f27d35efd77eec3c38b042deaba431d8eb0507e4f47d0d575fb34af538790eddab78531b3203a910852f0b890d0d212c54651608bf67f5de0939263a0998d4881d1185a1ab80c7ec69,0x1f1d138429d1b7c59cd719e52ef8e5cfc84e863b774b3e354ce05c3a54b0d5d77998730fb6a4a0aa5d0910abebbdfab715614aec7d53dc74583f7b11469ea95fd00502178afb791a9c648cd31cdf08c41655b5d40ef1,0x18cea9abb8f493963d4e9c821ab6e5b5ed55661696f5dade4db3eb6eb60504576763cbb02087e3f73d3e529b04176e8d99470162be8435a375fff9f0ebe9b569584d9d11aaf61fc4554c246c7eb4bdb93c607b0601d00,-21212051714,7680⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 2551669974864421989747 s2 :=
  jump 2551669974864421989747 13440194544981018127502550857281007345464364859511166976319512077525948016407233 266068403328018292785655681578756171492925871680435362045934495859177 4224469907762637841 62 s1 s2 l1 (by decide +kernel)
private def s3 : Term := ⟨0x2e54ab6f9228da58788ca3ed5619feed7e0b9d19f89377c5a81f60f603b5cd1195f7258154763013dc4d81ff4924fb5a2c2ac4e69ca742e087838361765022baa3450440c3c16f6c5475e778ed8,0x485a4552693a3411a2644a85a57b514ebd4c9abacca98278ef3fd4bad0059943fb55f6b4e5a4b7fdb5fadf8a37ec1f0162917b519cf9154996f9ec96c3b253d664077c9ccac9c02224b53065ead,0x1045c07d951f489a90e5854bc4b07e90f937be5045a6b32883950675baf20dc6e6d03c7906c7c84f36bc660d9756d8dfc6103accccc4a13a49baf1e0ea637e572ea046655478a52d31edc56ac740,42353885973,15291⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l3 : State 2551669974864421989747 s3 :=
  jump 2551669974864421989747 61581910093155753306594237313068703934732565697893409379991256142032552866 1219104413819232139122907381159191157905728044183835919527627428 449951137917410337796 69 s2 s3 l2 (by decide +kernel)
private def s4 : Term := ⟨0x1010922026f35e015de3fd80d1438879cd98c1a5b9e20a523b9c7f36ab01432e84a5341ebf348aa100bbe5d75122941cbe4fb80415c0a64473f6813065504f8596ea7066e3,0x20f347b1f027077cebeaac2317d8051b4017eff1de54dfe6dc61cfb44fe0f5243b31aaacba5a879efb2410bbbb57e4b96f777d21c1b94ecb21e93a9d9889adc9fe07955984,0x2ad6767149501e0a59a2eb701169e8d758512e310b4c47b4833c3665cfb2b6ed99d16aafc0240c8b2b93785fef9c23c114c4dd290fb20527e69901f1019151ac22a1b42140,30394784281,30511⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l4 : State 2551669974864421989747 s4 :=
  jump 2551669974864421989747 41811181318848703403155855907104499413138623799902626831231341666814925729 827713781785890970979902301680217252519396132685751244362934556 1793851657013886156729 71 s3 s4 l3 (by decide +kernel)
private def s5 : Term := ⟨0xd6a096cfb9e1e2bab1d5ef9a5a341c56f729cdfe222624c8c50a93f921fbfbedd52661a3a8d734ee8317c754f0793dd82e619675e02effbb46c62929,0xb064e715a84d3ce26dc1e63fc2a607a25456321fc688a421efd9d1aa6dc0885998c6c769eeceedab25034a47e495aa075fd9cc95ce642aa7732a18b,0xdaf8c6d1317d7033f1d8534bbbd3018c911e772c8a4be603c29fd30359034136278dcb33dc1767d65dd9f9dc6a9535ad29fc9cdcf36aa1ffd76b5540,-82110666314,60952⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l5 : State 2551669974864421989747 s5 :=
  jump 2551669974864421989747 20251302399546831210302121507731661519094500938289302742830437896393559030224713 400904293217423874558846994680400833607068680525982455565554940603547 923842911488524686961 70 s4 s5 l4 (by decide +kernel)
private def s6 : Term := ⟨0x4269efa7eb6141aff47b059515881ceaa0f06555b635e8d6c09af5a50be7c1f4cadc55aae63beed5733212b4f7c65c139d64ed,0x1d22769dd53ad5fc5c4894bdfe9e858006af06d11357e07fbc842a5b32551b334d36c50ce81bcbd0a706ececfed2187e89654,0x995f77cde62e1231405484364f872bab1fb0a18c573800dd2e6683154d5019d6ba07963f67a4fb353df4eb63268836f59365d0,-8050940327,121831⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l6 : State 2551669974864421989747 s6 :=
  jump 2551669974864421989747 693136002153630643508094208379472678530456905589970092764080998487483839790004 13721645826254133034671674704091511656400038397050994118396167269058 6742161522529054346596 73 s5 s6 l5 (by decide +kernel)
private def s7 : Term := ⟨0x1ec16a2e00c656418e77d672d24850d83a820f0eb5878725a9cf168672f3731d6800835809d5a3db623c18,0x249c74001ee3ed1dc96203196fe23d3c270a7e30f25e1464b356ea811cb0b025c0a295160d5e8995599c7f,0x2ba62aca6d0e03f6c5b40398101edcead254473cd1f62928d236ce85209a3d25ace066000a957b948ea2d0,-22295618771,243596⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l7 : State 2551669974864421989747 s7 :=
  jump 2551669974864421989747 76696747475288157230037596830816389869879679193468086367424752524793187798752 1518324833238562230682340252844840970439620013941318053334605339927 64817640148914866929 66 s6 s7 l6 (by decide +kernel)
private def s8 : Term := ⟨0x7c9b43fb24bc38526f230834e9836e10830abfb252b1e6978aeb84a895fa0420b0fa,0x30e9517b7d142e8446d99000d55f8203b4180f702c9151c895712891c59dd8b7885f,0x19ea9dc381fd7f8573bb031b64dd22fb0e08b663e8629cc88d9899aff390bd1863a50,92738007313,487123⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l8 : State 2551669974864421989747 s8 :=
  jump 2551669974864421989747 13392377360445448633961497111530657368991872077129693042940826529019975076308926 265121791885866868813328003409725485262756051114455461595565380839613 497094616381767550441 69 s7 s8 l7 (by decide +kernel)
private def s9 : Term := ⟨0x80276fac845887d2e362aec41726ac1fa73c5c4454c2e4edeb,0xac418a302c8d0a7059cd19c0d46e31b6fc4dac727f12544923,0xe3b01bb06936fc02474f88c72af210d1a590063d49bd554050,-73738840146,974173⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l9 : State 2551669974864421989747 s9 :=
  jump 2551669974864421989747 526910628481915738948125863729673255955959854013654209198262305928620308868049 10430970262190052189850143732370876637571588862162887343741578481825 8600338000386041479969 73 s8 s9 l8 (by decide +kernel)
private def s10 : Term := ⟨0x76f639d0c2b61af7a46d5fb2d7a1b53,0x66872aec35aedd5025268173a98ba4a9,0xc5bee7123c54c21b403d9641c634c0d4,64945612078,1948273⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l10 : State 2551669974864421989747 s10 :=
  jump 2551669974864421989747 7423357201227133555772233364420161999705749476994197572853469624637286956941894 146956265495548265996546611715021812708799514567793209780738450339702 5437416546077341301316 73 s9 s10 l9 (by decide +kernel)
private def s11 : Term := ⟨0xa5b700a9c376f4,0x90bdc026c9c780,0xdd65084c1798e5,51539214,3896474⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l11 : State 2551669974864421989747 s11 :=
  jump 2551669974864421989747 2107448795764407962338233923104175118136065125881308065145113788611504729061218 41720046113021712327866469646887333789072847200492968782676856734978 4217932528186059478084 72 s10 s11 l10 (by decide +kernel)
end C5702

namespace C6478
private def s0 : Term := ⟨0x1979ed62fabd20c67b8856d05224c9189f6d7b1dad14de7a289790a42942d31f7d7cedb928af334617bf9bdf34bfadcbf1cd6a6dd7e18b76a38a3f68f6f27bb42a169978b9339f9d0341d234a6137ec7041,0xfc5308fb5f90b71ecbabf3a68cb74914d4cf3c45ce8663898805615c4530b6da96ee8143c72584e0d77753f3bb872caab78222c230ff3abe46599d8b34e46b8dc1b47bd69c039cc6bf0c9aa414261bab7e,0x2cbca1d4a0352addb5ce513f194bda50a570305a77ea564f940d7fab5e5e25a81546f9acf3e59ffa65efdd20a0d290c299fa2a58b28c30698cff68c5ce349ef6a379b5761d1a22d2f62ed33ed2f9c60dfc0,1368830805,2781⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 123456818105136997195 s0 :=
  beginState 123456818105136997195 0x972e58307ebc56288c2a3d976bd7694c634b85307223aa68a0c46360fd7627febb05e69e537a7261d7d6408ba37031b1031c8d908ddd22d04b3ef01ec9acee667c565b881e45d30eebd67fa612d716be910795cef5c16e143295a6f6d134d808f815b745fd9faf0e880c7dad3b25bcbf9fd84984bbc2624c19eca583acb585afc4b863de65c2a0590e6e5b50a222f4eaf46b3891f4076602d25355444b60b954cba51982fecae044d604f22e56c0d66fc25632193d5178ad036b6fad1dffd805ca2614ce3b6da22e5d299613e60e7f40d1be10f0b230e7878f7ddf90b0be92bbefbd47d834344f081e8abf3da8342e0be0b956904f1f9008b984dcde87ff4b290b078846bddfad8b05c23a19d586ed823452e42241530fcb411daf7ac132472a8571bae26faaf005ba43830f96857c4c26a8cb2450fc263d89001f1eac251bf7fc9a2513bd2aae4de8a1e832a89af79f70340c4fcf77f7a552cb075dd8b731c1 0x3a70469125e1aa06eba29d0a448da0accbddb76abd0e6a83cc7aa58e9555785b57f47321ad39ae4ba689cbe1feeafd167028c4a94ac34918632f1431e524bdf22eeddd667b867764c8cbab997bd711f86180b4bd31f240d8afe61292cb0d1a9d54ccd4a5f84afd76acd7991626c1a3eaeaaf2d93dad11316c5c99befcacb1948020ab9b8fabb8eaf708bcfe42cd2883bfc2b7ddee77bae5b40fd23743bc5e2df1c9cca693ade206539794dbfc15ee66539ac0f21cd760474a5780b8b25775802c50af6fbbcc4f7bbbc1a33a0981c38f3c7a598714c34c7d0fb240cf68b0691f5528665cac60a53f00324ce2e803d43e0d4489e4395409f174786f6d236a98825c99d12ba68e15984d60ab46a4c953ab58dd6df1fee39ee9e757b7707d0dec13c256ac82688fb2a340c9083bfd432327214c200edf164a87ed7b3869daff2d142ac807bf96e6e0bca3443c7d4bde632e913e01b7a4b22d25b372215be s0 (by decide +kernel)
private def s1 : Term := ⟨0x487d1d00be8f768f74b2576418718e4a53ab7f3bfd1327b67efe0d4f18970e0c641bae105753241781894cbcca6280a0b61c2b9532fa7629c4b424e941c1783136908b69f301424d7da,0x84a4df28b2429da372bb2d1d47f765fefc4d1684413c58664ce910dd55190c994c0cb7cff5db68a742b7d12a199043ab412156b463c8d6d57245eacc1fa8f58717e7546018ab64d5fdb,0x1b8705262795a5b16f271cb4b457d4e7025f6582134936691937eee3a2e82337b25170571fe0c7dfad93f382e249687dc4a561c3ae70961bbbcf37b0c845d4139a9b54c0ec7bd372ddc0,11835896081,5501⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 123456818105136997195 s1 :=
  jump 123456818105136997195 4969279042511452874695395169662429821338818680407374808982163506567462055670 447235063142760147870477670132632832686242625370818067086501255335 1873697772716948025 61 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0xbdbf168aa9efb1d756588ad9cf59dcf4e91ba37828e264b74cf2933ee04772071d01c0d62a2c59a812ca5aee0a332e1c7b2b7fe371dbe3743129b22384ce56a7af,0x23fc5785e67a73998211f0a1371a3232e69e692f2bcf90b5b685999692d14ff7629df5f07f7941f50472a3b074d887d217b28d293f9111bc6a991eb10b7a88dc57e,0x39ff24f0a70a951e93181a6a1fda252c4d3e1a58e057650502619189e2fd6b2b22269d4d66ae704378d2deed8062c3e5020cefcb6b3090077ecd907b7ed04a4e5c0,-17903219595,10935⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 123456818105136997195 s2 :=
  jump 123456818105136997195 488666243344585889134808064996228744440914178019948830683157473550487867283265 43979956916948998051687114865103363524485129816274959824896642482894 140088436040231158561 67 s1 s2 l1 (by decide +kernel)
private def s3 : Term := ⟨0x175af648cf335fd772b0c4bbfb8feec8bd44597fd2d4bf40c6390d77c9fe31a2fbd55b0e0b114868b2292478ca4ddb3f2bddff393a0db4a0ed,0x13cecc4e254dcf5893e3b0880edb9227c39d524242bbdfe096985c3f4a8760e2d033f5d7379bf547da88aa9a80e1b38fec988144d415dc4af,0x3567a1c5560b521ce187611f0567d1461726fc4b8f4f2cd53acb5462c0b290c8721b0ab2133733840fbe2996b189f6ef030f8a9e37591563c0,11902334526,21801⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l3 : State 123456818105136997195 s3 :=
  jump 123456818105136997195 4929543690597140270444175252764367661928556613967710066574906185999039759605 443658881875745610857179728396774507211836372183459116149422045615 320525271866791964025 69 s2 s3 l2 (by decide +kernel)
private def s4 : Term := ⟨0x18c4a0325bc0919b8b74d71ba4893619086c3f211260941bce7508d34106f1db990ae88a71751fcc7e63efdb8e94fe273,0x40456ac474f2326d21b8ba0ce97584da296b71cb3edcf083d6c5ccc878221dd97eba235f08ca4187767796779efdebb4f,0x6f43a85df41de93eae4792955d6395a5845da987fc9960e7f9fc573a9ffdfdb18c501509975aa40d3e033830135c574f0,-9358471074,43535⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l4 : State 123456818105136997195 s4 :=
  jump 123456818105136997195 74592973964189122523615314618454362558835279574188989183422851712146856009214 6713366895979357472185318253571886678588493022477409959106889726074 141665567168811644676 67 s3 s4 l3 (by decide +kernel)
private def s5 : Term := ⟨0xfc738c8b5acb28618ebabb3f6736d56e08c5c91fce252b85d9275eda483152b64f8621ebbc113090,0xa225639c726bb6d116596bb96528d9c626db21ab42b6b6d91add44ad92acec0f3a462c0e4fadc15b,0x176f5ed229387c5594289d58e4a6ca9f1adeb0b09fac2d89d81a9955f3804357e3ea64c9edc3667bc,1520202869,87003⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l5 : State 123456818105136997195 s5 :=
  jump 123456818105136997195 158309616943533448382703243503452901232163998092505547667872505199814670441758 14247863910267456982756409436101357472468505946578581978870043976084 87580980842894713476 67 s4 s5 l4 (by decide +kernel)
private def s6 : Term := ⟨0xa0fa77c506de4398b847b89a7109a6f05f5eb7cf7a2127b8c68e92dcb9251dc95,0x66096bf9b071378b2ce4f612a3ed4f006f797b49ed4e04286e6bbb73e4d860b56,0xbb0f83e177acca38159f3769d087f30f382b4dc7b0720205b071732d1ae0e029c,15705553341,173944⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l6 : State 123456818105136997195 s6 :=
  jump 123456818105136997195 5059995922843830258728758867361448918932842447689717608204792573663931074959 455399581447423556865072012245899651168496884044875259139387688198 2311016762915831161 62 s5 s6 l5 (by decide +kernel)
private def s7 : Term := ⟨0xb3604092114331fe905315e67f149b722023191cdf867599,0x3a382910de39e6377e566eeb7401d8911bdc395c90a9cbbc,0xdfd41e71c26fed4856bb2128f5f9c7f991f0e778ae88a2bc,14173364001,347820⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l7 : State 123456818105136997195 s7 :=
  jump 123456818105136997195 1052086741642241394127424536735640127576530404488286393504216717394359663048301 94687796017231641446956129430787119510472337090156234671263336350376 246664405746996262281 68 s6 s7 l6 (by decide +kernel)
private def s8 : Term := ⟨0x10ebd182fdcab341f1ea701f3319e45f,0x3d26d4538f5b560ac910bfbc7f8a78f,0x148dbd6097ae38df0599368996283bbc,-5220508146,695572⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l8 : State 123456818105136997195 s8 :=
  jump 123456818105136997195 222563894863545090787468248236196028552305251177913563252162305407121931715527 20030748267718517836293963829358389796613194713105000920294095856835 200884247104842728001 68 s7 s8 l7 (by decide +kernel)
private def s9 : Term := ⟨0xb415476797bc204,0x9f9ff434e6ed295,0xde96c3ab07a4b1f,120338894,1391079⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l9 : State 123456818105136997195 s9 :=
  jump 123456818105136997195 15834228208980344310102513342527278013514470193457818848202040952657942341918 1425080377309859420482949374454152409959531798848262045411821557014 27253705302452357316 65 s8 s9 l8 (by decide +kernel)
end C6478

namespace C6939
private def s0 : Term := ⟨0xbcf094e4dadc01a17a127b3c00b374459db0d762dbd38537dd0bc077,0xc6c808ab6303809aa2f5a6bae5841a6b101d6e0dbb8a95cbf0388d65,0x20a7f5af0c945f8f17a2000447ff543c2f35959f89c0fa4ab60e7fc27,191628649,3761⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 33141190691077755 s0 :=
  beginState 33141190691077755 0x1fe0a0426d59c0fb68e4124a6636e7a7af6501304f13d8769a567fdbb3c39a522cf6c627c87fcb1e3383bf6024d3f6b75da15ce9722a49689fe5d56002614515ae3eb30538be73b095eea17bf9eb13225182f975a1283f6abeea44388edbaf6910cd6718fc3b1d411c5775b49c0dec4bdce619ea03a53ae96d5b5e2389f3fb54d42bf6ff664a446d56d9c8a96959c8868deeb412e98ddea27c05dc3994647abd618d6672e35855833f17de089392aaa680af1b1a38edbbafef538b1b096a2b8dde1ff84e08a00e359b84675b89f321fbd887a462db7cee4b6e815815953adb93bfc6a20dc69d24b5a7c426a2e9d2f5e4b757e158278c9a07693a3d2b17f8bd8f9202fdcb5515d452389a162d1ccee45c3da0c3c57618d9f85f6c579d6f87b2a7363d9fcc5d55f9ca1f464c767c095a3f1127a163ef456452883fd011190d151f0fb6a9fccb971387ef0cbe88fd324cc0daafc0351abf0d7062d646a9d4c4cb044ab990d623fa0ce344bbab857b3e1e2232ff512935e2882148221fe90e7fa081cbc6bd1d3a29748cb18b11353d9894a6e27f8b35abca57c76ef7610104ac47988fd82f2ebd54b9e84e0f18310397039ee687278003dbefbf76f1a16217bbda5ec98292a65c78228b681d76216bea9caba6c7e9ad998ad8e6ec33 0x2f01262f6a059bcadc99d219db304bf447cda39151d87da60e2fa7a31607e37db88e83bb0f464c6ba4017f0280fcb364692d28698397d371ca9bfd285b9145e7709802c21ec34354c4d24daf33505635ff2b78cebb98f6e2d9ae2b350c9abaa8ac78124220233aad2edf2040a9de31293ca16e5d50abe1badecc203e1f48dabcbf5e595a4209ec90ea58aa447c57d28d7bd644ab4b98af987f19f4d09c88584a6bf469194043793a6f67cad6d708789e9f3f08deb7902039c7fece37dae7fff014183cff9edf805d902bf33a212d4f5b99a20b6a8192557269a0414d57cdf0d3c5f29deb6311076ed9e241c29b1f426aa1fe6f7b91e630f4191ae1a9a99c19747734a1e86d9c3c9ee416ac432860a258b407a99f5cb4755c082f0b29066fa4199325eef886899dfc496cd5f7197ec974695ec2fad3f11ec369a7e58447a0bffe16e318e0f4ab178dab342a5a35864afe2813276afb647b71aced4d873856b96c1f8ff40dc71b42790c579b9a726d1b2627dce5e3e85a3b5a7794a073824e2622cbc8eabc6933d2293091fc2eca8e3a0e3d9a69c643dcbeb211d97ed20749562583fa3d4e89821637a9664359043edd6ce6862649173e34c353e5d84e110eb8e7074679532ea30b6c5f497573d495685c3e0a9d7f09c68 s0 (by decide +kernel)
private def s1 : Term := ⟨0x64ef3f4bf4758c489cf354e33b007da51c250d4b57,0x1b10ca3a5ae07382f4612c74c3491732a8226984559,0x401480a7aa1ac4c6de2cf942aa3f1ed31cf28b5cdb7,54601221,7466⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 33141190691077755 s1 :=
  jump 33141190691077755 147270938800139759024029084853046038205115311501523926425553781661512667964 808971089769074564207046533241679384542506500220180659520905381985 36721539117565201 56 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0x4cda14525a16ba79726cc26f5059d,0x1a58321ad5fff0240c2066116969cf,0x60ccf5d2b0ab16a4bde4cc0292d24f,78433941,14880⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 33141190691077755 s2 :=
  jump 33141190691077755 9477514076242990249023438476476714410287987459156303386448005343594907984 52060745677495198389510680576105949126780899025141619953315476115 2981293334690841 52 s1 s2 l1 (by decide +kernel)
private def s3 : Term := ⟨0x20af4cac69479af16,0x2732a2390b89e0dc8,0x46dd5c0c6b92a3947,860574,29707⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l3 : State 33141190691077755 s3 :=
  jump 33141190691077755 2136384077613707303930717169490400821860678655120044393763349996457605157 11735329247665662699607965992450061548887881305146172410395774231 6151883100791481 53 s2 s3 l2 (by decide +kernel)
end C6939

namespace C6950
private def s0 : Term := ⟨0xf6f126b52fb70c8ffdf5c578b988d8f82e017d5258c828710454ccb32889577d049834b5,0x113dd8de100fc762505cbcba23b6af3d1f7ea19c6b52d8e842609117c60a2172c52ae6105,0x1287163c14f7e1775e6309101e15d010a9458ea82c20c7ca063a74f4d63182fa59f145d3c,-268678266,1955⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 44953234770450435 s0 :=
  beginState 44953234770450435 0xa50bb6a6cf3bd371b0c7e21ca8d2065919b176cb35866a57fa40a30c42586de856018635fc3c9589d3230ae3d1c1d12e18ada083443e9db8a079cd77b8fc283eb697caefb3f471372a284f8c9ea7fa10abdf0cab18f26294656c4fbc19fc12d24912fb10ab2eec1c289606d2917f422b10fb797fb50d53ad650f14aa0b664c2c199db9ca80e0a81a68f18569331ba9c5037d2e43d790c0801f210aaa13eb03fea762b69daad29344182d3fe42ab54544ac9a961917919c5317c2809389fb802b6e4912ba001d46a5f0ea433fdb783767bc044df49e1f35a23b00ea6f799e66898834231d3ef50a8a86e10cd1d5da3c6bd0272ea49e443295 0xd0f5d5a7c2236fe16166a010580609ad1c99889f83e6ecc64abcb3cc8645097e93eaa44e52145060559f3d6b14b43192aa8df5ccbe342169670429cd7f5521eb830e94079f1d110b87a93eee1983f0f0a6be4fd4ab33d6df35bc4867ec50cb53536ef1b2a1033ffc92fb673e35eafeb277090577eecabb7961ccad790702a6f175d1ac6af5dc26a4b586a813f7070407003b1d780e7d70d3dded7d7e02073a9eaa460cea73f07e831834f13e917f2f546610dae9ac418228d5db5328cccf2059db92eae22d310dec9b7ef589ea20070c532ed5367ece4e2649ce732227d8a52c43a7e5bfd25c76636876d88e10e8c374209cfa969 s0 (by decide +kernel)
private def s1 : Term := ⟨0x810585b10632c10a933544d975e1d5ad073992e83f0bceb8bac3066ea8,0xe24754ea4229f4280febaf1ddef0a0bebda7d2ed7465cc4e4d2345a031,0x127e8493cec70f058770bcaad8a0d42140d0d9fe234c2d7cf429e9aa517,130016701,3853⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 44953234770450435 s1 :=
  jump 44953234770450435 21312482792909429743781566988779333460599128434198566053541340027979261714 100520252652345009663793694429075731781743759070681116811324563692 72188010620766756 57 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0x4bbb698e27ccf02dc38f2f384613a3fb4f6b389ce8251,0x946f684d0fa61c50836cd98d72cd002ba5f5dc169aa8,0x4ed5ad1b089ac6b7cb0712b8103d7a8a5f63c0e1eb59f,-240807831,7652⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 44953234770450435 s2 :=
  jump 44953234770450435 30691788646454942681492888475361458443834268971880011845053308624478200622 144757716830647233060873685989590934562719631284770399864740286023 16904342538923401 54 s1 s2 l1 (by decide +kernel)
private def s3 : Term := ⟨0x1baba64171f5d8a3ed7576e1a7803f8,0x3d3e63e84de9419af8b58d9044bd5f7,0x61f62a96f82087f7f1a2e12ec6315af,-367577799,15248⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l3 : State 44953234770450435 s3 :=
  jump 44953234770450435 1303760311295596847671173448476150704235409911721176731624980087449458678901 6149181076788227363772211945739778162147683595275996818962355613172 57988411470924561 56 s2 s3 l2 (by decide +kernel)
private def s4 : Term := ⟨0x33ecc9724c095ed8b,0x2b743627112903240,0x343e7b8c5c9695a5f,860574,30439⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l4 : State 44953234770450435 s4 :=
  jump 44953234770450435 6748794410246427357008415234151374882184898294962234543229042771671212303 31830665897002023041738307408999989613629961745041507930104107761 135113438317684401 57 s3 s4 l3 (by decide +kernel)
end C6950

namespace C7419
private def s0 : Term := ⟨0x2d652e759aab5e9fc7540c0f8278514dc8ac752dac3fc652459b7312c3c5240ff2021316e6cb854bcd47b3a7,0x366de924d12fe619241d939fe5d477df5e738ebb4f8215752bbd760cbe710691e232b4754610f2102f83449b,0x6c58bcba1fa07b522183745ccf2daff48e8ae09e7666a0d0ac87e9c3aeedb9e1c338be7fa3d3b47b2d52eccf,314656309,2938⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 328177563864372915 s0 :=
  beginState 328177563864372915 0x9358c0e9b2b9f6d791a0e91d2a2adbfeaf001313e948f1d15cb32f16668fc4d558acdb37bf5d58d2f4749a4a4391b5b289c6c6c0a3a45ceb24f8fafe203c45859f9cb5b8948233c7903ecaab841d4f9aaf57ef68efcfc37c5918c26b0f121e7e03155304dfa1138f8c107bab448229bb655dc07078df72dd629c5efac8155f47edd9d6d34c7781b73407eeb35e1ebb5d0a3c127b105afc9cc0540bd6cd057c4114769d847bae32682e5248bfc5ee01f49e8a0e91dfd89c8feed3b18521eababc9e1e8b5e9bb5a894275da63f751c530d1db99447f9fd678800becf6ecb11d044ede1e38ceb813d46618e694f1c30b60de9523b532518c0f201259fda109619d4b24fafbf1bfca7560e48cef152b879a30194d8ab5408d2f08148f2c961c7db5289fb7607b5c53ff64817471dbe52d6847824038542913ca7536f357c12768c8fc9e8c49114e4db7e9275f0e6fa7e1e62df56faa2bd584490c57eb8fbb90fb610de826d7bc65e7ab476388816a17c6da6c21721 0x450b42661ae127c9064e9c8b766f81e3cbc7d412d78e90c8851f39a62976f897fb4cf43c64003c5656f6ad242b08c6d1ddb273aa70c4a6fc3a816f7d3b47853248c369cacb64948a85c9fac2caf728c4d556744f6bb79bfc9c141fede8b5109b38c0277f49d124c4455872c5919d79f190b146f416061b37bda4dcce3a9e5af2405cc9d31abec9b76bc57aa5cc68e523db1b9ca6ea7d071a2a23d5f98fb2e47b225034b0d9404c220d08df48d42d2089a70cddaeee594d60404051b2da6a24b898bd0f31af668292f212ed987ad05080f671491dbae3ae4fcc26187d5ee35fb0f82c69d751fbfefa2884918b1438fe416d8208cbd085920ce1e4589f0171e01a502bcf0b4dedfd03a1b1d1706196c028967411e8cb0c6e40f93a4da443102780aa600a26704817c5813dd436bc65c9a7925a86348712b1d08d3e232c470710cb6c0c330536a95faf441a0dcb8bf9fa0b63f7a2283e2429fa9047bdc0723f5db7f651516fb070dc7392e80c35e828032 s0 (by decide +kernel)
private def s1 : Term := ⟨0x37585a50848812b5d2b2800194f6a2655b6e5f76475df014f84af4d7af6d857ade331bed0e,0x3973e53940cd3508717d301b39e9ec8e85aadb77caac80b06c8e44cc7b8a1369c506029031,0x4eda8e754dfc32b257e47a046a7b0474148d53c74888ed05b7c15af799f7372d5cb1969c07,912224149,5819⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 328177563864372915 s1 :=
  jump 328177563864372915 6278894535876952101710436998910840031443780612345059543882919091407236845237 10960459080855993030340228734496354223567293833531967696617988539470 99008592793503481 57 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0x2fc91c572d0d73fdd11af4ab1298cb3d7f707754f40f6236204d542ed2c,0xb46314d14fd25dc7c08f3e0eff7441fc165246fb0c91dcea7525832c55,0x6d3fd5cc073d5991c2fcd1beaae67849e541c5cc2e90894d087838f8ebf,180529189,11578⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 328177563864372915 s2 :=
  jump 328177563864372915 4077602837312664525762568007850734899937833759870033126538603291270805748 7117877007008164233899050565135437998038537895295648364953676721 832152898018774201 60 s1 s2 l1 (by decide +kernel)
private def s3 : Term := ⟨0x3d60e13d3b0081df51426d3a82f75e223e6acfbb7773b,0x72e073a1f9b9eaf5fca3d499b909cadbd999375e3f422,0xf18c55ed54a3281411827d6e4adf3c4fdfdaacfe609d7,-449755235,23101⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l3 : State 328177563864372915 s3 :=
  jump 328177563864372915 78757488523418456557455479135670210800231676017371347883709132820251840480 137479332602192001368064820021060409465189364486936871092977053293 32590788080997721 55 s2 s3 l2 (by decide +kernel)
private def s4 : Term := ⟨0x3a16c84b02d7521d1b4babfff336d82,0x2c77129b1dd29e49a1f223256c6782f,0x560bcbd0eda8a439aebe9a71cafff1f,473297521,46144⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l4 : State 328177563864372915 s4 :=
  jump 328177563864372915 714855242926294393417259072989060743309857423849359963020824212471257228115 1247853677754871280919856345334557809749609323485837545802582738420 202279771409905225 58 s3 s4 l3 (by decide +kernel)
private def s5 : Term := ⟨0x15c18b82038a72636,0x174c9a3687dd5f933,0x1badb17831ed474ff,3328446,92230⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l5 : State 328177563864372915 s5 :=
  jump 328177563864372915 20660546066093762394751119810262490161271303178181064749716191445253694589 36065117585851210820053324201584917225174158301282228685428880797 224010543384745441 58 s4 s5 l4 (by decide +kernel)
end C7419

namespace C8112
private def s0 : Term := ⟨0x1cca3847ee9cb86273c9f23ba1d374bf4c5fcecd2d44c3e0831cf53cdbdfa1bef0844b68c7d6,0x356af6b8689d58a7d682a60dc1fa3aed0f50bd384b2927576f35c1d2bd74b267a9867a46f023,0x94766aa25c153bf52ea80be640720ccc0d819c5c5134220fbcb4281547a67cbcd01f8e9a0e10,2059313,2566⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 1715416205248603 s0 :=
  beginState 1715416205248603 0x1009865c9dcb95fdc7fcfd0bc9881decab63fdf159d5b9f1260bc2bd99136094dbdca7588cb39ae98e8b4ec7f7560df86652a2ab7d449d29b7911f07edaf686633acb7d23582ceaabe081dc4c926769202b2d9845d3faf9cdb79ce3a4a15df36b01e360a85c9474b48028b786ac04f87dda5989290940a00895acddcf8069d9d5422b16c60297268cdf9e0aab08800444653269c78376477c67738711d68fc5fc0067d0132b4563f1e77d9e20192e811562a996b291d95839fb67937f698a4f966c49613cdfea723797fc072f1e1bbd4dbeaf1f0e75ade3202db196456b88a52dee9edcc0699469de5176d5d92964f84a8dae07c5a03aeffe585444e094154605dc3ddd15f1b5c89352503318f64a9c22ab496454136c966f7d991f818dd305600ffad43bb4aaeb105e94830b0bd64a1b38a392aa2a3bc139c63fccc5f518ef6533297a06 0x67f0b5979f4423a61e0c80e9c365884c7a3f252dcb4fc22b987769450eb618219b8964719d36e5d9703853bb667474f9d3413c2924bec156d318dcdbf05f02808d5b13f9bf8c6903e150fc50012bacbb245561776046818d91513490aec9d6d6467c3c74412d67281bf4c05f457f301988b9c36e7edfc86a8f40f2393cd35a5fc20264aeb42ade08256e71c8d9a9fa103823d83a28feff6c81a4e107740eb27025982f61db645edd2d98150c0fbff81bae73faa1005793322ab81f07cf8ebf04a9875e37abb29b0f1e544a4df8e90e74111d4b92eb593883bdf331272032157ec0cd981a5832e6a9a687b78454535dcaae8b463d1e9fcc70da0a67f7020cdaf2b70a75cc23329f3d05fbd1ac1e4f93d29880afda7e95d47ba07e1a0490b409205dd8f7ea777677e65296020ac5a843ef9c4b823156f9a8c5e85e45dc2e4a7f5463 s0 (by decide +kernel)
private def s1 : Term := ⟨0x145043802a21a272201ae1156f511fadc2d84a3a537aba1a54063aa91e24d4ed49,0x1b977174ca6d2ba6dc8472a33180df35431138a83aee9ef28e8beb0fe48e2a14ba,0x267dfcec2d273aa75a2d6902e0e2ba94f65fe99437651f3ae7ca29eabbab8ef810,41205893,5090⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 1715416205248603 s1 :=
  jump 1715416205248603 1764368107763649066681172369773958755308250007136726450653136015851767 42599494412368886056755258750859100631770517405906670995965218 4240770031969 42 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0x1f93e6fb0eb1db83e949a2a0248959cc542bbbb53649935c00527,0x5417804758bfe7350bcc0c7fc0603763ba0527bc4a01c6e3f61d,0x6618d8008e300ad53ae3864918e0cb28ac44ff66b6f5bdc6a2a90,43521534,10129⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 1715416205248603 s2 :=
  jump 1715416205248603 847627832992576180577600680574554974246091876996500767072345198468690383 20465410237494847725559227041769020369800723542624696842402291021 1697925617927449 51 s1 s2 l1 (by decide +kernel)
private def s3 : Term := ⟨0x28bbd6b98cf8d8443fd611075e813df64bbbd7c9,0x83f0f1cb39359bffff40b0a48159f466958a1119,0xf2c0c3010f93df3b62db403abea708917ef0a2a4,38883582,20207⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l3 : State 1715416205248603 s3 :=
  jump 1715416205248603 467347195690984603819644910043952046569589654278167483546955445099436562 11283787189232792801587679813188616120181435608909262925799875878 1894123921713156 51 s2 s3 l2 (by decide +kernel)
private def s4 : Term := ⟨0x23621d45a33d33c25286a3f878b2,0x267bf430d2b240476a7830132cd,0x2d316ce28d11f14f467db08961a9,6425617,40363⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l4 : State 1715416205248603 s4 :=
  jump 1715416205248603 19394440731856747292581659744305188970195281601231135720496374326468588606 468265871476762212709562129757921199900228196441846280240740975176 1511932949150724 51 s3 s4 l3 (by decide +kernel)
private def s5 : Term := ⟨0x109ce12ba310dbfc0,0x1aa04ef89d7270e,0x13417d40747d18f89,-33098,80680⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l5 : State 1715416205248603 s5 :=
  jump 1715416205248603 1323421007810024843124218216759968295540026101945694007626423150567255 31953119974988180271384927853538464580320117122597659601700257 41288553830689 46 s4 s5 l4 (by decide +kernel)
end C8112

namespace C8340
private def s0 : Term := ⟨0x3f0fa7858a8868f28d7eb81f5cff126f251365ef8916d79f1228147bc51,0xb531d10036312e644f4300282f08ffd7dd3079b45360c57b9df5f2afed,0x4ecd4d9721ad3dcc8ff120c1253cdd3323695fbbe6d1179ddaf258b51f4,-273087506,4052⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 48281801999017587 s0 :=
  beginState 48281801999017587 0x1441755b88be25c64f28aef83eae972a6e770e8210ab0edd9d7eb51f5853318e6b792ec6753158ada657d69c38a9eb4a35ddb1a1f2cf56211ae989292c157535d82991d1e4d6eca370f76c3fc58911908bf28c366a321655d8424298348ca224e6d55d5ca82a472047ff198aef47a4efa7eb71d7f5b332f0ed345bcf0280be81b068d67638e07a2ce6660efe2c732774afc1592e0f7ab5a6cacdf36db36d0ad67a07409b108098914a7ad3dfff59a490eeff5bbc4555131604e0dc99ba292b895bb830e8c4116d4a86c78689cfef259735908d3d7bdc14f46ceeb2b96b1a4bbbedd166e09d4c6038e34ed70d9169a545458d1f410c640f20c961e8c91694e72ec6487219f89f4248379f7c5686c041d378503d302b80e2043a094e15f5ced991b99abb457d1cfaa517c887dbda6a5401ce531ace0b876c168bc46d58278046e6dfedf6d925aa555c0cf31be9c06da4f00ef0eabee99cd58717adb9e58a2a0784e5fb54e25fb3a7f08a8dcf63695acc75ec62628227b8efe68c024b639d5111513005dcbebb547b9fc7529b517d6ac0552937e7757069c6ef4507f2eda7bb72ce88d3e3a5783a6f521471c067c101e32921f73064ecf4328c66db46b6581dd49353bd9bf36caaa64dede7b1520f011195fe216ebb342d1ab2428512a526c3a8c63e791d36e233a96bc5760dfa05500d0c33f213e93633e61dd6f7c1f1d0bf1 0x18bed5bb7334c9cddaa9ce0f2e80d9d8c299deb5450bfe3ce798f776b94979d69fcfcce48e7f6d0b4d59003c4bed34ed301bc8002a8b053f9ef686a18a3e54cd1860dd37d7240d7069782c7a33ee08173361adb64f6ae1c19b372a5d0f953b8c6dc2bd88d2597aa8a8d445758ab36b358f7101c703d1bee12628fd1480b6eaf10e704974dccc066fffbb8e4d3b0d39e1c4801789177ceb008011836fb57f7c5f136a424f5d44a6865e952d5664adeadb094d7eb21278d1e55f7ab6ee252bd4123d6dea42c97de3d0054d6cd11de13668dd05d1fe5e224d6131d37357506bf6da6812f5983f3ad15e48570f123a71db2b0c60bb9198f0bba91b7cde44e7597e6658af6dfcff4278961855eb761d9628ab38d6902d3ff572b187d2b8c85ea60e942b235fac55c4d0790aed748be1a159b009036f37f0a6efcf39e38cd2e5d6bc8f2691fb690fea1df7273056c85aac5d8eb1fee80eb3e9db26e776bb0952c67e36735475682a765fd602fb05a75299c5c0bfa138fa08554985ab8c54be30f96cdf653e620519cd870ef8909e0842052673c3a65e8e041ede0820a34fffbeb8c9b830c9eb435bdfda7bd4582924bf962dfb728a597b25123b20a6683f1447d4cac398b84ef6befa3d44b550518776614f3c2d38ff26c474314582078b6aaf4e231b6b631e38693986bd0f3ba448d499b56937ff67efa911820787f3c1 s0 (by decide +kernel)
private def s1 : Term := ⟨0x4524479ac60538edfcc7da288431f4bc7e7d23978479b,0x34bafe02a76b375fdb693d26ff23d2b42a4e0813ffe8c,0x4c23da25a800f6f039fbadc62ca6e52d093898ec7266d,-237816647,8047⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 48281801999017587 s1 :=
  jump 48281801999017587 29962811146637643664669627563405810756630065910468961497840678065317933844 136361202255304362868006822799850776831855078666810501669711122538 74576785933300036 57 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0x57be673a764c550e3de939bac3f0204,0x29b042d167b8f1f3a4da5fb9b9ec2cb,0x610218abab12c71b69dc355e3dd877d,47511949,16038⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 48281801999017587 s2 :=
  jump 48281801999017587 4247945157490298414763928684698302512440656313281215899651905408621803379 19332462029517479146467916273177675921653240180884268373268480890 56556757590322609 56 s1 s2 l1 (by decide +kernel)
private def s3 : Term := ⟨0x2f84be597ee7a15d35,0x387054b6191878d667,0xc1894c4622d76d05b5,860574,32024⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l3 : State 48281801999017587 s3 :=
  jump 48281801999017587 3715376513734250704439181424219659048355454996601773946739070533287328671 16908734155966435669107222419663922447376595793477144209947904129 2257385297778601 52 s2 s3 l2 (by decide +kernel)
end C8340

namespace C8613
private def s0 : Term := ⟨0xecb973d467146c943d3b9681e3ce0ddef47fd2548f9bad480acf18b230c85672ec1957edec67b69fed5bbd2ffb5,0x395a41f90288c6d144a59d15d6d0b730d06a44e470ea99c12c1fa70853fd8dcc521311a4006ccceb656a2020ec3,0x3959587085bc2f707be822f5eb8550f6a0ff8aabd29bbf82335eb1aae17594ea805c661ae7155ba2a951f43a9df0,-564565426,2098⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 531747886299544915 s0 :=
  beginState 531747886299544915 0xbc7d2fa731154e0ce943f3483bdc6d1c4c36b3ecb94b17cce8517d4e80c3e128d5d2e99fec722479ef5c825b322269722350e9aa1b5729f20849392f6572a915e3ef51af164ed190bdf171dd196e3271ab767b08663e39c33b494201fb5492c4f3cfa25eecd4527952415f5ec0cebb9a0c55c73dd4f42172dc75c4c1e13feb49d0c5e4ffa3c6684aeaca2f639bb9a1ad00d6a6ba45f14c5c95c2c2ce55a328a22f375d7741813deb023295b3f7638c9ef644e2c47513b2e92125d5f1d64d1df575da4373d8fd0cca4e713c2213bb55ebe0bbbe7f930bff72d0b0aee2b381fbe66b688dc70c447e74cad081c83db2909a687157888055dd8fb64f36db79bca0ffd318f0e6eea3445a2965 0x4562dd266f694d698a9df22395ab422b8bae5f44e3f362c875afdaca017888c053b243d48297d768598c87894349976429cb8a33d495d3139617ca7eeb98dc377b54766acec50123cd2d6e935fb43f05f5988d1d1187318d22625315f0f61103eb504ed38704418c046b2af772cdcf110e535d10ac3e9ff100957f438244f9d686cf9ceac3463a0530a322bf9dcb906b6d49c1c865aefa62b19a48a34cbe2133e45380b553dfa9794b6885046a1c8fb3d47bb180fcacde38c437510bb5b56157400141e31d5726a318a3a55b1b081e77b542877007dfb8fc5f45329b71917cb2d2a6a96c998a951f5149d04512c913da94442bff5aed3e05931b310875e3c53b79e1d078878d3 s0 (by decide +kernel)
private def s1 : Term := ⟨0x5f24678ad844a1cad5619aba36f5a3687c2d267cd795261c05f45851ef2cdc4900bc856cff80,0x5ef1258927148d6c1b54e417a22559b6c0f45e72a286f008b05c3db3ec0e701834bde472aea29,0xcf7132f63e293628fffbbc915c4157e8ea7e09f3c3141d01de3a0046c3d69cdf151e908910b3c,-933953411,4137⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 531747886299544915 s1 :=
  jump 531747886299544915 1195796418144132170253600487923283258976951872718383389155570515661755857398 1639850898322333827878146236599804510525806964012714762973630008724 318734120234561476 59 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0xfb90e5beace1f582801d50c5b077f7ecb9bcf006b8a9be26065c796eb6f770,0x108d16bf8868537074abb3befae013b526ad9f88ad9eefb110efd78cda15c8b,0x1122fcbd1261f687e0a08b450936caf5aedcd9ca1966e9eb2d49c07340d3c5c,-737464251,8214⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 531747886299544915 s2 :=
  jump 531747886299544915 134863835695882343410989357746123194182464520938543140175358877119513770948 184945011342584374830143512408272448183142383196500795627724567705 872268973918534921 60 s1 s2 l1 (by decide +kernel)
private def s3 : Term := ⟨0x1dc4907ece26cf3b07a555cd1cdf0af210a51dffb5796cf2,0x192421a9043d90d5829c6ce6ecf8f66d2726d9a45160f917,0x245406af7261d103349f458ed446a7efc89676cc9a7034bc,-497885911,16369⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l3 : State 531747886299544915 s3 :=
  jump 531747886299544915 1610619461007067892933388427105799438663064335802194056381993006115341385842 2208716910263839110231450503485465322818384567670610304058411526665 543853521502991001 59 s2 s3 l2 (by decide +kernel)
private def s4 : Term := ⟨0x8b205b61cb55c5c6eb808ec655a914971,0x49f1dc5029664d91ad0076f7825871e59,0xa8f5cbf069e1a0d1545c4e7da121386fc,1279299774,32680⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l4 : State 531747886299544915 s4 :=
  jump 531747886299544915 24932377041209702091377640177933613323490985200136514300260446470437434816223 34190921019643704820933608366073844138342635523693348436246043214695 247890380372299921 58 s3 s4 l3 (by decide +kernel)
private def s5 : Term := ⟨0x3be2695405186a362a,0x187d974520570162b,0x77067b73acc3be34ff,1276531454,65299⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l5 : State 531747886299544915 s5 :=
  jump 531747886299544915 2793543784195401243522004450237119580199539597468022852882386546225161938 3830915709820634704936639938965764614071477933611176858976641086 1636607911756451076 61 s4 s5 l4 (by decide +kernel)
end C8613

namespace C8815
private def s0 : Term := ⟨0x2587ce2cc39c02d833c29ff3a3027730fa5b004f,0x1e35b537722c074f399da5d141ad8225183c3554,0x2a1ce532bb9d149ca90f08ee054828031012fd4f,9279573,2345⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 143063984729323 s0 :=
  beginState 143063984729323 0x17f896d9694cf1980cf06c15f96e09e7151ab5eaf3aca92cdad2f026dc67c6406de69faca1f686b413bc3ac1801b6ead04db2a9726a0ed35af6d7077d84b65d3ad5e3c00113a4bf7b35747106e52951ec318e17937b0a6632f6886137165c034c4ab6bfb877c3addecc8626f86865fd59a1707f14b6280162f7c248e4870e45d6c2c11a049a0e06425248b3f3cea539443b66fda87d9cb215e07041a5ae6842988b7086956c898128a74b8e2e3aa97bec8ece89bbc07c054be7ac3b1b07ec9d63baed5abab0c079e04a15ef65aac27086fe6a99b0d94b059dd6f205e204f6708b24eb1e6befb76c749ca467894b167fbe404aec599ab389076c91fe759bd8b105b272510f70bb59d659bf1a765c2dfd596319b787271dd19d049bb492836120573e505564e15d5f80 0x219f98286290feb3978915373cae708fab43b8542d645ccaf07534628ebfc131d5faf329e6cd56bec298e0a56388d05d2a766c13382ee2e18d5ba56e6304a514aa159d8752994f202a4cddcad15db0619d20d4aafa02224be2e09249dee1d5f384645955e0693cab3aee7f1ac2a53e28a04c1106f0b25990df3ad7af58456b1620b7d2564da374a472443dbb3127bab3f284a3762c0104328e0313059908ae67876c05796ceb1cc35228874bed300a5badd69c4931d93982b6c546337f28fe32fde02d459242ed958fa4aa9a457c8aff559ccd9ad552afa03140928ef470cfc3be7d3b38282107ec71f131c7cbcc8c28e638f439ff644733abfef7ae379f8b2ccdfce9572529ec3258eccf54567d82787e9dce58600d9ca1554c1bc15044d79869ae952c1df s0 (by decide +kernel)
private def s1 : Term := ⟨0x1c5c1f291fd62580a219f7838b1,0x89a3e1c17fbbd3f96029af4861f2,0x89a838d2eb8e1b0025574d3665c7,10645149,4643⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 143063984729323 s1 :=
  jump 143063984729323 164309003939191107474024396729997003576679648862127421449453834629381564 13737136204360243763441664976645179854758175228624068643913518295 86110475062329 47 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0x29cf52c5539481a,0x12d0cacdd31249974,0x155eda139755a818f,3854,9239⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 143063984729323 s2 :=
  jump 143063984729323 209823261528561203657991954694982106498845684319499510161563132421120323 17542378405067068724209361161170495546814166574140345597120057615 113319197232201 47 s1 s2 l1 (by decide +kernel)
end C8815

namespace C8821
private def s0 : Term := ⟨0x37b0aea0070ec0e78297f18271de0fc23b94016fb3a42f7c5b6d332bf58e1e8c7d48034621bcd669943bfb6409085714c,0xbf7b8cc9244e0adeaea4a1fa343e6ecb690864b43f9a05b71e6504dce5d18b55d547205347d5346abd395e21bdab3b661,0x1e1230b8f6954c9de98011b2345838fae9d5e2c56f7f431c03a1b8c26d89854e96ddd819ff44581c9b0f3f7c3d35b077c0,-501231651,2876⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 139067062352720755 s0 :=
  beginState 139067062352720755 0x2650a64c43556869251c95fe1ee7d4dc0eaeea8fb9e595c75943016d007e2c3e105843eb73c7a5b286007da18821d6ac428743f088408bdbe63c9645c947ecf4d107161659348cbb9b0d8a75e9ddaaab16ea5287333a2b23de3373cb50bf8a50b70ee90025105e79017dc4e1b94439408f359577908089943879ed421201cddcbcb082925f2f51297614b212aeb03d33be4f5fb92e4f4406c5dd275e5aaa2faad683433aa3d02586da7abc3d8bbdbac47610ce87f8263cdd801155ba52492bb2df7121995ab99ec46dcc303a13c0bfccab5c65b87e3773e5f477cb2ec8032d1f8202bd9848cf8fd6771713f644620ca04a0c998c378b2a65278f57f291213fffbec132792df3597b2827b5dd067720197aae02c71f0ab258038e7b6277e95ba3a80d4df4d40c6bd27fb38a10b1606ce790acf1a9040644510321d1cd081cc3c4f0683b2e1e211d49e4b5931f27034292450010348d70fa39d4b8fa5ad4a02b51ffa1b936af65f2afdd7218c 0x1b94863f6cc23bcc80cdc87f5764a61481189aa3ca072db61e6e809f3e89c0134e4ff0f11e87bdb7a5e316d3ba36f7b034e35b0275ae6ca4335b0018dafc553b4975e1a58762cce865c4c037edef6c63b00aa84672d255e3a1c983ff5b1ec66a932bffdf09eb7b0df65705f98b70f0c15d1b2ec2fde23dcfed1aadd26c21a99e1b88648e35c631b002bd3aabeb9ce128771fd770385d4d8b2fdd407469029cb9d80186877d98d69f495554f94791e9728156dcae0cdcb06a1291cdbc890e868d71ddd0decedd99fdc41d6e9c622a1081f856d8aa6f24a36ce99646bcdbd93617d1bf4052dd8ba89df7a2ceb0c627c5b99345b6a4e577b6df52ba47824f062169bb01d2fb55c0d4361496dc97a70efee3402a77cde12eff081a483671ab83b8688b30178552bbbce5ce8308920d93f5b6d8b2eb8cdfc8a9237e41b42114001d7bf2f18d3b884f1540543295fd00f98f5724536ea040174d31949c4e4595abe4056ee7a1af389a42e1 s0 (by decide +kernel)
private def s1 : Term := ⟨0x302d8520a9b2625689671ddcae7595f7b6b8e51f324095ee337428d0836f32e8f42cfaab27ed19c7d98,0x61e106b12d5135ab9ae3140b97dbce3665dec1c8f95d09aa0e7603bcc6a8543be4580d21818a8e077a1,0x89ff60d90b760361aa61d140abdd39bfb06d321eba672ed8ad7560220bb41464076ad4729fb263359c0,411147405,5694⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 139067062352720755 s1 :=
  jump 139067062352720755 1672214058389426503643721648285872764254551387383155329744860627278535150080 4484145849967608195538598590043073653880763007795906388076046583843 251233167964185801 58 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0x33e423cd97d108e3532eee64b742dfae70105f8d3db3381132cf1fb9ce64e8892e637,0x6e8843e69e72bf5b9c733cea63aac5be56b3d47d143c334be777b0d95c9f2b2e16a5,0x3ad2ff57c98dba63a41765af72f22a93f9c66d7175dc32c30637c1f46db49ff8923c0,-653263914,11330⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 139067062352720755 s2 :=
  jump 139067062352720755 149863856912980125005931935904783224780292937851789297283014295074467160805 401869239565967543757330567757891871151015692106227231140844637775 169042188638234025 58 s1 s2 l1 (by decide +kernel)
private def s3 : Term := ⟨0x4804256343d410866dcbbda4f3ff9334be55d5361a546a6abd6841,0x2e7cc17b43cc29b6290182e66717ea979b1eba8b5342f9735b5a39,0x9eeb83af61a4ca8482b7b4ad89802ad378228d8ec06bc018470870,-415119586,22601⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l3 : State 139067062352720755 s3 :=
  jump 139067062352720755 418726767982064953343098201524347789482669152096262113504824954023513421962 1122841833255214596517393265083156727597132907057634861630083379430 426753741334599396 59 s2 s3 l2 (by decide +kernel)
private def s4 : Term := ⟨0x28e8f3a2c8a95f5b87590ac73ec165a246b1f4be,0x2c6776bfdad5d379431ef573c7d475bde8c38111,0x4273dbdbb602c473c544655bd27f75470c74dd9c,-47057919,45144⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l4 : State 139067062352720755 s4 :=
  jump 139067062352720755 546532994241067044561970589082995991686511681943768938035710850174230636514 1465562166339426113862441588407990682848152167626944014612426404768 172324270680811396 58 s3 s4 l3 (by decide +kernel)
private def s5 : Term := ⟨0x34f9195ea3a37882135604ecd87,0x4b852ddb4def4b7606f4ac63a19,0x87259c5cd984a249a354f8b7d9c,82213374,90237⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l5 : State 139067062352720755 s5 :=
  jump 139067062352720755 1285346237251880701398221681302461098629864952408803947386387550303077337 3446735761267144730219472008886517700280414914402836929270395199 2214447740610561 51 s4 s5 l4 (by decide +kernel)
private def s6 : Term := ⟨0x158f5d3c60e3e3,0x12db92ec5a6c51,0x5a0ca78740f567,3854,180421⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l6 : State 139067062352720755 s6 :=
  jump 139067062352720755 361961411721748490211371122418755396371402189901197251479097770440825022 970622005046263837873557979324133113291582783413945821295838274 6759038864463876 53 s5 s6 l5 (by decide +kernel)
end C8821

namespace C9130
private def s0 : Term := ⟨0x2fd85bef12fea9417ed5e38aa42af2ef1aa3df5e1b43af529dde249287,0x72abf37c9e01cd254826d04c5d9c9fe23c8e835cc561954cafa860b1ec,0x7a8cfcdf551a1e515c5f474dae6937573f6e0937a37f2a73c4e389c170,87735649,3559⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 6251215566769635 s0 :=
  beginState 6251215566769635 0x2c6a7f459ae2cc79f6086e0a8658b6914dac61d28d7dec8e74a8b07e7ae96199933d70271ed19929bc92cc6fd9f5a8fb9ea85b2e858dcb4108ab2cba61305e36ad3661f076b77dfe28706e13c201139a026542c1414850a88c86f319601f7c1b5a9db1ccd5ba16c85c5c2f3e9cb848d5ff9d4b867be12c326837ef95bad9b73d11d5eda0e7e9a064a196b98056aba21961db2a8efb8a24d7655ab8bc81a4cbe0bd1980da4c61baa861423ee40dcc7397a2fb6205fac29d0362bde4548ac6e615c56b75bb407fe1b9e1b2097015608e563319988de4beee58558c255396b70fff1cf048fc2216426665e84eb36ae9c2a8bfa5550dde7c013f66ce29712a55c88d0e23292d1059d90f22daa417a73c1b6d4b6c359f5ba36f4bcb1090494a0c91f14ce79754733ee01ed1a158742748ad9269e58c79495a84e1f87b562814b124ac16a46df834b694c5cd052fc23e7d25e98416ff122971c9f36a88a1131ffa4c97a090f4efb2b16b616e915bf42614c7e3b8333e742b301f74bb0f762fb5f7a21be52579b691dd47c4b4c29d54826931561a76ca4877c0494e22172f7a93cc01d2f77dba55715913f5606700f22623aad8f911b4dcd6b0234596a87f60f64b04f17 0x96cc6cf37c5022dca0c115e208a3262734402df21710bcc563ce2db3417baf992c7bc6bcd0f1c042aa9dd094c9d0558644a53ae82fc7c5b9963f6cb556daa2433ca42d1f5c351a48b192deb32a285a2b798fc0b9ea803cbfc7fe01ed6ff1f5215cb6b8c17c7e19fa76281b89a850e8315bfda14bf5a30f5af4f32b77a0c73e1406e993eca76faa75f95ae499792725cc08f08d10b90e91f6975ba7815aebc5dd6d7afbc68ce547d001777f63c8a7a0cbca8f0f1bf7155f2b11e2efd8eb00e50a256912b35c858a16d949002e2a22f8099100f8696f71a7158b8bf93d63a64d03a424a7c26d3c37d6ac2e1106272ceb5926870cb4236f02986e5eab08fb69adbbf51ea14d6f70f1a42220611ac26241c5a8c455f501a029ac1b42a1b2fbe5738a56c0cd0398526b012071ea5d75a90741498e5b5e2bba6654e4c4bd4121d275943cb5894701613a449c6e282dcdcc3e83845f0f768534d0fc25e8474782d8c9578c34f4c98a3251574ba8923888cb3e8d944c4e21205253d16d4acd2e152e241e0e28bfe1df9a7f320f940fa902f0b6083d7bd5b6023a4f3c49fe3c69e6a2a5a79218fe4a3677fbf0ebd69e976382fb507ec51040f695663232a557f86c s0 (by decide +kernel)
private def s1 : Term := ⟨0x35fcdc3d64dc360dc525987f3524d4c31050f5c9db1f5,0x3fe9e8b60a3b48b8c7af652704b586929b6308c875973,0x47b3623e4a71d89e91f8ccadc4e057fe2ef15d9f08d70,-15567746,7065⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 6251215566769635 s1 :=
  jump 6251215566769635 8547731501604640694514199098113030768862688050515502272714665495132941613 108110688740846542181589853646479374411667797419145253375283363803 7697544105451201 53 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0x40778e38033258feedbce1433b2c51c3d,0x127ea43f32d4ec81ea6598beea0dd0b51,0x534642f5fbf15dc51a6dda4a92c80c15c,96160366,14082⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 6251215566769635 s2 :=
  jump 6251215566769635 12250220007430789261551784496885687050666548313355510248801298839621954 154939321851840916141821783266130805724941805715973395666088174 242354715520516 48 s1 s2 l1 (by decide +kernel)
private def s3 : Term := ⟨0x2fafc115deef2434c8c,0xfb95d01bd211e6cbf2a,0x288eea873398434ba1a7,5574606,28110⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l3 : State 6251215566769635 s3 :=
  jump 6251215566769635 27166855193699738836138101847797852151805052781881338829264379056425122686 343603144923581557760463989826504196488323476245930034468085315474 9246815989253956 54 s2 s3 l2 (by decide +kernel)
end C9130

namespace C9912
private def s0 : Term := ⟨0x3680ae5cf02893b6aa34290c3f40d5,0x35db80f5167885901e6c4f389a8059,0x53c7a8b19a6536043f55d76f00b924,-1466858,3065⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 4194536211723 s0 :=
  beginState 4194536211723 0x74beb66913210ea555813c2ce04a5d13d4621469cf1e1a1fbfea9b49b2bf1d2c5a567dcbaa7cf3f3d1f3f8c14e211d609338151e346d7802c7c3eb5e6d4caf3b83cae19ca7fdd49777b2f299d6603e58b930d9040f858aa1eda69e2731a97d2b6393ef0bfa82e6acf91f845e44ced8ab916a8c5979409cf9c209a5f6d8580e5a52f767b6c0ee312db888d0b34cc7c6fe295f67930259ed8981d79eddeedca3fea4a5b70eb252dd25b42bb52fecb554e84cc8cdff63f4fcf749de0c520e8a5ec92a4de964f5c7e1eae79fdd2244774ab8ea1b54f5804b64e0fb09bc1f97e284c5237809a785bea5564c21e9a9bb9ae7eb82346fe487a69dead18781f6e336519a7ab0c135122d9b312e2ec8ec22509a55007ea88b9a66f715405491f181f38043bd3cf50365c354e88254df71af518b811686e5d7cf05e4f56bf97885d72e3934b5b24ecdacc83f7bd23ff36d9643fda2d095a0e2efefce8c1b46a55c82b447bc96ed60955150c5e3d2fead8dc9293c25771a180a8808a43307734195c8df96be0ded 0x3bc592c0a077b9772a47e55d0e8de4d7c0bca93a0795c69d05fab1f36f5fced12270896a2c3e55fb3749db3b0ab441c74fea93700d7412448244b21b24c0ab41bbf16152b96e7055c8212c518069604b34540b4ba70b02b282f55c42a6775e3a5218e1167be2675b99437bca03a38afac0529a7bbec45f23adf58efece14d69e88354e846609646053c81fe16952def443d8df5d133c2318679166947ea0199dcdea3de4c3c6d747b51b0f885b56a75770aa10cfe1fe003f27a6d8095f2521c246c40fcc8e4de21ee9c86400232dcc4f150cd6dd937047ac3179fdc0ec32eea3ffb6904f9677a763834f4156f1f86553ca7825731802bc99dc6ca63a0a2508488ea5e7eea9e445c693fcc389aa615441101214b12d85f5080febd6609d57b1418fcccd2b7439146fb683d9bccde7fb6573065099c47c86dbf5d37faf0d3ca688e246036679d25ac6d899c9fb43f6a02c2217b349b61584de034fee77b6a6c33e6d69b51fb067264c4464248329781d311e58fff86938f9a4857c9ec89b4a265 s0 (by decide +kernel)
private def s1 : Term := ⟨0x667f275a655132972fa,0x221d284a74fbe644c5ba,0x2acfd2e8432b731f8e51,249054,6089⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 4194536211723 s1 :=
  jump 4194536211723 2775102760701101018657433282122895330284297431866275684478179720658138 1354993136751130129629153580954441973976550577774216600684369134 2151672392164 41 s0 s1 l0 (by decide +kernel)
end C9912

namespace C10373
private def s0 : Term := ⟨0x92640373154b0cb131c7c209ce26c240d4439e07e59b1e64b6f24bf598dc4ca224269b7aecaa1b3782af20df5b65012ad1763a968008c7e1d1cac45b3242f03636f9231b4aa4ee90bc788a06502c417a9bde435e06b8e4923bee444bd9ddc8e4b6f0bdadb48caa7837c49921b87,0x41b07ae6334dfdc0374c6413e0e392738fa227690e3f492c3eacbf4d0bb7675d38c8119eb0c17ccf64edf98ebe2c638ba2ff1a7ba008d09243b57d127c9c3c72ee263a5ca9cec702295131885d476122d2d88c8b6a9ccf1d9613e6992fbffefed996cc45c8cc990801960221eef,0x13360732ca144c30f2ec2ead45baf5706c3002ccdb87e9df066f3ddb1de22c52db2d3a2980672b28f69d5780d7163e6fd732bfe19e17b33183d4a1a83c5bc4ba894e1985b1a77b62c13f1a254b9f8251cc3707b95b348f913a747decba1c3c23bec1f38e16edffa328183bd73b00,-147987555954,2223⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 193109928853575725746755 s0 :=
  beginState 193109928853575725746755 0x466df86df64de2084c51916fb95da7afc9a58bcf5e50911af7b8900047b05ec9ae9610aeed34795a7f99cfa2ec8ee7a66e9510072c99cc20558520083425708b68a0a382167595c4d73b2df282d87eec3965e18cb104f108770e9a20f52897b7582e9483e459cb3b45ab863ae0eb20651fa8f2d983a040d95ad0838be63305188e19ea8ef495aefb3ac7cbc3ec4c67fce2239d097d30b359a1f1278e6b0addffcda6ecb35a3bf1cad027d4df4ee46b3d5b47a9155e54c80cc6ddc2ffff848b025a5e5c81824e1bcaa17344296959229a977e44587f01367001dc8b907e7333e1586d3868a29852ed879b5a55442dfbad9c7344425f01467d0e2c174496241df587f43fb289dbe2c6aa3a2f5f6424b7714e41c02612343aae722287 0xb0380c2a332ea3efa913f3c57aea85acb783120f45c199a8c96bd40af56c30f523bb7451a1d376d3f442a9918fd92912b408996cbc75599e6ad113c73a788e30fa808aca964dec8e9586e9bb2e261e6d8e194c8f417cad7a14d4f2b5ce452674293527eee004276de8bac1b46203c4fb70745ff9dd04eae3fcc823440d072eb9d20c3cfabdf32e2bf262f535429c413f82455da6b69b00c06115a5c124860c3e8f00522d8fb6edf985e74a8deadbab28093ee009177a5e8b7c919be30f261f2588417b3cfc639079bd01bb170ad4a6c17b9f3d6526f3252e0988e094a9a1e1b8faf60f9bbd66ac6ade56972386f025bb2f3471584f8de306caee05f6396d9307cf3d920e3fde5e6602e0fd3cb4e453f38a5ab37d21ef s0 (by decide +kernel)
private def s1 : Term := ⟨0x1865557f28a13c4208524a415b03fad1eb0652ee414f182b462c60b9725a9dda71c431391d16d234e9fbef6410d66fbf9fe9b2b218dc0e1fbc38b3e05d8c9b9f8323f143f2585487f5291a8c3cbc55534e5ff6161f856adc98954aeabba9d52ea43e74edb,0xded2d81fc9fbdec1da4079deca7a585f571431a365c30f73779cbe738190f4fa6171c6ba305faae1d2e9fc89f61183236edbf34fda9a93edc0f35cb18ed6de87e2f4487b068111451d8e6f3e02db38041c019d386b8b5712bb991807ac5242356b51d71e,0x4247983fdcd2b9821592d470fda9883f2fcadfb002bd94a3b9e1f2a72f3df5239edb1d1d7bd4e2463a76b26c7f5cba67fcfd0e52d8c7ff383f70ffe6ac607886f6cf81b11c03cd9dab5aee54801ab5ca9e333e5ad3fa00b2212224957c072592f1aaeeac0,-312502259891,4371⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 193109928853575725746755 s1 :=
  jump 193109928853575725746755 121333653264143860034470506562347222142938908317520519244825123818945325387933192 276107988560599626301165815788615472905495248247741139555538416056562 21900316717238280850116 75 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0x1c3b8d6169296c7e8aabd98e7f78dbd53cdb150308b9a95a43ece66cb52692a0a8455a575fcb9776ce4f20e28621856ee57a9ec319fcaaa18203aa9c47874ab04d86568d1e585b91b1f50d5ed44b0973b1379dc5f29df1e55db505,0x182898dc7bbd89b7211e8352378d1ec621e76d2520963a6ca7a05c9c6a8ba42b7a891d8034dedddac1476ebf08a2d21289ef9ac03352c592a9693dfea2db048872bce787c17432d9aba10e7c23d504df19982cc5b3a42e1e6ba76d,0x3347d9c5f9852290c3f308a8f1301e9be9fd4e6dc2ddee47bd20ac742eb9c9cafe65810d6d3cebc1349f1ee0a9c8a7bfc496eccbdb045cd833d0628e1e0eda7ef93b0a1cf861a3b466fd479d0ff16924f08f326a54f0147f162cc0,-275026947170,8665⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 193109928853575725746755 s2 :=
  jump 193109928853575725746755 58908333730592432020405135476767929479197956101992100087149881394678693797960685 134052351497249446181219112194666647416444240568901653614974813038493 97657662436982107331881 77 s1 s2 l1 (by decide +kernel)
private def s3 : Term := ⟨0x1a23a1e0916cae04dbbe23d31974079685842d0b58d88ca6bfae8fefb46e0b58d5aee1e952f923b468f36588938ccd03664fd8ff31716a061244b720d7011e4dc5005afba04dfc79afc3817694315f1a85b,0x6fe97b61282dc19a638946f26b03575b0affd3a0e3bbe56ee819d314ad2d603f1c6e303a3e5a89085454042f7880b43f4c7dcbc96b31d2a1069f71f50a44256221498a336ed85792601d1ef7455716a4a3,0x3339a053344ed5469f1e475e014906e46c3d85e205e3fa2bc9c063422b4663ba5b13fcc7694301e384f0abbaf067de4b1444b02646cc2ae030630e9a06fee8d6bb6bc731b865aa5bc77e1967782aa232930,13947715006,17253⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l3 : State 193109928853575725746755 s3 :=
  jump 193109928853575725746755 269907555945310150038737470080955476142976652250449627915083525505865023649211530 614204141757182945024117810413764899824813373304384813891767918004550 75639821669649971008900 77 s2 s3 l2 (by decide +kernel)
private def s4 : Term := ⟨0x4969819d8e991bcd3c0b230c39e55cc9bb55ff5d5c5465b398512ec603b4ac4a92e2b00c53fa36099702ca8f52b25e7c6876ade87f8bd0971b30a3ce0d988b93e6f7f8148f38f7b669,0x1c45c5c9c8d1b0e7e96e7cb76bdc4ebeef0627295ba96c217c69adf74f8e505067c1e5355bd552a63de1066d5738efe7ce879c49b664d46f96fe200b613f4652c5aded352ff5df37cd,0x4db791d2f3d72f432241f26fee83b34868e66e88ec4c71cca8cecf4c7ecedf3ce52571a22f7897f7475e89e915bf0ff48d9c7cae0a738fc4da38899a6307910691a417fe4f88212f4c,573038002174,34438⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l4 : State 193109928853575725746755 s4 :=
  jump 193109928853575725746755 1071988143906001866198224071434219156807188063059352611162387568830874294653262 2439426179069522798136298182552630728300040619320453738538749873874 194538753888597580036 68 s3 s4 l3 (by decide +kernel)
private def s5 : Term := ⟨0xabecf5c7c1285c503fb272901e79c5b9c61e0d278facd64c2b980a3c17dce70e93e5b9dc0881788eb2a07acce7c1a64de1a38bc7b6fd79f5c2d104839a76a8,0xae162a79c5a36698ca5b73e9800ef20e9d6a656281b2f843ee9083988be1e7f2d22f26d9b6c57f32b9b701993b53d87a6b7c76e96912ae4640c7756bc32941,0x11e1ee38c38a87a038ee6e58b6239a217004bce76a62bdf196dfec310c072a435237b45460670f85d7ff65748a05d825c2a32854853ec4ad81befec2a564bd3,69824686789,68797⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l5 : State 193109928853575725746755 s5 :=
  jump 193109928853575725746755 344432714278912014310327403159557647978814990734576812427590194650660041056150958 783794284401737004127582083083959839170274665287177807364010628705700 328372551935569228726276 79 s4 s5 l4 (by decide +kernel)
private def s6 : Term := ⟨0x945cf69c91030710ca065b1a97f0bcbc53db6faa9a4f4914c6475a51e13ca8816a3c576e045686b785940cf182b1107b51416552d232,0x89395c03a32406865ce4bbac3c6152c6df7692947ee3aa81d3cbc24a79753d0af0d4e9c145a6bd031ab06bc0852138fc4fe7e54389a7,0x115227befdb903ce03d64e470f861e60dcf0647539e003f39d690c9c4d969fba932d6977b90f8804881a63fbfe59a3704da152232464b,562114540705,137521⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l6 : State 193109928853575725746755 s6 :=
  jump 193109928853575725746755 6809226431855837163593712649744863469698871462574440194669079604682279395702350 15495138926217265465933683669615796789500189983957370143892443875333 4875486885181951130521 73 s5 s6 l5 (by decide +kernel)
private def s7 : Term := ⟨0x25c50656b106a9e4f3cdb8be942329764ffd351db20c7e79b42f59e5ea4d1569464b2b3d9125c62dc60dd7ad2,0x18e72f8dc9841c5e293888c94266c9c02abd93127cbb4336d0c9f459732005c96d41857085ff43543bc6542c8,0x4245467440923ce6b129b9ac56ada296d7fe22f1b2b3fd5711b622a7ab17a10012e1159a49a795781330cd48b,668808154569,274963⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l7 : State 193109928853575725746755 s7 :=
  jump 193109928853575725746755 263517006141599201465937324178531463457988445880496524253069881818280906686543235 599661747255488674284530985148793235399208664812657184810392293483040 315972756871993101897025 79 s6 s7 l6 (by decide +kernel)
private def s8 : Term := ⟨0x1faf9b761b026078852e49ea8f73050459f1c42311606e0cd3a6b76ece1498b82ecf7,0x96a2dec7f97b5c1d2f2a4600e5931546ad29fcc42bd6bda57ba388142de8fbba52b80,0xb31be94662f59a58f6ec2e7c8331547f2ca1c931f1e168dd679d29215057aa03cc99b,222932664705,549847⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l8 : State 193109928853575725746755 s8 :=
  jump 193109928853575725746755 28404646478808846435718271572675938627272637819310390454314516483337445111705724545 64637877407063075768991934914145990965721166812217840416135932658259148 447304347617991395575761 79 s7 s8 l7 (by decide +kernel)
private def s9 : Term := ⟨0x4db4709c15d34f626c1d07762a8640a9ce83a79d70d1b9ead4,0xec60017ca8fffe30fd4a359b11c8b054c30566318399275142,0x1104d22c78e20992a4be19e29863ba8b5ef1b6428ed07cf389b,-224952548051,1099618⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l9 : State 193109928853575725746755 s9 :=
  jump 193109928853575725746755 1871799478134859248011855635762294496003406580380019001315438348138087860129035 4259484281508275760156307058932760200511789108601969063274230106830 49698972992471952737025 76 s8 s9 l8 (by decide +kernel)
private def s10 : Term := ⟨0x13a5b22f2e5a795615d7547d66f01474,0x14f70d94c971555ce736331579dee541,0x19694da893107c0d9e651628ab3157e3,173746942405,2199160⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l10 : State 193109928853575725746755 s10 :=
  jump 193109928853575725746755 20087368455572666656347786938747839868513683207527806936386536342131913977646955 45711002269663199230418442794852449045973831402378634384541063621382 50603648874637463898601 76 s9 s10 l9 (by decide +kernel)
private def s11 : Term := ⟨0x17208eb22a89a,0x768fa870c987,0x3f9a314188adb,860574,4398245⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l11 : State 193109928853575725746755 s11 :=
  jump 193109928853575725746755 4420226677484128181580406279437268714816474170513446727485169374626957244456565 10058708891300740481316291436669009086274388047961813485561806743995 30187999995086387184025 75 s10 s11 l10 (by decide +kernel)
end C10373

namespace C10606
private def s0 : Term := ⟨0x380574dfb54796edc4006f94c8f737ef167ff175ccce628483f3c1c752ce9a8baac83bf8738ddf72172e44ce710bcf0f51c18d3ebb5544130640684699,0x3e0325eb489980ad8867494af0972dd8dc36281f639800471037fa7fa8c825fd829f9cbf6dc0244d4fad16a2666d4f4e7de4ef493a218b02707c0b5cb50,0x4847dc3bb5356bd88f8c7bffb48a112e1b76ee42358bb7c3142e2af0ace7ad4d18726a808c533049bb9781581e405ed09bb631e0f52006a7c2f46dda900,-3167455631,3574⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 10825799969844401795 s0 :=
  beginState 10825799969844401795 0x4cb10135c85410d9a1b1a90350ad32101f4849d1c9aff0dc6f8cdda6e77e45f9706108ab03f63af8b1bb0a22f8ea5795e4502bd3fac658da4cf87b2702bd917063df1b46d8a688689e350f1adf4d753e4cd05da4951f3f9680fbfa6534dc4b296e30da68909d0643a5f1780e9bd55779f9ae94134134319b9d0addacaad33ef7ebbf1f6ca47a562e802dce17c88a3850fba1cbc43ea16ba6b4df2db5510f7faec3b3a7bd36c8ea9e2be3523bf784ad620baa78930e589e8acf806e940c323362a35259d84bff83ffdfcd0a88e46e4f5f1bed4715d8cb30e04c843b8bbcd79d95744c35fd40f60fe3dfde0b0a7ad53f8dc2e37a636621c861d6532af449e1b6590daa1a6137a289a8cc82a0cc9cedef2843e2498d6aa50d047c704038c34b8b1110838cd296b75d2e2545566f12ebdb6fac25bca9fa698b8258f27229496cbe86c35be4c95372fafbcfe8457b4d59a1c180e22248b219e06544fb47cf5e821f6ecb6b7e886822f6142a4cc4ccf383e208d1606e19782ad5b518f4f335d98e38cf8fe51340689157d60d21dd37a38df87febc5e811f60ce55398c7c2bcaa1671be104899c36d9457c55ac7d8fa6d6146accd63bb0087f72a8e7b36a2c06e275db734ab99 0x641c1cf940e728dc71ae894e31a295831d8d8fe2b609ff53d065541659509d183e08850d0aebfdfcce6aa49b531a876d8f2e32f478dd78657a784b97431f126e8ab5516075110c95cc716f01dbe3ea73297104d2b43fd627172c375ecedd15afba54605f4e88d0e3fff18a5de45368d2e0815f30c634ce40d4b429d72a11c3c74446e9c5d60f9c4dd0e47bf592d22c5c943ba94bdca0b704418c344854983d5fe3c2d942276b55c5f8b1274c3b29d4c24a990cd67648c9652994f7209c83fbd135442622e1e9e27de7211921243bbf1da146f84c847b2aaea6473409de004b895718f6892314318f706e1d960ee79977ba668449f826b88bbcc50fb1aadf85a98784c624852740b526e66aaa6ef80da5696b55e811abceb03051f729d49f502ca16c5f9ca43d72145eed769c4300795b53fbff84607a294706f3b4eb91355ad24082f6c1002c8c4f3637fc32faecf6e2b1503958bcd1845b0b2e99d621607cc99688bcf078b254420fdd0c0ec4a0694e03e0da603e0d7438ee185fe4533533e90325d227c051dd0d1ccc51584dbbcb1fa0fa3310624600c73a741e0f70e964d0338d3d665fde113c6fc3ff7f10387109ab8c3e4515fa1471cb3ee4069a0c50 s0 (by decide +kernel)
private def s1 : Term := ⟨0x3d633cbd50fc955fe3bd378154a168de0064bcbea999095afbd6b2e3606ceac4bfbdc618af2ffc22683852e49f11653e1c2dea62693,0x260914f917b0fd514ad660d78bc7f046687a0e620417e23c0c1e4d62cb103115dffd7f3b21a607cd9586f2e67b676475cf95d9301bf,0x84e616ea80514353846bef8080039b627d998f1563c1886611ef027014f4c81cbf43d31bc8a6e398832a4c6d32cae21947cbe28c900,5105810534,7084⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l1 : State 10825799969844401795 s1 :=
  jump 10825799969844401795 6611285959145512153609101806476950972578614203197928419040430912668605917123 2009351627761698297245220652718756359191848440749079751167089121903 10032775174353608161 64 s0 s1 l0 (by decide +kernel)
private def s2 : Term := ⟨0x24744042b44a08d314c39a0a2f423bd9876ced03c525b601ee8e4ed99532833ed32fcbb259d5846eac44481c643,0x19ca0aa5d81107ab26360d7858bea8dac608edb090bab5847c5af0e9c3930dadcb0395e09830c4053354d6c1e8d,0x5e0a2b699e0bb495bd4549b715910865d7f8446b267df3c0e975c4e1f0514f3aa226bea0f6d250c56229a8a6840,-1778225906,14103⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l2 : State 10825799969844401795 s2 :=
  jump 10825799969844401795 5532388127571902308073184830310217748887619033151299546046857916984933048078 1681444904703966293741821891554561921958626604442479924215937289326 26069301209105365156 65 s1 s2 l1 (by decide +kernel)
private def s3 : Term := ⟨0x2216393d47e8da8df9799095d688934c6d5cc23e81167914d9e57772d60f00d10f0665f6d757,0x4ca33b9a48879e32a7aadb3e5da8466c56137227f0cb213a00de4ad111e8ab6e31043b39e30,0x2249a0dc817e298fb59c28111c322c58a660bf843c96e8bd644ba85622b116cce00071159710,-1835106479,28144⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l3 : State 10825799969844401795 s3 :=
  jump 10825799969844401795 2946193437117829571281604120754216456934327147183741146978517076780742842076 895429212282730687294316870717823905467466671440678118802630408254 3162087372769520836 62 s2 s3 l2 (by decide +kernel)
private def s4 : Term := ⟨0x6cf1ff27356e550bec7e2c608fc49f26997ad758487989834601b820f01d,0x87fd9bce74c0152e741c694f3b0d7b7cb05ad8b58f94b468202ad329852,0xbbd119077ad4413bc83bb5f5ade2fbae1154ecd200a3159b4cbdbe84fd10,-3871553539,56226⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l4 : State 10825799969844401795 s4 :=
  jump 10825799969844401795 158333210015195027757078561472137108704980088140973138488534850899725728448461 48121817032081073076454817046006340757468326120017226502845408718146 3367615789267777441 62 s3 s4 l3 (by decide +kernel)
private def s5 : Term := ⟨0x51efcc13dfeb5d6500ab9a635f72912b7a6d05c2193,0x1b9d9204c658361218cc338f55673a908d3f5ebcb599,0xe724fef77aa7c782f93b66eea40ae46960011a763890,212753366,112388⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l5 : State 10825799969844401795 s5 :=
  jump 10825799969844401795 36339437181267698556602956988839771520565709217185827772611905006452981379 11044554373134643373030557590910382265816057405158914903634739457 14988926805343424521 64 s4 s5 l4 (by decide +kernel)
private def s6 : Term := ⟨0x161ef5aa5186c435f3598830f342b03,0xfedab87ee4e0de31bee0642460fdc9,0x16ff7e6135c09a2d934e7dd287d1144,2100372334,224720⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l6 : State 10825799969844401795 s6 :=
  jump 10825799969844401795 64448385637011826639888734177372229826496832359943707797839847714866763618 19587636866199139345456943369614905349180217503866422889643573794 45263994744329956 56 s5 s6 l5 (by decide +kernel)
private def s7 : Term := ⟨0x5e12c607d534f30,0x5a28e689c2a0cc2,0x602a46178701b81,4985854,449378⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l7 : State 10825799969844401795 s7 :=
  jump 10825799969844401795 5014042098869559646161504728743041425233280203709740112242407666355373238762 1523905290935470353632700063715386043976092442475666087946043672186 4411563941432607556 62 s6 s7 l6 (by decide +kernel)
end C10606

namespace C11912
private def s0 : Term := ⟨0x1c38826709a0fef655,0x12a99ed1dda7bcfa01,0x1ec0f0e01a777cc1e5,860574,1152⟩
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
private theorem l0 : State 4821181588258035 s0 :=
  beginState 4821181588258035 0x51c88d59d4c91dee49bf1d58a17bfc414f6ec2baafb0882f4da5bbe8f47f6f7e832bab2cad0885dd909bb8b5f4d11cf289260dedd1763302772323d5e5d749fa8be719ae845e8fa6bf5e5a68d53b99db49977fb95d2b420b290fb91644d2004c02ae12a906d9ec737352e9b9d0bce44e41d04d0e9934f0869df69a0107fc27bd25b9fd16112c9fefd490c5eb88a36459f3a5219 0x13c2cf330d7dfa8e68bfa89e3e47cebf17274849595e3320079948984c99c3ab75481df3ec37121fce9bb061f618ff293f3b6c50de035cc55fd8e416288856a32153dc39915c5f4cdaab73ee44abe79ef3cb2e491b828f185b6741e0b938f31023493dab2e4259f73a4f4c4b4d6e6ae9a11e8c9bcba0f1f4f5f85698816bc1446378c1ffebba15a9be359e8ee6277d3d1 s0 (by decide +kernel)
end C11912

open C149 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize149 : IrisGrow.Realizes 711146845 8846778423 0 (5946962593*129) (666149393611,486004349117) :=
  Jade.seed 711146845 8846778423 767158174497 0 666149393611 486004349117 s8 l8 (by decide +kernel)

open C154 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize154 : IrisGrow.Realizes 36780133803061 8846778423 0 (114985*129) (14225744,4464329) :=
  Jade.seed 36780133803061 8846778423 14833065 0 14225744 4464329 s11 l11 (by decide +kernel)

open C647 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize647 : IrisGrow.Realizes 353059534765 277517487 0 (346579*142131) (9791928673,29330472423) :=
  Jade.seed 353059534765 277517487 49259619849 0 9791928673 29330472423 s8 l8 (by decide +kernel)

open C1538 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize1538 : IrisGrow.Realizes 49706965 1887 0 (934973*55035274648773) (28316239987712478391,16164880854150901284) :=
  Jade.seed 49706965 1887 51456495844187238129 0 28316239987712478391 16164880854150901284 s0 l0 (by decide +kernel)

open C1720 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize1720 : IrisGrow.Realizes 142023874909 430287 0 (9059676995*9159) (34299699019133,75610994067367) :=
  Jade.seed 142023874909 430287 82977581597205 0 34299699019133 75610994067367 s0 l0 (by decide +kernel)

open C1720 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize10372 : IrisGrow.Realizes 142023874909 430287 0 (9059676995*10191) (3913542377903,87297977390917) :=
  Jade.seed 142023874909 430287 92327168256045 0 3913542377903 87297977390917 s0 l0 (by decide +kernel)

open C1720 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize11941 : IrisGrow.Realizes 142023874909 430287 0 (9059676995*11481) (60011062330943,83791882393852) :=
  Jade.seed 142023874909 430287 104014151579595 0 60011062330943 83791882393852 s0 l0 (by decide +kernel)

open C1873 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize1873 : IrisGrow.Realizes 20923958245 430287 0 (59618956523*9447) (395751348711674,304622110861048) :=
  Jade.seed 20923958245 430287 563220282272781 0 395751348711674 304622110861048 s2 l2 (by decide +kernel)

open C2215 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize2215 : IrisGrow.Realizes 278891137765 44663047 0 (45736033*2967) (72915705421,116805985530) :=
  Jade.seed 278891137765 44663047 135698809911 0 72915705421 116805985530 s7 l7 (by decide +kernel)

open C2215 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize8392 : IrisGrow.Realizes 278891137765 44663047 0 (49495159*2967) (145412329894,20143819566) :=
  Jade.seed 278891137765 44663047 146852136753 0 145412329894 20143819566 s7 l7 (by decide +kernel)

open C2438 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize2438 : IrisGrow.Realizes 991538236860901 430287 0 (136613435*87) (9818301865,4386830174) :=
  Jade.seed 991538236860901 430287 11885368845 0 9818301865 4386830174 s8 l8 (by decide +kernel)

open C2438 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize5858 : IrisGrow.Realizes 991538236860901 430287 0 (166240445*87) (8243132500,7823563334) :=
  Jade.seed 991538236860901 430287 14462918715 0 8243132500 7823563334 s8 l8 (by decide +kernel)

open C2438 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize6911 : IrisGrow.Realizes 991538236860901 430287 0 (169532335*87) (12395851735,4816421819) :=
  Jade.seed 991538236860901 430287 14749313145 0 12395851735 4816421819 s8 l8 (by decide +kernel)

open C2507 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize2507 : IrisGrow.Realizes 282682645 430287 0 (479185570346603*87) (31103047962191537,31211618465532492) :=
  Jade.seed 282682645 430287 41689144620154461 0 31103047962191537 31211618465532492 s2 l2 (by decide +kernel)

open C2625 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize2625 : IrisGrow.Realizes 17958414443557 2415207 0 (1416545*82533) (78189610480,97363429921) :=
  Jade.seed 17958414443557 2415207 116911708485 0 78189610480 97363429921 s8 l8 (by decide +kernel)

open C3036 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize3036 : IrisGrow.Realizes 13981 60169447 0 (220519745495*9111657) (1259355525530218241,1236103869692053932) :=
  Jade.seed 13981 60169447 2009300282677735215 0 1259355525530218241 1236103869692053932 s1 l1 (by decide +kernel)

open C3056 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize3056 : IrisGrow.Realizes 1885 72817103 0 (22340197957*551223003) (8921037654713343389,902067481296124398) :=
  Jade.seed 1885 72817103 12314431005472004871 0 8921037654713343389 902067481296124398 s0 l0 (by decide +kernel)

open C3056 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize4208 : IrisGrow.Realizes 1885 72817103 0 (22340197957*591070449) (7289004629891752382,8320399412303356248) :=
  Jade.seed 1885 72817103 13204630837192872693 0 7289004629891752382 8320399412303356248 s0 l0 (by decide +kernel)

open C3171 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize3171 : IrisGrow.Realizes 13981 85147127 0 (2448787355*579828813) (1043277062625514814,1382557002901415757) :=
  Jade.seed 13981 85147127 1419877465339059615 0 1043277062625514814 1382557002901415757 s0 l0 (by decide +kernel)

open C3171 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize10873 : IrisGrow.Realizes 13981 85147127 0 (2448787355*645161637) (903289143507579359,602624310672918222) :=
  Jade.seed 13981 85147127 1579863658616700135 0 903289143507579359 602624310672918222 s0 l0 (by decide +kernel)

open C3204 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize3204 : IrisGrow.Realizes 13248781 989267927 0 (444215585*290319) (32780970517375,121591294487541) :=
  Jade.seed 13248781 989267927 128964224421615 0 32780970517375 121591294487541 s2 l2 (by decide +kernel)

open C3327 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize3327 : IrisGrow.Realizes 205419637501 1562143 0 (1202495*4380393) (2055043915624,1077300340521) :=
  Jade.seed 205419637501 1562143 5267400680535 0 2055043915624 1077300340521 s8 l8 (by decide +kernel)

open C4462 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize4462 : IrisGrow.Realizes 104643366685 239705967 0 (7*30967324233) (144651648953,149527714058) :=
  Jade.seed 104643366685 239705967 216771269631 0 144651648953 149527714058 s8 l8 (by decide +kernel)

open C5702 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize5702 : IrisGrow.Realizes 99018583204021 25769607 0 (92345*26187) (489090491,1810061932) :=
  Jade.seed 99018583204021 25769607 2418238515 0 489090491 1810061932 s11 l11 (by decide +kernel)

open C6478 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize6478 : IrisGrow.Realizes 2051819058685 60169447 0 (210511*79143) (5267181575,13478971740) :=
  Jade.seed 2051819058685 60169447 16660472073 0 5267181575 13478971740 s9 l9 (by decide +kernel)

open C6939 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize6939 : IrisGrow.Realizes 77021129365 430287 0 (2182489323679*87) (19443186797657,87576354703626) :=
  Jade.seed 77021129365 430287 189876571160073 0 19443186797657 87576354703626 s3 l3 (by decide +kernel)

open C6950 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize6950 : IrisGrow.Realizes 104472677005 430287 0 (1609012014967*87) (104944402848094,139128977010309) :=
  Jade.seed 104472677005 430287 139984045302129 0 104944402848094 139128977010309 s4 l4 (by decide +kernel)

open C7419 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize7419 : IrisGrow.Realizes 197195666605 1664223 0 (100523669*190749) (7815210743492,15071898761866) :=
  Jade.seed 197195666605 1664223 19174789338081 0 7815210743492 15071898761866 s5 l5 (by decide +kernel)

open C8112 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize8112 : IrisGrow.Realizes 16549 103656789247 0 (14424706827545*93) (1157367022548160,520468523423169) :=
  Jade.seed 16549 103656789247 1341497734961685 0 1157367022548160 520468523423169 s5 l5 (by decide +kernel)

open C8340 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize8340 : IrisGrow.Realizes 112208367901 430287 0 (11152810285*10191) (97717779479060,104966026507816) :=
  Jade.seed 112208367901 430287 113658289614435 0 97717779479060 104966026507816 s3 l3 (by decide +kernel)

open C8340 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize10352 : IrisGrow.Realizes 112208367901 430287 0 (11466973955*10191) (54495613005965,50538113171326) :=
  Jade.seed 112208367901 430287 116859931575405 0 54495613005965 50538113171326 s3 l3 (by decide +kernel)

open C8613 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize8613 : IrisGrow.Realizes 833113645 638265727 0 (364136023*9447) (3174756254047,1730740845270) :=
  Jade.seed 833113645 638265727 3439993009281 0 3174756254047 1730740845270 s5 l5 (by decide +kernel)

open C8815 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize8815 : IrisGrow.Realizes 74241818749 1927 0 (6852065*1865999577) (7931707035316180,97713988168086) :=
  Jade.seed 74241818749 1927 12785950391576505 0 7931707035316180 97713988168086 s2 l2 (by decide +kernel)

open C8821 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize8821 : IrisGrow.Realizes 72167650416565 1927 0 (7049*1865999577) (7140957484894,3149250191301) :=
  Jade.seed 72167650416565 1927 13153431018273 0 7140957484894 3149250191301 s6 l6 (by decide +kernel)

open C9130 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize9130 : IrisGrow.Realizes 2242747045 2787303 0 (1829719*514455279) (331482712372142,342991408430199) :=
  Jade.seed 2242747045 2787303 941308598636601 0 331482712372142 342991408430199 s3 l3 (by decide +kernel)

open C9130 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize11226 : IrisGrow.Realizes 2242747045 2787303 0 (1829719*528946977) (662929402032917,210412732565889) :=
  Jade.seed 2242747045 2787303 967824333809463 0 662929402032917 210412732565889 s3 l3 (by decide +kernel)

open C9130 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize12556 : IrisGrow.Realizes 2242747045 2787303 0 (1829719*560525901) (359581476510548,947114837405928) :=
  Jade.seed 2242747045 2787303 1025604891051819 0 359581476510548 947114837405928 s3 l3 (by decide +kernel)

open C9912 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize9912 : IrisGrow.Realizes 33683749 124527 0 (10448511955*155383653) (510769007536706965,242932734186351014) :=
  Jade.seed 33683749 124527 1623527955982071615 0 510769007536706965 242932734186351014 s1 l1 (by decide +kernel)

open C10373 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize10373 : IrisGrow.Realizes 448793314354316365 430287 0 (2867*10191) (14705026,10586278) :=
  Jade.seed 448793314354316365 430287 29217597 0 14705026 10586278 s11 l11 (by decide +kernel)

open C10373 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize11942 : IrisGrow.Realizes 448793314354316365 430287 0 (2867*11481) (28759060,23900626) :=
  Jade.seed 448793314354316365 430287 32916027 0 28759060 23900626 s11 l11 (by decide +kernel)

open C10606 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize10606 : IrisGrow.Realizes 4342606089085 2492927 0 (1716689*101199) (95714205985,169948270800) :=
  Jade.seed 4342606089085 2492927 173727210111 0 95714205985 169948270800 s7 l7 (by decide +kernel)

open C11912 in
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem realize11912 : IrisGrow.Realizes 11204571805 430287 0 (114836198531*11481) (833377689463096,1209845438900123) :=
  Jade.seed 11204571805 430287 1318434395334411 0 833377689463096 1209845438900123 s0 l0 (by decide +kernel)
end Juniper

namespace Juniper
open Fir HazelLite.JuniperBase
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban149 : Excludes 25150678236420553449236437405 147219239737143 32051250 :=
  amplifyLong 711146845 8846778423 5946962593 129 0 250 32051250 (666149393611,486004349117)
    [(11,5),(17,9),(23,11),(43,7),(73,37)] realize149
    (radPush 61 11658145 (by decide +kernel) (radPush 53 219965 (by decide +kernel) (radPush 41 5365 (by decide +kernel) (radPush 37 145 (by decide +kernel) (radPush 29 5 (by decide +kernel) (radPrime 5 (by decide +kernel)))))))
    (radPush 79 111984537 (by decide +kernel) (radPush 71 1577247 (by decide +kernel) (radPush 67 23541 (by decide +kernel) (radPush 59 399 (by decide +kernel) (radPush 19 21 (by decide +kernel) (radPush 7 3 (by decide +kernel) (radPrime 3 (by decide +kernel))))))))
    (Hazel.sound 711146845 8846778423 2508258073 252 128 code149 data149 done149)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban154 : Excludes 486290386359391270238725 147219239737143 5978784 :=
  amplifyLong 36780133803061 8846778423 114985 129 0 9184 5978784 (14225744,4464329)
    [(3,3),(29,7),(61,31)] realize154
    (radPush 73 503837449357 (by decide +kernel) (radPush 53 9506366969 (by decide +kernel) (radPush 47 202263127 (by decide +kernel) (radPush 41 4933247 (by decide +kernel) (radPush 37 133331 (by decide +kernel) (radPush 31 4301 (by decide +kernel) (radPush 23 187 (by decide +kernel) (radPush 17 11 (by decide +kernel) (radPrime 11 (by decide +kernel))))))))))
    (radPush 79 111984537 (by decide +kernel) (radPush 71 1577247 (by decide +kernel) (radPush 67 23541 (by decide +kernel) (radPush 59 399 (by decide +kernel) (radPush 19 21 (by decide +kernel) (radPush 7 3 (by decide +kernel) (radPrime 3 (by decide +kernel))))))))
    (Hazel.sound 36780133803061 8846778423 570425888371 9186 512 code154 data154 done154)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban647 : Excludes 42408453281633457173365 5606192130931942407 7845480 :=
  amplifyLong 353059534765 277517487 346579 142131 0 248 7845480 (9791928673,29330472423)
    [(11,5),(17,9),(37,19),(73,37)] realize647
    (radPush 79 4469108035 (by decide +kernel) (radPush 67 66703105 (by decide +kernel) (radPush 47 1419215 (by decide +kernel) (radPush 43 33005 (by decide +kernel) (radPush 41 805 (by decide +kernel) (radPush 23 35 (by decide +kernel) (radPush 7 5 (by decide +kernel) (radPrime 5 (by decide +kernel)))))))))
    (radPush 71 3908697 (by decide +kernel) (radPush 61 64077 (by decide +kernel) (radPush 53 1209 (by decide +kernel) (radPush 31 39 (by decide +kernel) (radPush 13 3 (by decide +kernel) (radPrime 3 (by decide +kernel)))))))
    (Hazel.sound 353059534765 277517487 9898494574 250 128 code647 data647 done647)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban1538 : Excludes 43452561808698527485 5715499306841508122409135233223 8989991010 :=
  amplify 49706965 1887 934973 55035274648773 0 18 8989991010 (28316239987712478391,16164880854150901284)
    [(13,7),(23,11),(31,5),(59,29),(61,31),(73,37),(79,39)] realize1538
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban1720 : Excludes 11656999708776584520452213942725 36095606479647 6455502 :=
  amplifyLong 142023874909 430287 9059676995 9159 0 1006 6455502 (34299699019133,75610994067367)
    [(47,23),(61,31),(71,9)] realize1720
    (radPush 83 1711131023 (by decide +kernel) (radPush 73 23440151 (by decide +kernel) (radPush 67 349853 (by decide +kernel) (radPush 53 6601 (by decide +kernel) (radPush 41 161 (by decide +kernel) (radPush 23 7 (by decide +kernel) (radPrime 7 (by decide +kernel))))))))
    (radPush 59 7293 (by decide +kernel) (radPush 17 429 (by decide +kernel) (radPush 13 33 (by decide +kernel) (radPush 11 3 (by decide +kernel) (radPrime 3 (by decide +kernel))))))
    (Hazel.sound 142023874909 430287 247206446 1008 128 code1720 data1720 done1720)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban10372 : Excludes 11656999708776584520452213942725 44688093640047 27973842 :=
  amplifyLong 142023874909 430287 9059676995 10191 0 1006 27973842 (3913542377903,87297977390917)
    [(3,3),(47,23),(61,31),(79,13)] realize10372
    (radPush 83 1711131023 (by decide +kernel) (radPush 73 23440151 (by decide +kernel) (radPush 67 349853 (by decide +kernel) (radPush 53 6601 (by decide +kernel) (radPush 41 161 (by decide +kernel) (radPush 23 7 (by decide +kernel) (radPrime 7 (by decide +kernel))))))))
    (radPush 59 7293 (by decide +kernel) (radPush 17 429 (by decide +kernel) (radPush 13 33 (by decide +kernel) (radPush 11 3 (by decide +kernel) (radPrime 3 (by decide +kernel))))))
    (Hazel.sound 142023874909 430287 247206446 1008 128 code1720 data1720 done1720)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban11941 : Excludes 11656999708776584520452213942725 56717575664607 6455502 :=
  amplifyLong 142023874909 430287 9059676995 11481 0 1006 6455502 (60011062330943,83791882393852)
    [(47,23),(61,31),(89,9)] realize11941
    (radPush 83 1711131023 (by decide +kernel) (radPush 73 23440151 (by decide +kernel) (radPush 67 349853 (by decide +kernel) (radPush 53 6601 (by decide +kernel) (radPush 41 161 (by decide +kernel) (radPush 23 7 (by decide +kernel) (radPrime 7 (by decide +kernel))))))))
    (radPush 59 7293 (by decide +kernel) (radPush 17 429 (by decide +kernel) (radPush 13 33 (by decide +kernel) (radPush 11 3 (by decide +kernel) (radPrime 3 (by decide +kernel))))))
    (Hazel.sound 142023874909 430287 247206446 1008 128 code1720 data1720 done1720)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban1873 : Excludes 74372535181668770458230556916605 38401311417183 58987110 :=
  amplify 20923958245 430287 59618956523 9447 0 26 58987110 (395751348711674,304622110861048)
    [(29,5),(43,21),(61,31),(67,17),(83,41)] realize1873
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban2215 : Excludes 583380219007840132011666085 393172777752183 28998750 :=
  amplifyLong 278891137765 44663047 45736033 2967 0 250 28998750 (72915705421,116805985530)
    [(37,19),(43,11),(59,15),(73,37)] realize2215
    (radPush 67 4162554295 (by decide +kernel) (radPush 61 68238595 (by decide +kernel) (radPush 47 1451885 (by decide +kernel) (radPush 31 46835 (by decide +kernel) (radPush 29 1615 (by decide +kernel) (radPush 19 85 (by decide +kernel) (radPush 17 5 (by decide +kernel) (radPrime 5 (by decide +kernel)))))))))
    (radPush 83 538109 (by decide +kernel) (radPush 71 7579 (by decide +kernel) (radPush 53 143 (by decide +kernel) (radPush 13 11 (by decide +kernel) (radPrime 11 (by decide +kernel))))))
    (Hazel.sound 278891137765 44663047 3529324013 252 128 code2215 data2215 done2215)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban8392 : Excludes 683219355756789315797486965 393172777752183 10188750 :=
  amplifyLong 278891137765 44663047 49495159 2967 0 250 10188750 (145412329894,20143819566)
    [(37,19),(43,11),(59,15),(79,39)] realize8392
    (radPush 67 4162554295 (by decide +kernel) (radPush 61 68238595 (by decide +kernel) (radPush 47 1451885 (by decide +kernel) (radPush 31 46835 (by decide +kernel) (radPush 29 1615 (by decide +kernel) (radPush 19 85 (by decide +kernel) (radPush 17 5 (by decide +kernel) (radPrime 5 (by decide +kernel)))))))))
    (radPush 83 538109 (by decide +kernel) (radPush 71 7579 (by decide +kernel) (radPush 53 143 (by decide +kernel) (radPush 13 11 (by decide +kernel) (radPrime 11 (by decide +kernel))))))
    (Hazel.sound 278891137765 44663047 3529324013 252 128 code2215 data2215 done2215)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban2438 : Excludes 18505306785561257374007305301725 3256842303 16457154 :=
  amplifyLong 991538236860901 430287 136613435 87 0 1006 16457154 (9818301865,4386830174)
    [(37,19),(41,21),(83,41)] realize2438
    (radPush 73 13582715573437 (by decide +kernel) (radPush 71 191305853147 (by decide +kernel) (radPush 67 2855311241 (by decide +kernel) (radPush 61 46808381 (by decide +kernel) (radPush 53 883177 (by decide +kernel) (radPush 47 18791 (by decide +kernel) (radPush 43 437 (by decide +kernel) (radPush 23 19 (by decide +kernel) (radPrime 19 (by decide +kernel))))))))))
    (radPush 59 7293 (by decide +kernel) (radPush 17 429 (by decide +kernel) (radPush 13 33 (by decide +kernel) (radPush 11 3 (by decide +kernel) (radPrime 3 (by decide +kernel))))))
    (Hazel.sound 991538236860901 430287 20655411235 1008 128 code2438 data2438 done2438)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban5858 : Excludes 27402037236102538317934173520525 3256842303 6823698 :=
  amplifyLong 991538236860901 430287 166240445 87 0 1006 6823698 (8243132500,7823563334)
    [(37,19),(41,21),(101,51)] realize5858
    (radPush 73 13582715573437 (by decide +kernel) (radPush 71 191305853147 (by decide +kernel) (radPush 67 2855311241 (by decide +kernel) (radPush 61 46808381 (by decide +kernel) (radPush 53 883177 (by decide +kernel) (radPush 47 18791 (by decide +kernel) (radPush 43 437 (by decide +kernel) (radPush 23 19 (by decide +kernel) (radPrime 19 (by decide +kernel))))))))))
    (radPush 59 7293 (by decide +kernel) (radPush 17 429 (by decide +kernel) (radPush 13 33 (by decide +kernel) (radPush 11 3 (by decide +kernel) (radPrime 3 (by decide +kernel))))))
    (Hazel.sound 991538236860901 430287 20655411235 1008 128 code2438 data2438 done2438)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban6911 : Excludes 28498011277111246840012121054725 3256842303 6823698 :=
  amplifyLong 991538236860901 430287 169532335 87 0 1006 6823698 (12395851735,4816421819)
    [(37,19),(41,21),(103,51)] realize6911
    (radPush 73 13582715573437 (by decide +kernel) (radPush 71 191305853147 (by decide +kernel) (radPush 67 2855311241 (by decide +kernel) (radPush 61 46808381 (by decide +kernel) (radPush 53 883177 (by decide +kernel) (radPush 47 18791 (by decide +kernel) (radPush 43 437 (by decide +kernel) (radPush 23 19 (by decide +kernel) (radPrime 19 (by decide +kernel))))))))))
    (radPush 59 7293 (by decide +kernel) (radPush 17 429 (by decide +kernel) (radPush 13 33 (by decide +kernel) (radPush 11 3 (by decide +kernel) (radPrime 3 (by decide +kernel))))))
    (Hazel.sound 991538236860901 430287 20655411235 1008 128 code2438 data2438 done2438)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban2507 : Excludes 64909252786726530465149948574048885805 3256842303 93482235 :=
  amplify 282682645 430287 479185570346603 87 0 23 93482235 (31103047962191537,31211618465532492)
    [(23,11),(29,7),(47,23),(53,27),(61,15),(67,17)] realize2507
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban2625 : Excludes 36035349699827437905597925 16451656076025423 46383750 :=
  amplifyLong 17958414443557 2415207 1416545 82533 0 250 46383750 (78189610480,97363429921)
    [(11,5),(13,7),(19,9),(37,19),(61,31)] realize2625
    (radPush 83 216366439079 (by decide +kernel) (radPush 73 2963923823 (by decide +kernel) (radPush 67 44237669 (by decide +kernel) (radPush 59 749791 (by decide +kernel) (radPush 53 14147 (by decide +kernel) (radPush 47 301 (by decide +kernel) (radPush 43 7 (by decide +kernel) (radPrime 7 (by decide +kernel)))))))))
    (radPush 71 34017 (by decide +kernel) (radPush 29 1173 (by decide +kernel) (radPush 23 51 (by decide +kernel) (radPush 17 3 (by decide +kernel) (radPrime 3 (by decide +kernel))))))
    (Hazel.sound 17958414443557 2415207 6585839982 252 128 code2625 data2625 done2625)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban3036 : Excludes 679881463939603607247244525 4995405475669313366103 15725556 :=
  amplifyLong 13981 60169447 220519745495 9111657 0 244 15725556 (1259355525530218241,1236103869692053932)
    [(23,11),(29,7),(53,27),(61,31)] realize3036
    (radPush 41 341 (by decide +kernel) (radPush 31 11 (by decide +kernel) (radPrime 11 (by decide +kernel))))
    (radPush 73 824239 (by decide +kernel) (radPush 71 11609 (by decide +kernel) (radPush 47 247 (by decide +kernel) (radPush 19 13 (by decide +kernel) (radPrime 13 (by decide +kernel))))))
    (Hazel.sound 13981 60169447 917185 246 128 code3036 data3036 done3036)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban3056 : Excludes 940774178368730045705365 22125243661649325544167927 1112856030 :=
  amplify 1885 72817103 22340197957 551223003 0 18 1112856030 (8921037654713343389,902067481296124398)
    [(19,5),(37,19),(53,13),(67,33),(73,37),(83,41)] realize3056
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban4208 : Excludes 940774178368730045705365 25439694446788257749361903 27142830 :=
  amplify 1885 72817103 22340197957 591070449 0 18 27142830 (7289004629891752382,8320399412303356248)
    [(19,5),(37,19),(53,13),(67,33),(73,37)] realize4208
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban3171 : Excludes 83837898509420394325525 28626587763809108637042063 40817700 :=
  amplify 13981 85147127 2448787355 579828813 0 20 40817700 (1043277062625514814,1382557002901415757)
    [(17,9),(37,19),(43,11),(61,31),(71,35)] realize3171
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban10873 : Excludes 83837898509420394325525 35441089909528396549053663 75804300 :=
  amplify 13981 85147127 2448787355 645161637 0 20 75804300 (903289143507579359,602624310672918222)
    [(17,9),(19,5),(37,19),(43,11),(61,31),(79,39)] realize10873
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban3204 : Excludes 2614348646723440529627725 83380567681447059447 39184110 :=
  amplifyLong 13248781 989267927 444215585 290319 0 246 39184110 (32780970517375,121591294487541)
    [(11,5),(29,3),(43,7),(73,37),(83,41)] realize3204
    (radPush 67 197743 (by decide +kernel) (radPush 53 3731 (by decide +kernel) (radPush 41 91 (by decide +kernel) (radPush 13 7 (by decide +kernel) (radPrime 7 (by decide +kernel))))))
    (radPush 61 16217507 (by decide +kernel) (radPush 59 274873 (by decide +kernel) (radPush 37 7429 (by decide +kernel) (radPush 23 323 (by decide +kernel) (radPush 19 17 (by decide +kernel) (radPrime 17 (by decide +kernel)))))))
    (Hazel.sound 13248781 989267927 114484034 248 128 code3204 data3204 done3204)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban3327 : Excludes 297035609533174922662525 29974154368934664207 9694845 :=
  amplify 205419637501 1562143 1202495 4380393 0 29 9694845 (2055043915624,1077300340521)
    [(17,9),(31,15),(37,19),(47,23),(67,17)] realize3327
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban4462 : Excludes 5127524967565 229872070490214539964384770463 53184096 :=
  amplify 104643366685 239705967 7 30967324233 0 32 53184096 (144651648953,149527714058)
    [(37,9),(43,21),(47,23),(61,31),(73,37)] realize4462
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban5702 : Excludes 844390773587490855679525 17671739127855183 6166050 :=
  amplifyLong 99018583204021 25769607 92345 26187 0 1010 6166050 (489090491,1810061932)
    [(3,3),(11,5),(23,11),(73,37)] realize5702
    (radPush 101 980382011921 (by decide +kernel) (radPush 71 13808197351 (by decide +kernel) (radPush 61 226363891 (by decide +kernel) (radPush 47 4816253 (by decide +kernel) (radPush 37 130169 (by decide +kernel) (radPush 31 4199 (by decide +kernel) (radPush 19 221 (by decide +kernel) (radPush 17 13 (by decide +kernel) (radPrime 13 (by decide +kernel))))))))))
    (radPush 67 384621 (by decide +kernel) (radPush 59 6519 (by decide +kernel) (radPush 53 123 (by decide +kernel) (radPush 41 3 (by decide +kernel) (radPrime 3 (by decide +kernel))))))
    (Hazel.sound 99018583204021 25769607 50514057200 1012 256 code5702 data5702 done5702)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban6478 : Excludes 90926117667427897585885 376878217617539703 9718500 :=
  amplifyLong 2051819058685 60169447 210511 79143 0 500 9718500 (5267181575,13478971740)
    [(7,3),(23,11),(37,19),(61,31)] realize6478
    (radPush 101 20315040185 (by decide +kernel) (radPush 67 303209555 (by decide +kernel) (radPush 59 5139145 (by decide +kernel) (radPush 53 96965 (by decide +kernel) (radPush 43 2255 (by decide +kernel) (radPush 41 55 (by decide +kernel) (radPush 11 5 (by decide +kernel) (radPrime 5 (by decide +kernel)))))))))
    (radPush 73 824239 (by decide +kernel) (radPush 71 11609 (by decide +kernel) (radPush 47 247 (by decide +kernel) (radPush 19 13 (by decide +kernel) (radPrime 13 (by decide +kernel))))))
    (Hazel.sound 2051819058685 60169447 11111112370 502 128 code6478 data6478 done6478)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban6939 : Excludes 366871637545598839116458108105978965 3256842303 94090815 :=
  amplify 77021129365 430287 2182489323679 87 0 27 94090815 (19443186797657,87576354703626)
    [(29,7),(31,5),(47,23),(53,13),(71,9),(73,37)] realize6939
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban6950 : Excludes 270471367881159993962600788675308445 3256842303 21461517 :=
  amplify 104472677005 430287 1609012014967 87 0 27 21461517 (104944402848094,139128977010309)
    [(19,9),(23,11),(29,7),(61,31),(73,37)] realize6950
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban7419 : Excludes 1992663794371223040633670405 60553055081027223 477490365 :=
  amplify 197195666605 1664223 100523669 190749 0 29 477490365 (7815210743492,15071898761866)
    [(31,5),(53,9),(59,29),(61,31),(67,33),(73,37)] realize7419
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban8112 : Excludes 3443386292686255626697161536725 896527570197303 182692125 :=
  amplify 16549 103656789247 14424706827545 93 0 25 182692125 (1157367022548160,520468523423169)
    [(23,11),(37,19),(53,27),(71,35),(73,37)] realize8112
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban8340 : Excludes 13957057730658362097883314458725 44688093640047 23108085 :=
  amplify 112208367901 430287 11152810285 10191 0 27 23108085 (97717779479060,104966026507816)
    [(19,9),(23,11),(37,19),(71,35),(79,39)] realize8340
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban10352 : Excludes 14754445674802303435750879339525 44688093640047 122142735 :=
  amplify 112208367901 430287 11466973955 10191 0 27 122142735 (54495613005965,50538113171326)
    [(19,9),(23,11),(29,5),(37,19),(73,37),(79,39)] realize10352
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban8613 : Excludes 110466739787821409480238205 56962541163088143 1818438765 :=
  amplify 833113645 638265727 364136023 9447 0 29 1818438765 (3174756254047,1730740845270)
    [(23,11),(47,23),(53,13),(59,15),(61,31),(83,41)] realize8613
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban8815 : Excludes 3485712395007090639454525 6709726169968772796183 174959505 :=
  amplify 74241818749 1927 6852065 1865999577 0 23 174959505 (7931707035316180,97713988168086)
    [(11,5),(13,7),(17,9),(37,19),(61,31),(83,41)] realize8815
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban8821 : Excludes 3585895153126098762565 6709726169968772796183 22511580 :=
  amplify 72167650416565 1927 7049 1865999577 0 28 22511580 (7140957484894,3149250191301)
    [(7,3),(13,7),(29,5),(37,19),(53,13),(61,31)] realize8821
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban9130 : Excludes 7508429180464148720245 737699413674456936122823 2343511170 :=
  amplify 2242747045 2787303 1829719 514455279 0 26 2343511170 (331482712372142,342991408430199)
    [(23,11),(47,23),(53,27),(59,29),(71,35),(79,39)] realize9130
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban11226 : Excludes 7508429180464148720245 779845303604677844197287 17341982658 :=
  amplify 2242747045 2787303 1829719 528946977 0 26 17341982658 (662929402032917,210412732565889)
    [(13,7),(23,11),(47,23),(53,27),(59,29),(73,37),(79,39)] realize11226
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban12556 : Excludes 7508429180464148720245 875740738576783473512703 86709913290 :=
  amplify 2242747045 2787303 1829719 560525901 0 26 86709913290 (359581476510548,947114837405928)
    [(23,11),(47,23),(53,27),(59,29),(71,35),(73,37),(79,39)] realize12556
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban9912 : Excludes 3677302105431215007231671725 3006589802792968779543 352251900 :=
  amplify 33683749 124527 10448511955 155383653 0 20 352251900 (510769007536706965,242932734186351014)
    [(19,9),(23,11),(29,5),(41,21),(47,23),(53,13),(67,17)] realize9912
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban10373 : Excludes 3688941469271716327910485 44688093640047 7380516 :=
  amplifyLong 448793314354316365 430287 2867 10191 0 748 7380516 (14705026,10586278)
    [(3,3),(43,11),(47,23),(79,13)] realize10373
    (radPush 83 5407148365714655 (by decide +kernel) (radPush 73 74070525557735 (by decide +kernel) (radPush 67 1105530232205 (by decide +kernel) (radPush 53 20859060985 (by decide +kernel) (radPush 41 508757585 (by decide +kernel) (radPush 37 13750205 (by decide +kernel) (radPush 31 443555 (by decide +kernel) (radPush 29 15295 (by decide +kernel) (radPush 23 665 (by decide +kernel) (radPush 19 35 (by decide +kernel) (radPush 7 5 (by decide +kernel) (radPrime 5 (by decide +kernel)))))))))))))
    (radPush 59 7293 (by decide +kernel) (radPush 17 429 (by decide +kernel) (radPush 13 33 (by decide +kernel) (radPush 11 3 (by decide +kernel) (radPrime 3 (by decide +kernel))))))
    (Hazel.sound 448793314354316365 430287 439442748095 750 128 code10373 data10373 done10373)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban11942 : Excludes 3688941469271716327910485 56717575664607 8515980 :=
  amplifyLong 448793314354316365 430287 2867 11481 0 748 8515980 (28759060,23900626)
    [(43,11),(47,23),(89,45)] realize11942
    (radPush 83 5407148365714655 (by decide +kernel) (radPush 73 74070525557735 (by decide +kernel) (radPush 67 1105530232205 (by decide +kernel) (radPush 53 20859060985 (by decide +kernel) (radPush 41 508757585 (by decide +kernel) (radPush 37 13750205 (by decide +kernel) (radPush 31 443555 (by decide +kernel) (radPush 29 15295 (by decide +kernel) (radPush 23 665 (by decide +kernel) (radPush 19 35 (by decide +kernel) (radPush 7 5 (by decide +kernel) (radPrime 5 (by decide +kernel)))))))))))))
    (radPush 59 7293 (by decide +kernel) (radPush 17 429 (by decide +kernel) (radPush 13 33 (by decide +kernel) (radPush 11 3 (by decide +kernel) (radPrime 3 (by decide +kernel))))))
    (Hazel.sound 448793314354316365 430287 439442748095 750 128 code10373 data10373 done10373)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban10606 : Excludes 12797751872190327643600285 25530657728948127 6592677 :=
  amplify 4342606089085 2492927 1716689 101199 0 31 6592677 (95714205985,169948270800)
    [(13,7),(37,19),(61,3),(79,13),(83,41)] realize10606
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ban11912 : Excludes 147758637926238455603433118889605 56717575664607 36409230 :=
  amplify 11204571805 430287 114836198531 11481 0 26 36409230 (833377689463096,1209845438900123)
    [(43,11),(47,23),(53,27),(83,41),(89,45)] realize11912
    (by decide +kernel) (by decide +kernel)

abbrev Row := Nat × Nat × Nat × Nat
def bounds : List (Row × Nat) := [
  ((149,25150678236420553449236437405,147219239737143,5504),32051250),
  ((154,486290386359391270238725,147219239737143,5504),5978784),
  ((647,42408453281633457173365,5606192130931942407,393216),7845480),
  ((1538,43452561808698527485,5715499306841508122409135233223,409600),8989991010),
  ((1720,11656999708776584520452213942725,36095606479647,35840),6455502),
  ((1873,74372535181668770458230556916605,38401311417183,35840),58987110),
  ((2215,583380219007840132011666085,393172777752183,21504),28998750),
  ((2438,18505306785561257374007305301725,3256842303,28672),16457154),
  ((2507,64909252786726530465149948574048885805,3256842303,28672),93482235),
  ((2625,36035349699827437905597925,16451656076025423,671744),46383750),
  ((3036,679881463939603607247244525,4995405475669313366103,442368),15725556),
  ((3056,940774178368730045705365,22125243661649325544167927,1966080),1112856030),
  ((3171,83837898509420394325525,28626587763809108637042063,1966080),40817700),
  ((3204,2614348646723440529627725,83380567681447059447,1736704),39184110),
  ((3327,297035609533174922662525,29974154368934664207,48128),9694845),
  ((4208,940774178368730045705365,25439694446788257749361903,3276800),27142830),
  ((4462,5127524967565,229872070490214539964384770463,180224),53184096),
  ((5702,844390773587490855679525,17671739127855183,86016),6166050),
  ((5858,27402037236102538317934173520525,3256842303,28672),6823698),
  ((6478,90926117667427897585885,376878217617539703,192512),9718500),
  ((6911,28498011277111246840012121054725,3256842303,28672),6823698),
  ((6939,366871637545598839116458108105978965,3256842303,28672),94090815),
  ((6950,270471367881159993962600788675308445,3256842303,28672),21461517),
  ((7419,1992663794371223040633670405,60553055081027223,167936),477490365),
  ((8112,3443386292686255626697161536725,896527570197303,3145728),182692125),
  ((8340,13957057730658362097883314458725,44688093640047,35840),23108085),
  ((8392,683219355756789315797486965,393172777752183,21504),10188750),
  ((8613,110466739787821409480238205,56962541163088143,24064),1818438765),
  ((8815,3485712395007090639454525,6709726169968772796183,258048),174959505),
  ((8821,3585895153126098762565,6709726169968772796183,258048),22511580),
  ((9130,7508429180464148720245,737699413674456936122823,1736704),2343511170),
  ((9912,3677302105431215007231671725,3006589802792968779543,96256),352251900),
  ((10352,14754445674802303435750879339525,44688093640047,35840),122142735),
  ((10372,11656999708776584520452213942725,44688093640047,35840),27973842),
  ((10373,3688941469271716327910485,44688093640047,35840),7380516),
  ((10606,12797751872190327643600285,25530657728948127,22016),6592677),
  ((10873,83837898509420394325525,35441089909528396549053663,1966080),75804300),
  ((11226,7508429180464148720245,779845303604677844197287,3735552),17341982658),
  ((11912,147758637926238455603433118889605,56717575664607,143360),36409230),
  ((11941,11656999708776584520452213942725,56717575664607,143360),6455502),
  ((11942,3688941469271716327910485,56717575664607,143360),8515980),
  ((12556,7508429180464148720245,875740738576783473512703,3735552),86709913290)]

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
  apply push ban149
  apply push ban154
  apply push ban647
  apply push ban1538
  apply push ban1720
  apply push ban1873
  apply push ban2215
  apply push ban2438
  apply push ban2507
  apply push ban2625
  apply push ban3036
  apply push ban3056
  apply push ban3171
  apply push ban3204
  apply push ban3327
  apply push ban4208
  apply push ban4462
  apply push ban5702
  apply push ban5858
  apply push ban6478
  apply push ban6911
  apply push ban6939
  apply push ban6950
  apply push ban7419
  apply push ban8112
  apply push ban8340
  apply push ban8392
  apply push ban8613
  apply push ban8815
  apply push ban8821
  apply push ban9130
  apply push ban9912
  apply push ban10352
  apply push ban10372
  apply push ban10373
  apply push ban10606
  apply push ban10873
  apply push ban11226
  apply push ban11912
  apply push ban11941
  apply push ban11942
  apply push ban12556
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
  ((380411472189,4229163685344969085,189612783360,2111886631895040000,147219239737143,25150678236420553449236437405),149,5504,7,43),
  ((380411472189,4229163685344969085,189612783360,2111886631895040000,147219239737143,486290386359391270238725),154,5504,7,43),
  ((13147945981599,122363020499318935,6566676480000,60980726495969280,5606192130931942407,42408453281633457173365),647,393216,13,48),
  ((34617187754078217,46474670186945,17255595442176000,23206426214400,5715499306841508122409135233223,43452561808698527485),1538,409600,13,50),
  ((1313666211,1286690432253825018455,654796800,642911087914647552000,36095606479647,11656999708776584520452213942725),1720,35840,10,35),
  ((1354973763,1247464556897722382135,676177920,622581883553710080000,38401311417183,74372535181668770458230556916605),1873,35840,10,35),
  ((132515260449,12755374280227586245,66190924800,6360027818360832000,393172777752183,583380219007840132011666085),2215,21504,9,42),
  ((12478323,135457444471411302804935,6236160,67505664231037992960000,3256842303,18505306785561257374007305301725),2438,28672,10,28),
  ((12478323,135457444471411302804935,6236160,67505664231037992960000,3256842303,64909252786726530465149948574048885805),2507,28672,10,28),
  ((66444759777,25438902187948450565,33116160000,12712105601948712960,16451656076025423,36035349699827437905597925),2625,671744,14,41),
  ((548243362943679,3083086561765595,273187258122240,1540980080640000,4995405475669313366103,679881463939603607247244525),3036,442368,13,54),
  ((40138462185420309,42111273148945,20033732262297600,21013364736000,22125243661649325544167927,940774178368730045705365),3056,1966080,15,60),
  ((49370757578770251,34236496010255,24647561510584320,17079828480000,28626587763809108637042063,83837898509420394325525),3171,1966080,15,60),
  ((287203275298713,5885315002451885,143133342105600,2941146464256000,83380567681447059447,2614348646723440529627725),3204,1736704,15,53),
  ((6842800262199,247016086996764995,3417197414400,123193386860544000,29974154368934664207,297035609533174922662525),3327,48128,10,47),
  ((43040037765089247,42111273148945,21499615110758400,21013364736000,25439694446788257749361903,940774178368730045705365),4208,3276800,16,50),
  ((2474350800224599437,732503566795,1236672075792384000,365318553600,229872070490214539964384770463,5127524967565),4462,180224,12,44),
  ((224942899503,9143871065975319245,112363130880,4568985501696000000,17671739127855183,844390773587490855679525),5702,86016,11,42),
  ((12478323,164833757730271585340945,6236160,82323980769558528000000,3256842303,27402037236102538317934173520525),5858,28672,10,28),
  ((4761990543921,431930481862838035,2379679948800,215737211289600000,376878217617539703,90926117667427897585885),6478,192512,12,47),
  ((12478323,168097792536811616733835,6236160,83970460384949698560000,3256842303,28498011277111246840012121054725),6911,28672,10,28),
  ((12478323,168097792536811616733835,6236160,83970460384949698560000,3256842303,366871637545598839116458108105978965),6939,28672,10,28),
  ((12478323,168097792536811616733835,6236160,83970460384949698560000,3256842303,270471367881159993962600788675308445),6950,28672,10,28),
  ((105816291009,19822831918035373745,52881776640,9902337998192640000,60553055081027223,1992663794371223040633670405),7419,167936,12,41),
  ((9640081399971,238714473289042205,4819304448000,119310117057331200,896527570197303,3443386292686255626697161536725),8112,3145728,16,48),
  ((1461684939,1251438639589336661785,729630720,625052446583685120000,44688093640047,13957057730658362097883314458725),8340,35840,10,35),
  ((132515260449,13803761207369579635,66190924800,6890030136557568000,393172777752183,683219355756789315797486965),8392,21504,9,42),
  ((6029696322969,303366689397333835,3007651046400,151632439934976000,56962541163088143,110466739787821409480238205),8613,24064,9,47),
  ((3595781184879,508709767786366685,1794775449600,254102799734784000,6709726169968772796183,3485712395007090639454525),8815,258048,12,63),
  ((3595781184879,508709767786366685,1794775449600,254102799734784000,6709726169968772796183,3585895153126098762565),8821,258048,12,63),
  ((477980914174179,4103596880430355,238555570176000,2051628997017600,737699413674456936122823,7508429180464148720245),9130,1736704,15,53),
  ((6449820052377,351945054115719295,3224638771200,175923889569792000,3006589802792968779543,3677302105431215007231671725),9912,96256,11,47),
  ((1461684939,1286690432253825018455,729630720,642911087914647552000,44688093640047,14754445674802303435750879339525),10352,35840,10,35),
  ((1461684939,1286690432253825018455,729630720,642911087914647552000,44688093640047,11656999708776584520452213942725),10372,35840,10,35),
  ((1461684939,1286690432253825018455,729630720,642911087914647552000,44688093640047,3688941469271716327910485),10373,35840,10,35),
  ((252281719473,7454904104465239565,125861299200,3727020799505203200,25530657728948127,12797751872190327643600285),10606,22016,9,43),
  ((54933659841166899,34236496010255,27464425683222528,17079828480000,35441089909528396549053663,83837898509420394325525),10873,1966080,15,60),
  ((491445165277677,4103596880430355,245371443609600,2051628997017600,779845303604677844197287,7508429180464148720245),11226,3735552,16,57),
  ((1646708349,1286690432253825018455,823173120,642911087914647552000,56717575664607,147758637926238455603433118889605),11912,143360,12,35),
  ((1646708349,1286690432253825018455,823173120,642911087914647552000,56717575664607,11656999708776584520452213942725),11941,143360,12,35),
  ((1646708349,1286690432253825018455,823173120,642911087914647552000,56717575664607,3688941469271716327910485),11942,143360,12,35),
  ((520785175145001,4103596880430355,260242440192000,2051628997017600,875740738576783473512703,7508429180464148720245),12556,3735552,16,57)]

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
    codes.all validHeight = true ∧ rows.length = 42 := by
  decide +kernel

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem rowsLength : rows.length = 42 := alignment.2.2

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

def tags3 : List ℕ := [264502824,277251180,340279126,368543427,518243957,857523517,859470178,1078376691,1429838527,1515833551,1515833910,1515848424,1515848753,1515848767,1515907843,1523504782,1754372999,1992001632,2036497149,2036546698,2036546752,2036547446,2091493897,2105067880,2105068239,2105068373,2168097213,2594653787,2608676030,2608676572,2728283615,3010456911,3055064968,3106663280,3207489223,3482023987,3514901412,3585810087,3585940724,3609642755,3609642966,3650838649]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem viaH3 : Covered tags3 → PublicGoal tags3 := viaRows tags3
end Juniper

namespace JuniperScope
open JuniperHalf

def key (a X : Nat) := 256*(a%12289) + X%256

def tags := Juniper.tags3

def pairs : List Candidate := [
  (12478323,135457444471411302804935),
  (12478323,164833757730271585340945),
  (12478323,168097792536811616733835),
  (1313666211,1286690432253825018455),
  (1354973763,1247464556897722382135),
  (1461684939,1251438639589336661785),
  (1461684939,1286690432253825018455),
  (1646708349,1286690432253825018455),
  (66444759777,25438902187948450565),
  (105816291009,19822831918035373745),
  (132515260449,12755374280227586245),
  (132515260449,13803761207369579635),
  (224942899503,9143871065975319245),
  (252281719473,7454904104465239565),
  (380411472189,4229163685344969085),
  (3595781184879,508709767786366685),
  (3848732083443,418013607803823955),
  (4761990543921,431930481862838035),
  (6029696322969,303366689397333835),
  (6449820052377,351945054115719295),
  (6842800262199,247016086996764995),
  (9640081399971,238714473289042205),
  (13147945981599,122363020499318935),
  (287203275298713,5885315002451885),
  (327013117788471,4919748768950015),
  (352091337166497,5570830012732985),
  (477980914174179,4103596880430355),
  (491445165277677,4103596880430355),
  (520785175145001,4103596880430355),
  (548243362943679,3083086561765595),
  (34617187754078217,46474670186945),
  (40138462185420309,42111273148945),
  (43040037765089247,42111273148945),
  (49370757578770251,34236496010255),
  (54933659841166899,34236496010255),
  (2474350800224599437,732503566795),
  (2978851141431317643,608446243405)]

abbrev Full := Nat × Nat × Nat × Nat
def records : List Full := [
  (12478323,135457444471411302804935,6236160,67505664231037992960000),
  (12478323,164833757730271585340945,6236160,82323980769558528000000),
  (12478323,168097792536811616733835,6236160,83970460384949698560000),
  (1313666211,1286690432253825018455,654796800,642911087914647552000),
  (1354973763,1247464556897722382135,676177920,622581883553710080000),
  (1461684939,1251438639589336661785,729630720,625052446583685120000),
  (1461684939,1286690432253825018455,729630720,642911087914647552000),
  (1646708349,1286690432253825018455,823173120,642911087914647552000),
  (66444759777,25438902187948450565,33116160000,12712105601948712960),
  (105816291009,19822831918035373745,52881776640,9902337998192640000),
  (132515260449,12755374280227586245,66190924800,6360027818360832000),
  (132515260449,13803761207369579635,66190924800,6890030136557568000),
  (224942899503,9143871065975319245,112363130880,4568985501696000000),
  (252281719473,7454904104465239565,125861299200,3727020799505203200),
  (380411472189,4229163685344969085,189612783360,2111886631895040000),
  (3595781184879,508709767786366685,1794775449600,254102799734784000),
  (3848732083443,418013607803823955,1916964403200,208893134241792000),
  (4761990543921,431930481862838035,2379679948800,215737211289600000),
  (6029696322969,303366689397333835,3007651046400,151632439934976000),
  (6449820052377,351945054115719295,3224638771200,175923889569792000),
  (6842800262199,247016086996764995,3417197414400,123193386860544000),
  (9640081399971,238714473289042205,4819304448000,119310117057331200),
  (13147945981599,122363020499318935,6566676480000,60980726495969280),
  (287203275298713,5885315002451885,143133342105600,2941146464256000),
  (327013117788471,4919748768950015,162875872051200,2458563674112000),
  (352091337166497,5570830012732985,176027339980800,2780406300672000),
  (477980914174179,4103596880430355,238555570176000,2051628997017600),
  (491445165277677,4103596880430355,245371443609600,2051628997017600),
  (520785175145001,4103596880430355,260242440192000,2051628997017600),
  (548243362943679,3083086561765595,273187258122240,1540980080640000),
  (34617187754078217,46474670186945,17255595442176000,23206426214400),
  (40138462185420309,42111273148945,20033732262297600,21013364736000),
  (43040037765089247,42111273148945,21499615110758400,21013364736000),
  (49370757578770251,34236496010255,24647561510584320,17079828480000),
  (54933659841166899,34236496010255,27464425683222528,17079828480000),
  (2474350800224599437,732503566795,1236672075792384000,365318553600),
  (2978851141431317643,608446243405,1488586757898240000,303495413760)]

def active (n : Nat) : Bool :=
  decide (((0x20040000010002000800400000001000004020000010080000020040c1000200101200000000040800020000000002080000000000203004002080800001101000000500000408040000000001100000000000000000008800000000002010000000000008000000200800000001008100000040000010000000000400200200081000000000400100000010000140000008200044000000000000200400008000080000000140000c0000090000020408000200000208002 : Nat) >>> (n%1543)) % 2 = 1) &&
  decide (((0x90000008008000000400000000000000000000080000c000000000000000000000010000010000000018200000001004006000000000000000002000000000041000000000000010001004400000040000000000000000000000000000000010000000000000000000000000000000400080100000000000004008000002a0000010400000000000000000000000000100000000010000000001000000000000000003000200000000020000000040008000000000000000020040000000000000000000000000000040000000000000000000000800000000000400000c8000000040000400200000004000004000000000000000000000000000000800210000008210000000000040000000000020000000000000000000000040200100042000000080080000800000000000000000000800000000008000000000000200000000010000000000000208040020000020000000000002000000000000200080002002000000000000000000000000000 : Nat) >>> (n%2957)) % 2 = 1) &&
  decide (((0xe0000000100201000400200000080050000002000000808004000001014040020000100040400000000040010000000000020088008000000001200220800040010000000000100040000000400000000000000044100000004100104040004402000000004044080c0000060022080080080a0000000402002000000828008000043000140084082 : Nat) >>> (n%1097)) % 2 = 1)

def hint (X A : Nat) : Nat :=
  ((0x2300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051a0000000000000000000000000000130000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000170000240000000000000000000000000000000000000000000000002100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019000000000b00000000000000000000000000000000000000000000000000000020030600000000000000000000001f00000000000000000000000000000000000000000000000000000000000000001c000000000f00001e000000001800000000000000000c000000000000000000000000000000000000001d000000000000002200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014000000000000000000000000000000000000000000000000000000000000000000000000000000000007000000000a0000000000000000000000000000000000000000000e000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000012001600000000090000000000000000000000000011000000000000001000000000000000000000000000000000000000000004000000000000000d00000000001500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000 : Nat) >>> (8*((A+4*X)%739)))%256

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
theorem count : tags.length = 42 ∧ pairs.length = 37 := by decide +kernel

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
  3548,
  8584,
  10053]
def mask01 : Nat := 0x181000000004000080082000401080000080800040080080001000080000042000000002000000000004000000400800108000002800008000001000002000000001000000000040208000000000280000002000001000000020004000081014020001020000008000400088012010900004000000400000000000000010000040000040010a01050200000000204000000080004000400801c00020080041000000802040000000000000000010008000000080000800001080001000000002000001000000200008000000080200000000600000000000100000001000004304000000000080100000010000c0088100200004000000000000040200000008000000000408800004000402080001000000000000000000481088001001000000000008000000140000010000808000000004001004100000001400c000000003000000000080200080000204000000012080004008008010104080020000820000010810000201000000000008000800a0000c00841000008000000220100000080002000800440008410000000008000000000000400600000280008000108000020000000000001008408400000004000010100000000008004000002000010000106000000000050809580000000006100e1000000000041000080008000000210000022000201000001000000004000100010000000000000020000000000000000000004000080000000000000080000020000000000000000000080040002000000000000000000000000104000000000088400000000c0000000040002000000020001080400001004404100000001000002000000000400000104800000002020000000a00000001000000004040200000000802004002000000008304000000200040810001001022000000100030000000000000000020810010000081a020000208000000020009000000000000000008100005088000000040004040a000000000000080000000000020000024000002400002000000001208000400c180000110041804000000000000040000000200000000000424001800000008000200000000020001000000000000000000000020000248000010003000000400881000004000008000080400401401000040000000001002000400010000000000801000001008000000081000001840000001100080000000000000000000000000000000000080040400408080000020010000a04000002000000008020000090000000000000000000480001220000100000003110024040010048000000000000018400200800004000010000000400000000280000004000130000001008040000000010000000000400000800008004001000000004400000000020000000000000080000000000000000400000000000000040200044210000000000000002a00001200100000000010000012002000002008a80800001000000000004004000000002008010020002800038000000000000802001000000000000004000000000010000000004000088000003000008001000282000000000000000180400000018000010000480000002020000000010102400188000810000000210000000100000020000100000200020000010000220000001180000000840000000000000000000040000000400000006040000242008000204050000410080000000200000006000040802040014000000162800000014800044000000000001000400040200000022000000000802022003c008200010804010ac21000008004400004800000000000000000001040810020000040000000000000000240000000400000000001120000000048002210000000100000000000080000200000100200080800000800000000000000009000002840000800080008100010000000052000000210000802020000000000000000000400200000001000001000040000001000000000001000420000010a80400088000000000001000200000020800080420000080000c0001010000000000000023000000000000008082201040000000000000008000000000810100000021000001008000000880800000000200000000110002040004100a4800200000000000008008010000000
def tree01 : Tree := (.node 7013 (.node 3256 (.node 1475 (.node 1201 (.node 259 (.leaf [
  (196789,186576)]) (.node 308 (.leaf [
  (196883,186760)]) (.leaf [
  (1473635743,1368057600)]))) (.node 1232 (.leaf [
  (165307553583251,143985326284800)]) (.node 1467 (.leaf [
  (476974189,434004480)]) (.leaf [
  (2733432808937,2422830009600)])))) (.node 2377 (.node 2111 (.leaf [
  (16321267,15301440)]) (.node 2201 (.leaf [
  (156365565470201,135998134272000)]) (.leaf [
  (247981,235872)]))) (.node 3076 (.node 2474 (.leaf [
  (223579,212520)]) (.leaf [
  (14712407,13759200)])) (.node 3121 (.leaf [
  (1124778379,1037836800)]) (.leaf [
  (6319667,5826912)]))))) (.node 5183 (.node 4118 (.node 3940 (.leaf [
  (30470885981,27280281600)]) (.node 4017 (.leaf [
  (988641701,912038400)]) (.leaf [
  (144871938873661,125987160499200)]))) (.node 4528 (.node 4443 (.leaf [
  (43865896843,39521664000)]) (.leaf [
  (55231391107,49994904960)])) (.node 4916 (.leaf [
  (27421273591,24473030400)]) (.leaf [
  (97372942521641,83991440332800)])))) (.node 6631 (.node 6412 (.leaf [
  (5183,5040)]) (.node 6498 (.leaf [
  (190747,180960)]) (.leaf [
  (1249195637,1156446720)]))) (.node 6704 (.node 6662 (.leaf [
  (461335691,419537664)]) (.leaf [
  (761740327,699229440)])) (.node 6817 (.leaf [
  (44034234151,39626496000)]) (.leaf [
  (457010149,415134720)])))))) (.node 10154 (.node 8134 (.node 7669 (.node 7125 (.leaf [
  (953412211,877836960)]) (.node 7235 (.leaf [
  (508747147,463034880)]) (.leaf [
  (38259252623,34342963200)]))) (.node 7810 (.leaf [
  (32290043353,28933632000)]) (.node 8029 (.leaf [
  (167567,158400),
  (53741070577,48618662400)]) (.leaf [
  (687651313,629306496)])))) (.node 8459 (.node 8424 (.leaf [
  (103559043001879,89458338816000)]) (.node 8429 (.leaf [
  (10982501,10221120)]) (.leaf [
  (7455563,6888960)]))) (.node 8884 (.node 8556 (.leaf [
  (19980521513,17749670400)]) (.leaf [
  (1074005711,990662400)])) (.node 9171 (.leaf [
  (50478268417,45570470400)]) (.leaf [
  (43413826453,39126447360)]))))) (.node 11157 (.node 10651 (.node 10368 (.leaf [
  (219067,208104)]) (.node 10447 (.leaf [
  (524099351,476985600)]) (.leaf [
  (10628143,9884160)]))) (.node 10991 (.node 10683 (.leaf [
  (2273177103959,2005100697600)]) (.leaf [
  (138663803341499,120306041856000)])) (.node 11064 (.leaf [
  (112070745166417,96913200384000)]) (.leaf [
  (56922302683,51514444800)])))) (.node 11900 (.node 11202 (.leaf [
  (638965423,584236800)]) (.node 11350 (.leaf [
  (109689277270141,94786578432000)]) (.leaf [
  (4640478954707,4153422873600)]))) (.node 12242 (.node 12084 (.leaf [
  (23244913469,20687546880)]) (.leaf [
  (7176571,6630624)])) (.node 12276 (.leaf [
  (780892169,716107392)]) (.leaf [
  (5232880523393,4695173683200)])))))))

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
  912,
  2828,
  4705,
  4988,
  5773,
  6555,
  8978,
  10555,
  11800,
  12014]
def mask02 : Nat := 0x4f448203c20c1001444840a25040d0e0930000004000001403010000800441460056051a0049944802035203000281044802108025000a20001b4a142380040088922614000110300409100200084086008040804a400a58005c088100000000a80000101342028c1a009050020000b0084000081902245651008000803201342222c06280000088120282032401016006231800208408025000813820800e9400020e601332040200388001000008a04100244c2881200d4005000d444110e000005002000002005000023440014960800000280824012804a0401a084144010422413020101000614000404200210400510600606245400410800840280cb08401000000002104081121c1050801c000080300212844080040090001980600005400410000040636004100004206a0020840044a80294281090009a0c05840030a010404004012880000240608250180004100013d0459009440042200320400004201000402d4004c800824499020082d200021180210000040000c8120822c050621110180a400008501010314c2421426c08002c00000192415004201020080c44400da0060c2010c8291240420d000490403040b14004040a40029a0400d800050000220058c0400181013310012200100200410068005002600001000820a000130416009060100b608019249001018148012000241c1021040020144000a0c0c8981a008000022008420446080094284003cc4200490c00001d0000402902284a2090002110006020414410100210080009000008880041021100c8010004c88222302098400a40818110060291801480081000000220000248200e04023281601056504b0001023c8028020043002244105223532a004201812808141120642400081042820010c180300080608000a090001cd1a00000584600000820042808a08242040848800d4c100402418a080024910511041218004070400008802400851010008852022002a1b0a200408a04830902040030240304140033002400802113005108010501911081a018001864880206a421004010c02848000080012022208000c000010401001a120062002820018089404a010a0151102800000810e4010004120114050000c80c0064400c421200418800820609441600041840229200041809102002a000400106150a4002a10200020194843200102386058841044000000004290020a2c82000900112102021d90242500000042d054204800008800256130200020820800040800201011120850000040188010000042400d0021a134050008108002160921c4001e00284284100912c302040383081c00000c400900029c596248040004a001140405001100404000004879884004820800021000024049007180087802800002002148002080401a08048402001444108334400080009091042020200030081242423481000000824502000014804a0500200182183050a0490a8800400800582c003204000a02c2c4c000002000210440c00004200440009094440414309081220c14800181142447302c4673d020001144200c50080a02060011242102600100808500014002080002200802810000048113d212000cd9480a00010a040a800000400d4611071040c090002042e800000d4a0010540000808109090100004102002400008254002048216420001104401082200ca000870ea08818c200500410a005240081000660040000040aa190000004808202004008247c1208390481000000805c3001141a24a012608232046000001105004a20011206060214409091000804000415100022400845c061820008000a10001a0803220422c0114082021002064049040120c244014213000006800200420050d0200088000094820000000504bee04400044d060000c80100808248000c2000018009024e0208030080000e88180150201010200640454881244002041006009020800003080200045804490901204010406829800b00a448046000410001628800128822214400410410081a0085130840960040280001100401010c0406080820000342810000800c04004000210031198802042132005420004006021204100a0041080040010000400c90428208410209c0140
def tree02 : Tree := (.node 6234 (.node 2850 (.node 1485 (.node 571 (.node 210 (.node 59 (.node 53 (.leaf [
  (47,46)]) (.leaf [
  (53,52)])) (.node 61 (.leaf [
  (59,58)]) (.node 184 (.leaf [
  (61,60)]) (.leaf [
  (159941,150880),
  (51295306171,46310503680)])))) (.node 288 (.node 232 (.leaf [
  (55153241123,49858099200)]) (.leaf [
  (3539702951579,3153524774400)])) (.node 351 (.leaf [
  (1995681580951,1756605312000)]) (.node 389 (.leaf [
  (12805489,11939200)]) (.leaf [
  (448696357,407883840)]))))) (.node 929 (.node 791 (.node 679 (.leaf [
  (22761833839,20253542400)]) (.leaf [
  (77434316891,70513597440)])) (.node 866 (.leaf [
  (7251301,6697600)]) (.node 885 (.leaf [
  (185201,175392)]) (.leaf [
  (21479477003,19096197120)])))) (.node 1356 (.node 1088 (.leaf [
  (369599,354240)]) (.node 1143 (.leaf [
  (14932223,13970880)]) (.leaf [
  (11675693,10863360)]))) (.node 1400 (.leaf [
  (19555941749,17360179200)]) (.node 1456 (.leaf [
  (210313,199584)]) (.leaf [
  (185791,176088)])))))) (.node 2086 (.node 1712 (.node 1613 (.node 1606 (.leaf [
  (30062655919,26920333440)]) (.leaf [
  (8345837,7728000)])) (.node 1624 (.leaf [
  (321127,307008)]) (.node 1667 (.leaf [
  (1658383285579,1455472972800)]) (.leaf [
  (222869,211680)])))) (.node 1980 (.node 1838 (.leaf [
  (11909753,11089680)]) (.node 1912 (.leaf [
  (40448372819,36386824320)]) (.leaf [
  (10336961,9609600)]))) (.node 2067 (.leaf [
  (701814481,642660480)]) (.node 2077 (.leaf [
  (567950491,517820160),
  (182149632213221,158937648629760)]) (.leaf [
  (15092969,14122368)]))))) (.node 2468 (.node 2207 (.node 2193 (.leaf [
  (869411969,798456960)]) (.leaf [
  (2092500678269,1845965721600)])) (.node 2283 (.leaf [
  (609880699,557356800)]) (.node 2377 (.leaf [
  (125173,117600)]) (.leaf [
  (223579,212520)])))) (.node 2744 (.node 2491 (.leaf [
  (260537,247968)]) (.node 2544 (.leaf [
  (2491,2392)]) (.leaf [
  (16801607,15751872)]))) (.node 2752 (.leaf [
  (26197582343,23369472000)]) (.node 2772 (.leaf [
  (1311855434861,1146736281600)]) (.leaf [
  (701938163,643104000)]))))))) (.node 3985 (.node 3483 (.node 3245 (.node 3067 (.node 2975 (.leaf [
  (48275876959,43589145600)]) (.leaf [
  (105771123790403,91343476224000)])) (.node 3196 (.leaf [
  (21505826801,19112271360)]) (.node 3209 (.leaf [
  (557395369,508032000)]) (.leaf [
  (8580931,7948800)])))) (.node 3415 (.node 3270 (.leaf [
  (1233351863,1140652800)]) (.node 3403 (.leaf [
  (511582051,465696000)]) (.leaf [
  (3403,3280),
  (1091389493,1006750080)]))) (.node 3462 (.leaf [
  (298351,285120)]) (.node 3478 (.leaf [
  (516424109,470635200)]) (.leaf [
  (20218883,19010880)]))))) (.node 3769 (.node 3569 (.node 3510 (.leaf [
  (842316121,773660160)]) (.leaf [
  (12009863,11205600)])) (.node 3614 (.leaf [
  (3569,3444)]) (.node 3627 (.leaf [
  (44889520883,40429804800)]) (.leaf [
  (523982009,477734400)])))) (.node 3835 (.node 3781 (.leaf [
  (15832001,14838720)]) (.node 3801 (.leaf [
  (298717,285360)]) (.leaf [
  (24721662211,22034073600)]))) (.node 3840 (.leaf [
  (8704447,8068032)]) (.node 3944 (.leaf [
  (139019,131040)]) (.leaf [
  (39588857687,35588367360)])))))) (.node 5182 (.node 4503 (.node 4178 (.node 4086 (.leaf [
  (28108191281,25094361600)]) (.leaf [
  (43848348119,39556408320)])) (.node 4446 (.leaf [
  (66786848143,60644707200)]) (.node 4460 (.leaf [
  (1870091790121,1645317273600)]) (.leaf [
  (4391633,4018560)])))) (.node 4703 (.node 4514 (.leaf [
  (48675160511,43915132800)]) (.node 4562 (.leaf [
  (8299589,7683840),
  (26241529,24796800)]) (.leaf [
  (1833822011059,1615220006400)]))) (.node 5044 (.leaf [
  (117745213276109,101883108096000)]) (.node 5071 (.leaf [
  (136516700678833,118462843699200)]) (.leaf [
  (259106347,233076480),
  (819238967,752169600)]))))) (.node 5809 (.node 5425 (.node 5183 (.leaf [
  (38567053153,34654118400)]) (.leaf [
  (5183,5040)])) (.node 5525 (.leaf [
  (10180717,9472320)]) (.node 5705 (.leaf [
  (177571,168000)]) (.leaf [
  (104017,97440)])))) (.node 6087 (.node 5842 (.leaf [
  (128699,120960)]) (.node 5915 (.leaf [
  (15379381,14414400)]) (.leaf [
  (21769821947,19363276800)]))) (.node 6097 (.leaf [
  (22234837879,19771315200)]) (.node 6192 (.leaf [
  (9886453,9187200)]) (.leaf [
  (10594330934075947,9082151350272000)])))))))) (.node 9674 (.node 7934 (.node 6980 (.node 6643 (.node 6412 (.node 6397 (.leaf [
  (776806213,712258560)]) (.leaf [
  (14679463,13730080)])) (.node 6533 (.leaf [
  (190747,180960)]) (.node 6610 (.leaf [
  (8633411,7990080)]) (.leaf [
  (166367,157248)])))) (.node 6763 (.node 6662 (.leaf [
  (10771807,10022400)]) (.node 6732 (.leaf [
  (761740327,699229440)]) (.leaf [
  (16756639,15724800)]))) (.node 6796 (.leaf [
  (21173388469,18825408000)]) (.node 6871 (.leaf [
  (17371153,16295040)]) (.leaf [
  (882135869,810501120)]))))) (.node 7418 (.node 7237 (.node 7039 (.leaf [
  (899819849,827386560)]) (.leaf [
  (14237701,13305600)])) (.node 7265 (.leaf [
  (90128467201,82265863680)]) (.node 7374 (.leaf [
  (827327323,760700160)]) (.leaf [
  (23295029,21972720)])))) (.node 7606 (.node 7446 (.leaf [
  (339221,324720)]) (.node 7553 (.leaf [
  (28774393721,25706419200)]) (.leaf [
  (12247397,11414400)]))) (.node 7739 (.leaf [
  (48909477977,44105241600)]) (.node 7893 (.leaf [
  (12198427,11376352)]) (.leaf [
  (13452059,12555840)])))))) (.node 8810 (.node 8244 (.node 7987 (.node 7954 (.leaf [
  (1930249397969,1698051801600)]) (.leaf [
  (17360125249,15383047680),
  (54889010789,49643193600)])) (.node 8081 (.leaf [
  (570905771,521164800)]) (.node 8140 (.leaf [
  (180127,170520)]) (.leaf [
  (1015288453,935193600)])))) (.node 8537 (.node 8393 (.leaf [
  (8622833,7983360)]) (.node 8429 (.leaf [
  (8881051,8236800),
  (2848276740581,2528170444800)]) (.leaf [
  (7455563,6888960)]))) (.node 8585 (.leaf [
  (54584846333,49359518208)]) (.node 8638 (.leaf [
  (328099,313896)]) (.leaf [
  (119239,112056)]))))) (.node 9131 (.node 8938 (.node 8898 (.leaf [
  (31957270663,28644295680)]) (.leaf [
  (25879893269,23066534400)])) (.node 8957 (.leaf [
  (316163,302400)]) (.node 8973 (.leaf [
  (230159,218776)]) (.leaf [
  (9987641,9273600)])))) (.node 9258 (.node 9150 (.leaf [
  (42020819107,37804492800)]) (.node 9196 (.leaf [
  (612972181,559305600)]) (.leaf [
  (1984622620447,1746567567360)]))) (.node 9408 (.leaf [
  (895447243,823804800)]) (.node 9542 (.leaf [
  (3087281901919,2740304286720)]) (.leaf [
  (2943687394853,2609813606400)]))))))) (.node 10923 (.node 10257 (.node 10023 (.node 9759 (.node 9736 (.leaf [
  (937672663,862928640)]) (.leaf [
  (1064814719,981953280)])) (.node 9818 (.leaf [
  (21515509,20262528)]) (.node 9857 (.leaf [
  (13638319,12751200)]) (.leaf [
  (1001686247,922854240)])))) (.node 10148 (.node 10058 (.leaf [
  (509536541,464143680)]) (.node 10114 (.leaf [
  (4875439914439,4366418918400)]) (.leaf [
  (144666951465629,125642409984000)]))) (.node 10241 (.leaf [
  (46030487333,41513472000)]) (.node 10247 (.leaf [
  (19020162523,16877952000)]) (.leaf [
  (15420653,14439216)]))))) (.node 10559 (.node 10506 (.node 10329 (.leaf [
  (7850639,7257600)]) (.leaf [
  (225411296469701,197438072832000)])) (.node 10527 (.leaf [
  (663088079,606447072)]) (.node 10528 (.leaf [
  (182573,172800)]) (.leaf [
  (648316723,593049600)])))) (.node 10780 (.node 10619 (.leaf [
  (13430147,12536160)]) (.node 10717 (.leaf [
  (8072203,7470400)]) (.leaf [
  (1418617027423,1242476928000)]))) (.node 10883 (.leaf [
  (7273579,6723360)]) (.node 10908 (.leaf [
  (127642541374409,110757943296000)]) (.leaf [
  (36713336963,32952192000)])))))) (.node 11757 (.node 11165 (.node 11013 (.node 10928 (.leaf [
  (1748527964033,1538304768000)]) (.leaf [
  (7593241,7015680)])) (.node 11137 (.leaf [
  (7468134920742061,6357505945190400)]) (.node 11161 (.leaf [
  (8465969,7843920)]) (.leaf [
  (158629,149760)])))) (.node 11383 (.node 11243 (.leaf [
  (583197949,532490112)]) (.node 11352 (.leaf [
  (28141477151,25172259840)]) (.leaf [
  (33509078969,30033569280)]))) (.node 11583 (.leaf [
  (43482843689,39147204096)]) (.node 11749 (.leaf [
  (9424957,8743680)]) (.leaf [
  (14586503,13638240)]))))) (.node 11862 (.node 11820 (.node 11771 (.leaf [
  (6229991,5740800),
  (1998044877721,1762058188800)]) (.leaf [
  (75312828757,68554886400)])) (.node 11823 (.leaf [
  (33637671533,30113233920)]) (.node 11824 (.leaf [
  (2176664214731,1919536819200)]) (.leaf [
  (1354665161,1254718080)])))) (.node 12195 (.node 11865 (.leaf [
  (30625342739,27375667200)]) (.node 12084 (.leaf [
  (298216739,268934400)]) (.leaf [
  (7176571,6630624)]))) (.node 12274 (.leaf [
  (17978713,16885440)]) (.node 12282 (.leaf [
  (44070615161,39694717440)]) (.leaf [
  (502054799,456261120)])))))))))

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
  1119,
  6882]
def mask03 : Nat := 0x80000000000210000000000000000000000008000000800000004080000000000000000400200000080000100000000010200000004100000000000000200400000000080000000000010001000000010080000000000001000004020000100000200000080000000004000000000200000000401000000100400000000000000000000000000000001040000020000008000000000280080040400400100000020884000001000000000a000000800100400000400a0000009000000000000000000000410000000000000000000000000000100800000100080000001000000000804000020000860000000080000000000000000200050000000000000000000108000000000000800000000000000000010000200000080000000000000200000000000200000110002002000240000000400001040200200000010000000000000000400000400000000404000000020008000000800000200000000800400000000000800000010000010010400010000000000000200000180000010000000020000000008200000000000002100000000004000000000000000800004000002000100001000000000000400000000000000000000100100000000000000000000000000000000030100004142200006200000000000002000000100040008080000000002000100000000000000000400400008000000000000008a00002800001000100001000201008100040000200020000000008400000000000000000004000000000000ca8000000800010000000000000000000000000000000000000000000220001000000020020002000000400400000210180000040800040000000040040000000000000000000000001000000000800100000000000008000000000082000049000800000000000000000200000000800000020000020000000000010000000100000000000000000000000020000000001000000000000001000000010000000000404400000000020001000600008008000000000000000000000001004000000200841000100000000000000000000000020001000000001000000000040000010002000000440040040000810001008000000000000000080020000000000400000200000000000040800040100000000000204000000000000000000400000040000000000040000000000000000000000840008000000010000000000100800000000000020080000000000000000000000000000000020400000000020008000000004000080000100100000000000800000008400000000000000000000000000000000080000008000000002000000000402010001000000400000000000000000000010000004000014000010004000000000000010000000000000000002000800400000001000000000000004011409001400300001000004000400000000000000100002200400001100000000001000000000000000000020000000002000000800304802c00400000008000400000140000020110000001000000208000040000880000000400100000000000000000008100300000002000044000000000000200000002001000800020000000308000000000004000000400080000000021010000000102020000000903000001000200040004000004040000000000000000000004000000200000000000000002000401000200000000100000002000000000000000000000082000400000001000108001100000000000000000000800000040000080000000004004000000000000000200000000000401000000000200000008000000000000048000020000400000400001000000000000000010000000000000000000000000200000010000003000000000004011000020420000000200000000000000000000080000000400000000100200000004208080000000008001010800000000008000000000000000002008000001400000000000000020000000000020000000000000000008008420000000000000000000000000000001020000000100600000000608000020000000000000000000100001000031000004108000000010000000003103000001000000000000000001080000000001000000000000080001000
def tree03 : Tree := (.node 3649 (.node 2518 (.node 1893 (.node 1197 (.node 372 (.leaf [
  (135407,127512)]) (.leaf [
  (15128131,14148288)])) (.node 1863 (.leaf [
  (52445102891,47332454400)]) (.leaf [
  (1859298838109,1633785753600)]))) (.node 2240 (.node 1932 (.leaf [
  (112788733742753,97466990100480)]) (.leaf [
  (960178369,884083200)])) (.node 2264 (.leaf [
  (45058468681,40570675200)]) (.leaf [
  (77304637733797,66454765977600)])))) (.node 3057 (.node 2916 (.node 2766 (.leaf [
  (236009,224640)]) (.leaf [
  (81919839986561,70482327552000)])) (.node 3002 (.leaf [
  (657648751,601945344)]) (.leaf [
  (463187701,420940800)]))) (.node 3415 (.node 3222 (.leaf [
  (1458578070449,1277976268800)]) (.leaf [
  (1778266414657,1561970995200)])) (.node 3646 (.leaf [
  (298351,285120)]) (.leaf [
  (2334013435073,2059990732800)]))))) (.node 6013 (.node 4358 (.node 4010 (.node 3913 (.leaf [
  (3649,3520),
  (1170285119,1080414720)]) (.leaf [
  (6345037,5846400)])) (.node 4096 (.leaf [
  (23842175557,21217996800)]) (.leaf [
  (677951359,619829760)]))) (.node 4671 (.node 4394 (.leaf [
  (29471840539,26370938880)]) (.leaf [
  (23070847,21745152)])) (.node 5514 (.leaf [
  (764798297,701568000)]) (.leaf [
  (167807628251413,146200485150720)])))) (.node 8120 (.node 6270 (.node 6248 (.leaf [
  (52193846813,47128435200)]) (.leaf [
  (2005279148443,1765706342400)])) (.node 7362 (.leaf [
  (1153800563191,1006890393600)]) (.leaf [
  (363743,348480)]))) (.node 9670 (.node 8942 (.leaf [
  (5227881354037,4685912985600)]) (.leaf [
  (463906403,421948800)])) (.node 10305 (.leaf [
  (43372351577,39049274880)]) (.node 10702 (.leaf [
  (280663,267960)]) (.leaf [
  (195037,184800)])))))))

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

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done04 : Done [
  67,
  71,
  73,
  97] := empty _ (by decide +kernel)
end JuniperBack

namespace JuniperBack
open JuniperScope

def ks05 : List Nat := [
  4988,
  5013,
  8538]
def mask05 : Nat := 0x20086004204100140004000b440000000000010000000000200000200080000000000801040000082100800201204000002810800002200040000402000001880000000000000300008000001000002000040280100000400000001000000600040000002001088008000000010001000000008100000501100000100020090230000280000000040000000040020600001402000000402000000002000020200000851000000012001200500808000c0000404000a1006401000800400000000000000000000008000020040210100000000080040000080000008000100000000012120000400450000400200400000501800200a0040001080020000000000000000010001000000000000000004000801800000000024000000400000000000004100010000100020000040000040000080080200082000000100101000080082000400000800000004020004200000000405600008000200000000300000004000000000200002800000001000002000000000008000000400000c0000004000400002000400000805000000020004a010000001008001001000002002000000400008080002000000088000000000090000000004008000000008100000000000000040202400000000006400000000010000000010000080000003000001000001004001000100860000400204000000002000000000001008000002000000000000000020000220000040000080420000080020040002000000000040000080000000000000020000040080000000000010800000040010000002000000000080040100000000001000020000080008000180000000000020000008000000000000000010000800000204700020400200011000002100000000000000100440000804000020010800000002020000800000000000000220801000600000400000000000000088000000c0000400000080000040002428010009000004000000080000000880200200000100000000000800100000020040000008010100080002702401044800020800000000400400400008000200280020020100000000000008040001000040020000002000000280000000100000000015000600000008030000004000000000008000800000000001200000000000002000800000800400000002008000000000000280200000004000000010010011008000002009040040000008020080000000000000000000000000000010040040001010200000000000100000100080822000000400000000000000820000000080000000000100a02020000000000000102000002a120020220000020001000000c2000900080800080040000142200000012000001000000400000000000001000204108000a000001400040420000040000000020000000000000000000000000010000010000020000010000028010000040000402400000000000000008000040000010060010002000000080000000000000005000000000000030000000000001004008000000000200000c0000000030000000001000000200002200802018040020040000e0000020008080c000000600100000000000000000040200000000000080180400000000000000008000000000000000000102001400090000100001000000200004000200002000800000802000000000000000000010040000800000011000000000002000100000000000000001000000100004804000060008082000008800000000000004488000800008000000001008000000020900000000000000005008000010010080020040100004000040020410000010000110000000001800300a008004010000000004000010080400020400001020000000000008080000001000000004000000184001000010000204000411400010000000400000000020400000500000104060c800000000200000010200000200400258080005800000020000000000002000000000000410108000000600800004840850000000000200022000000002000000000000000002080000000000000802000400002000400000808000000000008008000000000001080000100002000030000800000080002000000010000010000000100010100804900000000000
def tree05 : Tree := (.node 6157 (.node 1944 (.node 1499 (.node 748 (.node 59 (.leaf [
  (47,46)]) (.node 571 (.leaf [
  (59,58)]) (.leaf [
  (22761833839,20253542400)]))) (.node 1190 (.node 791 (.leaf [
  (14022497,13115520)]) (.leaf [
  (7251301,6697600)])) (.node 1221 (.leaf [
  (727743481,665280000)]) (.leaf [
  (838258489,768384000)])))) (.node 1788 (.node 1507 (.leaf [
  (176040507205163,153222451200000)]) (.node 1619 (.leaf [
  (1648447967,1530144000)]) (.leaf [
  (8259827,7650720)]))) (.node 1862 (.node 1842 (.leaf [
  (847045691,776160000)]) (.leaf [
  (20659651,19404000)])) (.node 1900 (.leaf [
  (700462573,640320000)]) (.leaf [
  (2983737410257,2641766400000)]))))) (.node 3801 (.node 2305 (.node 2065 (.leaf [
  (40646619073,36481536000)]) (.node 2283 (.leaf [
  (1921036414823,1687795200000)]) (.leaf [
  (125173,117600)]))) (.node 3270 (.node 2850 (.leaf [
  (10841203,10090080)]) (.leaf [
  (48275876959,43589145600)])) (.node 3445 (.leaf [
  (511582051,465696000)]) (.leaf [
  (7819249,7233408)])))) (.node 4514 (.node 4331 (.leaf [
  (24721662211,22034073600)]) (.node 4336 (.leaf [
  (4331,4200)]) (.leaf [
  (45500260327,40924800000)]))) (.node 5705 (.node 5120 (.leaf [
  (8299589,7683840)]) (.leaf [
  (94227301277,85992192000)])) (.node 5904 (.leaf [
  (104017,97440)]) (.leaf [
  (100555325987,91808640000)])))))) (.node 9663 (.node 7217 (.node 6434 (.node 6183 (.leaf [
  (732381401,669760000)]) (.node 6332 (.leaf [
  (369364367,334414080)]) (.leaf [
  (30119890639,26893440000)]))) (.node 6774 (.node 6702 (.leaf [
  (166122732151351,144466882560000)]) (.leaf [
  (38250686657,34396876800)])) (.node 7089 (.leaf [
  (34203943607,30602880000)]) (.leaf [
  (277447,264000),
  (88981116857,81031104000)])))) (.node 8851 (.node 7990 (.leaf [
  (908950813,834624000)]) (.node 8037 (.leaf [
  (73005921607,66306240000)]) (.leaf [
  (4093965283841,3648153600000)]))) (.node 9165 (.node 9127 (.leaf [
  (222541773259357,194474649600000)]) (.leaf [
  (82861,77280)])) (.node 9231 (.leaf [
  (1235471491,1140480000)]) (.leaf [
  (107543,100800)]))))) (.node 11137 (.node 10460 (.node 10110 (.leaf [
  (132553,124800),
  (42511593143,38305612800)]) (.node 10457 (.leaf [
  (243601,231840)]) (.leaf [
  (256237,243600)]))) (.node 10628 (.node 10527 (.leaf [
  (10459463343189779,8945833881600000)]) (.leaf [
  (182573,172800)])) (.node 10824 (.leaf [
  (16342709,15288000)]) (.leaf [
  (318049,303600)])))) (.node 11957 (.node 11695 (.node 11138 (.leaf [
  (8465969,7843920)]) (.leaf [
  (15630457,14616000)])) (.node 11810 (.leaf [
  (691120477,631488000),
  (221651962090787,193826400768000)]) (.leaf [
  (40873115209,36691200000)]))) (.node 11992 (.node 11963 (.leaf [
  (925840639,850080000)]) (.leaf [
  (1636931341,1520064000)])) (.node 12182 (.leaf [
  (171749,162400)]) (.leaf [
  (1406377631,1302912000)])))))))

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
  4988]
def mask06 : Nat := 0x2004204100100004020004000000000000000000000080000000000000000000000104000000000004000000080000200000000000000000000200000108010000000000030000c0000000000020000400000000800010000010008040000400000020000890000000000000010000000004000804011000000420200100200000000000000000000000400002000010000004000020400000020000200002008400000000000002001000000000004040400000000400000400000100000001000000000000400020040010100000000088000000000000008000100000000010000010000400100400a0000000050004020000040001080000000000000004200000101000000000800000000000800000000000000000000000080000000004100000000100000000040000000000000080400000000000110001000001002000420400000000000030004000000000004680008000000000000200000004000000000004000810008000000002002000000000000000000820000008000000000000004000000010000000200040000400000000001001000000002000000400000000002000000000000000000090008000004000000000008000000208480010044000480000080000000000008000000800000000000000000000001000000084003000000860000000000000000800000400000000000000000008000000000020400000200080000000002400000000020040100000000000000000080100000000000020000000000000000000010000000400010000000200000000000000000000000001100000000080008000100000000204000000000200000000000000010000000800200000020000000800100002010000000000000100440000000000020000800800000020001001000000000000000000000000000400000000000000088000000000004002000020000410010200000000018040000020800000000000000000001100000000008001000000200400010000000000010020020000000000008000000000000004000000002000104000200000000000000000000000000000000800020000021800001100000000000154002000200000a0000000108008000000000801400010001000000000000000002100100804280000020000000000000000400200000000000000000010001000000002008040040000000000080000000000000000000000000000000000802000000000000000000000000000000000000002000040000000000000000000100000000000100080020000000000000100000000010002002000000000000010082000800000800080000000002000000002000000080000000000000000001000004100000000000008000000000000000000002000000000000000000000000001000080000000000001000002000000200002240000000000004000000000084000001010001040000000000000000000100300500000000000002000000000800800400804000000000000000000000000020000000080000000082a00000010000000040200c000002020008000008004000000000000000004000002040000000000001004020004000001080000100000000000000001000004000100200000000000802000040000000100200000000000000000000000000000000408900400000100000000800020000000000000000000000000400000040060800000080801002008000000000000004000c088000000000000400000000002030000000000010000100800000001000000004000000000000000001000000000200000000020004022002080000000800040040000000000020040000000000800000080000800000000200000000000010040080000040002000000000010002000000000220400004010001000000040028000000000200000000200000200400040080004000010000000080000002000000000000080020000000c00800000800840000000008000022040000002002000000000020000000400000000000000003000000002400000010000000000000008000000000000020000100000000000000000000000002200000000004004000010000002000c02800000000004
def tree06 : Tree := (.node 4677 (.node 2251 (.node 1285 (.node 73 (.node 59 (.leaf [
  (47,46)]) (.leaf [
  (59,58)])) (.node 711 (.leaf [
  (73,72)]) (.node 791 (.leaf [
  (12068509,11254320)]) (.leaf [
  (7251301,6697600)])))) (.node 1679 (.node 1519 (.leaf [
  (24308927,22913280)]) (.node 1601 (.leaf [
  (102546520561,93644812800)]) (.leaf [
  (402441773,364815360)]))) (.node 1757 (.leaf [
  (804660821,739569600)]) (.node 2163 (.leaf [
  (896558041,822939264)]) (.leaf [
  (12028272675473563,10314935414784000)]))))) (.node 3270 (.node 2283 (.node 2272 (.leaf [
  (8437743518615783,7189197410304000)]) (.leaf [
  (14318957,13366080)])) (.node 2291 (.leaf [
  (125173,117600)]) (.node 2850 (.leaf [
  (2660333339987,2353606295040)]) (.leaf [
  (48275876959,43589145600)])))) (.node 3812 (.node 3433 (.leaf [
  (511582051,465696000)]) (.node 3689 (.leaf [
  (17948604071,15913497600)]) (.leaf [
  (446093,428400)]))) (.node 3965 (.leaf [
  (1278072101,1180738944)]) (.node 4283 (.leaf [
  (8999513,8346240)]) (.leaf [
  (4585692975781,4093228339200)])))))) (.node 10283 (.node 7519 (.node 5412 (.node 4815 (.leaf [
  (215527569861707,188288503603200)]) (.leaf [
  (176861,167440)])) (.node 7000 (.leaf [
  (67737821353,61398425088)]) (.node 7465 (.leaf [
  (850762181,780373440)]) (.leaf [
  (450497627,409248000)])))) (.node 8675 (.node 8349 (.leaf [
  (7519,7344)]) (.node 8627 (.leaf [
  (990231391,910435680)]) (.leaf [
  (61868217209,56038245120)]))) (.node 8957 (.leaf [
  (229877,218592)]) (.node 9674 (.leaf [
  (14092151,13137600)]) (.leaf [
  (57411723007,51819264000)]))))) (.node 11069 (.node 10527 (.node 10412 (.leaf [
  (86522508977,78715929600)]) (.leaf [
  (145591,137280),
  (46693061321,42136174080)])) (.node 10661 (.leaf [
  (182573,172800)]) (.node 11013 (.leaf [
  (39334174879,35286451200)]) (.leaf [
  (883835893,810777600)])))) (.node 11330 (.node 11137 (.leaf [
  (68443178743,62018611200)]) (.node 11158 (.leaf [
  (8465969,7843920)]) (.leaf [
  (844818463,775232640)]))) (.node 11992 (.leaf [
  (77962398161,70844336640)]) (.node 12232 (.leaf [
  (171749,162400)]) (.leaf [
  (21579427,20303712)])))))))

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

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done07 : Done [
  67,
  71,
  73,
  107] := empty _ (by decide +kernel)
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
  1705]
def mask09 : Nat := 0x8000000000000000000000000000000000000000000000000000020000000000800000000000000000840000000000020000002000000200000400001400080000000200000000000001000000000000000200000000001000020000000000000200020000000000000000000010008000000000100200000800200800000000000000000204000100000000000000000004000000000000000000080000000000001004000000000000000002000000000400000000200200000000000000000010000000000000000004000000000000100000000000000000000000000008500000001400400000000200000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000040000000000000000000000400000000000000000000000000000000000000000000400000000000000002000100000000000000040000000000000000800000000000000000000000008000000000800000000040000004000000000000000400000000000000000000000000000000000000000000000000400000008200000000000050000000000000000000000000000000000002000040000000000000000000000000000800600000000000000000000000000000004000004000000000000000000000000000000000000000000000000000020000440000000000000000010000000000000000100000020000000000100000000000000000000000000000000808000000000000000000000000000000400000000000000000000000000000000000000000000000000000000062000000002000000000040000000000000000000000000100000002000002000000000000000008200002000000000000020040000000000000000080000000010004001080000020000000000008000000080200000000000000400000000000010000000000000000800000000000012000000020000000000000000000000008000000000000000000000000000000000000010040800000000000000000000004000000000000000000000008200020880080000020000000000000000000000000000000000000082000000002200000004000000000000000000000000000000000000000000000020008000000000000000000004000000000000000000000000000000000000000000000000000020000000000000000000000000000000020000000000000000000000030002000001100400000000000000010000000001000000404800000000000000000400000000000040004000000000000000000000000002000020000000000000000000000000000000000400000000000000000000000400000000400000000000000000000000000140000000000000800005000000008001000800000000008000000000000000000800000000100000000000000000000000000000000000100000000000000000000000004000000000000000000000000000800002000010001000000200080002000000000000000000020002000000000001000000800000000000280000800000000000000000000000000020000000000080000001040000000000000000000000000000000000020000000000000000000000000000000000100008000200000000000000000000000100000080000200000000000000000402400000000008008040000000000000000010080000000000008000000000000000000000000000000000000000000000000000000000020000000000000000100000000040000000000010004000000000000000000000000000000000000200080040000000000000000000000000000000030000000500000000000000040a00000000001000000000000000000000000200000000000000000000000000000000000000040080000000000000000000000000220000000000000000000000000000000000000000500000800001000000000000000000000000000000000002020008000000000000000000000000000000000000000000000400000000000000000000010000000000100000000000000008000000800200040200008000000200008
def tree09 : Tree := (.node 4894 (.node 2139 (.node 897 (.leaf [
  (116779346363821,101126817792000)]) (.node 1390 (.leaf [
  (344989,329280)]) (.leaf [
  (1525042867213,1336733798400)]))) (.node 2274 (.leaf [
  (1545657358237,1355429376000)]) (.node 2283 (.leaf [
  (14589317,13601280),
  (4678997144827,4174722478080)]) (.leaf [
  (125173,117600)])))) (.node 9231 (.node 5489 (.leaf [
  (19114289,17928960)]) (.node 5935 (.leaf [
  (126864513869,116237721600)]) (.leaf [
  (11262659,10483200)]))) (.node 10354 (.leaf [
  (107543,100800)]) (.node 11757 (.leaf [
  (75088147553,68098867200)]) (.leaf [
  (6229991,5740800),
  (1998044877721,1762058188800)])))))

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
  1212,
  6701,
  11800,
  11878]
def mask10 : Nat := 0xc0000020000000045002005002000002000000000000040000000880080052080001004000000812027000000084040001000000042000005040000008018021020400000000002000000400000044000000000000020400144080002000028000020000000004002004400000000084002000011000042001000000000124000000000800000000000002080061002020000012100800020100000048080000040200800004880401000000088000018000022004001020002008104020000000821200000000500000000400000080100100014201088402440224100000000000002000100020004000000a09001000000002000060042040002008480c002020050000a00200000000100001400200040001080800200000000080000000040000000300001600000010028000200000023000000200210000000000000840800000009000000000288000202200001020201102018480c00440000200040000410800001000480000040800001500000020100000000009010081800000010021800008000000000000401000000006400002020002402001000003001180000000020000801420008002000000000008080001100040008004000020000010000000010200088410001010000040000400000000002100861060000000020810010000000040000000000002000840048002802220000200000800001008000808000000540000200410000000000000203142800002000000800180031400800400001200000000800000410000004000000000000000000018800000000488000200000100001000100000040020000080000800010000011048000000200200000041a04004000000008000000002611400110400020008040081000b08030000000400201040000000080401000028040000000108800080000002000089000880101040000080800000001010000000000100400000002022004240c00000400000009010002010000008000000080040001000000010000200000048280020000400a00000511100000000008100000040040000008400000020000000020000000480020004020002104000020100040001c08000004002000000000104000800482000400004000020000400800004108000000000000300000000000800200010050000000004010001400010000020128000000000020008000000400000000000100900040000000000100000000890000020002040d2402800010040800400100000000000440008000080001400400200740080000000010000800001000000000000020000204c2821020020008002188000008000000224000440010000000010000000000000100001004000000010100a401400410001000040000000080020800080000080000040008020004000000000000004100040000000001000410000000000000600000000000021008020000000108800000008000110000000040000110000004800021208800c400000c001000000000048000000000000039480020104000000020000001180208300000400000011000004028000000000040044000100080000010000400010008000000000801001000400000200800804440000000008010000000004000200009000808400008803000000018000200080111c0000010a00000000000200001008008100800000000400000800000c0080014002a000002000100400000004080800604000a10004108200000280000180414000214020000000000800405000410086864014806008000200009000200202840030040000001800000000000002000005002000080010d20080000800000002001000000000020000410000000101000000000320400090000000443040090000808100000c8000102000400000000008804004041040000080000000100010800000006000008c000000000000000040000001400008000000000000000000080000000004000000200880000000000100200000040000002000104000080800200400000000140040a1080100029200004000000080000000020000000042c00000b820000024004100010010040020001008000c10000500000002000000800100000000001040120000000000000
def tree10 : Tree := (.node 5981 (.node 3371 (.node 1902 (.node 523 (.node 389 (.node 314 (.leaf [
  (171956472963749,149723871897600),
  (53,52)]) (.leaf [
  (43500246133,39112819200)])) (.node 520 (.leaf [
  (448696357,407883840)]) (.leaf [
  (2421922154419,2138912455680)]))) (.node 815 (.node 561 (.leaf [
  (2353117087987,2075988096000)]) (.leaf [
  (600662303,549394560)])) (.node 1505 (.leaf [
  (222017,211120)]) (.leaf [
  (11897257,11088000)])))) (.node 2696 (.node 2204 (.node 1912 (.leaf [
  (501257923,456019200)]) (.leaf [
  (10336961,9609600),
  (64825472321,58761331200)])) (.node 2327 (.leaf [
  (67779453277,61463001600)]) (.leaf [
  (1981739061173,1745033472000)]))) (.node 2748 (.node 2747 (.leaf [
  (702675427,643201440)]) (.leaf [
  (2747,2640)])) (.node 3067 (.leaf [
  (13852451,12945504)]) (.node 3183 (.leaf [
  (21505826801,19112271360)]) (.leaf [
  (8752951,8114400)])))))) (.node 4897 (.node 3840 (.node 3742 (.node 3551 (.leaf [
  (23559122381,20976883200)]) (.leaf [
  (3551,3432)])) (.node 3799 (.leaf [
  (5054521,4636800)]) (.leaf [
  (200423,190008)]))) (.node 4257 (.node 4066 (.leaf [
  (139019,131040)]) (.leaf [
  (3938542720771,3513927605760)])) (.node 4562 (.leaf [
  (197120834860883,172182452682240)]) (.node 4713 (.leaf [
  (1833822011059,1615220006400)]) (.leaf [
  (631216909,576663360)]))))) (.node 5276 (.node 5067 (.node 4934 (.leaf [
  (4897,4756)]) (.leaf [
  (338652907,306028800)])) (.node 5262 (.leaf [
  (2455456591079,2172192422400)]) (.leaf [
  (177785505945571,154886764032000)]))) (.node 5548 (.node 5432 (.leaf [
  (3185634304019,2827298073600)]) (.leaf [
  (8890379,8238048)])) (.node 5723 (.leaf [
  (2939015088481,2608429824000)]) (.node 5893 (.leaf [
  (10697153,9945936)]) (.leaf [
  (5893,5740)]))))))) (.node 10217 (.node 8253 (.node 7133 (.node 6650 (.node 6635 (.leaf [
  (17112269,16061760)]) (.leaf [
  (11238781,10455984)])) (.node 6859 (.leaf [
  (36334978973,32622670080)]) (.leaf [
  (75452598931,68554886400)]))) (.node 7810 (.node 7696 (.leaf [
  (375803,360360)]) (.leaf [
  (241187,229320)])) (.node 8025 (.leaf [
  (167567,158400)]) (.node 8122 (.leaf [
  (24632669497,21941337600)]) (.leaf [
  (241613,229600)]))))) (.node 8878 (.node 8466 (.node 8267 (.leaf [
  (20186791,19000800)]) (.leaf [
  (47245683217,42551308800)])) (.node 8859 (.leaf [
  (32716091491,29276755200)]) (.leaf [
  (44174515241,39783744000)]))) (.node 9498 (.node 9013 (.leaf [
  (26224870057,23408985600)]) (.leaf [
  (52336033543,47279232000)])) (.node 9627 (.leaf [
  (487329793,443741760)]) (.node 9932 (.leaf [
  (255407,243360)]) (.leaf [
  (603707057,551315520)])))))) (.node 11015 (.node 10596 (.node 10305 (.node 10247 (.leaf [
  (16551211,15526368)]) (.leaf [
  (15420653,14439216)])) (.node 10559 (.leaf [
  (280663,267960)]) (.leaf [
  (13430147,12536160)]))) (.node 10646 (.node 10619 (.leaf [
  (1945545199417,1714111027200)]) (.leaf [
  (8072203,7470400)])) (.node 10717 (.leaf [
  (36148091857,32407764480)]) (.node 10816 (.leaf [
  (1418617027423,1242476928000)]) (.leaf [
  (327549533,295827840),
  (1035641713,954676800)]))))) (.node 11757 (.node 11555 (.node 11321 (.leaf [
  (50285296381,45449913600)]) (.leaf [
  (391415971,354681600)])) (.node 11568 (.leaf [
  (28350808289,25316928000)]) (.leaf [
  (21163279427,18806860800)]))) (.node 12029 (.node 11910 (.leaf [
  (6229991,5740800)]) (.leaf [
  (171667,162240)])) (.node 12032 (.leaf [
  (20018521,18804240)]) (.node 12059 (.leaf [
  (996342707,917953920)]) (.leaf [
  (86494442677,78838119360)]))))))))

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
  11458]
def mask11 : Nat := 0x800000000000000000022000000000000000000000008000000000000000088000004000040000002000000000000004001000000000000000002100100000000000000000200000800000000000000000002000000000000000000000000000000000002000000000000008000000200008000000000000000000002000000000000001000001000010000000000000000080000000000000000000000000000000000000000000000000000000080000000000000000020000000000000000000000000000000004000000000000000100000000000000000000000000000000000000020000000020000008000000000000000000000000000000000000000000000080000000080010000000000000000100000000000000000000000000000000000000000000000000108000100000080000000000000300000480000008000800000000000001000000000000000080004000000000000000000000000000000000008000000010000000000000100000000000010000020000000000000000800000000004000000000000000000000000000800000000000000000000100000000000000000000000000000000002000200000000000000000000000800000000800000000000000000000000000010000000802000000000000000000000000000000000000300080080000000000000000000000000000000100000000002080000000000200000000000000020000000000000000000100000000000800000020000000000000000000200000000000000000000000004000000400000000000002000000000000400024000000000000000000000008040000000000408008000000000000000000000020000000000000000000000000000002010000000000000000004000040000000008000000000000000000200000000000100000802000000000000000000000000000000000000000000800200000000000000020000000000000000a000200000000000000040000000001000000000000000000000000000000040000000000000000000d22000000000000020000080014400400000801404000002084000000000000120000000000000000000000100000000000000000240000000000000000000020000000000000000000080000000000000011000000000000000000000000000000000000000000000001000000000000000000000008002000000002000004020000010000000000000401000000000000200000800000000000000000024000004004000000000000000000000004000000000808000000000000000000008000020000000000000008000000000000000000800000000000000000000000000000000000000000000000000000000000004000020000040000000000000000080008040000010000000004000002000000000000040000000002000000000000000000008004000000000020000000000008000000000000000000080800000000200000001000004000100010000000000001000000000000000000000004000000000000000000400000000000000804000000400000000000000000000000000000000008000000000000000000000000020800000000000000000180000100802000004000000000800000000040000000000000010000480000000000000000000000000000000000200000000000000000000000000000000000000000000000100020000080000000000000000000000400020000000000000000000000400000002000000000000000080000000000000200000000000000000000000000000002000010000000000000000000000000010000000000000210000002004000040040000000040000000200000000100000000000000000040000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0000100000000000000000004100000000000000000000000000000000000000200000008000100000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000001000001080200000001000000000000000000000
def tree11 : Tree := (.node 7805 (.node 5547 (.node 5088 (.node 4198 (.leaf [
  (641278909,585446400)]) (.leaf [
  (8495897,7862400)])) (.node 5145 (.leaf [
  (167874787218161,146072070144000)]) (.node 5195 (.leaf [
  (3863830554317,3443127367680)]) (.leaf [
  (711022157,650821248)])))) (.node 7362 (.node 6018 (.leaf [
  (423373,406560)]) (.leaf [
  (23256016843,20707948800)])) (.node 7622 (.leaf [
  (363743,348480)]) (.node 7725 (.leaf [
  (18133897,17035200)]) (.leaf [
  (351817,336864)]))))) (.node 9667 (.node 8615 (.node 8025 (.leaf [
  (42366900599,38091356160)]) (.leaf [
  (24632669497,21941337600)])) (.node 9062 (.leaf [
  (63033681379,57137034240)]) (.node 9248 (.leaf [
  (193397,183040)]) (.leaf [
  (1650388856299,1448128281600)])))) (.node 9751 (.node 9670 (.leaf [
  (34309472143,30766095360)]) (.node 9693 (.leaf [
  (43372351577,39049274880)]) (.leaf [
  (13773373,12862080)]))) (.node 11737 (.leaf [
  (63568204859,57686428800)]) (.node 11910 (.leaf [
  (37202722639,33441408000)]) (.leaf [
  (171667,162240)]))))))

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

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done13 : Done [
  67,
  71,
  79,
  101] := empty _ (by decide +kernel)
end JuniperBack

namespace JuniperBack
open JuniperScope

def ks14 : List Nat := [
  7134]
def mask14 : Nat := 0x100000040000000102000000000000000000000000000200000000008000000000000000000000000040000000000020000000000800800000000000000800000100000000000000000000000000000000000000000040000000000000202200000000000000010000000000000000400000000040400000000042000000000000000000000004001000090000000000000000000040000000000000000000000014000400000000000000000000000000100000001100000000000000000000000000000010100000000000000000000000000002000000000000000004000000080000020000000010000000000000000000000000000000000200000200100000000000000800000000001000000000000000000000004000000000000000008000000000000000000000000000001000010000000002020000000000040000000000000000000002000000048000000000100000004020000000020001000000000020000000000000000100000000000000000000000502000000000000000000002000000000000000000000100000001000000000000000400000000040000000000010000000000000020000000000000040000000200000000000800000000000000000000400100000000000000000000000000000000000000000000000200000000000000000000100410000001000020000000000000000000000000000100000000000000000000080000000800010020000008000000000000200000002000000000000800001080000000000000000000000000020004000000010000400200000000000000000000000000000000000000000840000000000040008000000000000000000000000000000000000000000000400000020000000001010000000000404000000000000000000020008002000800000020000000000000000000000000100000000000000000400000000000000000040000000000020000008000000000400000000000000000000000000000000000080000020000000000000000040008000200000000000000000000000000004000000000000000000000000000000000802000000000000001200000000000000000000000000000000000005000000000020040000000000000000000800040000000040020004000000000000000000000000800000008000000000000000000000000100000000000000000000000000000000200000004004000000000200000000000000040000200000000002000000041000080000100100000000010000000000800100000000000000000000000000000000000000004000000000000040000000001800000800000000000000000000000000000000000000000000000000040000a0004002000000000000010000002000000000000000000000000000000000000001208000000000000000000000000100000000000000000010000800000000000000000000020000000000000000000000000000000000000000000100000000000000000000000000040002000002000080000000000000020000000000000000000040000000400020000000800000000000010000000000000000000000000000000000002000000000000000000000100000000000000000000000200000000000000000000000000000000100000000010000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000200000000000000a020000000000000000000000000000008000000008000000000600008080000000000000000000000000000000000000000000000000000010000002000800200000000000000000001000000000100000040020000000000000000000000000000000800000000000000000000000000000000000000000000000000040000000000000000000000000000000a10000000000200000000000000000000001000000000100010040000000000000030000800002000000000100000100000000000000000000000000010000040000000108000000000000000000040000000001200040000100000000000000000000000000000000000000000040000000000000000000000000010000000
def tree14 : Tree := (.node 6630 (.node 3359 (.node 2501 (.node 876 (.leaf [
  (29636067187,26522496000)]) (.node 1146 (.leaf [
  (1511781367,1400956128)]) (.leaf [
  (431261,413712)]))) (.node 2844 (.leaf [
  (2501,2400)]) (.node 3135 (.leaf [
  (65683515811,59434502400)]) (.leaf [
  (420961,403920)])))) (.node 5312 (.node 3377 (.leaf [
  (322873,308880)]) (.node 5097 (.leaf [
  (249157,236640)]) (.leaf [
  (45559924183,40989312000)]))) (.node 6255 (.leaf [
  (6260413,5765760)]) (.node 6341 (.leaf [
  (1318788001,1218222720)]) (.leaf [
  (96807980209,88216128000),
  (252121,240240)]))))) (.node 10537 (.node 8288 (.node 7133 (.leaf [
  (387589,371280)]) (.node 7347 (.leaf [
  (375803,360360)]) (.leaf [
  (4146098834117,3692727118080)]))) (.node 8801 (.leaf [
  (39706467761,35660701440)]) (.node 9133 (.leaf [
  (41128637377,36890380800),
  (107113,100464)]) (.leaf [
  (50693436767,45673804800)])))) (.node 11807 (.node 10652 (.leaf [
  (12225803,11400480)]) (.node 11148 (.leaf [
  (30454475273,27269948160)]) (.leaf [
  (1220517761,1127206080)]))) (.node 11910 (.leaf [
  (7385207,6820800)]) (.node 12169 (.leaf [
  (171667,162240)]) (.leaf [
  (13652959,12729600)]))))))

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

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done15 : Done [
  67,
  71,
  83,
  89] := empty _ (by decide +kernel)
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
  2821,
  6701,
  9906]
def mask17 : Nat := 0x80000004000000001000001000080000200000020800040000000800000000080048010000200800000000000200000001004000000000004000000000000000000200080000000000000000000000000400000002000000180100002200001002020000000014003044000100001080000000004000000001000200040000800040000800400002040400800040000030000000100000020000000040001000020080000000800001000000088800008104000004001004000000200021008010800000200000000084000000000000100000014000000000002200000000000000000200000000204200000a08004000000002000068042004000000001002200c00000000001000100000000000000000000100100028000000088000010000200000010000010000000000800020000002080000100020020000000000084400080a1000002000000010000000400000a000200000020080000000800020000080080000200040800000000000042000000004000000000801008000001010000100000000000000000008000000000000040000004000000000200280000000000400000200102000200090000000400000000000000800804010200000000100040000000008160000001000024000c400004010004000800040000803000040010000000000000600060800000800400000002010002200000082a000000008080000001400000080000000008000002000402000080000000000000a04800204000001000000048000000000000080400000000000088800080002000000880020003000000000002000014400000000000c0800010000001000000001000000000041200000080021000000000000001000140400022004040000000208000000000400000040080000004001000022050000088340800000080004a00200080800000048000000000000068010008000300000800000400002000000403080000000009800000000000000000000080000001001004000000000000800200022200000000000001000000000000040040000000000008000000000010020010000000400000000000002000000000100040001a00080000900000401000004000810400087000000000000000800010002000000000204008000000020000000300104040000048000020002000000100000020080000000123220000800000200200800020900000000000000000000000010000024100000000010000800400004200000000010000000000800001020014002806001000000000108000200000000000000000008000048282000022000000020000000800000002400080000080100000020100000004001000008000004000a0002000400000001080000000800000020000000000080000000000030000080000000000001101040000000005000400000100000000080100000020005412000040080000000840008000108000000000010100004010004020000001441000000000400004000000084000800000304040000000a00008020000020000080000004000000000000400000a2000000000000000100000000010020400410008000000000000000200000020000900044040000400000010008002000088200000000000000200002008010014000000000001000100108008001800020022000000000040402000004001000200408000001000020000080000080000000000802004044001000001082800002800000000100200040a0000100000800400000010006820c0610000c000300020000240011800100000000000000080000000000010001000000080010420280200800100000000000000000000008000000040001000000000000400000800004003048210408000000000000420000002000008000080040080400000000000000000010000104008000000200002008000000000000000000000000000000040000000180001010000004000000000880000002010102003200000000001004000000000000010000000004000040a000004002204000208000000000110082000200100080000480000000140000000002000002010010080004000001a8000000840000800000000002008000080000001008020
def tree17 : Tree := (.node 6345 (.node 3290 (.node 2605 (.node 1950 (.node 561 (.leaf [
  (530971267,484081920)]) (.node 1071 (.leaf [
  (600662303,549394560)]) (.leaf [
  (678599651,621054720)]))) (.node 2379 (.node 2264 (.leaf [
  (839623297,770964480)]) (.leaf [
  (77304637733797,66454765977600)])) (.node 2518 (.leaf [
  (653678867,597484800)]) (.leaf [
  (236009,224640)])))) (.node 2801 (.node 2680 (.leaf [
  (549542107,501621120)]) (.node 2748 (.leaf [
  (516177547,470171520)]) (.leaf [
  (13852451,12945504)]))) (.node 2916 (.node 2867 (.leaf [
  (57075058979,51603132672)]) (.leaf [
  (2867,2760)])) (.node 3261 (.leaf [
  (657648751,601945344)]) (.leaf [
  (3174806992531,2820543897600)]))))) (.node 4358 (.node 3799 (.node 3371 (.leaf [
  (64566274111,58565460096)]) (.node 3445 (.leaf [
  (23559122381,20976883200)]) (.leaf [
  (7819249,7233408)]))) (.node 3884 (.node 3819 (.leaf [
  (200423,190008)]) (.leaf [
  (102131,95680)])) (.node 4066 (.leaf [
  (294239411,265224960)]) (.leaf [
  (3938542720771,3513927605760)])))) (.node 5456 (.node 4897 (.node 4619 (.leaf [
  (29471840539,26370938880)]) (.leaf [
  (3329675626313,2961571092480)])) (.node 4944 (.leaf [
  (4897,4756)]) (.leaf [
  (13363087,12486240)]))) (.node 5923 (.node 5661 (.leaf [
  (647967559,592824960)]) (.leaf [
  (14039699,13126560)])) (.node 6234 (.leaf [
  (1058967640189,922982860800)]) (.leaf [
  (776806213,712258560)])))))) (.node 9657 (.node 8197 (.node 7182 (.node 6729 (.leaf [
  (128228310048193,111035706163200)]) (.node 6871 (.leaf [
  (399977,383760)]) (.leaf [
  (882135869,810501120)]))) (.node 7711 (.node 7695 (.leaf [
  (9359111,8686080)]) (.leaf [
  (351787,336960)])) (.node 8195 (.leaf [
  (36445519589,32723937792)]) (.leaf [
  (764433151,700876800)])))) (.node 8483 (.node 8248 (.node 8233 (.leaf [
  (22497067,21183552)]) (.leaf [
  (14656721,13697280)])) (.node 8349 (.leaf [
  (346939007,313447680)]) (.leaf [
  (51217021117,46257868800)]))) (.node 8873 (.node 8810 (.leaf [
  (1507303489,1398114432)]) (.leaf [
  (31957270663,28644295680)])) (.node 9200 (.leaf [
  (49696651139,44872289280)]) (.leaf [
  (12531691,11681280)]))))) (.node 10777 (.node 10215 (.node 9710 (.leaf [
  (38290862353,34402088448)]) (.node 9932 (.leaf [
  (9804043,9092160)]) (.leaf [
  (603707057,551315520)]))) (.node 10405 (.node 10362 (.leaf [
  (1461024847,1356030720)]) (.leaf [
  (32016578929,28644295680)])) (.node 10756 (.leaf [
  (15175031,14208480)]) (.leaf [
  (1090868419,1005758208)])))) (.node 11568 (.node 10895 (.node 10816 (.leaf [
  (8981747,8324160)]) (.leaf [
  (327549533,295827840)])) (.node 11008 (.leaf [
  (982000307,904020480)]) (.leaf [
  (911547583,838131840)]))) (.node 11749 (.node 11597 (.leaf [
  (21163279427,18806860800)]) (.leaf [
  (2527721447659,2236135749120)])) (.node 12010 (.leaf [
  (14586503,13638240)]) (.leaf [
  (1782796591249,1565888163840)])))))))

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

def ks18 : List Nat := [
  10223]
def mask18 : Nat := 0x400010000010000000000000008000000080004000410000010000000100000000200000000000000000108000000000000000000000000400000004000000000000000000000000000000010800000000000000000000000000000000000200400000000000000400000000000000000000000040018000000000000000800000000000008000000000000000004000000000000000000000020000000000000000001000002000000000000200000000000000080000000000000000000000040000000000000000000000081000000000100000000000000000000000000000800000000010000000000000000004000880000000008000810000000d2000000000000001000000000000000200000000040010000800000000000000000000000000000000040000000000000000000000000000200000000000000000000000000001000000000000000800000000000000000000001020000000000000000100000000000020000000000000000000000000008000000000000000002000000000000000000000000000080000080000000000000400000000000000000000000000000000000000000008000000000000000000004000004000000000000011000020200800000000000200002000800000000000000000040000000000000004000000000000000000000004000000000000000000000000020000000000000100000100000000000000000000000000000000000200000000000000800000001000000000000200000000000000000000000000000000000000000040000000400040000000000000000000002000000080000020000000000000000000040000000000000000c001000000000000000000000000000010000000000080002100000000000000000000000000000000000400000000004000000000000000000000000000000000008000080000000080002000040000000000040000000010000000000020000000000000000000000000000002000000008000000000440000000000000008000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000800040000008000000000000000000000000000000030000400000081000000000000000004002000000000200800000000000000000000000000000000100000000000100000000002000000000000000000000002021000000000000000001000000000000000000000000080000080000000000100000000000800000000000000000000200000000000000108200000100000200000000420000010000000000040000000000000000000000000000040000000000010000000000000000000000000400000220000000000000030000000010080000000000000000000000000000000000000000000000000000400100000000000000000004000000000000000020000000000000008000000000000002000000000000000000000000020000000100000022010000000000020000000000000004000000000000200000000000000000000000000100000000000000000000000100000000000001100000002000090000000000000000000000000000000200000000000000000000000000000000000010000000000000000000000000000000000000010000080000000000200002000000000000000000004000010000000000000000010000040000000000000000000000000440000080000000000210020000000000001400000000000000000100000000000000000000040000000000000000001000000000010000000010000000000000000000000000800000000001000000000000000000000000000020000000000000000000000000000044000000000000000000000000000000000004000000001000000000000100d00000010000000000080000001801000000000040000000000000000000000000000000000000900200000000000004000000400000000000400000000000020000000000000000000000000000000000000000800400000800000000000000000000000000008100000100010000000000010000000100010000000100000000000000004000000000
def tree18 : Tree := (.node 5184 (.node 3072 (.node 2392 (.node 2298 (.leaf [
  (26187307579,23339796480)]) (.leaf [
  (18644711,17521920)])) (.node 3037 (.leaf [
  (781029787,716601600)]) (.leaf [
  (33449997431,29996942976)]))) (.node 4277 (.node 4216 (.leaf [
  (23911115909,21299604480)]) (.leaf [
  (39033911297,35009694720)])) (.node 5011 (.leaf [
  (6935273,6403200)]) (.leaf [
  (652526333,596756160)])))) (.node 6702 (.node 5705 (.node 5293 (.leaf [
  (435299,418176)]) (.leaf [
  (5293,5148)])) (.node 6616 (.leaf [
  (104017,97440)]) (.leaf [
  (172603654463743,150245557862400)]))) (.node 8470 (.node 7124 (.leaf [
  (38250686657,34396876800)]) (.leaf [
  (55373688119,50013849600)])) (.node 8641 (.leaf [
  (1696878683237,1489503375360)]) (.node 12232 (.leaf [
  (65358858517,59334612480)]) (.leaf [
  (25326547511,22568232960)]))))))

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem arr18 : arrivals [
  67,
  73,
  79,
  89] mask18 tree18 = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ask18 : queries [
  67,
  73,
  79,
  89] xs ks18 mask18 tree18 = true := by decide +kernel

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done18 : Done [
  67,
  73,
  79,
  89] :=
  complete _ (by decide +kernel) xs ks18 mask18 tree18
    left_ok (by decide +kernel) arr18 ask18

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

def ks21 : List Nat := [
  6927]
def mask21 : Nat := 0x80800000000000000000000000000000000800000000000000000000000000080000000000000880000000000000000001805800040000800000010000080001000000000000200000400000000080000000000000000000000000040020200000000000000008000000010800004000000000000000000002000004000000000000000000000000000200000000000000000000000000000000000000000020000000000000000000000000100000000000000000000000000000000000040000000000000008000000000000000000000000000000000000000800801000000000000800000000000010000000000000000000800040022010100000000000000000000000000000000000000000000000000020000000000000000000000000000000000000101020000000000000000000000200000000000100000000000000000000000000000000000000000000000000000800000000000000200000002000000000002000000040002000000000000000000000000000000100000000000000000080000000010000000000000000000000000001000000000000040000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000080000000080000010400000000000000000000000000080000000000000000000000000000000008000020000200000200000000000080000000000000000000000040000000040080000000001000000040000000000001000000000000000000000020000000c000000040010800000000000000040008000010000000010000010000400000020000800000001000000020001040000000000080010000020000000000000000000000000000000000000000000000000000000000000000000100000000040000080000000000020000000000000000000000000080000000000000800000440000000000400000000000000040400000080000040000000200000000000000000000000000000000080000000000000000000004000000008000000000000100000800000000000000000000200000008000040000000000000000000000000000000000000000000004000000000000000000002000000300000080000000800000000000000000002400020020000000000000000000000000000000000000000206040000000000000000004000000000000010004020000800000000000000040000000000040000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000080008800000000000000004000000000000000000000001000008000400000000000020002000000000000000000000000200000000000000000000000006120000480000000010004000008000000000004000000000000000000000002000000000000100000000042000000000000000000008400000000000000000000000000008000000000020000000000002000000000000000000000010002080000000000000000000000000000000000000000001000000000000000000000208000000040020000000004400001800000000800000000000080000000000000000000000020000000040004000400000800000000000000000000000000000000000000000002000200000000000000000000000000010004000000400400000000008000000000000000000000400000020000000000040000000000000800000000000000000002004000000000000000000000000000801000000000000000000000000000000000000000000000008000000000000200000000000000000000200000000040000080000010000000000004000002000000000000000000000000000000000000000000000040000040000000000000080000000000100000000100000000000000000000000000001000000000000000010100000000000000010000000008000000000000000000000000000008000000010000000000000000000000000000000000000800000008010000200000000000000002000000000880400000000000840000000000400000000000000000000100000000
def tree21 : Tree := (.node 5317 (.node 3445 (.node 2714 (.leaf [
  (15805487167,13984588800)]) (.node 3069 (.leaf [
  (4437092432261,3964431144960)]) (.leaf [
  (396317,380160)]))) (.node 4313 (.node 4010 (.leaf [
  (7819249,7233408)]) (.leaf [
  (23842175557,21217996800)])) (.node 4591 (.leaf [
  (473081657,429811200)]) (.leaf [
  (225793,214368)])))) (.node 7379 (.node 5661 (.node 5660 (.leaf [
  (128207,120640)]) (.leaf [
  (2575786805261,2278131609600)])) (.node 6871 (.leaf [
  (14039699,13126560)]) (.leaf [
  (882135869,810501120)]))) (.node 10527 (.node 7954 (.leaf [
  (1698101399,1577359872)]) (.leaf [
  (17360125249,15383047680)])) (.node 11420 (.leaf [
  (182573,172800)]) (.leaf [
  (26541289771,23666227200)])))))

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem arr21 : arrivals [
  67,
  73,
  83,
  89] mask21 tree21 = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ask21 : queries [
  67,
  73,
  83,
  89] xs ks21 mask21 tree21 = true := by decide +kernel

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done21 : Done [
  67,
  73,
  83,
  89] :=
  complete _ (by decide +kernel) xs ks21 mask21 tree21
    left_ok (by decide +kernel) arr21 ask21

end JuniperBack

namespace JuniperBack
open JuniperScope

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done22 : Done [
  71,
  73,
  79,
  83] := empty _ (by decide +kernel)
end JuniperBack

namespace JuniperBack
open JuniperScope

def ks23 : List Nat := [
  11567]
def mask23 : Nat := 0x30000000000000000020000000000000000000010010000000000020000000000000000040000000000020000001000000400000000024800002c0000000000000800000800000004000000000000002000020000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000800000010000000000000000000000002000040000000000000000000000000000000000000000020000000200000040000100800040000000000000000000400000000000920000000000000000004000000000000008000000000004004000000000000080000800000000000000000000000000000000000000008000000400000000000080000401000000000000000000000000000000000000020000000000000000000000000400000000000000000000000004000000000001010100000000000000000000000000000000000000000000040000000000000000000000000000510800000000000800020000000000000080000080000000008000000000000000000000000000000000000000000004000000000000000000000000000010400000000000020000000000000000000000000000000000000000000000000000000080000000000200000000000000000000000000000000000400000000000000000000001000100020000000000000000000900000000000000000000000000100000000000008000010000000000000000400000000000000000040000000000000000000000000000000000000100000000000000000000000000000000000001000400000000001000000000000100000000000000000000000000000000000000000000480000000080000004101000000000000000000002000000000000000000000000000400000000000000000000000000000400000000200000000000000000000140000140040000000020004210000400808000080001001000080000008000010000000040000000000000000000000000008000000099602000080200040000000000000000000000000000000000004000000000000000000000000008000000000000008000000000000200400000000002000000000000000020000000000000000000080000002040000000000000000000000220000002000000000000000000000020000000000800100400000000000000000008000000000000004040004400000000000000000000000400000000000000000000004000000080000000000000001000000010000000400000000000080000000000000001000000000004000000000000000000000000000000000000000000000000000000004000000000000000080000000040000000000000000000000000000000080020000108000000000000000008000040000000000000002002000000000000010000000000000000020000400000000000000000000040022000000000000000000000000000080000000000000200000000000000200000001000200000000000000000000000000010000000000100000000000000000008001220000000000100000000005000000000000000004000000008002000000000408020000000000100000000000000000000000000240000000000000000000000000000040080000000000000000000000000000100000001000000040000000000000000000000000000800000008000000000000000000000000000000000000000000000000000400000000180000002000000200000000000000000000000080000801000000000000000000000000000010000000000200000000000000000000000200100000000020020000000000004000004000008000000000000000000000000000000000000000000000000100005000000600040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000004008020000000004000000800000000000000000001000000000000000000000000000000000000000000000000800000000001000000000000000000000008004000000000000000000000
def tree23 : Tree := (.node 5273 (.node 2649 (.node 2187 (.node 1783 (.leaf [
  (1763,1680)]) (.leaf [
  (40534309741,36481536000)])) (.node 2364 (.leaf [
  (69260879921,62930649600)]) (.node 2396 (.leaf [
  (383323,367488)]) (.leaf [
  (17514221,16418688)])))) (.node 3487 (.node 3069 (.leaf [
  (47256442763,42599208960)]) (.leaf [
  (396317,380160)])) (.node 4063 (.leaf [
  (698706871,638668800)]) (.node 4819 (.leaf [
  (27750728927,24754329600)]) (.leaf [
  (4819,4680)]))))) (.node 6570 (.node 5677 (.node 5609 (.leaf [
  (25338645217,22590489600)]) (.leaf [
  (5609,5460)])) (.node 6153 (.leaf [
  (691483129,632923200)]) (.node 6156 (.leaf [
  (35447012203,31814939520)]) (.leaf [
  (4209845230823,3756138946560)])))) (.node 9512 (.node 6594 (.leaf [
  (827658431,760032000)]) (.node 8242 (.leaf [
  (461287,443520)]) (.leaf [
  (1798184873281,1579776307200)]))) (.node 10484 (.leaf [
  (774695783,709986816)]) (.node 11621 (.leaf [
  (58679579947,53044992000)]) (.leaf [
  (41364294061,37131494400)]))))))

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem arr23 : arrivals [
  71,
  73,
  79,
  89] mask23 tree23 = true := by decide +kernel
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem ask23 : queries [
  71,
  73,
  79,
  89] xs ks23 mask23 tree23 = true := by decide +kernel

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem done23 : Done [
  71,
  73,
  79,
  89] :=
  complete _ (by decide +kernel) xs ks23 mask23 tree23
    left_ok (by decide +kernel) arr23 ask23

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
  decide (((0x8000800000000400001000000001400008400100000000800000200000000000000008008000000001c00000200000020400002000000000000400008020000400000000400400000008100000000002000000000000000000000000000000000000000400010a40020000000000001000000000000000040000000008000000000000400000000000000000000040100 : Nat) >>> (n%1181)) % 2 = 1) &&
  decide (((0x42000000000000000100050000000000001100000000000000020000100080001000060010000800000000400000000020000002000020000000000000400080002000000000001000800010004000080000000000080000000000000001000000000010000000000000000000040000800000100000000000008000003000000000100080400000000000120000020000000 : Nat) >>> (n%1187)) % 2 = 1) &&
  decide (((0x4000000400000000000000004000000020800000000400000000002010000020080000000100000000000040000800000020000820000810000000000000004000008000000081000021000080000400000000000000000020000000800000001000000000040000000000001001010400000840000000000000004000000010020000800002000000000000000000000000000 : Nat) >>> (n%1193)) % 2 = 1)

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

def l05_0 : JuniperPair.Tree := (.node 15 (.node 7 (.node 3 (.leaf []) (.node 5 (.leaf [143]) (.leaf [33]))) (.node 11 (.leaf []) (.node 13 (.leaf [39]) (.leaf [1])))) (.node 23 (.node 17 (.leaf []) (.node 19 (.leaf [429]) (.leaf []))) (.node 27 (.node 25 (.leaf [11]) (.leaf [13])) (.node 31 (.leaf []) (.leaf [3])))))
def r05_0 : JuniperPair.Tree := (.node 61 (.node 29 (.node 15 (.node 7 (.node 3 (.leaf [29,13750205,5957,108965]) (.leaf [95,4991,16411535,33263])) (.node 9 (.leaf []) (.node 11 (.leaf [805,589,5365,101751517]) (.leaf [88711,4495,703,923335])))) (.node 21 (.node 17 (.leaf []) (.node 19 (.leaf [63365,6293,24605,26381]) (.leaf [23,20615,7511,72679655]))) (.node 25 (.leaf []) (.node 27 (.leaf [133,3565,468901,1164205]) (.leaf [1015,392863,4255,152551]))))) (.node 47 (.node 39 (.node 33 (.leaf []) (.node 35 (.leaf [437,1085,142709,3825245]) (.leaf [3335,119567,1295,501239]))) (.node 41 (.leaf []) (.node 43 (.leaf [19285,20677,80845,8029]) (.leaf [7,67735,24679,22119895])))) (.node 53 (.node 49 (.leaf []) (.node 51 (.leaf [5,94829,863765,631997]) (.leaf [551,723695,113183,5735]))) (.node 57 (.leaf []) (.node 59 (.leaf [4669,85405,37,17543365]) (.leaf [15295,31,101935,5355343])))))) (.node 97 (.node 83 (.node 73 (.node 69 (.leaf []) (.node 71 (.leaf [3857,103385,16169,40145]) (.leaf [35,13547,123395,4423979]))) (.node 77 (.leaf []) (.node 79 (.leaf [2185,217,713545,765049]) (.leaf [667,597835,259,2506195])))) (.node 91 (.node 85 (.leaf []) (.node 87 (.leaf [23345,17081,185,3508673]) (.leaf [3059,155,20387,26776715]))) (.node 93 (.leaf []) (.node 95 (.leaf [1,474145,172753,3159985]) (.leaf [2755,144739,565915,1147]))))) (.node 115 (.node 105 (.node 101 (.leaf []) (.node 103 (.leaf [161,2945,1073,508757585]) (.leaf [443555,899,3515,184667]))) (.node 109 (.leaf []) (.node 111 (.leaf [145,2750041,29785,21793]) (.leaf [19,24955,3282307,166315])))) (.node 123 (.node 117 (.leaf []) (.node 119 (.leaf [665,713,2344505,232841]) (.leaf [203,1964315,851,762755]))) (.node 125 (.leaf []) (.node 127 (.leaf [12673,31465,4921,131905]) (.leaf [115,4123,37555,14535931])))))))

def item05_0 : Item := ([17,47,59,67,3,11,13],[41,43,53,61,71,73,83,5,7,19,23,29,31,37],[9447],[695267,1523963,4445555,14714987,21416795,27141035,69197363,75344987,75767795,95483051,134033795,166206395,206794955,262066715,266553587,433203827,731593955,917664419,1594639907,1693783595,2020852211,2086991963,4441608131,5452072211,6234882395,7901329835,8860726931,9735607259,12399337547,16196233403,20151446987,28399756115,34860689315,59618956523,75553797179,79281681755,80709337835,94004470091,167943988235,168576040955,183552653795,442056893459,542624660579,590832456971,620534874155,786390248315,856254638435,960222986891,1061784430235,1234060384283,1303339965035,1621623099515,2707070037923,2964111908195,3430610539379,3754375749635,4815700220555,9577003827323,35899949735699,373659186450515,2899805799073715,6594863298200555,21228019346511059,30764372904331115])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item05_0OK : verify item05_0 = true := by
  unfold item05_0
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [17,47,59,67] [3,11,13] [41,43,53,61,71,73,83,5,7,19,23,29,31,37] [9447]
      [23,31] 1354973763 l05_0 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [41,43,53,61,71,73,83] [5,7,19,23,29,31,37] [17,47,59,67,3,11,13] [695267,1523963,4445555,14714987,21416795,27141035,69197363,75344987,75767795,95483051,134033795,166206395,206794955,262066715,266553587,433203827,731593955,917664419,1594639907,1693783595,2020852211,2086991963,4441608131,5452072211,6234882395,7901329835,8860726931,9735607259,12399337547,16196233403,20151446987,28399756115,34860689315,59618956523,75553797179,79281681755,80709337835,94004470091,167943988235,168576040955,183552653795,442056893459,542624660579,590832456971,620534874155,786390248315,856254638435,960222986891,1061784430235,1234060384283,1303339965035,1621623099515,2707070037923,2964111908195,3430610539379,3754375749635,4815700220555,9577003827323,35899949735699,373659186450515,2899805799073715,6594863298200555,21228019346511059,30764372904331115]
      [3,11,13,17] 1247464556897722382135 7291 r05_0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def page05 : List Item := [item05_0]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem page05OK : page05.all verify = true := by
  simp [page05,item05_0OK]

end JuniperDirect

namespace JuniperDirect

def l06_0 : JuniperPair.Tree := (.node 15 (.node 9 (.leaf [39,143]) (.node 13 (.leaf []) (.leaf [1,33]))) (.node 23 (.leaf []) (.node 25 (.leaf [3,11]) (.leaf [13,429]))))
def r06_0 : JuniperPair.Tree := (.node 65 (.node 33 (.node 17 (.node 9 (.node 3 (.leaf [29,13750205,5957,108965]) (.leaf [95,4991,16411535,33263])) (.node 11 (.leaf [805,589,5365,101751517]) (.node 13 (.leaf [88711,4495,703,923335]) (.leaf [])))) (.node 21 (.node 19 (.leaf [63365,6293,24605,26381]) (.leaf [23,20615,7511,72679655])) (.node 25 (.leaf []) (.node 27 (.leaf [133,3565,468901,1164205]) (.leaf [1015,392863,4255,152551]))))) (.node 49 (.node 41 (.node 35 (.leaf [437,1085,142709,3825245]) (.leaf [3335,119567,1295,501239])) (.node 43 (.leaf [19285,20677,80845,8029]) (.node 45 (.leaf [7,67735,24679,22119895]) (.leaf [])))) (.node 53 (.node 51 (.leaf [5,94829,863765,631997]) (.leaf [551,723695,113183,5735])) (.node 57 (.leaf []) (.node 59 (.leaf [4669,85405,37,17543365]) (.leaf [15295,31,101935,5355343])))))) (.node 97 (.node 85 (.node 71 (.node 69 (.leaf []) (.leaf [3857,103385,16169,40145])) (.node 77 (.leaf [35,13547,123395,4423979]) (.node 79 (.leaf [2185,217,713545,765049]) (.leaf [667,597835,259,2506195])))) (.node 89 (.node 87 (.leaf [23345,17081,185,3508673]) (.leaf [3059,155,20387,26776715])) (.node 93 (.leaf []) (.node 95 (.leaf [1,474145,172753,3159985]) (.leaf [2755,144739,565915,1147]))))) (.node 117 (.node 103 (.node 101 (.leaf []) (.leaf [161,2945,1073,508757585])) (.node 109 (.leaf [443555,899,3515,184667]) (.node 111 (.leaf [145,2750041,29785,21793]) (.leaf [19,24955,3282307,166315])))) (.node 121 (.node 119 (.leaf [665,713,2344505,232841]) (.leaf [203,1964315,851,762755])) (.node 125 (.leaf []) (.node 127 (.leaf [12673,31465,4921,131905]) (.leaf [115,4123,37555,14535931])))))))

def item06_0 : Item := ([17,43,59,79,3,11,13],[41,47,53,61,67,71,83,5,7,19,23,29,31,37],[10191],[37,85405,414253,471541,1058533,3391741,3643957,6175189,13300501,21616021,28016653,39355309,102261229,126101893,153485509,241864573,275312581,352030141,815018869,1362157405,1550533285,2443351645,3801980917,8008984813,8992308229,9119355997,11152810285,11982153445,14253838285,26597000653,30700791565,58118880757,61577276677,69137582941,71078358085,90841626085,92125081405,169506257893,236043790885,354281889085,414651498805,475854588229,795305330605,905289933685,1157554594285,1881261797485,2219813715397,3607649056837,4391066926981,8775896762605,10071230303869,18486685079845,21049691862805,29568739978165,87456943921405,134152513812205,142135332827005,227339984422285,557374851558805,1098388138045885,5123870009823805,10135650564832765,11862764729312245,33116479387899565])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item06_0OK : verify item06_0 = true := by
  unfold item06_0
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [17,43,59,79] [3,11,13] [41,47,53,61,67,71,83,5,7,19,23,29,31,37] [10191]
      [29,31] 1461684939 l06_0 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [41,47,53,61,67,71,83] [5,7,19,23,29,31,37] [17,43,59,79,3,11,13] [37,85405,414253,471541,1058533,3391741,3643957,6175189,13300501,21616021,28016653,39355309,102261229,126101893,153485509,241864573,275312581,352030141,815018869,1362157405,1550533285,2443351645,3801980917,8008984813,8992308229,9119355997,11152810285,11982153445,14253838285,26597000653,30700791565,58118880757,61577276677,69137582941,71078358085,90841626085,92125081405,169506257893,236043790885,354281889085,414651498805,475854588229,795305330605,905289933685,1157554594285,1881261797485,2219813715397,3607649056837,4391066926981,8775896762605,10071230303869,18486685079845,21049691862805,29568739978165,87456943921405,134152513812205,142135332827005,227339984422285,557374851558805,1098388138045885,5123870009823805,10135650564832765,11862764729312245,33116479387899565]
      [3,11,13,17] 1251438639589336661785 7291 r06_0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def page06 : List Item := [item06_0]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem page06OK : page06.all verify = true := by
  simp [page06,item06_0OK]

end JuniperDirect

namespace JuniperDirect

def l07_0 : JuniperPair.Tree := (.node 15 (.node 9 (.leaf [39,143]) (.node 13 (.leaf []) (.leaf [1,33]))) (.node 23 (.leaf []) (.node 25 (.leaf [3,11]) (.leaf [13,429]))))
def r07_0 : JuniperPair.Tree := (.node 61 (.node 29 (.node 13 (.node 5 (.node 3 (.leaf [29,13750205,5957,108965]) (.leaf [95,4991,16411535,33263])) (.node 9 (.leaf []) (.node 11 (.leaf [805,589,5365,101751517]) (.leaf [88711,4495,703,923335])))) (.node 21 (.node 17 (.leaf []) (.node 19 (.leaf [63365,6293,24605,26381]) (.leaf [23,20615,7511,72679655]))) (.node 25 (.leaf []) (.node 27 (.leaf [133,3565,468901,1164205]) (.leaf [1015,392863,4255,152551]))))) (.node 45 (.node 37 (.node 33 (.leaf []) (.node 35 (.leaf [437,1085,142709,3825245]) (.leaf [3335,119567,1295,501239]))) (.node 41 (.leaf []) (.node 43 (.leaf [19285,20677,80845,8029]) (.leaf [7,67735,24679,22119895])))) (.node 53 (.node 49 (.leaf []) (.node 51 (.leaf [5,94829,863765,631997]) (.leaf [551,723695,113183,5735]))) (.node 57 (.leaf []) (.node 59 (.leaf [4669,85405,37,17543365]) (.leaf [15295,31,101935,5355343])))))) (.node 97 (.node 81 (.node 73 (.node 69 (.leaf []) (.node 71 (.leaf [3857,103385,16169,40145]) (.leaf [35,13547,123395,4423979]))) (.node 77 (.leaf []) (.node 79 (.leaf [2185,217,713545,765049]) (.leaf [667,597835,259,2506195])))) (.node 89 (.node 85 (.leaf []) (.node 87 (.leaf [23345,17081,185,3508673]) (.leaf [3059,155,20387,26776715]))) (.node 93 (.leaf []) (.node 95 (.leaf [1,474145,172753,3159985]) (.leaf [2755,144739,565915,1147]))))) (.node 113 (.node 105 (.node 101 (.leaf []) (.node 103 (.leaf [161,2945,1073,508757585]) (.leaf [443555,899,3515,184667]))) (.node 109 (.leaf []) (.node 111 (.leaf [145,2750041,29785,21793]) (.leaf [19,24955,3282307,166315])))) (.node 121 (.node 117 (.leaf []) (.node 119 (.leaf [665,713,2344505,232841]) (.leaf [203,1964315,851,762755]))) (.node 125 (.leaf []) (.node 127 (.leaf [12673,31465,4921,131905]) (.leaf [115,4123,37555,14535931])))))))

def item07_0 : Item := ([17,43,59,79,3,11,13],[41,47,53,61,67,73,83,5,7,19,23,29,31,37],[10191],[371,2867,22043,47027,112955,216611,547883,3487283,13675163,22224923,105141827,116050019,129654059,278742635,319885403,361946483,837977147,1172354435,1345395443,3231529595,3909078971,6895122827,7848665219,8234590019,9059676995,11466973955,11893052819,16561519955,18851850635,27346211939,31565602595,43943543987,50020597739,63311847851,69655549355,73080565355,91440029051,105548791355,120145376435,174281082059,242692911755,426331822715,489258942827,684487510835,1190161765955,1731302061755,1934255087555,2282343679211,3320074993571,3709272973931,7974548044715,9023105122115,10354926932147,19007436772235,89920519806515,146139145019315,573075551602715,1010833075198955,1129328648976755,5268204376297715,12196927116053435,34049337962206595,37581868512247715,288949120200724235])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item07_0OK : verify item07_0 = true := by
  unfold item07_0
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [17,43,59,79] [3,11,13] [41,47,53,61,67,73,83,5,7,19,23,29,31,37] [10191]
      [29,31] 1461684939 l07_0 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [41,47,53,61,67,73,83] [5,7,19,23,29,31,37] [17,43,59,79,3,11,13] [371,2867,22043,47027,112955,216611,547883,3487283,13675163,22224923,105141827,116050019,129654059,278742635,319885403,361946483,837977147,1172354435,1345395443,3231529595,3909078971,6895122827,7848665219,8234590019,9059676995,11466973955,11893052819,16561519955,18851850635,27346211939,31565602595,43943543987,50020597739,63311847851,69655549355,73080565355,91440029051,105548791355,120145376435,174281082059,242692911755,426331822715,489258942827,684487510835,1190161765955,1731302061755,1934255087555,2282343679211,3320074993571,3709272973931,7974548044715,9023105122115,10354926932147,19007436772235,89920519806515,146139145019315,573075551602715,1010833075198955,1129328648976755,5268204376297715,12196927116053435,34049337962206595,37581868512247715,288949120200724235]
      [3,11,13,17] 1286690432253825018455 7291 r07_0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def page07 : List Item := [item07_0]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem page07OK : page07.all verify = true := by
  simp [page07,item07_0OK]

end JuniperDirect

namespace JuniperDirect

def l08_0 : JuniperPair.Tree := (.node 17 (.node 7 (.node 5 (.leaf [143]) (.leaf [33])) (.node 11 (.leaf []) (.node 13 (.leaf [39]) (.leaf [1])))) (.node 25 (.node 23 (.leaf [429]) (.leaf [11])) (.node 29 (.leaf [13]) (.node 31 (.leaf []) (.leaf [3])))))
def r08_0 : JuniperPair.Tree := (.node 61 (.node 29 (.node 13 (.node 5 (.node 3 (.leaf [29,13750205,5957,108965]) (.leaf [95,4991,16411535,33263])) (.node 9 (.leaf []) (.node 11 (.leaf [805,589,5365,101751517]) (.leaf [88711,4495,703,923335])))) (.node 21 (.node 17 (.leaf []) (.node 19 (.leaf [63365,6293,24605,26381]) (.leaf [23,20615,7511,72679655]))) (.node 25 (.leaf []) (.node 27 (.leaf [133,3565,468901,1164205]) (.leaf [1015,392863,4255,152551]))))) (.node 45 (.node 37 (.node 33 (.leaf []) (.node 35 (.leaf [437,1085,142709,3825245]) (.leaf [3335,119567,1295,501239]))) (.node 41 (.leaf []) (.node 43 (.leaf [19285,20677,80845,8029]) (.leaf [7,67735,24679,22119895])))) (.node 53 (.node 49 (.leaf []) (.node 51 (.leaf [5,94829,863765,631997]) (.leaf [551,723695,113183,5735]))) (.node 57 (.leaf []) (.node 59 (.leaf [4669,85405,37,17543365]) (.leaf [15295,31,101935,5355343])))))) (.node 97 (.node 81 (.node 73 (.node 69 (.leaf []) (.node 71 (.leaf [3857,103385,16169,40145]) (.leaf [35,13547,123395,4423979]))) (.node 77 (.leaf []) (.node 79 (.leaf [2185,217,713545,765049]) (.leaf [667,597835,259,2506195])))) (.node 89 (.node 85 (.leaf []) (.node 87 (.leaf [23345,17081,185,3508673]) (.leaf [3059,155,20387,26776715]))) (.node 93 (.leaf []) (.node 95 (.leaf [1,474145,172753,3159985]) (.leaf [2755,144739,565915,1147]))))) (.node 113 (.node 105 (.node 101 (.leaf []) (.node 103 (.leaf [161,2945,1073,508757585]) (.leaf [443555,899,3515,184667]))) (.node 109 (.leaf []) (.node 111 (.leaf [145,2750041,29785,21793]) (.leaf [19,24955,3282307,166315])))) (.node 121 (.node 117 (.leaf []) (.node 119 (.leaf [665,713,2344505,232841]) (.leaf [203,1964315,851,762755]))) (.node 125 (.leaf []) (.node 127 (.leaf [12673,31465,4921,131905]) (.leaf [115,4123,37555,14535931])))))))

def item08_0 : Item := ([17,43,59,89,3,11,13],[41,47,53,61,67,73,83,5,7,19,23,29,31,37],[11481],[371,2867,22043,47027,112955,216611,223307,13675163,105141827,130379387,361946483,441526883,529027715,1172354435,1345395443,1954700195,2823134195,3088729547,3231529595,3909078971,4338773291,4847388851,7848665219,9059676995,18851850635,19684888307,27346211939,27742227515,28134183395,31432231595,31565602595,33358765139,37269268379,50020597739,69655549355,79511041331,114836198531,120145376435,174281082059,179302929995,200321834195,213296798435,242692911755,257788624403,684487510835,1046003743835,1141265670995,1190161765955,1648307064995,2282343679211,4724156021723,9023105122115,10354926932147,15134953898435,30107680914563,42431235618635,89920519806515,326233598444915,573075551602715,2274731381438579,3285348803773379,5268204376297715,29925121107375515,34049337962206595])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item08_0OK : verify item08_0 = true := by
  unfold item08_0
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [17,43,59,89] [3,11,13] [41,47,53,61,67,73,83,5,7,19,23,29,31,37] [11481]
      [23,31] 1646708349 l08_0 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [41,47,53,61,67,73,83] [5,7,19,23,29,31,37] [17,43,59,89,3,11,13] [371,2867,22043,47027,112955,216611,223307,13675163,105141827,130379387,361946483,441526883,529027715,1172354435,1345395443,1954700195,2823134195,3088729547,3231529595,3909078971,4338773291,4847388851,7848665219,9059676995,18851850635,19684888307,27346211939,27742227515,28134183395,31432231595,31565602595,33358765139,37269268379,50020597739,69655549355,79511041331,114836198531,120145376435,174281082059,179302929995,200321834195,213296798435,242692911755,257788624403,684487510835,1046003743835,1141265670995,1190161765955,1648307064995,2282343679211,4724156021723,9023105122115,10354926932147,15134953898435,30107680914563,42431235618635,89920519806515,326233598444915,573075551602715,2274731381438579,3285348803773379,5268204376297715,29925121107375515,34049337962206595]
      [3,11,13,17] 1286690432253825018455 7291 r08_0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def page08 : List Item := [item08_0]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem page08OK : page08.all verify = true := by
  simp [page08,item08_0OK]

end JuniperDirect

namespace JuniperDirect

def l09_0 : JuniperPair.Tree := (.node 17 (.node 9 (.node 5 (.node 3 (.leaf [69]) (.leaf [12903])) (.node 7 (.leaf [33]) (.leaf [51]))) (.node 13 (.node 11 (.leaf [253]) (.leaf [391])) (.node 15 (.leaf [1]) (.leaf [187])))) (.node 25 (.node 21 (.node 19 (.leaf [1173]) (.leaf [759])) (.node 23 (.leaf [561]) (.leaf [3]))) (.node 29 (.node 27 (.leaf [4301]) (.leaf [23])) (.node 31 (.leaf [17]) (.leaf [11])))))
def r09_0 : JuniperPair.Tree := (.node 129 (.node 65 (.node 33 (.node 13 (.node 7 (.node 5 (.leaf []) (.leaf [319865])) (.node 9 (.leaf [74555]) (.node 11 (.leaf [8029]) (.leaf [703])))) (.node 21 (.node 17 (.leaf []) (.node 19 (.leaf [24605]) (.leaf [5735]))) (.node 29 (.leaf []) (.node 31 (.leaf [104377]) (.leaf [9139]))))) (.node 45 (.node 39 (.node 37 (.leaf []) (.leaf [2945])) (.node 41 (.leaf [35]) (.node 43 (.leaf [13]) (.leaf [53599])))) (.node 53 (.node 49 (.leaf []) (.node 51 (.leaf [38285]) (.leaf [455]))) (.node 61 (.leaf []) (.node 63 (.leaf [1]) (.leaf [4123])))))) (.node 97 (.node 77 (.node 71 (.node 69 (.leaf []) (.leaf [65])) (.node 73 (.leaf [267995]) (.node 75 (.leaf [589]) (.leaf [7])))) (.node 85 (.node 81 (.leaf []) (.node 83 (.leaf [5]) (.leaf [20615]))) (.node 93 (.leaf []) (.node 95 (.leaf [7657]) (.leaf [91]))))) (.node 109 (.node 103 (.node 101 (.leaf []) (.leaf [40145])) (.node 105 (.leaf [3515]) (.node 107 (.leaf [63973]) (.leaf [14911])))) (.node 117 (.node 113 (.leaf []) (.node 115 (.leaf [521885]) (.leaf [45695]))) (.node 125 (.leaf []) (.node 127 (.leaf [4921]) (.leaf [1147]))))))) (.node 193 (.node 161 (.node 145 (.node 133 (.node 131 (.leaf [1085]) (.leaf [95])) (.node 141 (.leaf []) (.node 143 (.leaf [1729]) (.leaf [403])))) (.node 153 (.node 149 (.leaf []) (.node 151 (.leaf [14105]) (.leaf [1235]))) (.node 155 (.leaf [133]) (.node 157 (.leaf [31]) (.leaf []))))) (.node 177 (.node 165 (.node 163 (.leaf [2405]) (.leaf [9915815])) (.node 173 (.leaf []) (.node 175 (.leaf [21793]) (.leaf [259])))) (.node 185 (.node 181 (.leaf []) (.node 183 (.leaf [185]) (.leaf [762755]))) (.node 187 (.leaf [283309]) (.node 189 (.leaf [3367]) (.leaf [])))))) (.node 225 (.node 209 (.node 197 (.node 195 (.leaf [108965]) (.leaf [1295])) (.node 205 (.leaf []) (.node 207 (.leaf [481]) (.leaf [1983163])))) (.node 217 (.node 213 (.leaf []) (.node 215 (.leaf [1416545]) (.leaf [16835]))) (.node 219 (.leaf [37]) (.node 221 (.leaf [152551]) (.leaf []))))) (.node 241 (.node 229 (.node 227 (.leaf [8645]) (.leaf [2015])) (.node 237 (.leaf []) (.node 239 (.leaf [217]) (.leaf [19])))) (.node 249 (.node 245 (.leaf []) (.node 247 (.leaf [665]) (.leaf [155]))) (.node 251 (.leaf [2821]) (.node 253 (.leaf [247]) (.leaf []))))))))

def item09_0 : Item := ([29,41,61,71,3,11,17,23],[43,47,53,59,67,73,83,5,7,13,19,31,37],[82533],[171185,187265,1416545,2674841,11327705,24981257,27327833,161801777,1065511385,1749998705,2394287945,4521098561,20555730449,3175621334249,46218515798273,304362261613865])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item09_0OK : verify item09_0 = true := by
  unfold item09_0
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [29,41,61,71] [3,11,17,23] [43,47,53,59,67,73,83,5,7,13,19,31,37] [82533]
      [19,31] 66444759777 l09_0 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [43,47,53,59,67,73,83] [5,7,13,19,31,37] [29,41,61,71,3,11,17,23] [171185,187265,1416545,2674841,11327705,24981257,27327833,161801777,1065511385,1749998705,2394287945,4521098561,20555730449,3175621334249,46218515798273,304362261613865]
      [3,11,17,23,29] 25438902187948450565 374185 r09_0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def page09 : List Item := [item09_0]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem page09OK : page09.all verify = true := by
  simp [page09,item09_0OK]

end JuniperDirect

namespace JuniperDirect

def l10_0 : JuniperPair.Tree := (.node 13 (.node 5 (.node 3 (.leaf []) (.leaf [143,319])) (.node 7 (.leaf [33,12441]) (.node 11 (.leaf []) (.leaf [39,87])))) (.node 25 (.node 17 (.leaf [1,377]) (.node 23 (.leaf [429,957]) (.leaf [11,4147]))) (.node 27 (.leaf [13,29]) (.node 31 (.leaf []) (.leaf [3,1131])))))
def r10_0 : JuniperPair.Tree := (.node 67 (.node 33 (.node 15 (.node 7 (.node 3 (.leaf [2261,60605]) (.leaf [])) (.node 9 (.leaf [35,13547]) (.node 11 (.leaf [805,589]) (.leaf [])))) (.node 21 (.node 19 (.leaf [52003,2635]) (.leaf [23,20615])) (.node 27 (.leaf [37145,3689]) (.node 29 (.leaf [1615,84847]) (.leaf [1,474145]))))) (.node 45 (.node 37 (.node 35 (.leaf []) (.leaf [260015,527])) (.node 39 (.leaf [161,2945]) (.node 43 (.leaf []) (.leaf [7,67735])))) (.node 55 (.node 47 (.leaf [11305,12121]) (.node 49 (.leaf []) (.leaf [5,94829]))) (.node 57 (.leaf [323,424235]) (.node 63 (.leaf [7429,18445]) (.leaf [115,4123])))))) (.node 97 (.node 83 (.node 75 (.node 69 (.leaf [95,4991]) (.leaf [17,8060465])) (.node 77 (.leaf [391,350455]) (.node 81 (.leaf [2185,217]) (.leaf [13685,10013])))) (.node 89 (.node 87 (.leaf []) (.leaf [3059,155])) (.node 91 (.leaf [133,3565]) (.node 95 (.leaf []) (.leaf [595,230299]))))) (.node 115 (.node 105 (.node 103 (.leaf [437,1085]) (.leaf [1955,70091])) (.node 111 (.leaf [85,1612093]) (.node 113 (.leaf [19,24955]) (.leaf [])))) (.node 123 (.node 117 (.leaf [119,1151495]) (.node 119 (.leaf [665,713]) (.leaf []))) (.node 125 (.leaf [15295,31]) (.node 127 (.leaf [2737,50065]) (.leaf [])))))))

def item10_0 : Item := ([37,47,67,73,3,11,13,29],[41,43,53,59,61,71,103,5,7,17,19,23,31],[67821,190749],[1829,54653,8023757,16632749,34514165,100523669,118514837,138260093,451382981,497009093,791490605,921182045,1941622445,2705202197,3003783533,3163157501,6563782085,6667148621,7777934069,13606311845,15486335045,21299880365,23650812485,27526168565,94519435157,152183351501,369250903805,406575047165,462752689565,1198242107045,1170662724740765,65856584445300245])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item10_0OK : verify item10_0 = true := by
  unfold item10_0
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [37,47,67,73] [3,11,13,29] [41,43,53,59,61,71,103,5,7,17,19,23,31] [67821,190749]
      [23,31] 105816291009 l10_0 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [41,43,53,59,61,71,103] [5,7,17,19,23,31] [37,47,67,73,3,11,13,29] [1829,54653,8023757,16632749,34514165,100523669,118514837,138260093,451382981,497009093,791490605,921182045,1941622445,2705202197,3003783533,3163157501,6563782085,6667148621,7777934069,13606311845,15486335045,21299880365,23650812485,27526168565,94519435157,152183351501,369250903805,406575047165,462752689565,1198242107045,1170662724740765,65856584445300245]
      [3,11,13,29] 19822831918035373745 12439 r10_0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def page10 : List Item := [item10_0]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem page10OK : page10.all verify = true := by
  simp [page10,item10_0OK]

end JuniperDirect

namespace JuniperDirect

def l11_0 : JuniperPair.Tree := (.node 19 (.node 7 (.node 3 (.leaf [69,253]) (.leaf [39,143])) (.node 13 (.leaf []) (.node 15 (.leaf [1,33]) (.leaf [299,9867])))) (.node 25 (.node 21 (.leaf []) (.node 23 (.leaf [897,3289]) (.leaf [3,11]))) (.node 27 (.leaf [13,429]) (.node 29 (.leaf [23,759]) (.leaf [])))))
def r11_0 : JuniperPair.Tree := (.node 65 (.node 33 (.node 17 (.node 9 (.node 5 (.node 3 (.leaf [29]) (.leaf [95])) (.node 7 (.leaf [3857]) (.leaf [35]))) (.node 13 (.node 11 (.leaf [106981]) (.leaf [350455])) (.node 15 (.leaf [290377]) (.leaf [2635])))) (.node 25 (.node 21 (.node 19 (.leaf [10013]) (.leaf [76415])) (.node 23 (.leaf [3689]) (.leaf [10163195]))) (.node 29 (.node 27 (.leaf [133]) (.leaf [1015])) (.node 31 (.leaf [1]) (.leaf [2755]))))) (.node 49 (.node 41 (.node 37 (.node 35 (.leaf [1085]) (.leaf [119567])) (.node 39 (.leaf [2945]) (.leaf [899]))) (.node 45 (.node 43 (.leaf [85]) (.leaf [9367])) (.node 47 (.leaf [11305]) (.leaf [3451])))) (.node 57 (.node 53 (.node 51 (.leaf [327845]) (.leaf [119])) (.node 55 (.leaf [2465]) (.leaf [323]))) (.node 61 (.node 59 (.leaf [85405]) (.leaf [31])) (.node 63 (.leaf [31465]) (.leaf [4123])))))) (.node 97 (.node 81 (.node 73 (.node 69 (.node 67 (.leaf [2261]) (.leaf [17255])) (.node 71 (.leaf [17]) (.leaf [46835]))) (.node 77 (.node 75 (.leaf [589]) (.leaf [4495])) (.node 79 (.leaf [217]) (.leaf [597835])))) (.node 89 (.node 85 (.node 83 (.leaf [6293]) (.leaf [20615])) (.node 87 (.leaf [17081]) (.leaf [155]))) (.node 93 (.node 91 (.leaf [493]) (.leaf [1615])) (.node 95 (.leaf [65569]) (.leaf [595]))))) (.node 113 (.node 105 (.node 101 (.node 99 (.leaf [1451885]) (.leaf [527])) (.node 103 (.leaf [534905]) (.leaf [70091]))) (.node 109 (.node 107 (.leaf [19285]) (.leaf [7])) (.node 111 (.leaf [145]) (.leaf [19])))) (.node 121 (.node 117 (.node 115 (.leaf [5]) (.leaf [551])) (.node 119 (.leaf [665]) (.leaf [203]))) (.node 125 (.node 123 (.leaf [18445]) (.leaf [2032639])) (.node 127 (.leaf [50065]) (.leaf [15283])))))))

def item11_0 : Item := ([43,53,71,83,3,11,13,23],[37,41,47,59,61,67,73,5,7,17,19,29,31],[989],[26923057,43011649,45736033,117899641,1715542705,3285185785,4929047089,8468644945,9005054065,14386264705,79054248385,1057662628393,1382518207705,18496638336769,296657308189585,852347095237393])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item11_0OK : verify item11_0 = true := by
  unfold item11_0
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [43,53,71,83] [3,11,13,23] [37,41,47,59,61,67,73,5,7,17,19,29,31] [989]
      [29,31] 132515260449 l11_0 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [37,41,47,59,61,67,73] [5,7,17,19,29,31] [43,53,71,83,3,11,13,23] [26923057,43011649,45736033,117899641,1715542705,3285185785,4929047089,8468644945,9005054065,14386264705,79054248385,1057662628393,1382518207705,18496638336769,296657308189585,852347095237393]
      [3,11,13,23] 12755374280227586245 9865 r11_0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def l11_1 : JuniperPair.Tree := (.node 19 (.node 7 (.node 3 (.leaf [69,253]) (.leaf [39,143])) (.node 13 (.leaf []) (.node 15 (.leaf [1,33]) (.leaf [299,9867])))) (.node 25 (.node 21 (.leaf []) (.node 23 (.leaf [897,3289]) (.leaf [3,11]))) (.node 27 (.leaf [13,429]) (.node 29 (.leaf [23,759]) (.leaf [])))))
def r11_1 : JuniperPair.Tree := (.node 65 (.node 33 (.node 17 (.node 9 (.node 5 (.node 3 (.leaf [29]) (.leaf [95])) (.node 7 (.leaf [3857]) (.leaf [35]))) (.node 13 (.node 11 (.leaf [106981]) (.leaf [350455])) (.node 15 (.leaf [290377]) (.leaf [2635])))) (.node 25 (.node 21 (.node 19 (.leaf [10013]) (.leaf [76415])) (.node 23 (.leaf [3689]) (.leaf [10163195]))) (.node 29 (.node 27 (.leaf [133]) (.leaf [1015])) (.node 31 (.leaf [1]) (.leaf [2755]))))) (.node 49 (.node 41 (.node 37 (.node 35 (.leaf [1085]) (.leaf [119567])) (.node 39 (.leaf [2945]) (.leaf [899]))) (.node 45 (.node 43 (.leaf [85]) (.leaf [9367])) (.node 47 (.leaf [11305]) (.leaf [3451])))) (.node 57 (.node 53 (.node 51 (.leaf [327845]) (.leaf [119])) (.node 55 (.leaf [2465]) (.leaf [323]))) (.node 61 (.node 59 (.leaf [85405]) (.leaf [31])) (.node 63 (.leaf [31465]) (.leaf [4123])))))) (.node 97 (.node 81 (.node 73 (.node 69 (.node 67 (.leaf [2261]) (.leaf [17255])) (.node 71 (.leaf [17]) (.leaf [46835]))) (.node 77 (.node 75 (.leaf [589]) (.leaf [4495])) (.node 79 (.leaf [217]) (.leaf [597835])))) (.node 89 (.node 85 (.node 83 (.leaf [6293]) (.leaf [20615])) (.node 87 (.leaf [17081]) (.leaf [155]))) (.node 93 (.node 91 (.leaf [493]) (.leaf [1615])) (.node 95 (.leaf [65569]) (.leaf [595]))))) (.node 113 (.node 105 (.node 101 (.node 99 (.leaf [1451885]) (.leaf [527])) (.node 103 (.leaf [534905]) (.leaf [70091]))) (.node 109 (.node 107 (.leaf [19285]) (.leaf [7])) (.node 111 (.leaf [145]) (.leaf [19])))) (.node 121 (.node 117 (.node 115 (.leaf [5]) (.leaf [551])) (.node 119 (.leaf [665]) (.leaf [203]))) (.node 125 (.node 123 (.leaf [18445]) (.leaf [2032639])) (.node 127 (.leaf [50065]) (.leaf [15283])))))))

def item11_1 : Item := ([43,53,71,83,3,11,13,23],[37,41,47,59,61,67,79,5,7,17,19,29,31],[989],[4495,22591,50431,110215,537943,29135911,49495159,67589935,532316407,1856546215,3555201055,5334174247,6089291095,9745195495,1496149841215,20016909980887])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item11_1OK : verify item11_1 = true := by
  unfold item11_1
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [43,53,71,83] [3,11,13,23] [37,41,47,59,61,67,79,5,7,17,19,29,31] [989]
      [29,31] 132515260449 l11_1 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [37,41,47,59,61,67,79] [5,7,17,19,29,31] [43,53,71,83,3,11,13,23] [4495,22591,50431,110215,537943,29135911,49495159,67589935,532316407,1856546215,3555201055,5334174247,6089291095,9745195495,1496149841215,20016909980887]
      [3,11,13,23] 13803761207369579635 9865 r11_1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def page11 : List Item := [item11_0,item11_1]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem page11OK : page11.all verify = true := by
  simp [page11,item11_0OK,item11_1OK]

end JuniperDirect

namespace JuniperDirect

def l12_0 : JuniperPair.Tree := (.node 15 (.node 7 (.node 3 (.leaf []) (.node 5 (.leaf [7,287]) (.leaf [609,24969]))) (.node 11 (.leaf []) (.node 13 (.leaf [87,3567]) (.leaf [1,41])))) (.node 23 (.node 17 (.leaf []) (.node 19 (.leaf [21,861]) (.leaf []))) (.node 27 (.node 25 (.leaf [203,8323]) (.leaf [29,1189])) (.node 31 (.leaf []) (.leaf [3,123])))))
def r12_0 : JuniperPair.Tree := (.node 33 (.node 17 (.node 9 (.node 5 (.node 3 (.leaf [2717,482885]) (.leaf [935,23])) (.node 7 (.leaf [65,55913]) (.leaf [323,24035]))) (.node 13 (.node 11 (.leaf [1045,7429]) (.leaf [2431,1495])) (.node 15 (.leaf [1,21505]) (.leaf [20995,62491])))) (.node 25 (.node 21 (.node 19 (.leaf [5,4301]) (.leaf [4199,312455])) (.node 23 (.leaf [209,37145]) (.leaf [12155,299]))) (.node 29 (.node 27 (.leaf [13,279565]) (.leaf [1615,4807])) (.node 31 (.leaf [13585,96577]) (.leaf [187,115]))))) (.node 49 (.node 41 (.node 37 (.node 35 (.leaf [221,16445]) (.leaf [95,81719])) (.node 39 (.leaf [230945,5681]) (.leaf [11,1955]))) (.node 45 (.node 43 (.leaf [85,253]) (.leaf [247,5311735])) (.node 47 (.leaf [3553,2185]) (.leaf [715,5083])))) (.node 57 (.node 53 (.node 51 (.leaf [17765,437]) (.leaf [143,25415])) (.node 55 (.leaf [17,1265]) (.leaf [1235,1062347]))) (.node 61 (.node 59 (.leaf [46189,28405]) (.leaf [55,391])) (.node 63 (.leaf [1105,3289]) (.leaf [19,408595]))))))

def item12_0 : Item := ([43,53,59,67,3,7,29,41],[31,37,47,61,71,73,101,5,11,13,17,19,23],[26187],[55913,92345,4221305,140302745,1321466729,4105139753,6779981945,13620462713,14353043441,82902747785,368844684065,452700837017,1582804769249,4006187713385,16860749461985,321910616651129])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item12_0OK : verify item12_0 = true := by
  unfold item12_0
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [43,53,59,67] [3,7,29,41] [31,37,47,61,71,73,101,5,11,13,17,19,23] [26187]
      [23,31] 224942899503 l12_0 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [31,37,47,61,71,73,101] [5,11,13,17,19,23] [43,53,59,67,3,7,29,41] [55913,92345,4221305,140302745,1321466729,4105139753,6779981945,13620462713,14353043441,82902747785,368844684065,452700837017,1582804769249,4006187713385,16860749461985,321910616651129]
      [3,7,29] 9143871065975319245 607 r12_0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def page12 : List Item := [item12_0]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem page12OK : page12.all verify = true := by
  simp [page12,item12_0OK]

end JuniperDirect

namespace JuniperDirect

def l13_0 : JuniperPair.Tree := (.node 17 (.node 9 (.node 5 (.node 3 (.leaf [21]) (.leaf [18879])) (.node 7 (.leaf [217]) (.leaf [203]))) (.node 13 (.node 11 (.leaf [6293]) (.leaf [7])) (.node 15 (.leaf [609]) (.leaf [651])))) (.node 25 (.node 21 (.node 19 (.leaf [29]) (.leaf [31])) (.node 23 (.leaf [2697]) (.leaf [3]))) (.node 29 (.node 27 (.leaf [93]) (.leaf [87])) (.node 31 (.leaf [1]) (.leaf [899])))))
def r13_0 : JuniperPair.Tree := (.node 65 (.node 33 (.node 17 (.node 9 (.node 5 (.node 3 (.leaf [2717]) (.leaf [935])) (.node 7 (.leaf [55913]) (.leaf [24035]))) (.node 13 (.node 11 (.leaf [7429]) (.leaf [1495])) (.node 15 (.leaf [1]) (.leaf [20995])))) (.node 25 (.node 21 (.node 19 (.leaf [5]) (.leaf [4199])) (.node 23 (.leaf [37145]) (.leaf [299]))) (.node 29 (.node 27 (.leaf [279565]) (.leaf [4807])) (.node 31 (.leaf [13585]) (.leaf [187]))))) (.node 49 (.node 41 (.node 37 (.node 35 (.leaf [221]) (.leaf [95])) (.node 39 (.leaf [5681]) (.leaf [1955]))) (.node 45 (.node 43 (.leaf [253]) (.leaf [5311735])) (.node 47 (.leaf [3553]) (.leaf [715])))) (.node 57 (.node 53 (.node 51 (.leaf [17765]) (.leaf [143])) (.node 55 (.leaf [1265]) (.leaf [1062347]))) (.node 61 (.node 59 (.leaf [28405]) (.leaf [391])) (.node 63 (.leaf [1105]) (.leaf [19])))))) (.node 97 (.node 81 (.node 73 (.node 69 (.node 67 (.leaf [482885]) (.leaf [23])) (.node 71 (.leaf [65]) (.leaf [323]))) (.node 77 (.node 75 (.leaf [1045]) (.leaf [2431])) (.node 79 (.leaf [21505]) (.leaf [62491])))) (.node 89 (.node 85 (.node 83 (.leaf [4301]) (.leaf [312455])) (.node 87 (.leaf [209]) (.leaf [12155]))) (.node 93 (.node 91 (.leaf [13]) (.leaf [1615])) (.node 95 (.leaf [96577]) (.leaf [115]))))) (.node 113 (.node 105 (.node 101 (.node 99 (.leaf [16445]) (.leaf [81719])) (.node 103 (.leaf [230945]) (.leaf [11]))) (.node 109 (.node 107 (.leaf [85]) (.leaf [247])) (.node 111 (.leaf [2185]) (.leaf [5083])))) (.node 121 (.node 117 (.node 115 (.leaf [437]) (.leaf [25415])) (.node 119 (.leaf [17]) (.leaf [1235]))) (.node 125 (.node 123 (.leaf [46189]) (.leaf [55])) (.node 127 (.leaf [3289]) (.leaf [408595])))))))

def item13_0 : Item := ([47,59,61,79,3,7,29,31],[37,41,43,53,67,73,83,5,11,13,17,19,23],[33733],[202745,1716689,18471401,92019785,93941705,665352545,1102993865,2438886857,2986495145,3057265409,7812076385,11467766297,26242177313,1355479252985,29643533826929,111192543880457])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item13_0OK : verify item13_0 = true := by
  unfold item13_0
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [47,59,61,79] [3,7,29,31] [37,41,43,53,67,73,83,5,11,13,17,19,23] [33733]
      [19,23] 252281719473 l13_0 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [37,41,43,53,67,73,83] [5,11,13,17,19,23] [47,59,61,79,3,7,29,31] [202745,1716689,18471401,92019785,93941705,665352545,1102993865,2438886857,2986495145,3057265409,7812076385,11467766297,26242177313,1355479252985,29643533826929,111192543880457]
      [3,7,29,31] 7454904104465239565 18877 r13_0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def l13_1 : JuniperPair.Tree := (.node 15 (.node 9 (.node 7 (.leaf [133,17157]) (.leaf [19,2451])) (.node 11 (.leaf []) (.node 13 (.leaf [7,903]) (.leaf [1,129])))) (.node 23 (.node 17 (.leaf []) (.node 19 (.leaf [21,301]) (.leaf []))) (.node 27 (.leaf [3,43]) (.node 29 (.leaf [399,5719]) (.leaf [57,817])))))
def r13_1 : JuniperPair.Tree := (.node 31 (.node 17 (.node 7 (.node 3 (.leaf [221,16445,29,623645]) (.node 5 (.leaf []) (.leaf [65,55913,2465,7337]))) (.node 13 (.node 11 (.leaf []) (.leaf [2431,1495,319,56695])) (.node 15 (.leaf []) (.leaf [715,5083,27115,667])))) (.node 23 (.node 19 (.leaf []) (.node 21 (.leaf [143,25415,5423,3335]) (.leaf []))) (.node 27 (.node 25 (.leaf [12155,299,1595,11339]) (.leaf [13,279565,493,36685])) (.node 29 (.leaf []) (.leaf [1105,3289,145,124729]))))) (.node 47 (.node 39 (.node 35 (.leaf []) (.node 37 (.leaf [935,23,20735,147407]) (.leaf []))) (.node 43 (.node 41 (.leaf [11,1955,70499,43355]) (.leaf [85,253,1885,1621477])) (.node 45 (.leaf []) (.leaf [1,21505,6409,476905])))) (.node 55 (.node 51 (.node 49 (.leaf []) (.leaf [5,4301,32045,95381])) (.node 53 (.leaf []) (.leaf [17,1265,377,8107385]))) (.node 61 (.node 59 (.leaf []) (.leaf [55,391,352495,8671])) (.node 63 (.leaf []) (.leaf [187,115,4147,737035]))))))

def item13_1 : Item := ([59,67,71,79,3,7,19,43],[31,37,41,47,53,61,73,5,11,13,17,23,29],[129],[114985,3212065,14061073,91815769,541898929,597491401,646551505,1727513905,1923855505,2417899273,3538482937,5946962593,24065880289,208090315345,10817686412665,111915205095265])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item13_1OK : verify item13_1 = true := by
  unfold item13_1
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [59,67,71,79] [3,7,19,43] [31,37,41,47,53,61,73,5,11,13,17,23,29] [129]
      [29,31] 380411472189 l13_1 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [31,37,41,47,53,61,73] [5,11,13,17,23,29] [59,67,71,79,3,7,19,43] [114985,3212065,14061073,91815769,541898929,597491401,646551505,1727513905,1923855505,2417899273,3538482937,5946962593,24065880289,208090315345,10817686412665,111915205095265]
      [3,7,19] 4229163685344969085 397 r13_1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def l13_2 : JuniperPair.Tree := (.node 31 (.node 17 (.node 7 (.leaf [221,493]) (.leaf [51,19227])) (.node 27 (.leaf []) (.node 29 (.leaf [39,87]) (.leaf [1,377])))) (.node 45 (.node 43 (.leaf []) (.leaf [663,1479])) (.node 49 (.leaf [17,6409]) (.node 55 (.leaf [13,29]) (.leaf [3,1131])))))
def r13_2 : JuniperPair.Tree := (.node 65 (.node 29 (.node 15 (.node 7 (.node 5 (.leaf [23,20615]) (.leaf [209,274505])) (.node 9 (.leaf []) (.node 11 (.leaf [805,589]) (.leaf [])))) (.node 23 (.node 17 (.leaf [7315,7843]) (.node 21 (.leaf [5,94829]) (.leaf []))) (.node 25 (.leaf [24035,2387]) (.node 27 (.leaf []) (.leaf [7,67735]))))) (.node 47 (.node 39 (.node 33 (.leaf [33649,1705]) (.node 35 (.leaf [168245,341]) (.leaf []))) (.node 43 (.leaf [35,13547]) (.node 45 (.leaf [4807,11935]) (.leaf [1,474145])))) (.node 57 (.node 51 (.leaf []) (.node 53 (.leaf [1463,39215]) (.leaf [161,2945]))) (.node 61 (.leaf [1045,54901]) (.node 63 (.leaf []) (.leaf [115,4123])))))) (.node 97 (.node 81 (.node 73 (.node 67 (.leaf []) (.node 69 (.leaf [95,4991]) (.leaf [1265,45353]))) (.node 77 (.leaf [133,3565]) (.node 79 (.leaf []) (.leaf [1771,32395])))) (.node 91 (.node 83 (.leaf [437,1085]) (.node 87 (.leaf []) (.leaf [11,5215595]))) (.node 93 (.leaf [15295,31]) (.node 95 (.leaf [385,149017]) (.leaf []))))) (.node 115 (.node 105 (.node 101 (.leaf [77,745085]) (.node 103 (.leaf []) (.leaf [3059,155]))) (.node 107 (.leaf []) (.node 109 (.leaf [55,1043119]) (.leaf [2185,217])))) (.node 121 (.node 117 (.leaf [8855,6479]) (.node 119 (.leaf [665,713]) (.leaf []))) (.node 123 (.leaf [253,226765]) (.node 127 (.leaf []) (.leaf [19,24955])))))))

def item13_2 : Item := ([37,41,43,47,61,3,13,17,29],[53,59,67,71,79,83,5,7,11,19,23,31],[621999859],[7049,322553,6852065,9563345,67775393,222093641,727512185,7278827345])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item13_2OK : verify item13_2 = true := by
  unfold item13_2
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [37,41,43,47,61] [3,13,17,29] [53,59,67,71,79,83,5,7,11,19,23,31] [621999859]
      [19,23,31] 3595781184879 l13_2 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [53,59,67,71,79,83] [5,7,11,19,23,31] [37,41,43,47,61,3,13,17,29] [7049,322553,6852065,9563345,67775393,222093641,727512185,7278827345]
      [3,13,17,29] 508709767786366685 19225 r13_2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def page13 : List Item := [item13_0,item13_1,item13_2]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem page13OK : page13.all verify = true := by
  simp [page13,item13_0OK,item13_1OK,item13_2OK]

end JuniperDirect

namespace JuniperDirect

def l14_0 : JuniperPair.Tree := (.node 37 (.node 21 (.node 9 (.node 3 (.leaf [69]) (.leaf [247])) (.node 13 (.leaf []) (.node 15 (.leaf [897]) (.leaf [19])))) (.node 25 (.node 23 (.leaf [5681]) (.leaf [3])) (.node 27 (.leaf [437]) (.node 29 (.leaf [39]) (.leaf []))))) (.node 49 (.node 41 (.node 39 (.leaf [1]) (.leaf [17043])) (.node 43 (.leaf [13]) (.node 45 (.leaf [1311]) (.leaf [])))) (.node 57 (.node 51 (.leaf [741]) (.leaf [23])) (.node 61 (.leaf []) (.node 63 (.leaf [57]) (.leaf [299]))))))
def r14_0 : JuniperPair.Tree := (.node 61 (.node 31 (.node 15 (.node 7 (.node 5 (.leaf []) (.leaf [2233,268345])) (.node 13 (.leaf [1595,7667]) (.leaf [2465,41]))) (.node 21 (.node 17 (.leaf [3451,1435]) (.leaf [])) (.node 23 (.leaf [1,101065]) (.node 29 (.leaf [35,141491]) (.leaf [6545,91553]))))) (.node 45 (.node 35 (.node 33 (.leaf [187,65395]) (.leaf [493,205])) (.node 41 (.leaf [17255,287]) (.node 43 (.leaf [11165,53669]) (.leaf [319,38335])))) (.node 51 (.node 49 (.leaf []) (.leaf [1309,457765])) (.node 57 (.leaf [935,13079]) (.node 59 (.leaf [5,20213]) (.leaf [7,707455])))))) (.node 93 (.node 77 (.node 67 (.node 65 (.leaf []) (.leaf [29,3485])) (.node 73 (.leaf [1015,4879]) (.node 75 (.leaf [189805,3157]) (.leaf [5423,2255])))) (.node 83 (.node 81 (.leaf []) (.leaf [77,7782005])) (.node 89 (.leaf [55,222343]) (.node 91 (.leaf [85,1189]) (.leaf [119,41615]))))) (.node 113 (.node 103 (.node 101 (.leaf []) (.leaf [37961,15785])) (.node 109 (.leaf [27115,451]) (.node 111 (.leaf [145,697]) (.leaf [203,24395])))) (.node 119 (.node 117 (.leaf []) (.leaf [17,5945])) (.node 125 (.leaf [595,8323]) (.node 127 (.leaf [385,1556401]) (.leaf [11,1111715])))))))

def item14_0 : Item := ([31,37,47,59,71,3,13,19,23],[43,53,61,67,73,79,5,7,11,17,29,41],[],[5729791,1462692343])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item14_0OK : verify item14_0 = true := by
  unfold item14_0
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [31,37,47,59,71] [3,13,19,23] [43,53,61,67,73,79,5,7,11,17,29,41] []
      [11,17,29] 3848732083443 l14_0 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [43,53,61,67,73,79] [5,7,11,17,29,41] [31,37,47,59,71,3,13,19,23] [5729791,1462692343]
      [13,19,23,31] 418013607803823955 176109 r14_0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def page14 : List Item := [item14_0]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem page14OK : page14.all verify = true := by
  simp [page14,item14_0OK]

end JuniperDirect

namespace JuniperDirect

def l15_0 : JuniperPair.Tree := (.node 29 (.node 17 (.node 5 (.node 3 (.leaf [69]) (.leaf [247])) (.node 13 (.leaf []) (.node 15 (.leaf [897]) (.leaf [19])))) (.node 23 (.node 21 (.leaf []) (.leaf [5681])) (.node 25 (.leaf [3]) (.node 27 (.leaf [437]) (.leaf [39]))))) (.node 45 (.node 39 (.node 37 (.leaf []) (.leaf [1])) (.node 41 (.leaf [17043]) (.node 43 (.leaf [13]) (.leaf [1311])))) (.node 53 (.node 49 (.leaf []) (.node 51 (.leaf [741]) (.leaf [23]))) (.node 61 (.leaf []) (.node 63 (.leaf [57]) (.leaf [299]))))))
def r15_0 : JuniperPair.Tree := (.node 61 (.node 31 (.node 15 (.node 7 (.node 5 (.leaf []) (.leaf [2233,268345])) (.node 9 (.leaf [1595,7667]) (.node 13 (.leaf []) (.leaf [2465,41])))) (.node 23 (.node 17 (.leaf [3451,1435]) (.node 21 (.leaf []) (.leaf [1,101065]))) (.node 25 (.leaf [35,141491]) (.node 29 (.leaf []) (.leaf [6545,91553]))))) (.node 45 (.node 37 (.node 33 (.leaf [187,65395]) (.node 35 (.leaf [493,205]) (.leaf [17255,287]))) (.node 41 (.leaf []) (.node 43 (.leaf [11165,53669]) (.leaf [319,38335])))) (.node 53 (.node 49 (.leaf []) (.node 51 (.leaf [1309,457765]) (.leaf [935,13079]))) (.node 57 (.leaf []) (.node 59 (.leaf [5,20213]) (.leaf [7,707455])))))) (.node 93 (.node 77 (.node 69 (.node 65 (.leaf []) (.node 67 (.leaf [29,3485]) (.leaf [1015,4879]))) (.node 73 (.leaf []) (.node 75 (.leaf [189805,3157]) (.leaf [5423,2255])))) (.node 85 (.node 81 (.leaf []) (.node 83 (.leaf [77,7782005]) (.leaf [55,222343]))) (.node 89 (.leaf []) (.node 91 (.leaf [85,1189]) (.leaf [119,41615]))))) (.node 113 (.node 105 (.node 101 (.leaf []) (.node 103 (.leaf [37961,15785]) (.leaf [27115,451]))) (.node 109 (.leaf []) (.node 111 (.leaf [145,697]) (.leaf [203,24395])))) (.node 121 (.node 117 (.leaf []) (.node 119 (.leaf [17,5945]) (.leaf [595,8323]))) (.node 125 (.leaf []) (.node 127 (.leaf [385,1556401]) (.leaf [11,1111715])))))))

def item15_0 : Item := ([31,37,47,71,73,3,13,19,23],[43,53,59,61,67,101,5,7,11,17,29,41],[26381],[20503,210511,73523455,754889335])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item15_0OK : verify item15_0 = true := by
  unfold item15_0
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [31,37,47,71,73] [3,13,19,23] [43,53,59,61,67,101,5,7,11,17,29,41] [26381]
      [11,17,29] 4761990543921 l15_0 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [43,53,59,61,67,101] [5,7,11,17,29,41] [31,37,47,71,73,3,13,19,23] [20503,210511,73523455,754889335]
      [13,19,23,31] 431930481862838035 176109 r15_0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def l15_1 : JuniperPair.Tree := (.node 33 (.node 17 (.node 11 (.node 9 (.leaf []) (.leaf [1653])) (.node 13 (.leaf [319]) (.node 15 (.leaf [33]) (.leaf [19])))) (.node 27 (.node 25 (.leaf []) (.leaf [957])) (.node 29 (.leaf [551]) (.node 31 (.leaf [57]) (.leaf [11]))))) (.node 49 (.node 37 (.node 35 (.leaf [6061]) (.leaf [87])) (.node 39 (.leaf [1]) (.node 41 (.leaf [627]) (.leaf [])))) (.node 53 (.node 51 (.leaf [29]) (.leaf [18183])) (.node 55 (.leaf [209]) (.node 57 (.leaf [3]) (.leaf []))))))
def r15_1 : JuniperPair.Tree := (.node 65 (.node 33 (.node 17 (.node 9 (.node 5 (.node 3 (.leaf [629]) (.leaf [1495])) (.node 7 (.leaf [3145]) (.leaf [299]))) (.node 13 (.node 11 (.leaf [2093]) (.leaf [22015])) (.node 15 (.leaf [10465]) (.leaf [4403])))) (.node 25 (.node 21 (.node 19 (.leaf [6582485]) (.leaf [7])) (.node 23 (.leaf [1316497]) (.leaf [35]))) (.node 29 (.node 27 (.leaf [5]) (.leaf [188071])) (.node 31 (.leaf [1]) (.leaf [940355]))))) (.node 49 (.node 41 (.node 37 (.node 35 (.leaf [5957]) (.leaf [7735])) (.node 39 (.leaf [29785]) (.leaf [1547]))) (.node 45 (.node 43 (.leaf [221]) (.leaf [4255])) (.node 47 (.leaf [1105]) (.leaf [851])))) (.node 57 (.node 53 (.node 51 (.leaf [2405]) (.leaf [391])) (.node 55 (.leaf [481]) (.leaf [1955]))) (.node 61 (.node 59 (.leaf [13685]) (.leaf [3367])) (.node 63 (.leaf [2737]) (.leaf [16835])))))) (.node 97 (.node 81 (.node 73 (.node 69 (.node 67 (.leaf [13]) (.leaf [72335])) (.node 71 (.leaf [65]) (.leaf [14467]))) (.node 77 (.node 75 (.leaf [101269]) (.leaf [455])) (.node 79 (.leaf [506345]) (.leaf [91])))) (.node 89 (.node 85 (.node 83 (.leaf [805]) (.leaf [57239])) (.node 87 (.leaf [161]) (.leaf [286195]))) (.node 93 (.node 91 (.leaf [40885]) (.leaf [23])) (.node 95 (.leaf [8177]) (.leaf [115]))))) (.node 113 (.node 105 (.node 101 (.node 99 (.leaf [35581]) (.leaf [1295])) (.node 103 (.leaf [177905]) (.leaf [259]))) (.node 109 (.node 107 (.leaf [37]) (.leaf [25415])) (.node 111 (.leaf [185]) (.leaf [5083])))) (.node 121 (.node 117 (.node 115 (.leaf [85]) (.leaf [11063])) (.node 119 (.leaf [17]) (.leaf [55315]))) (.node 125 (.node 123 (.leaf [387205]) (.leaf [119])) (.node 127 (.leaf [77441]) (.leaf [595])))))))

def item15_1 : Item := ([31,43,47,67,79,3,11,19,29],[41,53,59,61,71,83,5,7,13,17,23,37],[3149],[8333455,51352951,106044535,364136023])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item15_1OK : verify item15_1 = true := by
  unfold item15_1
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [31,43,47,67,79] [3,11,19,29] [41,53,59,61,71,83,5,7,13,17,23,37] [3149]
      [13,17,23] 6029696322969 l15_1 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [41,53,59,61,71,83] [5,7,13,17,23,37] [31,43,47,67,79,3,11,19,29] [8333455,51352951,106044535,364136023]
      [11,19,29,31] 303366689397333835 187889 r15_1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def page15 : List Item := [item15_0,item15_1]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem page15OK : page15.all verify = true := by
  simp [page15,item15_0OK,item15_1OK]

end JuniperDirect

namespace JuniperDirect

def l16_0 : JuniperPair.Tree := (.node 33 (.node 17 (.node 7 (.node 3 (.leaf []) (.node 5 (.leaf [247]) (.leaf [1]))) (.node 11 (.node 9 (.leaf []) (.leaf [69])) (.node 15 (.leaf []) (.leaf [17043])))) (.node 23 (.node 19 (.leaf []) (.node 21 (.leaf [1311]) (.leaf [897]))) (.node 27 (.node 25 (.leaf []) (.leaf [13])) (.node 31 (.leaf []) (.leaf [19]))))) (.node 49 (.node 39 (.node 35 (.leaf []) (.node 37 (.leaf [23]) (.leaf [5681]))) (.node 43 (.node 41 (.leaf []) (.leaf [741])) (.node 47 (.leaf []) (.leaf [3])))) (.node 55 (.node 51 (.leaf []) (.node 53 (.leaf [39]) (.leaf [57]))) (.node 59 (.node 57 (.leaf []) (.leaf [437])) (.node 63 (.leaf []) (.leaf [299]))))))
def r16_0 : JuniperPair.Tree := (.node 65 (.node 33 (.node 15 (.node 5 (.node 3 (.leaf [14245,629]) (.leaf [407,22015])) (.node 13 (.leaf []) (.leaf [1,6545]))) (.node 23 (.node 21 (.leaf [35,187]) (.leaf [2849,3145])) (.node 25 (.leaf [2035,4403]) (.node 27 (.leaf [5,1309]) (.leaf [7,935]))))) (.node 45 (.node 39 (.node 37 (.leaf []) (.leaf [41,268345])) (.node 41 (.leaf [1435,7667]) (.node 43 (.leaf [584045,25789]) (.leaf [16687,902615])))) (.node 51 (.node 49 (.leaf []) (.leaf [205,53669])) (.node 61 (.leaf [287,38335]) (.node 63 (.leaf [116809,128945]) (.leaf [83435,180523])))))) (.node 93 (.node 81 (.node 77 (.node 67 (.leaf [3157,3485]) (.leaf [2255,4879])) (.node 79 (.leaf [7585,1985753]) (.leaf [10619,1418395]))) (.node 87 (.node 85 (.leaf []) (.leaf [15785,697])) (.node 89 (.leaf [451,24395]) (.node 91 (.leaf [1517,9928765]) (.leaf [53095,283679]))))) (.node 113 (.node 103 (.node 101 (.leaf []) (.leaf [185,48433])) (.node 105 (.leaf [259,34595]) (.node 107 (.leaf [77,85]) (.leaf [55,119])))) (.node 117 (.node 115 (.leaf [37,242165]) (.leaf [1295,6919])) (.node 125 (.leaf []) (.node 127 (.leaf [385,17]) (.leaf [11,595])))))))

def item16_0 : Item := ([29,31,61,67,103,3,13,19,23],[43,47,53,59,71,79,5,7,11,17,37,41],[155383653],[3763,19451179,296308915,304041691,668447395,2056859563,10448511955,161962749247915])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item16_0OK : verify item16_0 = true := by
  unfold item16_0
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [29,31,61,67,103] [3,13,19,23] [43,47,53,59,71,79,5,7,11,17,37,41] [155383653]
      [7,11,17] 6449820052377 l16_0 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [43,47,53,59,71,79] [5,7,11,17,37,41] [29,31,61,67,103,3,13,19,23] [3763,19451179,296308915,304041691,668447395,2056859563,10448511955,161962749247915]
      [19,23,29,31] 351945054115719295 392861 r16_0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def l16_1 : JuniperPair.Tree := (.node 33 (.node 17 (.node 11 (.node 9 (.leaf []) (.leaf [1653])) (.node 13 (.leaf [319]) (.node 15 (.leaf [33]) (.leaf [19])))) (.node 27 (.node 25 (.leaf []) (.leaf [957])) (.node 29 (.leaf [551]) (.node 31 (.leaf [57]) (.leaf [11]))))) (.node 49 (.node 37 (.node 35 (.leaf [6061]) (.leaf [87])) (.node 39 (.leaf [1]) (.node 45 (.leaf [627]) (.leaf [])))) (.node 53 (.node 51 (.leaf [29]) (.leaf [18183])) (.node 55 (.leaf [209]) (.node 57 (.leaf [3]) (.leaf []))))))
def r16_1 : JuniperPair.Tree := (.node 65 (.node 33 (.node 17 (.node 9 (.node 5 (.node 3 (.leaf [561085]) (.leaf [1495])) (.node 7 (.leaf [112217]) (.leaf [299]))) (.node 13 (.node 11 (.leaf [2093]) (.leaf [16031])) (.node 15 (.leaf [10465]) (.leaf [80155])))) (.node 25 (.node 21 (.node 19 (.leaf [9061]) (.leaf [7])) (.node 23 (.leaf [45305]) (.leaf [35]))) (.node 29 (.node 27 (.leaf [5]) (.leaf [317135])) (.node 31 (.leaf [1]) (.leaf [63427]))))) (.node 49 (.node 41 (.node 37 (.node 35 (.leaf [205]) (.leaf [7735])) (.node 39 (.leaf [41]) (.leaf [1547]))) (.node 45 (.node 43 (.leaf [221]) (.leaf [287])) (.node 47 (.leaf [1105]) (.leaf [1435])))) (.node 57 (.node 53 (.node 51 (.leaf [85813]) (.leaf [391])) (.node 55 (.leaf [429065]) (.leaf [1955]))) (.node 61 (.node 59 (.leaf [13685]) (.leaf [61295])) (.node 63 (.leaf [2737]) (.leaf [12259])))))) (.node 97 (.node 81 (.node 73 (.node 69 (.node 67 (.leaf [13]) (.leaf [4879])) (.node 71 (.leaf [65]) (.leaf [24395]))) (.node 77 (.node 75 (.leaf [3485]) (.leaf [455])) (.node 79 (.leaf [697]) (.leaf [91])))) (.node 89 (.node 85 (.node 83 (.leaf [805]) (.leaf [1042015])) (.node 87 (.leaf [161]) (.leaf [208403]))) (.node 93 (.node 91 (.leaf [1458821]) (.leaf [23])) (.node 95 (.leaf [7294105]) (.leaf [115]))))) (.node 113 (.node 105 (.node 101 (.node 99 (.leaf [35581]) (.leaf [943])) (.node 103 (.leaf [177905]) (.leaf [4715]))) (.node 109 (.node 107 (.leaf [33005]) (.leaf [25415])) (.node 111 (.leaf [6601]) (.leaf [5083])))) (.node 121 (.node 117 (.node 115 (.leaf [85]) (.leaf [18655])) (.node 119 (.leaf [17]) (.leaf [3731]))) (.node 125 (.node 123 (.leaf [533]) (.leaf [119])) (.node 127 (.leaf [2665]) (.leaf [595])))))))

def item16_1 : Item := ([31,37,59,67,83,3,11,19,29],[43,47,53,61,71,73,5,7,13,17,23,41],[1460131],[1202495,310119695,1896385751,4946435039])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item16_1OK : verify item16_1 = true := by
  unfold item16_1
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [31,37,59,67,83] [3,11,19,29] [43,47,53,61,71,73,5,7,13,17,23,41] [1460131]
      [13,17,23] 6842800262199 l16_1 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [43,47,53,61,71,73] [5,7,13,17,23,41] [31,37,59,67,83,3,11,19,29] [1202495,310119695,1896385751,4946435039]
      [11,19,29,31] 247016086996764995 187889 r16_1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def page16 : List Item := [item16_0,item16_1]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem page16OK : page16.all verify = true := by
  simp [page16,item16_0OK,item16_1OK]

end JuniperDirect

namespace JuniperDirect

def l17_0 : JuniperPair.Tree := (.node 33 (.node 15 (.node 7 (.node 5 (.leaf [493]) (.leaf [])) (.node 11 (.leaf [51]) (.node 13 (.leaf [319]) (.leaf [33])))) (.node 25 (.node 19 (.leaf []) (.node 21 (.leaf [1479]) (.leaf [17]))) (.node 27 (.leaf [957]) (.node 31 (.leaf []) (.leaf [11]))))) (.node 47 (.node 39 (.node 37 (.leaf [29]) (.leaf [])) (.node 43 (.leaf [3]) (.node 45 (.leaf [5423]) (.leaf [561])))) (.node 57 (.node 51 (.leaf []) (.node 53 (.leaf [87]) (.leaf [1]))) (.node 59 (.leaf [16269]) (.node 63 (.leaf []) (.leaf [187]))))))
def r17_0 : JuniperPair.Tree := (.node 65 (.node 33 (.node 17 (.node 9 (.node 5 (.node 3 (.leaf [80845]) (.leaf [7])) (.node 7 (.leaf [319865]) (.leaf [299]))) (.node 13 (.node 11 (.leaf [5]) (.leaf [113183])) (.node 15 (.leaf [10465]) (.leaf [9139])))) (.node 25 (.node 21 (.node 19 (.leaf [63973]) (.leaf [1495])) (.node 23 (.leaf [16169]) (.leaf [35]))) (.node 29 (.node 27 (.leaf [2093]) (.leaf [45695])) (.node 31 (.leaf [1]) (.leaf [565915]))))) (.node 49 (.node 41 (.node 37 (.node 35 (.leaf [5957]) (.leaf [95])) (.node 39 (.leaf [481]) (.leaf [198835]))) (.node 45 (.node 43 (.leaf [133]) (.leaf [4255])) (.node 47 (.leaf [5681]) (.leaf [16835])))) (.node 57 (.node 53 (.node 51 (.leaf [2405]) (.leaf [39767])) (.node 55 (.leaf [29785]) (.leaf [19]))) (.node 61 (.node 59 (.leaf [28405]) (.leaf [3367])) (.node 63 (.leaf [665]) (.leaf [851])))))) (.node 97 (.node 81 (.node 73 (.node 69 (.node 67 (.leaf [805]) (.leaf [703])) (.node 71 (.leaf [65]) (.leaf [1471379]))) (.node 77 (.node 75 (.leaf [24605]) (.leaf [23])) (.node 79 (.leaf [1050985]) (.leaf [91])))) (.node 89 (.node 85 (.node 83 (.leaf [13]) (.leaf [7356895])) (.node 87 (.leaf [161]) (.leaf [3515]))) (.node 93 (.node 91 (.leaf [210197]) (.leaf [455])) (.node 95 (.leaf [4921]) (.leaf [115]))))) (.node 113 (.node 105 (.node 101 (.node 99 (.leaf [437]) (.leaf [1295])) (.node 103 (.leaf [1729]) (.leaf [55315]))) (.node 109 (.node 107 (.leaf [37]) (.leaf [15295])) (.node 111 (.leaf [77441]) (.leaf [1235])))) (.node 121 (.node 117 (.node 115 (.leaf [8645]) (.leaf [11063])) (.node 119 (.leaf [2185]) (.leaf [259]))) (.node 125 (.node 123 (.leaf [387205]) (.leaf [247])) (.node 127 (.leaf [185]) (.leaf [3059])))))))

def item17_0 : Item := ([31,47,59,61,113,3,11,17,29],[41,43,53,67,71,73,5,7,13,19,23,37],[31],[118121,5226065,647999465,1832652809,29799508193,30676860305,949219529153,14424706827545])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item17_0OK : verify item17_0 = true := by
  unfold item17_0
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [31,47,59,61,113] [3,11,17,29] [41,43,53,67,71,73,5,7,13,19,23,37] [31]
      [13,19,23] 9640081399971 l17_0 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [41,43,53,67,71,73] [5,7,13,19,23,37] [31,47,59,61,113,3,11,17,29] [118121,5226065,647999465,1832652809,29799508193,30676860305,949219529153,14424706827545]
      [11,17,29,31] 238714473289042205 168111 r17_0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def l17_1 : JuniperPair.Tree := (.node 33 (.node 17 (.node 9 (.node 5 (.node 3 (.leaf []) (.leaf [143])) (.node 7 (.leaf []) (.leaf [13299]))) (.node 13 (.node 11 (.leaf []) (.leaf [1023])) (.node 15 (.leaf []) (.leaf [11])))) (.node 25 (.node 21 (.node 19 (.leaf []) (.leaf [31])) (.node 23 (.leaf []) (.leaf [3]))) (.node 29 (.node 27 (.leaf []) (.leaf [39])) (.node 31 (.leaf []) (.leaf [403]))))) (.node 49 (.node 41 (.node 37 (.node 35 (.leaf [341]) (.leaf [])) (.node 39 (.leaf [33]) (.leaf []))) (.node 45 (.node 43 (.leaf [429]) (.leaf [])) (.node 47 (.leaf [4433]) (.leaf [])))) (.node 57 (.node 53 (.node 51 (.leaf [13]) (.leaf [])) (.node 55 (.leaf [1209]) (.leaf []))) (.node 61 (.node 59 (.leaf [93]) (.leaf [])) (.node 63 (.leaf [1]) (.leaf []))))))
def r17_1 : JuniperPair.Tree := (.node 63 (.node 31 (.node 15 (.node 7 (.node 3 (.leaf []) (.node 5 (.leaf [95,17255]) (.leaf []))) (.node 11 (.node 9 (.leaf [35,46835]) (.leaf [])) (.node 13 (.leaf [391,88711]) (.leaf [])))) (.node 23 (.node 19 (.node 17 (.leaf [52003,667]) (.leaf [13685,63365])) (.node 21 (.leaf []) (.leaf [37145,23345]))) (.node 27 (.node 25 (.leaf []) (.leaf [133,493])) (.node 29 (.leaf []) (.leaf [1,65569]))))) (.node 47 (.node 39 (.node 35 (.leaf []) (.node 37 (.leaf [260015,3335]) (.leaf []))) (.node 43 (.node 41 (.leaf [1955,443555]) (.leaf [])) (.node 45 (.leaf [7,9367]) (.leaf [])))) (.node 55 (.node 51 (.node 49 (.leaf [19,3451]) (.leaf [5,327845])) (.node 53 (.leaf []) (.leaf [665,2465]))) (.node 59 (.node 57 (.leaf []) (.leaf [7429,4669])) (.node 61 (.leaf []) (.leaf [2737,12673])))))) (.node 95 (.node 77 (.node 69 (.node 65 (.leaf []) (.node 67 (.leaf [2261,29]) (.leaf []))) (.node 73 (.node 71 (.leaf [17,3857]) (.leaf [])) (.node 75 (.leaf [805,1077205]) (.leaf [])))) (.node 87 (.node 83 (.node 79 (.leaf [2185,396865]) (.leaf [])) (.node 85 (.leaf [23,1508087]) (.leaf []))) (.node 91 (.node 89 (.leaf [3059,11339]) (.leaf [])) (.node 93 (.leaf [1615,1015]) (.leaf []))))) (.node 111 (.node 103 (.node 99 (.node 97 (.leaf [595,2755]) (.leaf [437,79373])) (.node 101 (.leaf []) (.leaf [161,215441]))) (.node 107 (.node 105 (.leaf []) (.leaf [85,19285])) (.node 109 (.leaf []) (.leaf [11305,145])))) (.node 121 (.node 117 (.node 115 (.leaf []) (.leaf [119,551])) (.node 119 (.leaf []) (.leaf [323,203]))) (.node 125 (.node 123 (.leaf []) (.leaf [15295,56695])) (.node 127 (.leaf []) (.leaf [115,7540435])))))))

def item17_1 : Item := ([53,59,61,71,73,3,11,13,31],[37,41,43,47,67,79,5,7,17,19,23,29],[142131],[346579,76741627,903572227,34397094619])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item17_1OK : verify item17_1 = true := by
  unfold item17_1
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [53,59,61,71,73] [3,11,13,31] [37,41,43,47,67,79,5,7,17,19,23,29] [142131]
      [19,23,29] 13147945981599 l17_1 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [37,41,43,47,67,79] [5,7,17,19,23,29] [53,59,61,71,73,3,11,13,31] [346579,76741627,903572227,34397094619]
      [3,11,13,31] 122363020499318935 13297 r17_1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def page17 : List Item := [item17_0,item17_1]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem page17OK : page17.all verify = true := by
  simp [page17,item17_0OK,item17_1OK]

end JuniperDirect

namespace JuniperDirect

def l18_0 : JuniperPair.Tree := (.node 35 (.node 19 (.node 11 (.node 5 (.leaf [69,493]) (.leaf [1,34017])) (.node 15 (.leaf [391,87]) (.node 17 (.leaf [51,667]) (.leaf [7429,1653])))) (.node 27 (.node 21 (.leaf []) (.node 23 (.leaf [969,12673]) (.leaf []))) (.node 29 (.leaf [1311,9367]) (.node 31 (.leaf []) (.leaf [19,646323]))))) (.node 53 (.node 45 (.node 39 (.leaf [23,1479]) (.node 41 (.leaf [3,11339]) (.leaf [1173,29]))) (.node 49 (.leaf [17,2001]) (.node 51 (.leaf []) (.leaf [22287,551])))) (.node 59 (.node 55 (.leaf []) (.node 57 (.leaf [323,38019]) (.leaf [437,28101]))) (.node 61 (.leaf []) (.node 63 (.leaf [57,215441]) (.leaf []))))))
def r18_0 : JuniperPair.Tree := (.node 65 (.node 33 (.node 13 (.node 7 (.node 5 (.leaf []) (.leaf [1705])) (.node 9 (.leaf [2387]) (.node 11 (.leaf [13]) (.leaf [455])))) (.node 21 (.node 17 (.leaf []) (.node 19 (.leaf [22165]) (.leaf [31031]))) (.node 29 (.leaf []) (.node 31 (.leaf [1]) (.leaf [35]))))) (.node 47 (.node 39 (.node 37 (.leaf []) (.leaf [65])) (.node 41 (.leaf [91]) (.node 43 (.leaf [341]) (.leaf [11935])))) (.node 55 (.node 49 (.leaf []) (.node 51 (.leaf [5]) (.leaf [7]))) (.node 61 (.leaf []) (.node 63 (.leaf [4433]) (.leaf [155155])))))) (.node 97 (.node 83 (.node 69 (.node 67 (.leaf [1085]) (.leaf [31])) (.node 77 (.leaf []) (.node 79 (.leaf [1001]) (.leaf [715])))) (.node 89 (.node 85 (.leaf []) (.node 87 (.leaf [14105]) (.leaf [403]))) (.node 91 (.leaf [77]) (.node 93 (.leaf [55]) (.leaf []))))) (.node 113 (.node 103 (.node 99 (.leaf [5005]) (.leaf [143])) (.node 109 (.leaf []) (.node 111 (.leaf [217]) (.leaf [155])))) (.node 121 (.node 117 (.leaf []) (.node 119 (.leaf [385]) (.leaf [11]))) (.node 123 (.leaf [2821]) (.node 127 (.leaf [2015]) (.leaf [])))))))

def item18_0 : Item := ([37,47,59,61,71,3,17,19,23,29],[41,43,53,67,73,83,5,7,11,13,31],[96773],[444215585])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item18_0OK : verify item18_0 = true := by
  unfold item18_0
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [37,47,59,61,71] [3,17,19,23,29] [41,43,53,67,73,83,5,7,11,13,31] [96773]
      [11,13,31] 287203275298713 l18_0 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [41,43,53,67,73,83] [5,7,11,13,31] [37,47,59,61,71,3,17,19,23,29] [444215585]
      [17,19,23,29] 5885315002451885 215439 r18_0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def l18_1 : JuniperPair.Tree := (.node 33 (.node 17 (.node 9 (.node 5 (.leaf [23,1479]) (.node 7 (.leaf [1,34017]) (.leaf []))) (.node 11 (.leaf [69,493]) (.node 15 (.leaf []) (.leaf [3,11339])))) (.node 25 (.node 21 (.leaf [1173,29]) (.node 23 (.leaf []) (.leaf [51,667]))) (.node 27 (.leaf []) (.node 29 (.leaf [391,87]) (.leaf [17,2001]))))) (.node 51 (.node 41 (.node 37 (.leaf [7429,1653]) (.node 39 (.leaf []) (.leaf [323,38019]))) (.node 43 (.leaf []) (.node 45 (.leaf [22287,551]) (.leaf [969,12673])))) (.node 57 (.node 53 (.leaf [1311,9367]) (.node 55 (.leaf [57,215441]) (.leaf []))) (.node 59 (.leaf [437,28101]) (.node 63 (.leaf []) (.leaf [19,646323]))))))
def r18_1 : JuniperPair.Tree := (.node 65 (.node 29 (.node 17 (.node 13 (.node 3 (.leaf [14245]) (.leaf [407])) (.node 15 (.leaf [1]) (.leaf [35]))) (.node 23 (.node 21 (.leaf []) (.leaf [2849])) (.node 25 (.leaf [2035]) (.node 27 (.leaf [5]) (.leaf [7]))))) (.node 49 (.node 39 (.node 37 (.leaf []) (.leaf [1001])) (.node 41 (.leaf [715]) (.node 43 (.leaf [2405]) (.leaf [3367])))) (.node 53 (.node 51 (.leaf [5005]) (.leaf [143])) (.node 61 (.leaf []) (.node 63 (.leaf [481]) (.leaf [16835])))))) (.node 99 (.node 79 (.node 71 (.node 67 (.leaf [13]) (.leaf [455])) (.node 77 (.leaf []) (.leaf [185185]))) (.node 87 (.node 85 (.leaf [5291]) (.leaf [65])) (.node 89 (.leaf [91]) (.node 91 (.leaf [37037]) (.leaf [26455]))))) (.node 111 (.node 103 (.node 101 (.leaf []) (.leaf [185])) (.node 105 (.leaf [259]) (.node 107 (.leaf [77]) (.leaf [55])))) (.node 115 (.node 113 (.leaf []) (.leaf [37])) (.node 125 (.leaf [1295]) (.node 127 (.leaf [385]) (.leaf [11])))))))

def item18_1 : Item := ([31,47,67,71,73,3,17,19,23,29],[41,43,53,59,61,79,5,7,11,13,37],[],[16835,1666691])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item18_1OK : verify item18_1 = true := by
  unfold item18_1
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [31,47,67,71,73] [3,17,19,23,29] [41,43,53,59,61,79,5,7,11,13,37] []
      [7,11,13] 327013117788471 l18_1 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [41,43,53,59,61,79] [5,7,11,13,37] [31,47,67,71,73,3,17,19,23,29] [16835,1666691]
      [19,23,29,31] 4919748768950015 392861 r18_1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def l18_2 : JuniperPair.Tree := (.node 33 (.node 15 (.node 9 (.node 3 (.leaf [69,10013]) (.node 7 (.leaf []) (.leaf [3,230299]))) (.node 11 (.leaf []) (.node 13 (.leaf [391,1767]) (.leaf [17,40641])))) (.node 23 (.node 19 (.leaf []) (.node 21 (.leaf [22287,31]) (.leaf [969,713]))) (.node 27 (.node 25 (.leaf []) (.leaf [437,1581])) (.node 31 (.leaf []) (.leaf [19,36363]))))) (.node 49 (.node 39 (.node 35 (.leaf []) (.node 37 (.leaf [23,30039]) (.leaf [1,690897]))) (.node 43 (.node 41 (.leaf []) (.leaf [1173,589])) (.node 47 (.leaf []) (.leaf [51,13547])))) (.node 57 (.node 51 (.leaf [7429,93]) (.node 55 (.leaf []) (.leaf [323,2139]))) (.node 61 (.node 59 (.leaf []) (.leaf [1311,527])) (.node 63 (.leaf [57,12121]) (.leaf []))))))
def r18_2 : JuniperPair.Tree := (.node 63 (.node 31 (.node 15 (.node 7 (.node 5 (.leaf []) (.leaf [2233])) (.node 11 (.leaf [1595]) (.node 13 (.leaf []) (.leaf [1001])))) (.node 23 (.node 19 (.leaf [715]) (.node 21 (.leaf []) (.leaf [377]))) (.node 25 (.leaf [13195]) (.node 29 (.leaf []) (.leaf [1]))))) (.node 45 (.node 39 (.node 33 (.leaf [35]) (.node 35 (.leaf [5005]) (.leaf [143]))) (.node 41 (.leaf []) (.node 43 (.leaf [11165]) (.leaf [319])))) (.node 53 (.node 49 (.leaf []) (.node 51 (.leaf [5]) (.leaf [7]))) (.node 57 (.leaf []) (.node 59 (.leaf [1885]) (.leaf [2639])))))) (.node 95 (.node 77 (.node 71 (.node 65 (.leaf []) (.node 67 (.leaf [29]) (.leaf [1015]))) (.node 73 (.leaf []) (.node 75 (.leaf [13]) (.leaf [455])))) (.node 85 (.node 81 (.leaf []) (.node 83 (.leaf [29029]) (.leaf [20735]))) (.node 89 (.leaf []) (.node 91 (.leaf [77]) (.leaf [55]))))) (.node 115 (.node 107 (.node 101 (.leaf []) (.node 103 (.leaf [65]) (.leaf [91]))) (.node 109 (.leaf []) (.node 111 (.leaf [145]) (.leaf [203])))) (.node 121 (.node 117 (.leaf []) (.node 119 (.leaf [385]) (.leaf [11]))) (.node 125 (.leaf []) (.node 127 (.leaf [145145]) (.leaf [4147])))))))

def item18_2 : Item := ([37,43,59,61,89,3,17,19,23,31],[41,47,53,67,71,79,5,7,11,13,29],[],[])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item18_2OK : verify item18_2 = true := by
  unfold item18_2
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [37,43,59,61,89] [3,17,19,23,31] [41,47,53,67,71,79,5,7,11,13,29] []
      [11,13,29] 352091337166497 l18_2 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [41,47,53,67,71,79] [5,7,11,13,29] [37,43,59,61,89,3,17,19,23,31] []
      [17,19,23,31] 5570830012732985 230297 r18_2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def page18 : List Item := [item18_0,item18_1,item18_2]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem page18OK : page18.all verify = true := by
  simp [page18,item18_0OK,item18_1OK,item18_2OK]

end JuniperDirect

namespace JuniperDirect

def l19_0 : JuniperPair.Tree := (.node 33 (.node 17 (.node 9 (.node 5 (.node 3 (.leaf [221]) (.leaf [27183])) (.node 7 (.leaf [20553]) (.leaf [280891]))) (.node 13 (.node 11 (.leaf [1581]) (.leaf [21607])) (.node 15 (.leaf [17]) (.leaf [2091])))) (.node 25 (.node 21 (.node 19 (.leaf [3813]) (.leaf [31])) (.node 23 (.leaf [41]) (.leaf [3]))) (.node 29 (.node 27 (.leaf [533]) (.leaf [39])) (.node 31 (.leaf [49569]) (.leaf [403]))))) (.node 49 (.node 41 (.node 37 (.node 35 (.leaf [64821]) (.leaf [527])) (.node 39 (.leaf [697]) (.leaf [51]))) (.node 45 (.node 43 (.leaf [9061]) (.leaf [663])) (.node 47 (.leaf [842673]) (.leaf [6851])))) (.node 57 (.node 53 (.node 51 (.leaf [13]) (.leaf [1599])) (.node 55 (.leaf [1209]) (.leaf [16523]))) (.node 61 (.node 59 (.leaf [93]) (.leaf [1271])) (.node 63 (.leaf [1]) (.leaf [123]))))))
def r19_0 : JuniperPair.Tree := (.node 65 (.node 31 (.node 15 (.node 7 (.node 3 (.leaf []) (.node 5 (.leaf [95]) (.leaf [1265]))) (.node 9 (.leaf []) (.node 11 (.leaf [133]) (.leaf [])))) (.node 23 (.node 17 (.leaf [1771]) (.node 19 (.leaf [5]) (.leaf []))) (.node 27 (.node 25 (.leaf [24035]) (.leaf [])) (.node 29 (.leaf [7]) (.leaf [33649]))))) (.node 47 (.node 39 (.node 33 (.leaf []) (.node 35 (.leaf [168245]) (.leaf []))) (.node 43 (.node 41 (.leaf [35]) (.leaf [])) (.node 45 (.leaf [4807]) (.leaf [1])))) (.node 55 (.node 51 (.leaf []) (.node 53 (.leaf [8855]) (.leaf [665]))) (.node 59 (.node 57 (.leaf []) (.leaf [253])) (.node 63 (.leaf []) (.leaf [19])))))) (.node 95 (.node 79 (.node 71 (.node 67 (.leaf []) (.node 69 (.leaf [23]) (.leaf [209]))) (.node 73 (.leaf []) (.node 75 (.leaf [805]) (.leaf [])))) (.node 87 (.node 81 (.leaf [7315]) (.node 83 (.leaf [437]) (.leaf []))) (.node 91 (.node 89 (.leaf [11]) (.leaf [])) (.node 93 (.leaf [15295]) (.leaf [385]))))) (.node 111 (.node 103 (.node 97 (.leaf []) (.node 99 (.leaf [77]) (.leaf []))) (.node 107 (.node 105 (.leaf [3059]) (.leaf [])) (.node 109 (.leaf [55]) (.leaf [2185])))) (.node 119 (.node 115 (.leaf []) (.node 117 (.leaf [1463]) (.leaf [161]))) (.node 123 (.node 121 (.leaf []) (.leaf [1045])) (.node 127 (.leaf []) (.leaf [115])))))))

def item19_0 : Item := ([43,47,59,67,71,3,13,17,31,41],[29,37,53,61,79,89,5,7,11,19,23],[514455279],[1781383,1829719])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item19_0OK : verify item19_0 = true := by
  unfold item19_0
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [43,47,59,67,71] [3,13,17,31,41] [29,37,53,61,79,89,5,7,11,19,23] [514455279]
      [19,23,29] 477980914174179 l19_0 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [29,37,53,61,79,89] [5,7,11,19,23] [43,47,59,67,71,3,13,17,31,41] [1781383,1829719]
      [3,13,17,31] 4103596880430355 20551 r19_0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def l19_1 : JuniperPair.Tree := (.node 33 (.node 17 (.node 9 (.node 5 (.node 3 (.leaf [221]) (.leaf [27183])) (.node 7 (.leaf [20553]) (.leaf [280891]))) (.node 13 (.node 11 (.leaf [1581]) (.leaf [21607])) (.node 15 (.leaf [17]) (.leaf [2091])))) (.node 25 (.node 21 (.node 19 (.leaf [3813]) (.leaf [31])) (.node 23 (.leaf [41]) (.leaf [3]))) (.node 29 (.node 27 (.leaf [533]) (.leaf [39])) (.node 31 (.leaf [49569]) (.leaf [403]))))) (.node 49 (.node 41 (.node 37 (.node 35 (.leaf [64821]) (.leaf [527])) (.node 39 (.leaf [697]) (.leaf [51]))) (.node 45 (.node 43 (.leaf [9061]) (.leaf [663])) (.node 47 (.leaf [842673]) (.leaf [6851])))) (.node 57 (.node 53 (.node 51 (.leaf [13]) (.leaf [1599])) (.node 55 (.leaf [1209]) (.leaf [16523]))) (.node 61 (.node 59 (.leaf [93]) (.leaf [1271])) (.node 63 (.leaf [1]) (.leaf [123]))))))
def r19_1 : JuniperPair.Tree := (.node 65 (.node 31 (.node 15 (.node 7 (.node 3 (.leaf []) (.node 5 (.leaf [95]) (.leaf [1265]))) (.node 9 (.leaf []) (.node 11 (.leaf [133]) (.leaf [])))) (.node 23 (.node 17 (.leaf [1771]) (.node 19 (.leaf [5]) (.leaf []))) (.node 27 (.node 25 (.leaf [24035]) (.leaf [])) (.node 29 (.leaf [7]) (.leaf [33649]))))) (.node 47 (.node 39 (.node 33 (.leaf []) (.node 35 (.leaf [168245]) (.leaf []))) (.node 43 (.node 41 (.leaf [35]) (.leaf [])) (.node 45 (.leaf [4807]) (.leaf [1])))) (.node 55 (.node 51 (.leaf []) (.node 53 (.leaf [8855]) (.leaf [665]))) (.node 59 (.node 57 (.leaf []) (.leaf [253])) (.node 63 (.leaf []) (.leaf [19])))))) (.node 95 (.node 79 (.node 71 (.node 67 (.leaf []) (.node 69 (.leaf [23]) (.leaf [209]))) (.node 73 (.leaf []) (.node 75 (.leaf [805]) (.leaf [])))) (.node 87 (.node 81 (.leaf [7315]) (.node 83 (.leaf [437]) (.leaf []))) (.node 91 (.node 89 (.leaf [11]) (.leaf [])) (.node 93 (.leaf [15295]) (.leaf [385]))))) (.node 111 (.node 103 (.node 97 (.leaf []) (.node 99 (.leaf [77]) (.leaf []))) (.node 107 (.node 105 (.leaf [3059]) (.leaf [])) (.node 109 (.leaf [55]) (.leaf [2185])))) (.node 119 (.node 115 (.leaf []) (.node 117 (.leaf [1463]) (.leaf [161]))) (.node 123 (.node 121 (.leaf []) (.leaf [1045])) (.node 127 (.leaf []) (.leaf [115])))))))

def item19_1 : Item := ([43,47,59,67,73,3,13,17,31,41],[29,37,53,61,79,89,5,7,11,19,23],[528946977],[1829719])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item19_1OK : verify item19_1 = true := by
  unfold item19_1
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [43,47,59,67,73] [3,13,17,31,41] [29,37,53,61,79,89,5,7,11,19,23] [528946977]
      [19,23,29] 491445165277677 l19_1 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [29,37,53,61,79,89] [5,7,11,19,23] [43,47,59,67,73,3,13,17,31,41] [1829719]
      [3,13,17,31] 4103596880430355 20551 r19_1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def l19_2 : JuniperPair.Tree := (.node 33 (.node 17 (.node 9 (.node 5 (.node 3 (.leaf [221]) (.leaf [27183])) (.node 7 (.leaf [20553]) (.leaf [280891]))) (.node 13 (.node 11 (.leaf [1581]) (.leaf [21607])) (.node 15 (.leaf [17]) (.leaf [2091])))) (.node 25 (.node 21 (.node 19 (.leaf [3813]) (.leaf [31])) (.node 23 (.leaf [41]) (.leaf [3]))) (.node 29 (.node 27 (.leaf [533]) (.leaf [39])) (.node 31 (.leaf [49569]) (.leaf [403]))))) (.node 49 (.node 41 (.node 37 (.node 35 (.leaf [64821]) (.leaf [527])) (.node 39 (.leaf [697]) (.leaf [51]))) (.node 45 (.node 43 (.leaf [9061]) (.leaf [663])) (.node 47 (.leaf [842673]) (.leaf [6851])))) (.node 57 (.node 53 (.node 51 (.leaf [13]) (.leaf [1599])) (.node 55 (.leaf [1209]) (.leaf [16523]))) (.node 61 (.node 59 (.leaf [93]) (.leaf [1271])) (.node 63 (.leaf [1]) (.leaf [123]))))))
def r19_2 : JuniperPair.Tree := (.node 65 (.node 31 (.node 15 (.node 7 (.node 3 (.leaf []) (.node 5 (.leaf [95]) (.leaf [1265]))) (.node 9 (.leaf []) (.node 11 (.leaf [133]) (.leaf [])))) (.node 23 (.node 17 (.leaf [1771]) (.node 19 (.leaf [5]) (.leaf []))) (.node 27 (.node 25 (.leaf [24035]) (.leaf [])) (.node 29 (.leaf [7]) (.leaf [33649]))))) (.node 47 (.node 39 (.node 33 (.leaf []) (.node 35 (.leaf [168245]) (.leaf []))) (.node 43 (.node 41 (.leaf [35]) (.leaf [])) (.node 45 (.leaf [4807]) (.leaf [1])))) (.node 55 (.node 51 (.leaf []) (.node 53 (.leaf [8855]) (.leaf [665]))) (.node 59 (.node 57 (.leaf []) (.leaf [253])) (.node 63 (.leaf []) (.leaf [19])))))) (.node 95 (.node 79 (.node 71 (.node 67 (.leaf []) (.node 69 (.leaf [23]) (.leaf [209]))) (.node 73 (.leaf []) (.node 75 (.leaf [805]) (.leaf [])))) (.node 87 (.node 81 (.leaf [7315]) (.node 83 (.leaf [437]) (.leaf []))) (.node 91 (.node 89 (.leaf [11]) (.leaf [])) (.node 93 (.leaf [15295]) (.leaf [385]))))) (.node 111 (.node 103 (.node 97 (.leaf []) (.node 99 (.leaf [77]) (.leaf []))) (.node 107 (.node 105 (.leaf [3059]) (.leaf [])) (.node 109 (.leaf [55]) (.leaf [2185])))) (.node 119 (.node 115 (.leaf []) (.node 117 (.leaf [1463]) (.leaf [161]))) (.node 123 (.node 121 (.leaf []) (.leaf [1045])) (.node 127 (.leaf []) (.leaf [115])))))))

def item19_2 : Item := ([43,47,59,71,73,3,13,17,31,41],[29,37,53,61,79,89,5,7,11,19,23],[560525901],[1829719,107230255])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item19_2OK : verify item19_2 = true := by
  unfold item19_2
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [43,47,59,71,73] [3,13,17,31,41] [29,37,53,61,79,89,5,7,11,19,23] [560525901]
      [19,23,29] 520785175145001 l19_2 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [29,37,53,61,79,89] [5,7,11,19,23] [43,47,59,71,73,3,13,17,31,41] [1829719,107230255]
      [3,13,17,31] 4103596880430355 20551 r19_2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def l19_3 : JuniperPair.Tree := (.node 33 (.node 15 (.node 9 (.node 3 (.leaf [69,2109]) (.node 7 (.leaf []) (.leaf [19,851]))) (.node 11 (.leaf []) (.node 13 (.leaf [39,630591]) (.leaf [5681,481])))) (.node 23 (.node 19 (.leaf []) (.node 21 (.leaf [1311,111]) (.leaf [1,16169]))) (.node 27 (.node 25 (.leaf []) (.leaf [741,33189])) (.node 31 (.leaf []) (.leaf [299,9139]))))) (.node 49 (.node 39 (.node 35 (.leaf []) (.node 37 (.leaf [247,11063]) (.leaf [897,27417]))) (.node 43 (.node 41 (.leaf []) (.leaf [437,37])) (.node 47 (.leaf []) (.leaf [3,48507])))) (.node 57 (.node 51 (.leaf [13,210197]) (.node 55 (.leaf []) (.leaf [17043,1443]))) (.node 61 (.node 59 (.leaf []) (.leaf [23,703])) (.node 63 (.leaf [57,2553]) (.leaf []))))))
def r19_3 : JuniperPair.Tree := (.node 65 (.node 31 (.node 13 (.node 7 (.node 5 (.leaf [29]) (.leaf [])) (.node 9 (.leaf [1595]) (.node 11 (.leaf []) (.leaf [1015])))) (.node 23 (.node 19 (.leaf [2233]) (.node 21 (.leaf [5423]) (.leaf [2465]))) (.node 25 (.leaf []) (.node 27 (.leaf [189805]) (.leaf []))))) (.node 47 (.node 39 (.node 33 (.leaf [3451]) (.node 35 (.leaf [77]) (.leaf []))) (.node 43 (.leaf [35]) (.node 45 (.leaf [55]) (.leaf [1])))) (.node 57 (.node 51 (.leaf []) (.node 53 (.leaf [119]) (.leaf [6545]))) (.node 61 (.leaf [85]) (.node 63 (.leaf []) (.leaf [187])))))) (.node 99 (.node 81 (.node 73 (.node 67 (.leaf []) (.node 69 (.leaf [17255]) (.leaf [37961]))) (.node 77 (.leaf [493]) (.node 79 (.leaf []) (.leaf [27115])))) (.node 91 (.node 83 (.leaf [11165]) (.node 87 (.leaf []) (.leaf [203]))) (.node 93 (.leaf [319]) (.node 95 (.leaf [145]) (.leaf []))))) (.node 113 (.node 105 (.node 101 (.leaf [935]) (.node 103 (.leaf [17]) (.leaf []))) (.node 107 (.leaf [1309]) (.node 111 (.leaf []) (.leaf [595])))) (.node 121 (.node 117 (.leaf [5]) (.node 119 (.leaf []) (.leaf [11]))) (.node 123 (.leaf []) (.node 125 (.leaf [7]) (.leaf [385])))))))

def item19_3 : Item := ([43,47,71,73,83,3,13,19,23,37],[31,41,53,59,61,67,5,7,11,17,29],[3037219],[220519745495])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item19_3OK : verify item19_3 = true := by
  unfold item19_3
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [43,47,71,73,83] [3,13,19,23,37] [31,41,53,59,61,67,5,7,11,17,29] [3037219]
      [17,29,31] 548243362943679 l19_3 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [31,41,53,59,61,67] [5,7,11,17,29] [43,47,71,73,83,3,13,19,23,37] [220519745495]
      [3,13,19,23] 3083086561765595 17041 r19_3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def page19 : List Item := [item19_0,item19_1,item19_2,item19_3]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem page19OK : page19.all verify = true := by
  simp [page19,item19_0OK,item19_1OK,item19_2OK,item19_3OK]

end JuniperDirect

namespace JuniperDirect

def l20_0 : JuniperPair.Tree := (.node 63 (.node 31 (.node 15 (.node 5 (.node 3 (.leaf []) (.leaf [1479])) (.node 9 (.leaf [17081]) (.node 11 (.leaf [493]) (.leaf [])))) (.node 23 (.node 17 (.leaf [51243]) (.node 21 (.leaf [589]) (.leaf []))) (.node 27 (.leaf [51]) (.node 29 (.leaf [1767]) (.leaf [17]))))) (.node 45 (.node 39 (.node 33 (.leaf []) (.node 35 (.leaf [1653]) (.leaf []))) (.node 41 (.leaf [15283]) (.node 43 (.leaf []) (.leaf [551])))) (.node 55 (.node 51 (.leaf [45849]) (.node 53 (.leaf [527]) (.leaf [57]))) (.node 57 (.leaf []) (.node 61 (.leaf [1581]) (.leaf [])))))) (.node 93 (.node 79 (.node 71 (.node 67 (.leaf [19]) (.node 69 (.leaf [30039]) (.leaf [1]))) (.node 73 (.leaf []) (.node 77 (.leaf [10013]) (.leaf [])))) (.node 87 (.node 81 (.leaf [3]) (.node 83 (.leaf [29]) (.leaf []))) (.node 89 (.leaf [871131]) (.node 91 (.leaf []) (.leaf [87]))))) (.node 111 (.node 103 (.node 97 (.leaf [290377]) (.node 101 (.leaf [93]) (.leaf []))) (.node 107 (.leaf [323]) (.node 109 (.leaf [31]) (.leaf [969])))) (.node 121 (.node 115 (.leaf []) (.node 117 (.leaf [9367]) (.leaf [2697]))) (.node 123 (.leaf [28101]) (.node 127 (.leaf []) (.leaf [899])))))))
def r20_0 : JuniperPair.Tree := (.node 33 (.node 17 (.node 9 (.node 5 (.node 3 (.leaf [2093]) (.leaf [1495])) (.node 7 (.leaf [10465]) (.leaf [299]))) (.node 13 (.node 11 (.leaf [5]) (.leaf [7])) (.node 15 (.leaf [1]) (.leaf [35])))) (.node 25 (.node 21 (.node 19 (.leaf [5005]) (.leaf [143])) (.node 23 (.leaf [1001]) (.leaf [715]))) (.node 29 (.node 27 (.leaf [253]) (.leaf [8855])) (.node 31 (.leaf [1265]) (.leaf [1771]))))) (.node 49 (.node 41 (.node 37 (.node 35 (.leaf [13]) (.leaf [455])) (.node 39 (.leaf [65]) (.leaf [91]))) (.node 45 (.node 43 (.leaf [805]) (.leaf [23])) (.node 47 (.leaf [161]) (.leaf [115])))) (.node 57 (.node 53 (.node 51 (.leaf [16445]) (.leaf [23023])) (.node 55 (.leaf [3289]) (.leaf [115115]))) (.node 61 (.node 59 (.leaf [77]) (.leaf [55])) (.node 63 (.leaf [385]) (.leaf [11]))))))

def item20_0 : Item := ([37,43,61,71,73,79,3,17,19,29,31],[41,47,53,59,67,5,7,11,13,23],[55035274648773],[934973])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item20_0OK : verify item20_0 = true := by
  unfold item20_0
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [37,43,61,71,73,79] [3,17,19,29,31] [41,47,53,59,67,5,7,11,13,23] [55035274648773]
      [7,11,13,23] 34617187754078217 l20_0 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [41,47,53,59,67] [5,7,11,13,23] [37,43,61,71,73,79,3,17,19,29,31] [934973]
      [19,29,31] 46474670186945 17079 r20_0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def page20 : List Item := [item20_0]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem page20OK : page20.all verify = true := by
  simp [page20,item20_0OK]

end JuniperDirect

namespace JuniperDirect

def l21_0 : JuniperPair.Tree := (.node 69 (.node 33 (.node 17 (.node 5 (.node 3 (.leaf [69]) (.leaf [11951])) (.node 9 (.leaf []) (.node 11 (.leaf [2109]) (.leaf [391])))) (.node 23 (.node 21 (.leaf []) (.leaf [969])) (.node 29 (.leaf [851]) (.node 31 (.leaf [43401]) (.leaf [19]))))) (.node 49 (.node 39 (.node 37 (.leaf []) (.leaf [1])) (.node 45 (.leaf [824619]) (.node 47 (.leaf [16169]) (.leaf [51])))) (.node 53 (.node 51 (.leaf [7429]) (.leaf [111])) (.node 57 (.leaf []) (.node 59 (.leaf [629]) (.leaf [1311])))))) (.node 97 (.node 81 (.node 73 (.node 71 (.leaf [274873]) (.leaf [3])) (.node 77 (.leaf []) (.node 79 (.leaf [17]) (.leaf [48507])))) (.node 89 (.node 83 (.leaf [37]) (.leaf [22287])) (.node 91 (.leaf [437]) (.node 93 (.leaf [1887]) (.leaf []))))) (.node 117 (.node 105 (.node 99 (.leaf [35853]) (.leaf [23])) (.node 107 (.leaf [1173]) (.node 109 (.leaf [703]) (.leaf [])))) (.node 121 (.node 119 (.leaf [2553]) (.leaf [323])) (.node 125 (.leaf []) (.node 127 (.leaf [57]) (.leaf [14467])))))))
def r21_0 : JuniperPair.Tree := (.node 33 (.node 17 (.node 9 (.node 5 (.node 3 (.leaf [29]) (.leaf [1015])) (.node 7 (.leaf [2233]) (.leaf [1595]))) (.node 13 (.node 11 (.leaf [13]) (.leaf [455])) (.node 15 (.leaf [1001]) (.leaf [715])))) (.node 25 (.node 21 (.node 19 (.leaf [29029]) (.leaf [20735])) (.node 23 (.leaf [377]) (.leaf [13195]))) (.node 29 (.node 27 (.leaf [77]) (.leaf [55])) (.node 31 (.leaf [1]) (.leaf [35]))))) (.node 49 (.node 41 (.node 37 (.node 35 (.leaf [5005]) (.leaf [143])) (.node 39 (.leaf [65]) (.leaf [91]))) (.node 45 (.node 43 (.leaf [11165]) (.leaf [319])) (.node 47 (.leaf [145]) (.leaf [203])))) (.node 57 (.node 53 (.node 51 (.leaf [5]) (.leaf [7])) (.node 55 (.leaf [385]) (.leaf [11]))) (.node 61 (.node 59 (.leaf [1885]) (.leaf [2639])) (.node 63 (.leaf [145145]) (.leaf [4147]))))))

def item21_0 : Item := ([43,47,61,67,71,83,3,17,19,23,37],[31,41,53,59,73,5,7,11,13,29],[183741001,971577561],[22340197957])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item21_0OK : verify item21_0 = true := by
  unfold item21_0
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [43,47,61,67,71,83] [3,17,19,23,37] [31,41,53,59,73,5,7,11,13,29] [183741001,971577561]
      [11,13,29,31] 40138462185420309 l21_0 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [31,41,53,59,73] [5,7,11,13,29] [43,47,61,67,71,83,3,17,19,23,37] [22340197957]
      [17,19,23] 42111273148945 7427 r21_0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def l21_1 : JuniperPair.Tree := (.node 61 (.node 33 (.node 13 (.node 5 (.node 3 (.leaf [69]) (.leaf [11951])) (.node 9 (.leaf []) (.node 11 (.leaf [2109]) (.leaf [391])))) (.node 25 (.node 21 (.leaf []) (.node 23 (.leaf [969]) (.leaf [851]))) (.node 29 (.leaf []) (.node 31 (.leaf [43401]) (.leaf [19]))))) (.node 47 (.node 39 (.node 37 (.leaf []) (.leaf [1])) (.node 41 (.leaf [824619]) (.node 45 (.leaf []) (.leaf [16169])))) (.node 53 (.node 49 (.leaf [51]) (.node 51 (.leaf [7429]) (.leaf [111]))) (.node 57 (.leaf []) (.node 59 (.leaf [629]) (.leaf [1311])))))) (.node 93 (.node 79 (.node 71 (.node 69 (.leaf []) (.leaf [274873])) (.node 73 (.leaf [3]) (.node 77 (.leaf []) (.leaf [17])))) (.node 85 (.node 81 (.leaf [48507]) (.node 83 (.leaf [37]) (.leaf [22287]))) (.node 89 (.leaf []) (.node 91 (.leaf [437]) (.leaf [1887]))))) (.node 109 (.node 101 (.node 97 (.leaf []) (.node 99 (.leaf [35853]) (.leaf [23]))) (.node 105 (.leaf []) (.node 107 (.leaf [1173]) (.leaf [703])))) (.node 121 (.node 117 (.leaf []) (.node 119 (.leaf [2553]) (.leaf [323]))) (.node 125 (.leaf []) (.node 127 (.leaf [57]) (.leaf [14467])))))))
def r21_1 : JuniperPair.Tree := (.node 33 (.node 17 (.node 9 (.node 5 (.node 3 (.leaf [29]) (.leaf [1015])) (.node 7 (.leaf [2233]) (.leaf [1595]))) (.node 13 (.node 11 (.leaf [13]) (.leaf [455])) (.node 15 (.leaf [1001]) (.leaf [715])))) (.node 25 (.node 21 (.node 19 (.leaf [29029]) (.leaf [20735])) (.node 23 (.leaf [377]) (.leaf [13195]))) (.node 29 (.node 27 (.leaf [77]) (.leaf [55])) (.node 31 (.leaf [1]) (.leaf [35]))))) (.node 49 (.node 41 (.node 37 (.node 35 (.leaf [5005]) (.leaf [143])) (.node 39 (.leaf [65]) (.leaf [91]))) (.node 45 (.node 43 (.leaf [11165]) (.leaf [319])) (.node 47 (.leaf [145]) (.leaf [203])))) (.node 57 (.node 53 (.node 51 (.leaf [5]) (.leaf [7])) (.node 55 (.leaf [385]) (.leaf [11]))) (.node 61 (.node 59 (.leaf [1885]) (.leaf [2639])) (.node 63 (.leaf [145145]) (.leaf [4147]))))))

def item21_1 : Item := ([43,47,61,67,71,89,3,17,19,23,37],[31,41,53,59,73,5,7,11,13,29],[8643,197023483],[22340197957])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item21_1OK : verify item21_1 = true := by
  unfold item21_1
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [43,47,61,67,71,89] [3,17,19,23,37] [31,41,53,59,73,5,7,11,13,29] [8643,197023483]
      [11,13,29,31] 43040037765089247 l21_1 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [31,41,53,59,73] [5,7,11,13,29] [43,47,61,67,71,89,3,17,19,23,37] [22340197957]
      [17,19,23] 42111273148945 7427 r21_1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def l21_2 : JuniperPair.Tree := (.node 65 (.node 35 (.node 17 (.node 9 (.node 7 (.leaf [69]) (.leaf [851])) (.node 15 (.leaf [74037]) (.leaf [667]))) (.node 25 (.node 23 (.leaf [26013]) (.leaf [320827])) (.node 27 (.leaf [33189]) (.node 31 (.leaf []) (.leaf [299]))))) (.node 53 (.node 43 (.node 37 (.leaf [111]) (.leaf [1])) (.node 45 (.leaf [87]) (.node 51 (.leaf [1073]) (.leaf [41847])))) (.node 59 (.node 57 (.leaf [377]) (.leaf [])) (.node 61 (.leaf [39]) (.node 63 (.leaf [481]) (.leaf [])))))) (.node 97 (.node 79 (.node 71 (.node 67 (.leaf [13949]) (.leaf [])) (.node 73 (.leaf [1131]) (.leaf [13]))) (.node 87 (.node 81 (.leaf [1443]) (.leaf [37])) (.node 89 (.leaf [3]) (.node 95 (.leaf [29]) (.leaf [3219]))))) (.node 109 (.node 101 (.node 99 (.leaf []) (.leaf [8671])) (.node 103 (.leaf [962481]) (.node 107 (.leaf []) (.leaf [11063])))) (.node 117 (.node 115 (.leaf [897]) (.leaf [23])) (.node 123 (.leaf [2553]) (.node 125 (.leaf [24679]) (.leaf [2001])))))))
def r21_2 : JuniperPair.Tree := (.node 31 (.node 15 (.node 7 (.node 5 (.leaf []) (.leaf [1,209])) (.node 11 (.leaf [35,7315]) (.node 13 (.leaf []) (.leaf [6545,11305])))) (.node 23 (.node 17 (.leaf [187,323]) (.node 19 (.leaf [1309,2261]) (.leaf [935,1615]))) (.node 25 (.leaf []) (.node 27 (.leaf [5,1045]) (.leaf [7,1463]))))) (.node 45 (.node 37 (.node 33 (.leaf []) (.node 35 (.leaf [77,133]) (.leaf [55,95]))) (.node 41 (.leaf []) (.node 43 (.leaf [85,17765]) (.leaf [119,24871])))) (.node 57 (.node 53 (.leaf []) (.node 55 (.leaf [17,3553]) (.leaf [595,124355]))) (.node 61 (.leaf []) (.node 63 (.leaf [385,665]) (.leaf [11,19]))))))

def item21_2 : Item := ([43,47,59,71,73,83,3,13,23,29,37],[31,41,53,61,67,5,7,11,17,19],[8319,193276271],[2448787355])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item21_2OK : verify item21_2 = true := by
  unfold item21_2
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [43,47,59,71,73,83] [3,13,23,29,37] [31,41,53,61,67,5,7,11,17,19] [8319,193276271]
      [11,17,19,31] 49370757578770251 l21_2 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [31,41,53,61,67] [5,7,11,17,19] [43,47,59,71,73,83,3,13,23,29,37] [2448787355]
      [13,23,29] 34236496010255 8669 r21_2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def l21_3 : JuniperPair.Tree := (.node 65 (.node 37 (.node 17 (.node 9 (.node 7 (.leaf [69]) (.leaf [851])) (.node 11 (.leaf [74037]) (.node 15 (.leaf []) (.leaf [667])))) (.node 27 (.node 23 (.leaf [26013]) (.node 25 (.leaf [320827]) (.leaf [33189]))) (.node 31 (.leaf []) (.node 35 (.leaf [299]) (.leaf [111]))))) (.node 51 (.node 43 (.node 41 (.leaf [1]) (.leaf [])) (.node 45 (.leaf [87]) (.node 47 (.leaf [1073]) (.leaf [])))) (.node 59 (.node 53 (.leaf [41847]) (.node 57 (.leaf [377]) (.leaf []))) (.node 61 (.leaf [39]) (.node 63 (.leaf [481]) (.leaf [])))))) (.node 99 (.node 81 (.node 71 (.node 67 (.leaf [13949]) (.leaf [])) (.node 73 (.leaf [1131]) (.node 79 (.leaf [13]) (.leaf [1443])))) (.node 89 (.node 83 (.leaf [37]) (.node 87 (.leaf []) (.leaf [3]))) (.node 95 (.leaf [29]) (.node 97 (.leaf [3219]) (.leaf []))))) (.node 113 (.node 103 (.node 101 (.leaf [8671]) (.leaf [962481])) (.node 107 (.leaf []) (.node 109 (.leaf [11063]) (.leaf [897])))) (.node 119 (.node 115 (.leaf []) (.node 117 (.leaf [23]) (.leaf [2553]))) (.node 123 (.leaf []) (.node 125 (.leaf [24679]) (.leaf [2001])))))))
def r21_3 : JuniperPair.Tree := (.node 31 (.node 15 (.node 7 (.node 5 (.leaf []) (.leaf [1,209])) (.node 11 (.leaf [35,7315]) (.node 13 (.leaf []) (.leaf [6545,11305])))) (.node 23 (.node 17 (.leaf [187,323]) (.node 19 (.leaf [1309,2261]) (.leaf [935,1615]))) (.node 25 (.leaf []) (.node 27 (.leaf [5,1045]) (.leaf [7,1463]))))) (.node 45 (.node 37 (.node 33 (.leaf []) (.node 35 (.leaf [77,133]) (.leaf [55,95]))) (.node 41 (.leaf []) (.node 43 (.leaf [85,17765]) (.leaf [119,24871])))) (.node 57 (.node 53 (.leaf []) (.node 55 (.leaf [17,3553]) (.leaf [595,124355]))) (.node 61 (.leaf []) (.node 63 (.leaf [385,665]) (.leaf [11,19]))))))

def item21_3 : Item := ([43,47,59,73,79,83,3,13,23,29,37],[31,41,53,61,67,5,7,11,17,19],[215053879],[2448787355])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item21_3OK : verify item21_3 = true := by
  unfold item21_3
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [43,47,59,73,79,83] [3,13,23,29,37] [31,41,53,61,67,5,7,11,17,19] [215053879]
      [11,17,19,31] 54933659841166899 l21_3 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [31,41,53,61,67] [5,7,11,17,19] [43,47,59,73,79,83,3,13,23,29,37] [2448787355]
      [13,23,29] 34236496010255 8669 r21_3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def page21 : List Item := [item21_0,item21_1,item21_2,item21_3]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem page21OK : page21.all verify = true := by
  simp [page21,item21_0OK,item21_1OK,item21_2OK,item21_3OK]

end JuniperDirect

namespace JuniperDirect

def l22_0 : JuniperPair.Tree := (.node 63 (.node 33 (.node 17 (.node 7 (.node 3 (.leaf [493,64821]) (.node 5 (.leaf []) (.leaf [3441,43993]))) (.node 13 (.node 11 (.leaf []) (.leaf [33263,4551])) (.node 15 (.leaf []) (.leaf [51,626603])))) (.node 23 (.node 19 (.leaf [37,4091349]) (.node 21 (.leaf []) (.leaf [45849,697]))) (.node 29 (.node 27 (.leaf []) (.leaf [527,60639])) (.node 31 (.leaf []) (.leaf [3219,47027]))))) (.node 47 (.node 39 (.node 35 (.leaf []) (.node 37 (.leaf [1479,21607]) (.leaf []))) (.node 43 (.node 41 (.leaf [1147,131979]) (.leaf [99789,1517])) (.node 45 (.leaf []) (.leaf [17,1879809])))) (.node 55 (.node 51 (.leaf []) (.node 53 (.leaf [111,1363783]) (.leaf []))) (.node 59 (.node 57 (.leaf [15283,2091]) (.leaf [1581,20213])) (.node 61 (.leaf []) (.leaf [1073,141081])))))) (.node 95 (.node 79 (.node 71 (.node 67 (.leaf []) (.node 69 (.leaf [565471,77367]) (.leaf []))) (.node 75 (.node 73 (.leaf [3,36859]) (.leaf [29,3813])) (.node 77 (.leaf []) (.leaf [58497,747881])))) (.node 87 (.node 83 (.leaf []) (.node 85 (.leaf [31,3567]) (.leaf []))) (.node 91 (.node 89 (.leaf [54723,799459]) (.leaf [629,69552933])) (.node 93 (.leaf []) (.leaf [2697,41]))))) (.node 111 (.node 101 (.node 97 (.leaf []) (.node 99 (.leaf [1696413,25789]) (.leaf []))) (.node 107 (.node 103 (.leaf [1,110577]) (.leaf [])) (.node 109 (.leaf [87,1271]) (.leaf [])))) (.node 119 (.node 115 (.node 113 (.leaf [19499,2243643]) (.leaf [93,1189])) (.node 117 (.leaf []) (.leaf [18241,2398377]))) (.node 125 (.node 123 (.leaf []) (.leaf [1887,23184311])) (.node 127 (.leaf []) (.leaf [899,123])))))))
def r22_0 : JuniperPair.Tree := (.node 33 (.node 17 (.node 5 (.node 3 (.leaf [5]) (.leaf [7])) (.node 13 (.leaf []) (.node 15 (.leaf [1]) (.leaf [35])))) (.node 21 (.node 19 (.leaf [5005]) (.leaf [143])) (.node 29 (.leaf []) (.node 31 (.leaf [1001]) (.leaf [715]))))) (.node 45 (.node 39 (.node 37 (.leaf []) (.leaf [65])) (.node 41 (.leaf [91]) (.node 43 (.leaf [13]) (.leaf [455])))) (.node 57 (.node 53 (.leaf []) (.node 55 (.leaf [385]) (.leaf [11]))) (.node 59 (.leaf [77]) (.node 61 (.leaf [55]) (.leaf []))))))

def item22_0 : Item := ([43,47,59,61,67,73,3,17,29,31,37,41],[19,23,53,71,89,5,7,11,13],[200266953,30967324233,1110260919297,32685840348537],[7])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item22_0OK : verify item22_0 = true := by
  unfold item22_0
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [43,47,59,61,67,73] [3,17,29,31,37,41] [19,23,53,71,89,5,7,11,13] [200266953,30967324233,1110260919297,32685840348537]
      [11,13,19,23] 2474350800224599437 l22_0 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [19,23,53,71,89] [5,7,11,13] [43,47,59,61,67,73,3,17,29,31,37,41] [7]
      [17,29,31] 732503566795 15281 r22_0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def l22_1 : JuniperPair.Tree := (.node 65 (.node 33 (.node 17 (.node 9 (.node 5 (.node 3 (.leaf [69]) (.leaf [50439])) (.node 7 (.leaf [2193]) (.leaf [3]))) (.node 13 (.node 11 (.leaf [3813]) (.leaf [2787303])) (.node 15 (.leaf [64107969]) (.leaf [87699])))) (.node 25 (.node 21 (.node 19 (.leaf [22661]) (.leaf [31])) (.node 23 (.leaf [713]) (.leaf [521203]))) (.node 29 (.node 27 (.leaf [689333]) (.leaf [943])) (.node 31 (.leaf [41]) (.leaf [29971]))))) (.node 49 (.node 41 (.node 37 (.node 35 (.leaf [54653]) (.leaf [21607])) (.node 39 (.leaf [496961]) (.leaf [1257019]))) (.node 45 (.node 43 (.leaf [989]) (.leaf [391])) (.node 47 (.leaf [17]) (.leaf [43])))) (.node 57 (.node 53 (.node 51 (.leaf [48093]) (.leaf [121647])) (.node 55 (.leaf [5289]) (.leaf [2091]))) (.node 61 (.node 59 (.leaf [1581]) (.leaf [3999])) (.node 63 (.leaf [91977]) (.leaf [36363])))))) (.node 97 (.node 81 (.node 73 (.node 69 (.node 67 (.leaf [64821]) (.leaf [163959])) (.node 71 (.leaf [3771057]) (.leaf [1490883]))) (.node 77 (.node 75 (.leaf [1173]) (.leaf [2967])) (.node 79 (.leaf [129]) (.leaf [51])))) (.node 89 (.node 85 (.node 83 (.leaf [40549]) (.leaf [16031])) (.node 87 (.leaf [697]) (.leaf [1763]))) (.node 93 (.node 91 (.leaf [1333]) (.leaf [527])) (.node 95 (.leaf [12121]) (.leaf [30659]))))) (.node 113 (.node 105 (.node 101 (.node 99 (.leaf [16813]) (.leaf [23])) (.node 103 (.leaf [1]) (.leaf [731]))) (.node 109 (.node 107 (.leaf [929101]) (.leaf [1271])) (.node 111 (.leaf [29233]) (.leaf [21369323])))) (.node 121 (.node 117 (.node 115 (.leaf [93]) (.leaf [67983])) (.node 119 (.leaf [1563609]) (.leaf [2139]))) (.node 125 (.node 123 (.leaf [2829]) (.leaf [2067999])) (.node 127 (.leaf [89913]) (.leaf [123])))))))
def r22_1 : JuniperPair.Tree := (.node 21 (.node 15 (.node 13 (.leaf []) (.leaf [1,1001])) (.node 17 (.leaf [35,715]) (.node 19 (.leaf [5,5005]) (.leaf [7,143])))) (.node 53 (.node 41 (.leaf []) (.node 43 (.leaf [77,13]) (.leaf [55,455]))) (.node 55 (.leaf [385,65]) (.node 57 (.leaf [11,91]) (.leaf [])))))

def item22_1 : Item := ([47,53,59,61,71,73,3,17,23,31,41,43],[19,29,37,67,89,5,7,11,13],[3255143,1294981383],[])
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem item22_1OK : verify item22_1 = true := by
  unfold item22_1
  refine JuniperFast.join _ _ _ _ ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.leftFast [47,53,59,61,71,73] [3,17,23,31,41,43] [19,29,37,67,89,5,7,11,13] [3255143,1294981383]
      [11,13,19,29] 2978851141431317643 l22_1 (by decide +kernel) (by decide +kernel)
  · exact JuniperFast.rightFast [19,29,37,67,89] [5,7,11,13] [47,53,59,61,71,73,3,17,23,31,41,43] []
      [17,23,31] 608446243405 12119 r22_1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def page22 : List Item := [item22_0,item22_1]

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 49152 in
theorem page22OK : page22.all verify = true := by
  simp [page22,item22_0OK,item22_1OK]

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

theorem OMA.solution : OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  refine Juniper.viaH3 ?_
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
