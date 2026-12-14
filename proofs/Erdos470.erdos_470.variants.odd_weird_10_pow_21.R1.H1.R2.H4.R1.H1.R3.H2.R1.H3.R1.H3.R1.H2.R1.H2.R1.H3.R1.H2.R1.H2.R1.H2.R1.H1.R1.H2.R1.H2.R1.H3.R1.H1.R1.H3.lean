import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib.Tactic

/- The proper divisors of 693 cover the interval through 480 except for
2, 5, 6, 26, 59. This gives the same initial interval for 2079. Two small
representatives in each residue class let us lift to additional powers
of 3 and 11. For each larger prime, round down to a multiple of four.
The fixed factor 7 ensures an even divisor sum, leaving 2, 6 and 26.

With 31, 67 and 79 fixed and four remaining primes from 81, ordered
prime floors leave 124 prefix products m. Multipliers modulo σ(m)
exclude all three excesses on 120 prefixes. For the other 4,
solve for the remaining product x and check that no possible least
prime p of x satisfies p² ∣ x or p+1 ∣ σ(x). -/

namespace OMA.OddWeird2079At316779
open Finset

private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | a+1 => geom p a + p^(a+1)

private theorem geom_eq {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ∑ x ∈ (p^i).divisors, x = geom p i := by
  rw [Nat.sum_divisors_prime_pow hp]
  induction i with
  | zero => simp [geom]
  | succ i ih => rw [sum_range_succ, ih, geom]

private theorem sigma_lt {n d : ℕ} (hd : ∀ x ∈ n.properDivisors, x.Deficient)
    (dvd : d ∣ n) (lt : d < n) : ∑ x ∈ d.divisors, x < 2*d := by
  have h := hd d (Nat.mem_properDivisors.mpr ⟨dvd,lt⟩)
  unfold Nat.Deficient at h
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega

-- Compare the two proper divisors obtained by reducing the last exponent.
private theorem upper {u q j z : ℕ} (hu : 0 < u) (hq : q.Prime) (hc : u.Coprime q)
    (hd : ∀ x ∈ (u*q^(j+1)).properDivisors, x.Deficient)
    (hz : ∑ i ∈ (u*q^(j+1)).divisors, i = 2*(u*q^(j+1)) + z) : z ≤ 2*u*q^j := by
  have lt := lt_mul_of_one_lt_right hu (one_lt_pow₀ hq.one_lt (Nat.succ_ne_zero j))
  have s1 := sigma_lt hd (dvd_mul_right ..) lt
  have sublt : u*q^j < u*q^(j+1) := by
    rw [pow_succ, ← mul_assoc]
    exact lt_mul_of_one_lt_right (Nat.mul_pos hu (pow_pos hq.pos _)) hq.one_lt
  have s2 := sigma_lt hd (mul_dvd_mul_left u (pow_dvd_pow q (Nat.le_succ j))) sublt
  rw [(hc.pow_right j).sum_divisors_mul, geom_eq hq] at s2
  rw [(hc.pow_right (j+1)).sum_divisors_mul, geom_eq hq, geom, mul_add] at hz
  have t := Nat.mul_le_mul_right (q^(j+1)) s1.le
  rw [mul_assoc 2 u] at t
  rw [mul_assoc 2 u]
  omega

private theorem mul_bound {x n d m y a b c : ℕ} (h : x*d ≤ n*m) (r : y*b ≤ a*c) :
    x*y*(d*b) ≤ n*a*(m*c) := by
  rw [mul_mul_mul_comm x, mul_mul_mul_comm n]
  exact Nat.mul_le_mul h r


private theorem coprime_step {m p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p < q)
    (cm : m.Coprime q) (i : ℕ) : (m*p^i).Coprime q := by
  refine cm.mul_left (Nat.Coprime.pow_left i (hp.coprime_iff_not_dvd.mpr ?_))
  exact fun h => (ne_of_lt pq) ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)

private def core (d e : ℕ) := 3^(d+3)*7*11^(e+1)
private def coef (d e : ℕ) := geom 3 (d+3)*8*geom 11 (e+1)

private def accept (k a x : ℕ) : Bool :=
  x%2 != 0 && x%3 != 0 && x%5 != 0 && x%7 != 0 && x%11 != 0 && x%13 != 0 &&
  (k*geom x (a+1))%7 != 0 && (k*geom x (a+1))%11 != 0 && (k*geom x (a+1))%9 != 0

private def seek (k a x : ℕ) : ℕ → ℕ
  | 0 => x
  | f+1 => if accept k a x then x else seek k a (x+1) f

private def floorAt (k a x : ℕ) := seek k a x 40

private structure View where
  u : ℕ
  t : ℕ
  s : ℕ
  r : ℕ
  live : Bool

private def scanWith (F : ℕ → ℕ → ℕ → ℕ) (d e a b c h i j l z₁ z₂ z₃ z₄ : ℕ) : View :=
  let k := coef d e
  let u := F k a (max 31 z₁)
  let t := F k b (max 67 z₂)
  let s := F k c (max 79 z₃)
  let r := F k h (max (s+1) z₄)
  let p := F k i (r+1)
  let q := F k j (p+1)
  let w := F k l (q+1)
  let n := core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)
  let g := coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1)
  ⟨u,t,s,r,decide (s < 80 ∧ n < 10^21 ∧ 2*n < g)⟩

private def scan := scanWith floorAt

private def mult (m : ℕ) :=
  if m < 10472305571343 then
    if m < 4251485205891 then
      if m < 2661826130271 then
        if m < 1832883736761 then
          match m with
          | 53557183449 => 222822400
          | 948678517017 => 306890097019
          | 1169729821953 => 263852992771
          | 1390781126889 => 183045684747
          | 1446043953123 => 6088622080
          | 1501306779357 => 108160758879
          | 1777620910527 => 21691845309
          | _ => 0
        else
          match m with
          | 1832883736761 => 543251898523
          | 1943409389229 => 155464691567
          | 2109197867931 => 324919670713
          | 2350034629173 => 581862273111
          | 2486827180530 => 82500829184
          | 2496037651569 => 92915479987
          | 2551300477803 => 290750350281
          | 2606563304037 => 117676031559
          | _ => 0
      else
        if m < 3380242871313 then
          match m with
          | 2661826130271 => 51932364800
          | 2702079299997 => 476443309599
          | 2846035551051 => 426919226153
          | 2882877435207 => 624727606629
          | 3048665913909 => 390326630487
          | 3103928740143 => 187276589421
          | 3324980045079 => 859180443637
          | _ => 0
        else
          match m with
          | 3380242871313 => 580121229011
          | 3479852409957 => 686835140679
          | 3490768523781 => 571681423463
          | 3509189465859 => 954522166017
          | 3656557002483 => 547862470321
          | 3767082654951 => 864027550853
          | 3877608307419 => 1185250776057
          | 4172343380667 => 99541221209
          | _ => 0
    else
      if m < 7653901433409 then
        if m < 5830228167687 then
          match m with
          | 4251485205891 => 1017382978433
          | 4338131859369 => 18271436800
          | 4355870544333 => 866662123791
          | 4503920338071 => 565925253493
          | 5242122535419 => 1250652758937
          | 5332862731581 => 1329993510463
          | 5498651210283 => 383666664841
          | _ => 0
        else
          match m with
          | 5830228167687 => 212038296869
          | 5854107166677 => 1351512018039
          | 6232759864947 => 642128204849
          | 6327593603793 => 1874907533971
          | 6480419197329 => 27184332800
          | 6728078529711 => 913395304173
          | 7460481541590 => 247577968640
          | 7488112954707 => 623159491729
          | _ => 0
      else
        if m < 8709353188767 then
          match m with
          | 7653901433409 => 1239795155267
          | 7819689912111 => 1914732625773
          | 7966375191621 => 1349752875943
          | 7985478390813 => 155844608000
          | 8214034524003 => 940770572001
          | 8538106653153 => 1957469671011
          | 8648632305621 => 435632794743
          | _ => 0
        else
          match m with
          | 8709353188767 => 1525519092509
          | 9145997741727 => 191139932189
          | 9311786220429 => 1898203577807
          | 9452331185913 => 1307199635931
          | 9513734326173 => 2875605345311
          | 9974940135237 => 3110225470119
          | 10140728613939 => 2104283790577
          | 10209636582453 => 2430310910551
          | _ => 0
  else
    if m < 63450934987671 then
      if m < 22381444624770 then
        if m < 11928924509733 then
          match m with
          | 10472305571343 => 455514876621
          | 10527568397577 => 3012007742379
          | 10969671007449 => 1321831909947
          | 11144669957190 => 368347709440
          | 11185946512587 => 1157471808169
          | 11433605844969 => 1801605867787
          | 11681265177351 => 1431337762853
          | _ => 0
        else
          match m with
          | 11928924509733 => 231866368000
          | 12517030142001 => 2263172131443
          | 13014395578107 => 54819880960
          | 13511761014213 => 1230874958631
          | 15998588194743 => 4744291842581
          | 16495953630849 => 2498533538947
          | 17490684503061 => 3325008011703
          | 18982780811379 => 2517130577457
          | _ => 0
      else
        if m < 45858253046067 then
          match m with
          | 22381444624770 => 742809387008
          | 22464338864121 => 52160085723
          | 22961704300227 => 5251398538689
          | 23459069736333 => 7087426355151
          | 23956435172439 => 467581337600
          | 33765927957531 => 9236863750713
          | 41633716996179 => 11427347821457
          | _ => 0
        else
          match m with
          | 45858253046067 => 12037680244209
          | 46766337264801 => 21224163727201
          | 49501506034827 => 14420585546089
          | 51306758358471 => 2407219512293
          | 51468453294489 => 214355148800
          | 53435400554151 => 9090255242053
          | 57663347889609 => 24136100615289
          | 62203768983279 => 5868752166957
          | _ => 0
    else
      if m < 117129560202963 then
        if m < 78549284920491 then
          match m with
          | 63450934987671 => 17552923503733
          | 67652274295683 => 16854187719041
          | 68560358514417 => 26074858164753
          | 71284611170619 => 897138688000
          | 72956141099919 => 20002547182157
          | 74008863826821 => 66832619445581
          | 76842959878377 => 13069439589899
          | _ => 0
        else
          match m with
          | 78549284920491 => 109957773833
          | 86722042889097 => 12373016160299
          | 87630127107831 => 14352985232071
          | 90354379764033 => 50152913493697
          | 93956015068839 => 21194066760517
          | 94748115578193 => 2674124469011
          | 112653271278009 => 21083300576667
          | 114790100559057 => 21244078185619
          | _ => 0
      else
        if m < 190352804963013 then
          match m with
          | 117129560202963 => 493401210880
          | 117608504696991 => 33897452204573
          | 121605849127917 => 33509847723439
          | 141537308456313 => 9508884672091
          | 157726587514419 => 26816116471537
          | 158060893500279 => 38652306522837
          | 168284516353569 => 40641907816867
          | _ => 0
        else
          match m with
          | 190352804963013 => 53265958331431
          | 194478413731371 => 47429925939593
          | 218868423299757 => 52267600896879
          | 219285282396411 => 71730451781273
          | 281868045206517 => 1794054369559
          | 284354190129933 => 31163086086991
          | 326951595299637 => 44991125452119
          | 421062141604797 => 40949520670399
          | _ => 0

private def exceptional (m g : ℕ) : Prop :=
  (m = 35136241371 ∧ g = 69520588800) ∨
  (m = 43323326739 ∧ g = 85563801600) ∨
  (m = 51510412107 ∧ g = 101607014400) ∨
  (m = 55603954791 ∧ g = 109628620800)

private instance (m g : ℕ) : Decidable (exceptional m g) := by unfold exceptional; infer_instance

private def blocks (m s c z : ℕ) : Prop :=
  0 < (c*z)%s ∧ (c*(2*m))%s * (10^21/m) + (c*z)%s < s

private instance (m s c z : ℕ) : Decidable (blocks m s c z) := by unfold blocks; infer_instance

private def impossible (d e a b c h u t s r : ℕ) : Prop :=
  let m := core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)
  let g := coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)
  (blocks m g (mult m) 2 ∧ blocks m g (mult m) 6 ∧ blocks m g (mult m) 26) ∨ exceptional m g

private instance (d e a b c h u t s r : ℕ) : Decidable (impossible d e a b c h u t s r) := by
  unfold impossible; dsimp only; infer_instance

private def sweep (get : ℕ → View) (proj : View → ℕ) (ok : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => false
  | fuel+1 =>
    let y := get lo
    !(y.live && decide (y.u ≤ 31 ∧ y.t ≤ 67)) || (ok (proj y) && sweep get proj ok (proj y+1) fuel)

private def check (d e a b c h i j l : ℕ) : Bool :=
  let f := scan d e a b c h i j l
  let last := fun u t s r => decide (impossible d e a b c h u t s r)
  let level₃ := fun u t s => sweep (f u t s) View.r (last u t s) 0 24
  let level₂ := fun u t => sweep (fun z => f u t z 0) View.s (level₃ u t) 0 2
  let level₁ := fun u => sweep (fun z => f u z 0 0) View.t (level₂ u) 0 2
  sweep (fun z => f z 0 0 0) View.u level₁ 0 2

private def feasible (d e : ℕ) : Prop :=
  coef d e % 7 ≠ 0 ∧ coef d e % 11 ≠ 0 ∧ coef d e % 9 ≠ 0

private instance (d e : ℕ) : Decidable (feasible d e) := by unfold feasible; infer_instance

private def tails (d e : ℕ) : Prop :=
  ∀ a ∈ range 5, ∀ b ∈ range (5-a), ∀ c ∈ range (5-a-b), ∀ h ∈ range (5-a-b-c),
  ∀ i ∈ range (5-a-b-c-h), ∀ j ∈ range (5-a-b-c-h-i), ∀ l ∈ range (5-a-b-c-h-i-j),
    3^d*11^e*31^(a+b+c+h+i+j+l) ≤ 58963 → check d e a b c h i j l = true

private instance (d e : ℕ) : Decidable (tails d e) := by unfold tails; infer_instance

set_option maxRecDepth 4096 in
private theorem certificate : ∀ d ∈ range 11, ∀ e ∈ range 5,
    3^d*11^e ≤ 58963 → feasible d e → tails d e := by decide +kernel

private theorem seek_le {k a p x : ℕ} (low : x ≤ p) (ok : accept k a p = true) (fuel : ℕ) :
    seek k a x fuel ≤ p := by
  induction fuel generalizing x with
  | zero => exact low
  | succ fuel ih =>
    rw [seek]
    split
    · exact low
    · have : x ≠ p := by rintro rfl; contradiction
      exact ih (by omega)

private theorem floor_le {k a p x : ℕ} (low : x ≤ p) (ok : accept k a p = true) :
    floorAt k a x ≤ p := by
  unfold floorAt; exact seek_le low ok _

private theorem ratio {x y : ℕ} (le : x ≤ y) (a : ℕ) :
    geom y a * x^a ≤ y^a * geom x a := by
  induction a with
  | zero => simp [geom]
  | succ a ih =>
    rw [geom, geom, add_mul, mul_add]
    apply Nat.add_le_add_right
    rw [pow_succ,pow_succ, ← mul_assoc,mul_right_comm (y^a)]
    exact Nat.mul_le_mul ih le

private theorem pos_floor {k a p : ℕ} (p0 : 0 < p) : 0 < floorAt k a p := by
  unfold floorAt
  suffices ∀ f x, 0 < x → 0 < seek k a x f from this 40 p p0
  intro f
  induction f with
  | zero => exact fun _ h => h
  | succ f ih =>
    intro x hx
    rw [seek]; split
    · exact hx
    · exact ih _ (by omega)

private def eligible (d e a b c h i j l u t s r : ℕ) : Prop :=
  ∀ z₁ z₂ z₃ z₄ : ℕ, z₁ ≤ u → z₂ ≤ t → z₃ ≤ s → z₄ ≤ r →
    let x := scan d e a b c h i j l z₁ z₂ z₃ z₄
    x.live = true ∧ x.u ≤ u ∧ x.t ≤ t ∧ x.s ≤ s ∧ x.r ≤ r

private theorem compare_scan {d e a b c h i j l u t s r p q w : ℕ} {u₁ t₁ s₁ r₁ p₁ q₁ w₁ : ℕ}
    (hu : u₁ ≤ u) (ht : t₁ ≤ t) (hs : s₁ ≤ s) (hr : r₁ ≤ r) (hp : p₁ ≤ p) (hq : q₁ ≤ q) (hw : w₁ ≤ w)
    (u₀ : 0 < u₁) (t₀ : 0 < t₁) (s₀ : 0 < s₁) (r₀ : 0 < r₁) (p₀ : 0 < p₁) (q₀ : 0 < q₁) (w₀ : 0 < w₁)
    (small : core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) < 10^21)
    (ab : 2*(core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)) < coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1)) :
    core d e*u₁^(a+1)*t₁^(b+1)*s₁^(c+1)*r₁^(h+1)*p₁^(i+1)*q₁^(j+1)*w₁^(l+1) < 10^21 ∧ 2*(core d e*u₁^(a+1)*t₁^(b+1)*s₁^(c+1)*r₁^(h+1)*p₁^(i+1)*q₁^(j+1)*w₁^(l+1)) < coef d e*geom u₁ (a+1)*geom t₁ (b+1)*geom s₁ (c+1)*geom r₁ (h+1)*geom p₁ (i+1)*geom q₁ (j+1)*geom w₁ (l+1) := by
  have p0 : 0 < core d e := by unfold core; positivity
  have less : core d e*u₁^(a+1)*t₁^(b+1)*s₁^(c+1)*r₁^(h+1)*p₁^(i+1)*q₁^(j+1)*w₁^(l+1) ≤ core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) :=
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (core d e)) (Nat.pow_le_pow_left hu (a+1))) (Nat.pow_le_pow_left ht (b+1))) (Nat.pow_le_pow_left hs (c+1))) (Nat.pow_le_pow_left hr (h+1))) (Nat.pow_le_pow_left hp (i+1))) (Nat.pow_le_pow_left hq (j+1))) (Nat.pow_le_pow_left hw (l+1)))
  refine ⟨less.trans_lt small, ?_⟩
  have start : coef d e * core d e ≤ core d e * coef d e := le_of_eq (mul_comm ..)
  have y1 := mul_bound start (ratio hu (a+1))
  have y2 := mul_bound y1 (ratio ht (b+1))
  have y3 := mul_bound y2 (ratio hs (c+1))
  have y4 := mul_bound y3 (ratio hr (h+1))
  have y5 := mul_bound y4 (ratio hp (i+1))
  have y6 := mul_bound y5 (ratio hq (j+1))
  have y7 := mul_bound y6 (ratio hw (l+1))
  have final := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ab (by positivity)) y7
  rw [mul_assoc 2,mul_left_comm 2] at final
  exact Nat.lt_of_mul_lt_mul_left final

set_option maxHeartbeats 900000 in
private theorem valid_scan_with (F : ℕ → ℕ → ℕ → ℕ)
    (loF : ∀ {k a p x}, x ≤ p → accept k a p = true → F k a x ≤ p)
    (posF : ∀ {k a p}, 0 < p → 0 < F k a p)
    {d e a b c h i j l u t s r p q w : ℕ}
    (ul : 31 ≤ u) (tl : 67 ≤ t) (scut : s < 80) (ts : 79 ≤ s) (sr : s+2 ≤ r)
    (rp : r+2 ≤ p) (pq : p+2 ≤ q) (qw : q+2 ≤ w)
    (fu : accept (coef d e) a u = true) (ft : accept (coef d e) b t = true)
    (fs : accept (coef d e) c s = true) (fr : accept (coef d e) h r = true)
    (fp : accept (coef d e) i p = true) (fq : accept (coef d e) j q = true)
    (fw : accept (coef d e) l w = true)
    (small : core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) < 10^21)
    (ab : 2*(core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)) < coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1)) :
    ∀ z₁ z₂ z₃ z₄ : ℕ, z₁ ≤ u → z₂ ≤ t → z₃ ≤ s → z₄ ≤ r →
    let x := scanWith F d e a b c h i j l z₁ z₂ z₃ z₄
    x.live = true ∧ x.u ≤ u ∧ x.t ≤ t ∧ x.s ≤ s ∧ x.r ≤ r := by
  intro z₁ z₂ z₃ z₄ zu zt zs zr
  let k := coef d e
  let u₁ := F k a (max 31 z₁)
  have hu : u₁ ≤ u := loF (k:=k) (a:=a) (x:=(max 31 z₁)) (max_le ul zu) fu
  have u₀ : 0 < u₁ := posF (k:=k) (a:=a) (p:=(max 31 z₁)) (lt_of_lt_of_le (by decide : 0 < 31) (le_max_left _ _))
  let t₁ := F k b (max 67 z₂)
  have ht : t₁ ≤ t := loF (k:=k) (a:=b) (x:=(max 67 z₂)) (max_le tl zt) ft
  have t₀ : 0 < t₁ := posF (k:=k) (a:=b) (p:=(max 67 z₂)) (lt_of_lt_of_le (by decide : 0 < 67) (le_max_left _ _))
  let s₁ := F k c (max 79 z₃)
  have hs : s₁ ≤ s := loF (k:=k) (a:=c) (x:=(max 79 z₃)) (max_le ts zs) fs
  have s₀ : 0 < s₁ := posF (k:=k) (a:=c) (p:=(max 79 z₃)) (lt_of_lt_of_le (by decide : 0 < 79) (le_max_left _ _))
  let r₁ := F k h (max (s₁+1) z₄)
  have hr : r₁ ≤ r := loF (k:=k) (a:=h) (x:=(max (s₁+1) z₄)) (max_le (Nat.le_trans (Nat.succ_le_succ hs) ((Nat.le_succ _).trans sr)) zr) fr
  have r₀ : 0 < r₁ := posF (k:=k) (a:=h) (p:=(max (s₁+1) z₄)) (lt_of_lt_of_le (Nat.succ_pos _) (le_max_left _ _))
  let p₁ := F k i (r₁+1)
  have hp : p₁ ≤ p := loF (k:=k) (a:=i) (x:=(r₁+1)) (Nat.le_trans (Nat.succ_le_succ hr) ((Nat.le_succ _).trans rp)) fp
  have p₀ : 0 < p₁ := posF (k:=k) (a:=i) (p:=(r₁+1)) (Nat.succ_pos _)
  let q₁ := F k j (p₁+1)
  have hq : q₁ ≤ q := loF (k:=k) (a:=j) (x:=(p₁+1)) (Nat.le_trans (Nat.succ_le_succ hp) ((Nat.le_succ _).trans pq)) fq
  have q₀ : 0 < q₁ := posF (k:=k) (a:=j) (p:=(p₁+1)) (Nat.succ_pos _)
  let w₁ := F k l (q₁+1)
  have hw : w₁ ≤ w := loF (k:=k) (a:=l) (x:=(q₁+1)) (Nat.le_trans (Nat.succ_le_succ hq) ((Nat.le_succ _).trans qw)) fw
  have w₀ : 0 < w₁ := posF (k:=k) (a:=l) (p:=(q₁+1)) (Nat.succ_pos _)
  refine ⟨?_,hu,ht,hs,hr⟩
  exact decide_eq_true ⟨hs.trans_lt scut, compare_scan hu ht hs hr hp hq hw u₀ t₀ s₀ r₀ p₀ q₀ w₀ small ab⟩

set_option maxHeartbeats 900000 in
private theorem valid_scan {d e a b c h i j l u t s r p q w : ℕ}
    (ul : 31 ≤ u) (tl : 67 ≤ t) (scut : s < 80) (ts : 79 ≤ s) (sr : s+2 ≤ r)
    (rp : r+2 ≤ p) (pq : p+2 ≤ q) (qw : q+2 ≤ w)
    (fu : accept (coef d e) a u = true) (ft : accept (coef d e) b t = true)
    (fs : accept (coef d e) c s = true) (fr : accept (coef d e) h r = true)
    (fp : accept (coef d e) i p = true) (fq : accept (coef d e) j q = true)
    (fw : accept (coef d e) l w = true)
    (small : core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) < 10^21)
    (ab : 2*(core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)) < coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1)) : eligible d e a b c h i j l u t s r := by
  exact valid_scan_with floorAt floor_le pos_floor ul tl scut ts sr rp pq qw
    fu ft fs fr fp fq fw small ab

private theorem hit {get : ℕ → View} {proj : View → ℕ} {ok : ℕ → Bool} {x lo fuel : ℕ}
    (h : ∀ z ≤ x, (get z).live = true ∧ ((get z).u ≤ 31 ∧ (get z).t ≤ 67) ∧ proj (get z) ≤ x)
    (low : lo ≤ x) (certificate₁ : sweep get proj ok lo fuel = true) : ok x = true := by
  induction fuel generalizing lo with
  | zero => contradiction
  | succ fuel ih =>
    obtain ⟨live,up,le⟩ := h lo low
    simp only [sweep,live,decide_eq_true up,Bool.and_self,Bool.not_true,Bool.false_or,
      Bool.and_eq_true] at certificate₁
    rcases le.eq_or_lt with e|lt
    · exact e ▸ certificate₁.1
    · exact ih lt certificate₁.2

private theorem narrow {d e a b c h i j l u t s r : ℕ}
    (ok : eligible d e a b c h i j l u t s r) (uu : u ≤ 31) (tu : t ≤ 67)
    (hc : check d e a b c h i j l = true) : impossible d e a b c h u t s r := by
  let f := scan d e a b c h i j l
  let last := fun u t s r => decide (impossible d e a b c h u t s r)
  let level₃ := fun u t s => sweep (f u t s) View.r (last u t s) 0 24
  let level₂ := fun u t => sweep (fun z => f u t z 0) View.s (level₃ u t) 0 2
  let level₁ := fun u => sweep (fun z => f u z 0 0) View.t (level₂ u) 0 2
  change sweep (fun z => f z 0 0 0) View.u level₁ 0 2 = true at hc
  have cu := hit (x:=u) (fun z hz => by
    have hy := ok z 0 0 0 hz (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    exact ⟨hy.1,⟨hy.2.1.trans uu,hy.2.2.1.trans tu⟩,hy.2.1⟩) (Nat.zero_le _) hc
  change sweep (fun z => f u z 0 0) View.t (level₂ u) 0 2 = true at cu
  have ct := hit (x:=t) (fun z hz => by
    have hy := ok u z 0 0 (le_refl _) hz (Nat.zero_le _) (Nat.zero_le _)
    exact ⟨hy.1,⟨hy.2.1.trans uu,hy.2.2.1.trans tu⟩,hy.2.2.1⟩) (Nat.zero_le _) cu
  change sweep (fun z => f u t z 0) View.s (level₃ u t) 0 2 = true at ct
  have cs := hit (x:=s) (fun z hz => by
    have hy := ok u t z 0 (le_refl _) (le_refl _) hz (Nat.zero_le _)
    exact ⟨hy.1,⟨hy.2.1.trans uu,hy.2.2.1.trans tu⟩,hy.2.2.2.1⟩) (Nat.zero_le _) ct
  change sweep (f u t s) View.r (last u t s) 0 24 = true at cs
  have cr := hit (x:=r) (fun z hz => by
    have hy := ok u t s z (le_refl _) (le_refl _) (le_refl _) hz
    exact ⟨hy.1,⟨hy.2.1.trans uu,hy.2.2.1.trans tu⟩,hy.2.2.2.2⟩) (Nat.zero_le _) cs
  exact of_decide_eq_true cr

private theorem reject {m s c z x : ℕ} (block : blocks m s c z)
    (pos : 0 < m) (lt : m*x < 10^21) (dv : s ∣ 2*(m*x)+z) : False := by
  have xu : x ≤ 10^21/m := (Nat.le_div_iff_mul_le pos).mpr (by rw [mul_comm]; exact lt.le)
  have hi := (Nat.add_le_add_right (Nat.mul_le_mul_left ((c*(2*m))%s) xu) ((c*z)%s)).trans_lt block.2
  have hm : s ∣ c*(2*(m*x)+z) := dvd_mul_of_dvd_right dv c
  rw [Nat.dvd_iff_mod_eq_zero,mul_add,← mul_assoc 2,← mul_assoc c, Nat.add_mod,
    Nat.mul_mod (c*(2*m)), Nat.mul_mod_mod, Nat.mod_add_mod, Nat.mod_eq_of_lt hi] at hm
  have := block.1
  omega

private def safe (y : ℕ) : Prop := y%7 ≠ 0 ∧ y%11 ≠ 0 ∧ y%9 ≠ 0

private theorem safe_of_dvd {x y : ℕ} (h : safe y) (d : x ∣ y) : safe x := by
  unfold safe at *
  simp only [ne_eq,← Nat.dvd_iff_mod_eq_zero] at *
  exact ⟨fun a => h.1 (a.trans d),fun a => h.2.1 (a.trans d),fun a => h.2.2 (a.trans d)⟩

private theorem accept_of {k a x : ℕ} (hp : x.Prime) (lo : 31 ≤ x)
    (h : safe (k*geom x (a+1))) : accept k a x = true := by
  have nd : ∀ p : ℕ, p.Prime → p < 31 → x%p ≠ 0 := by
    intro p hpl pl
    exact fun e => (pl.trans_le lo).ne ((Nat.prime_dvd_prime_iff_eq hpl hp).mp (Nat.dvd_iff_mod_eq_zero.mpr e))
  unfold accept
  simp only [Bool.and_eq_true,bne_iff_ne]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨nd 2 (by decide) (by decide),nd 3 (by decide) (by decide)⟩,
    nd 5 (by decide) (by decide)⟩,nd 7 (by decide) (by decide)⟩,nd 11 (by decide) (by decide)⟩,
    nd 13 (by decide) (by decide)⟩,h.1⟩,h.2.1⟩,h.2.2⟩


private theorem checked {d e a b c h i j l : ℕ}
    (ht : 3^d*11^e*31^(a+b+c+h+i+j+l) ≤ 58963) (ok : safe (coef d e)) :
    check d e a b c h i j l = true := by
  have hp : 0 < 3^d*11^e := by positivity
  have bk := (Nat.le_mul_of_pos_right _ (by positivity)).trans ht
  have d7 : d < 11 := by
    by_contra! hd
    exact (by decide : ¬3^11 ≤ 58963) ((Nat.pow_le_pow_right (by decide : 0 < 3) hd).trans
      ((Nat.le_mul_of_pos_right _ (by positivity)).trans bk))
  have e6 : e < 5 := by
    by_contra! he
    exact (by decide : ¬11^5 ≤ 58963) ((Nat.pow_le_pow_right (by decide : 0 < 11) he).trans
      ((Nat.le_mul_of_pos_left _ (by positivity)).trans bk))
  have al : a+b+c+h+i+j+l < 5 := by
    by_contra! ha
    exact (by decide : ¬31^5 ≤ 58963) ((Nat.pow_le_pow_right (by decide : 0 < 31) ha).trans
      ((Nat.le_mul_of_pos_left _ hp).trans ht))
  exact certificate d (mem_range.mpr d7) e (mem_range.mpr e6) bk ok
    a (mem_range.mpr (by omega)) b (mem_range.mpr (by omega)) c (mem_range.mpr (by omega))
    h (mem_range.mpr (by omega)) i (mem_range.mpr (by omega)) j (mem_range.mpr (by omega)) l (mem_range.mpr (by omega)) ht

private theorem factor_size {d e a b c h i j l u t s r p q w : ℕ} :
    core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) = 2079*u*t*s*r*p*q*w*(3^d*11^e*(u^a*t^b*s^c*r^h*p^i*q^j*w^l)) := by
  unfold core; ring

private theorem bound_extra {d e a b c h i j l u t s r p q w : ℕ}
    (ul : 31 ≤ u) (ut : u+36 ≤ t) (ts : t+12 ≤ s) (sr : s+2 ≤ r)
    (rp : r+2 ≤ p) (pq : p+2 ≤ q) (qw : q+2 ≤ w)
    (small : core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) < 10^21) : 3^d*11^e*31^(a+b+c+h+i+j+l) ≤ 58963 := by
  have lo : 2079*31*67*79*81*83*85*87 ≤ 2079*u*t*s*r*p*q*w :=
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 2079) (by omega : 31 ≤ u)) (by omega : 67 ≤ t)) (by omega : 79 ≤ s)) (by omega : 81 ≤ r)) (by omega : 83 ≤ p)) (by omega : 85 ≤ q)) (by omega : 87 ≤ w))
  have he : 31^(a+b+c+h+i+j+l) ≤ u^a*t^b*s^c*r^h*p^i*q^j*w^l := by
    simp only [pow_add]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ul a) (Nat.pow_le_pow_left (by omega : 31 ≤ t) b)) (Nat.pow_le_pow_left (by omega : 31 ≤ s) c)) (Nat.pow_le_pow_left (by omega : 31 ≤ r) h)) (Nat.pow_le_pow_left (by omega : 31 ≤ p) i)) (Nat.pow_le_pow_left (by omega : 31 ≤ q) j)) (Nat.pow_le_pow_left (by omega : 31 ≤ w) l))
  rw [factor_size] at small
  have := (Nat.mul_le_mul lo (Nat.mul_le_mul_left (3^d*11^e) he)).trans_lt small
  omega

private def ruled (x y : ℕ) : Prop :=
  ∀ p ∈ Ico 83 3200, p ∣ x → ¬ 11 ∣ p → ¬ p^2 ∣ x ∧ ¬ p+1 ∣ y

private instance (x y : ℕ) : Decidable (ruled x y) := by unfold ruled; infer_instance

private theorem progression {x y z : ℕ} (m g a b c d count : ℕ)
    (lt : 3*m*x < 10^21) (eq : 6*g*y = 2*(3*m*x)+z) (tiny : z = 2 ∨ z = 6 ∨ z = 26)
    (gpos : 0 < g) (pos : 0 < b) (inv : b*m = 1+a*g) (sum : c+b=g)
    (start : g*d = m*c+1) (top : 10^21 ≤ 3*m*(c+g*count))
    (check : ∀ i ∈ range count, ruled (c+g*i) (d+m*i)) : ruled x y := by
  have dz : 6 ∣ z := by
    have dl : 6 ∣ 2*(3*m*x) := ⟨m*x,by ring⟩
    exact (Nat.dvd_add_right dl).mp (eq ▸ dvd_mul_of_dvd_left (dvd_mul_right 6 g) y)
  have ez : z = 6 := by omega
  have eq' : g*y=m*x+1 := by linarith only [eq,ez]
  have eb : x+b+g*(a*x) = g*(b*y) := by
    calc
      _ = (1+a*g)*x+b := by ring
      _ = g*(b*y) := by rw [← inv, mul_left_comm g b,eq']; ring
  have dv : g ∣ x+b := by
    refine ⟨b*y-a*x, ?_⟩
    rw [Nat.mul_sub]; exact Nat.eq_sub_of_add_eq eb
  obtain ⟨j,hj⟩ := dv
  cases j with
  | zero => simp at hj; omega
  | succ i =>
    rw [mul_add, mul_one] at hj
    have hx : x = c+g*i := by omega
    have hy : y = d+m*i := by
      apply Nat.eq_of_mul_eq_mul_left gpos
      rw [eq',hx,mul_add g,start]; ring
    have bound : i < count := by
      by_contra! h
      rw [hx] at lt
      exact (not_le.mpr lt) (top.trans (Nat.mul_le_mul_left _
        (Nat.add_le_add_left (Nat.mul_le_mul_left g h) c)))
    rw [hx,hy]
    exact check _ (mem_range.mpr bound)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1700000 in
private theorem leftover {m g x y z : ℕ} (he : exceptional m g)
    (lt : m*x < 10^21) (eq : g*y = 2*(m*x)+z) (tiny : z = 2 ∨ z = 6 ∨ z = 26) : ruled x y := by
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact progression 11712080457 11586764800 5611193234 5551155193 6035609607 6100887223 2 lt eq tiny
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact progression 14441108913 14260633600 9519672269 9400701777 4859931823 4921436644 2 lt eq tiny
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact progression 17170137369 16934502400 2043824018 2015775529 14918726871 15126313351 1 lt eq tiny
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact progression 18534651597 18271436800 15400748054 15182038533 3089398267 3133903543 1 lt eq tiny
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)


private theorem residual {m g p q w i j l z : ℕ} (he : exceptional m g)
    (rp : 83 ≤ p) (pq : p+2 ≤ q) (qw : q+2 ≤ w)
    (hp : p.Prime) (tiny : z = 2 ∨ z = 6 ∨ z = 26)
    (lt : m*(p^(i+1)*q^(j+1)*w^(l+1)) < 10^21)
    (eq : g*(geom p (i+1)*geom q (j+1)*geom w (l+1)) = 2*(m*(p^(i+1)*q^(j+1)*w^(l+1)))+z) : False := by
  let x := p^(i+1)*q^(j+1)*w^(l+1)
  let y := geom p (i+1)*geom q (j+1)*geom w (l+1)
  change g*y = 2*(m*x)+z at eq
  have up : p < 3200 := by
    by_contra! h
    have ml : 35000000000 ≤ m := by
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    have low (v e : ℕ) (hv : 3200 ≤ v) : 3200 ≤ v^(e+1) :=
      hv.trans (Nat.le_self_pow (by omega) v)
    have xx : 3200*3200*3200 ≤ x :=
      Nat.mul_le_mul (Nat.mul_le_mul (low p i h) (low q j (h.trans (by omega))))
        (low w l (h.trans (by omega)))
    exact (by decide : ¬35000000000*(3200*3200*3200) < 10^21) ((Nat.mul_le_mul ml xx).trans_lt lt)
  have hdiv : p ∣ x := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self p (Nat.succ_ne_zero i)) _) _
  have no := leftover he lt eq tiny
  have nd11 : ¬ 11 ∣ p := fun hd => (ne_of_lt (by omega : 11 < p))
    ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) hp).mp hd)
  obtain ⟨sq,succ⟩ := no p (mem_Ico.mpr ⟨rp,up⟩) hdiv nd11
  by_cases hi : i = 0
  · apply succ
    unfold y
    rw [hi, show geom p (0+1) = p+1 by simp [geom,add_comm]]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · exact sq (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega : 2 ≤ i+1)) _) _)

set_option maxHeartbeats 800000 in
private theorem no_small {d e a b c h i j l u t s r p q w : ℕ} {z : ℕ}
    (uu : u ≤ 31) (tu : t ≤ 67) (scut : s < 80) (hu : u.Prime) (ul : 31 ≤ u) (ht : t.Prime) (ut : u+36 ≤ t)
    (hs₀ : s.Prime) (ts : t+12 ≤ s) (hr : r.Prime) (sr : s+2 ≤ r)
    (hp : p.Prime) (rp : r+2 ≤ p) (hq : q.Prime) (pq : p+2 ≤ q)
    (hw₀ : w.Prime) (qw : q+2 ≤ w)
    (small : core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) < 10^21)
    (eq : coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1) = 2*(core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)) + z) (tiny : z=2 ∨ z=6 ∨ z=26) : False := by
  have ds : safe (coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1)) := by
    have mul : core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) = 2079*(u*t*s*r*p*q*w*(3^d*11^e*(u^a*t^b*s^c*r^h*p^i*q^j*w^l))) := by
      rw [factor_size]; ring
    rw [eq,mul]
    unfold safe
    omega
  have fu := accept_of hu (by omega) (k:=coef d e) (a:=a)
    (safe_of_dvd ds ⟨geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1),by ring⟩)
  have ft := accept_of ht (by omega) (k:=coef d e) (a:=b)
    (safe_of_dvd ds ⟨geom u (a+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1),by ring⟩)
  have fs := accept_of hs₀ (by omega) (k:=coef d e) (a:=c)
    (safe_of_dvd ds ⟨geom u (a+1)*geom t (b+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1),by ring⟩)
  have fr := accept_of hr (by omega) (k:=coef d e) (a:=h)
    (safe_of_dvd ds ⟨geom u (a+1)*geom t (b+1)*geom s (c+1)*geom p (i+1)*geom q (j+1)*geom w (l+1),by ring⟩)
  have fp := accept_of hp (by omega) (k:=coef d e) (a:=i)
    (safe_of_dvd ds ⟨geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom q (j+1)*geom w (l+1),by ring⟩)
  have fq := accept_of hq (by omega) (k:=coef d e) (a:=j)
    (safe_of_dvd ds ⟨geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom w (l+1),by ring⟩)
  have fw := accept_of hw₀ (by omega) (k:=coef d e) (a:=l)
    (safe_of_dvd ds ⟨geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1),by ring⟩)
  have ck := checked (bound_extra ul ut ts sr rp pq qw small) (safe_of_dvd ds
    ⟨geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1), by ring⟩)
  have narrowest := narrow (valid_scan ul (by omega) scut (by omega) sr rp pq qw
    fu ft fs fr fp fq fw small (by omega)) uu tu ck
  let m := core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)
  let y := coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)
  let x := p^(i+1)*q^(j+1)*w^(l+1)
  have pos : 0 < m := by
    have := hu.pos; have := ht.pos; have := hs₀.pos; have := hr.pos
    unfold m core; positivity
  have lt : m*x < 10^21 := by
    unfold m x; simpa only [mul_assoc] using small
  have dv : y ∣ 2*(m*x)+z := by
    have ort : m*x = core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) := by unfold m x; ring
    rw [ort, ← eq]
    exact ⟨geom p (i+1)*geom q (j+1)*geom w (l+1),by unfold y; ring⟩
  rcases narrowest with hh | he
  · rcases tiny with rfl|rfl|rfl
    · exact reject hh.1 pos lt dv
    · exact reject hh.2.1 pos lt dv
    · exact reject hh.2.2 pos lt dv
  · apply residual (p:=p) (i:=i) (j:=j) (l:=l) he (by omega) pq qw hp tiny lt
    simpa only [mul_assoc] using eq

private def allowed (z : ℕ) := z ≠ 2 ∧ z ≠ 5 ∧ z ≠ 6 ∧ z ≠ 26 ∧ z ≠ 59

private instance (z : ℕ) : Decidable (allowed z) := by unfold allowed; infer_instance

private theorem large {z : ℕ} (h : 59 < z) : allowed z := by unfold allowed; omega

private def Covers (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, z ≤ n → allowed z → ∃ T ⊆ A, ∑ x ∈ T, x = z

private theorem lift {A p n : ℕ} (ha : Covers A.properDivisors n)
    (hp : p.Prime) (hc : A.Coprime p) (gap : 4*p+59 ≤ n) (i : ℕ) :
    Covers (A*p^i).properDivisors (n*p^i) := by
  induction i with
  | zero => simpa using ha
  | succ i ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    intro z hi hall
    have sub : A.properDivisors ⊆ (A*p^i*p).properDivisors := by
      intro d hd
      obtain ⟨a,b⟩ := Nat.mem_properDivisors.mp hd
      exact Nat.mem_properDivisors.mpr ⟨(a.trans (dvd_mul_right ..)).trans (dvd_mul_right ..),
        b.trans_le ((Nat.le_mul_of_pos_right _ (pow_pos hp.pos i)).trans (Nat.le_mul_of_pos_right _ hp.pos))⟩
    by_cases hz : z ≤ n
    · obtain ⟨T,hT,eT⟩ := ha z hz hall
      exact ⟨T,hT.trans sub,eT⟩
    let b := (z-60)/p
    let y := 4*(b/4)
    have yt : y ≤ b ∧ b ≤ y+3 ∧ allowed y := by
      have br : b%4 + y = b := Nat.mod_add_div b 4
      have by4 : y%4 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_right ..)
      unfold allowed; omega
    have bh : b*p ≤ z-60 := Nat.div_mul_le_self _ _
    have bl : z-60 < b*p+p := Nat.lt_div_mul_add (a := z-60) hp.pos
    have yh := (Nat.mul_le_mul_right p yt.1).trans bh
    have yl := Nat.mul_le_mul_right p yt.2.1
    rw [add_mul, show 3*p = p+p+p by ring] at yl
    obtain ⟨T,hT,eT⟩ := ha (z-y*p) (by omega) (large (by omega))
    obtain ⟨U,hU,eU⟩ := ih y (Nat.le_of_mul_le_mul_right (by omega) hp.pos) yt.2.2
    have dis : Disjoint T (U.image (· * p)) := by
      refine disjoint_left.mpr ?_
      intro d hd h
      obtain ⟨x,_,rfl⟩ := mem_image.mp h
      exact hp.coprime_iff_not_dvd.mp hc.symm
        ((dvd_mul_left ..).trans (Nat.mem_properDivisors.mp (hT hd)).1)
    refine ⟨T ∪ U.image (· * p),union_subset (hT.trans sub) ?_,?_⟩
    · intro d hd
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
      obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp (hU hx)
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dv p,Nat.mul_lt_mul_of_pos_right lt hp.pos⟩
    · rw [sum_union dis, sum_image, eT]
      · rw [← sum_mul, eU]; omega
      · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right hp.pos e

private def choices : List ℕ → ℕ
  | [] => 1
  | d :: L => let bits := choices L; bits ||| (bits <<< d)

private def possible (L : List ℕ) (z : ℕ) := (choices L).testBit z

private theorem possible_sound {L : List ℕ} (hn : L.Nodup) {z : ℕ} (h : possible L z = true) :
    ∃ T ⊆ L.toFinset, ∑ x ∈ T, x = z := by
  induction L generalizing z with
  | nil =>
    simp only [possible, choices, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    exact ⟨∅, empty_subset _, by simp [h]⟩
  | cons d L ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp hn
    simp only [possible, choices, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.toFinset_cons]
    rcases h with h | ⟨le, h⟩
    · obtain ⟨T, ht, et⟩ := ih hn h
      exact ⟨T, ht.trans (subset_insert ..), et⟩
    · obtain ⟨T, ht, et⟩ := ih hn h
      refine ⟨insert d T, insert_subset_insert d ht, ?_⟩
      rw [sum_insert (fun hx => hd (List.mem_toFinset.mp (ht hx))), et]
      omega

private def seed : List ℕ := [1,3,7,9,11,21,33,63,77,99,231]

private theorem first : Covers (2079:ℕ).properDivisors 480 := by
  have cert : ∀ z ∈ range 481, allowed z → possible seed z = true := by decide +kernel
  intro z hz ok
  obtain ⟨T,hT,eT⟩ := possible_sound (by decide : seed.Nodup) (cert z (mem_range.mpr (by omega)) ok)
  exact ⟨T,hT.trans (by decide +kernel),eT⟩

private def reserve (p : ℕ) : List ℕ :=
  if p = 3 then [1,7,11] else [1,3,7,9,21,63]

private theorem shift {p : ℕ} (hp : p=3 ∨ p=11) :
    (reserve p).Nodup ∧ (∀ d ∈ reserve p, d ∣ 693 ∧ d < 693 ∧ ¬ p ∣ d) ∧
    (∀ r ∈ range p, ∃ j ∈ range 8, ∃ k ∈ range 8,
       j ≠ k ∧ possible (reserve p) (r+j*p) = true ∧ possible (reserve p) (r+k*p) = true) := by
  rcases hp with rfl|rfl <;> decide +kernel

private theorem repeat_base {A n p : ℕ} (hp : p=3 ∨ p=11)
    (dv : 693 ∣ A) (np : 0 < A) (nl : 480 ≤ n) (hc : Covers A.properDivisors n) :
    Covers (A*p).properDivisors (n*p) := by
  intro z hi ok
  have pp : 0 < p := by omega
  have sub : A.properDivisors ⊆ (A*p).properDivisors := by
    intro d hd
    obtain ⟨a,b⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨a.trans (dvd_mul_right ..),b.trans_le (Nat.le_mul_of_pos_right _ pp)⟩
  by_cases hz : z ≤ n
  · obtain ⟨T,hT,eT⟩ := hc z hz ok
    exact ⟨T,hT.trans sub,eT⟩
  obtain ⟨nd,rsv,sh⟩ := shift hp
  let r := z%p
  obtain ⟨j,hj,k,hk,jk,cj,ck⟩ := sh r (mem_range.mpr (Nat.mod_lt z pp))
  have yl : 43 ≤ z/p := (Nat.le_div_iff_mul_le pp).mpr (by omega)
  have yu : z/p ≤ n := Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self z p).trans hi) pp
  have jb := mem_range.mp hj
  have kb := mem_range.mp hk
  obtain ⟨v,vb,c,neq⟩ : ∃ v < 8, possible (reserve p) (r+v*p) = true ∧ z/p-v ≠ 59 := by
    by_cases h : z/p-j = 59
    · exact ⟨k,kb,ck,by omega⟩
    · exact ⟨j,jb,cj,h⟩
  obtain ⟨T,hT,eT⟩ := possible_sound nd c
  let y := z/p-v
  obtain ⟨U,hU,eU⟩ := hc y (by unfold y; omega) (by unfold allowed y; omega)
  have dis : Disjoint T (U.image (· * p)) := by
    refine disjoint_left.mpr ?_
    intro d hd h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact (rsv _ (List.mem_toFinset.mp (hT hd))).2.2 (dvd_mul_left ..)
  refine ⟨T ∪ U.image (· * p),union_subset ?_ ?_,?_⟩
  · intro d hd
    obtain ⟨dd,dl,_⟩ := rsv d (List.mem_toFinset.mp (hT hd))
    exact sub (Nat.mem_properDivisors.mpr ⟨dd.trans dv,dl.trans_le (Nat.le_of_dvd np dv)⟩)
  · intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    obtain ⟨dve,lt⟩ := Nat.mem_properDivisors.mp (hU hx)
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dve p,Nat.mul_lt_mul_of_pos_right lt pp⟩
  · rw [sum_union dis, sum_image, eT]
    · rw [← sum_mul,eU,add_assoc,← add_mul,show v+y=z/p by unfold y; omega,mul_comm _ p]
      exact Nat.mod_add_div z p
    · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right pp e

private theorem repeat_many {A n p : ℕ} (hp : p=3 ∨ p=11)
    (dv : 693 ∣ A) (np : 0 < A) (nl : 480 ≤ n) (hc : Covers A.properDivisors n) (i : ℕ) :
    Covers (A*p^i).properDivisors (n*p^i) := by
  have pp : 0 < p := by omega
  induction i with
  | zero => simpa using hc
  | succ i ih =>
    rw [pow_succ,← mul_assoc,← mul_assoc]
    exact repeat_base hp (dv.trans (dvd_mul_right ..)) (by positivity)
      (nl.trans (Nat.le_mul_of_pos_right _ (by positivity))) ih

private theorem core_cover (d e : ℕ) : Covers (core d e).properDivisors (480*3^d*11^e) := by
  rw [show core d e = 2079*3^d*11^e by unfold core; ring]
  have h := repeat_many (Or.inl rfl) (by decide : 693 ∣ 2079) (by decide) (le_refl 480) first d
  exact repeat_many (Or.inr rfl) ((by decide : 693 ∣ 2079).trans (dvd_mul_right ..))
    (by positivity) (Nat.le_mul_of_pos_right _ (by positivity)) h e

private theorem core_coprime (d e : ℕ) {u : ℕ} (hu : u.Prime) (ul : 31 ≤ u) : (core d e).Coprime u := by
  have step (p : ℕ) (hp : p.Prime) (pl : p < 31) : Nat.Coprime p u :=
    hp.coprime_iff_not_dvd.mpr (fun h => (pl.trans_le ul).ne ((Nat.prime_dvd_prime_iff_eq hp hu).mp h))
  exact (((step 3 (by decide) (by decide)).pow_left (d+3)).mul_left
    (step 7 (by decide) (by decide))).mul_left ((step 11 (by decide) (by decide)).pow_left (e+1))

private theorem core_sum (d e : ℕ) : (∑ x ∈ (core d e).divisors, x) = coef d e := by
  unfold core coef
  rw [((Nat.Coprime.mul_left ((by decide : Nat.Coprime 3 11).pow_left (d+3))
      (by decide : Nat.Coprime 7 11)).pow_right (e+1)).sum_divisors_mul,
    ((by decide : Nat.Coprime 3 7).pow_left (d+3)).sum_divisors_mul,
    geom_eq (by decide : Nat.Prime 11),geom_eq (by decide : Nat.Prime 3),
    show (∑ x ∈ (7:ℕ).divisors, x) = 8 by decide]

set_option maxHeartbeats 800000 in
private theorem limits {u t s r p q w : ℕ} (ul : 31 ≤ u)
    (ut : u+36 ≤ t) (ts : t+12 ≤ s) (sr : s+2 ≤ r) (rp : r+2 ≤ p) (pq : p+2 ≤ q) (qw : q+2 ≤ w)
    (hs : 2079*u*t*s*r*p*q*w < 10^21) :
    t ≤ 610 ∧ s ≤ 1100 ∧ r ≤ 2400 ∧ p ≤ 9000 ∧ q ≤ 130000 ∧ w ≤ 320000000 := by
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 2079*31*610*610*610*610*610*610)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 2079) (by omega : 31 ≤ u)) (by omega : 610 ≤ t)) (by omega : 610 ≤ s)) (by omega : 610 ≤ r)) (by omega : 610 ≤ p)) (by omega : 610 ≤ q)) (by omega : 610 ≤ w)))
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 2079*31*67*1100*1100*1100*1100*1100)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 2079) (by omega : 31 ≤ u)) (by omega : 67 ≤ t)) (by omega : 1100 ≤ s)) (by omega : 1100 ≤ r)) (by omega : 1100 ≤ p)) (by omega : 1100 ≤ q)) (by omega : 1100 ≤ w)))
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 2079*31*67*43*2400*2400*2400*2400)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 2079) (by omega : 31 ≤ u)) (by omega : 67 ≤ t)) (by omega : 43 ≤ s)) (by omega : 2400 ≤ r)) (by omega : 2400 ≤ p)) (by omega : 2400 ≤ q)) (by omega : 2400 ≤ w)))
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 2079*31*67*43*45*9000*9000*9000)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 2079) (by omega : 31 ≤ u)) (by omega : 67 ≤ t)) (by omega : 43 ≤ s)) (by omega : 45 ≤ r)) (by omega : 9000 ≤ p)) (by omega : 9000 ≤ q)) (by omega : 9000 ≤ w)))
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 2079*31*67*43*45*47*130000*130000)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 2079) (by omega : 31 ≤ u)) (by omega : 67 ≤ t)) (by omega : 43 ≤ s)) (by omega : 45 ≤ r)) (by omega : 47 ≤ p)) (by omega : 130000 ≤ q)) (by omega : 130000 ≤ w)))
  · by_contra! h
    exact hs.not_ge (le_trans (by decide : 10^21 ≤ 2079*31*67*43*45*47*49*320000000)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 2079) (by omega : 31 ≤ u)) (by omega : 67 ≤ t)) (by omega : 43 ≤ s)) (by omega : 45 ≤ r)) (by omega : 47 ≤ p)) (by omega : 49 ≤ q)) (by omega : 320000000 ≤ w)))

private theorem first_power {p i : ℕ} (hp : p.Prime) : p ≤ p^(i+1) := by
  simpa using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ i+1)

set_option maxHeartbeats 900000 in
private theorem scale {d e a b c h i j l u t s r p q w : ℕ}
    (low : u ≤ 31) (hu : u.Prime) (ul : 31 ≤ u) (ht : t.Prime) (ut : u+36 ≤ t)
    (hs₀ : s.Prime) (ts : t+12 ≤ s) (hr : r.Prime) (sr : s+2 ≤ r)
    (hp : p.Prime) (rp : r+2 ≤ p) (hq : q.Prime) (pq : p+2 ≤ q)
    (hw₀ : w.Prime) (qw : q+2 ≤ w)
    (hs : 2079*u*t*s*r*p*q*w < 10^21) :
    Covers (core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)).properDivisors
      (480*3^d*11^e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)) := by
  obtain ⟨tu,su,ru,pu,qu,wu⟩ := limits ul ut ts sr rp pq qw hs
  have h₀ := core_cover d e
  have cu := (core_coprime d e hu (by omega))
  have ct := (coprime_step hu ht (by omega) (core_coprime d e ht (by omega)) (a+1))
  have cs := (coprime_step ht hs₀ (by omega) (coprime_step hu hs₀ (by omega) (core_coprime d e hs₀ (by omega)) (a+1)) (b+1))
  have cr := (coprime_step hs₀ hr (by omega) (coprime_step ht hr (by omega) (coprime_step hu hr (by omega) (core_coprime d e hr (by omega)) (a+1)) (b+1)) (c+1))
  have cp := (coprime_step hr hp (by omega) (coprime_step hs₀ hp (by omega) (coprime_step ht hp (by omega) (coprime_step hu hp (by omega) (core_coprime d e hp (by omega)) (a+1)) (b+1)) (c+1)) (h+1))
  have cq := (coprime_step hp hq (by omega) (coprime_step hr hq (by omega) (coprime_step hs₀ hq (by omega) (coprime_step ht hq (by omega) (coprime_step hu hq (by omega) (core_coprime d e hq (by omega)) (a+1)) (b+1)) (c+1)) (h+1)) (i+1))
  have cw := (coprime_step hq hw₀ (by omega) (coprime_step hp hw₀ (by omega) (coprime_step hr hw₀ (by omega) (coprime_step hs₀ hw₀ (by omega) (coprime_step ht hw₀ (by omega) (coprime_step hu hw₀ (by omega) (core_coprime d e hw₀ (by omega)) (a+1)) (b+1)) (c+1)) (h+1)) (i+1)) (j+1))
  have lm₀ : 480 ≤ 480*3^d*11^e := (Nat.le_mul_of_pos_right _ (by positivity : 0 < 3^d)).trans
    (Nat.le_mul_of_pos_right _ (by positivity))
  have h1 := lift h₀ hu cu (by omega) (a+1)
  have lm1 := Nat.mul_le_mul lm₀ ((by omega : 31 ≤ u).trans (first_power (i:=a) hu))
  have h2 := lift h1 ht ct (by omega) (b+1)
  have lm2 := Nat.mul_le_mul lm1 ((by omega : 67 ≤ t).trans (first_power (i:=b) ht))
  have h3 := lift h2 hs₀ cs (by omega) (c+1)
  have lm3 := Nat.mul_le_mul lm2 ((by omega : 43 ≤ s).trans (first_power (i:=c) hs₀))
  have h4 := lift h3 hr cr (by omega) (h+1)
  have lm4 := Nat.mul_le_mul lm3 ((by omega : 45 ≤ r).trans (first_power (i:=h) hr))
  have h5 := lift h4 hp cp (by omega) (i+1)
  have lm5 := Nat.mul_le_mul lm4 ((by omega : 47 ≤ p).trans (first_power (i:=i) hp))
  have h6 := lift h5 hq cq (by omega) (j+1)
  have lm6 := Nat.mul_le_mul lm5 ((by omega : 49 ≤ q).trans (first_power (i:=j) hq))
  have h7 := lift h6 hw₀ cw (by omega) (l+1)
  exact h7

set_option maxHeartbeats 900000 in
private theorem not_weird {d e a b c h i j l u t s r p q w : ℕ}
    (uu : u ≤ 31) (tu : t ≤ 67) (scut : s < 80) (hu : u.Prime) (ul : 31 ≤ u) (ht : t.Prime) (ut : u+36 ≤ t)
    (hs₀ : s.Prime) (ts : t+12 ≤ s) (hr : r.Prime) (sr : s+2 ≤ r)
    (hp : p.Prime) (rp : r+2 ≤ p) (hq : q.Prime) (pq : p+2 ≤ q)
    (hw₀ : w.Prime) (qw : q+2 ≤ w)
    (hs : core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) < 10^21)
    (hw : Nat.Weird (core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)))
    (hd : ∀ x ∈ (core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)).properDivisors, x.Deficient) : False := by
  let n := core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1)
  have u₀ := hu.pos
  have t₀ := ht.pos
  have s₀ := hs₀.pos
  have r₀ := hr.pos
  have p₀ := hp.pos
  have q₀ := hq.pos
  have w₀ := hw₀.pos
  have dv : 2079*u*t*s*r*p*q*w ∣ n := by
    unfold n
    rw [factor_size]; exact dvd_mul_right ..
  have le := Nat.le_of_dvd hw.pos dv
  have cu := (core_coprime d e hu (by omega))
  have ct := (coprime_step hu ht (by omega) (core_coprime d e ht (by omega)) (a+1))
  have cs := (coprime_step ht hs₀ (by omega) (coprime_step hu hs₀ (by omega) (core_coprime d e hs₀ (by omega)) (a+1)) (b+1))
  have cr := (coprime_step hs₀ hr (by omega) (coprime_step ht hr (by omega) (coprime_step hu hr (by omega) (core_coprime d e hr (by omega)) (a+1)) (b+1)) (c+1))
  have cp := (coprime_step hr hp (by omega) (coprime_step hs₀ hp (by omega) (coprime_step ht hp (by omega) (coprime_step hu hp (by omega) (core_coprime d e hp (by omega)) (a+1)) (b+1)) (c+1)) (h+1))
  have cq := (coprime_step hp hq (by omega) (coprime_step hr hq (by omega) (coprime_step hs₀ hq (by omega) (coprime_step ht hq (by omega) (coprime_step hu hq (by omega) (core_coprime d e hq (by omega)) (a+1)) (b+1)) (c+1)) (h+1)) (i+1))
  have cw := (coprime_step hq hw₀ (by omega) (coprime_step hp hw₀ (by omega) (coprime_step hr hw₀ (by omega) (coprime_step hs₀ hw₀ (by omega) (coprime_step ht hw₀ (by omega) (coprime_step hu hw₀ (by omega) (core_coprime d e hw₀ (by omega)) (a+1)) (b+1)) (c+1)) (h+1)) (i+1)) (j+1))
  have fact : ∑ x ∈ n.divisors, x =
      coef d e*geom u (a+1)*geom t (b+1)*geom s (c+1)*geom r (h+1)*geom p (i+1)*geom q (j+1)*geom w (l+1) := by
    unfold n
    rw [(cw.pow_right (l+1)).sum_divisors_mul,
        (cq.pow_right (j+1)).sum_divisors_mul,
        (cp.pow_right (i+1)).sum_divisors_mul,
        (cr.pow_right (h+1)).sum_divisors_mul,
        (cs.pow_right (c+1)).sum_divisors_mul,
        (ct.pow_right (b+1)).sum_divisors_mul,
        (cu.pow_right (a+1)).sum_divisors_mul,
        geom_eq hu, geom_eq ht, geom_eq hs₀, geom_eq hr, geom_eq hp, geom_eq hq, geom_eq hw₀,core_sum]
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_lt hw.1
  change ∑ x ∈ n.properDivisors, x = n+z+1 at hz
  have excess : ∑ x ∈ n.divisors, x = 2*n+(z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
  have cov := scale (a:=a) (b:=b) (c:=c) (h:=h) (i:=i) (j:=j) (l:=l) (d:=d) (e:=e)
    uu hu ul ht ut hs₀ ts hr sr hp rp hq pq hw₀ qw (le.trans_lt hs)
  have bound : z+1 ≤ 480*3^d*11^e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^(l+1) := by
    have pos : 0 < core d e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1) := by unfold core; positivity
    have ub := upper pos hw₀ cw hd excess
    unfold core at ub
    refine ub.trans ?_
    calc
      _ = (2*2079)*(3^d*11^e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^l) := by ring
      _ ≤ (480*w)*(3^d*11^e*u^(a+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)*w^l) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have ok : allowed (z+1) := by
    have ev : 2 ∣ ∑ x ∈ n.divisors, x := by
      rw [fact]; unfold coef
      iterate 8 apply dvd_mul_of_dvd_left
      exact dvd_mul_of_dvd_right (by decide : 2 ∣ 8) _
    rw [excess] at ev
    by_contra bad
    have tiny : z+1=2 ∨ z+1=6 ∨ z+1=26 := by unfold allowed at bad;omega
    exact no_small uu tu scut hu ul ht ut hs₀ ts hr sr hp rp hq pq hw₀ qw hs (fact.symm.trans excess) tiny
  obtain ⟨T,hT,eT⟩ := cov (z+1) bound ok
  apply hw.2
  refine ⟨hw.pos,n.properDivisors \ T, sdiff_subset, ?_⟩
  have hh := sum_sdiff (f := fun x => x) hT
  change ∑ x ∈ n.properDivisors \ T, x = n
  change (∑ x ∈ n.properDivisors \ T, x) + ∑ x ∈ T, x = ∑ x ∈ n.properDivisors, x at hh
  omega

private def Fits (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

private theorem fixed_slot {p t : ℕ} {L : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ Fits ((p,t,true) :: L) xs) :
    ∃ ys, xs = (p,t) :: ys ∧ List.Forall₂ Fits L ys := by
  obtain ⟨⟨q,i⟩,ys,hf,hr,rfl⟩ := List.forall₂_cons_left_iff.mp h
  exact ⟨ys, by rw [show p = q from hf.2.1, show t = i from hf.2.2.2 rfl], hr⟩

private theorem free_slot {p t : ℕ} {L : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ Fits ((p,t,false) :: L) xs) :
    ∃ e ys, xs = (p,e+t) :: ys ∧ List.Forall₂ Fits L ys := by
  obtain ⟨⟨q,i⟩,ys,hf,hr,rfl⟩ := List.forall₂_cons_left_iff.mp h
  have hi : t ≤ i := hf.2.2.1
  exact ⟨i-t, ys, by rw [show p = q from hf.2.1, Nat.sub_add_cancel hi], hr⟩

private def after (ys : List (ℕ × ℕ)) (cutoff : ℕ) :=
  ys.foldr (fun x rest k =>
    k ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
    (fun _ : ℕ => True) cutoff

private def excludes (zs : List (ℕ × ℕ)) :=
  ((∀ x ∈ zs, x.1.Prime) ∧ zs.Pairwise (fun x y => x.1 < y.1)) →
  let n := (zs.map fun (p,e) => p ^ e).prod
  n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

private def closes (ss : List (ℕ × ℕ × Bool)) (k a : ℕ) :=
  ∀ xs ys : List (ℕ × ℕ), List.Forall₂ Fits ss xs ∧ after ys k ∧ ys.length = a → excludes (xs ++ ys)

end OMA.OddWeird2079At316779

open OMA.OddWeird2079At316779

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
  change closes [(3,3,false),(7,1,true),(11,1,false),(31,1,false),(67,1,false),(79,1,false)] 81 4
  rintro xs ys ⟨hx,hy,hlen⟩
  obtain ⟨⟨r,h⟩,ys,rfl,len₁⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨⟨p,i⟩,ys,rfl,len⟩ := List.length_eq_succ_iff.mp len₁
  obtain ⟨⟨q,j⟩,⟨w,l⟩,rfl⟩ := List.length_eq_two.mp len
  simp only [after, List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨sr, _, hr, _, hh,
      rp, _, hp, _, hi, pq, _, hq, _, hj, qw, _, hw₀, _, hl, _⟩ := hy
  obtain ⟨d,_,rfl,hx₁⟩ := free_slot hx
  obtain ⟨_,rfl,hx₂⟩ := fixed_slot hx₁
  obtain ⟨e,_,rfl,hx₃⟩ := free_slot hx₂
  obtain ⟨a,_,rfl,hx₄⟩ := free_slot hx₃
  obtain ⟨b,_,rfl,hx₅⟩ := free_slot hx₄
  obtain ⟨c,_,rfl,hx₆⟩ := free_slot hx₅
  obtain rfl := List.forall₂_nil_left_iff.mp hx₆
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  unfold excludes
  intro _
  dsimp only
  intro hs hw hd
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, ← mul_assoc] at hs hw hd
  exact not_weird (u:=31) (t:=67) (s:=79) le_rfl le_rfl (by decide) (by decide) le_rfl (by decide) le_rfl
    (by decide) le_rfl hr sr hp rp hq pq hw₀ qw (d:=d) (e:=e) (a:=a) (b:=b) (c:=c) (h:=h)
    (i:=i) (j:=j) (l:=l) hs hw hd
