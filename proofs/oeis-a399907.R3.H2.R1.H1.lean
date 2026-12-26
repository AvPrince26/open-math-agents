import OMAReductions.R_oeis_a399907_R3_H2_R1

-- Credit: @mjkang-estrella
/-!
B. Pawlik's OEIS A399907, https://oeis.org/A399907, after Dębski et al.,
"Finite and infinite barrycades", https://arxiv.org/abs/2609.18476.
Statement by Sudharsan Rajendiran. This proves the finite seed of reduction
R3.H2.R1 (#372278, credited there to OpenAI Codex), including its late
profiles. I use that reduction's actual and sum_increasing theorems, built
on @HilbertsProgram42's R3 (#329921), the positivity proof (#341250),
the gap argument of @jh005479-sudo and the prefix-sum method of @rongou
and @brennanmceachran.

The verification sweeps through intervals of partial SUMS. It runs the
rows in their original order within each interval. This truncates no
infinite row arbitrarily. Each row has a certificate that its next sum is
strictly beyond the current interval. A bit in F denotes a forbidden
sum relative to the lower endpoint. A bit in u denotes a used label
(including zero). A proposed next label x is checked by verifying the
bottom x+1 bits of their aligned union: all except x must be set.
The proof below transfers these tests to the actual infinite greedy
rows using the least-element property.

The first labels and the proposed moves within each row and interval
are encoded as base-2048 digits, low digit first. Neither the recorded
states nor the proposed moves are trusted. The kernel checks all of them.
-/

namespace BarrySeed
open Finset


private structure Info where
  k : ℕ
  s : ℕ
  u : ℕ

private def first (r : ℕ) : ℕ := (0x7cee85c234f621be75baa14e095f1520abc873cd2584aae50a921131fa378628b91412343b0658a61082083304b0680a00f01101601001001 >>> (11*r)) % 2048

private def mark (v x : ℕ) : ℕ := v ||| (1 <<< x)
private def earlier : ℕ → ℕ
  | 0 => 0
  | n+1 => mark (earlier n) (first n)
private def seen (r x : ℕ) : Bool := Nat.beq (((earlier r) >>> x) % 2) 1

private def report (r k x s : ℕ) : Bool :=
  let f := first r
  (if k = 0 then Nat.beq x f else
   if r = 2 then (if k = 1 then Nat.beq x 3 else if k = 2 then Nat.beq x 1 else true)
   else if r < 3 then true else if k+1 < f then Nat.blt (x+1) f else true) &&
  (if 1008 ≤ k ∧ k+2 ≤ f then
    let t := k*(k+1)/2+f
    let d := s-t
    Nat.ble t s && Nat.ble d 3 &&
    (if d = 2 then seen r (f-2) else
      if d = 3 then
        Nat.ble f (2*k+2) && seen r (2*k+4-f) && seen r (2*k+2-f)
      else true)
   else true)

private def mask (m : ℕ) := (1 <<< m) - 1
private def busy (b F s u : ℕ) : ℕ :=
  u ||| (if b ≤ s then F >>> (s-b) else (F <<< (b-s)) ||| mask (b+1-s))

private def checkRow (b e r : ℕ) (q : Info) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0,k,s,u,_,F =>
    if Nat.beq k q.k && Nat.beq s q.s && Nat.beq u q.u &&
      Nat.beq (busy b F s u % (1 <<< (e+1-s))) (mask (e+1-s)) then some F else none
  | n+1,k,s,u,z,F =>
    let x := z % 2048
    let t := s+x
    if Nat.blt b t && Nat.ble t e && Nat.beq (busy b F s u % (1 <<< (x+1))) (mask x)
       && report r k x t then
      checkRow b e r q n (k+1) t (mark u x) (z >>> 11) (mark F (t-b))
    else none

private def block (b e : ℕ) : ℕ → List Info → List Info → List ℕ → ℕ → Bool
  | _,[],[],[],_ => true
  | r,p::ps,q::qs,z::zs,F =>
    match checkRow b e r q (q.k-p.k) p.k p.s p.u z F with
    | none => false
    | some G => block b e (r+1) ps qs zs G
  | _,_,_,_,_ => false

open OMA.S_oeis_a399907 (row)
open OMA.R_oeis_a399907_R3_H2_R1 (actual sum_increasing)

private noncomputable abbrev a (r : ℕ) := row (r+1)
private noncomputable def P (r k : ℕ) := ∑ i ∈ range k, a r i

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem ps (r k : ℕ) : P r (k+1) = P r k + a r k := sum_range_succ ..
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem pm (r : ℕ) : StrictMono (P r) := sum_increasing (a:=a) actual r

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem mark_bit (u x i : ℕ) :
    (mark u x).testBit i = true ↔ u.testBit i = true ∨ i = x := by
  simp only [mark,Nat.shiftLeft_eq,one_mul,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,eq_comm (a:=x)]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem bit_seen (r x : ℕ) : seen r x = true → ∃ s < r, first s = x := by
  intro h
  have e : (earlier r).testBit x = true := by
    simpa only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] using
      (show earlier r / 2^x % 2 = 1 from by simpa only [seen,Nat.beq_eq,Nat.shiftRight_eq_div_pow] using h)
  clear h
  induction r with
  | zero => simp [earlier] at e
  | succ r ih =>
    rw [earlier,mark_bit] at e
    rcases e with e|e
    · obtain ⟨s,u,v⟩ := ih e
      exact ⟨s,by omega,v⟩
    · exact ⟨r,by omega,e.symm⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem bit_mask {u n m i : ℕ} (h : u % (1 <<< m) = mask n) (hi : i < m) :
    u.testBit i = true ↔ i < n := by
  have e := congrArg (fun z : ℕ => z.testBit i) h
  simp only [mask,Nat.shiftLeft_eq,one_mul,Nat.testBit_mod_two_pow,
    Nat.testBit_two_pow_sub_one,decide_eq_true hi,Bool.true_and] at e
  rw [e,decide_eq_true_eq]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem busy_bit {b F s u x : ℕ} (z : u.testBit 0 = true) :
    (busy b F s u).testBit x = true ↔
      u.testBit x = true ∨ s+x ≤ b ∨ F.testBit (s+x-b) = true := by
  unfold busy
  rw [Nat.testBit_or,Bool.or_eq_true]
  by_cases h : b ≤ s
  · rw [if_pos h,Nat.testBit_shiftRight,show s-b+x = s+x-b by omega]
    by_cases w : s+x ≤ b
    · have : x = 0 := by omega
      subst x
      simp [z]
    · simp [w]
  · rw [if_neg h,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft]
    simp only [mask,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,Bool.and_eq_true,decide_eq_true_eq]
    by_cases w : s+x ≤ b
    · simp [w, show x < b+1-s by omega]
    · simp [w, show ¬x < b+1-s by omega, show x ≥ b-s by omega, show x-(b-s) = s+x-b by omega]

private def Used (r k u : ℕ) : Prop :=
  ∀ x : ℕ, u.testBit x = true ↔ x = 0 ∨ ∃ j < k, a r j = x
private def Prior (r t : ℕ) : Prop := ∃ p < r, ∃ j > 0, t = P p j
private def Occupied (b e r k F : ℕ) : Prop :=
  ∀ t, b < t → t ≤ e → (F.testBit (t-b) = true ↔
    Prior r t ∨ ∃ j > 0, j ≤ k ∧ t = P r j)

private structure Safe (b r k s u : ℕ) : Prop where
  sum : s = P r k
  next : b < P r (k+1)
  used : Used r k u
  reports : ∀ j < k, report r j (a r j) (P r (j+1)) = true

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem free {b e r k s u F : ℕ} (h : Safe b r k s u) (o : Occupied b e r k F)
    (hu : P r (k+1) ≤ e) : (busy b F s u).testBit (a r k) ≠ true := by
  have v := actual r k
  unfold Ne
  rw [busy_bit ((h.used 0).mpr (.inl rfl)), h.used,h.sum,← ps,o _ h.next hu]
  rintro ((eq|⟨j,hj,eq⟩)|le|⟨p,hp,j,hj,eq⟩|⟨j,_,hj,eq⟩)
  · exact v.1.1.ne' eq
  · exact v.1.2.1 j hj eq
  · exact h.next.not_ge le
  · rw [ps] at eq
    exact v.1.2.2 p hp j hj eq
  · exact (pm r (Nat.lt_succ_of_le hj)).ne eq.symm

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem chosen {b e r k s u F x : ℕ} (h : Safe b r k s u) (o : Occupied b e r k F)
    (lb : b < s+x) (ub : s+x ≤ e)
    (hm : busy b F s u % (1 <<< (x+1)) = mask x) : a r k = x := by
  have nx := (bit_mask hm (Nat.lt_succ_self x)).not.mpr (lt_irrefl x)
  rw [busy_bit ((h.used 0).mpr (.inl rfl)), h.used, o _ lb ub] at nx
  have vx : a r k ≤ x := by
    apply (actual r k).2
    refine ⟨?_,?_,?_⟩
    · exact Nat.pos_of_ne_zero fun eq => nx (.inl (.inl eq))
    · exact fun j hj he => nx (.inl (.inr ⟨j,hj,he⟩))
    · intro p hp j hj he
      apply nx
      exact .inr (.inr (.inl ⟨p,hp,j,hj,by rw [h.sum];exact he⟩))
  rcases eq_or_lt_of_le vx with eq|lt
  · exact eq
  · have hu : P r (k+1) ≤ e := by rw [ps,← h.sum];omega
    exact (free h o hu ((bit_mask hm (Nat.lt_succ_of_lt lt)).mpr lt)).elim

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem advance_row {b r k s u : ℕ} (h : Safe b r k s u)
    (lb : b < s+a r k) (v : report r k (a r k) (s+a r k) = true) :
    Safe b r (k+1) (s+a r k) (mark u (a r k)) := by
  refine ⟨by rw [h.sum,ps],?_,?_,?_⟩
  · rw [h.sum,←ps] at lb
    exact lb.trans (pm r (Nat.lt_succ_self _))
  · intro x
    rw [mark_bit,h.used]
    constructor
    · rintro ((eq|⟨i,hi,eq⟩)|eq)
      · exact .inl eq
      · exact .inr ⟨i,by omega,eq⟩
      · exact .inr ⟨k,by omega,eq.symm⟩
    · rintro (eq|⟨i,hi,eq⟩)
      · exact .inl (.inl eq)
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
      · exact .inl (.inr ⟨i,lt,eq⟩)
      · exact .inr eq.symm
  · intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
    · exact h.reports _ lt
    · rwa [ps,←h.sum]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem add_sum {b e r k F : ℕ} (o : Occupied b e r k F)
    (lb : b < P r (k+1)) : Occupied b e r (k+1) (mark F (P r (k+1)-b)) := by
  intro t ht hu
  rw [mark_bit,o t ht hu]
  constructor
  · rintro ((a'|⟨i,hp,hi,eq⟩)|eq)
    · exact .inl a'
    · exact .inr ⟨i,hp,by omega,eq⟩
    · exact .inr ⟨k+1,by omega,le_rfl,by omega⟩
  · rintro (p|⟨i,hp,hi,eq⟩)
    · exact .inl (.inl p)
    rcases lt_or_eq_of_le hi with lt|rfl
    · exact .inl (.inr ⟨i,hp,by omega,eq⟩)
    · exact .inr (by rw [eq])

private def Good (b r : ℕ) (p : Info) : Prop :=
  p.s ≤ b ∧ Safe b r p.k p.s p.u

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem row_ok {b e r k s u z F G n : ℕ} {q : Info}
    (h : Safe b r k s u) (hs : s ≤ e) (o : Occupied b e r k F)
    (v : checkRow b e r q n k s u z F = some G) :
    Good e r q ∧ Occupied b e (r+1) 0 G := by
  induction n generalizing k s u z F with
  | zero =>
    rw [checkRow] at v
    split at v
    · rename_i hv
      simp only [Bool.and_eq_true,Nat.beq_eq] at hv
      rcases hv with ⟨⟨⟨rfl,rfl⟩,rfl⟩,hm⟩
      obtain rfl := Option.some.inj v
      have up : e < P r (q.k+1) := by
        by_contra! hn
        have hh : q.s + a r q.k ≤ e := by rwa [h.sum,←ps]
        have lt : a r q.k < e+1-q.s := by omega
        exact free h o hn ((bit_mask hm lt).mpr lt)
      refine ⟨⟨hs,h.sum,up,h.used,h.reports⟩,?_⟩
      intro t ht hu
      rw [o _ ht hu]
      constructor
      · rintro (⟨p,hp,j,hj,eq⟩|⟨j,hj,_,eq⟩)
        · exact .inl ⟨p,by omega,j,hj,eq⟩
        · exact .inl ⟨r,by omega,j,hj,eq⟩
      · rintro (⟨p,hp,j,hj,eq⟩|⟨j,hj,hj',_⟩)
        · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hp) with lt|rfl
          · exact .inl ⟨p,lt,j,hj,eq⟩
          · exact .inr ⟨j,hj,by
              by_contra! hlt
              exact (up.trans_le ((pm _).monotone hlt)).not_ge (eq ▸ hu),eq⟩
        · omega
    · contradiction
  | succ n ih =>
    rw [checkRow] at v
    split at v
    · rename_i hv
      simp only [Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq,Nat.blt_eq] at hv
      obtain ⟨⟨⟨lb,ub⟩,hm⟩,rep⟩ := hv
      have eq := chosen h o lb ub hm
      rw [←eq] at lb ub rep v
      apply ih (advance_row h lb rep) ub _ v
      rw [h.sum,←ps]
      exact add_sum o h.next
    · contradiction

private def AllRows (b : ℕ) : ℕ → List Info → Prop
  | r,[] => r = 41
  | r,p::ps => Good b r p ∧ AllRows b (r+1) ps

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem block_ok {b e r F : ℕ} {ps qs : List Info} {zs : List ℕ}
    (le : b ≤ e) (p : AllRows b r ps) (o : Occupied b e r 0 F)
    (v : block b e r ps qs zs F = true) : AllRows e r qs := by
  induction ps generalizing r F qs zs with
  | nil =>
    cases qs <;> cases zs <;> simp [block] at v
    exact p
  | cons x xs ih =>
    cases qs with
    | nil => cases zs <;> simp [block] at v
    | cons y ys =>
      cases zs with
      | nil => simp [block] at v
      | cons z zs =>
        rw [AllRows] at p ⊢
        rw [block] at v
        split at v
        · contradiction
        · rename_i G hg
          have o₁ : Occupied b e r x.k F := by
            intro t ht hu
            rw [o t ht hu]
            constructor
            · rintro (h|⟨j,hj,hh,_⟩)
              · exact .inl h
              · omega
            · rintro (h|⟨j,_,hj,eq⟩)
              · exact .inl h
              · have ge := ((pm r).monotone hj).trans (p.1.2.sum ▸ p.1.1 : P r x.k ≤ b)
                omega
          obtain ⟨a',o'⟩ := row_ok p.1.2 (p.1.1.trans le) o₁ hg
          exact ⟨a',ih p.2 o' v⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem move {b e : ℕ} {ps qs : List Info} {zs : List ℕ}
    (p : AllRows b 0 ps) (le : b ≤ e)
    (v : block b e 0 ps qs zs 0 = true) : AllRows e 0 qs := by
  refine block_ok le p ?_ v
  intro t _ _
  simp [Prior]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem beginRows : AllRows 0 0 (List.replicate 41 ⟨0,0,1⟩) := by
  suffices ∀ r n : ℕ, r+n=41 → AllRows 0 r (List.replicate n ⟨0,0,1⟩) from this _ _ rfl
  intro r n
  induction n generalizing r with
  | zero => intro e; exact e
  | succ n ih =>
    intro e
    rw [List.replicate_succ,AllRows]
    refine ⟨⟨le_rfl,by simp [P],?_,?_,?_⟩,ih _ (by omega)⟩
    · simpa only [P,range_zero,sum_empty] using pm r (Nat.lt_succ_self 0)
    · intro x
      change (1:ℕ).testBit x = true ↔ x = 0 ∨ ∃ j < 0, a r j = x
      rw [show (1:ℕ) = 2^0 by rfl,Nat.testBit_two_pow]
      simp [eq_comm]
    · intro j hj; exact False.elim (Nat.not_lt_zero _ hj)

private def endTest : ℕ → List Info → Bool
  | _,[] => true
  | r,p::ps => Nat.ble 3 p.k && (Nat.beq r 40 || Nat.ble (first r) p.k) && endTest (r+1) ps

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem finished {e t : ℕ} {ps : List Info} (p : AllRows e t ps)
    (v : endTest t ps = true) (r : ℕ) (lo : t ≤ r) (hi : r < 41) :
    ∀ k : ℕ, k < 3 ∨ (r < 40 ∧ k < first r) → report r k (a r k) (P r (k+1)) = true := by
  induction ps generalizing t with
  | nil =>
    rw [AllRows] at p
    omega
  | cons x xs ih =>
    rw [AllRows] at p
    simp only [endTest,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,Nat.beq_eq] at v
    rcases eq_or_lt_of_le lo with rfl|lt
    · intro i w
      exact p.1.2.reports i (by omega)
    · exact ih p.2 v.2 lt

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem seed (certified : ∀ r : ℕ, r < 41 → ∀ k : ℕ, k < 3 ∨ (r < 40 ∧ k < first r) →
    report r k (a r k) (P r (k+1)) = true) : OMA.R_oeis_a399907_R3_H2_R1.H1 := by
  have start (r : ℕ) (hr : r < 41) : a r 0 = first r := by
    have h := (Bool.and_eq_true_iff.mp (certified r hr 0 (.inl (by decide)))).1
    simpa only [if_true,Nat.beq_eq] using h
  have p1 : a 2 1 = 3 := by
    have h := (Bool.and_eq_true_iff.mp (certified 2 (by decide) 1 (.inl (by decide)))).1
    simpa using h
  have p2 : a 2 2 = 1 := by
    have h := (Bool.and_eq_true_iff.mp (certified 2 (by decide) 2 (.inl (by decide)))).1
    simpa using h
  refine ⟨⟨start 0 (by decide) |>.trans (by decide +kernel),
    start 1 (by decide) |>.trans (by decide +kernel),start 2 (by decide) |>.trans (by decide +kernel),
    start 3 (by decide) |>.trans (by decide +kernel),start 5 (by decide) |>.trans (by decide +kernel),
    start 6 (by decide) |>.trans (by decide +kernel)⟩,
    ⟨p1,p2⟩,start 40 (by decide) |>.trans (by decide +kernel),?_,?_⟩
  · intro r hr h3 i ip hi
    change i+1 < a r 0 at hi
    change a r i+1 < a r 0
    rw [start r (by omega)] at hi ⊢
    have h := (Bool.and_eq_true_iff.mp (certified r (by omega) i (.inr ⟨hr,by omega⟩))).1
    simpa only [if_neg (show i ≠ 0 by omega),if_neg (show r ≠ 2 by omega),
      if_neg (show ¬r < 3 by omega),if_pos hi,Nat.blt_eq] using h
  · intro r hr hf i ip hi
    change 40 ≤ a r 0 at hf
    change i+2 ≤ a r 0 at hi
    rw [start r (by omega)] at hi hf
    have h := (Bool.and_eq_true_iff.mp (certified r (by omega) i (.inr ⟨hr,by omega⟩))).2
    let t := i*(i+1)/2 + first r
    let d := P r (i+1)-t
    have hv : t ≤ P r (i+1) ∧ d ≤ 3 ∧
        (if d = 2 then seen r (first r-2) else if d = 3 then
         Nat.ble (first r) (2*i+2) && seen r (2*i+4-first r) && seen r (2*i+2-first r)
         else true) = true := by
      rw [if_pos (show 1008 ≤ i ∧ i+2 ≤ first r from ⟨ip,hi⟩)] at h
      have hh := Bool.and_eq_true_iff.mp h
      have h₂ := Bool.and_eq_true_iff.mp hh.1
      exact ⟨Nat.ble_eq.mp h₂.1,Nat.ble_eq.mp h₂.2,hh.2⟩
    refine ⟨d,hv.2.1,?_,?_,?_⟩
    · change P r (i+1) = (i+1).choose 2 + a r 0 + d
      rw [start r (by omega),Nat.choose_two_right,Nat.add_sub_cancel,Nat.mul_comm (i+1)]
      exact (Nat.add_sub_of_le hv.1).symm
    · intro e
      have hv' := hv.2.2
      rw [if_pos e] at hv'
      obtain ⟨s,hs,eq⟩ := bit_seen _ _ hv'
      refine ⟨s,hs,?_⟩
      change a s 0+2 = a r 0
      rw [start s (by omega),start r (by omega),eq]
      omega
    · intro e
      have hv' := hv.2.2
      rw [if_neg (show d ≠ 2 by omega),if_pos e] at hv'
      simp only [Bool.and_eq_true,Nat.ble_eq] at hv'
      obtain ⟨⟨le,x⟩,y⟩ := hv'
      obtain ⟨s,hs,eq⟩ := bit_seen _ _ x
      obtain ⟨u,hu,eq'⟩ := bit_seen _ _ y
      refine ⟨⟨s,hs,?_⟩,⟨u,hu,?_⟩⟩
      · change a s 0 + a r 0 = 2*i+4
        rw [start s (by omega),start r (by omega),eq]
        omega
      · change a u 0 + a r 0 = 2*i+2
        rw [start u (by omega),start r (by omega),eq']
        omega

private def t0 : List Info := List.replicate 41 ⟨0,0,1⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem g0 : AllRows 0 0 t0 := beginRows

private noncomputable def t1 : List Info := [
  ⟨64,2080,(mask 65 - 0x0)⟩,
  ⟨63,2079,(mask 65 - 0x2)⟩,
  ⟨63,2078,(mask 65 - 0x4)⟩,
  ⟨63,2070,(mask 65 - 0x400)⟩,
  ⟨63,2064,0x1fffffffffffeffff⟩,
  ⟨63,2051,0x1ffffffffdfffffff⟩,
  ⟨63,2041,0x1ffffff7fffffffff⟩,
  ⟨63,2029,0x1fff7ffffffffffff⟩,
  ⟨63,2028,0x8007fffffffffffffff⟩,
  ⟨63,2055,0x40000000007fffffffffffffff⟩,
  ⟨62,2021,((1 <<< 130) + mask 62 - 0x0)⟩,
  ⟨62,2023,((1 <<< 132) + mask 62 - 0x0)⟩,
  ⟨62,2057,((1 <<< 166) + mask 62 - 0x0)⟩,
  ⟨61,2033,((1 <<< 203) + mask 61 - 0x0)⟩,
  ⟨61,2066,((1 <<< 236) + mask 61 - 0x0)⟩,
  ⟨60,2052,((1 <<< 282) + mask 60 - 0x0)⟩,
  ⟨59,2032,((1 <<< 321) + mask 59 - 0x0)⟩,
  ⟨58,2025,((1 <<< 370) + 0x6ffffffffffffff)⟩,
  ⟨58,2047,((1 <<< 394) + mask 58 - 0x0)⟩,
  ⟨57,2040,((1 <<< 444) + mask 57 - 0x0)⟩,
  ⟨56,2046,((1 <<< 506) + mask 56 - 0x0)⟩,
  ⟨55,2035,((1 <<< 550) + mask 55 - 0x0)⟩,
  ⟨55,2069,((1 <<< 584) + mask 55 - 0x0)⟩,
  ⟨54,2077,((1 <<< 645) + 0x5fffffffffffff)⟩,
  ⟨53,2065,((1 <<< 686) + 0x2fffffffffffff)⟩,
  ⟨51,2053,((1 <<< 777) + 0xbffffffffffff)⟩,
  ⟨50,2068,((1 <<< 841) + 0x9ffffffffffff)⟩,
  ⟨48,2058,((1 <<< 926) + 0x1efffffffffff)⟩,
  ⟨47,2059,((1 <<< 968) + 0x112fffffffffff)⟩,
  ⟨45,2037,((1 <<< 1045) + 0x4fffffffffff)⟩,
  ⟨44,2060,((1 <<< 1108) + 0x63ffffffffff)⟩,
  ⟨42,2061,((1 <<< 1199) + 0x5ffffffffff)⟩,
  ⟨40,2045,((1 <<< 1248) + 0xa06fffffffff)⟩,
  ⟨38,2049,((1 <<< 1346) + 0x3fffffffff)⟩,
  ⟨37,2076,((1 <<< 1390) + 0x20407ffffffff)⟩,
  ⟨33,2067,((1 <<< 1523) + 0x402f7ffffff)⟩,
  ⟨30,2056,((1 <<< 1569) + 0x10243cffbfff)⟩,
  ⟨25,2062,((1 <<< 1694) + 0x100044d91ffff)⟩,
  ⟨21,2074,((1 <<< 1800) + 0x12a1e5fdf)⟩,
  ⟨17,2072,((1 <<< 1858) + 0x8041e007ff)⟩,
  ⟨8,2075,((1 <<< 1998) + 0x40000800d7)⟩]

private noncomputable def c1 : List ℕ := [
  0x800fc1f03d0780ec1d0390700dc1b0350680cc190310600bc1702d0580ac1502905009c1302504808c1102104007c0f01d03806c0d01903005c0b01502804c0901102003c0700d01802c0500901001c0300500800c01001,
  0x1001f83e07a0f01d83a0720e01b83606a0d0198320620c01782e05a0b01582a0520a01382604a090118220420800f81e03a0700d81a0320600b81602a050098120220400780e01a0300580a0120200380600a01001802,
  0x1001f83e07a0f01d83a0720e01b83606a0d0198320620c01782e05a0b01582a0520a01382604a090118220420800f81e03a0700d81a0320600b81602a050098120220400780e01a0300580a0120200380600a00401804,
  0x1001f83e07a0f01d83a0720e01b83606a0d0198320620c01782e05a0b01582a0520a01382604a090118220420800f81e03a0700d81a0320600b81602a050098120220400780e01a0300480800e00c030050040100080b,
  0x1001f83e07a0f01d83a0720e01b83606a0d0198320620c01782e05a0b01582a0520a01382604a090118220420800f81e03a0700d81a0320600b81602a0500981201e0380600d0160280200901000c0380600200802811,
  0x1001f83e07a0f01d83a0720e01b83606a0d0198320620c01782e05a0b01582a0520a01382604a090118220420800f81c0360680c81802e0580a8140260480780e0200440480d01801c0580a0100040100600a0100181e,
  0x1001f83e07a0f01d83a0720e01b83606a0d0198320620c01782e05a0b01582a052098128240460841102003e0780e81c0360680c81802e0500981602a0380680c01e048080110100280480500e0100100100602c03028,
  0x1001f83e07a0f01d83a0720e01b83606a0c81883005e0b81602d0560a814827050098128240460881082003e0780e81a0320700d81802a0580b8140260440700d01802c0800f0140200300400a01c0180900400409034,
  0xf81e83c0760e81c83806e0d81a8340660c81883005e0b81602d0560a41502604809c1402504408c1082003e0780e81c0360680a01803205c0b0150260480800e01a030078110100140200a00602c0300100e0080484b,
  0xf81e83c0760e81c83806e0d81a8340620cc1903005e0b41702c0560a81482804e098128240460881002103e0780e81a03806c0c01503205c0a013024058088100120380400f0160180600501a0080500100601003866,
  0x1e83c0760e81c83806c0dc1a8330680c81883005e0b81602b0540b41482804e0941302404408c1082003c07c0d81d0320600b81c0340500a81602403c0980c0220180800a00a0240380801c0100580300403400882,
  0x1e83b0780e81b8390700d81a8340660c81883005e0b81582a05a0b01482804e098128210400880f82404606c0e81e0340600b81c03204c0a0110240580581502003c03805014024040060080380080c00400c06884,
  0x1e83c0760e81c03706c0e41a8340660c81883005e0b81582d0580a81482604a08c140270480840f01f0440741001c03206c0c01702c0540901a01e044080130160340200501000c0600a0020180101401c01c048a6,
  0x3c0740ec1c83806e0d81a8340600c41983205e0b81682c0560a81482404409c1282804c0841001e04607c0e81c0360540a01802e04c090110340640800c01e0380400401a0240300501600c0080a00e058010cb,
  0x3b0780dc1d03606a0d01c8380640cc1883005e0b81682c0560a81482804e094120220400981081f03a08c0e01b0340580f01902a04c0901003003c070170220200600a00a02c0200300c01c04801004050068ec,
  0x740ec1c83806e0d81a0350640cc1803105e0b41702b0580a8148270460881402604a0841001f0480780e81c03406c0c81802e050088160260480780d01802c0800501c02403801008028018060100080a91a,
  0xe81c83806e0d81a8330640d01883005c0a81482c05a0bc1582804e0841282404c0881001c03c07c0d01d04606c0c81602e038080180260300a81201603404007028010078030040240080500c02808941,
  0x1d03906e0d41b0330640c01a03105c0a41682c0560bc1502804e094120260460841001f03c0600e81c02e0681101b0320480b01402a0200701301a03c0200a0160180600900e0400080502200801972,
  0x1c83806e0d81a8340660c81802e05e0b41882c0520ac14027054080120250460980e8160340840f01902e07c0e0220360600981001e02c08812010038018040140340301500e030048050040500098a,
  0x3806e0d41a0330640c41b03005c0bc1402d0560a8148230580981282704807c0e81e0440800881a0420500801b0380600781901a05c0401601804c018090240080a80501c0100080601402c039bc,
  0x6e0d41b0340660b8190310600bc1682a0520b01402b04a09c1302404007c0d82303c0880e0210300500d00f03a05c0b00e0260400c80d02a01c0600b004024028110060100900100c020051fa,
  0xd41a03206c0c41803305e0b81582a05a0a41602804e0981181f044094108240400780b81d03806c0c01a0260540781001806404816014044028060100080700301a0040900401605003a26,
  0xcc1b0350680c81803105c0b4178260520b01582504e0a8120220400a00e82303c0700d8210320540b81003402c0900f02c0380680900e044040020300280281300c0040601400800c0fa48,
  0x198360640c01783105c0d01682b0540a41602804e0981202004a07c1082303a0781101b02e0700681a0320540a00302204c0800b018014048180080480400701e0280300100405807285,
  0x350660c41802f05c0c8140290480981181d0540ac168270580881081f04a0800c01e03805c0a01b0160400b01900e0380600d02601808805010054078030040100d001012048052ae,
  0xcc1802e0560bc160310540b413029050094138220460840e0200480480f01d0340640f81002a0440700f028030068170140080c0080020140d80902600c0200b00c05803b09,
  0x1702f0600b41982c0560a41382604a0a01202a0460800e81e0300840f8170440580980d03406c0880f00c0380a81202801c0401c002024028100140100101901600c06349,
  0x440b81783005a0ac150230520981202704a084100280360780e01703a0600d01203207c0a80800e04007811026038068090140080301401800c0281601601000b9e,
  0xc01582a0520d016826044094118270500840e81e03806c0c81a01e044100150280580980e0180600480a02402c0b80500e040068060060900080400407c043c8,
  0x280520ac1502405c0801182604e0880e81f0420700d8250340440c81802e03c0681402601c0900e01605402006010028080160040240280103c00c06415,
  0x5009c128260480881702904007c168230420780e01b0300740801501a0300a00f0260480481700a038040030320280100402202c030070340040b454,
  0x1502704c08c110240500800e81e0260940c81803406c0f8120180540b00601e044050090380400a00801a010028170060040700b04200803caf,
  0x46088128260400781681c0360600d02102e02c0f8150200500900c01a0380501900a0440201301e058030070060200e80200202417ce0,
  0x1202203e07410825034078088190240700781b01c0580a01700a02c08018010018048130180100101500e0340182300208005542,
  0x220420681501903a0780781f0100540b81300c0800581801806c0280e0200280381400604806801038044020160040c404d6e,
  0x2103405c0e01801e0781501f0260540e80901a0280380b0080400400600a064018110040500600102c048075f3,
  0xe81702403c0a80a0280580281b0260940180201a0200d00b012088020070380180080c02004416621,
  0x1801006c0781e01a0500800e0020680280c00e05c048040140880100601600c1869e,
  0xb03604c0900a028038048190220200e80700c0040180204003002708,
  0x102e0240401e00c00c0b0070080280a80503000813f42,
  0x404c0200600209803fce]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem g1 : AllRows 2080 0 t1 := move (zs:=c1) g0 (by decide) (by decide +kernel)

private noncomputable def t2 : List Info := [
  ⟨128,8256,(mask 129 - 0x0)⟩,
  ⟨127,8255,(mask 129 - 0x2)⟩,
  ⟨127,8254,(mask 129 - 0x4)⟩,
  ⟨127,8246,(mask 129 - 0x400)⟩,
  ⟨127,8240,(mask 129 - 0x10000)⟩,
  ⟨127,8227,(mask 129 - 0x20000000)⟩,
  ⟨127,8217,(mask 129 - 0x8000000000)⟩,
  ⟨127,8205,(mask 129 - 0x8000000000000)⟩,
  ⟨127,8182,(mask 129 - 0x4000000000000000000)⟩,
  ⟨127,8155,0x1ffffffdfffffffffffffffffffffffff⟩,
  ⟨127,8131,((1 <<< 130) + mask 127 - 0x0)⟩,
  ⟨127,8133,((1 <<< 132) + mask 127 - 0x0)⟩,
  ⟨127,8167,((1 <<< 166) + mask 127 - 0x0)⟩,
  ⟨127,8204,((1 <<< 203) + mask 127 - 0x0)⟩,
  ⟨127,8237,((1 <<< 236) + mask 127 - 0x0)⟩,
  ⟨126,8157,((1 <<< 282) + mask 126 - 0x0)⟩,
  ⟨126,8196,((1 <<< 321) + mask 126 - 0x0)⟩,
  ⟨126,8245,((1 <<< 370) + mask 126 - 0x0)⟩,
  ⟨125,8144,((1 <<< 394) + mask 125 - 0x0)⟩,
  ⟨125,8194,((1 <<< 444) + mask 125 - 0x0)⟩,
  ⟨124,8132,((1 <<< 506) + mask 124 - 0x0)⟩,
  ⟨124,8176,((1 <<< 550) + mask 124 - 0x0)⟩,
  ⟨124,8210,((1 <<< 584) + mask 124 - 0x0)⟩,
  ⟨123,8148,((1 <<< 645) + mask 123 - 0x0)⟩,
  ⟨123,8189,((1 <<< 686) + mask 123 - 0x0)⟩,
  ⟨122,8158,((1 <<< 777) + mask 122 - 0x0)⟩,
  ⟨122,8222,((1 <<< 841) + mask 122 - 0x0)⟩,
  ⟨121,8187,((1 <<< 926) + 0x2ffffffffffffffffffffffffffffff)⟩,
  ⟨121,8228,((1 <<< 968) + mask 121 - 0x0)⟩,
  ⟨120,8185,((1 <<< 1045) + mask 120 - 0x0)⟩,
  ⟨120,8248,((1 <<< 1108) + mask 120 - 0x0)⟩,
  ⟨119,8220,((1 <<< 1199) + mask 119 - 0x0)⟩,
  ⟨118,8151,((1 <<< 1248) + mask 118 - 0x0)⟩,
  ⟨118,8250,((1 <<< 1346) + 0x5fffffffffffffffffffffffffffff)⟩,
  ⟨117,8177,((1 <<< 1390) + 0x2fffffffffffffffffffffffffffff)⟩,
  ⟨116,8193,((1 <<< 1523) + mask 116 - 0x0)⟩,
  ⟨116,8239,((1 <<< 1569) + mask 116 - 0x0)⟩,
  ⟨115,8249,((1 <<< 1694) + mask 115 - 0x0)⟩,
  ⟨114,8251,((1 <<< 1800) + 0x49bfffffffffffffffffffffffffff)⟩,
  ⟨113,8186,((1 <<< 1858) + mask 113 - 0x0)⟩,
  ⟨112,8214,((1 <<< 1998) + mask 112 - 0x0)⟩]

private noncomputable def c2 : List ℕ := [
  0x1001fc3f07d0f81ec3d0790f01dc3b0750e81cc390710e01bc3706d0d81ac350690d019c330650c818c310610c017c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c21041,
  0x1001fc3f07d0f81ec3d0790f01dc3b0750e81cc390710e01bc3706d0d81ac350690d019c330650c818c310610c017c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c21041,
  0x1001fc3f07d0f81ec3d0790f01dc3b0750e81cc390710e01bc3706d0d81ac350690d019c330650c818c310610c017c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c21041,
  0x1001fc3f07d0f81ec3d0790f01dc3b0750e81cc390710e01bc3706d0d81ac350690d019c330650c818c310610c017c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c21041,
  0x1001fc3f07d0f81ec3d0790f01dc3b0750e81cc390710e01bc3706d0d81ac350690d019c330650c818c310610c017c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c21041,
  0x1001fc3f07d0f81ec3d0790f01dc3b0750e81cc390710e01bc3706d0d81ac350690d019c330650c818c310610c017c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c21041,
  0x1001fc3f07d0f81ec3d0790f01dc3b0750e81cc390710e01bc3706d0d81ac350690d019c330650c818c310610c017c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c21041,
  0x1001fc3f07d0f81ec3d0790f01dc3b0750e81cc390710e01bc3706d0d81ac350690d019c330650c818c310610c017c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c21041,
  0x1001fc3f07d0f81ec3d0790f01dc3b0750e81cc390710e01bc3706d0d81ac350690d019c330650c818c310610c017c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d0981242404708c114220430841042003f,
  0x1001fc3f07d0f81ec3d0790f01dc3b0750e81cc390710e01bc3706d0d81ac350690d019c320630c41843005f0bc1742e05b0b41642c0570ac1542a0530a41442804f09c1342584c0941242404708a118220430841002083f,
  0x7e0fa1f03d87a0f21e03b8760ea1d0390730e21c03786e0da1b03586a0d21a0338660ca190318620c21802f85e0ba1702d8590b41602b8560aa14c2a0520a21402704f09a1302584a0921202384608a110208400861081f83e,
  0x7e0fa1f03d87a0f21e03b8760ea1cc3a0720e21c03786e0da1b03586a0d21a0338660ca190318620c21802f85e0ba1702d05b0b21602b8560a8154298520a213c2804e09a1302584a0921202384608a108200440861041f83e,
  0x7e0fa1f03d87a0f21e03b8760ea1d0398720e21c03786e0da1ac3606a0d21a0338650cc190318620c01842f85e0ba1702d85a0b21602b8560a61482a8540a21402704f09a1302584a0921202384608a1102184207e1002083e,
  0x3f07d0f81ec3d0790f01dc3b0750e81cc390710e01bc3706c0da1ac3486a0d0198320670ca18c310610c017c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504509212023846088104218420800fc1e83e,
  0x3f07d0f81ec3d0790ec1d43c0770e81cc390710e01bc3706d0d81ac3486a0ce1a0330650c818c310610c017c2f05d0b816c2d0590b015c2b0550a8148298500a21382684f0961302504909011c2284608810c210410800fc1f03d,
  0x3e87c0f61e83c8780ee1d83a8730e81c8388700de1b43706c0d61a4350680ce198328640c6188308600be1782e05d0b61682c8580ae1582a8540a61482884e09e1402684c0961282404908e118218450881082084007e0f81e83c,
  0x1f43e07a0f61e43c0750ee1d83a0730e41c43806f0dc1b43606b0d21a8338680cc194320630c41842f85d0c01782e05b0b41642c0570a81582a8530a41442804d09e1302704b0941242384808a118218440841042003e07a0fc1d83c,
  0xf81ec3d07d0f21e03b8760ea1d0398720e21c03786e0da1b03586a0d21a0338660ca190318620c21802f05f0ba1702d05b0b215c2c0560aa150290530a21402704f09a1302584909411c2404608a10c210440820fc2003e07a0f01d838,
  0x1f03d87a0f21e03b8760ea1d0398720e21bc3806e0da1b03586a0d21a0338660c8194318620c01842f05f0ba1702d85a0b015c2b0590aa150298520a213c2804d0981382504b0901242384608a10c220420821001f83e07a0f01d83a,
  0xf81e43d87a0ee1e03b0750e81cc390710de1b8368700d81a8358690d0198338650c818c310600c217c2f05d0b816c2c85a0ae1582c0540a61542905109e1402604e09a12c2404a09211823845086110208420800fc1f03d0760e81e039,
  0xf61e83c8780ee1d83a8740e61c43906e0e01bc3686c0d41ac340690ce198328640c418c308600be1782e05b0ba1682c0590ae1582a8540a41442985009e1382684c0961282484808e118220450841042183f07c0f41e03b0800e81c838,
  0x7b0f41e43c0770ec1d4390710e81cc3806f0da1b83486c0d41ac340660ce194320630c41843005f0ba1782e05b0b41602c8570ac1542a0530a21482804f0961342504e0981242404708c114220430821002103f07c0ec1e83a0780e01c837,
  0x7b0f41e43c0770e61d83a0720ea1c4378700dc1b43606b0d41a4340660ce194320630c21802f05f0c41742e05a0b61642c0570aa1582a0530a41442684e0a013c2604b0921202504708c110228430841041f04007a0f01f83a0760e41c037,
  0x7a0f21dc3c0760ea1d0398720e21c03786e0d81b43506b0d01a4330650c619c320620c21802f05f0ba1702d85a0ae1642c0560aa150288530a41402784e0981342584a09211c24046088114218410841001e03b07e0f41f0390740e01b835,
  0x3d0790ee1e03b0750e81cc390710dc1c03786d0d81ac350690d0194330670c818c310600be1783085d0b816c2d0590ae1602b0550a814c2905109c13c2685009812c2484a09011823845082110218420800fc1e83e0740f01d8390700dc1b034,
  0x1e43c0770ec1d43a0730e41c4378700da1b83586c0d41a0348670cc194318620c21802f85d0bc1902e05a0b615c2c8580ac1542a0530a41442705009e1302684b0901242504608e114220430841042003e07e0f41d83c0720d01b03806a0e81b832,
  0xf21e03b0770ea1cc3a0720e21b8368700de1ac3606a0d019c330650d2190318620c217c3005e0ba1702d85a0b21602b0570aa150298520a21402784c0961382504d092120228470861101f8410841181f04007a0f01d83a0700dc1c8360640d418834,
  0x770ea1e43b0740e61c83886f0e01b83686c0d61a8348680ce198328630c41903085f0c01782e85a0b816c2c0590ae158298550a81442905009c13c2504d09212c2404c08e118228430841042204007c0fc1e03b07a0e81c8370700d41a0330640b01b031,
  0x3c0770ec1d43a0730e21c83806f0dc1b43606b0d41a4340670cc190328630c41843005e0be1702d85d0b41642b8580ac1542a0520a613c2884e0a01342584c092128228470821102304307a1002103f0900f81e03b0740e41c0360660d41903705e0b816031,
  0x1dc3b0750e81cc390710de1c03686e0d61a83486c0cc190328680c6188300670c21782e85c0b61682c85f0ac1602b8550a61502905109e1382605009a1242504b08e118228440821082183d0900f02003a07e0e01d83e06c0dc1a8390680cc1903105e0c01602d,
  0xee1d83a8740e41cc388700de1b83606d0d61a8348670d0198328640c418c308600be1742e05e0b61682c8570aa1602b0540a414c2884e0a01342784b0981282484808e10c220450821181f8400780f82103a07a0e01d83906e0d01b0330600bc1a8320540ac1882c,
  0x750e81d8390730de1c43806e0da1b03586a0d2198340670ca18c320620c217c2f05b0c01682e8590b81502c0570aa14c28056098138258520a21342784908e1282304808a10c220420821001f83e07a0f01c03b0720dc1a8360660c81a03a0620b81682c05e0ac14830,
  0x3a8740e61c83806f0e21b83686c0d61a8340670c81a4300660ca18c310610be1782d05d0b61642e0580ac15c298520a21502804e0aa13c2684a09812c2484808e1182204308a1041e0420800f81d83a0720d41a03f07a0dc190310700ac1b0300660b8160240540a014827,
  0xe81d8398720e21c03786e0da1ac3606a0d21a0338660ca190318610be1803105e0b81742d85a0b21602b0570a6144290550a81402704f09a1302584a090124238460861142104407e0f82003b07a0e01e03a0820d81a8370600e41783105a0b81a02c0540c81582806609c14826,
  0xea1cc388720e01bc3706d0d81a8358680ce1a4328630c8198310610be1702f05d0c016c2d0580b215c2b0530a81542904f0a21402704c096134250480921102304708a10c2004207e1041c03e07a0f01d83706c0d41d02f0680e4170330480b4180290640b01582804e09413023,
  0x1c8398700de1c43686c0dc1a8358690d0198338640ca18c310600be1782e85c0c216c2b8590b41602b0550a8148280510a613c2684c09c1042584a09010c2304009211c2204207c0fc2283d0740ec1c8370700d81a8310660f01902d0680c01602b05e09c1482505c0981401b04808c11020,
  0x398720e01b83886f0da1ac360690d419c328640d0198318620c21802f85b0bc1702d0590b01742b8550a61502b0520a21402704f09a1302484809412c23846084114220430821001f03f07a0d01d03c0700ec1983606e0d4190310600b81682f0560a813839052064130280460841201804007c0701e,
  0x390710e01b83686f0ce1b03486b0d0198350650c6188320600bc1842e85f0b61602d05c0ae1582c8540a4154280530a213c2704d096130250490901102184608411c2283f0820ec1f03d0800e01e03a0720d81a03506e0c81983105e0b81582a05a09c148250460b00e82104004c0e0150480641401204c0580881f,
  0x730ec1c03786d0d61a83186c0d21a0338650c8184310660c017c2f05d0b816c2b05a0a81642a8580a61482b8500a213c2704c0961342484808e1142504608810c210400820fc1c83d07c0dc1b0330760e01a83a0640f01703405a0b01582a0620901402504208c0f83005e0781101a0520701381604c0400681700a0540c00f,
  0xe01bc3706c0da1a8358690d0198338650c6188308640c017c2f05c0b41742d8590b015c2b0550a21502904f0a61402704d09812c2284a09210c238480881181c04207e1001e03b06e0d81d03e0721041a83307a0bc190310560d0148250500b8120230580801502203e0741681b026070090300280840880c04c03c0581903403806810,
  0xdc1bc3686c0d41a4338680ca198320630d61882f0610ba1802e05f0b41602d8570a6158290550b21502885009e1342704c0901242584708c1142503f0881041e0420860ec2003e07a0e81c8360680dc1a8310600c81682f0700a8170330580941582205208c0f8240320701382002e06c0800f0280780c00503a0440b01a01a0280602101202c0182801c02009015]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem g2 : AllRows 8256 0 t2 := move (zs:=c2) g1 (by decide) (by decide +kernel)

private noncomputable def t3 : List Info := [
  ⟨192,18528,(mask 193 - 0x0)⟩,
  ⟨191,18527,(mask 193 - 0x2)⟩,
  ⟨191,18526,(mask 193 - 0x4)⟩,
  ⟨191,18518,(mask 193 - 0x400)⟩,
  ⟨191,18512,(mask 193 - 0x10000)⟩,
  ⟨191,18499,(mask 193 - 0x20000000)⟩,
  ⟨191,18489,(mask 193 - 0x8000000000)⟩,
  ⟨191,18477,(mask 193 - 0x8000000000000)⟩,
  ⟨191,18454,(mask 193 - 0x4000000000000000000)⟩,
  ⟨191,18427,(mask 193 - 0x20000000000000000000000000)⟩,
  ⟨191,18399,(mask 193 - 0x200000000000000000000000000000000)⟩,
  ⟨191,18397,(mask 193 - 0x800000000000000000000000000000000)⟩,
  ⟨191,18363,0x1ffffffdfffffffffffffffffffffffffffffffffffffffff⟩,
  ⟨191,18348,((1 <<< 203) + mask 191 - 0x0)⟩,
  ⟨191,18381,((1 <<< 236) + mask 191 - 0x0)⟩,
  ⟨191,18428,((1 <<< 282) + 0xbfffffffffffffffffffffffffffffffffffffffffffffff)⟩,
  ⟨191,18466,((1 <<< 321) + mask 191 - 0x0)⟩,
  ⟨191,18515,((1 <<< 370) + mask 191 - 0x0)⟩,
  ⟨190,18349,((1 <<< 394) + mask 190 - 0x0)⟩,
  ⟨190,18400,((1 <<< 444) + 0x5fffffffffffffffffffffffffffffffffffffffffffffff)⟩,
  ⟨190,18461,((1 <<< 506) + mask 190 - 0x0)⟩,
  ⟨190,18505,((1 <<< 550) + mask 190 - 0x0)⟩,
  ⟨189,18350,((1 <<< 584) + mask 189 - 0x0)⟩,
  ⟨189,18411,((1 <<< 645) + mask 189 - 0x0)⟩,
  ⟨189,18452,((1 <<< 686) + mask 189 - 0x0)⟩,
  ⟨188,18355,((1 <<< 777) + mask 188 - 0x0)⟩,
  ⟨188,18419,((1 <<< 841) + mask 188 - 0x0)⟩,
  ⟨188,18504,((1 <<< 926) + mask 188 - 0x0)⟩,
  ⟨187,18359,((1 <<< 968) + mask 187 - 0x0)⟩,
  ⟨187,18436,((1 <<< 1045) + mask 187 - 0x0)⟩,
  ⟨187,18500,((1 <<< 1108) + 0xbffffffffffffffffffffffffffffffffffffffffffffff)⟩,
  ⟨186,18404,((1 <<< 1199) + mask 186 - 0x0)⟩,
  ⟨186,18453,((1 <<< 1248) + mask 186 - 0x0)⟩,
  ⟨185,18366,((1 <<< 1346) + mask 185 - 0x0)⟩,
  ⟨185,18410,((1 <<< 1390) + mask 185 - 0x0)⟩,
  ⟨184,18360,((1 <<< 1523) + 0x17fffffffffffffffffffffffffffffffffffffffffffff)⟩,
  ⟨184,18405,((1 <<< 1569) + mask 184 - 0x0)⟩,
  ⟨183,18347,((1 <<< 1694) + mask 183 - 0x0)⟩,
  ⟨183,18455,((1 <<< 1800) + 0x13fffffffffffffffffffffffffffffffffffffffffffff)⟩,
  ⟨183,18511,((1 <<< 1858) + mask 183 - 0x0)⟩,
  ⟨182,18469,((1 <<< 1998) + mask 182 - 0x0)⟩]

private noncomputable def c3 : List ℕ := [
  0x1802fc5f0bd1782ec5d0b91702dc5b0b51682cc590b11602bc570ad1582ac550a915029c530a514828c510a114027c4f09d13826c4d09913025c4b09512824c4909112023c4708d11822c4508911021c4308510820c41081,
  0x1802fc5f0bd1782ec5d0b91702dc5b0b51682cc590b11602bc570ad1582ac550a915029c530a514828c510a114027c4f09d13826c4d09913025c4b09512824c4909112023c4708d11822c4508911021c4308510820c41081,
  0x1802fc5f0bd1782ec5d0b91702dc5b0b51682cc590b11602bc570ad1582ac550a915029c530a514828c510a114027c4f09d13826c4d09913025c4b09512824c4909112023c4708d11822c4508911021c4308510820c41081,
  0x1802fc5f0bd1782ec5d0b91702dc5b0b51682cc590b11602bc570ad1582ac550a915029c530a514828c510a114027c4f09d13826c4d09913025c4b09512824c4909112023c4708d11822c4508911021c4308510820c41081,
  0x1802fc5f0bd1782ec5d0b91702dc5b0b51682cc590b11602bc570ad1582ac550a915029c530a514828c510a114027c4f09d13826c4d09913025c4b09512824c4909112023c4708d11822c4508911021c4308510820c41081,
  0x1802fc5f0bd1782ec5d0b91702dc5b0b51682cc590b11602bc570ad1582ac550a915029c530a514828c510a114027c4f09d13826c4d09913025c4b09512824c4909112023c4708d11822c4508911021c4308510820c41081,
  0x1802fc5f0bd1782ec5d0b91702dc5b0b51682cc590b11602bc570ad1582ac550a915029c530a514828c510a114027c4f09d13826c4d09913025c4b09512824c4909112023c4708d11822c4508911021c4308510820c41081,
  0x1802fc5f0bd1782ec5d0b91702dc5b0b51682cc590b11602bc570ad1582ac550a915029c530a514828c510a114027c4f09d13826c4d09913025c4b09512824c4909112023c4708d11822c4508911021c4308510820c41081,
  0x1802fc5f0bd1782ec5d0b91702dc5b0b51682cc590b11602bc570ad1582ac550a915029c530a514828c510a114027c4f09d13826c4d09913025c4b09512824c4909112023c4708d11822c4508911021c4308510820c41081,
  0x1802fc5f0bd1782ec5d0b91702dc5b0b51682cc590b11602bc570ad1582ac550a915029c530a514828c510a114027c4f09d13826c4d09913025c4b09512824c4909112023c4708d11822c4508911021c4308510820c41081,
  0x1802fc5f0bd1782ec5d0b91702dc5b0b51682cc590b11602bc570ad1582ac550a915029c530a514828c510a114027c4f09d13826c4d09913025c4b09512824c4909112023c4708d11822c4508911021c4308510820c4007f,
  0x1802fc5f0bd1782ec5d0b91702dc5b0b51682cc590b11602bc570ad1582ac550a915029c530a514828c510a114027c4f09d13826c4d09913025c4b09512824c4909112023c4708d11822c4508911021c430851022084007f,
  0x1802fc5f0bd1782ec5d0b91702dc5b0b51682cc590b11602bc570ad1582ac550a915029c520a31442845009f13c2744e09b1342644c09712c250490951262444808f11c2344608b1142244408710c210428831042044007f,
  0x17c2f45e0bb1742e45c0b716c2d45a0b31642c4580af15c2b4560ab1542a4540a714c294520a31442845009f13c2744e09b1342644c09712c2544a0931242444808f11c2344608b1122284408710c214420831042044007f,
  0x17c2f45e0bb1742e45b8b51702d85a0b31642c4580af15c2b4560ab1542a4538a814c294520a31442845009f13c2744e09b1342644c09712c2544a0931242444808e11e2344608b1142204488710c214418841042044007f,
  0xbf17a2f05d8ba1722e05b8b616a2d0598b21622c0578ae15a2b0558aa1522a0538a514c290518a214227c5009e13a2704d09b1322604b89612a250498921222404688c11e2384588a11221c4408610a210418821022003f87e,
  0xbe17a2f05d8ba1722e05b8b616a2d0598b21622c0578ae15a2b0558aa15229c540a6148294518a113e2885009e13a2704d09b1322604b896128254498921222404788e11a2304588a1122204388610a210418821022003f87e,
  0xbe17a2f05c8b81762e85b8b616a2d0598b21622c0578ae15a2b0558aa1522a0528a714c290518a21422804f89e13a26c4e09a1322604b89612a250490931222404788e11a2304588a1122204388510c20c420821022003f87e,
  0xbd1782ec5d0b91702dc5b0b51682cc590b11602bc568ae1582ac550a915029c530a5146290510a114027c4e89e1382684d89913025c4b09512824c4909112023c4708d1162304508911021c43084106208428811001fc3f07d,
  0xbe1782ec5d0b91702dc5b0b51682cc590b11602bc570ad1582ac550a915029c530a5146290508a213e2804f09d13826c4d09913025c4b0951282484989112023c4708d11822c4508911021c4308510820c410810fe2003f07d,
  0x5e8bc1762e05c8ba16e2d85a8b41662c8588b015e2b8560ad1542ac540a7152298528a4146288508a013e2784e89c1362684c89812c25c4a8941262484889011e2384688c1162284488711021842884106208400810fe1f83e07d,
  0x5e8b816e2d85c8bc1762e85a8b31682c8588b015e2b8560ad1562a8548a814e298528a4146288508a013e2784e89b1382684c89812e2584a8941262484889011e2384688b1182284488711021842884106208408800fc1fc3e87c,
  0xbc1762e85c8b816e2d85a8b41662c8588b015e2b8568ac1562a8548a814e298528a414428c508a013e2784e89c1362684c89812e2584a8941242444809311e2344588e1182284488810c21c4288410420c408800fe1f03f07d,
  0x5e0bb1742e05c8b716c2d05a8b31642c4580af15c2b4560ab1542a4540a614e294520a31442804f8a113c2744e09b1342644c09712c2544a0931242444808f11c2344608a1162204488710c214420831041fc4087e1001f03e87b,
  0x5e0bb1742e45c0b71662d85a0b51642c4580af15a2b8560ab1522a8540a714c294520a314427c508a013c2744e09b1342644c0971282584a8931242444808e11e2304688a1102244308b10e214420831042044007f0fc1f43e07b,
  0x5d8ba1722e05b8b616a2d0590b31622c0578ae15a2b0558aa1522a0538a514c28c520a21422804f89e13a2704d89a1322604b09712a250498921222404788d11c2304588a11221c43088106210428821001fc3f0810fa1f03d87a,
  0x5d8ba1722e05b8b61682d4598b21622c0578ad15c2ac560aa1522a0538a514c290518a21422804f89d13c2684e09b1322604b09512e24c4a0921202444788e11822c4508911a22043886108214418821021fc4007e0fa1f03d87a,
  0x2ec5d0b91702d85b8b51682cc590b11602bc570ad1562a8560a915029c530a514828c510a114027c4f09d13826c4d09812e2644989612a2504909112023c4708d1142304588910e2204308510820c410811001fc3f07d0f61f03d078,
  0x5d0b91702dc5b0b51682cc590b11602bc570ad1582ac548aa15029c530a514828c5109f1422785009d1362684c09c1322584b8951262504909112023c4688e11822c4508911021c4308510820c410800fe1f84087c0fa1ec3d079,
  0x2e85c8b71702d85a8b41662c4590b015e2b4560ab15c2a8548a814c294518a7148288508a013e2784e89c1362684c89812e2584a8941262484888f1202384688c1162284488810e214418861082084087f1001f83e87c0f61e83c878,
  0x2e45a8b816c2ec5b8b31642d0578b115c2b4580ac1562a8548a814e298520a5146288508a013e2784e89c1362684c89812e2584a0951262484889011e2344588c11c21c4508910c22042085106208408800fe1f83e87c0f61e83c878,
  0x2e45c0b716c2d45a0b31642c4580af15c2b4560ab1522a8540a614e294520a31442845009d13e2784e09b1322684c0971282584a8931242444808f11c2344608a11221c4588810c214420821062003f8810fc1f43e07b0f41e03c877,
  0x1722dc5c0b616a2d0598b21622c0578ae1582b4558aa1522a0538a614a290518a21422804f89e13a26c4e09a13225c4c096128254498921222404588c11e2284708d1102244388610a210418821022003f87e0fa1f03d07b0f21d83c077,
  0x2e05b8b616a2d0598b21622c0568ae15e2b0558aa1522a0530a514829c518a214027c5089e13a2704d89a1322604b89412c254490931222384808f11a2304508b11222043885108218410811062003f87e0fa1e43e07b0f41dc3c075,
  0x1702dc5a8b61682cc590b11602bc570ad1582a8558a915029c520a614a28c510a114027c4f09d13826c4d09913025c4b0951282484989111e2284708d1162404608911021843884106214410811001fc3d87e0f81f43d0780f21dc3b074,
  0x1702d85a8b41662c8580b115e2b8568ac1562a4538aa14c2a0528a4146288508a013e2784e89c1362644d09712c2544a0931302484889011e2384588910e2284688c1102184108510820c408800fe1f83e87c0f61e83c8780ee1d43b074,
  0x16e2d85a8b41642cc588af1602b8568ac1562a8548a814e298528a41462885089f1402784e89c1362644d09812e2584a8941262484889011e2384688c11422c4488711021842884104204400830fe1f83e87c0f61e83c0790ee1d83a874,
  0x16c2d4598b41622c8580ae15a2b0578a91562a8538a814c28c520a51422885009d13e2784e09b1342644c09712c2504a8931222404908e11e2304688b1142204488510820c410811001fc438860fc1f03e87b0f41e43c0770ec1d439874,
  0xb816a2d0598b21622c0578ae15a2b0550ab15229c540a514c290518a11442804f89e13a2704d89a1322604b895128258498921222404788c1162284488810e23846886108214410831021fc3f07d0f82003d87a0f01e43a8740e41dc3886e,
  0x5b0b51642cc5a0b115e2c0570ad1582ac550a9150298538a2146294520a013e2844f09d1382644d8981342584b8951242504989111c2404788d1182284488811621c4308410a20c4107e1021f04007f0f61e43d0770f01d83a8740fa1cc39071,
  0x5a8b41662c8588ae1602bc568ac1562a8548a814e298528a4146284500a213e2784e89c1362684c09712c2644a8931282484888f1142404708c11a22c4488810e218428841062084087f1001f43f0790f81ec3d0780ee1d43b0740e41cc38870]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem g3 : AllRows 18528 0 t3 := move (zs:=c3) g2 (by decide) (by decide +kernel)

private noncomputable def t4 : List Info := [
  ⟨256,32896,(mask 257 - 0x0)⟩,
  ⟨255,32895,(mask 257 - 0x2)⟩,
  ⟨255,32894,(mask 257 - 0x4)⟩,
  ⟨255,32886,(mask 257 - 0x400)⟩,
  ⟨255,32880,(mask 257 - 0x10000)⟩,
  ⟨255,32867,(mask 257 - 0x20000000)⟩,
  ⟨255,32857,(mask 257 - 0x8000000000)⟩,
  ⟨255,32845,(mask 257 - 0x8000000000000)⟩,
  ⟨255,32822,(mask 257 - 0x4000000000000000000)⟩,
  ⟨255,32795,(mask 257 - 0x20000000000000000000000000)⟩,
  ⟨255,32767,(mask 257 - 0x200000000000000000000000000000000)⟩,
  ⟨255,32765,(mask 257 - 0x800000000000000000000000000000000)⟩,
  ⟨255,32731,(mask 257 - 0x200000000000000000000000000000000000000000)⟩,
  ⟨255,32694,(mask 257 - 0x400000000000000000000000000000000000000000000000000)⟩,
  ⟨255,32661,0x1fffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff⟩,
  ⟨255,32667,((1 <<< 282) + mask 255 - 0x0)⟩,
  ⟨255,32706,((1 <<< 321) + mask 255 - 0x0)⟩,
  ⟨255,32755,((1 <<< 370) + mask 255 - 0x0)⟩,
  ⟨255,32779,((1 <<< 394) + mask 255 - 0x0)⟩,
  ⟨255,32829,((1 <<< 444) + mask 255 - 0x0)⟩,
  ⟨255,32893,((1 <<< 506) + 0xdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)⟩,
  ⟨254,32681,((1 <<< 550) + mask 254 - 0x0)⟩,
  ⟨254,32715,((1 <<< 584) + mask 254 - 0x0)⟩,
  ⟨254,32776,((1 <<< 645) + mask 254 - 0x0)⟩,
  ⟨254,32817,((1 <<< 686) + mask 254 - 0x0)⟩,
  ⟨253,32655,((1 <<< 777) + mask 253 - 0x0)⟩,
  ⟨253,32719,((1 <<< 841) + mask 253 - 0x0)⟩,
  ⟨253,32804,((1 <<< 926) + mask 253 - 0x0)⟩,
  ⟨253,32846,((1 <<< 968) + mask 253 - 0x0)⟩,
  ⟨252,32671,((1 <<< 1045) + mask 252 - 0x0)⟩,
  ⟨252,32734,((1 <<< 1108) + mask 252 - 0x0)⟩,
  ⟨252,32825,((1 <<< 1199) + mask 252 - 0x0)⟩,
  ⟨252,32874,((1 <<< 1248) + mask 252 - 0x0)⟩,
  ⟨251,32721,((1 <<< 1346) + mask 251 - 0x0)⟩,
  ⟨251,32766,((1 <<< 1390) + 0xbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)⟩,
  ⟨250,32648,((1 <<< 1523) + mask 250 - 0x0)⟩,
  ⟨250,32695,((1 <<< 1569) + 0x5ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)⟩,
  ⟨250,32819,((1 <<< 1694) + mask 250 - 0x0)⟩,
  ⟨249,32676,((1 <<< 1800) + mask 249 - 0x0)⟩,
  ⟨249,32735,((1 <<< 1858) + 0x2ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)⟩,
  ⟨249,32875,((1 <<< 1998) + 0x2ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)⟩]

private noncomputable def c4 : List ℕ := [
  0x2003fc7f0fd1f83ec7d0f91f03dc7b0f51e83cc790f11e03bc770ed1d83ac750e91d039c730e51c838c710e11c037c6f0dd1b836c6d0d91b035c6b0d51a834c690d11a033c670cd19832c650c919031c630c518830c610c1,
  0x2003fc7f0fd1f83ec7d0f91f03dc7b0f51e83cc790f11e03bc770ed1d83ac750e91d039c730e51c838c710e11c037c6f0dd1b836c6d0d91b035c6b0d51a834c690d11a033c670cd19832c650c919031c630c518830c610c1,
  0x2003fc7f0fd1f83ec7d0f91f03dc7b0f51e83cc790f11e03bc770ed1d83ac750e91d039c730e51c838c710e11c037c6f0dd1b836c6d0d91b035c6b0d51a834c690d11a033c670cd19832c650c919031c630c518830c610c1,
  0x2003fc7f0fd1f83ec7d0f91f03dc7b0f51e83cc790f11e03bc770ed1d83ac750e91d039c730e51c838c710e11c037c6f0dd1b836c6d0d91b035c6b0d51a834c690d11a033c670cd19832c650c919031c630c518830c610c1,
  0x2003fc7f0fd1f83ec7d0f91f03dc7b0f51e83cc790f11e03bc770ed1d83ac750e91d039c730e51c838c710e11c037c6f0dd1b836c6d0d91b035c6b0d51a834c690d11a033c670cd19832c650c919031c630c518830c610c1,
  0x2003fc7f0fd1f83ec7d0f91f03dc7b0f51e83cc790f11e03bc770ed1d83ac750e91d039c730e51c838c710e11c037c6f0dd1b836c6d0d91b035c6b0d51a834c690d11a033c670cd19832c650c919031c630c518830c610c1,
  0x2003fc7f0fd1f83ec7d0f91f03dc7b0f51e83cc790f11e03bc770ed1d83ac750e91d039c730e51c838c710e11c037c6f0dd1b836c6d0d91b035c6b0d51a834c690d11a033c670cd19832c650c919031c630c518830c610c1,
  0x2003fc7f0fd1f83ec7d0f91f03dc7b0f51e83cc790f11e03bc770ed1d83ac750e91d039c730e51c838c710e11c037c6f0dd1b836c6d0d91b035c6b0d51a834c690d11a033c670cd19832c650c919031c630c518830c610c1,
  0x2003fc7f0fd1f83ec7d0f91f03dc7b0f51e83cc790f11e03bc770ed1d83ac750e91d039c730e51c838c710e11c037c6f0dd1b836c6d0d91b035c6b0d51a834c690d11a033c670cd19832c650c919031c630c518830c610c1,
  0x2003fc7f0fd1f83ec7d0f91f03dc7b0f51e83cc790f11e03bc770ed1d83ac750e91d039c730e51c838c710e11c037c6f0dd1b836c6d0d91b035c6b0d51a834c690d11a033c670cd19832c650c919031c630c518830c610c1,
  0x2003fc7f0fd1f83ec7d0f91f03dc7b0f51e83cc790f11e03bc770ed1d83ac750e91d039c730e51c838c710e11c037c6f0dd1b836c6d0d91b035c6b0d51a834c690d11a033c670cd19832c650c919031c630c518830c610c1,
  0x2003fc7f0fd1f83ec7d0f91f03dc7b0f51e83cc790f11e03bc770ed1d83ac750e91d039c730e51c838c710e11c037c6f0dd1b836c6d0d91b035c6b0d51a834c690d11a033c670cd19832c650c919031c630c518830c610c1,
  0x2003fc7f0fd1f83ec7d0f91f03dc7b0f51e83cc790f11e03bc770ed1d83ac750e91d039c730e51c838c710e11c037c6f0dd1b836c6d0d91b035c6b0d51a834c690d11a033c670cd19832c650c919031c630c518830c610c1,
  0x2003fc7f0fd1f83ec7d0f91f03dc7b0f51e83cc790f11e03bc770ed1d83ac750e91d039c730e51c838c710e11c037c6f0dd1b836c6d0d91b035c6b0d51a834c690d11a033c670cd198324640c718c314620c3184304600bf,
  0x2003fc7f0fd1f83ec7d0f91f03dc7b0f51e83cc790f11e03bc770ed1d43a4740e71cc394720e31c4384700df1bc3746e0db1b43646c0d71ac3546a0d31a4344680cf19c334660cb194324638c818c314620c3184304600bf,
  0x1fc3f47e0fb1f43e47c0f71ec3d47a0f31e43c4780ef1dc3b4760eb1d43a4740e71cc394720e31c4384700de1be3746e0db1b43646c0d71ac3546a0d31a4344680ce19833c668cb194324640c718c314620c3184304600be,
  0x1fc3f47e0fb1f43e47c0f71ec3d47a0f31e43c4780ef1dc3b4760eb1d43a4740e71cc394720e31c4384700df1bc3746e0db1b43646c0d71ac3546a0d31a4344680cf19c334660cb194324640c718c310628c3184304600bf,
  0x1fc3f47e0fa1f03ec7c8f71ec3d47a0f31e43c4780ef1dc3b4760ea1d63a4740e71cc394720e31c4384700df1bc3746e0db1b43646c0d71ac3546a0d31a2348680cf19c334658cc194324640c618e314620c3184304600bf,
  0xfe1fa3f07d8fa1f23e07b0f71ea3d0798f21e23c0778ee1da3b0758ea1d23a0738e61ca390718e21c23806f8dd1bc3706d8da1b235c6c0d61aa350690d31a2340678ce19a330658ca192320628c418e318618c21823005f0bf,
  0xfe1fa3f07d8fa1f23e07b0f71ea3d0798f21e03c4778ee1da3ac760ea1d23a0738e61ca390718e21c23786e8e01be3706d8da1b23606b8d61aa350698d21a233c680ce19a330658c9194320638c618a310618c21823005f8bd,
  0xfc1fe3f87d8fa1f23e07b8f51ec3d0798f21e23c0778ee1da3b0750eb1d23a0738e61ca390718e21c237c700de1ba3706d8da1b23606b8d61aa350698d21a2340678ce19a330658ca192320638c618a310618c21823005f8be,
  0x1fa3f07d8fa1f23e07b8f61ea3d0798f21e23c0778ee1da3b0758ea1d23a0738e61c8394718e11c43806f8de1ba3706d8da1b235c6c0d61aa350698d21a2340670cf19a330658ca192320638c618a310618c21822fc600be,
  0xfd1f83ec7d0f91f03dc7b0f51e83cc790f11e03bc770ed1d83ac750e91d039c730e51c838c710e11c037c6f0dd1b836c6d0d91b035c6a8d61a834c690d11a033c670cd19832c650c9190318638c418a308608c317a2f8600bf,
  0xfd1f83e87d8f91f03dc7b0f51e83cc790f11e03bc770ed1d83ac750e91d0398738e51c8388718e11c037c6f0dd1b836c6d0d91b035c6a8d61a834c690d11a033c670cd196330640c919431c630c518830c610c117e3005f0bd,
  0xfd1f83ec7d0f91f03dc7b0f51e83cc788f21e03bc770ed1d83ac750e81d2398738e41c6394710e11c037c6f0dd1b836c6d0d91b035c6b0d51a834c690d11a033c670cd19832c650c919031c630c518830c610c11802fc5f0bd,
  0xfc1f63e87c8f81ec3dc7a8f41e63c8788f01de3b8768ec1d63a4750e81ce398728e41c438c700e11be3786e8dc1b63646d0d81ae3586a8d41a6348688d019e338668cc19432c648c7190318628c41863085f0c017e3045e8bc,
  0xfc1f63e47d0f81ee3d87a8f41e63c8780f11de3b8768ec1d23ac750e81ce398728e41c6388708e01bc37c6e8dc1b63686c8d71b03586a8d41a6344680d219e338668cc196328648c818e314630c3188308608bf1802f85e8bc,
  0xfc1f63e87c8f81ee3d87a8f41de3c0798f21e23b8768ec1d63a4750e81ce390730e51c6388708e01be3786e8dc1b63686c8d81ae3586a8d41a6348680d119e338668cc196328648c818e314630c4186308608c017c2fc5e0bd,
  0x7e0fb1f43e47c0f71ec3d47a0f21e23c0798ef1dc3b4760eb1d43a4738e81cc394720e31c4384700df1bc3746e0db1b43646c0d71ac3546a0d31a4344680cf19c334660cb194324640c718c314620c31842f85e8c117e3005e0bb,
  0xfb1f43e47c0f61ee3d47a0f31e43c4778f01dc3b4760eb1d43a4740e71ca398720e31c43846f8e01bc3746e0db1b43646b8d81ac3546a0d31a4340688ce19e334658cc194324638c6190314620c3184304600bf17c2f45e0bb,
  0xfb1f43e47c0f71ec3d07a8f31e43c4780ef1dc3b0768eb1d43a4740e61ce394720e31c4384700dc1bc3746d8df1b43646c0d71ac3546a0d31a4344680cf19c32c668cc194324640c618e314620c3184304600bf17c2f45e0ba,
  0x7d8fa1f23dc7c0f61ea3d0798f21e03c4770ed1de3b0758ea1d23a0728e71cc390718e21c23806f8de1ba3706d8d91b43606b8d61aa350698d21a2340678ce19832c668ca192318640c718a310618c21823005f8be17a2f05d0bb,
  0x7d8f91f03dc7d0f61ea3d0798f21e23bc780ee1da3b0750eb1d03a4738e61ca390710e31c23806f8de1ba3706d0d91b63606b8d41ac34c6a8d21a2340678ce19432c668cc19231c640c618a310618c11843005f8be17a2f05d8ba,
  0x7d0f91f03dc7b0f51e83cc790f11e03bc768ee1d83ac750e91d039c730e51c838c710e11bc3806e8df1b43706d8d91b035c6b0d51a834c690d119e340670cd198328658c919031c630c518830c610c11802fc5e8bc1762f85d0b9,
  0x7d8f91f03dc7a8f61e83cc790f11e03bc770ed1d83a8748eb1d039c730e51c838c710e11c037c6f0dd1b836c6d0d91b035c6a8d61a834c688d21a033c670cd19832c648ca18e320630c418a30c610c117c2fc600bd1782ec5d0b9,
  0x7c8f81ee3d87a8f41e63c8788f01de3b4770ec1d63a8740e91ce398720e51c6388708e01be3786e8dc1b63646d0d71b03586a8d31a8348688d019c33c668cc19432c648c818c314638c4186308608c017e2f85e8bb1742f05b8b9,
  0x7d0f81ee3d87a8f41e63c8788f01de3b8768ec1d63a8740e91ce394730e41c63886e0df1c23806f0dd1b63686c8d81ae3586a8d31a8348680d119e338668cc196328648c818c31c628c3184304600c417e2f85e8bb1742e05c8bc,
  0x3e07b0f91ee3d47a0f31e43c0788ee1de3b4760eb1d43a4740e71cc394720e31c4384700df1bc3746d8dc1b43646c0d71ac3546a0d31a4344680cf19c334660cb194324640c718c314620c3184304600bf17c2f45e0bb1722e85c0b7,
  0x7b8f81ec3d4798f41e43c4780ef1dc3b4760eb1d43a4740e61ce390728e31c4384700df1bc3746e0db1b43606c8d71ac3546a0d31a4344680cf19c334660cb194324640c718c314618c41843045f0c017a2fc5e0bb1742e45b8b6,
  0x7c8f71ec3d47a0f31e43c4780ef1da3b8760eb1d43a0748e61ca390738e31c4384700df1bc3706e8db1b43606c8d71ac3546a0d31a4344680cf19c334660cb194320648c618e314620c3184304600bf17c2f45e0bb1722e85c0b7,
  0x3e47b8f61ea3d0798f11e43c0778ed1d83b8758ea1d23a0738e61ca390718e21c23806f0df1b83746c8db1b435c6c0d51ac350690d31a2340678ce19832c668ca18a324640c7188318610c31823005f8be17a2f05d8b91742e05b0b7]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem g4 : AllRows 32896 0 t4 := move (zs:=c4) g3 (by decide) (by decide +kernel)

private noncomputable def t5 : List Info := [
  ⟨320,51360,(mask 321 - 0x0)⟩,
  ⟨319,51359,(mask 321 - 0x2)⟩,
  ⟨319,51358,(mask 321 - 0x4)⟩,
  ⟨319,51350,(mask 321 - 0x400)⟩,
  ⟨319,51344,(mask 321 - 0x10000)⟩,
  ⟨319,51331,(mask 321 - 0x20000000)⟩,
  ⟨319,51321,(mask 321 - 0x8000000000)⟩,
  ⟨319,51309,(mask 321 - 0x8000000000000)⟩,
  ⟨319,51286,(mask 321 - 0x4000000000000000000)⟩,
  ⟨319,51259,(mask 321 - 0x20000000000000000000000000)⟩,
  ⟨319,51231,(mask 321 - 0x200000000000000000000000000000000)⟩,
  ⟨319,51229,(mask 321 - 0x800000000000000000000000000000000)⟩,
  ⟨319,51195,(mask 321 - 0x200000000000000000000000000000000000000000)⟩,
  ⟨319,51158,(mask 321 - 0x400000000000000000000000000000000000000000000000000)⟩,
  ⟨319,51125,(mask 321 - 0x80000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨319,51079,0x1fffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff⟩,
  ⟨319,51042,((1 <<< 321) + mask 319 - 0x0)⟩,
  ⟨319,51091,((1 <<< 370) + mask 319 - 0x0)⟩,
  ⟨319,51115,((1 <<< 394) + mask 319 - 0x0)⟩,
  ⟨319,51165,((1 <<< 444) + mask 319 - 0x0)⟩,
  ⟨319,51228,((1 <<< 506) + 0xbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)⟩,
  ⟨319,51271,((1 <<< 550) + mask 319 - 0x0)⟩,
  ⟨319,51305,((1 <<< 584) + mask 319 - 0x0)⟩,
  ⟨318,51048,((1 <<< 645) + mask 318 - 0x0)⟩,
  ⟨318,51089,((1 <<< 686) + mask 318 - 0x0)⟩,
  ⟨318,51180,((1 <<< 777) + mask 318 - 0x0)⟩,
  ⟨318,51244,((1 <<< 841) + mask 318 - 0x0)⟩,
  ⟨318,51329,((1 <<< 926) + mask 318 - 0x0)⟩,
  ⟨317,51054,((1 <<< 968) + mask 317 - 0x0)⟩,
  ⟨317,51131,((1 <<< 1045) + mask 317 - 0x0)⟩,
  ⟨317,51194,((1 <<< 1108) + mask 317 - 0x0)⟩,
  ⟨317,51285,((1 <<< 1199) + mask 317 - 0x0)⟩,
  ⟨317,51334,((1 <<< 1248) + mask 317 - 0x0)⟩,
  ⟨316,51116,((1 <<< 1346) + mask 316 - 0x0)⟩,
  ⟨316,51160,((1 <<< 1390) + mask 316 - 0x0)⟩,
  ⟨316,51293,((1 <<< 1523) + mask 316 - 0x0)⟩,
  ⟨316,51339,((1 <<< 1569) + mask 316 - 0x0)⟩,
  ⟨315,51149,((1 <<< 1694) + mask 315 - 0x0)⟩,
  ⟨315,51255,((1 <<< 1800) + mask 315 - 0x0)⟩,
  ⟨315,51313,((1 <<< 1858) + mask 315 - 0x0)⟩,
  ⟨314,51139,((1 <<< 1998) + mask 314 - 0x0)⟩]

private noncomputable def c5 : List ℕ := [
  0x2804fc9f13d2784ec9d1392704dc9b1352684cc991312604bc9712d2584ac9512925049c9312524848c9112124047c8f11d23846c8d11923045c8b11522844c8911122043c8710d21842c8510921041c8310520840c81101,
  0x2804fc9f13d2784ec9d1392704dc9b1352684cc991312604bc9712d2584ac9512925049c9312524848c9112124047c8f11d23846c8d11923045c8b11522844c8911122043c8710d21842c8510921041c8310520840c81101,
  0x2804fc9f13d2784ec9d1392704dc9b1352684cc991312604bc9712d2584ac9512925049c9312524848c9112124047c8f11d23846c8d11923045c8b11522844c8911122043c8710d21842c8510921041c8310520840c81101,
  0x2804fc9f13d2784ec9d1392704dc9b1352684cc991312604bc9712d2584ac9512925049c9312524848c9112124047c8f11d23846c8d11923045c8b11522844c8911122043c8710d21842c8510921041c8310520840c81101,
  0x2804fc9f13d2784ec9d1392704dc9b1352684cc991312604bc9712d2584ac9512925049c9312524848c9112124047c8f11d23846c8d11923045c8b11522844c8911122043c8710d21842c8510921041c8310520840c81101,
  0x2804fc9f13d2784ec9d1392704dc9b1352684cc991312604bc9712d2584ac9512925049c9312524848c9112124047c8f11d23846c8d11923045c8b11522844c8911122043c8710d21842c8510921041c8310520840c81101,
  0x2804fc9f13d2784ec9d1392704dc9b1352684cc991312604bc9712d2584ac9512925049c9312524848c9112124047c8f11d23846c8d11923045c8b11522844c8911122043c8710d21842c8510921041c8310520840c81101,
  0x2804fc9f13d2784ec9d1392704dc9b1352684cc991312604bc9712d2584ac9512925049c9312524848c9112124047c8f11d23846c8d11923045c8b11522844c8911122043c8710d21842c8510921041c8310520840c81101,
  0x2804fc9f13d2784ec9d1392704dc9b1352684cc991312604bc9712d2584ac9512925049c9312524848c9112124047c8f11d23846c8d11923045c8b11522844c8911122043c8710d21842c8510921041c8310520840c81101,
  0x2804fc9f13d2784ec9d1392704dc9b1352684cc991312604bc9712d2584ac9512925049c9312524848c9112124047c8f11d23846c8d11923045c8b11522844c8911122043c8710d21842c8510921041c8310520840c81101,
  0x2804fc9f13d2784ec9d1392704dc9b1352684cc991312604bc9712d2584ac9512925049c9312524848c9112124047c8f11d23846c8d11923045c8b11522844c8911122043c8710d21842c8510921041c8310520840c81101,
  0x2804fc9f13d2784ec9d1392704dc9b1352684cc991312604bc9712d2584ac9512925049c9312524848c9112124047c8f11d23846c8d11923045c8b11522844c8911122043c8710d21842c8510921041c8310520840c81101,
  0x2804fc9f13d2784ec9d1392704dc9b1352684cc991312604bc9712d2584ac9512925049c9312524848c9112124047c8f11d23846c8d11923045c8b11522844c8911122043c8710d21842c8510921041c8310520840c81101,
  0x2804fc9f13d2784ec9d1392704dc9b1352684cc991312604bc9712d2584ac9512925049c9312524848c9112124047c8f11d23846c8d11923045c8b11522844c8911122043c8710d21842c8510921041c8310520840c81101,
  0x2804fc9f13d2784ec9d1392704dc9b1352684cc991312604bc9712d2584ac9512925049c9312524848c9112124047c8f11d23846c8d11923045c8b11522844c8911122043c8710d21842c8510921041c8310520840c81101,
  0x2804fc9f13d2784ec9d1392704dc9b1352684cc991312604bc9712d2584ac9512925049c9312524848c9112124047c8f11d23846c8c11722c4548a1132244448810f21c4348610b2144248410720c41482103202408800ff,
  0x27c4f49e13b2744e49c13726c4d49a1332644c49812f25c4b49612b2544a49412724c494921232444849011f23c4748e11b2344648c11722c4548a1132244448810f21c4348610b2144248410720c41082903204404800ff,
  0x27c4f49e13b2744e49c13726c4d49a1332644c49812f25a4b89612b2544a49412724c494921232444849011f23c4748e11b2344648c11722c4548a1132244448810f21c4348610a2164248410720c41482103204404800ff,
  0x27c4f49e13b2724e89c13726c4d49a1332644c49812f25c4b49612b2544a49412724c494921232444849011f23c4748e11b2344648c11622e4548a1132244448810f21c4348610b2144248410620841c82903204404800ff,
  0x27c4f49e13b2744e49c13726c4d49a1332644c49793025c4b49612b2544a49412724c494921232444848f91d2404788e11b2344648c11722c4548a1132244448791021c4348610b2144248410720c41482103204404800ff,
  0x2784fc9e93b2744e49c13726c4d49a1332644c49812e25e4b49612b2544a49412724c494921232444849011f23c4748e11b2344648c11722a4588a1132244448791021c4348610a2164248410720c41482103204404800fd,
  0x13e27a4f09d93a2724e09b93626a4d0999322624c09792e25a4ac9612a2524a09392524c490919222404848f91e23a4708d91a2324608b9162264488a9142224408790e21a42c8610a2124208390620a410819022024007f8fe,
  0x13e2784f49d93a2724e09b13726a4d0999312644c09792e25a4b09592a2524a093924246498929222424808f91e23a4708d91a2324608b91622a4508991222243c8810e21a4308590a21242083107208414819022024007f8fe,
  0x27a4f09d93a2724e09b93626a4d0999322624c09792e25a4b09592a2524a09392624a490919222424808f91e23a4708d91a2324608b91622a450891132224408790e2184348590a2124208390620a410819022004047f8fe,
  0x27a4ec9e13a2724e09b93626a4d0999312644c09792e25a4b09592a2524a09312724a48c921222424808f91e23a4708d91a2324608b91622a450899122224408790e21a4308590a2124208390620a410819022024007f8fe,
  0x13d2784ec9d1382724dc9b1352684cc991312604bc9712c25a4ac9512925049c9312524848c9112124047c8f11d23846c8d11923045c8b1152284488991121c43c8810d21842c8510921041c8310520840c809022003fc7f0fd,
  0x13d2784ec9d1382724dc9b1352684cc9913125e4c09712d2584ac9512925049c931252484889192024247c8f11d23846c8d11822c4648b91522844c8911122043c8710d21842c8510921041c83105208408819002023fc7f0fd,
  0x13d2784ec9d1382724d89b9342664d4991312604bc9692e2584ac9512925049c9312524848c9112124047c8f11d23846c8d11823245c8b11522844c8911122043c8710d21842c8510921041c8310520840c811012003fc7f0fd,
  0x2784ec9d1392704dc9b1352684cc991312604bc9712d2584ac9512925049c931252484889192124047c8f11d2384648d11b23045c8b11522844c8911122043c8710d21842c8510921041c83105208408819012003fc7f0fd,
  0x13c2764e89c93826e4d89a9342664c89893025e4b49592e2584a89492824e498929232484889092023e4788e11d2364688c91822e4588a9142264488891021e4388510d21842c8490820e4188210320a408809001fe3f47f0fc,
  0x13c2764e89c93826e4d89a9342664c89893025e4b89692c2564a89492824e494931242464889092023e4788e91c2364688c91822e4548a11322c4488891021e4388690c21442c8490820e41881905208408809001fe3f87e8fc,
  0x13c2764e89c93826c4dc9a13226a4cc9893025e4b89692c2564a89492824e494931242464889092023e4788e91c2364688c91822e4588a9142264488811121e4388690c2164288490721041882904206404810ff2003f87e8fc,
  0x13c2764e89c13726c4e49a9332684c89893025e4b89612d2564a89492824e498929242464889091f2404788e91c2364688c9172304588a9142264488891021e4388690c21442c8490820e41882904206408809001fe3f87e8fc,
  0x13b2744e49c13726c4d49a1332644c49812f25c4b49612b2544a49412724c490929232444849011f23c4748d91c2324688c11622e4548a1122264408890f21c4348610b2144248410720c41082903204404800ff1fa3ec7f0fc,
  0x13b2744e49c13726c4d09a9332624c89812f25c4b49612b2544a49412724c494921232444849011f23c4748e11923446c8c11522e458899142224488810f21c4348610b2144248410720c41482103204404800ff1fc3f47e0fa,
  0x9d93a2724dc9c13626a4d0999322604bc9713125a4ac9492c2544a09392624a490919222424808f91e2384748d91a23245c8b114230454891132224408790e21a42c8610a2124208390620a410819022024007f8fd1f83f87d8fa,
  0x9d13b2704dc9c93626a4d0991332624c09792e25a4ac961292544a09392624a490919222424808f91e23a4708d91a2324608b91622a450899122224408790e21a4308590a2124208310720a410811032024007f8fe1fa3f07d8f9,
  0x13a2724e09b13726a4d0999322624bc9812e25a4b09592a2524a09392624a48c921222424808f91e23a4708d91a23045c8c91622a44c8a1122224408790e21a4308590a2124208390620a410819022024007f0ff1fa3f07d8fa,
  0x9d1392704d89b9352684cc9893225e4c09712d2564b09512925049c9312524848c9112124047c8f11d2344708d91923045c8b1142264548911122043c8710d21842c8510921041c8310520840c811012003fc7e8fe1f83ec7d0f9,
  0x9d13926e4e09b1352684cc991312604bc9712d2584ac9492824e4a89312524848c9112024247c8e91e23846c8d11923045c8b11522844c8911022243c8690e2164308510921041c8310520840c811012003fc7e8fe1f83ec7d0f8,
  0x1392704dc9b1352684c89812e2664c49792d2584ac9512925049c9312424a48c9092023e4888f11d23846c8d11923045c8b11422a44c8911122043c8710d21842c8510921041c8310520840c811011fe4007f0fd1f83ec7d0f8]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem g5 : AllRows 51360 0 t5 := move (zs:=c5) g4 (by decide) (by decide +kernel)

private noncomputable def t6 : List Info := [
  ⟨384,73920,(mask 385 - 0x0)⟩,
  ⟨383,73919,(mask 385 - 0x2)⟩,
  ⟨383,73918,(mask 385 - 0x4)⟩,
  ⟨383,73910,(mask 385 - 0x400)⟩,
  ⟨383,73904,(mask 385 - 0x10000)⟩,
  ⟨383,73891,(mask 385 - 0x20000000)⟩,
  ⟨383,73881,(mask 385 - 0x8000000000)⟩,
  ⟨383,73869,(mask 385 - 0x8000000000000)⟩,
  ⟨383,73846,(mask 385 - 0x4000000000000000000)⟩,
  ⟨383,73819,(mask 385 - 0x20000000000000000000000000)⟩,
  ⟨383,73791,(mask 385 - 0x200000000000000000000000000000000)⟩,
  ⟨383,73789,(mask 385 - 0x800000000000000000000000000000000)⟩,
  ⟨383,73755,(mask 385 - 0x200000000000000000000000000000000000000000)⟩,
  ⟨383,73718,(mask 385 - 0x400000000000000000000000000000000000000000000000000)⟩,
  ⟨383,73685,(mask 385 - 0x80000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨383,73639,(mask 385 - 0x20000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨383,73600,(mask 385 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨383,73551,0x1fffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff⟩,
  ⟨383,73547,((1 <<< 394) + mask 383 - 0x0)⟩,
  ⟨383,73597,((1 <<< 444) + mask 383 - 0x0)⟩,
  ⟨383,73659,((1 <<< 506) + mask 383 - 0x0)⟩,
  ⟨383,73703,((1 <<< 550) + mask 383 - 0x0)⟩,
  ⟨383,73737,((1 <<< 584) + mask 383 - 0x0)⟩,
  ⟨383,73798,((1 <<< 645) + mask 383 - 0x0)⟩,
  ⟨383,73839,((1 <<< 686) + mask 383 - 0x0)⟩,
  ⟨382,73548,((1 <<< 777) + mask 382 - 0x0)⟩,
  ⟨382,73612,((1 <<< 841) + mask 382 - 0x0)⟩,
  ⟨382,73697,((1 <<< 926) + mask 382 - 0x0)⟩,
  ⟨382,73739,((1 <<< 968) + mask 382 - 0x0)⟩,
  ⟨382,73816,((1 <<< 1045) + mask 382 - 0x0)⟩,
  ⟨382,73879,((1 <<< 1108) + mask 382 - 0x0)⟩,
  ⟨381,73589,((1 <<< 1199) + mask 381 - 0x0)⟩,
  ⟨381,73638,((1 <<< 1248) + mask 381 - 0x0)⟩,
  ⟨381,73736,((1 <<< 1346) + mask 381 - 0x0)⟩,
  ⟨381,73780,((1 <<< 1390) + mask 381 - 0x0)⟩,
  ⟨381,73913,((1 <<< 1523) + mask 381 - 0x0)⟩,
  ⟨380,73579,((1 <<< 1569) + mask 380 - 0x0)⟩,
  ⟨380,73704,((1 <<< 1694) + mask 380 - 0x0)⟩,
  ⟨380,73810,((1 <<< 1800) + mask 380 - 0x0)⟩,
  ⟨380,73868,((1 <<< 1858) + mask 380 - 0x0)⟩,
  ⟨379,73629,((1 <<< 1998) + mask 379 - 0x0)⟩]

private noncomputable def c6 : List ℕ := [
  0x3005fcbf17d2f85ecbd1792f05dcbb1752e85ccb91712e05bcb716d2d85acb51692d059cb31652c858cb11612c057caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca1141,
  0x3005fcbf17d2f85ecbd1792f05dcbb1752e85ccb91712e05bcb716d2d85acb51692d059cb31652c858cb11612c057caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca1141,
  0x3005fcbf17d2f85ecbd1792f05dcbb1752e85ccb91712e05bcb716d2d85acb51692d059cb31652c858cb11612c057caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca1141,
  0x3005fcbf17d2f85ecbd1792f05dcbb1752e85ccb91712e05bcb716d2d85acb51692d059cb31652c858cb11612c057caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca1141,
  0x3005fcbf17d2f85ecbd1792f05dcbb1752e85ccb91712e05bcb716d2d85acb51692d059cb31652c858cb11612c057caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca1141,
  0x3005fcbf17d2f85ecbd1792f05dcbb1752e85ccb91712e05bcb716d2d85acb51692d059cb31652c858cb11612c057caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca1141,
  0x3005fcbf17d2f85ecbd1792f05dcbb1752e85ccb91712e05bcb716d2d85acb51692d059cb31652c858cb11612c057caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca1141,
  0x3005fcbf17d2f85ecbd1792f05dcbb1752e85ccb91712e05bcb716d2d85acb51692d059cb31652c858cb11612c057caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca1141,
  0x3005fcbf17d2f85ecbd1792f05dcbb1752e85ccb91712e05bcb716d2d85acb51692d059cb31652c858cb11612c057caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca1141,
  0x3005fcbf17d2f85ecbd1792f05dcbb1752e85ccb91712e05bcb716d2d85acb51692d059cb31652c858cb11612c057caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca1141,
  0x3005fcbf17d2f85ecbd1792f05dcbb1752e85ccb91712e05bcb716d2d85acb51692d059cb31652c858cb11612c057caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca1141,
  0x3005fcbf17d2f85ecbd1792f05dcbb1752e85ccb91712e05bcb716d2d85acb51692d059cb31652c858cb11612c057caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca1141,
  0x3005fcbf17d2f85ecbd1792f05dcbb1752e85ccb91712e05bcb716d2d85acb51692d059cb31652c858cb11612c057caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca1141,
  0x3005fcbf17d2f85ecbd1792f05dcbb1752e85ccb91712e05bcb716d2d85acb51692d059cb31652c858cb11612c057caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca1141,
  0x3005fcbf17d2f85ecbd1792f05dcbb1752e85ccb91712e05bcb716d2d85acb51692d059cb31652c858cb11612c057caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca1141,
  0x3005fcbf17d2f85ecbd1792f05dcbb1752e85ccb91712e05bcb716d2d85acb51692d059cb31652c858cb11612c057caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca1141,
  0x3005fcbf17d2f85ecbd1792f05dcbb1752e85ccb91712e05bcb716d2d85acb51692d059cb31652c858cb11612c057caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca113f,
  0x3005fcbf17d2f85ecbd1792f05dcbb1752e85ccb816f2dc5b4b616b2d45a4b41672cc594b21632c4584b015f2bc574ae15b2b4564ac1572ac554aa1532a4544a814f29c534a614b294524a414728c510a2943284504a013f,
  0x2fc5f0be97b2f45e4bc1772ec5d4ba1732e45c4b816f2dc5b4b616b2d45a4b41672cc594b21632c4584b015f2bc574ae15b2b4564ac1572ac554aa1532a4540a894f29c534a614b294524a414728c514a2143284504a013f,
  0x2fc5f4be17b2f45e4bc1772ec5d4ba1732e45c4b816f2dc5b4b616b2d25a8b41672cc594b21632c4584b015f2bc574ae15b2b4564ac1572ac554aa1522a6544a814f29c534a614b294524a414728c514a2143284504a013f,
  0x2fc5f4be17b2f45e4bc1772ec5d4ba1732e25c8b816f2dc5b4b616b2d45a4b41672cc594b21632c4584b015f2bc574ae15b2b4564ac1572ac554aa1532a4544a814e29e534a614b294524a414728c514a2143284504a013e,
  0x2fc5f4be17b2f45e4bc1772ec5d4ba1732e45c4b816f2dc5b4b616b2d45a4b41672cc590b29632c4584b015f2bc574ae15b2b4564ac1572ac550a91552a6544a814f29c534a614b294524a414728c510a2943284504a013f,
  0x2fc5f4be17b2f45e4bc1772ea5d8ba1732e45c4b816f2dc5b4b616b2d45a4b41672ca58cb31642c4584b015f2bc574ae15b2b4564ac1572aa558aa1532a4544a814f29c534a614b294524a414728c514a2143284504a013f,
  0x17e2fa5f0bd97a2f25e0bb9762ea5d0b99722e25c0b796e2da5b0b596a2d25a0b31672ca590b19622c2580af95e2ba570ad95a2b2560ab9562aa550a99522a2540a794e29a530a5949294520a314728a50ca09442845009f93e,
  0x17e2fa5f0bd97a2f25e0bb9762ea5d0b99722e25bcb816e2da5b0b59692d45a0b39662c8594b19622c2580af95e2ba570ad95a2ae558ac9582aa550a99522a2540a794e29a530a594a292520a394628a510a19422825009f93e,
  0x2f85f4bd97a2f25e0bb9762ea5d0b99722e25c0b796e2da5b0b596a2d25a0b39662ca590b19622c2580af95e2ba570ad95a2b2560ab9562aa550a99522a2540a794e298534a594a292520a394628a510a19422825009f93e,
  0x2fa5f0bd97a2f25e0bb9762e85d4b99722e25c0b796e2da5b0b596a2d25a0b39662ca590b19622c2580af95e2ba570ad95a2b2560ab9562aa550a99522a2534a795029c530a594a292520a394628a510a11432825009f93e,
  0x2fa5f0bd97a2f25d8bc1772ea5d0b99722e25c0b796e2da5b0b596a2d25a0b39662ca590b19622c2580af95e2ba570ad95a2b2560aa1562ae554a99522a2540a794e29a530a594a292520a394628a510a19422825009f93e,
  0x17d2f85ecbd1792f05dcbb1752e85ccb91712e05bcb716d2d85acb51692d059cb31652c858cb11612c057caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca5149290518a3942286504a29442804fc9f13d,
  0x17c2fa5ecbd1792f05dcbb1752e65d0b91712e05bcb716d2d85acb51692d0598b39642ca58cb11612c057cae95c2b6578ad1592b055cab1552a854ca91502a253ca714d29852ca494a29051ca314428a50ca11412804fc9f13d,
  0x17d2f85ecbc97a2f05dcbb1752e85c8b89702e65bcb716d2d85acb51692d059cb31652c858cb11612c057caf15d2b856cad1592b055cab1552a854ca91512a053ca714d298528a594929051ca294628850ca11412804fc9f13d,
  0x2f85ecbd1782f25dcbb1752e85ccb91712e05bcb716d2d85acb51692d059cb21662ca58cb11612c057caf15d2b856cac95a2b055cab1552a854ca91512a053ca714d298528a594929051ca3145286510a11412804fc9f13d,
  0x2f85ecbd1792f05dcbb1752e85ccb91712e05bcb716d2d85acb51682d259cb31652c858cb11612c057caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514829251ca314528850ca09422804fc9f13d,
  0x17c2f65e4bd1782ee5d8ba9742e65c8b89702de5b8b696c2d65a8b49682ce598b29642c6588b09602be574af15c2b6568ac9582ae558aa9542a454ca895029c53ca694c296528a494828e518a2944286508a094027e4f89e93c,
  0x17c2f65e8bc9782ee5d8ba9732e85c8b89702de5b8b696c2d65a8b49682ce598b29642c6588b09602be574af15c2b6560ad1592ae558aa9522a854ca895029e538a694c29452ca494828e518a294428450ca094027e4f89e93c,
  0x17c2f65e8bc9782ee5d8ba9742e65c8b89702de5b8b696c2d65a8b49682ce598b29642c6588b09602be578ae95c2b6568ac9582ac55caa9542a6544a915029e538a694c296528a494828e518a2943284510a094027e4f89e93c,
  0x2f65e8bc9782ee5d4bb1742e65c4b916f2e05b8b696c2d65a8b49682ce598b29642c6588b09602be578ae95c2b6568ac9582ae558aa9542a6544a915029e538a694b298528a494828e518a2944280504a194227e4f89e93c,
  0x17b2f45e4bc1772ec5d4ba1732e45c0b896f2dc5b0b596a2da5a4b41672cc590b29632c4584b015f2bc574ad15c2b6564ac1572ac554a99542a2540a914e29e534a614b294524a414728c514a1944284504a013e27e4f49e13b,
  0x17b2f45e0bc9772ec5d4ba1732e45c4b816f2dc5b4b616b2d45a4b39682ca598b19642c4584b015f2ba578ae15b2b4564ac1572ac554a99542a4544a814f29c534a614b294524a414728c510a29432825089f93e2804f49e13b,
  0x17b2f45e4bc1772ec5d4b99722e25d0b816f2dc5b4b616b2d45a4b41672cc594b21632c2588af9602bc574ae15b2b4564ac1572ac554aa1532a2548a814e29e534a614a290524a594728c514a1944284504a013f27c4f09e93b,
  0x17a2f25e0bb9762ea5d0b99722e25c0b796e2da5b0b596a2d25a0b39652cc590b19622c057cb095e2ba570ad95a2b2560ab9562aa550a89532a0548a794e29a530a594a292520a394628a510a19422825009f93e27a4ec9e13a]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem g6 : AllRows 73920 0 t6 := move (zs:=c6) g5 (by decide) (by decide +kernel)

private noncomputable def t7 : List Info := [
  ⟨448,100576,(mask 449 - 0x0)⟩,
  ⟨447,100575,(mask 449 - 0x2)⟩,
  ⟨447,100574,(mask 449 - 0x4)⟩,
  ⟨447,100566,(mask 449 - 0x400)⟩,
  ⟨447,100560,(mask 449 - 0x10000)⟩,
  ⟨447,100547,(mask 449 - 0x20000000)⟩,
  ⟨447,100537,(mask 449 - 0x8000000000)⟩,
  ⟨447,100525,(mask 449 - 0x8000000000000)⟩,
  ⟨447,100502,(mask 449 - 0x4000000000000000000)⟩,
  ⟨447,100475,(mask 449 - 0x20000000000000000000000000)⟩,
  ⟨447,100447,(mask 449 - 0x200000000000000000000000000000000)⟩,
  ⟨447,100445,(mask 449 - 0x800000000000000000000000000000000)⟩,
  ⟨447,100411,(mask 449 - 0x200000000000000000000000000000000000000000)⟩,
  ⟨447,100374,(mask 449 - 0x400000000000000000000000000000000000000000000000000)⟩,
  ⟨447,100341,(mask 449 - 0x80000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨447,100295,(mask 449 - 0x20000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨447,100256,(mask 449 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨447,100207,(mask 449 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨447,100183,(mask 449 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨447,100133,0x1f7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff⟩,
  ⟨447,100187,((1 <<< 506) + mask 447 - 0x0)⟩,
  ⟨447,100231,((1 <<< 550) + mask 447 - 0x0)⟩,
  ⟨447,100265,((1 <<< 584) + mask 447 - 0x0)⟩,
  ⟨447,100326,((1 <<< 645) + mask 447 - 0x0)⟩,
  ⟨447,100367,((1 <<< 686) + mask 447 - 0x0)⟩,
  ⟨447,100458,((1 <<< 777) + mask 447 - 0x0)⟩,
  ⟨447,100522,((1 <<< 841) + mask 447 - 0x0)⟩,
  ⟨446,100161,((1 <<< 926) + mask 446 - 0x0)⟩,
  ⟨446,100203,((1 <<< 968) + mask 446 - 0x0)⟩,
  ⟨446,100280,((1 <<< 1045) + mask 446 - 0x0)⟩,
  ⟨446,100343,((1 <<< 1108) + mask 446 - 0x0)⟩,
  ⟨446,100434,((1 <<< 1199) + mask 446 - 0x0)⟩,
  ⟨446,100483,((1 <<< 1248) + mask 446 - 0x0)⟩,
  ⟨445,100136,((1 <<< 1346) + mask 445 - 0x0)⟩,
  ⟨445,100180,((1 <<< 1390) + mask 445 - 0x0)⟩,
  ⟨445,100313,((1 <<< 1523) + mask 445 - 0x0)⟩,
  ⟨445,100359,((1 <<< 1569) + mask 445 - 0x0)⟩,
  ⟨445,100484,((1 <<< 1694) + mask 445 - 0x0)⟩,
  ⟨444,100146,((1 <<< 1800) + mask 444 - 0x0)⟩,
  ⟨444,100204,((1 <<< 1858) + mask 444 - 0x0)⟩,
  ⟨444,100344,((1 <<< 1998) + mask 444 - 0x0)⟩]

private noncomputable def c7 : List ℕ := [
  0x3806fcdf1bd3786ecdd1b93706dcdb1b53686ccd91b13606bcd71ad3586acd51a935069cd31a534868cd11a134067ccf19d33866ccd19933065ccb19532864cc919132063cc718d31862cc518931061cc318530860cc1181,
  0x3806fcdf1bd3786ecdd1b93706dcdb1b53686ccd91b13606bcd71ad3586acd51a935069cd31a534868cd11a134067ccf19d33866ccd19933065ccb19532864cc919132063cc718d31862cc518931061cc318530860cc1181,
  0x3806fcdf1bd3786ecdd1b93706dcdb1b53686ccd91b13606bcd71ad3586acd51a935069cd31a534868cd11a134067ccf19d33866ccd19933065ccb19532864cc919132063cc718d31862cc518931061cc318530860cc1181,
  0x3806fcdf1bd3786ecdd1b93706dcdb1b53686ccd91b13606bcd71ad3586acd51a935069cd31a534868cd11a134067ccf19d33866ccd19933065ccb19532864cc919132063cc718d31862cc518931061cc318530860cc1181,
  0x3806fcdf1bd3786ecdd1b93706dcdb1b53686ccd91b13606bcd71ad3586acd51a935069cd31a534868cd11a134067ccf19d33866ccd19933065ccb19532864cc919132063cc718d31862cc518931061cc318530860cc1181,
  0x3806fcdf1bd3786ecdd1b93706dcdb1b53686ccd91b13606bcd71ad3586acd51a935069cd31a534868cd11a134067ccf19d33866ccd19933065ccb19532864cc919132063cc718d31862cc518931061cc318530860cc1181,
  0x3806fcdf1bd3786ecdd1b93706dcdb1b53686ccd91b13606bcd71ad3586acd51a935069cd31a534868cd11a134067ccf19d33866ccd19933065ccb19532864cc919132063cc718d31862cc518931061cc318530860cc1181,
  0x3806fcdf1bd3786ecdd1b93706dcdb1b53686ccd91b13606bcd71ad3586acd51a935069cd31a534868cd11a134067ccf19d33866ccd19933065ccb19532864cc919132063cc718d31862cc518931061cc318530860cc1181,
  0x3806fcdf1bd3786ecdd1b93706dcdb1b53686ccd91b13606bcd71ad3586acd51a935069cd31a534868cd11a134067ccf19d33866ccd19933065ccb19532864cc919132063cc718d31862cc518931061cc318530860cc1181,
  0x3806fcdf1bd3786ecdd1b93706dcdb1b53686ccd91b13606bcd71ad3586acd51a935069cd31a534868cd11a134067ccf19d33866ccd19933065ccb19532864cc919132063cc718d31862cc518931061cc318530860cc1181,
  0x3806fcdf1bd3786ecdd1b93706dcdb1b53686ccd91b13606bcd71ad3586acd51a935069cd31a534868cd11a134067ccf19d33866ccd19933065ccb19532864cc919132063cc718d31862cc518931061cc318530860cc1181,
  0x3806fcdf1bd3786ecdd1b93706dcdb1b53686ccd91b13606bcd71ad3586acd51a935069cd31a534868cd11a134067ccf19d33866ccd19933065ccb19532864cc919132063cc718d31862cc518931061cc318530860cc1181,
  0x3806fcdf1bd3786ecdd1b93706dcdb1b53686ccd91b13606bcd71ad3586acd51a935069cd31a534868cd11a134067ccf19d33866ccd19933065ccb19532864cc919132063cc718d31862cc518931061cc318530860cc1181,
  0x3806fcdf1bd3786ecdd1b93706dcdb1b53686ccd91b13606bcd71ad3586acd51a935069cd31a534868cd11a134067ccf19d33866ccd19933065ccb19532864cc919132063cc718d31862cc518931061cc318530860cc1181,
  0x3806fcdf1bd3786ecdd1b93706dcdb1b53686ccd91b13606bcd71ad3586acd51a935069cd31a534868cd11a134067ccf19d33866ccd19933065ccb19532864cc919132063cc718d31862cc518931061cc318530860cc1181,
  0x3806fcdf1bd3786ecdd1b93706dcdb1b53686ccd91b13606bcd71ad3586acd51a935069cd31a534868cd11a134067ccf19d33866ccd19933065ccb19532864cc919132063cc718d31862cc518931061cc318530860cc1181,
  0x3806fcdf1bd3786ecdd1b93706dcdb1b53686ccd91b13606bcd71ad3586acd51a935069cd31a534868cd11a134067ccf19d33866ccd19933065ccb19532864cc919132063cc718d31862cc518931061cc318530860cc1181,
  0x3806fcdf1bd3786ecdd1b93706dcdb1b53686ccd91b13606bcd71ad3586acd51a935069cd31a534868cd11a134067ccf19d33866ccd19933065ccb19532864cc919132063cc718d31862cc518931061cc318530860cc1181,
  0x3806fcdf1bd3786ecdd1b93706dcdb1b53686ccd91b13606bcd71ad3586acd51a935069cd31a534868cd11a134067ccf19d33866ccd19933065ccb19532864cc919132063cc718d31862cc418730c614c2183304604c017f,
  0x3806fcdf1bd3746e4dc1b736c6d4da1b33646c4d81af35c6b4d61ab3546a4d41a734c694d21a3342688d019f33c674ce19b334664cc19732a658ca193324644c818f31c634c618b314624c418730c614c2183304604c017f,
  0x37c6f4de1bb3746e4dc1b736c6d0da9b33646c4d81af35c6b4d61ab3546a4d41a734c694d21a3344684d019f33c674ce19b334664cc19732c654ca193324644c818f31c634c618b314620c498730c614c2183304604c017f,
  0x37c6f4de1bb3746e4dc1b736c6d4da1b33646c4d81af35c6b4d61ab3546a4d41a734c694d21a3344684d019e33e674ce19b334664cc19732c654ca193324644c818f31c634c618b314624c398830c614c2183304604c017f,
  0x37c6f4de1bb3746e4dc1b736c6d4da1b33646c4d79b035c6b4d61ab3546a4d41a734c694d21a3344684d019f33c674ce19b334660cc99732c654ca193324644c818f31c634c618b314624c418730c614c2183304604c017f,
  0x37c6f4de1bb3746e4dc1b736c6d4da1b33646c4d81af35c6b4d61ab3546a4d41a634e694d21a3344684d019f33c674ce19b334664cc19732c654ca193324644c818f31c634c618b314624c418730c614c2183304604c017f,
  0x37c6f4de1bb3746e4dc1b736c6d4da1b33646c4d81af35c6b4d61ab3546a0d49a734c694d21a3344684d019f33c674ce19b334660cb19932e654ca193324644c818f31c634c618b314620c498730c614c2183304604c017f,
  0x1be37a6f0dd9ba3726e0db9b636a6d0d99b23626c0d79ae35a6b0d59aa3506a4d39a634a690d19a2342680cf99e33a670cd99a332660cb99632a650c9992322640c798e31a62cc618a310624c3985306618c2182302600bf17f,
  0x1be37a6f0dd9ba3726e0db9b636a6d0d99b23626c0d79ae35a6acd61aa3506a4d39a5346698d21a2342680cf99e33a670cd99a332660cb99632a650c9992322640c798e318634c598a312620c398630a610c1981304600bf97e,
  0x37a6f0dd9ba3726e0db9b636a6d0d99b23626c0d79ae35a6b0d59aa3526a0d39a634a68cd21a2342680cf99e33a670cd99a332660cb99632a650c9992322640c798e31a630c598a312620c398630a610c1981304600bf97e,
  0x37a6f0dd9ba3726e0db9b636a6d0d99b23626c0d79ae35a6b0d59aa3526a0d39a634a690d19a1344680cf99e33a670cd99a332660cb99632a650c999232263cc818e31a630c598a312620c3986308614c19823025fcc017e,
  0x37a6f0dd9ba3706e4db9b636a6d0d99b23626c0d79ae35a6b0d59aa3526a0d39a634a690d19a2342680cf99e33a670cd99a332660cb99632a650c999232263cc818e31a630c598a312620c318730a610c1982302600bf97e,
  0x37a6f0dd9ba3726e0db9b636a6d0d99b23626c0d79ae35a6b0d59aa3526a0d39a534c690d19a2342680cf99e33a66cce19a332660cb99632a650c9991324640c798e31a630c598a310624c398630a610c1982302600bf97e,
  0x1bd3786ecdd1b93706dcdb1b53686ccd91b13606bcd71ad3586acd51a935069cd29a634868cd11a134067ccf19d33866ccd19933065ccb195326650c899231e638c818d31862cc518931061cc318530860cc11813005fcbf17d,
  0x1bd3786ecdd1b93706dcdb1b53686ccd91b135e6c0d71ad3566b0d51a935069cd31a534868cd11a1340678cf99d33866ccd199330658cb99532864cc919132063cc718d31862cc518931061cc318530860cc11813005fcbf17d,
  0x3786ecdd1b93706dcdb1b53686ccd91b13606bcd71ad3586acd51a935069cd31a5344690d19a1340678cf99d33866ccd19933065ccb19532864cc919132063cc718d31862cc518931061cc318530860cc11813005fcbf17d,
  0x3786ecdd1b93706dcdb1b53686ccd91b13606bcd71ad3586acd49aa35069cd29a634868cd11a134067ccf19d33866ccd19933065ccb19532864cc919132063cc718d31862cc518931061cc318530860cc11813005fcbf17d,
  0x3786ecdd1b93706dcda9b63686ccd91b13606bcd71ad3586acd51a935069cd31a534868cd09a2340678cf99d336670cd19933065ccb19532864cc919132063cc718d31862cc518930e620c318430a60cc11813005fcbf17d,
  0x1bc3766e8dc1b936e6d8da9b43666c8d89af3606b8d69ac3566a8d49a834c69cd29a4346688d099f340678ce99c336668cc99832e658ca994326648c899031e634c718c316628c498730c620c2984306608c09802fe5f8be97c,
  0x1bc3766e8dc9b836e6d8da9b43666c8d89b035e6b8d69ac3546a4d59a834e694d31a4346688d09a033e678ce99c336668cc99832e658ca994326648c899031e638c698c31462cc418930e618c2984306608c09802fe5f8be97c,
  0x3766e8dc9b836e6d8da9b43666c8d89b035e6b8d69ac3566a8d49a834e694d31a4346688d09a033e678ce99c336664cd19832e658ca195326648c899031e638c698c316628c498830c61cc2984306608c017f3025f8be97c,
  0x3766e8dc9b836e6d8da9b43646ccd89b035e6b8d69ac3566a8d49a834e698d29a4346688d09a033e678ce99c336664cd19832e654cb194326648c899031e638c698c316628c498830e618c2984306608c09802fe5f8be97c,
  0x1bb3746e4dc1b736a6d8da1b33646c4d81af35c6b0d69ab3546a4d41a734c694d21a3344684d019f33c674ce19b334664cc19732a658ca193324644c798e31a640c598c314624c398830c614c2182306604c017f2fc5f4be17b]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem g7 : AllRows 100576 0 t7 := move (zs:=c7) g6 (by decide) (by decide +kernel)

private noncomputable def t8 : List Info := [
  ⟨512,131328,(mask 513 - 0x0)⟩,
  ⟨511,131327,(mask 513 - 0x2)⟩,
  ⟨511,131326,(mask 513 - 0x4)⟩,
  ⟨511,131318,(mask 513 - 0x400)⟩,
  ⟨511,131312,(mask 513 - 0x10000)⟩,
  ⟨511,131299,(mask 513 - 0x20000000)⟩,
  ⟨511,131289,(mask 513 - 0x8000000000)⟩,
  ⟨511,131277,(mask 513 - 0x8000000000000)⟩,
  ⟨511,131254,(mask 513 - 0x4000000000000000000)⟩,
  ⟨511,131227,(mask 513 - 0x20000000000000000000000000)⟩,
  ⟨511,131199,(mask 513 - 0x200000000000000000000000000000000)⟩,
  ⟨511,131197,(mask 513 - 0x800000000000000000000000000000000)⟩,
  ⟨511,131163,(mask 513 - 0x200000000000000000000000000000000000000000)⟩,
  ⟨511,131126,(mask 513 - 0x400000000000000000000000000000000000000000000000000)⟩,
  ⟨511,131093,(mask 513 - 0x80000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨511,131047,(mask 513 - 0x20000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨511,131008,(mask 513 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨511,130959,(mask 513 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨511,130935,(mask 513 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨511,130885,(mask 513 - 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨511,130823,0x1fdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff⟩,
  ⟨511,130855,((1 <<< 550) + mask 511 - 0x0)⟩,
  ⟨511,130889,((1 <<< 584) + mask 511 - 0x0)⟩,
  ⟨511,130950,((1 <<< 645) + mask 511 - 0x0)⟩,
  ⟨511,130991,((1 <<< 686) + mask 511 - 0x0)⟩,
  ⟨511,131082,((1 <<< 777) + mask 511 - 0x0)⟩,
  ⟨511,131146,((1 <<< 841) + mask 511 - 0x0)⟩,
  ⟨511,131231,((1 <<< 926) + mask 511 - 0x0)⟩,
  ⟨511,131273,((1 <<< 968) + mask 511 - 0x0)⟩,
  ⟨510,130840,((1 <<< 1045) + mask 510 - 0x0)⟩,
  ⟨510,130903,((1 <<< 1108) + mask 510 - 0x0)⟩,
  ⟨510,130994,((1 <<< 1199) + mask 510 - 0x0)⟩,
  ⟨510,131043,((1 <<< 1248) + mask 510 - 0x0)⟩,
  ⟨510,131141,((1 <<< 1346) + mask 510 - 0x0)⟩,
  ⟨510,131185,((1 <<< 1390) + mask 510 - 0x0)⟩,
  ⟨510,131319,((1 <<< 1523) + 0x5fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)⟩,
  ⟨509,130856,((1 <<< 1569) + 0x2fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)⟩,
  ⟨509,130980,((1 <<< 1694) + mask 509 - 0x0)⟩,
  ⟨509,131086,((1 <<< 1800) + mask 509 - 0x0)⟩,
  ⟨509,131144,((1 <<< 1858) + mask 509 - 0x0)⟩,
  ⟨509,131284,((1 <<< 1998) + mask 509 - 0x0)⟩]

private noncomputable def c8 : List ℕ := [
  0x4007fcff1fd3f87ecfd1f93f07dcfb1f53e87ccf91f13e07bcf71ed3d87acf51e93d079cf31e53c878cf11e13c077cef1dd3b876ced1d93b075ceb1d53a874ce91d13a073ce71cd39872ce51c939071ce31c538870ce11c1,
  0x4007fcff1fd3f87ecfd1f93f07dcfb1f53e87ccf91f13e07bcf71ed3d87acf51e93d079cf31e53c878cf11e13c077cef1dd3b876ced1d93b075ceb1d53a874ce91d13a073ce71cd39872ce51c939071ce31c538870ce11c1,
  0x4007fcff1fd3f87ecfd1f93f07dcfb1f53e87ccf91f13e07bcf71ed3d87acf51e93d079cf31e53c878cf11e13c077cef1dd3b876ced1d93b075ceb1d53a874ce91d13a073ce71cd39872ce51c939071ce31c538870ce11c1,
  0x4007fcff1fd3f87ecfd1f93f07dcfb1f53e87ccf91f13e07bcf71ed3d87acf51e93d079cf31e53c878cf11e13c077cef1dd3b876ced1d93b075ceb1d53a874ce91d13a073ce71cd39872ce51c939071ce31c538870ce11c1,
  0x4007fcff1fd3f87ecfd1f93f07dcfb1f53e87ccf91f13e07bcf71ed3d87acf51e93d079cf31e53c878cf11e13c077cef1dd3b876ced1d93b075ceb1d53a874ce91d13a073ce71cd39872ce51c939071ce31c538870ce11c1,
  0x4007fcff1fd3f87ecfd1f93f07dcfb1f53e87ccf91f13e07bcf71ed3d87acf51e93d079cf31e53c878cf11e13c077cef1dd3b876ced1d93b075ceb1d53a874ce91d13a073ce71cd39872ce51c939071ce31c538870ce11c1,
  0x4007fcff1fd3f87ecfd1f93f07dcfb1f53e87ccf91f13e07bcf71ed3d87acf51e93d079cf31e53c878cf11e13c077cef1dd3b876ced1d93b075ceb1d53a874ce91d13a073ce71cd39872ce51c939071ce31c538870ce11c1,
  0x4007fcff1fd3f87ecfd1f93f07dcfb1f53e87ccf91f13e07bcf71ed3d87acf51e93d079cf31e53c878cf11e13c077cef1dd3b876ced1d93b075ceb1d53a874ce91d13a073ce71cd39872ce51c939071ce31c538870ce11c1,
  0x4007fcff1fd3f87ecfd1f93f07dcfb1f53e87ccf91f13e07bcf71ed3d87acf51e93d079cf31e53c878cf11e13c077cef1dd3b876ced1d93b075ceb1d53a874ce91d13a073ce71cd39872ce51c939071ce31c538870ce11c1,
  0x4007fcff1fd3f87ecfd1f93f07dcfb1f53e87ccf91f13e07bcf71ed3d87acf51e93d079cf31e53c878cf11e13c077cef1dd3b876ced1d93b075ceb1d53a874ce91d13a073ce71cd39872ce51c939071ce31c538870ce11c1,
  0x4007fcff1fd3f87ecfd1f93f07dcfb1f53e87ccf91f13e07bcf71ed3d87acf51e93d079cf31e53c878cf11e13c077cef1dd3b876ced1d93b075ceb1d53a874ce91d13a073ce71cd39872ce51c939071ce31c538870ce11c1,
  0x4007fcff1fd3f87ecfd1f93f07dcfb1f53e87ccf91f13e07bcf71ed3d87acf51e93d079cf31e53c878cf11e13c077cef1dd3b876ced1d93b075ceb1d53a874ce91d13a073ce71cd39872ce51c939071ce31c538870ce11c1,
  0x4007fcff1fd3f87ecfd1f93f07dcfb1f53e87ccf91f13e07bcf71ed3d87acf51e93d079cf31e53c878cf11e13c077cef1dd3b876ced1d93b075ceb1d53a874ce91d13a073ce71cd39872ce51c939071ce31c538870ce11c1,
  0x4007fcff1fd3f87ecfd1f93f07dcfb1f53e87ccf91f13e07bcf71ed3d87acf51e93d079cf31e53c878cf11e13c077cef1dd3b876ced1d93b075ceb1d53a874ce91d13a073ce71cd39872ce51c939071ce31c538870ce11c1,
  0x4007fcff1fd3f87ecfd1f93f07dcfb1f53e87ccf91f13e07bcf71ed3d87acf51e93d079cf31e53c878cf11e13c077cef1dd3b876ced1d93b075ceb1d53a874ce91d13a073ce71cd39872ce51c939071ce31c538870ce11c1,
  0x4007fcff1fd3f87ecfd1f93f07dcfb1f53e87ccf91f13e07bcf71ed3d87acf51e93d079cf31e53c878cf11e13c077cef1dd3b876ced1d93b075ceb1d53a874ce91d13a073ce71cd39872ce51c939071ce31c538870ce11c1,
  0x4007fcff1fd3f87ecfd1f93f07dcfb1f53e87ccf91f13e07bcf71ed3d87acf51e93d079cf31e53c878cf11e13c077cef1dd3b876ced1d93b075ceb1d53a874ce91d13a073ce71cd39872ce51c939071ce31c538870ce11c1,
  0x4007fcff1fd3f87ecfd1f93f07dcfb1f53e87ccf91f13e07bcf71ed3d87acf51e93d079cf31e53c878cf11e13c077cef1dd3b876ced1d93b075ceb1d53a874ce91d13a073ce71cd39872ce51c939071ce31c538870ce11c1,
  0x4007fcff1fd3f87ecfd1f93f07dcfb1f53e87ccf91f13e07bcf71ed3d87acf51e93d079cf31e53c878cf11e13c077cef1dd3b876ced1d93b075ceb1d53a874ce91d13a073ce71cd39872ce51c939071ce31c538870ce11c1,
  0x4007fcff1fd3f87ecfd1f93f07dcfb1f53e87ccf91f13e07bcf71ed3d87acf51e93d079cf31e53c878cf11e13c077cef1dd3b876ced1d93b075ceb1d53a874ce91d13a073ce71cd39872ce51c939071ce31c538870ce11c1,
  0x4007fcff1fd3f87ecfc1f73ec7d4fa1f33e47c4f81ef3dc7b4f61eb3d47a4f41e73cc794f21e33c4784f01df3bc774ee1db3b2768ec1d73ac754ea1d33a4744e81cf39c734e61cb394724e41c738c714e21c3384700e09bf,
  0x3fc7f4fe1fb3f47e4fc1f73ec7d4fa1f33e47c4f79f03dc7b4f61eb3d47a4f41e73cc794f21e33c4784f01df3bc774ee1db3b4764ec1d63ae754ea1d33a4744e81cf39c734e61ca396724e41c738c714e21c3384704e01bf,
  0x3fc7f4fe1fb3f47e4fc1f73ec7d4fa1f33e47c4f81ef3dc7b4f61eb3d47a4f39e83cc794f21e33c4784f01df3bc774ed9dc3b4764ec1d73ac754ea1d33a4744e81cf39c734e61cb394724e41c738c714e21c3384704e01bf,
  0x3fc7f4fe1fb3f47e4fc1f73ec7d4fa1f33e47c4f81ef3dc7b4f61eb3d47a4f41e73cc794f21e33c2788f01df3bc774ee1db3b4764ec1d73ac754ea1d33a4744e81cf39c734e61cb394724e41c738c714e21c3384704e01bf,
  0x3fc7f4fe1fb3f47e4fc1f73ec7d4fa1f33e47c4f81ef3dc7b4f61eb3d47a4f41e73cc794f21e23c6784f01df3bc774ee1db3b4764ec1d73ac754ea1d33a4744e81cf39c734e59cc394724e41c738c714e21c3384704e01bf,
  0x3fc7f4fe1fb3f47e4fc1f73ec7d4fa1f33e47c4f81ef3dc7b4f61eb3d47a0f49e73cc794f21e33c4784f01df3bc774ee1db3b4764ec1d73ac754ea1d33a4744e81cf39c734e61cb394724e41c738c714e21c3384704e01bf,
  0x3fc7f4fe1fb3f47e4fc1f73ec7d4fa1f33e47c4f81ef3dc7b4f61eb3d47a4f41e73cc794f21e33c4784f01df3bc774ee1db3b4764ec1d73ac754ea1d33a4744e81cf39c734e61cb394720e49c738c714e21c3384704e01bf,
  0x1fe3fa7f0fd9fa3f27e0fb9f63ea7d0f99f23e27c0f79ee3da7b0f59ea3d279cf41e63ca790f19e13c4780ef9de3b8774ed9da3b2760eb9d63aa750e99d239e738e89d039a730e59ca392720e39c638a710e19c2382700df9be,
  0x1fe3f87f4fd9fa3f27e0fb1f73ea7d0f99f13e47c0f79ee3da7b0f59ea3d27a0f39e43c6798f29e23c2780ef9de3ba770ed9da3b2760eb9d63aa750e99d23a2740e79cd39c730e59ca392720e39c638a710e19c2382700df9be,
  0x3fa7f0fd9fa3f27e0fb9f63ea7d0f99f23e27b8f79f03da7b0f59ea3d27a0f39e63ca790f19e23c2780ef9de3ba770ed9da3b2760eb9d63aa750e99d23a2740e79ce398734e59ca392720e39c538c710e19c2382700df9be,
  0x3fa7f0fd9fa3f27e0fb9f63ea7d0f99f23e27c0f79ee3da7b0f59ea3d27a0f39e63ca790f19e23c2780ef9de3ba770ed1db3b2760eb9d63aa750e99d23a2740e69cf39c730e59ca392720e39c638a710e19c2382700df9be,
  0x3fa7f0fd9fa3f27e0fb9f63ea7d0f99f23e27c0f79ee3da7b0f59ea3d27a0f39e63ca790f19e23c2780ef9de3b8774ed9da3b2760eb9d63aa750e99d13a4740e79ce39a730e59ca392720e39c638a710e19c2382700df9be,
  0x3fa7f0fd9fa3f27e0fb9f63ea7d0f99f23e27c0f79ee3da7b0f59ea3d27a0f39e63ca790f19e23c2780ef9de3ba770ed9da3b2760ea9d73ac750e99d23a2740e79ce39a730e59c9394720e39c638a710e19c2382700df9be,
  0x1fd3f87ecfd1f83f27dcfb1f53e87ccf91f13e07bcf71ed3d87acf51e93d079cf31e53c878cf11e13c077cef1dd3b876ced1d93b075ceb1d53a874ce91d13a073ce71cd39872ce51c939071ce31c438a708e19c037e704df1bd,
  0x1fd3f87ecfc9fa3f07dcfb1f53e87ccf91f13de7c0f71ed3d87acf51e93d0798f39e53c878cf11e13c077cef1dd3b876ced1d93ae760eb1d53a874ce79d039a748e89ce39872ce51c939071ce31c538870ce11c13806fcdf1bd,
  0x1fe3f67e8fe1f93f07dcfb1f53e87ccf91f13e07bcf71ed3d87acf49ea3d079cf29e63c878cf11e13c077cee9de3b876ced1d93b075ceb1d43aa74ce91d13a073ce71cd39872ce51c939071ce31c538870ce11c13806fcdf1bd,
  0x3fa7ecfd1f93f07dcfb1f53e87ccf91f13e07bcf71ed3d67b0f51e83d279cf31e53c8788f19e13c077cef1dd3b876ced1d93b075ceb1d53a874ce91d13a073ce61cd39c72ce51c939071ce31c538870ce11c13806fcdf1bd,
  0x3f87ecfd1f93f07dcfa9f63e87ccf91f13e07b8f79ed3d87acf51e93d079cf31e53c878cf11e13c077cef1dd3b876ced1d93b075ceb1d53a874ce91d13a073ce71cd39872ce49ca39071ce31c538870ce11c13806fcde9be,
  0x1fc3f67e8fc9f83ee7d8fa9f43e47ccf89f03de7b8f69ec3d67a8f49e83ce798f29e43c6788f09e03bc77cee9dc3b6768ec9d83ae758ea9d43a474ce89d039e738e69cc396728e49c838e714e31c4384704e01c337e6f8de9bc,
  0x1fb3f87e8fc9f83ee7d8fa9f43e67c8f89f03de7b8f69ec3d67a8f49e83ce798f29e43c6788f09e03be778ee9dc3b6768ec9d83ae758ea9d23a8740e89ce3a673ce69cc396728e49c838e718e29c4386708e09c037e6f8de9bc,
  0x1fc3f67e8fc9f83ee7d4fb1f43e67c4f91f03de7b8f69ec3d67a8f49e83ce798f29e43c6788f09e03be778ee9da3b876cec9d83ae758ea9d43a6748e89d039e738e69cc396728e49c838e718e29c4386704e11c037e6f8de9bc]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem g8 : AllRows 131328 0 t8 := move (zs:=c8) g7 (by decide) (by decide +kernel)

private noncomputable def t9 : List Info := [
  ⟨576,166176,(mask 577 - 0x0)⟩,
  ⟨575,166175,(mask 577 - 0x2)⟩,
  ⟨575,166174,(mask 577 - 0x4)⟩,
  ⟨575,166166,(mask 577 - 0x400)⟩,
  ⟨575,166160,(mask 577 - 0x10000)⟩,
  ⟨575,166147,(mask 577 - 0x20000000)⟩,
  ⟨575,166137,(mask 577 - 0x8000000000)⟩,
  ⟨575,166125,(mask 577 - 0x8000000000000)⟩,
  ⟨575,166102,(mask 577 - 0x4000000000000000000)⟩,
  ⟨575,166075,(mask 577 - 0x20000000000000000000000000)⟩,
  ⟨575,166047,(mask 577 - 0x200000000000000000000000000000000)⟩,
  ⟨575,166045,(mask 577 - 0x800000000000000000000000000000000)⟩,
  ⟨575,166011,(mask 577 - 0x200000000000000000000000000000000000000000)⟩,
  ⟨575,165974,(mask 577 - 0x400000000000000000000000000000000000000000000000000)⟩,
  ⟨575,165941,(mask 577 - 0x80000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨575,165895,(mask 577 - 0x20000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨575,165856,(mask 577 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨575,165807,(mask 577 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨575,165783,(mask 577 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨575,165733,(mask 577 - 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨575,165671,(mask 577 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨575,165627,0x1ffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff⟩,
  ⟨575,165609,((1 <<< 584) + mask 575 - 0x0)⟩,
  ⟨575,165670,((1 <<< 645) + mask 575 - 0x0)⟩,
  ⟨575,165711,((1 <<< 686) + mask 575 - 0x0)⟩,
  ⟨575,165802,((1 <<< 777) + mask 575 - 0x0)⟩,
  ⟨575,165866,((1 <<< 841) + mask 575 - 0x0)⟩,
  ⟨575,165951,((1 <<< 926) + mask 575 - 0x0)⟩,
  ⟨575,165993,((1 <<< 968) + mask 575 - 0x0)⟩,
  ⟨575,166070,((1 <<< 1045) + mask 575 - 0x0)⟩,
  ⟨575,166133,((1 <<< 1108) + mask 575 - 0x0)⟩,
  ⟨574,165650,((1 <<< 1199) + mask 574 - 0x0)⟩,
  ⟨574,165699,((1 <<< 1248) + mask 574 - 0x0)⟩,
  ⟨574,165797,((1 <<< 1346) + mask 574 - 0x0)⟩,
  ⟨574,165841,((1 <<< 1390) + mask 574 - 0x0)⟩,
  ⟨574,165975,((1 <<< 1523) + 0x5fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)⟩,
  ⟨574,166020,((1 <<< 1569) + mask 574 - 0x0)⟩,
  ⟨574,166145,((1 <<< 1694) + mask 574 - 0x0)⟩,
  ⟨573,165678,((1 <<< 1800) + mask 573 - 0x0)⟩,
  ⟨573,165736,((1 <<< 1858) + mask 573 - 0x0)⟩,
  ⟨573,165876,((1 <<< 1998) + mask 573 - 0x0)⟩]

private noncomputable def c9 : List ℕ := [
  0x4808fd1f23d4788ed1d2394708dd1b2354688cd192314608bd1722d4588ad1522945089d1322544888d1122144087d0f21d43886d0d21943085d0b21542884d0921142083d0720d41882d0520941081d0320540880d01201,
  0x4808fd1f23d4788ed1d2394708dd1b2354688cd192314608bd1722d4588ad1522945089d1322544888d1122144087d0f21d43886d0d21943085d0b21542884d0921142083d0720d41882d0520941081d0320540880d01201,
  0x4808fd1f23d4788ed1d2394708dd1b2354688cd192314608bd1722d4588ad1522945089d1322544888d1122144087d0f21d43886d0d21943085d0b21542884d0921142083d0720d41882d0520941081d0320540880d01201,
  0x4808fd1f23d4788ed1d2394708dd1b2354688cd192314608bd1722d4588ad1522945089d1322544888d1122144087d0f21d43886d0d21943085d0b21542884d0921142083d0720d41882d0520941081d0320540880d01201,
  0x4808fd1f23d4788ed1d2394708dd1b2354688cd192314608bd1722d4588ad1522945089d1322544888d1122144087d0f21d43886d0d21943085d0b21542884d0921142083d0720d41882d0520941081d0320540880d01201,
  0x4808fd1f23d4788ed1d2394708dd1b2354688cd192314608bd1722d4588ad1522945089d1322544888d1122144087d0f21d43886d0d21943085d0b21542884d0921142083d0720d41882d0520941081d0320540880d01201,
  0x4808fd1f23d4788ed1d2394708dd1b2354688cd192314608bd1722d4588ad1522945089d1322544888d1122144087d0f21d43886d0d21943085d0b21542884d0921142083d0720d41882d0520941081d0320540880d01201,
  0x4808fd1f23d4788ed1d2394708dd1b2354688cd192314608bd1722d4588ad1522945089d1322544888d1122144087d0f21d43886d0d21943085d0b21542884d0921142083d0720d41882d0520941081d0320540880d01201,
  0x4808fd1f23d4788ed1d2394708dd1b2354688cd192314608bd1722d4588ad1522945089d1322544888d1122144087d0f21d43886d0d21943085d0b21542884d0921142083d0720d41882d0520941081d0320540880d01201,
  0x4808fd1f23d4788ed1d2394708dd1b2354688cd192314608bd1722d4588ad1522945089d1322544888d1122144087d0f21d43886d0d21943085d0b21542884d0921142083d0720d41882d0520941081d0320540880d01201,
  0x4808fd1f23d4788ed1d2394708dd1b2354688cd192314608bd1722d4588ad1522945089d1322544888d1122144087d0f21d43886d0d21943085d0b21542884d0921142083d0720d41882d0520941081d0320540880d01201,
  0x4808fd1f23d4788ed1d2394708dd1b2354688cd192314608bd1722d4588ad1522945089d1322544888d1122144087d0f21d43886d0d21943085d0b21542884d0921142083d0720d41882d0520941081d0320540880d01201,
  0x4808fd1f23d4788ed1d2394708dd1b2354688cd192314608bd1722d4588ad1522945089d1322544888d1122144087d0f21d43886d0d21943085d0b21542884d0921142083d0720d41882d0520941081d0320540880d01201,
  0x4808fd1f23d4788ed1d2394708dd1b2354688cd192314608bd1722d4588ad1522945089d1322544888d1122144087d0f21d43886d0d21943085d0b21542884d0921142083d0720d41882d0520941081d0320540880d01201,
  0x4808fd1f23d4788ed1d2394708dd1b2354688cd192314608bd1722d4588ad1522945089d1322544888d1122144087d0f21d43886d0d21943085d0b21542884d0921142083d0720d41882d0520941081d0320540880d01201,
  0x4808fd1f23d4788ed1d2394708dd1b2354688cd192314608bd1722d4588ad1522945089d1322544888d1122144087d0f21d43886d0d21943085d0b21542884d0921142083d0720d41882d0520941081d0320540880d01201,
  0x4808fd1f23d4788ed1d2394708dd1b2354688cd192314608bd1722d4588ad1522945089d1322544888d1122144087d0f21d43886d0d21943085d0b21542884d0921142083d0720d41882d0520941081d0320540880d01201,
  0x4808fd1f23d4788ed1d2394708dd1b2354688cd192314608bd1722d4588ad1522945089d1322544888d1122144087d0f21d43886d0d21943085d0b21542884d0921142083d0720d41882d0520941081d0320540880d01201,
  0x4808fd1f23d4788ed1d2394708dd1b2354688cd192314608bd1722d4588ad1522945089d1322544888d1122144087d0f21d43886d0d21943085d0b21542884d0921142083d0720d41882d0520941081d0320540880d01201,
  0x4808fd1f23d4788ed1d2394708dd1b2354688cd192314608bd1722d4588ad1522945089d1322544888d1122144087d0f21d43886d0d21943085d0b21542884d0921142083d0720d41882d0520941081d0320540880d01201,
  0x4808fd1f23d4788ed1d2394708dd1b2354688cd192314608bd1722d4588ad1522945089d1322544888d1122144087d0f21d43886d0d21943085d0b21542884d0921142083d0720d41882d0520941081d0320540880d01201,
  0x4808fd1f23d4788ed1d2394708dd1b2354688cd192314608bd1722d4588ad1522945089d122234448851021f43c8750e21b4348650c21742c8550a2134248450820e41e8350620b4148250420740c81502203404805001ff,
  0x47c8f51e23b4748e51c23746a8d91a2334648c51822f45c8b51622b4548a51422744c895122234448850fa2043c8750e21b4348650c21742c8550a2134248450820f41c8350620b4148250420740c81502203404801009ff,
  0x47c8f51e23b4748e51c23746c8d51a2334648c51822f45c8b51622b4548a51422744c895122234448851021f43c8750e21b4348650c21742c8550a2134248450820f41c8350620b4148250420740c81502203404805001ff,
  0x47c8f51e23b4748e51c23746c8d519a344648c51822f45c8b51622b4548a51422744c895122234448851021f43c8750e21a4368650c21742c8550a2134248450820e41e8350620b4148250420740c81502203404805001ff,
  0x47c8f51e23b4748e51c23746c8d51a2334648c51822f45c8b51622b4548a51422744c89511a244448851021f43c8750e21b4348650c21742c8550a2134248450820f41c8350620b4148250420740c81502203404805001ff,
  0x47c8f51e23b4748e51c23746c8d51a2334648c51822f45c8b51622b4548a51422744c895122234448851021f43c8750e21b4348650c21742c8550a2134248450820f41c8350620b41482104a0740c81502203404805001ff,
  0x47c8f51e23b4748e51c23746c8d51a2334648c51822f45c8b51622b4548a51422744c8951222344488110a1f43c8750e21b4348650c21742c8550a2134248410721141e8350620b4148250420740c81502203404801009ff,
  0x47c8f51e23b4748e51c23746a8d91a2334648c51822f45c8b51622b4548a51422744a88d132244448851021f43c8750e21b4348650c21742a8590a2134248450820f41c8350620b4148250420740c81502203404805001ff,
  0x23e47a8f11da3a4728e11ba3646a8d119a324628c11722f45a8b115a2a4528a113a2644a89111a224428810fa1e43a8710da1a4328610ba1642a85109a114248410720f41a82d04a0c41482103a0640a81101a02402800ff9fe,
  0x23e4788f51da3a4728dd1c23646a8d119a324628c117a2e45a8a914a2c4568a113a2644a89111a224428810fa1e43a8710da1a4328610ba1642a85109a1242284107a0e41a82d0620a41282103a0640a80d02202402800ff9fe,
  0x47a8f11da3a4728e11b23746a8d119a324628c117a2e45a8b115a294548a113a2644a89111a224428810fa1e43a8710da1a4328610ba1642a85109a1242284107a0e41a83105a0a41282103a0640a81101a02400804ff9fe,
  0x47a8f11da3a4728e11ba3646a8d119a314648c117a2e45a8b115a2a4528a113a2644a89111a214448810fa1e43a8710da194348610ba1642a85109a1242284107a0e41a83105a0a41282103a0640a81101a02402800ff9fe,
  0x47a8f11da3a4708e51ba3646a8d119a324628c117a2e45a8b115a2a4528a113a2644a89111a224428810fa1e43a8710da1a4328610ba1642a85109a1242284107a0d41c83105a0a41282103a0640a81101203402800ff9fe,
  0x47a8f11da3a4708e51ba3646a8d119a324628c117a2e45a8ad1622a4528a113a2644889511a224428810fa1e43a8710da1a4328610ba1642a85109a1242284107a0e41a83105a0a41282103a0640a81101a02402800ff9fe,
  0x47c8f11da3a4728e11ba3646a8d119a324628c117a2e45a8b11522b4528a113a2644a89111a224428810fa1e43a8710da1a4328610ba1642a85109a1242284107a0e41a83105a0a41282103a0640a81101a024027fd001fd,
  0x23d4788ed1d2394708dd1b23446a8cd192314608bd1722d4588ad1522945089d1322544888d1122144087d0f21d4388690da194308590ba1542884d0921142083d0720d4148250620b41081d0320440a80d012014007fcff1fc,
  0x23d4788ed1d2384728d91ba344668d5192314608bd1722d4588ad1522945089d1322544888d1122144087d0f21d43886d0d21943085d0b21542884d0921142083d0720d4168310520941081d0320540880d012014007fcff1fd,
  0x4788ed1d2394708dd1b2354688cd192314608bd1722d4588ad1522944e8a11322544888d1122144087d0f21d43886d0d21943085d0b21542884d0921142083d0720d41882d0520941081d0320540880d012014007f8ff9fd,
  0x4788ed1d2394708dd1b2354688cd192314608bd1722d4588ad1522945089d1322544888d112214408790fa1d4368710d21943085d0b21542884d0921142083d0720d41882d0520941081d0320540880d012013fe800ff1fd,
  0x4788ed1d2394708dd1b2354688cd192314608bd1722d4588ad1522945089d1322544888d1122144087d0f21d43886d0d21943085d0b21542884d0921142083d0720d41882d0520941081d0320540880d012014007fcff1fd]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem g9 : AllRows 166176 0 t9 := move (zs:=c9) g8 (by decide) (by decide +kernel)

private noncomputable def t10 : List Info := [
  ⟨640,205120,(mask 641 - 0x0)⟩,
  ⟨639,205119,(mask 641 - 0x2)⟩,
  ⟨639,205118,(mask 641 - 0x4)⟩,
  ⟨639,205110,(mask 641 - 0x400)⟩,
  ⟨639,205104,(mask 641 - 0x10000)⟩,
  ⟨639,205091,(mask 641 - 0x20000000)⟩,
  ⟨639,205081,(mask 641 - 0x8000000000)⟩,
  ⟨639,205069,(mask 641 - 0x8000000000000)⟩,
  ⟨639,205046,(mask 641 - 0x4000000000000000000)⟩,
  ⟨639,205019,(mask 641 - 0x20000000000000000000000000)⟩,
  ⟨639,204991,(mask 641 - 0x200000000000000000000000000000000)⟩,
  ⟨639,204989,(mask 641 - 0x800000000000000000000000000000000)⟩,
  ⟨639,204955,(mask 641 - 0x200000000000000000000000000000000000000000)⟩,
  ⟨639,204918,(mask 641 - 0x400000000000000000000000000000000000000000000000000)⟩,
  ⟨639,204885,(mask 641 - 0x80000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨639,204839,(mask 641 - 0x20000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨639,204800,(mask 641 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨639,204751,(mask 641 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨639,204727,(mask 641 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨639,204677,(mask 641 - 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨639,204615,(mask 641 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨639,204571,(mask 641 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨639,204537,(mask 641 - 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨639,204486,((1 <<< 645) + mask 639 - 0x0)⟩,
  ⟨639,204527,((1 <<< 686) + mask 639 - 0x0)⟩,
  ⟨639,204618,((1 <<< 777) + mask 639 - 0x0)⟩,
  ⟨639,204682,((1 <<< 841) + mask 639 - 0x0)⟩,
  ⟨639,204767,((1 <<< 926) + mask 639 - 0x0)⟩,
  ⟨639,204809,((1 <<< 968) + mask 639 - 0x0)⟩,
  ⟨639,204886,((1 <<< 1045) + mask 639 - 0x0)⟩,
  ⟨639,204949,((1 <<< 1108) + mask 639 - 0x0)⟩,
  ⟨639,205040,((1 <<< 1199) + mask 639 - 0x0)⟩,
  ⟨639,205089,((1 <<< 1248) + mask 639 - 0x0)⟩,
  ⟨638,204549,((1 <<< 1346) + mask 638 - 0x0)⟩,
  ⟨638,204593,((1 <<< 1390) + mask 638 - 0x0)⟩,
  ⟨638,204726,((1 <<< 1523) + mask 638 - 0x0)⟩,
  ⟨638,204772,((1 <<< 1569) + mask 638 - 0x0)⟩,
  ⟨638,204897,((1 <<< 1694) + mask 638 - 0x0)⟩,
  ⟨638,205003,((1 <<< 1800) + mask 638 - 0x0)⟩,
  ⟨638,205061,((1 <<< 1858) + mask 638 - 0x0)⟩,
  ⟨637,204564,((1 <<< 1998) + mask 637 - 0x0)⟩]

private noncomputable def c10 : List ℕ := [
  0x5009fd3f27d4f89ed3d2794f09dd3b2754e89cd392714e09bd3726d4d89ad352694d099d332654c898d312614c097d2f25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d21241,
  0x5009fd3f27d4f89ed3d2794f09dd3b2754e89cd392714e09bd3726d4d89ad352694d099d332654c898d312614c097d2f25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d21241,
  0x5009fd3f27d4f89ed3d2794f09dd3b2754e89cd392714e09bd3726d4d89ad352694d099d332654c898d312614c097d2f25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d21241,
  0x5009fd3f27d4f89ed3d2794f09dd3b2754e89cd392714e09bd3726d4d89ad352694d099d332654c898d312614c097d2f25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d21241,
  0x5009fd3f27d4f89ed3d2794f09dd3b2754e89cd392714e09bd3726d4d89ad352694d099d332654c898d312614c097d2f25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d21241,
  0x5009fd3f27d4f89ed3d2794f09dd3b2754e89cd392714e09bd3726d4d89ad352694d099d332654c898d312614c097d2f25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d21241,
  0x5009fd3f27d4f89ed3d2794f09dd3b2754e89cd392714e09bd3726d4d89ad352694d099d332654c898d312614c097d2f25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d21241,
  0x5009fd3f27d4f89ed3d2794f09dd3b2754e89cd392714e09bd3726d4d89ad352694d099d332654c898d312614c097d2f25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d21241,
  0x5009fd3f27d4f89ed3d2794f09dd3b2754e89cd392714e09bd3726d4d89ad352694d099d332654c898d312614c097d2f25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d21241,
  0x5009fd3f27d4f89ed3d2794f09dd3b2754e89cd392714e09bd3726d4d89ad352694d099d332654c898d312614c097d2f25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d21241,
  0x5009fd3f27d4f89ed3d2794f09dd3b2754e89cd392714e09bd3726d4d89ad352694d099d332654c898d312614c097d2f25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d21241,
  0x5009fd3f27d4f89ed3d2794f09dd3b2754e89cd392714e09bd3726d4d89ad352694d099d332654c898d312614c097d2f25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d21241,
  0x5009fd3f27d4f89ed3d2794f09dd3b2754e89cd392714e09bd3726d4d89ad352694d099d332654c898d312614c097d2f25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d21241,
  0x5009fd3f27d4f89ed3d2794f09dd3b2754e89cd392714e09bd3726d4d89ad352694d099d332654c898d312614c097d2f25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d21241,
  0x5009fd3f27d4f89ed3d2794f09dd3b2754e89cd392714e09bd3726d4d89ad352694d099d332654c898d312614c097d2f25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d21241,
  0x5009fd3f27d4f89ed3d2794f09dd3b2754e89cd392714e09bd3726d4d89ad352694d099d332654c898d312614c097d2f25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d21241,
  0x5009fd3f27d4f89ed3d2794f09dd3b2754e89cd392714e09bd3726d4d89ad352694d099d332654c898d312614c097d2f25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d21241,
  0x5009fd3f27d4f89ed3d2794f09dd3b2754e89cd392714e09bd3726d4d89ad352694d099d332654c898d312614c097d2f25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d21241,
  0x5009fd3f27d4f89ed3d2794f09dd3b2754e89cd392714e09bd3726d4d89ad352694d099d332654c898d312614c097d2f25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d21241,
  0x5009fd3f27d4f89ed3d2794f09dd3b2754e89cd392714e09bd3726d4d89ad352694d099d332654c898d312614c097d2f25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d21241,
  0x5009fd3f27d4f89ed3d2794f09dd3b2754e89cd392714e09bd3726d4d89ad352694d099d332654c898d312614c097d2f25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d21241,
  0x5009fd3f27d4f89ed3d2794f09dd3b2754e89cd392714e09bd3726d4d89ad352694d099d332654c898d312614c097d2f25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d21241,
  0x5009fd3f27d4f89ed3d2794f09dd3b2754e89cd392714e09bd3726d4d89ad352694d099d332654c898d312614c097d2f25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524948c915222434849052023f,
  0x4fc9f53e27b4f49e53c2774ec9d53a2734e49c53826f4dc9b53626b4d49a5342674cc995322634c49853025f4bc9752e25b4b49652c2574ac9552a2534a49452824f49c9352624b4949252424748c915222434849052023f,
  0x4fc9f53e27b4f29e93c2774ec9d53a2734e49c53826f4dc9b53626b4d49a134a674cc995322634c49853025f4bc9752e25b4b49652c2574ac9552a2524a69452824f49c9352624b4949252424748c915222434849052023f,
  0x4fc9f53e27b4f49e53c2774ec9d53a2734e49c53826f4dc9b53626b4d49a5342674cc995322634c49853025f4bc9752e25b4b49652c2574ac9552a2534a49452824f49c9352624b4949252424748c915222434849052023f,
  0x4fc9f53e27b4f49e53c2774ec9d53a2734e49c53826f4dc9b53626b4d49a5342674cc995322634c49853025f4bc9752e25b4b49652c2574ac9552a2534a49452824f49c9352624b4949252424748c91521a444849052023f,
  0x4fc9f53e27b4f49e53c2774ec9d53a2734e49c53826f4dc9b53626b4d49a5342674cc995322634c49853025f4bc9752e25a4b69652c2574ac9552a2534a49452824f49c9352624b4949252424748c91521a444849052023f,
  0x4fc9f53e27b4f49e53c2774ec9d53a2734e49c537a704dc9b53626b4d49a5342674cc995322634c49853025f4bc9752e25b4b49612ca574ac9552a2534a49452824f49c9352624b4949252424748c915222434849052023f,
  0x4fc9f53e27b4f49e53c2774ec9d53a2734e49c53826e4de9b53626b4d49a5342674cc995322634c49853025f4bc9752e25b4b49652c2574ac9552a2534a49452824f49c9352624b4949252424748c915222434849052023f,
  0x4fc9f53da7c4f49e53c2774ec9d53a2734e49c53826f4dc9b535a694d89a9342674cc995322634c49853025f4bc9752da5c4b49652c2574ac9552a2534a49452824f49c9352624b4949252424748c915222424869052023f,
  0x27e4fa9ed3e27a4f29e13ba764ea9d139a724e29c137a6e4da9b135a6a4d29a133a664ca99131a624c29812f25f4ba96d2e25a4b09592ca574aa95129a524a094527a4e49a93125a4a49292123a4648a91121a424829011fa3e,
  0x27d4fc9f13da7a4f29e13ba764ea9d139a704de9c938a6e4da9b135a6a4d29a133a664ca99131a624c29812fa5e4ba9712d25b4b29612ba554ac95129a524a294127a4e49a93125a4a49292123a4648a91121a424829011fa3e,
  0x4fa9f13da7a4f29e13ba764ea9d139a724e29c137a6e4da9b135a6a4d299d342664ca99131a624c29812fa5e4ba9712da5a4b29612ba564aa95129a524a294127a4e49a93125a4a49292123a4648a91121a424829011fa3e,
  0x4fa9f13da7a4f29e13ba764ea9d139a724e29c137a6e4da9b135a6a4d29a133a664c899531a614c49812fa5e4ba9712da5a4b29612ba564aa95129a524a294127a4e49a93125a4a49292123a4648a91121a424829011fa3e,
  0x4fa9f13da7a4f29e13ba764ea9d139a724e29c137a6e4da9b135a6a4d29a133a664ca99131a624c29812fa5e4ba9712da5a4b29612ba564a895529a524a294127a4e49a93125a4a49092523a4648a91121a424829011fa3d,
  0x4fa9f13da7a4f29e13ba764ea9d139a724e29c137a6e4da9b135a6a4d29a133a664ca99131a624c29812fa5e4ba9712da574b29692c2564aa95129a524a294127a4e49a93125a4a49292123a4648a91121a424809051fa3e,
  0x4fa9f13da7a4f29e13b2774ea9d139a724e29c137a6e4da9b135a6a4d29a133a664ca99131a624c29812fa5e4ba9712da5a4b29612ba564aa95129a524a294127a4e49a93125a4949492123a4648a91121a424829011fa3e,
  0x27d4f89ed3d2794f09dd3b2754e89cd392714e09bd3726d4d89ad352694ce9a1332654c6991312614c097d2f25d4b896d2d2574ac9652c2554a894d292514a093d2724d49892d2524949091d2324548890d212404828fd1f23d,
  0x27d4f89ed3d2794f09dd3b2754e69d1392714e09bd3726c4d69a936a694d099d332654c898d30a624c097d2ea5e4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890d212414808fd1f23d,
  0x4f89ed3d2794f09dd3b2754e89cd392714e09bd3726d4d89ad352694d099d332654c898d30a624be9812f25d4b896d2d2594b095d2b2554a894d292514a093d2724d49892d2524949091d2324548890920a434808fd1f23d]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem g10 : AllRows 205120 0 t10 := move (zs:=c10) g9 (by decide) (by decide +kernel)

private noncomputable def t11 : List Info := [
  ⟨704,248160,(mask 705 - 0x0)⟩,
  ⟨703,248159,(mask 705 - 0x2)⟩,
  ⟨703,248158,(mask 705 - 0x4)⟩,
  ⟨703,248150,(mask 705 - 0x400)⟩,
  ⟨703,248144,(mask 705 - 0x10000)⟩,
  ⟨703,248131,(mask 705 - 0x20000000)⟩,
  ⟨703,248121,(mask 705 - 0x8000000000)⟩,
  ⟨703,248109,(mask 705 - 0x8000000000000)⟩,
  ⟨703,248086,(mask 705 - 0x4000000000000000000)⟩,
  ⟨703,248059,(mask 705 - 0x20000000000000000000000000)⟩,
  ⟨703,248031,(mask 705 - 0x200000000000000000000000000000000)⟩,
  ⟨703,248029,(mask 705 - 0x800000000000000000000000000000000)⟩,
  ⟨703,247995,(mask 705 - 0x200000000000000000000000000000000000000000)⟩,
  ⟨703,247958,(mask 705 - 0x400000000000000000000000000000000000000000000000000)⟩,
  ⟨703,247925,(mask 705 - 0x80000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨703,247879,(mask 705 - 0x20000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨703,247840,(mask 705 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨703,247791,(mask 705 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨703,247767,(mask 705 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨703,247717,(mask 705 - 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨703,247655,(mask 705 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨703,247611,(mask 705 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨703,247577,(mask 705 - 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨703,247516,(mask 705 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨703,247475,0x1ffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff⟩,
  ⟨703,247530,((1 <<< 777) + mask 703 - 0x0)⟩,
  ⟨703,247594,((1 <<< 841) + mask 703 - 0x0)⟩,
  ⟨703,247679,((1 <<< 926) + mask 703 - 0x0)⟩,
  ⟨703,247721,((1 <<< 968) + mask 703 - 0x0)⟩,
  ⟨703,247798,((1 <<< 1045) + mask 703 - 0x0)⟩,
  ⟨703,247861,((1 <<< 1108) + mask 703 - 0x0)⟩,
  ⟨703,247952,((1 <<< 1199) + mask 703 - 0x0)⟩,
  ⟨703,248001,((1 <<< 1248) + mask 703 - 0x0)⟩,
  ⟨703,248099,((1 <<< 1346) + mask 703 - 0x0)⟩,
  ⟨703,248143,((1 <<< 1390) + mask 703 - 0x0)⟩,
  ⟨702,247574,((1 <<< 1523) + mask 702 - 0x0)⟩,
  ⟨702,247620,((1 <<< 1569) + mask 702 - 0x0)⟩,
  ⟨702,247745,((1 <<< 1694) + mask 702 - 0x0)⟩,
  ⟨702,247851,((1 <<< 1800) + mask 702 - 0x0)⟩,
  ⟨702,247909,((1 <<< 1858) + mask 702 - 0x0)⟩,
  ⟨702,248049,((1 <<< 1998) + mask 702 - 0x0)⟩]

private noncomputable def c11 : List ℕ := [
  0x580afd5f2bd578aed5d2b9570add5b2b5568acd592b1560abd572ad558aad552a9550a9d532a5548a8d512a1540a7d4f29d538a6d4d299530a5d4b295528a4d49291520a3d4728d518a2d45289510a1d43285508a0d41281,
  0x580afd5f2bd578aed5d2b9570add5b2b5568acd592b1560abd572ad558aad552a9550a9d532a5548a8d512a1540a7d4f29d538a6d4d299530a5d4b295528a4d49291520a3d4728d518a2d45289510a1d43285508a0d41281,
  0x580afd5f2bd578aed5d2b9570add5b2b5568acd592b1560abd572ad558aad552a9550a9d532a5548a8d512a1540a7d4f29d538a6d4d299530a5d4b295528a4d49291520a3d4728d518a2d45289510a1d43285508a0d41281,
  0x580afd5f2bd578aed5d2b9570add5b2b5568acd592b1560abd572ad558aad552a9550a9d532a5548a8d512a1540a7d4f29d538a6d4d299530a5d4b295528a4d49291520a3d4728d518a2d45289510a1d43285508a0d41281,
  0x580afd5f2bd578aed5d2b9570add5b2b5568acd592b1560abd572ad558aad552a9550a9d532a5548a8d512a1540a7d4f29d538a6d4d299530a5d4b295528a4d49291520a3d4728d518a2d45289510a1d43285508a0d41281,
  0x580afd5f2bd578aed5d2b9570add5b2b5568acd592b1560abd572ad558aad552a9550a9d532a5548a8d512a1540a7d4f29d538a6d4d299530a5d4b295528a4d49291520a3d4728d518a2d45289510a1d43285508a0d41281,
  0x580afd5f2bd578aed5d2b9570add5b2b5568acd592b1560abd572ad558aad552a9550a9d532a5548a8d512a1540a7d4f29d538a6d4d299530a5d4b295528a4d49291520a3d4728d518a2d45289510a1d43285508a0d41281,
  0x580afd5f2bd578aed5d2b9570add5b2b5568acd592b1560abd572ad558aad552a9550a9d532a5548a8d512a1540a7d4f29d538a6d4d299530a5d4b295528a4d49291520a3d4728d518a2d45289510a1d43285508a0d41281,
  0x580afd5f2bd578aed5d2b9570add5b2b5568acd592b1560abd572ad558aad552a9550a9d532a5548a8d512a1540a7d4f29d538a6d4d299530a5d4b295528a4d49291520a3d4728d518a2d45289510a1d43285508a0d41281,
  0x580afd5f2bd578aed5d2b9570add5b2b5568acd592b1560abd572ad558aad552a9550a9d532a5548a8d512a1540a7d4f29d538a6d4d299530a5d4b295528a4d49291520a3d4728d518a2d45289510a1d43285508a0d41281,
  0x580afd5f2bd578aed5d2b9570add5b2b5568acd592b1560abd572ad558aad552a9550a9d532a5548a8d512a1540a7d4f29d538a6d4d299530a5d4b295528a4d49291520a3d4728d518a2d45289510a1d43285508a0d41281,
  0x580afd5f2bd578aed5d2b9570add5b2b5568acd592b1560abd572ad558aad552a9550a9d532a5548a8d512a1540a7d4f29d538a6d4d299530a5d4b295528a4d49291520a3d4728d518a2d45289510a1d43285508a0d41281,
  0x580afd5f2bd578aed5d2b9570add5b2b5568acd592b1560abd572ad558aad552a9550a9d532a5548a8d512a1540a7d4f29d538a6d4d299530a5d4b295528a4d49291520a3d4728d518a2d45289510a1d43285508a0d41281,
  0x580afd5f2bd578aed5d2b9570add5b2b5568acd592b1560abd572ad558aad552a9550a9d532a5548a8d512a1540a7d4f29d538a6d4d299530a5d4b295528a4d49291520a3d4728d518a2d45289510a1d43285508a0d41281,
  0x580afd5f2bd578aed5d2b9570add5b2b5568acd592b1560abd572ad558aad552a9550a9d532a5548a8d512a1540a7d4f29d538a6d4d299530a5d4b295528a4d49291520a3d4728d518a2d45289510a1d43285508a0d41281,
  0x580afd5f2bd578aed5d2b9570add5b2b5568acd592b1560abd572ad558aad552a9550a9d532a5548a8d512a1540a7d4f29d538a6d4d299530a5d4b295528a4d49291520a3d4728d518a2d45289510a1d43285508a0d41281,
  0x580afd5f2bd578aed5d2b9570add5b2b5568acd592b1560abd572ad558aad552a9550a9d532a5548a8d512a1540a7d4f29d538a6d4d299530a5d4b295528a4d49291520a3d4728d518a2d45289510a1d43285508a0d41281,
  0x580afd5f2bd578aed5d2b9570add5b2b5568acd592b1560abd572ad558aad552a9550a9d532a5548a8d512a1540a7d4f29d538a6d4d299530a5d4b295528a4d49291520a3d4728d518a2d45289510a1d43285508a0d41281,
  0x580afd5f2bd578aed5d2b9570add5b2b5568acd592b1560abd572ad558aad552a9550a9d532a5548a8d512a1540a7d4f29d538a6d4d299530a5d4b295528a4d49291520a3d4728d518a2d45289510a1d43285508a0d41281,
  0x580afd5f2bd578aed5d2b9570add5b2b5568acd592b1560abd572ad558aad552a9550a9d532a5548a8d512a1540a7d4f29d538a6d4d299530a5d4b295528a4d49291520a3d4728d518a2d45289510a1d43285508a0d41281,
  0x580afd5f2bd578aed5d2b9570add5b2b5568acd592b1560abd572ad558aad552a9550a9d532a5548a8d512a1540a7d4f29d538a6d4d299530a5d4b295528a4d49291520a3d4728d518a2d45289510a1d43285508a0d41281,
  0x580afd5f2bd578aed5d2b9570add5b2b5568acd592b1560abd572ad558aad552a9550a9d532a5548a8d512a1540a7d4f29d538a6d4d299530a5d4b295528a4d49291520a3d4728d518a2d45289510a1d43285508a0d41281,
  0x580afd5f2bd578aed5d2b9570add5b2b5568acd592b1560abd572ad558aad552a9550a9d532a5548a8d512a1540a7d4f29d538a6d4d299530a5d4b295528a4d49291520a3d4728d518a2d45289510a1d43285508a0d41281,
  0x580afd5f2bd578aed5d2b9570add5b2b5568acd592b1560abd572ad558aad552a9550a9d532a5548a8d512a1540a7d4f29d538a6d4d299530a5d4b295528a4d49291520a3d4728d518a2d45289510a1d43283504a054027f,
  0x580afd5f2bd578aed5d2b9570add5b2b5568acd592b1560abd562ab554aa5542a754ca95522a3544a855029f53ca754e29b534a654c29752ca554a293524a454828f51ca354628b514a254428750ca1542283504a054027f,
  0x57caf55e2bb574ae55c2b756cad55a2b3564ac5582af55cab5562ab554aa5542a754ca95522a3544a855029f53ca754e29b534a654c29752ca554a293524a454828f51ca354628b514a254428750ca1542283504a054027f,
  0x57caf55e2bb574ae55c2b756cad55a2b3564ac5582af55cab5562ab554aa5542a754ca95522a3544a855029f53ca754e29b534a654c29752ca554a293524a454828f51ca354628b514a254428750ca1542283504a054027f,
  0x57caf55e2bb574ae55c2b756cad55a2b3564ac5582af55cab555aac554aa5542a754ca95522a3544a855029f53ca754e29b534a654c29752ca554a292526a454828f51ca354628b514a254428650ea1542283504a054027f,
  0x57caf55e2bb574ae55c2b756cad55a2b3564ac5582af55cab5562ab554aa553aa854ca95522a3544a855029f53ca754da9c534a654c29752ca554a293524a454828f51ca354628b514a254428750ca1542283504a054027f,
  0x57caf55e2bb574ae55c2b756cad55a2b3564ac5582af55cab5562ab552aa9542a754ca95522a3544a855029f53ca754e29b534a654c29752ca554a293524a454828f51ca354628b514a254428750ca1542283504a054027f,
  0x57caf55e2bb574ae55c2b756aad95a2b3564ac5582af55cab5562ab554aa5542a754ca95522a3544a855029e53ea754e29b534a654c29752ca554a293524a454828f51ca354628b514a254428750ca1542283504a054027f,
  0x57caf55dabc574ae55c2b756cad55a2b3564ac5582af55cab5562ab554aa5542a754ca95522a3544a855029f53ca754e29b534a654c29752ca554a293524a454828f51ca354628b514a254428750ca1542283504a054027f,
  0x57caf55e2bb574ae55c2b756cad55a2b3562abd592b055cab5562ab554aa5542a754ca95522a3542a895029f53ca754e29b534a654c29752ca554a293524a454828f51ca354628b514a2144a8750ca1542282506a054027f,
  0x2be57aaf15dab9574ae15bab656aacd5a2b2562ac1572af55aab155aaa552aa153aa654aa9150aa0546a894fa9e53aa714da9a532a614ba9652aa4d4a292522a4147a8e51aa3145a8a512a2143a8650aa1141a81504a013fa7e,
  0x2be57aaf15daba56ead95cab856aad159ab2562ac157aae55aab155aaa552aa153aa6548a9551aa2542a814fa9e53aa714da9a532a614ba9652aa5149a92522a4147a8e51aa3145a8a512a2143a8650aa1141a82502a013fa7e,
  0x578af55daba572ae15bab656aad159ab2562ac157aae55aab155aa9554aa153aa654aa91512a3542a814fa9e53aa714da9a532a614ba9652aa5149a92522a4147a8e51aa3145a8a512a2143a8650aa1141a82502a013fa7e,
  0x57aaf15daba572ae15bab656aad159ab2562ac157aae55aab155aaa552aa153aa654aa9151aa2542a814fa9e53aa714da9a532a614ba9652aa5149a92522a4147a8e518a3545a8a512a2143a86508a1541283502a013fa7e,
  0x57aaf15daba572ae15bab656aad159ab2562ac157aae55aab155aaa552aa153aa654aa9151aa2542a814fa9e53aa714da9a532a614ba9652aa5149a92522a4147a8e51aa3145a8a510a2543a8650aa1141a81504a013fa7e,
  0x57aaf15daba572ae15bab656aacd5a2b2562ac157aae55aab155aaa552aa153aa654aa9151aa2542a814fa9e53aa714da9a532a614ba9652aa5149a92522a4147a8d51ca3145a8a512a2143a8650aa1141a81504a013fa7e,
  0x57aaf15daba572ae15bab656aad159ab2562ac157aae55aab155aaa552aa153aa654aa9151aa2542a814fa9e53aa714da9a532a614ba9552ca5149293522a4147a8e51aa2d4628a512a2143a8650aa1141283502a013fa7e,
  0x2bd578aed5d2b9570add5b2b5568acd592b1560abd572ad558aad54aaa550a9d52aa6548a8d512a1540a7d4f29d538a6d4d298532a5d4b295528a4949a91520a3d4728d516a3145289510a1d43285508a0d412815009fd3f27d]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem g11 : AllRows 248160 0 t11 := move (zs:=c11) g10 (by decide) (by decide +kernel)

private noncomputable def t12 : List Info := [
  ⟨768,295296,(mask 769 - 0x0)⟩,
  ⟨767,295295,(mask 769 - 0x2)⟩,
  ⟨767,295294,(mask 769 - 0x4)⟩,
  ⟨767,295286,(mask 769 - 0x400)⟩,
  ⟨767,295280,(mask 769 - 0x10000)⟩,
  ⟨767,295267,(mask 769 - 0x20000000)⟩,
  ⟨767,295257,(mask 769 - 0x8000000000)⟩,
  ⟨767,295245,(mask 769 - 0x8000000000000)⟩,
  ⟨767,295222,(mask 769 - 0x4000000000000000000)⟩,
  ⟨767,295195,(mask 769 - 0x20000000000000000000000000)⟩,
  ⟨767,295167,(mask 769 - 0x200000000000000000000000000000000)⟩,
  ⟨767,295165,(mask 769 - 0x800000000000000000000000000000000)⟩,
  ⟨767,295131,(mask 769 - 0x200000000000000000000000000000000000000000)⟩,
  ⟨767,295094,(mask 769 - 0x400000000000000000000000000000000000000000000000000)⟩,
  ⟨767,295061,(mask 769 - 0x80000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨767,295015,(mask 769 - 0x20000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨767,294976,(mask 769 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨767,294927,(mask 769 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨767,294903,(mask 769 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨767,294853,(mask 769 - 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨767,294791,(mask 769 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨767,294747,(mask 769 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨767,294713,(mask 769 - 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨767,294652,(mask 769 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨767,294611,(mask 769 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨767,294538,((1 <<< 777) + mask 767 - 0x0)⟩,
  ⟨767,294602,((1 <<< 841) + mask 767 - 0x0)⟩,
  ⟨767,294687,((1 <<< 926) + mask 767 - 0x0)⟩,
  ⟨767,294729,((1 <<< 968) + mask 767 - 0x0)⟩,
  ⟨767,294806,((1 <<< 1045) + mask 767 - 0x0)⟩,
  ⟨767,294869,((1 <<< 1108) + mask 767 - 0x0)⟩,
  ⟨767,294960,((1 <<< 1199) + mask 767 - 0x0)⟩,
  ⟨767,295009,((1 <<< 1248) + mask 767 - 0x0)⟩,
  ⟨767,295107,((1 <<< 1346) + mask 767 - 0x0)⟩,
  ⟨767,295151,((1 <<< 1390) + mask 767 - 0x0)⟩,
  ⟨767,295284,((1 <<< 1523) + mask 767 - 0x0)⟩,
  ⟨766,294564,((1 <<< 1569) + mask 766 - 0x0)⟩,
  ⟨766,294689,((1 <<< 1694) + mask 766 - 0x0)⟩,
  ⟨766,294795,((1 <<< 1800) + mask 766 - 0x0)⟩,
  ⟨766,294854,((1 <<< 1858) + 0x5fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)⟩,
  ⟨766,294993,((1 <<< 1998) + mask 766 - 0x0)⟩]

private noncomputable def c12 : List ℕ := [
  0x600bfd7f2fd5f8bed7d2f95f0bdd7b2f55e8bcd792f15e0bbd772ed5d8bad752e95d0b9d732e55c8b8d712e15c0b7d6f2dd5b8b6d6d2d95b0b5d6b2d55a8b4d692d15a0b3d672cd598b2d652c9590b1d632c5588b0d612c1,
  0x600bfd7f2fd5f8bed7d2f95f0bdd7b2f55e8bcd792f15e0bbd772ed5d8bad752e95d0b9d732e55c8b8d712e15c0b7d6f2dd5b8b6d6d2d95b0b5d6b2d55a8b4d692d15a0b3d672cd598b2d652c9590b1d632c5588b0d612c1,
  0x600bfd7f2fd5f8bed7d2f95f0bdd7b2f55e8bcd792f15e0bbd772ed5d8bad752e95d0b9d732e55c8b8d712e15c0b7d6f2dd5b8b6d6d2d95b0b5d6b2d55a8b4d692d15a0b3d672cd598b2d652c9590b1d632c5588b0d612c1,
  0x600bfd7f2fd5f8bed7d2f95f0bdd7b2f55e8bcd792f15e0bbd772ed5d8bad752e95d0b9d732e55c8b8d712e15c0b7d6f2dd5b8b6d6d2d95b0b5d6b2d55a8b4d692d15a0b3d672cd598b2d652c9590b1d632c5588b0d612c1,
  0x600bfd7f2fd5f8bed7d2f95f0bdd7b2f55e8bcd792f15e0bbd772ed5d8bad752e95d0b9d732e55c8b8d712e15c0b7d6f2dd5b8b6d6d2d95b0b5d6b2d55a8b4d692d15a0b3d672cd598b2d652c9590b1d632c5588b0d612c1,
  0x600bfd7f2fd5f8bed7d2f95f0bdd7b2f55e8bcd792f15e0bbd772ed5d8bad752e95d0b9d732e55c8b8d712e15c0b7d6f2dd5b8b6d6d2d95b0b5d6b2d55a8b4d692d15a0b3d672cd598b2d652c9590b1d632c5588b0d612c1,
  0x600bfd7f2fd5f8bed7d2f95f0bdd7b2f55e8bcd792f15e0bbd772ed5d8bad752e95d0b9d732e55c8b8d712e15c0b7d6f2dd5b8b6d6d2d95b0b5d6b2d55a8b4d692d15a0b3d672cd598b2d652c9590b1d632c5588b0d612c1,
  0x600bfd7f2fd5f8bed7d2f95f0bdd7b2f55e8bcd792f15e0bbd772ed5d8bad752e95d0b9d732e55c8b8d712e15c0b7d6f2dd5b8b6d6d2d95b0b5d6b2d55a8b4d692d15a0b3d672cd598b2d652c9590b1d632c5588b0d612c1,
  0x600bfd7f2fd5f8bed7d2f95f0bdd7b2f55e8bcd792f15e0bbd772ed5d8bad752e95d0b9d732e55c8b8d712e15c0b7d6f2dd5b8b6d6d2d95b0b5d6b2d55a8b4d692d15a0b3d672cd598b2d652c9590b1d632c5588b0d612c1,
  0x600bfd7f2fd5f8bed7d2f95f0bdd7b2f55e8bcd792f15e0bbd772ed5d8bad752e95d0b9d732e55c8b8d712e15c0b7d6f2dd5b8b6d6d2d95b0b5d6b2d55a8b4d692d15a0b3d672cd598b2d652c9590b1d632c5588b0d612c1,
  0x600bfd7f2fd5f8bed7d2f95f0bdd7b2f55e8bcd792f15e0bbd772ed5d8bad752e95d0b9d732e55c8b8d712e15c0b7d6f2dd5b8b6d6d2d95b0b5d6b2d55a8b4d692d15a0b3d672cd598b2d652c9590b1d632c5588b0d612c1,
  0x600bfd7f2fd5f8bed7d2f95f0bdd7b2f55e8bcd792f15e0bbd772ed5d8bad752e95d0b9d732e55c8b8d712e15c0b7d6f2dd5b8b6d6d2d95b0b5d6b2d55a8b4d692d15a0b3d672cd598b2d652c9590b1d632c5588b0d612c1,
  0x600bfd7f2fd5f8bed7d2f95f0bdd7b2f55e8bcd792f15e0bbd772ed5d8bad752e95d0b9d732e55c8b8d712e15c0b7d6f2dd5b8b6d6d2d95b0b5d6b2d55a8b4d692d15a0b3d672cd598b2d652c9590b1d632c5588b0d612c1,
  0x600bfd7f2fd5f8bed7d2f95f0bdd7b2f55e8bcd792f15e0bbd772ed5d8bad752e95d0b9d732e55c8b8d712e15c0b7d6f2dd5b8b6d6d2d95b0b5d6b2d55a8b4d692d15a0b3d672cd598b2d652c9590b1d632c5588b0d612c1,
  0x600bfd7f2fd5f8bed7d2f95f0bdd7b2f55e8bcd792f15e0bbd772ed5d8bad752e95d0b9d732e55c8b8d712e15c0b7d6f2dd5b8b6d6d2d95b0b5d6b2d55a8b4d692d15a0b3d672cd598b2d652c9590b1d632c5588b0d612c1,
  0x600bfd7f2fd5f8bed7d2f95f0bdd7b2f55e8bcd792f15e0bbd772ed5d8bad752e95d0b9d732e55c8b8d712e15c0b7d6f2dd5b8b6d6d2d95b0b5d6b2d55a8b4d692d15a0b3d672cd598b2d652c9590b1d632c5588b0d612c1,
  0x600bfd7f2fd5f8bed7d2f95f0bdd7b2f55e8bcd792f15e0bbd772ed5d8bad752e95d0b9d732e55c8b8d712e15c0b7d6f2dd5b8b6d6d2d95b0b5d6b2d55a8b4d692d15a0b3d672cd598b2d652c9590b1d632c5588b0d612c1,
  0x600bfd7f2fd5f8bed7d2f95f0bdd7b2f55e8bcd792f15e0bbd772ed5d8bad752e95d0b9d732e55c8b8d712e15c0b7d6f2dd5b8b6d6d2d95b0b5d6b2d55a8b4d692d15a0b3d672cd598b2d652c9590b1d632c5588b0d612c1,
  0x600bfd7f2fd5f8bed7d2f95f0bdd7b2f55e8bcd792f15e0bbd772ed5d8bad752e95d0b9d732e55c8b8d712e15c0b7d6f2dd5b8b6d6d2d95b0b5d6b2d55a8b4d692d15a0b3d672cd598b2d652c9590b1d632c5588b0d612c1,
  0x600bfd7f2fd5f8bed7d2f95f0bdd7b2f55e8bcd792f15e0bbd772ed5d8bad752e95d0b9d732e55c8b8d712e15c0b7d6f2dd5b8b6d6d2d95b0b5d6b2d55a8b4d692d15a0b3d672cd598b2d652c9590b1d632c5588b0d612c1,
  0x600bfd7f2fd5f8bed7d2f95f0bdd7b2f55e8bcd792f15e0bbd772ed5d8bad752e95d0b9d732e55c8b8d712e15c0b7d6f2dd5b8b6d6d2d95b0b5d6b2d55a8b4d692d15a0b3d672cd598b2d652c9590b1d632c5588b0d612c1,
  0x600bfd7f2fd5f8bed7d2f95f0bdd7b2f55e8bcd792f15e0bbd772ed5d8bad752e95d0b9d732e55c8b8d712e15c0b7d6f2dd5b8b6d6d2d95b0b5d6b2d55a8b4d692d15a0b3d672cd598b2d652c9590b1d632c5588b0d612c1,
  0x600bfd7f2fd5f8bed7d2f95f0bdd7b2f55e8bcd792f15e0bbd772ed5d8bad752e95d0b9d732e55c8b8d712e15c0b7d6f2dd5b8b6d6d2d95b0b5d6b2d55a8b4d692d15a0b3d672cd598b2d652c9590b1d632c5588b0d612c1,
  0x600bfd7f2fd5f8bed7d2f95f0bdd7b2f55e8bcd792f15e0bbd772ed5d8bad752e95d0b9d732e55c8b8d712e15c0b7d6f2dd5b8b6d6d2d95b0b5d6b2d55a8b4d692d15a0b3d672cd598b2d652c9590b1d632c5588b0d612c1,
  0x600bfd7f2fd5f8bed7d2f95f0bdd7b2f55e8bcd792f15e0bbd772ed5d8bad752e95d0b9d732e55c8b8d712e15c0b7d6f2dd5b8b6d6d2d95b0b5d6b2d55a8b4d692d15a0b3d672cd598b2d652c9590b1d632c5588b0d612c1,
  0x5fcbf57e2fb5f4be57c2f75ecbd57a2f35e4bc5782ef5dcbb5762eb5d4ba5742e75ccb95722e35c4b85702df5bcb756e2db5b4b656c2d75acb556a2d35a4b45682cf59cb35662cb594b25642c758ab19622c3584b05602bf,
  0x5fcbf57e2fb5f4be57c2f75ecbd57a2f35e4bc5782ef5dcbb5762eb5d4ba5742e75cab99722e35c4b85702df5bcb756e2db5b4b656c2d75acb556a2d35a4b45682cf59cb35662cb594b25642c758cb15622c3584b05602bf,
  0x5fcbf57e2fb5f4be57c2f75ecbd57a2f35e2bc9782ef5dcbb5762eb5d4ba5742e75ccb95722e35c4b8170adf5bcb756e2db5b4b656c2d75acb556a2d35a4b45682cf59cb35662ca596b25642c758cb15622c3584b05602bf,
  0x5fcbf57e2fb5f4be57c2f75eabd97a2f35e4bc5782ef5dcbb5762eb5d4ba5742e75ccb95722e35c4b856fae05bcb756e2db5b4b656c2d75acb556a2d35a4b45682cf59cb35662cb594b25642c758cb15622c3584b0160abf,
  0x5fcbf57e2fb5f4be57c2f75ecbd57a2f35e4bc5782ef5dcbb5762eb5d4ba5742e75ccb95722e35c4b85702df5bcb756e2db5b4b656c2d75acb556a2d35a4b45682cf59cb35662cb594b25642c758cb15622c3584b05602bf,
  0x5fcbf57e2fb5f4be57c2f75ecbd57a2f35e4bc5782ef5dabb9762eb5d4ba5742e75ccb95722e35c2b89702df5bcb756e2db5b4b656c2d75acb556a2d35a4b45682cf59cb35662cb594b25642c758cb15622c3584b05602bf,
  0x5fcbf57e2fb5f4be57c2f65eebd57a2f35e4bc5782ef5dcbb5762eb5d4ba5742e75ccb95722e35c4b85702df5bcb756e2db5b4b656c2d75acb556a2d35a4b45682cf59cb35662cb594b25642c758cb15622c3584b05602bf,
  0x5fcbf57dafc5f4be57c2f75ecbd57a2f35e4bc5782ef5dcbb5762eb5d4ba5742e75ccb9172ae35c4b85702df5bcb756e2db5b4b656c2d75acb556a2d35a4b45682cf59cb35662cb594b25642c758cb15622c3582b09602bf,
  0x5fcbf57e2fb5f4be57c2f75ecbd57a2f25e6bc5782ef5dcbb5762eb5d4ba5742e75ccb95722e25c0b8d70adf5bcb756e2db5b4b656c2d75acb556a2d25a6b45682cf59cb35662cb594b25642c758cb15622c3584b05602bf,
  0x5fcbf57e2fb5f4be17b2f95eebd57a2f35e4bc5782ef5dcbb5762eb5d4ba174ae75ccb95722e35c4b85702df5bcb756e2db5b4b656c2d75acb556a2d35a4b4567ad059cb35662cb592b29642c758cb1162ac3584b05602bf,
  0x2fd5fcbf17d2f85f6be57baf65eabd179af25e2bc177aee5dabb175ae95d4ba173ae65cab9171ae25c2b816f2df5bab716dada5b2b616bad65aab5169ad25a2b4167ace59ab3165aca592b2163ac658ab1161ac2582b015fabe,
  0x5fabf17dafa5f2be17baf65eabd179af25e2bc177aee5dabb175aea5d2ba173ae65cab9171ae25c2b816fade5bab716dada5b2b5d6c2d65aab5169ad25a2b4167ace59ab3165aca592b2163ac658ab1161ac2580b055fabe,
  0x5fabf17dafa5f2be17baf55ecbd179af25e2bc177aee5dabb175aea5d2ba173ae65cab9171ae25c2b816fade5bab6d6e2da5b2b616bad55acb5169ad25a2b4167ace59ab3165aca592b2163ac658ab1161ac2582b015fabe,
  0x5fabf17dafa5f2be17baf65eabd1792f35e2bc177aee5dabb175aea5d2ba173ae65cab9171ae25c2b816fade5bab716dad95b4b616bad65aab5169ad15a4b4167ace59ab3165aca592b2163ac658ab1161ac2582b015fabe,
  0x5fcbf17dafa5f2be17baf65eabd179af25e2bc1762ee5debb575aea5d2ba173ae65cab9171ae25c2b816fade5bab716dada5b2b616bad65a8b5569ad25a2b4167ace59ab3165aca592b1d642c658ab1161ac2582b015fabe,
  0x5fabf17dafa5f2be17baf65eabd179af25e2bc177aed5dcbb175aea5d2ba173ae65cab9171ae25c2b816fade5bab716dada5b2b616bad65aab5169ad25a2b3d682ce59ab3165aca592b2163ac658ab0d622c2582b015fabe]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem g12 : AllRows 295296 0 t12 := move (zs:=c12) g11 (by decide) (by decide +kernel)

private noncomputable def t13 : List Info := [
  ⟨832,346528,(mask 833 - 0x0)⟩,
  ⟨831,346527,(mask 833 - 0x2)⟩,
  ⟨831,346526,(mask 833 - 0x4)⟩,
  ⟨831,346518,(mask 833 - 0x400)⟩,
  ⟨831,346512,(mask 833 - 0x10000)⟩,
  ⟨831,346499,(mask 833 - 0x20000000)⟩,
  ⟨831,346489,(mask 833 - 0x8000000000)⟩,
  ⟨831,346477,(mask 833 - 0x8000000000000)⟩,
  ⟨831,346454,(mask 833 - 0x4000000000000000000)⟩,
  ⟨831,346427,(mask 833 - 0x20000000000000000000000000)⟩,
  ⟨831,346399,(mask 833 - 0x200000000000000000000000000000000)⟩,
  ⟨831,346397,(mask 833 - 0x800000000000000000000000000000000)⟩,
  ⟨831,346363,(mask 833 - 0x200000000000000000000000000000000000000000)⟩,
  ⟨831,346326,(mask 833 - 0x400000000000000000000000000000000000000000000000000)⟩,
  ⟨831,346293,(mask 833 - 0x80000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨831,346247,(mask 833 - 0x20000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨831,346208,(mask 833 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨831,346159,(mask 833 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨831,346135,(mask 833 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨831,346085,(mask 833 - 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨831,346023,(mask 833 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨831,345979,(mask 833 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨831,345945,(mask 833 - 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨831,345884,(mask 833 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨831,345843,(mask 833 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨831,345752,(mask 833 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨831,345706,((1 <<< 841) + mask 831 - 0x0)⟩,
  ⟨831,345791,((1 <<< 926) + mask 831 - 0x0)⟩,
  ⟨831,345833,((1 <<< 968) + mask 831 - 0x0)⟩,
  ⟨831,345910,((1 <<< 1045) + mask 831 - 0x0)⟩,
  ⟨831,345973,((1 <<< 1108) + mask 831 - 0x0)⟩,
  ⟨831,346064,((1 <<< 1199) + mask 831 - 0x0)⟩,
  ⟨831,346113,((1 <<< 1248) + mask 831 - 0x0)⟩,
  ⟨831,346211,((1 <<< 1346) + mask 831 - 0x0)⟩,
  ⟨831,346255,((1 <<< 1390) + mask 831 - 0x0)⟩,
  ⟨831,346388,((1 <<< 1523) + mask 831 - 0x0)⟩,
  ⟨831,346434,((1 <<< 1569) + mask 831 - 0x0)⟩,
  ⟨830,345729,((1 <<< 1694) + mask 830 - 0x0)⟩,
  ⟨830,345835,((1 <<< 1800) + mask 830 - 0x0)⟩,
  ⟨830,345893,((1 <<< 1858) + mask 830 - 0x0)⟩,
  ⟨830,346033,((1 <<< 1998) + mask 830 - 0x0)⟩]

private noncomputable def c13 : List ℕ := [
  0x680cfd9f33d678ced9d339670cdd9b335668ccd99331660cbd9732d658cad95329650c9d93325648c8d91321640c7d8f31d638c6d8d319630c5d8b315628c4d89311620c3d8730d618c2d85309610c1d83305608c0d81301,
  0x680cfd9f33d678ced9d339670cdd9b335668ccd99331660cbd9732d658cad95329650c9d93325648c8d91321640c7d8f31d638c6d8d319630c5d8b315628c4d89311620c3d8730d618c2d85309610c1d83305608c0d81301,
  0x680cfd9f33d678ced9d339670cdd9b335668ccd99331660cbd9732d658cad95329650c9d93325648c8d91321640c7d8f31d638c6d8d319630c5d8b315628c4d89311620c3d8730d618c2d85309610c1d83305608c0d81301,
  0x680cfd9f33d678ced9d339670cdd9b335668ccd99331660cbd9732d658cad95329650c9d93325648c8d91321640c7d8f31d638c6d8d319630c5d8b315628c4d89311620c3d8730d618c2d85309610c1d83305608c0d81301,
  0x680cfd9f33d678ced9d339670cdd9b335668ccd99331660cbd9732d658cad95329650c9d93325648c8d91321640c7d8f31d638c6d8d319630c5d8b315628c4d89311620c3d8730d618c2d85309610c1d83305608c0d81301,
  0x680cfd9f33d678ced9d339670cdd9b335668ccd99331660cbd9732d658cad95329650c9d93325648c8d91321640c7d8f31d638c6d8d319630c5d8b315628c4d89311620c3d8730d618c2d85309610c1d83305608c0d81301,
  0x680cfd9f33d678ced9d339670cdd9b335668ccd99331660cbd9732d658cad95329650c9d93325648c8d91321640c7d8f31d638c6d8d319630c5d8b315628c4d89311620c3d8730d618c2d85309610c1d83305608c0d81301,
  0x680cfd9f33d678ced9d339670cdd9b335668ccd99331660cbd9732d658cad95329650c9d93325648c8d91321640c7d8f31d638c6d8d319630c5d8b315628c4d89311620c3d8730d618c2d85309610c1d83305608c0d81301,
  0x680cfd9f33d678ced9d339670cdd9b335668ccd99331660cbd9732d658cad95329650c9d93325648c8d91321640c7d8f31d638c6d8d319630c5d8b315628c4d89311620c3d8730d618c2d85309610c1d83305608c0d81301,
  0x680cfd9f33d678ced9d339670cdd9b335668ccd99331660cbd9732d658cad95329650c9d93325648c8d91321640c7d8f31d638c6d8d319630c5d8b315628c4d89311620c3d8730d618c2d85309610c1d83305608c0d81301,
  0x680cfd9f33d678ced9d339670cdd9b335668ccd99331660cbd9732d658cad95329650c9d93325648c8d91321640c7d8f31d638c6d8d319630c5d8b315628c4d89311620c3d8730d618c2d85309610c1d83305608c0d81301,
  0x680cfd9f33d678ced9d339670cdd9b335668ccd99331660cbd9732d658cad95329650c9d93325648c8d91321640c7d8f31d638c6d8d319630c5d8b315628c4d89311620c3d8730d618c2d85309610c1d83305608c0d81301,
  0x680cfd9f33d678ced9d339670cdd9b335668ccd99331660cbd9732d658cad95329650c9d93325648c8d91321640c7d8f31d638c6d8d319630c5d8b315628c4d89311620c3d8730d618c2d85309610c1d83305608c0d81301,
  0x680cfd9f33d678ced9d339670cdd9b335668ccd99331660cbd9732d658cad95329650c9d93325648c8d91321640c7d8f31d638c6d8d319630c5d8b315628c4d89311620c3d8730d618c2d85309610c1d83305608c0d81301,
  0x680cfd9f33d678ced9d339670cdd9b335668ccd99331660cbd9732d658cad95329650c9d93325648c8d91321640c7d8f31d638c6d8d319630c5d8b315628c4d89311620c3d8730d618c2d85309610c1d83305608c0d81301,
  0x680cfd9f33d678ced9d339670cdd9b335668ccd99331660cbd9732d658cad95329650c9d93325648c8d91321640c7d8f31d638c6d8d319630c5d8b315628c4d89311620c3d8730d618c2d85309610c1d83305608c0d81301,
  0x680cfd9f33d678ced9d339670cdd9b335668ccd99331660cbd9732d658cad95329650c9d93325648c8d91321640c7d8f31d638c6d8d319630c5d8b315628c4d89311620c3d8730d618c2d85309610c1d83305608c0d81301,
  0x680cfd9f33d678ced9d339670cdd9b335668ccd99331660cbd9732d658cad95329650c9d93325648c8d91321640c7d8f31d638c6d8d319630c5d8b315628c4d89311620c3d8730d618c2d85309610c1d83305608c0d81301,
  0x680cfd9f33d678ced9d339670cdd9b335668ccd99331660cbd9732d658cad95329650c9d93325648c8d91321640c7d8f31d638c6d8d319630c5d8b315628c4d89311620c3d8730d618c2d85309610c1d83305608c0d81301,
  0x680cfd9f33d678ced9d339670cdd9b335668ccd99331660cbd9732d658cad95329650c9d93325648c8d91321640c7d8f31d638c6d8d319630c5d8b315628c4d89311620c3d8730d618c2d85309610c1d83305608c0d81301,
  0x680cfd9f33d678ced9d339670cdd9b335668ccd99331660cbd9732d658cad95329650c9d93325648c8d91321640c7d8f31d638c6d8d319630c5d8b315628c4d89311620c3d8730d618c2d85309610c1d83305608c0d81301,
  0x680cfd9f33d678ced9d339670cdd9b335668ccd99331660cbd9732d658cad95329650c9d93325648c8d91321640c7d8f31d638c6d8d319630c5d8b315628c4d89311620c3d8730d618c2d85309610c1d83305608c0d81301,
  0x680cfd9f33d678ced9d339670cdd9b335668ccd99331660cbd9732d658cad95329650c9d93325648c8d91321640c7d8f31d638c6d8d319630c5d8b315628c4d89311620c3d8730d618c2d85309610c1d83305608c0d81301,
  0x680cfd9f33d678ced9d339670cdd9b335668ccd99331660cbd9732d658cad95329650c9d93325648c8d91321640c7d8f31d638c6d8d319630c5d8b315628c4d89311620c3d8730d618c2d85309610c1d83305608c0d81301,
  0x680cfd9f33d678ced9d339670cdd9b335668ccd99331660cbd9732d658cad95329650c9d93325648c8d91321640c7d8f31d638c6d8d319630c5d8b315628c4d89311620c3d8730d618c2d85309610c1d83305608c0d81301,
  0x680cfd9f33d678ced9d339670cdd9b335668ccd99331660cbd9732d658cad95329650c9d93325648c8d91321640c7d8f31d638c6d8d319630c5d8b315628c4d89311620c3d8730d618c2d8530760cc1582303604c05802ff,
  0x67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca593b2864cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05802ff,
  0x67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9192b23644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05802ff,
  0x67ccf59e33b672ce99c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430660ec1582303604c05802ff,
  0x67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05802ff,
  0x67ccf59db3c674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764ac9992323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430660ec1582303604c05802ff,
  0x67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05802ff,
  0x67ccf59e33b674ce59c33766ccd599b34664cc59832f65ccb59632b654ca593b2864cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05802ff,
  0x67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb196b2b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762ac598a313624c458830f61cc358630b614c258430760cc1582303604c05802ff,
  0x67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb595b2c654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c2184b0760cc1582303604c05802ff,
  0x67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63ac798e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c0180aff,
  0x33e67acf19db3a672ce19bb36668cd599b32662cc197b2e65acb195b2a652ca193b2664ac9191b22642c818fb1e63ac718db1a632c5d8c316628c5589b1161ec498830e61ac3185b0a612c2183b0660ac1181b02602c017fafe,
  0x67acf19db3a672ce19bb3666acd199b32662cc197b2e65acb195b2a652ca193b2664ac9191b22642c818fb1e63ac718db1a632c5d8c31662ac5189b12622c4187b0e61ac3185b0a612c2183b0660ac1181b02602bfd802fe,
  0x67acf19db3a672ce19bb3666acd199b32662cc197b2e65acb195b2a652ca193b2664ac9191b22642c818fb1e63ac718db1a632c618bb1662ac5189b12622c4187b0d61cc3185b0a612c2183b0660ac1181b02602c017fafe,
  0x67acf19db3a672ce19bb3666acd199b32662cc197b2c65acb995b2a652ca193b2664ac9191b22642c818fb1e63ac718db1a632c618bb1662ac5189b12622c4187b0e61ac3185b0a612c2183b0660ac1181b02602c017fafd,
  0x67acf19db3a672ce19bb3666acd199b32662cc197b2e65acb195b2a652ca193b2664ac9191b22642c818f31f63ac6d8e31a632c618bb1662ac4d8a312622c4187b0e61ac3185b0a612c2183b0660ac1181b02602c017fafe]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem g13 : AllRows 346528 0 t13 := move (zs:=c13) g12 (by decide) (by decide +kernel)

private noncomputable def t14 : List Info := [
  ⟨896,401856,(mask 897 - 0x0)⟩,
  ⟨895,401855,(mask 897 - 0x2)⟩,
  ⟨895,401854,(mask 897 - 0x4)⟩,
  ⟨895,401846,(mask 897 - 0x400)⟩,
  ⟨895,401840,(mask 897 - 0x10000)⟩,
  ⟨895,401827,(mask 897 - 0x20000000)⟩,
  ⟨895,401817,(mask 897 - 0x8000000000)⟩,
  ⟨895,401805,(mask 897 - 0x8000000000000)⟩,
  ⟨895,401782,(mask 897 - 0x4000000000000000000)⟩,
  ⟨895,401755,(mask 897 - 0x20000000000000000000000000)⟩,
  ⟨895,401727,(mask 897 - 0x200000000000000000000000000000000)⟩,
  ⟨895,401725,(mask 897 - 0x800000000000000000000000000000000)⟩,
  ⟨895,401691,(mask 897 - 0x200000000000000000000000000000000000000000)⟩,
  ⟨895,401654,(mask 897 - 0x400000000000000000000000000000000000000000000000000)⟩,
  ⟨895,401621,(mask 897 - 0x80000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨895,401575,(mask 897 - 0x20000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨895,401536,(mask 897 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨895,401487,(mask 897 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨895,401463,(mask 897 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨895,401413,(mask 897 - 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨895,401351,(mask 897 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨895,401307,(mask 897 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨895,401273,(mask 897 - 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨895,401212,(mask 897 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨895,401171,(mask 897 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨895,401080,(mask 897 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨895,401016,(mask 897 - 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨895,400991,((1 <<< 926) + mask 895 - 0x0)⟩,
  ⟨895,401033,((1 <<< 968) + mask 895 - 0x0)⟩,
  ⟨895,401110,((1 <<< 1045) + mask 895 - 0x0)⟩,
  ⟨895,401173,((1 <<< 1108) + mask 895 - 0x0)⟩,
  ⟨895,401264,((1 <<< 1199) + mask 895 - 0x0)⟩,
  ⟨895,401313,((1 <<< 1248) + mask 895 - 0x0)⟩,
  ⟨895,401411,((1 <<< 1346) + mask 895 - 0x0)⟩,
  ⟨895,401455,((1 <<< 1390) + mask 895 - 0x0)⟩,
  ⟨895,401588,((1 <<< 1523) + mask 895 - 0x0)⟩,
  ⟨895,401634,((1 <<< 1569) + mask 895 - 0x0)⟩,
  ⟨895,401759,((1 <<< 1694) + mask 895 - 0x0)⟩,
  ⟨894,400971,((1 <<< 1800) + mask 894 - 0x0)⟩,
  ⟨894,401029,((1 <<< 1858) + mask 894 - 0x0)⟩,
  ⟨894,401169,((1 <<< 1998) + mask 894 - 0x0)⟩]

private noncomputable def c14 : List ℕ := [
  0x700dfdbf37d6f8dedbd3796f0dddbb3756e8dcdb93716e0dbdb736d6d8dadb53696d0d9db33656c8d8db13616c0d7daf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341,
  0x700dfdbf37d6f8dedbd3796f0dddbb3756e8dcdb93716e0dbdb736d6d8dadb53696d0d9db33656c8d8db13616c0d7daf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341,
  0x700dfdbf37d6f8dedbd3796f0dddbb3756e8dcdb93716e0dbdb736d6d8dadb53696d0d9db33656c8d8db13616c0d7daf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341,
  0x700dfdbf37d6f8dedbd3796f0dddbb3756e8dcdb93716e0dbdb736d6d8dadb53696d0d9db33656c8d8db13616c0d7daf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341,
  0x700dfdbf37d6f8dedbd3796f0dddbb3756e8dcdb93716e0dbdb736d6d8dadb53696d0d9db33656c8d8db13616c0d7daf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341,
  0x700dfdbf37d6f8dedbd3796f0dddbb3756e8dcdb93716e0dbdb736d6d8dadb53696d0d9db33656c8d8db13616c0d7daf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341,
  0x700dfdbf37d6f8dedbd3796f0dddbb3756e8dcdb93716e0dbdb736d6d8dadb53696d0d9db33656c8d8db13616c0d7daf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341,
  0x700dfdbf37d6f8dedbd3796f0dddbb3756e8dcdb93716e0dbdb736d6d8dadb53696d0d9db33656c8d8db13616c0d7daf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341,
  0x700dfdbf37d6f8dedbd3796f0dddbb3756e8dcdb93716e0dbdb736d6d8dadb53696d0d9db33656c8d8db13616c0d7daf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341,
  0x700dfdbf37d6f8dedbd3796f0dddbb3756e8dcdb93716e0dbdb736d6d8dadb53696d0d9db33656c8d8db13616c0d7daf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341,
  0x700dfdbf37d6f8dedbd3796f0dddbb3756e8dcdb93716e0dbdb736d6d8dadb53696d0d9db33656c8d8db13616c0d7daf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341,
  0x700dfdbf37d6f8dedbd3796f0dddbb3756e8dcdb93716e0dbdb736d6d8dadb53696d0d9db33656c8d8db13616c0d7daf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341,
  0x700dfdbf37d6f8dedbd3796f0dddbb3756e8dcdb93716e0dbdb736d6d8dadb53696d0d9db33656c8d8db13616c0d7daf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341,
  0x700dfdbf37d6f8dedbd3796f0dddbb3756e8dcdb93716e0dbdb736d6d8dadb53696d0d9db33656c8d8db13616c0d7daf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341,
  0x700dfdbf37d6f8dedbd3796f0dddbb3756e8dcdb93716e0dbdb736d6d8dadb53696d0d9db33656c8d8db13616c0d7daf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341,
  0x700dfdbf37d6f8dedbd3796f0dddbb3756e8dcdb93716e0dbdb736d6d8dadb53696d0d9db33656c8d8db13616c0d7daf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341,
  0x700dfdbf37d6f8dedbd3796f0dddbb3756e8dcdb93716e0dbdb736d6d8dadb53696d0d9db33656c8d8db13616c0d7daf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341,
  0x700dfdbf37d6f8dedbd3796f0dddbb3756e8dcdb93716e0dbdb736d6d8dadb53696d0d9db33656c8d8db13616c0d7daf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341,
  0x700dfdbf37d6f8dedbd3796f0dddbb3756e8dcdb93716e0dbdb736d6d8dadb53696d0d9db33656c8d8db13616c0d7daf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341,
  0x700dfdbf37d6f8dedbd3796f0dddbb3756e8dcdb93716e0dbdb736d6d8dadb53696d0d9db33656c8d8db13616c0d7daf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341,
  0x700dfdbf37d6f8dedbd3796f0dddbb3756e8dcdb93716e0dbdb736d6d8dadb53696d0d9db33656c8d8db13616c0d7daf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341,
  0x700dfdbf37d6f8dedbd3796f0dddbb3756e8dcdb93716e0dbdb736d6d8dadb53696d0d9db33656c8d8db13616c0d7daf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341,
  0x700dfdbf37d6f8dedbd3796f0dddbb3756e8dcdb93716e0dbdb736d6d8dadb53696d0d9db33656c8d8db13616c0d7daf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341,
  0x700dfdbf37d6f8dedbd3796f0dddbb3756e8dcdb93716e0dbdb736d6d8dadb53696d0d9db33656c8d8db13616c0d7daf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341,
  0x700dfdbf37d6f8dedbd3796f0dddbb3756e8dcdb93716e0dbdb736d6d8dadb53696d0d9db33656c8d8db13616c0d7daf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341,
  0x700dfdbf37d6f8dedbd3796f0dddbb3756e8dcdb93716e0dbdb736d6d8dadb53696d0d9db33656c8d8db13616c0d7daf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da5349690d1da3345688d0da1341,
  0x700dfdbf37d6f8dedbd3796f0dddbb3756e8dcdb93716e0dbdb736d6d8dadb53696d0d9db33656c8d8db13616c0d7daf35d6b8d6dad3596b0d5dab3556a8d4da93516a0d3da734d698d2da534768cd15a2343684d05a033f,
  0x6fcdf5be37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f,
  0x6fcdf5be37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f,
  0x6fcdf5be37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a5b4c694d25a434768cd15a2343684d05a033f,
  0x6fcdf5be37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd31a6b4b694d25a434768cd15a2343684d05a033f,
  0x6fcdf5be37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f,
  0x6fcdf5be37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b5b6c6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd31a6b4b694d25a434768cd15a2343684d05a033f,
  0x6fadf9be37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd91b2b636c4d85b035f6bcd75ae35b6b4d61acb576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f,
  0x6fcdf5be37a6f6de5bc3776ecdd5ba3736e4dc5b836e6dedb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2342686d05a033f,
  0x6fcdf5be37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bad79ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f,
  0x6fcdf5be37b6f4de5bc3776ecdd1bab736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343684d05a033f,
  0x37e6fadf1bdb7a6f2de1bbb766eadd1b9b726e2dc1b7b6e6dadb1b5b6a6d2d9db43666cad91b1b616c4d81afb5e6b8d75adb5a6b2d61abb566aad51a9b5269ed39a8b5069ad31a5b4a692d21a3b4668ad11a1b42682d019fb3e,
  0x6fadf1bdb7a6f2de1bbb766eadd1b9b726e2dc1b736f6dadb1b5b696d4da1b3b666cad91b1b626c2d81afb5e6bad71adb5a6b2d61abb566aad51a9b526a2d41a7b4e69ad31a5b4a692d21a3b4668ad11a1b42682cfda033e,
  0x6fadf1bdb796f4de1bbb766eadd1b9b726e2dc1b7b6e6d8db5b5b6a6d2da1b3b666cad91b1b626c2d81afb5e6bad71adb5a6b2d61abb566aad51a9b526a2d41a7b4e69ad31a5b4a692d21a3b4668ad11a1b42680d059fb3e,
  0x6fadf1bdb796f4de1bbb766eadd1b9b726e2dc1b7b6e6dadb1b5b6a6d2da1b3b666cad91b1b626c2d81afb5e6bad71adb5a6b2d61abb566aad51a9b526a2d3da834e69ad31a5b4a692d21a3b4668ad11a1b42682d019fb3e]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem g14 : AllRows 401856 0 t14 := move (zs:=c14) g13 (by decide) (by decide +kernel)

private noncomputable def t15 : List Info := [
  ⟨960,461280,(mask 961 - 0x0)⟩,
  ⟨959,461279,(mask 961 - 0x2)⟩,
  ⟨959,461278,(mask 961 - 0x4)⟩,
  ⟨959,461270,(mask 961 - 0x400)⟩,
  ⟨959,461264,(mask 961 - 0x10000)⟩,
  ⟨959,461251,(mask 961 - 0x20000000)⟩,
  ⟨959,461241,(mask 961 - 0x8000000000)⟩,
  ⟨959,461229,(mask 961 - 0x8000000000000)⟩,
  ⟨959,461206,(mask 961 - 0x4000000000000000000)⟩,
  ⟨959,461179,(mask 961 - 0x20000000000000000000000000)⟩,
  ⟨959,461151,(mask 961 - 0x200000000000000000000000000000000)⟩,
  ⟨959,461149,(mask 961 - 0x800000000000000000000000000000000)⟩,
  ⟨959,461115,(mask 961 - 0x200000000000000000000000000000000000000000)⟩,
  ⟨959,461078,(mask 961 - 0x400000000000000000000000000000000000000000000000000)⟩,
  ⟨959,461045,(mask 961 - 0x80000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨959,460999,(mask 961 - 0x20000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨959,460960,(mask 961 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨959,460911,(mask 961 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨959,460887,(mask 961 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨959,460837,(mask 961 - 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨959,460775,(mask 961 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨959,460731,(mask 961 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨959,460697,(mask 961 - 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨959,460636,(mask 961 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨959,460595,(mask 961 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨959,460504,(mask 961 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨959,460440,(mask 961 - 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨959,460355,0x1ffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff⟩,
  ⟨959,460329,((1 <<< 968) + mask 959 - 0x0)⟩,
  ⟨959,460406,((1 <<< 1045) + mask 959 - 0x0)⟩,
  ⟨959,460469,((1 <<< 1108) + mask 959 - 0x0)⟩,
  ⟨959,460560,((1 <<< 1199) + mask 959 - 0x0)⟩,
  ⟨959,460609,((1 <<< 1248) + mask 959 - 0x0)⟩,
  ⟨959,460707,((1 <<< 1346) + mask 959 - 0x0)⟩,
  ⟨959,460751,((1 <<< 1390) + mask 959 - 0x0)⟩,
  ⟨959,460884,((1 <<< 1523) + mask 959 - 0x0)⟩,
  ⟨959,460930,((1 <<< 1569) + mask 959 - 0x0)⟩,
  ⟨959,461055,((1 <<< 1694) + mask 959 - 0x0)⟩,
  ⟨959,461161,((1 <<< 1800) + mask 959 - 0x0)⟩,
  ⟨959,461219,((1 <<< 1858) + mask 959 - 0x0)⟩,
  ⟨958,460401,((1 <<< 1998) + mask 958 - 0x0)⟩]

private noncomputable def c15 : List ℕ := [
  0x780efddf3bd778eeddd3b9770edddb3b5768ecdd93b1760ebdd73ad758eadd53a9750e9dd33a5748e8dd13a1740e7dcf39d738e6dcd399730e5dcb395728e4dc9391720e3dc738d718e2dc5389710e1dc3385708e0dc1381,
  0x780efddf3bd778eeddd3b9770edddb3b5768ecdd93b1760ebdd73ad758eadd53a9750e9dd33a5748e8dd13a1740e7dcf39d738e6dcd399730e5dcb395728e4dc9391720e3dc738d718e2dc5389710e1dc3385708e0dc1381,
  0x780efddf3bd778eeddd3b9770edddb3b5768ecdd93b1760ebdd73ad758eadd53a9750e9dd33a5748e8dd13a1740e7dcf39d738e6dcd399730e5dcb395728e4dc9391720e3dc738d718e2dc5389710e1dc3385708e0dc1381,
  0x780efddf3bd778eeddd3b9770edddb3b5768ecdd93b1760ebdd73ad758eadd53a9750e9dd33a5748e8dd13a1740e7dcf39d738e6dcd399730e5dcb395728e4dc9391720e3dc738d718e2dc5389710e1dc3385708e0dc1381,
  0x780efddf3bd778eeddd3b9770edddb3b5768ecdd93b1760ebdd73ad758eadd53a9750e9dd33a5748e8dd13a1740e7dcf39d738e6dcd399730e5dcb395728e4dc9391720e3dc738d718e2dc5389710e1dc3385708e0dc1381,
  0x780efddf3bd778eeddd3b9770edddb3b5768ecdd93b1760ebdd73ad758eadd53a9750e9dd33a5748e8dd13a1740e7dcf39d738e6dcd399730e5dcb395728e4dc9391720e3dc738d718e2dc5389710e1dc3385708e0dc1381,
  0x780efddf3bd778eeddd3b9770edddb3b5768ecdd93b1760ebdd73ad758eadd53a9750e9dd33a5748e8dd13a1740e7dcf39d738e6dcd399730e5dcb395728e4dc9391720e3dc738d718e2dc5389710e1dc3385708e0dc1381,
  0x780efddf3bd778eeddd3b9770edddb3b5768ecdd93b1760ebdd73ad758eadd53a9750e9dd33a5748e8dd13a1740e7dcf39d738e6dcd399730e5dcb395728e4dc9391720e3dc738d718e2dc5389710e1dc3385708e0dc1381,
  0x780efddf3bd778eeddd3b9770edddb3b5768ecdd93b1760ebdd73ad758eadd53a9750e9dd33a5748e8dd13a1740e7dcf39d738e6dcd399730e5dcb395728e4dc9391720e3dc738d718e2dc5389710e1dc3385708e0dc1381,
  0x780efddf3bd778eeddd3b9770edddb3b5768ecdd93b1760ebdd73ad758eadd53a9750e9dd33a5748e8dd13a1740e7dcf39d738e6dcd399730e5dcb395728e4dc9391720e3dc738d718e2dc5389710e1dc3385708e0dc1381,
  0x780efddf3bd778eeddd3b9770edddb3b5768ecdd93b1760ebdd73ad758eadd53a9750e9dd33a5748e8dd13a1740e7dcf39d738e6dcd399730e5dcb395728e4dc9391720e3dc738d718e2dc5389710e1dc3385708e0dc1381,
  0x780efddf3bd778eeddd3b9770edddb3b5768ecdd93b1760ebdd73ad758eadd53a9750e9dd33a5748e8dd13a1740e7dcf39d738e6dcd399730e5dcb395728e4dc9391720e3dc738d718e2dc5389710e1dc3385708e0dc1381,
  0x780efddf3bd778eeddd3b9770edddb3b5768ecdd93b1760ebdd73ad758eadd53a9750e9dd33a5748e8dd13a1740e7dcf39d738e6dcd399730e5dcb395728e4dc9391720e3dc738d718e2dc5389710e1dc3385708e0dc1381,
  0x780efddf3bd778eeddd3b9770edddb3b5768ecdd93b1760ebdd73ad758eadd53a9750e9dd33a5748e8dd13a1740e7dcf39d738e6dcd399730e5dcb395728e4dc9391720e3dc738d718e2dc5389710e1dc3385708e0dc1381,
  0x780efddf3bd778eeddd3b9770edddb3b5768ecdd93b1760ebdd73ad758eadd53a9750e9dd33a5748e8dd13a1740e7dcf39d738e6dcd399730e5dcb395728e4dc9391720e3dc738d718e2dc5389710e1dc3385708e0dc1381,
  0x780efddf3bd778eeddd3b9770edddb3b5768ecdd93b1760ebdd73ad758eadd53a9750e9dd33a5748e8dd13a1740e7dcf39d738e6dcd399730e5dcb395728e4dc9391720e3dc738d718e2dc5389710e1dc3385708e0dc1381,
  0x780efddf3bd778eeddd3b9770edddb3b5768ecdd93b1760ebdd73ad758eadd53a9750e9dd33a5748e8dd13a1740e7dcf39d738e6dcd399730e5dcb395728e4dc9391720e3dc738d718e2dc5389710e1dc3385708e0dc1381,
  0x780efddf3bd778eeddd3b9770edddb3b5768ecdd93b1760ebdd73ad758eadd53a9750e9dd33a5748e8dd13a1740e7dcf39d738e6dcd399730e5dcb395728e4dc9391720e3dc738d718e2dc5389710e1dc3385708e0dc1381,
  0x780efddf3bd778eeddd3b9770edddb3b5768ecdd93b1760ebdd73ad758eadd53a9750e9dd33a5748e8dd13a1740e7dcf39d738e6dcd399730e5dcb395728e4dc9391720e3dc738d718e2dc5389710e1dc3385708e0dc1381,
  0x780efddf3bd778eeddd3b9770edddb3b5768ecdd93b1760ebdd73ad758eadd53a9750e9dd33a5748e8dd13a1740e7dcf39d738e6dcd399730e5dcb395728e4dc9391720e3dc738d718e2dc5389710e1dc3385708e0dc1381,
  0x780efddf3bd778eeddd3b9770edddb3b5768ecdd93b1760ebdd73ad758eadd53a9750e9dd33a5748e8dd13a1740e7dcf39d738e6dcd399730e5dcb395728e4dc9391720e3dc738d718e2dc5389710e1dc3385708e0dc1381,
  0x780efddf3bd778eeddd3b9770edddb3b5768ecdd93b1760ebdd73ad758eadd53a9750e9dd33a5748e8dd13a1740e7dcf39d738e6dcd399730e5dcb395728e4dc9391720e3dc738d718e2dc5389710e1dc3385708e0dc1381,
  0x780efddf3bd778eeddd3b9770edddb3b5768ecdd93b1760ebdd73ad758eadd53a9750e9dd33a5748e8dd13a1740e7dcf39d738e6dcd399730e5dcb395728e4dc9391720e3dc738d718e2dc5389710e1dc3385708e0dc1381,
  0x780efddf3bd778eeddd3b9770edddb3b5768ecdd93b1760ebdd73ad758eadd53a9750e9dd33a5748e8dd13a1740e7dcf39d738e6dcd399730e5dcb395728e4dc9391720e3dc738d718e2dc5389710e1dc3385708e0dc1381,
  0x780efddf3bd778eeddd3b9770edddb3b5768ecdd93b1760ebdd73ad758eadd53a9750e9dd33a5748e8dd13a1740e7dcf39d738e6dcd399730e5dcb395728e4dc9391720e3dc738d718e2dc5389710e1dc3385708e0dc1381,
  0x780efddf3bd778eeddd3b9770edddb3b5768ecdd93b1760ebdd73ad758eadd53a9750e9dd33a5748e8dd13a1740e7dcf39d738e6dcd399730e5dcb395728e4dc9391720e3dc738d718e2dc5389710e1dc3385708e0dc1381,
  0x780efddf3bd778eeddd3b9770edddb3b5768ecdd93b1760ebdd73ad758eadd53a9750e9dd33a5748e8dd13a1740e7dcf39d738e6dcd399730e5dcb395728e4dc9391720e3dc738d718e2dc5389710e1dc3385708e0dc1381,
  0x780efddf3bd778eeddd3b9770edddb3b5768ecdd93b1760ebdd73ad758eadd53a9750e9dd33a5748e8dd13a1740e7dce39b734e65cc39772ce55ca393724e45c838f71ce35c638b714e25c438770ce15c2383704e05c037f,
  0x77cef5de3bb774ee5dc3b776ced5da3b3762ec9d83af75ceb5d63ab754ea5d43a774ce95d23a3744e85d039f73ce75ce39b734e65cc39772ce55ca393724e45c838f71ce35c638b714e25c438770ce15c2383704e05c037f,
  0x77cef5de3bb774ee5dc3b776ced5da3b3764ec5d83af75aeb9d63ab754ea5d43a774ce95d23a3744e85d039f73ce75ce39b734e65cc39772ce55ca393724e45c838f71ae39c638b714e25c438770ce15c2383704e05c037f,
  0x77cef5de3bb774ee5dc3b776ced5da3b3764ec5d83af75ceb5d63ab754ea5d43a774ce95d23a3744e85d039f73ce75ce39b734e65cc39772ce55ca393724e45c838f71ce35c638b714e25c438770ce15c2383704e05bfb80,
  0x77cef5de3bb774ee5dc3b776ced5da3b3764ec5d83af75ceb5d63ab754ea5d43a774ce95d23a3744e85d039f73ce75ce39b734e61ccb9772ce55ca393724e45c838f71ce35c638b714e25c438770ce15c2383704e05c037f,
  0x77cef5de3bb774ee5dc3b776ced5da3b3764ec5d83af75ceb5d63ab754ea5d43a774ce95d23a3744e85d039f73ce75ce39b734e65cc39772ce55ca392726e45c838f71ce35c638b714e25c438770ce15c2383702e09c037f,
  0x77cef5de3bb774ee5dc3b776ced5da3b2766ec5d83af75ceb5d63ab754ea5d43a774ce95d23a3744e85d039f73ce71ceb9b734e65cc39772ce55ca393724e45c838f71ce35c638b714e25c438770ce15c2383704e05c037f,
  0x77cef5de3bb774ee5dc3b776ced5da3b2766ec5d83af75ceb5d63ab754ea5d43a774ce95d23a3744e85d039f73ce75ce39b734e65cc39772ce55c9b94724e45c838f71ce35c638b714e25c438770ce15c2383704e05c037f,
  0x77cef5de3bb774ee5dc3b776ced5da3b3764ec5d83af75ceb5d63ab754ea5d43a774ce95d23a3744e85d039f73ce75ce39b734e61ccb9772ce55ca393724e45c838f71ce35c638b714e25c438770ce15c2383704e05c037f,
  0x77cef5de3bb774ee5dc3b776ced5da3b3764ec5d7bb075ceb5d63ab754ea5d43a774ce95d23a3744e85d039f73ce75ce39b734e65cc39772ce55ca393724e45c838f71ce35c638b714e25c438770ce15c2383704e05c037f,
  0x77cef5de3bb774ee5dc3b776ced5da3b3764ec5d83af75ceb5d63ab754ea5d43a774ce95d23a3744e81d0b9f73ce75ce39b734e65cc39772ce55ca393724e41c739171ee35c638b714e25c438770ce15c2383704e01c0b7f,
  0x3be77aef1ddbba772ee1dbbb576ced1d9bb2762ec1d7bae75aeb1d5baa752ea1d3ba674ae91d1ba2742e81cfb9e738e75cdb9a732e61cb39772ae51c9b91724e41c7b8e71ae31c5b8a712e21c3b84706e19c2b82702e01bfb7e,
  0x3be77aef1ddbb9774ee1dbbb676aecdda3b2762ec1d73af75aeb1d5baa752ea1d3ba674ae91d0ba0746e89cfb9e73ae71cdb9a732e61cbb9672ae51c9b92722e41c7b8e71ae31c5b8a712e21c3b8670ae11c1b82702e01bfb7e,
  0x77aef1ddbba770ee5dbbb676aed1d9bb2760ec5d7bae75aeb1d5baa752ea1d3ba674ae91d1ba2742e81cfb9e73ae71cdb9a732e61cbb9672ae51c9b92722e41c7b8e71ae31c5b8a712e21c3b8670ae11c1b82702e01bfb7e]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem g15 : AllRows 461280 0 t15 := move (zs:=c15) g14 (by decide) (by decide +kernel)

private noncomputable def t16 : List Info := [
  ⟨1024,524800,(mask 1025 - 0x0)⟩,
  ⟨1023,524799,(mask 1025 - 0x2)⟩,
  ⟨1023,524798,(mask 1025 - 0x4)⟩,
  ⟨1023,524790,(mask 1025 - 0x400)⟩,
  ⟨1023,524784,(mask 1025 - 0x10000)⟩,
  ⟨1023,524771,(mask 1025 - 0x20000000)⟩,
  ⟨1023,524761,(mask 1025 - 0x8000000000)⟩,
  ⟨1023,524749,(mask 1025 - 0x8000000000000)⟩,
  ⟨1023,524726,(mask 1025 - 0x4000000000000000000)⟩,
  ⟨1023,524699,(mask 1025 - 0x20000000000000000000000000)⟩,
  ⟨1023,524671,(mask 1025 - 0x200000000000000000000000000000000)⟩,
  ⟨1023,524669,(mask 1025 - 0x800000000000000000000000000000000)⟩,
  ⟨1023,524635,(mask 1025 - 0x200000000000000000000000000000000000000000)⟩,
  ⟨1023,524598,(mask 1025 - 0x400000000000000000000000000000000000000000000000000)⟩,
  ⟨1023,524565,(mask 1025 - 0x80000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1023,524519,(mask 1025 - 0x20000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1023,524480,(mask 1025 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1023,524431,(mask 1025 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1023,524407,(mask 1025 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1023,524357,(mask 1025 - 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1023,524295,(mask 1025 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1023,524251,(mask 1025 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1023,524217,(mask 1025 - 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1023,524156,(mask 1025 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1023,524115,(mask 1025 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1023,524024,(mask 1025 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1023,523960,(mask 1025 - 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1023,523875,(mask 1025 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1023,523833,(mask 1025 - 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1023,523798,((1 <<< 1045) + mask 1023 - 0x0)⟩,
  ⟨1023,523861,((1 <<< 1108) + mask 1023 - 0x0)⟩,
  ⟨1023,523952,((1 <<< 1199) + mask 1023 - 0x0)⟩,
  ⟨1023,524001,((1 <<< 1248) + mask 1023 - 0x0)⟩,
  ⟨1023,524099,((1 <<< 1346) + mask 1023 - 0x0)⟩,
  ⟨1023,524143,((1 <<< 1390) + mask 1023 - 0x0)⟩,
  ⟨1023,524276,((1 <<< 1523) + mask 1023 - 0x0)⟩,
  ⟨1023,524322,((1 <<< 1569) + mask 1023 - 0x0)⟩,
  ⟨1023,524447,((1 <<< 1694) + mask 1023 - 0x0)⟩,
  ⟨1023,524553,((1 <<< 1800) + mask 1023 - 0x0)⟩,
  ⟨1023,524611,((1 <<< 1858) + mask 1023 - 0x0)⟩,
  ⟨1023,524751,((1 <<< 1998) + mask 1023 - 0x0)⟩]

private noncomputable def c16 : List ℕ := [
  0x800ffdff3fd7f8fedfd3f97f0fddfb3f57e8fcdf93f17e0fbdf73ed7d8fadf53e97d0f9df33e57c8f8df13e17c0f7def3dd7b8f6ded3d97b0f5deb3d57a8f4de93d17a0f3de73cd798f2de53c9790f1de33c5788f0de13c1,
  0x800ffdff3fd7f8fedfd3f97f0fddfb3f57e8fcdf93f17e0fbdf73ed7d8fadf53e97d0f9df33e57c8f8df13e17c0f7def3dd7b8f6ded3d97b0f5deb3d57a8f4de93d17a0f3de73cd798f2de53c9790f1de33c5788f0de13c1,
  0x800ffdff3fd7f8fedfd3f97f0fddfb3f57e8fcdf93f17e0fbdf73ed7d8fadf53e97d0f9df33e57c8f8df13e17c0f7def3dd7b8f6ded3d97b0f5deb3d57a8f4de93d17a0f3de73cd798f2de53c9790f1de33c5788f0de13c1,
  0x800ffdff3fd7f8fedfd3f97f0fddfb3f57e8fcdf93f17e0fbdf73ed7d8fadf53e97d0f9df33e57c8f8df13e17c0f7def3dd7b8f6ded3d97b0f5deb3d57a8f4de93d17a0f3de73cd798f2de53c9790f1de33c5788f0de13c1,
  0x800ffdff3fd7f8fedfd3f97f0fddfb3f57e8fcdf93f17e0fbdf73ed7d8fadf53e97d0f9df33e57c8f8df13e17c0f7def3dd7b8f6ded3d97b0f5deb3d57a8f4de93d17a0f3de73cd798f2de53c9790f1de33c5788f0de13c1,
  0x800ffdff3fd7f8fedfd3f97f0fddfb3f57e8fcdf93f17e0fbdf73ed7d8fadf53e97d0f9df33e57c8f8df13e17c0f7def3dd7b8f6ded3d97b0f5deb3d57a8f4de93d17a0f3de73cd798f2de53c9790f1de33c5788f0de13c1,
  0x800ffdff3fd7f8fedfd3f97f0fddfb3f57e8fcdf93f17e0fbdf73ed7d8fadf53e97d0f9df33e57c8f8df13e17c0f7def3dd7b8f6ded3d97b0f5deb3d57a8f4de93d17a0f3de73cd798f2de53c9790f1de33c5788f0de13c1,
  0x800ffdff3fd7f8fedfd3f97f0fddfb3f57e8fcdf93f17e0fbdf73ed7d8fadf53e97d0f9df33e57c8f8df13e17c0f7def3dd7b8f6ded3d97b0f5deb3d57a8f4de93d17a0f3de73cd798f2de53c9790f1de33c5788f0de13c1,
  0x800ffdff3fd7f8fedfd3f97f0fddfb3f57e8fcdf93f17e0fbdf73ed7d8fadf53e97d0f9df33e57c8f8df13e17c0f7def3dd7b8f6ded3d97b0f5deb3d57a8f4de93d17a0f3de73cd798f2de53c9790f1de33c5788f0de13c1,
  0x800ffdff3fd7f8fedfd3f97f0fddfb3f57e8fcdf93f17e0fbdf73ed7d8fadf53e97d0f9df33e57c8f8df13e17c0f7def3dd7b8f6ded3d97b0f5deb3d57a8f4de93d17a0f3de73cd798f2de53c9790f1de33c5788f0de13c1,
  0x800ffdff3fd7f8fedfd3f97f0fddfb3f57e8fcdf93f17e0fbdf73ed7d8fadf53e97d0f9df33e57c8f8df13e17c0f7def3dd7b8f6ded3d97b0f5deb3d57a8f4de93d17a0f3de73cd798f2de53c9790f1de33c5788f0de13c1,
  0x800ffdff3fd7f8fedfd3f97f0fddfb3f57e8fcdf93f17e0fbdf73ed7d8fadf53e97d0f9df33e57c8f8df13e17c0f7def3dd7b8f6ded3d97b0f5deb3d57a8f4de93d17a0f3de73cd798f2de53c9790f1de33c5788f0de13c1,
  0x800ffdff3fd7f8fedfd3f97f0fddfb3f57e8fcdf93f17e0fbdf73ed7d8fadf53e97d0f9df33e57c8f8df13e17c0f7def3dd7b8f6ded3d97b0f5deb3d57a8f4de93d17a0f3de73cd798f2de53c9790f1de33c5788f0de13c1,
  0x800ffdff3fd7f8fedfd3f97f0fddfb3f57e8fcdf93f17e0fbdf73ed7d8fadf53e97d0f9df33e57c8f8df13e17c0f7def3dd7b8f6ded3d97b0f5deb3d57a8f4de93d17a0f3de73cd798f2de53c9790f1de33c5788f0de13c1,
  0x800ffdff3fd7f8fedfd3f97f0fddfb3f57e8fcdf93f17e0fbdf73ed7d8fadf53e97d0f9df33e57c8f8df13e17c0f7def3dd7b8f6ded3d97b0f5deb3d57a8f4de93d17a0f3de73cd798f2de53c9790f1de33c5788f0de13c1,
  0x800ffdff3fd7f8fedfd3f97f0fddfb3f57e8fcdf93f17e0fbdf73ed7d8fadf53e97d0f9df33e57c8f8df13e17c0f7def3dd7b8f6ded3d97b0f5deb3d57a8f4de93d17a0f3de73cd798f2de53c9790f1de33c5788f0de13c1,
  0x800ffdff3fd7f8fedfd3f97f0fddfb3f57e8fcdf93f17e0fbdf73ed7d8fadf53e97d0f9df33e57c8f8df13e17c0f7def3dd7b8f6ded3d97b0f5deb3d57a8f4de93d17a0f3de73cd798f2de53c9790f1de33c5788f0de13c1,
  0x800ffdff3fd7f8fedfd3f97f0fddfb3f57e8fcdf93f17e0fbdf73ed7d8fadf53e97d0f9df33e57c8f8df13e17c0f7def3dd7b8f6ded3d97b0f5deb3d57a8f4de93d17a0f3de73cd798f2de53c9790f1de33c5788f0de13c1,
  0x800ffdff3fd7f8fedfd3f97f0fddfb3f57e8fcdf93f17e0fbdf73ed7d8fadf53e97d0f9df33e57c8f8df13e17c0f7def3dd7b8f6ded3d97b0f5deb3d57a8f4de93d17a0f3de73cd798f2de53c9790f1de33c5788f0de13c1,
  0x800ffdff3fd7f8fedfd3f97f0fddfb3f57e8fcdf93f17e0fbdf73ed7d8fadf53e97d0f9df33e57c8f8df13e17c0f7def3dd7b8f6ded3d97b0f5deb3d57a8f4de93d17a0f3de73cd798f2de53c9790f1de33c5788f0de13c1,
  0x800ffdff3fd7f8fedfd3f97f0fddfb3f57e8fcdf93f17e0fbdf73ed7d8fadf53e97d0f9df33e57c8f8df13e17c0f7def3dd7b8f6ded3d97b0f5deb3d57a8f4de93d17a0f3de73cd798f2de53c9790f1de33c5788f0de13c1,
  0x800ffdff3fd7f8fedfd3f97f0fddfb3f57e8fcdf93f17e0fbdf73ed7d8fadf53e97d0f9df33e57c8f8df13e17c0f7def3dd7b8f6ded3d97b0f5deb3d57a8f4de93d17a0f3de73cd798f2de53c9790f1de33c5788f0de13c1,
  0x800ffdff3fd7f8fedfd3f97f0fddfb3f57e8fcdf93f17e0fbdf73ed7d8fadf53e97d0f9df33e57c8f8df13e17c0f7def3dd7b8f6ded3d97b0f5deb3d57a8f4de93d17a0f3de73cd798f2de53c9790f1de33c5788f0de13c1,
  0x800ffdff3fd7f8fedfd3f97f0fddfb3f57e8fcdf93f17e0fbdf73ed7d8fadf53e97d0f9df33e57c8f8df13e17c0f7def3dd7b8f6ded3d97b0f5deb3d57a8f4de93d17a0f3de73cd798f2de53c9790f1de33c5788f0de13c1,
  0x800ffdff3fd7f8fedfd3f97f0fddfb3f57e8fcdf93f17e0fbdf73ed7d8fadf53e97d0f9df33e57c8f8df13e17c0f7def3dd7b8f6ded3d97b0f5deb3d57a8f4de93d17a0f3de73cd798f2de53c9790f1de33c5788f0de13c1,
  0x800ffdff3fd7f8fedfd3f97f0fddfb3f57e8fcdf93f17e0fbdf73ed7d8fadf53e97d0f9df33e57c8f8df13e17c0f7def3dd7b8f6ded3d97b0f5deb3d57a8f4de93d17a0f3de73cd798f2de53c9790f1de33c5788f0de13c1,
  0x800ffdff3fd7f8fedfd3f97f0fddfb3f57e8fcdf93f17e0fbdf73ed7d8fadf53e97d0f9df33e57c8f8df13e17c0f7def3dd7b8f6ded3d97b0f5deb3d57a8f4de93d17a0f3de73cd798f2de53c9790f1de33c5788f0de13c1,
  0x800ffdff3fd7f8fedfd3f97f0fddfb3f57e8fcdf93f17e0fbdf73ed7d8fadf53e97d0f9df33e57c8f8df13e17c0f7def3dd7b8f6ded3d97b0f5deb3d57a8f4de93d17a0f3de73cd798f2de53c9790f1de33c5788f0de13c1,
  0x800ffdff3fd7f8fedfd3f97f0fddfb3f57e8fcdf93f17e0fbdf73ed7d8fadf53e97d0f9df33e57c8f8df13e17c0f7def3dd7b8f6ded3d97b0f5deb3d57a8f4de93d17a0f3de73cd798f2de53c978cf15e23c3784f05e03bf,
  0x7fcff5fe3fb7f4fe5fc3f77ecfd5fa3f37e4fc5f83ef7dcfb5f63eb7d4fa5f43e77ccf95f23e37c4f85f03df7bcf75ee3db7b4f65ec3d77acf55ea3d37a4f45e83cf79cf35e63cb794f25e43c778cf15e23c3784f05e03bf,
  0x7fcff5fe3fb7f4fe5fbbf87ecfd5fa3f37e4fc5f83ef7dcfb5f63eb7d4fa5f43e77ccf95f23e37c4f85f03df7bcf75ee3db7b4f65ec3d77acf55ea3d37a4f45e83cf79cf35e63cb794f25e43c778cf15e23c3784f05e03bf,
  0x7fcff5fe3fa7f6fe5fc3f77ecfd5fa3f37e4fc5f83ef7dcfb5f63eb7d4fa5f43e77ccf95f23e37c4f85f03df7bcf75ee3da7b6f65ec3d77acf55ea3d37a4f45e83cf79cf35e63cb794f25e43c778cf15e23c3784f05e03bf,
  0x7fcff5fe3fb7f4fe5fc3f77ecfd5fa3f37e4fc5f83ef7dcfb5f63eb7d4fa5f43e77ccf95f23e37c4f85f03df7bcf75ee3db7b4f65ec3d77acf55ea3d37a4f45e83cf79cf35e63cb794f25e43c778af19e23c3784f05e03bf,
  0x7fcff5fe3fb7f4fe5fc3f67eefd5fa3f37e4fc5f83ef7dcfb5f63eb7d4fa5f43e77ccf95f23e37c4f85f03df7bcf75ee3db7b4f65ec3d77acf55ea3d37a4f45e83cf79cf35e63cb794f25e43c778cf15e1bc4784f05e03bf,
  0x7fcff5fe3fb7f4fe5fc3f77ecfd5fa3f37e4fc5f83ef7dcfb5f63eb7d4fa5f43e77ccf95f23e37c4f85f03df7bcf75ee3db7b2f69ec3d77acf55ea3d37a4f45e83cf79cf35e63cb794f21e4bc778cf15e23c3784f05e03bf,
  0x7fcff5fe3fb7f4fe5fc3f77ecfd5fa3f37e4fc5f83ef7dcfb5f63eb7d4fa5f43e77ccf95f23e37c4f85f03df7bcf75ee3db7b4f65ec3d77acf55ea3d37a4f45e83cf79cf35e63cb794f25e43c778cf15e23c3784f05e03bf,
  0x7fcff5fe3fb7f4fe5fc3f77ecfd5fa3f37e4fc5f83ef7dcfb5f63eb7d4fa5f43e77ccf95f23e37c4f85f03df7bcf75ee3db7b4f65ec3d77acf55ea3d37a4f45e83cf79cf35e63cb794f25e43c778cf15e23c3784f05e03bf,
  0x7fcff5fe3fb7f4fe5fc3f77ecfd5fa3f37e4fc5f83ef7dcfb5f63eb7d4fa5f43e77ccf95f23e37c4f85f03df7bcf75ee3da7b6f65ec3d77acf55ea3d37a4f45e83cf79cf35e63cb794f25e43c778cf15e1bc4784f05e03bf,
  0x7fcff5fe3fb7f4fe1fcbf77ecfd5fa3f37e4fc5f83ef7dcfb5f63eb7d4fa5f43e77ccf95f23e37c4f85f03df7bcf75ee3db7b4f65ec3d77aaf59ea3d37a4f45e83cf79cf35e63cb794f25e43c778af0de33c4784f05e03bf,
  0x7fcff5fe3fb7f4fe5fc3f77ecfd5fa3f27e6fc5f83ef7dcfb5f63eb7d4fa5f43e77ccf95f23e27c0f8df0bdf7bcf75ee3db7b4f65ec3d77acf55ea3d27a6f45e83cf79cf35e63cb794f25e43c778cf15e23c3784f05e03bf,
  0x3fe7faff1fdbf97f4fe1fbbf67e8fd5f9bf27e2fc1f7bee7dafb1f5bea7cef99f4be87caf91f1be27c2f81efbde7baf71edbda7b2f61ebbd67aaf51e9bd27a2f41e7bce79af31e5bca792f21e3bc678af11e1bc2782f01dfbbe]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem g16 : AllRows 524800 0 t16 := move (zs:=c16) g15 (by decide) (by decide +kernel)

private noncomputable def t17 : List Info := [
  ⟨1088,592416,(mask 1089 - 0x0)⟩,
  ⟨1087,592415,(mask 1089 - 0x2)⟩,
  ⟨1087,592414,(mask 1089 - 0x4)⟩,
  ⟨1087,592406,(mask 1089 - 0x400)⟩,
  ⟨1087,592400,(mask 1089 - 0x10000)⟩,
  ⟨1087,592387,(mask 1089 - 0x20000000)⟩,
  ⟨1087,592377,(mask 1089 - 0x8000000000)⟩,
  ⟨1087,592365,(mask 1089 - 0x8000000000000)⟩,
  ⟨1087,592342,(mask 1089 - 0x4000000000000000000)⟩,
  ⟨1087,592315,(mask 1089 - 0x20000000000000000000000000)⟩,
  ⟨1087,592287,(mask 1089 - 0x200000000000000000000000000000000)⟩,
  ⟨1087,592285,(mask 1089 - 0x800000000000000000000000000000000)⟩,
  ⟨1087,592251,(mask 1089 - 0x200000000000000000000000000000000000000000)⟩,
  ⟨1087,592214,(mask 1089 - 0x400000000000000000000000000000000000000000000000000)⟩,
  ⟨1087,592181,(mask 1089 - 0x80000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1087,592135,(mask 1089 - 0x20000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1087,592096,(mask 1089 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1087,592047,(mask 1089 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1087,592023,(mask 1089 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1087,591973,(mask 1089 - 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1087,591911,(mask 1089 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1087,591867,(mask 1089 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1087,591833,(mask 1089 - 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1087,591772,(mask 1089 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1087,591731,(mask 1089 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1087,591640,(mask 1089 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1087,591576,(mask 1089 - 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1087,591491,(mask 1089 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1087,591449,(mask 1089 - 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1087,591372,0x1ffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff⟩,
  ⟨1087,591349,((1 <<< 1108) + mask 1087 - 0x0)⟩,
  ⟨1087,591440,((1 <<< 1199) + mask 1087 - 0x0)⟩,
  ⟨1087,591489,((1 <<< 1248) + mask 1087 - 0x0)⟩,
  ⟨1087,591587,((1 <<< 1346) + mask 1087 - 0x0)⟩,
  ⟨1087,591631,((1 <<< 1390) + mask 1087 - 0x0)⟩,
  ⟨1087,591764,((1 <<< 1523) + mask 1087 - 0x0)⟩,
  ⟨1087,591810,((1 <<< 1569) + mask 1087 - 0x0)⟩,
  ⟨1087,591935,((1 <<< 1694) + mask 1087 - 0x0)⟩,
  ⟨1087,592041,((1 <<< 1800) + mask 1087 - 0x0)⟩,
  ⟨1087,592099,((1 <<< 1858) + mask 1087 - 0x0)⟩,
  ⟨1087,592239,((1 <<< 1998) + mask 1087 - 0x0)⟩]

private noncomputable def c17 : List ℕ := [
  0x8810fe1f43d8790ee1d4398710de1b4358690ce194318610be1742d8590ae1542985109e1342584908e1142184107e0f41d83906e0d41983105e0b41582904e0941182103e0740d81902e0540981101e0340580900e01401,
  0x8810fe1f43d8790ee1d4398710de1b4358690ce194318610be1742d8590ae1542985109e1342584908e1142184107e0f41d83906e0d41983105e0b41582904e0941182103e0740d81902e0540981101e0340580900e01401,
  0x8810fe1f43d8790ee1d4398710de1b4358690ce194318610be1742d8590ae1542985109e1342584908e1142184107e0f41d83906e0d41983105e0b41582904e0941182103e0740d81902e0540981101e0340580900e01401,
  0x8810fe1f43d8790ee1d4398710de1b4358690ce194318610be1742d8590ae1542985109e1342584908e1142184107e0f41d83906e0d41983105e0b41582904e0941182103e0740d81902e0540981101e0340580900e01401,
  0x8810fe1f43d8790ee1d4398710de1b4358690ce194318610be1742d8590ae1542985109e1342584908e1142184107e0f41d83906e0d41983105e0b41582904e0941182103e0740d81902e0540981101e0340580900e01401,
  0x8810fe1f43d8790ee1d4398710de1b4358690ce194318610be1742d8590ae1542985109e1342584908e1142184107e0f41d83906e0d41983105e0b41582904e0941182103e0740d81902e0540981101e0340580900e01401,
  0x8810fe1f43d8790ee1d4398710de1b4358690ce194318610be1742d8590ae1542985109e1342584908e1142184107e0f41d83906e0d41983105e0b41582904e0941182103e0740d81902e0540981101e0340580900e01401,
  0x8810fe1f43d8790ee1d4398710de1b4358690ce194318610be1742d8590ae1542985109e1342584908e1142184107e0f41d83906e0d41983105e0b41582904e0941182103e0740d81902e0540981101e0340580900e01401,
  0x8810fe1f43d8790ee1d4398710de1b4358690ce194318610be1742d8590ae1542985109e1342584908e1142184107e0f41d83906e0d41983105e0b41582904e0941182103e0740d81902e0540981101e0340580900e01401,
  0x8810fe1f43d8790ee1d4398710de1b4358690ce194318610be1742d8590ae1542985109e1342584908e1142184107e0f41d83906e0d41983105e0b41582904e0941182103e0740d81902e0540981101e0340580900e01401,
  0x8810fe1f43d8790ee1d4398710de1b4358690ce194318610be1742d8590ae1542985109e1342584908e1142184107e0f41d83906e0d41983105e0b41582904e0941182103e0740d81902e0540981101e0340580900e01401,
  0x8810fe1f43d8790ee1d4398710de1b4358690ce194318610be1742d8590ae1542985109e1342584908e1142184107e0f41d83906e0d41983105e0b41582904e0941182103e0740d81902e0540981101e0340580900e01401,
  0x8810fe1f43d8790ee1d4398710de1b4358690ce194318610be1742d8590ae1542985109e1342584908e1142184107e0f41d83906e0d41983105e0b41582904e0941182103e0740d81902e0540981101e0340580900e01401,
  0x8810fe1f43d8790ee1d4398710de1b4358690ce194318610be1742d8590ae1542985109e1342584908e1142184107e0f41d83906e0d41983105e0b41582904e0941182103e0740d81902e0540981101e0340580900e01401,
  0x8810fe1f43d8790ee1d4398710de1b4358690ce194318610be1742d8590ae1542985109e1342584908e1142184107e0f41d83906e0d41983105e0b41582904e0941182103e0740d81902e0540981101e0340580900e01401,
  0x8810fe1f43d8790ee1d4398710de1b4358690ce194318610be1742d8590ae1542985109e1342584908e1142184107e0f41d83906e0d41983105e0b41582904e0941182103e0740d81902e0540981101e0340580900e01401,
  0x8810fe1f43d8790ee1d4398710de1b4358690ce194318610be1742d8590ae1542985109e1342584908e1142184107e0f41d83906e0d41983105e0b41582904e0941182103e0740d81902e0540981101e0340580900e01401,
  0x8810fe1f43d8790ee1d4398710de1b4358690ce194318610be1742d8590ae1542985109e1342584908e1142184107e0f41d83906e0d41983105e0b41582904e0941182103e0740d81902e0540981101e0340580900e01401,
  0x8810fe1f43d8790ee1d4398710de1b4358690ce194318610be1742d8590ae1542985109e1342584908e1142184107e0f41d83906e0d41983105e0b41582904e0941182103e0740d81902e0540981101e0340580900e01401,
  0x8810fe1f43d8790ee1d4398710de1b4358690ce194318610be1742d8590ae1542985109e1342584908e1142184107e0f41d83906e0d41983105e0b41582904e0941182103e0740d81902e0540981101e0340580900e01401,
  0x8810fe1f43d8790ee1d4398710de1b4358690ce194318610be1742d8590ae1542985109e1342584908e1142184107e0f41d83906e0d41983105e0b41582904e0941182103e0740d81902e0540981101e0340580900e01401,
  0x8810fe1f43d8790ee1d4398710de1b4358690ce194318610be1742d8590ae1542985109e1342584908e1142184107e0f41d83906e0d41983105e0b41582904e0941182103e0740d81902e0540981101e0340580900e01401,
  0x8810fe1f43d8790ee1d4398710de1b4358690ce194318610be1742d8590ae1542985109e1342584908e1142184107e0f41d83906e0d41983105e0b41582904e0941182103e0740d81902e0540981101e0340580900e01401,
  0x8810fe1f43d8790ee1d4398710de1b4358690ce194318610be1742d8590ae1542985109e1342584908e1142184107e0f41d83906e0d41983105e0b41582904e0941182103e0740d81902e0540981101e0340580900e01401,
  0x8810fe1f43d8790ee1d4398710de1b4358690ce194318610be1742d8590ae1542985109e1342584908e1142184107e0f41d83906e0d41983105e0b41582904e0941182103e0740d81902e0540981101e0340580900e01401,
  0x8810fe1f43d8790ee1d4398710de1b4358690ce194318610be1742d8590ae1542985109e1342584908e1142184107e0f41d83906e0d41983105e0b41582904e0941182103e0740d81902e0540981101e0340580900e01401,
  0x8810fe1f43d8790ee1d4398710de1b4358690ce194318610be1742d8590ae1542985109e1342584908e1142184107e0f41d83906e0d41983105e0b41582904e0941182103e0740d81902e0540981101e0340580900e01401,
  0x8810fe1f43d8790ee1d4398710de1b4358690ce194318610be1742d8590ae1542985109e1342584908e1142184107e0f41d83906e0d41983105e0b41582904e0941182103e0740d81902e0540981101e0340580900e01401,
  0x8810fe1f43d8790ee1d4398710de1b4358690ce194318610be1742d8590ae1542985109e1342584908e1142184107e0f41d83906e0d41983105e0b41582904e0941182103e0740d81902e0540981101e0340580900e01401,
  0x8810fe1f43d8790ee1d4398710de1b4358690ce194318610be1742d8590ae1542985109e1342584908e1142184107e0f41d83906e0d41983105e0b4138250460840f81d0360640b8150260440780d01602403805006003ff,
  0x87d0f61e43b8750e61c43786d0d61a4338650c61842f85d0b61642b8550a61442784d096124238450861041f83d0760e41b8350660c41782d0560a4138250460840f81d03206c0b8150260440780d01602403805006003ff,
  0x87d0f61e43b8750e61c43786d0d61a4338650c61842f85d0b61642b8550a61442784d096124238450861041f83d0760e41b8350660c41782d0560a4138250460840f81d0360640b8150260440780d01602403805006003ff,
  0x87b0fa1e43b8750e61c43786d0d61a4338650c61842f85d0b61642b8550a61442784d096124238450861041f83d0760e41b8350660c41782d0560a4138250460840f81d0360640b8150260440780d01602403805006003ff,
  0x87d0f61e43b8750e61c43786d0d61a4338650c61842f85d0b61642b8550a61442784d096124238450861041f83d0760e41b8350660c41782d0560a4138250460840f81d0360640b8150260440780d01602403805006003ff,
  0x87d0f61e43b8750e61c43786d0d61a4338650c61842f85d0b61642b8550a61442784d096124238450861041f83d0760e41b8350660c41782d0560a4138250460840f81d03206c0b8150260440780d01602403805006003ff,
  0x87d0f61e43a8770e61c43786d0d61a4338650c61842f85d0b61642b8550a61442784d096124238450861041f83d0760e41b8350660c41782d0560a4138250460840f81d0360640b8150260440780d01602403805006003ff,
  0x87d0f61e43b8750e61c43786d0d61a4338650c61842f85d0b61642b8550a61442784d096124238450861041f83d0760e41b8350660c41782d0560a4138250460840f81d0360640b8150260440780d01602403805006003ff,
  0x87d0f61e43b8750e61c43786d0d61a4338650c61842f85d0b615c2c8550a61442784d096124238450861041f83d0760e41b8350660c41782d0560a4128270460840f81d0360640b8150260440680f01602403805006003ff,
  0x87d0f61dc3c8750e61c43786d0d61a4338650c61842f85d0b61642b8550a61442784d096124238450861041f83d0760e41b8350660c41782d0560a41382504607c1081d0360640b8150260440780d01602403805006003ff,
  0x87d0f61e43b8750e61c43786d0d61a4338650c61842f85d0b216c2b8550a61442784d096124238450861041f83d0760e41b8350660c41782b05a0a4138250460840f81d0360640b8150260440780d01602403805006003ff,
  0x87d0f61e43b8750e21cc3786d0d61a4338650c61842f85d0b61642b8550a21342984f096124238450861041f83d0760e41b8350620cc1782d0560a4138250460840f81d0360640b8150260440780d01602403805005ffc00]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem g17 : AllRows 592416 0 t17 := move (zs:=c17) g16 (by decide) (by decide +kernel)

private noncomputable def t18 : List Info := [
  ⟨1152,664128,(mask 1153 - 0x0)⟩,
  ⟨1151,664127,(mask 1153 - 0x2)⟩,
  ⟨1151,664126,(mask 1153 - 0x4)⟩,
  ⟨1151,664118,(mask 1153 - 0x400)⟩,
  ⟨1151,664112,(mask 1153 - 0x10000)⟩,
  ⟨1151,664099,(mask 1153 - 0x20000000)⟩,
  ⟨1151,664089,(mask 1153 - 0x8000000000)⟩,
  ⟨1151,664077,(mask 1153 - 0x8000000000000)⟩,
  ⟨1151,664054,(mask 1153 - 0x4000000000000000000)⟩,
  ⟨1151,664027,(mask 1153 - 0x20000000000000000000000000)⟩,
  ⟨1151,663999,(mask 1153 - 0x200000000000000000000000000000000)⟩,
  ⟨1151,663997,(mask 1153 - 0x800000000000000000000000000000000)⟩,
  ⟨1151,663963,(mask 1153 - 0x200000000000000000000000000000000000000000)⟩,
  ⟨1151,663926,(mask 1153 - 0x400000000000000000000000000000000000000000000000000)⟩,
  ⟨1151,663893,(mask 1153 - 0x80000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1151,663847,(mask 1153 - 0x20000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1151,663808,(mask 1153 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1151,663759,(mask 1153 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1151,663735,(mask 1153 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1151,663685,(mask 1153 - 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1151,663623,(mask 1153 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1151,663579,(mask 1153 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1151,663545,(mask 1153 - 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1151,663484,(mask 1153 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1151,663443,(mask 1153 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1151,663352,(mask 1153 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1151,663288,(mask 1153 - 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1151,663203,(mask 1153 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1151,663161,(mask 1153 - 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1151,663084,(mask 1153 - 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1151,663021,0x1fffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff⟩,
  ⟨1151,663024,((1 <<< 1199) + mask 1151 - 0x0)⟩,
  ⟨1151,663073,((1 <<< 1248) + mask 1151 - 0x0)⟩,
  ⟨1151,663171,((1 <<< 1346) + mask 1151 - 0x0)⟩,
  ⟨1151,663215,((1 <<< 1390) + mask 1151 - 0x0)⟩,
  ⟨1151,663348,((1 <<< 1523) + mask 1151 - 0x0)⟩,
  ⟨1151,663394,((1 <<< 1569) + mask 1151 - 0x0)⟩,
  ⟨1151,663519,((1 <<< 1694) + mask 1151 - 0x0)⟩,
  ⟨1151,663625,((1 <<< 1800) + mask 1151 - 0x0)⟩,
  ⟨1151,663683,((1 <<< 1858) + mask 1151 - 0x0)⟩,
  ⟨1151,663823,((1 <<< 1998) + mask 1151 - 0x0)⟩]

private noncomputable def c18 : List ℕ := [
  0x9011fe3f47d8f91ee3d4798f11de3b4758e91ce394718e11be3746d8d91ae354698d119e334658c918e314618c117e2f45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e21441,
  0x9011fe3f47d8f91ee3d4798f11de3b4758e91ce394718e11be3746d8d91ae354698d119e334658c918e314618c117e2f45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e21441,
  0x9011fe3f47d8f91ee3d4798f11de3b4758e91ce394718e11be3746d8d91ae354698d119e334658c918e314618c117e2f45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e21441,
  0x9011fe3f47d8f91ee3d4798f11de3b4758e91ce394718e11be3746d8d91ae354698d119e334658c918e314618c117e2f45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e21441,
  0x9011fe3f47d8f91ee3d4798f11de3b4758e91ce394718e11be3746d8d91ae354698d119e334658c918e314618c117e2f45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e21441,
  0x9011fe3f47d8f91ee3d4798f11de3b4758e91ce394718e11be3746d8d91ae354698d119e334658c918e314618c117e2f45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e21441,
  0x9011fe3f47d8f91ee3d4798f11de3b4758e91ce394718e11be3746d8d91ae354698d119e334658c918e314618c117e2f45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e21441,
  0x9011fe3f47d8f91ee3d4798f11de3b4758e91ce394718e11be3746d8d91ae354698d119e334658c918e314618c117e2f45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e21441,
  0x9011fe3f47d8f91ee3d4798f11de3b4758e91ce394718e11be3746d8d91ae354698d119e334658c918e314618c117e2f45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e21441,
  0x9011fe3f47d8f91ee3d4798f11de3b4758e91ce394718e11be3746d8d91ae354698d119e334658c918e314618c117e2f45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e21441,
  0x9011fe3f47d8f91ee3d4798f11de3b4758e91ce394718e11be3746d8d91ae354698d119e334658c918e314618c117e2f45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e21441,
  0x9011fe3f47d8f91ee3d4798f11de3b4758e91ce394718e11be3746d8d91ae354698d119e334658c918e314618c117e2f45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e21441,
  0x9011fe3f47d8f91ee3d4798f11de3b4758e91ce394718e11be3746d8d91ae354698d119e334658c918e314618c117e2f45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e21441,
  0x9011fe3f47d8f91ee3d4798f11de3b4758e91ce394718e11be3746d8d91ae354698d119e334658c918e314618c117e2f45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e21441,
  0x9011fe3f47d8f91ee3d4798f11de3b4758e91ce394718e11be3746d8d91ae354698d119e334658c918e314618c117e2f45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e21441,
  0x9011fe3f47d8f91ee3d4798f11de3b4758e91ce394718e11be3746d8d91ae354698d119e334658c918e314618c117e2f45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e21441,
  0x9011fe3f47d8f91ee3d4798f11de3b4758e91ce394718e11be3746d8d91ae354698d119e334658c918e314618c117e2f45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e21441,
  0x9011fe3f47d8f91ee3d4798f11de3b4758e91ce394718e11be3746d8d91ae354698d119e334658c918e314618c117e2f45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e21441,
  0x9011fe3f47d8f91ee3d4798f11de3b4758e91ce394718e11be3746d8d91ae354698d119e334658c918e314618c117e2f45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e21441,
  0x9011fe3f47d8f91ee3d4798f11de3b4758e91ce394718e11be3746d8d91ae354698d119e334658c918e314618c117e2f45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e21441,
  0x9011fe3f47d8f91ee3d4798f11de3b4758e91ce394718e11be3746d8d91ae354698d119e334658c918e314618c117e2f45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e21441,
  0x9011fe3f47d8f91ee3d4798f11de3b4758e91ce394718e11be3746d8d91ae354698d119e334658c918e314618c117e2f45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e21441,
  0x9011fe3f47d8f91ee3d4798f11de3b4758e91ce394718e11be3746d8d91ae354698d119e334658c918e314618c117e2f45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e21441,
  0x9011fe3f47d8f91ee3d4798f11de3b4758e91ce394718e11be3746d8d91ae354698d119e334658c918e314618c117e2f45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e21441,
  0x9011fe3f47d8f91ee3d4798f11de3b4758e91ce394718e11be3746d8d91ae354698d119e334658c918e314618c117e2f45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e21441,
  0x9011fe3f47d8f91ee3d4798f11de3b4758e91ce394718e11be3746d8d91ae354698d119e334658c918e314618c117e2f45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e21441,
  0x9011fe3f47d8f91ee3d4798f11de3b4758e91ce394718e11be3746d8d91ae354698d119e334658c918e314618c117e2f45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e21441,
  0x9011fe3f47d8f91ee3d4798f11de3b4758e91ce394718e11be3746d8d91ae354698d119e334658c918e314618c117e2f45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e21441,
  0x9011fe3f47d8f91ee3d4798f11de3b4758e91ce394718e11be3746d8d91ae354698d119e334658c918e314618c117e2f45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e21441,
  0x9011fe3f47d8f91ee3d4798f11de3b4758e91ce394718e11be3746d8d91ae354698d119e334658c918e314618c117e2f45d8b916e2d4598b115e2b4558a914e294518a113e2744d89912e2544989111e2344588910e21441,
  0x9011fe3f47d8f91ee3d4798f11de3b4758e91ce394718e11be3746d8d91ae354698d119e334658c918e314618c117e2f45d8b916e2d4598b115e2b4558a51462844f89d1362644b8951262444788d116224438851062043f,
  0x8fd1f63e47b8f51e63c4778ed1d63a4738e51c63846f8dd1b63646b8d51a6344678cd196324638c518230c5f8bd1762e45b8b51662c4578ad1562a4538a51462844f89d1362644b8951262444788d116224438851062043f,
  0x8fd1f63e47b8f51e63c4778ed1d63a4738e51c63846f8dd1b63646b8d51a6344678cd196324638c51863045f8bd1762e45b8b51662c4578ad1562a4528a71462844f89d1362644b8951262444788d116224438851062043f,
  0x8fd1f63e47b8f51e63c4778ed1d63a4738e51c63846e8df1b63646b8d51a6344678cd196324638c51863045f8bd1762e45b8b51662c4578ad1562a4538a51462844f89d1362644b8951262444788d116224438851062043f,
  0x8fd1f63e47b8f51e63c4778ed1d63a4738e51c63846f8dd1b63646b8d51a6344678cd196324638c51863045f8bd1762e45b8b51662c4578ad1562a4538a51462844f89d1362644b8951262444788d116224438851062043f,
  0x8fd1f23ec7b8f51e63c4778ed1d63a4738e51c63846f8dd1b63646b8d51a6344678cd196324638c51863045f8bd1762e45b8b51662c4578ad1562a4538a51462844f89d1362644b8951262444788d116224438851062043f,
  0x8fd1f63e47b8f51e63c4778ed1d63a4738e51c63846f8dd1b63646b8d51a6344678cd196324638c51863045f8bd1762e45b8b51662c4578ad1562a4538a314a2844f89d1362644b8951262444788d116224438851062043f,
  0x8fd1f63e47b8f51e63c4778ed1d63a4738e31ca3846f8dd1b63646b8d51a6344678cd196324638c518230c5f8bd1762e45b8b51662c4578ad1562a4538a51462844f89d1362644a8971262444788d116224438851062043f,
  0x8fd1f63e47b8f51e63c4778ed1d63a4738e51c63846f8dd1b63646b8d51a6344678cd196324638c518230c5f8bd1762e45b8b51662c4578ad1562a4538a51462844f89d1362644b89512623c4888d116224438851062043f,
  0x8fb1fa3e47b8f51e63c4778ed1d63a4738e51c63846f8dd1b63646b8d51a6344678cd19232c638c51863045f8bd1762e45b8b51622cc578ad1562a4538a51462844f89d1362644b8951262444788d116224438851062043f,
  0x8fd1f63e47b8f51e63c4778ed1d63a4728e71c63846f8dd1b63646b8d51a6344678cd196324638c51863045f8bd1762dc5c8b51662c4578ad1562a4538a51462844f89d1362644b8951262444788d116224438851062043f]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem g18 : AllRows 664128 0 t18 := move (zs:=c18) g17 (by decide) (by decide +kernel)

private noncomputable def t19 : List Info := [
  ⟨1216,739936,(mask 1217 - 0x0)⟩,
  ⟨1215,739935,(mask 1217 - 0x2)⟩,
  ⟨1215,739934,(mask 1217 - 0x4)⟩,
  ⟨1215,739926,(mask 1217 - 0x400)⟩,
  ⟨1215,739920,(mask 1217 - 0x10000)⟩,
  ⟨1215,739907,(mask 1217 - 0x20000000)⟩,
  ⟨1215,739897,(mask 1217 - 0x8000000000)⟩,
  ⟨1215,739885,(mask 1217 - 0x8000000000000)⟩,
  ⟨1215,739862,(mask 1217 - 0x4000000000000000000)⟩,
  ⟨1215,739835,(mask 1217 - 0x20000000000000000000000000)⟩,
  ⟨1215,739807,(mask 1217 - 0x200000000000000000000000000000000)⟩,
  ⟨1215,739805,(mask 1217 - 0x800000000000000000000000000000000)⟩,
  ⟨1215,739771,(mask 1217 - 0x200000000000000000000000000000000000000000)⟩,
  ⟨1215,739734,(mask 1217 - 0x400000000000000000000000000000000000000000000000000)⟩,
  ⟨1215,739701,(mask 1217 - 0x80000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1215,739655,(mask 1217 - 0x20000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1215,739616,(mask 1217 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1215,739567,(mask 1217 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1215,739543,(mask 1217 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1215,739493,(mask 1217 - 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1215,739431,(mask 1217 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1215,739387,(mask 1217 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1215,739353,(mask 1217 - 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1215,739292,(mask 1217 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1215,739251,(mask 1217 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1215,739160,(mask 1217 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1215,739096,(mask 1217 - 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1215,739011,(mask 1217 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1215,738969,(mask 1217 - 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1215,738892,(mask 1217 - 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1215,738829,(mask 1217 - 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1215,738738,0x1ffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff⟩,
  ⟨1215,738753,((1 <<< 1248) + mask 1215 - 0x0)⟩,
  ⟨1215,738851,((1 <<< 1346) + mask 1215 - 0x0)⟩,
  ⟨1215,738895,((1 <<< 1390) + mask 1215 - 0x0)⟩,
  ⟨1215,739028,((1 <<< 1523) + mask 1215 - 0x0)⟩,
  ⟨1215,739074,((1 <<< 1569) + mask 1215 - 0x0)⟩,
  ⟨1215,739199,((1 <<< 1694) + mask 1215 - 0x0)⟩,
  ⟨1215,739305,((1 <<< 1800) + mask 1215 - 0x0)⟩,
  ⟨1215,739363,((1 <<< 1858) + mask 1215 - 0x0)⟩,
  ⟨1215,739503,((1 <<< 1998) + mask 1215 - 0x0)⟩]

private noncomputable def c19 : List ℕ := [
  0x9812fe5f4bd9792ee5d4b99712de5b4b59692ce594b19612be574ad9592ae554a995129e534a594928e514a194127e4f49d93926e4d49993125e4b49592924e4949192123e4748d91922e4548991121e4348590920e41481,
  0x9812fe5f4bd9792ee5d4b99712de5b4b59692ce594b19612be574ad9592ae554a995129e534a594928e514a194127e4f49d93926e4d49993125e4b49592924e4949192123e4748d91922e4548991121e4348590920e41481,
  0x9812fe5f4bd9792ee5d4b99712de5b4b59692ce594b19612be574ad9592ae554a995129e534a594928e514a194127e4f49d93926e4d49993125e4b49592924e4949192123e4748d91922e4548991121e4348590920e41481,
  0x9812fe5f4bd9792ee5d4b99712de5b4b59692ce594b19612be574ad9592ae554a995129e534a594928e514a194127e4f49d93926e4d49993125e4b49592924e4949192123e4748d91922e4548991121e4348590920e41481,
  0x9812fe5f4bd9792ee5d4b99712de5b4b59692ce594b19612be574ad9592ae554a995129e534a594928e514a194127e4f49d93926e4d49993125e4b49592924e4949192123e4748d91922e4548991121e4348590920e41481,
  0x9812fe5f4bd9792ee5d4b99712de5b4b59692ce594b19612be574ad9592ae554a995129e534a594928e514a194127e4f49d93926e4d49993125e4b49592924e4949192123e4748d91922e4548991121e4348590920e41481,
  0x9812fe5f4bd9792ee5d4b99712de5b4b59692ce594b19612be574ad9592ae554a995129e534a594928e514a194127e4f49d93926e4d49993125e4b49592924e4949192123e4748d91922e4548991121e4348590920e41481,
  0x9812fe5f4bd9792ee5d4b99712de5b4b59692ce594b19612be574ad9592ae554a995129e534a594928e514a194127e4f49d93926e4d49993125e4b49592924e4949192123e4748d91922e4548991121e4348590920e41481,
  0x9812fe5f4bd9792ee5d4b99712de5b4b59692ce594b19612be574ad9592ae554a995129e534a594928e514a194127e4f49d93926e4d49993125e4b49592924e4949192123e4748d91922e4548991121e4348590920e41481,
  0x9812fe5f4bd9792ee5d4b99712de5b4b59692ce594b19612be574ad9592ae554a995129e534a594928e514a194127e4f49d93926e4d49993125e4b49592924e4949192123e4748d91922e4548991121e4348590920e41481,
  0x9812fe5f4bd9792ee5d4b99712de5b4b59692ce594b19612be574ad9592ae554a995129e534a594928e514a194127e4f49d93926e4d49993125e4b49592924e4949192123e4748d91922e4548991121e4348590920e41481,
  0x9812fe5f4bd9792ee5d4b99712de5b4b59692ce594b19612be574ad9592ae554a995129e534a594928e514a194127e4f49d93926e4d49993125e4b49592924e4949192123e4748d91922e4548991121e4348590920e41481,
  0x9812fe5f4bd9792ee5d4b99712de5b4b59692ce594b19612be574ad9592ae554a995129e534a594928e514a194127e4f49d93926e4d49993125e4b49592924e4949192123e4748d91922e4548991121e4348590920e41481,
  0x9812fe5f4bd9792ee5d4b99712de5b4b59692ce594b19612be574ad9592ae554a995129e534a594928e514a194127e4f49d93926e4d49993125e4b49592924e4949192123e4748d91922e4548991121e4348590920e41481,
  0x9812fe5f4bd9792ee5d4b99712de5b4b59692ce594b19612be574ad9592ae554a995129e534a594928e514a194127e4f49d93926e4d49993125e4b49592924e4949192123e4748d91922e4548991121e4348590920e41481,
  0x9812fe5f4bd9792ee5d4b99712de5b4b59692ce594b19612be574ad9592ae554a995129e534a594928e514a194127e4f49d93926e4d49993125e4b49592924e4949192123e4748d91922e4548991121e4348590920e41481,
  0x9812fe5f4bd9792ee5d4b99712de5b4b59692ce594b19612be574ad9592ae554a995129e534a594928e514a194127e4f49d93926e4d49993125e4b49592924e4949192123e4748d91922e4548991121e4348590920e41481,
  0x9812fe5f4bd9792ee5d4b99712de5b4b59692ce594b19612be574ad9592ae554a995129e534a594928e514a194127e4f49d93926e4d49993125e4b49592924e4949192123e4748d91922e4548991121e4348590920e41481,
  0x9812fe5f4bd9792ee5d4b99712de5b4b59692ce594b19612be574ad9592ae554a995129e534a594928e514a194127e4f49d93926e4d49993125e4b49592924e4949192123e4748d91922e4548991121e4348590920e41481,
  0x9812fe5f4bd9792ee5d4b99712de5b4b59692ce594b19612be574ad9592ae554a995129e534a594928e514a194127e4f49d93926e4d49993125e4b49592924e4949192123e4748d91922e4548991121e4348590920e41481,
  0x9812fe5f4bd9792ee5d4b99712de5b4b59692ce594b19612be574ad9592ae554a995129e534a594928e514a194127e4f49d93926e4d49993125e4b49592924e4949192123e4748d91922e4548991121e4348590920e41481,
  0x9812fe5f4bd9792ee5d4b99712de5b4b59692ce594b19612be574ad9592ae554a995129e534a594928e514a194127e4f49d93926e4d49993125e4b49592924e4949192123e4748d91922e4548991121e4348590920e41481,
  0x9812fe5f4bd9792ee5d4b99712de5b4b59692ce594b19612be574ad9592ae554a995129e534a594928e514a194127e4f49d93926e4d49993125e4b49592924e4949192123e4748d91922e4548991121e4348590920e41481,
  0x9812fe5f4bd9792ee5d4b99712de5b4b59692ce594b19612be574ad9592ae554a995129e534a594928e514a194127e4f49d93926e4d49993125e4b49592924e4949192123e4748d91922e4548991121e4348590920e41481,
  0x9812fe5f4bd9792ee5d4b99712de5b4b59692ce594b19612be574ad9592ae554a995129e534a594928e514a194127e4f49d93926e4d49993125e4b49592924e4949192123e4748d91922e4548991121e4348590920e41481,
  0x9812fe5f4bd9792ee5d4b99712de5b4b59692ce594b19612be574ad9592ae554a995129e534a594928e514a194127e4f49d93926e4d49993125e4b49592924e4949192123e4748d91922e4548991121e4348590920e41481,
  0x9812fe5f4bd9792ee5d4b99712de5b4b59692ce594b19612be574ad9592ae554a995129e534a594928e514a194127e4f49d93926e4d49993125e4b49592924e4949192123e4748d91922e4548991121e4348590920e41481,
  0x9812fe5f4bd9792ee5d4b99712de5b4b59692ce594b19612be574ad9592ae554a995129e534a594928e514a194127e4f49d93926e4d49993125e4b49592924e4949192123e4748d91922e4548991121e4348590920e41481,
  0x9812fe5f4bd9792ee5d4b99712de5b4b59692ce594b19612be574ad9592ae554a995129e534a594928e514a194127e4f49d93926e4d49993125e4b49592924e4949192123e4748d91922e4548991121e4348590920e41481,
  0x9812fe5f4bd9792ee5d4b99712de5b4b59692ce594b19612be574ad9592ae554a995129e534a594928e514a194127e4f49d93926e4d49993125e4b49592924e4949192123e4748d91922e4548991121e4348590920e41481,
  0x9812fe5f4bd9792ee5d4b99712de5b4b59692ce594b19612be574ad9592ae554a995129e534a594928e514a194127e4f49d93926e4d49993125e4b49592924e4949192123e4748d91922e4548991121e4348590920e41481,
  0x9812fe5f4bd9792ee5d4b99712de5b4b59692ce594b19612b6564ab9552a6544a794d296524a39452865049f93d2764e49b9352664c49792d2564a4939252464848f91d2364648b9152264448790d216424839052064047f,
  0x97d2f65e4bb9752e65c4b796d2d65a4b39652c6584af95d2b6564ab9552a6544a794d296524a39452865049f93d2764e49b9352624cc9792d2564a4939252464848f91d2364648b9152264448790d216424839052064047f,
  0x97d2f65e4bb9752e65c4b796d2d65a4b39652c6584af95d2b6564ab9552a6544a794d296524a39452865049f93d2764e49b9352664c49792d2564a4939252464848f91d2364648b9152264448790d21641c849052064047f,
  0x97d2f65e4bb9752e65c4b796d2d65a4b39652c6584af95d2b6564ab9552a6544a794d296524a39452865049f93d2764e49b93326a4c49792d2564a4939252464848f91d2364648b9152264448790d21242c839052064047f,
  0x97d2f65e4bb9752e65c4b796d2d65a4b39652c6584af95d2b6564ab9552a6544a794d296524a39452865049f93d2724ec9b9352664c49792d2564a4939252464848f91d2364648b9152264448790d216424839052064047f,
  0x97d2f65e4bb9752e65c4b796d2d659cb49652c6584af95d2b6564ab9552a6544a794d296524a39452865049f93d2764e49b9352664c49792d25649c949252464848f91d2364648b9152264448790d216424839052064047f,
  0x97d2f65e4bb9752e65c4b796d2d65a4b39652c6584af95d2b6564ab9552a6544a794d29252ca39452865049f93d2764e49b9352664c49792d2564a4939252464848f91d2364648b9152264448790d216424839052064047f,
  0x97d2f65e4bb9752e65c4b796d2d65a4b39652c6584af95d2b6564ab9552a6544a694f296524a39452865049f93d2764e49b9352664c49792b25a4a4939252464848f91d2364648b9152264448790d216424839052063fc80,
  0x97d2f65e4bb9752e65c4b796d2d65a4b29672c6584af95d2b6564ab9552a6544a794d296524a39452865049f93d2724ec9b9352664c49792d2564a4939252464848f91d2364648b9152264448790d216424839052064047f,
  0x97d2f65e4bb9752e65c4b796d2d65a4b39652c6584af95d2b6564aa9572a6544a794d296524a39452865049e93f2764e49b9352664c49792d2564a4939252464848f91d2364648b9152264448790d216424839052064047f]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem g19 : AllRows 739936 0 t19 := move (zs:=c19) g18 (by decide) (by decide +kernel)

private noncomputable def t20 : List Info := [
  ⟨1280,819840,(mask 1281 - 0x0)⟩,
  ⟨1279,819839,(mask 1281 - 0x2)⟩,
  ⟨1279,819838,(mask 1281 - 0x4)⟩,
  ⟨1279,819830,(mask 1281 - 0x400)⟩,
  ⟨1279,819824,(mask 1281 - 0x10000)⟩,
  ⟨1279,819811,(mask 1281 - 0x20000000)⟩,
  ⟨1279,819801,(mask 1281 - 0x8000000000)⟩,
  ⟨1279,819789,(mask 1281 - 0x8000000000000)⟩,
  ⟨1279,819766,(mask 1281 - 0x4000000000000000000)⟩,
  ⟨1279,819739,(mask 1281 - 0x20000000000000000000000000)⟩,
  ⟨1279,819711,(mask 1281 - 0x200000000000000000000000000000000)⟩,
  ⟨1279,819709,(mask 1281 - 0x800000000000000000000000000000000)⟩,
  ⟨1279,819675,(mask 1281 - 0x200000000000000000000000000000000000000000)⟩,
  ⟨1279,819638,(mask 1281 - 0x400000000000000000000000000000000000000000000000000)⟩,
  ⟨1279,819605,(mask 1281 - 0x80000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1279,819559,(mask 1281 - 0x20000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1279,819520,(mask 1281 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1279,819471,(mask 1281 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1279,819447,(mask 1281 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1279,819397,(mask 1281 - 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1279,819335,(mask 1281 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1279,819291,(mask 1281 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1279,819257,(mask 1281 - 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1279,819196,(mask 1281 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1279,819155,(mask 1281 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1279,819064,(mask 1281 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1279,819000,(mask 1281 - 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1279,818915,(mask 1281 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1279,818873,(mask 1281 - 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1279,818796,(mask 1281 - 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1279,818733,(mask 1281 - 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1279,818642,(mask 1281 - 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1279,818593,0x1ffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff⟩,
  ⟨1279,818627,((1 <<< 1346) + mask 1279 - 0x0)⟩,
  ⟨1279,818671,((1 <<< 1390) + mask 1279 - 0x0)⟩,
  ⟨1279,818804,((1 <<< 1523) + mask 1279 - 0x0)⟩,
  ⟨1279,818850,((1 <<< 1569) + mask 1279 - 0x0)⟩,
  ⟨1279,818975,((1 <<< 1694) + mask 1279 - 0x0)⟩,
  ⟨1279,819081,((1 <<< 1800) + mask 1279 - 0x0)⟩,
  ⟨1279,819139,((1 <<< 1858) + mask 1279 - 0x0)⟩,
  ⟨1279,819279,((1 <<< 1998) + mask 1279 - 0x0)⟩]

private noncomputable def c20 : List ℕ := [
  0xa013fe7f4fd9f93ee7d4f99f13de7b4f59e93ce794f19e13be774ed9d93ae754e99d139e734e59c938e714e19c137e6f4dd9b936e6d4d99b135e6b4d59a934e694d19a133e674cd99932e654c999131e634c598930e614c1,
  0xa013fe7f4fd9f93ee7d4f99f13de7b4f59e93ce794f19e13be774ed9d93ae754e99d139e734e59c938e714e19c137e6f4dd9b936e6d4d99b135e6b4d59a934e694d19a133e674cd99932e654c999131e634c598930e614c1,
  0xa013fe7f4fd9f93ee7d4f99f13de7b4f59e93ce794f19e13be774ed9d93ae754e99d139e734e59c938e714e19c137e6f4dd9b936e6d4d99b135e6b4d59a934e694d19a133e674cd99932e654c999131e634c598930e614c1,
  0xa013fe7f4fd9f93ee7d4f99f13de7b4f59e93ce794f19e13be774ed9d93ae754e99d139e734e59c938e714e19c137e6f4dd9b936e6d4d99b135e6b4d59a934e694d19a133e674cd99932e654c999131e634c598930e614c1,
  0xa013fe7f4fd9f93ee7d4f99f13de7b4f59e93ce794f19e13be774ed9d93ae754e99d139e734e59c938e714e19c137e6f4dd9b936e6d4d99b135e6b4d59a934e694d19a133e674cd99932e654c999131e634c598930e614c1,
  0xa013fe7f4fd9f93ee7d4f99f13de7b4f59e93ce794f19e13be774ed9d93ae754e99d139e734e59c938e714e19c137e6f4dd9b936e6d4d99b135e6b4d59a934e694d19a133e674cd99932e654c999131e634c598930e614c1,
  0xa013fe7f4fd9f93ee7d4f99f13de7b4f59e93ce794f19e13be774ed9d93ae754e99d139e734e59c938e714e19c137e6f4dd9b936e6d4d99b135e6b4d59a934e694d19a133e674cd99932e654c999131e634c598930e614c1,
  0xa013fe7f4fd9f93ee7d4f99f13de7b4f59e93ce794f19e13be774ed9d93ae754e99d139e734e59c938e714e19c137e6f4dd9b936e6d4d99b135e6b4d59a934e694d19a133e674cd99932e654c999131e634c598930e614c1,
  0xa013fe7f4fd9f93ee7d4f99f13de7b4f59e93ce794f19e13be774ed9d93ae754e99d139e734e59c938e714e19c137e6f4dd9b936e6d4d99b135e6b4d59a934e694d19a133e674cd99932e654c999131e634c598930e614c1,
  0xa013fe7f4fd9f93ee7d4f99f13de7b4f59e93ce794f19e13be774ed9d93ae754e99d139e734e59c938e714e19c137e6f4dd9b936e6d4d99b135e6b4d59a934e694d19a133e674cd99932e654c999131e634c598930e614c1,
  0xa013fe7f4fd9f93ee7d4f99f13de7b4f59e93ce794f19e13be774ed9d93ae754e99d139e734e59c938e714e19c137e6f4dd9b936e6d4d99b135e6b4d59a934e694d19a133e674cd99932e654c999131e634c598930e614c1,
  0xa013fe7f4fd9f93ee7d4f99f13de7b4f59e93ce794f19e13be774ed9d93ae754e99d139e734e59c938e714e19c137e6f4dd9b936e6d4d99b135e6b4d59a934e694d19a133e674cd99932e654c999131e634c598930e614c1,
  0xa013fe7f4fd9f93ee7d4f99f13de7b4f59e93ce794f19e13be774ed9d93ae754e99d139e734e59c938e714e19c137e6f4dd9b936e6d4d99b135e6b4d59a934e694d19a133e674cd99932e654c999131e634c598930e614c1,
  0xa013fe7f4fd9f93ee7d4f99f13de7b4f59e93ce794f19e13be774ed9d93ae754e99d139e734e59c938e714e19c137e6f4dd9b936e6d4d99b135e6b4d59a934e694d19a133e674cd99932e654c999131e634c598930e614c1,
  0xa013fe7f4fd9f93ee7d4f99f13de7b4f59e93ce794f19e13be774ed9d93ae754e99d139e734e59c938e714e19c137e6f4dd9b936e6d4d99b135e6b4d59a934e694d19a133e674cd99932e654c999131e634c598930e614c1,
  0xa013fe7f4fd9f93ee7d4f99f13de7b4f59e93ce794f19e13be774ed9d93ae754e99d139e734e59c938e714e19c137e6f4dd9b936e6d4d99b135e6b4d59a934e694d19a133e674cd99932e654c999131e634c598930e614c1,
  0xa013fe7f4fd9f93ee7d4f99f13de7b4f59e93ce794f19e13be774ed9d93ae754e99d139e734e59c938e714e19c137e6f4dd9b936e6d4d99b135e6b4d59a934e694d19a133e674cd99932e654c999131e634c598930e614c1,
  0xa013fe7f4fd9f93ee7d4f99f13de7b4f59e93ce794f19e13be774ed9d93ae754e99d139e734e59c938e714e19c137e6f4dd9b936e6d4d99b135e6b4d59a934e694d19a133e674cd99932e654c999131e634c598930e614c1,
  0xa013fe7f4fd9f93ee7d4f99f13de7b4f59e93ce794f19e13be774ed9d93ae754e99d139e734e59c938e714e19c137e6f4dd9b936e6d4d99b135e6b4d59a934e694d19a133e674cd99932e654c999131e634c598930e614c1,
  0xa013fe7f4fd9f93ee7d4f99f13de7b4f59e93ce794f19e13be774ed9d93ae754e99d139e734e59c938e714e19c137e6f4dd9b936e6d4d99b135e6b4d59a934e694d19a133e674cd99932e654c999131e634c598930e614c1,
  0xa013fe7f4fd9f93ee7d4f99f13de7b4f59e93ce794f19e13be774ed9d93ae754e99d139e734e59c938e714e19c137e6f4dd9b936e6d4d99b135e6b4d59a934e694d19a133e674cd99932e654c999131e634c598930e614c1,
  0xa013fe7f4fd9f93ee7d4f99f13de7b4f59e93ce794f19e13be774ed9d93ae754e99d139e734e59c938e714e19c137e6f4dd9b936e6d4d99b135e6b4d59a934e694d19a133e674cd99932e654c999131e634c598930e614c1,
  0xa013fe7f4fd9f93ee7d4f99f13de7b4f59e93ce794f19e13be774ed9d93ae754e99d139e734e59c938e714e19c137e6f4dd9b936e6d4d99b135e6b4d59a934e694d19a133e674cd99932e654c999131e634c598930e614c1,
  0xa013fe7f4fd9f93ee7d4f99f13de7b4f59e93ce794f19e13be774ed9d93ae754e99d139e734e59c938e714e19c137e6f4dd9b936e6d4d99b135e6b4d59a934e694d19a133e674cd99932e654c999131e634c598930e614c1,
  0xa013fe7f4fd9f93ee7d4f99f13de7b4f59e93ce794f19e13be774ed9d93ae754e99d139e734e59c938e714e19c137e6f4dd9b936e6d4d99b135e6b4d59a934e694d19a133e674cd99932e654c999131e634c598930e614c1,
  0xa013fe7f4fd9f93ee7d4f99f13de7b4f59e93ce794f19e13be774ed9d93ae754e99d139e734e59c938e714e19c137e6f4dd9b936e6d4d99b135e6b4d59a934e694d19a133e674cd99932e654c999131e634c598930e614c1,
  0xa013fe7f4fd9f93ee7d4f99f13de7b4f59e93ce794f19e13be774ed9d93ae754e99d139e734e59c938e714e19c137e6f4dd9b936e6d4d99b135e6b4d59a934e694d19a133e674cd99932e654c999131e634c598930e614c1,
  0xa013fe7f4fd9f93ee7d4f99f13de7b4f59e93ce794f19e13be774ed9d93ae754e99d139e734e59c938e714e19c137e6f4dd9b936e6d4d99b135e6b4d59a934e694d19a133e674cd99932e654c999131e634c598930e614c1,
  0xa013fe7f4fd9f93ee7d4f99f13de7b4f59e93ce794f19e13be774ed9d93ae754e99d139e734e59c938e714e19c137e6f4dd9b936e6d4d99b135e6b4d59a934e694d19a133e674cd99932e654c999131e634c598930e614c1,
  0xa013fe7f4fd9f93ee7d4f99f13de7b4f59e93ce794f19e13be774ed9d93ae754e99d139e734e59c938e714e19c137e6f4dd9b936e6d4d99b135e6b4d59a934e694d19a133e674cd99932e654c999131e634c598930e614c1,
  0xa013fe7f4fd9f93ee7d4f99f13de7b4f59e93ce794f19e13be774ed9d93ae754e99d139e734e59c938e714e19c137e6f4dd9b936e6d4d99b135e6b4d59a934e694d19a133e674cd99932e654c999131e634c598930e614c1,
  0xa013fe7f4fd9f93ee7d4f99f13de7b4f59e93ce794f19e13be774ed9d93ae754e99d139e734e59c938e714e19c137e6f4dd9b936e6d4d99b135e6b4d59a934e694d19a133e674cd99932e654c999131e634c598930e614c1,
  0xa013fe7f4fd9f93ee7d4f99f13de7b4f59e93ce794f19e13be774ed9d93ae754e99d139e734e59c938e714e19bd3766e4db9b53666c4d79ad3566a4d39a5346684cf99d336664cb995326644c798d316624c3985306604bf,
  0x9fd3f67e4fb9f53e67c4f79ed3d67a4f39e53c6784ef9dd3b6764eb9d53a6744e79cd396724e39c5386704df9bd3766e4db9b53666c4d79ad3566a4d39a5346684cf99d336664cb99332a644c798d316624c3985306604bf,
  0x9fd3f67e4fb9f53e67c4f79ed3d67a4f39e53c6784ef9dd3b6764eb9d53a6744e79cd396724e39c53866fce09bd3766e4db9b53666c4d79ad3566a4d39a5346684cf99d336664cb995326644c798d316624c3985306604bf,
  0x9fd3f67e4fb9f53e67c4f79ed3d67a4f39e53c6784ef9dd3b6764eb9d53a6744e79cd396724e39c5386704df9bd3766e4db9b53666c4d79ad3566a4d39a5346684cf99d336664cb995326644c798d316624c3985306604bf,
  0x9fd3f67e4fb9f53e67c4f79ed3d67a4f39e53c6784ef9dd3b6764eb9d53a6744e79cd396724e39c5386704df9bd3766e4db9b53666c4d79ad3566a4d39a5346684cf99d336664cb995326644c798d316624c3985306604bf,
  0x9fd3f67e4fb9f53e67c4f79ed3d67a4f39e53c6784ef9dd3b6764eb9d53a6744e79cd396724e39c5386704df9bd3766e4db9b53666c4d79ad3566a4d39a5346684cf99d336664cb995326644c798d316624c3985306604bf,
  0x9fd3f67e4fb9f53e67c4f79ed3d67a4f39e53c6784ef9dd3b6764eb9d53a6744e79cd396724e39c5386704df9bd3766e4db9b336a6c4d79ad3566a4d39a5346684cf99d336664cb995326644c798d316624c3985306604bf,
  0x9fd3f67e4fb9f53e67c4f69ef3d67a4f39e53c6784ef9dd3b6764eb9d53a6744e79cd396724e39c5386704df9bd3766e4db9b53666c4d79ad3566a4d39a5346684cf99d336664cb995326644c798d31661cc4985306604bf,
  0x9fd3f67e4fb9f53e27ccf79ed3d67a4f39e53c6784ef9dd3b6764eb9d53a6744e79cd396724e29c7386704df9bd3766e4db9b53666c4d79ad3566a4d39a5346684cf99d336664cb995326644c798d31661cc4985306604bf]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem g20 : AllRows 819840 0 t20 := move (zs:=c20) g19 (by decide) (by decide +kernel)

private noncomputable def t21 : List Info := [
  ⟨1344,903840,(mask 1345 - 0x0)⟩,
  ⟨1343,903839,(mask 1345 - 0x2)⟩,
  ⟨1343,903838,(mask 1345 - 0x4)⟩,
  ⟨1343,903830,(mask 1345 - 0x400)⟩,
  ⟨1343,903824,(mask 1345 - 0x10000)⟩,
  ⟨1343,903811,(mask 1345 - 0x20000000)⟩,
  ⟨1343,903801,(mask 1345 - 0x8000000000)⟩,
  ⟨1343,903789,(mask 1345 - 0x8000000000000)⟩,
  ⟨1343,903766,(mask 1345 - 0x4000000000000000000)⟩,
  ⟨1343,903739,(mask 1345 - 0x20000000000000000000000000)⟩,
  ⟨1343,903711,(mask 1345 - 0x200000000000000000000000000000000)⟩,
  ⟨1343,903709,(mask 1345 - 0x800000000000000000000000000000000)⟩,
  ⟨1343,903675,(mask 1345 - 0x200000000000000000000000000000000000000000)⟩,
  ⟨1343,903638,(mask 1345 - 0x400000000000000000000000000000000000000000000000000)⟩,
  ⟨1343,903605,(mask 1345 - 0x80000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1343,903559,(mask 1345 - 0x20000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1343,903520,(mask 1345 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1343,903471,(mask 1345 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1343,903447,(mask 1345 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1343,903397,(mask 1345 - 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1343,903335,(mask 1345 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1343,903291,(mask 1345 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1343,903257,(mask 1345 - 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1343,903196,(mask 1345 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1343,903155,(mask 1345 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1343,903064,(mask 1345 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1343,903000,(mask 1345 - 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1343,902915,(mask 1345 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1343,902873,(mask 1345 - 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1343,902796,(mask 1345 - 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1343,902733,(mask 1345 - 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1343,902642,(mask 1345 - 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1343,902593,(mask 1345 - 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1343,902499,((1 <<< 1346) + mask 1343 - 0x0)⟩,
  ⟨1343,902543,((1 <<< 1390) + mask 1343 - 0x0)⟩,
  ⟨1343,902676,((1 <<< 1523) + mask 1343 - 0x0)⟩,
  ⟨1343,902722,((1 <<< 1569) + mask 1343 - 0x0)⟩,
  ⟨1343,902847,((1 <<< 1694) + mask 1343 - 0x0)⟩,
  ⟨1343,902953,((1 <<< 1800) + mask 1343 - 0x0)⟩,
  ⟨1343,903011,((1 <<< 1858) + mask 1343 - 0x0)⟩,
  ⟨1343,903151,((1 <<< 1998) + mask 1343 - 0x0)⟩]

private noncomputable def c21 : List ℕ := [
  0xa814fe9f53da794ee9d539a714de9b535a694ce99531a614be9752da594ae95529a5149e93525a4948e91521a4147e8f51da3946e8d519a3145e8b515a2944e89511a2143e8750da1942e85509a1141e83505a0940e81501,
  0xa814fe9f53da794ee9d539a714de9b535a694ce99531a614be9752da594ae95529a5149e93525a4948e91521a4147e8f51da3946e8d519a3145e8b515a2944e89511a2143e8750da1942e85509a1141e83505a0940e81501,
  0xa814fe9f53da794ee9d539a714de9b535a694ce99531a614be9752da594ae95529a5149e93525a4948e91521a4147e8f51da3946e8d519a3145e8b515a2944e89511a2143e8750da1942e85509a1141e83505a0940e81501,
  0xa814fe9f53da794ee9d539a714de9b535a694ce99531a614be9752da594ae95529a5149e93525a4948e91521a4147e8f51da3946e8d519a3145e8b515a2944e89511a2143e8750da1942e85509a1141e83505a0940e81501,
  0xa814fe9f53da794ee9d539a714de9b535a694ce99531a614be9752da594ae95529a5149e93525a4948e91521a4147e8f51da3946e8d519a3145e8b515a2944e89511a2143e8750da1942e85509a1141e83505a0940e81501,
  0xa814fe9f53da794ee9d539a714de9b535a694ce99531a614be9752da594ae95529a5149e93525a4948e91521a4147e8f51da3946e8d519a3145e8b515a2944e89511a2143e8750da1942e85509a1141e83505a0940e81501,
  0xa814fe9f53da794ee9d539a714de9b535a694ce99531a614be9752da594ae95529a5149e93525a4948e91521a4147e8f51da3946e8d519a3145e8b515a2944e89511a2143e8750da1942e85509a1141e83505a0940e81501,
  0xa814fe9f53da794ee9d539a714de9b535a694ce99531a614be9752da594ae95529a5149e93525a4948e91521a4147e8f51da3946e8d519a3145e8b515a2944e89511a2143e8750da1942e85509a1141e83505a0940e81501,
  0xa814fe9f53da794ee9d539a714de9b535a694ce99531a614be9752da594ae95529a5149e93525a4948e91521a4147e8f51da3946e8d519a3145e8b515a2944e89511a2143e8750da1942e85509a1141e83505a0940e81501,
  0xa814fe9f53da794ee9d539a714de9b535a694ce99531a614be9752da594ae95529a5149e93525a4948e91521a4147e8f51da3946e8d519a3145e8b515a2944e89511a2143e8750da1942e85509a1141e83505a0940e81501,
  0xa814fe9f53da794ee9d539a714de9b535a694ce99531a614be9752da594ae95529a5149e93525a4948e91521a4147e8f51da3946e8d519a3145e8b515a2944e89511a2143e8750da1942e85509a1141e83505a0940e81501,
  0xa814fe9f53da794ee9d539a714de9b535a694ce99531a614be9752da594ae95529a5149e93525a4948e91521a4147e8f51da3946e8d519a3145e8b515a2944e89511a2143e8750da1942e85509a1141e83505a0940e81501,
  0xa814fe9f53da794ee9d539a714de9b535a694ce99531a614be9752da594ae95529a5149e93525a4948e91521a4147e8f51da3946e8d519a3145e8b515a2944e89511a2143e8750da1942e85509a1141e83505a0940e81501,
  0xa814fe9f53da794ee9d539a714de9b535a694ce99531a614be9752da594ae95529a5149e93525a4948e91521a4147e8f51da3946e8d519a3145e8b515a2944e89511a2143e8750da1942e85509a1141e83505a0940e81501,
  0xa814fe9f53da794ee9d539a714de9b535a694ce99531a614be9752da594ae95529a5149e93525a4948e91521a4147e8f51da3946e8d519a3145e8b515a2944e89511a2143e8750da1942e85509a1141e83505a0940e81501,
  0xa814fe9f53da794ee9d539a714de9b535a694ce99531a614be9752da594ae95529a5149e93525a4948e91521a4147e8f51da3946e8d519a3145e8b515a2944e89511a2143e8750da1942e85509a1141e83505a0940e81501,
  0xa814fe9f53da794ee9d539a714de9b535a694ce99531a614be9752da594ae95529a5149e93525a4948e91521a4147e8f51da3946e8d519a3145e8b515a2944e89511a2143e8750da1942e85509a1141e83505a0940e81501,
  0xa814fe9f53da794ee9d539a714de9b535a694ce99531a614be9752da594ae95529a5149e93525a4948e91521a4147e8f51da3946e8d519a3145e8b515a2944e89511a2143e8750da1942e85509a1141e83505a0940e81501,
  0xa814fe9f53da794ee9d539a714de9b535a694ce99531a614be9752da594ae95529a5149e93525a4948e91521a4147e8f51da3946e8d519a3145e8b515a2944e89511a2143e8750da1942e85509a1141e83505a0940e81501,
  0xa814fe9f53da794ee9d539a714de9b535a694ce99531a614be9752da594ae95529a5149e93525a4948e91521a4147e8f51da3946e8d519a3145e8b515a2944e89511a2143e8750da1942e85509a1141e83505a0940e81501,
  0xa814fe9f53da794ee9d539a714de9b535a694ce99531a614be9752da594ae95529a5149e93525a4948e91521a4147e8f51da3946e8d519a3145e8b515a2944e89511a2143e8750da1942e85509a1141e83505a0940e81501,
  0xa814fe9f53da794ee9d539a714de9b535a694ce99531a614be9752da594ae95529a5149e93525a4948e91521a4147e8f51da3946e8d519a3145e8b515a2944e89511a2143e8750da1942e85509a1141e83505a0940e81501,
  0xa814fe9f53da794ee9d539a714de9b535a694ce99531a614be9752da594ae95529a5149e93525a4948e91521a4147e8f51da3946e8d519a3145e8b515a2944e89511a2143e8750da1942e85509a1141e83505a0940e81501,
  0xa814fe9f53da794ee9d539a714de9b535a694ce99531a614be9752da594ae95529a5149e93525a4948e91521a4147e8f51da3946e8d519a3145e8b515a2944e89511a2143e8750da1942e85509a1141e83505a0940e81501,
  0xa814fe9f53da794ee9d539a714de9b535a694ce99531a614be9752da594ae95529a5149e93525a4948e91521a4147e8f51da3946e8d519a3145e8b515a2944e89511a2143e8750da1942e85509a1141e83505a0940e81501,
  0xa814fe9f53da794ee9d539a714de9b535a694ce99531a614be9752da594ae95529a5149e93525a4948e91521a4147e8f51da3946e8d519a3145e8b515a2944e89511a2143e8750da1942e85509a1141e83505a0940e81501,
  0xa814fe9f53da794ee9d539a714de9b535a694ce99531a614be9752da594ae95529a5149e93525a4948e91521a4147e8f51da3946e8d519a3145e8b515a2944e89511a2143e8750da1942e85509a1141e83505a0940e81501,
  0xa814fe9f53da794ee9d539a714de9b535a694ce99531a614be9752da594ae95529a5149e93525a4948e91521a4147e8f51da3946e8d519a3145e8b515a2944e89511a2143e8750da1942e85509a1141e83505a0940e81501,
  0xa814fe9f53da794ee9d539a714de9b535a694ce99531a614be9752da594ae95529a5149e93525a4948e91521a4147e8f51da3946e8d519a3145e8b515a2944e89511a2143e8750da1942e85509a1141e83505a0940e81501,
  0xa814fe9f53da794ee9d539a714de9b535a694ce99531a614be9752da594ae95529a5149e93525a4948e91521a4147e8f51da3946e8d519a3145e8b515a2944e89511a2143e8750da1942e85509a1141e83505a0940e81501,
  0xa814fe9f53da794ee9d539a714de9b535a694ce99531a614be9752da594ae95529a5149e93525a4948e91521a4147e8f51da3946e8d519a3145e8b515a2944e89511a2143e8750da1942e85509a1141e83505a0940e81501,
  0xa814fe9f53da794ee9d539a714de9b535a694ce99531a614be9752da594ae95529a5149e93525a4948e91521a4147e8f51da3946e8d519a3145e8b515a2944e89511a2143e8750da1942e85509a1141e83505a0940e81501,
  0xa814fe9f53da794ee9d539a714de9b535a694ce99531a614be9752da594ae95529a5149e93525a4948e91521a4147e8f51da3946e8d519a3145e8b515a2944e89511a2143e8750da1942e85509a1141e83505a0940e81501,
  0xa7d4f69e53ba754e69c537a6d4d69a533a654c69852fa5d4b69652ba554a694527a4d49692523a454869051fa3d4768e51ba354668c517a2d4568a513a2544687d10a1d4368650ba1542684507a0d41682503a05406804ff,
  0xa7d4f69e53ba754e69c537a6d4d69a533a654c69852fa5d4b69652ba554a694527a4b49a92523a454869051fa3d4768e51ba354668c517a2d4568a513a254468850fa1d4368650ba1542684507a0d41682503a05406804ff,
  0xa7d4f69e53ba754e69c537a6d4d69a533a654c69852fa5d4b69652ba554a694527a4d49692523a454869051fa3d4768e51ba354668c517a2d4568a513a254468850fa1d4368650ba1542684507a0d41682502a07406804ff,
  0xa7d4f69e53ba754e69c537a6d4d69a533a654c69852fa5d4b69652ba554a694527a4d49692523a454869051fa3d4768e51ba3346a8c517a2d4568a513a254468850fa1d4368650ba1542684507a0d41682503a05406804ff,
  0xa7d4f69e53ba754e69c537a6d4d69a533a634ca9852fa5d4b69652ba554a694527a4d49692523a454869051fa3d4728ed1ba354668c517a2d4568a513a254468850fa1d4368650ba1542684507a0d41682503a05406804ff,
  0xa7d4f69e53ba754e69c537a6d4d69a533a654c69852fa5d4b69652ba554a694527a4d49692523a454869051fa3d4768e51ba354668c517a2d4568a513a254468850fa1d4368650ba1542684507a0d41682503a05406804ff,
  0xa7d4f69e53ba754e69c537a6d4d69a533a654c69852fa5d4b69652ba554a694527a4d49692523a454869051fa3d4768e51ba354668c517a2d4568a513a254468850fa1d4368650ba1542684507a0d41682503a05406804ff,
  0xa7d4f29ed3ba754e69c537a6d4d69a533a654c69852fa5d4b69652ba554a694527a4d49692523a454869051fa3d4768e51ba354668c517a2d4568a513a254468850fa1d4368650ba1342a84507a0d41682503a05406804ff]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem g21 : AllRows 903840 0 t21 := move (zs:=c21) g20 (by decide) (by decide +kernel)

private noncomputable def t22 : List Info := [
  ⟨1408,991936,(mask 1409 - 0x0)⟩,
  ⟨1407,991935,(mask 1409 - 0x2)⟩,
  ⟨1407,991934,(mask 1409 - 0x4)⟩,
  ⟨1407,991926,(mask 1409 - 0x400)⟩,
  ⟨1407,991920,(mask 1409 - 0x10000)⟩,
  ⟨1407,991907,(mask 1409 - 0x20000000)⟩,
  ⟨1407,991897,(mask 1409 - 0x8000000000)⟩,
  ⟨1407,991885,(mask 1409 - 0x8000000000000)⟩,
  ⟨1407,991862,(mask 1409 - 0x4000000000000000000)⟩,
  ⟨1407,991835,(mask 1409 - 0x20000000000000000000000000)⟩,
  ⟨1407,991807,(mask 1409 - 0x200000000000000000000000000000000)⟩,
  ⟨1407,991805,(mask 1409 - 0x800000000000000000000000000000000)⟩,
  ⟨1407,991771,(mask 1409 - 0x200000000000000000000000000000000000000000)⟩,
  ⟨1407,991734,(mask 1409 - 0x400000000000000000000000000000000000000000000000000)⟩,
  ⟨1407,991701,(mask 1409 - 0x80000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1407,991655,(mask 1409 - 0x20000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1407,991616,(mask 1409 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1407,991567,(mask 1409 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1407,991543,(mask 1409 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1407,991493,(mask 1409 - 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1407,991431,(mask 1409 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1407,991387,(mask 1409 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1407,991353,(mask 1409 - 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1407,991292,(mask 1409 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1407,991251,(mask 1409 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1407,991160,(mask 1409 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1407,991096,(mask 1409 - 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1407,991011,(mask 1409 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1407,990969,(mask 1409 - 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1407,990892,(mask 1409 - 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1407,990829,(mask 1409 - 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1407,990738,(mask 1409 - 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1407,990689,(mask 1409 - 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1407,990591,(mask 1409 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1407,990547,0x1ffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff⟩,
  ⟨1407,990644,((1 <<< 1523) + mask 1407 - 0x0)⟩,
  ⟨1407,990690,((1 <<< 1569) + mask 1407 - 0x0)⟩,
  ⟨1407,990815,((1 <<< 1694) + mask 1407 - 0x0)⟩,
  ⟨1407,990921,((1 <<< 1800) + mask 1407 - 0x0)⟩,
  ⟨1407,990979,((1 <<< 1858) + mask 1407 - 0x0)⟩,
  ⟨1407,991119,((1 <<< 1998) + mask 1407 - 0x0)⟩]

private noncomputable def c22 : List ℕ := [
  0xb015febf57daf95eebd579af15debb575ae95ceb9571ae15beb756dad95aeb5569ad159eb3565ac958eb1561ac157eaf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541,
  0xb015febf57daf95eebd579af15debb575ae95ceb9571ae15beb756dad95aeb5569ad159eb3565ac958eb1561ac157eaf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541,
  0xb015febf57daf95eebd579af15debb575ae95ceb9571ae15beb756dad95aeb5569ad159eb3565ac958eb1561ac157eaf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541,
  0xb015febf57daf95eebd579af15debb575ae95ceb9571ae15beb756dad95aeb5569ad159eb3565ac958eb1561ac157eaf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541,
  0xb015febf57daf95eebd579af15debb575ae95ceb9571ae15beb756dad95aeb5569ad159eb3565ac958eb1561ac157eaf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541,
  0xb015febf57daf95eebd579af15debb575ae95ceb9571ae15beb756dad95aeb5569ad159eb3565ac958eb1561ac157eaf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541,
  0xb015febf57daf95eebd579af15debb575ae95ceb9571ae15beb756dad95aeb5569ad159eb3565ac958eb1561ac157eaf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541,
  0xb015febf57daf95eebd579af15debb575ae95ceb9571ae15beb756dad95aeb5569ad159eb3565ac958eb1561ac157eaf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541,
  0xb015febf57daf95eebd579af15debb575ae95ceb9571ae15beb756dad95aeb5569ad159eb3565ac958eb1561ac157eaf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541,
  0xb015febf57daf95eebd579af15debb575ae95ceb9571ae15beb756dad95aeb5569ad159eb3565ac958eb1561ac157eaf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541,
  0xb015febf57daf95eebd579af15debb575ae95ceb9571ae15beb756dad95aeb5569ad159eb3565ac958eb1561ac157eaf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541,
  0xb015febf57daf95eebd579af15debb575ae95ceb9571ae15beb756dad95aeb5569ad159eb3565ac958eb1561ac157eaf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541,
  0xb015febf57daf95eebd579af15debb575ae95ceb9571ae15beb756dad95aeb5569ad159eb3565ac958eb1561ac157eaf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541,
  0xb015febf57daf95eebd579af15debb575ae95ceb9571ae15beb756dad95aeb5569ad159eb3565ac958eb1561ac157eaf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541,
  0xb015febf57daf95eebd579af15debb575ae95ceb9571ae15beb756dad95aeb5569ad159eb3565ac958eb1561ac157eaf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541,
  0xb015febf57daf95eebd579af15debb575ae95ceb9571ae15beb756dad95aeb5569ad159eb3565ac958eb1561ac157eaf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541,
  0xb015febf57daf95eebd579af15debb575ae95ceb9571ae15beb756dad95aeb5569ad159eb3565ac958eb1561ac157eaf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541,
  0xb015febf57daf95eebd579af15debb575ae95ceb9571ae15beb756dad95aeb5569ad159eb3565ac958eb1561ac157eaf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541,
  0xb015febf57daf95eebd579af15debb575ae95ceb9571ae15beb756dad95aeb5569ad159eb3565ac958eb1561ac157eaf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541,
  0xb015febf57daf95eebd579af15debb575ae95ceb9571ae15beb756dad95aeb5569ad159eb3565ac958eb1561ac157eaf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541,
  0xb015febf57daf95eebd579af15debb575ae95ceb9571ae15beb756dad95aeb5569ad159eb3565ac958eb1561ac157eaf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541,
  0xb015febf57daf95eebd579af15debb575ae95ceb9571ae15beb756dad95aeb5569ad159eb3565ac958eb1561ac157eaf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541,
  0xb015febf57daf95eebd579af15debb575ae95ceb9571ae15beb756dad95aeb5569ad159eb3565ac958eb1561ac157eaf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541,
  0xb015febf57daf95eebd579af15debb575ae95ceb9571ae15beb756dad95aeb5569ad159eb3565ac958eb1561ac157eaf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541,
  0xb015febf57daf95eebd579af15debb575ae95ceb9571ae15beb756dad95aeb5569ad159eb3565ac958eb1561ac157eaf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541,
  0xb015febf57daf95eebd579af15debb575ae95ceb9571ae15beb756dad95aeb5569ad159eb3565ac958eb1561ac157eaf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541,
  0xb015febf57daf95eebd579af15debb575ae95ceb9571ae15beb756dad95aeb5569ad159eb3565ac958eb1561ac157eaf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541,
  0xb015febf57daf95eebd579af15debb575ae95ceb9571ae15beb756dad95aeb5569ad159eb3565ac958eb1561ac157eaf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541,
  0xb015febf57daf95eebd579af15debb575ae95ceb9571ae15beb756dad95aeb5569ad159eb3565ac958eb1561ac157eaf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541,
  0xb015febf57daf95eebd579af15debb575ae95ceb9571ae15beb756dad95aeb5569ad159eb3565ac958eb1561ac157eaf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541,
  0xb015febf57daf95eebd579af15debb575ae95ceb9571ae15beb756dad95aeb5569ad159eb3565ac958eb1561ac157eaf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541,
  0xb015febf57daf95eebd579af15debb575ae95ceb9571ae15beb756dad95aeb5569ad159eb3565ac958eb1561ac157eaf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541,
  0xb015febf57daf95eebd579af15debb575ae95ceb9571ae15beb756dad95aeb5569ad159eb3565ac958eb1561ac157eaf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea1541,
  0xb015febf57daf95eebd579af15debb575ae95ceb9571ae15beb756dad95aeb5569ad159eb3565ac958eb1561ac157eaf55dab956ead559ab155eab555aa954ea9551aa153ea754da9952ea5549a9151ea3545a8950ea053f,
  0xb015febf57daf95eebd579af15debb575ae95ceb9571ae15beb656bad55a6b4567acd596b2563ac5586b055fabd576ae55bab5566ac556aaf556aa553aa5546a854fa9d536a654ba95526a4547a8d516a2543a85506a053f,
  0xafd5f6be57baf55e6bc577aed5d6ba573ae55c6b856fadd5b6b656bad55a6b4567acd596b2563ac5586b055fabd576ae55bab5566ac557aad556aa553aa5546a7d50a9d536a654ba95526a4547a8d516a2543a85506a053f,
  0xafd5f6be57baf55e6bc577aed5d6ba573ae55c6b856fadd5b6b656bad55a6b4566acf596b2563ac5586b055fabd576ae55bab5566ac557aad556aa553aa5546a854fa9d536a654ba95526a4547a8d516a2543a85506a053f,
  0xafd5f6be57baf55e6bbd78aed5d6ba573ae55c6b856fadd5b6b656bad55a6b4567acd596b2563ac5586b055fabd576ae55bab5566ac557aad556aa553aa5546a854fa9d536a654ba95526a4547a8d516a2543a85506a053f,
  0xafd5f6be57baf55e6bc577aed5d6ba573ae55c6b856fadd5b6b656bad55a6b4566acf596b2563ac5586b055fabd576ae55bab5566ac557aad556aa553aa354aa854fa9d536a654ba95526a4547a8d516a2543a85506a053f,
  0xafd5f6be57baf55e6bc577aed5d6ba573ae55c6b856eadf5b6b656bad55a6b4567acd596b2563ac5586b055fabd576ae55bab5566ac557aad556aa553aa5546a854fa9d536a654ba95526a4547a8d516a2543a85506a053f,
  0xafd5f6be57baf55e6bc577aed5d6ba573ae55c6b856fadd5b6b656bad55a6b4567acd596b2563ac5586b055fabd576ae55bab5566ac557aad556aa553aa5546a854fa9d536a654ba95526a4547a8d516a2543a85506a053f]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem g22 : AllRows 991936 0 t22 := move (zs:=c22) g21 (by decide) (by decide +kernel)

private noncomputable def t23 : List Info := [
  ⟨1472,1084128,(mask 1473 - 0x0)⟩,
  ⟨1471,1084127,(mask 1473 - 0x2)⟩,
  ⟨1471,1084126,(mask 1473 - 0x4)⟩,
  ⟨1471,1084118,(mask 1473 - 0x400)⟩,
  ⟨1471,1084112,(mask 1473 - 0x10000)⟩,
  ⟨1471,1084099,(mask 1473 - 0x20000000)⟩,
  ⟨1471,1084089,(mask 1473 - 0x8000000000)⟩,
  ⟨1471,1084077,(mask 1473 - 0x8000000000000)⟩,
  ⟨1471,1084054,(mask 1473 - 0x4000000000000000000)⟩,
  ⟨1471,1084027,(mask 1473 - 0x20000000000000000000000000)⟩,
  ⟨1471,1083999,(mask 1473 - 0x200000000000000000000000000000000)⟩,
  ⟨1471,1083997,(mask 1473 - 0x800000000000000000000000000000000)⟩,
  ⟨1471,1083963,(mask 1473 - 0x200000000000000000000000000000000000000000)⟩,
  ⟨1471,1083926,(mask 1473 - 0x400000000000000000000000000000000000000000000000000)⟩,
  ⟨1471,1083893,(mask 1473 - 0x80000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1471,1083847,(mask 1473 - 0x20000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1471,1083808,(mask 1473 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1471,1083759,(mask 1473 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1471,1083735,(mask 1473 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1471,1083685,(mask 1473 - 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1471,1083623,(mask 1473 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1471,1083579,(mask 1473 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1471,1083545,(mask 1473 - 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1471,1083484,(mask 1473 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1471,1083443,(mask 1473 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1471,1083352,(mask 1473 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1471,1083288,(mask 1473 - 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1471,1083203,(mask 1473 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1471,1083161,(mask 1473 - 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1471,1083084,(mask 1473 - 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1471,1083021,(mask 1473 - 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1471,1082930,(mask 1473 - 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1471,1082881,(mask 1473 - 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1471,1082783,(mask 1473 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1471,1082739,(mask 1473 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1471,1082708,((1 <<< 1523) + mask 1471 - 0x0)⟩,
  ⟨1471,1082754,((1 <<< 1569) + mask 1471 - 0x0)⟩,
  ⟨1471,1082879,((1 <<< 1694) + mask 1471 - 0x0)⟩,
  ⟨1471,1082985,((1 <<< 1800) + mask 1471 - 0x0)⟩,
  ⟨1471,1083043,((1 <<< 1858) + mask 1471 - 0x0)⟩,
  ⟨1471,1083183,((1 <<< 1998) + mask 1471 - 0x0)⟩]

private noncomputable def c23 : List ℕ := [
  0xb816fedf5bdb796eedd5b9b716dedb5b5b696ced95b1b616bed75adb596aed55a9b5169ed35a5b4968ed15a1b4167ecf59db3966ecd599b3165ecb595b2964ec9591b2163ec758db1962ec5589b1161ec3585b0960ec1581,
  0xb816fedf5bdb796eedd5b9b716dedb5b5b696ced95b1b616bed75adb596aed55a9b5169ed35a5b4968ed15a1b4167ecf59db3966ecd599b3165ecb595b2964ec9591b2163ec758db1962ec5589b1161ec3585b0960ec1581,
  0xb816fedf5bdb796eedd5b9b716dedb5b5b696ced95b1b616bed75adb596aed55a9b5169ed35a5b4968ed15a1b4167ecf59db3966ecd599b3165ecb595b2964ec9591b2163ec758db1962ec5589b1161ec3585b0960ec1581,
  0xb816fedf5bdb796eedd5b9b716dedb5b5b696ced95b1b616bed75adb596aed55a9b5169ed35a5b4968ed15a1b4167ecf59db3966ecd599b3165ecb595b2964ec9591b2163ec758db1962ec5589b1161ec3585b0960ec1581,
  0xb816fedf5bdb796eedd5b9b716dedb5b5b696ced95b1b616bed75adb596aed55a9b5169ed35a5b4968ed15a1b4167ecf59db3966ecd599b3165ecb595b2964ec9591b2163ec758db1962ec5589b1161ec3585b0960ec1581,
  0xb816fedf5bdb796eedd5b9b716dedb5b5b696ced95b1b616bed75adb596aed55a9b5169ed35a5b4968ed15a1b4167ecf59db3966ecd599b3165ecb595b2964ec9591b2163ec758db1962ec5589b1161ec3585b0960ec1581,
  0xb816fedf5bdb796eedd5b9b716dedb5b5b696ced95b1b616bed75adb596aed55a9b5169ed35a5b4968ed15a1b4167ecf59db3966ecd599b3165ecb595b2964ec9591b2163ec758db1962ec5589b1161ec3585b0960ec1581,
  0xb816fedf5bdb796eedd5b9b716dedb5b5b696ced95b1b616bed75adb596aed55a9b5169ed35a5b4968ed15a1b4167ecf59db3966ecd599b3165ecb595b2964ec9591b2163ec758db1962ec5589b1161ec3585b0960ec1581,
  0xb816fedf5bdb796eedd5b9b716dedb5b5b696ced95b1b616bed75adb596aed55a9b5169ed35a5b4968ed15a1b4167ecf59db3966ecd599b3165ecb595b2964ec9591b2163ec758db1962ec5589b1161ec3585b0960ec1581,
  0xb816fedf5bdb796eedd5b9b716dedb5b5b696ced95b1b616bed75adb596aed55a9b5169ed35a5b4968ed15a1b4167ecf59db3966ecd599b3165ecb595b2964ec9591b2163ec758db1962ec5589b1161ec3585b0960ec1581,
  0xb816fedf5bdb796eedd5b9b716dedb5b5b696ced95b1b616bed75adb596aed55a9b5169ed35a5b4968ed15a1b4167ecf59db3966ecd599b3165ecb595b2964ec9591b2163ec758db1962ec5589b1161ec3585b0960ec1581,
  0xb816fedf5bdb796eedd5b9b716dedb5b5b696ced95b1b616bed75adb596aed55a9b5169ed35a5b4968ed15a1b4167ecf59db3966ecd599b3165ecb595b2964ec9591b2163ec758db1962ec5589b1161ec3585b0960ec1581,
  0xb816fedf5bdb796eedd5b9b716dedb5b5b696ced95b1b616bed75adb596aed55a9b5169ed35a5b4968ed15a1b4167ecf59db3966ecd599b3165ecb595b2964ec9591b2163ec758db1962ec5589b1161ec3585b0960ec1581,
  0xb816fedf5bdb796eedd5b9b716dedb5b5b696ced95b1b616bed75adb596aed55a9b5169ed35a5b4968ed15a1b4167ecf59db3966ecd599b3165ecb595b2964ec9591b2163ec758db1962ec5589b1161ec3585b0960ec1581,
  0xb816fedf5bdb796eedd5b9b716dedb5b5b696ced95b1b616bed75adb596aed55a9b5169ed35a5b4968ed15a1b4167ecf59db3966ecd599b3165ecb595b2964ec9591b2163ec758db1962ec5589b1161ec3585b0960ec1581,
  0xb816fedf5bdb796eedd5b9b716dedb5b5b696ced95b1b616bed75adb596aed55a9b5169ed35a5b4968ed15a1b4167ecf59db3966ecd599b3165ecb595b2964ec9591b2163ec758db1962ec5589b1161ec3585b0960ec1581,
  0xb816fedf5bdb796eedd5b9b716dedb5b5b696ced95b1b616bed75adb596aed55a9b5169ed35a5b4968ed15a1b4167ecf59db3966ecd599b3165ecb595b2964ec9591b2163ec758db1962ec5589b1161ec3585b0960ec1581,
  0xb816fedf5bdb796eedd5b9b716dedb5b5b696ced95b1b616bed75adb596aed55a9b5169ed35a5b4968ed15a1b4167ecf59db3966ecd599b3165ecb595b2964ec9591b2163ec758db1962ec5589b1161ec3585b0960ec1581,
  0xb816fedf5bdb796eedd5b9b716dedb5b5b696ced95b1b616bed75adb596aed55a9b5169ed35a5b4968ed15a1b4167ecf59db3966ecd599b3165ecb595b2964ec9591b2163ec758db1962ec5589b1161ec3585b0960ec1581,
  0xb816fedf5bdb796eedd5b9b716dedb5b5b696ced95b1b616bed75adb596aed55a9b5169ed35a5b4968ed15a1b4167ecf59db3966ecd599b3165ecb595b2964ec9591b2163ec758db1962ec5589b1161ec3585b0960ec1581,
  0xb816fedf5bdb796eedd5b9b716dedb5b5b696ced95b1b616bed75adb596aed55a9b5169ed35a5b4968ed15a1b4167ecf59db3966ecd599b3165ecb595b2964ec9591b2163ec758db1962ec5589b1161ec3585b0960ec1581,
  0xb816fedf5bdb796eedd5b9b716dedb5b5b696ced95b1b616bed75adb596aed55a9b5169ed35a5b4968ed15a1b4167ecf59db3966ecd599b3165ecb595b2964ec9591b2163ec758db1962ec5589b1161ec3585b0960ec1581,
  0xb816fedf5bdb796eedd5b9b716dedb5b5b696ced95b1b616bed75adb596aed55a9b5169ed35a5b4968ed15a1b4167ecf59db3966ecd599b3165ecb595b2964ec9591b2163ec758db1962ec5589b1161ec3585b0960ec1581,
  0xb816fedf5bdb796eedd5b9b716dedb5b5b696ced95b1b616bed75adb596aed55a9b5169ed35a5b4968ed15a1b4167ecf59db3966ecd599b3165ecb595b2964ec9591b2163ec758db1962ec5589b1161ec3585b0960ec1581,
  0xb816fedf5bdb796eedd5b9b716dedb5b5b696ced95b1b616bed75adb596aed55a9b5169ed35a5b4968ed15a1b4167ecf59db3966ecd599b3165ecb595b2964ec9591b2163ec758db1962ec5589b1161ec3585b0960ec1581,
  0xb816fedf5bdb796eedd5b9b716dedb5b5b696ced95b1b616bed75adb596aed55a9b5169ed35a5b4968ed15a1b4167ecf59db3966ecd599b3165ecb595b2964ec9591b2163ec758db1962ec5589b1161ec3585b0960ec1581,
  0xb816fedf5bdb796eedd5b9b716dedb5b5b696ced95b1b616bed75adb596aed55a9b5169ed35a5b4968ed15a1b4167ecf59db3966ecd599b3165ecb595b2964ec9591b2163ec758db1962ec5589b1161ec3585b0960ec1581,
  0xb816fedf5bdb796eedd5b9b716dedb5b5b696ced95b1b616bed75adb596aed55a9b5169ed35a5b4968ed15a1b4167ecf59db3966ecd599b3165ecb595b2964ec9591b2163ec758db1962ec5589b1161ec3585b0960ec1581,
  0xb816fedf5bdb796eedd5b9b716dedb5b5b696ced95b1b616bed75adb596aed55a9b5169ed35a5b4968ed15a1b4167ecf59db3966ecd599b3165ecb595b2964ec9591b2163ec758db1962ec5589b1161ec3585b0960ec1581,
  0xb816fedf5bdb796eedd5b9b716dedb5b5b696ced95b1b616bed75adb596aed55a9b5169ed35a5b4968ed15a1b4167ecf59db3966ecd599b3165ecb595b2964ec9591b2163ec758db1962ec5589b1161ec3585b0960ec1581,
  0xb816fedf5bdb796eedd5b9b716dedb5b5b696ced95b1b616bed75adb596aed55a9b5169ed35a5b4968ed15a1b4167ecf59db3966ecd599b3165ecb595b2964ec9591b2163ec758db1962ec5589b1161ec3585b0960ec1581,
  0xb816fedf5bdb796eedd5b9b716dedb5b5b696ced95b1b616bed75adb596aed55a9b5169ed35a5b4968ed15a1b4167ecf59db3966ecd599b3165ecb595b2964ec9591b2163ec758db1962ec5589b1161ec3585b0960ec1581,
  0xb816fedf5bdb796eedd5b9b716dedb5b5b696ced95b1b616bed75adb596aed55a9b5169ed35a5b4968ed15a1b4167ecf59db3966ecd599b3165ecb595b2964ec9591b2163ec758db1962ec5589b1161ec3585b0960ec1581,
  0xb816fedf5bdb796eedd5b9b716dedb5b5b696ced95b1b616bed75adb596aed55a9b5169ed35a5b4968ed15a1b4167ecf59db3966ecd599b3165ecb595b2964ec9591b2163ec758db1962ec5589b1161ec3585b0960ec1581,
  0xb816fedf5bdb796eedd5b9b716dedb5b5b696ced95b1b616bed75adb596aed55a9b5169ed35a5b4968ed15a1b4167ecf59db3966ecd599b3165ecb595b2964ec9591b2163ec758db1962ec5589b1161ec3585b0960ec1581,
  0xb7d6f6de5bbb756e6dc5b7b6d6d6da5b3b656c6d85afb5d6b6d65abb556a6d45a7b4d696d25a3b45686d059fb3d676ce59bb35666cc597b2d656ca593b25646c858fb1d636c658bb15626c4587b0d616c2583b05606c057f,
  0xb7d6f6de5bbb756e6dc5b7b6d6d6da5b3b656c6d85afb5d6b6d65abb556a6d45a7b4d696d25a3b45686d059fb3d676ce59bb35666cc597b2d656ca593b25646c858fb1d636c658bb15626c4587b0d616c2583b05606c057f,
  0xb7b6fade5bbb756e6dc5b7b6d6d6da5b3b656c6d85afb5d6b6d65abb556a6d45a7b4d696d25a3b45686d059fb3d676ce59bb35666cc597b2d656ca593b25646c858fb1d636c658bb15626c4587b0d616c2583b05606c057f,
  0xb7d6f6de5bbb756e6dc5b7b6d6d6da5b3b656c6d85afb5d6b2d6dabb556a6d45a7b4d696d25a3b45686d059fb3d676ce59bb35666cc597b2d656ca593b25646c858fb1d636c658bb15626c4587b0d616c2583b05606c057f,
  0xb7d6f6de5bbb756e6dc5b7b6d6d6da5b3b656c6d85afb5d6b6d65abb556a6d45a7b4d696d25a3b45686d059fb3d676ce59bb35666cc597b2d656ca593b25646c858fb1d636c658bb15626c4587b0d616c1d84b05606c057f,
  0xb7d6f6de5bbb756e6dc5b7b6d6d2dadb3b656c6d85afb5d6b6d65abb556a6d45a7b4d696d25a3b45686d059fb3d676ce59bb35666cc597b2d656ca593b25646c858fb1d636c658bb15626c4587b0d616c2583b05606c057f]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem g23 : AllRows 1084128 0 t23 := move (zs:=c23) g22 (by decide) (by decide +kernel)

private noncomputable def t24 : List Info := [
  ⟨1536,1180416,(mask 1537 - 0x0)⟩,
  ⟨1535,1180415,(mask 1537 - 0x2)⟩,
  ⟨1535,1180414,(mask 1537 - 0x4)⟩,
  ⟨1535,1180406,(mask 1537 - 0x400)⟩,
  ⟨1535,1180400,(mask 1537 - 0x10000)⟩,
  ⟨1535,1180387,(mask 1537 - 0x20000000)⟩,
  ⟨1535,1180377,(mask 1537 - 0x8000000000)⟩,
  ⟨1535,1180365,(mask 1537 - 0x8000000000000)⟩,
  ⟨1535,1180342,(mask 1537 - 0x4000000000000000000)⟩,
  ⟨1535,1180315,(mask 1537 - 0x20000000000000000000000000)⟩,
  ⟨1535,1180287,(mask 1537 - 0x200000000000000000000000000000000)⟩,
  ⟨1535,1180285,(mask 1537 - 0x800000000000000000000000000000000)⟩,
  ⟨1535,1180251,(mask 1537 - 0x200000000000000000000000000000000000000000)⟩,
  ⟨1535,1180214,(mask 1537 - 0x400000000000000000000000000000000000000000000000000)⟩,
  ⟨1535,1180181,(mask 1537 - 0x80000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1535,1180135,(mask 1537 - 0x20000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1535,1180096,(mask 1537 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1535,1180047,(mask 1537 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1535,1180023,(mask 1537 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1535,1179973,(mask 1537 - 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1535,1179911,(mask 1537 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1535,1179867,(mask 1537 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1535,1179833,(mask 1537 - 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1535,1179772,(mask 1537 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1535,1179731,(mask 1537 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1535,1179640,(mask 1537 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1535,1179576,(mask 1537 - 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1535,1179491,(mask 1537 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1535,1179449,(mask 1537 - 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1535,1179372,(mask 1537 - 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1535,1179309,(mask 1537 - 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1535,1179218,(mask 1537 - 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1535,1179169,(mask 1537 - 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1535,1179071,(mask 1537 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1535,1179027,(mask 1537 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1535,1178894,0x1fffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff⟩,
  ⟨1535,1178914,((1 <<< 1569) + mask 1535 - 0x0)⟩,
  ⟨1535,1179039,((1 <<< 1694) + mask 1535 - 0x0)⟩,
  ⟨1535,1179145,((1 <<< 1800) + mask 1535 - 0x0)⟩,
  ⟨1535,1179203,((1 <<< 1858) + mask 1535 - 0x0)⟩,
  ⟨1535,1179343,((1 <<< 1998) + mask 1535 - 0x0)⟩]

private noncomputable def c24 : List ℕ := [
  0xc017feff5fdbf97eefd5f9bf17defb5f5be97cef95f1be17bef75edbd97aef55e9bd179ef35e5bc978ef15e1bc177eef5ddbb976eed5d9bb175eeb5d5ba974ee95d1ba173ee75cdb9972ee55c9b9171ee35c5b8970ee15c1,
  0xc017feff5fdbf97eefd5f9bf17defb5f5be97cef95f1be17bef75edbd97aef55e9bd179ef35e5bc978ef15e1bc177eef5ddbb976eed5d9bb175eeb5d5ba974ee95d1ba173ee75cdb9972ee55c9b9171ee35c5b8970ee15c1,
  0xc017feff5fdbf97eefd5f9bf17defb5f5be97cef95f1be17bef75edbd97aef55e9bd179ef35e5bc978ef15e1bc177eef5ddbb976eed5d9bb175eeb5d5ba974ee95d1ba173ee75cdb9972ee55c9b9171ee35c5b8970ee15c1,
  0xc017feff5fdbf97eefd5f9bf17defb5f5be97cef95f1be17bef75edbd97aef55e9bd179ef35e5bc978ef15e1bc177eef5ddbb976eed5d9bb175eeb5d5ba974ee95d1ba173ee75cdb9972ee55c9b9171ee35c5b8970ee15c1,
  0xc017feff5fdbf97eefd5f9bf17defb5f5be97cef95f1be17bef75edbd97aef55e9bd179ef35e5bc978ef15e1bc177eef5ddbb976eed5d9bb175eeb5d5ba974ee95d1ba173ee75cdb9972ee55c9b9171ee35c5b8970ee15c1,
  0xc017feff5fdbf97eefd5f9bf17defb5f5be97cef95f1be17bef75edbd97aef55e9bd179ef35e5bc978ef15e1bc177eef5ddbb976eed5d9bb175eeb5d5ba974ee95d1ba173ee75cdb9972ee55c9b9171ee35c5b8970ee15c1,
  0xc017feff5fdbf97eefd5f9bf17defb5f5be97cef95f1be17bef75edbd97aef55e9bd179ef35e5bc978ef15e1bc177eef5ddbb976eed5d9bb175eeb5d5ba974ee95d1ba173ee75cdb9972ee55c9b9171ee35c5b8970ee15c1,
  0xc017feff5fdbf97eefd5f9bf17defb5f5be97cef95f1be17bef75edbd97aef55e9bd179ef35e5bc978ef15e1bc177eef5ddbb976eed5d9bb175eeb5d5ba974ee95d1ba173ee75cdb9972ee55c9b9171ee35c5b8970ee15c1,
  0xc017feff5fdbf97eefd5f9bf17defb5f5be97cef95f1be17bef75edbd97aef55e9bd179ef35e5bc978ef15e1bc177eef5ddbb976eed5d9bb175eeb5d5ba974ee95d1ba173ee75cdb9972ee55c9b9171ee35c5b8970ee15c1,
  0xc017feff5fdbf97eefd5f9bf17defb5f5be97cef95f1be17bef75edbd97aef55e9bd179ef35e5bc978ef15e1bc177eef5ddbb976eed5d9bb175eeb5d5ba974ee95d1ba173ee75cdb9972ee55c9b9171ee35c5b8970ee15c1,
  0xc017feff5fdbf97eefd5f9bf17defb5f5be97cef95f1be17bef75edbd97aef55e9bd179ef35e5bc978ef15e1bc177eef5ddbb976eed5d9bb175eeb5d5ba974ee95d1ba173ee75cdb9972ee55c9b9171ee35c5b8970ee15c1,
  0xc017feff5fdbf97eefd5f9bf17defb5f5be97cef95f1be17bef75edbd97aef55e9bd179ef35e5bc978ef15e1bc177eef5ddbb976eed5d9bb175eeb5d5ba974ee95d1ba173ee75cdb9972ee55c9b9171ee35c5b8970ee15c1,
  0xc017feff5fdbf97eefd5f9bf17defb5f5be97cef95f1be17bef75edbd97aef55e9bd179ef35e5bc978ef15e1bc177eef5ddbb976eed5d9bb175eeb5d5ba974ee95d1ba173ee75cdb9972ee55c9b9171ee35c5b8970ee15c1,
  0xc017feff5fdbf97eefd5f9bf17defb5f5be97cef95f1be17bef75edbd97aef55e9bd179ef35e5bc978ef15e1bc177eef5ddbb976eed5d9bb175eeb5d5ba974ee95d1ba173ee75cdb9972ee55c9b9171ee35c5b8970ee15c1,
  0xc017feff5fdbf97eefd5f9bf17defb5f5be97cef95f1be17bef75edbd97aef55e9bd179ef35e5bc978ef15e1bc177eef5ddbb976eed5d9bb175eeb5d5ba974ee95d1ba173ee75cdb9972ee55c9b9171ee35c5b8970ee15c1,
  0xc017feff5fdbf97eefd5f9bf17defb5f5be97cef95f1be17bef75edbd97aef55e9bd179ef35e5bc978ef15e1bc177eef5ddbb976eed5d9bb175eeb5d5ba974ee95d1ba173ee75cdb9972ee55c9b9171ee35c5b8970ee15c1,
  0xc017feff5fdbf97eefd5f9bf17defb5f5be97cef95f1be17bef75edbd97aef55e9bd179ef35e5bc978ef15e1bc177eef5ddbb976eed5d9bb175eeb5d5ba974ee95d1ba173ee75cdb9972ee55c9b9171ee35c5b8970ee15c1,
  0xc017feff5fdbf97eefd5f9bf17defb5f5be97cef95f1be17bef75edbd97aef55e9bd179ef35e5bc978ef15e1bc177eef5ddbb976eed5d9bb175eeb5d5ba974ee95d1ba173ee75cdb9972ee55c9b9171ee35c5b8970ee15c1,
  0xc017feff5fdbf97eefd5f9bf17defb5f5be97cef95f1be17bef75edbd97aef55e9bd179ef35e5bc978ef15e1bc177eef5ddbb976eed5d9bb175eeb5d5ba974ee95d1ba173ee75cdb9972ee55c9b9171ee35c5b8970ee15c1,
  0xc017feff5fdbf97eefd5f9bf17defb5f5be97cef95f1be17bef75edbd97aef55e9bd179ef35e5bc978ef15e1bc177eef5ddbb976eed5d9bb175eeb5d5ba974ee95d1ba173ee75cdb9972ee55c9b9171ee35c5b8970ee15c1,
  0xc017feff5fdbf97eefd5f9bf17defb5f5be97cef95f1be17bef75edbd97aef55e9bd179ef35e5bc978ef15e1bc177eef5ddbb976eed5d9bb175eeb5d5ba974ee95d1ba173ee75cdb9972ee55c9b9171ee35c5b8970ee15c1,
  0xc017feff5fdbf97eefd5f9bf17defb5f5be97cef95f1be17bef75edbd97aef55e9bd179ef35e5bc978ef15e1bc177eef5ddbb976eed5d9bb175eeb5d5ba974ee95d1ba173ee75cdb9972ee55c9b9171ee35c5b8970ee15c1,
  0xc017feff5fdbf97eefd5f9bf17defb5f5be97cef95f1be17bef75edbd97aef55e9bd179ef35e5bc978ef15e1bc177eef5ddbb976eed5d9bb175eeb5d5ba974ee95d1ba173ee75cdb9972ee55c9b9171ee35c5b8970ee15c1,
  0xc017feff5fdbf97eefd5f9bf17defb5f5be97cef95f1be17bef75edbd97aef55e9bd179ef35e5bc978ef15e1bc177eef5ddbb976eed5d9bb175eeb5d5ba974ee95d1ba173ee75cdb9972ee55c9b9171ee35c5b8970ee15c1,
  0xc017feff5fdbf97eefd5f9bf17defb5f5be97cef95f1be17bef75edbd97aef55e9bd179ef35e5bc978ef15e1bc177eef5ddbb976eed5d9bb175eeb5d5ba974ee95d1ba173ee75cdb9972ee55c9b9171ee35c5b8970ee15c1,
  0xc017feff5fdbf97eefd5f9bf17defb5f5be97cef95f1be17bef75edbd97aef55e9bd179ef35e5bc978ef15e1bc177eef5ddbb976eed5d9bb175eeb5d5ba974ee95d1ba173ee75cdb9972ee55c9b9171ee35c5b8970ee15c1,
  0xc017feff5fdbf97eefd5f9bf17defb5f5be97cef95f1be17bef75edbd97aef55e9bd179ef35e5bc978ef15e1bc177eef5ddbb976eed5d9bb175eeb5d5ba974ee95d1ba173ee75cdb9972ee55c9b9171ee35c5b8970ee15c1,
  0xc017feff5fdbf97eefd5f9bf17defb5f5be97cef95f1be17bef75edbd97aef55e9bd179ef35e5bc978ef15e1bc177eef5ddbb976eed5d9bb175eeb5d5ba974ee95d1ba173ee75cdb9972ee55c9b9171ee35c5b8970ee15c1,
  0xc017feff5fdbf97eefd5f9bf17defb5f5be97cef95f1be17bef75edbd97aef55e9bd179ef35e5bc978ef15e1bc177eef5ddbb976eed5d9bb175eeb5d5ba974ee95d1ba173ee75cdb9972ee55c9b9171ee35c5b8970ee15c1,
  0xc017feff5fdbf97eefd5f9bf17defb5f5be97cef95f1be17bef75edbd97aef55e9bd179ef35e5bc978ef15e1bc177eef5ddbb976eed5d9bb175eeb5d5ba974ee95d1ba173ee75cdb9972ee55c9b9171ee35c5b8970ee15c1,
  0xc017feff5fdbf97eefd5f9bf17defb5f5be97cef95f1be17bef75edbd97aef55e9bd179ef35e5bc978ef15e1bc177eef5ddbb976eed5d9bb175eeb5d5ba974ee95d1ba173ee75cdb9972ee55c9b9171ee35c5b8970ee15c1,
  0xc017feff5fdbf97eefd5f9bf17defb5f5be97cef95f1be17bef75edbd97aef55e9bd179ef35e5bc978ef15e1bc177eef5ddbb976eed5d9bb175eeb5d5ba974ee95d1ba173ee75cdb9972ee55c9b9171ee35c5b8970ee15c1,
  0xc017feff5fdbf97eefd5f9bf17defb5f5be97cef95f1be17bef75edbd97aef55e9bd179ef35e5bc978ef15e1bc177eef5ddbb976eed5d9bb175eeb5d5ba974ee95d1ba173ee75cdb9972ee55c9b9171ee35c5b8970ee15c1,
  0xc017feff5fdbf97eefd5f9bf17defb5f5be97cef95f1be17bef75edbd97aef55e9bd179ef35e5bc978ef15e1bc177eef5ddbb976eed5d9bb175eeb5d5ba974ee95d1ba173ee75cdb9972ee55c9b9171ee35c5b8970ee15c1,
  0xc017feff5fdbf97eefd5f9bf17defb5f5be97cef95f1be17bef75edbd97aef55e9bd179ef35e5bc978ef15e1bc177eef5ddbb976eed5d9bb175eeb5d5ba974ee95d1ba173ee75cdb9972ee55c9b9171ee35c5b8970ee15c1,
  0xc017feff5fdbf97eefd5f9bf17defb5f5be97c6f85efbdd7b6f65ebbd57a6f45e7bcd796f25e3bc5786f05dfbbd776ee5dbbb5766ec5d7bad756ea5d3ba5746e85cfb9d736e65cbb95726e45c7b8d716e25c3b85706e05bf,
  0xbfd7f6fe5fbbf57e6fc5f7bed7d6fa5f3be57c6f85efbdd7b6f65ebbd57a6f45e7bcd796f25e3bc5786f05dfbbd776ee5dbbb5766ec5d7bad756ea5d3ba5746e85cfb9d736e65cbb95726e45c7b8d716e25c3b85706e05bf,
  0xbfd7f6fe5fbbf57e6fc5f7bed7d6fa5f3be57c6f85eebdf7b6f65ebbd57a6f45e7bcd796f25e3bc5786f05dfbbd776ee5dbbb5766ec5d7bad756ea5d3ba5746e85cfb9d736e65cbb95726e45c7b8d716e25c3b85706e05bf,
  0xbfd7f6fe5fbbf57e6fc5f7bed7d6fa5f2be77c6f85efbdd7b6f65ebbd57a6f45e7bcd796f25e3bc5786f05dfbbd776ee5dbbb5766ec5d7bad756ea5d3ba5746e85cfb9d736e65cbb95726e45c7b8d716e25c3b85706e05bf,
  0xbfd7f6fe5fbbf57e6fc5f7bed7d6fa5f3be57c6f85efbdd7b6f65ebbd57a6f45e7bcd796f25e3bc5786f05dfbbd776ee5dbbb5766ec5d7bad756ea5d3ba5746e85cfb9d736e65cbb9372ae45c7b8d716e25c3b85706e05bf,
  0xbfd7f6fe5fbbf57e6fc5f7bed7d6fa5f3be57c6f85efbdd7b6f65ebbd57a6f45e7bcd796f25e3bc5786f05dfbbd776ee5dbbb5766ec5d7bad756ea5d3ba5746e85cfb9d736e65cbb9372ae45c7b8d716e25c3b85706e05bf]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem g24 : AllRows 1180416 0 t24 := move (zs:=c24) g23 (by decide) (by decide +kernel)

private noncomputable def t25 : List Info := [
  ⟨1600,1280800,(mask 1601 - 0x0)⟩,
  ⟨1599,1280799,(mask 1601 - 0x2)⟩,
  ⟨1599,1280798,(mask 1601 - 0x4)⟩,
  ⟨1599,1280790,(mask 1601 - 0x400)⟩,
  ⟨1599,1280784,(mask 1601 - 0x10000)⟩,
  ⟨1599,1280771,(mask 1601 - 0x20000000)⟩,
  ⟨1599,1280761,(mask 1601 - 0x8000000000)⟩,
  ⟨1599,1280749,(mask 1601 - 0x8000000000000)⟩,
  ⟨1599,1280726,(mask 1601 - 0x4000000000000000000)⟩,
  ⟨1599,1280699,(mask 1601 - 0x20000000000000000000000000)⟩,
  ⟨1599,1280671,(mask 1601 - 0x200000000000000000000000000000000)⟩,
  ⟨1599,1280669,(mask 1601 - 0x800000000000000000000000000000000)⟩,
  ⟨1599,1280635,(mask 1601 - 0x200000000000000000000000000000000000000000)⟩,
  ⟨1599,1280598,(mask 1601 - 0x400000000000000000000000000000000000000000000000000)⟩,
  ⟨1599,1280565,(mask 1601 - 0x80000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1599,1280519,(mask 1601 - 0x20000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1599,1280480,(mask 1601 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1599,1280431,(mask 1601 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1599,1280407,(mask 1601 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1599,1280357,(mask 1601 - 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1599,1280295,(mask 1601 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1599,1280251,(mask 1601 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1599,1280217,(mask 1601 - 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1599,1280156,(mask 1601 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1599,1280115,(mask 1601 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1599,1280024,(mask 1601 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1599,1279960,(mask 1601 - 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1599,1279875,(mask 1601 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1599,1279833,(mask 1601 - 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1599,1279756,(mask 1601 - 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1599,1279693,(mask 1601 - 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1599,1279602,(mask 1601 - 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1599,1279553,(mask 1601 - 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1599,1279455,(mask 1601 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1599,1279411,(mask 1601 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1599,1279278,(mask 1601 - 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1599,1279232,0x1fffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff⟩,
  ⟨1599,1279295,((1 <<< 1694) + mask 1599 - 0x0)⟩,
  ⟨1599,1279401,((1 <<< 1800) + mask 1599 - 0x0)⟩,
  ⟨1599,1279459,((1 <<< 1858) + mask 1599 - 0x0)⟩,
  ⟨1599,1279599,((1 <<< 1998) + mask 1599 - 0x0)⟩]

private noncomputable def c25 : List ℕ := [
  0xc818ff1f63dc798ef1d639c718df1b635c698cf19631c618bf1762dc598af15629c5189f13625c4988f11621c4187f0f61dc3986f0d619c3185f0b615c2984f09611c2183f0760dc1982f05609c1181f03605c0980f01601,
  0xc818ff1f63dc798ef1d639c718df1b635c698cf19631c618bf1762dc598af15629c5189f13625c4988f11621c4187f0f61dc3986f0d619c3185f0b615c2984f09611c2183f0760dc1982f05609c1181f03605c0980f01601,
  0xc818ff1f63dc798ef1d639c718df1b635c698cf19631c618bf1762dc598af15629c5189f13625c4988f11621c4187f0f61dc3986f0d619c3185f0b615c2984f09611c2183f0760dc1982f05609c1181f03605c0980f01601,
  0xc818ff1f63dc798ef1d639c718df1b635c698cf19631c618bf1762dc598af15629c5189f13625c4988f11621c4187f0f61dc3986f0d619c3185f0b615c2984f09611c2183f0760dc1982f05609c1181f03605c0980f01601,
  0xc818ff1f63dc798ef1d639c718df1b635c698cf19631c618bf1762dc598af15629c5189f13625c4988f11621c4187f0f61dc3986f0d619c3185f0b615c2984f09611c2183f0760dc1982f05609c1181f03605c0980f01601,
  0xc818ff1f63dc798ef1d639c718df1b635c698cf19631c618bf1762dc598af15629c5189f13625c4988f11621c4187f0f61dc3986f0d619c3185f0b615c2984f09611c2183f0760dc1982f05609c1181f03605c0980f01601,
  0xc818ff1f63dc798ef1d639c718df1b635c698cf19631c618bf1762dc598af15629c5189f13625c4988f11621c4187f0f61dc3986f0d619c3185f0b615c2984f09611c2183f0760dc1982f05609c1181f03605c0980f01601,
  0xc818ff1f63dc798ef1d639c718df1b635c698cf19631c618bf1762dc598af15629c5189f13625c4988f11621c4187f0f61dc3986f0d619c3185f0b615c2984f09611c2183f0760dc1982f05609c1181f03605c0980f01601,
  0xc818ff1f63dc798ef1d639c718df1b635c698cf19631c618bf1762dc598af15629c5189f13625c4988f11621c4187f0f61dc3986f0d619c3185f0b615c2984f09611c2183f0760dc1982f05609c1181f03605c0980f01601,
  0xc818ff1f63dc798ef1d639c718df1b635c698cf19631c618bf1762dc598af15629c5189f13625c4988f11621c4187f0f61dc3986f0d619c3185f0b615c2984f09611c2183f0760dc1982f05609c1181f03605c0980f01601,
  0xc818ff1f63dc798ef1d639c718df1b635c698cf19631c618bf1762dc598af15629c5189f13625c4988f11621c4187f0f61dc3986f0d619c3185f0b615c2984f09611c2183f0760dc1982f05609c1181f03605c0980f01601,
  0xc818ff1f63dc798ef1d639c718df1b635c698cf19631c618bf1762dc598af15629c5189f13625c4988f11621c4187f0f61dc3986f0d619c3185f0b615c2984f09611c2183f0760dc1982f05609c1181f03605c0980f01601,
  0xc818ff1f63dc798ef1d639c718df1b635c698cf19631c618bf1762dc598af15629c5189f13625c4988f11621c4187f0f61dc3986f0d619c3185f0b615c2984f09611c2183f0760dc1982f05609c1181f03605c0980f01601,
  0xc818ff1f63dc798ef1d639c718df1b635c698cf19631c618bf1762dc598af15629c5189f13625c4988f11621c4187f0f61dc3986f0d619c3185f0b615c2984f09611c2183f0760dc1982f05609c1181f03605c0980f01601,
  0xc818ff1f63dc798ef1d639c718df1b635c698cf19631c618bf1762dc598af15629c5189f13625c4988f11621c4187f0f61dc3986f0d619c3185f0b615c2984f09611c2183f0760dc1982f05609c1181f03605c0980f01601,
  0xc818ff1f63dc798ef1d639c718df1b635c698cf19631c618bf1762dc598af15629c5189f13625c4988f11621c4187f0f61dc3986f0d619c3185f0b615c2984f09611c2183f0760dc1982f05609c1181f03605c0980f01601,
  0xc818ff1f63dc798ef1d639c718df1b635c698cf19631c618bf1762dc598af15629c5189f13625c4988f11621c4187f0f61dc3986f0d619c3185f0b615c2984f09611c2183f0760dc1982f05609c1181f03605c0980f01601,
  0xc818ff1f63dc798ef1d639c718df1b635c698cf19631c618bf1762dc598af15629c5189f13625c4988f11621c4187f0f61dc3986f0d619c3185f0b615c2984f09611c2183f0760dc1982f05609c1181f03605c0980f01601,
  0xc818ff1f63dc798ef1d639c718df1b635c698cf19631c618bf1762dc598af15629c5189f13625c4988f11621c4187f0f61dc3986f0d619c3185f0b615c2984f09611c2183f0760dc1982f05609c1181f03605c0980f01601,
  0xc818ff1f63dc798ef1d639c718df1b635c698cf19631c618bf1762dc598af15629c5189f13625c4988f11621c4187f0f61dc3986f0d619c3185f0b615c2984f09611c2183f0760dc1982f05609c1181f03605c0980f01601,
  0xc818ff1f63dc798ef1d639c718df1b635c698cf19631c618bf1762dc598af15629c5189f13625c4988f11621c4187f0f61dc3986f0d619c3185f0b615c2984f09611c2183f0760dc1982f05609c1181f03605c0980f01601,
  0xc818ff1f63dc798ef1d639c718df1b635c698cf19631c618bf1762dc598af15629c5189f13625c4988f11621c4187f0f61dc3986f0d619c3185f0b615c2984f09611c2183f0760dc1982f05609c1181f03605c0980f01601,
  0xc818ff1f63dc798ef1d639c718df1b635c698cf19631c618bf1762dc598af15629c5189f13625c4988f11621c4187f0f61dc3986f0d619c3185f0b615c2984f09611c2183f0760dc1982f05609c1181f03605c0980f01601,
  0xc818ff1f63dc798ef1d639c718df1b635c698cf19631c618bf1762dc598af15629c5189f13625c4988f11621c4187f0f61dc3986f0d619c3185f0b615c2984f09611c2183f0760dc1982f05609c1181f03605c0980f01601,
  0xc818ff1f63dc798ef1d639c718df1b635c698cf19631c618bf1762dc598af15629c5189f13625c4988f11621c4187f0f61dc3986f0d619c3185f0b615c2984f09611c2183f0760dc1982f05609c1181f03605c0980f01601,
  0xc818ff1f63dc798ef1d639c718df1b635c698cf19631c618bf1762dc598af15629c5189f13625c4988f11621c4187f0f61dc3986f0d619c3185f0b615c2984f09611c2183f0760dc1982f05609c1181f03605c0980f01601,
  0xc818ff1f63dc798ef1d639c718df1b635c698cf19631c618bf1762dc598af15629c5189f13625c4988f11621c4187f0f61dc3986f0d619c3185f0b615c2984f09611c2183f0760dc1982f05609c1181f03605c0980f01601,
  0xc818ff1f63dc798ef1d639c718df1b635c698cf19631c618bf1762dc598af15629c5189f13625c4988f11621c4187f0f61dc3986f0d619c3185f0b615c2984f09611c2183f0760dc1982f05609c1181f03605c0980f01601,
  0xc818ff1f63dc798ef1d639c718df1b635c698cf19631c618bf1762dc598af15629c5189f13625c4988f11621c4187f0f61dc3986f0d619c3185f0b615c2984f09611c2183f0760dc1982f05609c1181f03605c0980f01601,
  0xc818ff1f63dc798ef1d639c718df1b635c698cf19631c618bf1762dc598af15629c5189f13625c4988f11621c4187f0f61dc3986f0d619c3185f0b615c2984f09611c2183f0760dc1982f05609c1181f03605c0980f01601,
  0xc818ff1f63dc798ef1d639c718df1b635c698cf19631c618bf1762dc598af15629c5189f13625c4988f11621c4187f0f61dc3986f0d619c3185f0b615c2984f09611c2183f0760dc1982f05609c1181f03605c0980f01601,
  0xc818ff1f63dc798ef1d639c718df1b635c698cf19631c618bf1762dc598af15629c5189f13625c4988f11621c4187f0f61dc3986f0d619c3185f0b615c2984f09611c2183f0760dc1982f05609c1181f03605c0980f01601,
  0xc818ff1f63dc798ef1d639c718df1b635c698cf19631c618bf1762dc598af15629c5189f13625c4988f11621c4187f0f61dc3986f0d619c3185f0b615c2984f09611c2183f0760dc1982f05609c1181f03605c0980f01601,
  0xc818ff1f63dc798ef1d639c718df1b635c698cf19631c618bf1762dc598af15629c5189f13625c4988f11621c4187f0f61dc3986f0d619c3185f0b615c2984f09611c2183f0760dc1982f05609c1181f03605c0980f01601,
  0xc818ff1f63dc798ef1d639c718df1b635c698cf19631c618bf1762dc598af15629c5189f13625c4988f11621c4187f0f61dc3986f0d619c3185f0b615c2984f09611c2183f0760dc1982f05609c1181f03605c0980f01601,
  0xc818ff1f63dc798ef1d639c718df1b635c698cf19631c618bf1762dc598af15629c5189f13625c4988f11621c4187f0f61dc3986f0d619c3185f0b615c2984f09611c2183f0760dc1982f05609c1181f03605c0980f01601,
  0xc818ff1f63dc798ef1d639c718df1b635c698cf19631c618bf1762dc598af15629c5189f13625c4988f1161fc3d8770e61bc358670c617c2d8570a613c258470860fc1d8370660bc1582304e07c0d81702603c05807005ff,
  0xc7d8f71e63bc758e71c637c6d8d71a633c658c71862fc5d8b71662bc558a714627c4d89712623c458871061fc3d8770e61bc358670c617c2d8570a613c258470860fc1d8370660bc1582704607c0d81302e03c05807005ff,
  0xc7d8f71e63bc738eb1c637c6d8d71a633c658c71862fc5d8b71662bc558a714627c4d89711e24c458871061fc3d8770e61bc358670c617c2d8570a613c258470860fc1d8370660bc1582704607c0d81702603c05807005ff,
  0xc7d8f71e63bc758e71c637c6d8d71a633c658c71862fc5d8b71662bc558a714627c4d89712623c458871061fc3d8770e61bc358670c617c2d8570a613c2584707e10c1d8370660bc1582704607c0d81702603c05807005ff,
  0xc7d8f71e63bc758e71c637c6d8d71a633c658c71862fc5d8b71662bc558a714627c4d89712623c458871061fc3d8770e61bc358670c617c2d8570a613c2584707e10c1d8370660bc1582704607c0d81702603c05807005ff]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem g25 : AllRows 1280800 0 t25 := move (zs:=c25) g24 (by decide) (by decide +kernel)

private noncomputable def t26 : List Info := [
  ⟨1664,1385280,(mask 1665 - 0x0)⟩,
  ⟨1663,1385279,(mask 1665 - 0x2)⟩,
  ⟨1663,1385278,(mask 1665 - 0x4)⟩,
  ⟨1663,1385270,(mask 1665 - 0x400)⟩,
  ⟨1663,1385264,(mask 1665 - 0x10000)⟩,
  ⟨1663,1385251,(mask 1665 - 0x20000000)⟩,
  ⟨1663,1385241,(mask 1665 - 0x8000000000)⟩,
  ⟨1663,1385229,(mask 1665 - 0x8000000000000)⟩,
  ⟨1663,1385206,(mask 1665 - 0x4000000000000000000)⟩,
  ⟨1663,1385179,(mask 1665 - 0x20000000000000000000000000)⟩,
  ⟨1663,1385151,(mask 1665 - 0x200000000000000000000000000000000)⟩,
  ⟨1663,1385149,(mask 1665 - 0x800000000000000000000000000000000)⟩,
  ⟨1663,1385115,(mask 1665 - 0x200000000000000000000000000000000000000000)⟩,
  ⟨1663,1385078,(mask 1665 - 0x400000000000000000000000000000000000000000000000000)⟩,
  ⟨1663,1385045,(mask 1665 - 0x80000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1663,1384999,(mask 1665 - 0x20000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1663,1384960,(mask 1665 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1663,1384911,(mask 1665 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1663,1384887,(mask 1665 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1663,1384837,(mask 1665 - 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1663,1384775,(mask 1665 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1663,1384731,(mask 1665 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1663,1384697,(mask 1665 - 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1663,1384636,(mask 1665 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1663,1384595,(mask 1665 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1663,1384504,(mask 1665 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1663,1384440,(mask 1665 - 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1663,1384355,(mask 1665 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1663,1384313,(mask 1665 - 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1663,1384236,(mask 1665 - 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1663,1384173,(mask 1665 - 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1663,1384082,(mask 1665 - 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1663,1384033,(mask 1665 - 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1663,1383935,(mask 1665 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1663,1383891,(mask 1665 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1663,1383758,(mask 1665 - 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1663,1383712,(mask 1665 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1663,1383647,((1 <<< 1694) + mask 1663 - 0x0)⟩,
  ⟨1663,1383753,((1 <<< 1800) + mask 1663 - 0x0)⟩,
  ⟨1663,1383811,((1 <<< 1858) + mask 1663 - 0x0)⟩,
  ⟨1663,1383951,((1 <<< 1998) + mask 1663 - 0x0)⟩]

private noncomputable def c26 : List ℕ := [
  0xd019ff3f67dcf99ef3d679cf19df3b675ce99cf39671ce19bf3766dcd99af35669cd199f33665cc998f31661cc197f2f65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641,
  0xd019ff3f67dcf99ef3d679cf19df3b675ce99cf39671ce19bf3766dcd99af35669cd199f33665cc998f31661cc197f2f65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641,
  0xd019ff3f67dcf99ef3d679cf19df3b675ce99cf39671ce19bf3766dcd99af35669cd199f33665cc998f31661cc197f2f65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641,
  0xd019ff3f67dcf99ef3d679cf19df3b675ce99cf39671ce19bf3766dcd99af35669cd199f33665cc998f31661cc197f2f65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641,
  0xd019ff3f67dcf99ef3d679cf19df3b675ce99cf39671ce19bf3766dcd99af35669cd199f33665cc998f31661cc197f2f65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641,
  0xd019ff3f67dcf99ef3d679cf19df3b675ce99cf39671ce19bf3766dcd99af35669cd199f33665cc998f31661cc197f2f65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641,
  0xd019ff3f67dcf99ef3d679cf19df3b675ce99cf39671ce19bf3766dcd99af35669cd199f33665cc998f31661cc197f2f65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641,
  0xd019ff3f67dcf99ef3d679cf19df3b675ce99cf39671ce19bf3766dcd99af35669cd199f33665cc998f31661cc197f2f65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641,
  0xd019ff3f67dcf99ef3d679cf19df3b675ce99cf39671ce19bf3766dcd99af35669cd199f33665cc998f31661cc197f2f65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641,
  0xd019ff3f67dcf99ef3d679cf19df3b675ce99cf39671ce19bf3766dcd99af35669cd199f33665cc998f31661cc197f2f65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641,
  0xd019ff3f67dcf99ef3d679cf19df3b675ce99cf39671ce19bf3766dcd99af35669cd199f33665cc998f31661cc197f2f65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641,
  0xd019ff3f67dcf99ef3d679cf19df3b675ce99cf39671ce19bf3766dcd99af35669cd199f33665cc998f31661cc197f2f65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641,
  0xd019ff3f67dcf99ef3d679cf19df3b675ce99cf39671ce19bf3766dcd99af35669cd199f33665cc998f31661cc197f2f65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641,
  0xd019ff3f67dcf99ef3d679cf19df3b675ce99cf39671ce19bf3766dcd99af35669cd199f33665cc998f31661cc197f2f65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641,
  0xd019ff3f67dcf99ef3d679cf19df3b675ce99cf39671ce19bf3766dcd99af35669cd199f33665cc998f31661cc197f2f65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641,
  0xd019ff3f67dcf99ef3d679cf19df3b675ce99cf39671ce19bf3766dcd99af35669cd199f33665cc998f31661cc197f2f65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641,
  0xd019ff3f67dcf99ef3d679cf19df3b675ce99cf39671ce19bf3766dcd99af35669cd199f33665cc998f31661cc197f2f65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641,
  0xd019ff3f67dcf99ef3d679cf19df3b675ce99cf39671ce19bf3766dcd99af35669cd199f33665cc998f31661cc197f2f65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641,
  0xd019ff3f67dcf99ef3d679cf19df3b675ce99cf39671ce19bf3766dcd99af35669cd199f33665cc998f31661cc197f2f65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641,
  0xd019ff3f67dcf99ef3d679cf19df3b675ce99cf39671ce19bf3766dcd99af35669cd199f33665cc998f31661cc197f2f65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641,
  0xd019ff3f67dcf99ef3d679cf19df3b675ce99cf39671ce19bf3766dcd99af35669cd199f33665cc998f31661cc197f2f65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641,
  0xd019ff3f67dcf99ef3d679cf19df3b675ce99cf39671ce19bf3766dcd99af35669cd199f33665cc998f31661cc197f2f65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641,
  0xd019ff3f67dcf99ef3d679cf19df3b675ce99cf39671ce19bf3766dcd99af35669cd199f33665cc998f31661cc197f2f65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641,
  0xd019ff3f67dcf99ef3d679cf19df3b675ce99cf39671ce19bf3766dcd99af35669cd199f33665cc998f31661cc197f2f65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641,
  0xd019ff3f67dcf99ef3d679cf19df3b675ce99cf39671ce19bf3766dcd99af35669cd199f33665cc998f31661cc197f2f65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641,
  0xd019ff3f67dcf99ef3d679cf19df3b675ce99cf39671ce19bf3766dcd99af35669cd199f33665cc998f31661cc197f2f65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641,
  0xd019ff3f67dcf99ef3d679cf19df3b675ce99cf39671ce19bf3766dcd99af35669cd199f33665cc998f31661cc197f2f65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641,
  0xd019ff3f67dcf99ef3d679cf19df3b675ce99cf39671ce19bf3766dcd99af35669cd199f33665cc998f31661cc197f2f65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641,
  0xd019ff3f67dcf99ef3d679cf19df3b675ce99cf39671ce19bf3766dcd99af35669cd199f33665cc998f31661cc197f2f65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641,
  0xd019ff3f67dcf99ef3d679cf19df3b675ce99cf39671ce19bf3766dcd99af35669cd199f33665cc998f31661cc197f2f65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641,
  0xd019ff3f67dcf99ef3d679cf19df3b675ce99cf39671ce19bf3766dcd99af35669cd199f33665cc998f31661cc197f2f65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641,
  0xd019ff3f67dcf99ef3d679cf19df3b675ce99cf39671ce19bf3766dcd99af35669cd199f33665cc998f31661cc197f2f65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641,
  0xd019ff3f67dcf99ef3d679cf19df3b675ce99cf39671ce19bf3766dcd99af35669cd199f33665cc998f31661cc197f2f65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641,
  0xd019ff3f67dcf99ef3d679cf19df3b675ce99cf39671ce19bf3766dcd99af35669cd199f33665cc998f31661cc197f2f65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641,
  0xd019ff3f67dcf99ef3d679cf19df3b675ce99cf39671ce19bf3766dcd99af35669cd199f33665cc998f31661cc197f2f65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641,
  0xd019ff3f67dcf99ef3d679cf19df3b675ce99cf39671ce19bf3766dcd99af35669cd199f33665cc998f31661cc197f2f65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641,
  0xd019ff3f67dcf99ef3d679cf19df3b675ce99cf39671ce19bf3766dcd99af35669cd199f33665cc998f31661cc197f2f65dcb996f2d659cb195f2b655ca994f29651ca193f2764dc9992f25649c9191f23645c8990f21641,
  0xcfd9f73e67bcf59e73c677ced9d73a673ce59c73866fcdd9b73666bcd59a734667ccd99732663cc59873065fcbd9772e65bcb59672c657cad9572a653ca59472864fc9d9372664bc9592724647c8d91722643c859072063f,
  0xcfd9f73e67bcf59e73c677ced9d73a673ce59c73866fcdd9b73666bcd59a734667ccd99732663cc59873065fcbd9772e65bcb59672c657cad9572a653ca59472864fc9d9372664bc9592724647c8d91722643c859072063f,
  0xcfd9f73e67bcf59e73c677ced9d73a673ce59c73866fcdd9b73666bcd59a734667ccd99732663cc59873065fcbd9772e65bcb59672c656caf9572a653ca59472864fc9d9372664bc9592724647c8d91722643c8590320e3f,
  0xcfd9f73e67bcf59e73c677ced9d73a673ce59c73866fcdd9b73666bcd59a734667ccd99732663cc59873065fcbd9772e65bcb59672c657cab95b2a653ca59472864fc9d9372664bc9592724647c8d91722643c859072063f]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem g26 : AllRows 1385280 0 t26 := move (zs:=c26) g25 (by decide) (by decide +kernel)

private noncomputable def t27 : List Info := [
  ⟨1728,1493856,(mask 1729 - 0x0)⟩,
  ⟨1727,1493855,(mask 1729 - 0x2)⟩,
  ⟨1727,1493854,(mask 1729 - 0x4)⟩,
  ⟨1727,1493846,(mask 1729 - 0x400)⟩,
  ⟨1727,1493840,(mask 1729 - 0x10000)⟩,
  ⟨1727,1493827,(mask 1729 - 0x20000000)⟩,
  ⟨1727,1493817,(mask 1729 - 0x8000000000)⟩,
  ⟨1727,1493805,(mask 1729 - 0x8000000000000)⟩,
  ⟨1727,1493782,(mask 1729 - 0x4000000000000000000)⟩,
  ⟨1727,1493755,(mask 1729 - 0x20000000000000000000000000)⟩,
  ⟨1727,1493727,(mask 1729 - 0x200000000000000000000000000000000)⟩,
  ⟨1727,1493725,(mask 1729 - 0x800000000000000000000000000000000)⟩,
  ⟨1727,1493691,(mask 1729 - 0x200000000000000000000000000000000000000000)⟩,
  ⟨1727,1493654,(mask 1729 - 0x400000000000000000000000000000000000000000000000000)⟩,
  ⟨1727,1493621,(mask 1729 - 0x80000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1727,1493575,(mask 1729 - 0x20000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1727,1493536,(mask 1729 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1727,1493487,(mask 1729 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1727,1493463,(mask 1729 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1727,1493413,(mask 1729 - 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1727,1493351,(mask 1729 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1727,1493307,(mask 1729 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1727,1493273,(mask 1729 - 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1727,1493212,(mask 1729 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1727,1493171,(mask 1729 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1727,1493080,(mask 1729 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1727,1493016,(mask 1729 - 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1727,1492931,(mask 1729 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1727,1492889,(mask 1729 - 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1727,1492812,(mask 1729 - 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1727,1492749,(mask 1729 - 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1727,1492658,(mask 1729 - 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1727,1492609,(mask 1729 - 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1727,1492511,(mask 1729 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1727,1492467,(mask 1729 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1727,1492334,(mask 1729 - 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1727,1492288,(mask 1729 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1727,1492163,0x1ffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff⟩,
  ⟨1727,1492201,((1 <<< 1800) + mask 1727 - 0x0)⟩,
  ⟨1727,1492259,((1 <<< 1858) + mask 1727 - 0x0)⟩,
  ⟨1727,1492399,((1 <<< 1998) + mask 1727 - 0x0)⟩]

private noncomputable def c27 : List ℕ := [
  0xd81aff5f6bdd79aef5d6b9d71adf5b6b5d69acf596b1d61abf576add59aaf556a9d51a9f536a5d49a8f516a1d41a7f4f69dd39a6f4d699d31a5f4b695d29a4f49691d21a3f4768dd19a2f45689d11a1f43685d09a0f41681,
  0xd81aff5f6bdd79aef5d6b9d71adf5b6b5d69acf596b1d61abf576add59aaf556a9d51a9f536a5d49a8f516a1d41a7f4f69dd39a6f4d699d31a5f4b695d29a4f49691d21a3f4768dd19a2f45689d11a1f43685d09a0f41681,
  0xd81aff5f6bdd79aef5d6b9d71adf5b6b5d69acf596b1d61abf576add59aaf556a9d51a9f536a5d49a8f516a1d41a7f4f69dd39a6f4d699d31a5f4b695d29a4f49691d21a3f4768dd19a2f45689d11a1f43685d09a0f41681,
  0xd81aff5f6bdd79aef5d6b9d71adf5b6b5d69acf596b1d61abf576add59aaf556a9d51a9f536a5d49a8f516a1d41a7f4f69dd39a6f4d699d31a5f4b695d29a4f49691d21a3f4768dd19a2f45689d11a1f43685d09a0f41681,
  0xd81aff5f6bdd79aef5d6b9d71adf5b6b5d69acf596b1d61abf576add59aaf556a9d51a9f536a5d49a8f516a1d41a7f4f69dd39a6f4d699d31a5f4b695d29a4f49691d21a3f4768dd19a2f45689d11a1f43685d09a0f41681,
  0xd81aff5f6bdd79aef5d6b9d71adf5b6b5d69acf596b1d61abf576add59aaf556a9d51a9f536a5d49a8f516a1d41a7f4f69dd39a6f4d699d31a5f4b695d29a4f49691d21a3f4768dd19a2f45689d11a1f43685d09a0f41681,
  0xd81aff5f6bdd79aef5d6b9d71adf5b6b5d69acf596b1d61abf576add59aaf556a9d51a9f536a5d49a8f516a1d41a7f4f69dd39a6f4d699d31a5f4b695d29a4f49691d21a3f4768dd19a2f45689d11a1f43685d09a0f41681,
  0xd81aff5f6bdd79aef5d6b9d71adf5b6b5d69acf596b1d61abf576add59aaf556a9d51a9f536a5d49a8f516a1d41a7f4f69dd39a6f4d699d31a5f4b695d29a4f49691d21a3f4768dd19a2f45689d11a1f43685d09a0f41681,
  0xd81aff5f6bdd79aef5d6b9d71adf5b6b5d69acf596b1d61abf576add59aaf556a9d51a9f536a5d49a8f516a1d41a7f4f69dd39a6f4d699d31a5f4b695d29a4f49691d21a3f4768dd19a2f45689d11a1f43685d09a0f41681,
  0xd81aff5f6bdd79aef5d6b9d71adf5b6b5d69acf596b1d61abf576add59aaf556a9d51a9f536a5d49a8f516a1d41a7f4f69dd39a6f4d699d31a5f4b695d29a4f49691d21a3f4768dd19a2f45689d11a1f43685d09a0f41681,
  0xd81aff5f6bdd79aef5d6b9d71adf5b6b5d69acf596b1d61abf576add59aaf556a9d51a9f536a5d49a8f516a1d41a7f4f69dd39a6f4d699d31a5f4b695d29a4f49691d21a3f4768dd19a2f45689d11a1f43685d09a0f41681,
  0xd81aff5f6bdd79aef5d6b9d71adf5b6b5d69acf596b1d61abf576add59aaf556a9d51a9f536a5d49a8f516a1d41a7f4f69dd39a6f4d699d31a5f4b695d29a4f49691d21a3f4768dd19a2f45689d11a1f43685d09a0f41681,
  0xd81aff5f6bdd79aef5d6b9d71adf5b6b5d69acf596b1d61abf576add59aaf556a9d51a9f536a5d49a8f516a1d41a7f4f69dd39a6f4d699d31a5f4b695d29a4f49691d21a3f4768dd19a2f45689d11a1f43685d09a0f41681,
  0xd81aff5f6bdd79aef5d6b9d71adf5b6b5d69acf596b1d61abf576add59aaf556a9d51a9f536a5d49a8f516a1d41a7f4f69dd39a6f4d699d31a5f4b695d29a4f49691d21a3f4768dd19a2f45689d11a1f43685d09a0f41681,
  0xd81aff5f6bdd79aef5d6b9d71adf5b6b5d69acf596b1d61abf576add59aaf556a9d51a9f536a5d49a8f516a1d41a7f4f69dd39a6f4d699d31a5f4b695d29a4f49691d21a3f4768dd19a2f45689d11a1f43685d09a0f41681,
  0xd81aff5f6bdd79aef5d6b9d71adf5b6b5d69acf596b1d61abf576add59aaf556a9d51a9f536a5d49a8f516a1d41a7f4f69dd39a6f4d699d31a5f4b695d29a4f49691d21a3f4768dd19a2f45689d11a1f43685d09a0f41681,
  0xd81aff5f6bdd79aef5d6b9d71adf5b6b5d69acf596b1d61abf576add59aaf556a9d51a9f536a5d49a8f516a1d41a7f4f69dd39a6f4d699d31a5f4b695d29a4f49691d21a3f4768dd19a2f45689d11a1f43685d09a0f41681,
  0xd81aff5f6bdd79aef5d6b9d71adf5b6b5d69acf596b1d61abf576add59aaf556a9d51a9f536a5d49a8f516a1d41a7f4f69dd39a6f4d699d31a5f4b695d29a4f49691d21a3f4768dd19a2f45689d11a1f43685d09a0f41681,
  0xd81aff5f6bdd79aef5d6b9d71adf5b6b5d69acf596b1d61abf576add59aaf556a9d51a9f536a5d49a8f516a1d41a7f4f69dd39a6f4d699d31a5f4b695d29a4f49691d21a3f4768dd19a2f45689d11a1f43685d09a0f41681,
  0xd81aff5f6bdd79aef5d6b9d71adf5b6b5d69acf596b1d61abf576add59aaf556a9d51a9f536a5d49a8f516a1d41a7f4f69dd39a6f4d699d31a5f4b695d29a4f49691d21a3f4768dd19a2f45689d11a1f43685d09a0f41681,
  0xd81aff5f6bdd79aef5d6b9d71adf5b6b5d69acf596b1d61abf576add59aaf556a9d51a9f536a5d49a8f516a1d41a7f4f69dd39a6f4d699d31a5f4b695d29a4f49691d21a3f4768dd19a2f45689d11a1f43685d09a0f41681,
  0xd81aff5f6bdd79aef5d6b9d71adf5b6b5d69acf596b1d61abf576add59aaf556a9d51a9f536a5d49a8f516a1d41a7f4f69dd39a6f4d699d31a5f4b695d29a4f49691d21a3f4768dd19a2f45689d11a1f43685d09a0f41681,
  0xd81aff5f6bdd79aef5d6b9d71adf5b6b5d69acf596b1d61abf576add59aaf556a9d51a9f536a5d49a8f516a1d41a7f4f69dd39a6f4d699d31a5f4b695d29a4f49691d21a3f4768dd19a2f45689d11a1f43685d09a0f41681,
  0xd81aff5f6bdd79aef5d6b9d71adf5b6b5d69acf596b1d61abf576add59aaf556a9d51a9f536a5d49a8f516a1d41a7f4f69dd39a6f4d699d31a5f4b695d29a4f49691d21a3f4768dd19a2f45689d11a1f43685d09a0f41681,
  0xd81aff5f6bdd79aef5d6b9d71adf5b6b5d69acf596b1d61abf576add59aaf556a9d51a9f536a5d49a8f516a1d41a7f4f69dd39a6f4d699d31a5f4b695d29a4f49691d21a3f4768dd19a2f45689d11a1f43685d09a0f41681,
  0xd81aff5f6bdd79aef5d6b9d71adf5b6b5d69acf596b1d61abf576add59aaf556a9d51a9f536a5d49a8f516a1d41a7f4f69dd39a6f4d699d31a5f4b695d29a4f49691d21a3f4768dd19a2f45689d11a1f43685d09a0f41681,
  0xd81aff5f6bdd79aef5d6b9d71adf5b6b5d69acf596b1d61abf576add59aaf556a9d51a9f536a5d49a8f516a1d41a7f4f69dd39a6f4d699d31a5f4b695d29a4f49691d21a3f4768dd19a2f45689d11a1f43685d09a0f41681,
  0xd81aff5f6bdd79aef5d6b9d71adf5b6b5d69acf596b1d61abf576add59aaf556a9d51a9f536a5d49a8f516a1d41a7f4f69dd39a6f4d699d31a5f4b695d29a4f49691d21a3f4768dd19a2f45689d11a1f43685d09a0f41681,
  0xd81aff5f6bdd79aef5d6b9d71adf5b6b5d69acf596b1d61abf576add59aaf556a9d51a9f536a5d49a8f516a1d41a7f4f69dd39a6f4d699d31a5f4b695d29a4f49691d21a3f4768dd19a2f45689d11a1f43685d09a0f41681,
  0xd81aff5f6bdd79aef5d6b9d71adf5b6b5d69acf596b1d61abf576add59aaf556a9d51a9f536a5d49a8f516a1d41a7f4f69dd39a6f4d699d31a5f4b695d29a4f49691d21a3f4768dd19a2f45689d11a1f43685d09a0f41681,
  0xd81aff5f6bdd79aef5d6b9d71adf5b6b5d69acf596b1d61abf576add59aaf556a9d51a9f536a5d49a8f516a1d41a7f4f69dd39a6f4d699d31a5f4b695d29a4f49691d21a3f4768dd19a2f45689d11a1f43685d09a0f41681,
  0xd81aff5f6bdd79aef5d6b9d71adf5b6b5d69acf596b1d61abf576add59aaf556a9d51a9f536a5d49a8f516a1d41a7f4f69dd39a6f4d699d31a5f4b695d29a4f49691d21a3f4768dd19a2f45689d11a1f43685d09a0f41681,
  0xd81aff5f6bdd79aef5d6b9d71adf5b6b5d69acf596b1d61abf576add59aaf556a9d51a9f536a5d49a8f516a1d41a7f4f69dd39a6f4d699d31a5f4b695d29a4f49691d21a3f4768dd19a2f45689d11a1f43685d09a0f41681,
  0xd81aff5f6bdd79aef5d6b9d71adf5b6b5d69acf596b1d61abf576add59aaf556a9d51a9f536a5d49a8f516a1d41a7f4f69dd39a6f4d699d31a5f4b695d29a4f49691d21a3f4768dd19a2f45689d11a1f43685d09a0f41681,
  0xd81aff5f6bdd79aef5d6b9d71adf5b6b5d69acf596b1d61abf576add59aaf556a9d51a9f536a5d49a8f516a1d41a7f4f69dd39a6f4d699d31a5f4b695d29a4f49691d21a3f4768dd19a2f45689d11a1f43685d09a0f41681,
  0xd81aff5f6bdd79aef5d6b9d71adf5b6b5d69acf596b1d61abf576add59aaf556a9d51a9f536a5d49a8f516a1d41a7f4f69dd39a6f4d699d31a5f4b695d29a4f49691d21a3f4768dd19a2f45689d11a1f43685d09a0f41681,
  0xd81aff5f6bdd79aef5d6b9d71adf5b6b5d69acf596b1d61abf576add59aaf556a9d51a9f536a5d49a8f516a1d41a7f4f69dd39a6f4d699d31a5f4b695d29a4f49691d21a3f4768dd19a2f45689d11a1f43685d09a0f41681,
  0xd81aff5f6bdd79aef5d6b9d71adf5b6b5d69acf596b1d61abf576add59aaf556a9d51a9f536a5d49a8f516a1d41a7f4e69bd35a674c697d2da574a693d25a474868fd1da374668bd15a2744687d0da1742683d05a074067f,
  0xd7daf75e6bbd75ae75c6b7d6dad75a6b3d65ac7586afd5dab7566abd55aa7546a7d4da97526a3d45a875069fd3da774e69bd35a674c697d2da574a693d25a474868fd1da374668bd15a2744687d0da1742683d05a074067f,
  0xd7daf75e6bbd75ae75c6b7d6dad75a6b3d65ac7586afd5dab7566abd55aa7546a7d4da97526a3d45a875069fd3da774e69bd35a674c697d2da574a693d25a474868fd1da374668bd15a2744687d0da1742683d05a074067f,
  0xd7daf75e6bbd75ae75c6b7d6dad75a6b3d65ac7586afd5dab7566abd55aa7546a7d4da97526a3d45a875069fd3da734ee9bd35a674c697d2da574a693d25a474868fd1da374668bd15a2744686d0fa1742683d05a074067f]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem g27 : AllRows 1493856 0 t27 := move (zs:=c27) g26 (by decide) (by decide +kernel)

private noncomputable def t28 : List Info := [
  ⟨1792,1606528,(mask 1793 - 0x0)⟩,
  ⟨1791,1606527,(mask 1793 - 0x2)⟩,
  ⟨1791,1606526,(mask 1793 - 0x4)⟩,
  ⟨1791,1606518,(mask 1793 - 0x400)⟩,
  ⟨1791,1606512,(mask 1793 - 0x10000)⟩,
  ⟨1791,1606499,(mask 1793 - 0x20000000)⟩,
  ⟨1791,1606489,(mask 1793 - 0x8000000000)⟩,
  ⟨1791,1606477,(mask 1793 - 0x8000000000000)⟩,
  ⟨1791,1606454,(mask 1793 - 0x4000000000000000000)⟩,
  ⟨1791,1606427,(mask 1793 - 0x20000000000000000000000000)⟩,
  ⟨1791,1606399,(mask 1793 - 0x200000000000000000000000000000000)⟩,
  ⟨1791,1606397,(mask 1793 - 0x800000000000000000000000000000000)⟩,
  ⟨1791,1606363,(mask 1793 - 0x200000000000000000000000000000000000000000)⟩,
  ⟨1791,1606326,(mask 1793 - 0x400000000000000000000000000000000000000000000000000)⟩,
  ⟨1791,1606293,(mask 1793 - 0x80000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1791,1606247,(mask 1793 - 0x20000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1791,1606208,(mask 1793 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1791,1606159,(mask 1793 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1791,1606135,(mask 1793 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1791,1606085,(mask 1793 - 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1791,1606023,(mask 1793 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1791,1605979,(mask 1793 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1791,1605945,(mask 1793 - 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1791,1605884,(mask 1793 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1791,1605843,(mask 1793 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1791,1605752,(mask 1793 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1791,1605688,(mask 1793 - 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1791,1605603,(mask 1793 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1791,1605561,(mask 1793 - 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1791,1605484,(mask 1793 - 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1791,1605421,(mask 1793 - 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1791,1605330,(mask 1793 - 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1791,1605281,(mask 1793 - 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1791,1605183,(mask 1793 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1791,1605139,(mask 1793 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1791,1605006,(mask 1793 - 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1791,1604960,(mask 1793 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1791,1604835,(mask 1793 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1791,1604745,((1 <<< 1800) + mask 1791 - 0x0)⟩,
  ⟨1791,1604803,((1 <<< 1858) + mask 1791 - 0x0)⟩,
  ⟨1791,1604943,((1 <<< 1998) + mask 1791 - 0x0)⟩]

private noncomputable def c28 : List ℕ := [
  0xe01bff7f6fddf9bef7d6f9df1bdf7b6f5de9bcf796f1de1bbf776eddd9baf756e9dd1b9f736e5dc9b8f716e1dc1b7f6f6dddb9b6f6d6d9db1b5f6b6d5da9b4f696d1da1b3f676cdd99b2f656c9d91b1f636c5d89b0f616c1,
  0xe01bff7f6fddf9bef7d6f9df1bdf7b6f5de9bcf796f1de1bbf776eddd9baf756e9dd1b9f736e5dc9b8f716e1dc1b7f6f6dddb9b6f6d6d9db1b5f6b6d5da9b4f696d1da1b3f676cdd99b2f656c9d91b1f636c5d89b0f616c1,
  0xe01bff7f6fddf9bef7d6f9df1bdf7b6f5de9bcf796f1de1bbf776eddd9baf756e9dd1b9f736e5dc9b8f716e1dc1b7f6f6dddb9b6f6d6d9db1b5f6b6d5da9b4f696d1da1b3f676cdd99b2f656c9d91b1f636c5d89b0f616c1,
  0xe01bff7f6fddf9bef7d6f9df1bdf7b6f5de9bcf796f1de1bbf776eddd9baf756e9dd1b9f736e5dc9b8f716e1dc1b7f6f6dddb9b6f6d6d9db1b5f6b6d5da9b4f696d1da1b3f676cdd99b2f656c9d91b1f636c5d89b0f616c1,
  0xe01bff7f6fddf9bef7d6f9df1bdf7b6f5de9bcf796f1de1bbf776eddd9baf756e9dd1b9f736e5dc9b8f716e1dc1b7f6f6dddb9b6f6d6d9db1b5f6b6d5da9b4f696d1da1b3f676cdd99b2f656c9d91b1f636c5d89b0f616c1,
  0xe01bff7f6fddf9bef7d6f9df1bdf7b6f5de9bcf796f1de1bbf776eddd9baf756e9dd1b9f736e5dc9b8f716e1dc1b7f6f6dddb9b6f6d6d9db1b5f6b6d5da9b4f696d1da1b3f676cdd99b2f656c9d91b1f636c5d89b0f616c1,
  0xe01bff7f6fddf9bef7d6f9df1bdf7b6f5de9bcf796f1de1bbf776eddd9baf756e9dd1b9f736e5dc9b8f716e1dc1b7f6f6dddb9b6f6d6d9db1b5f6b6d5da9b4f696d1da1b3f676cdd99b2f656c9d91b1f636c5d89b0f616c1,
  0xe01bff7f6fddf9bef7d6f9df1bdf7b6f5de9bcf796f1de1bbf776eddd9baf756e9dd1b9f736e5dc9b8f716e1dc1b7f6f6dddb9b6f6d6d9db1b5f6b6d5da9b4f696d1da1b3f676cdd99b2f656c9d91b1f636c5d89b0f616c1,
  0xe01bff7f6fddf9bef7d6f9df1bdf7b6f5de9bcf796f1de1bbf776eddd9baf756e9dd1b9f736e5dc9b8f716e1dc1b7f6f6dddb9b6f6d6d9db1b5f6b6d5da9b4f696d1da1b3f676cdd99b2f656c9d91b1f636c5d89b0f616c1,
  0xe01bff7f6fddf9bef7d6f9df1bdf7b6f5de9bcf796f1de1bbf776eddd9baf756e9dd1b9f736e5dc9b8f716e1dc1b7f6f6dddb9b6f6d6d9db1b5f6b6d5da9b4f696d1da1b3f676cdd99b2f656c9d91b1f636c5d89b0f616c1,
  0xe01bff7f6fddf9bef7d6f9df1bdf7b6f5de9bcf796f1de1bbf776eddd9baf756e9dd1b9f736e5dc9b8f716e1dc1b7f6f6dddb9b6f6d6d9db1b5f6b6d5da9b4f696d1da1b3f676cdd99b2f656c9d91b1f636c5d89b0f616c1,
  0xe01bff7f6fddf9bef7d6f9df1bdf7b6f5de9bcf796f1de1bbf776eddd9baf756e9dd1b9f736e5dc9b8f716e1dc1b7f6f6dddb9b6f6d6d9db1b5f6b6d5da9b4f696d1da1b3f676cdd99b2f656c9d91b1f636c5d89b0f616c1,
  0xe01bff7f6fddf9bef7d6f9df1bdf7b6f5de9bcf796f1de1bbf776eddd9baf756e9dd1b9f736e5dc9b8f716e1dc1b7f6f6dddb9b6f6d6d9db1b5f6b6d5da9b4f696d1da1b3f676cdd99b2f656c9d91b1f636c5d89b0f616c1,
  0xe01bff7f6fddf9bef7d6f9df1bdf7b6f5de9bcf796f1de1bbf776eddd9baf756e9dd1b9f736e5dc9b8f716e1dc1b7f6f6dddb9b6f6d6d9db1b5f6b6d5da9b4f696d1da1b3f676cdd99b2f656c9d91b1f636c5d89b0f616c1,
  0xe01bff7f6fddf9bef7d6f9df1bdf7b6f5de9bcf796f1de1bbf776eddd9baf756e9dd1b9f736e5dc9b8f716e1dc1b7f6f6dddb9b6f6d6d9db1b5f6b6d5da9b4f696d1da1b3f676cdd99b2f656c9d91b1f636c5d89b0f616c1,
  0xe01bff7f6fddf9bef7d6f9df1bdf7b6f5de9bcf796f1de1bbf776eddd9baf756e9dd1b9f736e5dc9b8f716e1dc1b7f6f6dddb9b6f6d6d9db1b5f6b6d5da9b4f696d1da1b3f676cdd99b2f656c9d91b1f636c5d89b0f616c1,
  0xe01bff7f6fddf9bef7d6f9df1bdf7b6f5de9bcf796f1de1bbf776eddd9baf756e9dd1b9f736e5dc9b8f716e1dc1b7f6f6dddb9b6f6d6d9db1b5f6b6d5da9b4f696d1da1b3f676cdd99b2f656c9d91b1f636c5d89b0f616c1,
  0xe01bff7f6fddf9bef7d6f9df1bdf7b6f5de9bcf796f1de1bbf776eddd9baf756e9dd1b9f736e5dc9b8f716e1dc1b7f6f6dddb9b6f6d6d9db1b5f6b6d5da9b4f696d1da1b3f676cdd99b2f656c9d91b1f636c5d89b0f616c1,
  0xe01bff7f6fddf9bef7d6f9df1bdf7b6f5de9bcf796f1de1bbf776eddd9baf756e9dd1b9f736e5dc9b8f716e1dc1b7f6f6dddb9b6f6d6d9db1b5f6b6d5da9b4f696d1da1b3f676cdd99b2f656c9d91b1f636c5d89b0f616c1,
  0xe01bff7f6fddf9bef7d6f9df1bdf7b6f5de9bcf796f1de1bbf776eddd9baf756e9dd1b9f736e5dc9b8f716e1dc1b7f6f6dddb9b6f6d6d9db1b5f6b6d5da9b4f696d1da1b3f676cdd99b2f656c9d91b1f636c5d89b0f616c1,
  0xe01bff7f6fddf9bef7d6f9df1bdf7b6f5de9bcf796f1de1bbf776eddd9baf756e9dd1b9f736e5dc9b8f716e1dc1b7f6f6dddb9b6f6d6d9db1b5f6b6d5da9b4f696d1da1b3f676cdd99b2f656c9d91b1f636c5d89b0f616c1,
  0xe01bff7f6fddf9bef7d6f9df1bdf7b6f5de9bcf796f1de1bbf776eddd9baf756e9dd1b9f736e5dc9b8f716e1dc1b7f6f6dddb9b6f6d6d9db1b5f6b6d5da9b4f696d1da1b3f676cdd99b2f656c9d91b1f636c5d89b0f616c1,
  0xe01bff7f6fddf9bef7d6f9df1bdf7b6f5de9bcf796f1de1bbf776eddd9baf756e9dd1b9f736e5dc9b8f716e1dc1b7f6f6dddb9b6f6d6d9db1b5f6b6d5da9b4f696d1da1b3f676cdd99b2f656c9d91b1f636c5d89b0f616c1,
  0xe01bff7f6fddf9bef7d6f9df1bdf7b6f5de9bcf796f1de1bbf776eddd9baf756e9dd1b9f736e5dc9b8f716e1dc1b7f6f6dddb9b6f6d6d9db1b5f6b6d5da9b4f696d1da1b3f676cdd99b2f656c9d91b1f636c5d89b0f616c1,
  0xe01bff7f6fddf9bef7d6f9df1bdf7b6f5de9bcf796f1de1bbf776eddd9baf756e9dd1b9f736e5dc9b8f716e1dc1b7f6f6dddb9b6f6d6d9db1b5f6b6d5da9b4f696d1da1b3f676cdd99b2f656c9d91b1f636c5d89b0f616c1,
  0xe01bff7f6fddf9bef7d6f9df1bdf7b6f5de9bcf796f1de1bbf776eddd9baf756e9dd1b9f736e5dc9b8f716e1dc1b7f6f6dddb9b6f6d6d9db1b5f6b6d5da9b4f696d1da1b3f676cdd99b2f656c9d91b1f636c5d89b0f616c1,
  0xe01bff7f6fddf9bef7d6f9df1bdf7b6f5de9bcf796f1de1bbf776eddd9baf756e9dd1b9f736e5dc9b8f716e1dc1b7f6f6dddb9b6f6d6d9db1b5f6b6d5da9b4f696d1da1b3f676cdd99b2f656c9d91b1f636c5d89b0f616c1,
  0xe01bff7f6fddf9bef7d6f9df1bdf7b6f5de9bcf796f1de1bbf776eddd9baf756e9dd1b9f736e5dc9b8f716e1dc1b7f6f6dddb9b6f6d6d9db1b5f6b6d5da9b4f696d1da1b3f676cdd99b2f656c9d91b1f636c5d89b0f616c1,
  0xe01bff7f6fddf9bef7d6f9df1bdf7b6f5de9bcf796f1de1bbf776eddd9baf756e9dd1b9f736e5dc9b8f716e1dc1b7f6f6dddb9b6f6d6d9db1b5f6b6d5da9b4f696d1da1b3f676cdd99b2f656c9d91b1f636c5d89b0f616c1,
  0xe01bff7f6fddf9bef7d6f9df1bdf7b6f5de9bcf796f1de1bbf776eddd9baf756e9dd1b9f736e5dc9b8f716e1dc1b7f6f6dddb9b6f6d6d9db1b5f6b6d5da9b4f696d1da1b3f676cdd99b2f656c9d91b1f636c5d89b0f616c1,
  0xe01bff7f6fddf9bef7d6f9df1bdf7b6f5de9bcf796f1de1bbf776eddd9baf756e9dd1b9f736e5dc9b8f716e1dc1b7f6f6dddb9b6f6d6d9db1b5f6b6d5da9b4f696d1da1b3f676cdd99b2f656c9d91b1f636c5d89b0f616c1,
  0xe01bff7f6fddf9bef7d6f9df1bdf7b6f5de9bcf796f1de1bbf776eddd9baf756e9dd1b9f736e5dc9b8f716e1dc1b7f6f6dddb9b6f6d6d9db1b5f6b6d5da9b4f696d1da1b3f676cdd99b2f656c9d91b1f636c5d89b0f616c1,
  0xe01bff7f6fddf9bef7d6f9df1bdf7b6f5de9bcf796f1de1bbf776eddd9baf756e9dd1b9f736e5dc9b8f716e1dc1b7f6f6dddb9b6f6d6d9db1b5f6b6d5da9b4f696d1da1b3f676cdd99b2f656c9d91b1f636c5d89b0f616c1,
  0xe01bff7f6fddf9bef7d6f9df1bdf7b6f5de9bcf796f1de1bbf776eddd9baf756e9dd1b9f736e5dc9b8f716e1dc1b7f6f6dddb9b6f6d6d9db1b5f6b6d5da9b4f696d1da1b3f676cdd99b2f656c9d91b1f636c5d89b0f616c1,
  0xe01bff7f6fddf9bef7d6f9df1bdf7b6f5de9bcf796f1de1bbf776eddd9baf756e9dd1b9f736e5dc9b8f716e1dc1b7f6f6dddb9b6f6d6d9db1b5f6b6d5da9b4f696d1da1b3f676cdd99b2f656c9d91b1f636c5d89b0f616c1,
  0xe01bff7f6fddf9bef7d6f9df1bdf7b6f5de9bcf796f1de1bbf776eddd9baf756e9dd1b9f736e5dc9b8f716e1dc1b7f6f6dddb9b6f6d6d9db1b5f6b6d5da9b4f696d1da1b3f676cdd99b2f656c9d91b1f636c5d89b0f616c1,
  0xe01bff7f6fddf9bef7d6f9df1bdf7b6f5de9bcf796f1de1bbf776eddd9baf756e9dd1b9f736e5dc9b8f716e1dc1b7f6f6dddb9b6f6d6d9db1b5f6b6d5da9b4f696d1da1b3f676cdd99b2f656c9d91b1f636c5d89b0f616c1,
  0xe01bff7f6fddf9bef7d6f9df1bdf7b6f5de9bcf796f1de1bbf776eddd9baf756e9dd1b9f736e5dc9b8f716e1dc1b7f6f6dddb9b6f6d6d9db1b5f6b6d5da9b4f696d1da1b3f676cdd99b2f656c9d91b1f636c5d89b0f616c1,
  0xdfdbf77e6fbdf5be77c6f7dedbd77a6f3de5bc7786efdddbb7766ebdd5ba7746e7dcdb97726e3dc5b87706dfdbdb776e6dbdb5b676c6d7dadb576a6d3da3b4b686cfd9db37666cbd95b27646c7d8db17626c3d85b07606bf,
  0xdfdbf77e6fbdf5be77c6f7dedbd77a6f3de5bc7786eeddfbb7766ebdd5ba7746e7dcdb97726e3dc5b87706dfdbdb776e6dbdb5b676c6d7dadb576a6d3da5b47686cfd9db37666cbd95b27646c7d8db17626c3d85b07606bf,
  0xdfdbf77e6fbdf5be77c6f7dedbd77a6f3de5bc7786efdddbb7766ebdd5ba7746e7dcdb97726e3dc5b87706dfdbdb776e6dbdb5b676c6d7dadb576a6d3da5b47686cfd9db37666cbd95b27646c7d8db17626c3d85b07606bf]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem g28 : AllRows 1606528 0 t28 := move (zs:=c28) g27 (by decide) (by decide +kernel)

private noncomputable def t29 : List Info := [
  ⟨1856,1723296,(mask 1857 - 0x0)⟩,
  ⟨1855,1723295,(mask 1857 - 0x2)⟩,
  ⟨1855,1723294,(mask 1857 - 0x4)⟩,
  ⟨1855,1723286,(mask 1857 - 0x400)⟩,
  ⟨1855,1723280,(mask 1857 - 0x10000)⟩,
  ⟨1855,1723267,(mask 1857 - 0x20000000)⟩,
  ⟨1855,1723257,(mask 1857 - 0x8000000000)⟩,
  ⟨1855,1723245,(mask 1857 - 0x8000000000000)⟩,
  ⟨1855,1723222,(mask 1857 - 0x4000000000000000000)⟩,
  ⟨1855,1723195,(mask 1857 - 0x20000000000000000000000000)⟩,
  ⟨1855,1723167,(mask 1857 - 0x200000000000000000000000000000000)⟩,
  ⟨1855,1723165,(mask 1857 - 0x800000000000000000000000000000000)⟩,
  ⟨1855,1723131,(mask 1857 - 0x200000000000000000000000000000000000000000)⟩,
  ⟨1855,1723094,(mask 1857 - 0x400000000000000000000000000000000000000000000000000)⟩,
  ⟨1855,1723061,(mask 1857 - 0x80000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1855,1723015,(mask 1857 - 0x20000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1855,1722976,(mask 1857 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1855,1722927,(mask 1857 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1855,1722903,(mask 1857 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1855,1722853,(mask 1857 - 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1855,1722791,(mask 1857 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1855,1722747,(mask 1857 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1855,1722713,(mask 1857 - 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1855,1722652,(mask 1857 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1855,1722611,(mask 1857 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1855,1722520,(mask 1857 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1855,1722456,(mask 1857 - 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1855,1722371,(mask 1857 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1855,1722329,(mask 1857 - 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1855,1722252,(mask 1857 - 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1855,1722189,(mask 1857 - 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1855,1722098,(mask 1857 - 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1855,1722049,(mask 1857 - 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1855,1721951,(mask 1857 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1855,1721907,(mask 1857 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1855,1721774,(mask 1857 - 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1855,1721728,(mask 1857 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1855,1721603,(mask 1857 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1855,1721497,(mask 1857 - 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1855,1721443,((1 <<< 1858) + mask 1855 - 0x0)⟩,
  ⟨1855,1721583,((1 <<< 1998) + mask 1855 - 0x0)⟩]

private noncomputable def c29 : List ℕ := [
  0xe81cff9f73de79cef9d739e71cdf9b735e69ccf99731e61cbf9772de59caf95729e51c9f93725e49c8f91721e41c7f8f71de39c6f8d719e31c5f8b715e29c4f89711e21c3f8770de19c2f85709e11c1f83705e09c0f81701,
  0xe81cff9f73de79cef9d739e71cdf9b735e69ccf99731e61cbf9772de59caf95729e51c9f93725e49c8f91721e41c7f8f71de39c6f8d719e31c5f8b715e29c4f89711e21c3f8770de19c2f85709e11c1f83705e09c0f81701,
  0xe81cff9f73de79cef9d739e71cdf9b735e69ccf99731e61cbf9772de59caf95729e51c9f93725e49c8f91721e41c7f8f71de39c6f8d719e31c5f8b715e29c4f89711e21c3f8770de19c2f85709e11c1f83705e09c0f81701,
  0xe81cff9f73de79cef9d739e71cdf9b735e69ccf99731e61cbf9772de59caf95729e51c9f93725e49c8f91721e41c7f8f71de39c6f8d719e31c5f8b715e29c4f89711e21c3f8770de19c2f85709e11c1f83705e09c0f81701,
  0xe81cff9f73de79cef9d739e71cdf9b735e69ccf99731e61cbf9772de59caf95729e51c9f93725e49c8f91721e41c7f8f71de39c6f8d719e31c5f8b715e29c4f89711e21c3f8770de19c2f85709e11c1f83705e09c0f81701,
  0xe81cff9f73de79cef9d739e71cdf9b735e69ccf99731e61cbf9772de59caf95729e51c9f93725e49c8f91721e41c7f8f71de39c6f8d719e31c5f8b715e29c4f89711e21c3f8770de19c2f85709e11c1f83705e09c0f81701,
  0xe81cff9f73de79cef9d739e71cdf9b735e69ccf99731e61cbf9772de59caf95729e51c9f93725e49c8f91721e41c7f8f71de39c6f8d719e31c5f8b715e29c4f89711e21c3f8770de19c2f85709e11c1f83705e09c0f81701,
  0xe81cff9f73de79cef9d739e71cdf9b735e69ccf99731e61cbf9772de59caf95729e51c9f93725e49c8f91721e41c7f8f71de39c6f8d719e31c5f8b715e29c4f89711e21c3f8770de19c2f85709e11c1f83705e09c0f81701,
  0xe81cff9f73de79cef9d739e71cdf9b735e69ccf99731e61cbf9772de59caf95729e51c9f93725e49c8f91721e41c7f8f71de39c6f8d719e31c5f8b715e29c4f89711e21c3f8770de19c2f85709e11c1f83705e09c0f81701,
  0xe81cff9f73de79cef9d739e71cdf9b735e69ccf99731e61cbf9772de59caf95729e51c9f93725e49c8f91721e41c7f8f71de39c6f8d719e31c5f8b715e29c4f89711e21c3f8770de19c2f85709e11c1f83705e09c0f81701,
  0xe81cff9f73de79cef9d739e71cdf9b735e69ccf99731e61cbf9772de59caf95729e51c9f93725e49c8f91721e41c7f8f71de39c6f8d719e31c5f8b715e29c4f89711e21c3f8770de19c2f85709e11c1f83705e09c0f81701,
  0xe81cff9f73de79cef9d739e71cdf9b735e69ccf99731e61cbf9772de59caf95729e51c9f93725e49c8f91721e41c7f8f71de39c6f8d719e31c5f8b715e29c4f89711e21c3f8770de19c2f85709e11c1f83705e09c0f81701,
  0xe81cff9f73de79cef9d739e71cdf9b735e69ccf99731e61cbf9772de59caf95729e51c9f93725e49c8f91721e41c7f8f71de39c6f8d719e31c5f8b715e29c4f89711e21c3f8770de19c2f85709e11c1f83705e09c0f81701,
  0xe81cff9f73de79cef9d739e71cdf9b735e69ccf99731e61cbf9772de59caf95729e51c9f93725e49c8f91721e41c7f8f71de39c6f8d719e31c5f8b715e29c4f89711e21c3f8770de19c2f85709e11c1f83705e09c0f81701,
  0xe81cff9f73de79cef9d739e71cdf9b735e69ccf99731e61cbf9772de59caf95729e51c9f93725e49c8f91721e41c7f8f71de39c6f8d719e31c5f8b715e29c4f89711e21c3f8770de19c2f85709e11c1f83705e09c0f81701,
  0xe81cff9f73de79cef9d739e71cdf9b735e69ccf99731e61cbf9772de59caf95729e51c9f93725e49c8f91721e41c7f8f71de39c6f8d719e31c5f8b715e29c4f89711e21c3f8770de19c2f85709e11c1f83705e09c0f81701,
  0xe81cff9f73de79cef9d739e71cdf9b735e69ccf99731e61cbf9772de59caf95729e51c9f93725e49c8f91721e41c7f8f71de39c6f8d719e31c5f8b715e29c4f89711e21c3f8770de19c2f85709e11c1f83705e09c0f81701,
  0xe81cff9f73de79cef9d739e71cdf9b735e69ccf99731e61cbf9772de59caf95729e51c9f93725e49c8f91721e41c7f8f71de39c6f8d719e31c5f8b715e29c4f89711e21c3f8770de19c2f85709e11c1f83705e09c0f81701,
  0xe81cff9f73de79cef9d739e71cdf9b735e69ccf99731e61cbf9772de59caf95729e51c9f93725e49c8f91721e41c7f8f71de39c6f8d719e31c5f8b715e29c4f89711e21c3f8770de19c2f85709e11c1f83705e09c0f81701,
  0xe81cff9f73de79cef9d739e71cdf9b735e69ccf99731e61cbf9772de59caf95729e51c9f93725e49c8f91721e41c7f8f71de39c6f8d719e31c5f8b715e29c4f89711e21c3f8770de19c2f85709e11c1f83705e09c0f81701,
  0xe81cff9f73de79cef9d739e71cdf9b735e69ccf99731e61cbf9772de59caf95729e51c9f93725e49c8f91721e41c7f8f71de39c6f8d719e31c5f8b715e29c4f89711e21c3f8770de19c2f85709e11c1f83705e09c0f81701,
  0xe81cff9f73de79cef9d739e71cdf9b735e69ccf99731e61cbf9772de59caf95729e51c9f93725e49c8f91721e41c7f8f71de39c6f8d719e31c5f8b715e29c4f89711e21c3f8770de19c2f85709e11c1f83705e09c0f81701,
  0xe81cff9f73de79cef9d739e71cdf9b735e69ccf99731e61cbf9772de59caf95729e51c9f93725e49c8f91721e41c7f8f71de39c6f8d719e31c5f8b715e29c4f89711e21c3f8770de19c2f85709e11c1f83705e09c0f81701,
  0xe81cff9f73de79cef9d739e71cdf9b735e69ccf99731e61cbf9772de59caf95729e51c9f93725e49c8f91721e41c7f8f71de39c6f8d719e31c5f8b715e29c4f89711e21c3f8770de19c2f85709e11c1f83705e09c0f81701,
  0xe81cff9f73de79cef9d739e71cdf9b735e69ccf99731e61cbf9772de59caf95729e51c9f93725e49c8f91721e41c7f8f71de39c6f8d719e31c5f8b715e29c4f89711e21c3f8770de19c2f85709e11c1f83705e09c0f81701,
  0xe81cff9f73de79cef9d739e71cdf9b735e69ccf99731e61cbf9772de59caf95729e51c9f93725e49c8f91721e41c7f8f71de39c6f8d719e31c5f8b715e29c4f89711e21c3f8770de19c2f85709e11c1f83705e09c0f81701,
  0xe81cff9f73de79cef9d739e71cdf9b735e69ccf99731e61cbf9772de59caf95729e51c9f93725e49c8f91721e41c7f8f71de39c6f8d719e31c5f8b715e29c4f89711e21c3f8770de19c2f85709e11c1f83705e09c0f81701,
  0xe81cff9f73de79cef9d739e71cdf9b735e69ccf99731e61cbf9772de59caf95729e51c9f93725e49c8f91721e41c7f8f71de39c6f8d719e31c5f8b715e29c4f89711e21c3f8770de19c2f85709e11c1f83705e09c0f81701,
  0xe81cff9f73de79cef9d739e71cdf9b735e69ccf99731e61cbf9772de59caf95729e51c9f93725e49c8f91721e41c7f8f71de39c6f8d719e31c5f8b715e29c4f89711e21c3f8770de19c2f85709e11c1f83705e09c0f81701,
  0xe81cff9f73de79cef9d739e71cdf9b735e69ccf99731e61cbf9772de59caf95729e51c9f93725e49c8f91721e41c7f8f71de39c6f8d719e31c5f8b715e29c4f89711e21c3f8770de19c2f85709e11c1f83705e09c0f81701,
  0xe81cff9f73de79cef9d739e71cdf9b735e69ccf99731e61cbf9772de59caf95729e51c9f93725e49c8f91721e41c7f8f71de39c6f8d719e31c5f8b715e29c4f89711e21c3f8770de19c2f85709e11c1f83705e09c0f81701,
  0xe81cff9f73de79cef9d739e71cdf9b735e69ccf99731e61cbf9772de59caf95729e51c9f93725e49c8f91721e41c7f8f71de39c6f8d719e31c5f8b715e29c4f89711e21c3f8770de19c2f85709e11c1f83705e09c0f81701,
  0xe81cff9f73de79cef9d739e71cdf9b735e69ccf99731e61cbf9772de59caf95729e51c9f93725e49c8f91721e41c7f8f71de39c6f8d719e31c5f8b715e29c4f89711e21c3f8770de19c2f85709e11c1f83705e09c0f81701,
  0xe81cff9f73de79cef9d739e71cdf9b735e69ccf99731e61cbf9772de59caf95729e51c9f93725e49c8f91721e41c7f8f71de39c6f8d719e31c5f8b715e29c4f89711e21c3f8770de19c2f85709e11c1f83705e09c0f81701,
  0xe81cff9f73de79cef9d739e71cdf9b735e69ccf99731e61cbf9772de59caf95729e51c9f93725e49c8f91721e41c7f8f71de39c6f8d719e31c5f8b715e29c4f89711e21c3f8770de19c2f85709e11c1f83705e09c0f81701,
  0xe81cff9f73de79cef9d739e71cdf9b735e69ccf99731e61cbf9772de59caf95729e51c9f93725e49c8f91721e41c7f8f71de39c6f8d719e31c5f8b715e29c4f89711e21c3f8770de19c2f85709e11c1f83705e09c0f81701,
  0xe81cff9f73de79cef9d739e71cdf9b735e69ccf99731e61cbf9772de59caf95729e51c9f93725e49c8f91721e41c7f8f71de39c6f8d719e31c5f8b715e29c4f89711e21c3f8770de19c2f85709e11c1f83705e09c0f81701,
  0xe81cff9f73de79cef9d739e71cdf9b735e69ccf99731e61cbf9772de59caf95729e51c9f93725e49c8f91721e41c7f8f71de39c6f8d719e31c5f8b715e29c4f89711e21c3f8770de19c2f85709e11c1f83705e09c0f81701,
  0xe81cff9f73de79cef9d739e71cdf9b735e69ccf99731e61cbf9772de59caf95729e51c9f93725e49c8f91721e41c7f8f71de39c6f8d719e31c5f8b715e29c4f89711e21c3f8770de19c2f85709e0dc1782703e05c07806ff,
  0xe7dcf79e73be75ce79c737e6dcd79a733e65cc79872fe5dcb79672be55ca794727e4dc9791f24e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07806ff,
  0xe7dcf79e73be75ce79c737e6dcd39af33e65cc79872fe5dcb79672be55ca794727e4dc9792723e45c879071fe3dc778e71be35c678c717e2dc578a713e25c478870fe1dc378670be15c2784707e0dc1782703e05c07806ff]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem g29 : AllRows 1723296 0 t29 := move (zs:=c29) g28 (by decide) (by decide +kernel)

private noncomputable def t30 : List Info := [
  ⟨1862,1734453,(mask 1863 - 0x0)⟩,
  ⟨1861,1734452,(mask 1863 - 0x2)⟩,
  ⟨1861,1734451,(mask 1863 - 0x4)⟩,
  ⟨1861,1734443,(mask 1863 - 0x400)⟩,
  ⟨1861,1734437,(mask 1863 - 0x10000)⟩,
  ⟨1861,1734424,(mask 1863 - 0x20000000)⟩,
  ⟨1861,1734414,(mask 1863 - 0x8000000000)⟩,
  ⟨1861,1734402,(mask 1863 - 0x8000000000000)⟩,
  ⟨1861,1734379,(mask 1863 - 0x4000000000000000000)⟩,
  ⟨1861,1734352,(mask 1863 - 0x20000000000000000000000000)⟩,
  ⟨1861,1734324,(mask 1863 - 0x200000000000000000000000000000000)⟩,
  ⟨1861,1734322,(mask 1863 - 0x800000000000000000000000000000000)⟩,
  ⟨1861,1734288,(mask 1863 - 0x200000000000000000000000000000000000000000)⟩,
  ⟨1861,1734251,(mask 1863 - 0x400000000000000000000000000000000000000000000000000)⟩,
  ⟨1861,1734218,(mask 1863 - 0x80000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1861,1734172,(mask 1863 - 0x20000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1861,1734133,(mask 1863 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1861,1734084,(mask 1863 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1861,1734060,(mask 1863 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1861,1734010,(mask 1863 - 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1861,1733948,(mask 1863 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1861,1733904,(mask 1863 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1861,1733870,(mask 1863 - 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1861,1733809,(mask 1863 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1861,1733768,(mask 1863 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1861,1733677,(mask 1863 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1861,1733613,(mask 1863 - 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1861,1733528,(mask 1863 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1861,1733486,(mask 1863 - 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1861,1733409,(mask 1863 - 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1861,1733346,(mask 1863 - 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1861,1733255,(mask 1863 - 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1861,1733206,(mask 1863 - 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1861,1733108,(mask 1863 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1861,1733064,(mask 1863 - 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1861,1732931,(mask 1863 - 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1861,1732885,(mask 1863 - 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1861,1732760,(mask 1863 - 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1861,1732654,(mask 1863 - 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩,
  ⟨1861,1732596,0x7dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff⟩,
  ⟨1861,1732728,((1 <<< 1998) + mask 1861 - 0x0)⟩]

private noncomputable def c30 : List ℕ := [
  0x3a3745e89d0fa1741,
  0x3a3745e89d0fa1741,
  0x3a3745e89d0fa1741,
  0x3a3745e89d0fa1741,
  0x3a3745e89d0fa1741,
  0x3a3745e89d0fa1741,
  0x3a3745e89d0fa1741,
  0x3a3745e89d0fa1741,
  0x3a3745e89d0fa1741,
  0x3a3745e89d0fa1741,
  0x3a3745e89d0fa1741,
  0x3a3745e89d0fa1741,
  0x3a3745e89d0fa1741,
  0x3a3745e89d0fa1741,
  0x3a3745e89d0fa1741,
  0x3a3745e89d0fa1741,
  0x3a3745e89d0fa1741,
  0x3a3745e89d0fa1741,
  0x3a3745e89d0fa1741,
  0x3a3745e89d0fa1741,
  0x3a3745e89d0fa1741,
  0x3a3745e89d0fa1741,
  0x3a3745e89d0fa1741,
  0x3a3745e89d0fa1741,
  0x3a3745e89d0fa1741,
  0x3a3745e89d0fa1741,
  0x3a3745e89d0fa1741,
  0x3a3745e89d0fa1741,
  0x3a3745e89d0fa1741,
  0x3a3745e89d0fa1741,
  0x3a3745e89d0fa1741,
  0x3a3745e89d0fa1741,
  0x3a3745e89d0fa1741,
  0x3a3745e89d0fa1741,
  0x3a3745e89d0fa1741,
  0x3a3745e89d0fa1741,
  0x3a3745e89d0fa1741,
  0x3a3745e89d0fa1741,
  0x3a3745e89d0fa1741,
  0x3a3745e89d0fa073f,
  0x3a2743e85d07a073f]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem g30 : AllRows 1734453 0 t30 := move (zs:=c30) g29 (by decide) (by decide +kernel)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem reports (r : ℕ) (h : r < 41) : ∀ k : ℕ, k < 3 ∨ (r < 40 ∧ k < first r) →
    report r k (a r k) (P r (k+1)) = true := finished g30 (by decide +kernel) r (Nat.zero_le _) h

end BarrySeed

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_oeis_a399907_R3_H2_R1.H1 :=
  BarrySeed.seed BarrySeed.reports
