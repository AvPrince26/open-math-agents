import OMAReductions.R_oeis_a264789_R1_H1_R1
open OMA.S_oeis_a264789
open OMA.R_oeis_a264789_R1 (T_odd_eq_sqrt_add_one)
private def t (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else Nat.sqrt (3*x^2)+1

private def count (n k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun j => Even (t^[j] n))).card

private def search (n k x c fuel : ℕ) : Bool :=
  match fuel with
  | 0 => false
  | f+1 =>
    let d := if x%2=0 then c+1 else c
    decide (39*(k+1) ≤ 88*d) || search n (k+1) (t x) d f

private theorem count_add (n k : ℕ) :
    count n (k+1) = if (t^[k] n)%2=0 then count n k + 1 else count n k := by
  unfold count
  rw [Finset.range_add_one, Finset.filter_insert]
  simp only [Nat.even_iff]
  split
  · rw [Finset.card_insert_of_notMem]
    simp
  · rfl

private theorem search_correct (n k fuel : ℕ)
    (h : search n k (t^[k] n) (count n k) fuel = true) :
    ∃ l : ℕ, 1 ≤ l ∧ 39*l ≤ 88*count n l := by
  induction fuel generalizing k with
  | zero => simp [search] at h
  | succ f ih =>
    rw [search, Bool.or_eq_true, decide_eq_true_eq, ← count_add] at h
    rcases h with h|h
    · exact ⟨k+1, by omega, h⟩
    · apply ih (k+1)
      rw [Function.iterate_succ_apply']
      exact h

private def check (len : ℕ) : Bool :=
  match len with
  | 0 => true
  | i+1 => search (1000+i) 0 (1000+i) 0 130 && check i

private theorem checked : check 1001 = true := by decide +kernel

private theorem lookup (i len : ℕ) (hi : i < len) (h : check len = true) :
    search (1000+i) 0 (1000+i) 0 130 = true := by
  induction len with
  | zero => omega
  | succ n ih =>
    rw [check, Bool.and_eq_true] at h
    by_cases he : i = n
    · subst i; exact h.1
    · exact ih (by omega) h.2

private theorem eqT : t = T := by
  funext x
  unfold t
  by_cases h : Even x
  · simp [T, h, Nat.even_iff.mp h]
  · rw [T_odd_eq_sqrt_add_one h, if_neg (mt Nat.even_iff.mpr h)]

theorem OMA.solution : OMA.R_oeis_a264789_R1_H1_R1.H1 := by
  intro n lo hi
  have h := lookup (n-1000) 1001 (by omega) checked
  rw [show 1000+(n-1000)=n by omega] at h
  have e := search_correct n 0 130 h
  unfold count at e
  rw [eqT] at e
  exact e
