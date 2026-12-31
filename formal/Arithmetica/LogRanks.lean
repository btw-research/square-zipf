import Arithmetica.LogSlice

/-! Log-factorial comparison for every alphabet size at least two. -/
namespace Arithmetica.LogRanks
open Real Finset
noncomputable section

def L (n : ℕ) := ∑ i ∈ range n, log ((i:ℝ)+1)

theorem succ (n : ℕ) : L (n+1) = L n + log ((n:ℝ)+1) :=
  sum_range_succ _ _

theorem estimate {n : ℕ} (hn : 0 < n) :
    ((n:ℝ)+1/2)*log n - n + 11/12 + 1/(12*n) ≤ L n ∧
    L n ≤ ((n:ℝ)+1/2)*log n - n + 1 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [L]
  | succ n hn ih =>
    have s := LogSlice.step (show (0:ℝ) < n by exact_mod_cast hn)
    rw [succ,Nat.cast_succ]
    constructor <;> linarith only [s.1,s.2,ih.1,ih.2]

theorem remove {n : ℕ} (hn : 0 < n) :
    L (n-1) = L n - log n := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.succ_sub_one,Nat.succ_eq_add_one,succ,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]

theorem rough {x : ℝ} (hx : 2 ≤ x) :
    (x^2)/12 ≤
      x * ((2*x-1/2)*log (2*x) - 2*x + 11/12 + 1/(24*x)) -
        ((x^2+1/2)*log (x^2) - x^2 + 1) := by
  have p : 0 < x := by linarith only [hx]
  have k := log_le_sub_one_of_pos (div_pos p (show (0:ℝ)<2 by norm_num))
  rw [log_div p.ne' (by norm_num)] at k
  have w : 0 ≤ 2*x^2 - x - 1 := by nlinarith only [hx]
  have s := mul_le_mul_of_nonneg_left LogSlice.two w
  have u := mul_le_mul_of_nonneg_left k (show 0 ≤ x/2 + 1 by positivity)
  have t : x*(1/(24*x)) = 1/24 := by field_simp; ring
  rw [log_mul (by norm_num) p.ne',log_pow]
  norm_num only [Nat.cast_ofNat]
  nlinarith only [s,u,t,hx,sq_nonneg (x-2)]

theorem gap {m : ℕ} (hm : 2 ≤ m) :
    ((m:ℝ)^2)/12 ≤ (m:ℝ)*L (2*m-1) - L (m^2) := by
  have p : 0 < m := by omega
  have h := (estimate (n:=2*m) (by omega)).1
  have k := (estimate (n:=m^2) (by positivity)).2
  have w := rough (show (2:ℝ) ≤ m by exact_mod_cast hm)
  rw [remove (by omega)]
  push_cast at h k ⊢
  rw [show 12 * (2*(m:ℝ)) = 24*m by ring] at h
  linarith only [w,k,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) m)]

end
end Arithmetica.LogRanks

#print axioms Arithmetica.LogRanks.succ
#print axioms Arithmetica.LogRanks.estimate
#print axioms Arithmetica.LogRanks.remove
#print axioms Arithmetica.LogRanks.rough
#print axioms Arithmetica.LogRanks.gap
