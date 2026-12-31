import Arithmetica.LogRanks
import Arithmetica.GridBound

/-! A computable quadratic lower bound on the entropy increase. -/
namespace Arithmetica.RankMove
open Real Finset ByRanks LogRanks ZipfLaw EntropyMove
noncomputable section

def T (n : ℕ) := ∑ i ∈ range n, ((i:ℝ)+1)
def G (N k : ℕ) (b c : ℝ) := (c-b)*L k - c*L N
def V (N k : ℕ) (a b c : ℝ) :=
  a^2-b^2 + (b^2-c^2)*T k + c^2*T N

theorem count (n : ℕ) : T n = (n:ℝ)*(n+1)/2 := by
  induction n with
  | zero => simp [T]
  | succ n ih =>
    rw [T,sum_range_succ,←T,ih,Nat.cast_succ]
    ring

theorem split {N k : ℕ} (hk : 0 < k) (h : k ≤ N) (a b c : ℝ) (f : ℕ → ℝ) :
    ∑ i ∈ range N, cut k a b c i * f i =
      (a-b)*f 0 + (b-c)*(∑ i ∈ range k, f i) + c*(∑ i ∈ range N, f i) := by
  have e (i : ℕ) : cut k a b c i * f i =
      (if i = 0 then (a-b)*f 0 else 0) + (if i < k then (b-c)*f i else 0) + c*f i := by
    by_cases hi : i = 0
    · simp [cut,hi,hk]
      ring
    simp only [cut,if_neg hi]
    split <;> ring
  have u : (range N).filter (fun i => i < k) = range k := by
    ext i
    simp
    omega
  rw [sum_congr rfl (fun i _ => e i),sum_add_distrib,sum_add_distrib,
    sum_ite_eq',if_pos (mem_range.mpr (hk.trans_le h)),←sum_filter,u,←mul_sum,←mul_sum]

theorem linear {N k : ℕ} (hk : 0 < k) (h : k ≤ N) (a b c : ℝ) :
    ∑ i ∈ range N, cut k a b c i * log (w i) = G N k b c := by
  have e (i : ℕ) : log (w i) = -log ((i:ℝ)+1) := by simp [w]
  simp_rw [e,mul_neg,sum_neg_distrib]
  rw [split hk h]
  norm_num only [Nat.cast_zero,zero_add,log_one,G,L]
  ring

theorem square {N k : ℕ} (hk : 0 < k) (h : k ≤ N) (a b c : ℝ) :
    ∑ i ∈ range N, (cut k a b c i)^2 / w i = V N k a b c := by
  have e (i : ℕ) : (cut k a b c i)^2 / w i = cut k (a^2) (b^2) (c^2) i * ((i:ℝ)+1) := by
    simp only [w,cut]
    split <;> simp
  simp_rw [e]
  rw [split hk h]
  simp only [Nat.cast_zero,zero_add,mul_one,V,T]

theorem lower {N k : ℕ} (hk : 0 < k) (h : k ≤ N) {a b c : ℝ}
    (ha : a < 1) (hb : b ≤ c) (hc : ∀ i < N, c < w i) :
    G N k b c - V N k a b c ≤ certificate N k a b c := by
  rw [←linear hk h a,←square hk h,←sum_sub_distrib]
  refine sum_le_sum (fun i hi => EntropyMove.lower (positive i) ?_)
  have z := hc i (mem_range.mp hi)
  by_cases e : i = 0
  · simpa [e,cut,w] using ha
  simp only [cut,if_neg e]
  split
  · exact hb.trans_lt z
  exact z

end
end Arithmetica.RankMove

#print axioms Arithmetica.RankMove.count
#print axioms Arithmetica.RankMove.split
#print axioms Arithmetica.RankMove.linear
#print axioms Arithmetica.RankMove.square
#print axioms Arithmetica.RankMove.lower
