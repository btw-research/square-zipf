import Arithmetica.Star

/-! Entropy lower bound for independent outputs, for any number of
    equal-sized alphabets. One scalar move, valid under all labelings. -/
namespace Arithmetica.GridBound
open Real Finset Star ByRanks ZipfLaw ProductCode Pinsker
noncomputable section
variable {d m : ℕ}

def size (d m : ℕ) := d * (m-1) + 1
def center (d m : ℕ) (t : ℝ) := t * (1/(m:ℝ)^d + (d-1:ℝ) - (d:ℝ)/m)
def edge (d m : ℕ) (t : ℝ) := t * (1/(m:ℝ)^d - 1/(m:ℝ))
def bulk (d m : ℕ) (t : ℝ) := t * (1/(m:ℝ)^d)
def score (d m : ℕ) (t : ℝ) :=
  certificate (m^d) (size d m) (center d m t) (edge d m t) (bulk d m t)

theorem zero_sum (hm : 0 < m) (h : size d m ≤ m^d) (t : ℝ) :
    ∑ i ∈ range (m^d), cut (size d m) (center d m t) (edge d m t) (bulk d m t) i = 0 := by
  rw [sum_cut (by unfold size; omega) h]
  unfold size center edge bulk
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hm,Nat.cast_one]
  have w : (0:ℝ) < m := by exact_mod_cast hm
  field_simp
  ring

theorem low (hm : 0 < m) {t : ℝ} (ht : t < 1)
    {i : ℕ} (hi : i < m^d) : bulk d m t < w i := by
  have n := pow_pos hm d
  have l : (0:ℝ) < m := by exact_mod_cast hm
  have e : (i:ℝ)+1 ≤ (m:ℝ)^d := by exact_mod_cast hi
  exact (mul_lt_of_lt_one_left (by positivity) ht).trans_le
    (one_div_le_one_div_of_le (by positivity) e)

theorem vanish (hm : 0 < m) (a : Grid d m) (t : ℝ) :
    ∑ x, v t a x = 0 := by
  have e := cancel hm (f:=fun _ => (1:ℝ)) a t (by intro x; simp)
  simpa using e

theorem logs (hm : 0 < m) {p : Fin d → Fin m → ℝ} (hp : ∀ j, Law (p j))
    (a : Grid d m) (t : ℝ) :
    ∑ x, v t a x * log (H (m^d)*joint p x) = 0 := by
  have z := pos (pow_pos hm d)
  refine cancel hm a t (fun x => additive a x (fun y => log (H (m^d)*joint p y)) (log (H (m^d))) (fun j u => log (p j u)) ?_)
  intro y
  dsimp only
  rw [log_mul z.ne' ((ProductCode.law hp).pos _).ne',joint,log_prod]
  exact fun j _ => ((hp j).pos _).ne'

theorem bound (hm : 0 < m) (h : size d m < m^d)
    {p : Fin d → Fin m → ℝ} (hp : ∀ j, Law (p j)) (r : Grid d m ≃ Fin (m^d))
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) (ha : center d m t < 1) :
    score d m t ≤ H (m^d) * D (fun x => z (r x)) (joint p) := by
  have n := pow_pos hm d
  let q := fun i => joint p (r.symm i)
  let a := r.symm ⟨0,n⟩
  let f := fun i => v t a (r.symm i)
  have hq : Law q := by
    have u := ProductCode.law hp
    exact ⟨fun i => u.pos (r.symm i),(r.symm.sum_comp _).trans u.total⟩
  have hr : D (fun x => z (r x)) (joint p) = D z q := by
    unfold D
    rw [←r.sum_comp (fun i => z i * log (z i/q i))]
    simp only [q,Equiv.symm_apply_apply]
  rw [hr]
  have hb : edge d m t < bulk d m t := by
    exact mul_lt_mul_of_pos_left (sub_lt_self _ (by positivity)) ht
  refine ByRanks.bound (d:=f) n hq hb (fun _ hi => low hm ht' hi)
    (low hm ht' h) ?_ ?_ ?_ ha ?_
  · intro i hi
    have e : r.symm i = a := congrArg r.symm (Fin.ext hi)
    simp [f,e,v,Star.center,center]
  · intro i hi
    have e : r.symm i ≠ a := fun h => hi (congrArg Fin.val (r.symm.injective h))
    rcases other e with u|u
    · left
      simp [f,v,e,u,edge]
    right
    simp [f,v,e,u,bulk]
  · exact (r.symm.sum_comp (v t a)).trans ((vanish hm a t).trans (zero_sum hm h.le t).symm)
  exact (r.symm.sum_comp (fun x => v t a x * log (H (m^d)*joint p x))).trans
    (logs hm hp a t)

end
end Arithmetica.GridBound

#print axioms Arithmetica.GridBound.zero_sum
#print axioms Arithmetica.GridBound.low
#print axioms Arithmetica.GridBound.vanish
#print axioms Arithmetica.GridBound.logs
#print axioms Arithmetica.GridBound.bound
