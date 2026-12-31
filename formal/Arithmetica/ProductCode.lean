import Arithmetica.Surprise

/-! Independent categorical coordinates. Alphabet lengths may differ and
    the finite index set need not be bounded in size. -/
namespace Arithmetica.ProductCode
open Real Finset Pinsker Oscillation Surprise
noncomputable section
variable {J : Type} [Fintype J] [DecidableEq J] {k : J → ℕ}
abbrev Table (k : J → ℕ) := (j : J) → Fin (k j)
def joint (p : (j : J) → Fin (k j) → ℝ) (x : Table k) := ∏ j, p j (x j)
variable {p : (j : J) → Fin (k j) → ℝ}

theorem law (hp : ∀ j, Law (p j)) : Law (joint p) := by
  refine ⟨fun x => prod_pos fun j _ => (hp j).pos (x j),?_⟩
  simp only [joint,←Fintype.prod_sum p,(hp _).total,prod_const_one]

theorem mult {A : Type} (s : Finset A) (f : A → ℝ) (h : ∀ j ∈ s, 0 < f j) (t : ℝ) :
    score t (∏ j ∈ s, f j) = ∏ j ∈ s, score t (f j) := by
  simp only [score,log_prod _ _ (fun j u => (h j u).ne'),mul_sum,cis,
    Complex.ofReal_sum,Complex.ofReal_prod,sum_mul,Complex.exp_sum,prod_mul_distrib]

theorem factors (hp : ∀ j, Law (p j)) (t : ℝ) :
    wave t (joint p) = ∏ j, wave t (p j) := by
  unfold wave joint
  simp_rw [mult _ _ (fun j _ => (hp j).pos _) t]
  exact (Fintype.prod_sum (fun j x => score t (p j x))).symm

omit [Fintype J] in
theorem error (s : Finset J) (a b e : J → ℝ)
    (ha : ∀ i, 0 ≤ a i) (ha' : ∀ i, a i ≤ 1)
    (hb : ∀ i, 0 ≤ b i) (hb' : ∀ i, b i ≤ 1)
    (he : ∀ i, 0 ≤ e i) (h : ∀ i, a i - e i ≤ b i) :
    (∏ i ∈ s, a i) - (∏ i ∈ s, b i) ≤ ∑ i ∈ s, e i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    have m := prod_nonneg (s:=s) (fun j _ => ha j)
    have u := prod_le_one (s:=s) (fun j _ => ha j) (fun j _ => ha' j)
    have v := sum_nonneg (s:=s) (fun j _ => he j)
    linarith only [mul_le_mul_of_nonneg_right (h i) m,
      mul_le_mul_of_nonneg_left ih (hb i),mul_le_of_le_one_left v (hb' i),
      mul_le_of_le_one_right (he i) u]

theorem projected (hp : ∀ j, Law (p j)) (hk : ∀ j, 0 < k j)
    {t : ℝ} (ht : 0 ≤ t) (h : ∀ j, half t (k j) ≤ π/2) :
    (∏ j, cos (half t (k j))) ≤ ‖wave t (joint p)‖ + ∑ j, debt t (k j) := by
  have r (j : J) : 0 ≤ half t (k j) := by
    have a := log_size (hk j)
    unfold half
    positivity
  rw [factors hp,norm_prod,add_comm,←sub_le_iff_le_add]
  exact error univ (fun j => cos (half t (k j))) (fun j => ‖wave t (p j)‖)
    (fun j => debt t (k j))
    (fun j => cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos,r j],h j⟩)
    (fun _ => cos_le_one _) (fun _ => norm_nonneg _) (fun j => bound (hp j) _)
    (fun j => debt_nonneg (hk j) _)
    (fun j => axis (hp j) (hk j) ht (by linarith [h j,pi_pos]))

theorem size {N : ℕ} (r : Table k ≃ Fin N) : ∏ j, k j = N := by
  simpa [Table,Fintype.card_pi] using Fintype.card_congr r

theorem length_sum {N : ℕ} (hk : ∀ j, 0 < k j) (r : Table k ≃ Fin N) :
    ∑ j, log (k j) = log N := by
  rw [←size r,Nat.cast_prod,log_prod]
  exact fun i _ => by have := hk i; positivity

end
end Arithmetica.ProductCode

#print axioms Arithmetica.ProductCode.law
#print axioms Arithmetica.ProductCode.mult
#print axioms Arithmetica.ProductCode.factors
#print axioms Arithmetica.ProductCode.error
#print axioms Arithmetica.ProductCode.projected
#print axioms Arithmetica.ProductCode.size
#print axioms Arithmetica.ProductCode.length_sum
