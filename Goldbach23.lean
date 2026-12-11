import Goldbach19

/-! R23: a discrete cubic certificate built on the historical factor-count,
rough-support and original existential Goldbach interfaces. The analytic
moment estimates needed for all even targets are not asserted here. -/
namespace GoldbachMoment23
open Finset ArithmeticFunction GoldbachQuadratic GoldbachProducts
set_option autoImplicit false

-- For integer x, no integer lies strictly between a and a+1.
theorem consecutive_product_nonneg (a x : ℤ) :
    0 ≤ (a-x)*(a+1-x) := by
  by_cases h : x ≤ a
  · exact mul_nonneg (by omega) (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

def score (a x : ℤ) : ℤ := (1-x)*((a-x)*(a+1-x))

theorem score_minorant (a x : ℤ) (hx : 0 ≤ x) :
    score a x ≤ a*(a+1)*(if x=0 then 1 else 0) := by
  by_cases h : x=0
  · simp [score,h]
  · rw [if_neg h, mul_zero, score]
    exact mul_nonpos_of_nonpos_of_nonneg (by omega) (consecutive_product_nonneg a x)

theorem score_expand (a x : ℤ) :
    score a x = a*(a+1)*(1-x)+(2*a+1)*(x^2-x)-(x^3-x^2) := by
  unfold score
  ring

def moment (S : Finset ℕ) (x : ℕ → ℤ) (j : ℕ) : ℤ :=
  ∑ p ∈ S, x p ^ j

def numerator (S : Finset ℕ) (x : ℕ → ℤ) (a : ℤ) : ℤ :=
  a*(a+1)*(moment S x 0-moment S x 1)+
    (2*a+1)*(moment S x 2-moment S x 1)-(moment S x 3-moment S x 2)

theorem score_sum (S : Finset ℕ) (x : ℕ → ℤ) (a : ℤ) :
    (∑ p ∈ S, score a (x p)) = numerator S x a := by
  unfold numerator moment
  simp only [score_expand, pow_zero, pow_one, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum]

theorem moment_bound (S : Finset ℕ) (x : ℕ → ℤ) (a : ℤ)
    (hx : ∀ p ∈ S, 0 ≤ x p) :
    numerator S x a ≤ a*(a+1)*(∑ p ∈ S, (if x p=0 then (1:ℤ) else 0)) := by
  rw [← score_sum, Finset.mul_sum]
  exact Finset.sum_le_sum (fun p hp => score_minorant a (x p) (hx p hp))

-- The adjacent-parameter comparison is exact after clearing denominators.
theorem adjacent_identity (a A B : ℤ) :
    a*((2*a+3)*A-B)-(a+2)*((2*a+1)*A-B) = 2*(B-(a+1)*A) := by
  ring

theorem adjacent_increase (a A B : ℤ) (h : (a+1)*A ≤ B) :
    (a+2)*((2*a+1)*A-B) ≤ a*((2*a+3)*A-B) := by
  have he := adjacent_identity a A B
  have hh : 0 ≤ 2*(B-(a+1)*A) := mul_nonneg (by norm_num) (sub_nonneg.mpr h)
  linarith only [he,hh]

theorem degree_positive {n : ℕ} (hn : 2 ≤ n) : 1 ≤ degree n := by
  have h0 : degree n ≠ 0 := by
    intro h
    unfold degree at h
    rw [cardFactors_apply,List.length_eq_zero_iff] at h
    have he := Nat.prod_primeFactorsList (by omega : n ≠ 0)
    rw [h,List.prod_nil] at he
    omega
  omega

noncomputable def support (N s t : ℕ) : Finset ℕ :=
  hitSet N (rough N s) (rough N t)

def excess (N p : ℕ) : ℤ := (degree p : ℤ)+(degree (N-p) : ℤ)-2

theorem excess_nonneg {N p : ℕ} (hN : 256 ≤ N) (hp : p ∈ window N) :
    0 ≤ excess N p := by
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hp
  have h3 : 1 ≤ degree p := degree_positive (by omega)
  have h4 : 1 ≤ degree (N-p) := degree_positive (by omega)
  unfold excess
  omega

theorem excess_zero_iff {N p : ℕ} (hN : 256 ≤ N) (hp : p ∈ window N) :
    excess N p=0 ↔ p.Prime ∧ (N-p).Prime := by
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hp
  have h3 : 1 ≤ degree p := degree_positive (by omega)
  have h4 : 1 ≤ degree (N-p) := degree_positive (by omega)
  constructor
  · intro hz
    unfold excess at hz
    exact ⟨degree_one (by omega),degree_one (by omega)⟩
  · rintro ⟨ha,hb⟩
    simp [excess,degree_prime ha,degree_prime hb]

theorem positive_certificate {N s t : ℕ} {a : ℤ} (hN : 256 ≤ N)
    (h : 0 < numerator (support N s t) (excess N) a) :
    GoldbachCircle.Represented N := by
  classical
  by_contra hno
  have hw : ∀ p ∈ support N s t, p ∈ window N := by
    intro p hp
    exact (mem_hit.mp hp).1
  have hz : ∀ p ∈ support N s t, excess N p ≠ 0 := by
    intro p hp hzero
    have hi := hw p hp
    obtain ⟨ha,hb⟩ := (excess_zero_iff hN hi).mp hzero
    have hle := (mem_Ioc.mp hi).2
    exact hno ⟨p,N-p,ha,hb,Nat.add_sub_of_le (by omega)⟩
  have hb := moment_bound (support N s t) (excess N) a
    (fun p hp => excess_nonneg hN (hw p hp))
  have he : (∑ p ∈ support N s t, (if excess N p=0 then (1:ℤ) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    exact if_neg (hz p hp)
  rw [he,mul_zero] at hb
  exact (not_lt_of_ge hb) h

#print axioms consecutive_product_nonneg
#print axioms score_minorant
#print axioms score_expand
#print axioms score_sum
#print axioms moment_bound
#print axioms adjacent_identity
#print axioms adjacent_increase
#print axioms degree_positive
#print axioms excess_nonneg
#print axioms excess_zero_iff
#print axioms positive_certificate
end GoldbachMoment23
