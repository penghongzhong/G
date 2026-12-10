import Mathlib

/- Standalone analytic module. The predicate below is verbatim the
   existential proposition used for Represented in Goldbach13.lean. -/
namespace GoldbachCircle
def Represented (N : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N
end GoldbachCircle

/- Orthogonality for the ordinary continuous circle integral.  No
   hypotheses on the size, symmetry or geometry of the major arcs. -/
noncomputable section
namespace GoldbachCircle
open MeasureTheory Finset
set_option autoImplicit false

def phase (k : ℤ) (x : ℝ) : ℂ :=
  Complex.exp ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (x : ℂ))

theorem phase_add (k l : ℤ) (x : ℝ) :
    phase (k+l) x = phase k x * phase l x := by
  unfold phase
  rw [Int.cast_add,add_mul,add_mul,Complex.exp_add]

theorem phase_continuous (k : ℤ) : Continuous (phase k) := by
  unfold phase
  fun_prop

theorem phase_integral (k : ℤ) :
    (∫ x in Set.Ioc (0 : ℝ) 1, phase k x) = if k = 0 then (1 : ℂ) else 0 := by
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  by_cases hk : k = 0
  · subst k
    simp [phase,intervalIntegral.integral_const]
  · have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    have hc : (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero hkc (mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero)
    unfold phase
    rw [integral_exp_mul_complex hc, if_neg hk]
    simp [Complex.exp_int_mul_two_pi_mul_I]

def wave (P : Finset ℕ) (x : ℝ) : ℂ := ∑ p ∈ P, phase p x

def integrand (N : ℕ) (P Q : Finset ℕ) (x : ℝ) : ℂ :=
  wave P x * wave Q x * phase (-(N : ℤ)) x

def count (N : ℕ) (P Q : Finset ℕ) : ℕ :=
  ((P ×ˢ Q).filter fun e => e.1 + e.2 = N).card

def arc (N : ℕ) (P Q : Finset ℕ) (S : Set ℝ) : ℝ :=
  (∫ x in S, integrand N P Q x ∂(volume.restrict (Set.Ioc (0 : ℝ) 1))).re

theorem integrand_expand (N : ℕ) (P Q : Finset ℕ) (x : ℝ) :
    integrand N P Q x = ∑ e ∈ P ×ˢ Q, phase ((e.1 : ℤ) + e.2 - N) x := by
  unfold integrand wave
  rw [sum_product,sum_mul,sum_mul]
  apply sum_congr rfl
  intro p _
  rw [mul_sum,sum_mul]
  apply sum_congr rfl
  intro q _
  rw [sub_eq_add_neg,phase_add,phase_add]

theorem phase_integrable (k : ℤ) :
    Integrable (phase k) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
    ((phase_continuous k).intervalIntegrable 0 1)

theorem integrand_integrable (N : ℕ) (P Q : Finset ℕ) :
    Integrable (integrand N P Q) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  have h : Continuous (integrand N P Q) := by
    unfold integrand wave phase
    fun_prop
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
    (h.intervalIntegrable 0 1)

theorem count_integral (N : ℕ) (P Q : Finset ℕ) :
    (∫ x in Set.Ioc (0 : ℝ) 1, integrand N P Q x) = (count N P Q : ℂ) := by
  simp_rw [integrand_expand]
  rw [integral_finset_sum (P ×ˢ Q)
    (f := fun e => phase ((e.1 : ℤ) + e.2 - N)) (fun _ _ => phase_integrable _)]
  have hc : (count N P Q : ℂ) =
      ∑ e ∈ P ×ˢ Q, if e.1+e.2=N then (1 : ℂ) else 0 := by
    rw [← sum_filter]
    simp [count]
  rw [hc]
  apply sum_congr rfl
  intro e _
  have he : ((e.1 : ℤ) + e.2 - N = 0) ↔ e.1 + e.2 = N := by omega
  rw [phase_integral, he]

theorem arc_split (N : ℕ) (P Q : Finset ℕ) {S : Set ℝ} (hS : MeasurableSet S) :
    arc N P Q S + arc N P Q Sᶜ = (count N P Q : ℝ) := by
  unfold arc
  rw [← Complex.add_re, integral_add_compl hS (integrand_integrable N P Q),
    count_integral, Complex.natCast_re]

theorem arc_positive {N : ℕ} {P Q : Finset ℕ} {S : Set ℝ} (hS : MeasurableSet S)
    (hp : ∀ p ∈ P, p.Prime) (hq : ∀ q ∈ Q, q.Prime)
    (h : 0 < arc N P Q S + arc N P Q Sᶜ) : Represented N := by
  rw [arc_split N P Q hS] at h
  have hc : 0 < count N P Q := by exact_mod_cast h
  obtain ⟨e,he⟩ := card_pos.mp hc
  obtain ⟨hpq,hs⟩ := mem_filter.mp he
  obtain ⟨h₁,h₂⟩ := mem_product.mp hpq
  exact ⟨e.1,e.2,hp _ h₁,hq _ h₂,hs⟩

theorem no_pair_minor {N : ℕ} (P Q : Finset ℕ) {S : Set ℝ} (hS : MeasurableSet S)
    (hp : ∀ p ∈ P, p.Prime) (hq : ∀ q ∈ Q, q.Prime)
    (h : ¬ Represented N) : arc N P Q Sᶜ = -arc N P Q S := by
  have hle : arc N P Q S + arc N P Q Sᶜ ≤ 0 :=
    le_of_not_gt fun h' => h (arc_positive hS hp hq h')
  have he := arc_split N P Q hS
  linarith only [he,hle,Nat.cast_nonneg (α:=ℝ) (count N P Q)]

#print axioms phase_integral
#print axioms count_integral
#print axioms arc_split
#print axioms arc_positive
#print axioms no_pair_minor
end GoldbachCircle
end

/- A complete set of rational translates has a nonnegative total
   when the entries in each residue class are nonnegative. -/
noncomputable section
namespace GoldbachCircle
open Finset AddChar
set_option autoImplicit false
variable {r : ℕ} [NeZero r]

def hat (A : ZMod r → ℝ) (a : ZMod r) : ℂ :=
  ∑ b : ZMod r, (A b : ℂ) * ZMod.stdAddChar (b*a)

def packet (m : ZMod r) (A B : ZMod r → ℝ) : ℂ :=
  ∑ a : ZMod r, hat A a * hat B a * ZMod.stdAddChar (-(m*a))

def unitsAt (m : ZMod r) : Finset (ZMod r) := by
  classical
  exact univ.filter fun b => IsUnit b ∧ IsUnit (m-b)

theorem mem_unitsAt {m b : ZMod r} :
    b ∈ unitsAt m ↔ IsUnit b ∧ IsUnit (m-b) := by
  classical
  simp [unitsAt]

theorem finite_orthogonal (t : ZMod r) :
    ∑ a : ZMod r, ZMod.stdAddChar (t*a) = if t = 0 then (r : ℂ) else 0 := by
  split_ifs with h
  · simp only [h, zero_mul, map_zero_eq_one, sum_const, card_univ, ZMod.card,
      nsmul_eq_mul, mul_one]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar r h)

theorem packet_eq (m : ZMod r) (A B : ZMod r → ℝ) :
    packet m A B = (((r : ℝ) * ∑ b : ZMod r, A b * B (m-b) : ℝ) : ℂ) := by
  have hs (b c : ZMod r) :
      (∑ a : ZMod r, (A b : ℂ) * ZMod.stdAddChar (b*a) *
        ((B c : ℂ) * ZMod.stdAddChar (c*a)) * ZMod.stdAddChar (-(m*a))) =
      if c = m-b then (r : ℂ) * ((A b : ℂ) * (B c : ℂ)) else 0 := by
    calc
      _ = ((A b : ℂ) * (B c : ℂ)) *
          ∑ a : ZMod r, ZMod.stdAddChar ((b+c-m)*a) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro a _
        rw [sub_eq_add_neg,add_mul,add_mul,neg_mul,map_add_eq_mul,map_add_eq_mul]
        ring
      _ = _ := by
        have hiff : b+c-m=0 ↔ c=m-b := by
          rw [sub_eq_zero,add_comm b c,eq_sub_iff_add_eq]
        rw [finite_orthogonal,hiff]
        split_ifs <;> ring
  unfold packet hat
  simp only [sum_mul]
  simp only [mul_sum,sum_mul]
  rw [sum_comm,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum,mul_sum]
  apply sum_congr rfl
  intro b _
  rw [sum_comm]
  simp only [hs,sum_ite_eq',mem_univ,ite_true,Complex.ofReal_mul]

theorem packet_lower (m : ZMod r) {A B : ZMod r → ℝ} {δ : ℝ}
    (hd : 0 ≤ δ) (ha : ∀ b, 0 ≤ A b) (hb : ∀ b, 0 ≤ B b)
    (hua : ∀ b, IsUnit b → δ ≤ A b) (hub : ∀ b, IsUnit b → δ ≤ B b) :
    (r : ℝ) * (unitsAt m).card * δ^2 ≤ (packet m A B).re := by
  rw [packet_eq, Complex.ofReal_re, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg r)
  calc
    _ = ∑ _b ∈ unitsAt m, δ^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ b ∈ unitsAt m, A b * B (m-b) := by
      apply sum_le_sum
      intro b h
      obtain ⟨hu,hv⟩ := mem_unitsAt.mp h
      rw [sq]
      exact mul_le_mul (hua b hu) (hub _ hv) hd (ha b)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun b _ _ =>
      mul_nonneg (ha b) (hb _)

#print axioms finite_orthogonal
#print axioms packet_eq
#print axioms packet_lower
end GoldbachCircle
end

