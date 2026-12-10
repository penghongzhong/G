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
  simp only [phase_integral, he]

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
        simp only [finite_orthogonal,hiff]
        split_ifs <;> ring
  unfold packet hat
  simp only [sum_mul]
  simp only [mul_sum,sum_mul]
  rw [sum_comm,Complex.ofReal_sum]
  apply sum_congr rfl
  intro b _
  rw [sum_comm]
  simp only [hs,sum_ite_eq',mem_univ,ite_true,Complex.ofReal_mul,Complex.ofReal_natCast]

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

noncomputable section
namespace GoldbachCircle
open Finset
set_option autoImplicit false

theorem prime_unitsAt {r : ℕ} [Fact r.Prime] (m : ZMod r) :
    (unitsAt m).card = if m = 0 then r-1 else r-2 := by
  have h : unitsAt m = (Finset.univ.erase (0 : ZMod r)).erase m := by
    ext b
    rw [mem_unitsAt,mem_erase,mem_erase,isUnit_iff_ne_zero,isUnit_iff_ne_zero,
      sub_ne_zero]
    exact ⟨fun h => ⟨h.2.symm,h.1,mem_univ _⟩,fun h => ⟨h.2.1,h.1.symm⟩⟩
  rw [h]
  by_cases hm : m = 0
  · rw [if_pos hm,hm,erase_idem,card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
  · have hm' : m ∈ Finset.univ.erase (0 : ZMod r) :=
      mem_erase.mpr ⟨hm,mem_univ m⟩
    rw [if_neg hm,card_erase_of_mem hm',card_erase_of_mem (mem_univ _),card_univ,ZMod.card,
      Nat.sub_sub]

theorem prime_unitsAt_pos {r N : ℕ} [hr : Fact r.Prime] (he : Even N) :
    0 < (unitsAt (N : ZMod r)).card := by
  rw [prime_unitsAt]
  have hp := hr.out.two_le
  by_cases h : r = 2
  · subst r
    have h0 : (N : ZMod 2) = 0 :=
      (ZMod.natCast_zmod_eq_zero_iff_dvd N 2).mpr (even_iff_two_dvd.mp he)
    rw [if_pos h0]
    decide
  · split_ifs <;> omega

#print axioms prime_unitsAt
#print axioms prime_unitsAt_pos
end GoldbachCircle
end

noncomputable section
namespace GoldbachCircle
open Finset
set_option autoImplicit false

variable {r : ℕ} [NeZero r]

theorem unit_of_reductions (x : ZMod r)
    (hx : ∀ p : ℕ, p.Prime → ∀ h : p ∣ r, ZMod.castHom h (ZMod p) x ≠ 0) :
    IsUnit x := by
  have hc : Nat.Coprime x.val r := by
    apply Nat.coprime_of_dvd
    intro p hp hd h
    apply hx p hp h
    rw [← ZMod.natCast_zmod_val x, map_natCast]
    exact (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  rw [← ZMod.natCast_zmod_val x]
  exact (ZMod.isUnit_iff_coprime _ _).mpr hc

theorem even_unitsAt_pos (r : ℕ) [NeZero r] {N : ℕ} (he : Even N) :
    0 < (unitsAt (N : ZMod r)).card := by
  let b := (N : ZMod r) + N + 1 - (N : ZMod r)^r.factorial
  have H (p : ℕ) (hp : p.Prime) (hd : p ∣ r) :
      ZMod.castHom hd (ZMod p) b ≠ 0 ∧
      ZMod.castHom hd (ZMod p) ((N : ZMod r)-b) ≠ 0 := by
    letI : Fact p.Prime := ⟨hp⟩
    unfold b
    simp only [map_sub,map_pow,map_add,map_one,map_natCast]
    by_cases hn : (N : ZMod p) = 0
    · simp [hn,zero_pow (Nat.factorial_pos r).ne']
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h
      have ht : p ∣ 2 := (ZMod.natCast_zmod_eq_zero_iff_dvd 2 p).mp (by rw [Nat.cast_two]; exact h)
      have heq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ht
      apply hn
      apply (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr
      rw [heq]
      exact even_iff_two_dvd.mp he
    have hfac : p-1 ∣ r.factorial := Nat.dvd_factorial
      (Nat.sub_pos_of_lt hp.one_lt) ((Nat.sub_le _ _).trans (Nat.le_of_dvd (NeZero.pos r) hd))
    obtain ⟨j,hj⟩ := hfac
    have hpow : (N : ZMod p)^r.factorial = 1 := by
      rw [hj,pow_mul,ZMod.pow_card_sub_one_eq_one hn,one_pow]
    rw [hpow,add_sub_cancel_right]
    constructor
    · rw [← two_mul]
      exact mul_ne_zero h2 hn
    · rw [show (N : ZMod p) - (N + (N : ZMod p)) = -(N : ZMod p) by ring]
      exact neg_ne_zero.mpr hn
  apply card_pos.mpr
  exact ⟨b,mem_unitsAt.mpr ⟨unit_of_reductions _ (fun p hp hd => (H p hp hd).1),
    unit_of_reductions _ (fun p hp hd => (H p hp hd).2)⟩⟩

#print axioms even_unitsAt_pos
end GoldbachCircle
end

/- A one-sided Bessel bound proved directly for the ordinary arcs.
   E can be any finite set of targets simultaneously missing all pairs. -/
noncomputable section
namespace GoldbachCircle
open MeasureTheory Finset
open scoped ComplexConjugate
set_option autoImplicit false

def unitInterval : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)

theorem phase_neg (k : ℤ) (x : ℝ) : phase (-k) x = conj (phase k x) := by
  unfold phase
  rw [← Complex.exp_conj]
  simp only [Int.cast_neg,map_mul,map_intCast,map_ofNat,Complex.conj_ofReal,Complex.conj_I]
  congr 1
  ring

theorem wave_continuous (P : Finset ℕ) : Continuous (wave P) := by
  unfold wave phase
  fun_prop

theorem wave_integrable (P : Finset ℕ) :
    Integrable (fun x => ‖wave P x‖^2) unitInterval := by
  unfold unitInterval
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
    (((wave_continuous P).norm.pow 2).intervalIntegrable 0 1)

theorem wave_expand (P : Finset ℕ) (x : ℝ) :
    ((‖wave P x‖^2 : ℝ) : ℂ) =
    ∑ p ∈ P, ∑ q ∈ P, phase ((p:ℤ) - q) x := by
  rw [Complex.sq_norm, ← Complex.mul_conj]
  unfold wave
  rw [map_sum,sum_mul]
  apply sum_congr rfl
  intro p _
  rw [mul_sum]
  apply sum_congr rfl
  intro q _
  rw [sub_eq_add_neg,phase_add,phase_neg]

theorem wave_energy (P : Finset ℕ) :
    (∫ x, ‖wave P x‖^2 ∂unitInterval) = (P.card : ℝ) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [wave_expand]
  have hi (p q : ℕ) : Integrable (phase ((p:ℤ)-q)) unitInterval := phase_integrable _
  rw [integral_finset_sum P (f:=fun p x => ∑ q ∈ P, phase ((p:ℤ)-q) x)
    (fun p _ => integrable_finset_sum _ (fun q _ => hi p q))]
  have hloc (p : ℕ) (hp : p ∈ P) :
      (∫ x, ∑ q ∈ P, phase ((p:ℤ)-q) x ∂unitInterval) = 1 := by
    rw [integral_finset_sum P (f:=fun q => phase ((p:ℤ)-q)) (fun q _ => hi p q)]
    unfold unitInterval
    simp [phase_integral,sub_eq_zero,hp]
  rw [sum_congr rfl hloc]
  simp

theorem combine_targets (P Q E : Finset ℕ) (x : ℝ) :
    ∑ n ∈ E, integrand n P Q x = wave P x * wave Q x * conj (wave E x) := by
  unfold integrand
  rw [← mul_sum]
  unfold wave
  simp only [map_sum,phase_neg]

theorem single_energy {a b c : ℂ} {σ t : ℝ} (ht : 0 ≤ t) (ha : ‖a‖ ≤ σ) :
    (-(2*t)) * (a*b*conj c).re ≤ σ^2*‖b‖^2 + t^2*‖c‖^2 := by
  have h : -(a*b*conj c).re ≤ σ * ‖b‖ * ‖c‖ := by
    refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ?_)
    rw [norm_mul,norm_mul,Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
      (norm_nonneg _)
  linarith only [sq_nonneg (σ*‖b‖ - t*‖c‖),mul_le_mul_of_nonneg_left h ht]

set_option maxHeartbeats 1000000 in
theorem negative_arc_bound (P Q E : Finset ℕ) {S : Set ℝ} (hS : MeasurableSet S)
    {σ t : ℝ} (ht : 0 ≤ t) (hs : ∀ x ∈ S, ‖wave P x‖ ≤ σ)
    (hne : ∀ n ∈ E, arc n P Q S ≤ -t) :
    (E.card : ℝ)*t^2 ≤ σ^2 * Q.card := by
  let F : ℝ → ℂ := fun x => ∑ n ∈ E, integrand n P Q x
  let G : ℝ → ℝ := fun x => σ^2 * ‖wave Q x‖^2 + t^2 * ‖wave E x‖^2
  have hF : Integrable F unitInterval :=
    integrable_finset_sum _ (fun n _ => integrand_integrable n P Q)
  have hG : Integrable G unitInterval :=
    ((wave_integrable Q).const_mul (σ^2)).add ((wave_integrable E).const_mul (t^2))
  have hr : (∫ x in S, (F x).re ∂unitInterval) = ∑ n ∈ E, arc n P Q S := by
    have h : Integrable F (unitInterval.restrict S) := hF.restrict
    have h' : (∫ x in S, (F x).re ∂unitInterval) = (∫ x in S, F x ∂unitInterval).re :=
      integral_re h
    rw [h']
    unfold F unitInterval
    rw [integral_finset_sum E (f:=fun n => integrand n P Q)
      (fun n _ => (integrand_integrable n P Q).restrict),Complex.re_sum]
    rfl
  have hi : (∫ x in S, (-(2*t)) * (F x).re ∂unitInterval) ≤ ∫ x, G x ∂unitInterval := by
    apply le_trans _ (setIntegral_le_integral (s:=S) hG
      (Filter.Eventually.of_forall fun x => by change 0 ≤ G x; unfold G; positivity))
    have hf : Integrable (fun x => (F x).re) unitInterval := hF.re
    apply setIntegral_mono_on (hf.const_mul _).integrableOn hG.integrableOn hS
    intro x hx
    unfold F G
    rw [combine_targets]
    exact single_energy ht (hs x hx)
  have hg : (∫ x, G x ∂unitInterval) = σ^2*Q.card + t^2*E.card := by
    unfold G
    rw [integral_add ((wave_integrable Q).const_mul _) ((wave_integrable E).const_mul _),
      integral_const_mul,integral_const_mul,wave_energy,wave_energy]
  rw [hg,integral_const_mul,hr] at hi
  have hneg : (∑ n ∈ E, arc n P Q S) ≤ (E.card:ℝ) * (-t) := by
    simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum hne)
  linarith only [hi,mul_le_mul_of_nonneg_left hneg ht]

theorem exceptional_bound (P Q E : Finset ℕ) {S : Set ℝ} (hS : MeasurableSet S)
    (hp : ∀ p ∈ P, p.Prime) (hq : ∀ q ∈ Q, q.Prime)
    {σ t : ℝ} (ht : 0 ≤ t) (hs : ∀ x ∈ Sᶜ, ‖wave P x‖ ≤ σ)
    (hmain : ∀ n ∈ E, t ≤ arc n P Q S)
    (hbad : ∀ n ∈ E, ¬ Represented n) :
    (E.card : ℝ)*t^2 ≤ σ^2 * Q.card := by
  apply negative_arc_bound P Q E hS.compl ht hs
  intro n hn
  rw [no_pair_minor P Q hS hp hq (hbad n hn)]
  exact neg_le_neg (hmain n hn)

theorem one_target {P Q : Finset ℕ} {n : ℕ} {S : Set ℝ} (hS : MeasurableSet S)
    (hp : ∀ p ∈ P, p.Prime) (hq : ∀ q ∈ Q, q.Prime)
    {σ t : ℝ} (ht : 0 ≤ t) (hs : ∀ x ∈ Sᶜ, ‖wave P x‖ ≤ σ)
    (hmain : t ≤ arc n P Q S) (hgap : σ^2*Q.card < t^2) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n := by
  by_contra h
  have h' := exceptional_bound P Q {n} hS hp hq ht hs
    (by simpa using hmain) (by simpa [Represented] using h)
  simp only [card_singleton,Nat.cast_one,one_mul] at h'
  exact (not_le_of_gt hgap) h'

#print axioms wave_energy
#print axioms single_energy
#print axioms negative_arc_bound
#print axioms exceptional_bound
#print axioms one_target
end GoldbachCircle
end

/- Distinguish two constraints in attempted replacements of the
   prime indicator: support with no overweight, and odd multiplicity. -/
noncomputable section
namespace GoldbachCircle
open Finset
set_option autoImplicit false

theorem reflected_loss (N : ℕ) (P Q : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ x, w x ≤ 1) :
    (count N P Q : ℝ) -
      (∑ e ∈ (P ×ˢ Q).filter (fun e => e.1+e.2=N), w e.1 * w e.2) ≤
        (∑ p ∈ P, (1-w p)) + ∑ q ∈ Q, (1-w q) := by
  let E := (P ×ˢ Q).filter fun e => e.1+e.2=N
  have hi : Set.InjOn Prod.fst (↑E : Set (ℕ × ℕ)) := by
    intro a ha b hb he
    have h1 := (mem_filter.mp ha).2
    have h2 := (mem_filter.mp hb).2
    exact Prod.ext he (by omega)
  have hj : Set.InjOn Prod.snd (↑E : Set (ℕ × ℕ)) := by
    intro a ha b hb he
    have h1 := (mem_filter.mp ha).2
    have h2 := (mem_filter.mp hb).2
    exact Prod.ext (by omega) he
  have hp : E.image Prod.fst ⊆ P := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (mem_filter.mp he).1).1
  have hq : E.image Prod.snd ⊆ Q := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (mem_filter.mp he).1).2
  have hcard : (count N P Q : ℝ) = ∑ _e ∈ E, (1:ℝ) := by simp [count,E]
  rw [hcard,← sum_sub_distrib]
  calc
    _ ≤ ∑ e ∈ E, ((1-w e.1)+(1-w e.2)) := by
      apply sum_le_sum
      intro e _
      linarith only [mul_nonneg (sub_nonneg.mpr (hw e.1)) (sub_nonneg.mpr (hw e.2))]
    _ = (∑ p ∈ E.image Prod.fst, (1-w p)) + ∑ q ∈ E.image Prod.snd, (1-w q) := by
      rw [sum_add_distrib,sum_image hi,sum_image hj]
    _ ≤ _ := add_le_add (sum_le_sum_of_subset_of_nonneg hp
      (fun p _ _ => sub_nonneg.mpr (hw p))) (sum_le_sum_of_subset_of_nonneg hq
      (fun q _ _ => sub_nonneg.mpr (hw q)))

section
variable {G : Type*} [Group G] [Fintype G] (χ : G → ℝ)

theorem residue_fold (hχ : ∀ a b : G, χ (a*b) = χ a * χ b)
    (hz : ∑ a : G, χ a = 0) (z : G) (A B : ℝ) :
    (∑ x : G, (1 + A * χ x)*(1 + B * χ (x⁻¹*z))) =
      (Fintype.card G : ℝ) * (1 + A*B*χ z) := by
  have he : ∑ x : G, χ (x⁻¹*z) = 0 := by
    rw [← hz]
    exact Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulRight z)) _ _ (fun _ => rfl)
  have hloc (x : G) : (1 + A * χ x)*(1 + B * χ (x⁻¹*z)) =
      (1+A*B*χ z) + A*χ x + B*χ (x⁻¹*z) := by
    have ht : χ x * χ (x⁻¹*z) = χ z := by rw [← hχ,mul_inv_cancel_left]
    rw [← ht]
    ring
  simp_rw [hloc]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,hz,he]
  simp [nsmul_eq_mul]
  ring

theorem three_residue_fold (hχ : ∀ a b : G, χ (a*b) = χ a * χ b)
    (hz : ∑ a : G, χ a = 0) (z : G) (A B C : ℝ) :
    (∑ x : G, ∑ y : G, (1-A*χ x)*(1-B*χ y)*(1-C*χ ((x*y)⁻¹*z))) =
      (Fintype.card G : ℝ)^2 * (1-A*B*C*χ z) := by
  have hloc (x : G) :
      (∑ y : G, (1-A*χ x)*(1-B*χ y)*(1-C*χ ((x*y)⁻¹*z))) =
        (Fintype.card G : ℝ) * ((1+(-A)*χ x)*(1+(B*C)*χ (x⁻¹*z))) := by
    calc
      _ = (1-A*χ x) * ∑ y : G, (1+(-B)*χ y)*(1+(-C)*χ (y⁻¹*(x⁻¹*z))) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro y _
        rw [mul_inv_rev,mul_assoc (y⁻¹)]
        ring
      _ = _ := by rw [residue_fold χ hχ hz]; ring
  simp_rw [hloc]
  rw [← mul_sum,residue_fold χ hχ hz]
  ring
end

#print axioms reflected_loss
#print axioms residue_fold
#print axioms three_residue_fold
end GoldbachCircle
end

/- Cut off frequencies at which one of the two prime sums is small.
   Only a lower bound on the signed coefficient on the remainder is needed. -/
noncomputable section
namespace GoldbachCircle
open MeasureTheory Finset
set_option autoImplicit false

theorem low_arc {P Q : Finset ℕ} (n : ℕ) {S : Set ℝ} (hS : MeasurableSet S)
    {σ t : ℝ} (ht : 0 < t) (hs : ∀ x ∈ S, ‖wave P x‖ ≤ σ)
    (hgap : σ^2*Q.card < t^2) : -t < arc n P Q S := by
  by_contra! h
  have h' := negative_arc_bound P Q {n} hS ht.le hs (by simpa using h)
  simp only [card_singleton,Nat.cast_one,one_mul] at h'
  exact (not_le_of_gt hgap) h'

theorem arc_comm (n : ℕ) (P Q : Finset ℕ) (S : Set ℝ) :
    arc n P Q S = arc n Q P S := by
  have h : integrand n P Q = integrand n Q P := by
    funext x
    unfold integrand
    rw [mul_comm (wave P x)]
  rw [arc,arc,h]

theorem arc_remove (n : ℕ) (P Q : Finset ℕ) {S U : Set ℝ} (hs : MeasurableSet S)
    (hu : MeasurableSet U) :
    arc n P Q (S ∩ U) + arc n P Q (S \ U) = arc n P Q S := by
  have h : Disjoint (S ∩ U) (S \ U) := Set.disjoint_left.mpr (fun _ ha hb => hb.2 ha.2)
  have he : (S ∩ U) ∪ (S \ U) = S := by ext x; simp
  unfold arc
  rw [← Complex.add_re, ← setIntegral_union h (hs.diff hu)
    (integrand_integrable n P Q).integrableOn (integrand_integrable n P Q).integrableOn, he]

def jointLarge (P Q : Finset ℕ) (T : Set ℝ) (u v : ℝ) : Set ℝ :=
  {x ∈ T | u < ‖wave P x‖ ∧ v < ‖wave Q x‖}

theorem obstruction_localized {P Q : Finset ℕ} {n : ℕ} {S : Set ℝ} (hS : MeasurableSet S)
    (hp : ∀ p ∈ P, p.Prime) (hq : ∀ q ∈ Q, q.Prime)
    {u v t : ℝ} (ht : 0 < t)
    (hu : u^2*Q.card < t^2) (hv : v^2*P.card < t^2)
    (hmain : 4*t ≤ arc n P Q S) (hbad : ¬ Represented n) :
    arc n P Q (jointLarge P Q Sᶜ u v) < -(2*t) := by
  let U := {x | ‖wave P x‖ ≤ u}
  let V := {x | ‖wave Q x‖ ≤ v}
  have hU : MeasurableSet U := isClosed_le (wave_continuous P).norm continuous_const |>.measurableSet
  have hV : MeasurableSet V := isClosed_le (wave_continuous Q).norm continuous_const |>.measurableSet
  have h1 : -t < arc n P Q (Sᶜ ∩ U) :=
    low_arc n (hS.compl.inter hU) ht (fun _ hx => hx.2) hu
  have h2 : -t < arc n P Q ((Sᶜ \ U) ∩ V) := by
    rw [arc_comm]
    exact low_arc n ((hS.compl.diff hU).inter hV) ht (fun _ hx => hx.2) hv
  have he : jointLarge P Q Sᶜ u v = (Sᶜ \ U) \ V := by
    ext x
    simp [jointLarge,U,V,and_assoc]
  rw [he]
  linarith only [arc_remove n P Q hS.compl hU,arc_remove n P Q (hS.compl.diff hU) hV,
    no_pair_minor P Q hS hp hq hbad,hmain,h1,h2]

theorem jointLarge_sufficient {P Q : Finset ℕ} {n : ℕ} {S : Set ℝ} (hS : MeasurableSet S)
    (hp : ∀ p ∈ P, p.Prime) (hq : ∀ q ∈ Q, q.Prime)
    {u v t : ℝ} (ht : 0 < t)
    (hu : u^2*Q.card < t^2) (hv : v^2*P.card < t^2)
    (hmain : 4*t ≤ arc n P Q S)
    (hsigned : -(2*t) ≤ arc n P Q (jointLarge P Q Sᶜ u v)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n := by
  by_contra h
  exact (not_lt_of_ge hsigned) (obstruction_localized hS hp hq ht hu hv hmain h)

#print axioms low_arc
#print axioms arc_remove
#print axioms obstruction_localized
#print axioms jointLarge_sufficient
end GoldbachCircle
end

noncomputable section
namespace GoldbachCircle
open MeasureTheory Finset
set_option autoImplicit false

theorem supremum_floor {P : Finset ℕ} {S : Set ℝ} (hS : MeasurableSet S)
    {σ : ℝ} (hs : ∀ x ∈ Sᶜ, ‖wave P x‖ ≤ σ)
    (hbig : (∫ x in S, ‖wave P x‖^2 ∂unitInterval) ≤ (P.card:ℝ) / 2) :
    (P.card:ℝ) / 2 ≤ σ^2 := by
  have hμ : IsProbabilityMeasure unitInterval := by
    constructor
    simp [unitInterval,Real.volume_Ioc]
  have hpiece : (∫ x in Sᶜ, ‖wave P x‖^2 ∂unitInterval) ≤ σ^2 := by
    have hc : Integrable (fun _ : ℝ => σ^2) unitInterval := integrable_const _
    calc
      _ ≤ ∫ _x in Sᶜ, σ^2 ∂unitInterval := by
        apply setIntegral_mono_on (wave_integrable P).integrableOn hc.integrableOn hS.compl
        intro x hx
        exact pow_le_pow_left₀ (norm_nonneg _) (hs x hx) 2
      _ ≤ ∫ _x, σ^2 ∂unitInterval := setIntegral_le_integral hc
            (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      _ = _ := by simp
  have hall := integral_add_compl hS (wave_integrable P)
  rw [wave_energy] at hall
  linarith only [hall,hpiece,hbig]

theorem packet_strict {r : ℕ} [NeZero r] {N : ℕ} (he : Even N)
    {A B : ZMod r → ℝ} {δ : ℝ}
    (hd : 0 < δ) (ha : ∀ b, 0 ≤ A b) (hb : ∀ b, 0 ≤ B b)
    (hua : ∀ b, IsUnit b → δ ≤ A b) (hub : ∀ b, IsUnit b → δ ≤ B b) :
    0 < (packet (N : ZMod r) A B).re := by
  have hu : 0 < ((unitsAt (N : ZMod r)).card : ℝ) := by
    exact_mod_cast even_unitsAt_pos r he
  have hr : (0:ℝ) < r := by exact_mod_cast NeZero.pos r
  exact lt_of_lt_of_le (mul_pos (mul_pos hr hu) (sq_pos_of_pos hd))
    (packet_lower _ hd.le ha hb hua hub)

#print axioms supremum_floor
#print axioms packet_strict
end GoldbachCircle
end

/- A two-sided selection by the real projection. Keep both signs
   in the selected set so that signed cancellation is still available. -/
noncomputable section
namespace GoldbachCircle
open MeasureTheory Finset
set_option autoImplicit false

def envelope (P Q : Finset ℕ) (a b c x : ℝ) : ℝ :=
  a + b*‖wave P x‖^2 + c*‖wave Q x‖^2

def projected (n : ℕ) (P Q : Finset ℕ) (S : Set ℝ) (a b c : ℝ) : Set ℝ :=
  S \ {x | |(integrand n P Q x).re| ≤ envelope P Q a b c x}

theorem envelope_mass (P Q : Finset ℕ) (a b c : ℝ) :
    (∫ x, envelope P Q a b c x ∂unitInterval) = a+b*P.card+c*Q.card := by
  have hμ : IsProbabilityMeasure unitInterval := by
    constructor
    simp [unitInterval,Real.volume_Ioc]
  have ha : Integrable (fun _ : ℝ => a) unitInterval := integrable_const _
  have hb := (wave_integrable P).const_mul b
  have hc := (wave_integrable Q).const_mul c
  have hab : Integrable (fun x => a+b*‖wave P x‖^2) unitInterval := ha.add hb
  unfold envelope
  rw [integral_add hab hc, integral_add ha hb,
    integral_const_mul,integral_const_mul,wave_energy,wave_energy]
  simp

theorem projection_bound (n : ℕ) (P Q : Finset ℕ) {S : Set ℝ} (hS : MeasurableSet S)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    arc n P Q (projected n P Q S a b c) - (a+b*P.card+c*Q.card) ≤ arc n P Q S := by
  have hμ : IsProbabilityMeasure unitInterval := by
    constructor
    simp [unitInterval,Real.volume_Ioc]
  let U := {x | |(integrand n P Q x).re| ≤ envelope P Q a b c x}
  have hU : MeasurableSet U := by
    apply IsClosed.measurableSet
    refine isClosed_le ?_ ?_
    · have h : Continuous (integrand n P Q) := by unfold integrand wave phase; fun_prop
      exact (Complex.continuous_re.comp h).abs
    · unfold envelope wave phase
      fun_prop
  have hG : Integrable (envelope P Q a b c) unitInterval :=
    ((integrable_const a).add ((wave_integrable P).const_mul b)).add
      ((wave_integrable Q).const_mul c)
  have hF : Integrable (fun x => (integrand n P Q x).re) unitInterval :=
    (integrand_integrable n P Q).re
  have hi : (∫ x in S ∩ U, -(integrand n P Q x).re ∂unitInterval) ≤
      ∫ x, envelope P Q a b c x ∂unitInterval := by
    apply le_trans _ (setIntegral_le_integral (s:=S ∩ U) hG
      (Filter.Eventually.of_forall fun x => by
        change 0 ≤ envelope P Q a b c x
        unfold envelope
        positivity))
    apply setIntegral_mono_on hF.neg.integrableOn hG.integrableOn (hS.inter hU)
    intro x hx
    exact (neg_le_abs _).trans hx.2
  have hr : (∫ x in S ∩ U, (integrand n P Q x).re ∂unitInterval) = arc n P Q (S ∩ U) :=
    integral_re (integrand_integrable n P Q).restrict
  rw [integral_neg,hr,envelope_mass] at hi
  change arc n P Q (S \ U) - _ ≤ _
  linarith only [arc_remove n P Q hS hU,hi]

theorem projected_subset (n : ℕ) (P Q : Finset ℕ) (S : Set ℝ)
    {a b c u v : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hu : ∀ y : ℝ, 0 ≤ y → u*y ≤ a+c*y^2)
    (hv : ∀ x : ℝ, 0 ≤ x → x*v ≤ a+b*x^2) :
    projected n P Q S a b c ⊆ jointLarge P Q S u v := by
  intro x hx
  have hlt : envelope P Q a b c x < |(integrand n P Q x).re| := lt_of_not_ge hx.2
  have hphase : ‖phase (-(n:ℤ)) x‖ = 1 := by
    unfold phase
    rw [Complex.norm_exp]
    simp
  have h : a+b*‖wave P x‖^2+c*‖wave Q x‖^2 < ‖wave P x‖ * ‖wave Q x‖ := by
    have z := hlt.trans_le (Complex.abs_re_le_norm _)
    rw [integrand,norm_mul,norm_mul,hphase,mul_one] at z
    exact z
  refine ⟨hx.1,?_,?_⟩
  · by_contra! hle
    linarith only [h,hu _ (norm_nonneg (wave Q x)),mul_nonneg hb (sq_nonneg ‖wave P x‖),
      mul_le_mul_of_nonneg_right hle (norm_nonneg (wave Q x))]
  · by_contra! hle
    linarith only [h,hv _ (norm_nonneg (wave P x)),mul_nonneg hc (sq_nonneg ‖wave Q x‖),
      mul_le_mul_of_nonneg_left hle (norm_nonneg (wave P x))]

theorem projected_sufficient {n : ℕ} {P Q : Finset ℕ} {S : Set ℝ} (hS : MeasurableSet S)
    (hp : ∀ p ∈ P, p.Prime) (hq : ∀ q ∈ Q, q.Prime)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hgain : a+b*P.card+c*Q.card < arc n P Q S + arc n P Q (projected n P Q Sᶜ a b c)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n := by
  by_contra h
  linarith only [no_pair_minor P Q hS hp hq h, hgain,
    projection_bound n P Q hS.compl ha hb hc]

def omegaSet (n : ℕ) (P Q : Finset ℕ) (S : Set ℝ) (t : ℝ) : Set ℝ :=
  projected n P Q Sᶜ (t/2) (t/2/P.card) (t/2/Q.card)

theorem omega_obstruction {n : ℕ} {P Q : Finset ℕ} {S : Set ℝ} (hS : MeasurableSet S)
    (hp : ∀ p ∈ P, p.Prime) (hq : ∀ q ∈ Q, q.Prime)
    (hp0 : P.Nonempty) (hq0 : Q.Nonempty)
    {t : ℝ} (ht : 0 < t) (hmain : 4*t ≤ arc n P Q S) (hbad : ¬ Represented n) :
    arc n P Q (omegaSet n P Q S t) ≤ -(5*t/2) := by
  have hx : (0:ℝ) < P.card := by exact_mod_cast card_pos.mpr hp0
  have hy : (0:ℝ) < Q.card := by exact_mod_cast card_pos.mpr hq0
  have h := projection_bound n P Q hS.compl (a:=t/2) (b:=t/2/P.card) (c:=t/2/Q.card)
    (by positivity) (by positivity) (by positivity)
  rw [div_mul_cancel₀ _ hx.ne',div_mul_cancel₀ _ hy.ne'] at h
  unfold omegaSet
  linarith only [hmain,h,no_pair_minor P Q hS hp hq hbad]

theorem omega_sufficient {n : ℕ} {P Q : Finset ℕ} {S : Set ℝ} (hS : MeasurableSet S)
    (hp : ∀ p ∈ P, p.Prime) (hq : ∀ q ∈ Q, q.Prime)
    (hp0 : P.Nonempty) (hq0 : Q.Nonempty)
    {t : ℝ} (ht : 0 < t) (hmain : 4*t ≤ arc n P Q S)
    (hsigned : -(2*t) ≤ arc n P Q (omegaSet n P Q S t)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n := by
  by_contra hbad
  linarith only [omega_obstruction hS hp hq hp0 hq0 ht hmain hbad,hsigned,ht]

end GoldbachCircle
end


#print axioms GoldbachCircle.phase_add
#print axioms GoldbachCircle.phase_continuous
#print axioms GoldbachCircle.integrand_expand
#print axioms GoldbachCircle.phase_integrable
#print axioms GoldbachCircle.integrand_integrable
#print axioms GoldbachCircle.mem_unitsAt
#print axioms GoldbachCircle.unit_of_reductions
#print axioms GoldbachCircle.phase_neg
#print axioms GoldbachCircle.wave_continuous
#print axioms GoldbachCircle.wave_integrable
#print axioms GoldbachCircle.wave_expand
#print axioms GoldbachCircle.combine_targets
#print axioms GoldbachCircle.arc_comm
#print axioms GoldbachCircle.envelope_mass
#print axioms GoldbachCircle.projection_bound
#print axioms GoldbachCircle.projected_subset
#print axioms GoldbachCircle.projected_sufficient
#print axioms GoldbachCircle.omega_obstruction
#print axioms GoldbachCircle.omega_sufficient
