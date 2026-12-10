import Goldbach16

/- The prime logarithm as an exact centered divisor sum.
   The real parameter of cut is the logarithm of the cutoff. -/
noncomputable section
namespace GoldbachParity
open ArithmeticFunction Finset
set_option autoImplicit false

def mob (n : ℕ) : ℝ := (moebius n : ℝ)
def mid (n : ℕ) : ℝ := Real.log n / 2
def cut (n : ℕ) (s : ℝ) : ℝ :=
  ∑ d ∈ n.divisors, mob d * max (s - Real.log d) 0
def primeLog (n : ℕ) : ℝ := if n.Prime then Real.log n else 0

theorem complement_mob {n d : ℕ} (hs : Squarefree n) (hd : d ∣ n) :
    mob (n/d) = mob n * mob d := by
  have hcop : d.Coprime (n/d) :=
    Nat.coprime_of_squarefree_mul (by rwa [Nat.mul_div_cancel' hd])
  have h : moebius n = moebius d * moebius (n/d) := by
    rw [← isMultiplicative_moebius.map_mul_of_coprime hcop, Nat.mul_div_cancel' hd]
  have hx : moebius (n/d) = moebius n * moebius d := by
    have hsq := moebius_sq_eq_one_of_squarefree (hs.squarefree_of_dvd hd)
    rw [h, mul_comm (moebius d), mul_assoc, ← sq, hsq, mul_one]
  unfold mob
  exact_mod_cast hx

theorem signed_center (n : ℕ) :
    (∑ d ∈ n.divisors, mob d * (mid n - Real.log d)) = vonMangoldt n := by
  by_cases hn : n = 1
  · subst n
    simp [mob,mid]
  have hm : (∑ d ∈ n.divisors, mob d) = 0 := by
    unfold mob
    rw [← Int.cast_sum, ← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply_ne hn,
      Int.cast_zero]
  have hh : (∑ d ∈ n.divisors, mob d * Real.log d) = -vonMangoldt n :=
    sum_moebius_mul_log_eq
  simp_rw [mul_sub]
  rw [sum_sub_distrib, ← sum_mul, hm, hh, zero_mul, zero_sub, neg_neg]

theorem centered_squarefree {n : ℕ} (hs : Squarefree n) :
    (1 - mob n) * cut n (mid n) = vonMangoldt n := by
  let w := fun d : ℕ => mob d * max (mid n - Real.log d) 0
  have hpair (d : ℕ) (hd : d ∈ n.divisors) :
      w d - mob n * w (n/d) = mob d * (mid n - Real.log d) := by
    obtain ⟨hdv, hn⟩ := Nat.mem_divisors.mp hd
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_dvd_of_pos hdv
      (Nat.pos_of_ne_zero hn)).ne'
    have hm : mob n ^ 2 = 1 := by
      unfold mob
      exact_mod_cast moebius_sq_eq_one_of_squarefree hs
    have hl : mid n - Real.log (↑(n/d : ℕ) : ℝ) = -(mid n - Real.log d) := by
      rw [Nat.cast_div hdv hd0,Real.log_div (Nat.cast_ne_zero.mpr hn) hd0]
      unfold mid
      ring
    unfold w
    rw [complement_mob hs hdv,hl,← mul_assoc,← mul_assoc,← sq,hm,one_mul]
    rcases le_total 0 (mid n - Real.log d) with hx | hx
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
      ring
    · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]
      ring
  calc
    _ = (∑ d ∈ n.divisors, w d) - mob n * (∑ d ∈ n.divisors, w (n/d)) := by
      rw [Nat.sum_div_divisors, sub_mul, one_mul]
      rfl
    _ = ∑ d ∈ n.divisors, mob d * (mid n - Real.log d) := by
      rw [mul_sum,← sum_sub_distrib]
      exact sum_congr rfl hpair
    _ = _ := signed_center n

theorem prime_identity (n : ℕ) :
    (mob n ^ 2 - mob n) * cut n (mid n) = primeLog n := by
  by_cases hs : Squarefree n
  · have hsq : mob n ^ 2 = 1 := by
      unfold mob
      exact_mod_cast moebius_sq_eq_one_of_squarefree hs
    rw [hsq, centered_squarefree hs,primeLog]
    split_ifs with h
    · exact vonMangoldt_apply_prime h
    · apply vonMangoldt_eq_zero_iff.mpr
      exact fun hx => h (Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hs,hx⟩)
  · have h : ¬ n.Prime := fun hp => hs hp.squarefree
    simp [mob, moebius_eq_zero_of_not_squarefree hs, primeLog, h]

def bulk (N : ℕ) (P : Finset ℕ) (s : ℝ) : ℝ :=
  ∑ p ∈ P, mob (N-p)^2 * cut (N-p) s
def twist (N : ℕ) (P : Finset ℕ) (s : ℝ) : ℝ :=
  ∑ p ∈ P, mob (N-p) * cut (N-p) s
def drift (N : ℕ) (P : Finset ℕ) (s : ℝ) : ℝ :=
  ∑ p ∈ P, (mob (N-p)^2 - mob (N-p)) * (cut (N-p) (mid (N-p)) - cut (N-p) s)
def logPairs (N : ℕ) (P : Finset ℕ) : ℝ :=
  ∑ p ∈ P, primeLog (N-p)

theorem exact_split (N : ℕ) (P : Finset ℕ) (s : ℝ) :
    logPairs N P = bulk N P s - twist N P s + drift N P s := by
  unfold logPairs bulk twist drift
  rw [← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  rw [← prime_identity]
  ring

theorem logPairs_nonneg (N : ℕ) (P : Finset ℕ) : 0 ≤ logPairs N P := by
  apply sum_nonneg
  intro p _
  unfold primeLog
  split_ifs with h
  · exact Real.log_nonneg (Nat.one_le_cast.mpr (le_of_lt h.one_lt))
  · exact le_rfl

theorem logPairs_zero {N : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime)
    (hbad : ¬ GoldbachCircle.Represented N) : logPairs N P = 0 := by
  apply sum_eq_zero
  intro p h
  have hq : ¬ (N-p).Prime := by
    intro h1
    have hx := h1.two_le
    exact hbad ⟨p,N-p,hp p h,h1,by omega⟩
  exact if_neg hq

theorem twist_obstruction {N : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime)
    (hbad : ¬ GoldbachCircle.Represented N) (s : ℝ) :
    twist N P s = bulk N P s + drift N P s := by
  linarith only [logPairs_zero hp hbad,exact_split N P s]

theorem twist_sufficient {N : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime)
    {s A B : ℝ} (hbulk : A ≤ bulk N P s) (herror : -B ≤ drift N P s)
    (htwist : twist N P s < A-B) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=N := by
  by_contra hbad
  linarith only [hbulk,herror,htwist,twist_obstruction hp hbad s]

end GoldbachParity
end

/- A single weighted sum on the residue classes of N. -/
noncomputable section
namespace GoldbachParity
open Finset ArithmeticFunction
set_option autoImplicit false

def onClass (N : ℕ) (P : Finset ℕ) (d : ℕ) : ℝ :=
  ∑ p ∈ P, if d ∣ N-p then mob (N-p) else 0

theorem twist_classes (N : ℕ) (P : Finset ℕ) (s : ℝ) :
    twist N P s =
      ∑ d ∈ Icc 1 N, mob d * max (s-Real.log d) 0 * onClass N P d := by
  unfold twist onClass
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  by_cases h0 : N-p = 0
  · simp [h0,mob]
  have hsub : (N-p).divisors ⊆ Icc 1 N := by
    intro d hd
    have hdv := Nat.dvd_of_mem_divisors hd
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdv (by omega),
      (Nat.le_of_dvd (by omega) hdv).trans (Nat.sub_le N p)⟩
  unfold cut
  rw [mul_sum]
  have he : (N-p).divisors = (Icc 1 N).filter (fun d => d ∣ N-p) := by
    ext d
    exact ⟨fun hd => mem_filter.mpr ⟨hsub hd,Nat.dvd_of_mem_divisors hd⟩,
      fun hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,h0⟩⟩
  rw [he,sum_filter]
  apply sum_congr rfl
  intro d _
  split_ifs <;> ring

theorem drift_error (N : ℕ) (P : Finset ℕ) (s : ℝ) :
    |drift N P s| ≤ 2 * ∑ p ∈ P, mob (N-p)^2 *
      |cut (N-p) (mid (N-p)) - cut (N-p) s| := by
  unfold drift
  rw [mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro p _
  rw [abs_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  unfold mob
  rcases moebius_eq_or (N-p) with h|h|h <;> rw [h] <;> norm_num

theorem bound_by_class_sum {N : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime)
    {s A B : ℝ} (ha : A ≤ bulk N P s)
    (hb : 2 * ∑ p ∈ P, mob (N-p)^2 * |cut (N-p) (mid (N-p)) - cut (N-p) s| ≤ B)
    (ht : (∑ d ∈ Icc 1 N, mob d * max (s-Real.log d) 0 * onClass N P d) < A-B) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=N := by
  rw [← twist_classes] at ht
  exact twist_sufficient hp ha (abs_le.mp ((drift_error N P s).trans hb)).1 ht

end GoldbachParity
end

/- A smooth or sharp complementary-divisor kernel can be passed in as K.
   The error is an ordinary full divisor sum with odd weight. -/
noncomputable section
namespace GoldbachParity
open Finset ArithmeticFunction
set_option autoImplicit false

def half (K : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, mob d * K (mid n - Real.log d)
def full (K : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, mob d * ((mid n - Real.log d) -
    (K (mid n - Real.log d) - K (-(mid n - Real.log d))))

theorem kernel_identity (K : ℝ → ℝ) (n : ℕ) :
    primeLog n = (mob n ^ 2 - mob n) * half K n + mob n ^ 2 * full K n := by
  by_cases hs : Squarefree n
  · have hsq : mob n ^ 2 = 1 := by
      unfold mob
      exact_mod_cast moebius_sq_eq_one_of_squarefree hs
    rw [← prime_identity n,hsq,centered_squarefree hs,one_mul,← signed_center n]
    let w := fun d : ℕ => mob d * K (mid n - Real.log d)
    have he : half K n = ∑ d ∈ n.divisors, w (n/d) := by
      rw [Nat.sum_div_divisors]
      rfl
    rw [sub_mul,one_mul]
    have hor : mob n * half K n = ∑ d ∈ n.divisors, mob d * K (-(mid n - Real.log d)) := by
      rw [he,mul_sum]
      apply sum_congr rfl
      intro d hd
      obtain ⟨hdv, hn⟩ := Nat.mem_divisors.mp hd
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_dvd_of_pos hdv
        (Nat.pos_of_ne_zero hn)).ne'
      have hl : mid n - Real.log (↑(n/d : ℕ) : ℝ) = -(mid n - Real.log d) := by
        rw [Nat.cast_div hdv hd0,Real.log_div (Nat.cast_ne_zero.mpr hn) hd0]
        unfold mid
        ring
      unfold w
      rw [complement_mob hs hdv,hl,← mul_assoc,← mul_assoc,← sq,hsq,one_mul]
    rw [hor]
    unfold half full
    rw [← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro d _
    ring
  · have h : ¬ n.Prime := fun hp => hs hp.squarefree
    simp [mob,moebius_eq_zero_of_not_squarefree hs,primeLog,h]

theorem kernel_sufficient {N : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime)
    (K : ℝ → ℝ) {A B : ℝ}
    (ha : A ≤ ∑ p ∈ P, mob (N-p)^2 * half K (N-p))
    (he : (∑ p ∈ P, mob (N-p)^2 * |full K (N-p)|) ≤ B)
    (ht : (∑ p ∈ P, mob (N-p) * half K (N-p)) < A - B) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=N := by
  have h : (∑ p ∈ P, mob (N-p)^2 * half K (N-p)) -
      (∑ p ∈ P, mob (N-p) * half K (N-p)) -
      (∑ p ∈ P, mob (N-p)^2 * |full K (N-p)|) ≤ logPairs N P := by
    unfold logPairs
    rw [← sum_sub_distrib,← sum_sub_distrib]
    apply sum_le_sum
    intro p _
    rw [kernel_identity K]
    linarith only [mul_le_mul_of_nonneg_left (neg_le_abs (full K (N-p))) (sq_nonneg (mob (N-p)))]
  by_contra hbad
  linarith only [logPairs_zero hp hbad,ha,he,ht,h]

end GoldbachParity
end

/- D2-D3. u and v denote respectively the prime indicators at the left
and right endpoints. The inputs l and m stand for their Liouville signs. -/
noncomputable section
namespace GoldbachParity
open Finset
set_option autoImplicit false

def oddProj (m : ℝ) : ℝ := (1-m)/2
def tripleCharge (v m R j : ℝ) : ℝ :=
  (oddProj m-v)*R*max (1-j/2) 0

theorem dual_point {u v l m R j W U : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hee : u*u=u)
    (hp : u ≤ oddProj l) (hq : v ≤ oddProj m)
    (hr : 0 ≤ R) (hr' : R ≤ 1) (hj : 0 ≤ j)
    (hw : W ≤ R*(1-j/2)) (hU : u ≤ U) :
    u*W - tripleCharge v m R j*U -
      (u*m*W - tripleCharge v m R j*l*U) ≤ 2*(u*v) := by
  have hW : W ≤ 1 := hw.trans ((mul_le_of_le_one_right hr (by linarith only [hj])).trans hr')
  have hB : 0 ≤ tripleCharge v m R j :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hq) hr) (le_max_right _ _)
  have h1 : oddProj m*W ≤ v + tripleCharge v m R j := by
    have h := mul_le_mul_of_nonneg_left
      (hw.trans (mul_le_mul_of_nonneg_left (le_max_left _ (0:ℝ)) hr)) (sub_nonneg.mpr hq)
    unfold tripleCharge
    linarith only [h,mul_le_of_le_one_right hv hW]
  have h2 : u ≤ oddProj l * U := by
    calc
      u = u*u := hee.symm
      _ ≤ oddProj l*U := mul_le_mul hp hU hu (hu.trans hp)
  have h3 := mul_le_mul_of_nonneg_left h1 hu
  have h4 := mul_le_mul_of_nonneg_left h2 hB
  unfold oddProj at h3 h4
  linarith only [h3,h4]

theorem dual_sum (I : Finset ℕ) (u v l m R j W U : ℕ → ℝ)
    (h : ∀ p ∈ I, 0 ≤ u p ∧ 0 ≤ v p ∧ u p*u p=u p ∧
      u p ≤ oddProj (l p) ∧ v p ≤ oddProj (m p) ∧
      0 ≤ R p ∧ R p ≤ 1 ∧ 0 ≤ j p ∧ W p ≤ R p*(1-j p/2) ∧ u p ≤ U p) :
    (∑ p ∈ I, u p*W p) -
    (∑ p ∈ I, tripleCharge (v p) (m p) (R p) (j p)*U p) -
    (∑ p ∈ I, (u p*m p*W p - tripleCharge (v p) (m p) (R p) (j p)*l p*U p))
      ≤ 2*(∑ p ∈ I, u p*v p) := by
  rw [← sum_sub_distrib,← sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨hu,hv,hee,hl,hm,hr,hr',hj,hw,hU⟩ := h p hp
  exact dual_point hu hv hee hl hm hr hr' hj hw hU

end GoldbachParity
end

#print axioms GoldbachParity.complement_mob
#print axioms GoldbachParity.signed_center
#print axioms GoldbachParity.centered_squarefree
#print axioms GoldbachParity.prime_identity
#print axioms GoldbachParity.exact_split
#print axioms GoldbachParity.logPairs_nonneg
#print axioms GoldbachParity.logPairs_zero
#print axioms GoldbachParity.twist_obstruction
#print axioms GoldbachParity.twist_sufficient
#print axioms GoldbachParity.twist_classes
#print axioms GoldbachParity.drift_error
#print axioms GoldbachParity.bound_by_class_sum
#print axioms GoldbachParity.kernel_identity
#print axioms GoldbachParity.kernel_sufficient
#print axioms GoldbachParity.dual_point
#print axioms GoldbachParity.dual_sum
