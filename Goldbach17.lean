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

noncomputable section
namespace GoldbachParity
open Finset ArithmeticFunction
set_option autoImplicit false

theorem mob_cancel (d k : ℕ) :
    mob (d*k) * mob d = if d.Coprime k then mob d^2 * mob k else 0 := by
  by_cases h : d.Coprime k
  · rw [if_pos h]
    unfold mob
    rw [isMultiplicative_moebius.map_mul_of_coprime h,Int.cast_mul]
    ring
  · have hs : ¬Squarefree (d*k) := fun hx => h (Nat.coprime_of_squarefree_mul hx)
    rw [if_neg h]
    simp [mob,moebius_eq_zero_of_not_squarefree hs]

def cofactor (s : ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors,
    (if d.Coprime (n/d) then mob d^2 * mob (n/d) else 0) * max (s-Real.log d) 0

theorem twist_cofactor (N : ℕ) (P : Finset ℕ) (s : ℝ) :
    twist N P s = ∑ p ∈ P, cofactor s (N-p) := by
  unfold twist cut cofactor
  apply sum_congr rfl
  intro p _
  rw [mul_sum]
  apply sum_congr rfl
  intro d hd
  rw [← mob_cancel d ((N-p)/d),Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd),mul_assoc]

end GoldbachParity
end

/- The fixed coefficients in the last reduction do not depend on p. -/
noncomputable section
namespace GoldbachParity
open Finset
set_option autoImplicit false

def fixedHalf (N : ℕ) (K : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, mob d * K (mid N - Real.log d)
def fixedTwist (N : ℕ) (P : Finset ℕ) (K : ℝ → ℝ) : ℝ :=
  ∑ d ∈ Icc 1 N, mob d * K (mid N - Real.log d) * onClass N P d
def shiftCost (N : ℕ) (P : Finset ℕ) (K : ℝ → ℝ) : ℝ :=
  ∑ p ∈ P, mob (N-p)^2 * |fixedHalf N K (N-p) - half K (N-p)|

theorem fixed_classes (N : ℕ) (P : Finset ℕ) (K : ℝ → ℝ) :
    fixedTwist N P K = ∑ p ∈ P, mob (N-p) * fixedHalf N K (N-p) := by
  unfold fixedTwist onClass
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
  have he : (N-p).divisors = (Icc 1 N).filter (fun d => d ∣ N-p) := by
    ext d
    exact ⟨fun hd => mem_filter.mpr ⟨hsub hd,Nat.dvd_of_mem_divisors hd⟩,
      fun hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,h0⟩⟩
  unfold fixedHalf
  rw [mul_sum,he,sum_filter]
  apply sum_congr rfl
  intro d _
  split_ifs <;> ring

theorem fixed_shift (N : ℕ) (P : Finset ℕ) (K : ℝ → ℝ) :
    |fixedTwist N P K - ∑ p ∈ P, mob (N-p)*half K (N-p)| ≤ shiftCost N P K := by
  rw [fixed_classes,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro p _
  rw [← mul_sub,abs_mul]
  have eq (n : ℕ) : |mob n| = mob n^2 := by
    unfold mob
    rcases ArithmeticFunction.moebius_eq_or n with h|h|h <;> rw [h] <;> norm_num
  rw [eq]

theorem fixed_sufficient {N : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime)
    (K : ℝ → ℝ) {A B C : ℝ}
    (ha : A ≤ ∑ p ∈ P, mob (N-p)^2 * half K (N-p))
    (hb : (∑ p ∈ P, mob (N-p)^2 * |full K (N-p)|) ≤ B)
    (hc : shiftCost N P K ≤ C)
    (ht : fixedTwist N P K < A - B - C) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=N := by
  apply kernel_sufficient hp K ha hb
  linarith only [ht,(abs_le.mp ((fixed_shift N P K).trans hc)).1]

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
noncomputable section
namespace GoldbachParity
open ArithmeticFunction Finset
set_option autoImplicit false

def primeBit (n : ℕ) : ℝ := if n.Prime then 1 else 0
def liouSign (n : ℕ) : ℝ := (-1:ℝ)^(cardFactors n)

theorem liou_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    liouSign (m*n) = liouSign m * liouSign n := by
  unfold liouSign
  rw [cardFactors_mul hm hn,pow_add]

theorem bit_odd (n : ℕ) : primeBit n ≤ oddProj (liouSign n) := by
  by_cases h : n.Prime
  · norm_num [primeBit,h,oddProj,liouSign,cardFactors_apply_prime h]
  have hs (k : ℕ) : (-1:ℝ)^k = 1 ∨ (-1:ℝ)^k = -1 := by
    induction k with
    | zero => exact Or.inl (pow_zero _)
    | succ k ih =>
      rcases ih with hk | hk
      · right
        rw [pow_succ,hk,one_mul]
      · left
        rw [pow_succ,hk]
        norm_num
  unfold primeBit oddProj liouSign
  rw [if_neg h]
  rcases hs (cardFactors n) with hk | hk <;> rw [hk] <;> norm_num

def roughCost (R j : ℕ → ℝ) (n : ℕ) : ℝ :=
  tripleCharge (primeBit n) (liouSign n) (R n) (j n)

def dualBase (N : ℕ) (I : Finset ℕ) (R j W U : ℕ → ℝ) : ℝ :=
  (∑ p ∈ I, primeBit p * W (N-p)) - ∑ p ∈ I, roughCost R j (N-p) * U p

def dualError (N : ℕ) (I : Finset ℕ) (R j W U : ℕ → ℝ) : ℝ :=
  ∑ p ∈ I, (primeBit p * liouSign (N-p) * W (N-p) -
    roughCost R j (N-p) * liouSign p * U p)

theorem dual_goldbach {N : ℕ} {I : Finset ℕ} {R j W U : ℕ → ℝ}
    (h : ∀ p ∈ I, p ≤ N ∧ 0 ≤ R (N-p) ∧ R (N-p) ≤ 1 ∧ 0 ≤ j (N-p) ∧
      W (N-p) ≤ R (N-p)*(1-j (N-p)/2) ∧ primeBit p ≤ U p)
    (hgap : dualError N I R j W U < dualBase N I R j W U) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=N := by
  have h0 (n : ℕ) : 0 ≤ primeBit n := by unfold primeBit; split <;> norm_num
  have he (n : ℕ) : primeBit n * primeBit n = primeBit n := by
    unfold primeBit
    split <;> norm_num
  have hh : dualBase N I R j W U - dualError N I R j W U ≤
      2 * ∑ p ∈ I, primeBit p * primeBit (N-p) := by
    apply dual_sum I primeBit (fun p => primeBit (N-p)) liouSign (fun p => liouSign (N-p))
      (fun p => R (N-p)) (fun p => j (N-p)) (fun p => W (N-p)) U
    intro p hp
    exact ⟨h0 _,h0 _,he _,bit_odd _,bit_odd _,(h p hp).2⟩
  by_contra hbad
  have hz : (∑ p ∈ I, primeBit p * primeBit (N-p)) = 0 := by
    apply sum_eq_zero
    intro p hp
    by_cases hv : p.Prime
    · have hq : ¬(N-p).Prime := fun hq =>
        hbad ⟨p,N-p,hv,hq,Nat.add_sub_of_le (h p hp).1⟩
      simp [primeBit,hq]
    · simp [primeBit,hv]
  rw [hz] at hh
  linarith only [hgap,hh]

end GoldbachParity
end


/- Strip the sign at d.  The cost of replacing mu(q) with lambda(q)
   is supported only on nonsquarefree q. -/
noncomputable section
namespace GoldbachParity
open Finset ArithmeticFunction
set_option autoImplicit false

theorem mob_liou (d : ℕ) : mob d * liouSign d = mob d^2 := by
  by_cases hd : Squarefree d
  · have he : mob d = liouSign d := by
      unfold mob liouSign
      rw [moebius_apply_of_squarefree hd]
      simp
    rw [he,sq]
  · simp [mob,moebius_eq_zero_of_not_squarefree hd]

def quotientSum (N : ℕ) (P : Finset ℕ) (K : ℝ → ℝ) : ℝ :=
  ∑ p ∈ P, ∑ d ∈ (N-p).divisors,
    mob d ^ 2 * K (mid N - Real.log d) * liouSign ((N-p)/d)

def squareCost (N : ℕ) (P : Finset ℕ) (K : ℝ → ℝ) : ℝ :=
  ∑ p ∈ P, if Squarefree (N-p) then 0 else |fixedHalf N K (N-p)|

theorem quotient_identity (N : ℕ) (P : Finset ℕ) (K : ℝ → ℝ) :
    quotientSum N P K = ∑ p ∈ P, liouSign (N-p) * fixedHalf N K (N-p) := by
  unfold quotientSum fixedHalf
  apply sum_congr rfl
  intro p _
  rw [mul_sum]
  apply sum_congr rfl
  intro d hd
  obtain ⟨h,h0⟩ := Nat.mem_divisors.mp hd
  have hd0 := (Nat.pos_of_dvd_of_pos h (Nat.pos_of_ne_zero h0)).ne'
  have hk0 : (N-p)/d ≠ 0 := by
    intro hz
    have he := Nat.mul_div_cancel' h
    rw [hz,mul_zero] at he
    exact h0 he.symm
  have hl := liou_mul hd0 hk0
  rw [Nat.mul_div_cancel' h] at hl
  rw [hl,← mob_liou d]
  ring

theorem square_error (N : ℕ) (P : Finset ℕ) (K : ℝ → ℝ) :
    |fixedTwist N P K - quotientSum N P K| ≤ squareCost N P K := by
  rw [fixed_classes,quotient_identity,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro p _
  by_cases h : Squarefree (N-p)
  · have he : mob (N-p) = liouSign (N-p) := by
      unfold mob liouSign
      rw [moebius_apply_of_squarefree h]
      simp
    rw [if_pos h, he, sub_self,abs_zero]
  · rw [if_neg h]
    simp [mob,moebius_eq_zero_of_not_squarefree h,abs_mul,liouSign]

theorem quotient_sufficient {N : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime)
    (K : ℝ → ℝ) {A B C D : ℝ}
    (ha : A ≤ ∑ p ∈ P, mob (N-p)^2 * half K (N-p))
    (hb : (∑ p ∈ P, mob (N-p)^2 * |full K (N-p)|) ≤ B)
    (hc : shiftCost N P K ≤ C) (hd : squareCost N P K ≤ D)
    (ht : quotientSum N P K < A-B-C-D) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=N := by
  apply fixed_sufficient hp K ha hb hc
  linarith only [ht,(abs_le.mp ((square_error N P K).trans hd)).2]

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
#print axioms GoldbachParity.mob_cancel
#print axioms GoldbachParity.twist_cofactor
#print axioms GoldbachParity.fixed_classes
#print axioms GoldbachParity.fixed_shift
#print axioms GoldbachParity.fixed_sufficient
#print axioms GoldbachParity.dual_point
#print axioms GoldbachParity.dual_sum
#print axioms GoldbachParity.liou_mul
#print axioms GoldbachParity.bit_odd
#print axioms GoldbachParity.dual_goldbach
#print axioms GoldbachParity.mob_liou
#print axioms GoldbachParity.quotient_identity
#print axioms GoldbachParity.square_error
#print axioms GoldbachParity.quotient_sufficient
