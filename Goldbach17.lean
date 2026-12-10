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

#print axioms GoldbachParity.complement_mob
#print axioms GoldbachParity.signed_center
#print axioms GoldbachParity.centered_squarefree
#print axioms GoldbachParity.prime_identity
#print axioms GoldbachParity.exact_split
#print axioms GoldbachParity.logPairs_nonneg
#print axioms GoldbachParity.logPairs_zero
#print axioms GoldbachParity.twist_obstruction
#print axioms GoldbachParity.twist_sufficient
