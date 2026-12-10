import Goldbach17

noncomputable section
namespace GoldbachQuadratic
open Finset ArithmeticFunction GoldbachParity
set_option autoImplicit false

def posSq (x : ℝ) : ℝ := (max x 0)^2
def weight (F : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ d ∈ n.divisors, mob d * F (x - Real.log d)
def score (n : ℕ) : ℝ := weight posSq n (mid n)
def degree (n : ℕ) : ℕ := cardFactors n

theorem weight_one (F : ℝ → ℝ) (x : ℝ) : weight F 1 x = F x := by
  simp [weight, mob]

theorem degree_prime {p : ℕ} (hp : p.Prime) : degree p = 1 :=
  cardFactors_apply_prime hp

theorem peel {n k : ℕ} (hs : Squarefree n) (hc : degree n = k+1) :
    ∃ p m : ℕ, p.Prime ∧ Squarefree m ∧ degree m = k ∧ n = p*m := by
  have hn : n ≠ 1 := by
    intro h
    simp [degree,h] at hc
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
  obtain ⟨m,rfl⟩ := hd
  have hm : Squarefree m := hs.squarefree_of_dvd (dvd_mul_left _ _)
  unfold degree at hc
  rw [cardFactors_mul hp.ne_zero hm.ne_zero,cardFactors_apply_prime hp] at hc
  exact ⟨p,m,hp,hm,by unfold degree; omega,rfl⟩

theorem degree_one {n : ℕ} (hc : degree n = 1) : n.Prime :=
  cardFactors_eq_one_iff_prime.mp hc

theorem divs_prime_mul {p m : ℕ} (hp : p.Prime) (hs : Squarefree (p*m)) :
    (p*m).divisors = m.divisors ∪ m.divisors.image (fun d => p*d) := by
  have hm : m ≠ 0 := right_ne_zero_of_mul hs.ne_zero
  ext d
  rw [Nat.mem_divisors,mem_union,mem_image]
  constructor
  · intro h
    by_cases hd : p ∣ d
    · obtain ⟨b,rfl⟩ := hd
      right
      exact ⟨b,Nat.mem_divisors.mpr ⟨(Nat.mul_dvd_mul_iff_left hp.pos).mp h.1,hm⟩,rfl⟩
    · left
      have hcop := (hp.coprime_iff_not_dvd.mpr hd).symm
      exact Nat.mem_divisors.mpr ⟨hcop.dvd_of_dvd_mul_left h.1,hm⟩
  · rintro (h|⟨b,hb,rfl⟩)
    · exact ⟨dvd_mul_of_dvd_right (Nat.dvd_of_mem_divisors h) _,hs.ne_zero⟩
    · exact ⟨Nat.mul_dvd_mul_left _ (Nat.dvd_of_mem_divisors hb),hs.ne_zero⟩

theorem weight_peel (F : ℝ → ℝ) {p m : ℕ} (hp : p.Prime) (hs : Squarefree (p*m))
    (x : ℝ) : weight F (p*m) x = weight F m x - weight F m (x-Real.log p) := by
  have hcop := Nat.coprime_of_squarefree_mul hs
  have hdis : Disjoint m.divisors (m.divisors.image (fun d => p*d)) := by
    apply disjoint_left.mpr
    intro d hd he
    obtain ⟨b,_,rfl⟩ := mem_image.mp he
    exact (hp.coprime_iff_not_dvd.mp hcop)
      (dvd_trans (dvd_mul_right p b) (Nat.dvd_of_mem_divisors hd))
  have hinj : Set.InjOn (fun d : ℕ => p*d) (↑m.divisors : Set ℕ) := by
    intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left hp.pos h
  unfold weight
  rw [divs_prime_mul hp hs, sum_union hdis, sum_image hinj, sub_eq_add_neg,
    ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro d hd
  have hdm := Nat.dvd_of_mem_divisors hd
  have hd0 : d ≠ 0 := (Nat.pos_of_dvd_of_pos hdm
    (Nat.pos_of_ne_zero (right_ne_zero_of_mul hs.ne_zero))).ne'
  have he : mob (p*d) = -mob d := by
    unfold mob
    rw [isMultiplicative_moebius.map_mul_of_coprime (hcop.of_dvd_right hdm),
      moebius_apply_prime hp]
    simp
  rw [he,Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr hp.ne_zero)
    (Nat.cast_ne_zero.mpr hd0),← sub_sub,neg_mul]

theorem prime_weight (F : ℝ → ℝ) {p : ℕ} (hp : p.Prime) (x : ℝ) :
    weight F p x = F x - F (x-Real.log p) := by
  simpa only [mul_one,weight_one] using
    (weight_peel F hp (m:=1) (by simpa using hp.squarefree) x)

theorem prime_score {p : ℕ} (hp : p.Prime) : score p = (Real.log p)^2/4 := by
  have hl : 0 ≤ Real.log p := Real.log_nonneg (Nat.one_le_cast.mpr hp.one_lt.le)
  unfold score mid
  rw [prime_weight posSq hp]
  unfold posSq
  rw [max_eq_left (by linarith : 0 ≤ Real.log p/2),
    max_eq_right (by linarith : Real.log p/2 - Real.log p ≤ 0)]
  ring

theorem refl_posSq (x : ℝ) : posSq x + posSq (-x) = x^2 := by
  unfold posSq
  rcases le_total x 0 with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
    ring
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
    ring

theorem even_reflection {n : ℕ} (hs : Squarefree n) (he : mob n = 1) :
    2*score n = weight (fun y => y^2) n (mid n) := by
  let f := fun d : ℕ => mob d * posSq (mid n - Real.log d)
  have hr : score n = ∑ d ∈ n.divisors, f (n/d) := by
    rw [Nat.sum_div_divisors]
    rfl
  have h : score n + score n = (∑ d ∈ n.divisors, f d) +
      (∑ d ∈ n.divisors, f (n/d)) := congrArg (score n + ·) hr
  rw [two_mul,h,← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  obtain ⟨hdv,hn⟩ := Nat.mem_divisors.mp hd
  have hd0 : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_dvd_of_pos hdv
    (Nat.pos_of_ne_zero hn)).ne' (R:=ℝ)
  have hl : mid n - Real.log (↑(n/d : ℕ) : ℝ) = -(mid n - Real.log d) := by
    rw [Nat.cast_div hdv hd0, Real.log_div (Nat.cast_ne_zero.mpr hn) hd0]
    unfold mid
    ring
  unfold f
  rw [complement_mob hs hdv,he,one_mul,hl,← mul_add,refl_posSq]

theorem mob_even {n : ℕ} (hs : Squarefree n) (he : Even (degree n)) :
    mob n = 1 := by
  obtain ⟨k,hk⟩ := he
  unfold degree at hk
  unfold mob
  rw [moebius_apply_of_squarefree hs,hk,← two_mul,pow_mul,neg_one_sq,one_pow,Int.cast_one]

theorem semi_score {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hs : Squarefree (p*r)) :
    score (p*r) = Real.log p * Real.log r := by
  have h : degree (p*r) = 2 := by
    unfold degree
    rw [cardFactors_mul hp.ne_zero hr.ne_zero,cardFactors_apply_prime hp,cardFactors_apply_prime hr]
  have he := even_reflection hs (mob_even hs (by rw [h]; exact even_two))
  rw [weight_peel _ hp hs,prime_weight _ hr,prime_weight _ hr] at he
  linarith only [he]

theorem full_zero {n : ℕ} (hs : Squarefree n) (hc : 3 ≤ degree n) (x : ℝ) :
    weight (fun z => z^2) n x = 0 := by
  obtain ⟨a,hk⟩ := Nat.exists_eq_add_of_le hc
  have h : degree n = a+2+1 := by omega
  obtain ⟨p,m,hp,hm,hmc,rfl⟩ := peel hs h
  obtain ⟨r,t,hr,ht,htc,rfl⟩ := peel hm hmc
  obtain ⟨s,u,hs',_,_,rfl⟩ := peel ht htc
  rw [weight_peel _ hp hs]
  simp only [weight_peel _ hr hm, weight_peel _ hs' ht]
  unfold weight
  simp only [← sum_sub_distrib]
  apply sum_eq_zero
  intro d _
  ring

theorem even_zero {n : ℕ} (hs : Squarefree n) (he : Even (degree n))
    (hc : 3 ≤ degree n) : score n = 0 := by
  have h := even_reflection hs (mob_even hs he)
  rw [full_zero hs hc] at h
  linarith only [h]
end GoldbachQuadratic
end

#print axioms GoldbachQuadratic.weight_one
#print axioms GoldbachQuadratic.degree_prime
#print axioms GoldbachQuadratic.peel
#print axioms GoldbachQuadratic.degree_one
#print axioms GoldbachQuadratic.divs_prime_mul
#print axioms GoldbachQuadratic.weight_peel
#print axioms GoldbachQuadratic.prime_weight
#print axioms GoldbachQuadratic.prime_score
#print axioms GoldbachQuadratic.refl_posSq
#print axioms GoldbachQuadratic.even_reflection
#print axioms GoldbachQuadratic.mob_even
#print axioms GoldbachQuadratic.semi_score
#print axioms GoldbachQuadratic.full_zero
#print axioms GoldbachQuadratic.even_zero
