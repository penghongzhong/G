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
    (Nat.pos_of_ne_zero hn)).ne'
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

noncomputable section
namespace GoldbachQuadratic
open Finset ArithmeticFunction GoldbachParity
set_option autoImplicit false

def tent (a b x : ℝ) : ℝ :=
  max x 0 - max (x-a) 0 - (max (x-b) 0 - max (x-b-a) 0)
def second (a b x : ℝ) : ℝ :=
  posSq x - posSq (x-a) - (posSq (x-b) - posSq (x-b-a))
def triple (a b c x : ℝ) : ℝ := second a b x - second a b (x-c)

theorem tent_formula {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x : ℝ) :
    tent a b x = max (min (min a b) (min x (a+b-x))) 0 := by
  unfold tent
  by_cases hx : x ≤ 0
  · have h : min (min a b) (min x (a+b-x)) ≤ 0 :=
      (min_le_right _ _).trans ((min_le_left _ _).trans hx)
    rw [max_eq_right h,max_eq_right hx,max_eq_right (by linarith : x-a ≤ 0),
      max_eq_right (by linarith : x-b ≤ 0),max_eq_right (by linarith : x-b-a ≤ 0)]
    ring
  by_cases h : a+b ≤ x
  · have he : min (min a b) (min x (a+b-x)) ≤ 0 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))
    rw [max_eq_right he,max_eq_left (le_of_not_ge hx),max_eq_left (by linarith : 0 ≤ x-a),
      max_eq_left (by linarith : 0 ≤ x-b),max_eq_left (by linarith : 0 ≤ x-b-a)]
    ring
  have hmin : 0 ≤ min (min a b) (min x (a+b-x)) :=
    le_min (le_min ha hb) (le_min (le_of_not_ge hx) (by linarith))
  rw [max_eq_left hmin,max_eq_left (le_of_not_ge hx),
    max_eq_right (by linarith : x-b-a ≤ 0)]
  simp only [max_def,min_def]
  split_ifs <;> linarith

theorem tent_shift {a b c x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : (a+b+c)/2 ≤ x) : tent a b x ≤ tent a b (x-c) := by
  rw [tent_formula ha hb,tent_formula ha hb]
  refine max_le_max ?_ le_rfl
  refine min_le_min le_rfl ?_
  apply le_min
  · exact (min_le_right _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

theorem posSq_deriv (x : ℝ) : HasDerivAt posSq (2 * max x 0) x := by
  have hp : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by
    simpa [sq,two_mul] using (hasDerivAt_id' x).mul (hasDerivAt_id' x)
  have hn := hasDerivAt_const x (0 : ℝ)
  rcases lt_trichotomy x 0 with h|h|h
  · rw [max_eq_right h.le,mul_zero]
    apply hn.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with y hy
    simp [posSq,max_eq_right (le_of_lt hy)]
  · subst x
    rw [max_self,mul_zero]
    have hl : HasDerivWithinAt posSq 0 (Set.Iic 0) 0 := by
      apply hn.hasDerivWithinAt.congr_of_mem _ Set.self_mem_Iic
      intro y hy
      simp [posSq,max_eq_right (Set.mem_Iic.mp hy)]
    have hr : HasDerivWithinAt posSq 0 (Set.Ici 0) 0 := by
      rw [mul_zero] at hp
      apply hp.hasDerivWithinAt.congr_of_mem _ Set.self_mem_Ici
      intro y hy
      simp [posSq,max_eq_left (Set.mem_Ici.mp hy)]
    exact hasDerivWithinAt_univ.mp (by simpa only [Set.Iic_union_Ici] using hl.union hr)
  · rw [max_eq_left h.le]
    apply hp.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with y hy
    simp [posSq,max_eq_left (le_of_lt hy)]

theorem shift_deriv (a x : ℝ) :
    HasDerivAt (fun y => posSq (y-a)) (2*max (x-a) 0) x := by
  simpa [Function.comp_def] using (posSq_deriv (x-a)).comp x ((hasDerivAt_id' x).sub_const a)

theorem second_deriv (a b x : ℝ) : HasDerivAt (second a b) (2*tent a b x) x := by
  have hh := ((posSq_deriv x).sub (shift_deriv a x)).sub
    ((shift_deriv b x).sub (shift_deriv (b+a) x))
  simpa only [← sub_sub, second,tent, mul_sub,Pi.sub_def] using hh

theorem triple_deriv (a b c x : ℝ) :
    HasDerivAt (triple a b c) (2*tent a b x - 2*tent a b (x-c)) x := by
  have hs : HasDerivAt (fun y => second a b (y-c)) (2*tent a b (x-c)) x := by
    simpa [Function.comp_def] using
      (second_deriv a b (x-c)).comp x ((hasDerivAt_id' x).sub_const c)
  exact (second_deriv a b x).sub hs

theorem triple_anti {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    AntitoneOn (triple a b c) (Set.Ici ((a+b+c)/2)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · exact fun x _ => (triple_deriv a b c x).continuousAt.continuousWithinAt
  · exact fun x _ => (triple_deriv a b c x).differentiableAt.differentiableWithinAt
  intro x hx
  rw [(triple_deriv a b c x).deriv]
  exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left
    (tent_shift ha hb hc (Set.mem_Ici.mp (interior_subset hx))) (by norm_num))

theorem triple_symm (a b c x : ℝ) : triple a b c (a+b+c-x) = triple a b c x := by
  have h0 := refl_posSq x
  have h1 := refl_posSq (x-a)
  have h2 := refl_posSq (x-b)
  have h3 := refl_posSq (x-b-a)
  have h4 := refl_posSq (x-c)
  have h5 := refl_posSq (x-c-a)
  have h6 := refl_posSq (x-c-b)
  have h7 := refl_posSq (x-c-b-a)
  unfold triple second
  ring_nf at *
  linarith only [h0,h1,h2,h3,h4,h5,h6,h7]

theorem triple_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (x : ℝ) :
    0 ≤ triple a b c x := by
  have hm : Monotone (second a b) := by
    apply monotone_of_deriv_nonneg
    · exact fun y => (second_deriv a b y).differentiableAt
    intro y
    rw [(second_deriv a b y).deriv,tent_formula ha hb]
    exact mul_nonneg (by norm_num) (le_max_right _ _)
  exact sub_nonneg.mpr (hm (sub_le_self x hc))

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
#print axioms GoldbachQuadratic.tent_formula
#print axioms GoldbachQuadratic.tent_shift
#print axioms GoldbachQuadratic.posSq_deriv
#print axioms GoldbachQuadratic.shift_deriv
#print axioms GoldbachQuadratic.second_deriv
#print axioms GoldbachQuadratic.triple_deriv
#print axioms GoldbachQuadratic.triple_anti
#print axioms GoldbachQuadratic.triple_symm
#print axioms GoldbachQuadratic.triple_nonneg
