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
      apply hn.hasDerivWithinAt.congr_of_mem _ (Set.mem_Iic.mpr le_rfl)
      intro y hy
      simp [posSq,max_eq_right (Set.mem_Iic.mp hy)]
    have hr : HasDerivWithinAt posSq 0 (Set.Ici 0) 0 := by
      rw [mul_zero] at hp
      apply hp.hasDerivWithinAt.congr_of_mem _ (Set.mem_Ici.mpr le_rfl)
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

noncomputable section
namespace GoldbachQuadratic
open Finset ArithmeticFunction GoldbachParity
set_option autoImplicit false

theorem triple_form {n : ℕ} (hs : Squarefree n) (hc : degree n = 3) :
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ Real.log n = a+b+c ∧
      ∀ x, weight posSq n x = triple a b c x := by
  obtain ⟨p,m,hp,hm,hmc,rfl⟩ := peel (k:=2) hs hc
  obtain ⟨r,t,hr,_,htc,rfl⟩ := peel hm hmc
  have ht := degree_one htc
  refine ⟨Real.log t,Real.log r,Real.log p,
    Real.log_nonneg (Nat.one_le_cast.mpr ht.one_lt.le),
    Real.log_nonneg (Nat.one_le_cast.mpr hr.one_lt.le),
    Real.log_nonneg (Nat.one_le_cast.mpr hp.one_lt.le),?_,?_⟩
  · rw [Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr hp.ne_zero)
      (Nat.cast_ne_zero.mpr (mul_ne_zero hr.ne_zero ht.ne_zero)),Nat.cast_mul,
      Real.log_mul (Nat.cast_ne_zero.mpr hr.ne_zero) (Nat.cast_ne_zero.mpr ht.ne_zero)]
    ring
  intro x
  simp only [weight_peel _ hp hs,weight_peel _ hr hm,prime_weight _ ht,triple,second]

theorem three_score {n : ℕ} (hs : Squarefree n) (hc : degree n = 3) :
    0 ≤ score n := by
  obtain ⟨a,b,c,ha,hb,hc',_,h⟩ := triple_form hs hc
  unfold score
  rw [h]
  exact triple_nonneg ha hb hc' _

theorem five_shape {a b c d e x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hx : 2*x = a+b+c+d+e) :
    triple a b c x - triple a b c (x-d) -
      (triple a b c (x-e) - triple a b c (x-e-d)) ≤ 0 := by
  have h := triple_anti ha hb hc
  have h1 : x-e-d = a+b+c-x := by linarith
  have h2 : x-e = a+b+c-(x-d) := by linarith
  have h3 : x-d = a+b+c-(x-e) := by linarith
  have h4 : x ∈ Set.Ici ((a+b+c)/2) := by rw [Set.mem_Ici]; linarith
  rw [h1,triple_symm]
  rcases le_total d e with hde|hde
  · have hm : x-d ∈ Set.Ici ((a+b+c)/2) := by rw [Set.mem_Ici]; linarith
    rw [h2,triple_symm]
    linarith only [h hm h4 (sub_le_self x hd)]
  · have hm : x-e ∈ Set.Ici ((a+b+c)/2) := by rw [Set.mem_Ici]; linarith
    rw [h3,triple_symm]
    linarith only [h hm h4 (sub_le_self x he)]

theorem five_score {n : ℕ} (hs : Squarefree n) (hc : degree n = 5) :
    score n ≤ 0 := by
  obtain ⟨p,m,hp,hm,hmc,rfl⟩ := peel (k:=4) hs hc
  obtain ⟨r,t,hr,ht,htc,rfl⟩ := peel hm hmc
  obtain ⟨a,b,c,ha,hb,hc',hl,h⟩ := triple_form ht htc
  unfold score
  simp only [weight_peel _ hp hs,weight_peel _ hr hm,h]
  apply five_shape ha hb hc' (Real.log_nonneg (Nat.one_le_cast.mpr hr.one_lt.le))
    (Real.log_nonneg (Nat.one_le_cast.mpr hp.one_lt.le))
  unfold mid
  rw [Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr hp.ne_zero)
    (Nat.cast_ne_zero.mpr hm.ne_zero),Nat.cast_mul,
    Real.log_mul (Nat.cast_ne_zero.mpr hr.ne_zero) (Nat.cast_ne_zero.mpr ht.ne_zero),hl]
  ring

end GoldbachQuadratic
end

noncomputable section
namespace GoldbachQuadratic
open Finset ArithmeticFunction GoldbachParity
set_option autoImplicit false

def mass (n : ℕ) : ℝ := (mob n)^2 * score n
def low (n : ℕ) : ℝ := if degree n = 2 ∨ degree n = 3 then mass n else 0
def high (n : ℕ) : ℝ :=
  if 7 ≤ degree n ∧ ¬Even (degree n) then max (mass n) 0 else 0
def primePart (n : ℕ) : ℝ := if n.Prime then (Real.log n)^2/4 else 0

theorem mass_eq {n : ℕ} (hs : Squarefree n) : mass n = score n := by
  have hm : (mob n)^2 = 1 := by
    unfold mob
    exact_mod_cast moebius_sq_eq_one_of_squarefree hs
  rw [mass,hm,one_mul]

theorem mass_prime {n : ℕ} (hp : n.Prime) :
    mass n = (Real.log n)^2/4 := by rw [mass_eq hp.squarefree,prime_score hp]

theorem low_nonneg (n : ℕ) : 0 ≤ low n := by
  unfold low
  split
  next h =>
    by_cases hs : Squarefree n
    · rw [mass_eq hs]
      rcases h with h|h
      · obtain ⟨p,m,hp,_,hm,rfl⟩ := peel (k:=1) hs h
        have hr := degree_one hm
        rw [semi_score hp hr hs]
        exact mul_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hp.one_lt.le))
          (Real.log_nonneg (Nat.one_le_cast.mpr hr.one_lt.le))
      · exact three_score hs h
    · simp [mass,mob,moebius_eq_zero_of_not_squarefree hs]
  next => exact le_rfl

theorem high_nonneg (n : ℕ) : 0 ≤ high n := by
  unfold high
  split
  · exact le_max_right _ _
  · exact le_rfl

theorem mass_upper {n : ℕ} (hn : 2 ≤ n) :
    mass n ≤ primePart n + low n + high n := by
  have hp0 : 0 ≤ primePart n := by unfold primePart; split <;> positivity
  have hlow := low_nonneg n
  have hhigh := high_nonneg n
  by_cases hs : Squarefree n
  · by_cases hp : n.Prime
    · rw [mass_prime hp,primePart,if_pos hp]
      linarith only [hlow,hhigh]
    have h0 : degree n ≠ 0 := by
      intro h
      unfold degree at h
      rw [cardFactors_apply,List.length_eq_zero_iff] at h
      have he := Nat.prod_primeFactorsList (by omega : n ≠ 0)
      rw [h,List.prod_nil] at he
      omega
    have h1 : degree n ≠ 1 := fun h => hp (degree_one h)
    by_cases h23 : degree n = 2 ∨ degree n = 3
    · rw [low,if_pos h23]
      linarith only [hp0,hhigh]
    by_cases he : Even (degree n)
    · rw [mass_eq hs, even_zero hs he (by omega)]
      exact add_nonneg (add_nonneg hp0 hlow) hhigh
    by_cases h5 : degree n = 5
    · rw [mass_eq hs]
      exact (five_score hs h5).trans (add_nonneg (add_nonneg hp0 hlow) hhigh)
    have h4 : degree n ≠ 4 := fun h => he (by rw [h]; exact ⟨2,rfl⟩)
    have h6 : degree n ≠ 6 := fun h => he (by rw [h]; exact ⟨3,rfl⟩)
    rw [high,if_pos (And.intro (by omega : 7 ≤ degree n) he)]
    exact (le_max_left _ _).trans (le_add_of_nonneg_left (add_nonneg hp0 hlow))
  · have h : mass n = 0 := by simp [mass,mob,moebius_eq_zero_of_not_squarefree hs]
    rw [h]
    exact add_nonneg (add_nonneg hp0 hlow) hhigh

def total (P : Finset ℕ) (N : ℕ) (f : ℕ → ℝ) := ∑ p ∈ P, f (N-p)

theorem total_upper {P : Finset ℕ} {N : ℕ} (hP : ∀ p ∈ P, p+2 ≤ N) :
    total P N mass ≤ total P N primePart + total P N low + total P N high := by
  unfold total
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun p h => mass_upper (by have := hP p h; omega)

theorem quadratic_sufficient {P : Finset ℕ} {N : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p+2 ≤ N)
    (gap : total P N low + total P N high < total P N mass) :
    GoldbachCircle.Represented N := by
  have hm := total_upper (P:=P) (N:=N) fun p h => (hP p h).2
  by_contra hbad
  have hz : total P N primePart = 0 := by
    apply sum_eq_zero
    intro p hp
    obtain ⟨hprime,hle⟩ := hP p hp
    have hn : ¬ (N-p).Prime := fun h =>
      hbad ⟨p,N-p,hprime,h,Nat.add_sub_of_le (by omega)⟩
    exact if_neg hn
  linarith only [gap,hm,hz]

end GoldbachQuadratic
end

noncomputable section
namespace GoldbachQuadratic
open Finset ArithmeticFunction GoldbachParity
set_option autoImplicit false

def withFive (n : ℕ) : ℝ := if degree n = 5 then mass n else low n
def pairs (P : Finset ℕ) (N : ℕ) := P.filter fun p => (N-p).Prime

theorem withFive_le (n : ℕ) : withFive n ≤ low n := by
  unfold withFive
  split
  next h =>
    by_cases hs : Squarefree n
    · rw [mass_eq hs]
      exact (five_score hs h).trans (low_nonneg n)
    · have he : mass n = 0 := by simp [mass,mob,moebius_eq_zero_of_not_squarefree hs]
      rw [he]
      exact low_nonneg n
  next => exact le_rfl

theorem sharpened_upper {P : Finset ℕ} {N : ℕ} (hP : ∀ p ∈ P, p+2 ≤ N) :
    total P N mass ≤ total P N primePart + total P N withFive + total P N high := by
  unfold total
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have h := hP p hp
  by_cases hd : degree (N-p) = 5
  · rw [withFive,if_pos hd]
    have hp0 : 0 ≤ primePart (N-p) := by unfold primePart; split <;> positivity
    linarith only [hp0,high_nonneg (N-p)]
  · rw [withFive,if_neg hd]
    exact mass_upper (by omega)

theorem primePart_upper {P : Finset ℕ} {N : ℕ} :
    total P N primePart ≤ ((pairs P N).card : ℝ) * (Real.log N)^2 / 4 := by
  have h : total P N primePart = ∑ p ∈ pairs P N, (Real.log (↑(N-p) : ℝ))^2/4 := by
    unfold total pairs primePart
    rw [sum_filter]
  rw [h]
  calc
    _ ≤ ∑ _p ∈ pairs P N, (Real.log N)^2/4 := by
      apply sum_le_sum
      intro p hp
      have hq := (mem_filter.mp hp).2
      have hx : 0 ≤ Real.log (↑(N-p) : ℝ) :=
        Real.log_nonneg (Nat.one_le_cast.mpr hq.one_lt.le)
      have hl : Real.log (↑(N-p) : ℝ) ≤ Real.log N :=
        Real.log_le_log (Nat.cast_pos.mpr hq.pos) (Nat.cast_le.mpr (Nat.sub_le _ _))
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hl 2) (by norm_num)
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

theorem count_lower {P : Finset ℕ} {N : ℕ} (hP : ∀ p ∈ P, p+2 ≤ N) :
    4*(total P N mass - total P N withFive - total P N high) ≤
      ((pairs P N).card : ℝ) * (Real.log N)^2 := by
  linarith only [sharpened_upper hP,primePart_upper (P:=P) (N:=N)]

theorem numerical_criterion {P : Finset ℕ} {N : ℕ} {X : ℝ}
    (hP : ∀ p ∈ P, p.Prime ∧ p+2 ≤ N) (hx : 0 < X)
    (hm : 9999 * X ≤ 10000 * total P N mass)
    (ht : 10000 * total P N high ≤ 646 * X)
    (hl : 1000 * total P N withFive ≤ 935 * X) :
    GoldbachCircle.Represented N ∧
      X/1000 ≤ ((pairs P N).card : ℝ) * (Real.log N)^2 := by
  have h := fun p hp => (hP p hp).2
  have hc := count_lower (P:=P) (N:=N) h
  have hb : X/1000 ≤ ((pairs P N).card : ℝ) * (Real.log N)^2 := by
    linarith only [hc,hx,hm,ht,hl]
  refine ⟨?_,hb⟩
  have hne : (pairs P N).Nonempty := by
    by_contra hf
    rw [not_nonempty_iff_eq_empty.mp hf,card_empty,Nat.cast_zero,zero_mul] at hb
    linarith only [hx,hb]
  obtain ⟨p,hp⟩ := hne
  obtain ⟨ha,hb'⟩ := mem_filter.mp hp
  have hs := h p ha
  exact ⟨p,N-p,(hP p ha).1,hb',Nat.add_sub_of_le (by omega)⟩

theorem numerical_low {P : Finset ℕ} {N : ℕ} {X : ℝ}
    (hP : ∀ p ∈ P, p.Prime ∧ p+2 ≤ N) (hx : 0 < X)
    (hm : 9999 * X ≤ 10000 * total P N mass)
    (ht : 10000 * total P N high ≤ 646 * X)
    (hl : 1000 * total P N low ≤ 935 * X) :
    GoldbachCircle.Represented N ∧
      X/1000 ≤ ((pairs P N).card : ℝ) * (Real.log N)^2 := by
  have hh : total P N withFive ≤ total P N low :=
    sum_le_sum fun p _ => withFive_le (N-p)
  exact numerical_criterion hP hx hm ht (by linarith only [hl,hh])

end GoldbachQuadratic
end

noncomputable section
namespace GoldbachQuadratic
open Finset ArithmeticFunction GoldbachParity
set_option autoImplicit false

/-- Integer form of the prime interval (N/16, N/8]. -/
def intervalPrimes (N : ℕ) : Finset ℕ :=
  (Finset.Ioc (N/16) (N/8)).filter Nat.Prime

theorem interval_valid {N : ℕ} (hn : 4 ≤ N) :
    ∀ p ∈ intervalPrimes N, p.Prime ∧ p + 2 ≤ N := by
  intro p hp
  obtain ⟨hi,ht⟩ := mem_filter.mp hp
  have h := (Finset.mem_Ioc.mp hi).2
  exact ⟨ht,by omega⟩

/-- The last three inequalities are explicit hypotheses. -/
theorem interval_criterion {N : ℕ} {X : ℝ} (hn : 4 ≤ N) (hx : 0 < X)
    (hm : 9999 * X ≤ 10000 * total (intervalPrimes N) N mass)
    (ht : 10000 * total (intervalPrimes N) N high ≤ 546 * X)
    (hl : 1000 * total (intervalPrimes N) N withFive ≤ 945 * X) :
    GoldbachCircle.Represented N ∧
      X/1000 ≤ ((pairs (intervalPrimes N) N).card : ℝ) * (Real.log N)^2 := by
  have hP := interval_valid hn
  have hc := count_lower (P:=intervalPrimes N) (N:=N) fun p hp => (hP p hp).2
  have hb : X/1000 ≤ ((pairs (intervalPrimes N) N).card : ℝ) * (Real.log N)^2 := by
    linarith only [hc,hx,hm,ht,hl]
  refine ⟨?_,hb⟩
  have hne : (pairs (intervalPrimes N) N).Nonempty := by
    by_contra hf
    rw [not_nonempty_iff_eq_empty.mp hf,card_empty,Nat.cast_zero,zero_mul] at hb
    linarith only [hx,hb]
  obtain ⟨p,hp⟩ := hne
  obtain ⟨ha,hb'⟩ := mem_filter.mp hp
  obtain ⟨hp',hs⟩ := hP p ha
  exact ⟨p,N-p,hp',hb',Nat.add_sub_of_le (by omega)⟩

/-- A conditional reduction. Both the finite base and the large-N estimates
    are inputs. The conclusion uses ordinary natural-number primality. -/
theorem uniform_sufficient (N₀ : ℕ) (X : ℕ → ℝ)
    (base : ∀ N : ℕ, 4 ≤ N → Even N → N < N₀ → GoldbachCircle.Represented N)
    (pos : ∀ N : ℕ, 4 ≤ N → Even N → N₀ ≤ N → 0 < X N)
    (bulk : ∀ N : ℕ, 4 ≤ N → Even N → N₀ ≤ N →
      9999 * X N ≤ 10000 * total (intervalPrimes N) N mass)
    (tail : ∀ N : ℕ, 4 ≤ N → Even N → N₀ ≤ N →
      10000 * total (intervalPrimes N) N high ≤ 546 * X N)
    (middle : ∀ N : ℕ, 4 ≤ N → Even N → N₀ ≤ N →
      1000 * total (intervalPrimes N) N withFive ≤ 945 * X N) :
    ∀ N : ℕ, 4 ≤ N → Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N := by
  intro N hn he
  rcases lt_or_ge N N₀ with h|h
  · exact base N hn he h
  · exact (interval_criterion hn (pos N hn he h) (bulk N hn he h)
      (tail N hn he h) (middle N hn he h)).1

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
#print axioms GoldbachQuadratic.triple_form
#print axioms GoldbachQuadratic.three_score
#print axioms GoldbachQuadratic.five_shape
#print axioms GoldbachQuadratic.five_score
#print axioms GoldbachQuadratic.mass_eq
#print axioms GoldbachQuadratic.mass_prime
#print axioms GoldbachQuadratic.low_nonneg
#print axioms GoldbachQuadratic.high_nonneg
#print axioms GoldbachQuadratic.mass_upper
#print axioms GoldbachQuadratic.total_upper
#print axioms GoldbachQuadratic.quadratic_sufficient
#print axioms GoldbachQuadratic.withFive_le
#print axioms GoldbachQuadratic.sharpened_upper
#print axioms GoldbachQuadratic.primePart_upper
#print axioms GoldbachQuadratic.count_lower
#print axioms GoldbachQuadratic.numerical_criterion
#print axioms GoldbachQuadratic.numerical_low
#print axioms GoldbachQuadratic.interval_valid
#print axioms GoldbachQuadratic.interval_criterion
#print axioms GoldbachQuadratic.uniform_sufficient
