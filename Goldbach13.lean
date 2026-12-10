import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.NumberTheory.Harmonic.Bounds

/- Research on partial sieves for binary Goldbach. The full conjecture is open in this development. -/

-- GoldbachBridge.lean
section
namespace GoldbachAudit

/-- The unordered binary problem, written with an ordered pair of witnesses. -/
def Represented (N : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N

def StrongGoldbach : Prop :=
  ∀ N : ℕ, 4 ≤ N → Even N → Represented N

/-- Try the smaller prime and sieve the larger summand by its residue classes. -/
def SieveWitness (N p : ℕ) : Prop :=
  p.Prime ∧ 2 * p ≤ N ∧
    ∀ l : ℕ, l.Prime → l ≤ N.sqrt → ¬(p ≡ N [MOD l])

theorem represented_iff_sieve {N : ℕ} (hN : 6 ≤ N) :
    Represented N ↔ ∃ p, SieveWitness N p := by
  have complement_gt_sqrt (p : ℕ) (hp : 2 * p ≤ N) : N.sqrt < N - p := by
    apply Nat.sqrt_lt'.mpr
    have hq : 3 ≤ N - p := by omega
    have hNq : N ≤ 2 * (N - p) := by omega
    nlinarith [Nat.mul_le_mul_right (N - p) hq]
  constructor
  · rintro ⟨a,b,ha,hb,hab⟩
    have ordered (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hle : p ≤ q)
        (hsum : p + q = N) : ∃ p, SieveWitness N p := by
      have hhalf : 2 * p ≤ N := by omega
      refine ⟨p, hp, hhalf, ?_⟩
      intro l hl hroot heq
      have hd : l ∣ N - p := (Nat.modEq_iff_dvd' (by omega : p ≤ N)).mp heq
      have hc : N - p = q := by omega
      have he : l = q := (Nat.prime_dvd_prime_iff_eq hl hq).mp (hc ▸ hd)
      have := complement_gt_sqrt p hhalf
      omega
    rcases le_total a b with h | h
    · exact ordered a b ha hb h hab
    · exact ordered b a hb ha h (by omega)
  · rintro ⟨p,hp,hhalf,hsieve⟩
    have hq : 2 ≤ N - p := by omega
    have hprime : (N-p).Prime := by
      by_contra h
      let l := (N - p).minFac
      have hl : l.Prime := Nat.minFac_prime (by omega)
      have hlsq : l ^ 2 ≤ N - p := Nat.minFac_sq_le_self (by omega) h
      have hroot : l ≤ N.sqrt := Nat.le_sqrt'.mpr (le_trans hlsq (Nat.sub_le ..))
      exact hsieve l hl hroot ((Nat.modEq_iff_dvd' (by omega : p ≤ N)).mpr
        (Nat.minFac_dvd _))
    exact ⟨p, N - p, hp, hprime, by omega⟩

/-- A multiple of all primes up to B, above 2B, cannot have a prime summand ≤ B. -/
theorem factorial_multiple_excludes_small {B N : ℕ} (hm : B.factorial ∣ N)
    (hN : 2 * B < N) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hsum : p + q = N) :
    B < p := by
  by_contra! h
  have hpd : p ∣ N := (hp.dvd_factorial.mpr h).trans hm
  rw [← hsum, Nat.dvd_add_right (dvd_refl p)] at hpd
  have he : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpd
  omega

/-- The smallest available prime summand is unbounded even among numbers that actually
have a Goldbach representation. The target numbers are even and arbitrarily large. -/
theorem large_least_summand (B X : ℕ) :
    ∃ N : ℕ, X < N ∧ 4 ≤ N ∧ Even N ∧ Represented N ∧
      ∀ p q : ℕ, p.Prime → q.Prime → p + q = N → B < p ∧ B < q := by
  let M := 2 * B.factorial
  have hM : 0 < M := Nat.mul_pos (by decide) (Nat.factorial_pos _)
  letI : NeZero M := ⟨ne_of_gt hM⟩
  obtain ⟨r,hr,hrp,hrm⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := M) (a := (1 : ZMod M)) isUnit_one (2*B+X+4)
  obtain ⟨s,_,hsp,hsm⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := M) (a := (-1 : ZMod M)) isUnit_one.neg r
  have hd : M ∣ r + s := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp (by
    rw [Nat.cast_add, hrm, hsm, add_neg_cancel])
  have hdF : B.factorial ∣ r + s := (dvd_mul_left _ 2).trans hd
  have hd2 : 2 ∣ r + s := (dvd_mul_right 2 B.factorial).trans hd
  have hN : 2 * B < r + s := by omega
  refine ⟨r+s, by omega, by omega, even_iff_two_dvd.mpr hd2, ⟨r,s,hrp,hsp,rfl⟩, ?_⟩
  intro p q hp hq hsum
  exact ⟨factorial_multiple_excludes_small hdF hN hp hq hsum,
    factorial_multiple_excludes_small hdF hN hq hp (by omega)⟩





end GoldbachAudit
end

-- BlockAbel.lean
section
set_option autoImplicit false
namespace GoldbachBlockAbel
open Finset Filter Topology ArithmeticFunction.vonMangoldt

/-- A uniform upper bound on large blocks gives the same leading coefficient
in the upper bound for initial segments. -/
theorem prefix_of_blocks (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) {c : ℝ}
    (hc : 0 ≤ c) (M : ℕ) (h : ∀ X : ℕ, M ≤ X → ∑ i ∈ Icc X (2*X), f i ≤ c * X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∑ i ∈ range n, f i ≤ C + c * n := by
  let C := ∑ i ∈ range (2*M+2), f i
  refine ⟨C, sum_nonneg (fun i _ => hf i), ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n ≤ 2*M+2
    · have hs : ∑ i ∈ range n, f i ≤ C :=
        sum_le_sum_of_subset_of_nonneg (range_mono hsmall) (fun i _ _ => hf i)
      exact hs.trans (le_add_of_nonneg_right (by positivity))
    · have hk : n/2 < n := by omega
      have hi : Ico (n/2) n ⊆ Icc (n/2) (2*(n/2)) := by
        intro i hi
        rw [mem_Ico] at hi
        rw [mem_Icc]
        omega
      have hpart := (sum_le_sum_of_subset_of_nonneg hi
        (fun i _ _ => hf i)).trans (h (n/2) (by omega))
      have htwo : 2 * ((n/2 : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (show 2 * (n/2) ≤ n by omega)
      rw [← sum_range_add_sum_Ico f hk.le]
      linarith only [hpart, ih _ hk, mul_le_mul_of_nonneg_left htwo hc]

/-- The nonnegative slack in the prefix estimate pays for the decrease
of the weight. The zero index has weight zero. -/
theorem abel_prefix (f w : ℕ → ℝ) (hf : f 0 = 0)
    (hw : ∀ n, 0 ≤ w n) (hw0 : w 0 = 0) (hw1 : w 1 = 1)
    (hd : ∀ n : ℕ, w (n+2) ≤ w (n+1)) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hp : ∀ n : ℕ, ∑ i ∈ range n, f i ≤ C + c * n) (m : ℕ) :
    ∑ i ∈ range m, f i * w i ≤ C + c + c * ∑ i ∈ range m, w i := by
  have aux (n : ℕ) :
      (∑ i ∈ range (n+1), f i * w i) +
        (C + c * ((n+1 : ℕ) : ℝ) - ∑ i ∈ range (n+1), f i) * w (n+1)
        ≤ C + c + c * ∑ i ∈ range (n+1), w i := by
    induction n with
    | zero => simp [hw0, hw1, hf]
    | succ n ih =>
      have hl := mul_le_mul_of_nonneg_left (hd n) (sub_nonneg.mpr (hp (n+2)))
      simp only [Nat.succ_eq_add_one, show n + 2 = n + 1 + 1 by rfl,
        sum_range_succ, Nat.cast_add, Nat.cast_one] at ih hl ⊢
      linarith only [ih, hl]
  cases m with
  | zero => simpa using add_nonneg hC hc
  | succ n => exact (le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr (hp (n+1))) (hw (n+1)))).trans (aux n)

theorem abel_rpow (f : ℕ → ℝ) (hf : f 0 = 0)
    {C c : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hp : ∀ n : ℕ, ∑ i ∈ range n, f i ≤ C + c * n) {x : ℝ} (hx : 1 < x) (m : ℕ) :
    ∑ i ∈ range m, f i / (i : ℝ)^x ≤ C + c + c * ∑' i : ℕ, 1 / (i : ℝ)^x := by
  let w : ℕ → ℝ := fun i => 1 / (i : ℝ)^x
  have hx0 : 0 < x := by linarith
  have hw : ∀ n, 0 ≤ w n := by intro n; unfold w; positivity
  have h0 : w 0 = 0 := by simp [w, Real.zero_rpow hx0.ne']
  have h1 : w 1 = 1 := by simp [w]
  have hd (n : ℕ) : w (n+2) ≤ w (n+1) := by
    unfold w
    apply one_div_le_one_div_of_le (by positivity)
    exact Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast (show n+1 ≤ n+2 by omega)) hx0.le
  have ha := abel_prefix f w hf hw h0 h1 hd hC hc hp m
  have he := (Real.summable_one_div_nat_rpow.mpr hx).sum_le_tsum
    (range m) (fun i _ => hw i)
  simp only [w, mul_one_div] at ha
  exact ha.trans (add_le_add_left (mul_le_mul_of_nonneg_left he hc) _)

end GoldbachBlockAbel
end

-- APLogBlock.lean
section
namespace GoldbachLogBlock

open ArithmeticFunction

/-- The primes in a closed dyadic interval and a fixed residue class. -/
def blockPrimes {q : ℕ} (a : ZMod q) (X : ℕ) : Finset ℕ :=
  (Finset.Icc X (2*X)).filter (fun p => p.Prime ∧ (p : ZMod q) = a)

/-- The prime part of the weighted sum is bounded above by the maximum log weight
times the number of primes in the same block and class. -/
theorem block_log_upper {q : ℕ} [NeZero q] (a : ZMod q) (X : ℕ) :
    (∑ n ∈ Finset.Icc X (2*X), if n.Prime then vonMangoldt.residueClass a n else 0)
      ≤ ((blockPrimes a X).card : ℝ) * Real.log (2 * (X : ℝ)) := by
  calc
    _ = ∑ n ∈ blockPrimes a X, Real.log (n : ℝ) := by
      rw [blockPrimes, Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro n _
      by_cases hp : n.Prime
      · simp [hp, vonMangoldt.residueClass, Set.indicator_apply, vonMangoldt_apply_prime hp]
      · simp [hp]
    _ ≤ ∑ _n ∈ blockPrimes a X, Real.log (2 * (X : ℝ)) := by
      refine Finset.sum_le_sum ?_
      intro n hn
      obtain ⟨hi, hp, _⟩ := Finset.mem_filter.mp hn
      exact Real.log_le_log (by exact_mod_cast hp.pos)
        (by exact_mod_cast (Finset.mem_Icc.mp hi).2)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Pass from a lower bound on a dyadic log sum and a Cauchy bound to a
pointwise lower bound with an explicit constant. -/
theorem block_square_lower {c X N A G : ℝ}
    (hc : 0 < c) (hX : 0 < X) (hA : 0 ≤ A)
    (hlo : 2 * X ≤ N) (hhi : N ≤ 4 * X) (h1 : 1 ≤ X)
    (hw : c * X < A * Real.log (2 * X)) (hs : A ^ 2 ≤ (2 * X + 1) * G)
    (hG : 0 ≤ G) :
    c ^ 2 * N < 12 * G * (Real.log N) ^ 2 := by
  have hlog : c * X < A * Real.log N :=
    hw.trans_le <| mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hlo) hA
  have hsq : (c * X) ^ 2 < (A * Real.log N) ^ 2 := by
    have hpos := mul_pos hc hX
    nlinarith
  have hadd : A ^ 2 ≤ 3 * X * G :=
    hs.trans (mul_le_mul_of_nonneg_right (by linarith) hG)
  apply lt_of_mul_lt_mul_right _ hX.le
  calc
    c ^ 2 * N * X ≤ c ^ 2 * (4 * X) * X := by gcongr
    _ = 4 * (c * X) ^ 2 := by ring
    _ < 4 * (A * Real.log N) ^ 2 := by gcongr
    _ = 4 * (A ^ 2 * (Real.log N) ^ 2) := by rw [mul_pow]
    _ ≤ 4 * ((3 * X * G) * (Real.log N) ^ 2) := by gcongr
    _ = 12 * G * (Real.log N) ^ 2 * X := by ring




end GoldbachLogBlock
end

-- PrimeLogDensity.lean
section
set_option autoImplicit false
namespace GoldbachPrimeLog
open Finset Filter Topology ArithmeticFunction.vonMangoldt GoldbachBlockAbel GoldbachLogBlock

noncomputable def primeLog {q : ℕ} (a : ZMod q) (n : ℕ) : ℝ :=
  if n.Prime then residueClass a n else 0

noncomputable def higherPowerSum {q : ℕ} (a : ZMod q) : ℝ :=
  ∑' n : ℕ, (if n.Prime then 0 else residueClass a n) / (n : ℝ)

theorem series_upper {q : ℕ} [NeZero q] (a : ZMod q)
    {C c : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hp : ∀ n : ℕ, ∑ i ∈ range n, primeLog a i ≤ C + c * n)
    {x : ℝ} (hx : 1 < x) :
    ∑' n : ℕ, residueClass a n / (n : ℝ)^x ≤
      C + c + c * (∑' n : ℕ, 1 / (n : ℝ)^x) + higherPowerSum a := by
  have hsum : Summable (fun n : ℕ => residueClass a n / (n : ℝ)^x) :=
    LSeries.summable_real_of_abscissaOfAbsConv_lt <|
      (abscissaOfAbsConv_residueClass_le_one a).trans_lt <| mod_cast hx
  apply le_of_tendsto hsum.hasSum.tendsto_sum_nat
  refine Eventually.of_forall fun m => ?_
  have hf : primeLog a 0 = 0 := by simp [primeLog]
  have ha := abel_rpow (primeLog a) hf hC hc hp hx m
  have he := (summable_residueClass_non_primes_div a).sum_le_tsum (range m) (by
    intro i _
    exact div_nonneg (ite_nonneg le_rfl (residueClass_nonneg a i)) (Nat.cast_nonneg i))
  refine le_trans ?_ (add_le_add ha he)
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i.Prime
  · simp [primeLog, hi]
  · simp only [primeLog, if_neg hi, zero_div, zero_add]
    rcases i.eq_zero_or_pos with rfl | hi'
    · simp
    · refine div_le_div_of_nonneg_left (residueClass_nonneg a _) (mod_cast hi') ?_
      conv_lhs => rw [← Real.rpow_one i]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_cast) hx.le

/-- Comparison of the residues at 1 prohibits a smaller leading coefficient. -/
theorem residue_le_prefix_slope {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a)
    {C c : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hp : ∀ n : ℕ, ∑ i ∈ range n, primeLog a i ≤ C + c * n) :
    (q.totient : ℝ)⁻¹ ≤ c := by
  obtain ⟨D, hD⟩ := LSeries_residueClass_lower_bound ha
  have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht := ((hid.sub_const 1).const_mul (C+c+higherPowerSum a+D)).add
    (tendsto_sub_mul_tsum_nat_rpow.const_mul c)
  simp only [sub_self, mul_zero, zero_add, mul_one] at ht
  apply ge_of_tendsto ht
  filter_upwards [Ioc_mem_nhdsGT (show (1:ℝ) < 2 by norm_num)] with x hx
  have h := (div_le_iff₀ (sub_pos.mpr hx.1)).mp <| sub_le_iff_le_add.mp <|
    (hD hx).trans (series_upper a hC hc hp hx.1)
  linarith only [h]

/-- There are arbitrarily late dyadic blocks with the stated log mass.
No prime number theorem in progressions is postulated. -/
theorem large_prime_log_block {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a)
    {c : ℝ} (hc : 0 < c) (ht : c < (q.totient : ℝ)⁻¹) (M : ℕ) :
    ∃ X : ℕ, M ≤ X ∧ c * X < ∑ i ∈ Icc X (2*X), primeLog a i := by
  by_contra! h
  have hn : ∀ n, 0 ≤ primeLog a n :=
    fun n => ite_nonneg (residueClass_nonneg a n) le_rfl
  obtain ⟨C,hC,hp⟩ := prefix_of_blocks (primeLog a) hn hc.le M h
  exact not_le_of_gt ht (residue_le_prefix_slope ha hC hc.le hp)

theorem large_prime_block {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a)
    {c : ℝ} (hc : 0 < c) (ht : c < (q.totient : ℝ)⁻¹) (M : ℕ) :
    ∃ X : ℕ, M ≤ X ∧ c * X < ((blockPrimes a X).card : ℝ) * Real.log (2 * (X : ℝ)) := by
  obtain ⟨X,hX,h⟩ := large_prime_log_block ha hc ht M
  exact ⟨X, hX, h.trans_le (block_log_upper a X)⟩


end GoldbachPrimeLog
end

-- WindowSeries.lean
section
/-
Copyright (c) 2024 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/


/- The upper estimate below adapts Michael Stoll's lower estimate in
Mathlib/NumberTheory/LSeries/PrimesInAP.lean (Apache 2.0).
The dilation comparison is used to avoid an assumption on primes in short intervals. -/
set_option autoImplicit false
namespace GoldbachDilation
open ArithmeticFunction.vonMangoldt Complex LSeries DirichletCharacter
open scoped LSeries.notation
variable {q : ℕ} [NeZero q] {a : ZMod q}

lemma LSeries_residueClass_upper_bound (ha : IsUnit a) :
    ∃ C : ℝ, ∀ {x : ℝ} (_ : x ∈ Set.Ioc 1 2),
      ∑' n, residueClass a n / (n : ℝ) ^ x ≤ C + (q.totient : ℝ)⁻¹ / (x - 1) := by
  have H {x : ℝ} (hx : 1 < x) :
      ∑' n, residueClass a n / (n : ℝ) ^ x =
        (LFunctionResidueClassAux a x).re + (q.totient : ℝ)⁻¹ / (x - 1) := by
    refine ofReal_injective ?_
    simp only [ofReal_tsum, ofReal_div, ofReal_cpow (Nat.cast_nonneg _), ofReal_natCast,
      ofReal_add, ofReal_inv, ofReal_sub, ofReal_one]
    simp_rw [← LFunctionResidueClassAux_real ha hx,
      eqOn_LFunctionResidueClassAux ha <| Set.mem_setOf.mpr (ofReal_re x ▸ hx), sub_add_cancel,
      LSeries, term]
    refine tsum_congr fun n ↦ ?_
    split_ifs with hn
    · simp only [hn, residueClass_apply_zero, ofReal_zero, zero_div]
    · rfl
  have : ContinuousOn (fun x : ℝ ↦ (LFunctionResidueClassAux a x).re) (Set.Icc 1 2) :=
    continuous_re.continuousOn.comp (t := Set.univ) (continuousOn_LFunctionResidueClassAux a)
      (fun ⦃x⦄ a ↦ trivial) |>.comp continuous_ofReal.continuousOn fun x hx ↦ by
        simpa only [Set.mem_setOf_eq, ofReal_re] using hx.1
  obtain ⟨C, hC⟩ := bddAbove_def.mp <| IsCompact.bddAbove_image isCompact_Icc this
  replace hC {x : ℝ} (hx : x ∈ Set.Icc 1 2) : (LFunctionResidueClassAux a x).re ≤ C :=
    hC (LFunctionResidueClassAux a x).re <|
      Set.mem_image_of_mem (fun x : ℝ ↦ (LFunctionResidueClassAux a x).re) hx
  refine ⟨C, fun {x} hx ↦ ?_⟩
  rw [H hx.1]
  exact add_le_add (hC (Set.mem_Icc_of_Ioc hx)) le_rfl

noncomputable def D (a : ZMod q) (t : ℝ) :=
  ∑' n : ℕ, residueClass a n / (n : ℝ) ^ (1+t)

theorem pole_bounds (ha : IsUnit a) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → 4*t ≤ 1 →
      (q.totient : ℝ)⁻¹ / (4*t) - C ≤ D a t - 2*D a (4*t) - D a (t/2)/8 := by
  obtain ⟨C,hC⟩ := LSeries_residueClass_lower_bound ha
  obtain ⟨K,hK⟩ := LSeries_residueClass_upper_bound ha
  refine ⟨C+2*K+K/8, ?_⟩
  intro t ht ht'
  have h₁ := hC (show 1+t ∈ Set.Ioc (1:ℝ) 2 from ⟨by linarith,by linarith⟩)
  have h₂ := hK (show 1+4*t ∈ Set.Ioc (1:ℝ) 2 from ⟨by linarith,by linarith⟩)
  have h₃ := hK (show 1+t/2 ∈ Set.Ioc (1:ℝ) 2 from ⟨by linarith,by linarith⟩)
  rw [add_sub_cancel_left] at h₁ h₂ h₃
  have hid : (q.totient : ℝ)⁻¹ / (4*t) =
      (q.totient : ℝ)⁻¹ / t - 2*((q.totient : ℝ)⁻¹/(4*t)) -
        ((q.totient : ℝ)⁻¹/(t/2))/8 := by ring
  unfold D
  linarith only [h₁,h₂,h₃,hid]


end GoldbachDilation
end

-- DilationTerm.lean
section
set_option autoImplicit false
namespace GoldbachDilation
open Finset ArithmeticFunction ArithmeticFunction.vonMangoldt
variable {q : ℕ}
def pool (a : ZMod q) (Y : ℕ) : Finset ℕ :=
  (Icc Y (Y^18)).filter fun i => i.Prime ∧ (i : ZMod q)=a

theorem ratio_identity {i v t : ℝ} (hi : 0 < i) (u : ℝ) :
    v / i^(1+t) = v / i^(1+t+u) * i^u := by
  rw [Real.rpow_add hi (1+t) u]
  field_simp; ring

set_option maxHeartbeats 700000 in
theorem split_term (a : ZMod q) {Y : ℕ} (hY : 1 < Y) {t : ℝ}
    (ht : 0 < t) (he : Real.log (Y:ℝ) * (3*t) = Real.log 2) (i : ℕ) :
    residueClass a i / (i:ℝ)^(1+t) ≤
      2*(residueClass a i / (i:ℝ)^(1+4*t)) +
      (residueClass a i / (i:ℝ)^(1+t/2))/8 +
      (if i.Prime then 0 else residueClass a i) / (i:ℝ) +
      (if i ∈ pool a Y then 18*Real.log (Y:ℝ)/(Y:ℝ) else 0) := by
  have hn := residueClass_nonneg a i
  have hY' : 1 < (Y:ℝ) := by exact_mod_cast hY
  have hL := Real.log_pos hY'
  have h₁ : 0 ≤ residueClass a i / (i:ℝ)^(1+4*t) := by positivity
  have h₂ : 0 ≤ residueClass a i / (i:ℝ)^(1+t/2) := by positivity
  have h₃ : 0 ≤ (if i.Prime then 0 else residueClass a i) / (i:ℝ) :=
    div_nonneg (ite_nonneg le_rfl hn) i.cast_nonneg
  have h₄ : 0 ≤ if i ∈ pool a Y then 18*Real.log (Y:ℝ)/(Y:ℝ) else 0 :=
    ite_nonneg (by positivity) le_rfl
  rcases i.eq_zero_or_pos with rfl|hi
  · simpa using h₄
  have hi' : 0 < (i:ℝ) := by exact_mod_cast hi
  by_cases hlo : i < Y
  · have hpow : (i:ℝ)^(3*t) ≤ 2 := by
      rw [Real.rpow_def_of_pos hi']
      exact (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right
        (Real.log_le_log hi' (by exact_mod_cast hlo.le : (i:ℝ) ≤ Y))
        (show 0 ≤ 3*t by positivity)).trans he.le)).trans_eq (Real.exp_log (by norm_num))
    have h := mul_le_mul_of_nonneg_left hpow h₁
    rw [ratio_identity hi' (3*t), show 1+t+3*t = 1+4*t by ring]
    linarith only [h,h₂,h₃,h₄]
  by_cases hhi : Y^18 < i
  · have hpow : (8:ℝ) ≤ (i:ℝ)^(t/2) := by
      have hlog := Real.log_le_log (by positivity : (0:ℝ) < (Y:ℝ)^18)
        (show (Y:ℝ)^18 ≤ i by exact_mod_cast hhi.le)
      rw [Real.log_pow] at hlog
      rw [Real.rpow_def_of_pos hi', ← Real.log_le_log_iff (by norm_num) (Real.exp_pos _),
        Real.log_exp, show (8:ℝ)=2^(3:ℕ) by norm_num,Real.log_pow]
      push_cast at *
      linarith only [he,mul_le_mul_of_nonneg_right hlog (show 0 ≤ t by positivity)]
    have h := mul_le_mul_of_nonneg_left hpow (show 0 ≤ residueClass a i / (i:ℝ)^(1+t) by positivity)
    rw [ratio_identity (v:=residueClass a i) (t:=t/2) hi' (t/2),
      show 1+t/2+t/2=1+t by ring]
    linarith only [h,h₁,h₃,h₄]
  have hsimple : residueClass a i / (i:ℝ)^(1+t) ≤ residueClass a i / (i:ℝ) := by
    apply div_le_div_of_nonneg_left hn hi'
    conv_lhs => rw [← Real.rpow_one (i:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hi) (by linarith)
  by_cases hp : i.Prime
  · by_cases ha : (i:ZMod q) = a
    · have hm : i ∈ pool a Y := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hp,ha⟩
      have hlog := Real.log_le_log hi' (show (i:ℝ) ≤ (Y:ℝ)^18 by exact_mod_cast le_of_not_gt hhi)
      rw [Real.log_pow] at hlog
      norm_num at hlog
      have hv : residueClass a i = Real.log i := by
        simp [residueClass, Set.indicator_apply,ha,vonMangoldt_apply_prime hp]
      have hb : residueClass a i / (i:ℝ) ≤ 18*Real.log (Y:ℝ)/Y := by
        exact div_le_div₀ (by positivity) (hv.le.trans hlog)
          (by positivity) (by exact_mod_cast le_of_not_gt hlo)
      rw [if_pos hm]
      linarith only [h₁,h₂,h₃,hsimple,hb]
    · have hv : residueClass a i = 0 := by simp [residueClass, Set.indicator_apply,ha]
      rw [hv,zero_div]
      exact add_nonneg (add_nonneg (by simp) (by simp [hp])) h₄
  · rw [if_neg hp]
    linarith only [h₁,h₂,h₄,hsimple]


end GoldbachDilation
end

-- PoolBound.lean
section
set_option autoImplicit false
namespace GoldbachDilation
open Finset Filter ArithmeticFunction.vonMangoldt GoldbachPrimeLog
variable {q : ℕ} [NeZero q] {a : ZMod q}

omit [NeZero q] in
theorem partial_bound (a : ZMod q) {t : ℝ} (ht : 0 < t) (m : ℕ) :
    ∑ i ∈ range m, residueClass a i / (i:ℝ)^(1+t) ≤ D a t := by
  have hx : 1 < 1+t := by linarith
  have hsum : Summable (fun n : ℕ => residueClass a n / (n : ℝ)^(1+t)) :=
    LSeries.summable_real_of_abscissaOfAbsConv_lt <|
      (abscissaOfAbsConv_residueClass_le_one a).trans_lt <| mod_cast hx
  exact hsum.sum_le_tsum _ (fun i _ => div_nonneg (residueClass_nonneg a i) (by positivity))

omit [NeZero q] in
theorem dilation (a : ZMod q) {Y : ℕ} (hY : 1 < Y) {t : ℝ}
    (ht : 0 < t) (he : Real.log (Y:ℝ)*(3*t) = Real.log 2) :
    D a t - 2*D a (4*t) - D a (t/2)/8 ≤
      higherPowerSum a + (pool a Y).card * (18*Real.log (Y:ℝ)/(Y:ℝ)) := by
  have hx : 1 < 1+t := by linarith
  have hsum : Summable (fun n : ℕ => residueClass a n / (n : ℝ)^(1+t)) :=
    LSeries.summable_real_of_abscissaOfAbsConv_lt <|
      (abscissaOfAbsConv_residueClass_le_one a).trans_lt <| mod_cast hx
  rw [sub_le_iff_le_add,sub_le_iff_le_add]
  apply le_of_tendsto hsum.hasSum.tendsto_sum_nat
  refine Eventually.of_forall fun m => ?_
  have hs := sum_le_sum (s:=range m) (fun i _ => split_term a hY ht he i)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,
    ← sum_div,← sum_filter,sum_const,nsmul_eq_mul] at hs
  have hh := (summable_residueClass_non_primes_div a).sum_le_tsum (range m) (by
    intro i _
    exact div_nonneg (ite_nonneg le_rfl (residueClass_nonneg a i)) (Nat.cast_nonneg i))
  have hc := card_le_card (show ((range m).filter (fun i => i ∈ pool a Y)) ⊆ pool a Y
    from fun _ hi => (mem_filter.mp hi).2)
  have hL := Real.log_pos (show 1 < (Y:ℝ) by exact_mod_cast hY)
  have hb := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc : (_:ℝ) ≤ _)
    (show 0 ≤ 18*Real.log (Y:ℝ)/(Y:ℝ) by positivity)
  unfold higherPowerSum
  linarith only [hs,hh,hb,partial_bound a (show 0 < 4*t by positivity) m,
    partial_bound a (show 0 < t/2 by positivity) m]

noncomputable def slope (q : ℕ) : ℝ := (q.totient : ℝ)⁻¹ * 3 / (4*Real.log 2)

theorem slope_pos (q : ℕ) [NeZero q] : 0 < slope q := by
  have hp := Nat.totient_pos.mpr (NeZero.pos q)
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold slope
  positivity

theorem pool_lower (ha : IsUnit a) :
    ∃ M : ℕ, ∀ Y : ℕ, M ≤ Y → slope q * Y ≤ 36 * (pool a Y).card := by
  obtain ⟨C,hC⟩ := pole_bounds ha
  have hs := slope_pos q
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have ht : Tendsto (fun Y : ℕ => Real.log (Y:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply eventually_atTop.1
  filter_upwards [eventually_ge_atTop 2,ht.eventually (eventually_ge_atTop (2*Real.log 2)),
    ht.eventually (eventually_ge_atTop (2*(C+higherPowerSum a)/slope q))] with Y hy h₁ h₂
  have hy' : 1 < (Y:ℝ) := by exact_mod_cast (show 1 < Y by omega)
  have hL := Real.log_pos hy'
  let t := Real.log 2 / (3*Real.log Y)
  have ht' : 0 < t := by unfold t; positivity
  have ht4 : 4*t ≤ 1 := by
    unfold t
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  have he : Real.log (Y:ℝ)*(3*t) = Real.log 2 := by unfold t; field_simp; ring
  have hk := (hC t ht' ht4).trans (dilation a (by omega : 1 < Y) ht' he)
  have hid : (q.totient:ℝ)⁻¹/(4*t) = slope q * Real.log Y := by
    unfold t slope
    field_simp
  rw [hid] at hk
  have hb := (div_le_iff₀ hs).mp h₂
  have hm : slope q * Real.log Y ≤ 2 * (pool a Y).card * (18*Real.log Y/Y) := by
    linarith only [hk,hb]
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at hm
  apply le_of_mul_le_mul_right _ hL
  linarith only [hm]


end GoldbachDilation
end

-- LogPool.lean
section
/-! Keep the individual logarithmic weights before the dyadic partition. -/
set_option autoImplicit false
namespace GoldbachDilation
open Finset Filter ArithmeticFunction ArithmeticFunction.vonMangoldt GoldbachPrimeLog
variable {q : ℕ} {a : ZMod q}

noncomputable def primeWeight (i : ℕ) : ℝ := Real.log (i:ℝ) / i

theorem primeWeight_nonneg (i : ℕ) : 0 ≤ primeWeight i := by
  rcases i.eq_zero_or_pos with rfl|hi
  · simp [primeWeight]
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast hi)) (Nat.cast_nonneg _)

theorem split_term_weight (a : ZMod q) {Y : ℕ} (hY : 1 < Y) {t : ℝ}
    (ht : 0 < t) (he : Real.log (Y:ℝ) * (3*t) = Real.log 2) (i : ℕ) :
    residueClass a i / (i:ℝ)^(1+t) ≤
      2*(residueClass a i / (i:ℝ)^(1+4*t)) +
      (residueClass a i / (i:ℝ)^(1+t/2))/8 +
      (if i.Prime then 0 else residueClass a i) / (i:ℝ) +
      (if i ∈ pool a Y then primeWeight i else 0) := by
  by_cases hm : i ∈ pool a Y
  · obtain ⟨_,hp,ha⟩ := mem_filter.mp hm
    have hi : 0 < (i:ℝ) := by exact_mod_cast hp.pos
    have hn := residueClass_nonneg a i
    rw [if_pos hp,if_pos hm]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    have hv : residueClass a i = Real.log i := by
      simp [residueClass, Set.indicator_apply,ha,vonMangoldt_apply_prime hp]
    unfold primeWeight
    rw [← hv]
    apply div_le_div_of_nonneg_left hn hi
    conv_lhs => rw [← Real.rpow_one (i:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.pos) (by linarith)
  · simpa only [if_neg hm] using split_term a hY ht he i

theorem dilation_weight (a : ZMod q) {Y : ℕ} (hY : 1 < Y) {t : ℝ}
    (ht : 0 < t) (he : Real.log (Y:ℝ)*(3*t) = Real.log 2) :
    D a t - 2*D a (4*t) - D a (t/2)/8 ≤
      higherPowerSum a + ∑ i ∈ pool a Y, primeWeight i := by
  have hx : 1 < 1+t := by linarith
  have hsum : Summable (fun n : ℕ => residueClass a n / (n : ℝ)^(1+t)) :=
    LSeries.summable_real_of_abscissaOfAbsConv_lt <|
      (abscissaOfAbsConv_residueClass_le_one a).trans_lt <| mod_cast hx
  rw [sub_le_iff_le_add,sub_le_iff_le_add]
  apply le_of_tendsto hsum.hasSum.tendsto_sum_nat
  refine Eventually.of_forall fun m => ?_
  have hs := sum_le_sum (s:=range m) (fun i _ => split_term_weight a hY ht he i)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,
    ← sum_div,← sum_filter] at hs
  have hh := (summable_residueClass_non_primes_div a).sum_le_tsum (range m) (by
    intro i _
    exact div_nonneg (ite_nonneg le_rfl (residueClass_nonneg a i)) (Nat.cast_nonneg i))
  have hb := sum_le_sum_of_subset_of_nonneg
    (show ((range m).filter (fun i => i ∈ pool a Y)) ⊆ pool a Y from fun _ hi =>
      (mem_filter.mp hi).2) (fun i _ _ => primeWeight_nonneg i)
  unfold higherPowerSum
  linarith only [hs,hh,hb,partial_bound a (show 0 < 4*t by positivity) m,
    partial_bound a (show 0 < t/2 by positivity) m]

theorem weighted_pool_lower [NeZero q] (ha : IsUnit a) :
    ∃ M : ℕ, ∀ Y : ℕ, M ≤ Y →
      slope q * Real.log Y ≤ 2 * ∑ i ∈ pool a Y, primeWeight i := by
  obtain ⟨C,hC⟩ := pole_bounds ha
  have hs := slope_pos q
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have ht : Tendsto (fun Y : ℕ => Real.log (Y:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply eventually_atTop.1
  filter_upwards [eventually_ge_atTop 2,ht.eventually (eventually_ge_atTop (2*Real.log 2)),
    ht.eventually (eventually_ge_atTop (2*(C+higherPowerSum a)/slope q))] with Y hy h₁ h₂
  have hy' : 1 < (Y:ℝ) := by exact_mod_cast (show 1 < Y by omega)
  have hL := Real.log_pos hy'
  let t := Real.log 2 / (3*Real.log Y)
  have ht' : 0 < t := by unfold t; positivity
  have ht4 : 4*t ≤ 1 := by
    unfold t
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  have he : Real.log (Y:ℝ)*(3*t) = Real.log 2 := by unfold t; field_simp; ring
  have hk := (hC t ht' ht4).trans (dilation_weight a (by omega : 1 < Y) ht' he)
  have hid : (q.totient:ℝ)⁻¹/(4*t) = slope q * Real.log Y := by
    unfold t slope
    field_simp
  rw [hid] at hk
  have hb := (div_le_iff₀ hs).mp h₂
  linarith only [hk,hb]


end GoldbachDilation
end

-- BetaMoment.lean
section
/-! Elementary beta moments for the real pole of a Dirichlet series. -/
set_option autoImplicit false
namespace GoldbachDilation
open Finset ArithmeticFunction.vonMangoldt GoldbachPrimeLog

noncomputable def betaCoeff (j : ℕ) : ℕ → ℝ
  | 0 => 1 / (j:ℝ)
  | k+1 => betaCoeff j k * (k+1) / ((j:ℝ)+k+1)

theorem betaCoeff_pos {j : ℕ} (hj : 0 < j) (k : ℕ) : 0 < betaCoeff j k := by
  induction k with
  | zero => rw [betaCoeff]; positivity
  | succ k ih => rw [betaCoeff]; positivity

theorem betaCoeff_shift {j : ℕ} (hj : 0 < j) (k : ℕ) :
    betaCoeff (j+1) k = betaCoeff j k * j / ((j:ℝ)+k+1) := by
  induction k with
  | zero =>
    rw [betaCoeff,betaCoeff]
    push_cast
    field_simp
  | succ k ih =>
    rw [betaCoeff,betaCoeff,ih]
    push_cast
    rw [show (j:ℝ)+1+k+1=j+(k+1)+1 by ring]
    field_simp; ring

theorem betaCoeff_sub {j : ℕ} (hj : 0 < j) (k : ℕ) :
    betaCoeff j k - betaCoeff (j+1) k = betaCoeff j (k+1) := by
  rw [betaCoeff_shift hj, betaCoeff]
  field_simp
  ring

theorem betaCoeff_ratio (k : ℕ) :
    betaCoeff (k+2) (k+1) = betaCoeff (k+1) k * ((k:ℝ)+1) / (4*(k:ℝ)+6) := by
  rw [betaCoeff,betaCoeff_shift (Nat.succ_pos k)]
  push_cast
  field_simp
  ring

theorem positive_beta_gap {A : ℝ} (ha : A < 1/4) :
    ∃ k : ℕ, 0 < betaCoeff (k+2) (k+1) - A * betaCoeff (k+1) k := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((1:ℝ) / (1/4 - A))
  have h := (div_lt_iff₀ (by linarith : 0 < 1/4 - A)).mp hk
  refine ⟨k,?_⟩
  rw [betaCoeff_ratio,sub_pos,lt_div_iff₀ (by positivity)]
  have hh : A * (4*(k:ℝ)+6) < (k:ℝ)+1 := by linarith
  linarith only [mul_lt_mul_of_pos_right hh (betaCoeff_pos (Nat.succ_pos k) k)]

noncomputable def damping (t : ℝ) (n : ℕ) : ℝ := ((n:ℝ)^t)⁻¹

noncomputable def betaTerm {m : ℕ} (a : ZMod m) (j k : ℕ) (t : ℝ) (n : ℕ) : ℝ :=
  residueClass a n / (n:ℝ) * (damping t n)^j * (1 - damping t n)^k

noncomputable def betaSeries {m : ℕ} (a : ZMod m) (j k : ℕ) (t : ℝ) : ℝ :=
  ∑' n, betaTerm a j k t n

theorem betaTerm_zero {m : ℕ} (a : ZMod m) (j : ℕ) (t : ℝ) :
    betaTerm a j 0 t = fun n : ℕ => residueClass a n / (n:ℝ)^(1+(j:ℝ)*t) := by
  funext n
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [betaTerm]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold betaTerm damping
  rw [pow_zero,mul_one,mul_comm (j:ℝ),Real.rpow_add hn',Real.rpow_one,
    Real.rpow_mul_natCast hn'.le,inv_pow]
  rw [div_mul_eq_div_div, div_eq_mul_inv (_ / _)]

theorem betaTerm_next {m : ℕ} (a : ZMod m) (j k : ℕ) (t : ℝ) (n : ℕ) :
    betaTerm a j (k+1) t n = betaTerm a j k t n - betaTerm a (j+1) k t n := by
  simp only [betaTerm, pow_succ]
  ring

theorem beta_summable {m : ℕ} (a : ZMod m) {t : ℝ} (ht : 0 < t) (k : ℕ)
    (j : ℕ) (hj : 0 < j) : Summable (betaTerm a j k t) := by
  induction k generalizing j with
  | zero =>
    have hx : 1 < 1+(j:ℝ)*t := lt_add_of_pos_right _ (by positivity)
    rw [betaTerm_zero]
    exact LSeries.summable_real_of_abscissaOfAbsConv_lt <|
      (abscissaOfAbsConv_residueClass_le_one a).trans_lt <| mod_cast hx
  | succ k ih =>
    exact ((ih j hj).sub (ih (j+1) (Nat.succ_pos _))).congr
      (fun n => (betaTerm_next a j k t n).symm)

theorem beta_pole {m : ℕ} [NeZero m] {a : ZMod m} (ha : IsUnit a)
    (k j : ℕ) (hj : 0 < j) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → ((j:ℝ)+k)*t ≤ 1 →
      |betaSeries a j k t - (m.totient:ℝ)⁻¹ * betaCoeff j k / t| ≤ C := by
  induction k generalizing j with
  | zero =>
    obtain ⟨C,hC⟩ := LSeries_residueClass_lower_bound ha
    obtain ⟨K,hK⟩ := LSeries_residueClass_upper_bound ha
    refine ⟨max C K,?_⟩
    intro t ht hu
    rw [Nat.cast_zero,add_zero] at hu
    have hx : 1+(j:ℝ)*t ∈ Set.Ioc (1:ℝ) 2 := ⟨lt_add_of_pos_right _ (by positivity),by linarith⟩
    have hl := hC hx
    have hr := hK hx
    rw [add_sub_cancel_left] at hl hr
    rw [betaSeries,betaTerm_zero,betaCoeff,abs_le,mul_one_div,← div_mul_eq_div_div]
    constructor
    · linarith only [hl,le_max_left C K]
    · linarith only [hr,le_max_right C K]
  | succ k ih =>
    obtain ⟨C,hC⟩ := ih j hj
    obtain ⟨K,hK⟩ := ih (j+1) (Nat.succ_pos j)
    refine ⟨C+K,?_⟩
    intro t ht hu
    push_cast at hu
    have hl := abs_le.mp (hC t ht (by linarith))
    have hr := abs_le.mp (hK t ht (by push_cast; linarith))
    have he : betaSeries a j (k+1) t = betaSeries a j k t - betaSeries a (j+1) k t := by
      unfold betaSeries
      simp_rw [betaTerm_next a j k t]
      exact (beta_summable a ht k j hj).tsum_sub (beta_summable a ht k _ (Nat.succ_pos j))
    rw [he, ← betaCoeff_sub hj, mul_sub, sub_div, abs_le]
    constructor <;> linarith only [hl.1,hl.2,hr.1,hr.2]


end GoldbachDilation
end

-- BetaWindow.lean
section
/-! Fix a multiplicative window by choosing the damping rate.
The parameter A is strictly less than the maximum of z(1-z). -/
set_option autoImplicit false
namespace GoldbachDilation
open Filter

theorem beta_interval {θ u : ℝ} (ht : 0 < θ) (hu : θ < u) :
    ∃ B A : ℝ, 0 < B ∧ 0 ≤ A ∧ A < 1/4 ∧
      ∀ z : ℝ, A < z*(1-z) → Real.exp (-(u*B)) < z ∧ z < Real.exp (-(θ*B)) := by
  let B := Real.log 2 / ((θ+u)/2)
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hd : 0 < (θ+u)/2 := by linarith
  have hp : 0 < B := by unfold B; positivity
  have he : (θ+u)/2 * B = Real.log 2 := by unfold B; rw [mul_comm,div_mul_cancel₀ _ hd.ne']
  have hmid : Real.exp (-(Real.log 2)) = 1/2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num),one_div]
  let H := Real.exp (-(θ*B))
  let L := Real.exp (-(u*B))
  have hh : 1/2 < H := by
    rw [← hmid]
    exact Real.exp_lt_exp.mpr (by linarith only [he,mul_lt_mul_of_pos_right hu hp])
  have hlow : L < 1/2 := by
    rw [← hmid]
    exact Real.exp_lt_exp.mpr (by linarith only [he,mul_lt_mul_of_pos_right hu hp])
  have hL : L*(1-L) < 1/4 := by nlinarith only [sq_pos_of_pos (sub_pos.mpr hlow)]
  have hH : H*(1-H) < 1/4 := by nlinarith only [sq_pos_of_pos (sub_pos.mpr hh)]
  have hln : 0 ≤ L := (Real.exp_pos _).le
  refine ⟨B,max (L*(1-L)) (H*(1-H)),hp,
    le_trans (mul_nonneg hln (by linarith)) (le_max_left _ _),max_lt hL hH,?_⟩
  intro z hz
  obtain ⟨hz₁,hz₂⟩ := max_lt_iff.mp hz
  change L < z ∧ z < H
  constructor
  · by_contra! h
    have hk := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1-L-z by linarith)
    nlinarith only [hz₁,hk]
  · by_contra! h
    have hk := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ H+z-1 by linarith)
    nlinarith only [hz₂,hk]

theorem damp_exp {n : ℕ} (hn : 0 < n) (t : ℝ) :
    damping t n = Real.exp (-(Real.log n*t)) := by
  unfold damping
  rw [Real.rpow_def_of_pos (by exact_mod_cast hn : (0:ℝ) < n), Real.exp_neg]

theorem beta_window {θ : ℝ} (ht : 0 < θ) (hu : θ < 1/2) :
    ∃ B A : ℝ, 0 < B ∧ 0 ≤ A ∧ A < 1/4 ∧ ∃ M : ℕ, ∀ X : ℕ, M ≤ X →
      ∀ n : ℕ, 0 < n → A < damping (B/Real.log X) n * (1-damping (B/Real.log X) n) →
        (X:ℝ)^θ ≤ n ∧ 2*(16*n)^2 ≤ X := by
  let u := (θ+1/2)/2
  have hθ : θ < u := by unfold u; linarith
  have hr : 0 < 1-u*2 := by unfold u; linarith
  obtain ⟨B,A,hB,hA,ha,hc⟩ := beta_interval ht hθ
  refine ⟨B,A,hB,hA,ha,?_⟩
  have hh : Tendsto (fun X : ℕ => (X:ℝ)^(1-u*2)) atTop atTop :=
    (tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop
  apply eventually_atTop.1
  filter_upwards [hh.eventually (eventually_ge_atTop 512),eventually_ge_atTop 2] with X hx hX
  have hx' : 1 < (X:ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hx₀ : 0 < (X:ℝ) := by linarith
  have hl := Real.log_pos hx'
  intro n hn hz
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨h₁,h₂⟩ := hc _ hz
  rw [damp_exp hn,Real.exp_lt_exp,neg_lt_neg_iff,← mul_div_assoc,div_lt_iff₀ hl] at h₁
  rw [damp_exp hn,Real.exp_lt_exp,neg_lt_neg_iff,← mul_div_assoc,lt_div_iff₀ hl] at h₂
  have hp : (n:ℝ) ≤ (X:ℝ)^u := by
    rw [← Real.log_le_log_iff hn' (by positivity),Real.log_rpow hx₀]
    apply le_of_mul_le_mul_right _ hB
    linarith only [h₁]
  constructor
  · rw [← Real.log_le_log_iff (by positivity) hn',Real.log_rpow hx₀]
    apply le_of_mul_le_mul_right _ hB
    linarith only [h₂]
  have h : 2*(16*(n:ℝ))^2 ≤ X := by
    calc
      _ = 512*(n:ℝ)^2 := by ring
      _ ≤ (X:ℝ)^(1-u*2)*((X:ℝ)^u)^2 := by gcongr
      _ = X := by
        rw [← Real.rpow_mul_natCast hx₀.le, ← Real.rpow_add hx₀]
        norm_num
  exact_mod_cast h


end GoldbachDilation
end

-- BetaMass.lean
section
set_option autoImplicit false
namespace GoldbachDilation
open Finset Filter ArithmeticFunction ArithmeticFunction.vonMangoldt GoldbachPrimeLog
variable {m : ℕ} {a : ZMod m}

theorem damp_mem {t : ℝ} (ht : 0 < t) (n : ℕ) :
    0 ≤ damping t n ∧ damping t n ≤ 1 := by
  rcases n.eq_zero_or_pos with rfl|hn
  · simp [damping,Real.zero_rpow ht.ne']
  have h : 1 ≤ (n:ℝ)^t := Real.one_le_rpow (by exact_mod_cast hn) ht.le
  exact ⟨by unfold damping; positivity,inv_le_one_of_one_le₀ h⟩

theorem beta_bound {t : ℝ} (ht : 0 < t) (a : ZMod m) (j k n : ℕ) :
    0 ≤ betaTerm a j k t n ∧ betaTerm a j k t n ≤ residueClass a n / (n:ℝ) := by
  have hn := residueClass_nonneg a n
  obtain ⟨hl,hr⟩ := damp_mem ht n
  unfold betaTerm
  have hf : 0 ≤ 1 - damping t n := by linarith
  have hx : 1 - damping t n ≤ 1 := by linarith
  constructor
  · positivity
  · refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hf hx)).trans ?_
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hl hr)

theorem beta_bound_diff {t A : ℝ} {T : Finset ℕ} (ht : 0 < t) (ha : 0 ≤ A)
    (hw : ∀ n : ℕ, 0 < n → n.Prime → (n:ZMod m)=a →
      A < damping t n * (1 - damping t n) → n ∈ T) (j k n : ℕ) :
    betaTerm a (j+1) (k+1) t n - A*betaTerm a j k t n ≤
      (if n.Prime then 0 else residueClass a n) / (n:ℝ) +
      (if n ∈ T then primeWeight n else 0) := by
  have hn := residueClass_nonneg a n
  have hz := (beta_bound ht a j k n).1
  have hi := sub_le_self (betaTerm a (j+1) (k+1) t n) (mul_nonneg ha hz)
  have h₀ := hi.trans (beta_bound ht a (j+1) (k+1) n).2
  have hg : 0 ≤ if n ∈ T then primeWeight n else 0 := ite_nonneg (primeWeight_nonneg n) le_rfl
  by_cases hp : n.Prime
  · rw [if_pos hp,zero_div,zero_add]
    by_cases hb : (n:ZMod m)=a
    · by_cases hr : A < damping t n * (1 - damping t n)
      · have hv : residueClass a n = Real.log n := by
          simp [residueClass, Set.indicator_apply,hb,vonMangoldt_apply_prime hp]
        rw [if_pos (hw n hp.pos hp hb hr),primeWeight,← hv]
        exact h₀
      · have hf : betaTerm a (j+1) (k+1) t n =
            betaTerm a j k t n * (damping t n * (1 - damping t n)) := by
          simp only [betaTerm,pow_succ]
          ring
        rw [hf]
        linarith only [mul_le_mul_of_nonneg_left (le_of_not_gt hr) hz,hg]
    · have hv : residueClass a n = 0 := by simp [residueClass,Set.indicator_apply,hb]
      rw [hv,zero_div] at h₀
      exact h₀.trans hg
  · rw [if_neg hp]
    exact h₀.trans (le_add_of_nonneg_right hg)

theorem beta_series_upper {t A : ℝ} {T : Finset ℕ} (ht : 0 < t) (ha : 0 ≤ A)
    (hw : ∀ n : ℕ, 0 < n → n.Prime → (n:ZMod m)=a →
      A < damping t n * (1 - damping t n) → n ∈ T) (k : ℕ) :
    betaSeries a (k+2) (k+1) t - A*betaSeries a (k+1) k t ≤
      higherPowerSum a + ∑ i ∈ T, primeWeight i := by
  have h₁ := (beta_summable a ht (k+1) _ (Nat.succ_pos (k+1))).hasSum.tendsto_sum_nat
  have h₂ := (beta_summable a ht k _ (Nat.succ_pos k)).hasSum.tendsto_sum_nat
  apply le_of_tendsto (h₁.sub (h₂.const_mul A))
  refine Eventually.of_forall fun r => ?_
  have hh := (summable_residueClass_non_primes_div a).sum_le_tsum (range r) (by
    intro i _
    exact div_nonneg (ite_nonneg le_rfl (residueClass_nonneg a i)) (Nat.cast_nonneg i))
  have hb := sum_le_sum_of_subset_of_nonneg
    (show ((range r).filter (fun i => i ∈ T)) ⊆ T from fun _ hi =>
      (mem_filter.mp hi).2) (fun i _ _ => primeWeight_nonneg i)
  have hs := sum_le_sum (s:=range r) (fun i _ => beta_bound_diff ht ha hw (k+1) k i)
  rw [sum_sub_distrib,← mul_sum,sum_add_distrib,← sum_filter] at hs
  exact hs.trans (add_le_add hh hb)


end GoldbachDilation
end

-- DyadicPools.lean
section
/-! Extract a log-dense block whose lower endpoint is between Y and Y^18.
The starting scale is uniform in the invertible classes of a fixed modulus. -/
set_option autoImplicit false
namespace GoldbachDilation
open Finset GoldbachLogBlock
variable {m : ℕ} {a : ZMod m}

theorem block_harmonic_le {D : ℕ} (hd : 1 ≤ D) {c : ℝ}
    (hc : ((blockPrimes a D).card:ℝ) * Real.log (2*(D:ℝ)) ≤ c*D) :
    ∑ i ∈ blockPrimes a D, primeWeight i ≤ c := by
  have hd' : 0 < (D:ℝ) := by exact_mod_cast hd
  have hl : 0 ≤ Real.log (2*(D:ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*D by omega))
  calc
    _ ≤ ∑ _i ∈ blockPrimes a D, Real.log (2*(D:ℝ)) / D := by
      refine sum_le_sum ?_
      intro i hi
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hi).1
      have hi' : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by omega)
      exact div_le_div₀ hl (Real.log_le_log hi' (by exact_mod_cast h₂))
        hd' (by exact_mod_cast h₁)
    _ ≤ c := by rw [sum_const,nsmul_eq_mul,← mul_div_assoc]; exact (div_le_iff₀ hd').mpr hc

theorem weighted_pool_cut {Y : ℕ} (hy : 1 < Y) {c : ℝ}
    (hc : ∀ D : ℕ, Y ≤ D → D ≤ Y^18 →
      ((blockPrimes a D).card:ℝ) * Real.log (2*(D:ℝ)) ≤ c*D)
    (j : ℕ) (hj : j ≤ Nat.log 2 (Y^17) + 1) :
    ∑ i ∈ (pool a Y).filter (fun i => i < 2^j*Y), primeWeight i ≤ j*c := by
  induction j with
  | zero =>
    have he : (pool a Y).filter (fun i => i < 2^0*Y) = ∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro i hi
      obtain ⟨hi,hlt⟩ := mem_filter.mp hi
      rw [pow_zero,one_mul] at hlt
      exact (not_lt_of_ge (mem_Icc.mp (mem_filter.mp hi).1).1) hlt
    rw [he]
    simp
  | succ j ih =>
    let D := 2^j*Y
    let S := (pool a Y).filter (fun i => i < 2^(j+1)*Y)
    have hd : Y ≤ D := Nat.le_mul_of_pos_left Y (by positivity)
    have hD : D ≤ Y^18 := by
      have hk : 2^j ≤ Y^17 := Nat.pow_le_of_le_log (by positivity) (by omega)
      exact (Nat.mul_le_mul_right Y hk).trans_eq (pow_succ Y 17).symm
    have hsub : S.filter (fun i => i < D) ⊆ (pool a Y).filter (fun i => i < 2^j*Y) := by
      intro i hi
      obtain ⟨hi,hit⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1,hit⟩
    have ht : S.filter (fun i => ¬ i < D) ⊆ blockPrimes a D := by
      intro i hi
      obtain ⟨hi,hit⟩ := mem_filter.mp hi
      obtain ⟨hi,hi'⟩ := mem_filter.mp hi
      have he : 2^(j+1)*Y = 2*D := by unfold D; ring
      rw [he] at hi'
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨le_of_not_gt hit,hi'.le⟩,(mem_filter.mp hi).2⟩
    have h₁ := (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => primeWeight_nonneg i)).trans
      (ih (by omega))
    have h₂ := (sum_le_sum_of_subset_of_nonneg ht (fun i _ _ => primeWeight_nonneg i)).trans
      (block_harmonic_le (by omega) (hc D hd hD))
    have h := add_le_add h₁ h₂
    rw [sum_filter_add_sum_filter_not] at h
    rw [Nat.cast_succ,add_mul,one_mul]
    exact h

theorem weighted_pool_upper {Y : ℕ} (hy : 1 < Y) {c : ℝ} (hc' : 0 ≤ c)
    (hc : ∀ D : ℕ, Y ≤ D → D ≤ Y^18 →
      ((blockPrimes a D).card:ℝ) * Real.log (2*(D:ℝ)) ≤ c*D) :
    (∑ i ∈ pool a Y, primeWeight i) * Real.log 2 ≤ 18 * Real.log Y * c := by
  let n := Nat.log 2 (Y^17)
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hY : 0 < Y := by omega
  have hull : Y^18 < 2^(n+1)*Y := by
    have ht : Y^17 < 2^(n+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
    exact (pow_succ Y 17).trans_lt (Nat.mul_lt_mul_of_pos_right ht hY)
  have hcut := weighted_pool_cut hy hc (n+1) le_rfl
  rw [filter_true_of_mem (fun i (hi : i ∈ pool a Y) => lt_of_le_of_lt (mem_Icc.mp (mem_filter.mp hi).1).2 hull)]
    at hcut
  have hb : 2^n ≤ Y^17 := Nat.pow_log_le_self _ (by positivity)
  have hl := Real.log_le_log (by positivity : (0:ℝ)<2^n)
    (by exact_mod_cast hb : (2:ℝ)^n ≤ (Y:ℝ)^17)
  rw [Real.log_pow,Real.log_pow] at hl
  have hu := Real.log_le_log (by norm_num : (0:ℝ) < 2) (by exact_mod_cast (show 2 ≤ Y by omega) : (2:ℝ) ≤ Y)
  norm_num at hl
  rw [Nat.cast_succ] at hcut
  linarith only [mul_le_mul_of_nonneg_right hcut h₂.le,mul_le_mul_of_nonneg_right hl hc',
    mul_le_mul_of_nonneg_right hu hc']

theorem dyadic_pools (m : ℕ) [NeZero m] :
    ∃ c : ℝ, 0 < c ∧ ∃ M : ℕ, ∀ Y : ℕ, M ≤ Y → ∀ a : ZMod m, IsUnit a →
      ∃ D : ℕ, Y ≤ D ∧ D ≤ Y^18 ∧
        c*D < ((blockPrimes a D).card:ℝ) * Real.log (2*(D:ℝ)) := by
  have hu : ∀ a : ZMod m, ∃ L : ℕ, ∀ Y : ℕ, L ≤ Y → IsUnit a →
      slope m * Real.log Y ≤ 2 * ∑ i ∈ pool a Y, primeWeight i := by
    intro a
    by_cases h : IsUnit a
    · obtain ⟨L,hL⟩ := weighted_pool_lower h
      exact ⟨L,fun Y hY _ => hL Y hY⟩
    · exact ⟨0,fun _ _ ht => False.elim (h ht)⟩
  choose L hL using hu
  have hs := slope_pos m
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  let c := slope m * Real.log 2 / 72
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,univ.sup L + 2,?_⟩
  intro Y hy a ha
  have hY : 1 < Y := by omega
  have h₁ := hL a Y ((le_sup (f:=L) (mem_univ a)).trans (by omega)) ha
  by_contra! hf
  have h := weighted_pool_upper hY hc.le hf
  have hl := Real.log_pos (by exact_mod_cast hY : (1:ℝ)<Y)
  unfold c at h
  linarith only [mul_le_mul_of_nonneg_right h₁ h₂.le,h,mul_pos (mul_pos hs hl) h₂]


end GoldbachDilation
end

-- FlexibleSlice.lean
section
set_option autoImplicit false
namespace GoldbachDilation
open Finset GoldbachLogBlock
variable {m : ℕ} {a : ZMod m}

noncomputable def slice (a : ZMod m) (θ : ℝ) (X : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 X).filter (fun n => n.Prime ∧ (n:ZMod m) = a ∧
    (X:ℝ)^θ ≤ n ∧ 2*(16*n)^2 ≤ X)

theorem mem_slice {θ : ℝ} {X n : ℕ} :
    n ∈ slice a θ X ↔ n.Prime ∧ (n:ZMod m) = a ∧
      (X:ℝ)^θ ≤ n ∧ 2*(16*n)^2 ≤ X := by
  classical
  unfold slice
  rw [mem_filter,and_iff_right_of_imp]
  rintro ⟨hp,_,_,hu⟩
  exact mem_Icc.mpr ⟨hp.pos,by nlinarith⟩

theorem slice_cut {X : ℕ} {θ c : ℝ} (hx : 1 < X) (_ht : 0 < θ) (hc : 0 ≤ c)
    (hf : ∀ D : ℕ, (X:ℝ)^θ ≤ D → 2*(16*D)^2 ≤ X →
      ((blockPrimes a D).card:ℝ) * Real.log (2*(D:ℝ)) ≤ c*D) (j : ℕ) :
    ∑ i ∈ (slice a θ X).filter (fun i => i < 2^j * ⌈(X:ℝ)^θ⌉₊), primeWeight i ≤ j*c := by
  let Y := ⌈(X:ℝ)^θ⌉₊
  have hy : 1 ≤ Y := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos
    (by exact_mod_cast (show 0 < X by omega)) _)
  have hxy : (X:ℝ)^θ ≤ Y := Nat.le_ceil _
  induction j with
  | zero =>
    have he : (slice a θ X).filter (fun i => i < 2^0 * ⌈(X:ℝ)^θ⌉₊) = ∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro i hi
      obtain ⟨hi,hlt⟩ := mem_filter.mp hi
      rw [pow_zero,one_mul] at hlt
      exact (not_lt_of_ge (Nat.ceil_le.mpr (mem_slice.mp hi).2.2.1)) hlt
    rw [he]
    simp
  | succ j ih =>
    let D := 2^j*Y
    let S := (slice a θ X).filter (fun i => i < 2^(j+1)*Y)
    have hd : Y ≤ D := Nat.le_mul_of_pos_left Y (by positivity)
    have hsub : S.filter (fun i => i < D) ⊆ (slice a θ X).filter (fun i => i < 2^j*Y) := by
      intro i hi
      obtain ⟨hi,hit⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1,hit⟩
    have ht : S.filter (fun i => ¬ i < D) ⊆ blockPrimes a D := by
      intro i hi
      obtain ⟨hi,hit⟩ := mem_filter.mp hi
      obtain ⟨hi,hi'⟩ := mem_filter.mp hi
      have he : 2^(j+1)*Y = 2*D := by unfold D; ring
      rw [he] at hi'
      obtain ⟨hp,ha,_⟩ := mem_slice.mp hi
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨le_of_not_gt hit,hi'.le⟩,hp,ha⟩
    have h₁ := (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => primeWeight_nonneg i)).trans ih
    have h₂ : ∑ i ∈ S.filter (fun i => ¬ i < D), primeWeight i ≤ c := by
      rcases (S.filter (fun i => ¬ i < D)).eq_empty_or_nonempty with h|⟨i,hi⟩
      · rw [h,sum_empty]; exact hc
      obtain ⟨hi,hit⟩ := mem_filter.mp hi
      have hu := (mem_slice.mp (mem_filter.mp hi).1).2.2.2
      have hd' : 2*(16*D)^2 ≤ X := by
        exact le_trans (by have := le_of_not_gt hit; gcongr) hu
      have hb := hf D (hxy.trans (by exact_mod_cast hd)) hd'
      exact (sum_le_sum_of_subset_of_nonneg ht (fun i _ _ => primeWeight_nonneg i)).trans
        (block_harmonic_le (by omega) hb)
    have h := add_le_add h₁ h₂
    rw [sum_filter_add_sum_filter_not] at h
    rw [Nat.cast_succ,add_mul,one_mul]
    exact h

theorem slice_low_density {X : ℕ} {θ c : ℝ} (hx : 1 < X) (ht : 0 < θ) (hc : 0 ≤ c)
    (hf : ∀ D : ℕ, (X:ℝ)^θ ≤ D → 2*(16*D)^2 ≤ X →
      ((blockPrimes a D).card:ℝ) * Real.log (2*(D:ℝ)) ≤ c*D) :
    (∑ i ∈ slice a θ X, primeWeight i) * Real.log 2 ≤ 2 * Real.log X * c := by
  let j := Nat.log 2 X
  have hy : 1 ≤ ⌈(X:ℝ)^θ⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hull : X < 2^(j+1) * ⌈(X:ℝ)^θ⌉₊ :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) X).trans_le (Nat.le_mul_of_pos_right _ hy)
  have hcut := slice_cut hx ht hc hf (j+1)
  rw [filter_true_of_mem (fun i (hi : i ∈ slice a θ X) =>
    lt_of_le_of_lt (mem_Icc.mp (mem_filter.mp hi).1).2 hull)] at hcut
  have hb : 2^j ≤ X := Nat.pow_log_le_self _ (by omega)
  have hl := Real.log_le_log (by positivity : (0:ℝ)<2^j)
    (by exact_mod_cast hb : (2:ℝ)^j ≤ X)
  rw [Real.log_pow] at hl
  have hu := Real.log_le_log (by norm_num : (0:ℝ)<2)
    (by exact_mod_cast (show 2 ≤ X by omega) : (2:ℝ) ≤ X)
  rw [Nat.cast_succ] at hcut
  have h₂ := Real.log_pos (by norm_num : (1:ℝ)<2)
  linarith only [mul_le_mul_of_nonneg_right hcut h₂.le,mul_le_mul_of_nonneg_right hl hc,
    mul_le_mul_of_nonneg_right hu hc]


end GoldbachDilation
end

-- BetaDensity.lean
section
set_option autoImplicit false
namespace GoldbachDilation
open Finset Filter GoldbachPrimeLog
variable {m : ℕ} [NeZero m] {a : ZMod m}

noncomputable def betaSlope (m k : ℕ) (A B : ℝ) : ℝ :=
  (m.totient:ℝ)⁻¹ * (betaCoeff (k+2) (k+1) - A*betaCoeff (k+1) k) / B

theorem betaSlope_pos {k : ℕ} {A B : ℝ} (hB : 0 < B)
    (hk : 0 < betaCoeff (k+2) (k+1) - A * betaCoeff (k+1) k) :
    0 < betaSlope m k A B := by
  have hp := Nat.totient_pos.mpr (NeZero.pos m)
  unfold betaSlope
  exact div_pos (mul_pos (by positivity) hk) hB

set_option maxHeartbeats 500000 in
theorem beta_lower {k M : ℕ} {θ A B : ℝ} (ha : IsUnit a) (hA : 0 ≤ A)
    (hB : 0 < B) (hk : 0 < betaCoeff (k+2) (k+1) - A * betaCoeff (k+1) k)
    (hw : ∀ X : ℕ, M ≤ X → ∀ n : ℕ, 0 < n →
      A < damping (B/Real.log X) n * (1-damping (B/Real.log X) n) →
      (X:ℝ)^θ ≤ n ∧ 2*(16*n)^2 ≤ X) :
    ∃ L : ℕ, ∀ X : ℕ, L ≤ X →
      betaSlope m k A B * Real.log X ≤ 2 * ∑ n ∈ slice a θ X, primeWeight n := by
  obtain ⟨C,hC⟩ := beta_pole ha (k+1) (k+2) (by omega)
  obtain ⟨K,hK⟩ := beta_pole ha k (k+1) (by omega)
  have hs := betaSlope_pos (m:=m) hB hk
  have hl : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply eventually_atTop.1
  filter_upwards [eventually_ge_atTop (M+2),
    hl.eventually (eventually_ge_atTop ((2*(k:ℝ)+3)*B)),
    hl.eventually (eventually_ge_atTop (2*(C+A*K+higherPowerSum a)/betaSlope m k A B))]
    with X hX h₁ h₂
  have hx : 1 < (X:ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hL := Real.log_pos hx
  let t := B / Real.log X
  have ht : 0 < t := div_pos hB hL
  have hu : (2*(k:ℝ)+3)*t ≤ 1 := by
    unfold t
    rw [← mul_div_assoc,div_le_iff₀ hL,one_mul]
    exact h₁
  have hlb := (abs_le.mp (hC t ht (by push_cast; linarith only [hu]))).1
  have hub := (abs_le.mp (hK t ht (by push_cast; linarith only [hu,ht]))).2
  have hu' := beta_series_upper (T:=slice a θ X) (a:=a) ht hA
    (fun n hn hp hn' hz => mem_slice.mpr ⟨hp,hn',hw X (by omega) n hn hz⟩) k
  have hid : betaSlope m k A B * Real.log X =
      (m.totient:ℝ)⁻¹ * betaCoeff (k+2) (k+1) / t -
        A * ((m.totient:ℝ)⁻¹ * betaCoeff (k+1) k / t) := by
    unfold t betaSlope
    rw [div_div_eq_mul_div,div_div_eq_mul_div]
    ring
  have hb := (div_le_iff₀ hs).mp h₂
  linarith only [hid,hb,hlb,mul_le_mul_of_nonneg_left hub hA,hu']


end GoldbachDilation
end

-- FlexiblePool.lean
section
/-! For each strictly subcritical exponent, find an adequately populated block
in every reduced class of a fixed modulus. -/
set_option autoImplicit false
namespace GoldbachDilation
open Finset GoldbachLogBlock

theorem flexible_pool (m : ℕ) [NeZero m] {θ : ℝ} (ht : 0 < θ) (hu : θ < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∃ M : ℕ, ∀ X : ℕ, M ≤ X → ∀ a : ZMod m, IsUnit a →
      ∃ D : ℕ, (X:ℝ)^θ ≤ D ∧ 2*(16*D)^2 ≤ X ∧
        c*D < ((blockPrimes a D).card:ℝ) * Real.log (2*(D:ℝ)) := by
  obtain ⟨B,A,hB,hA,ha,M,hw⟩ := beta_window ht hu
  obtain ⟨k,hk⟩ := positive_beta_gap ha
  have h₁ : ∀ a : ZMod m, ∃ L : ℕ, ∀ X : ℕ, L ≤ X → IsUnit a →
      betaSlope m k A B * Real.log X ≤ 2 * ∑ n ∈ slice a θ X, primeWeight n := by
    intro a
    by_cases hi : IsUnit a
    · obtain ⟨L,hL⟩ := beta_lower hi hA hB hk hw
      exact ⟨L,fun X hX _ => hL X hX⟩
    · exact ⟨0,fun _ _ hn => False.elim (hi hn)⟩
  choose L hL using h₁
  have hs := betaSlope_pos (m:=m) hB hk
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  let c := betaSlope m k A B * Real.log 2 / 8
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,univ.sup L + 2,?_⟩
  intro X hx a hi
  have hX : 1 < X := by omega
  have h₃ := hL a X ((le_sup (f:=L) (mem_univ a)).trans (by omega)) hi
  by_contra! hf
  have h := slice_low_density hX ht hc.le hf
  have hl := Real.log_pos (by exact_mod_cast hX : (1:ℝ)<X)
  unfold c at h
  linarith only [mul_le_mul_of_nonneg_right h₃ h₂.le,h,mul_pos (mul_pos hs hl) h₂]


end GoldbachDilation
end

-- SavingsThreshold.lean
section
set_option autoImplicit false
namespace GoldbachBands
open Filter

noncomputable def saving (α : ℝ) (X : ℕ) := ⌊(2*(X:ℝ))^α⌋₊

theorem saving_works {α δ : ℝ} (hα : 0 ≤ α) (ha : α < 1/4) (hd : 0 < δ) :
    ∃ M : ℕ, ∀ X : ℕ, M ≤ X →
      (saving α X+3)^2 ≤ X ∧
        24*((saving α X:ℝ)+1)^2 * Real.log (2*(X:ℝ)) ≤ δ * Real.sqrt X := by
  have he := (isLittleO_log_rpow_rpow_atTop 1
    (show (0:ℝ) < 1/2-2*α by linarith)).def (show 0 < δ / 192 by positivity)
  obtain ⟨y,hy⟩ := eventually_atTop.mp he
  obtain ⟨m,hm⟩ := exists_nat_gt y
  refine ⟨m+1024,fun X hx => ?_⟩
  let Y : ℝ := 2*(X:ℝ)
  have hx' : (1024:ℝ) ≤ X := by exact_mod_cast (show 1024 ≤ X by omega)
  have hY : 1 ≤ Y := by unfold Y; linarith
  have hp : 0 < Y := by linarith
  have hYp := Real.rpow_nonneg hp.le
  have hv : 1 ≤ Y^α := Real.one_le_rpow hY hα
  have hf : (saving α X:ℝ) ≤ Y^α := Nat.floor_le (hYp α)
  have hs : Real.sqrt Y ≤ 2*Real.sqrt X := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    unfold Y
    linarith
  constructor
  · have hh : ((saving α X:ℝ)+3)^2 ≤ (4*Y^α)^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hf,hv]) _
    have hu : (Y^α)^2 ≤ Real.sqrt Y := by
      rw [← Real.rpow_mul_natCast hp.le,Real.sqrt_eq_rpow]
      apply Real.rpow_le_rpow_of_exponent_le hY
      norm_num
      linarith
    have hl : 32 ≤ Real.sqrt X := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      norm_num
      omega
    rw [mul_pow] at hh
    have ht : ((saving α X:ℝ)+3)^2 ≤ (X:ℝ) := by
      nlinarith only [hh,hu,hs,mul_le_mul_of_nonneg_right hl (Real.sqrt_nonneg X),
        Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) X)]
    exact_mod_cast ht
  · have hmy : (m:ℝ) ≤ Y := by
      unfold Y
      exact_mod_cast (show m ≤ 2*X by omega)
    have hlog := hy Y (hm.le.trans hmy)
    have hl := Real.log_nonneg hY
    simp only [Real.norm_eq_abs, Real.rpow_one,abs_of_nonneg hl,
      abs_of_nonneg (hYp _)] at hlog
    have hpow : (Y^α)^2 * Y^(1/2-2*α) = Real.sqrt Y := by
      rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp,Real.sqrt_eq_rpow]
      congr 1
      norm_num
      ring
    have hh := pow_le_pow_left₀ (show 0 ≤ (saving α X:ℝ)+1 by positivity)
      (show (saving α X:ℝ)+1 ≤ 2*Y^α by linarith only [hf,hv]) 2
    change 24*((saving α X:ℝ)+1)^2 * Real.log Y ≤ _
    calc
      _ ≤ 24*(2*Y^α)^2 * (δ/192*Y^(1/2-2*α)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hh (by norm_num)) hlog hl (by positivity)
      _ = δ/2 * ((Y^α)^2 * Y^(1/2-2*α)) := by ring
      _ ≤ _ := by rw [hpow]; linarith only [mul_le_mul_of_nonneg_left hs hd.le]


end GoldbachBands
end

-- QuantBertrand.lean
section
/-! Keep the large-prime factors in the central binomial coefficient.
The elementary upper bound then gives a lower count in every large block. -/
set_option autoImplicit false
namespace GoldbachWindow
open Finset

def topPrimes (n : ℕ) := (Ioc n (2*n)).filter Nat.Prime

theorem top_spec {n : ℕ} {p : ℕ} (hp : p ∈ topPrimes n) :
    n ≤ p ∧ p ≤ 2*n ∧ p.Prime :=
  ⟨(mem_Ioc.mp (mem_filter.mp hp).1).1.le,(mem_Ioc.mp (mem_filter.mp hp).1).2,
    (mem_filter.mp hp).2⟩

theorem binary_bound {n : ℕ} (hn : 3 ≤ n) :
    n.centralBinom ≤ (2*n)^(2*n).sqrt * (4^(2*n/3) * (2*n)^(topPrimes n).card) := by
  let P := (range (2*n+1)).filter Nat.Prime
  let L := P.filter fun p => p ≤ (2*n).sqrt
  let U := P.filter fun p => p ≤ 2*n/3
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime := (mem_filter.mp hp).2
  have hL : L.card ≤ (2*n).sqrt := by
    have hl : L ⊆ Icc 1 (2*n).sqrt := fun p hp =>
      mem_Icc.mpr ⟨(hP p (mem_filter.mp hp).1).one_lt.le,(mem_filter.mp hp).2⟩
    exact (card_le_card hl).trans (by simp)
  have hU : ∏ p ∈ U, p ≤ 4^(2*n/3) := by
    have hu : U = (range (2*n/3+1)).filter Nat.Prime := by
      ext p
      simp only [U,P,mem_filter,mem_range]
      by_cases h : Nat.Prime p <;> simp only [h, and_true,and_false,false_and]
      omega
    rw [hu]
    exact primorial_le_4_pow _
  have ht : P.filter (fun p => n < p) = topPrimes n := by
    ext p
    simp only [P,topPrimes,mem_filter,mem_range,mem_Ioc]
    by_cases h : Nat.Prime p <;> simp only [h,and_true,and_false,false_and]
    omega
  have hb (p : ℕ) (hp : p ∈ P) :
      p^n.centralBinom.factorization p ≤
        (if p ≤ (2*n).sqrt then 2*n else 1) *
        ((if p ≤ 2*n/3 then p else 1) * (if n < p then 2*n else 1)) := by
    have hl : 1 ≤ p := (hP p hp).one_lt.le
    have h₁ : p^n.centralBinom.factorization p ≤ 2*n :=
      Nat.pow_factorization_choose_le (by omega)
    have h₂ : 1 ≤ if p ≤ 2*n/3 then p else 1 := by split <;> omega
    by_cases hc : p ≤ (2*n).sqrt
    · rw [if_pos hc]
      refine h₁.trans (le_mul_of_one_le_right (Nat.zero_le _) ?_)
      exact one_le_mul_of_one_le_of_one_le h₂ (by split <;> omega)
    rw [if_neg hc,one_mul]
    by_cases hb : n < p
    · rw [if_pos hb]
      exact h₁.trans (le_mul_of_one_le_left (Nat.zero_le _) h₂)
    rw [if_neg hb,mul_one]
    split
    · have he : n.centralBinom.factorization p ≤ 1 :=
        Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp hc))
      exact (Nat.pow_le_pow_right hl he).trans_eq (pow_one _)
    · rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn
        (le_of_not_gt hb) (by omega), pow_zero]
  have hs := prod_le_prod (fun _ _ => Nat.zero_le _) hb
  rw [prod_mul_distrib,prod_mul_distrib,← prod_filter,← prod_filter,← prod_filter,
    ht,prod_const,prod_const] at hs
  have he : ∏ p ∈ P, p ^ n.centralBinom.factorization p = n.centralBinom := by
    apply Eq.trans _ (Nat.prod_pow_factorization_centralBinom n)
    apply prod_filter_of_ne
    intro p _ h
    exact of_not_not (fun hnp : ¬Nat.Prime p => h (by rw [Nat.factorization_eq_zero_of_non_prime _ hnp,pow_zero]))
  rw [he] at hs
  exact hs.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hL)
    (Nat.mul_le_mul_right _ hU))


theorem log_four : 5/4 ≤ Real.log 4 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < ((8:ℝ)/7)⁻¹)
  rw [Real.log_inv] at h
  have hl := Real.log_le_log (by norm_num : (0:ℝ)<(8/7:ℝ)^10) (by norm_num : (8/7:ℝ)^10 ≤ 4)
  rw [Real.log_pow] at hl
  norm_num at h hl
  linarith only [h,hl]

theorem dyadic_lower {n : ℕ} (hn : 4 ≤ n) (hl : 192 * Real.log (2*(n:ℝ)) ≤ Real.sqrt n) :
    1/3 * (n:ℝ) < ((topPrimes n).card:ℝ) * Real.log (2*(n:ℝ)) := by
  have h₁ := (Nat.four_pow_lt_mul_centralBinom n hn).trans_le
    (Nat.mul_le_mul_left _ (binary_bound (show 3 ≤ n by omega)))
  have h₂ : (4:ℝ)^n < (n:ℝ)*((2*n:ℝ)^(2*n).sqrt *
      (4^(2*n/3) * (2*n:ℝ)^(topPrimes n).card)) := by exact_mod_cast h₁
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₀ : (0:ℝ) < n := lt_of_lt_of_le one_pos hn'
  have ht := Real.log_lt_log (by positivity) h₂
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow] at ht
  have hlo : 0 ≤ Real.log (2*(n:ℝ)) := Real.log_nonneg (by linarith)
  have hlog : Real.log n ≤ Real.log (2*(n:ℝ)) := Real.log_le_log hn₀ (by linarith)
  have hs : 1 ≤ Real.sqrt n := (Real.le_sqrt (by norm_num) hn₀.le).mpr (by simpa using hn')
  have hu : (((2*n:ℕ).sqrt:ℕ):ℝ) ≤ 2 * Real.sqrt n := by
    apply le_trans Real.nat_sqrt_le_real_sqrt
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow,Real.sq_sqrt hn₀.le]
    push_cast
    exact ⟨by positivity,by linarith⟩
  have hd : 3 * ((2*n/3:ℕ):ℝ) ≤ 2*(n:ℝ) := by
    exact_mod_cast (show 3*(2*n/3) ≤ 2*n by omega)
  linarith only [mul_le_mul_of_nonneg_right hd (show 0 ≤ Real.log 4 by linarith [log_four]),
    mul_le_mul_of_nonneg_left log_four hn₀.le,ht,hlog,
    mul_le_mul_of_nonneg_right hs hlo,mul_le_mul_of_nonneg_right hu hlo,
    mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg n),Real.sq_sqrt hn₀.le,hn₀]

theorem dyadic_count : ∃ M : ℕ, ∀ n : ℕ, M ≤ n →
    4 ≤ n ∧ 192*Real.log (2*(n:ℝ)) ≤ Real.sqrt n ∧
    1/3 * (n:ℝ) < ((topPrimes n).card:ℝ) * Real.log (2*(n:ℝ)) := by
  obtain ⟨m,hm⟩ := GoldbachBands.saving_works (α:=0) le_rfl (by norm_num)
    (show (0:ℝ)<1/2 by norm_num)
  refine ⟨m+4,fun n hn => ?_⟩
  have hl := (hm n (by omega)).2
  norm_num [GoldbachBands.saving] at hl
  have hl' : 192 * Real.log (2*(n:ℝ)) ≤ Real.sqrt n := by linarith
  exact ⟨by omega,hl',dyadic_lower (by omega) hl'⟩


end GoldbachWindow
end

-- SaturatedDivisorEnvelope.lean
section
namespace GoldbachSaturatedEnvelope
open Finset
def Rough (R n : ℕ) : Prop := ∀ d ∈ Icc 2 R, ¬ d ∣ n

instance (R n : ℕ) : Decidable (Rough R n) := by
  unfold Rough
  infer_instance

theorem rough_iff (R n : ℕ) :
    Rough R n ↔ ∀ d, 2 ≤ d → d ≤ R → ¬ d ∣ n := by
  simp only [Rough, mem_Icc, and_imp]


end GoldbachSaturatedEnvelope
end

-- FixedClass.lean
section
/-! For a fixed target N, a class is chosen before the small prime p.
Every admissible finite family of targets can share one such class. -/
set_option autoImplicit false
namespace GoldbachSieve
open Finset GoldbachAudit GoldbachSaturatedEnvelope

def ResidueRoom (H : Finset ℕ) (r : ℕ) : Prop :=
  ∃ u : ZMod r, IsUnit u ∧ ∀ N ∈ H, u ≠ (N:ZMod r)

theorem class_glue (H S : Finset ℕ) (hs : ∀ r ∈ S, Nat.Prime r)
    (ha : ∀ r ∈ S, ResidueRoom H r) :
    ∃ a : ZMod (∏ r ∈ S, r), IsUnit a ∧ ∀ p : ℕ, (p:ZMod (∏ r ∈ S, r))=a →
      ∀ N ∈ H, ∀ r ∈ S, (p:ZMod r) ≠ (N:ZMod r) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,isUnit_one,by simp⟩
  | @insert t S ht ih =>
    have hs' : ∀ r ∈ S, Nat.Prime r := fun r hr => hs r (mem_insert_of_mem hr)
    have htp := hs t (mem_insert_self _ _)
    obtain ⟨b,hb,hb'⟩ := ih hs' (fun r hr => ha r (mem_insert_of_mem hr))
    obtain ⟨u,hu,hu'⟩ := ha t (mem_insert_self _ _)
    have hc : t.Coprime (∏ r ∈ S, r) := Nat.coprime_prod_right_iff.mpr fun r hr =>
      (Nat.coprime_primes htp (hs' r hr)).mpr (by intro he; exact ht (he.symm ▸ hr))
    let e := ZMod.chineseRemainder hc
    have hbu : IsUnit (u,b) := Prod.isUnit_iff.mpr ⟨hu,hb⟩
    rw [prod_insert ht]
    refine ⟨e.symm (u,b),hbu.map e.symm,?_⟩
    intro p hp N hN r hr
    have he := congrArg e hp
    rw [map_natCast,RingEquiv.apply_symm_apply] at he
    rcases mem_insert.mp hr with rfl|hr
    · have hp' : (p:ZMod r) = u := congrArg Prod.fst he
      rw [hp']
      exact hu' N hN
    · exact hb' p (congrArg Prod.snd he) N hN r hr

theorem family_class (B : ℕ) : ∃ m : ℕ, ∃ _ : NeZero m, ∀ H : Finset ℕ,
    (∀ r : ℕ, r.Prime → r ≤ B → ResidueRoom H r) →
      ∃ a : ZMod m, IsUnit a ∧ ∀ N ∈ H, ∀ p : ℕ, p ≤ N → (p:ZMod m)=a → Rough B (N-p) := by
  let S := (Icc 2 B).filter Nat.Prime
  have hs : ∀ r ∈ S, Nat.Prime r := fun _ h => (mem_filter.mp h).2
  have hpos : 0 < ∏ r ∈ S, r := prod_pos (fun r hr => (hs r hr).pos)
  refine ⟨∏ r ∈ S,r,⟨hpos.ne'⟩,?_⟩
  intro H hH
  obtain ⟨a,ha,ha'⟩ := class_glue H S hs (fun r hr =>
    hH r (hs r hr) (mem_Icc.mp (mem_filter.mp hr).1).2)
  refine ⟨a,ha,?_⟩
  intro N hN p hle hp d hd hdiv
  obtain ⟨hl,hu⟩ := mem_Icc.mp hd
  have hprime := Nat.minFac_prime (show d ≠ 1 by omega)
  have hin : d.minFac ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨hprime.two_le,
    (Nat.minFac_le_of_dvd hl (dvd_refl d)).trans hu⟩,hprime⟩
  apply ha' p hp N hN _ hin
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    ((Nat.modEq_iff_dvd' hle).mpr ((Nat.minFac_dvd d).trans hdiv))

theorem singleton_room {N r : ℕ} (he : Even N) (hp : r.Prime) : ResidueRoom {N} r := by
  by_cases h : N%r=1
  · have hr : 2 < r := by
      have := hp.two_le
      by_contra! hh
      rw [show r=2 by omega] at h
      have := Nat.even_iff.mp he
      omega
    letI : Fact r.Prime := ⟨hp⟩
    have hne : ((2:ℕ):ZMod r) ≠ ((0:ℕ):ZMod r) := by
      rw [Ne,ZMod.natCast_eq_natCast_iff',Nat.zero_mod,Nat.mod_eq_of_lt hr]
      decide
    refine ⟨((2:ℕ):ZMod r),isUnit_iff_ne_zero.mpr (by simpa using hne),?_⟩
    intro n hn
    obtain rfl := mem_singleton.mp hn
    rw [Ne,ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hr,h]
    decide
  · refine ⟨(1:ZMod r),isUnit_one,?_⟩
    intro n hn
    obtain rfl := mem_singleton.mp hn
    rw [← Nat.cast_one,Ne,ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hp.one_lt]
    exact Ne.symm h

theorem fixed_class (B : ℕ) : ∃ m : ℕ, ∃ _ : NeZero m, ∀ N : ℕ, Even N →
    ∃ a : ZMod m, IsUnit a ∧ ∀ p : ℕ, p ≤ N → (p:ZMod m)=a → Rough B (N-p) := by
  obtain ⟨m,hm,h⟩ := family_class B
  refine ⟨m,hm,?_⟩
  intro N he
  obtain ⟨a,ha,ha'⟩ := h {N} (fun _ hp _ => singleton_room he hp)
  exact ⟨a,ha,ha' N (mem_singleton_self _)⟩

theorem rough_witness {N B p : ℕ} (hp : p.Prime) (hN : p+2 ≤ N) (hr : Rough B (N-p))
    (hf : ¬ Represented N) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ B < ℓ ∧ ℓ^2 ≤ N-p ∧ p % ℓ = N % ℓ := by
  have hnp : ¬ (N-p).Prime := fun h => hf ⟨p,N-p,hp,h,by omega⟩
  have hl := Nat.minFac_prime (show N-p ≠ 1 by omega)
  have hd := Nat.minFac_dvd (N-p)
  exact ⟨_,hl,lt_of_not_ge (fun h => (rough_iff _ _).mp hr _ hl.two_le h hd),
    Nat.minFac_sq_le_self (by omega) hnp,(Nat.modEq_iff_dvd' (by omega : p ≤ N)).mpr hd⟩




end GoldbachSieve
end

-- BlockSupply.lean
section
set_option autoImplicit false
namespace GoldbachSieve
open Finset GoldbachWindow GoldbachLogBlock GoldbachSaturatedEnvelope Filter

/-- Uniform in the (finite) choice of unit class, for each fixed modulus. -/
def Supply (θ : ℝ) : Prop := ∀ m : ℕ, ∀ [NeZero m],
    ∃ c : ℝ, 0 < c ∧ ∃ M : ℕ, ∀ X : ℕ, M ≤ X → ∀ a : ZMod m, IsUnit a →
      ∃ D : ℕ, (X:ℝ)^θ ≤ D ∧ 2*(16*D)^2 ≤ X ∧
        c*D < ((blockPrimes a D).card:ℝ) * Real.log (2*(D:ℝ))

theorem all_supply {θ : ℝ} (ht : 0 < θ) (hu : θ < 1/2) :
    Supply θ := fun m _ => GoldbachDilation.flexible_pool m ht hu

def Bands (α β : ℝ) : Prop := ∀ m : ℕ, ∀ [NeZero m],
    ∃ c : ℝ, 0 < c ∧ ∃ M : ℕ, ∀ X : ℕ, M ≤ X → ∀ a : ZMod m, IsUnit a →
      ∃ D : ℕ, (X:ℝ)^α ≤ D ∧ 16*(D:ℝ) ≤ (X:ℝ)^β ∧
        c*D < ((blockPrimes a D).card:ℝ) * Real.log (2*(D:ℝ))

theorem later {θ : ℝ} (ht : 0 < θ) (L : ℕ) :
    ∃ M : ℕ, ∀ X D : ℕ, M ≤ X → (X:ℝ)^θ ≤ D → L ≤ D := by
  have h : Tendsto (fun X : ℕ => (X:ℝ)^θ) atTop atTop :=
    (tendsto_rpow_atTop ht).comp tendsto_natCast_atTop_atTop
  obtain ⟨M,hM⟩ := eventually_atTop.mp (h.eventually (eventually_ge_atTop (L:ℝ)))
  exact ⟨M,fun X D hx hd => by exact_mod_cast ((hM X hx).trans hd)⟩

theorem small_shift {X D : ℕ} (hd : 2*(16*D)^2 ≤ X) :
    4*D ≤ X ∧ ∀ p q : ℕ, X ≤ p → q ≤ 2*D → 8*q ≤ (p/2).sqrt := by
  constructor
  · nlinarith [Nat.zero_le D]
  intro p q hp hq
  apply Nat.le_sqrt'.mpr
  exact (Nat.pow_le_pow_left (by omega : 8*q ≤ 16*D) 2).trans (by omega)

theorem log_compare {X D : ℕ} {θ : ℝ} (ht : 0 < θ)
    (hx : 2 ≤ X) (hd : (X:ℝ)^θ ≤ D) :
    Real.log (2*(X:ℝ)) ≤ (2/θ)*Real.log (2*(D:ℝ)) := by
  have hx' : (2:ℝ) ≤ X := by exact_mod_cast hx
  have hp : (0:ℝ) < (X:ℝ)^θ := by positivity
  have h := Real.log_le_log hp (hd.trans (by linarith : (D:ℝ) ≤ 2*D))
  rw [Real.log_rpow (by positivity)] at h
  have hk := Real.log_le_log (by positivity : (0:ℝ)<2*X)
    (by nlinarith : 2*(X:ℝ) ≤ (X:ℝ)^2)
  rw [Real.log_pow] at hk
  norm_num at hk
  rw [div_mul_eq_mul_div,le_div_iff₀ ht]
  linarith only [h,mul_le_mul_of_nonneg_right hk ht.le]


end GoldbachSieve
end

-- BandPool.lean
section
set_option autoImplicit false
namespace GoldbachDilation
open Finset Filter GoldbachLogBlock

/-- Rescale the square-root window. Rounding upward at exponent α+β preserves
the lower bound at α, while the slack β-α absorbs the rounding error. -/
theorem band_pool (m : ℕ) [NeZero m] {α β : ℝ} (ha : 0 < α) (hb : α < β) :
    ∃ c : ℝ, 0 < c ∧ ∃ M : ℕ, ∀ X : ℕ, M ≤ X → ∀ a : ZMod m, IsUnit a →
      ∃ D : ℕ, (X:ℝ)^α ≤ D ∧ 16*(D:ℝ) ≤ (X:ℝ)^β ∧
        c*D < ((blockPrimes a D).card:ℝ) * Real.log (2*(D:ℝ)) := by
  have hp : 0 < α+β := by linarith
  have hθ : 0 < α/(α+β) := div_pos ha hp
  have hθ' : α/(α+β) < 1/2 := (div_lt_iff₀ hp).mpr (by linarith)
  obtain ⟨c,hc,L,hL⟩ := flexible_pool m hθ hθ'
  have hu : Tendsto (fun X : ℕ => (X:ℝ)^(α+β)) atTop atTop :=
    (tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop
  have hv : Tendsto (fun X : ℕ => (X:ℝ)^(β-α)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hb)).comp tendsto_natCast_atTop_atTop
  refine ⟨c,hc,?_⟩
  apply eventually_atTop.1
  filter_upwards [eventually_ge_atTop 1,hu.eventually (eventually_ge_atTop (L:ℝ)),
    hv.eventually (eventually_ge_atTop 2)] with X hx h₁ h₂
  intro a hunit
  let Z := ⌈(X:ℝ)^(α+β)⌉₊
  have hX : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have hX' : 0 < (X:ℝ) := by positivity
  have hZ : (X:ℝ)^(α+β) ≤ Z := Nat.le_ceil _
  have hz : L ≤ Z := by exact_mod_cast h₁.trans hZ
  obtain ⟨D,hl,hr,hd⟩ := hL Z hz a hunit
  refine ⟨D,?_,?_,hd⟩
  · have hpow := Real.rpow_le_rpow (by positivity) hZ hθ.le
    rw [← Real.rpow_mul hX'.le, mul_comm (α+β),div_mul_cancel₀ _ hp.ne'] at hpow
    exact hpow.trans hl
  · have hq : (16*(D:ℝ))^2 ≤ (Z:ℝ) :=
      by exact_mod_cast (show (16*D)^2 ≤ Z by omega)
    have hcut : (Z:ℝ) < (X:ℝ)^(α+β)+1 := Nat.ceil_lt_add_one (by positivity)
    have hm : (Z:ℝ) ≤ ((X:ℝ)^β)^2 := by
      calc
        _ ≤ (X:ℝ)^(α+β)*2 := by linarith only [hcut,Real.one_le_rpow hX hp.le]
        _ ≤ (X:ℝ)^(α+β)*(X:ℝ)^(β-α) := mul_le_mul_of_nonneg_left h₂ (by positivity)
        _ = _ := by
          rw [← Real.rpow_add hX', ← Real.rpow_mul_natCast hX'.le]
          congr 1
          push_cast
          ring
    exact le_of_sq_le_sq (hq.trans hm) (by positivity)


end GoldbachDilation
end

-- OffsetNegligible.lean
section
namespace GoldbachDivGrowth
open Filter
theorem absorb_log {L : ℕ} (hL : 0 < L) {γ β C ε : ℝ}
    (hg : γ < β * L) (hc : 0 < C) (he : 0 < ε) :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N → ∀ a : ℕ, (a:ℝ)^L ≤ C * (N:ℝ)^γ →
      (a:ℝ) * (Real.log N)^2 ≤ ε * (N:ℝ)^β := by
  obtain ⟨y,hy⟩ := eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop ((2*L:ℕ):ℝ) (sub_pos.mpr hg)).def
      (show 0 < ε^L/C by positivity))
  obtain ⟨m,hm⟩ := exists_nat_gt y
  refine ⟨m+1,fun N hn a ha => ?_⟩
  have h₁ : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have h₀ : 0 < (N:ℝ) := by linarith
  have hl := hy (N:ℝ) (hm.le.trans (by exact_mod_cast (show m ≤ N by omega)))
  have lp : 0 ≤ Real.log N := Real.log_nonneg h₁
  rw [Real.rpow_natCast,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity),pow_mul] at hl
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hL.ne').mp
  rw [mul_pow,mul_pow,← Real.rpow_mul_natCast h₀.le]
  apply (mul_le_mul ha hl (by positivity) (by positivity)).trans_eq
  calc
    _ = ε^L * ((N:ℝ)^γ * (N:ℝ)^(β*L-γ)) := by field_simp; ring
    _ = ε^L * (N:ℝ)^(β*L) := by rw [← Real.rpow_add h₀,show γ + (β*L-γ) = β*L by ring]


end GoldbachDivGrowth
end

-- PowerWindows.lean
section
set_option autoImplicit false
namespace GoldbachSieve
open Finset GoldbachLogBlock GoldbachSaturatedEnvelope Filter

theorem all_bands {α β : ℝ} (ha : 0 < α) (hb : α < β) : Bands α β :=
  fun m _ => GoldbachDilation.band_pool m ha hb

theorem grows {α γ c : ℝ} (h : α < γ) (hc : 0 < c) :
    ∃ L : ℕ, ∀ X D K : ℕ, L ≤ X → D ≤ X → (X:ℝ)^γ ≤ D →
      c*D < (K:ℝ)*Real.log (2*(X:ℝ))^2 → (X:ℝ)^α < K := by
  obtain ⟨L,hL⟩ := GoldbachDivGrowth.absorb_log (L:=1) (by decide)
    (γ:=α) (β:=γ) (C:=1) (ε:=c/4) (by simpa using h) (by norm_num) (by positivity)
  refine ⟨L+2,?_⟩
  intro X D K hx _ hd hk
  by_contra! hle
  have h₁ := hL X (by omega) K (by simpa using hle)
  have hx' : (2:ℝ) ≤ X := by exact_mod_cast (show 2 ≤ X by omega)
  have hlog := Real.log_le_log (show 0 < 2*(X:ℝ) by positivity)
    (show 2*(X:ℝ) ≤ (X:ℝ)^2 by nlinarith)
  rw [Real.log_pow] at hlog
  norm_num at hlog
  have hs := pow_le_pow_left₀
    (Real.log_nonneg (show 1 ≤ 2*(X:ℝ) by linarith)) hlog 2
  linarith only [hk,h₁,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) K),
    mul_le_mul_of_nonneg_left hd hc.le]

theorem inside {X D : ℕ} {β : ℝ} (hx : 2 ≤ X) (hb : β ≤ 1)
    (hu : 16*(D:ℝ) ≤ (X:ℝ)^β) : 16*D ≤ X := by
  have h := Real.rpow_le_rpow_of_exponent_le
    (show 1 ≤ (X:ℝ) by exact_mod_cast (show 1 ≤ X by omega)) hb
  rw [Real.rpow_one] at h
  exact_mod_cast hu.trans h

theorem short_enough {β : ℝ} (hb : β < 1/2) :
    ∃ L : ℕ, ∀ X D : ℕ, L ≤ X → 16*(D:ℝ) ≤ (X:ℝ)^β → 2*(16*D)^2 ≤ X := by
  have ht : Tendsto (fun X : ℕ => (X:ℝ)^(1-β*2)) atTop atTop :=
    (tendsto_rpow_atTop (show 0 < 1-β*2 by linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨L,hL⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop 2))
  refine ⟨L+2,?_⟩
  intro X D hx hd
  have hp : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have h : (2:ℝ)*(16*D)^2 ≤ X := by
    calc
      _ ≤ (X:ℝ)^(1-β*2)*((X:ℝ)^β)^2 :=
        mul_le_mul (hL X (by omega)) (pow_le_pow_left₀ (by positivity) hd 2)
          (by positivity) (by positivity)
      _ = X := by
        rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
        norm_num
  exact_mod_cast h



end GoldbachSieve
end

-- SieveDefs.lean
section
set_option autoImplicit false
namespace GoldbachSieve
open Finset

def indices (N Z : ℕ) : Finset ℕ :=
  (Finset.Icc 1 Z).filter fun d => Squarefree d ∧ d.Coprime N

noncomputable def harm (N Y : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 Y).filter (fun n => n.Coprime N), (n:ℝ)⁻¹

noncomputable def fac (N : ℕ) : ℝ :=
  ∏ p ∈ N.primeFactors, ((p:ℝ)/((p:ℝ)-1))

end GoldbachSieve
end

-- CoprimeHarmonic.lean
section
/-!
Removing the multiples of one further prime retains at least 1−1/p
of the remaining harmonic sum, even when the upper endpoint is small.
-/
set_option autoImplicit false
namespace GoldbachSieve
open Finset

theorem sum_over_multiples {p : ℕ} (hp : 0 < p) (X : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ Icc 1 X, if p ∣ n then f n else 0) = ∑ k ∈ Icc 1 (X/p), f (p*k) := by
  rw [← sum_filter]
  refine sum_nbij' (fun n => n / p) (fun k => p*k) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨h,hp'⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp h
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl hp') hp, Nat.div_le_div_right hu⟩
  · intro k hk
    obtain ⟨hl,hu⟩ := mem_Icc.mp hk
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp hl,?_⟩,dvd_mul_right _ _⟩
    change p*k ≤ X
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hp).mp hu
  · intro n hn
    exact Nat.mul_div_cancel' (mem_filter.mp hn).2
  · exact fun k _ => Nat.mul_div_cancel_left k hp
  · intro n hn
    rw [Nat.mul_div_cancel' (mem_filter.mp hn).2]

theorem prime_ratio {p : ℕ} (hp : p.Prime) : 1 ≤ (p:ℝ)/((p:ℝ)-1) := by
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  exact (one_le_div (sub_pos.mpr h)).mpr (by linarith)

theorem ratio_prod_one {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) :
    1 ≤ ∏ p ∈ S, (p:ℝ)/((p:ℝ)-1) := by
  have h := prod_le_prod (s:=S) (f:=fun _ => (1:ℝ))
    (fun _ _ => zero_le_one) (fun p hp => prime_ratio (hs p hp))
  simpa using h

theorem one_le_fac (N : ℕ) : 1 ≤ fac N :=
  ratio_prod_one (fun _ hp => Nat.prime_of_mem_primeFactors hp)

noncomputable def kept (S : Finset ℕ) (n : ℕ) : ℝ :=
  if ∀ q ∈ S, ¬ q ∣ n then (n:ℝ)⁻¹ else 0

theorem kept_nonneg (S : Finset ℕ) (n : ℕ) : 0 ≤ kept S n :=
  ite_nonneg (by positivity) le_rfl

theorem kept_mul (S : Finset ℕ) (p k : ℕ) : kept S (p*k) ≤ (p:ℝ)⁻¹ * kept S k := by
  by_cases h : ∀ q ∈ S, ¬ q ∣ p*k
  · have h' : ∀ q ∈ S, ¬ q ∣ k :=
      fun q hq hq' => h q hq (dvd_mul_of_dvd_right hq' p)
    rw [kept,if_pos h,kept,if_pos h',Nat.cast_mul,mul_inv]
  · rw [kept, if_neg h]
    exact mul_nonneg (by positivity) (kept_nonneg S k)

theorem kept_step {p : ℕ} (hp : Nat.Prime p) (S : Finset ℕ) (Y : ℕ) :
    ∑ n ∈ Icc 1 Y, kept S n ≤ ((p:ℝ)/((p:ℝ)-1)) *
      ∑ n ∈ Icc 1 Y, kept (insert p S) n := by
  have hx : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hf : ∀ n : ℕ, kept S n = kept (insert p S) n +
      (if p ∣ n then kept S n else 0) := by
    intro n
    by_cases h : p ∣ n <;> simp [kept,h]
  have hrem : (∑ n ∈ Icc 1 Y, if p ∣ n then kept S n else 0) ≤
      (p:ℝ)⁻¹ * (∑ n ∈ Icc 1 Y, kept S n) := by
    rw [sum_over_multiples hp.pos]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.div_le_self Y p))
        (fun k _ _ => kept_nonneg S k)) (show 0 ≤ (p:ℝ)⁻¹ by positivity))
    rw [mul_sum]
    exact sum_le_sum (fun k _ => kept_mul S p k)
  have hid := sum_congr (s₁:=Icc 1 Y) rfl (fun n _ => hf n)
  rw [sum_add_distrib] at hid
  rw [← div_eq_inv_mul,le_div_iff₀ (by linarith : (0:ℝ) < p)] at hrem
  rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hx)]
  linarith only [hrem,congrArg (fun z : ℝ => z*p) hid]

theorem full_le_kept {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) (Y : ℕ) :
    ∑ n ∈ Icc 1 Y, (n:ℝ)⁻¹ ≤
      (∏ p ∈ S, (p:ℝ)/((p:ℝ)-1)) * ∑ n ∈ Icc 1 Y, kept S n := by
  induction S using Finset.induction_on with
  | empty => simp [kept]
  | @insert p S hp ih =>
    have hs' : ∀ q ∈ S, Nat.Prime q := fun q hq => hs q (mem_insert_of_mem hq)
    have hpos := zero_le_one.trans (ratio_prod_one hs')
    refine (ih hs').trans ?_
    rw [prod_insert hp, mul_comm ((p:ℝ)/((p:ℝ)-1)), mul_assoc]
    exact mul_le_mul_of_nonneg_left (kept_step (hs p (mem_insert_self _ _)) S Y) hpos

theorem log_le_harm {N Y : ℕ} (hn : 0 < N) (hy : 1 ≤ Y) :
    Real.log Y ≤ fac N * harm N Y := by
  have himp (n : ℕ) : (∀ q ∈ N.primeFactors, ¬ q ∣ n) ↔ n.Coprime N := by
    constructor
    · intro h
      by_contra hf
      obtain ⟨q,hq,hn',hN⟩ := Nat.Prime.not_coprime_iff_dvd.mp hf
      exact h q (Nat.mem_primeFactors.mpr ⟨hq,hN,hn.ne'⟩) hn'
    · intro h q hq hd
      obtain ⟨hp,hN,_⟩ := Nat.mem_primeFactors.mp hq
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hp,hd,hN⟩) h
  have hh := full_le_kept (S:=N.primeFactors)
    (fun _ hp => Nat.prime_of_mem_primeFactors hp) Y
  simp only [kept,himp] at hh
  rw [fac,harm,sum_filter]
  refine le_trans ?_ hh
  have ht := log_add_one_le_harmonic Y
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at ht
  exact (Real.log_le_log (by exact_mod_cast hy) (Nat.cast_le.mpr (Nat.le_succ Y))).trans ht



end GoldbachSieve
end

-- WeightedProgression.lean
section
/-! A prime modulus permits a stronger second moment estimate:
multiplying a positive integer by one prime increases fac by at most two. -/
set_option autoImplicit false
namespace GoldbachSieve
open Finset GoldbachWindow

noncomputable def cost (r : ℕ) : ℝ := (Real.sqrt (Real.sqrt r))⁻¹

theorem fac_prime_mul {r k : ℕ} (hr : r.Prime) (hk : 0 < k) :
    fac (r*k) ≤ 2 * fac k := by
  have hn := zero_le_one.trans (one_le_fac k)
  have h2 : (2:ℝ) ≤ r := by exact_mod_cast hr.two_le
  have hu : (r:ℝ)/((r:ℝ)-1) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  unfold fac
  rw [Nat.primeFactors_mul hr.ne_zero hk.ne',hr.primeFactors,
    show ({r} : Finset ℕ) ∪ k.primeFactors = insert r k.primeFactors by ext; simp]
  by_cases h : r ∈ k.primeFactors
  · rw [insert_eq_of_mem h]
    change fac k ≤ 2*fac k
    linarith only [hn]
  · rw [prod_insert h]
    exact mul_le_mul_of_nonneg_right hu hn


end GoldbachSieve
end

-- MultiSlice.lean
section
set_option autoImplicit false
namespace GoldbachDilation
open Finset GoldbachLogBlock
variable {m : ℕ} {U : Finset (ZMod m)}

def classBlock (U : Finset (ZMod m)) (D : ℕ) : Finset ℕ :=
  (Icc D (2*D)).filter (fun p => p.Prime ∧ (p:ZMod m) ∈ U)

theorem classes_harmonic_le {D : ℕ} (hd : 1 ≤ D) {c : ℝ}
    (hc : ((classBlock U D).card:ℝ) * Real.log (2*(D:ℝ)) ≤ c*D) :
    ∑ i ∈ classBlock U D, primeWeight i ≤ c := by
  have hd' : 0 < (D:ℝ) := by exact_mod_cast hd
  have hl : 0 ≤ Real.log (2*(D:ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*D by omega))
  calc
    _ ≤ ∑ _i ∈ classBlock U D, Real.log (2*(D:ℝ)) / D := by
      refine sum_le_sum ?_
      intro i hi
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hi).1
      have hi' : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by omega)
      exact div_le_div₀ hl (Real.log_le_log hi' (by exact_mod_cast h₂))
        hd' (by exact_mod_cast h₁)
    _ ≤ c := by rw [sum_const,nsmul_eq_mul,← mul_div_assoc]; exact (div_le_iff₀ hd').mpr hc



noncomputable def multiSlice (U : Finset (ZMod m)) (θ : ℝ) (X : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 X).filter (fun n => n.Prime ∧ (n:ZMod m) ∈ U ∧
    (X:ℝ)^θ ≤ n ∧ 2*(16*n)^2 ≤ X)

theorem mem_multiSlice {θ : ℝ} {X n : ℕ} :
    n ∈ multiSlice U θ X ↔ n.Prime ∧ (n:ZMod m) ∈ U ∧
      (X:ℝ)^θ ≤ n ∧ 2*(16*n)^2 ≤ X := by
  classical
  unfold multiSlice
  rw [mem_filter,and_iff_right_of_imp]
  rintro ⟨hp,_,_,hu⟩
  exact mem_Icc.mpr ⟨hp.pos,by nlinarith⟩

theorem sum_classes (U : Finset (ZMod m)) (θ : ℝ) (X : ℕ) :
    ∑ i ∈ multiSlice U θ X, primeWeight i =
      ∑ a ∈ U, ∑ i ∈ slice a θ X, primeWeight i := by
  have hmap : ∀ n ∈ multiSlice U θ X, (n:ZMod m) ∈ U :=
    fun _ hn => (mem_multiSlice.mp hn).2.1
  rw [← sum_fiberwise_of_maps_to hmap]
  refine sum_congr rfl ?_
  intro a ha
  have hf : ((multiSlice U θ X).filter (fun i : ℕ => (i:ZMod m) = a)) = slice a θ X := by
    ext n
    rw [mem_filter,mem_multiSlice,mem_slice]
    by_cases h : (n:ZMod m) = a <;> simp [h,ha]
  rw [hf]

theorem multiSlice_cut {X : ℕ} {θ c : ℝ} (hx : 1 < X) (_ht : 0 < θ) (hc : 0 ≤ c)
    (hf : ∀ D : ℕ, (X:ℝ)^θ ≤ D → 2*(16*D)^2 ≤ X →
      ((classBlock U D).card:ℝ) * Real.log (2*(D:ℝ)) ≤ c*D) (j : ℕ) :
    ∑ i ∈ (multiSlice U θ X).filter (fun i => i < 2^j * ⌈(X:ℝ)^θ⌉₊), primeWeight i ≤ j*c := by
  let Y := ⌈(X:ℝ)^θ⌉₊
  have hy : 1 ≤ Y := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos
    (by exact_mod_cast (show 0 < X by omega)) _)
  have hxy : (X:ℝ)^θ ≤ Y := Nat.le_ceil _
  induction j with
  | zero =>
    have he : (multiSlice U θ X).filter (fun i => i < 2^0 * ⌈(X:ℝ)^θ⌉₊) = ∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro i hi
      obtain ⟨hi,hlt⟩ := mem_filter.mp hi
      rw [pow_zero,one_mul] at hlt
      exact (not_lt_of_ge (Nat.ceil_le.mpr (mem_multiSlice.mp hi).2.2.1)) hlt
    rw [he]
    simp
  | succ j ih =>
    let D := 2^j*Y
    let S := (multiSlice U θ X).filter (fun i => i < 2^(j+1)*Y)
    have hd : Y ≤ D := Nat.le_mul_of_pos_left Y (by positivity)
    have hsub : S.filter (fun i => i < D) ⊆ (multiSlice U θ X).filter (fun i => i < 2^j*Y) := by
      intro i hi
      obtain ⟨hi,hit⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1,hit⟩
    have ht : S.filter (fun i => ¬ i < D) ⊆ classBlock U D := by
      intro i hi
      obtain ⟨hi,hit⟩ := mem_filter.mp hi
      obtain ⟨hi,hi'⟩ := mem_filter.mp hi
      have he : 2^(j+1)*Y = 2*D := by unfold D; ring
      rw [he] at hi'
      obtain ⟨hp,ha,_⟩ := mem_multiSlice.mp hi
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨le_of_not_gt hit,hi'.le⟩,hp,ha⟩
    have h₁ := (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => primeWeight_nonneg i)).trans ih
    have h₂ : ∑ i ∈ S.filter (fun i => ¬ i < D), primeWeight i ≤ c := by
      rcases (S.filter (fun i => ¬ i < D)).eq_empty_or_nonempty with h|⟨i,hi⟩
      · rw [h,sum_empty]; exact hc
      obtain ⟨hi,hit⟩ := mem_filter.mp hi
      have hu := (mem_multiSlice.mp (mem_filter.mp hi).1).2.2.2
      have hd' : 2*(16*D)^2 ≤ X := by
        exact le_trans (by have := le_of_not_gt hit; gcongr) hu
      have hb := hf D (hxy.trans (by exact_mod_cast hd)) hd'
      exact (sum_le_sum_of_subset_of_nonneg ht (fun i _ _ => primeWeight_nonneg i)).trans
        (classes_harmonic_le (by omega) hb)
    have h := add_le_add h₁ h₂
    rw [sum_filter_add_sum_filter_not] at h
    rw [Nat.cast_succ,add_mul,one_mul]
    exact h

theorem multiSlice_low_density {X : ℕ} {θ c : ℝ} (hx : 1 < X) (ht : 0 < θ) (hc : 0 ≤ c)
    (hf : ∀ D : ℕ, (X:ℝ)^θ ≤ D → 2*(16*D)^2 ≤ X →
      ((classBlock U D).card:ℝ) * Real.log (2*(D:ℝ)) ≤ c*D) :
    (∑ i ∈ multiSlice U θ X, primeWeight i) * Real.log 2 ≤ 2 * Real.log X * c := by
  let j := Nat.log 2 X
  have hy : 1 ≤ ⌈(X:ℝ)^θ⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hull : X < 2^(j+1) * ⌈(X:ℝ)^θ⌉₊ :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) X).trans_le (Nat.le_mul_of_pos_right _ hy)
  have hcut := multiSlice_cut hx ht hc hf (j+1)
  rw [filter_true_of_mem (fun i (hi : i ∈ multiSlice U θ X) =>
    lt_of_le_of_lt (mem_Icc.mp (mem_filter.mp hi).1).2 hull)] at hcut
  have hb : 2^j ≤ X := Nat.pow_log_le_self _ (by omega)
  have hl := Real.log_le_log (by positivity : (0:ℝ)<2^j)
    (by exact_mod_cast hb : (2:ℝ)^j ≤ X)
  rw [Real.log_pow] at hl
  have hu := Real.log_le_log (by norm_num : (0:ℝ)<2)
    (by exact_mod_cast (show 2 ≤ X by omega) : (2:ℝ) ≤ X)
  rw [Nat.cast_succ] at hcut
  have h₂ := Real.log_pos (by norm_num : (1:ℝ)<2)
  linarith only [mul_le_mul_of_nonneg_right hcut h₂.le,mul_le_mul_of_nonneg_right hl hc,
    mul_le_mul_of_nonneg_right hu hc]


end GoldbachDilation
end

-- UniformPool.lean
section
/-! A lower bound uniform in the modulus for a union of a fixed positive
proportion of its unit classes. The starting point may depend on the modulus. -/
set_option autoImplicit false
namespace GoldbachDilation
open Finset GoldbachLogBlock

theorem many_flexible_pool {θ δ : ℝ} (ht : 0 < θ) (hu : θ < 1/2) (hd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, ∀ [NeZero m], ∃ M : ℕ, ∀ X : ℕ, M ≤ X →
      ∀ U : Finset (ZMod m), (∀ u ∈ U, IsUnit u) → δ*m.totient ≤ (U.card:ℝ) →
        ∃ D : ℕ, (X:ℝ)^θ ≤ D ∧ 2*(16*D)^2 ≤ X ∧
          c*D < ((classBlock U D).card:ℝ) * Real.log (2*(D:ℝ)) := by
  obtain ⟨B,A,hB,hA,ha,M,hw⟩ := beta_window ht hu
  obtain ⟨k,hk⟩ := positive_beta_gap ha
  let C := (betaCoeff (k+2) (k+1) - A * betaCoeff (k+1) k) / B
  have hC : 0 < C := div_pos hk hB
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  let c := δ * C * Real.log 2 / 8
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,?_⟩
  intro m inst
  have h₁ : ∀ a : ZMod m, ∃ L : ℕ, ∀ X : ℕ, L ≤ X → IsUnit a →
      betaSlope m k A B * Real.log X ≤ 2 * ∑ n ∈ slice a θ X, primeWeight n := by
    intro a
    by_cases hi : IsUnit a
    · obtain ⟨L,hL⟩ := beta_lower hi hA hB hk hw
      exact ⟨L,fun X hX _ => hL X hX⟩
    · exact ⟨0,fun _ _ hn => False.elim (hi hn)⟩
  choose L hL using h₁
  have hs := betaSlope_pos (m:=m) hB hk
  refine ⟨univ.sup L + 2,?_⟩
  intro X hx U hU hδ
  have hX : 1 < X := by omega
  have hl := Real.log_pos (by exact_mod_cast hX : (1:ℝ)<X)
  have h₃ := sum_le_sum (s:=U) (fun a ha => hL a X
    ((le_sup (f:=L) (mem_univ a)).trans (by omega)) (hU a ha))
  rw [sum_const,nsmul_eq_mul,← mul_sum,← sum_classes] at h₃
  have hf : (m.totient:ℝ) * betaSlope m k A B = C := by
    have hp : (m.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos m)).ne'
    unfold C betaSlope
    rw [← mul_div_assoc,← mul_assoc,mul_inv_cancel₀ hp,one_mul]
  have h₄ : δ*C*Real.log X ≤ 2*∑ n ∈ multiSlice U θ X, primeWeight n := by
    refine le_trans ?_ h₃
    rw [← hf]
    linarith only [mul_le_mul_of_nonneg_right hδ (mul_pos hs hl).le]
  by_contra! hbad
  have h := multiSlice_low_density hX ht hc.le hbad
  unfold c at h
  linarith only [mul_le_mul_of_nonneg_right h₄ h₂.le,h,mul_pos (mul_pos (mul_pos hd hC) hl) h₂]


end GoldbachDilation

set_option autoImplicit false
namespace GoldbachDilation
open Finset Filter GoldbachLogBlock

/-- Rescale the square-root window. Rounding upward at exponent α+β preserves
the lower bound at α, while the slack β-α absorbs the rounding error. -/
theorem many_pools {α β δ : ℝ} (ha : 0 < α) (hb : α < β) (hd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, ∀ [NeZero m], ∃ M : ℕ, ∀ X : ℕ, M ≤ X →
      ∀ U : Finset (ZMod m), (∀ u ∈ U, IsUnit u) → δ*m.totient ≤ (U.card:ℝ) →
      ∃ D : ℕ, (X:ℝ)^α ≤ D ∧ 16*(D:ℝ) ≤ (X:ℝ)^β ∧
        c*D < (((Finset.Icc D (2*D)).filter (fun p : ℕ => p.Prime ∧ (p:ZMod m) ∈ U)).card:ℝ) * Real.log (2*(D:ℝ)) := by
  have hp : 0 < α+β := by linarith
  have hθ : 0 < α/(α+β) := div_pos ha hp
  have hθ' : α/(α+β) < 1/2 := (div_lt_iff₀ hp).mpr (by linarith)
  obtain ⟨c,hc,h₀⟩ := many_flexible_pool hθ hθ' hd
  refine ⟨c,hc,?_⟩
  intro m inst
  obtain ⟨L,hL⟩ := h₀ m
  have hu : Tendsto (fun X : ℕ => (X:ℝ)^(α+β)) atTop atTop :=
    (tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop
  have hv : Tendsto (fun X : ℕ => (X:ℝ)^(β-α)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hb)).comp tendsto_natCast_atTop_atTop
  apply eventually_atTop.1
  filter_upwards [eventually_ge_atTop 1,hu.eventually (eventually_ge_atTop (L:ℝ)),
    hv.eventually (eventually_ge_atTop 2)] with X hx h₁ h₂
  intro U hunit hδ
  let Z := ⌈(X:ℝ)^(α+β)⌉₊
  have hX : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have hX' : 0 < (X:ℝ) := by positivity
  have hZ : (X:ℝ)^(α+β) ≤ Z := Nat.le_ceil _
  have hz : L ≤ Z := by exact_mod_cast h₁.trans hZ
  obtain ⟨D,hl,hr,hd⟩ := hL Z hz U hunit hδ
  refine ⟨D,?_,?_,hd⟩
  · have hpow := Real.rpow_le_rpow (by positivity) hZ hθ.le
    rw [← Real.rpow_mul hX'.le, mul_comm (α+β),div_mul_cancel₀ _ hp.ne'] at hpow
    exact hpow.trans hl
  · have hq : (16*(D:ℝ))^2 ≤ (Z:ℝ) :=
      by exact_mod_cast (show (16*D)^2 ≤ Z by omega)
    have hcut : (Z:ℝ) < (X:ℝ)^(α+β)+1 := Nat.ceil_lt_add_one (by positivity)
    have hm : (Z:ℝ) ≤ ((X:ℝ)^β)^2 := by
      calc
        _ ≤ (X:ℝ)^(α+β)*2 := by linarith only [hcut,Real.one_le_rpow hX hp.le]
        _ ≤ (X:ℝ)^(α+β)*(X:ℝ)^(β-α) := mul_le_mul_of_nonneg_left h₂ (by positivity)
        _ = _ := by
          rw [← Real.rpow_add hX', ← Real.rpow_mul_natCast hX'.le]
          congr 1
          push_cast
          ring
    exact le_of_sq_le_sq (hq.trans hm) (by positivity)


end GoldbachDilation
end

-- AdaptiveDefinitions.lean
section
set_option autoImplicit false
namespace GoldbachSieve
open Finset GoldbachDilation GoldbachAudit

/-- Every candidate prime in a specified power interval is assigned a
genuine possible trial divisor of the complementary summand. -/
def Covers (α β : ℝ) (N : ℕ) (S : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → (N:ℝ)^α ≤ p → (p:ℝ) ≤ (N:ℝ)^β → 2*p ≤ N →
    ∃ r ∈ S, p%r=N%r

def Valid (N : ℕ) (S : Finset ℕ) : Prop := ∀ r ∈ S, r.Prime ∧ r^2 ≤ N

def Leaves (α β : ℝ) (N : ℕ) (S P : Finset ℕ) : Prop :=
  ∀ p ∈ P, p.Prime ∧ (N:ℝ)^α ≤ p ∧ (p:ℝ) ≤ (N:ℝ)^β ∧ 2*p ≤ N ∧
    ∀ r ∈ S, p%r ≠ N%r

theorem cost_nonneg (r : ℕ) : 0 ≤ cost r := by unfold cost; positivity


end GoldbachSieve
end

-- FixedTarget.lean
section
set_option autoImplicit false
namespace GoldbachSieve
open Finset GoldbachSaturatedEnvelope GoldbachAudit

def trialSet (B : ℕ) := (Icc 2 B).filter Nat.Prime

theorem budget_union (S T : Finset ℕ) :
    ∑ r ∈ S ∪ T, cost r ≤ (∑ r ∈ S, cost r) + (∑ r ∈ T, cost r) := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg (fun i _ => cost_nonneg i))

theorem remaining {N B p : ℕ} (hp : 2*p ≤ N)
    (h : ∀ r ∈ trialSet B, p%r ≠ N%r) : Rough B (N-p) := by
  rw [rough_iff]
  intro d hd hb hdv
  have hq := Nat.minFac_prime (show d ≠ 1 by omega)
  have hu := Nat.minFac_le_of_dvd hd (dvd_refl d)
  exact h d.minFac (mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.two_le,hu.trans hb⟩,hq⟩)
    ((Nat.modEq_iff_dvd' (by omega : p ≤ N)).mpr ((Nat.minFac_dvd d).trans hdv))


end GoldbachSieve
end

-- DensityFactor.lean
section
set_option autoImplicit false
namespace GoldbachSieve
open Finset GoldbachLogBlock

theorem totient_fac (m : ℕ) : (m.totient:ℝ) * fac m = m := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.totient_mul_prod_primeFactors m)
  simp only [Nat.cast_mul,Nat.cast_prod] at h
  have hp : (∏ p ∈ m.primeFactors, ((p-1:ℕ):ℝ)) =
      ∏ p ∈ m.primeFactors, ((p:ℝ)-1) := by
    refine prod_congr rfl (fun p hp => ?_)
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).pos,Nat.cast_one]
  rw [hp] at h
  have hn : (∏ p ∈ m.primeFactors, ((p:ℝ)-1)) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro p hp
    exact sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt))
  unfold fac
  rw [prod_div_distrib,← mul_div_assoc,h,mul_div_cancel_right₀ _ hn]

def LinearBound : Prop :=
  ∃ L : ℕ, ∀ D r b : ℕ, L ≤ D → 0 < r → r ≤ D →
    ∀ P : Finset ℕ, (∀ p ∈ P, D ≤ p ∧ p ≤ 2*D ∧ p.Prime) →
    (((P.filter (fun p => p%r=b%r)).card:ℝ)*Real.log ((D:ℝ)/r)) * r ≤ 125*D*fac r

theorem shared_class {m r : ℕ} (hc : Nat.Coprime r m)
    {a : ZMod m} {P : Finset ℕ} (hp : ∀ p ∈ P, (p:ZMod m)=a) (b : ℕ) :
    ∃ t : ℕ, P.filter (fun p => p%r=b%r) ⊆ P.filter (fun p => p%(r*m)=t%(r*m)) := by
  let T := P.filter (fun p => p%r=b%r)
  rcases T.eq_empty_or_nonempty with h|⟨t,ht⟩
  · refine ⟨0,?_⟩
    change T ⊆ _
    rw [h]; exact empty_subset _
  obtain ⟨ht,ht'⟩ := mem_filter.mp ht
  refine ⟨t,?_⟩
  intro p hp'
  obtain ⟨hi,he⟩ := mem_filter.mp hp'
  refine mem_filter.mpr ⟨hi,?_⟩
  have h₁ : Nat.ModEq r p t := he.trans ht'.symm
  have h₂ : Nat.ModEq m p t := (ZMod.natCast_eq_natCast_iff p t m).mp ((hp p hi).trans (hp t ht).symm)
  exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h₁,h₂⟩

theorem trial_modulus (B : ℕ) :
    ∃ m : ℕ, ∃ _ : NeZero m,
      (∀ r : ℕ, r.Prime → B < r → Nat.Coprime r m) ∧
      ∀ N : ℕ, Even N → ∃ a : ZMod m, IsUnit a ∧
        ∀ p : ℕ, (p:ZMod m)=a → ∀ r ∈ trialSet B, p%r ≠ N%r := by
  have hs : ∀ r ∈ trialSet B, Nat.Prime r := fun _ h => (mem_filter.mp h).2
  have hp := prod_pos (s:=trialSet B) (f:=fun n : ℕ => n) (fun r hr => (hs r hr).pos)
  refine ⟨∏ r ∈ trialSet B, r,⟨hp.ne'⟩,?_,?_⟩
  · intro r hr h
    refine Nat.coprime_prod_right_iff.mpr (fun q hq => ?_)
    have hq' := (mem_Icc.mp (mem_filter.mp hq).1).2
    exact (Nat.coprime_primes hr (hs q hq)).mpr (by omega)
  intro N he
  obtain ⟨a,ha,H⟩ := class_glue {N} (trialSet B) hs
    (fun r hr => singleton_room he (hs r hr))
  exact ⟨a,ha,fun p h r hr heq => H p h N (mem_singleton_self _) r hr
    ((ZMod.natCast_eq_natCast_iff' _ _ _).mpr heq)⟩



end GoldbachSieve
end

-- ClassBound.lean
section
set_option autoImplicit false
namespace GoldbachSieve
open Finset GoldbachLogBlock

theorem log_margin {N m r D : ℕ} (hn : 2 ≤ N) (hm : 0 < m)
    (hr : 0 < r) (hsmall : (m:ℝ) ≤ (N:ℝ)^((1:ℝ)/8)) (hrn : r^2 ≤ N)
    (hl : (N:ℝ)^((3:ℝ)/4) ≤ D) (hu : D ≤ N) :
    r*m ≤ D ∧ Real.log (2*(D:ℝ)) ≤ 16 * Real.log ((D:ℝ)/(r*m:ℕ)) := by
  have hx : (2:ℝ) ≤ N := by exact_mod_cast hn
  have h₁ := Real.one_le_rpow (show (1:ℝ) ≤ N by linarith) (by norm_num : (0:ℝ) ≤ 1/8)
  have h₂ : (r:ℝ) ≤ (N:ℝ)^((1:ℝ)/2) := by
    rw [← Real.sqrt_eq_rpow,Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast hrn
  have ht : (N:ℝ)^((1:ℝ)/8) * (r*m:ℕ) ≤ D := by
    rw [Nat.cast_mul]
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul h₂ hsmall (by positivity) (by positivity)) (by positivity)) ?_
    rw [← Real.rpow_add (by linarith : 0 < (N:ℝ)),← Real.rpow_add (by linarith : 0 < (N:ℝ)),
      show (1:ℝ)/8 + (1/2+1/8) = 3/4 by norm_num]
    exact hl
  have hd : (r*m:ℕ) ≤ D := by
    exact_mod_cast (le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) (r*m)) h₁).trans ht
  have ht' := (le_div_iff₀ (by positivity : (0:ℝ)<(r*m:ℕ))).mpr ht
  have hl' := Real.log_le_log (by positivity) ht'
  rw [Real.log_rpow (by positivity)] at hl'
  have hpos : 0 < D := lt_of_lt_of_le (Nat.mul_pos hr hm) hd
  have hD : (D:ℝ) ≤ N := by exact_mod_cast hu
  have he := Real.log_le_log (by positivity : 0 < 2*(D:ℝ))
    (show 2*(D:ℝ) ≤ (N:ℝ)^2 by nlinarith)
  rw [Real.log_pow] at he
  norm_num at he
  exact ⟨hd,by linarith only [he,hl']⟩

theorem conditioned_hit (h : LinearBound) :
    ∃ L : ℕ, ∀ N m D r b : ℕ, 2 ≤ N → 0 < m → L ≤ D →
    (m:ℝ) ≤ (N:ℝ)^((1:ℝ)/8) → (N:ℝ)^((3:ℝ)/4) ≤ D → D ≤ N →
    r.Prime → r^2 ≤ N → Nat.Coprime r m →
    ∀ a : ZMod m, ∀ P : Finset ℕ,
      (∀ p ∈ P, D ≤ p ∧ p ≤ 2*D ∧ p.Prime ∧ (p:ZMod m)=a) →
      ((P.filter (fun p => p%r=b%r)).card:ℝ)*Real.log (2*(D:ℝ)) ≤
       4000/(m.totient:ℝ) * D * (r:ℝ)⁻¹ := by
  obtain ⟨L,hL⟩ := h
  refine ⟨L,?_⟩
  intro N m D r b hn hm hd hsmall hl hu hr hsq hc a P hp
  obtain ⟨h₁,h₂⟩ := log_margin hn hm hr.pos hsmall hsq hl hu
  have hp' : 0 < r := hr.pos
  have hD := (Nat.mul_pos hp' hm).trans_le h₁
  have ht : (0:ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  obtain ⟨t,hs⟩ := shared_class hc (P:=P) (a:=a) (fun p hi => (hp p hi).2.2.2) b
  let F := P.filter (fun p => p%r=b%r)
  let G := P.filter (fun p => p%(r*m)=t%(r*m))
  have hfg : (F.card:ℝ) ≤ G.card := by exact_mod_cast card_le_card hs
  have hh := hL D (r*m) t hd (Nat.mul_pos hp' hm) h₁ P
    (fun p hi => ⟨(hp p hi).1,(hp p hi).2.1,(hp p hi).2.2.1⟩)
  change (G.card:ℝ) * _ * _ ≤ _ at hh
  have hlp := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*D by omega) : 1 ≤ 2*(D:ℝ))
  have hg : (F.card:ℝ)*Real.log (2*(D:ℝ)) * (r*m:ℕ) ≤ 4000*D*fac m := by
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hfg h₂ hlp (by positivity)) (Nat.cast_nonneg _))
    linarith only [hh, mul_le_mul_of_nonneg_left (fac_prime_mul hr hm) (Nat.cast_nonneg (α:=ℝ) D)]
  have hf := mul_le_mul_of_nonneg_right hg ht.le
  rw [Nat.cast_mul,mul_assoc (4000*(D:ℝ)),mul_comm (fac m),totient_fac] at hf
  change (F.card:ℝ)*Real.log (2*(D:ℝ)) ≤ _
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity : (0:ℝ)<r),div_mul_eq_mul_div,le_div_iff₀ ht]
  exact le_of_mul_le_mul_right (by linarith only [hf]) (by positivity : 0 < (m:ℝ))

end GoldbachSieve
end

-- NormalizedPool.lean
section
/-! For each strictly subcritical exponent, find an adequately populated block
in every reduced class of a fixed modulus. -/
set_option autoImplicit false
namespace GoldbachDilation
open Finset GoldbachLogBlock

theorem uniform_single {θ : ℝ} (ht : 0 < θ) (hu : θ < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, ∀ [NeZero m], ∃ M : ℕ, ∀ X : ℕ, M ≤ X → ∀ a : ZMod m, IsUnit a →
      ∃ D : ℕ, (X:ℝ)^θ ≤ D ∧ 2*(16*D)^2 ≤ X ∧
        c / m.totient * D < ((blockPrimes a D).card:ℝ) * Real.log (2*(D:ℝ)) := by
  obtain ⟨B,A,hB,hA,ha,M,hw⟩ := beta_window ht hu
  obtain ⟨k,hk⟩ := positive_beta_gap ha
  let C := (betaCoeff (k+2) (k+1) - A * betaCoeff (k+1) k) / B
  have hC : 0 < C := div_pos hk hB
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨C * Real.log 2 / 8, by positivity, ?_⟩
  intro m inst
  have h₁ : ∀ a : ZMod m, ∃ L : ℕ, ∀ X : ℕ, L ≤ X → IsUnit a →
      betaSlope m k A B * Real.log X ≤ 2 * ∑ n ∈ slice a θ X, primeWeight n := by
    intro a
    by_cases hi : IsUnit a
    · obtain ⟨L,hL⟩ := beta_lower hi hA hB hk hw
      exact ⟨L,fun X hX _ => hL X hX⟩
    · exact ⟨0,fun _ _ hn => False.elim (hi hn)⟩
  choose L hL using h₁
  have hs := betaSlope_pos (m:=m) hB hk
  let c := betaSlope m k A B * Real.log 2 / 8
  have hc : 0 < c := by unfold c; positivity
  have hid : C * Real.log 2 / 8 / m.totient = c := by
    unfold c C betaSlope
    ring
  rw [hid]
  refine ⟨univ.sup L + 2,?_⟩
  intro X hx a hi
  have hX : 1 < X := by omega
  have h₃ := hL a X ((le_sup (f:=L) (mem_univ a)).trans (by omega)) hi
  by_contra! hf
  have h := slice_low_density hX ht hc.le hf
  have hl := Real.log_pos (by exact_mod_cast hX : (1:ℝ)<X)
  unfold c at h
  linarith only [mul_le_mul_of_nonneg_right h₃ h₂.le,h,mul_pos (mul_pos hs hl) h₂]


end GoldbachDilation


set_option autoImplicit false
namespace GoldbachDilation
open Finset Filter GoldbachLogBlock

/-- Rescale the square-root window. Rounding upward at exponent α+β preserves
the lower bound at α, while the slack β-α absorbs the rounding error. -/
theorem normalized_pool {α β : ℝ} (ha : 0 < α) (hb : α < β) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, ∀ [NeZero m], ∃ M : ℕ, ∀ X : ℕ, M ≤ X → ∀ a : ZMod m, IsUnit a →
      ∃ D : ℕ, (X:ℝ)^α ≤ D ∧ 16*(D:ℝ) ≤ (X:ℝ)^β ∧
        c / m.totient * D < ((blockPrimes a D).card:ℝ) * Real.log (2*(D:ℝ)) := by
  have hp : 0 < α+β := by linarith
  have hθ : 0 < α/(α+β) := div_pos ha hp
  have hθ' : α/(α+β) < 1/2 := (div_lt_iff₀ hp).mpr (by linarith)
  obtain ⟨c,hc,hc'⟩ := uniform_single hθ hθ'
  refine ⟨c,hc,?_⟩
  intro m inst
  obtain ⟨L,hL⟩ := hc' m
  have hu : Tendsto (fun X : ℕ => (X:ℝ)^(α+β)) atTop atTop :=
    (tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop
  have hv : Tendsto (fun X : ℕ => (X:ℝ)^(β-α)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hb)).comp tendsto_natCast_atTop_atTop
  apply eventually_atTop.1
  filter_upwards [eventually_ge_atTop 1,hu.eventually (eventually_ge_atTop (L:ℝ)),
    hv.eventually (eventually_ge_atTop 2)] with X hx h₁ h₂
  intro a hunit
  let Z := ⌈(X:ℝ)^(α+β)⌉₊
  have hX : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have hX' : 0 < (X:ℝ) := by positivity
  have hZ : (X:ℝ)^(α+β) ≤ Z := Nat.le_ceil _
  have hz : L ≤ Z := by exact_mod_cast h₁.trans hZ
  obtain ⟨D,hl,hr,hd⟩ := hL Z hz a hunit
  refine ⟨D,?_,?_,hd⟩
  · have hpow := Real.rpow_le_rpow (by positivity) hZ hθ.le
    rw [← Real.rpow_mul hX'.le, mul_comm (α+β),div_mul_cancel₀ _ hp.ne'] at hpow
    exact hpow.trans hl
  · have hq : (16*(D:ℝ))^2 ≤ (Z:ℝ) :=
      by exact_mod_cast (show (16*D)^2 ≤ Z by omega)
    have hcut : (Z:ℝ) < (X:ℝ)^(α+β)+1 := Nat.ceil_lt_add_one (by positivity)
    have hm : (Z:ℝ) ≤ ((X:ℝ)^β)^2 := by
      calc
        _ ≤ (X:ℝ)^(α+β)*2 := by linarith only [hcut,Real.one_le_rpow hX hp.le]
        _ ≤ (X:ℝ)^(α+β)*(X:ℝ)^(β-α) := mul_le_mul_of_nonneg_left h₂ (by positivity)
        _ = _ := by
          rw [← Real.rpow_add hX', ← Real.rpow_mul_natCast hX'.le]
          congr 1
          push_cast
          ring
    exact le_of_sq_le_sq (hq.trans hm) (by positivity)


end GoldbachDilation
end

-- KernelDefs.lean
section
set_option autoImplicit false
namespace GoldbachKernel
open Finset

noncomputable def localWeight (p : ℕ) : ℝ := 2 / ((p:ℝ)-2)

noncomputable def weight (d : ℕ) : ℝ := ∏ p ∈ d.primeFactors, localWeight p

noncomputable def atom (N p n : ℕ) : ℝ :=
  if p ∣ n ∨ (n%p=N%p) then -1 else localWeight p

noncomputable def K (N d n : ℕ) : ℝ := ∏ p ∈ d.primeFactors, atom N p n

end GoldbachKernel
end

-- PeriodicMajorant.lean
section
set_option autoImplicit false
namespace GoldbachSieve
open Finset GoldbachKernel

theorem partial_period {f : ℕ → ℝ} {m : ℕ} {c B : ℝ} (hm : 0 < m)
    (hc : 0 ≤ c) (hb : 0 ≤ B)
    (hf : ∀ i j, i%m=j%m → f i=f j)
    (ha : ∀ i, f i ≤ B) (hs : ∑ i ∈ range m, f i = (m:ℝ)*c) (L : ℕ) :
    ∑ i ∈ range L, f i ≤ (L:ℝ)*c + m*B := by
  induction L using Nat.strong_induction_on with
  | h L ih =>
    by_cases h : L < m
    · have hle := sum_le_sum (s:=range L) (fun i _ => ha i)
      rw [sum_const,card_range,nsmul_eq_mul] at hle
      exact hle.trans (le_add_of_nonneg_of_le (by positivity)
        (mul_le_mul_of_nonneg_right (by exact_mod_cast h.le) hb))
    · have hle : m ≤ L := by omega
      have hsm := ih (L-m) (by omega)
      have he : ∑ i ∈ range L, f i = (m:ℝ)*c + ∑ i ∈ range (L-m), f i := by
        conv_lhs => rw [← Nat.add_sub_of_le hle, sum_range_add]
        rw [hs]
        congr 1
        exact sum_congr rfl (fun i _ => hf _ _ (Nat.add_mod_left m i))
      rw [he]
      rw [Nat.cast_sub hle] at hsm
      linarith

noncomputable def mass (N Z : ℕ) := ∑ d ∈ indices N Z, weight d
noncomputable def probe (N Z i : ℕ) := ∑ d ∈ indices N Z, K N d i

theorem weight_nonneg (d : ℕ) : 0 ≤ weight d := by
  apply prod_nonneg
  intro p hp
  have h := (Nat.prime_of_mem_primeFactors hp).two_le
  exact div_nonneg (by norm_num) (sub_nonneg.mpr (by exact_mod_cast h))

theorem one_le_mass (N : ℕ) {Z : ℕ} (hz : 1 ≤ Z) : 1 ≤ mass N Z := by
  have h : 1 ∈ indices N Z := by simp [indices,hz]
  have hle := single_le_sum (f:=weight) (fun d _ => weight_nonneg d) h
  simpa [weight,mass] using hle

theorem indices_card (N Z : ℕ) : (indices N Z).card ≤ Z := by
  unfold indices
  exact (card_filter_le _ _).trans (by simp)

theorem detected {N Z i : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ≤ Z → ¬p ∣ i ∧ i%p ≠ N%p) :
    probe N Z i = mass N Z := by
  refine sum_congr rfl fun d hd => ?_
  refine prod_congr rfl fun p hp => ?_
  have hle := (mem_Icc.mp (mem_filter.mp hd).1).2
  have hv := h p (Nat.prime_of_mem_primeFactors hp) ((Nat.le_of_dvd
    (mem_Icc.mp (mem_filter.mp hd).1).1 (Nat.dvd_of_mem_primeFactors hp)).trans hle)
  exact if_neg (not_or.mpr hv)

theorem avoids_small {N Z p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hs : p+q=N) (h₁ : Z < p) (h₂ : Z < q) :
    probe N Z p = mass N Z := by
  apply detected
  intro l hl hle
  constructor
  · exact fun hd => (show l≠p by omega) ((Nat.prime_dvd_prime_iff_eq hl hp).mp hd)
  · intro h
    have hq' : l ∣ q := by
      have hd := (Nat.modEq_iff_dvd' (show p ≤ N by omega)).mp (show p ≡ N [MOD l] from h)
      rwa [show N-p=q by omega] at hd
    exact (show l≠q by omega) ((Nat.prime_dvd_prime_iff_eq hl hq).mp hq')



end GoldbachSieve
end

-- KernelPeriod.lean
section
set_option autoImplicit false
namespace GoldbachKernel
open Finset

theorem atom_period {n m p N : ℕ} (h : n%p=m%p) : atom N p n = atom N p m := by
  simp only [atom, Nat.dvd_iff_mod_eq_zero, h]

theorem K_period {n m d N : ℕ} (h : n%d=m%d) : K N d n = K N d m := by
  apply prod_congr rfl
  intro p hp
  exact atom_period (Nat.ModEq.of_dvd (Nat.dvd_of_mem_primeFactors hp) h)

theorem prime_large {p d N : ℕ} (he : Even N) (hcd : d.Coprime N)
    (hp : p ∈ d.primeFactors) : 3 ≤ p ∧ ¬ p ∣ N := by
  have ha := Nat.prime_of_mem_primeFactors hp
  have hb := ha.two_le
  have hn := ha.coprime_iff_not_dvd.mp (hcd.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))
  have h2 := even_iff_two_dvd.mp he
  have hv : p ≠ 2 := fun h => hn (h.symm ▸ h2)
  exact ⟨by omega, hn⟩

theorem localWeight_pos {p : ℕ} (hp : 3 ≤ p) : 0 < localWeight p := by
  have h : (3:ℝ) ≤ p := by exact_mod_cast hp
  unfold localWeight
  exact div_pos (by norm_num) (by linarith)

theorem atom_abs {p : ℕ} (hp : 3 ≤ p) (N n : ℕ) : |atom N p n| ≤ p := by
  have h : (3:ℝ) ≤ p := by exact_mod_cast hp
  unfold atom
  split
  · rw [abs_neg, abs_one]; linarith
  · rw [abs_of_pos (localWeight_pos hp),localWeight,div_le_iff₀ (by linarith)]
    nlinarith

theorem K_abs {d N : ℕ} (he : Even N) (hd : Squarefree d)
    (hcd : d.Coprime N) (n : ℕ) : |K N d n| ≤ d := by
  rw [K,Finset.abs_prod]
  calc
    _ ≤ ∏ p ∈ d.primeFactors, (p:ℝ) :=
      prod_le_prod (fun _ _ => abs_nonneg _) (fun _ hp => atom_abs (prime_large he hcd hp).1 _ _)
    _ = d := by rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd]



end GoldbachKernel
end

-- SieveEnergy.lean
section
set_option autoImplicit false
namespace GoldbachSieve
open Finset GoldbachKernel

def Orth (N : ℕ) : Prop := ∀ d e : ℕ, Squarefree d → Squarefree e →
  d.Coprime N → e.Coprime N →
  (∑ i ∈ range (d*e), K N d i * K N e i) =
    if d=e then (d:ℝ)*e*weight d else 0

theorem cross {N Z d e : ℕ} (he : Even N) (ho : Orth N)
    (hd : d ∈ indices N Z) (he' : e ∈ indices N Z) (L : ℕ) :
    ∑ i ∈ range L, K N d i * K N e i ≤
      (L:ℝ)*(if d=e then weight d else 0) + (Z:ℝ)^4 := by
  obtain ⟨di,ds,dc⟩ := mem_filter.mp hd
  obtain ⟨ei,es,ec⟩ := mem_filter.mp he'
  obtain ⟨dp,dz⟩ := mem_Icc.mp di
  obtain ⟨ep,ez⟩ := mem_Icc.mp ei
  have hc : (0:ℝ) ≤ if d=e then weight d else 0 := ite_nonneg (weight_nonneg d) le_rfl
  have hz : ((d*e:ℕ):ℝ) ≤ (Z:ℝ)^2 := by
    rw [pow_two]
    exact_mod_cast Nat.mul_le_mul dz ez
  have hp : ∀ i j : ℕ, i%(d*e)=j%(d*e) → K N d i * K N e i = K N d j * K N e j := by
    intro i j h
    rw [K_period (d:=d) (Nat.ModEq.of_dvd (dvd_mul_right d e) h),
      K_period (d:=e) (Nat.ModEq.of_dvd (dvd_mul_left e d) h)]
  have ha (i : ℕ) : K N d i * K N e i ≤ (Z:ℝ)^2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    rw [Nat.cast_mul] at hz
    exact (mul_le_mul (K_abs he ds dc i) (K_abs he es ec i) (abs_nonneg _) (by positivity)).trans hz
  have hs : (∑ i ∈ range (d*e), K N d i * K N e i) =
      ((d*e:ℕ):ℝ) * (if d=e then weight d else 0) := by
    rw [ho d e ds es dc ec,Nat.cast_mul,mul_ite,mul_zero]
  refine (partial_period (f:=fun i => K N d i * K N e i) (Nat.mul_pos dp ep)
    hc (sq_nonneg (Z:ℝ)) hp ha hs L).trans ?_
  apply add_le_add le_rfl
  exact (mul_le_mul_of_nonneg_right hz (sq_nonneg _)).trans_eq (by ring)

theorem energy {N : ℕ} (he : Even N) (ho : Orth N) (Z L : ℕ) :
    ∑ i ∈ range L, (probe N Z i)^2 ≤ (L:ℝ)*mass N Z + (Z:ℝ)^6 := by
  let S := indices N Z
  have hsum : (∑ i ∈ range L, (probe N Z i)^2) =
      ∑ d ∈ S, ∑ e ∈ S, ∑ i ∈ range L, K N d i * K N e i := by
    simp only [probe,pow_two,sum_mul,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun e _ => sum_congr rfl fun i _ => mul_comm _ _
  rw [hsum]
  have hd (d : ℕ) (hd : d ∈ S) :
      ∑ e ∈ S, ∑ i ∈ range L, K N d i * K N e i ≤
        L * weight d + S.card * (Z:ℝ)^4 := by
    have h := sum_le_sum (s:=S) (fun _ h => cross he ho hd h L)
    rw [sum_add_distrib,← mul_sum,sum_ite_eq,if_pos hd,sum_const,nsmul_eq_mul] at h
    exact h
  refine (sum_le_sum hd).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  refine add_le_add le_rfl ?_
  have h : (S.card:ℝ) ≤ (Z:ℝ) := by exact_mod_cast indices_card N Z
  calc
    _ ≤ (Z:ℝ)*(Z* (Z:ℝ)^4) := by gcongr
    _ = _ := by ring

theorem upper_raw {N L Z : ℕ} (he : Even N) (ho : Orth N)
    {S : Finset ℕ} (hs : S ⊆ range L)
    (hf : ∀ i ∈ S, probe N Z i = mass N Z) :
    (S.card:ℝ)*(mass N Z)^2 ≤ L*mass N Z + (Z:ℝ)^6 := by
  calc
    _ = ∑ _i ∈ S, (mass N Z)^2 := by rw [sum_const,nsmul_eq_mul]
    _ = ∑ i ∈ S, (probe N Z i)^2 := sum_congr rfl (fun i hi => by rw [hf i hi])
    _ ≤ ∑ i ∈ range L, (probe N Z i)^2 :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := energy he ho Z L



end GoldbachSieve
end

-- KernelCRT.lean
section
set_option autoImplicit false
namespace GoldbachKernel
open Finset

theorem crt_sum {a b : ℕ} (ha : 0<a) (hb : 0<b) (hc : a.Coprime b)
    (f g : ℕ → ℝ) (hf : ∀ i, f i = f (i%a)) (hg : ∀ i, g i = g (i%b)) :
    (∑ i ∈ range (a*b), f i * g i) =
      (∑ i ∈ range a, f i) * (∑ i ∈ range b, g i) := by
  calc
    _ = ∑ z ∈ (range a ×ˢ range b), f z.1 * g z.2 := by
      refine sum_nbij (fun n => (n%a,n%b)) ?_ ?_ ?_ ?_
      · intro n _
        exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ ha),mem_range.mpr (Nat.mod_lt _ hb)⟩
      · intro i hi j hj he
        have him : i < a*b := mem_range.mp hi
        have hjm : j < a*b := mem_range.mp hj
        have he' : i % (a*b) = j % (a*b) :=
          (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
            ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩
        rwa [Nat.mod_eq_of_lt him,Nat.mod_eq_of_lt hjm] at he'
      · rintro ⟨i,j⟩ hij
        obtain ⟨hi,hj⟩ := mem_product.mp hij
        let z := Nat.chineseRemainder hc i j
        refine ⟨z.val,mem_range.mpr (Nat.chineseRemainder_lt_mul hc i j ha.ne' hb.ne'),?_⟩
        exact Prod.ext ((show z.val%a=i%a from z.prop.1).trans
          (Nat.mod_eq_of_lt (mem_range.mp hi))) ((show z.val%b=j%b from z.prop.2).trans
          (Nat.mod_eq_of_lt (mem_range.mp hj)))
      · intro i _
        exact congrArg₂ (· * ·) (hf i) (hg i)
    _ = _ := by rw [sum_product,sum_mul]; simp_rw [mul_sum]

theorem products_period {S : Finset ℕ} (f : ℕ → ℕ → ℝ)
    (hf : ∀ p ∈ S, ∀ n m, n%p=m%p → f p n=f p m)
    {n m : ℕ} (h : n % (∏ p ∈ S, p) = m % (∏ p ∈ S, p)) :
    (∏ p ∈ S, f p n) = ∏ p ∈ S, f p m := by
  refine prod_congr rfl fun p hp => hf p hp n m ?_
  exact Nat.ModEq.of_dvd (dvd_prod_of_mem (fun x => x) hp) h

theorem complete_products {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (f : ℕ → ℕ → ℝ) (hf : ∀ p ∈ S, ∀ n m, n%p=m%p → f p n=f p m) :
    (∑ i ∈ range (∏ p ∈ S, p), ∏ p ∈ S, f p i) =
      ∏ p ∈ S, ∑ i ∈ range p, f p i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have h : p.Prime := hS _ (mem_insert_self _ _)
    have hs : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have hc : p.Coprime (∏ q ∈ S, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes h (hs q hq)).mpr (fun h => hp (h.symm ▸ hq))
    have hr : ∀ q ∈ S, ∀ n m, n%q=m%q → f q n=f q m :=
      fun q hq => hf q (mem_insert_of_mem hq)
    simp_rw [prod_insert hp]
    rw [crt_sum h.pos (prod_pos fun q hq => (hs q hq).pos) hc
      (f p) (fun i => ∏ q ∈ S, f q i)
      (fun i => hf p (mem_insert_self _ _) _ _ (Nat.mod_mod i p).symm)
      (fun i => products_period f hr (Nat.mod_mod i _).symm),ih hs hr]

theorem repeat_period (d m : ℕ) (f : ℕ → ℝ)
    (hf : ∀ n k, n%d=k%d → f n=f k) :
    (∑ i ∈ range (d*m), f i) = m * ∑ i ∈ range d, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,sum_range_add,ih,Nat.cast_succ,add_mul,one_mul]
    congr 1
    refine sum_congr rfl fun i _ => hf _ _ ?_
    rw [Nat.add_comm,Nat.add_mul_mod_self_left]



end GoldbachKernel
end

-- KernelLocal.lean
section
set_option autoImplicit false
namespace GoldbachKernel
open Finset

theorem atom_total {N p : ℕ} (hp : 3 ≤ p) (hN : ¬ p ∣ N) (g : ℝ → ℝ) :
    (∑ i ∈ range p, g (atom N p i)) =
      (p:ℝ) * g (localWeight p) + 2 * (g (-1) - g (localWeight p)) := by
  have h0 : 0 ∈ range p := mem_range.mpr (by omega)
  have h1 : N%p ∈ range p := mem_range.mpr (Nat.mod_lt _ (by omega))
  have hd : N%p ≠ 0 := mt Nat.dvd_of_mod_eq_zero hN
  let u := g (-1) - g (localWeight p)
  calc
    _ = ∑ i ∈ range p,
        (g (localWeight p) + (if i=0 then u else 0) + (if i=N%p then u else 0)) := by
      refine sum_congr rfl fun i hi => ?_
      simp only [atom,Nat.dvd_iff_mod_eq_zero,Nat.mod_eq_of_lt (mem_range.mp hi)]
      by_cases ha : i=0
      · have hb : i≠N%p := by omega
        rw [if_pos (.inl ha), if_pos ha, if_neg hb]
        unfold u
        ring
      by_cases hb : i=N%p
      · rw [if_pos (.inr hb),if_neg ha,if_pos hb]
        unfold u
        ring
      simp [ha,hb]
    _ = _ := by
      rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,card_range,
        sum_ite_eq',sum_ite_eq',if_pos h0,if_pos h1]
      unfold u
      ring

theorem atom_mean {N p : ℕ} (hp : 3 ≤ p) (hN : ¬ p ∣ N) :
    (∑ i ∈ range p, atom N p i) = 0 := by
  have ht : (2:ℝ)<p := by exact_mod_cast hp
  have h := atom_total hp hN (fun x => x)
  rw [h,localWeight]
  have ht0 : (p:ℝ)-2 ≠ 0 := sub_ne_zero.mpr ht.ne'
  field_simp
  ring

theorem atom_mean_square {N p : ℕ} (hp : 3 ≤ p) (hN : ¬ p ∣ N) :
    (∑ i ∈ range p, atom N p i * atom N p i) = p * localWeight p := by
  have ht : (2:ℝ)<p := by exact_mod_cast hp
  have h := atom_total hp hN (fun x => x*x)
  rw [h,localWeight]
  have ht0 : (p:ℝ)-2 ≠ 0 := sub_ne_zero.mpr ht.ne'
  field_simp
  ring

theorem averaged_products {n : ℕ} {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hd : (∏ p ∈ S, p) ∣ n)
    (f : ℕ → ℕ → ℝ) (hf : ∀ p ∈ S, ∀ i j, i%p=j%p → f p i=f p j) :
    (∑ i ∈ range n, ∏ p ∈ S, f p i) =
      n * ∏ p ∈ S, ((∑ i ∈ range p, f p i)/(p:ℝ)) := by
  obtain ⟨k,hk⟩ := hd
  have hp : (0:ℝ)<∏ p ∈ S, (p:ℝ) :=
    prod_pos fun p hp => Nat.cast_pos.mpr (hS p hp).pos
  rw [hk,repeat_period _ k (fun i => ∏ p ∈ S, f p i)
    (fun _ _ h => products_period f hf h), complete_products hS f hf,
    prod_div_distrib,Nat.cast_mul,Nat.cast_prod]
  field_simp
  ring



end GoldbachKernel
end

-- KernelOrthogonal.lean
section
/-! Tensorization over distinct prime divisors. For unequal squarefree
moduli there is a factor appearing only once. Its complete mean vanishes.
On the diagonal the local second moments give exactly weight d. -/

set_option autoImplicit false
namespace GoldbachKernel
open Finset

theorem product_expansion {d N n : ℕ} {S : Finset ℕ} (h : d.primeFactors ⊆ S) :
    K N d n = ∏ p ∈ S, if p ∈ d.primeFactors then atom N p n else 1 := by
  rw [prod_ite_mem,inter_eq_right.mpr h,K]

theorem prime_difference {d e : ℕ} (hd : Squarefree d) (he : Squarefree e) (hne : d ≠ e) :
    ∃ p, (p ∈ d.primeFactors ∧ p ∉ e.primeFactors) ∨
      (p ∉ d.primeFactors ∧ p ∈ e.primeFactors) := by
  by_contra! h
  apply hne
  have hs : d.primeFactors = e.primeFactors := by
    ext p
    have := h p
    tauto
  have ht := Nat.prod_primeFactors_of_squarefree hd
  rw [hs,Nat.prod_primeFactors_of_squarefree he] at ht
  exact ht.symm

theorem orthogonal {N d e : ℕ} (he : Even N) (hd : Squarefree d) (he' : Squarefree e)
    (hcd : d.Coprime N) (hce : e.Coprime N) :
    ∑ i ∈ range (d*e), K N d i * K N e i =
      if d=e then (d:ℝ)*e*weight d else 0 := by
  let S := (d*e).primeFactors
  have hs : S = d.primeFactors ∪ e.primeFactors := Nat.primeFactors_mul hd.ne_zero he'.ne_zero
  have hd' : d.primeFactors ⊆ S := by rw [hs]; exact subset_union_left
  have he'' : e.primeFactors ⊆ S := by rw [hs]; exact subset_union_right
  let f := fun (p i : ℕ) =>
    (if p ∈ d.primeFactors then atom N p i else 1) *
    (if p ∈ e.primeFactors then atom N p i else 1)
  have ht (i : ℕ) : K N d i * K N e i = ∏ p ∈ S, f p i := by
    rw [product_expansion hd',product_expansion he'']
    exact (prod_mul_distrib).symm
  have hf : ∀ p ∈ S, ∀ i j, i%p=j%p → f p i=f p j := by
    intro p _ i j h
    unfold f
    rw [atom_period (N:=N) h]
  simp_rw [ht]
  rw [averaged_products (S:=S) (fun _ h => Nat.prime_of_mem_primeFactors h)
    (Nat.prod_primeFactors_dvd _) f hf,Nat.cast_mul]
  by_cases hde : d=e
  · rw [if_pos hde]
    congr 1
    have hs' : S = d.primeFactors := by rw [hs,← hde,union_idempotent]
    rw [hs',weight]
    refine prod_congr rfl fun p hp => ?_
    have hv : p ∈ e.primeFactors := hde ▸ hp
    obtain ⟨h1,h2⟩ := prime_large he hcd hp
    simp only [f,if_pos hp,if_pos hv]
    have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
    rw [atom_mean_square h1 h2,mul_div_cancel_left₀ _ hp']
  · rw [if_neg hde]
    obtain ⟨p,hp⟩ := prime_difference hd he' hde
    have hp' : p ∈ S := by rw [hs,mem_union]; tauto
    have hf' : ∑ i ∈ range p, f p i = 0 := by
      rcases hp with ⟨ha,hb⟩|⟨ha,hb⟩
      · obtain ⟨h1,h2⟩ := prime_large he hcd ha
        simp only [f,if_pos ha,if_neg hb,mul_one]
        exact atom_mean h1 h2
      · obtain ⟨h1,h2⟩ := prime_large he hce hb
        simp only [f,if_neg ha,if_pos hb,one_mul]
        exact atom_mean h1 h2
    have hz : ∏ p ∈ S, ((∑ i ∈ range p, f p i)/(p:ℝ)) = 0 :=
      prod_eq_zero hp' (by rw [hf',zero_div])
    rw [hz,mul_zero]


end GoldbachKernel
end

-- HarmonicFiber.lean
section
set_option autoImplicit false
namespace GoldbachSieve
open Finset GoldbachKernel

/-- Ordered pairs in a finite box with a prescribed union of prime supports. -/
def box (Y : ℕ) (s : Finset ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 Y ×ˢ Icc 1 Y).filter (fun z => (z.1 * z.2).primeFactors = s)

noncomputable def reciprocal (z : ℕ × ℕ) : ℝ := (z.1 : ℝ)⁻¹ * (z.2 : ℝ)⁻¹

noncomputable def boxMass (Y : ℕ) (s : Finset ℕ) : ℝ :=
  ∑ z ∈ box Y s, reciprocal z

theorem reciprocal_nonneg (z : ℕ × ℕ) : 0 ≤ reciprocal z := by
  unfold reciprocal
  positivity

theorem box_mass_empty (Y : ℕ) : boxMass Y ∅ ≤ 1 := by
  have hs : box Y ∅ ⊆ {(1,1)} := by
    rintro ⟨a,b⟩ h
    obtain ⟨hab,hs⟩ := mem_filter.mp h
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    have ha' := (mem_Icc.mp ha).1
    have hb' := (mem_Icc.mp hb).1
    have he : a*b=1 := (Nat.primeFactors_eq_empty.mp hs).resolve_left
      (Nat.mul_pos ha' hb').ne'
    have ha1 : a = 1 := by nlinarith
    have hb1 : b = 1 := by nlinarith
    simp [ha1,hb1]
  refine (sum_le_sum_of_subset_of_nonneg hs (fun z _ _ => reciprocal_nonneg z)).trans ?_
  simp [reciprocal]

theorem box_remove {p a b Y : ℕ} {s : Finset ℕ} (hp : p.Prime) (hn : p ∉ s)
    (ha : a ∈ Icc 1 Y) (hb : b ∈ Icc 1 Y) (hs : (a*b).primeFactors = insert p s)
    (hd : p ∣ a) :
    (a/p,b) ∈ box Y (insert p s) ∪ box Y s := by
  have ha' : 0 < a := (mem_Icc.mp ha).1
  have hb' : 0 < b := (mem_Icc.mp hb).1
  have hq := Nat.div_pos (Nat.le_of_dvd ha' hd) hp.pos
  have hi : (a/p,b) ∈ Icc 1 Y ×ˢ Icc 1 Y :=
    mem_product.mpr ⟨mem_Icc.mpr ⟨hq,(Nat.div_le_self _ _).trans (mem_Icc.mp ha).2⟩,hb⟩
  have he : insert p (a/p*b).primeFactors = insert p s := by
    rw [show insert p (a/p*b).primeFactors = p.primeFactors ∪ (a/p*b).primeFactors by
      rw [hp.primeFactors]; ext i; simp, ← Nat.primeFactors_mul hp.ne_zero
      (Nat.mul_pos hq hb').ne', ← mul_assoc, Nat.mul_div_cancel' hd, hs]
  rcases em (p ∈ (a/p*b).primeFactors) with h | h
  · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hi,(insert_eq_of_mem h).symm.trans he⟩))
  · have h' := congrArg (fun t : Finset ℕ => t.erase p) he
    simp only [erase_insert h, erase_insert hn] at h'
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨hi,h'⟩))

theorem mass_union (s t : Finset (ℕ × ℕ)) :
    ∑ z ∈ s ∪ t, reciprocal z ≤ (∑ z ∈ s, reciprocal z) + (∑ z ∈ t, reciprocal z) := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg (fun z _ => reciprocal_nonneg z))

theorem box_recur {p : ℕ} {s : Finset ℕ} (hp : p.Prime) (hn : p ∉ s) (Y : ℕ) :
    boxMass Y (insert p s) ≤
      2*(p:ℝ)⁻¹*(boxMass Y (insert p s) + boxMass Y s) := by
  let l := fun z : ℕ × ℕ => (p*z.1,z.2)
  let r := fun z : ℕ × ℕ => (z.2,p*z.1)
  let T := box Y (insert p s) ∪ box Y s
  have hu : box Y (insert p s) ⊆ T.image l ∪ T.image r := by
    rintro ⟨a,b⟩ h
    obtain ⟨hab,hs⟩ := mem_filter.mp h
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    change (a*b).primeFactors = insert p s at hs
    have hd : p ∣ a*b := Nat.dvd_of_mem_primeFactors (by rw [hs]; simp)
    rcases hp.dvd_mul.mp hd with h|h
    · exact mem_union.mpr (.inl (mem_image.mpr ⟨(a/p,b),box_remove hp hn ha hb hs h,
        by simp [l,Nat.mul_div_cancel' h]⟩))
    · rw [mul_comm] at hs
      exact mem_union.mpr (.inr (mem_image.mpr ⟨(b/p,a),box_remove hp hn hb ha hs h,
        by simp [r,Nat.mul_div_cancel' h]⟩))
  have hl : ∑ z ∈ T.image l, reciprocal z = (p:ℝ)⁻¹ * ∑ z ∈ T, reciprocal z := by
    rw [sum_image, mul_sum]
    · refine sum_congr rfl ?_
      rintro ⟨a,b⟩ _
      simp only [l,reciprocal,Nat.cast_mul,mul_inv_rev]
      ring
    · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ h
      simp only [l,Prod.mk.injEq] at h
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left hp.pos h.1) h.2
  have hr : ∑ z ∈ T.image r, reciprocal z = (p:ℝ)⁻¹ * ∑ z ∈ T, reciprocal z := by
    rw [sum_image, mul_sum]
    · refine sum_congr rfl ?_
      rintro ⟨a,b⟩ _
      simp only [r,reciprocal,Nat.cast_mul,mul_inv_rev]
      ring
    · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ h
      simp only [r,Prod.mk.injEq] at h
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left hp.pos h.2) h.1
  refine (sum_le_sum_of_subset_of_nonneg hu (fun z _ _ => reciprocal_nonneg z)).trans
    ((mass_union _ _).trans ?_)
  rw [hl,hr, ← two_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (mass_union _ _) (by positivity)

theorem box_mass_bound {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime ∧ 2 < p) (Y : ℕ) :
    boxMass Y s ≤ ∏ p ∈ s, localWeight p := by
  induction s using Finset.induction_on with
  | empty => simpa using box_mass_empty Y
  | @insert p s hn ih =>
    obtain ⟨hp,h2⟩ := hs p (mem_insert_self p s)
    have h2' : 2 < (p:ℝ) := by exact_mod_cast h2
    have hi := ih (fun q hq => hs q (mem_insert_of_mem hq))
    have hb := box_recur hp hn Y
    rw [mul_assoc, ← div_eq_inv_mul, ← mul_div_assoc, le_div_iff₀ (by positivity)] at hb
    rw [prod_insert hn,localWeight,div_mul_eq_mul_div,le_div_iff₀ (by linarith)]
    linarith only [hi,hb]


end GoldbachSieve
end

-- HarmonicMass.lean
section
set_option autoImplicit false
namespace GoldbachSieve
open Finset GoldbachKernel

theorem squarefree_primes_product {s : Finset ℕ} (h : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hn ih =>
    have hp := h p (mem_insert_self _ _)
    have ht : ∀ q ∈ s, q.Prime := fun q hq => h q (mem_insert_of_mem hq)
    have hs := ih ht
    rw [prod_insert hn,Nat.squarefree_mul_iff]
    refine ⟨hp.coprime_iff_not_dvd.mpr ?_,hp.squarefree,hs⟩
    intro hd
    have hm := Nat.mem_primeFactors.mpr ⟨hp,hd,hs.ne_zero⟩
    rw [Nat.primeFactors_prod ht] at hm
    exact hn hm

def kernelOfPair (z : ℕ × ℕ) := ∏ p ∈ (z.1*z.2).primeFactors, p

theorem kernel_support (z : ℕ × ℕ) :
    (kernelOfPair z).primeFactors = (z.1*z.2).primeFactors :=
  Nat.primeFactors_prod (fun _ h => Nat.prime_of_mem_primeFactors h)

theorem kernel_in_indices {N Y : ℕ} {z : ℕ × ℕ}
    (hz : z ∈ ((Icc 1 Y).filter fun n => n.Coprime N) ×ˢ
      ((Icc 1 Y).filter fun n => n.Coprime N)) :
    kernelOfPair z ∈ indices N (Y^2) := by
  obtain ⟨ha,hb⟩ := mem_product.mp hz
  obtain ⟨hi,hc⟩ := mem_filter.mp ha
  obtain ⟨hj,hc'⟩ := mem_filter.mp hb
  obtain ⟨ha₁,ha₂⟩ := mem_Icc.mp hi
  obtain ⟨hb₁,hb₂⟩ := mem_Icc.mp hj
  have hs : Squarefree (kernelOfPair z) :=
    squarefree_primes_product (fun _ h => Nat.prime_of_mem_primeFactors h)
  have hd : kernelOfPair z ∣ z.1*z.2 := Nat.prod_primeFactors_dvd _
  have hle : z.1*z.2 ≤ Y^2 := by rw [pow_two]; exact Nat.mul_le_mul ha₂ hb₂
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hs.ne_zero,
    (Nat.le_of_dvd (Nat.mul_pos ha₁ hb₁) hd).trans hle⟩,hs,
    Nat.Coprime.of_dvd_left hd (Nat.coprime_mul_iff_left.mpr ⟨hc,hc'⟩)⟩

theorem odd_support {N d : ℕ} (he : Even N) (hc : d.Coprime N) :
    ∀ p ∈ d.primeFactors, p.Prime ∧ 2 < p := by
  intro p hp
  have h := Nat.prime_of_mem_primeFactors hp
  have hn := h.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left
    (Nat.dvd_of_mem_primeFactors hp) hc)
  refine ⟨h,lt_of_le_of_ne h.two_le ?_⟩
  rintro rfl
  exact hn (even_iff_two_dvd.mp he)

theorem harm_sq_le {N Y : ℕ} (he : Even N) :
    (harm N Y)^2 ≤ ∑ d ∈ indices N (Y^2), weight d := by
  let t := (Icc 1 Y).filter fun n => n.Coprime N
  have heq : (harm N Y)^2 = ∑ z ∈ t ×ˢ t, reciprocal z := by
    rw [pow_two,sum_product]
    exact sum_mul_sum t t (fun n => (n:ℝ)⁻¹) (fun n => (n:ℝ)⁻¹)
  have hmap : ∀ z ∈ t ×ˢ t, kernelOfPair z ∈ indices N (Y^2) :=
    fun _ h => kernel_in_indices h
  rw [heq, ← sum_fiberwise_of_maps_to hmap]
  apply sum_le_sum
  intro d hd
  have hc := (mem_filter.mp hd).2.2
  have hsub : ((t ×ˢ t).filter (fun z => kernelOfPair z = d)) ⊆ box Y d.primeFactors := by
    intro z hz
    obtain ⟨ht,hz⟩ := mem_filter.mp hz
    obtain ⟨ha,hb⟩ := mem_product.mp ht
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp hb).1⟩,
      (kernel_support z).symm.trans (congrArg Nat.primeFactors hz)⟩
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => reciprocal_nonneg z)).trans
    (box_mass_bound (odd_support he hc) Y)


end GoldbachSieve
end

-- SieveBound.lean
section
set_option autoImplicit false
namespace GoldbachSieve
open Finset GoldbachKernel

theorem normality {N : ℕ} (he : Even N) : Orth N :=
  fun _ _ hd he' hcd hce => orthogonal he hd he' hcd hce

theorem scale {D : ℕ} (hD : 4096 ≤ D) :
    ∃ Y : ℕ, 2 ≤ Y ∧ Y^12 ≤ D ∧ Y^2 < D ∧ Real.log (2*(D:ℝ)) ≤ 25*Real.log Y := by
  let k := Nat.log 4096 D
  let Y := 2^k
  have hk : 1 ≤ k := Nat.log_pos (by decide) hD
  have hY : 2 ≤ Y := Nat.le_self_pow (by omega) _
  have heq : Y^12 = 4096^k := by
    unfold Y
    rw [← pow_mul,Nat.mul_comm,pow_mul]; rfl
  have hle : Y^12 ≤ D := by rw [heq]; exact Nat.pow_log_le_self _ (by omega)
  have hhi : D < 4096*Y^12 := by
    rw [heq,mul_comm,← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) _
  have hlog : 2*D ≤ Y^25 := by
    have h' : 8192 ≤ Y^13 := Nat.pow_le_pow_left hY 13
    have h'' := Nat.mul_le_mul_right (Y^12) h'
    rw [← pow_add] at h''
    norm_num at h''
    omega
  refine ⟨Y,hY,hle,(Nat.pow_lt_pow_right hY (show 2 < 12 by decide)).trans_le hle,?_⟩
  have hu := Real.log_le_log (by positivity : (0:ℝ) < 2*D)
    (show 2*(D:ℝ) ≤ (Y:ℝ)^25 by exact_mod_cast hlog)
  rw [Real.log_pow] at hu
  norm_num at hu
  exact hu

theorem mass_lower {N D Y : ℕ} (hn : 0 < N) (he : Even N)
    (hy : 2 ≤ Y) (hl : Real.log (2*(D:ℝ)) ≤ 25*Real.log Y) (hD : 1 ≤ D) :
    Real.log (2*(D:ℝ))^2 ≤ 625*(fac N)^2*mass N (Y^2) := by
  have hh := log_le_harm hn (show 1 ≤ Y by omega)
  have ha : (harm N Y)^2 ≤ mass N (Y^2) := harm_sq_le he
  have hp := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*D by omega) : (1:ℝ) ≤ 2*D)
  calc
    _ ≤ (25 * (fac N * harm N Y))^2 :=
      pow_le_pow_left₀ hp (hl.trans (mul_le_mul_of_nonneg_left hh (by norm_num))) 2
    _ = 625*(fac N)^2*(harm N Y)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ha (by positivity)

theorem energy_bound {N D Y : ℕ} (he : Even N) (hy : 2 ≤ Y) (hd : Y^12 ≤ D)
    {S : Finset ℕ} (hs : S ⊆ range (2*D+1))
    (hf : ∀ i ∈ S, probe N (Y^2) i = mass N (Y^2)) :
    (S.card:ℝ)*mass N (Y^2) ≤ 4*D := by
  have h₁ := upper_raw he (normality he) hs hf
  have h₂ : 1 ≤ mass N (Y^2) := one_le_mass _ (by nlinarith)
  have h₃ : (Y:ℝ)^12 ≤ D := by exact_mod_cast hd
  have h₄ : 1 ≤ (Y:ℝ)^(12:ℕ) := one_le_pow₀ (by exact_mod_cast (show 1 ≤ Y by omega))
  push_cast at h₁
  apply le_of_mul_le_mul_right _ (show 0 < mass N (Y^2) by linarith only [h₂])
  linarith only [h₁,h₃, mul_le_mul_of_nonneg_right (h₄.trans h₃)
    (show 0 ≤ mass N (Y^2) by linarith only [h₂]),
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (D:ℝ) by positivity)]

theorem sieve_bound {N D : ℕ} (hn : 0 < N) (he : Even N) (hd : 4096 ≤ D)
    {S : Finset ℕ} (hs : S ⊆ range (2*D+1))
    (hf : ∀ i ∈ S, ∀ Z < D, probe N Z i = mass N Z) :
    (S.card:ℝ)*Real.log (2*(D:ℝ))^2 ≤ 2500*D*(fac N)^2 := by
  obtain ⟨Y,hy,hle,hlt,hl⟩ := scale hd
  have hu := energy_bound he hy hle hs (fun i hi => hf i hi _ hlt)
  have hv := mass_lower hn he hy hl (by omega)
  linarith only [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) S.card),
    mul_le_mul_of_nonneg_right hu (sq_nonneg (fac N))]


end GoldbachSieve
end

-- SingleAtom.lean
section
/-! The local sieve excludes one residue chosen separately for each prime. -/
set_option autoImplicit false
namespace GoldbachSingle
open Finset GoldbachSieve

noncomputable def localWeight (p : ℕ) : ℝ := 1 / ((p:ℝ)-1)
noncomputable def weight (d : ℕ) : ℝ := ∏ p ∈ d.primeFactors, localWeight p
noncomputable def atom (a : ℕ → ℕ) (p n : ℕ) : ℝ :=
  if n%p=a p%p then -1 else localWeight p
noncomputable def K (a : ℕ → ℕ) (d n : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, atom a p n
noncomputable def mass (r Z : ℕ) := ∑ d ∈ indices r Z, weight d
noncomputable def probe (a : ℕ → ℕ) (r Z i : ℕ) := ∑ d ∈ indices r Z, K a d i

theorem local_pos {p : ℕ} (hp : 2 ≤ p) : 0 < localWeight p := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp
  unfold localWeight
  exact div_pos (by norm_num) (by linarith)

theorem weight_nonneg (d : ℕ) : 0 ≤ weight d := by
  apply prod_nonneg
  exact fun _ h => (local_pos (Nat.prime_of_mem_primeFactors h).two_le).le

theorem one_le_mass (r : ℕ) {Z : ℕ} (hz : 1 ≤ Z) : 1 ≤ mass r Z := by
  have h : 1 ∈ indices r Z := by simp [indices,hz]
  have hle := single_le_sum (f:=weight) (fun d _ => weight_nonneg d) h
  simpa [weight,mass] using hle

theorem atom_period {i j p : ℕ} {a : ℕ → ℕ} (h : i%p=j%p) : atom a p i = atom a p j := by
  simp only [atom,h]

theorem K_period {i j d : ℕ} {a : ℕ → ℕ} (h : i%d=j%d) : K a d i = K a d j := by
  refine prod_congr rfl fun p hp => ?_
  exact atom_period (Nat.ModEq.of_dvd (Nat.dvd_of_mem_primeFactors hp) h)

theorem atom_abs {p : ℕ} (hp : 2 ≤ p) (a : ℕ → ℕ) (n : ℕ) : |atom a p n| ≤ p := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp
  unfold atom
  split
  · rw [abs_neg, abs_one]; linarith
  · rw [abs_of_pos (local_pos hp),localWeight,div_le_iff₀ (by linarith)]
    nlinarith

theorem K_abs {d : ℕ} (a : ℕ → ℕ) (hd : Squarefree d) (n : ℕ) : |K a d n| ≤ d := by
  rw [K,Finset.abs_prod]
  calc
    _ ≤ ∏ p ∈ d.primeFactors, (p:ℝ) :=
      prod_le_prod (fun _ _ => abs_nonneg _)
        (fun _ hp => atom_abs (Nat.prime_of_mem_primeFactors hp).two_le _ _)
    _ = d := by rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd]

theorem atom_total {p : ℕ} (a : ℕ → ℕ) (hp : 2 ≤ p) (g : ℝ → ℝ) :
    (∑ i ∈ range p, g (atom a p i)) =
      (p:ℝ) * g (localWeight p) + (g (-1) - g (localWeight p)) := by
  have h1 : a p%p ∈ range p := mem_range.mpr (Nat.mod_lt _ (by omega))
  let u := g (-1) - g (localWeight p)
  calc
    _ = ∑ i ∈ range p,
        (g (localWeight p) + (if i=a p%p then u else 0)) := by
      refine sum_congr rfl fun i hi => ?_
      simp only [atom,Nat.mod_eq_of_lt (mem_range.mp hi)]
      split <;> simp [u]
    _ = _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_range,sum_ite_eq',if_pos h1]

theorem atom_mean {p : ℕ} (a : ℕ → ℕ) (hp : 2 ≤ p) :
    (∑ i ∈ range p, atom a p i) = 0 := by
  have ht : (1:ℝ)<p := by exact_mod_cast hp
  have h := atom_total a hp (fun x => x)
  rw [h,localWeight]
  have ht0 : (p:ℝ)-1 ≠ 0 := sub_ne_zero.mpr ht.ne'
  field_simp

theorem atom_mean_square {p : ℕ} (a : ℕ → ℕ) (hp : 2 ≤ p) :
    (∑ i ∈ range p, atom a p i * atom a p i) = p * localWeight p := by
  have ht : (1:ℝ)<p := by exact_mod_cast hp
  have h := atom_total a hp (fun x => x*x)
  rw [h,localWeight]
  have ht0 : (p:ℝ)-1 ≠ 0 := sub_ne_zero.mpr ht.ne'
  field_simp
  ring



end GoldbachSingle
end

-- SingleMass.lean
section
/-! Grouping the harmonic sum by the set of primes dividing each integer. -/
set_option autoImplicit false
namespace GoldbachSingle
open Finset GoldbachSieve

def box (Y : ℕ) (s : Finset ℕ) : Finset ℕ :=
  (Icc 1 Y).filter (fun n => n.primeFactors = s)

noncomputable def boxMass (Y : ℕ) (s : Finset ℕ) : ℝ :=
  ∑ n ∈ box Y s, (n:ℝ)⁻¹

theorem box_mass_empty (Y : ℕ) : boxMass Y ∅ ≤ 1 := by
  have hs : box Y ∅ ⊆ {1} := by
    intro n h
    obtain ⟨hi,hm⟩ := mem_filter.mp h
    have h1 := (mem_Icc.mp hi).1
    exact mem_singleton.mpr ((Nat.primeFactors_eq_empty.mp hm).resolve_left (by omega))
  refine (sum_le_sum_of_subset_of_nonneg hs
    (f:=fun n : ℕ => (n:ℝ)⁻¹) (fun n _ _ => by positivity)).trans ?_
  simp

theorem box_remove {p n Y : ℕ} {s : Finset ℕ} (hp : p.Prime) (hn : p ∉ s)
    (ha : n ∈ Icc 1 Y) (hs : n.primeFactors = insert p s)
    (hd : p ∣ n) :
    n/p ∈ box Y (insert p s) ∪ box Y s := by
  have ha' : 0 < n := (mem_Icc.mp ha).1
  have hq := Nat.div_pos (Nat.le_of_dvd ha' hd) hp.pos
  have hi : n/p ∈ Icc 1 Y := mem_Icc.mpr ⟨hq,(Nat.div_le_self _ _).trans (mem_Icc.mp ha).2⟩
  have he : insert p (n/p).primeFactors = insert p s := by
    rw [show insert p (n/p).primeFactors = p.primeFactors ∪ (n/p).primeFactors by
      rw [hp.primeFactors]; ext i; simp, ← Nat.primeFactors_mul hp.ne_zero hq.ne',
      Nat.mul_div_cancel' hd, hs]
  rcases em (p ∈ (n/p).primeFactors) with h | h
  · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hi,(insert_eq_of_mem h).symm.trans he⟩))
  · have h' := congrArg (fun t : Finset ℕ => t.erase p) he
    simp only [erase_insert h, erase_insert hn] at h'
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨hi,h'⟩))

theorem box_recur {p : ℕ} {s : Finset ℕ} (hp : p.Prime) (hn : p ∉ s) (Y : ℕ) :
    boxMass Y (insert p s) ≤
      (p:ℝ)⁻¹*(boxMass Y (insert p s) + boxMass Y s) := by
  let T := box Y (insert p s) ∪ box Y s
  have hu : box Y (insert p s) ⊆ T.image (fun n => p*n) := by
    intro n h
    obtain ⟨ha,hs⟩ := mem_filter.mp h
    have hd : p ∣ n := Nat.dvd_of_mem_primeFactors (by rw [hs]; simp)
    exact mem_image.mpr ⟨n/p,box_remove hp hn ha hs hd, Nat.mul_div_cancel' hd⟩
  have hl : ∑ n ∈ T.image (fun n => p*n), (n:ℝ)⁻¹ = (p:ℝ)⁻¹ * ∑ n ∈ T, (n:ℝ)⁻¹ := by
    rw [sum_image, mul_sum]
    · refine sum_congr rfl fun n _ => ?_
      rw [Nat.cast_mul,mul_inv]
    · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h
  refine (sum_le_sum_of_subset_of_nonneg hu
    (f:=fun n : ℕ => (n:ℝ)⁻¹) (fun n _ _ => by positivity)).trans ?_
  rw [hl]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold boxMass
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg (fun n _ => by positivity))

theorem box_mass_bound {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (Y : ℕ) :
    boxMass Y s ≤ ∏ p ∈ s, localWeight p := by
  induction s using Finset.induction_on with
  | empty => simpa using box_mass_empty Y
  | @insert p s hn ih =>
    have hp := hs p (mem_insert_self p s)
    have h2 : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
    have hi := ih (fun q hq => hs q (mem_insert_of_mem hq))
    have hb := box_recur hp hn Y
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)] at hb
    rw [prod_insert hn,localWeight,div_mul_eq_mul_div,le_div_iff₀ (by linarith)]
    linarith only [hi,hb]

def rad (n : ℕ) := ∏ p ∈ n.primeFactors, p

theorem rad_in_indices {N Y n : ℕ}
    (hn : n ∈ (Icc 1 Y).filter fun i => i.Coprime N) : rad n ∈ indices N Y := by
  obtain ⟨hi,hc⟩ := mem_filter.mp hn
  obtain ⟨hl,hu⟩ := mem_Icc.mp hi
  have hs : Squarefree (rad n) :=
    squarefree_primes_product (fun _ h => Nat.prime_of_mem_primeFactors h)
  have hd : rad n ∣ n := Nat.prod_primeFactors_dvd _
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hs.ne_zero,
    (Nat.le_of_dvd hl hd).trans hu⟩,hs,Nat.Coprime.of_dvd_left hd hc⟩

theorem harm_le (N Y : ℕ) : harm N Y ≤ mass N Y := by
  let t := (Icc 1 Y).filter fun n => n.Coprime N
  have hmap : ∀ n ∈ t, rad n ∈ indices N Y := fun _ h => rad_in_indices h
  rw [harm,mass, ← sum_fiberwise_of_maps_to hmap]
  refine sum_le_sum fun d _ => ?_
  have hsub : (t.filter (fun n => rad n = d)) ⊆ box Y d.primeFactors := by
    intro n hn
    obtain ⟨ht,hn⟩ := mem_filter.mp hn
    have hs : (rad n).primeFactors = n.primeFactors :=
      Nat.primeFactors_prod (fun _ h => Nat.prime_of_mem_primeFactors h)
    exact mem_filter.mpr ⟨(mem_filter.mp ht).1,hs.symm.trans (congrArg Nat.primeFactors hn)⟩
  exact (sum_le_sum_of_subset_of_nonneg hsub (f:=fun n : ℕ => (n:ℝ)⁻¹)
    (fun n _ _ => by positivity)).trans (box_mass_bound (fun _ h => Nat.prime_of_mem_primeFactors h) Y)


end GoldbachSingle
end

-- SingleEnergy.lean
section
set_option autoImplicit false
namespace GoldbachSingle
open Finset GoldbachSieve

theorem product_expansion {d n : ℕ} {a : ℕ → ℕ} {S : Finset ℕ} (h : d.primeFactors ⊆ S) :
    K a d n = ∏ p ∈ S, if p ∈ d.primeFactors then atom a p n else 1 := by
  rw [prod_ite_mem,inter_eq_right.mpr h,K]

theorem orthogonal {d e : ℕ} (a : ℕ → ℕ) (hd : Squarefree d) (he' : Squarefree e)
    :
    ∑ i ∈ range (d*e), K a d i * K a e i =
      if d=e then (d:ℝ)*e*weight d else 0 := by
  let S := (d*e).primeFactors
  have hs : S = d.primeFactors ∪ e.primeFactors := Nat.primeFactors_mul hd.ne_zero he'.ne_zero
  have hd' : d.primeFactors ⊆ S := by rw [hs]; exact subset_union_left
  have he'' : e.primeFactors ⊆ S := by rw [hs]; exact subset_union_right
  let f := fun (p i : ℕ) =>
    (if p ∈ d.primeFactors then atom a p i else 1) *
    (if p ∈ e.primeFactors then atom a p i else 1)
  have ht (i : ℕ) : K a d i * K a e i = ∏ p ∈ S, f p i := by
    rw [product_expansion hd',product_expansion he'']
    exact (prod_mul_distrib).symm
  have hf : ∀ p ∈ S, ∀ i j, i%p=j%p → f p i=f p j := by
    intro p _ i j h
    unfold f
    rw [atom_period (a:=a) h]
  simp_rw [ht]
  rw [GoldbachKernel.averaged_products (S:=S) (fun _ h => Nat.prime_of_mem_primeFactors h)
    (Nat.prod_primeFactors_dvd _) f hf,Nat.cast_mul]
  by_cases hde : d=e
  · rw [if_pos hde]
    congr 1
    have hs' : S = d.primeFactors := by rw [hs,← hde,union_idempotent]
    rw [hs',weight]
    refine prod_congr rfl fun p hp => ?_
    have hv : p ∈ e.primeFactors := hde ▸ hp
    have h1 := (Nat.prime_of_mem_primeFactors hp).two_le
    simp only [f,if_pos hp,if_pos hv]
    have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
    rw [atom_mean_square a h1,mul_div_cancel_left₀ _ hp']
  · rw [if_neg hde]
    obtain ⟨p,hp⟩ := GoldbachKernel.prime_difference hd he' hde
    have hp' : p ∈ S := by rw [hs,mem_union]; tauto
    have hf' : ∑ i ∈ range p, f p i = 0 := by
      rcases hp with ⟨ha,hb⟩|⟨ha,hb⟩
      · have h1 := (Nat.prime_of_mem_primeFactors ha).two_le
        simp only [f,if_pos ha,if_neg hb,mul_one]
        exact atom_mean a h1
      · have h1 := (Nat.prime_of_mem_primeFactors hb).two_le
        simp only [f,if_neg ha,if_pos hb,one_mul]
        exact atom_mean a h1
    have hz : ∏ p ∈ S, ((∑ i ∈ range p, f p i)/(p:ℝ)) = 0 :=
      prod_eq_zero hp' (by rw [hf',zero_div])
    rw [hz,mul_zero]



theorem cross {N Z d e : ℕ} (a : ℕ → ℕ)
    (hd : d ∈ indices N Z) (he' : e ∈ indices N Z) (L : ℕ) :
    ∑ i ∈ range L, K a d i * K a e i ≤
      (L:ℝ)*(if d=e then weight d else 0) + (Z:ℝ)^4 := by
  obtain ⟨di,ds,_⟩ := mem_filter.mp hd
  obtain ⟨ei,es,_⟩ := mem_filter.mp he'
  obtain ⟨dp,dz⟩ := mem_Icc.mp di
  obtain ⟨ep,ez⟩ := mem_Icc.mp ei
  have hc : (0:ℝ) ≤ if d=e then weight d else 0 := ite_nonneg (weight_nonneg d) le_rfl
  have hz : ((d*e:ℕ):ℝ) ≤ (Z:ℝ)^2 := by
    rw [pow_two]
    exact_mod_cast Nat.mul_le_mul dz ez
  have hp : ∀ i j : ℕ, i%(d*e)=j%(d*e) → K a d i * K a e i = K a d j * K a e j := by
    intro i j h
    rw [K_period (d:=d) (Nat.ModEq.of_dvd (dvd_mul_right d e) h),
      K_period (d:=e) (Nat.ModEq.of_dvd (dvd_mul_left e d) h)]
  have ha (i : ℕ) : K a d i * K a e i ≤ (Z:ℝ)^2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    rw [Nat.cast_mul] at hz
    exact (mul_le_mul (K_abs a ds i) (K_abs a es i) (abs_nonneg _) (by positivity)).trans hz
  have hs : (∑ i ∈ range (d*e), K a d i * K a e i) =
      ((d*e:ℕ):ℝ) * (if d=e then weight d else 0) := by
    rw [orthogonal a ds es,Nat.cast_mul,mul_ite,mul_zero]
  refine (partial_period (f:=fun i => K a d i * K a e i) (Nat.mul_pos dp ep)
    hc (sq_nonneg (Z:ℝ)) hp ha hs L).trans ?_
  apply add_le_add le_rfl
  exact (mul_le_mul_of_nonneg_right hz (sq_nonneg _)).trans_eq (by ring)

theorem energy {N : ℕ} (a : ℕ → ℕ) (Z L : ℕ) :
    ∑ i ∈ range L, (probe a N Z i)^2 ≤ (L:ℝ)*mass N Z + (Z:ℝ)^6 := by
  let S := indices N Z
  have hsum : (∑ i ∈ range L, (probe a N Z i)^2) =
      ∑ d ∈ S, ∑ e ∈ S, ∑ i ∈ range L, K a d i * K a e i := by
    simp only [probe,pow_two,sum_mul,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun e _ => sum_congr rfl fun i _ => mul_comm _ _
  rw [hsum]
  have hd (d : ℕ) (hd : d ∈ S) :
      ∑ e ∈ S, ∑ i ∈ range L, K a d i * K a e i ≤
        L * weight d + S.card * (Z:ℝ)^4 := by
    have h := sum_le_sum (s:=S) (fun _ h => cross a hd h L)
    rw [sum_add_distrib,← mul_sum,sum_ite_eq,if_pos hd,sum_const,nsmul_eq_mul] at h
    exact h
  refine (sum_le_sum hd).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  refine add_le_add le_rfl ?_
  have h : (S.card:ℝ) ≤ (Z:ℝ) := by exact_mod_cast indices_card N Z
  calc
    _ ≤ (Z:ℝ)*(Z* (Z:ℝ)^4) := by gcongr
    _ = _ := by ring

theorem upper_raw {N L Z : ℕ} (a : ℕ → ℕ)
    {S : Finset ℕ} (hs : S ⊆ range L)
    (hf : ∀ i ∈ S, probe a N Z i = mass N Z) :
    (S.card:ℝ)*(mass N Z)^2 ≤ L*mass N Z + (Z:ℝ)^6 := by
  calc
    _ = ∑ _i ∈ S, (mass N Z)^2 := by rw [sum_const,nsmul_eq_mul]
    _ = ∑ i ∈ S, (probe a N Z i)^2 := sum_congr rfl (fun i hi => by rw [hf i hi])
    _ ≤ ∑ i ∈ range L, (probe a N Z i)^2 :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := energy a Z L



end GoldbachSingle
end

-- SingleBound.lean
section
set_option autoImplicit false
namespace GoldbachSingle
open Finset GoldbachSieve

theorem single_energy {M Y r : ℕ} {a : ℕ → ℕ}
    (hy : 2 ≤ Y) (hd : Y^12 ≤ M)
    {S : Finset ℕ} (hs : S ⊆ range (2*M+2))
    (hf : ∀ i ∈ S, probe a r Y i = mass r Y) :
    (S.card:ℝ)*mass r Y ≤ 5*M := by
  have h₁ := upper_raw a hs hf
  have h₂ : 1 ≤ mass r Y := one_le_mass _ (by omega)
  have h₃ : (Y:ℝ)^6 ≤ M := by
    exact_mod_cast (Nat.pow_le_pow_right (by omega : 0 < Y) (show 6 ≤ 12 by decide)).trans hd
  have h₄ : 1 ≤ (M:ℝ) := by exact_mod_cast (Nat.one_le_pow 12 Y (by omega)).trans hd
  push_cast at h₁
  apply le_of_mul_le_mul_right _ (show 0 < mass r Y by linarith only [h₂])
  linarith only [h₁,h₃, mul_le_mul_of_nonneg_right h₄
    (show 0 ≤ mass r Y by linarith only [h₂]),
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (M:ℝ) by positivity)]

theorem single_bound {M r : ℕ} {a : ℕ → ℕ} (hr : 0 < r) (hm : 1 ≤ M)
    {S : Finset ℕ} (hs : S ⊆ range (2*M+2))
    (hf : ∀ i ∈ S, ∀ Z < M, probe a r Z i = mass r Z) :
    (S.card:ℝ)*Real.log (2*(M:ℝ)) ≤ 125*M*fac r := by
  have hfr := one_le_fac r
  have hfr' : 0 ≤ fac r := zero_le_one.trans hfr
  by_cases hl : 4096 ≤ M
  · obtain ⟨Y,hy,hle,hlt,hlog⟩ := scale hl
    have hy' : Y < M := lt_of_le_of_lt (by nlinarith : Y ≤ Y^2) hlt
    have h := single_energy (r:=r) (a:=a) hy hle hs (fun i hi => hf i hi _ hy')
    have hb := (log_le_harm hr (show 1 ≤ Y by omega)).trans
      (mul_le_mul_of_nonneg_left (harm_le r Y) hfr')
    have hx := hlog.trans (mul_le_mul_of_nonneg_left hb (by norm_num))
    linarith only [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) S.card),
      mul_le_mul_of_nonneg_right h hfr']
  have hcard : (S.card:ℝ) ≤ 4*M := by
    have h := card_le_card hs
    rw [card_range] at h
    exact_mod_cast (show S.card ≤ 4*M by omega)
  have hx : 2*(M:ℝ) ≤ (2:ℝ)^13 := by exact_mod_cast (show 2*M ≤ 2^13 by omega)
  have hlog := Real.log_le_log (by positivity : (0:ℝ)<2*M) hx
  rw [Real.log_pow] at hlog
  have ht : Real.log (2*(M:ℝ)) ≤ 13 := by
    norm_num at hlog
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) S.card),hcard,
    mul_le_mul_of_nonneg_left hfr (Nat.cast_nonneg (α:=ℝ) M),Nat.cast_nonneg (α:=ℝ) M]


end GoldbachSingle
end

-- SingleIndices.lean
section
set_option autoImplicit false
namespace GoldbachSingle
open Finset GoldbachSieve

noncomputable def bad (r c p : ℕ) : ℕ := ((r:ZMod p)⁻¹ * -(c:ZMod p)).val

theorem bad_dvd {p r c i : ℕ} (hp : p.Prime) (hc : p.Coprime r)
    (hi : i%p=bad r c p%p) : p ∣ c + r*i := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hi' := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hi
  rw [bad,ZMod.natCast_zmod_val] at hi'
  rw [← ZMod.natCast_zmod_eq_zero_iff_dvd, Nat.cast_add,Nat.cast_mul,hi',
    ← mul_assoc,ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr hc.symm),
    one_mul,add_neg_cancel]

theorem congruence_probe {p r b Z : ℕ} (hp : p.Prime) (hz : Z < p)
    (hb : p%r=b%r) :
    probe (bad r (b%r)) r Z (p/r) = mass r Z := by
  refine sum_congr rfl fun d hd => ?_
  refine prod_congr rfl fun q hq => ?_
  obtain ⟨hi,_,hc⟩ := mem_filter.mp hd
  obtain ⟨hl,hu⟩ := mem_Icc.mp hi
  have hdiv := Nat.dvd_of_mem_primeFactors hq
  have hle : q ≤ Z := (Nat.le_of_dvd hl hdiv).trans hu
  have hqp := Nat.prime_of_mem_primeFactors hq
  apply if_neg
  intro he
  have hdv := bad_dvd hqp (Nat.Coprime.of_dvd_left hdiv hc) he
  rw [← hb,Nat.mod_add_div] at hdv
  exact (show q ≠ p by omega) ((Nat.prime_dvd_prime_iff_eq hqp hp).mp hdv)

theorem progress_to_indices {D r b : ℕ} (hr : 0 < r)
    {P : Finset ℕ} (hp : ∀ p ∈ P, D ≤ p ∧ p ≤ 2*D ∧ p.Prime) :
    ∃ S : Finset ℕ, S ⊆ range (2*(D/r)+2) ∧
      S.card=(P.filter (fun p => p%r=b%r)).card ∧
      ∀ i ∈ S, ∀ Z < D/r, probe (bad r (b%r)) r Z i = mass r Z := by
  let U := P.filter (fun p => p%r=b%r)
  refine ⟨U.image (fun p => p/r),?_,card_image_of_injOn ?_,?_⟩
  · intro i hi
    obtain ⟨p,hm,rfl⟩ := mem_image.mp hi
    have hle := (hp p (mem_filter.mp hm).1).2.1
    have hd := Nat.mod_add_div D r
    have hlt := Nat.mod_lt D hr
    apply mem_range.mpr
    rw [Nat.div_lt_iff_lt_mul hr]
    nlinarith
  · intro p hm q hn he
    have h₁ := (mem_filter.mp hm).2
    have h₂ := (mem_filter.mp hn).2
    change p/r=q/r at he
    have eq := Nat.mod_add_div p r
    rwa [h₁,he,← h₂,Nat.mod_add_div,eq_comm] at eq
  · intro i hi Z hZ
    obtain ⟨p,hm,rfl⟩ := mem_image.mp hi
    obtain ⟨hn,hb⟩ := mem_filter.mp hm
    obtain ⟨hl,_,hprime⟩ := hp p hn
    exact congruence_probe hprime (hZ.trans_le ((Nat.div_le_self _ _).trans hl)) hb


end GoldbachSingle
end

-- LinearProgression.lean
section
set_option autoImplicit false
namespace GoldbachSieve
open Finset

/-- Single-progression upper bound valid for every positive modulus, without
a coprimality condition on the residue or an asymptotic threshold. -/
theorem linear_general_bound {D r : ℕ} (b : ℕ) (hr : 0 < r) (hrD : r ≤ D)
    (P : Finset ℕ) (hp : ∀ p ∈ P, D ≤ p ∧ p ≤ 2*D ∧ p.Prime) :
    (((P.filter (fun p => p%r=b%r)).card:ℝ)*Real.log ((D:ℝ)/r)) * r ≤
      125*D*fac r := by
  obtain ⟨S,hs,hc,hf⟩ := GoldbachSingle.progress_to_indices (b:=b) hr hp
  have hm := Nat.div_pos hrD hr
  have hbound := GoldbachSingle.single_bound hr hm hs hf
  have hi : (0:ℝ)<r := by exact_mod_cast hr
  have hd : (0:ℝ)<D := by exact_mod_cast hr.trans_le hrD
  have h : D ≤ 2*(D/r)*r := by
    have h₁ := Nat.mod_add_div D r
    have h₂ := Nat.mod_lt D hr
    nlinarith
  have h₁ := Real.log_le_log (div_pos hd hi)
    ((div_le_iff₀ hi).mpr (show (D:ℝ) ≤ 2*(↑(D/r:ℕ):ℝ)*r by exact_mod_cast h))
  have h₂ : (↑(D/r:ℕ):ℝ)*r ≤ D := by exact_mod_cast (Nat.div_mul_le_self D r)
  rw [← hc]
  refine (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg S.card)).trans hbound) hi.le).trans ?_
  linarith only [mul_le_mul_of_nonneg_right h₂ (zero_le_one.trans (one_le_fac r))]

theorem linear_prime_bound {D r : ℕ} (b : ℕ) (hr : r.Prime) (hrD : r ≤ D)
    (P : Finset ℕ) (hp : ∀ p ∈ P, D ≤ p ∧ p ≤ 2*D ∧ p.Prime) :
    (((P.filter (fun p => p%r=b%r)).card:ℝ)*Real.log ((D:ℝ)/r)) * r ≤
      250*D := by
  refine (linear_general_bound b hr.pos hrD P hp).trans ?_
  have h : fac r ≤ 2 := by
    rw [fac,hr.primeFactors,prod_singleton]
    have h₂ : (2:ℝ) ≤ r := by exact_mod_cast hr.two_le
    rw [div_le_iff₀ (by linarith)]
    linarith
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) D)]

theorem linear_general : ∃ L : ℕ, ∀ D r b : ℕ, L ≤ D → 0 < r → r ≤ D →
    ∀ P : Finset ℕ, (∀ p ∈ P, D ≤ p ∧ p ≤ 2*D ∧ p.Prime) →
      (((P.filter (fun p => p%r=b%r)).card:ℝ)*Real.log ((D:ℝ)/r)) * r ≤ 5000*D*fac r := by
  refine ⟨0,?_⟩
  intro D r b _ hr hD P hp
  refine (linear_general_bound b hr hD P hp).trans ?_
  have h := mul_nonneg (Nat.cast_nonneg (α:=ℝ) D) (zero_le_one.trans (one_le_fac r))
  linarith only [h]

theorem linear_progression : ∃ L : ℕ, ∀ D r b : ℕ, L ≤ D → r.Prime → r ≤ D →
    ∀ P : Finset ℕ, (∀ p ∈ P, D ≤ p ∧ p ≤ 2*D ∧ p.Prime) →
      (((P.filter (fun p => p%r=b%r)).card:ℝ)*Real.log ((D:ℝ)/r)) * r ≤ 10000*D := by
  refine ⟨0,?_⟩
  intro D r b _ hr hD P hp
  refine (linear_prime_bound b hr hD P hp).trans ?_
  linarith only [Nat.cast_nonneg (α:=ℝ) D]





end GoldbachSieve
end

-- BandPrimorial.lean
section
set_option autoImplicit false
namespace GoldbachSieve
open Finset

theorem log_primes_le {Y : ℝ} (hy : 0 ≤ Y)
    {S : Finset ℕ} (hs : ∀ r ∈ S, Nat.Prime r ∧ (r:ℝ) ≤ Y) :
    ∑ r ∈ S, Real.log r ≤ 2*Y*Real.log 2 := by
  have hs' : S ⊆ (range (⌊Y⌋₊+1)).filter Nat.Prime := fun r hr =>
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hs r hr).2)), (hs r hr).1⟩
  have hnat : ∏ r ∈ S, r ≤ 4^⌊Y⌋₊ := by
    refine le_trans ?_ (primorial_le_4_pow _)
    exact prod_le_prod_of_subset_of_one_le' hs' (fun _ h _ => (mem_filter.mp h).2.one_lt.le)
  have hr : (∏ r ∈ S, (r:ℝ)) ≤ 4^⌊Y⌋₊ := by rw [← Nat.cast_prod]; exact_mod_cast hnat
  have hp : ∀ r ∈ S, (0:ℝ)<r := fun r h => Nat.cast_pos.mpr (hs r h).1.pos
  have hl := Real.log_le_log (prod_pos hp) hr
  rw [Real.log_prod _ _ (fun r h => (hp r h).ne'),Real.log_pow,
    show (4:ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)] at hl
  linarith only [hl,mul_le_mul_of_nonneg_right (Nat.floor_le hy)
    (Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num))]

theorem dyadic_log_band {A : ℝ} (ha : 0 < A)
    {S : Finset ℕ} (hs : ∀ r ∈ S, Nat.Prime r ∧ A ≤ r ∧ (r:ℝ) ≤ 2*A) :
    ∑ r ∈ S, (Real.log r * (r:ℝ)⁻¹) ≤ 4*Real.log 2 := by
  have hup := log_primes_le (show 0 ≤ 2*A by positivity)
    (S:=S) (fun r h => ⟨(hs r h).1,(hs r h).2.2⟩)
  have hs' : ∀ r ∈ S, A*(Real.log r * (r:ℝ)⁻¹) ≤ Real.log r := by
    intro r h
    obtain ⟨hp,hr,_⟩ := hs r h
    have hr' := ha.trans_le hr
    have hl := Real.log_nonneg (show (1:ℝ) ≤ r by exact_mod_cast hp.one_lt.le)
    rw [← mul_assoc,← div_eq_mul_inv,div_le_iff₀ hr']
    exact (mul_le_mul_of_nonneg_right hr hl).trans_eq (mul_comm _ _)
  have hle := (sum_le_sum hs').trans hup
  rw [← mul_sum] at hle
  exact le_of_mul_le_mul_left (by linarith only [hle]) ha

theorem sum_log_band {A : ℝ} (ha : 0 < A) (k : ℕ) {S : Finset ℕ}
    (hs : ∀ r ∈ S, Nat.Prime r ∧ A ≤ r ∧ (r:ℝ) < 2^k*A) :
    ∑ r ∈ S, (Real.log r * (r:ℝ)⁻¹) ≤ k*(4*Real.log 2) := by
  induction k generalizing S with
  | zero =>
    have hemp : S = ∅ := by
      ext r
      simp
      intro h
      obtain ⟨_,hr,hu⟩ := hs r h
      rw [pow_zero,one_mul] at hu
      exact (not_lt_of_ge hr) hu
    simp [hemp]
  | succ k ih =>
    let F := fun r : ℕ => (r:ℝ) < 2^k*A
    have h₁ := ih (S:=S.filter F) (fun r h =>
      ⟨(hs r (mem_filter.mp h).1).1,(hs r (mem_filter.mp h).1).2.1,(mem_filter.mp h).2⟩)
    have h₂ := dyadic_log_band (show 0 < 2^k*A by positivity)
      (S:=S.filter (fun r => ¬ F r)) (by
        intro r h
        obtain ⟨hr,hf⟩ := mem_filter.mp h
        obtain ⟨hp,_,hu⟩ := hs r hr
        rw [pow_succ] at hu
        exact ⟨hp,le_of_not_gt hf,by linarith only [hu]⟩)
    rw [← sum_filter_add_sum_filter_not S F,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add h₁ h₂


end GoldbachSieve
end

-- TopBand.lean
section
set_option autoImplicit false
namespace GoldbachSieve
open Finset

/-- A finite bound independent of the choice of primes inside the power interval. -/
theorem power_band_bound {θ τ : ℝ} (h : θ ≤ τ) {N : ℕ} (hn : 2 ≤ N)
    {S : Finset ℕ} (hs : ∀ r ∈ S, Nat.Prime r ∧ (N:ℝ)^θ ≤ r ∧ (r:ℝ) ≤ (N:ℝ)^τ) :
    θ*Real.log N * (∑ r ∈ S, (r:ℝ)⁻¹) ≤
      4*((τ-θ)*Real.log N + Real.log 2) := by
  have hn' : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hp : 0 < (N:ℝ) := by linarith
  have h₂ := Real.log_pos (show (1:ℝ)<2 by norm_num)
  have hN := Real.log_pos hn'
  let K := (τ-θ)*Real.log N / Real.log 2
  have hK : 0 ≤ K := div_nonneg (mul_nonneg (sub_nonneg.mpr h) hN.le) h₂.le
  have hk := (div_lt_iff₀ h₂).mp (Nat.lt_floor_add_one K)
  have hu : (N:ℝ)^τ < 2^(⌊K⌋₊+1)*(N:ℝ)^θ := by
    rw [← Real.log_lt_log_iff (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow,
        Real.log_rpow hp, Real.log_rpow hp,Nat.cast_succ]
    linarith only [hk]
  have hm := sum_log_band (show 0 < (N:ℝ)^θ by positivity) (⌊K⌋₊+1)
    (S:=S) (fun r hr => ⟨(hs r hr).1, (hs r hr).2.1, (hs r hr).2.2.trans_lt hu⟩)
  rw [mul_sum]
  refine le_trans ?_ (hm.trans ?_)
  · refine sum_le_sum ?_
    intro r hr
    have hl := Real.log_le_log (show 0 < (N:ℝ)^θ by positivity) (hs r hr).2.1
    rw [Real.log_rpow hp] at hl
    exact mul_le_mul_of_nonneg_right hl (by positivity)
  · rw [Nat.cast_succ]
    have hk' := (le_div_iff₀ h₂).mp (Nat.floor_le hK)
    linarith only [hk']

theorem band_small {ε τ : ℝ} (he : 0 < ε) (ht : 0 < τ) :
    ∃ θ : ℝ, 0 < θ ∧ θ < τ ∧ ∃ L : ℕ, ∀ N : ℕ, L ≤ N →
      ∀ S : Finset ℕ, (∀ r ∈ S, Nat.Prime r ∧ (N:ℝ)^θ ≤ r ∧ (r:ℝ) ≤ (N:ℝ)^τ) →
        ∑ r ∈ S, (r:ℝ)⁻¹ ≤ ε := by
  let θ := τ/(1+ε/8)
  have hp : 0 < θ := by unfold θ; positivity
  have hθ : θ < τ := div_lt_self ht (by linarith : 1 < 1+ε/8)
  have hθ' : θ * (1+ε/8) = τ := div_mul_cancel₀ _ (by positivity)
  obtain ⟨L,hL⟩ := exists_nat_gt (Real.exp (8 * Real.log 2 / (ε*θ)))
  refine ⟨θ,hp,hθ,L+2,?_⟩
  intro N hn S hs
  have hn' : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hn₀ : (0:ℝ)<N := by linarith
  have hbound := power_band_bound hθ.le (by omega : 2 ≤ N) hs
  have hlog := (div_le_iff₀ (show 0 < ε*θ by positivity)).mp
    (show 8 * Real.log 2 / (ε*θ) ≤ Real.log N by
      rw [← Real.exp_le_exp,Real.exp_log hn₀]
      exact hL.le.trans (by exact_mod_cast (show L ≤ N by omega)))
  apply le_of_mul_le_mul_left _ (mul_pos hp (Real.log_pos hn'))
  linarith only [hbound,hlog,congrArg (fun t : ℝ => t * Real.log N) hθ']

theorem thin_band {ε : ℝ} (he : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1/2 ∧ ∃ L : ℕ, ∀ N : ℕ, L ≤ N →
      ∀ S : Finset ℕ, Valid N S → (∀ r ∈ S, (N:ℝ)^θ ≤ r) →
        ∑ r ∈ S, (r:ℝ)⁻¹ ≤ ε := by
  obtain ⟨θ,ha,hb,L,hL⟩ := band_small he (show (0:ℝ)<1/2 by norm_num)
  refine ⟨θ,ha,hb,L,fun N hn S hs hu => hL N hn S ?_⟩
  intro r hr
  refine ⟨(hs r hr).1,hu r hr,?_⟩
  rw [← Real.sqrt_eq_rpow,Real.le_sqrt (by positivity) (by positivity)]
  exact_mod_cast (hs r hr).2




end GoldbachSieve
end

-- TrialCard.lean
section
set_option autoImplicit false
namespace GoldbachSieve
open Finset

theorem trial_card {N : ℕ} {S : Finset ℕ} {C : ℝ} (hs : Valid N S)
    (hm : (∑ r ∈ S, cost r) ≤ C) :
    (S.card:ℝ) ≤ C*(N:ℝ)^((1:ℝ)/8) := by
  have hp : (N:ℝ)^((1:ℝ)/8) = Real.sqrt (Real.sqrt (Real.sqrt N)) := by
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by positivity),← Real.rpow_mul (by positivity)]
    norm_num
  rw [hp]
  let R := Real.sqrt (Real.sqrt (Real.sqrt N))
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm hR)
  rw [sum_mul]
  calc
    _ = ∑ _r ∈ S, (1:ℝ) := by simp
    _ ≤ ∑ r ∈ S, cost r * R := by
      refine sum_le_sum fun r hr => ?_
      obtain ⟨hpr,hl⟩ := hs r hr
      have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hpr.pos
      have hle : (r:ℝ) ≤ Real.sqrt N :=
        (Real.le_sqrt hr'.le (by positivity)).mpr (by exact_mod_cast hl)
      have ht : Real.sqrt (Real.sqrt r) ≤ R :=
        Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hle)
      calc
        (1:ℝ) = cost r * Real.sqrt (Real.sqrt r) :=
          (inv_mul_cancel₀ (by positivity : Real.sqrt (Real.sqrt r) ≠ 0)).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left ht (cost_nonneg r)


end GoldbachSieve
end

-- TopWeight.lean
section
set_option autoImplicit false
namespace GoldbachSieve
open Finset GoldbachWindow Filter

/-- A dyadic prime block just below the square root has base at least N^γ
for any fixed γ < 1/2, once N is sufficiently large. -/
theorem root_block {γ : ℝ} (hp : 0 < γ) (hg : γ < 1/2) :
    ∃ L : ℕ, ∀ N : ℕ, L ≤ N →
      ∃ D : ℕ, (N:ℝ)^γ ≤ D ∧ (2*D)^2 ≤ N := by
  have h : Tendsto (fun N : ℕ => (N:ℝ)^(1/2-γ)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hg)).comp tendsto_natCast_atTop_atTop
  obtain ⟨L,hL⟩ := eventually_atTop.mp (h.eventually (eventually_ge_atTop 4))
  refine ⟨L+1,?_⟩
  intro N hn
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hn₀ : 0 < (N:ℝ) := by linarith
  have h₁ := mul_le_mul_of_nonneg_right (hL N (by omega))
    (Real.rpow_nonneg hn₀.le γ)
  change 4*(N:ℝ)^γ ≤ (N:ℝ)^(1/2-γ)*(N:ℝ)^γ at h₁
  rw [← Real.rpow_add hn₀,sub_add_cancel,← Real.sqrt_eq_rpow] at h₁
  let D := ⌊Real.sqrt N / 2⌋₊
  have hlo : Real.sqrt N / 2 < (D:ℝ)+1 := Nat.lt_floor_add_one _
  have hhi : (D:ℝ) ≤ Real.sqrt N / 2 := Nat.floor_le (by positivity)
  have h₂ : 1 ≤ (N:ℝ)^γ := Real.one_le_rpow hn' hp.le
  refine ⟨D, by linarith, ?_⟩
  have hle : (2*(D:ℝ))^2 ≤ N := by
    rw [← Real.le_sqrt (by positivity) (by positivity)]
    linarith
  exact_mod_cast hle

/-- Any set containing the full top band has old weight larger
than N^δ for every fixed 0 < δ < 3/8. -/
theorem heavy_top {θ δ : ℝ} (ht : θ < 1/2) (hd : 0 < δ) (hu : δ < 3/8) :
    ∃ L : ℕ, ∀ N : ℕ, L ≤ N →
      ∀ S : Finset ℕ, (∀ r : ℕ, r.Prime → r^2 ≤ N → (N:ℝ)^θ ≤ r → r ∈ S) →
        (N:ℝ)^δ < ∑ r ∈ S, cost r := by
  let γ := (max θ (δ+1/8) + 1/2)/2
  have hm : max θ (δ+1/8) < 1/2 := max_lt ht (by linarith)
  have ht' : θ ≤ γ := by unfold γ; linarith [le_max_left θ (δ+1/8)]
  have hg : δ+1/8 < γ := by unfold γ; linarith [le_max_right θ (δ+1/8)]
  have hg' : γ < 1/2 := by unfold γ; linarith
  have hp : 0 < γ := by linarith
  obtain ⟨M,hM⟩ := root_block hp hg'
  obtain ⟨J,hJ⟩ := dyadic_count
  obtain ⟨I,hI⟩ := later hp J
  obtain ⟨K,hK⟩ := grows hg (show (0:ℝ)<1/3 by norm_num)
  refine ⟨M+I+K+3,?_⟩
  intro N hn S hs
  obtain ⟨D,hD,huD⟩ := hM N (by omega)
  obtain ⟨h4,_,hcard⟩ := hJ D (hI N D (by omega) hD)
  have hdp : 0 < D := by omega
  have hdn : D ≤ N := by nlinarith
  have hn₃ : (3:ℝ) ≤ N := by exact_mod_cast (show 3 ≤ N by omega)
  have hnp : 0 < (N:ℝ) := by linarith
  have hpow : (N:ℝ)^θ ≤ D :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ (N:ℝ)) ht').trans hD
  have hvalid : Valid N (topPrimes D) := by
    intro r hr
    exact ⟨(top_spec hr).2.2,(Nat.pow_le_pow_left (top_spec hr).2.1 2).trans huD⟩
  have hsub : topPrimes D ⊆ S := by
    intro r hr
    exact hs r (hvalid r hr).1 (hvalid r hr).2
      (hpow.trans (by exact_mod_cast (top_spec hr).1))
  have hb : (N:ℝ)^(δ+1/8) < (topPrimes D).card := by
    apply hK N D _ (by omega) hdn hD
    have hl := Real.log_le_log (show (0:ℝ) < 2*D by positivity)
      (show 2*(D:ℝ) ≤ 2*N by exact_mod_cast (show 2*D ≤ 2*N by omega))
    have hl' : 1 ≤ Real.log (2*(N:ℝ)) := by
      rw [← Real.exp_le_exp,Real.exp_log (by positivity)]
      linarith [Real.exp_one_lt_d9]
    exact hcard.trans_le (mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _))
  have hcost : (topPrimes D).card * (1:ℝ) ≤
      (∑ r ∈ S, cost r)*(N:ℝ)^((1:ℝ)/8) := by
    rw [mul_one]
    exact trial_card hvalid
      (sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => cost_nonneg r))
  rw [mul_one] at hcost
  rw [Real.rpow_add hnp] at hb
  exact lt_of_mul_lt_mul_right (hb.trans_le hcost) (by positivity)



end GoldbachSieve
end

-- TopTrials.lean
section
set_option autoImplicit false
namespace GoldbachSieve
open Finset

noncomputable def topTrials (θ : ℝ) (N : ℕ) : Finset ℕ :=
  (range (N.sqrt+1)).filter (fun r => Nat.Prime r ∧ (N:ℝ)^θ ≤ r)

theorem mem_topTrials {θ : ℝ} {N r : ℕ} :
    r ∈ topTrials θ N ↔ r.Prime ∧ r^2 ≤ N ∧ (N:ℝ)^θ ≤ r := by
  rw [topTrials,mem_filter,mem_range,Nat.lt_succ_iff,Nat.le_sqrt']
  exact and_left_comm

theorem topTrials_valid (θ : ℝ) (N : ℕ) : Valid N (topTrials θ N) := by
  intro r hr
  exact ⟨(mem_topTrials.mp hr).1,(mem_topTrials.mp hr).2.1⟩

theorem topTrials_heavy {θ δ : ℝ} (ht : θ < 1/2) (hd : 0 < δ) (hu : δ < 3/8) :
    ∃ L : ℕ, ∀ N : ℕ, L ≤ N → (N:ℝ)^δ < ∑ r ∈ topTrials θ N, cost r := by
  obtain ⟨L,hL⟩ := heavy_top ht hd hu
  exact ⟨L,fun N hn => hL N hn _ (fun _ hp hl hr => mem_topTrials.mpr ⟨hp,hl,hr⟩)⟩

theorem topTrials_separation {ε : ℝ} (he : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1/2 ∧
      ∀ δ : ℝ, 0 < δ → δ < 3/8 → ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
        (∑ r ∈ topTrials θ N, (r:ℝ)⁻¹) ≤ ε ∧
        (N:ℝ)^δ < ∑ r ∈ topTrials θ N, cost r := by
  obtain ⟨θ,ha,hb,K,hK⟩ := thin_band he
  refine ⟨θ,ha,hb,?_⟩
  intro δ hd hu
  obtain ⟨L,hL⟩ := topTrials_heavy hb hd hu
  exact ⟨K+L,fun N hn => ⟨hK N (by omega) _ (topTrials_valid θ N)
    (fun _ hr => (mem_topTrials.mp hr).2.2),hL N (by omega)⟩⟩


end GoldbachSieve
end

-- LogTail.lean
section
set_option autoImplicit false
namespace GoldbachSieve
open Finset

/-- A logarithmic moment controls the whole reciprocal tail, uniformly
over finite prime sets. -/
theorem log_tail {C ε : ℝ} (hc : 0 ≤ C) (he : 0 < ε) :
    ∃ B : ℕ, ∀ S : Finset ℕ, (∀ r ∈ S, Nat.Prime r) →
      (∑ r ∈ S, Real.log r / r) ≤ C →
      ∑ r ∈ S.filter (fun r => B < r), (r:ℝ)⁻¹ ≤ ε := by
  obtain ⟨B,hB⟩ := exists_nat_gt (Real.exp ((C+1)/ε))
  refine ⟨B,?_⟩
  intro S hs hm
  let T := S.filter (fun r => B < r)
  have hsmall : (∑ r ∈ T, Real.log r / r) ≤ C := by
    apply le_trans _ hm
    refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
    intro r hr _
    have hl := Real.log_nonneg (show (1:ℝ) ≤ r by exact_mod_cast (hs r hr).one_lt.le)
    exact div_nonneg hl (Nat.cast_nonneg _)
  have hlt : ∀ r ∈ T, (C+1)/ε*(r:ℝ)⁻¹ ≤ Real.log r / r := by
    intro r hr
    obtain ⟨hu,hr'⟩ := mem_filter.mp hr
    have hp : (0:ℝ) < r := Nat.cast_pos.mpr (hs r hu).pos
    have ht : (C+1)/ε ≤ Real.log r := by
      rw [← Real.exp_le_exp, Real.exp_log hp]
      exact hB.le.trans (by exact_mod_cast hr'.le)
    rw [div_eq_mul_inv (Real.log _)]
    exact mul_le_mul_of_nonneg_right ht (by positivity)
  have h := (sum_le_sum hlt).trans hsmall
  rw [← mul_sum] at h
  apply le_of_mul_le_mul_left _ (show 0 < (C+1)/ε by positivity)
  rw [div_mul_cancel₀ _ he.ne']
  exact h.trans (by linarith)



theorem log_cost {r : ℕ} (hr : Nat.Prime r) :
    Real.log r / r ≤ 2 * cost r := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr.one_lt.le
  have hp : (0:ℝ)<r := by linarith
  have hl := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp)
  rw [Real.log_sqrt hp.le] at hl
  have hy : 1 ≤ Real.sqrt r := (Real.le_sqrt (by norm_num) hp.le).mpr (by simpa using hr')
  have hs := Real.sqrt_pos.mpr hp
  have hw : Real.sqrt (Real.sqrt r) ≤ Real.sqrt r :=
    (Real.sqrt_le_iff.mpr ⟨hs.le,by nlinarith⟩)
  have hlo := Real.log_nonneg hr'
  unfold cost
  rw [← div_eq_mul_inv,div_le_div_iff₀ hp (by positivity)]
  have hm := mul_le_mul_of_nonneg_left hw hlo
  have hq := mul_le_mul_of_nonneg_right hl hs.le
  nlinarith only [hm,hq,Real.sq_sqrt hp.le,hs.le]

theorem log_comparison {S : Finset ℕ} (hs : ∀ r ∈ S, Nat.Prime r) :
    (∑ r ∈ S, Real.log r / r) ≤ 2 * ∑ r ∈ S, cost r := by
  rw [mul_sum]
  exact sum_le_sum (fun r hr => log_cost (hs r hr))


end GoldbachSieve
end

-- DynamicTrial.lean
section
set_option autoImplicit false
namespace GoldbachSieve
open Finset GoldbachSaturatedEnvelope GoldbachAudit

def residueHits (N : ℕ) (S : Finset ℕ) (p : ℕ) : Finset ℕ :=
  S.filter (fun r => p%r=N%r)

def trimmedHits (N : ℕ) (S : Finset ℕ) (p : ℕ) : Finset ℕ :=
  (residueHits N S p).filter (fun r => r^2 ≤ N-p)

theorem mem_trimmed {N p r : ℕ} {S : Finset ℕ} (hp : p ≤ N) :
    r ∈ trimmedHits N S p ↔ r ∈ S ∧ r ∣ N-p ∧ r^2 ≤ N-p := by
  simp only [trimmedHits,residueHits,mem_filter,and_assoc]
  exact and_congr_right (fun _ => and_congr_left (fun _ => Nat.modEq_iff_dvd' hp))

theorem trimmed_sound {N p : ℕ} {S : Finset ℕ} (hs : Valid N S) (hp : p ≤ N)
    (hq : Nat.Prime (N-p)) : (trimmedHits N S p).card = 0 := by
  by_contra! hh
  obtain ⟨r,h⟩ := card_pos.mp (Nat.pos_of_ne_zero hh)
  obtain ⟨hr,hd,hl⟩ := (mem_trimmed hp).mp h
  have ht := (hs r hr).1
  have := (Nat.prime_dvd_prime_iff_eq ht hq).mp hd
  have := ht.two_le
  nlinarith

theorem no_pair_above {B q r s : ℕ} (hq : Rough B q) (hr : r.Prime) (hs : s.Prime)
    (hrs : r < s) (hrq : r ∣ q) (hsq : s ∣ q) (hsize : s^2 ≤ q)
    (ht : q ≤ (B+1)*r^2) : False := by
  have hc := (Nat.coprime_primes hr hs).mpr hrs.ne
  obtain ⟨t,heq⟩ := hc.mul_dvd_of_dvd_of_dvd hrq hsq
  have hpos := hr.pos
  have hspos := hs.pos
  have hlt : r*s < q := by nlinarith [Nat.mul_lt_mul_of_pos_right hrs hspos]
  have hu : q < r*s*(B+1) := by
    have hrlt : r^2 < r*s := by simpa [pow_two] using Nat.mul_lt_mul_of_pos_left hrs hpos
    exact ht.trans_lt (by rw [mul_comm (r*s)]; exact Nat.mul_lt_mul_of_pos_left hrlt (by omega))
  have hl : 2 ≤ t := by
    by_contra! hh
    have hmul := Nat.mul_le_mul_left (r*s) (show t ≤ 1 by omega)
    exact (not_le_of_gt hlt) (heq.le.trans (by simpa using hmul))
  have hb : t ≤ B := by
    by_contra! hh
    exact (not_le_of_gt hu) ((Nat.mul_le_mul_left (r*s) hh).trans heq.ge)
  exact (rough_iff B q).mp hq t hl hb ⟨r*s,heq.trans (mul_comm _ _)⟩

theorem trimmed_disjoint {B N p : ℕ} {S : Finset ℕ} (hs : Valid N S)
    (hp : p ≤ N) (hq : Rough B (N-p))
    (ht : ∀ r ∈ trimmedHits N S p, N-p ≤ (B+1)*r^2) :
    (trimmedHits N S p).card ≤ 1 := by
  have aux : ∀ r ∈ trimmedHits N S p, ∀ s ∈ trimmedHits N S p, ¬ r < s := by
    intro r hr s hsr hrs
    obtain ⟨hr',hrq,_⟩ := (mem_trimmed hp).mp hr
    obtain ⟨hs',hsq,hsize⟩ := (mem_trimmed hp).mp hsr
    exact no_pair_above hq (hs r hr').1 (hs s hs').1 hrs hrq hsq hsize (ht r hr)
  exact card_le_one.mpr (fun r hr s hsr => le_antisymm
    (le_of_not_gt (aux s hsr r hr)) (le_of_not_gt (aux r hr s hsr)))

theorem trimmed_after_cube {B N p : ℕ} {S : Finset ℕ} (hs : Valid N S)
    (hp : p ≤ N) (hq : Rough B (N-p)) (ht : N-p ≤ (B+1)^3) :
    (trimmedHits N S p).card ≤ 1 := by
  apply trimmed_disjoint hs hp hq
  intro r hr
  obtain ⟨hr',hrq,_⟩ := (mem_trimmed hp).mp hr
  have hb : B < r := by
    by_contra! hh
    exact (rough_iff B (N-p)).mp hq r (hs r hr').1.two_le hh hrq
  exact ht.trans (by rw [pow_succ',pow_two,pow_two]; exact
    Nat.mul_le_mul_left _ (Nat.mul_le_mul hb hb))

theorem valid_full_trials (N : ℕ) : Valid N (trialSet N.sqrt) := by
  intro r hr
  obtain ⟨h,hrp⟩ := mem_filter.mp hr
  exact ⟨hrp,Nat.le_sqrt'.mp (mem_Icc.mp h).2⟩

theorem trimmed_full_iff {N p : ℕ} (hp : p ≤ N) (hq : 2 ≤ N-p) :
    (trimmedHits N (trialSet N.sqrt) p).card = 0 ↔ (N-p).Prime := by
  refine ⟨?_,trimmed_sound (valid_full_trials N) hp⟩
  intro h
  by_contra! hn
  let r := (N-p).minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hl : r^2 ≤ N-p := Nat.minFac_sq_le_self (by omega) hn
  have ht : r ∈ trialSet N.sqrt := mem_filter.mpr
    ⟨mem_Icc.mpr ⟨hr.two_le,Nat.le_sqrt'.mpr (hl.trans (Nat.sub_le _ _))⟩,hr⟩
  have hm := (mem_trimmed hp).mpr ⟨ht,Nat.minFac_dvd _,hl⟩
  exact (card_pos.mpr ⟨_,hm⟩).ne' h



end GoldbachSieve
end

-- HitMoments.lean
section
set_option autoImplicit false
namespace GoldbachSieve
open Finset

def surviving (P : Finset ℕ) (F : ℕ → Finset ℕ) := P.filter (fun p => (F p).card = 0)

def extraHits (P : Finset ℕ) (F : ℕ → Finset ℕ) : ℕ := ∑ p ∈ P, ((F p).card - 1)

def hitOne (P : Finset ℕ) (F : ℕ → Finset ℕ) : ℕ := ∑ p ∈ P, (F p).card

def hitTwo (P : Finset ℕ) (F : ℕ → Finset ℕ) : ℕ :=
  ∑ p ∈ P, (F p).card * ((F p).card - 1)

def hitThree (P : Finset ℕ) (F : ℕ → Finset ℕ) : ℕ :=
  ∑ p ∈ P, (F p).card * ((F p).card - 1) * ((F p).card - 2)

theorem overlap_identity (P : Finset ℕ) (F : ℕ → Finset ℕ) :
    (surviving P F).card + hitOne P F = P.card + extraHits P F := by
  have h : P.card = ∑ _p ∈ P, (1:ℕ) := by simp
  unfold surviving hitOne extraHits
  rw [card_filter,h,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  split <;> omega

theorem hitOne_intersections {P S : Finset ℕ} {F : ℕ → Finset ℕ}
    (hp : ∀ p ∈ P, F p ⊆ S) :
    hitOne P F = ∑ r ∈ S, (P.filter (fun p => r ∈ F p)).card := by
  simp_rw [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro p h
  rw [← card_filter]
  congr 1
  symm
  ext r
  exact mem_filter.trans (and_iff_right_of_imp (fun hmem => hp p h hmem))

theorem hitTwo_intersections {P S : Finset ℕ} {F : ℕ → Finset ℕ}
    (hp : ∀ p ∈ P, F p ⊆ S) :
    hitTwo P F = ∑ r ∈ S, ∑ s ∈ S.erase r,
      (P.filter (fun p => r ∈ F p ∧ s ∈ F p)).card := by
  simp_rw [card_filter]
  have swap (r : ℕ) :
      (∑ s ∈ S.erase r, ∑ p ∈ P, if r ∈ F p ∧ s ∈ F p then 1 else (0:ℕ)) =
      ∑ p ∈ P, ∑ s ∈ S.erase r, if r ∈ F p ∧ s ∈ F p then 1 else (0:ℕ) := sum_comm
  simp_rw [swap]
  rw [sum_comm]
  apply sum_congr rfl
  intro p h
  have hsub : S.filter (fun r => r ∈ F p) = F p := by
    ext r
    exact mem_filter.trans (and_iff_right_of_imp (fun hmem => hp p h hmem))
  have heq : ∀ r, (S.erase r).filter (fun s => s ∈ F p) = (F p).erase r := by
    intro r
    ext s
    simp only [mem_filter,mem_erase]
    exact ⟨fun ⟨⟨hs,_⟩,ht⟩ => ⟨hs,ht⟩,fun ⟨hs,ht⟩ => ⟨⟨hs,hp p h ht⟩,ht⟩⟩
  have inner (r : ℕ) :
      (∑ s ∈ S.erase r, if r ∈ F p ∧ s ∈ F p then 1 else (0:ℕ)) =
      if r ∈ F p then ((F p).erase r).card else 0 := by
    by_cases hr : r ∈ F p
    · simp only [hr,true_and,if_true,← card_filter,heq]
    · simp [hr]
  simp_rw [inner]
  rw [← sum_filter,hsub]
  simpa using (sum_congr (s₁:=F p) (s₂:=F p) rfl
    (f:=fun _ => (F p).card-1) (g:=fun r => ((F p).erase r).card)
    (fun _ hr => (card_erase_of_mem hr).symm))

theorem cubic_local {a : ℕ} (ha : 1 ≤ a) (k : ℕ) :
    (2*a-1)*(k*(k-1)) ≤ a*(a+1)*(k-1) + k*(k-1)*(k-2) := by
  rcases k with _|_|k
  · simp
  · simp
  have h : (2*a-1)*(k+2) ≤ a*(a+1) + (k+2)*k := by
    have hz : 2*a-1+1=2*a := by omega
    rcases le_or_gt (k+2) a with h|h
    · have hv := Nat.mul_le_mul h (show k+1 ≤ a+1 by omega)
      have h1 := Nat.mul_le_mul (show k+2 ≤ a by omega) (show a ≤ a+1 by omega)
      nlinarith [Nat.mul_sub_left_distrib (k+2) (2*a) 1]
    · have hv := Nat.mul_le_mul (show a ≤ k+2 by omega) (show a+1 ≤ k+2 by omega)
      nlinarith [Nat.mul_sub_left_distrib (k+2) (2*a) 1]
  have hm := Nat.mul_le_mul_right (k+1) h
  rw [show k.succ.succ-2=k by omega, show k.succ.succ-1=k+1 by omega]
  nlinarith only [hm]

theorem cubic_credit {a : ℕ} (ha : 1 ≤ a) (P : Finset ℕ) (F : ℕ → Finset ℕ) :
    (2*a-1)*hitTwo P F ≤ a*(a+1)*extraHits P F + hitThree P F := by
  unfold hitTwo extraHits hitThree
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum (fun p _ => cubic_local ha (F p).card)

theorem cubic_lower {a : ℕ} (ha : 1 ≤ a) (P : Finset ℕ) (F : ℕ → Finset ℕ) :
    a*(a+1)*P.card + (2*a-1)*hitTwo P F ≤
      a*(a+1)*((surviving P F).card + hitOne P F) + hitThree P F := by
  rw [overlap_identity,mul_add _ P.card]
  exact Nat.add_le_add_left (cubic_credit ha P F) _ |>.trans_eq (add_assoc _ _ _).symm


end GoldbachSieve
end

-- ReciprocalTail.lean
section
set_option autoImplicit false
namespace GoldbachSieve
open Finset GoldbachLogBlock GoldbachDilation GoldbachWindow GoldbachAudit

noncomputable def recip (S : Finset ℕ) := ∑ r ∈ S, (r:ℝ)⁻¹

theorem recip_mono {S T : Finset ℕ} (h : S ⊆ T) : recip S ≤ recip T :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)

theorem recip_union (S T : Finset ℕ) : recip (S ∪ T) ≤ recip S + recip T := by
  unfold recip
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg (fun _ _ => by positivity))

theorem erase_tail (h : LinearBound) :
    ∃ L : ℕ, ∀ N m D : ℕ, 2 ≤ N → 0 < m → L ≤ D →
    (m:ℝ) ≤ (N:ℝ)^((1:ℝ)/8) → (N:ℝ)^((3:ℝ)/4) ≤ D → D ≤ N →
    ∀ S : Finset ℕ, Valid N S → (∀ r ∈ S, Nat.Coprime r m) →
    ∀ a : ZMod m, ∀ P : Finset ℕ,
      (∀ p ∈ P, D ≤ p ∧ p ≤ 2*D ∧ p.Prime ∧ (p:ZMod m)=a) →
      ((P.filter (fun p => ∃ r ∈ S, p%r=N%r)).card:ℝ)*Real.log (2*(D:ℝ)) ≤
       4000/(m.totient:ℝ) * D * recip S := by
  obtain ⟨L,hL⟩ := conditioned_hit h
  refine ⟨L,?_⟩
  intro N m D hn hm hd hsmall hl hu S hs hc a P hp
  let F := fun r => P.filter (fun p => p%r=N%r)
  have hsub : P.filter (fun p => ∃ r ∈ S, p%r=N%r) ⊆ S.biUnion F := by
    intro p hi
    obtain ⟨hi,r,hr,hq⟩ := mem_filter.mp hi
    exact mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨hi,hq⟩⟩
  have hcard : ((P.filter (fun p => ∃ r ∈ S, p%r=N%r)).card:ℝ) ≤ ∑ r ∈ S, ((F r).card:ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  have hN : 0 < N := by omega
  have hD := (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _).trans_le hl
  have hD' : 0 < D := by exact_mod_cast hD
  have hlog := Real.log_nonneg (show 1 ≤ 2*(D:ℝ) by exact_mod_cast (show 1 ≤ 2*D by omega))
  refine (mul_le_mul_of_nonneg_right hcard hlog).trans ?_
  unfold recip
  rw [sum_mul,mul_sum]
  exact sum_le_sum (fun r hr => hL N m D r N hn hm hd hsmall hl hu
    (hs r hr).1 (hs r hr).2 (hc r hr) a P hp)

theorem keep_class {m D N : ℕ} {a : ZMod m} {P S : Finset ℕ} {c : ℝ}
    (hm : 0 < m) (_hd : 0 < D)
    (hP : c / m.totient * D < (P.card:ℝ) * Real.log (2*(D:ℝ)))
    (hp : ∀ p ∈ P, D ≤ p ∧ p ≤ 2*D ∧ p.Prime ∧ (p:ZMod m)=a)
    (hs : recip S ≤ c/8000)
    (ht : ((P.filter (fun p => ∃ r ∈ S, p%r=N%r)).card:ℝ)*Real.log (2*(D:ℝ)) ≤
       4000/(m.totient:ℝ) * D * recip S) :
    ∃ Q : Finset ℕ, c / m.totient / 2 * D < (Q.card:ℝ)*Real.log (2*(D:ℝ)) ∧
      ∀ p ∈ Q, D ≤ p ∧ p ≤ 2*D ∧ p.Prime ∧ (p:ZMod m)=a ∧ ∀ r ∈ S, p%r ≠ N%r := by
  let E := fun p : ℕ => ∃ r ∈ S, p%r=N%r
  classical
  have hsum : (P.filter E).card + (P.filter (fun p => ¬ E p)).card = P.card := by
    simpa using (sum_filter_add_sum_filter_not P E (fun _ => (1:ℕ)))
  have hm' := Nat.totient_pos.mpr hm
  have hb : 4000/(m.totient:ℝ) * D * recip S ≤ c / m.totient / 2 * D := by
    refine (mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ 4000/m.totient * D)).trans_eq ?_
    ring
  refine ⟨P.filter (fun p => ¬ E p),?_,?_⟩
  · have he : ((P.filter E).card:ℝ) + (P.filter (fun p => ¬ E p)).card = P.card := by
      exact_mod_cast hsum
    rw [← he] at hP
    change ((P.filter E).card:ℝ)*_ ≤ _ at ht
    linarith only [hP,ht,hb]
  intro p hi
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
  obtain ⟨hl,hu,hpr,ha⟩ := hp p h₁
  exact ⟨hl,hu,hpr,ha,fun r hr he => h₂ ⟨r,hr,he⟩⟩



end GoldbachSieve


set_option autoImplicit false
namespace GoldbachSieve
open Finset GoldbachLogBlock GoldbachDilation GoldbachWindow GoldbachAudit Filter

theorem linear_verified : LinearBound :=
  ⟨0,fun _ _ b _ hr hd P hp => linear_general_bound b hr hd P hp⟩

theorem fixed_below (m : ℕ) : ∃ M : ℕ, ∀ N : ℕ, M ≤ N → (m:ℝ) ≤ (N:ℝ)^((1:ℝ)/8) := by
  have h : Tendsto (fun N : ℕ => (N:ℝ)^((1:ℝ)/8)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/8)).comp tendsto_natCast_atTop_atTop
  exact eventually_atTop.mp (h.eventually (eventually_ge_atTop _))

theorem many_after_cut {α γ c : ℝ} (hg : α < γ) (hc : 0 < c) :
    ∃ L : ℕ, ∀ N D K : ℕ, L ≤ N → 2 ≤ D → D ≤ N → (N:ℝ)^γ ≤ D →
       c*D < (K:ℝ)*Real.log (2*(D:ℝ)) → (N:ℝ)^α < K := by
  obtain ⟨L,hL⟩ := grows hg hc
  refine ⟨L+3,?_⟩
  intro N D K hn hd hdn hpow hk
  have hnpos : 0 < N := by omega
  have hdpos : 0 < D := by omega
  have hl := Real.log_le_log (show (0:ℝ) < 2*D by positivity)
    (by exact_mod_cast (show 2*D ≤ 2*N by omega) : 2*(D:ℝ) ≤ 2*N)
  have hl' : 1 ≤ Real.log (2*(N:ℝ)) := by
    rw [← Real.exp_le_exp, Real.exp_log (by positivity)]
    exact (Real.exp_one_lt_d9.le).trans (by
      have h' : (3:ℝ) ≤ N := by exact_mod_cast (show 3 ≤ N by omega)
      norm_num; linarith)
  exact hL N D K (by omega) hdn hpow (hk.trans_le
    (mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)))

set_option maxHeartbeats 900000 in
theorem every_class {α : ℝ} (ha : α < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ m : ℕ, ∀ [NeZero m], ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
    ∀ a : ZMod m, IsUnit a → ∀ S : Finset ℕ, Valid N S →
    (∀ r ∈ S, Nat.Coprime r m) → recip S ≤ ε →
    ∃ P : Finset ℕ, (N:ℝ)^α < P.card ∧ Leaves α 1 N S P ∧
       ∀ p ∈ P, (p:ZMod m)=a ∧ 8*p ≤ N := by
  let γ := (max α (3/4)+1)/2
  have hl : max α (3/4) < 1 := max_lt ha (by norm_num)
  have h₁ : α < γ := by unfold γ; linarith [le_max_left α (3/4)]
  have h₂ : 3/4 ≤ γ := by unfold γ; linarith [le_max_right α (3/4)]
  have h₃ : γ < 1 := by unfold γ; linarith
  have hg : 0 < γ := by linarith
  obtain ⟨c,hc,hC⟩ := normalized_pool hg h₃
  obtain ⟨J,hJ⟩ := erase_tail linear_verified
  obtain ⟨K,hK⟩ := later hg (J+2)
  refine ⟨c/8000,by positivity,?_⟩
  intro m inst
  have hm := NeZero.pos m
  have ht := Nat.totient_pos.mpr hm
  obtain ⟨L,hL⟩ := hC m
  obtain ⟨I,hI⟩ := fixed_below m
  obtain ⟨W,hW⟩ := many_after_cut h₁ (show 0 < c / m.totient / 2 by positivity)
  refine ⟨K+L+I+W+3,?_⟩
  intro N hn a hu S hs hcop hrec
  obtain ⟨D,hD,hU,hP⟩ := hL N (by omega) a hu
  have hK' := hK N D (by omega) hD
  have htop := inside (by omega : 2 ≤ N) le_rfl hU
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hbot := (Real.rpow_le_rpow_of_exponent_le hn' h₂).trans hD
  have hp : ∀ p ∈ blockPrimes a D, D ≤ p ∧ p ≤ 2*D ∧ p.Prime ∧ (p:ZMod m)=a := by
    intro p hi
    obtain ⟨hi,hq⟩ := mem_filter.mp hi
    exact ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2,hq⟩
  have htail := hJ N m D (by omega) hm (by omega) (hI N (by omega)) hbot (by omega) S hs hcop a _ hp
  obtain ⟨P,hcard,hp'⟩ := keep_class hm (by omega : 0 < D) hP hp hrec htail
  refine ⟨P,hW N D _ (by omega) (by omega) (by omega) hD hcard,?_,?_⟩
  · intro p hi
    obtain ⟨hlo,hhi,hpr,_,hpass⟩ := hp' p hi
    refine ⟨hpr,(Real.rpow_le_rpow_of_exponent_le hn' h₁.le).trans
      (hD.trans (by exact_mod_cast hlo)),?_,by omega,hpass⟩
    rw [Real.rpow_one]
    exact_mod_cast (show p ≤ N by omega)
  intro p hi
  obtain ⟨_,hhi,_,ha',_⟩ := hp' p hi
  exact ⟨ha',by omega⟩


end GoldbachSieve

set_option autoImplicit false
namespace GoldbachSieve
open Finset GoldbachLogBlock GoldbachDilation GoldbachWindow GoldbachAudit GoldbachSaturatedEnvelope

noncomputable def corridor (B : ℕ) (θ : ℝ) (N : ℕ) (S : Finset ℕ) : Finset ℕ := by
  classical
  exact S.filter fun r => B < r ∧ (r:ℝ) < (N:ℝ)^θ

theorem in_corridor {B N r : ℕ} {θ : ℝ} {S : Finset ℕ} :
    r ∈ corridor B θ N S ↔ r ∈ S ∧ B < r ∧ (r:ℝ) < (N:ℝ)^θ := by
  classical
  unfold corridor
  exact mem_filter

def GoodAt (α θ : ℝ) (B N p : ℕ) : Prop :=
  p.Prime ∧ (N:ℝ)^α ≤ p ∧ 8*p ≤ N ∧ Rough B (N-p) ∧
  ∀ r ∈ topTrials θ N, ¬ r ∣ N-p

theorem two_sides {α : ℝ} (ha : α < 1) :
    ∃ θ ε : ℝ, 0 < θ ∧ θ < 1/2 ∧ 0 < ε ∧
    ∀ B : ℕ, ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
    ∀ S : Finset ℕ, Valid N S → recip (corridor B θ N S) ≤ ε →
      ∃ P : Finset ℕ, (N:ℝ)^α < P.card ∧
        ∀ p ∈ P, GoodAt α θ B N p ∧ ∀ r ∈ S, ¬ r ∣ N-p := by
  obtain ⟨ε,he,h⟩ := every_class ha
  obtain ⟨θ,hθ,hu,L,hL⟩ := thin_band (half_pos he)
  refine ⟨θ,ε/2,hθ,hu,half_pos he,?_⟩
  intro B
  obtain ⟨m,hm,hcop,hm'⟩ := trial_modulus B
  obtain ⟨M,hM⟩ := h m
  refine ⟨M+L,?_⟩
  intro N hn hev S hs hrec
  obtain ⟨a,ha',hres⟩ := hm' N hev
  let U := topTrials θ N
  let T := (S ∪ U).filter fun r => B < r
  have ht : Valid N T := by
    intro r hr
    rcases mem_union.mp (mem_filter.mp hr).1 with h|h
    · exact hs _ h
    · exact topTrials_valid θ N _ h
  have hsub : T ⊆ corridor B θ N S ∪ U := by
    intro r hr
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hr
    rcases mem_union.mp h₁ with hs'|hu'
    · rcases lt_or_ge (r:ℝ) ((N:ℝ)^θ) with hl|hl
      · exact mem_union_left _ (in_corridor.mpr ⟨hs',h₂,hl⟩)
      exact mem_union_right _ (mem_topTrials.mpr ⟨(hs r hs').1,(hs r hs').2,hl⟩)
    exact mem_union_right _ hu'
  have htop : recip U ≤ ε/2 := hL N (by omega) U (topTrials_valid θ N)
    (fun _ hr => (mem_topTrials.mp hr).2.2)
  have htotal : recip T ≤ ε := (recip_mono hsub).trans ((recip_union _ _).trans
    ((add_le_add hrec htop).trans_eq (add_halves ε)))
  obtain ⟨P,hP,hp,hp'⟩ := hM N (by omega) a ha' T ht
    (fun r hr => hcop r (ht r hr).1 (mem_filter.mp hr).2) htotal
  refine ⟨P,hP,?_⟩
  intro p hi
  obtain ⟨hp₀,hp₁,_,hle,hpass⟩ := hp p hi
  obtain ⟨hcl,hsm⟩ := hp' p hi
  have hrough := remaining hle (hres p hcl)
  have hf : ∀ r ∈ S ∪ U, ¬ r ∣ N-p := by
    intro r hr hd
    rcases lt_or_ge B r with ht'|ht'
    · exact hpass r (mem_filter.mpr ⟨hr,ht'⟩)
        ((Nat.modEq_iff_dvd' (by omega : p ≤ N)).mpr hd)
    have hrp : Nat.Prime r := by
      rcases mem_union.mp hr with h|h
      · exact (hs _ h).1
      · exact (topTrials_valid θ N _ h).1
    exact (rough_iff _ _).mp hrough r hrp.two_le ht' hd
  exact ⟨⟨hp₀,hp₁,hsm,hrough,fun r hr => hf r (mem_union_right _ hr)⟩,
    fun r hr => hf r (mem_union_left _ hr)⟩

theorem log_top {α : ℝ} (ha : α < 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1/2 ∧ ∀ B : ℕ, ∀ C : ℝ, 0 ≤ C →
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N → ∀ S : Finset ℕ, Valid N S →
      (∑ r ∈ S, Real.log r / r) ≤ C →
      ∃ P : Finset ℕ, (N:ℝ)^α < P.card ∧
        ∀ p ∈ P, GoodAt α θ B N p ∧ ∀ r ∈ S, ¬ r ∣ N-p := by
  obtain ⟨θ,ε,hθ,hu,he,h⟩ := two_sides ha
  refine ⟨θ,hθ,hu,?_⟩
  intro B C hc
  obtain ⟨K,hK⟩ := log_tail hc he
  obtain ⟨M,hM⟩ := h (B+K)
  refine ⟨M,?_⟩
  intro N hn hev S hs hcost
  have hsub : corridor (B+K) θ N S ⊆ S.filter (fun r => K < r) := by
    intro r hr
    obtain ⟨hi,hg,_⟩ := in_corridor.mp hr
    exact mem_filter.mpr ⟨hi,by omega⟩
  obtain ⟨P,hP,hp⟩ := hM N hn hev S hs
    ((recip_mono hsub).trans (hK S (fun r hr => (hs r hr).1) hcost))
  refine ⟨P,hP,?_⟩
  intro p hi
  obtain ⟨⟨h₁,h₂,h₃,h₄,h₅⟩,h₆⟩ := hp p hi
  refine ⟨⟨h₁,h₂,h₃,?_,h₅⟩,h₆⟩
  intro d hd
  obtain ⟨hl,hb⟩ := mem_Icc.mp hd
  exact h₄ d (mem_Icc.mpr ⟨hl,by omega⟩)



end GoldbachSieve

set_option autoImplicit false
namespace GoldbachSieve
open Finset GoldbachAudit Filter

theorem slow_bound (M : ℕ → ℕ) :
    ∃ b : ℕ → ℕ, Monotone b ∧ Tendsto b atTop atTop ∧
    ∃ L : ℕ, ∀ n : ℕ, L ≤ n → (b n)^2 ≤ n ∧ M (b n) ≤ n := by
  let T := fun n => (range (n+1)).filter (fun k => k^2 ≤ n ∧ M k ≤ n)
  let b := fun n => (T n).sup id
  refine ⟨b,?_,?_,M 0,?_⟩
  · intro u v huv
    apply sup_mono
    intro t ht
    obtain ⟨hi,hl,hm⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_range.mpr (lt_of_lt_of_le (mem_range.mp hi)
      (by omega)),hl.trans huv,hm.trans huv⟩
  · apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop (M k+k^2+k)] with n hn
    exact le_sup (s:=T n) (f:=id) (b:=k)
      (mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,by omega⟩)
  intro n hn
  have hT : (T n).Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),by simp,hn⟩⟩
  obtain ⟨k,hk,he⟩ := exists_mem_eq_sup (T n) hT id
  change b n = k at he
  rw [he]
  exact (mem_filter.mp hk).2

theorem trial_mass_diverges :
    Tendsto (fun n : ℕ => recip (trialSet n)) atTop atTop := by
  let f := Set.indicator {p | Nat.Prime p} (fun n : ℕ => (1:ℝ) / n)
  have hf : ∀ n, 0 ≤ f n := by
    intro n
    exact Set.indicator_nonneg (fun p _ => by positivity) _
  have hg := (not_summable_iff_tendsto_nat_atTop_of_nonneg hf).mp not_summable_one_div_on_primes
  refine tendsto_atTop_mono ?_ hg
  intro n
  let T := (range n).filter Nat.Prime
  have hsub : T ⊆ trialSet n := by
    intro p hp
    obtain ⟨hi,hpr⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.two_le,(mem_range.mp hi).le⟩,hpr⟩
  refine le_trans (le_of_eq ?_) (recip_mono hsub)
  unfold recip T
  rw [sum_filter]
  refine sum_congr rfl (fun k _ => ?_)
  by_cases h : Nat.Prime k <;> simp [f,Set.indicator,h,one_div]

def Resilient (α θ ε : ℝ) (B N : ℕ) : Prop :=
  ∀ S : Finset ℕ, Valid N S → recip (corridor B θ N S) ≤ ε →
    ∃ P : Finset ℕ, (N:ℝ)^α < P.card ∧
      ∀ p ∈ P, GoodAt α θ B N p ∧ ∀ r ∈ S, ¬ r ∣ N-p

theorem rising_sieve {α : ℝ} (ha : α < 1) :
    ∃ θ ε : ℝ, 0 < θ ∧ θ < 1/2 ∧ 0 < ε ∧
    ∃ b : ℕ → ℕ, Monotone b ∧ Tendsto b atTop atTop ∧
      Tendsto (fun n => recip (trialSet (b n))) atTop atTop ∧
      ∃ L : ℕ, ∀ N : ℕ, L ≤ N → Even N →
        (b N)^2 ≤ N ∧ Resilient α θ ε (b N) N := by
  obtain ⟨θ,ε,ht,hu,he,h⟩ := two_sides ha
  choose M hM using h
  obtain ⟨b,hb,htend,L,hL⟩ := slow_bound M
  refine ⟨θ,ε,ht,hu,he,b,hb,htend,trial_mass_diverges.comp htend,L,?_⟩
  exact fun N hn hev => ⟨(hL N hn).1,hM (b N) N (hL N hn).2 hev⟩


end GoldbachSieve

set_option autoImplicit false
namespace GoldbachSieve
open Finset GoldbachAudit GoldbachSaturatedEnvelope Filter

noncomputable def outerPool (B : ℕ) (θ : ℝ) (N : ℕ) : Finset ℕ := by
  classical
  exact (range (N/2+1)).filter fun p => p.Prime ∧ Rough B (N-p) ∧
    ∀ r ∈ topTrials θ N, ¬ r ∣ N-p

noncomputable def middleTrials (B : ℕ) (θ : ℝ) (N : ℕ) :=
  corridor B θ N (trialSet N.sqrt)

noncomputable def middleHits (B : ℕ) (θ : ℝ) (N : ℕ) :=
  trimmedHits N (middleTrials B θ N)

theorem mem_outer {B N p : ℕ} {θ : ℝ} :
    p ∈ outerPool B θ N ↔ 2*p ≤ N ∧ p.Prime ∧ Rough B (N-p) ∧
    ∀ r ∈ topTrials θ N, ¬ r ∣ N-p := by
  classical
  unfold outerPool
  rw [mem_filter,mem_range]
  exact and_congr_left (fun _ => by omega)

theorem middle_restriction {B N p : ℕ} {θ : ℝ}
    (hi : p ∈ outerPool B θ N) :
    middleHits B θ N p = trimmedHits N (trialSet N.sqrt) p := by
  obtain ⟨hle,_,hb,ht⟩ := mem_outer.mp hi
  have hp : p ≤ N := by omega
  ext r
  rw [middleHits,mem_trimmed hp,mem_trimmed hp,middleTrials,in_corridor]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  rintro ⟨hr,hd,hq⟩
  have hpr := (valid_full_trials N _ hr).1
  have hlow : B < r := lt_of_not_ge (fun h => (rough_iff B _).mp hb r hpr.two_le h hd)
  have hu : (r:ℝ) < (N:ℝ)^θ := lt_of_not_ge (fun h =>
    ht r (mem_topTrials.mpr ⟨hpr,(valid_full_trials N _ hr).2,h⟩) hd)
  exact ⟨⟨hr,hlow,hu⟩,hd,hq⟩

theorem middle_exact {B N : ℕ} (θ : ℝ) (hn : 6 ≤ N) (hb : B^2 ≤ N) :
    Represented N ↔ 0 < (surviving (outerPool B θ N) (middleHits B θ N)).card := by
  rw [card_pos]
  constructor
  · intro h
    obtain ⟨p,hp,hle,hpass⟩ := (represented_iff_sieve hn).mp h
    have ht : B ≤ N.sqrt := Nat.le_sqrt'.mpr hb
    have hrough : Rough B (N-p) := by
      refine remaining hle ?_
      intro r hi
      obtain ⟨hr,hpr⟩ := mem_filter.mp hi
      exact hpass r hpr ((mem_Icc.mp hr).2.trans ht)
    have hi : p ∈ outerPool B θ N := by
      refine mem_outer.mpr ⟨hle,hp,hrough,?_⟩
      intro r hr hd
      obtain ⟨hpr,hb',_⟩ := mem_topTrials.mp hr
      exact hpass r hpr (Nat.le_sqrt'.mpr hb') ((Nat.modEq_iff_dvd' (by omega : p ≤ N)).mpr hd)
    refine ⟨p,mem_filter.mpr ⟨hi,?_⟩⟩
    rw [middle_restriction hi]
    apply Nat.eq_zero_of_not_pos
    intro hh
    obtain ⟨r,h₁⟩ := card_pos.mp hh
    obtain ⟨h₂,_⟩ := mem_filter.mp h₁
    obtain ⟨h₃,h₄⟩ := mem_filter.mp h₂
    obtain ⟨h₅,h₆⟩ := mem_filter.mp h₃
    exact hpass r h₆ (mem_Icc.mp h₅).2 h₄
  rintro ⟨p,hp⟩
  obtain ⟨hi,hz⟩ := mem_filter.mp hp
  obtain ⟨hle,hpr,_⟩ := mem_outer.mp hi
  rw [middle_restriction hi] at hz
  have hq := (trimmed_full_iff (by omega : p ≤ N) (by omega)).mp hz
  exact ⟨p,N-p,hpr,hq,by omega⟩

theorem excess_iff {B N : ℕ} (θ : ℝ) (hn : 6 ≤ N) (hb : B^2 ≤ N) :
    Represented N ↔
    hitOne (outerPool B θ N) (middleHits B θ N) <
    (outerPool B θ N).card + extraHits (outerPool B θ N) (middleHits B θ N) := by
  rw [middle_exact θ hn hb,← overlap_identity]
  omega

theorem middle_many {B N : ℕ} {α θ ε : ℝ} (h : Resilient α θ ε B N)
    {S : Finset ℕ} (hs : S ⊆ middleTrials B θ N) (hc : recip S ≤ ε) :
    (N:ℝ)^α < (surviving (outerPool B θ N) (trimmedHits N S)).card := by
  have hvalid : Valid N S :=
    fun r hr => valid_full_trials N r (in_corridor.mp (hs hr)).1
  obtain ⟨P,hP,hp⟩ := h S hvalid ((recip_mono (show corridor B θ N S ⊆ S from
    fun _ hr => (in_corridor.mp hr).1)).trans hc)
  refine hP.trans_le ?_
  suffices P ⊆ surviving (outerPool B θ N) (trimmedHits N S) by exact_mod_cast card_le_card this
  intro p hi
  obtain ⟨⟨hpr,_,hle,hrough,hpass⟩,hnot⟩ := hp p hi
  refine mem_filter.mpr ⟨mem_outer.mpr ⟨by omega,hpr,hrough,hpass⟩,?_⟩
  apply Nat.eq_zero_of_not_pos
  intro hh
  obtain ⟨r,hr⟩ := card_pos.mp hh
  obtain ⟨hs',hd,_⟩ := (mem_trimmed (by omega : p ≤ N)).mp hr
  exact hnot r hs' hd

theorem required_mass {B N : ℕ} {α θ ε : ℝ} (h : Resilient α θ ε B N)
    {S : Finset ℕ} (hs : S ⊆ middleTrials B θ N)
    (hf : ∀ p ∈ outerPool B θ N, (trimmedHits N S p).Nonempty) :
    ε < recip S := by
  by_contra! hc
  have hpos := (Real.rpow_nonneg (Nat.cast_nonneg N) α).trans_lt (middle_many h hs hc)
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.cast_pos.mp hpos)
  obtain ⟨hi,hz⟩ := mem_filter.mp hp
  exact (Nat.ne_of_gt (card_pos.mpr (hf p hi))) hz





end GoldbachSieve
end

-- OverlapMain.lean
section
set_option autoImplicit false
namespace GoldbachSieve
open Finset

theorem hitThree_slices {P S : Finset ℕ} {F : ℕ → Finset ℕ}
    (hp : ∀ p ∈ P, F p ⊆ S) :
    hitThree P F = ∑ r ∈ S, hitTwo (P.filter (fun p => r ∈ F p))
      (fun p => (F p).erase r) := by
  unfold hitThree hitTwo
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro p h
  have hsub : S.filter (fun r => r ∈ F p) = F p := by
    ext r
    exact mem_filter.trans (and_iff_right_of_imp (fun hmem => hp p h hmem))
  rw [← sum_filter,hsub]
  have hh : (∑ r ∈ F p, ((F p).erase r).card * (((F p).erase r).card - 1)) =
      ∑ _r ∈ F p, ((F p).card-1)*((F p).card-2) := by
    apply sum_congr rfl
    intro r hr
    rw [card_erase_of_mem hr, Nat.sub_sub]
  rw [hh,sum_const,smul_eq_mul,mul_assoc]

theorem hitThree_intersections {P S : Finset ℕ} {F : ℕ → Finset ℕ}
    (hp : ∀ p ∈ P, F p ⊆ S) :
    hitThree P F = ∑ r ∈ S, ∑ s ∈ S.erase r, ∑ t ∈ (S.erase r).erase s,
      (P.filter (fun p => r ∈ F p ∧ s ∈ F p ∧ t ∈ F p)).card := by
  rw [hitThree_slices hp]
  apply sum_congr rfl
  intro r _
  have hsub : ∀ p ∈ P.filter (fun p => r ∈ F p), (F p).erase r ⊆ S.erase r := by
    intro p h s hs
    exact mem_erase.mpr ⟨(mem_erase.mp hs).1,hp p (mem_filter.mp h).1 (mem_erase.mp hs).2⟩
  rw [hitTwo_intersections hsub]
  apply sum_congr rfl
  intro s hs
  apply sum_congr rfl
  intro t ht
  rw [filter_filter]
  have hsr : s ≠ r := (mem_erase.mp hs).1
  have htr : t ≠ r := (mem_erase.mp (mem_erase.mp ht).2).1
  congr 1
  ext p
  simp only [mem_filter,mem_erase]
  tauto

def cubicChoice (B C : ℕ) := C / B + 2

theorem cubic_strict_gain {B C : ℕ} (hb : 0 < B) :
    C < (2*cubicChoice B C-1)*B := by
  have he := Nat.mod_add_div C B
  have ht := Nat.mod_lt C hb
  rw [cubicChoice,show 2*(C/B+2)-1=2*(C/B)+3 by omega]
  nlinarith

theorem cubic_step {a B C : ℕ} (ha : 1 ≤ a) :
    (2*a-1)*B*(a+2) + C*a ≤ (2*(a+1)-1)*B*a + C*(a+2) ↔
      (a-1)*B ≤ C := by
  have h₁ : 2*a-1 = 2*(a-1)+1 := by omega
  have h₂ : 2*(a+1)-1 = 2*(a-1)+3 := by omega
  have h₃ : a = (a-1)+1 := by omega
  rw [h₁,h₂]
  constructor <;> intro h <;> nlinarith only [h,congrArg (fun x => x*B) h₃]

theorem cubic_above_union_bound (P : Finset ℕ) (F : ℕ → Finset ℕ)
    (h : 0 < hitTwo P F) : P.card < (surviving P F).card + hitOne P F := by
  have hl := cubic_lower (a:=cubicChoice (hitTwo P F) (hitThree P F))
    (le_trans (by decide : 1 ≤ 2) (Nat.le_add_left ..)) P F
  apply lt_of_not_ge
  intro hn
  have ht := cubic_strict_gain (C:=hitThree P F) h
  have hs := Nat.mul_le_mul_left (cubicChoice (hitTwo P F) (hitThree P F) *
    (cubicChoice (hitTwo P F) (hitThree P F)+1)) hn
  omega



end GoldbachSieve

set_option autoImplicit false
namespace GoldbachSieve
open Finset GoldbachSaturatedEnvelope GoldbachAudit

theorem rough_multiplicity {B q d : ℕ} (hq : 0 < q) (hrough : Rough B q)
    (hpow : q < (B+1)^d) : q.primeFactors.card < d := by
  have hp : ∀ r ∈ q.primeFactors, B+1 ≤ r := by
    intro r hr
    have ht := Nat.prime_of_mem_primeFactors hr
    by_contra! h
    exact (rough_iff B q).mp hrough r ht.two_le (by omega) (Nat.dvd_of_mem_primeFactors hr)
  have hl : (B+1)^q.primeFactors.card ≤ q := by
    calc
      _ = ∏ _r ∈ q.primeFactors, (B+1) := by rw [prod_const]
      _ ≤ ∏ r ∈ q.primeFactors, r := prod_le_prod (fun _ _ => Nat.zero_le _) hp
      _ ≤ q := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  by_contra! h
  exact (not_le_of_gt hpow) ((Nat.pow_le_pow_right (by omega) h).trans hl)

theorem trimmed_multiplicity {B N p d : ℕ} {S : Finset ℕ}
    (hs : Valid N S) (hp : p < N) (hrough : Rough B (N-p)) (hpow : N-p < (B+1)^d) :
    (trimmedHits N S p).card < d := by
  refine lt_of_le_of_lt (card_le_card ?_) (rough_multiplicity (by omega : 0 < N-p) hrough hpow)
  intro r hr
  obtain ⟨h₁,h₂,_⟩ := (mem_trimmed hp.le).mp hr
  exact Nat.mem_primeFactors.mpr ⟨(hs r h₁).1,h₂,by omega⟩

theorem triple_exact {P : Finset ℕ} {F : ℕ → Finset ℕ}
    (hc : ∀ p ∈ P, (F p).card < 4) :
    6*P.card + 3*hitTwo P F = 6*((surviving P F).card + hitOne P F) + hitThree P F := by
  have hh : 3*hitTwo P F = 6*extraHits P F + hitThree P F := by
    unfold hitTwo extraHits hitThree
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    have hk := hc p hp
    generalize (F p).card = k at hk ⊢
    interval_cases k <;> decide
  rw [hh,overlap_identity,mul_add,add_assoc]

theorem fourth_root_exact {N B : ℕ} {P S : Finset ℕ} (hs : Valid N S)
    (hp : ∀ p ∈ P, 0 < p ∧ p < N ∧ Rough B (N-p)) (hcut : N ≤ (B+1)^4) :
    6*P.card + 3*hitTwo P (trimmedHits N S) =
      6*((surviving P (trimmedHits N S)).card + hitOne P (trimmedHits N S))
        + hitThree P (trimmedHits N S) := by
  refine triple_exact fun p h => ?_
  obtain ⟨h₀,h₁,h₂⟩ := hp p h
  exact trimmed_multiplicity hs h₁ h₂ (by omega)

theorem disjoint_count {P : Finset ℕ} {F : ℕ → Finset ℕ}
    (h : ∀ p ∈ P, (F p).card ≤ 1) :
    (surviving P F).card + hitOne P F = P.card := by
  have hh : extraHits P F = 0 := sum_eq_zero fun p hp => Nat.sub_eq_zero_of_le (h p hp)
  rw [overlap_identity,hh,add_zero]

theorem high_tail_exact {N B : ℕ} {P S : Finset ℕ} (hs : Valid N S)
    (hp : ∀ p ∈ P, p ≤ N ∧ Rough B (N-p))
    (ht : ∀ r ∈ S, N ≤ (B+1)*r^2) :
    (surviving P (trimmedHits N S)).card + hitOne P (trimmedHits N S) = P.card := by
  apply disjoint_count
  intro p h
  obtain ⟨h₁,h₂⟩ := hp p h
  apply trimmed_disjoint hs h₁ h₂
  intro r hr
  exact (Nat.sub_le _ _).trans (ht r ((mem_trimmed h₁).mp hr).1)

theorem cube_root_exact {N B : ℕ} {P S : Finset ℕ} (hs : Valid N S)
    (hp : ∀ p ∈ P, p ≤ N ∧ Rough B (N-p)) (ht : N ≤ (B+1)^3) :
    (surviving P (trimmedHits N S)).card + hitOne P (trimmedHits N S) = P.card := by
  apply disjoint_count
  intro p h
  obtain ⟨h₁,h₂⟩ := hp p h
  exact trimmed_after_cube hs h₁ h₂ ((Nat.sub_le _ _).trans ht)



end GoldbachSieve

set_option autoImplicit false
namespace GoldbachSieve
open Finset GoldbachSaturatedEnvelope GoldbachAudit

def trialPool (N B : ℕ) : Finset ℕ :=
  (range (N/2+1)).filter (fun p => p.Prime ∧ Rough B (N-p))

def reducedList (N : ℕ) := trimmedHits N (trialSet N.sqrt)

theorem trialPool_spec {N B p : ℕ} (hp : p ∈ trialPool N B) :
    p.Prime ∧ 2*p ≤ N ∧ Rough B (N-p) := by
  obtain ⟨h,hp',hr⟩ := mem_filter.mp hp
  have := mem_range.mp h
  exact ⟨hp',by omega,hr⟩

theorem pool_pair_iff {N B : ℕ} (hn : 6 ≤ N) (hb : B ≤ N.sqrt) :
    Represented N ↔ 0 < (surviving (trialPool N B) (reducedList N)).card := by
  rw [card_pos]
  constructor
  · intro h
    obtain ⟨p,hp,hle,hs⟩ := (represented_iff_sieve hn).mp h
    have hr : Rough B (N-p) := by
      apply remaining hle
      intro r hh
      obtain ⟨hi,hr⟩ := mem_filter.mp hh
      exact hs r hr ((mem_Icc.mp hi).2.trans hb)
    have hi : p ∈ trialPool N B :=
      mem_filter.mpr ⟨mem_range.mpr (by omega),hp,hr⟩
    refine ⟨p,mem_filter.mpr ⟨hi,?_⟩⟩
    by_contra! hne
    obtain ⟨r,hm⟩ := card_pos.mp (Nat.pos_of_ne_zero hne)
    obtain ⟨hres,_⟩ := mem_filter.mp hm
    obtain ⟨htrial,hmod⟩ := mem_filter.mp hres
    obtain ⟨hi,hr'⟩ := mem_filter.mp htrial
    exact hs r hr' (mem_Icc.mp hi).2 hmod
  · rintro ⟨p,hh⟩
    obtain ⟨hi,ht⟩ := mem_filter.mp hh
    obtain ⟨hp,hle,_⟩ := trialPool_spec hi
    have hq := (trimmed_full_iff (by omega : p ≤ N) (by omega)).mp ht
    exact ⟨p,N-p,hp,hq,by omega⟩

theorem cubic_sufficient {N B a : ℕ} (hn : 6 ≤ N) (hb : B ≤ N.sqrt) (ha : 1 ≤ a)
    (h : a*(a+1)*hitOne (trialPool N B) (reducedList N) +
        hitThree (trialPool N B) (reducedList N) <
      a*(a+1)*(trialPool N B).card + (2*a-1)*hitTwo (trialPool N B) (reducedList N)) :
    Represented N := by
  rw [pool_pair_iff hn hb]
  apply Nat.pos_of_ne_zero
  intro hzero
  have hh := cubic_lower ha (trialPool N B) (reducedList N)
  rw [hzero,zero_add] at hh
  exact (not_le_of_gt h) hh

theorem fourth_root_iff {N B : ℕ} (hn : 6 ≤ N) (hb : B ≤ N.sqrt) (ht : N ≤ (B+1)^4) :
    Represented N ↔
      6*hitOne (trialPool N B) (reducedList N) + hitThree (trialPool N B) (reducedList N) <
      6*(trialPool N B).card + 3*hitTwo (trialPool N B) (reducedList N) := by
  have hp : ∀ p ∈ trialPool N B, 0 < p ∧ p < N ∧ Rough B (N-p) := by
    intro p h
    obtain ⟨h₁,h₂,h₃⟩ := trialPool_spec h
    exact ⟨h₁.pos, by omega,h₃⟩
  have h := fourth_root_exact (valid_full_trials N) hp ht
  rw [pool_pair_iff hn hb]
  unfold reducedList
  omega

theorem cube_root_iff {N B : ℕ} (hn : 6 ≤ N) (hb : B ≤ N.sqrt) (ht : N ≤ (B+1)^3) :
    Represented N ↔
      (∑ r ∈ trialSet N.sqrt,
        ((trialPool N B).filter (fun p => r ∈ reducedList N p)).card) < (trialPool N B).card := by
  have hp : ∀ p ∈ trialPool N B, p ≤ N ∧ Rough B (N-p) := by
    intro p h
    obtain ⟨_,h₂,h₃⟩ := trialPool_spec h
    exact ⟨by omega,h₃⟩
  have hf : ∀ p ∈ trialPool N B, reducedList N p ⊆ trialSet N.sqrt :=
    fun _ _ _ hr => (mem_filter.mp (mem_filter.mp hr).1).1
  have h := cube_root_exact (valid_full_trials N) hp ht
  rw [pool_pair_iff hn hb,← hitOne_intersections hf]
  unfold reducedList
  omega



end GoldbachSieve
end

#check GoldbachSieve.rising_sieve
#print axioms GoldbachSieve.rising_sieve

#check GoldbachSieve.log_top
#print axioms GoldbachSieve.log_top

#check GoldbachSieve.excess_iff
#print axioms GoldbachSieve.excess_iff

#check GoldbachSieve.middle_many
#print axioms GoldbachSieve.middle_many

#check GoldbachSieve.required_mass
#print axioms GoldbachSieve.required_mass

#check GoldbachSieve.fourth_root_iff
#print axioms GoldbachSieve.fourth_root_iff

#check GoldbachSieve.cube_root_iff
#print axioms GoldbachSieve.cube_root_iff

/- A single application of the asymptotic theorem. Even after omitting
an exceptional set of size at most N^α, any cover of the remaining
outer pool by middle factors has to pay a positive reciprocal sum. -/
namespace GoldbachSieve
open Finset GoldbachAudit Filter GoldbachSaturatedEnvelope
set_option autoImplicit false

theorem main_sieve {α : ℝ} (ha : α < 1) :
    ∃ θ ε : ℝ, 0 < θ ∧ θ < 1/2 ∧ 0 < ε ∧
    ∃ b : ℕ → ℕ, Monotone b ∧ Tendsto b atTop atTop ∧
      Tendsto (fun n => recip (trialSet (b n))) atTop atTop ∧
    ∃ L : ℕ, ∀ N : ℕ, L ≤ N → Even N →
      (b N)^2 ≤ N ∧
      (∀ S : Finset ℕ, S ⊆ middleTrials (b N) θ N → recip S ≤ ε →
         (N:ℝ)^α < (surviving (outerPool (b N) θ N) (trimmedHits N S)).card) ∧
      (∀ S E : Finset ℕ, S ⊆ middleTrials (b N) θ N → (E.card:ℝ) ≤ (N:ℝ)^α →
        (∀ p ∈ outerPool (b N) θ N, p ∉ E → (trimmedHits N S p).Nonempty) →
        ε < recip S) ∧
      (Represented N ↔ hitOne (outerPool (b N) θ N) (middleHits (b N) θ N) <
        (outerPool (b N) θ N).card + extraHits (outerPool (b N) θ N) (middleHits (b N) θ N)) := by
  obtain ⟨θ,ε,ht,hu,he,b,hb,htend,hdiv,L,hL⟩ := rising_sieve ha
  refine ⟨θ,ε,ht,hu,he,b,hb,htend,hdiv,L+6,?_⟩
  intro N hn hev
  obtain ⟨hB,hR⟩ := hL N (by omega) hev
  refine ⟨hB,fun S hs hc => middle_many hR hs hc,?_,excess_iff θ (by omega) hB⟩
  intro S E hs hec hhit
  by_contra! hc
  have hsub : surviving (outerPool (b N) θ N) (trimmedHits N S) ⊆ E := by
    intro p hp
    obtain ⟨hi,hzero⟩ := mem_filter.mp hp
    by_contra hnot
    exact (Nat.ne_of_gt (card_pos.mpr (hhit p hi hnot))) hzero
  have hle : ((surviving (outerPool (b N) θ N) (trimmedHits N S)).card:ℝ) ≤ E.card :=
    by exact_mod_cast card_le_card hsub
  exact (not_lt_of_ge (hle.trans hec)) (middle_many hR hs hc)

/- Two subsets of the same initial pool. Equality of the first three
factorial moments need not determine positivity on arbitrary subfamilies. -/
def exampleA : Finset ℕ := {3,11,13,23,47,101,149,167}
def exampleB : Finset ℕ := {5,7,17,29,37,41,79,89}

def threeStats (P : Finset ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (P.card,hitOne P (reducedList 2312),hitTwo P (reducedList 2312),
    hitThree P (reducedList 2312))

def actualPairs (P : Finset ℕ) :=
  (P.filter fun p => Nat.Prime (2312-p)).card

set_option maxRecDepth 2500 in
set_option maxHeartbeats 6000000 in
theorem equal_three_stats :
    (∀ p ∈ exampleA, Nat.Prime p ∧ 2*p ≤ 2312 ∧ Rough 2 (2312-p)) ∧
    (∀ p ∈ exampleB, Nat.Prime p ∧ 2*p ≤ 2312 ∧ Rough 2 (2312-p)) ∧
    threeStats exampleA = (8,16,24,24) ∧ threeStats exampleB = (8,16,24,24) ∧
    actualPairs exampleA = 1 ∧ actualPairs exampleB = 0 := by
  have hA : (exampleA.filter fun p => Nat.Prime (2312-p)) = {3} := by
    ext p
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hp,hq⟩
      simp only [exampleA,mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at hq ⊢
    · rintro rfl
      exact ⟨by decide, by norm_num⟩
  have hB : (exampleB.filter fun p => Nat.Prime (2312-p)) = ∅ := by
    ext p
    rw [mem_filter]
    constructor
    · rintro ⟨hp,hq⟩
      simp only [exampleB,mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at hq
    · intro hp
      simp at hp
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold actualPairs
    rw [hA, card_singleton]
  · unfold actualPairs
    rw [hB, card_empty]

theorem no_three_stat_test :
    ¬ ∃ Test : (ℕ × ℕ × ℕ × ℕ) → Prop, ∀ P : Finset ℕ,
      P ⊆ trialPool 2312 2 → (Test (threeStats P) ↔ 0 < actualPairs P) := by
  rintro ⟨Test,h⟩
  obtain ⟨ha,hb,hta,htb,hia,hib⟩ := equal_three_stats
  have hi : ∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p ∧ 2*p ≤ 2312 ∧ Rough 2 (2312-p)) →
      P ⊆ trialPool 2312 2 := by
    intro P hP p hp
    obtain ⟨hpr,hle,hr⟩ := hP p hp
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hpr,hr⟩
  have h₁ := h exampleA (hi _ ha)
  have h₂ := h exampleB (hi _ hb)
  rw [hta,hia] at h₁
  rw [htb,hib] at h₂
  exact (Nat.lt_irrefl 0) (h₂.mp (h₁.mpr (by decide)))

#print axioms main_sieve
#print axioms equal_three_stats
#print axioms no_three_stat_test
#check main_sieve
#check no_three_stat_test
end GoldbachSieve

/- Dual certificate for all normalized cubic pointwise minorants, on a
   finite family of hit counts. No assumptions on the distribution. -/
namespace GoldbachSieve
open Finset
set_option autoImplicit false
noncomputable def evalCubic (u v w x : ℝ) :=
  1 + u*x + v*x*(x-1) + w*x*(x-1)*(x-2)

set_option maxHeartbeats 800000 in
theorem cubic_dual_point (u v w a x : ℝ) :
    (a-1)*(a*(a+1)*(evalCubic u v w x - (1-x)) -
       ((2*a-1)*(x*(x-1)) - x*(x-1)*(x-2))) =
    ((a+1) * evalCubic u v w 1) * (x*(a-x)*(a+1-x)) +
    ((a+1) * evalCubic u v w a) * ((a-1)*(x*(x-1))-x*(x-1)*(x-2)) +
    ((a-1) * evalCubic u v w (a+1)) * (x*(x-1)*(x-2)-(a-2)*(x*(x-1))) := by
  unfold evalCubic
  ring

theorem slot_nonneg (a k : ℕ) :
    0 ≤ (k:ℝ)*((a:ℝ)-k)*(a+1-(k:ℝ)) := by
  rcases le_or_gt k a with h|h
  · have hl : (k:ℝ) ≤ a := by exact_mod_cast h
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by linarith)
  · have hl : (a:ℝ)+1 ≤ k := by exact_mod_cast (show a+1 ≤ k by omega)
    exact mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)) (by linarith)

set_option maxHeartbeats 800000 in
theorem cubic_optimal (P : Finset ℕ) (k : ℕ → ℕ) (a : ℕ) (ha : 2 ≤ a)
    (u v w : ℝ) (h : ∀ j : ℕ, 1 ≤ j → evalCubic u v w j ≤ 0)
    (B C : ℝ) (hB : B = ∑ p ∈ P, (k p:ℝ)*((k p:ℝ)-1))
    (hC : C = ∑ p ∈ P, (k p:ℝ)*((k p:ℝ)-1)*((k p:ℝ)-2))
    (hlo : ((a:ℝ)-2)*B ≤ C) (hhi : C ≤ ((a:ℝ)-1)*B) :
    (a:ℝ)*(a+1)*((∑ p ∈ P, evalCubic u v w (k p)) -
      ∑ p ∈ P, (1-(k p:ℝ))) ≤ (2*(a:ℝ)-1)*B - C := by
  have ha' : 2 ≤ (a:ℝ) := by exact_mod_cast ha
  have hu : evalCubic u v w 1 ≤ 0 := by simpa using h 1 le_rfl
  have hv := h a (by omega)
  have hw : evalCubic u v w ((a:ℝ)+1) ≤ 0 := by simpa using h (a+1) (by omega)
  have hs := sum_congr (s₁ := P) (s₂ := P) rfl
    (fun p _ => cubic_dual_point u v w a (k p))
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← hB, ← hC] at hs
  have hz : 0 ≤ ∑ p ∈ P, (k p:ℝ)*((a:ℝ)-k p)*(a+1-(k p:ℝ)) :=
    sum_nonneg (fun p _ => slot_nonneg a (k p))
  have h₁ := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (a:ℝ)+1 by linarith) hu) hz
  have h₂ := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (a:ℝ)+1 by linarith) hv) (sub_nonneg.mpr hhi)
  have h₃ := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (a:ℝ)-1 by linarith) hw) (sub_nonneg.mpr hlo)
  have hn := hs.trans_le (add_nonpos (add_nonpos h₁ h₂) h₃)
  rw [sum_sub_distrib]
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hn (by linarith : 0 < (a:ℝ)-1))

#print axioms cubic_optimal
end GoldbachSieve

namespace GoldbachSieve
open Finset
set_option autoImplicit false

/-- The cubic with a = 3 leaves a credit of two units, on the scale
    of twelfths, at every independently certified double hit. -/
theorem double_credit (P : Finset ℕ) (F : ℕ → Finset ℕ)
    (D : Finset ℕ) (hd : D ⊆ P) (h2 : ∀ p ∈ D, (F p).card = 2) :
    12*P.card + (5*hitTwo P F + 2*D.card) ≤
      12*((surviving P F).card + hitOne P F) + hitThree P F := by
  have ht : (∑ p ∈ P, if p ∈ D then (2:ℕ) else 0) = 2*D.card := by
    rw [← sum_filter, show P.filter (fun p => p ∈ D) = D from by
      ext p
      rw [mem_filter]
      exact ⟨fun hp => hp.2, fun hp => ⟨hd hp,hp⟩⟩]
    simp [mul_comm]
  have hc : 5*hitTwo P F + 2*D.card ≤ 12*extraHits P F + hitThree P F := by
    rw [← ht]
    unfold hitTwo extraHits hitThree
    rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro p _
    by_cases h : p ∈ D
    · simp [h, h2 p h]
    · rw [if_neg h,add_zero]
      exact cubic_local (a:=3) (by decide) (F p).card
  rw [overlap_identity,mul_add _ P.card]
  omega

#print axioms double_credit
end GoldbachSieve
