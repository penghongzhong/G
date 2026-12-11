import Goldbach19

/- Exact finite two-sided comparison and its analytic inputs. -/
noncomputable section
namespace GoldbachBalance
open Finset GoldbachProducts
set_option autoImplicit false

def D (N : ℕ) : ℝ := products N 8 9 4 4
def A (N : ℕ) : ℝ := leftRough N 8
def B (N : ℕ) : ℝ := mixed N 8 9 4
def C (N : ℕ) : ℝ := loss N 8 4
def E (N : ℕ) : ℝ := count N (extra N 9 4) (block N 8 4)
def Eupper (N : ℕ) : ℝ := count N (extra N 9 4) (rough N 8)

theorem exact_switch {N : ℕ} (hn : 256 ≤ N) :
    B N = count N Nat.Prime (block N 8 4) + D N + E N := by
  classical
  unfold B mixed D products E
  simp only [count_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro p hi
  by_cases hp : p.Prime
  · have hb : ¬block N 9 4 p := fun h => block_composite h hp
    have hr := prime_rough hp (window_large hn hi (by decide : 2 ≤ 9)).1
    simp [hp,hb,hr,extra]
  · by_cases hb : block N 9 4 p
    · simp [hp,hb,hb.1,extra]
    · simp [hp,hb,extra]

theorem exact_difference {N : ℕ} (hn : 256 ≤ N) :
    D N - good N = B N - A N + C N - E N := by
  have h := sum_split (N:=N) (s:=8) (k:=4)
    (fun _ hi _ => (window_large hn hi (by decide : 2 ≤ 8)).2)
  unfold A C
  linarith only [h,exact_switch hn]

theorem tail_control (N : ℕ) : 0 ≤ E N ∧ E N ≤ Eupper N :=
  ⟨count_nonneg _ _ _,count_mono fun _ _ ha hb => ⟨ha,hb.1⟩⟩

theorem comparison {N : ℕ} (hn : 256 ≤ N) :
    B N - A N - Eupper N ≤ D N - good N ∧
    D N - good N ≤ B N - A N + C N := by
  have hc : 0 ≤ C N := count_nonneg _ _ _
  obtain ⟨he,hu⟩ := tail_control N
  rw [exact_difference hn]
  constructor <;> linarith only [hc,he,hu]

/-- The two lower estimates and four upper estimates must be supplied. -/
theorem band {N : ℕ} {X a b : ℝ} (hn : 256 ≤ N)
    (ha : a * X ≤ A N) (ha' : A N ≤ b * X)
    (hb : 173939 * X ≤ 10000 * B N)
    (hb' : 10000 * B N ≤ 176195 * X)
    (hc : 10000 * C N ≤ 1093 * X)
    (he : 10000 * Eupper N ≤ 2783 * X) :
    (171156 - 10000*b)*X ≤ 10000*(D N - good N) ∧
    10000*(D N - good N) ≤ (177288 - 10000*a)*X := by
  obtain ⟨hl,hu⟩ := comparison hn
  constructor <;> linarith only [hl,hu,ha,ha',hb,hb',hc,he]

theorem band_of_estimates {N : ℕ} {X : ℝ} (hn : 256 ≤ N)
    (ha : 4458144 * X ≤ 1000000 * A N) (ha' : 1000000 * A N ≤ 4527172 * X)
    (hb : 17394280 * X ≤ 1000000 * B N)
    (hb' : 1000000 * B N ≤ 17619443 * X)
    (hc : 1000000 * C N ≤ 109230 * X)
    (he : 1000000 * Eupper N ≤ 278181 * X) :
    1258892 * X ≤ 100000 * (D N - good N) ∧
    100000 * (D N - good N) ≤ 1327053 * X ∧ 1258892 * X ≤ 100000 * D N := by
  obtain ⟨hl,hu⟩ := comparison hn
  have hg : 0 ≤ good N := count_nonneg _ _ _
  refine ⟨?_,?_,?_⟩ <;> linarith only [hl,hu,ha,ha',hb,hb',hc,he,hg]

theorem product_test {N : ℕ} {X : ℝ} (hn : 256 ≤ N) (hx : 0 < X)
    (ha : 4458144 * X ≤ 1000000 * A N)
    (hb : 1000000 * B N ≤ 17619443 * X)
    (hc : 1000000 * C N ≤ 109230 * X)
    (hd : 13271 * X ≤ 1000 * D N) :
    GoldbachCircle.Represented N ∧ 47 * X ≤ 100000 * good N := by
  have hg : 47 * X ≤ 100000 * good N := by
    linarith only [(comparison hn).2,ha,hb,hc,hd,hx]
  exact ⟨represented (by linarith only [hg,hx]),hg⟩

end GoldbachBalance
end

noncomputable section
namespace GoldbachBalance
open Finset GoldbachProducts GoldbachParity
set_option autoImplicit false

/-- A signed divisor polynomial; for squarefree r this is a product
    of local factors 1 - p * 1_{p | n}. -/
def kernel (r n : ℕ) : ℝ :=
  ∑ d ∈ r.divisors, if d ∣ n then mob d * (d : ℝ) else 0

def denom (S : Finset ℕ) : ℝ := ∑ r ∈ S, (Nat.totient r : ℝ)⁻¹
def raw (S : Finset ℕ) (n : ℕ) : ℝ :=
  ((∑ r ∈ S, (Nat.totient r : ℝ)⁻¹ * kernel r n) / denom S)^2

def clean (w n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → w < p
def tilt (K V a : ℝ) (n : ℕ) := (a / (V * Real.log n) - K) / (1 - K)
def mix (t y : ℝ) : ℝ := (1-t)*y+t
def model (w : ℕ) (S : Finset ℕ) (V a : ℝ) (n : ℕ) : ℝ := by
  classical
  exact if clean w n then mix (tilt (denom S)⁻¹ V a n) (raw S n) else 0

def prime (n : ℕ) : ℝ := if n.Prime then 1 else 0
def rest (F : ℕ → ℝ) (n : ℕ) := if n.Prime then 0 else F n
def agrees (N : ℕ) (F : ℕ → ℝ) : Prop :=
  ∀ p : ℕ, N/16 < p → p.Prime → F p = 1

theorem kernel_at_prime {r p : ℕ} (hr : 0 < r) (hp : p.Prime) (hlt : r < p) :
    kernel r p = 1 := by
  unfold kernel
  rw [sum_eq_single_of_mem 1 (Nat.mem_divisors.mpr ⟨one_dvd _,hr.ne'⟩)]
  · simp [mob]
  intro d hd hn
  have he : ¬ d ∣ p := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h1|h1
    · exact hn h1
    · have hu := Nat.le_of_dvd hr (Nat.dvd_of_mem_divisors hd)
      omega
  exact if_neg he

theorem denom_pos {S : Finset ℕ} (h : 1 ∈ S) : 0 < denom S := by
  apply sum_pos' (fun _ _ => by positivity)
  exact ⟨1,h,by simp⟩

theorem raw_at_prime {p : ℕ} {S : Finset ℕ} (hp : p.Prime)
    (hh : 1 ∈ S) (hr : ∀ r ∈ S, 0 < r ∧ r < p) : raw S p = 1 := by
  have he : (∑ r ∈ S, (Nat.totient r : ℝ)⁻¹ * kernel r p) = denom S := by
    apply sum_congr rfl
    intro r h
    rw [kernel_at_prime (hr r h).1 hp (hr r h).2,mul_one]
  rw [raw,he,div_self (denom_pos hh).ne',one_pow]

theorem calibration {K V a : ℝ} (hk : K ≠ 1) (n : ℕ) :
    mix (tilt K V a n) K = a / (V * Real.log n) := by
  have h : 1-K ≠ 0 := sub_ne_zero.mpr (Ne.symm hk)
  unfold mix tilt
  generalize a / (V * Real.log n) = y
  field_simp
  ring

theorem model_agrees {N w : ℕ} {S : Finset ℕ} (hw : w ≤ N/16)
    (hh : 1 ∈ S) (hr : ∀ r ∈ S, 0 < r ∧ r ≤ N/16) (V a : ℝ) :
    agrees N (model w S V a) := by
  intro p h hp
  have hc : clean w p := by
    intro r h1 h2
    rcases (Nat.dvd_prime hp).mp h2 with he|he
    · exact (h1.ne_one he).elim
    · omega
  have hs : ∀ r ∈ S, 0 < r ∧ r < p :=
    fun r h1 => ⟨(hr r h1).1,lt_of_le_of_lt (hr r h1).2 h⟩
  rw [model,if_pos hc,raw_at_prime hp hh hs,mix]
  ring

theorem rest_prime (F : ℕ → ℝ) {n : ℕ} (hp : n.Prime) : rest F n = 0 :=
  if_pos hp

theorem rest_eq {N n : ℕ} {F : ℕ → ℝ} (hf : agrees N F) (hn : N/16 < n) :
    rest F n = F n - prime n := by
  by_cases hp : n.Prime
  · simp [rest,prime,hp,hf n hn hp]
  · simp [rest,prime,hp]

theorem rest_nonneg {w n : ℕ} {S : Finset ℕ} {V a : ℝ}
    (hl : 0 ≤ tilt (denom S)⁻¹ V a n) (hu : tilt (denom S)⁻¹ V a n ≤ 1) :
    0 ≤ rest (model w S V a) n := by
  classical
  unfold rest model
  split
  · exact le_rfl
  split
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg _)) hl
  · exact le_rfl

end GoldbachBalance
end

noncomputable section
namespace GoldbachBalance
open Finset GoldbachProducts
set_option autoImplicit false

def corr (N : ℕ) (f g : ℕ → ℝ) : ℝ :=
  ∑ p ∈ window N, f p * g (N-p)

theorem prime_corr (N : ℕ) : corr N prime prime = good N := by
  classical
  rw [good,count_sum,corr]
  apply sum_congr rfl
  intro p _
  by_cases hp : p.Prime <;> by_cases hq : (N-p).Prime <;> simp [prime,hp,hq]

theorem transfer {N : ℕ} {F G : ℕ → ℝ} (hf : agrees N F) (hg : agrees N G) :
    corr N (rest F) (rest G) =
      corr N F G - corr N prime G - corr N F prime + good N := by
  rw [← prime_corr]
  unfold corr
  rw [← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hp
  have h3 : N/16 < N-p := by omega
  rw [rest_eq hf h1,rest_eq hg h3]
  ring

theorem transfer_error {N : ℕ} {F G : ℕ → ℝ} {a b X ε : ℝ}
    (hf : agrees N F) (hg : agrees N G)
    (h1 : |corr N F G - a*b*X| ≤ ε)
    (h2 : |corr N prime G - b*X| ≤ ε)
    (h3 : |corr N F prime - a*X| ≤ ε) :
    |corr N (rest F) (rest G) - ((a*b-a-b)*X + good N)| ≤ 3*ε := by
  rw [transfer hf hg]
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith

theorem criterion {N : ℕ} {F G : ℕ → ℝ} {a b X ε : ℝ}
    (hf : agrees N F) (hg : agrees N G)
    (h1 : |corr N F G - a*b*X| ≤ ε)
    (h2 : |corr N prime G - b*X| ≤ ε)
    (h3 : |corr N F prime - a*X| ≤ ε)
    (h4 : (a*b-a-b)*X + 3*ε < corr N (rest F) (rest G)) :
    GoldbachCircle.Represented N := by
  have hu := (abs_le.mp (transfer_error hf hg h1 h2 h3)).2
  apply represented
  linarith only [hu,h4]

theorem signed_model {N w : ℕ} {S : Finset ℕ} {V X ε : ℝ}
    (hw : w ≤ N/16) (hh : 1 ∈ S) (hr : ∀ r ∈ S, 0 < r ∧ r ≤ N/16)
    (h1 : |corr N (model w S V 2) (model w S V 2) - 4*X| ≤ ε)
    (h2 : |corr N prime (model w S V 2) - 2*X| ≤ ε)
    (h3 : |corr N (model w S V 2) prime - 2*X| ≤ ε) :
    |corr N (rest (model w S V 2)) (rest (model w S V 2)) - good N| ≤ 3*ε := by
  have hf := model_agrees hw hh hr V 2
  have h1' : |corr N (model w S V 2) (model w S V 2) - 2*2*X| ≤ ε := by
    norm_num
    exact h1
  have h := transfer_error hf hf h1' h2 h3
  norm_num at h
  exact h

end GoldbachBalance
end

noncomputable section
namespace GoldbachBalance
open Finset GoldbachProducts
set_option autoImplicit false

/-- Two elementary divisor tests only. No primality test in this predicate. -/
def full (N s n : ℕ) : Prop :=
  (∀ d : ℕ, 2 ≤ d → d ∣ n → N < d^s) ∧
  ∃ d : ℕ, d ∣ n ∧ 2 ≤ d ∧ d < n

/-- Remove primes in the calibrated model via a proper divisor. -/
def byDivisor (F : ℕ → ℝ) (n : ℕ) : ℝ := by
  classical
  exact if ∃ d : ℕ, d ∣ n ∧ 2 ≤ d ∧ d < n then F n else 0

theorem byDivisor_eq {n : ℕ} (hn : 2 ≤ n) (F : ℕ → ℝ) :
    byDivisor F n = rest F n := by
  classical
  unfold byDivisor rest
  by_cases hp : n.Prime
  · rw [if_neg (mt (Nat.not_prime_iff_exists_dvd_lt hn).mpr (not_not.mpr hp)),if_pos hp]
  · rw [if_pos ((Nat.not_prime_iff_exists_dvd_lt hn).mp hp),if_neg hp]

theorem centered {N : ℕ} {F : ℕ → ℝ} {X ε : ℝ}
    (hn : 256 ≤ N) (hf : agrees N F)
    (h1 : |corr N F F - X| ≤ ε)
    (h2 : |corr N prime F - X| ≤ ε)
    (h3 : |corr N F prime - X| ≤ ε) :
    |corr N (byDivisor F) (byDivisor F) + X - good N| ≤ 3*ε := by
  have hc : corr N (byDivisor F) (byDivisor F) = corr N (rest F) (rest F) := by
    unfold corr
    apply sum_congr rfl
    intro p hi
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    rw [byDivisor_eq (by omega : 2 ≤ p),byDivisor_eq (by omega : 2 ≤ N-p)]
  rw [hc,transfer hf hf]
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith

theorem full_iff {N s n : ℕ} (hn : 2 ≤ n) :
    full N s n ↔ rough N s n ∧ ¬n.Prime := by
  rw [full,Nat.not_prime_iff_exists_dvd_lt hn]
  constructor
  · rintro ⟨h,g⟩
    exact ⟨fun p hp hd => h p hp.two_le hd,g⟩
  · rintro ⟨h,g⟩
    refine ⟨?_,g⟩
    intro d h2 hd
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
    exact (h p hp (dvd_trans hpd hd)).trans_le
      (Nat.pow_le_pow_left (Nat.le_of_dvd (by omega : 0 < d) hpd) s)

def total (N s : ℕ) := count N (full N s) (full N s)
def cross (N s : ℕ) := count N (rough N s) (full N s)

theorem full_difference {N s : ℕ} (hn : 256 ≤ N) (hs : 2 ≤ s) :
    total N s - good N = cross N s - leftRough N s := by
  classical
  unfold total good cross leftRough
  simp only [count_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro p hi
  obtain ⟨h1,h2⟩ := window_large hn hi hs
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
  have he := full_iff (N:=N) (s:=s) (by omega : 2 ≤ p)
  have he' := full_iff (N:=N) (s:=s) (by omega : 2 ≤ N-p)
  by_cases hp : p.Prime
  · by_cases hq : (N-p).Prime
    · simp [he,he',hp,hq,prime_rough hq h2]
    · simp [he,he',hp,hq,prime_rough hp h1]
  · simp [he,hp]

theorem full_band {N s : ℕ} {X b u v : ℝ} (hn : 256 ≤ N) (hs : 2 ≤ s)
    (hl : v*b*X ≤ cross N s) (hu : cross N s ≤ u*b*X)
    (hpl : v*X ≤ leftRough N s) (hpu : leftRough N s ≤ u*X) :
    (v*b-u)*X ≤ total N s - good N ∧ total N s - good N ≤ (u*b-v)*X := by
  rw [full_difference hn hs]
  constructor <;> linarith only [hl,hu,hpl,hpu]

theorem full24_test {N : ℕ} {X : ℝ} (hn : 256 ≤ N) (hx : 0 < X)
    (hm : 1000000 * (cross N 24 - leftRough N 24) ≤ 154626314 * X)
    (ht : 15463 * X ≤ 100 * total N 24) :
    GoldbachCircle.Represented N ∧ 368 * X ≤ 100000 * good N := by
  rw [← full_difference hn (by decide : 2 ≤ 24)] at hm
  have h : 368 * X ≤ 100000 * good N := by linarith only [hx,hm,ht]
  exact ⟨represented (by linarith only [hx,h]),h⟩

end GoldbachBalance
end

noncomputable section
namespace GoldbachBalance
open Finset
set_option autoImplicit false

/-- A normalized linear combination of two-parameter products has
    the form (ac + s ad + r bc + t bd) at feature pairs (a,b),(c,d).
    The inputs below test positivity at only three pairs of feature values. -/
def bil (r s t a b c d : ℝ) := a*c + s*a*d + r*b*c + t*b*d

theorem bil_expansion {ι : Type*} (S : Finset ι) (w u v : ι → ℝ)
    (hw : ∑ i ∈ S, w i = 1) (a b c d : ℝ) :
    ∑ i ∈ S, w i * ((a + u i*b)*(c + v i*d)) =
    bil (∑ i ∈ S, w i*u i) (∑ i ∈ S, w i*v i) (∑ i ∈ S, w i*u i*v i) a b c d := by
  have h : ∑ i ∈ S, w i * ((a + u i*b)*(c + v i*d)) =
      ∑ i ∈ S, (w i*(a*c) + w i*v i*(a*d) + w i*u i*(b*c) + w i*u i*v i*(b*d)) := by
    apply sum_congr rfl
    intro i _
    ring
  rw [h]
  simp only [sum_add_distrib, ← sum_mul,hw,one_mul,bil]
  ring

theorem bil_offset {ι : Type*} (S : Finset ι) (w u v : ι → ℝ) :
    ∑ i ∈ S, w i * (u i*v i - u i - v i) =
      (∑ i ∈ S, w i*u i*v i) - (∑ i ∈ S, w i*u i) - ∑ i ∈ S, w i*v i := by
  rw [← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem positivity_barrier {r s t x y u v ε : ℝ}
    (he : 0 ≤ ε) (hu : ε ≤ 1) (hx : |x - 4| ≤ ε) (hy : |y - 4| ≤ ε)
    (h1 : 4 - ε ≤ u) (h2 : 4 - ε ≤ v)
    (h3 : 0 ≤ bil r s t (-u) 1 1 0) (h4 : 0 ≤ bil r s t 1 0 (-v) 1)
    (h5 : 0 ≤ bil r s t (-x) 1 (-y) 1) :
    8 - 6*ε - 3*ε^2 ≤ t - r - s := by
  unfold bil at h3 h4 h5
  rw [abs_le] at hx hy
  have hr : 4 - ε ≤ r := by linarith only [h1,h3]
  have hs : 4 - ε ≤ s := by linarith only [h2,h4]
  have ha := mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ y-1 by linarith)
  have hb := mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ x-1 by linarith)
  have hc := mul_le_mul (show x-(4-ε) ≤ 2*ε by linarith)
    (show y-(4-ε) ≤ 2*ε by linarith) (show 0 ≤ y-(4-ε) by linarith)
    (show 0 ≤ 2*ε by linarith only [he])
  linarith only [ha,hb,hc,h5]

end GoldbachBalance
end

#print axioms GoldbachBalance.exact_switch
#print axioms GoldbachBalance.exact_difference
#print axioms GoldbachBalance.tail_control
#print axioms GoldbachBalance.comparison
#print axioms GoldbachBalance.band
#print axioms GoldbachBalance.band_of_estimates
#print axioms GoldbachBalance.product_test
#print axioms GoldbachBalance.kernel_at_prime
#print axioms GoldbachBalance.denom_pos
#print axioms GoldbachBalance.raw_at_prime
#print axioms GoldbachBalance.calibration
#print axioms GoldbachBalance.model_agrees
#print axioms GoldbachBalance.rest_prime
#print axioms GoldbachBalance.rest_eq
#print axioms GoldbachBalance.rest_nonneg
#print axioms GoldbachBalance.prime_corr
#print axioms GoldbachBalance.transfer
#print axioms GoldbachBalance.transfer_error
#print axioms GoldbachBalance.criterion
#print axioms GoldbachBalance.signed_model
#print axioms GoldbachBalance.byDivisor_eq
#print axioms GoldbachBalance.centered
#print axioms GoldbachBalance.full_iff
#print axioms GoldbachBalance.full_difference
#print axioms GoldbachBalance.full_band
#print axioms GoldbachBalance.full24_test
#print axioms GoldbachBalance.bil_expansion
#print axioms GoldbachBalance.bil_offset
#print axioms GoldbachBalance.positivity_barrier


/- R30: asymmetric factor-mask finite certificate.
   The protected rough bit agrees with the usual rough bit on both
   target windows for N >= 256. Analytic inputs are explicit hypotheses. -/
noncomputable section
namespace GoldbachContrast30
open Finset GoldbachProducts GoldbachQuadratic GoldbachBalance
set_option autoImplicit false

open Classical in
def roughBit (N n : ℕ) : ℝ :=
  if n.Prime ∨ rough (N^50) 291 n then 1 else 0

open Classical in
def mask (N j n : ℕ) : ℝ :=
  if rough (N^50) 291 n ∧ 2 ≤ degree n ∧ degree n ≤ j then 1 else 0

theorem mask_bounds (N j n : ℕ) :
    0 ≤ mask N j n ∧ mask N j n ≤ roughBit N n - prime n := by
  classical
  by_cases hp : n.Prime
  · have hd := degree_prime hp
    norm_num [mask, roughBit, prime, hp, hd]
  · by_cases hr : rough (N^50) 291 n
    · by_cases hm : 2 ≤ degree n ∧ degree n ≤ j
      · simp [mask, roughBit, prime, hp, hr, hm]
      · simp [mask, roughBit, prime, hp, hr, hm]
    · simp [mask, roughBit, prime, hp, hr]

theorem pointwise (N m n : ℕ) :
    mask N 3 m * mask N 4 n ≤
      roughBit N m * roughBit N n - prime m * roughBit N n -
      roughBit N m * prime n + prime m * prime n := by
  obtain ⟨hm0, hm⟩ := mask_bounds N 3 m
  obtain ⟨hn0, hn⟩ := mask_bounds N 4 n
  calc
    mask N 3 m * mask N 4 n ≤
        (roughBit N m - prime m) * (roughBit N n - prime n) :=
      mul_le_mul hm hn hn0 (hm0.trans hm)
    _ = _ := by ring

def contrast (N : ℕ) : ℝ :=
  corr N (roughBit N) (roughBit N) - corr N (mask N 3) (mask N 4)

theorem contrast_lower (N : ℕ) :
    corr N prime (roughBit N) + corr N (roughBit N) prime - contrast N ≤ good N := by
  rw [← prime_corr]
  unfold contrast corr
  have h : (∑ p ∈ window N, mask N 3 p * mask N 4 (N-p)) ≤
      ∑ p ∈ window N, (roughBit N p * roughBit N (N-p) -
        prime p * roughBit N (N-p) - roughBit N p * prime (N-p) +
        prime p * prime (N-p)) :=
    sum_le_sum (fun p _ => pointwise N p (N-p))
  simp only [sum_add_distrib, sum_sub_distrib] at h
  linarith only [h]

theorem conditional_certificate {N : ℕ} {X : ℝ} (hx : 0 < X)
    (h1 : 2886*X ≤ 1000*corr N prime (roughBit N))
    (h2 : 2886*X ≤ 1000*corr N (roughBit N) prime)
    (hD : 10*contrast N ≤ 57*X) :
    GoldbachCircle.Represented N ∧ 72*X ≤ 1000*good N := by
  have h := contrast_lower N
  have hz : 72*X ≤ 1000*good N := by linarith only [h,h1,h2,hD]
  exact ⟨represented (by linarith only [hx,hz]),hz⟩

theorem no_rep_contrast {N : ℕ} {X : ℝ}
    (h1 : 2886*X ≤ 1000*corr N prime (roughBit N))
    (h2 : 2886*X ≤ 1000*corr N (roughBit N) prime)
    (hn : ¬ GoldbachCircle.Represented N) :
    5772*X ≤ 1000*contrast N := by
  have hz : good N ≤ 0 := le_of_not_gt (fun h => hn (represented h))
  linarith only [contrast_lower N,h1,h2,hz]

#print axioms GoldbachContrast30.mask_bounds
#print axioms GoldbachContrast30.pointwise
#print axioms GoldbachContrast30.contrast_lower
#print axioms GoldbachContrast30.conditional_certificate
#print axioms GoldbachContrast30.no_rep_contrast
end GoldbachContrast30
end


/- R31: trim repeated factors and common factors.
   All inequalities below are exact finite statements.
   The analytic upper bound on the clean correlation is NOT asserted. -/
noncomputable section
namespace GoldbachClean31
open Finset GoldbachProducts GoldbachBalance GoldbachContrast30
set_option autoImplicit false

def clean (m n : ℕ) : Prop :=
  Squarefree m ∧ Squarefree n ∧ Nat.Coprime m n

def defect (N m n : ℕ) : ℝ :=
  roughBit N m * roughBit N n - mask N 3 m * mask N 4 n

theorem prime_nonneg (n : ℕ) : 0 ≤ prime n := by
  classical
  unfold prime
  split <;> norm_num

theorem rough_bounds (N n : ℕ) : 0 ≤ roughBit N n ∧ roughBit N n ≤ 1 := by
  classical
  unfold roughBit
  split <;> norm_num

theorem defect_bounds (N m n : ℕ) :
    0 ≤ defect N m n ∧ defect N m n ≤ roughBit N m * roughBit N n := by
  obtain ⟨hm0, hm⟩ := mask_bounds N 3 m
  obtain ⟨hn0, hn⟩ := mask_bounds N 4 n
  have hm' : mask N 3 m ≤ roughBit N m := by linarith only [hm, prime_nonneg m]
  have hn' : mask N 4 n ≤ roughBit N n := by linarith only [hn, prime_nonneg n]
  have h := mul_le_mul hm' hn' hn0 (rough_bounds N m).1
  have hp := mul_nonneg hm0 hn0
  unfold defect
  constructor <;> linarith only [h, hp]

theorem defect_le_one (N m n : ℕ) : defect N m n ≤ 1 := by
  have h := mul_le_mul (rough_bounds N m).2 (rough_bounds N n).2
    (rough_bounds N n).1 (show (0:ℝ) ≤ 1 by norm_num)
  exact (defect_bounds N m n).2.trans (by simpa using h)

open Classical in
def trimmed (N : ℕ) : ℝ :=
  ∑ m ∈ window N, if clean m (N-m) then defect N m (N-m) else 0

open Classical in
def badMass (N : ℕ) : ℝ :=
  ∑ m ∈ window N, if clean m (N-m) then 0
    else roughBit N m * roughBit N (N-m)

theorem contrast_sum (N : ℕ) :
    contrast N = ∑ m ∈ window N, defect N m (N-m) := by
  simp only [contrast, corr, defect, sum_sub_distrib]

theorem trimming_loss (N : ℕ) :
    0 ≤ contrast N - trimmed N ∧ contrast N - trimmed N ≤ badMass N := by
  classical
  rw [contrast_sum]
  unfold trimmed badMass
  rw [← sum_sub_distrib]
  constructor
  · apply sum_nonneg
    intro m _
    by_cases h : clean m (N-m)
    · simp [h]
    · simpa [h] using (defect_bounds N m (N-m)).1
  · apply sum_le_sum
    intro m _
    by_cases h : clean m (N-m)
    · simp [h]
    · simpa [h] using (defect_bounds N m (N-m)).2

theorem common_divisor_target {N m d : ℕ} (hm : m ≤ N)
    (h1 : d ∣ m) (h2 : d ∣ N-m) : d ∣ N := by
  have h := dvd_add h1 h2
  rwa [Nat.add_sub_of_le hm] at h

theorem clean_certificate {N : ℕ} {X : ℝ} (hx : 0 < X)
    (h1 : 2886*X ≤ 1000*corr N prime (roughBit N))
    (h2 : 2886*X ≤ 1000*corr N (roughBit N) prime)
    (hb : 1000*badMass N ≤ X)
    (hc : 50*trimmed N ≤ 287*X) :
    GoldbachCircle.Represented N ∧ 31*X ≤ 1000*good N := by
  have h := contrast_lower N
  have hl := (trimming_loss N).2
  have hz : 31*X ≤ 1000*good N := by linarith only [h,hl,h1,h2,hb,hc]
  exact ⟨represented (by linarith only [hx,hz]),hz⟩

theorem clean_no_rep {N : ℕ} {X : ℝ}
    (h1 : 2886*X ≤ 1000*corr N prime (roughBit N))
    (h2 : 2886*X ≤ 1000*corr N (roughBit N) prime)
    (hb : 1000*badMass N ≤ X)
    (hn : ¬ GoldbachCircle.Represented N) :
    5771*X ≤ 1000*trimmed N := by
  have hz : good N ≤ 0 := le_of_not_gt (fun h => hn (represented h))
  have h := contrast_lower N
  have hl := (trimming_loss N).2
  linarith only [hz,h,hl,h1,h2,hb]

#print axioms GoldbachClean31.prime_nonneg
#print axioms GoldbachClean31.rough_bounds
#print axioms GoldbachClean31.defect_bounds
#print axioms GoldbachClean31.defect_le_one
#print axioms GoldbachClean31.contrast_sum
#print axioms GoldbachClean31.trimming_loss
#print axioms GoldbachClean31.common_divisor_target
#print axioms GoldbachClean31.clean_certificate
#print axioms GoldbachClean31.clean_no_rep
end GoldbachClean31
end


noncomputable section
namespace GoldbachClean31
set_option autoImplicit false

theorem clean_iff_squarefree_product (m n : ℕ) :
    clean m n ↔ Squarefree (m*n) := by
  rw [Nat.squarefree_mul_iff]
  unfold clean
  tauto

theorem bad_iff_prime_square (m n : ℕ) :
    ¬ clean m n ↔ ∃ p : ℕ, p.Prime ∧ p*p ∣ m*n := by
  rw [clean_iff_squarefree_product, Nat.squarefree_iff_prime_squarefree]
  push_neg
  rfl

#print axioms GoldbachClean31.clean_iff_squarefree_product
#print axioms GoldbachClean31.bad_iff_prime_square
end GoldbachClean31
end


/- R32: exact centered Moebius cutoff, actual finite arithmetic lemmas.
   The balanced-three and five-factor table and the analytic estimates
   are not asserted as proved inputs by this module. -/
noncomputable section
namespace GoldbachMidpoint32
open Finset ArithmeticFunction GoldbachParity GoldbachQuadratic
open GoldbachProducts GoldbachBalance
set_option autoImplicit false

def shortMob (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, if d*d<n then mob d else 0

theorem not_square {n d : ℕ} (hs : Squarefree n) (hn : n ≠ 1) :
    d*d ≠ n := by
  intro h
  have hd : d ≠ 1 := by
    intro he
    subst d
    norm_num at h
    exact hn h.symm
  have hh : Squarefree (d^2) := by simpa only [pow_two,h] using hs
  have hx := (Nat.squarefree_pow_iff hd (by decide : (2:ℕ) ≠ 0)).mp hh
  omega

theorem half_prime {p : ℕ} (hp : p.Prime) : shortMob p = 1 := by
  have h : ¬ p*p < p := by
    have h' : p*1 ≤ p*p := Nat.mul_le_mul_left _ hp.one_lt.le
    omega
  unfold shortMob
  rw [hp.divisors, sum_insert (by simpa using hp.ne_one.symm), sum_singleton]
  simp [hp.one_lt,h,mob]

theorem half_even_zero {n : ℕ} (hs : Squarefree n) (hn : n ≠ 1)
    (he : Even (degree n)) : shortMob n = 0 := by
  let w := fun d : ℕ => if d*d<n then mob d else 0
  have hm : mob n = 1 := mob_even hs he
  have hp (d : ℕ) (hd : d ∈ n.divisors) :
      w d + w (n/d) = mob d := by
    obtain ⟨hdv,hn0⟩ := Nat.mem_divisors.mp hd
    have heq : d*(n/d) = n := Nat.mul_div_cancel' hdv
    have hne : d ≠ n/d := by
      intro h
      apply not_square hs hn (d:=d)
      calc d*d = d*(n/d) := congrArg (fun x => d*x) h
           _ = n := heq
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdv (Nat.pos_of_ne_zero hn0)
    have hepos : 0 < n/d := Nat.pos_of_ne_zero (by
      intro hh
      rw [hh,mul_zero] at heq
      exact hn0 heq.symm)
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · have h1 : d*d < n := by
        simpa only [heq] using Nat.mul_lt_mul_of_pos_left hlt hdpos
      have h2 : n ≤ (n/d)*(n/d) := by
        calc n = d*(n/d) := heq.symm
             _ ≤ _ := Nat.mul_le_mul_right _ hlt.le
      simp [w,h1,not_lt_of_ge h2]
    · have h1 : n ≤ d*d := by
        calc n = d*(n/d) := heq.symm
             _ ≤ _ := Nat.mul_le_mul_left _ hlt.le
      have h2 : (n/d)*(n/d) < n := by
        calc (n/d)*(n/d) < d*(n/d) := Nat.mul_lt_mul_of_pos_right hlt hepos
             _ = n := heq
      simp [w,not_lt_of_ge h1,h2,complement_mob hs hdv,hm]
  have hsum : (∑ d ∈ n.divisors, mob d) = 0 := by
    unfold mob
    rw [← Int.cast_sum, ← coe_mul_zeta_apply, moebius_mul_coe_zeta,
      one_apply_ne hn, Int.cast_zero]
  have h : shortMob n + shortMob n = 0 := by
    calc
      _ = (∑ d ∈ n.divisors, w d) + (∑ d ∈ n.divisors, w (n/d)) := by
        rw [Nat.sum_div_divisors]
        rfl
      _ = ∑ d ∈ n.divisors, mob d := by
        rw [← sum_add_distrib]
        exact sum_congr rfl hp
      _ = 0 := hsum
  linarith only [h]

set_option exponentiation.threshold 1024 in
theorem triple_above_root {N p q r : ℕ} (hN : 0 < N)
    (hp : N^50 < p^291) (hq : N^50 < q^291)
    (hr : N^50 < r^291) : N < (p*q*r)^2 := by
  have hprod : N^150 < (p*q*r)^291 := by
    calc
      N^150 = N^50*N^50*N^50 := by ring
      _ < p^291*q^291*r^291 := by gcongr
      _ = _ := by simp only [mul_pow]
  by_contra h
  have hl : (p*q*r)^2 ≤ N := le_of_not_gt h
  have hu := Nat.pow_le_pow_left hl 291
  have hh : N^300 < ((p*q*r)^2)^291 := by
    calc
      N^300 = (N^150)^2 := by rw [← pow_mul]
      _ < ((p*q*r)^291)^2 := by gcongr
      _ = _ := by rw [← pow_mul, ← pow_mul]
  have hb : N^291 ≤ N^300 := Nat.pow_le_pow_right hN (by decide)
  exact (not_lt_of_ge (hu.trans hb)) hh

/-- Arithmetic lookup: the divisor-count classification is explicit,
    and the remaining combinatorial identities are paper inputs. -/
theorem count_table (k u v : ℕ)
    (h : (k=1 ∧ u=0 ∧ v=0) ∨
      (k=2 ∧ u=1 ∧ v=0) ∨
      (k=3 ∧ u=2 ∧ v=1) ∨
      (k=3 ∧ u=3 ∧ v=0) ∨
      (k=4 ∧ u=4 ∧ v=3) ∨
      (k=5 ∧ u=5 ∧ v=10)) :
    (1:ℤ)-(u:ℤ)+(v:ℤ) =
      (if k=1 then 1 else 0) - 2*(if k=3 ∧ u=3 then 1 else 0) +
      6*(if k=5 then 1 else 0) := by
  rcases h with h|h|h|h|h|h <;> rcases h with ⟨rfl,rfl,rfl⟩ <;> decide

theorem correlation_table (N : ℕ) (W T Q : ℕ → ℝ)
    (h : ∀ m ∈ window N, W (N-m) = prime (N-m)-2*T (N-m)+6*Q (N-m)) :
    good N = corr N prime W + 2*corr N prime T - 6*corr N prime Q := by
  rw [← prime_corr]
  unfold corr
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro m hm
  rw [h m hm]
  ring

theorem signed_certificate {N : ℕ} {W T Q : ℕ → ℝ} {X : ℝ}
    (hx : 0 < X)
    (h : ∀ m ∈ window N, W (N-m) = prime (N-m)-2*T (N-m)+6*Q (N-m))
    (ht : 0 ≤ corr N prime T)
    (hw : X ≤ 100*corr N prime W)
    (hq : 60000*corr N prime Q ≤ 97*X) :
    GoldbachCircle.Represented N ∧ 3*X ≤ 10000*good N := by
  have he := correlation_table N W T Q h
  have hz : 3*X ≤ 10000*good N := by linarith only [he,ht,hw,hq]
  exact ⟨represented (by linarith only [hx,hz]),hz⟩

#print axioms GoldbachMidpoint32.not_square
#print axioms GoldbachMidpoint32.half_prime
#print axioms GoldbachMidpoint32.half_even_zero
#print axioms GoldbachMidpoint32.triple_above_root
#print axioms GoldbachMidpoint32.count_table
#print axioms GoldbachMidpoint32.correlation_table
#print axioms GoldbachMidpoint32.signed_certificate
end GoldbachMidpoint32
end


/- R33: fixed divisor cutoff and exact cofactor switching.
   Sieve upper bounds, Bombieri-Vinogradov, and the signed remainder
   are analytic paper inputs, not claimed as verified here. -/
noncomputable section
namespace GoldbachFixedCut33
open Finset ArithmeticFunction GoldbachParity GoldbachProducts
open GoldbachBalance GoldbachMidpoint32
set_option autoImplicit false

def frozenMob (D n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, if d ≤ D then mob d else 0

def edge (D n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, if D < d ∧ d*d < n then 1 else 0

theorem mob_abs_bound (d : ℕ) : |mob d| ≤ 1 := by
  unfold mob
  exact_mod_cast (abs_moebius_le_one (n:=d))

theorem frozen_error {D n : ℕ} (hD : D*D < n) :
    |shortMob n - frozenMob D n| ≤ edge D n := by
  unfold shortMob frozenMob edge
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro d _
  by_cases h : d ≤ D
  · have hh : d*d < n := lt_of_le_of_lt (Nat.mul_le_mul h h) hD
    simp [h,hh,not_lt_of_ge h]
  · by_cases hh : d*d < n
    · simpa [h,hh,lt_of_not_ge h] using mob_abs_bound d
    · simp [h,hh]

theorem rough_mul (N d e : ℕ) :
    rough (N^50) 291 (d*e) ↔ rough (N^50) 291 d ∧ rough (N^50) 291 e := by
  constructor
  · intro h
    exact ⟨fun p hp hd => h p hp (dvd_mul_of_dvd_left hd e),
      fun p hp he => h p hp (dvd_mul_of_dvd_right he d)⟩
  · rintro ⟨hd,he⟩ p hp h
    rcases hp.dvd_mul.mp h with hh|hh
    · exact hd p hp hh
    · exact he p hp hh

open Classical in
def exactRough (N n : ℕ) : ℝ :=
  if rough (N^50) 291 n then 1 else 0

theorem rough_factor (N : ℕ) {n d : ℕ} (hd : d ∣ n) :
    exactRough N n = exactRough N d * exactRough N (n/d) := by
  classical
  have h := rough_mul N d (n/d)
  rw [Nat.mul_div_cancel' hd] at h
  unfold exactRough
  rw [h]
  by_cases h1 : rough (N^50) 291 d <;>
    by_cases h2 : rough (N^50) 291 (n/d) <;> simp [h1,h2]

open Classical in
def kernel (D : ℕ) (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 D, if d ∣ n then f d * g (n/d) else 0

theorem frozen_factor (N D : ℕ) {n : ℕ} (hn : n ≠ 0) :
    exactRough N n * frozenMob D n =
      kernel D (fun d => mob d * exactRough N d) (exactRough N) n := by
  classical
  have he : n.divisors.filter (fun d => d ≤ D) =
      (Icc 1 D).filter (fun d => d ∣ n) := by
    ext d
    constructor
    · intro h
      obtain ⟨hmem,hD⟩ := mem_filter.mp h
      have hd := Nat.dvd_of_mem_divisors hmem
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn),hD⟩,hd⟩
    · intro h
      obtain ⟨hmem,hd⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hn⟩,(mem_Icc.mp hmem).2⟩
  unfold frozenMob kernel
  rw [← sum_filter,he,sum_filter,mul_sum]
  apply sum_congr rfl
  intro d _
  by_cases hd : d ∣ n
  · simp only [if_pos hd]
    rw [rough_factor N hd]
    ring
  · simp [hd]

theorem switch_sum (N D : ℕ) (f g : ℕ → ℝ) :
    corr N prime (kernel D f g) =
      ∑ d ∈ Icc 1 D, f d * (∑ m ∈ window N,
        if d ∣ N-m then prime m * g ((N-m)/d) else 0) := by
  classical
  unfold corr kernel
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro m _
  by_cases h : d ∣ N-m
  · simp only [if_pos h]
    ring
  · simp [h]

theorem kernel_sub (D n : ℕ) (f g h : ℕ → ℝ) :
    kernel D f g n - kernel D f h n =
      kernel D f (fun t => g t - h t) n := by
  classical
  unfold kernel
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  by_cases hd : d ∣ n <;> simp [hd,mul_sub]

theorem cofactor_split (N D : ℕ) (f g h : ℕ → ℝ) :
    corr N prime (kernel D f h) =
      corr N prime (kernel D f g) -
      corr N prime (kernel D f (fun t => g t-h t)) := by
  unfold corr
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro m _
  rw [← kernel_sub D (N-m) f g h]
  ring

theorem switched_certificate {N D : ℕ} {W T Q f g h : ℕ → ℝ} {X ε : ℝ}
    (hx : 0 < X)
    (htab : ∀ m ∈ window N,
      W (N-m) = prime (N-m)-2*T (N-m)+6*Q (N-m))
    (ht : 0 ≤ corr N prime T)
    (hq : 60000*corr N prime Q ≤ 97*X)
    (hf : |corr N prime W - corr N prime (kernel D f h)| ≤ ε)
    (hg : X + 100*ε ≤ 100*(corr N prime (kernel D f g) -
      corr N prime (kernel D f (fun t => g t-h t)))) :
    GoldbachCircle.Represented N ∧ 3*X ≤ 10000*good N := by
  have hs := cofactor_split N D f g h
  have he := (abs_le.mp hf).1
  have hw : X ≤ 100*corr N prime W := by linarith only [hs,he,hg]
  exact signed_certificate hx htab ht hw hq

#print axioms GoldbachFixedCut33.mob_abs_bound
#print axioms GoldbachFixedCut33.frozen_error
#print axioms GoldbachFixedCut33.rough_mul
#print axioms GoldbachFixedCut33.rough_factor
#print axioms GoldbachFixedCut33.frozen_factor
#print axioms GoldbachFixedCut33.switch_sum
#print axioms GoldbachFixedCut33.kernel_sub
#print axioms GoldbachFixedCut33.cofactor_split
#print axioms GoldbachFixedCut33.switched_certificate
end GoldbachFixedCut33
end


/- R34: least-prime-factor partition for the switched cofactor.
   All results here are finite; analytic Bonferroni/BV bounds are paper input. -/
noncomputable section
namespace GoldbachLeast34
open Finset GoldbachProducts GoldbachBalance GoldbachFixedCut33
set_option autoImplicit false

def avoids (b n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → b < p

open Classical in
def presieve (b n : ℕ) : ℝ := if avoids b n then 1 else 0

def shell (r n : ℕ) : ℝ :=
  if n ≠ 1 ∧ n.minFac = r then 1 else 0

theorem avoids_iff (b n : ℕ) :
    avoids b n ↔ n = 1 ∨ b < n.minFac := by
  constructor
  · intro h
    by_cases hn : n = 1
    · exact Or.inl hn
    · exact Or.inr (h _ (Nat.minFac_prime hn) (Nat.minFac_dvd n))
  · rintro (rfl|h) p hp hd
    · exact (hp.ne_one (Nat.dvd_one.mp hd)).elim
    · exact h.trans_le (Nat.minFac_le_of_dvd hp.two_le hd)

theorem least_factor {n r : ℕ} (hn : n ≠ 1) :
    n.minFac = r ↔ r.Prime ∧ r ∣ n ∧
      ∀ p : ℕ, p.Prime → p ∣ n → r ≤ p := by
  constructor
  · intro h
    subst r
    exact ⟨Nat.minFac_prime hn,Nat.minFac_dvd n,
      fun p hp hd => Nat.minFac_le_of_dvd hp.two_le hd⟩
  · rintro ⟨hr,hd,h⟩
    exact le_antisymm (Nat.minFac_le_of_dvd hr.two_le hd)
      (h _ (Nat.minFac_prime hn) (Nat.minFac_dvd n))

theorem least_cofactor {n r : ℕ} (hn : n ≠ 1) :
    n.minFac = r ↔ r.Prime ∧ r ∣ n ∧
      ∀ p : ℕ, p.Prime → p ∣ n/r → r ≤ p := by
  rw [least_factor hn]
  constructor
  · rintro ⟨hr,hd,h⟩
    refine ⟨hr,hd,?_⟩
    intro p hp he
    apply h p hp
    rw [← Nat.mul_div_cancel' hd]
    exact dvd_mul_of_dvd_right he r
  · rintro ⟨hr,hd,h⟩
    refine ⟨hr,hd,?_⟩
    intro p hp he
    rw [← Nat.mul_div_cancel' hd] at he
    rcases hp.dvd_mul.mp he with hh|hh
    · rcases (Nat.dvd_prime hr).mp hh with h1|h2
      · exact (hp.ne_one h1).elim
      · omega
    · exact h p hp hh

theorem shell_nonneg (r n : ℕ) : 0 ≤ shell r n := by
  unfold shell
  split <;> norm_num

theorem shell_sum {b c n : ℕ} (hbc : b ≤ c) :
    presieve b n - presieve c n = ∑ r ∈ Ioc b c, shell r n := by
  classical
  by_cases hn : n = 1
  · subst n
    simp [presieve,avoids_iff,shell]
  · have hs : (∑ r ∈ Ioc b c, shell r n) =
        if n.minFac ∈ Ioc b c then 1 else 0 := by
      by_cases hm : n.minFac ∈ Ioc b c
      · rw [if_pos hm]
        rw [sum_eq_single_of_mem _ hm]
        · simp [shell,hn]
        · intro r _ hr
          simp [shell,hn,Ne.symm hr]
      · rw [if_neg hm]
        apply sum_eq_zero
        intro r hr
        have hne : n.minFac ≠ r := fun he => hm (he ▸ hr)
        simp [shell,hn,hne]
    rw [hs]
    unfold presieve
    simp only [avoids_iff,hn,false_or,mem_Ioc]
    by_cases hb : b < n.minFac
    · by_cases hc : c < n.minFac
      · simp [hb,hc,not_le_of_gt hc]
      · simp [hb,hc,le_of_not_gt hc]
    · have hc : ¬ c < n.minFac := fun h => hb (lt_of_le_of_lt hbc h)
      simp [hb,hc]

theorem shell_kernel {b c : ℕ} (hbc : b ≤ c) (D n : ℕ) (f : ℕ → ℝ) :
    GoldbachFixedCut33.kernel D f (fun t => presieve b t - presieve c t) n =
      ∑ r ∈ Ioc b c, GoldbachFixedCut33.kernel D f (shell r) n := by
  classical
  unfold GoldbachFixedCut33.kernel
  simp_rw [shell_sum hbc, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  by_cases hd : d ∣ n <;> simp [hd]

theorem shell_correlation {b c : ℕ} (hbc : b ≤ c) (N D : ℕ) (f : ℕ → ℝ) :
    corr N prime (GoldbachFixedCut33.kernel D f (fun t => presieve b t - presieve c t)) =
      ∑ r ∈ Ioc b c, corr N prime (GoldbachFixedCut33.kernel D f (shell r)) := by
  unfold corr
  simp_rw [shell_kernel hbc,mul_sum]
  rw [sum_comm]

#print axioms GoldbachLeast34.avoids_iff
#print axioms GoldbachLeast34.least_factor
#print axioms GoldbachLeast34.least_cofactor
#print axioms GoldbachLeast34.shell_nonneg
#print axioms GoldbachLeast34.shell_sum
#print axioms GoldbachLeast34.shell_kernel
#print axioms GoldbachLeast34.shell_correlation
end GoldbachLeast34
end

/- R35: cancel signed cofactor terms before estimating their correlation.
   Finite arithmetic only; the analytic upper bound on E_y is not asserted. -/
noncomputable section
namespace GoldbachCancel35
open Finset ArithmeticFunction GoldbachParity GoldbachProducts GoldbachFixedCut33
set_option autoImplicit false

def smooth (N a : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ a → p^291 ≤ N^50

theorem smooth_rough_coprime {N a d : ℕ} (ha : smooth N a)
    (hd : rough (N^50) 291 d) : d.Coprime a := by
  apply Nat.coprime_of_dvd
  intro p hp hpd hpa
  exact (not_lt_of_ge (ha p hp hpa)) (hd p hp hpd)

theorem rough_divisor_split {N a b d : ℕ} (ha : smooth N a)
    (hd : rough (N^50) 291 d) : d ∣ a*b ↔ d ∣ b := by
  constructor
  · exact (smooth_rough_coprime ha hd).dvd_of_dvd_mul_left
  · intro h
    exact dvd_mul_of_dvd_right h a

theorem rough_of_divisor {N b d : ℕ} (hb : rough (N^50) 291 b) (hd : d ∣ b) :
    rough (N^50) 291 d := by
  intro p hp h
  exact hb p hp (dvd_trans h hd)

theorem full_cut_cancel {D b : ℕ} (hb : 1 < b) (hD : b ≤ D) :
    frozenMob D b = 0 := by
  have hsum : (∑ d ∈ b.divisors, mob d) = 0 := by
    unfold mob
    rw [← Int.cast_sum, ← coe_mul_zeta_apply, moebius_mul_coe_zeta,
      one_apply_ne (ne_of_gt hb), Int.cast_zero]
  calc
    frozenMob D b = ∑ d ∈ b.divisors, mob d := by
      unfold frozenMob
      apply sum_congr rfl
      intro d hd
      have h := (Nat.le_of_dvd (by omega : 0 < b) (Nat.dvd_of_mem_divisors hd)).trans hD
      exact if_pos h
    _ = 0 := hsum

open Classical in
def signedDivisors (N D n : ℕ) : ℝ :=
  GoldbachFixedCut33.kernel D (fun d => mob d * exactRough N d) (fun _ => 1) n

theorem group_large_part {N D a b : ℕ} (ha : smooth N a)
    (hb : rough (N^50) 291 b) (hb0 : b ≠ 0) :
    signedDivisors N D (a*b) = frozenMob D b := by
  classical
  have h1 : signedDivisors N D (a*b) = signedDivisors N D b := by
    unfold signedDivisors GoldbachFixedCut33.kernel
    apply sum_congr rfl
    intro d _
    by_cases hd : rough (N^50) 291 d
    · by_cases h : d ∣ b
      · have h' : d ∣ a*b := (rough_divisor_split ha hd).2 h
        simp [h,h']
      · have h' : ¬ d ∣ a*b := fun h'' => h ((rough_divisor_split ha hd).1 h'')
        simp [h,h']
    · simp [exactRough,hd]
  have h2 := frozen_factor N D hb0
  have h3 : exactRough N b = 1 := by simp [exactRough,hb]
  rw [h3,one_mul] at h2
  rw [h1,h2]
  unfold signedDivisors GoldbachFixedCut33.kernel
  apply sum_congr rfl
  intro d _
  by_cases hd : d ∣ b
  · have hr : rough (N^50) 291 (b/d) := by
      apply rough_of_divisor hb
      exact ⟨d, (Nat.mul_div_cancel' hd).symm.trans (Nat.mul_comm d (b/d))⟩
    simp [hd,exactRough,hr]
  · simp [hd]

theorem group_cancel {N D a b : ℕ} (ha : smooth N a)
    (hb : rough (N^50) 291 b) (hb1 : 1 < b) (hD : b ≤ D) :
    signedDivisors N D (a*b) = 0 := by
  rw [group_large_part ha hb (by omega),full_cut_cancel hb1 hD]

theorem avoids_mul (c a b : ℕ) :
    GoldbachLeast34.avoids c (a*b) ↔
      GoldbachLeast34.avoids c a ∧ GoldbachLeast34.avoids c b := by
  constructor
  · intro h
    exact ⟨fun p hp hd => h p hp (dvd_mul_of_dvd_left hd b),
      fun p hp hd => h p hp (dvd_mul_of_dvd_right hd a)⟩
  · rintro ⟨ha,hb⟩ p hp hd
    rcases hp.dvd_mul.mp hd with h|h
    · exact ha p hp h
    · exact hb p hp h

theorem presieve_quotient {c n d : ℕ} (hd : d ∣ n)
    (ha : GoldbachLeast34.avoids c d) :
    GoldbachLeast34.presieve c n = GoldbachLeast34.presieve c (n/d) := by
  classical
  have h := avoids_mul c d (n/d)
  rw [Nat.mul_div_cancel' hd] at h
  unfold GoldbachLeast34.presieve
  rw [h]
  simp [ha]

theorem grouped_shell {N D y z a b : ℕ} (ha : smooth N a)
    (hb : rough (N^50) 291 b) (hb0 : b ≠ 0) (hyz : y ≤ z)
    (hcut : ∀ p : ℕ, p.Prime → N^50 < p^291 → z < p) :
    GoldbachFixedCut33.kernel D (fun d => mob d * exactRough N d)
        (fun t => GoldbachLeast34.presieve y t - GoldbachLeast34.presieve z t) (a*b) =
      (GoldbachLeast34.presieve y (a*b) - GoldbachLeast34.presieve z (a*b)) *
        frozenMob D b := by
  classical
  rw [← group_large_part ha hb hb0]
  unfold signedDivisors GoldbachFixedCut33.kernel
  rw [mul_sum]
  apply sum_congr rfl
  intro d _
  by_cases hd : d ∣ a*b
  · simp only [if_pos hd]
    by_cases hr : rough (N^50) 291 d
    · have hz : GoldbachLeast34.avoids z d := fun p hp hpdiv => hcut p hp (hr p hp hpdiv)
      have hy : GoldbachLeast34.avoids y d := fun p hp hpdiv => lt_of_le_of_lt hyz (hz p hp hpdiv)
      rw [← presieve_quotient hd hy, ← presieve_quotient hd hz]
      ring
    · simp [exactRough,hr]
  · simp [hd]

-- Analytic estimates are arguments, not axioms or established distribution bounds.
theorem unchanged_margin {N : ℕ} {W T Q : ℕ → ℝ} {X M E : ℝ}
    (hx : 0 < X)
    (htab : ∀ m ∈ window N,
      W (N-m) = GoldbachBalance.prime (N-m)-2*T (N-m)+6*Q (N-m))
    (ht : 0 ≤ GoldbachBalance.corr N GoldbachBalance.prime T)
    (hq : 60000 * GoldbachBalance.corr N GoldbachBalance.prime Q ≤ 106 * X)
    (hgap : 1000*E + 11*X ≤ 1000*M)
    (herr : 10000*(M-E-GoldbachBalance.corr N GoldbachBalance.prime W) ≤ X) :
    GoldbachCircle.Represented N ∧ 3*X ≤ 10000*good N := by
  have he := GoldbachMidpoint32.correlation_table N W T Q htab
  have hz : 3*X ≤ 10000*good N := by linarith only [he,ht,hq,hgap,herr]
  exact ⟨represented (by linarith only [hx,hz]),hz⟩

#print axioms GoldbachCancel35.smooth_rough_coprime
#print axioms GoldbachCancel35.rough_divisor_split
#print axioms GoldbachCancel35.rough_of_divisor
#print axioms GoldbachCancel35.full_cut_cancel
#print axioms GoldbachCancel35.group_large_part
#print axioms GoldbachCancel35.group_cancel
#print axioms GoldbachCancel35.avoids_mul
#print axioms GoldbachCancel35.presieve_quotient
#print axioms GoldbachCancel35.grouped_shell
#print axioms GoldbachCancel35.unchanged_margin
end GoldbachCancel35
end

/- R36: exact shell transfer and injectivity of adaptive BV moduli.
   The fundamental lemma and distribution estimates remain paper inputs. -/
noncomputable section
namespace GoldbachAdaptive36
open Finset GoldbachProducts GoldbachCancel35
set_option autoImplicit false

theorem modulus_unique {N d d' k k' : ℕ}
    (hd : rough (N^50) 291 d) (hd' : rough (N^50) 291 d')
    (hk : smooth N k) (hk' : smooth N k')
    (hpos : 0 < d) (h : d*k=d'*k') :
    d=d' ∧ k=k' := by
  have h1 : d ∣ k'*d' := by
    rw [Nat.mul_comm k' d', ← h]
    exact dvd_mul_right d k
  have h2 : d' ∣ k*d := by
    rw [Nat.mul_comm k d,h]
    exact dvd_mul_right d' k'
  have h3 := Nat.dvd_antisymm
    ((rough_divisor_split hk' hd).mp h1)
    ((rough_divisor_split hk hd').mp h2)
  subst d'
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left hpos h⟩

theorem weighted_error {ι : Type*} (S : Finset ι) (w a b e : ι → ℝ)
    (h : ∀ i ∈ S, |a i-b i| ≤ e i) :
    |(∑ i ∈ S,w i*a i)-(∑ i ∈ S,w i*b i)| ≤ ∑ i ∈ S,|w i| * e i := by
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _)

def sifted (N D u : ℕ) (f : ℕ → ℝ) : ℝ :=
  GoldbachBalance.corr N GoldbachBalance.prime
    (GoldbachFixedCut33.kernel D f (GoldbachLeast34.presieve u))

def shellMass (N D u v : ℕ) (f : ℕ → ℝ) : ℝ :=
  GoldbachBalance.corr N GoldbachBalance.prime
    (GoldbachFixedCut33.kernel D f (fun n =>
      GoldbachLeast34.presieve u n-GoldbachLeast34.presieve v n))

theorem shell_exact (N D u v : ℕ) (f : ℕ → ℝ) :
    shellMass N D u v f = sifted N D u f-sifted N D v f := by
  have h := GoldbachFixedCut33.cofactor_split N D f
    (GoldbachLeast34.presieve u) (GoldbachLeast34.presieve v)
  unfold shellMass sifted
  linarith only [h]

theorem shell_add (N D u v t : ℕ) (f : ℕ → ℝ) :
    shellMass N D u t f = shellMass N D u v f+shellMass N D v t f := by
  simp only [shell_exact]
  ring

theorem low_shell_bound {N D y t z : ℕ} (f : ℕ → ℝ)
    {My Mt eps eta : ℝ}
    (hy : |sifted N D y f-My| ≤ eps)
    (ht : |sifted N D t f-Mt| ≤ eta) :
    |(My-shellMass N D y z f)-(Mt-shellMass N D t z f)| ≤ eps+eta := by
  rw [shell_exact N D y z f,shell_exact N D t z f]
  calc
    _ = |(sifted N D t f-Mt)-(sifted N D y f-My)| := by
      congr 1
      ring
    _ ≤ |sifted N D t f-Mt|+|sifted N D y f-My| := abs_sub _ _
    _ ≤ eps+eta := by linarith only [ht,hy]

#print axioms GoldbachAdaptive36.modulus_unique
#print axioms GoldbachAdaptive36.weighted_error
#print axioms GoldbachAdaptive36.shell_exact
#print axioms GoldbachAdaptive36.shell_add
#print axioms GoldbachAdaptive36.low_shell_bound
end GoldbachAdaptive36
end

/- R38: small-prime deletion on the original R17 signed logarithmic kernel.
   The uniform analytic estimate on the deleted terms is a paper theorem,
   not a Lean assumption disguised as a proved estimate. -/
noncomputable section
namespace GoldbachSmall38
open Finset ArithmeticFunction GoldbachParity GoldbachQuadratic
set_option autoImplicit false

theorem cut_peel {r m : ℕ} (hr : r.Prime) (hs : Squarefree (r*m))
    (s : ℝ) : cut (r*m) s = cut m s - cut m (s-Real.log r) := by
  exact weight_peel (fun t : ℝ => max t 0) hr hs s

theorem cut_nonpos (n : ℕ) {s : ℝ} (hs : s ≤ 0) : cut n s = 0 := by
  unfold cut
  apply sum_eq_zero
  intro d hd
  obtain ⟨hdiv,hn⟩ := Nat.mem_divisors.mp hd
  have hdpos := Nat.pos_of_dvd_of_pos hdiv (Nat.pos_of_ne_zero hn)
  have hl : 0 ≤ Real.log d := Real.log_nonneg (Nat.one_le_cast.mpr hdpos)
  rw [max_eq_right (by linarith only [hs,hl] : s - Real.log d ≤ 0),mul_zero]

theorem cut_full {n : ℕ} (hn : 1 < n) {s : ℝ} (hs : Real.log n ≤ s) :
    cut n s = vonMangoldt n := by
  have hsum : (∑ d ∈ n.divisors, mob d) = 0 := by
    unfold mob
    rw [← Int.cast_sum, ← coe_mul_zeta_apply, moebius_mul_coe_zeta,
      one_apply_ne (ne_of_gt hn), Int.cast_zero]
  have hlog : (∑ d ∈ n.divisors, mob d * Real.log d) = -vonMangoldt n :=
    sum_moebius_mul_log_eq
  calc
    cut n s = ∑ d ∈ n.divisors, mob d * (s-Real.log d) := by
      unfold cut
      apply sum_congr rfl
      intro d hd
      have hdiv := Nat.dvd_of_mem_divisors hd
      have hdpos := Nat.pos_of_dvd_of_pos hdiv (by omega : 0 < n)
      have hle := Nat.le_of_dvd (by omega : 0 < n) hdiv
      have hdl : Real.log d ≤ Real.log n := Real.log_le_log (by exact_mod_cast hdpos) (by exact_mod_cast hle)
      rw [max_eq_left (sub_nonneg.mpr (hdl.trans hs))]
    _ = _ := by
      simp_rw [mul_sub]
      rw [sum_sub_distrib, ← sum_mul, hsum, zero_mul, hlog, zero_sub, neg_neg]

theorem separated_factor {r m : ℕ} (hr : r.Prime) (hs : Squarefree (r*m))
    (hm : 1 < m) {s : ℝ} (h1 : Real.log m ≤ s) (h2 : s ≤ Real.log r) :
    cut (r*m) s = vonMangoldt m := by
  rw [cut_peel hr hs, cut_full hm h1, cut_nonpos m (sub_nonpos.mpr h2), sub_zero]

def roughTwist (N : ℕ) (P : Finset ℕ) (s : ℝ) (Y : ℕ) : ℝ :=
  ∑ p ∈ P, GoldbachLeast34.presieve Y (N-p) * (mob (N-p) * cut (N-p) s)

theorem rough_twist_sufficient {N : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime)
    {s A B E : ℝ} {Y : ℕ}
    (hbulk : A ≤ bulk N P s) (herror : -B ≤ drift N P s)
    (hsmall : |twist N P s-roughTwist N P s Y| ≤ E)
    (ht : roughTwist N P s Y < A-B-E) : GoldbachCircle.Represented N := by
  have he := (abs_le.mp hsmall).2
  exact twist_sufficient hp hbulk herror (by linarith only [he,ht])

#print axioms GoldbachSmall38.cut_peel
#print axioms GoldbachSmall38.cut_nonpos
#print axioms GoldbachSmall38.cut_full
#print axioms GoldbachSmall38.separated_factor
#print axioms GoldbachSmall38.rough_twist_sufficient
end GoldbachSmall38
end

/- R39: exact four-prime centered logarithmic weight.
   The real-variable identity and arithmetic factor expansion are finite.
   No unproved analytic estimate is asserted. -/
noncomputable section
namespace GoldbachFour39
open Finset ArithmeticFunction GoldbachParity GoldbachQuadratic
set_option autoImplicit false

def four (x a b c d : ℝ) : ℝ :=
  max x 0 -
    (max (x-a) 0 + max (x-b) 0 + max (x-c) 0 + max (x-d) 0) +
    (max (x-a-b) 0 + max (x-a-c) 0 + max (x-a-d) 0 +
      max (x-b-c) 0 + max (x-b-d) 0 + max (x-c-d) 0) -
    (max (x-a-b-c) 0 + max (x-a-b-d) 0 +
      max (x-a-c-d) 0 + max (x-b-c-d) 0) +
    max (x-a-b-c-d) 0

theorem four_formula {x a b c d : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hx : 2*x = a+b+c+d) :
    four x a b c d = -2 * min a (max (x-d) 0) := by
  have h0 : 0 ≤ x := by linarith
  have h1 : 0 ≤ x-a := by linarith
  have h2 : 0 ≤ x-b := by linarith
  have h3 : 0 ≤ x-c := by linarith
  have h12 : 0 ≤ x-a-b := by linarith
  have h13 : 0 ≤ x-a-c := by linarith
  have h24 : x-b-d ≤ 0 := by linarith
  have h34 : x-c-d ≤ 0 := by linarith
  have h124 : x-a-b-d ≤ 0 := by linarith
  have h134 : x-a-c-d ≤ 0 := by linarith
  have h234 : x-b-c-d ≤ 0 := by linarith
  have h1234 : x-a-b-c-d ≤ 0 := by linarith
  unfold four
  simp only [max_eq_left h0,max_eq_left h1,max_eq_left h2,
    max_eq_left h3,max_eq_left h12,max_eq_left h13,max_eq_right h24,
    max_eq_right h34,max_eq_right h124,max_eq_right h134,
    max_eq_right h234,max_eq_right h1234]
  by_cases hd : d ≤ x
  · have h4 : 0 ≤ x-d := by linarith
    have h123 : x-a-b-c ≤ 0 := by linarith
    simp only [max_eq_left h4,max_eq_right h123]
    by_cases had : a+d ≤ x
    · have h14 : 0 ≤ x-a-d := by linarith
      have h23 : x-b-c ≤ 0 := by linarith
      have hm : a ≤ x-d := by linarith
      rw [max_eq_left h14,max_eq_right h23,min_eq_left hm]
      linarith
    · have h14 : x-a-d ≤ 0 := by linarith
      have h23 : 0 ≤ x-b-c := by linarith
      have hm : x-d ≤ a := by linarith
      rw [max_eq_right h14,max_eq_left h23,min_eq_right hm]
      linarith
  · have h4 : x-d ≤ 0 := by linarith
    have h123 : 0 ≤ x-a-b-c := by linarith
    have h14 : x-a-d ≤ 0 := by linarith
    have h23 : 0 ≤ x-b-c := by linarith
    rw [max_eq_right h4,max_eq_left h123,max_eq_right h14,
      max_eq_left h23,min_eq_right ha]
    linarith

theorem four_nonpos {x a b c d : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hx : 2*x = a+b+c+d) : four x a b c d ≤ 0 := by
  rw [four_formula ha hab hbc hcd hx]
  have h : 0 ≤ min a (max (x-d) 0) := le_min ha (le_max_right _ _)
  linarith

theorem factor_expansion {p q r t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (ht : t.Prime)
    (hs : Squarefree (p*(q*(r*t)))) (x : ℝ) :
    cut (p*(q*(r*t))) x =
      four x (Real.log p) (Real.log q) (Real.log r) (Real.log t) := by
  have h1 : Squarefree (q*(r*t)) := hs.squarefree_of_dvd (dvd_mul_left _ _)
  have h2 : Squarefree (r*t) := h1.squarefree_of_dvd (dvd_mul_left _ _)
  change weight (fun z : ℝ => max z 0) (p*(q*(r*t))) x = _
  simp only [weight_peel _ hp hs,weight_peel _ hq h1,
    weight_peel _ hr h2,prime_weight _ ht,four]
  ring

theorem actual_four_nonpos {p q r t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (ht : t.Prime)
    (hpq : p ≤ q) (hqr : q ≤ r) (hrt : r ≤ t)
    (hs : Squarefree (p*(q*(r*t)))) :
    cut (p*(q*(r*t))) (mid (p*(q*(r*t)))) ≤ 0 := by
  have ha : 0 ≤ Real.log p := Real.log_nonneg (Nat.one_le_cast.mpr hp.one_lt.le)
  have hab : Real.log p ≤ Real.log q :=
    Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hpq)
  have hbc : Real.log q ≤ Real.log r :=
    Real.log_le_log (by exact_mod_cast hq.pos) (by exact_mod_cast hqr)
  have hcd : Real.log r ≤ Real.log t :=
    Real.log_le_log (by exact_mod_cast hr.pos) (by exact_mod_cast hrt)
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne_zero
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne_zero
  have hx : 2*mid (p*(q*(r*t))) =
      Real.log p + Real.log q + Real.log r + Real.log t := by
    unfold mid
    push_cast
    rw [Real.log_mul hp0 (mul_ne_zero hq0 (mul_ne_zero hr0 ht0)),
      Real.log_mul hq0 (mul_ne_zero hr0 ht0),Real.log_mul hr0 ht0]
    ring
  rw [factor_expansion hp hq hr ht hs]
  exact four_nonpos ha hab hbc hcd hx

#print axioms GoldbachFour39.four_formula
#print axioms GoldbachFour39.four_nonpos
#print axioms GoldbachFour39.factor_expansion
#print axioms GoldbachFour39.actual_four_nonpos
end GoldbachFour39
end

/- R40: pair the two least prime factors in the original logarithmic weight.
   The finite expansion and compact support are proved here.
   No correlation asymptotic is assumed as a theorem. -/
noncomputable section
namespace GoldbachPair40
open Finset GoldbachParity GoldbachQuadratic
set_option autoImplicit false

def paired (a b t : ℝ) : ℝ :=
  max t 0 - max (t-a) 0 - max (t-b) 0 + max (t-a-b) 0

theorem paired_eq {a b t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    paired a b t = max 0 (min a (min t (a+b-t))) := by
  unfold paired
  by_cases ht : t ≤ 0
  · have h1 : t-a ≤ 0 := by linarith
    have h2 : t-b ≤ 0 := by linarith
    have h3 : t-a-b ≤ 0 := by linarith
    have hm : min a (min t (a+b-t)) ≤ 0 :=
      (min_le_right _ _).trans ((min_le_left _ _).trans ht)
    rw [max_eq_right ht,max_eq_right h1,max_eq_right h2,max_eq_right h3,max_eq_left hm]
    ring
  · by_cases hta : t ≤ a
    · have h0 : 0 ≤ t := by linarith
      have h1 : t-a ≤ 0 := by linarith
      have h2 : t-b ≤ 0 := by linarith
      have h3 : t-a-b ≤ 0 := by linarith
      have hm : t ≤ a+b-t := by linarith
      rw [max_eq_left h0,max_eq_right h1,max_eq_right h2,max_eq_right h3,
        min_eq_left hm,min_eq_right hta,max_eq_right h0]
      ring
    · by_cases htb : t ≤ b
      · have h0 : 0 ≤ t := by linarith
        have h1 : 0 ≤ t-a := by linarith
        have h2 : t-b ≤ 0 := by linarith
        have h3 : t-a-b ≤ 0 := by linarith
        have hm : a ≤ min t (a+b-t) := le_min (by linarith) (by linarith)
        rw [max_eq_left h0,max_eq_left h1,max_eq_right h2,max_eq_right h3,
          min_eq_left hm,max_eq_right ha]
        ring
      · by_cases htab : t ≤ a+b
        · have h0 : 0 ≤ t := by linarith
          have h1 : 0 ≤ t-a := by linarith
          have h2 : 0 ≤ t-b := by linarith
          have h3 : t-a-b ≤ 0 := by linarith
          have hm : a+b-t ≤ t := by linarith
          have hn : a+b-t ≤ a := by linarith
          have hp : 0 ≤ a+b-t := by linarith
          rw [max_eq_left h0,max_eq_left h1,max_eq_left h2,max_eq_right h3,
            min_eq_right hm,min_eq_right hn,max_eq_right hp]
          ring
        · have h0 : 0 ≤ t := by linarith
          have h1 : 0 ≤ t-a := by linarith
          have h2 : 0 ≤ t-b := by linarith
          have h3 : 0 ≤ t-a-b := by linarith
          have hm : min a (min t (a+b-t)) ≤ 0 :=
            (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))
          rw [max_eq_left h0,max_eq_left h1,max_eq_left h2,max_eq_left h3,max_eq_left hm]
          ring

theorem paired_bounds {a b t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    0 ≤ paired a b t ∧ paired a b t ≤ a := by
  rw [paired_eq ha hab]
  exact ⟨le_max_left _ _,max_le ha (min_le_left _ _)⟩

theorem paired_support {a b t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (ht : paired a b t ≠ 0) : 0 < t ∧ t < a+b := by
  have h : 0 < paired a b t :=
    lt_of_le_of_ne (paired_bounds ha hab).1 (Ne.symm ht)
  rw [paired_eq ha hab] at h
  have hm : 0 < min a (min t (a+b-t)) := by
    by_contra hn
    have hn' : min a (min t (a+b-t)) ≤ 0 := le_of_not_gt hn
    rw [max_eq_left hn'] at h
    exact (lt_irrefl 0) h
  have h1 : 0 < t := hm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h2 : 0 < a+b-t := hm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  exact ⟨h1,by linarith⟩

theorem pair_expansion {p q m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hs : Squarefree (p*(q*m))) (s : ℝ) :
    cut (p*(q*m)) s =
      ∑ d ∈ m.divisors, mob d * paired (Real.log p) (Real.log q) (s-Real.log d) := by
  have hs' : Squarefree (q*m) := hs.squarefree_of_dvd (dvd_mul_left _ _)
  change weight (fun t : ℝ => max t 0) (p*(q*m)) s = _
  rw [weight_peel _ hp hs,weight_peel _ hq hs',weight_peel _ hq hs']
  unfold weight
  simp only [← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  unfold paired
  have h1 : s-Real.log q-Real.log d = s-Real.log d-Real.log q := by ring
  have h2 : s-Real.log p-Real.log d = s-Real.log d-Real.log p := by ring
  have h3 : s-Real.log p-Real.log q-Real.log d =
      s-Real.log d-Real.log p-Real.log q := by ring
  rw [h1,h2,h3]
  ring

#print axioms GoldbachPair40.paired_eq
#print axioms GoldbachPair40.paired_bounds
#print axioms GoldbachPair40.paired_support
#print axioms GoldbachPair40.pair_expansion
end GoldbachPair40
end

/- R41: the nonzero paired kernel forces both complementary factors
   to be long, provided their least prime factors exceed the second tag.
   Analytic sieve estimates are not asserted as Lean theorems. -/
noncomputable section
namespace GoldbachLong41
open GoldbachParity GoldbachPair40
set_option autoImplicit false

theorem balanced_logs {a b u v : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbu : b ≤ u) (hbv : b ≤ v)
    (h : paired a b ((a+b+u+v)/2-u) ≠ 0) :
    |u-v| < a+b ∧ a+b+u+v < 6*u ∧ a+b+u+v < 6*v := by
  obtain ⟨h1,h2⟩ := paired_support ha hab h
  have huv : u-v < a+b := by linarith only [h1]
  have hvu : v-u < a+b := by linarith only [h2]
  refine ⟨abs_lt.mpr ⟨by linarith only [hvu],huv⟩, ?_, ?_⟩
  · linarith only [hab,hbu,hvu]
  · linarith only [hab,hbv,huv]

theorem long_factors {r s d e : ℕ} (hr : 0 < r) (hrs : r ≤ s)
    (hsd : s ≤ d) (hse : s ≤ e)
    (h : paired (Real.log r) (Real.log s)
      (mid (r*(s*(d*e)))-Real.log d) ≠ 0) :
    r*(s*(d*e)) < d^6 ∧ r*(s*(d*e)) < e^6 := by
  have hs : 0 < s := hr.trans_le hrs
  have hd : 0 < d := hs.trans_le hsd
  have he : 0 < e := hs.trans_le hse
  have hr0 : (r:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr)
  have hs0 : (s:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs)
  have hd0 : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have he0 : (e:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt he)
  have ha : 0 ≤ Real.log r := Real.log_nonneg (by exact_mod_cast hr)
  have hab : Real.log r ≤ Real.log s :=
    Real.log_le_log (by exact_mod_cast hr) (by exact_mod_cast hrs)
  have hbu : Real.log s ≤ Real.log d :=
    Real.log_le_log (by exact_mod_cast hs) (by exact_mod_cast hsd)
  have hbv : Real.log s ≤ Real.log e :=
    Real.log_le_log (by exact_mod_cast hs) (by exact_mod_cast hse)
  have hlog : Real.log (↑(r*(s*(d*e))) : ℝ) =
      Real.log r+Real.log s+Real.log d+Real.log e := by
    push_cast
    rw [Real.log_mul hr0 (mul_ne_zero hs0 (mul_ne_zero hd0 he0)),
      Real.log_mul hs0 (mul_ne_zero hd0 he0),Real.log_mul hd0 he0]
    ring
  have hh : paired (Real.log r) (Real.log s)
      ((Real.log r+Real.log s+Real.log d+Real.log e)/2-Real.log d) ≠ 0 := by
    simpa only [mid,hlog] using h
  obtain ⟨_,hld,hle⟩ := balanced_logs ha hab hbu hbv hh
  have hdlog : Real.log (↑(r*(s*(d*e))) : ℝ) < Real.log ((d:ℝ)^6) := by
    rw [hlog,Real.log_pow]
    simpa using hld
  have helog : Real.log (↑(r*(s*(d*e))) : ℝ) < Real.log ((e:ℝ)^6) := by
    rw [hlog,Real.log_pow]
    simpa using hle
  have hnpos : (0:ℝ) < ↑(r*(s*(d*e))) := by
    exact_mod_cast Nat.mul_pos hr (Nat.mul_pos hs (Nat.mul_pos hd he))
  have hdp : (0:ℝ) < (d:ℝ)^6 := pow_pos (by exact_mod_cast hd) _
  have hep : (0:ℝ) < (e:ℝ)^6 := pow_pos (by exact_mod_cast he) _
  exact ⟨by exact_mod_cast (Real.log_lt_log_iff hnpos hdp).mp hdlog,
    by exact_mod_cast (Real.log_lt_log_iff hnpos hep).mp helog⟩

#print axioms GoldbachLong41.balanced_logs
#print axioms GoldbachLong41.long_factors
end GoldbachLong41
end

/- R42: squarefree logarithmic weight bound and six-moment tail majorant.
   The estimates for the prime-reflection moment are paper inputs. -/
noncomputable section
namespace GoldbachTail42
open Finset ArithmeticFunction GoldbachParity GoldbachQuadratic
set_option autoImplicit false

theorem cut_abs_induct (k : ℕ) :
    ∀ n : ℕ, Squarefree n → degree n = k → ∀ x : ℝ,
      |cut n x| ≤ (2:ℝ)^k * max x 0 := by
  induction k with
  | zero =>
      intro n hs hk x
      have hn : n = 1 := by
        by_contra h
        obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
        obtain ⟨m,rfl⟩ := hd
        have hm : Squarefree m := hs.squarefree_of_dvd (dvd_mul_left _ _)
        unfold degree at hk
        rw [cardFactors_mul hp.ne_zero hm.ne_zero,cardFactors_apply_prime hp] at hk
        omega
      subst n
      have h : cut 1 x = max x 0 := weight_one (fun z : ℝ => max z 0) x
      rw [h,abs_of_nonneg (le_max_right _ _),pow_zero,one_mul]
  | succ k ih =>
      intro n hs hk x
      obtain ⟨p,m,hp,hm,hdeg,rfl⟩ := peel hs (show degree n = k+1 from hk)
      rw [GoldbachSmall38.cut_peel hp hs]
      have h1 := ih m hm hdeg x
      have h2 := ih m hm hdeg (x-Real.log p)
      have hl : 0 ≤ Real.log p := Real.log_nonneg (Nat.one_le_cast.mpr hp.one_lt.le)
      have hx : max (x-Real.log p) 0 ≤ max x 0 := max_le_max (by linarith) le_rfl
      calc
        _ ≤ |cut m x| + |cut m (x-Real.log p)| := abs_sub _ _
        _ ≤ (2:ℝ)^k * max x 0 + (2:ℝ)^k * max (x-Real.log p) 0 := add_le_add h1 h2
        _ ≤ (2:ℝ)^k * max x 0 + (2:ℝ)^k * max x 0 :=
          add_le_add_left (mul_le_mul_of_nonneg_left hx (by positivity)) _
        _ = (2:ℝ)^(k+1) * max x 0 := by rw [pow_succ]; ring

theorem high_center_bound {n K : ℕ} (hs : Squarefree n) (hk : K ≤ degree n) :
    (3:ℝ)^K * |cut n (mid n)| ≤ (6:ℝ)^degree n * mid n := by
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hs.ne_zero
  have hnpos : 0 ≤ mid n := by
    unfold mid
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hn1)) (by norm_num)
  have hc := cut_abs_induct (degree n) n hs rfl (mid n)
  rw [max_eq_left hnpos] at hc
  have hK3 : (3:ℝ)^K ≤ (3:ℝ)^degree n := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) hk)
  calc
    _ ≤ (3:ℝ)^K * ((2:ℝ)^degree n * mid n) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = ((3:ℝ)^K * (2:ℝ)^degree n) * mid n := by ring
    _ ≤ ((3:ℝ)^degree n * (2:ℝ)^degree n) * mid n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK3 (by positivity)) hnpos
    _ = _ := by rw [← mul_pow]; norm_num

#print axioms GoldbachTail42.cut_abs_induct
#print axioms GoldbachTail42.high_center_bound
end GoldbachTail42
end

/- R44: centered squarefree divisor spectrum.
   This module proves finite arithmetic factorization. The Fourier integral
   and uniform spectral window estimates are paper results, not Lean inputs. -/
noncomputable section
namespace GoldbachSpectrum44
open Finset ArithmeticFunction GoldbachQuadratic
set_option autoImplicit false

def charDiv (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ d ∈ n.divisors, (moebius d : ℂ) * f d

theorem charDiv_peel {p m : ℕ} (hp : p.Prime) (hs : Squarefree (p*m))
    (f : ℕ → ℂ) (hf : ∀ d ∈ m.divisors, f (p*d) = f p * f d) :
    charDiv f (p*m) = (1-f p) * charDiv f m := by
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
  unfold charDiv
  rw [divs_prime_mul hp hs, sum_union hdis, sum_image hinj]
  have hsum : (∑ d ∈ m.divisors, (moebius (p*d) : ℂ) * f (p*d)) =
      -(f p * ∑ d ∈ m.divisors, (moebius d : ℂ) * f d) := by
    rw [mul_sum, ← sum_neg_distrib]
    apply sum_congr rfl
    intro d hd
    rw [isMultiplicative_moebius.map_mul_of_coprime
      (hcop.of_dvd_right (Nat.dvd_of_mem_divisors hd)),moebius_apply_prime hp,hf d hd]
    push_cast
    ring
  rw [hsum]
  ring

def phase (t : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (↑(t * Real.log n) * Complex.I)

theorem phase_mul (t : ℝ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    phase t (a*b) = phase t a * phase t b := by
  unfold phase
  rw [Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr ha) (Nat.cast_ne_zero.mpr hb),
    mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem phase_add (a b : ℝ) (n : ℕ) :
    phase (a+b) n = phase a n * phase b n := by
  unfold phase
  rw [add_mul,Complex.ofReal_add,add_mul,Complex.exp_add]

def spectrum (t : ℝ) (n : ℕ) : ℂ :=
  phase (-t/2) n * charDiv (phase t) n

theorem local_factor (t : ℝ) (p : ℕ) :
    phase (-t/2) p * (1-phase t p) = phase (-t/2) p - phase (t/2) p := by
  rw [mul_sub,mul_one,← phase_add]
  have h : -t/2+t = t/2 := by ring
  rw [h]

theorem spectrum_one (t : ℝ) : spectrum t 1 = 1 := by
  simp [spectrum,phase,charDiv]

theorem spectrum_peel {p m : ℕ} (hp : p.Prime) (hs : Squarefree (p*m))
    (t : ℝ) :
    spectrum t (p*m) =
      (phase (-t/2) p - phase (t/2) p) * spectrum t m := by
  have hm : m ≠ 0 := right_ne_zero_of_mul hs.ne_zero
  have hf : ∀ d ∈ m.divisors, phase t (p*d) = phase t p * phase t d := by
    intro d hd
    have hd0 : d ≠ 0 := (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd)
      (Nat.pos_of_ne_zero hm)).ne'
    exact phase_mul t hp.ne_zero hd0
  unfold spectrum
  rw [phase_mul (-t/2) hp.ne_zero hm, charDiv_peel hp hs (phase t) hf, ← local_factor]
  ring

#print axioms GoldbachSpectrum44.charDiv_peel
#print axioms GoldbachSpectrum44.phase_mul
#print axioms GoldbachSpectrum44.phase_add
#print axioms GoldbachSpectrum44.local_factor
#print axioms GoldbachSpectrum44.spectrum_one
#print axioms GoldbachSpectrum44.spectrum_peel
end GoldbachSpectrum44
end


/- R45: fixed-target character projection.
   This exact identity is the finite interface for mixed correlations.
   It uses Mathlib character orthogonality, not GRH or any unknown bound. -/
noncomputable section
namespace GoldbachMixed45
open Finset
set_option autoImplicit false

theorem reflect_projection (N : ℕ) [NeZero N] (u v : ZMod N → ℂ)
    (hu : ∀ a : ZMod N, ¬ IsUnit a → u a = 0) :
    (∑ χ : DirichletCharacter ℂ N,
      (∑ a : ZMod N, u a * χ ((-a)⁻¹)) *
      (∑ b : ZMod N, v b * χ b)) =
      (N.totient : ℂ) * ∑ a : ZMod N, u a * v (-a) := by
  classical
  calc
    _ = ∑ χ : DirichletCharacter ℂ N, ∑ a : ZMod N, ∑ b : ZMod N,
        (u a * v b) * (χ ((-a)⁻¹) * χ b) := by
      apply sum_congr rfl
      intro χ _
      rw [sum_mul]
      apply sum_congr rfl
      intro a _
      rw [mul_sum]
      apply sum_congr rfl
      intro b _
      ring
    _ = ∑ a : ZMod N, ∑ χ : DirichletCharacter ℂ N, ∑ b : ZMod N,
        (u a * v b) * (χ ((-a)⁻¹) * χ b) := sum_comm
    _ = ∑ a : ZMod N, ∑ b : ZMod N, ∑ χ : DirichletCharacter ℂ N,
        (u a * v b) * (χ ((-a)⁻¹) * χ b) := by
      apply sum_congr rfl
      intro a _
      exact sum_comm
    _ = ∑ a : ZMod N, ∑ b : ZMod N,
        (u a * v b) * (∑ χ : DirichletCharacter ℂ N, χ ((-a)⁻¹) * χ b) := by
      simp_rw [mul_sum]
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      by_cases ha : IsUnit a
      · have hm : IsUnit (-a) := ha.neg
        simp_rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hm]
        rw [sum_eq_single (-a)]
        · simp
          ring
        · intro b _ hb
          simp [Ne.symm hb]
        · simp
      · simp [hu a ha]

#print axioms GoldbachMixed45.reflect_projection
end GoldbachMixed45
end


/- R46: exact Euler factor comparison and sparse character budget.
   The analytic L-function bounds are not established by these finite lemmas. -/
noncomputable section
namespace GoldbachEuler46
open Finset
set_option autoImplicit false

theorem local_polynomial (a b : ℂ) :
    (1-a)*(1+a-b) = (1-b)+(a*b-a^2) := by
  ring

theorem local_ratio (a b : ℂ) (ha : 1-a ≠ 0) (hb : 1-b ≠ 0) :
    1+a-b = (1-b)/(1-a)*(1+(a*b-a^2)/(1-b)) := by
  field_simp
  ring

theorem sparse_bound {ι : Type*} (S : Finset ι) (u v : ι → ℂ)
    {A B M : ℝ} (hA : 0 ≤ A) (hM : 0 < M)
    (hu : ∀ i ∈ S, ‖u i‖ ≤ A) (hv : ∀ i ∈ S, ‖v i‖ ≤ B) :
    ‖(∑ i ∈ S, u i * v i) / (M : ℂ)‖ ≤ (S.card : ℝ)*A*B/M := by
  rw [norm_div]
  have hnorm : ‖(M : ℂ)‖ = M := by
    simp [Real.norm_eq_abs, abs_of_pos hM]
  rw [hnorm]
  apply (div_le_div_iff_of_pos_right hM).2
  calc
    _ ≤ ∑ i ∈ S, ‖u i * v i‖ := norm_sum_le S _
    _ ≤ ∑ _i ∈ S, A*B := by
      apply sum_le_sum
      intro i hi
      rw [norm_mul]
      exact mul_le_mul (hu i hi) (hv i hi) (norm_nonneg _) hA
    _ = _ := by simp [mul_assoc]

#print axioms GoldbachEuler46.local_polynomial
#print axioms GoldbachEuler46.local_ratio
#print axioms GoldbachEuler46.sparse_bound
end GoldbachEuler46
end


/- R47: exact dilation moments.  These finite statements do not prove
   the GRH analytic budget or the propagation of a fixed-target defect. -/
noncomputable section
namespace GoldbachDilation47
open Finset
set_option autoImplicit false

def dilation {G : Type*} [Group G] [Fintype G] (u v : G → ℝ) (a : G) : ℝ :=
  ∑ x : G, u x * v (a*x)

theorem dilation_total {G : Type*} [Group G] [Fintype G] (u v : G → ℝ) :
    (∑ a : G, dilation u v a) = (∑ x : G, u x)*(∑ x : G, v x) := by
  classical
  unfold dilation
  rw [sum_comm, sum_mul]
  apply sum_congr rfl
  intro x _
  rw [← mul_sum]
  congr 1
  exact Fintype.sum_bijective (fun a : G => a*x) (Group.mulRight_bijective x)
    (fun a => v (a*x)) v (fun _ => rfl)

theorem dilation_square {G : Type*} [Group G] [Fintype G] (u v : G → ℝ) :
    (∑ a : G, (dilation u v a)^2) =
      ∑ x : G, ∑ y : G, (u x*u y)*(∑ b : G, v b*v (b*x⁻¹*y)) := by
  classical
  calc
    _ = ∑ a : G, ∑ x : G, ∑ y : G,
        (u x*u y)*(v (a*x)*v (a*y)) := by
      apply sum_congr rfl
      intro a _
      unfold dilation
      rw [pow_two,sum_mul]
      apply sum_congr rfl
      intro x _
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      ring
    _ = ∑ x : G, ∑ a : G, ∑ y : G,
        (u x*u y)*(v (a*x)*v (a*y)) := sum_comm
    _ = ∑ x : G, ∑ y : G, ∑ a : G,
        (u x*u y)*(v (a*x)*v (a*y)) := by
      apply sum_congr rfl
      intro x _
      exact sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      rw [← mul_sum]
      congr 1
      exact Fintype.sum_bijective (fun a : G => a*x) (Group.mulRight_bijective x)
        (fun a => v (a*x)*v (a*y)) (fun b => v b*v (b*x⁻¹*y)) (fun a => by simp [mul_assoc])

theorem positive_exception_budget {ι : Type*} (S : Finset ι) (f : ι → ℝ) (t : ℝ)
    (ht : 0 ≤ t) :
    ((S.filter (fun i => t ≤ f i)).card : ℝ)*t^2 ≤ ∑ i ∈ S, (f i)^2 := by
  classical
  calc
    _ = ∑ i ∈ S.filter (fun i => t ≤ f i), t^2 := by simp
    _ ≤ ∑ i ∈ S.filter (fun i => t ≤ f i), (f i)^2 := by
      apply sum_le_sum
      intro i hi
      have hf := (mem_filter.mp hi).2
      nlinarith [mul_nonneg (sub_nonneg.mpr hf) (add_nonneg ht (ht.trans hf))]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => sq_nonneg (f i))

#print axioms GoldbachDilation47.dilation_total
#print axioms GoldbachDilation47.dilation_square
#print axioms GoldbachDilation47.positive_exception_budget
end GoldbachDilation47
end
