import Goldbach18

/- A finite double count. Both input integers and all prime factors
   are genuine natural numbers. No analytic distribution estimate is assumed
   by the identities. -/
noncomputable section
namespace GoldbachProducts
open Finset GoldbachQuadratic
set_option autoImplicit false

def window (N : ℕ) := Finset.Ioc (N/16) (N/8)

def rough (N s n : ℕ) : Prop := ∀ r : ℕ, r.Prime → r ∣ n → N < r^s

def block (N s k n : ℕ) : Prop :=
  rough N s n ∧ Squarefree n ∧ 2 ≤ degree n ∧ degree n ≤ k

def extra (N s k n : ℕ) : Prop :=
  rough N s n ∧ ¬ n.Prime ∧ ¬ block N s k n

def hitSet (N : ℕ) (A B : ℕ → Prop) : Finset ℕ := by
  classical
  exact (window N).filter (fun p => A p ∧ B (N-p))

def count (N : ℕ) (A B : ℕ → Prop) : ℝ := ((hitSet N A B).card : ℝ)

theorem mem_hit {p N : ℕ} {A B : ℕ → Prop} :
    p ∈ hitSet N A B ↔ p ∈ window N ∧ A p ∧ B (N-p) := by
  classical
  exact mem_filter

def good (N : ℕ) := count N Nat.Prime Nat.Prime
def leftRough (N s : ℕ) := count N Nat.Prime (rough N s)
def loss (N s k : ℕ) := count N Nat.Prime (extra N s k)
def mixed (N s t k : ℕ) := count N (rough N t) (block N s k)
def products (N s t k j : ℕ) := count N (block N t j) (block N s k)

theorem block_composite {N s k n : ℕ} (h : block N s k n) : ¬n.Prime := by
  intro hp
  have h1 := degree_prime hp
  have h2 := h.2.2.1
  omega

theorem count_nonneg (N : ℕ) (A B : ℕ → Prop) : 0 ≤ count N A B := by
  unfold count
  positivity

theorem count_mono {N : ℕ} {A B C D : ℕ → Prop}
    (h : ∀ p ∈ window N, A p → B (N-p) → C p ∧ D (N-p)) :
    count N A B ≤ count N C D := by
  classical
  unfold count
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hi,ha,hb⟩ := mem_hit.mp hp
  exact mem_hit.mpr ⟨hi,h p hi ha hb⟩

theorem count_sum (N : ℕ) (A B : ℕ → Prop) :
    count N A B = ∑ p ∈ window N, (by
      classical
      exact if A p ∧ B (N-p) then (1 : ℝ) else 0) := by
  classical
  unfold count hitSet
  rw [← sum_filter]
  simp

theorem prime_rough {p N t : ℕ} (hp : p.Prime) (hlt : N < p^t) :
    rough N t p := by
  intro r hr hd
  rcases (Nat.dvd_prime hp).mp hd with h|h
  · exact (hr.ne_one h).elim
  · rwa [h]

theorem sum_split {N s k : ℕ}
    (hq : ∀ p ∈ window N, (N-p).Prime → N < (N-p)^s) :
    leftRough N s = good N + count N Nat.Prime (block N s k) + loss N s k := by
  classical
  unfold leftRough good loss
  simp only [count_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro p hi
  by_cases h1 : p.Prime
  · by_cases h2 : (N-p).Prime
    · have hn : ¬ block N s k (N-p) := fun h => block_composite h h2
      simp [extra,h1,h2,hn,prime_rough h2 (hq p hi h2)]
    · by_cases hb : block N s k (N-p)
      · simp [extra,h1,h2,hb,hb.1]
      · simp [extra,h1,h2,hb]
  · simp [h1]

theorem sum_switch {N s t k j : ℕ}
    (hp : ∀ p ∈ window N, p.Prime → N < p^t) :
    count N Nat.Prime (block N s k) + products N s t k j ≤ mixed N s t k := by
  classical
  unfold products mixed
  simp only [count_sum,← sum_add_distrib]
  apply sum_le_sum
  intro p hi
  by_cases h : p.Prime
  · have hn : ¬ block N t j p := fun hb => block_composite hb h
    simp [h,hn,prime_rough h (hp p hi h)]
  · by_cases hb : block N t j p
    · simp [h,hb,hb.1]
    · simp [h,hb]
      split <;> norm_num

theorem pair_lower {N s t k j : ℕ}
    (hp : ∀ p ∈ window N, p.Prime → N < p^t)
    (hq : ∀ p ∈ window N, (N-p).Prime → N < (N-p)^s) :
    leftRough N s - loss N s k - mixed N s t k + products N s t k j ≤ good N := by
  linarith only [sum_split (k:=k) hq,sum_switch (s:=s) (k:=k) (j:=j) hp]

theorem window_large {N p t : ℕ} (hn : 256 ≤ N)
    (hi : p ∈ window N) (ht : 2 ≤ t) : N < p^t ∧ N < (N-p)^t := by
  obtain ⟨ha,hb⟩ := mem_Ioc.mp hi
  have h1 : 16 < p := by omega
  have h2 : p ≤ N-p := by omega
  have h3 : N < p^2 := by
    have h : N < 16*p := by omega
    rw [sq]
    exact h.trans_le (Nat.mul_le_mul_right p h1.le)
  have h4 := h3.trans_le (Nat.pow_le_pow_right (by omega : 0 < p) ht)
  exact ⟨h4,h4.trans_le (Nat.pow_le_pow_left h2 t)⟩

theorem interval_lower {N s t k j : ℕ} (hn : 256 ≤ N) (hs : 2 ≤ s) (ht : 2 ≤ t) :
    leftRough N s - loss N s k - mixed N s t k + products N s t k j ≤ good N :=
  pair_lower (fun _ hi _ => (window_large hn hi ht).1)
    (fun _ hi _ => (window_large hn hi hs).2)

theorem card_pairs (N : ℕ) : good N = ((pairs (intervalPrimes N) N).card : ℝ) := by
  classical
  have he : hitSet N Nat.Prime Nat.Prime = pairs (intervalPrimes N) N := by
    ext p
    rw [mem_hit,pairs,mem_filter,intervalPrimes,mem_filter]
    unfold window
    tauto
  rw [good,count,he]

theorem represented {N : ℕ} (h : 0 < good N) : GoldbachCircle.Represented N := by
  rw [good,count] at h
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (Nat.cast_pos.mp h)
  obtain ⟨hi,ha,hb⟩ := mem_hit.mp hp
  have h1 := (mem_Ioc.mp hi).2
  exact ⟨p,N-p,ha,hb,Nat.add_sub_of_le (by omega)⟩

theorem four_by_four {N : ℕ} {X : ℝ} (hn : 256 ≤ N) (hx : 0 < X)
    (hrough : 439 * X ≤ 100 * leftRough N 8)
    (hloss : 100 * loss N 8 4 ≤ 11 * X)
    (hmixed : 100 * mixed N 8 9 4 ≤ 1763 * X)
    (hprod : 134 * X ≤ 10 * products N 8 9 4 4) :
    GoldbachCircle.Represented N ∧ X ≤ 20 * good N := by
  have h := interval_lower (k:=4) (j:=4) hn (by decide : 2 ≤ 8) (by decide : 2 ≤ 9)
  have hz : X ≤ 20 * good N := by linarith only [h,hrough,hloss,hmixed,hprod]
  exact ⟨represented (by linarith only [hx,hz]),hz⟩

end GoldbachProducts
end

noncomputable section
namespace GoldbachProducts
open Finset GoldbachQuadratic
set_option autoImplicit false

def chooseSet (N : ℕ) (A : ℕ → Prop) : Finset ℕ := by
  classical
  exact (window N).filter A

def weighted (N : ℕ) (A : ℕ → Prop) := total (chooseSet N A) N low

theorem choose_mem {N p : ℕ} {A : ℕ → Prop} :
    p ∈ chooseSet N A ↔ p ∈ window N ∧ A p := by
  classical
  exact mem_filter

theorem prime_window (N : ℕ) : chooseSet N Nat.Prime = intervalPrimes N := by
  ext p
  rw [choose_mem,intervalPrimes,mem_filter]
  rfl

theorem weighted_switch {N t j : ℕ} (hn : 256 ≤ N) (ht : 2 ≤ t) :
    total (intervalPrimes N) N low + weighted N (block N t j) ≤ weighted N (rough N t) := by
  classical
  have hd : Disjoint (chooseSet N Nat.Prime) (chooseSet N (block N t j)) := by
    apply disjoint_left.mpr
    intro p a b
    exact block_composite (choose_mem.mp b).2 (choose_mem.mp a).2
  have hs : chooseSet N Nat.Prime ∪ chooseSet N (block N t j) ⊆ chooseSet N (rough N t) := by
    intro p h
    rcases mem_union.mp h with h|h
    · obtain ⟨hi,hp⟩ := choose_mem.mp h
      exact choose_mem.mpr ⟨hi,prime_rough hp (window_large hn hi ht).1⟩
    · obtain ⟨hi,hb⟩ := choose_mem.mp h
      exact choose_mem.mpr ⟨hi,hb.1⟩
  rw [← prime_window]
  unfold weighted total
  rw [← sum_union hd]
  exact sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => low_nonneg (N-p))

theorem bridge_eighteen {N : ℕ} {X : ℝ} (hn : 256 ≤ N) (hx : 0 < X)
    (hm : 9999 * X ≤ 10000 * total (intervalPrimes N) N mass)
    (ht : 10000 * total (intervalPrimes N) N high ≤ 546 * X)
    (hs : 100 * weighted N (rough N 9) ≤ 398 * X)
    (hb : 304 * X ≤ 100 * weighted N (block N 9 4)) :
    GoldbachCircle.Represented N ∧ X/1000 ≤ good N * (Real.log N)^2 := by
  have h := weighted_switch (j:=4) hn (by decide : 2 ≤ 9)
  have hle : total (intervalPrimes N) N withFive ≤ total (intervalPrimes N) N low :=
    sum_le_sum fun p _ => withFive_le (N-p)
  rw [card_pairs]
  exact interval_criterion (by omega) hx hm ht (by linarith only [h,hle,hs,hb,hx])

theorem low_support {n : ℕ} (h : low n ≠ 0) :
    Squarefree n ∧ (degree n = 2 ∨ degree n = 3) ∧ ¬ n.Prime := by
  have hs : Squarefree n := by
    by_contra he
    apply h
    simp [low,mass,GoldbachParity.mob,ArithmeticFunction.moebius_eq_zero_of_not_squarefree he]
  have hk : degree n = 2 ∨ degree n = 3 := by
    by_contra he
    exact h (if_neg he)
  refine ⟨hs,hk,?_⟩
  intro hp
  have h1 := degree_prime hp
  omega

theorem weighted_composite {p N t j : ℕ} (h : p ∈ chooseSet N (block N t j))
    (hq : low (N-p) ≠ 0) : ¬ p.Prime ∧ ¬ (N-p).Prime :=
  ⟨block_composite (choose_mem.mp h).2,(low_support hq).2.2⟩

end GoldbachProducts
end

noncomputable section
namespace GoldbachProducts
open Finset GoldbachQuadratic
set_option autoImplicit false

/-- The right cutoff is N^(5/32), expressed with exact natural powers. -/
def threeSet (N : ℕ) := block (N^5) 32 3
def roughThree (N : ℕ) := count N Nat.Prime (rough (N^5) 32)
def excessThree (N : ℕ) := count N Nat.Prime (extra (N^5) 32 3)
def mixedThree (N : ℕ) := count N (rough N 9) (threeSet N)
def productThree (N : ℕ) := count N (block N 9 4) (threeSet N)

theorem bound_three {N : ℕ} (hn : 256 ≤ N) :
    roughThree N - excessThree N - mixedThree N + productThree N ≤ good N := by
  classical
  unfold roughThree excessThree mixedThree productThree threeSet good
  simp only [count_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro p hi
  have h : p.Prime → rough N 9 p :=
    fun hp => prime_rough hp (window_large hn hi (by decide : 2 ≤ 9)).1
  have hd : block N 9 4 p → ¬p.Prime := fun ha => block_composite ha
  have hr : block N 9 4 p → rough N 9 p := fun ha => ha.1
  by_cases hp : p.Prime
  · have hh : ¬ block N 9 4 p := fun x => hd x hp
    by_cases hh1 : (N-p).Prime
    · have he : ¬ block (N^5) 32 3 (N-p) := fun x => block_composite x hh1
      simp [hp,h hp,hh,hh1,he,extra]
      split <;> norm_num
    · by_cases hb : block (N^5) 32 3 (N-p)
      · simp [hp,h hp,hh,hh1,hb,hb.1,extra]
      · simp [hp,h hp,hh,hh1,hb,extra]
  · by_cases hb : block N 9 4 p
    · simp [hp,hb,hr hb]
    · simp [hp,hb]
      split <;> norm_num

theorem three_by_four {N : ℕ} {X : ℝ} (hn : 256 ≤ N) (hx : 0 < X)
    (hrough : 3185 * X ≤ 1000 * roughThree N)
    (hloss : 1000 * excessThree N ≤ 452 * X)
    (hmixed : 1000 * mixedThree N ≤ 12617 * X)
    (hprod : 9895 * X ≤ 1000 * productThree N) :
    GoldbachCircle.Represented N ∧ X ≤ 100 * good N := by
  have hz : X ≤ 100 * good N := by
    linarith only [bound_three hn,hrough,hloss,hmixed,hprod,hx]
  exact ⟨represented (by linarith only [hx,hz]),hz⟩

end GoldbachProducts
end

noncomputable section
namespace GoldbachProducts
open Finset GoldbachQuadratic
set_option autoImplicit false

/-- Uniform reduction. The three sieve estimates, the all-target product
    lower bound and the finite base are separate, explicit inputs. -/
theorem all_even (N₀ : ℕ) (X : ℕ → ℝ) (hstart : 256 ≤ N₀)
    (base : ∀ N : ℕ, 4 ≤ N → Even N → N < N₀ → GoldbachCircle.Represented N)
    (pos : ∀ N : ℕ, N₀ ≤ N → Even N → 0 < X N)
    (roughLB : ∀ N : ℕ, N₀ ≤ N → Even N → 439 * X N ≤ 100 * leftRough N 8)
    (lossUB : ∀ N : ℕ, N₀ ≤ N → Even N → 100 * loss N 8 4 ≤ 11 * X N)
    (mixedUB : ∀ N : ℕ, N₀ ≤ N → Even N → 100 * mixed N 8 9 4 ≤ 1763 * X N)
    (prodLB : ∀ N : ℕ, N₀ ≤ N → Even N → 134 * X N ≤ 10 * products N 8 9 4 4) :
    ∀ N : ℕ, 4 ≤ N → Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N := by
  intro N hn he
  rcases lt_or_ge N N₀ with h|h
  · exact base N hn he h
  · exact (four_by_four (hstart.trans h) (pos N h he) (roughLB N h he)
      (lossUB N h he) (mixedUB N h he) (prodLB N h he)).1

end GoldbachProducts
end

#print axioms GoldbachProducts.mem_hit
#print axioms GoldbachProducts.block_composite
#print axioms GoldbachProducts.count_nonneg
#print axioms GoldbachProducts.count_mono
#print axioms GoldbachProducts.count_sum
#print axioms GoldbachProducts.prime_rough
#print axioms GoldbachProducts.sum_split
#print axioms GoldbachProducts.sum_switch
#print axioms GoldbachProducts.pair_lower
#print axioms GoldbachProducts.window_large
#print axioms GoldbachProducts.interval_lower
#print axioms GoldbachProducts.card_pairs
#print axioms GoldbachProducts.represented
#print axioms GoldbachProducts.four_by_four
#print axioms GoldbachProducts.choose_mem
#print axioms GoldbachProducts.prime_window
#print axioms GoldbachProducts.weighted_switch
#print axioms GoldbachProducts.bridge_eighteen
#print axioms GoldbachProducts.low_support
#print axioms GoldbachProducts.weighted_composite
#print axioms GoldbachProducts.bound_three
#print axioms GoldbachProducts.three_by_four
#print axioms GoldbachProducts.all_even
