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

def count (N : ℕ) (A B : ℕ → Prop) : ℝ := by
  classical
  exact ((window N).filter (fun p => A p ∧ B (N-p))).card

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
  obtain ⟨hi,ha,hb⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hi,h p hi ha hb⟩

theorem count_sum (N : ℕ) (A B : ℕ → Prop) :
    count N A B = ∑ p ∈ window N, (by
      classical
      exact if A p ∧ B (N-p) then (1 : ℝ) else 0) := by
  classical
  unfold count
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
  unfold good count pairs intervalPrimes window
  rw [filter_filter]
  rfl

theorem represented {N : ℕ} (h : 0 < good N) : GoldbachCircle.Represented N := by
  classical
  unfold good count at h
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (Nat.cast_pos.mp h)
  obtain ⟨hi,ha,hb⟩ := mem_filter.mp hp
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
