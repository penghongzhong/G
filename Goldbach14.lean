import Goldbach13


/- Recover the arithmetic content of the switched correction, and its
   obstruction on targets containing a primorial factor. -/
section
namespace GoldbachSieve
open Finset GoldbachAudit
set_option autoImplicit false

def SwitchedTriple (R q : ℕ) : Prop :=
  ∃ r s l : ℕ, r.Prime ∧ s.Prime ∧ l.Prime ∧
    r < s ∧ s ≤ R ∧ r*s < l ∧ q = r*s*l

noncomputable def switchedSet (P : Finset ℕ) (N R : ℕ) : Finset ℕ := by
  classical
  exact P.filter fun p => p.Prime ∧ p ≤ N ∧ SwitchedTriple R (N-p)

noncomputable def switchedCount (P : Finset ℕ) (N R : ℕ) : ℕ :=
  (switchedSet P N R).card

theorem mem_switchedSet {P : Finset ℕ} {N R p : ℕ} :
    p ∈ switchedSet P N R ↔ p ∈ P ∧ p.Prime ∧ p ≤ N ∧ SwitchedTriple R (N-p) := by
  classical
  unfold switchedSet
  exact mem_filter

theorem reducedList_mem_iff {N p t : ℕ} (hp : p ≤ N) :
    t ∈ reducedList N p ↔ t.Prime ∧ t ∣ N-p ∧ t^2 ≤ N-p := by
  rw [reducedList,mem_trimmed hp]
  constructor
  · rintro ⟨ht,hd,hs⟩
    exact ⟨(valid_full_trials N t ht).1,hd,hs⟩
  · rintro ⟨ht,hd,hs⟩
    exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨ht.two_le,
      Nat.le_sqrt'.mpr (hs.trans (Nat.sub_le _ _))⟩,ht⟩,hd,hs⟩

theorem reducedList_switched {N p r s l : ℕ} (hp : p ≤ N)
    (hr : r.Prime) (hs : s.Prime) (hl : l.Prime)
    (hrs : r < s) (hsl : r*s < l) (he : N-p = r*s*l) :
    reducedList N p = {r,s} := by
  have hsrs : s ≤ r*s := Nat.le_mul_of_pos_left s hr.pos
  have hss : s^2 ≤ r*s*l := by
    rw [pow_two]
    exact Nat.mul_le_mul hsrs (hsrs.trans hsl.le)
  have hrr : r^2 ≤ r*s*l := (Nat.pow_le_pow_left hrs.le 2).trans hss
  have hll : r*s*l < l^2 := by
    rw [pow_two]
    exact Nat.mul_lt_mul_of_pos_right hsl hl.pos
  ext t
  rw [reducedList_mem_iff hp,he,mem_insert,mem_singleton]
  constructor
  · rintro ⟨ht,hd,hb⟩
    rcases ht.dvd_mul.mp hd with h|h
    · rcases ht.dvd_mul.mp h with h'|h'
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq ht hr).mp h')
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq ht hs).mp h')
    · have heq := (Nat.prime_dvd_prime_iff_eq ht hl).mp h
      rw [heq] at hb
      exact (not_le_of_gt hll hb).elim
  · rintro (rfl|rfl)
    · exact ⟨hr,dvd_mul_of_dvd_left (dvd_mul_right _ _) _,hrr⟩
    · exact ⟨hs,dvd_mul_of_dvd_left (dvd_mul_left _ _) _,hss⟩

theorem switched_double {P : Finset ℕ} {N R p : ℕ}
    (hp : p ∈ switchedSet P N R) : (reducedList N p).card = 2 := by
  obtain ⟨_,_,hle,r,s,l,hr,hs,hl,hrs,_,hsl,he⟩ := mem_switchedSet.mp hp
  rw [reducedList_switched hle hr hs hl hrs hsl he]
  exact card_pair hrs.ne

theorem switched_credit (P : Finset ℕ) (N R : ℕ) :
    12*P.card + (5*hitTwo P (reducedList N) + 2*switchedCount P N R) ≤
    12*((surviving P (reducedList N)).card + hitOne P (reducedList N)) +
    hitThree P (reducedList N) :=
  double_credit P (reducedList N) (switchedSet P N R)
    (fun _ hp => (mem_switchedSet.mp hp).1) (fun _ hp => switched_double hp)

theorem switched_sufficient {N R B : ℕ} (hn : 6 ≤ N) (hb : B ≤ N.sqrt)
    (h : 12*hitOne (trialPool N B) (reducedList N) + hitThree (trialPool N B) (reducedList N) <
      12*(trialPool N B).card +
      (5*hitTwo (trialPool N B) (reducedList N) + 2*switchedCount (trialPool N B) N R)) :
    Represented N := by
  rw [pool_pair_iff hn hb]
  apply Nat.pos_of_ne_zero
  intro hzero
  have hle := switched_credit (trialPool N B) N R
  rw [hzero,zero_add] at hle
  exact (not_le_of_gt h) hle

theorem switched_zero_of_divisibility {N R : ℕ}
    (h : ∀ t : ℕ, t.Prime → t ≤ R → t ∣ N) (P : Finset ℕ) :
    switchedCount P N R = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro hpos
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (switchedSet P N R).card from hpos)
  obtain ⟨_,hpr,hle,r,s,l,hr,hs,_,hrs,hsR,_,he⟩ := mem_switchedSet.mp hp
  have hrq : r ∣ N-p := by
    rw [he]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hsq : s ∣ N-p := by
    rw [he]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hrp := (Nat.dvd_sub_iff_right hle (h r hr (hrs.le.trans hsR))).mp hrq
  have hsp := (Nat.dvd_sub_iff_right hle (h s hs hsR)).mp hsq
  exact hrs.ne (((Nat.prime_dvd_prime_iff_eq hr hpr).mp hrp).trans
    ((Nat.prime_dvd_prime_iff_eq hs hpr).mp hsp).symm)

/-- Even some arbitrarily large targets with actual prime-pair representations
    have no switched triples up to a given fixed cutoff. -/
theorem switched_zero_represented (R X : ℕ) :
    ∃ N : ℕ, X < N ∧ 6 ≤ N ∧ Even N ∧ Represented N ∧
      ∀ P : Finset ℕ, switchedCount P N R = 0 := by
  let M := 2 * R.factorial
  have hM : 0 < M := Nat.mul_pos (by decide) (Nat.factorial_pos _)
  letI : NeZero M := ⟨ne_of_gt hM⟩
  obtain ⟨r,hr,hrp,hrm⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := M) (a := (1 : ZMod M)) isUnit_one (X+6)
  obtain ⟨s,_,hsp,hsm⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := M) (a := (-1 : ZMod M)) isUnit_one.neg r
  have hd : M ∣ r+s := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp (by
    rw [Nat.cast_add,hrm,hsm,add_neg_cancel])
  have hdF : R.factorial ∣ r+s := (dvd_mul_left _ 2).trans hd
  have hd2 : 2 ∣ r+s := (dvd_mul_right 2 R.factorial).trans hd
  exact ⟨r+s,by omega,by omega,even_iff_two_dvd.mpr hd2,⟨r,s,hrp,hsp,rfl⟩,
    switched_zero_of_divisibility (fun _ ht hl => (ht.dvd_factorial.mpr hl).trans hdF)⟩

/-- The obstruction persists up to the base-four ceiling logarithm. -/
theorem switched_zero_log (X : ℕ) :
    ∃ N : ℕ, X < N ∧ 6 ≤ N ∧ Even N ∧
      ∀ R : ℕ, R ≤ Nat.clog 4 N → ∀ P : Finset ℕ, switchedCount P N R = 0 := by
  obtain ⟨k,hk,hkp⟩ := Nat.exists_infinite_primes (X+6)
  have hd : ∀ t : ℕ, t.Prime → t ≤ k → t ∣ primorial k := by
    intro t ht hl
    have hm : t ∈ (range (k+1)).filter Nat.Prime :=
      mem_filter.mpr ⟨mem_range.mpr (by omega),ht⟩
    exact dvd_prod_of_mem (fun x => x) hm
  have hle := Nat.le_of_dvd (primorial_pos k) (hd k hkp le_rfl)
  have hc : Nat.clog 4 (primorial k) ≤ k :=
    (Nat.le_pow_iff_clog_le (by decide : 1 < 4)).mp (primorial_le_4_pow k)
  refine ⟨primorial k,by omega,by omega,even_iff_two_dvd.mpr
    (hd 2 Nat.prime_two (by omega)),?_⟩
  intro R hR
  exact switched_zero_of_divisibility (fun t ht hl => hd t ht (hl.trans (hR.trans hc)))

#print axioms switched_credit
#print axioms switched_sufficient
#print axioms switched_zero_represented
#print axioms switched_zero_log
end GoldbachSieve
end


/- The degree-five lower bound with zeros at 1, 2, 3, 5, 6.
   All arithmetic below is in the naturals. The degree-five remainder
   has an isolated contribution at k = 4 and a tail starting at k = 7. -/
section
namespace GoldbachSieve
open Finset GoldbachAudit
set_option autoImplicit false

def hitFour (P : Finset ℕ) (F : ℕ → Finset ℕ) : ℕ :=
  ∑ p ∈ P, (F p).card * ((F p).card - 1) * ((F p).card - 2) * ((F p).card - 3)

def hitFive (P : Finset ℕ) (F : ℕ → Finset ℕ) : ℕ :=
  ∑ p ∈ P, (F p).card * ((F p).card - 1) * ((F p).card - 2) * ((F p).card - 3) *
    ((F p).card - 4)

def fourCount (P : Finset ℕ) (F : ℕ → Finset ℕ) : ℕ :=
  (P.filter fun p => (F p).card = 4).card

def quinticRemainder (k : ℕ) : ℕ :=
  (k-1)*(k-2)*(k-3)*(k-5)*(k-6)

def quinticTail (P : Finset ℕ) (F : ℕ → Finset ℕ) : ℕ :=
  ∑ p ∈ P, quinticRemainder (F p).card

set_option maxHeartbeats 700000 in
theorem quintic_local (k : ℕ) :
    90*(k*(k-1)) + 7*(k*(k-1)*(k-2)*(k-3)) +
      (if k = 4 then 12 else 0) + quinticRemainder k =
    180*(k-1) + 30*(k*(k-1)*(k-2)) + k*(k-1)*(k-2)*(k-3)*(k-4) := by
  by_cases h : k < 6
  · interval_cases k <;> decide
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show 6 ≤ k by omega)
  subst k
  unfold quinticRemainder
  rw [if_neg (by omega : 6+t ≠ 4),show 6+t-1=5+t by omega,show 6+t-2=4+t by omega,
    show 6+t-3=3+t by omega,show 6+t-4=2+t by omega,show 6+t-5=1+t by omega,
    show 6+t-6=t by omega]
  ring

theorem quintic_exact (P : Finset ℕ) (F : ℕ → Finset ℕ) :
    180*P.card + 90*hitTwo P F + 7*hitFour P F + 12*fourCount P F + quinticTail P F =
    180*((surviving P F).card + hitOne P F) + 30*hitThree P F + hitFive P F := by
  have h4 : 12*fourCount P F = ∑ p ∈ P, if (F p).card = 4 then 12 else 0 := by
    rw [fourCount,card_filter,mul_sum]
    apply sum_congr rfl
    intro p _
    split <;> simp
  have hs : 90*hitTwo P F + 7*hitFour P F + 12*fourCount P F + quinticTail P F =
      180*extraHits P F + 30*hitThree P F + hitFive P F := by
    rw [h4]
    unfold hitTwo hitFour quinticTail extraHits hitThree hitFive
    simp only [mul_sum,← sum_add_distrib]
    exact sum_congr rfl (fun p _ => quintic_local (F p).card)
  rw [overlap_identity]
  omega

theorem quintic_lower (P : Finset ℕ) (F : ℕ → Finset ℕ) :
    180*P.card + 90*hitTwo P F + 7*hitFour P F ≤
    180*((surviving P F).card + hitOne P F) + 30*hitThree P F + hitFive P F := by
  have := quintic_exact P F
  omega

theorem quintic_with_four (P : Finset ℕ) (F : ℕ → Finset ℕ) :
    180*P.card + 90*hitTwo P F + 7*hitFour P F + 12*fourCount P F ≤
    180*((surviving P F).card + hitOne P F) + 30*hitThree P F + hitFive P F := by
  have := quintic_exact P F
  omega

theorem quintic_sufficient_on {N : ℕ} {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p + 2 ≤ N)
    (h : 180*hitOne P (reducedList N) + 30*hitThree P (reducedList N)
        + hitFive P (reducedList N) <
      180*P.card + 90*hitTwo P (reducedList N) + 7*hitFour P (reducedList N)
        + 12*fourCount P (reducedList N)) :
    Represented N := by
  have hle := quintic_with_four P (reducedList N)
  have hz : 0 < (surviving P (reducedList N)).card := by omega
  obtain ⟨p,hp'⟩ := card_pos.mp hz
  obtain ⟨hm,hzero⟩ := mem_filter.mp hp'
  obtain ⟨hpr,hl⟩ := hp p hm
  have hq := (trimmed_full_iff (by omega : p ≤ N) (by omega)).mp hzero
  exact ⟨p,N-p,hpr,hq,by omega⟩

theorem quintic_sufficient {N B : ℕ} (hn : 6 ≤ N) (hb : B ≤ N.sqrt)
    (h : 180*hitOne (trialPool N B) (reducedList N) +
      30*hitThree (trialPool N B) (reducedList N) + hitFive (trialPool N B) (reducedList N) <
      180*(trialPool N B).card + 90*hitTwo (trialPool N B) (reducedList N) +
      7*hitFour (trialPool N B) (reducedList N)) :
    Represented N := by
  rw [pool_pair_iff hn hb]
  have := quintic_lower (trialPool N B) (reducedList N)
  omega

theorem seventh_root_iff {N B : ℕ} (hn : 6 ≤ N) (hb : B ≤ N.sqrt)
    (ht : N ≤ (B+1)^7) :
    Represented N ↔
    180*hitOne (trialPool N B) (reducedList N) +
      30*hitThree (trialPool N B) (reducedList N) + hitFive (trialPool N B) (reducedList N) <
      180*(trialPool N B).card + 90*hitTwo (trialPool N B) (reducedList N) +
      7*hitFour (trialPool N B) (reducedList N) + 12*fourCount (trialPool N B) (reducedList N) := by
  have htail : quinticTail (trialPool N B) (reducedList N) = 0 := by
    unfold quinticTail
    apply sum_eq_zero
    intro p hp
    obtain ⟨hpr,hle,hrough⟩ := trialPool_spec hp
    have hpos := hpr.pos
    have hk : (reducedList N p).card < 7 :=
      trimmed_multiplicity (d:=7) (valid_full_trials N) (by omega : p < N) hrough (by omega)
    unfold quinticRemainder
    rw [Nat.sub_eq_zero_of_le (by omega : (reducedList N p).card ≤ 6),mul_zero]
  rw [pool_pair_iff hn hb]
  have := quintic_exact (trialPool N B) (reducedList N)
  omega

#print axioms quintic_exact
#print axioms quintic_lower
#print axioms quintic_sufficient_on
#print axioms quintic_sufficient
#print axioms seventh_root_iff
end GoldbachSieve
end

/- A limitation at a = 3 that persists even after all double hits are credited. -/
section
namespace GoldbachSieve
open Finset GoldbachAudit GoldbachLogBlock GoldbachDilation GoldbachSaturatedEnvelope
set_option autoImplicit false

theorem five_loss {k : ℕ} (hk : 5 ≤ k) :
    5*(k*(k-1)) + 8 ≤ 12*(k-1) + k*(k-1)*(k-2) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 5+j-1=4+j by omega, show 5+j-2=3+j by omega]
  nlinarith [Nat.zero_le (j*j*j)]

theorem cubic_loss (P : Finset ℕ) (F : ℕ → Finset ℕ)
    (U T : Finset ℕ) (hu : U ⊆ P) (ht : T ⊆ P)
    (h2 : ∀ p ∈ U, (F p).card = 2) (h5 : ∀ p ∈ T, 5 ≤ (F p).card) :
    12*P.card + (5*hitTwo P F + 2*U.card) + 8*T.card ≤
      12*((surviving P F).card + hitOne P F) + hitThree P F := by
  have const (A : Finset ℕ) (ha : A ⊆ P) (c : ℕ) :
      (∑ p ∈ P, if p ∈ A then c else 0) = c*A.card := by
    rw [← sum_filter, show P.filter (fun p => p ∈ A) = A from by
      ext p
      rw [mem_filter]
      exact ⟨fun hp => hp.2, fun hp => ⟨ha hp,hp⟩⟩]
    simp [mul_comm]
  have hc : 5*hitTwo P F + 2*U.card + 8*T.card ≤
      12*extraHits P F + hitThree P F := by
    rw [← const U hu 2, ← const T ht 8]
    unfold hitTwo extraHits hitThree
    rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro p _
    by_cases h : p ∈ T
    · have hs := h5 p h
      have hn : p ∉ U := fun hu' => by have := h2 p hu'; omega
      rw [if_neg hn,add_zero,if_pos h]
      exact five_loss hs
    · rw [if_neg h,add_zero]
      by_cases h' : p ∈ U
      · simp [h',h2 p h']
      · rw [if_neg h',add_zero]
        exact cubic_local (a:=3) (by decide) (F p).card
  rw [overlap_identity,mul_add _ P.card]
  omega

/-- An upper bound for all representations in any pool of smaller primes,
    with no lower cutoff on p. -/
theorem global_pair_upper {N : ℕ} (hn : 4096 ≤ N) (he : Even N)
    {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ 2*p ≤ N) :
    ((surviving P (reducedList N)).card:ℝ) * Real.log (2*(N:ℝ))^2 ≤
      (2500 * (fac N)^2 + 625) * N := by
  obtain ⟨Y,hy,hpow,hlt,hl⟩ := scale hn
  let Z := surviving P (reducedList N)
  let S := Z.filter (fun p => Y^2 < p)
  have hsub : S ⊆ range (2*N+1) := by
    intro p hi
    have := (hp p (mem_filter.mp (mem_filter.mp hi).1).1).2
    exact mem_range.mpr (by omega)
  have hprobe : ∀ p ∈ S, probe N (Y^2) p = mass N (Y^2) := by
    intro p hi
    obtain ⟨hi',hY⟩ := mem_filter.mp hi
    obtain ⟨hi'',hk⟩ := mem_filter.mp hi'
    obtain ⟨hpr,hhalf⟩ := hp p hi''
    have hq := (trimmed_full_iff (by omega : p ≤ N) (by omega : 2 ≤ N-p)).mp hk
    exact avoids_small hpr hq (by omega) hY (by omega)
  have hs := energy_bound he hy hpow hsub hprobe
  have hm := mass_lower (by omega : 0 < N) he hy hl (by omega : 1 ≤ N)
  have hs' : (S.card:ℝ) * Real.log (2*(N:ℝ))^2 ≤ 2500*(fac N)^2*N := by
    linarith only [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) S.card),
      mul_le_mul_of_nonneg_right hs (sq_nonneg (fac N))]
  have small : Z ⊆ S ∪ Icc 1 (Y^2) := by
    intro p h
    have hh := (hp p (mem_filter.mp h).1).1.pos
    rcases lt_or_ge (Y^2) p with hlt' | hge
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨h,hlt'⟩))
    · exact mem_union.mpr (Or.inr (mem_Icc.mpr ⟨hh,hge⟩))
  have hz : Z.card ≤ S.card + Y^2 := by
    have hx := (card_le_card small).trans (card_union_le _ _)
    simpa [Nat.card_Icc] using hx
  have hy' : (1:ℝ) ≤ Y := by exact_mod_cast (show 1 ≤ Y by omega)
  have hln : 0 ≤ Real.log (2*(N:ℝ)) := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ 2*N by omega))
  have hsq : Real.log (2*(N:ℝ))^2 ≤ (25*(Y:ℝ))^2 :=
    pow_le_pow_left₀ hln (hl.trans (mul_le_mul_of_nonneg_left
      (le_trans (Real.log_le_sub_one_of_pos (by linarith : (0:ℝ)<Y)) (by linarith)) (by norm_num))) 2
  have hsml : (Y:ℝ)^2 * Real.log (2*(N:ℝ))^2 ≤ 625*N := by
    have h4 : (Y:ℝ)^4 ≤ N := by
      exact_mod_cast (Nat.pow_le_pow_right (show 0<Y by omega) (by decide : 4 ≤ 12)).trans hpow
    linarith only [h4,mul_le_mul_of_nonneg_left hsq (sq_nonneg (Y:ℝ))]
  have hzr : (Z.card:ℝ) ≤ (S.card:ℝ) + (Y:ℝ)^2 := by exact_mod_cast hz
  change (Z.card:ℝ) * _ ≤ _
  linarith only [hs',hsml,mul_le_mul_of_nonneg_right hzr (sq_nonneg (Real.log (2*(N:ℝ))))]

end GoldbachSieve
end
