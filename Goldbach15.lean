import Goldbach14
import Mathlib.FieldTheory.Finite.Basic

/- Arithmetic identification of the one-hit and three-hit strata. -/
section
namespace GoldbachSieve
open Finset
set_option autoImplicit false

def TwoFactors (q : ℕ) : Prop :=
  ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ q = r*s

def ThreeFactors (q : ℕ) : Prop :=
  ∃ r s t : ℕ, r.Prime ∧ s.Prime ∧ t.Prime ∧
    r < s ∧ s < t ∧ t < r*s ∧ q = r*s*t

theorem reducedList_two {N p r s : ℕ} (hp : p ≤ N)
    (hr : r.Prime) (hs : s.Prime) (hrs : r < s) (he : N-p = r*s) :
    reducedList N p = {r} := by
  ext t
  rw [reducedList_mem_iff hp,he,mem_singleton]
  constructor
  · rintro ⟨ht,hd,hb⟩
    rcases ht.dvd_mul.mp hd with h|h
    · exact (Nat.prime_dvd_prime_iff_eq ht hr).mp h
    · have heq := (Nat.prime_dvd_prime_iff_eq ht hs).mp h
      rw [heq,pow_two] at hb
      exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right hrs hs.pos) hb).elim
  · rintro rfl
    exact ⟨hr,dvd_mul_right _ _,by rw [pow_two]; exact Nat.mul_le_mul_left _ hrs.le⟩

theorem pairPool_one_iff {N B p : ℕ} {S : Finset ℕ} (hp : p ∈ pairPool N B S) :
    (reducedList N p).card = 1 ↔ TwoFactors (N-p) := by
  obtain ⟨hpool,hsq,_,_⟩ := pairPool_spec.mp hp
  have hhalf := (trialPool_spec hpool).2.1
  have hle : p ≤ N := by omega
  constructor
  · intro hc
    obtain ⟨r,hr⟩ := card_eq_one.mp hc
    have hm : r ∈ reducedList N p := by rw [hr]; exact mem_singleton_self _
    obtain ⟨hrp,hrd,hb⟩ := (reducedList_mem_iff hle).mp hm
    obtain ⟨s,he⟩ := hrd
    rw [he,pow_two] at hb
    have hrs : r < s := by
      have h := Nat.le_of_mul_le_mul_left hb hrp.pos
      have hn : r ≠ s := by
        intro heq
        have hd : r*r ∣ N-p := by rw [he]; exact mul_dvd_mul (dvd_refl r) ⟨1,by simpa using heq.symm⟩
        exact hrp.ne_one (Nat.isUnit_iff.mp (hsq r hd))
      exact lt_of_le_of_ne h hn
    have hs : s.Prime := by
      by_contra hn
      have hpos := hrp.one_lt.trans hrs
      let t := s.minFac
      have ht : t.Prime := Nat.minFac_prime hpos.ne'
      have hd : t ∣ s := Nat.minFac_dvd _
      have hb' : t^2 ≤ s := Nat.minFac_sq_le_self (by omega) hn
      have hmem : t ∈ reducedList N p := by
        rw [reducedList_mem_iff hle,he]
        exact ⟨ht,dvd_mul_of_dvd_right hd _,hb'.trans (Nat.le_mul_of_pos_left s hrp.pos)⟩
      rw [hr,mem_singleton] at hmem
      have hd' : r ∣ s := hmem ▸ hd
      have hrr : r*r ∣ N-p := by rw [he]; exact mul_dvd_mul (dvd_refl r) hd'
      exact hrp.ne_one (Nat.isUnit_iff.mp (hsq r hrr))
    exact ⟨r,s,hrp,hs,hrs,he⟩
  · rintro ⟨r,s,hr,hs,hrs,he⟩
    rw [reducedList_two hle hr hs hrs he,card_singleton]

theorem sorted_three_hits {A : Finset ℕ} (hc : A.card = 3) :
    ∃ r s t : ℕ, r < s ∧ s < t ∧ A = {r,s,t} := by
  have he : A.Nonempty := card_pos.mp (show 0 < A.card by omega)
  let r := A.min' he
  have hr : r ∈ A := A.min'_mem he
  have h2 : (A.erase r).card = 2 := by rw [card_erase_of_mem hr,hc]
  have hst : ∃ s t : ℕ, s < t ∧ A.erase r = {s,t} := by
    obtain ⟨s,t,hn,h⟩ := card_eq_two.mp h2
    rcases lt_or_gt_of_ne hn with hlt|hlt
    · exact ⟨s,t,hlt,h⟩
    · exact ⟨t,s,hlt,h.trans (Finset.pair_comm s t)⟩
  obtain ⟨s,t,hl,h⟩ := hst
  have hs : s ∈ A.erase r := by rw [h]; exact mem_insert_self _ _
  obtain ⟨hne,hm⟩ := mem_erase.mp hs
  refine ⟨r,s,t,lt_of_le_of_ne (A.min'_le s hm) hne.symm,hl,?_⟩
  calc
    A = insert r (A.erase r) := (insert_erase hr).symm
    _ = {r,s,t} := by rw [h]

/-- If two hits already have product above the square root,
    all prime factors of the complement occur among the hits. -/
theorem all_hits_of_pair {N p r s : ℕ} (hp : p ≤ N) (hq : 0 < N-p)
    (h : HeavyPairs N p) (hr : r ∈ reducedList N p) (hs : s ∈ reducedList N p)
    (hne : r ≠ s) : (N-p).primeFactors = reducedList N p := by
  obtain ⟨hrp,hrd,_⟩ := (reducedList_mem_iff hp).mp hr
  obtain ⟨hsp,hsd,_⟩ := (reducedList_mem_iff hp).mp hs
  obtain ⟨v,he⟩ := ((Nat.coprime_primes hrp hsp).mpr hne).mul_dvd_of_dvd_of_dvd hrd hsd
  have hv : 0 < v := by
    by_contra! hn
    rw [show v = 0 by omega,mul_zero] at he
    omega
  have hv' : v < r*s := by
    have hlt := h r hr s hs hne
    rw [he,pow_two] at hlt
    exact lt_of_not_ge (fun hge => (not_le_of_gt hlt) (Nat.mul_le_mul_left (r*s) hge))
  ext a
  constructor
  · intro ha
    obtain ⟨hap,had,_⟩ := Nat.mem_primeFactors.mp ha
    have hd := had
    rw [he] at hd
    rcases hap.dvd_mul.mp hd with hd'|hd'
    · rcases hap.dvd_mul.mp hd' with har|has
      · exact ((Nat.prime_dvd_prime_iff_eq hap hrp).mp har).symm ▸ hr
      · exact ((Nat.prime_dvd_prime_iff_eq hap hsp).mp has).symm ▸ hs
    · have hv2 : v^2 < N-p := by
        rw [pow_two,he]
        exact Nat.mul_lt_mul_of_pos_right hv' hv
      exact (reducedList_mem_iff hp).mpr ⟨hap,had,
        (Nat.pow_le_pow_left (Nat.le_of_dvd hv hd') 2).trans hv2.le⟩
  · intro ha
    obtain ⟨hap,had,_⟩ := (reducedList_mem_iff hp).mp ha
    exact Nat.mem_primeFactors.mpr ⟨hap,had,hq.ne'⟩

theorem pairPool_three_iff {N B p : ℕ} {S : Finset ℕ} (hp : p ∈ pairPool N B S) :
    (reducedList N p).card = 3 ↔ ThreeFactors (N-p) := by
  obtain ⟨hpool,hsq,hh,_⟩ := pairPool_spec.mp hp
  obtain ⟨hpr,hhalf,_⟩ := trialPool_spec hpool
  have hle : p ≤ N := by omega
  have hqp : 0 < N-p := by have := hpr.pos; omega
  constructor
  · intro hc
    obtain ⟨r,s,t,hrs,hst,h⟩ := sorted_three_hits hc
    have hr : r ∈ reducedList N p := by rw [h]; simp
    have hs : s ∈ reducedList N p := by rw [h]; simp
    have ht : t ∈ reducedList N p := by rw [h]; simp
    have he := Nat.prod_primeFactors_of_squarefree hsq
    have hn : r ∉ ({s,t} : Finset ℕ) := by simp [hrs.ne,(hrs.trans hst).ne]
    rw [all_hits_of_pair hle hqp hh hr hs hrs.ne,h,prod_insert hn,prod_pair hst.ne,
      ← mul_assoc] at he
    have hu : t < r*s := by
      have hv := hh r hr s hs hrs.ne
      rw [← he,pow_two] at hv
      exact lt_of_not_ge (fun hge => (not_le_of_gt hv) (Nat.mul_le_mul_left (r*s) hge))
    exact ⟨r,s,t,((reducedList_mem_iff hle).mp hr).1,
      ((reducedList_mem_iff hle).mp hs).1,((reducedList_mem_iff hle).mp ht).1,
      hrs,hst,hu,he.symm⟩
  · rintro ⟨r,s,t,hr,hs,_,hrs,hst,_,he⟩
    have hss : s^2 ≤ r*s*t := by
      rw [pow_two]
      exact Nat.mul_le_mul (Nat.le_mul_of_pos_left s hr.pos) hst.le
    have hm : r ∈ reducedList N p := by
      rw [reducedList_mem_iff hle,he]
      exact ⟨hr,dvd_mul_of_dvd_left (dvd_mul_right _ _) _,
        (Nat.pow_le_pow_left hrs.le 2).trans hss⟩
    have hm' : s ∈ reducedList N p := by
      rw [reducedList_mem_iff hle,he]
      exact ⟨hs,dvd_mul_of_dvd_left (dvd_mul_left _ _) _,hss⟩
    have hl : 1 < (reducedList N p).card := one_lt_card.mpr ⟨r,hm,s,hm',hrs.ne⟩
    have hc := pairPool_counts hp
    omega

#print axioms pairPool_one_iff
#print axioms pairPool_three_iff
end GoldbachSieve
end

/- The ordinary arithmetic Möbius function on the surviving squarefree pool. -/
section
namespace GoldbachSieve
open Finset ArithmeticFunction GoldbachAudit
set_option autoImplicit false

theorem twoFactors_moebius {q : ℕ} (h : TwoFactors q) : moebius q = 1 := by
  obtain ⟨r,s,hr,hs,hrs,he⟩ := h
  rw [he,isMultiplicative_moebius.map_mul_of_coprime ((Nat.coprime_primes hr hs).mpr hrs.ne),
    moebius_apply_prime hr,moebius_apply_prime hs]
  norm_num

theorem threeFactors_moebius {q : ℕ} (h : ThreeFactors q) : moebius q = -1 := by
  obtain ⟨r,s,t,hr,hs,ht,hrs,hst,_,he⟩ := h
  have hcp : Nat.Coprime (r*s) t := Nat.coprime_mul_iff_left.mpr
    ⟨(Nat.coprime_primes hr ht).mpr (hrs.trans hst).ne,(Nat.coprime_primes hs ht).mpr hst.ne⟩
  have hm : moebius (r*s) = 1 := twoFactors_moebius ⟨r,s,hr,hs,hrs,rfl⟩
  rw [he,isMultiplicative_moebius.map_mul_of_coprime hcp,hm,moebius_apply_prime ht,one_mul]

theorem pairPool_moebius (N B : ℕ) (S : Finset ℕ) :
    ((pairPool N B S).card : ℤ) + (∑ p ∈ pairPool N B S, moebius (N-p)) +
      (hitTwo (pairPool N B S) (reducedList N) : ℤ) =
    2*(hitOne (pairPool N B S) (reducedList N) : ℤ) := by
  have hc : ((pairPool N B S).card : ℤ) = ∑ _p ∈ pairPool N B S, (1 : ℤ) := by simp
  rw [hc]
  unfold hitOne hitTwo
  rw [Nat.cast_sum,Nat.cast_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  rcases pairPool_counts hp with h|h|h
  · obtain ⟨hpr,hle,_⟩ := trialPool_spec (pairPool_spec.mp hp).1
    have := hpr.two_le
    have hq := (trimmed_full_iff (by omega : p ≤ N) (by omega : 2 ≤ N-p)).mp h
    rw [h,moebius_apply_prime hq]
    norm_num
  · rw [h,twoFactors_moebius ((pairPool_one_iff hp).mp h)]
    norm_num
  · rw [h,threeFactors_moebius ((pairPool_three_iff hp).mp h)]
    norm_num

theorem pairPool_moebius_identity (N B : ℕ) (S : Finset ℕ) :
    6*((surviving (pairPool N B S) (reducedList N)).card : ℤ) +
      3*(∑ p ∈ pairPool N B S, moebius (N-p)) +
      (hitTwo (pairPool N B S) (reducedList N) : ℤ) =
    3*((pairPool N B S).card : ℤ) := by
  have := pairPool_moebius N B S
  have h := pairPool_identity N B S
  omega

theorem pairPool_moebius_iff {N B : ℕ} (S : Finset ℕ) (hn : 6 ≤ N) (hb : B ≤ N.sqrt) :
    Represented N ↔
      3*(∑ p ∈ pairPool N B S, moebius (N-p)) +
      (hitTwo (pairPool N B S) (reducedList N) : ℤ) <
      3*((pairPool N B S).card : ℤ) := by
  rw [pool_pair_iff hn hb, ← pairPool_same N B S hn]
  have := pairPool_moebius_identity N B S
  omega

#print axioms pairPool_moebius_identity
#print axioms pairPool_moebius_iff
end GoldbachSieve
end

/- Per-prime capacity. A change of variables by Euler's theorem lets
   us apply the same nonnegative second moment to t and N-r*t. -/
section
namespace GoldbachSieve
open Finset GoldbachAudit GoldbachLogBlock GoldbachDilation GoldbachSaturatedEnvelope
set_option autoImplicit false

def partners (N r : ℕ) : Finset ℕ :=
  (range (N/r+1)).filter fun t => t.Prime ∧ (N-r*t).Prime

def covered (N : ℕ) (T : Finset ℕ) : Finset ℕ :=
  T.biUnion fun r => (partners N r).image fun t => N-r*t

theorem lift_congruences {N r : ℕ} (hn : 0 < N) (he : Even N)
    (hr : r.Prime) (Z : ℕ) :
    ∃ M : ℕ, 0 < M ∧ Even M ∧ fac M ≤ 2*fac N ∧ r ∣ M ∧
      ∀ l : ℕ, l.Prime → l ≤ Z → l ≠ r → r*M ≡ N [MOD l] := by
  let T := (trialSet Z).erase r
  let m := ∏ l ∈ T, l
  have hx : ∀ l ∈ T, Nat.Prime l := fun _ h => (mem_filter.mp (mem_erase.mp h).2).2
  have hm : 0 < m := prod_pos (s:=T) (f:=fun n : ℕ => n) (fun l hl => (hx l hl).pos)
  have hc : Nat.Coprime r m := by
    apply Nat.coprime_prod_right_iff.mpr
    intro l h
    exact (Nat.coprime_primes hr (hx l h)).mpr (mem_erase.mp h).1.symm
  have hp := Nat.totient_pos.mpr hm
  obtain ⟨k,hk⟩ : ∃ k : ℕ, 2*m.totient = k+2 := ⟨2*m.totient-2,by omega⟩
  let M := r^(k+1)*N
  have hpw : r^(2*m.totient) ≡ 1 [MOD m] := by
    rw [mul_comm 2,pow_mul]
    simpa using (Nat.ModEq.pow_totient hc).pow 2
  have hh : r*M ≡ N [MOD m] := by
    have heq : r*M = r^(2*m.totient)*N := by
      rw [hk]
      unfold M
      ring
    rw [heq]
    simpa using hpw.mul_right N
  have hf : fac M = fac (r*N) := by
    unfold M fac
    rw [Nat.primeFactors_mul (pow_ne_zero _ hr.ne_zero) hn.ne',Nat.primeFactors_pow_succ,
      Nat.primeFactors_mul hr.ne_zero hn.ne']
  refine ⟨M,mul_pos (pow_pos hr.pos _) hn,he.mul_left _,hf.le.trans (fac_prime_mul hr hn),?_,?_⟩
  · unfold M
    rw [pow_succ',mul_assoc]
    exact dvd_mul_right _ _
  intro l hl hle hne
  have ht : l ∈ T := mem_erase.mpr ⟨hne,mem_filter.mpr ⟨mem_Icc.mpr ⟨hl.two_le,hle⟩,hl⟩⟩
  have hd : l ∣ m := dvd_prod_of_mem (fun n : ℕ => n) ht
  exact hh.of_dvd hd

set_option maxHeartbeats 1000000 in
theorem partners_upper {N r : ℕ} (he : Even N) (hr : r.Prime)
    {D : ℕ} (hd : D = N/r) (hD : 4096 ≤ D) :
    ((partners N r).card:ℝ) * Real.log (2*(D:ℝ))^2 ≤
      (10000 * (fac N)^2 + 1250) * D := by
  have hn : 0 < N := by have h := Nat.div_le_self N r; omega
  obtain ⟨Y,hy,hpow,_,hl⟩ := scale hD
  obtain ⟨M,hM,heM,hf,hdM,hcong⟩ := lift_congruences hn he hr (Y^2)
  let Z := partners N r
  let S := Z.filter fun t => Y^2 < t ∧ Y^2 < N-r*t
  have hsub : S ⊆ range (2*D+1) := by
    intro t hi
    have := mem_range.mp (mem_filter.mp (mem_filter.mp hi).1).1
    exact mem_range.mpr (by omega)
  have hprobe : ∀ t ∈ S, probe M (Y^2) t = mass M (Y^2) := by
    intro t hi
    obtain ⟨hi',hY,hY'⟩ := mem_filter.mp hi
    obtain ⟨ht,hp⟩ := (mem_filter.mp hi').2
    apply detected
    intro l hpr hle
    have ht' : ¬l ∣ t := fun hd' =>
      (show l ≠ t by omega) ((Nat.prime_dvd_prime_iff_eq hpr ht).mp hd')
    refine ⟨ht',?_⟩
    intro heq
    by_cases h : l = r
    · subst l
      exact ht' (Nat.dvd_of_mod_eq_zero (heq.trans (Nat.mod_eq_zero_of_dvd hdM)))
    have hrt : r*t ≡ N [MOD l] :=
      ((show t ≡ M [MOD l] from heq).mul_left r).trans (hcong l hpr hle h)
    have hdiv := (Nat.modEq_iff_dvd' (show r*t ≤ N by omega)).mp hrt
    exact (show l ≠ N-r*t by omega) ((Nat.prime_dvd_prime_iff_eq hpr hp).mp hdiv)
  have hs := energy_bound heM hy hpow hsub hprobe
  have hm := mass_lower hM heM hy hl (by omega : 1 ≤ D)
  have hs' : (S.card:ℝ) * Real.log (2*(D:ℝ))^2 ≤ 2500*(fac M)^2*D := by
    linarith only [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) S.card),
      mul_le_mul_of_nonneg_right hs (sq_nonneg (fac M))]
  let E := Z.filter fun t => N-r*t ≤ Y^2
  have hE : E.card ≤ (Icc 1 (Y^2)).card := by
    apply card_le_card_of_injOn (fun t : ℕ => N-r*t)
    · intro t h
      exact mem_Icc.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).2.2.pos,(mem_filter.mp h).2⟩
    intro a ha b hb hab
    have ha' := (mem_filter.mp (mem_filter.mp ha).1).2.2.pos
    have hb' := (mem_filter.mp (mem_filter.mp hb).1).2.2.pos
    change N-r*a = N-r*b at hab
    exact Nat.eq_of_mul_eq_mul_left hr.pos (by omega)
  have small : Z ⊆ S ∪ Icc 1 (Y^2) ∪ E := by
    intro t h
    have hh := (mem_filter.mp h).2.1.pos
    by_cases hp : Y^2 < N-r*t
    · apply mem_union_left
      rcases lt_or_ge (Y^2) t with hlt' | hge
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨h,hlt',hp⟩))
      · exact mem_union.mpr (Or.inr (mem_Icc.mpr ⟨hh,hge⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨h,le_of_not_gt hp⟩))
  have hz : Z.card ≤ S.card + Y^2 + Y^2 := by
    have hx := (card_le_card small).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le _ _) hE))
    simpa [Nat.card_Icc] using hx
  have hy' : (1:ℝ) ≤ Y := by exact_mod_cast (show 1 ≤ Y by omega)
  have hln : 0 ≤ Real.log (2*(D:ℝ)) := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ 2*D by omega))
  have hsq : Real.log (2*(D:ℝ))^2 ≤ (25*(Y:ℝ))^2 :=
    pow_le_pow_left₀ hln (hl.trans (mul_le_mul_of_nonneg_left
      (le_trans (Real.log_le_sub_one_of_pos (by linarith : (0:ℝ)<Y)) (by linarith)) (by norm_num))) 2
  have hsml : (Y:ℝ)^2 * Real.log (2*(D:ℝ))^2 ≤ 625*D := by
    have h4 : (Y:ℝ)^4 ≤ D := by
      exact_mod_cast (Nat.pow_le_pow_right (show 0<Y by omega) (by decide : 4 ≤ 12)).trans hpow
    linarith only [h4,mul_le_mul_of_nonneg_left hsq (sq_nonneg (Y:ℝ))]
  have hzr : (Z.card:ℝ) ≤ (S.card:ℝ) + (Y:ℝ)^2 + (Y:ℝ)^2 := by exact_mod_cast hz
  have hf' := pow_le_pow_left₀ (zero_le_one.trans (one_le_fac M)) hf 2
  change (Z.card:ℝ) * _ ≤ _
  linarith only [hs',hsml,mul_le_mul_of_nonneg_right hzr (sq_nonneg (Real.log (2*(D:ℝ)))),
    mul_le_mul_of_nonneg_right hf' (Nat.cast_nonneg (α:=ℝ) D)]

noncomputable def ceilingFactor (N : ℕ) : ℝ := (40000 * (fac N)^2 + 5000) * N

theorem label_budget {N r : ℕ} (hn : 4096^2 ≤ N) (he : Even N)
    (hr : r.Prime) (hrn : r^2 ≤ N) :
    ((partners N r).card:ℝ) * Real.log (N:ℝ)^2 ≤ ceilingFactor N * (r:ℝ)⁻¹ := by
  let D := N/r
  have hrD : r ≤ D := (Nat.le_div_iff_mul_le hr.pos).mpr (by rwa [← pow_two])
  have hlt : N < (D+1)*r := (Nat.div_lt_iff_lt_mul hr.pos).mp (Nat.lt_succ_self D)
  have hD : 4096 ≤ D := by
    by_contra! h
    have h' := Nat.mul_le_mul (show D+1 ≤ 4096 by omega) (show r ≤ 4095 by omega)
    omega
  have hnd : N ≤ (2*D)^2 := hlt.le.trans (by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega))
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hln := Real.log_le_log (zero_lt_one.trans_le hn')
    (show (N:ℝ) ≤ (2*D)^2 by exact_mod_cast hnd)
  rw [Real.log_pow] at hln
  norm_num at hln
  have hlogs := pow_le_pow_left₀ (Real.log_nonneg hn') hln 2
  have hcap := partners_upper he hr (show D = N/r from rfl) hD
  have hbound : ((partners N r).card:ℝ)*Real.log (N:ℝ)^2 ≤
      (40000*(fac N)^2 + 5000)*D := by
    linarith only [hcap,mul_le_mul_of_nonneg_left hlogs
      (Nat.cast_nonneg (α:=ℝ) (partners N r).card)]
  have hd : (D:ℝ) * r ≤ N := by exact_mod_cast Nat.div_mul_le_self N r
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (by exact_mod_cast hr.pos : (0:ℝ) < r)).mpr
  calc
    _ ≤ (40000*(fac N)^2 + 5000)*D*r := mul_le_mul_of_nonneg_right hbound (by positivity)
    _ ≤ ceilingFactor N := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hd (by positivity)

theorem covered_budget {N : ℕ} (hn : 4096^2 ≤ N) (he : Even N)
    {T : Finset ℕ} (ht : ∀ r ∈ T, r.Prime ∧ r^2 ≤ N) :
    ((covered N T).card:ℝ) * Real.log (N:ℝ)^2 ≤ ceilingFactor N * recip T := by
  have h : (covered N T).card ≤ ∑ r ∈ T, (partners N r).card := by
    unfold covered
    refine card_biUnion_le.trans (sum_le_sum fun r _ => ?_)
    exact card_image_le
  have hc : ((covered N T).card:ℝ) ≤ ∑ r ∈ T, ((partners N r).card:ℝ) := by
    exact_mod_cast h
  refine (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans ?_
  rw [sum_mul,recip,mul_sum]
  exact sum_le_sum fun r hr => label_budget hn he (ht r hr).1 (ht r hr).2

#print axioms lift_congruences
#print axioms partners_upper
#print axioms label_budget
#print axioms covered_budget
end GoldbachSieve
end

/- Deleting any set of small factors costs at most its switched cover. -/
section
namespace GoldbachSieve
open Finset GoldbachAudit
set_option autoImplicit false

noncomputable def shortPool (N B : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (pairPool N B S).filter fun p => (reducedList N p).card ≤ 1

noncomputable def active (N B : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (shortPool N B S).biUnion (reducedList N)

theorem shortPool_hit_covered {N B p r : ℕ} {S T : Finset ℕ}
    (hp : p ∈ shortPool N B S) (hr : r ∈ reducedList N p) (hrt : r ∈ T) :
    p ∈ covered N T := by
  obtain ⟨hm,hc⟩ := mem_filter.mp hp
  have hc' : (reducedList N p).card = 1 :=
    le_antisymm hc (card_pos.mpr ⟨r,hr⟩)
  obtain ⟨u,s,hu,hs,hus,he⟩ := (pairPool_one_iff hm).mp hc'
  obtain ⟨hpr,hhalf,_⟩ := trialPool_spec (pairPool_spec.mp hm).1
  rw [reducedList_two (by omega : p ≤ N) hu hs hus he,mem_singleton] at hr
  subst r
  have hle : s ≤ N/u := (Nat.le_div_iff_mul_le hu.pos).mpr (by rw [mul_comm]; omega)
  have he' : N-u*s = p := by omega
  refine mem_biUnion.mpr ⟨u,hrt,mem_image.mpr ⟨s,?_,he'⟩⟩
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),hs,by rw [he']; exact hpr⟩

theorem shortPool_stability (N B : ℕ) (S T : Finset ℕ) :
    shortPool N B S ⊆ shortPool N B (S ∪ T) ∪ covered N T := by
  intro p hp
  apply mem_union.mpr
  by_cases h : ∃ r ∈ reducedList N p, r ∈ T
  · obtain ⟨r,hr,hrt⟩ := h
    exact Or.inr (shortPool_hit_covered hp hr hrt)
  · obtain ⟨hm,hc⟩ := mem_filter.mp hp
    obtain ⟨hpool,hsq,hh,hnot⟩ := pairPool_spec.mp hm
    refine Or.inl (mem_filter.mpr ⟨pairPool_spec.mpr ⟨hpool,hsq,hh,?_⟩,hc⟩)
    intro r hr hu
    rcases mem_union.mp hu with hs|ht
    · exact hnot r hr hs
    · exact h ⟨r,hr,ht⟩

theorem shortPool_covered {N : ℕ} (B : ℕ) (S : Finset ℕ) (h : ¬ Represented N) :
    shortPool N B S ⊆ covered N (active N B S) := by
  intro p hp
  have hn : (reducedList N p).card ≠ 0 := by
    intro hz
    obtain ⟨hpr,hle,_⟩ := trialPool_spec (pairPool_spec.mp (mem_filter.mp hp).1).1
    have := hpr.two_le
    have hq := (trimmed_full_iff (by omega : p ≤ N) (by omega : 2 ≤ N-p)).mp hz
    exact h ⟨p,N-p,hpr,hq,by omega⟩
  obtain ⟨r,hr⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
  exact shortPool_hit_covered hp hr (mem_biUnion.mpr ⟨p,hp,hr⟩)

theorem active_spec (N B : ℕ) (S : Finset ℕ) :
    ∀ r ∈ active N B S, r.Prime ∧ r^2 ≤ N := by
  intro r hr
  obtain ⟨p,hp,hm⟩ := mem_biUnion.mp hr
  have hle := (trialPool_spec (pairPool_spec.mp (mem_filter.mp hp).1).1).2.1
  obtain ⟨hrp,_,hb⟩ := (reducedList_mem_iff (by omega : p ≤ N)).mp hm
  exact ⟨hrp,hb.trans (Nat.sub_le _ _)⟩

#print axioms shortPool_stability
#print axioms shortPool_covered
#print axioms active_spec
end GoldbachSieve
end

/- Additional restrictions on the actual active primes. -/
section
namespace GoldbachSieve
open Finset GoldbachAudit
set_option autoImplicit false

theorem active_band {N B r : ℕ} {S : Finset ℕ} (hr : r ∈ active N B S) :
    r.Prime ∧ r ∉ S ∧ B < r ∧ r*(r+1) + 2 ≤ N := by
  obtain ⟨p,hp,hm⟩ := mem_biUnion.mp hr
  obtain ⟨hpool,hc⟩ := mem_filter.mp hp
  obtain ⟨htrial,_,_,hex⟩ := pairPool_spec.mp hpool
  obtain ⟨hpr,hhalf,hrough⟩ := trialPool_spec htrial
  obtain ⟨hrp,hrd,_⟩ := (reducedList_mem_iff (by omega : p ≤ N)).mp hm
  refine ⟨hrp,hex r hm,lt_of_not_ge (fun hle =>
    hrough r (mem_Icc.mpr ⟨hrp.two_le,hle⟩) hrd),?_⟩
  have hc' : (reducedList N p).card = 1 :=
    le_antisymm hc (card_pos.mpr ⟨r,hm⟩)
  obtain ⟨u,s,hu,hs,hus,he⟩ := (pairPool_one_iff hpool).mp hc'
  rw [reducedList_two (by omega : p ≤ N) hu hs hus he,mem_singleton] at hm
  subst r
  have hmul : u*(u+1) ≤ u*s := Nat.mul_le_mul_left u hus
  have := hpr.two_le
  omega

theorem shortPool_hit_of_dvd {N B p r : ℕ} {S : Finset ℕ}
    (hp : p ∈ shortPool N B S) (hr : r ∈ reducedList N p) (hd : r ∣ N) :
    p = r := by
  obtain ⟨hpr,hhalf,_⟩ := trialPool_spec (pairPool_spec.mp (mem_filter.mp hp).1).1
  have hle : p ≤ N := by omega
  obtain ⟨hrp,hrd,_⟩ := (reducedList_mem_iff hle).mp hr
  have hdiv : r ∣ p := by
    rw [← Nat.sub_sub_self hle]
    exact Nat.dvd_sub hd hrd
  exact ((Nat.prime_dvd_prime_iff_eq hrp hpr).mp hdiv).symm

#print axioms active_band
#print axioms shortPool_hit_of_dvd
end GoldbachSieve
end

section
namespace GoldbachSieve
open Finset GoldbachAudit
set_option autoImplicit false

theorem shortPool_deletion {N : ℕ} (hn : 4096^2 ≤ N) (he : Even N)
    (B : ℕ) (S : Finset ℕ) {T : Finset ℕ} (ht : ∀ r ∈ T, r.Prime ∧ r^2 ≤ N) :
    ((shortPool N B S).card:ℝ) * Real.log (N:ℝ)^2 ≤
      ((shortPool N B (S ∪ T)).card:ℝ) * Real.log (N:ℝ)^2 + ceilingFactor N * recip T := by
  have h := (card_le_card (shortPool_stability N B S T)).trans (card_union_le _ _)
  have hc : ((shortPool N B S).card:ℝ) ≤
      ((shortPool N B (S ∪ T)).card:ℝ) + ((covered N T).card:ℝ) := by exact_mod_cast h
  refine (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans ?_
  rw [add_mul]
  exact add_le_add le_rfl (covered_budget hn he ht)

theorem counterexample_budget {N : ℕ} (hn : 4096^2 ≤ N) (he : Even N)
    (B : ℕ) (S : Finset ℕ) (h : ¬ Represented N) :
    ((shortPool N B S).card:ℝ) * Real.log (N:ℝ)^2 ≤
      ceilingFactor N * recip (active N B S) := by
  have hc := card_le_card (shortPool_covered B S h)
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (sq_nonneg _)).trans
    (covered_budget hn he (active_spec N B S))

theorem shortPool_sufficient {N : ℕ} (hn : 4096^2 ≤ N) (he : Even N)
    (B : ℕ) (S : Finset ℕ)
    (h : ceilingFactor N * recip (active N B S) <
         ((shortPool N B S).card:ℝ) * Real.log (N:ℝ)^2) : Represented N := by
  by_contra hc
  exact (not_le_of_gt h) (counterexample_budget hn he B S hc)

#print axioms shortPool_deletion
#print axioms counterexample_budget
#print axioms shortPool_sufficient
end GoldbachSieve
end

/- Finite part of the weighted switching argument. The two sums below
   count small prime marks and the exceptional three/four-factor terms.
   No asymptotic distribution theorem is assumed. -/
section
namespace GoldbachSieve
open Finset GoldbachAudit GoldbachSaturatedEnvelope
set_option autoImplicit false

def lowMarks (Y q : ℕ) : ℕ := (q.primeFactors.filter fun r => r ≤ Y).card

def switchCharge (Y q : ℕ) : ℕ :=
  if q.primeFactors.card = 3 ∨ q.primeFactors.card = 4 then 2 - lowMarks Y q else 0

theorem two_lowMarks {B Y q : ℕ} (hq : 0 < q) (hrough : Rough B q)
    (hbig : q < (B+1)*(Y+1)^4) (hc : 5 ≤ q.primeFactors.card) :
    2 ≤ lowMarks Y q := by
  by_contra! hn
  let U := q.primeFactors.filter fun r => r ≤ Y
  have hu : U.card ≤ 1 := Nat.le_of_lt_succ hn
  obtain ⟨r,hr,he⟩ : ∃ r ∈ q.primeFactors, ∀ s ∈ q.primeFactors.erase r, Y+1 ≤ s := by
    by_cases h : U.Nonempty
    · obtain ⟨r,hr⟩ := h
      refine ⟨r,(mem_filter.mp hr).1,?_⟩
      intro s hs
      change Y < s
      apply lt_of_not_ge
      intro hlt
      exact (mem_erase.mp hs).1 (card_le_one.mp hu s
        (mem_filter.mpr ⟨(mem_erase.mp hs).2,hlt⟩) r hr)
    · obtain ⟨r,hr⟩ := card_pos.mp (show 0 < q.primeFactors.card by omega)
      refine ⟨r,hr,?_⟩
      intro s hs
      change Y < s
      apply lt_of_not_ge
      intro hlt
      exact h ⟨s,mem_filter.mpr ⟨(mem_erase.mp hs).2,hlt⟩⟩
  have hbr : B+1 ≤ r := by
    change B < r
    apply lt_of_not_ge
    intro hlt
    exact hrough r (mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hr).two_le,hlt⟩)
      (Nat.dvd_of_mem_primeFactors hr)
  have hc' : 4 ≤ (q.primeFactors.erase r).card := by
    have := card_erase_add_one hr
    omega
  have hprod : (Y+1)^4 ≤ ∏ s ∈ q.primeFactors.erase r, s := by
    calc
      _ ≤ (Y+1)^(q.primeFactors.erase r).card := Nat.pow_le_pow_right (by omega) hc'
      _ = ∏ _s ∈ q.primeFactors.erase r, (Y+1) := by rw [prod_const]
      _ ≤ ∏ s ∈ q.primeFactors.erase r, s := prod_le_prod (fun _ _ => Nat.zero_le _) he
  have hle := Nat.mul_le_mul hbr hprod
  rw [mul_prod_erase q.primeFactors (fun s => s) hr] at hle
  exact (not_le_of_gt hbig) (hle.trans (Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)))

theorem short_of_few {N B p : ℕ} (hp : p ∈ trialPool N B) (hsq : Squarefree (N-p))
    (hc : (N-p).primeFactors.card ≤ 2) : p ∈ shortPool N B ∅ := by
  obtain ⟨hpr,hhalf,_⟩ := trialPool_spec hp
  have hle : p ≤ N := by omega
  have hn : N-p ≠ 0 := by have := hpr.pos; omega
  have hcard : (reducedList N p).card ≤ 1 := by
    apply card_le_one.mpr
    intro r hr s hs
    by_contra hne
    obtain ⟨hrp,hrd,hrb⟩ := (reducedList_mem_iff hle).mp hr
    obtain ⟨hsp,hsd,hsb⟩ := (reducedList_mem_iff hle).mp hs
    have hsub : ({r,s} : Finset ℕ) ⊆ (N-p).primeFactors := by
      rw [insert_subset_iff,singleton_subset_iff]
      exact ⟨Nat.mem_primeFactors.mpr ⟨hrp,hrd,hn⟩,Nat.mem_primeFactors.mpr ⟨hsp,hsd,hn⟩⟩
    have heq := eq_of_subset_of_card_le hsub (by simpa [hne] using hc)
    have hh := Nat.prod_primeFactors_of_squarefree hsq
    rw [← heq,prod_pair hne] at hh
    rw [← hh,pow_two] at hrb hsb
    rcases lt_or_gt_of_ne hne with hl|hl
    · exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right hl hsp.pos)) hsb
    · exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left hl hrp.pos)) hrb
  refine mem_filter.mpr ⟨pairPool_spec.mpr ⟨hp,hsq,?_,by simp⟩,hcard⟩
  intro r hr s hs hne
  exact (hne (card_le_one.mp hcard r hr s hs)).elim

noncomputable def credit (N B Y : ℕ) (P : Finset ℕ) : ℕ :=
  ∑ p ∈ P ∩ shortPool N B ∅, (2 - lowMarks Y (N-p))

theorem switch_lower {N B Y : ℕ} (hcut : N ≤ (B+1)*(Y+1)^4)
    {P : Finset ℕ} (hp : ∀ p ∈ P, p ∈ trialPool N B ∧ Squarefree (N-p)) :
    2*P.card ≤ (∑ p ∈ P, lowMarks Y (N-p)) + (∑ p ∈ P, switchCharge Y (N-p)) +
      credit N B Y P := by
  have ht : 2*P.card = ∑ _p ∈ P, (2:ℕ) := by simp [mul_comm]
  have hi : P ∩ shortPool N B ∅ = P.filter (fun p => p ∈ shortPool N B ∅) := by
    ext p
    simp
  rw [ht,credit,hi,sum_filter,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro p h
  obtain ⟨htp,hsq⟩ := hp p h
  obtain ⟨hpr,hhalf,hrough⟩ := trialPool_spec htp
  have := hpr.pos
  by_cases hc : (N-p).primeFactors.card ≤ 2
  · rw [if_pos (short_of_few htp hsq hc)]
    omega
  by_cases hd : (N-p).primeFactors.card = 3 ∨ (N-p).primeFactors.card = 4
  · rw [switchCharge,if_pos hd]
    omega
  have h2 := two_lowMarks (by omega : 0 < N-p) hrough
    (by omega : N-p < (B+1)*(Y+1)^4) (by omega)
  omega

theorem credit_upper (N B Y : ℕ) (P : Finset ℕ) :
    credit N B Y P ≤ 2*(shortPool N B ∅).card := by
  unfold credit
  calc
    _ ≤ ∑ _p ∈ P ∩ shortPool N B ∅, (2:ℕ) :=
      sum_le_sum fun _ _ => Nat.sub_le _ _
    _ = 2*(P ∩ shortPool N B ∅).card := by simp [mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left 2 (card_le_card inter_subset_right)

theorem switch_sufficient {N B Y : ℕ} (hn : 4096^2 ≤ N) (he : Even N)
    (hcut : N ≤ (B+1)*(Y+1)^4)
    {P : Finset ℕ} (hp : ∀ p ∈ P, p ∈ trialPool N B ∧ Squarefree (N-p))
    (h : 2 * ceilingFactor N * recip (active N B ∅) <
      ((2*P.card - ((∑ p ∈ P, lowMarks Y (N-p)) +
        (∑ p ∈ P, switchCharge Y (N-p))) : ℕ) : ℝ) * Real.log (N:ℝ)^2) :
    Represented N := by
  apply shortPool_sufficient hn he B ∅
  have hle : 2*P.card - ((∑ p ∈ P, lowMarks Y (N-p)) +
        (∑ p ∈ P, switchCharge Y (N-p))) ≤ 2*(shortPool N B ∅).card := by
    have h1 := switch_lower hcut hp
    have h2 := credit_upper N B Y P
    omega
  have hle' : ((2*P.card - ((∑ p ∈ P, lowMarks Y (N-p)) +
        (∑ p ∈ P, switchCharge Y (N-p))) : ℕ) : ℝ) ≤ 2 * ((shortPool N B ∅).card:ℝ) := by
    exact_mod_cast hle
  linarith only [h,mul_le_mul_of_nonneg_right hle' (sq_nonneg (Real.log (N:ℝ)))]

#print axioms two_lowMarks
#print axioms short_of_few
#print axioms switch_lower
#print axioms credit_upper
#print axioms switch_sufficient
end GoldbachSieve
end

/- The two coordinates are the two vertex classes of a bipartite graph. -/
section
namespace GoldbachSieve
open Finset
set_option autoImplicit false

def factorMatching (U : Finset (ℕ × ℕ)) : Prop :=
  ∀ e ∈ U, ∀ f ∈ U, e.1 = f.1 ∨ e.2 = f.2 → e = f

def maximalFactors (E U : Finset (ℕ × ℕ)) : Prop :=
  U ⊆ E ∧ factorMatching U ∧ ∀ e ∈ E, ∃ f ∈ U, e.1 = f.1 ∨ e.2 = f.2

theorem exists_maximalFactors (E : Finset (ℕ × ℕ)) :
    ∃ U, maximalFactors E U ∧ ∀ V ⊆ E, factorMatching V → V.card ≤ U.card := by
  classical
  let F := E.powerset.filter factorMatching
  have h0 : F.Nonempty := ⟨∅,mem_filter.mpr
    ⟨mem_powerset.mpr (empty_subset _),by simp [factorMatching]⟩⟩
  obtain ⟨U,hu,hmax⟩ := exists_max_image F Finset.card h0
  obtain ⟨hsub,hm⟩ := mem_filter.mp hu
  have hUE := mem_powerset.mp hsub
  refine ⟨U,⟨hUE,hm,?_⟩,fun V hv h => hmax V (mem_filter.mpr ⟨mem_powerset.mpr hv,h⟩)⟩
  intro e he
  by_contra hn
  have hne : e ∉ U := fun h => hn ⟨e,h,Or.inl rfl⟩
  have hi : factorMatching (insert e U) := by
    intro a ha b hb h
    rcases mem_insert.mp ha with hae|hau
    · rcases mem_insert.mp hb with hbe|hbu
      · exact hae.trans hbe.symm
      · subst a
        exact (hn ⟨b,hbu,h⟩).elim
    · rcases mem_insert.mp hb with hbe|hbu
      · subst b
        exact (hn ⟨a,hau,h.imp Eq.symm Eq.symm⟩).elim
      · exact hm a hau b hbu h
  have hle := hmax (insert e U) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨he,hUE⟩),hi⟩)
  rw [card_insert_of_not_mem hne] at hle
  omega

theorem factor_covered {N r s : ℕ} {T : Finset ℕ} (hr : r.Prime) (hs : s.Prime)
    (hp : (N-r*s).Prime) (ht : r ∈ T) : N-r*s ∈ covered N T := by
  have hpos := hp.pos
  have hle : s ≤ N/r := (Nat.le_div_iff_mul_le hr.pos).mpr (by rw [mul_comm]; omega)
  exact mem_biUnion.mpr ⟨r,ht,mem_image.mpr
    ⟨s,mem_filter.mpr ⟨mem_range.mpr (by omega),hs,hp⟩,rfl⟩⟩

theorem maximalFactors_cover {N : ℕ} {E U : Finset (ℕ × ℕ)} (hm : maximalFactors E U)
    (hE : ∀ e ∈ E, e.1.Prime ∧ e.2.Prime ∧ (N-e.1*e.2).Prime) :
    E.image (fun e => N-e.1*e.2) ⊆
      covered N (U.image Prod.fst) ∪ covered N (U.image Prod.snd) := by
  intro p hp
  obtain ⟨e,he,rfl⟩ := mem_image.mp hp
  obtain ⟨hr,hs,hp'⟩ := hE e he
  obtain ⟨f,hf,h|h⟩ := hm.2.2 e he
  · exact mem_union.mpr (Or.inl (factor_covered hr hs hp' (mem_image.mpr ⟨f,hf,h.symm⟩)))
  · rw [mul_comm e.1 e.2] at hp' ⊢
    exact mem_union.mpr (Or.inr (factor_covered hs hr hp' (mem_image.mpr ⟨f,hf,h.symm⟩)))

#print axioms exists_maximalFactors
#print axioms maximalFactors_cover
end GoldbachSieve
end

/- No sieve loss is necessary on the large endpoints of a matching. -/
section
namespace GoldbachSieve
open Finset
set_option autoImplicit false

theorem right_budget {N : ℕ} {T : Finset ℕ} (ht : ∀ s ∈ T, N.sqrt < s) :
    (covered N T).card ≤ T.card * (N.sqrt+1) := by
  have hb : ∀ s ∈ T, N/s ≤ N.sqrt := by
    intro s hs
    have h := ht s hs
    have hi : N < (N.sqrt+1)*(N.sqrt+1) := Nat.lt_succ_sqrt N
    have hd : N/s < N.sqrt+1 := (Nat.div_lt_iff_lt_mul (by omega : 0<s)).mpr
      (hi.trans_le (Nat.mul_le_mul_left _ h))
    omega
  unfold covered
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _s ∈ T, (N.sqrt+1) := by
      apply sum_le_sum
      intro s hs
      refine card_image_le.trans ?_
      unfold partners
      exact (card_filter_le _ _).trans (by rw [card_range]; exact Nat.add_le_add_right (hb s hs) 1)
    _ = _ := by simp

theorem endpoint_budget {N : ℕ} (hn : 4096^2 ≤ N) (he : Even N)
    {P R T : Finset ℕ} (hp : P ⊆ covered N R ∪ covered N T)
    (hr : ∀ r ∈ R, r.Prime ∧ r^2 ≤ N) (ht : ∀ s ∈ T, N.sqrt < s) :
    (P.card:ℝ) * Real.log (N:ℝ)^2 ≤ ceilingFactor N * recip R +
      ((T.card * (N.sqrt+1) : ℕ):ℝ) * Real.log (N:ℝ)^2 := by
  have h := (card_le_card hp).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (right_budget ht) _))
  have hh : (P.card:ℝ) ≤ ((covered N R).card:ℝ) + ((T.card * (N.sqrt+1) : ℕ):ℝ) := by
    exact_mod_cast h
  refine (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans ?_
  rw [add_mul]
  exact add_le_add (covered_budget hn he hr) le_rfl

/-- Selected left endpoints alone cover all but at most the number
    of selected right endpoints times (floor(sqrt N)+1) primes. -/
theorem matching_escape {N : ℕ} {E U : Finset (ℕ × ℕ)} (hm : maximalFactors E U)
    (hE : ∀ e ∈ E, e.1.Prime ∧ e.2.Prime ∧ (N-e.1*e.2).Prime)
    (hlarge : ∀ e ∈ E, N.sqrt < e.2) :
    ((E.filter (fun e => e.1 ∉ U.image Prod.fst)).image
      (fun e => N-e.1*e.2)).card ≤ U.card * (N.sqrt+1) := by
  have ht : ∀ s ∈ U.image Prod.snd, N.sqrt < s := by
    intro s hs
    obtain ⟨e,he,rfl⟩ := mem_image.mp hs
    exact hlarge e (hm.1 he)
  refine (card_le_card ?_).trans ((right_budget ht).trans
    (Nat.mul_le_mul_right _ card_image_le))
  intro p hp
  obtain ⟨e,he,rfl⟩ := mem_image.mp hp
  obtain ⟨he',hout⟩ := mem_filter.mp he
  obtain ⟨f,hf,h|h⟩ := hm.2.2 e he'
  · exact (hout (mem_image.mpr ⟨f,hf,h.symm⟩)).elim
  · obtain ⟨hr,hs,hp'⟩ := hE e he'
    rw [mul_comm e.1 e.2] at hp' ⊢
    exact factor_covered hs hr hp' (mem_image.mpr ⟨f,hf,h.symm⟩)

#print axioms right_budget
#print axioms endpoint_budget
#print axioms matching_escape
end GoldbachSieve
end

