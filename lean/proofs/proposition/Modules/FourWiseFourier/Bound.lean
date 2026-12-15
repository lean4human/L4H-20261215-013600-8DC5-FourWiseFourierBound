import Target
import Mathlib

open scoped symmDiff BigOperators

namespace FourWiseFourier

def walshSign {n : ℕ} (s a : Finset (Fin n)) : ℝ :=
  ∏ i ∈ s, if i ∈ a then -1 else 1

theorem walshSign_eq_pow {n : ℕ} (s a : Finset (Fin n)) :
    walshSign s a = (-1 : ℝ) ^ (s ∩ a).card := by
  unfold walshSign
  rw [← Finset.prod_filter (fun i => i ∈ a) (fun _ => (-1 : ℝ))]
  rw [Finset.prod_const]
  congr 1

theorem walshSign_symm {n : ℕ} (s a : Finset (Fin n)) :
    walshSign s a = walshSign a s := by
  simp [walshSign_eq_pow, Finset.inter_comm]

theorem walshSign_mul {n : ℕ} (s a b : Finset (Fin n)) :
    walshSign s a * walshSign s b = walshSign s (a ∆ b) := by
  simp only [walshSign, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases ha : i ∈ a <;> by_cases hb : i ∈ b <;>
    simp [Finset.mem_symmDiff, ha, hb]

theorem sum_walshSign {n : ℕ} (a : Finset (Fin n)) :
    ∑ s : Finset (Fin n), walshSign s a = if a = ∅ then (2 : ℝ) ^ n else 0 := by
  classical
  split_ifs with he
  · subst a
    simp [walshSign, Fintype.card_finset]
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr he
    let permutation : Equiv.Perm (Finset (Fin n)) :=
      (symmDiff_left_involutive ({i} : Finset (Fin n))).toPerm _
    have hflip (s : Finset (Fin n)) : walshSign (permutation s) a = -walshSign s a := by
      change walshSign (s ∆ {i}) a = _
      rw [walshSign_symm (s ∆ {i}), ← walshSign_mul,
        walshSign_symm a s, walshSign_symm a {i}]
      simp [walshSign, hi]
    have hp := Equiv.sum_comp permutation (fun s => walshSign s a)
    simp_rw [hflip, Finset.sum_neg_distrib] at hp
    linarith

def coefficient {n : ℕ} (F : Family n) (S : Finset (Fin n)) : ℝ :=
  ∑ A ∈ F, walshSign S A

private def pairSymmDiff {n : ℕ} (pair : Finset (Fin n) × Finset (Fin n)) :
    Finset (Fin n) := pair.1 ∆ pair.2

theorem square_expansion {n : ℕ} (F : Family n) (S : Finset (Fin n)) :
    coefficient F S ^ 2 = ∑ pair ∈ F ×ˢ F, walshSign S (pairSymmDiff pair) := by
  rw [Finset.sum_product, pow_two, coefficient, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro A _
  rw [Finset.mul_sum]
  simp only [pairSymmDiff, walshSign_mul]

theorem fourth_expansion {n : ℕ} (F : Family n) (S : Finset (Fin n)) :
    coefficient F S ^ 4 =
      ∑ pairs ∈ (F ×ˢ F) ×ˢ (F ×ˢ F),
        walshSign S (pairSymmDiff pairs.1 ∆ pairSymmDiff pairs.2) := by
  rw [Finset.sum_product, show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_two,
    square_expansion, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro pairs _
  rw [Finset.mul_sum]
  simp only [walshSign_mul]

theorem square_moment {n : ℕ} (F : Family n) :
    ∑ S : Finset (Fin n), coefficient F S ^ 2 = (2 : ℝ) ^ n * F.card := by
  classical
  simp_rw [square_expansion]
  rw [Finset.sum_comm]
  simp_rw [sum_walshSign, pairSymmDiff, Finset.symmDiff_eq_empty]
  rw [Finset.sum_product]
  simp only [Finset.sum_ite_eq]
  calc
    (∑ x ∈ F, if x ∈ F then (2 : ℝ) ^ n else 0) = ∑ _x ∈ F, (2 : ℝ) ^ n := by
      apply Finset.sum_congr rfl
      intro x hx
      simp [hx]
    _ = _ := by simp [mul_comm]

private theorem no_four_xor_univ {n : ℕ} {F : Family n}
    (hF : unionDeficitAtLeast F 4 1)
    {A B C D : Finset (Fin n)} (ha : A ∈ F) (hb : B ∈ F) (hc : C ∈ F) (hd : D ∈ F) :
    (A ∆ B) ∆ (C ∆ D) ≠ Finset.univ := by
  let choices : Fin 4 → Finset (Fin n) := ![A, B, C, D]
  have hm (i : Fin 4) : choices i ∈ F := by
    fin_cases i <;> simpa [choices]
  have hcard := hF choices hm
  have hsub : (A ∆ B) ∆ (C ∆ D) ⊆ Finset.univ.biUnion choices := by
    intro x hx
    simp only [Finset.mem_symmDiff] at hx
    have h : x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D := by tauto
    rcases h with h | h | h | h
    · exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, by simpa [choices]⟩
    · exact Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _, by simpa [choices]⟩
    · exact Finset.mem_biUnion.mpr ⟨2, Finset.mem_univ _, by simpa [choices]⟩
    · exact Finset.mem_biUnion.mpr ⟨3, Finset.mem_univ _, by simpa [choices]⟩
  intro h
  rw [h] at hsub
  have hc0 := Finset.card_le_card hsub
  simp only [Finset.card_univ, Fintype.card_fin] at hc0
  omega

theorem weighted_square_vanishes {n : ℕ} {F : Family n}
    (hF : unionDeficitAtLeast F 4 1) :
    ∑ S : Finset (Fin n), walshSign S Finset.univ * coefficient F S ^ 2 = 0 := by
  classical
  simp_rw [square_expansion, Finset.mul_sum, walshSign_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  rintro ⟨A, B⟩ h
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp h
  rw [sum_walshSign, if_neg]
  change Finset.univ ∆ (A ∆ B) ≠ ∅
  simp only [ne_eq, Finset.symmDiff_eq_empty]
  have hcancel : A ∆ A = (∅ : Finset (Fin n)) :=
    Finset.symmDiff_eq_empty.mpr rfl
  have hidentity : (A ∆ B) ∆ (∅ : Finset (Fin n)) = A ∆ B := symmDiff_bot (A ∆ B)
  simpa only [hcancel, hidentity] using (no_four_xor_univ hF ha hb ha ha).symm

theorem weighted_fourth_vanishes {n : ℕ} {F : Family n}
    (hF : unionDeficitAtLeast F 4 1) :
    ∑ S : Finset (Fin n), walshSign S Finset.univ * coefficient F S ^ 4 = 0 := by
  classical
  simp_rw [fourth_expansion, Finset.mul_sum, walshSign_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  rintro ⟨⟨A, B⟩, ⟨C, D⟩⟩ h
  obtain ⟨hab, hcd⟩ := Finset.mem_product.mp h
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
  obtain ⟨hc, hd⟩ := Finset.mem_product.mp hcd
  rw [sum_walshSign, if_neg]
  change Finset.univ ∆ ((A ∆ B) ∆ (C ∆ D)) ≠ ∅
  simp only [ne_eq, Finset.symmDiff_eq_empty]
  exact (no_four_xor_univ hF ha hb hc hd).symm

private theorem singletonSign {n : ℕ} (i : Fin n) (A : Finset (Fin n)) :
    walshSign {i} A = if i ∈ A then -1 else 1 := by
  rw [walshSign, Finset.prod_singleton]

theorem singleton_value {n : ℕ} (F : Family n) (i : Fin n) :
    coefficient F {i} = (F.card : ℝ) - 2 * degree F i := by
  classical
  unfold coefficient degree
  rw [← Finset.sum_filter_add_sum_filter_not F (fun A => i ∈ A)]
  have hleft : (∑ A ∈ F.filter (fun A => i ∈ A), walshSign {i} A) =
      -((F.filter (fun A => i ∈ A)).card : ℝ) := by
    calc
      _ = ∑ _A ∈ F.filter (fun A => i ∈ A), (-1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro A hA
        simp [singletonSign, (Finset.mem_filter.mp hA).2]
      _ = _ := by simp
  have hright : (∑ A ∈ F.filter (fun A => i ∉ A), walshSign {i} A) =
      ((F.filter (fun A => i ∉ A)).card : ℝ) := by
    calc
      _ = ∑ _A ∈ F.filter (fun A => i ∉ A), (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro A hA
        simp [singletonSign, (Finset.mem_filter.mp hA).2]
      _ = _ := by simp
  rw [hleft, hright]
  have hcard : ((F.filter (fun A => i ∈ A)).card : ℝ) +
      ((F.filter (fun A => i ∉ A)).card : ℝ) = F.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := F) (fun A => i ∈ A)
  linarith

theorem coefficient_bound_singleton {n : ℕ} {F : Family n} (hF : downset F)
    {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) :
    |coefficient F S| ≤ coefficient F {i} := by
  classical
  let withPoint := F.filter (fun A => i ∈ A)
  let partners := withPoint.image (fun A => A.erase i)
  let rest := F \ (withPoint ∪ partners)
  have hasPoint {A : Finset (Fin n)} (hA : A ∈ withPoint) : i ∈ A :=
    (Finset.mem_filter.mp hA).2
  have noPoint {A : Finset (Fin n)} (hA : A ∈ partners) : i ∉ A := by
    obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hA
    exact Finset.notMem_erase i B
  have hdisj : Disjoint withPoint partners :=
    Finset.disjoint_left.mpr fun _ ha hb => noPoint hb (hasPoint ha)
  have hpaired : withPoint ∪ partners ⊆ F := by
    intro A hA
    rcases Finset.mem_union.mp hA with hA | hA
    · exact (Finset.mem_filter.mp hA).1
    · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
      exact hF B (Finset.mem_filter.mp hB).1 _ (Finset.erase_subset _ _)
  have hrest {A : Finset (Fin n)} (hA : A ∈ rest) : i ∉ A := by
    intro hiA
    obtain ⟨hAF, hAout⟩ := Finset.mem_sdiff.mp hA
    exact hAout (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hAF, hiA⟩))
  have herase : Set.InjOn (fun A : Finset (Fin n) => A.erase i) ↑withPoint :=
    fun _ ha _ hb heq =>
      (Finset.insert_erase_invOn (a := i)).1.injOn (hasPoint ha) (hasPoint hb) heq
  have flip (T A : Finset (Fin n)) (hiT : i ∈ T) (hiA : i ∈ A) :
      walshSign T (A.erase i) = -walshSign T A := by
    have hd : Disjoint (A.erase i) ({i} : Finset (Fin n)) := by simp
    have hp : A.erase i ∆ {i} = A := by
      rw [Finset.symmDiff_eq_union hd, Finset.union_comm, Finset.singleton_union,
        Finset.insert_erase hiA]
    have hz := walshSign_mul T (A.erase i) {i}
    rw [hp, walshSign_symm T {i}, singletonSign, if_pos hiT] at hz
    linarith
  have reduced (T : Finset (Fin n)) (hiT : i ∈ T) :
      coefficient F T = ∑ A ∈ rest, walshSign T A := by
    have cancel : (∑ A ∈ withPoint ∪ partners, walshSign T A) = 0 := by
      rw [Finset.sum_union hdisj, Finset.sum_image herase]
      have hsum : (∑ A ∈ withPoint, walshSign T (A.erase i)) =
          ∑ A ∈ withPoint, -walshSign T A :=
        Finset.sum_congr rfl fun A hA => flip T A hiT (hasPoint hA)
      rw [hsum, Finset.sum_neg_distrib, add_neg_cancel]
    unfold coefficient
    calc
      (∑ A ∈ F, walshSign T A) =
          ∑ A ∈ rest ∪ (withPoint ∪ partners), walshSign T A := by
        rw [Finset.sdiff_union_of_subset hpaired]
      _ = _ := by
        rw [Finset.sum_union Finset.sdiff_disjoint, cancel, add_zero]
  rw [reduced S hi, reduced {i} (by simp)]
  calc
    |∑ A ∈ rest, walshSign S A| ≤ ∑ A ∈ rest, |walshSign S A| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ A ∈ rest, walshSign {i} A := by
      apply Finset.sum_congr rfl
      intro A hA
      rw [singletonSign, if_neg (hrest hA), walshSign_eq_pow, abs_pow]
      norm_num

private def evenSets (n : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun S => Even S.card)

private def oddSets (n : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun S => ¬ Even S.card)

private theorem signed_split {n : ℕ} (g : Finset (Fin n) → ℝ) :
    ∑ S : Finset (Fin n), walshSign S Finset.univ * g S =
      (∑ S ∈ evenSets n, g S) - ∑ S ∈ oddSets n, g S := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => Even S.card)]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro S hS
    have he := (Finset.mem_filter.mp hS).2
    simp [walshSign_eq_pow, he.neg_one_pow]
  · apply Finset.sum_congr rfl
    intro S hS
    have ho := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hS).2
    simp [walshSign_eq_pow, ho.neg_one_pow]

private theorem odd_square_sum {n : ℕ} {F : Family n} (hF : unionDeficitAtLeast F 4 1) :
    ∑ S ∈ oddSets n, coefficient F S ^ 2 = (2 : ℝ) ^ n * F.card / 2 := by
  have heq := weighted_square_vanishes hF
  rw [signed_split] at heq
  have htotal := square_moment F
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => Even S.card)]
    at htotal
  change (∑ S ∈ evenSets n, coefficient F S ^ 2) +
      (∑ S ∈ oddSets n, coefficient F S ^ 2) = _ at htotal
  linarith

private theorem odd_fourth_bound {n : ℕ} {F : Family n} (hF : unionDeficitAtLeast F 4 1) :
    (F.card : ℝ) ^ 4 ≤ ∑ S ∈ oddSets n, coefficient F S ^ 4 := by
  have heq := weighted_fourth_vanishes hF
  rw [signed_split, sub_eq_zero] at heq
  rw [← heq]
  have hmem : (∅ : Finset (Fin n)) ∈ evenSets n := by simp [evenSets]
  have hbound := Finset.single_le_sum (f := fun S => coefficient F S ^ 4)
    (fun S _ => by positivity) hmem
  simpa [coefficient, walshSign] using hbound

theorem degree_bound {n : ℕ} (hn : 1 ≤ n) {F : Family n}
    (hdown : downset F) (hF : unionDeficitAtLeast F 4 1) :
    ∃ x : Fin n, (degree F x : ℝ) ≤ (F.card : ℝ) / 2 *
      (1 - Real.sqrt ((F.card : ℝ) / (2 : ℝ) ^ (n - 1))) := by
  classical
  let first : Fin n := ⟨0, by omega⟩
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨first, Finset.mem_univ _⟩
  by_cases hEmpty : F = ∅
  · subst F
    exact ⟨first, by simp [degree]⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j : Fin n => coefficient F {j}) hne
  let μ : ℝ := F.card
  let v : ℝ := coefficient F {i}
  let denominator : ℝ := (2 : ℝ) ^ (n - 1)
  have hμ : 0 < μ := by
    change 0 < (F.card : ℝ)
    exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hEmpty)
  have hd : 0 < denominator := by positivity
  have hv : 0 ≤ v := (abs_nonneg _).trans (coefficient_bound_singleton hdown
    (S := {i}) (i := i) (by simp))
  have hpoint {S : Finset (Fin n)} (hS : S ∈ oddSets n) : coefficient F S ^ 2 ≤ v ^ 2 := by
    have hnempty : S.Nonempty := by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro hs
      subst S
      simp [oddSets] at hS
    obtain ⟨j, hj⟩ := hnempty
    have hle : |coefficient F S| ≤ v :=
      (coefficient_bound_singleton hdown hj).trans (hi j (Finset.mem_univ _))
    apply sq_le_sq.mpr
    rwa [abs_of_nonneg hv]
  have hupper : (∑ S ∈ oddSets n, coefficient F S ^ 4) ≤
      v ^ 2 * ∑ S ∈ oddSets n, coefficient F S ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro S hS
    calc
      coefficient F S ^ 4 = coefficient F S ^ 2 * coefficient F S ^ 2 := by ring
      _ ≤ v ^ 2 * coefficient F S ^ 2 :=
        mul_le_mul_of_nonneg_right (hpoint hS) (sq_nonneg _)
  have hpow : (2 : ℝ) ^ n = 2 * denominator := by
    have heq : n = n - 1 + 1 := by omega
    rw [heq, pow_succ, mul_comm]
  have hineq := (odd_fourth_bound hF).trans hupper
  rw [odd_square_sum hF, hpow] at hineq
  change μ ^ 4 ≤ v ^ 2 * ((2 * denominator) * μ / 2) at hineq
  have hcancel : μ ^ 3 ≤ denominator * v ^ 2 := by
    apply le_of_mul_le_mul_left ?_ hμ
    calc
      μ * μ ^ 3 = μ ^ 4 := by ring
      _ ≤ v ^ 2 * ((2 * denominator) * μ / 2) := hineq
      _ = μ * (denominator * v ^ 2) := by ring
  have hroot : (μ * Real.sqrt (μ / denominator)) ^ 2 ≤ v ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc]
    apply (div_le_iff₀ hd).mpr
    calc
      μ ^ 2 * μ = μ ^ 3 := by ring
      _ ≤ denominator * v ^ 2 := hcancel
      _ = v ^ 2 * denominator := by ring
  refine ⟨i, ?_⟩
  have hroot' := le_of_sq_le_sq hroot hv
  change (degree F i : ℝ) ≤ μ / 2 * (1 - Real.sqrt (μ / denominator))
  rw [show v = μ - 2 * degree F i from singleton_value F i] at hroot'
  linarith

end FourWiseFourier
