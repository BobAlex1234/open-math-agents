import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R3.H2 := by
  intro P e
  let D := P.filter (fun p => p % 3 = 2 ∧ Odd (e p))
  have hnz : ∀ p ∈ P, 1 + p ^ e p ≠ 0 := by
    intro p _hp
    omega
  have hone : ∀ p ∈ D, 1 ≤ (1 + p ^ e p).factorization 3 := by
    intro p hp
    obtain ⟨_hP, hp3, ho⟩ := by
      obtain ⟨hP, hand⟩ := Finset.mem_filter.mp hp
      exact ⟨hP, hand.1, hand.2⟩
    obtain ⟨k, hk⟩ := ho
    have hcast : (p : ZMod 3) = 2 := by
      rw [ZMod.natCast_eq_natCast_iff', hp3, Nat.mod_eq_of_lt (by decide : 2 < 3)]
    have hzero : ((1 + p ^ e p : ℕ) : ZMod 3) = 0 := by
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, hcast, hk]
      have hsq : (2 : ZMod 3) ^ 2 = 1 := by decide
      calc
        (1 : ZMod 3) + (2 : ZMod 3) ^ (2 * k + 1)
            = 1 + (2 : ZMod 3) ^ (2 * k) * 2 := by rw [pow_succ]
        _ = 1 + ((2 : ZMod 3) ^ 2) ^ k * 2 := by rw [pow_mul]
        _ = 1 + (1 : ZMod 3) ^ k * 2 := by rw [hsq]
        _ = 0 := by simp
    have hdvd : 3 ∣ 1 + p ^ e p := (ZMod.natCast_eq_zero_iff (1 + p ^ e p) 3).mp hzero
    exact (Nat.prime_three.dvd_iff_one_le_factorization (by omega)).mp hdvd
  have hsum :
      (∏ p ∈ P, (1 + p ^ e p)).factorization 3 =
        ∑ p ∈ P, (1 + p ^ e p).factorization 3 := by
    rw [Nat.factorization_prod hnz, Finsupp.finsetSum_apply]
  rw [hsum]
  calc
    D.card = ∑ p ∈ D, 1 := by
      rw [Finset.sum_const_nat (fun _ _ => rfl), Nat.mul_comm, Nat.one_mul]
    _ ≤ ∑ p ∈ D, (1 + p ^ e p).factorization 3 := Finset.sum_le_sum hone
    _ ≤ ∑ p ∈ P, (1 + p ^ e p).factorization 3 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ P)
        (fun _ _ _ => Nat.zero_le _)
