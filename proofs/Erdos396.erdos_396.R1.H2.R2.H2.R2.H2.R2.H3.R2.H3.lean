import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R2
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R2.H3.R2.H3
-- Credit: @BobAlex1234

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R2.H3 := by
  intro n p L hp hn hdivL j hj
  have hmem := Finset.mem_Icc.mp hj
  have hdiv : p ^ j ∣ n + 1 := dvd_trans (Nat.pow_dvd_pow p hmem.2) hdivL
  have hq0 : 0 < p ^ j := Nat.pow_pos (Nat.Prime.pos hp)
  set qv := (n + 1) / p ^ j
  have hmul : n + 1 = p ^ j * qv := (Nat.mul_div_cancel' hdiv).symm
  have hq1 : 1 ≤ qv := by
    have : p ^ j ≤ n + 1 := Nat.le_of_dvd (by omega) hdiv
    have : 0 < qv := Nat.div_pos this hq0
    omega
  have hpow1 : 1 ≤ p ^ j := Nat.succ_le_of_lt hq0
  have hnrep : n = (p ^ j - 1) + p ^ j * (qv - 1) := by
    have hsum : n + 1 = (p ^ j - 1) + p ^ j * (qv - 1) + 1 := by
      calc
        n + 1 = p ^ j * qv := hmul
        _ = p ^ j * (qv - 1 + 1) := by rw [Nat.sub_add_cancel hq1]
        _ = p ^ j * (qv - 1) + p ^ j := by rw [Nat.mul_add, Nat.mul_one]
        _ = p ^ j * (qv - 1) + ((p ^ j - 1) + 1) := by rw [Nat.sub_add_cancel hpow1]
        _ = (p ^ j - 1) + p ^ j * (qv - 1) + 1 := by
          rw [Nat.add_assoc, Nat.add_comm (p ^ j * (qv - 1)) (p ^ j - 1)]
    exact Nat.add_right_cancel hsum
  have hlt : p ^ j - 1 < p ^ j := by omega
  have hmod : n % p ^ j = p ^ j - 1 := by
    rw [hnrep, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  rw [hmod]
  have h2 : 2 ≤ p ^ j := by
    have hp2 : 2 ≤ p := Nat.Prime.two_le hp
    have hj1 : 1 ≤ j := hmem.1
    have hmulp : p ^ (j - 1) * p = p ^ j := by
      rw [← Nat.sub_add_cancel hj1, Nat.pow_succ]
    have hone : 1 ≤ p ^ (j - 1) := Nat.succ_le_of_lt (Nat.pow_pos (Nat.Prime.pos hp))
    have hpj : p ≤ p ^ j := by
      have h := Nat.mul_le_mul_right p hone
      simpa [Nat.one_mul, hmulp] using h
    exact le_trans hp2 hpj
  have hsum : p ^ j + 2 ≤ 2 * (p ^ j - 1) + 2 := by
    have hid : 2 * (p ^ j - 1) + 2 = 2 * p ^ j := by
      have hback : (p ^ j - 1) + 1 = p ^ j := Nat.sub_add_cancel hpow1
      calc
        2 * (p ^ j - 1) + 2 = 2 * (p ^ j - 1) + 2 * 1 := by rw [Nat.mul_one]
        _ = 2 * ((p ^ j - 1) + 1) := by rw [← Nat.mul_add]
        _ = 2 * p ^ j := by rw [hback]
    have hle : p ^ j + 2 ≤ 2 * p ^ j := by
      rw [Nat.two_mul]
      exact Nat.add_le_add_left h2 (p ^ j)
    simpa [hid] using hle
  exact Nat.le_of_add_le_add_right hsum
-- recheck
