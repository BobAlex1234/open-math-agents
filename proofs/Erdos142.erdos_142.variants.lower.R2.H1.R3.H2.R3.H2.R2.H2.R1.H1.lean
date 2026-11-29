import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R2_H2_R1.H1 := by
  intro m hm x hx
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hlog : 0 < Real.log (m : ℝ) :=
    (Real.log_pos_iff hm0.le).mpr (by exact_mod_cast (show 1 < m by omega))
  have hlog3 : 0 < Real.log ((m : ℝ) + 3) :=
    (Real.log_pos_iff (by positivity : (0 : ℝ) < (m : ℝ) + 3)).mpr
      (by exact_mod_cast (show 1 < m + 3 by omega))
  have hsq : m + 3 ≤ m ^ 2 := by
    calc
      m + 3 ≤ m + m := by omega
      _ = 2 * m := by rw [Nat.two_mul]
      _ ≤ m * m := Nat.mul_le_mul_right _ (by omega : 2 ≤ m)
      _ = m ^ 2 := by rw [Nat.pow_two]
  have hlogle : Real.log ((m : ℝ) + 3) ≤ 2 * Real.log (m : ℝ) := by
    calc
      Real.log ((m : ℝ) + 3) ≤ Real.log ((m : ℝ) ^ 2) :=
        (Real.log_le_log_iff (by positivity) (by positivity)).mpr (by exact_mod_cast hsq)
      _ = 2 * Real.log (m : ℝ) := by rw [Real.log_pow]; simp
  have hden : Real.log ((m : ℝ) + 3) ^ 2 ≤ 4 * Real.log (m : ℝ) ^ 2 := by
    calc
      Real.log ((m : ℝ) + 3) ^ 2 ≤ (2 * Real.log (m : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hlog3) hlogle 2
      _ = 4 * Real.log (m : ℝ) ^ 2 := by ring
  rw [div_le_div_iff₀ (mul_pos hm0 (pow_pos hlog 2)) (mul_pos hm0 (pow_pos hlog3 2))]
  have h1 : (m : ℝ) * Real.log ((m : ℝ) + 3) ^ 2 ≤
      (m : ℝ) * (4 * Real.log (m : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left hden hm0.le
  have h2 : x * ((m : ℝ) * Real.log ((m : ℝ) + 3) ^ 2) ≤
      x * ((m : ℝ) * (4 * Real.log (m : ℝ) ^ 2)) :=
    mul_le_mul_of_nonneg_left h1 hx
  have h3 : x * ((m : ℝ) * (4 * Real.log (m : ℝ) ^ 2)) =
      (4 * x) * ((m : ℝ) * Real.log (m : ℝ) ^ 2) := by ring
  exact h2.trans (le_of_eq h3)
