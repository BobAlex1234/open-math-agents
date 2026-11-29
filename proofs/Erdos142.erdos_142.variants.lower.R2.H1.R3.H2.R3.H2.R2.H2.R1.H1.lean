import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R2_H2_R1
import Mathlib


theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R2_H2_R1.H1 := by
  intro m hm x hx
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : (1 : ℕ) < m)
  have hlog : 0 < Real.log (m : ℝ) := Real.log_pos hm1
  have h3pos : (0 : ℝ) < (m : ℝ) + 3 := by
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : (0 : ℕ) < m)
    linarith
  have hlog3 : 0 < Real.log ((m : ℝ) + 3) := Real.log_pos (by linarith)
  have hden1 : 0 < (m : ℝ) * Real.log (m : ℝ) ^ 2 := by positivity
  have hden2 : 0 < (m : ℝ) * Real.log ((m : ℝ) + 3) ^ 2 := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  have hle : Real.log ((m : ℝ) + 3) ≤ 2 * Real.log (m : ℝ) := by
    have hsum : (m : ℝ) + 3 ≤ 2 * (m : ℝ) := by linarith
    have hlogle : Real.log ((m : ℝ) + 3) ≤ Real.log (2 * (m : ℝ)) :=
      Real.log_le_log h3pos hsum
    have hsplit : Real.log (2 * (m : ℝ)) = Real.log 2 + Real.log (m : ℝ) :=
      Real.log_mul (by norm_num) (by exact_mod_cast (by omega : m ≠ 0))
    have h2 : Real.log 2 ≤ Real.log (m : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : (2 : ℕ) ≤ m))
    linarith
  have hsq : Real.log ((m : ℝ) + 3) ^ 2 ≤ (2 * Real.log (m : ℝ)) ^ 2 :=
    pow_le_pow_left (le_of_lt hlog3) hle 2
  have hsq' : Real.log ((m : ℝ) + 3) ^ 2 ≤ 4 * Real.log (m : ℝ) ^ 2 := by
    have hfour : (2 * Real.log (m : ℝ)) ^ 2 = 4 * Real.log (m : ℝ) ^ 2 := by ring
    linarith
  calc
    x * ((m : ℝ) * Real.log ((m : ℝ) + 3) ^ 2)
        = x * (m : ℝ) * Real.log ((m : ℝ) + 3) ^ 2 := by ring
    _ ≤ x * (m : ℝ) * (4 * Real.log (m : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hsq' (by positivity)
    _ = (m : ℝ) * Real.log (m : ℝ) ^ 2 * (4 * x) := by ring

