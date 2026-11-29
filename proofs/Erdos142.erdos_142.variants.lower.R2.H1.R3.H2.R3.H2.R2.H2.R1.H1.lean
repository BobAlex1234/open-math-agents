import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R2_H2_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R3.H2.R3.H2.R2.H2.R1.H1
-- Credit: @BobAlex1234

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R2_H2_R1.H1 := by
  intro m hm x hx
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hposm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hlog : 0 < Real.log (m : ℝ) := Real.log_pos hm1
  have hbase : (0 : ℝ) < (m : ℝ) + 3 := by linarith
  have hlog3 : 0 < Real.log ((m : ℝ) + 3) := Real.log_pos (by linarith)
  have hsqnat : (m : ℝ) + 3 ≤ (m : ℝ) ^ 2 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  have hlogle : Real.log ((m : ℝ) + 3) ≤ 2 * Real.log (m : ℝ) := by
    rw [← Real.log_pow hposm 2]
    exact Real.log_le_log hbase hsqnat
  have hlognn : 0 ≤ Real.log ((m : ℝ) + 3) := Real.log_nonneg (by linarith)
  have hsq : Real.log ((m : ℝ) + 3) ^ 2 ≤ (2 * Real.log (m : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hlognn hlogle 2
  have hfour : (2 * Real.log (m : ℝ)) ^ 2 = 4 * Real.log (m : ℝ) ^ 2 := by ring
  have hden : 0 < (m : ℝ) * Real.log (m : ℝ) ^ 2 := by positivity
  have hden3 : 0 < (m : ℝ) * Real.log ((m : ℝ) + 3) ^ 2 := by positivity
  rw [div_le_div_iff₀ hden hden3]
  nlinarith [hsq, hfour, mul_nonneg hx hposm.le]

