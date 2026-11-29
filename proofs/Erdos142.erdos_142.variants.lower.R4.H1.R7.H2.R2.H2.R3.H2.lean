import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R3.H2 := by
  intro p x hp hx
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hlog1 : (1 : ℝ) < Real.log (p : ℝ) := by
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have h3 : (1 : ℝ) < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 3)]
      exact Real.exp_one_lt_three
    exact lt_of_lt_of_le h3 (Real.log_le_log (by norm_num) hp3)
  have hlog0 : (0 : ℝ) < Real.log (p : ℝ) := lt_trans (by norm_num) hlog1
  have hx' : x * Real.log (p : ℝ) ^ (3 : ℝ) ≤ (p : ℝ) := by
    rw [div_le_div_iff₀ hp0 (Real.rpow_pos_of_pos hlog0 _), mul_one] at hx
    exact hx
  have hpow : Real.log (p : ℝ) ^ (1 + (1 : ℝ)) ≤ Real.log (p : ℝ) ^ (3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (le_of_lt hlog1) (by norm_num)
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog0 _)]
  by_cases hx0 : 0 ≤ x
  · exact le_trans (mul_le_mul_of_nonneg_left hpow hx0) hx'
  · have hneg : x * Real.log (p : ℝ) ^ (1 + (1 : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_lt (lt_of_not_ge hx0))
        (le_of_lt (Real.rpow_pos_of_pos hlog0 _))
    exact le_trans hneg hp0.le
