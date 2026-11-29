import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R3.H2 := by
  intro p x hp hx
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hlogpos : 0 < Real.log (p : ℝ) :=
    (Real.log_pos_iff hp0.le).mpr (by exact_mod_cast (show 1 < p by omega))
  have hone : (1 : ℝ) ≤ Real.log (p : ℝ) := by
    rw [Real.le_log_iff_exp_le hp0]
    exact Real.exp_one_lt_three.le.trans hp3
  have hpow : Real.log (p : ℝ) ^ (1 + (1 : ℝ)) ≤ Real.log (p : ℝ) ^ (3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hone (by norm_num)
  have hx' : x ≤ (p : ℝ) / Real.log (p : ℝ) ^ (3 : ℝ) := by
    have hx1 : x ≤ (1 / Real.log (p : ℝ) ^ (3 : ℝ)) * (p : ℝ) := by
      rwa [div_le_iff₀ hp0] at hx
    rw [mul_comm, mul_one_div] at hx1
    exact hx1
  have hdiv : (p : ℝ) / Real.log (p : ℝ) ^ (3 : ℝ) ≤
      (p : ℝ) / Real.log (p : ℝ) ^ (1 + (1 : ℝ)) := by
    calc
      (p : ℝ) / Real.log (p : ℝ) ^ (3 : ℝ)
          = (p : ℝ) * (Real.log (p : ℝ) ^ (3 : ℝ))⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ (p : ℝ) * (Real.log (p : ℝ) ^ (1 + (1 : ℝ)))⁻¹ := by
          exact mul_le_mul_of_nonneg_left
            (inv_le_inv_of_le (Real.rpow_pos_of_pos hlogpos _) hpow) hp0.le
      _ = (p : ℝ) / Real.log (p : ℝ) ^ (1 + (1 : ℝ)) := by rw [div_eq_mul_inv]
  exact hx'.trans hdiv
