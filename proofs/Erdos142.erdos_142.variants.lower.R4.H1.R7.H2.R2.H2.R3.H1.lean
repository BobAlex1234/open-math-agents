import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R3.H1 := by
  intro C c A hC hc hA
  have hlog : Tendsto (fun p : ℕ => Real.log (p : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hLt : Tendsto (fun p : ℕ => Real.log (Real.log (p : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hpow : Tendsto (fun p : ℕ => Real.log (Real.log (p : ℝ)) ^ (A - 1)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hA)).comp hLt
  have hmul : Tendsto (fun p : ℕ => c * Real.log (Real.log (p : ℝ)) ^ (A - 1)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hc).mpr hpow
  filter_upwards [hLt.eventually_ge_atTop (max (Real.log C) 1), hmul.eventually_ge_atTop 4,
      hlog.eventually_ge_atTop (Real.exp 1), Filter.eventually_ge_atTop 3] with p hLge hmulge hlogge hp
  have hone : (1 : ℝ) < Real.exp 1 := by
    simpa [Real.exp_zero] using Real.exp_strictMono (by norm_num : (0 : ℝ) < 1)
  have hloggt : (1 : ℝ) < Real.log (p : ℝ) := lt_of_lt_of_le hone hlogge
  set L : ℝ := Real.log (Real.log (p : ℝ))
  have hL0 : 0 < L := (Real.log_pos_iff hloggt.le).mpr hloggt
  have hlogC : Real.log C ≤ L := le_trans (le_max_left _ _) hLge
  have hgap : 1 ≤ c * L ^ (A - 1) - 3 := by linarith
  have hsplit : L ^ A = L ^ (A - 1) * L := by
    have hAeq : (A - 1) + 1 = A := by ring
    rw [← hAeq, Real.rpow_add hL0, Real.rpow_one]
  have hprod : Real.log C ≤ c * L ^ A - 3 * L := by
    calc
      Real.log C ≤ L := hlogC
      _ = L * 1 := by ring
      _ ≤ L * (c * L ^ (A - 1) - 3) := mul_le_mul_of_nonneg_left hgap hL0.le
      _ = c * (L ^ (A - 1) * L) - 3 * L := by ring
      _ = c * L ^ A - 3 * L := by rw [← hsplit]
  have hCexp : C ≤ Real.exp (c * L ^ A - 3 * L) := (Real.log_le_iff_le_exp hC).mp hprod
  have hsub : Real.exp (c * L ^ A - 3 * L) = Real.exp (c * L ^ A) / Real.exp (3 * L) := by
    rw [Real.exp_sub]
  have hcancel : C * Real.exp (-c * L ^ A) ≤ Real.exp (-(3 * L)) := by
    calc
      C * Real.exp (-c * L ^ A) ≤
          Real.exp (c * L ^ A - 3 * L) * Real.exp (-c * L ^ A) :=
        mul_le_mul_of_nonneg_right hCexp (le_of_lt (Real.exp_pos _))
      _ = Real.exp (c * L ^ A) / Real.exp (3 * L) * Real.exp (-c * L ^ A) := by rw [hsub]
      _ = Real.exp (c * L ^ A) * Real.exp (-c * L ^ A) / Real.exp (3 * L) := by ring
      _ = Real.exp (c * L ^ A + -c * L ^ A) / Real.exp (3 * L) := by rw [← Real.exp_add]
      _ = Real.exp 0 / Real.exp (3 * L) := by ring_nf
      _ = Real.exp (-(3 * L)) := by rw [Real.exp_zero, one_div, Real.exp_neg]
  have hpow3 : Real.log (p : ℝ) ^ (3 : ℝ) = Real.exp (3 * L) := by
    rw [Real.rpow_def_of_pos hloggt]
    congr 1
    ring
  calc
    C * Real.exp (-c * L ^ A) ≤ Real.exp (-(3 * L)) := hcancel
    _ = 1 / Real.log (p : ℝ) ^ (3 : ℝ) := by rw [hpow3, Real.exp_neg, one_div]
