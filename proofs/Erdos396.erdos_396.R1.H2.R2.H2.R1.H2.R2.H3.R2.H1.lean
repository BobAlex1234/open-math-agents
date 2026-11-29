import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R2
import Mathlib.Data.Nat.Basic

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R2.H3.R2.H1
-- Credit: @BobAlex1234
-- Dividing 2n by q overshoots twice the quotient of n by at most one.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R2.H1 := by
  intro n p j hp
  have hq : 0 < p ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.pow_succ]
      exact Nat.mul_pos ih hp
  set q := p ^ j
  have hmod : n % q < q := Nat.mod_lt n hq
  have h2 : 2 * (n % q) < 2 * q := Nat.mul_lt_mul_of_pos_left hmod (by decide : 0 < 2)
  have hsum : 2 * n = q * (2 * (n / q)) + 2 * (n % q) := by
    calc
      2 * n = 2 * (n / q * q + n % q) := by rw [Nat.div_add_mod n q]
      _ = 2 * (n / q * q) + 2 * (n % q) := Nat.mul_add _ _ _
      _ = 2 * (n / q) * q + 2 * (n % q) := by rw [Nat.mul_assoc]
      _ = q * (2 * (n / q)) + 2 * (n % q) := by rw [Nat.mul_comm (2 * (n / q)) q]
  have hdiv : (2 * n) / q = 2 * (n / q) + (2 * (n % q)) / q := by
    rw [hsum]
    exact Nat.mul_add_div hq (2 * (n / q)) (2 * (n % q))
  have hlt : (2 * (n % q)) / q < 2 := by
    rw [Nat.div_lt_iff_lt_mul hq]
    exact h2
  rw [hdiv, Nat.add_sub_cancel_left]
  exact Nat.le_of_lt_succ hlt
