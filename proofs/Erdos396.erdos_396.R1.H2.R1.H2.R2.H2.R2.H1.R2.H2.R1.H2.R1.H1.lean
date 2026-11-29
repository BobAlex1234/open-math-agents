import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H2_R1_H2_R1.H1 := by
  intro m p j hp hj hle
  haveI : Fact p.Prime := ⟨hp⟩
  have hmod : m % p ^ j ≤ m := Nat.mod_le _ _
  have hpow : p ^ j ≤ 2 * m := hle.trans (Nat.mul_le_mul_left 2 hmod)
  have hlog : j ≤ Nat.log p (2 * m) :=
    Nat.le_log_of_pow_le (by have h := hp.two_le; omega) hpow
  let b := Nat.log p (2 * m) + 1
  have hb : Nat.log p (2 * m) < b := by omega
  have hk : m ≤ 2 * m := by omega
  have hval :=
    padicValNat.padicValNat_choose (p := p) (n := 2 * m) (k := m) (b := b) hk hb
  have hmem :
      j ∈ (Finset.Ico 1 b).filter
        (fun i => p ^ i ≤ m % p ^ i + (2 * m - m) % p ^ i) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj, by omega⟩, ?_⟩
    have hsub : 2 * m - m = m := by omega
    rw [hsub]
    simpa [two_mul] using hle
  have hpos : 0 < padicValNat p ((2 * m).choose m) := by
    rw [hval]
    exact Finset.card_pos.mpr ⟨j, hmem⟩
  rw [Nat.centralBinom_eq_two_mul_choose]
  exact padicValNat.dvd_of_one_le_padicValNat (by omega)

