import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro S a q M hq
  set f : ℕ → ℕ := fun i => a + (i - 1) * q
  set I : Finset ℕ := Finset.Icc 1 M
  have him : (I.filter (fun i => f i ∈ S)).image f = I.image f ∩ S := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rcases Finset.mem_filter.mp hi with ⟨hiI, hiS⟩
      exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨i, hiI, rfl⟩, hiS⟩
    · intro hx
      rcases Finset.mem_inter.mp hx with ⟨hxI, hxS⟩
      rcases Finset.mem_image.mp hxI with ⟨i, hiI, rfl⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hiI, hxS⟩, rfl⟩
  have hinj : Set.InjOn f ((I.filter (fun i => f i ∈ S)) : Set ℕ) := by
    intro i hi j hj heq
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).1).1
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).1).1
    have hmul : (i - 1) * q = (j - 1) * q := Nat.add_left_cancel heq
    have hsub : i - 1 = j - 1 := Nat.eq_of_mul_eq_mul_right hq hmul
    calc
      i = (i - 1) + 1 := (Nat.sub_add_cancel hi1).symm
      _ = (j - 1) + 1 := by rw [hsub]
      _ = j := Nat.sub_add_cancel hj1
  have hcard := Finset.card_image_of_injOn hinj
  rw [← hcard, him]
