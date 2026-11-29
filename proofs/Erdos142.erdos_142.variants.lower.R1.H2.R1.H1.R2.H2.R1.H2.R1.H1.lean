import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro S a q M hq
  let f : ℕ → ℕ := fun i => a + (i - 1) * q
  have hinj : Set.InjOn f (Finset.Icc 1 M) := by
    intro x hx y hy hxy
    have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx).1
    have hy1 : 1 ≤ y := (Finset.mem_Icc.mp hy).1
    have hpred : x - 1 = y - 1 :=
      Nat.mul_right_cancel hq (Nat.add_left_cancel hxy)
    calc
      x = (x - 1) + 1 := (Nat.sub_add_cancel hx1).symm
      _ = (y - 1) + 1 := by rw [hpred]
      _ = y := Nat.sub_add_cancel hy1
  have himage :
      ((Finset.Icc 1 M).filter (fun i => f i ∈ S)).image f =
        (Finset.Icc 1 M).image f ∩ S := by
    ext z
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro ⟨i, ⟨hi, hz⟩, rfl⟩
      exact ⟨⟨i, hi, rfl⟩, hz⟩
    · rintro ⟨⟨i, hi, rfl⟩, hz⟩
      exact ⟨i, ⟨hi, hz⟩, rfl⟩
  have hinjF : Set.InjOn f ((Finset.Icc 1 M).filter (fun i => f i ∈ S)) := by
    intro x hx y hy h
    exact hinj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 h
  rw [← Finset.card_image_of_injOn hinjF, himage]
