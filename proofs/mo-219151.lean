import OMAStatements.S_mo_219151

-- Problem: When is an intersection of quadrics empty
-- Upstream: formal-conjectures statements/mo-219151.lean:0 (declaration OMA.S_mo_219151.main)
-- Credit: @BobAlex1234 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_219151.main := by
  intro n m q _hq
  let I : Ideal (MvPolynomial (Fin (n + 1)) ℂ) := Ideal.span (Set.range q)
  constructor
  · intro hno i
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) I]
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro x hx
    have hx0 : x = 0 := by
      by_contra hne
      apply hno
      refine ⟨x, hne, fun j => ?_⟩
      have hj := hx (q j) (Ideal.subset_span ⟨j, rfl⟩)
      simpa using hj
    simp [hx0]
  · intro hrad
    rintro ⟨x, hne, hxeq⟩
    have hker : I ≤ RingHom.ker (MvPolynomial.eval x) := by
      refine Ideal.span_le.mpr ?_
      rintro p ⟨j, rfl⟩
      exact hxeq j
    apply hne
    funext i
    rcases hrad i with ⟨k, hk⟩
    have hpow : MvPolynomial.eval x ((MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℂ) ^ k) = 0 :=
      hker hk
    rw [map_pow, MvPolynomial.eval_X] at hpow
    exact eq_zero_of_pow_eq_zero hpow
