import Gln.PCurvature.GrothendieckKatz.StatementFields

namespace GrothendieckKatz.Induction

variable {K Ω : Type} [Field K] [Field Ω] {c : ℕ → K}

theorem zeroModP_ringHom (σ : K →+* Ω) (h : ZeroModP c) : ZeroModP fun p => σ (c p) := by
  obtain ⟨R, p₀, hR, h⟩ := h
  refine ⟨R.map σ.toIntAlgHom, p₀, hR.map _, fun p hle hp => ?_⟩
  obtain ⟨r, hr, e⟩ := h p hle hp
  exact ⟨σ r, ⟨r, hr, rfl⟩, by simp [e]⟩

variable [IsAlgClosed K]

variable (K) in
theorem nonempty_algHom (S : Type) [CommRing S] [Nontrivial S] [Algebra K S]
    [Algebra.FiniteType K S] : Nonempty (S →ₐ[K] K) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S
  let _ := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing K (S ⧸ m)
  exact ⟨(IsAlgClosed.lift : (S ⧸ m) →ₐ[K] K).comp (Ideal.Quotient.mkₐ K m)⟩

theorem zeroModP_of_algebraMap [Algebra K Ω] (h : ZeroModP fun p => algebraMap K Ω (c p)) :
    ZeroModP c := by
  obtain ⟨_, p₀, ⟨s, rfl⟩, h⟩ := h
  obtain ⟨S, hS, hs⟩ : ∃ S : Subalgebra K Ω, S.FG ∧ ∀ z ∈ s, z ∈ S :=
    ⟨_, Subalgebra.fg_adjoin_finset s, fun _ hz => Algebra.subset_adjoin hz⟩
  have := S.fg_iff_finiteType.1 hS
  obtain ⟨φ⟩ := nonempty_algHom K S
  obtain ⟨R, hR, hφ⟩ : ∃ R : Subalgebra ℤ K, R.FG ∧ ∀ z : s, φ ⟨z.1, hs _ z.2⟩ ∈ R :=
    ⟨_, Subalgebra.fg_def.2 ⟨_, Set.finite_range fun z : s => φ ⟨z.1, hs _ z.2⟩, rfl⟩,
      fun z => Algebra.subset_adjoin ⟨z, rfl⟩⟩
  have hsub : Algebra.adjoin ℤ (s : Set Ω) ≤
      (R.comap (φ.restrictScalars ℤ)).map (S.val.restrictScalars ℤ) :=
    Algebra.adjoin_le fun z hz => ⟨⟨z, hs z hz⟩, hφ ⟨z, hz⟩, rfl⟩
  refine ⟨R, p₀, hR, fun p hle hp => ?_⟩
  obtain ⟨_, hmem, e⟩ := h p hle hp
  obtain ⟨r, hr, rfl⟩ := hsub hmem
  have e' : algebraMap K S (c p) = (p : S) * r := Subtype.ext e
  exact ⟨φ r, hr, by simpa using congrArg φ e'⟩

end GrothendieckKatz.Induction
