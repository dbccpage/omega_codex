import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.WeierstrassScheme

open Module LinearMap
open scoped Classical Matrix

noncomputable section
namespace DeRhamReciprocity.N
namespace LineCharacterSeparation
open EllipticTateModule.Cr (sp ps sp0 tr_pow IsSubquotientAction IsIrreducibleAlgebraRep sq_fin)

variable {L A N M M1 U U' : Type} [Field L] [Ring A] [Algebra L A] [AddCommGroup N] [Module L N] [AddCommGroup M]
  [Module L M] [AddCommGroup M1] [Module L M1] [AddCommGroup U] [Module L U] [AddCommGroup U'] [Module L U']
  [FiniteDimensional L N] [FiniteDimensional L M] [FiniteDimensional L M1] [FiniteDimensional L U]
  [FiniteDimensional L U']

theorem irreducible_of_finrank_eq_one (μ1 : A →ₐ[L] End L M1) (h1 : finrank L M1 = 1) : IsIrreducibleAlgebraRep μ1 := fun V _ => by
  by_cases hV : V = ⊥
  · exact Or.inl hV
  · refine Or.inr (Submodule.eq_top_of_finrank_eq ?_)
    have := Submodule.finrank_le V
    have : finrank L V ≠ 0 := fun e => hV (Submodule.finrank_eq_zero.1 e)
    omega

theorem sep_char (χ c : A →ₐ[L] L) (h : χ ≠ c) : ∃ t, c t = 0 ∧ χ t = 1 := by
  obtain ⟨u, hu⟩ : ∃ u, χ u ≠ c u := by
    by_contra hc
    push Not at hc
    exact h (AlgHom.ext hc)
  have hd : χ u - c u ≠ 0 := sub_ne_zero.2 hu
  refine ⟨(χ u - c u)⁻¹ • (u - algebraMap L A (c u)), ?_, ?_⟩
  · simp
  · simp [hd]

theorem core_char [IsAlgClosed L] [CharZero L] (α : A →ₐ[L] End L N) (β : A →ₐ[L] End L U)
    (β' : A →ₐ[L] End L U') (μ : A →ₐ[L] End L M) (μ1 : A →ₐ[L] End L M1) (χ c c' : A →ₐ[L] L)
    (h1 : finrank L M1 = 1) (hμ1 : ∀ a y, μ1 a y = χ a • y) {m : M} (hm : m ≠ 0) (hmu : ∀ a, μ a m = χ a • m)
    (hc : χ ≠ c) (hc' : χ ≠ c')
    (h : ∀ a, trace L _ (β a) + trace L _ (β' a) + trace L _ (μ a) = trace L _ (α a) + c a + c' a) : IsSubquotientAction α μ1 := by
  have : Nontrivial M1 := finrank_pos_iff.1 (show 0 < finrank L M1 by omega)
  obtain ⟨m1, hm1⟩ := exists_ne (0 : M1)
  obtain ⟨s, hs⟩ := Module.finite_def.1 (inferInstance : Module.Finite L N)
  refine sq_fin α (irreducible_of_finrank_eq_one μ1 h1) hm1 s fun a ha => by_contra fun h0 => ?_
  have a0 : α a = 0 := ext_on hs ha
  have χa : χ a ≠ 0 := fun e => h0 (by rw [hμ1, e, zero_smul])
  obtain ⟨t, c1, e1⟩ := sep_char χ c hc
  obtain ⟨t', c2, e2⟩ := sep_char χ c' hc'
  set x := (χ a)⁻¹ • (t' * t * a) with hxd
  have hx : α x = 0 := by simp [x, a0]
  have cx : c x = 0 := by simp [x, c1]
  have c'x : c' x = 0 := by simp [x, c2]
  have χx : χ x = 1 := by simp [x, e1, e2, χa]
  have e := UnitarySimilitudeShimura.D.SchurDensity.psum_eq (s := sp (β x) + sp (β' x) + sp (μ x)) (t := 0) (by simp [sp0]) (by simp) 1
    fun r hr => by
      have := h (x ^ r)
      simp only [map_pow, tr_pow _ hr] at this
      rw [← tr_pow (α _) hr] at this
      simpa [ps, hx, cx, c'x, zero_pow (show r ≠ 0 by omega)] using this
  have : (1 : L) ∈ sp (μ x) := by
    simp only [sp, Multiset.mem_filter, Polynomial.mem_roots (charpoly_monic _).ne_zero]
    exact ⟨(End.hasEigenvalue_iff_isRoot_charpoly _ _).1 (End.hasEigenvalue_of_hasEigenvector
      ⟨End.mem_eigenspace_iff.2 (by simp [hmu, χx]), hm⟩), one_ne_zero⟩
  simp only [add_eq_zero] at e
  rw [e.2] at this; simp at this

end LineCharacterSeparation
end DeRhamReciprocity.N
