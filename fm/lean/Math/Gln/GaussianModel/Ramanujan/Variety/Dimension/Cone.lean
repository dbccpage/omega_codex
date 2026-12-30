import Gln.GaussianModel.Ramanujan.Variety.Dimension.ClosedPoints

noncomputable section
namespace RamanujanBound.Dim
open Function Algebra AddMonoidAlgebra Variety
variable {k K R G : Type} [Field k] [Field K] [Algebra k K] [Algebra.IsAlgebraic k K] [CommRing R] [Algebra k R] [AddCommGroup G] [AddGroup.FG G]
  [IsAddTorsionFree G]

theorem trdeg_of_monomials (φ : R →ₐ[k] K[G]) (inj : Injective φ) (S : Set G) (gen : ∀ g, ∃ l ∈ S, g + l ∈ S)
    (h : ∀ g ∈ S, ∃ c ≠ 0, ∃ r, φ r = single g c) : trdeg k R = trdeg k K[G] := by
  have : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.2 ‹_›
  have : UniqueSums G := (Module.finBasis ℤ G).equivFun.toAddEquiv.uniqueSums_iff.2 inferInstance
  have : IsDomain K[G] := NoZeroDivisors.to_isDomain _
  have := inj.isDomain
  algebraize [φ.toRingHom]
  have : FaithfulSMul R K[G] := (faithfulSMul_iff_algebraMap_injective ..).2 inj
  have key {g} (m : g ∈ S) (d : K) : IsAlgebraic R (single g d) := by
    obtain ⟨c, n, r, e⟩ := h g m
    convert (isAlgebraic_algebraMap (A := K[G]) r).mul
      (((Algebra.IsIntegral.isIntegral (R := k) (d / c)).algebraMap (B := K[G])).tower_top (A := R)).isAlgebraic
    simp [show algebraMap R K[G] r = _ from e, mul_div_cancel₀ _ n]
  have : Algebra.IsAlgebraic R K[G] := ⟨fun z => by
    induction z using AddMonoidAlgebra.induction_linear with
    | zero => exact isAlgebraic_zero
    | add _ _ a b => exact a.add b
    | single g c =>
      obtain ⟨l, a, b⟩ := gen g
      exact (key a 1).of_mul (by simp) (by simpa [add_comm] using key b c)⟩
  simpa [trdeg_eq_zero] using trdeg_add_eq k R (A := K[G])

theorem trdeg_torus : trdeg k K[G] = Module.finrank ℤ G := by
  have : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.2 ‹_›
  let b := (Module.finBasis ℤ G).repr
  let e := b.symm.toAddEquiv.toAddMonoidHom.comp (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ))
  have inj : Injective e := b.symm.injective.comp (Finsupp.mapRange_injective _ Nat.cast_zero Nat.cast_injective)
  rw [← trdeg_of_monomials (R := MvPolynomial _ K) (mapDomainAlgHom k K e) (mapDomain_injective inj) (.range e), ← trdeg_add_eq k K]
  · simp [trdeg_eq_zero]
  · refine fun g => ⟨_, ⟨(b (-g)).mapRange Int.toNat rfl, rfl⟩, (b g).mapRange Int.toNat rfl, b.injective ?_⟩
    ext; simp [e]; omega
  · rintro _ ⟨d, rfl⟩
    exact ⟨1, one_ne_zero, single d 1, mapDomain_single⟩

theorem td_quotient_closedPoint_eq_finrank {X : Variety k} [X.Projective] (x : X.Point) (h : IsMax x) : td k (X.A ⧸ x.ideal) = Module.finrank ℤ X.G := by
  obtain ⟨K, _, _, _, v, l, -⟩ := Point.exists_finite_coords x.ideal.one_notMem
  obtain rfl := h.eq_of_le l
  let φ : X.A →ₐ[k] K[X.G] := scale ((IsScalarTower.toAlgHom k K _).comp v.eval) ⟨fun g => single g 1, rfl, by simp⟩
  have e {g a} (m : a ∈ X.deg g) : φ a = single g (v.eval a) := by simp [φ, scale_apply _ _ m]
  have coeff (a g) : (φ a).coeff g = v.eval (X.O.proj g a) := by
    induction a using X.O.induction with
    | mem l a m => simp [e m, X.O.proj_eq_ite m, Finsupp.single_apply, apply_ite v.eval]
    | add a b c d => simp [c, d]
  have ker (a) : a ∈ v.pt.ideal ↔ φ a = 0 := by
    refine ⟨fun m => ?_, fun z => X.O.mem_of_proj_mem fun g => (v.mem_pt (X.O.proj_mem g a)).2 (by simp [← coeff, z])⟩
    ext g
    exact (coeff a g).trans (core_le (X.O.proj_mem_of_mem (S := v.pt.ideal) m g))
  rw [td, trdeg_of_monomials (Ideal.Quotient.liftₐ _ φ fun a => (ker a).1) _ v.pt.cone v.pt.exists_add_mem_cone, trdeg_torus, Cardinal.toNat_natCast]
  · exact fun g ⟨a, m, n⟩ => ⟨_, (v.mem_pt m).not.1 n, Ideal.Quotient.mk _ a, e m⟩
  · refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨a⟩ z
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((ker a).2 z)

end RamanujanBound.Dim
