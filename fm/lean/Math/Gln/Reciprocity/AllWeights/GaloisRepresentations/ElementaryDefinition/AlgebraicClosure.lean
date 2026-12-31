import Gln.Reciprocity.AllWeights.GaloisRepresentations.ElementaryDefinition.Basic

noncomputable section
open NumberField IsDedekindDomain Polynomial Matrix Filter Topology
namespace ReciprocityAllWeights.RankinSelbergTransfers
open GeneralLinearForms.RamanujanBridge GeneralLinearForms.AdelicTransferComparison

variable {F : Type} [Field F] [NumberField F]


variable (F) in
theorem isClosure : IsClosure (algebraMap F (AlgebraicClosure F)) :=
  { toIsRing := isRing (AlgebraicClosure F), toIsHom := ⟨map_one _, map_add _, map_mul _⟩, ne := one_ne_zero, inv := fun _ h => ⟨_, mul_inv_cancel₀ h⟩
    closed := fun c l => by
      obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (poly (c :: l)) fun h => by
        have e : C c + X * poly l = 1 := (poly_monic (c :: l)).degree_le_zero_iff_eq_one.1 h.le
        have := congrArg (coeff · ((poly l).natDegree + 1)) e
        simp [coeff_one, (poly_monic l).ne_zero] at this
      exact ⟨x, by simpa using (eval₂_poly (RingHom.id (AlgebraicClosure F)) x (c :: l)).symm.trans hx⟩
    algebraic := fun x => (integral_iff _ x).2 (Algebra.IsIntegral.isIntegral (R := F) x) }

theorem aut (g : Gal((AlgebraicClosure F)/F)) : Aut (algebraMap F (AlgebraicClosure F)) g := ⟨⟨map_one g, map_add g, map_mul g⟩, g.commutes⟩

theorem isOver {v : HeightOneSpectrum (𝓞 F)} {𝔓 : Ideal (𝓞 (AlgebraicClosure F))} (max : 𝔓.IsMaximal) (lies : 𝔓.LiesOver v.asIdeal) :
    Over (algebraMap F (AlgebraicClosure F)) (fun a => v.valuation F a < 1) fun x => ∃ y ∈ 𝔓, x = (y : (AlgebraicClosure F)) where
  integral := by rintro _ ⟨y, -, rfl⟩; exact (integral_whole _).2 y.2
  zero := ⟨0, zero_mem _, rfl⟩
  add := by rintro _ _ ⟨x, a, rfl⟩ ⟨y, b, rfl⟩; exact ⟨x + y, add_mem a b, rfl⟩
  mul := by rintro x _ h ⟨y, b, rfl⟩; exact ⟨⟨x, (integral_whole _).1 h⟩ * y, 𝔓.mul_mem_left _ b, rfl⟩
  ne := by
    rintro ⟨y, a, e⟩
    exact max.ne_top ((Ideal.eq_top_iff_one _).2 ((RingOfIntegers.ext e : (1 : 𝓞 (AlgebraicClosure F)) = y) ▸ a))
  max x h no := by
    obtain ⟨y, i, m, e⟩ := max.exists_inv (x := ⟨x, (integral_whole _).1 h⟩) fun k => no ⟨_, k, rfl⟩
    refine ⟨y, (integral_whole _).2 y.2, -i, neg_mem m, ?_⟩
    have : (y : (AlgebraicClosure F)) * x + i = 1 := congrArg RingOfIntegers.val e
    show (y : (AlgebraicClosure F)) * x + -1 = -(i : (AlgebraicClosure F))
    linear_combination this
  lies a h := by
    let b : 𝓞 F := ⟨a, (isIntegral_algHom_iff (algebraMap F (AlgebraicClosure F)).toIntAlgHom (algebraMap F (AlgebraicClosure F)).injective).1 ((integral_whole _).1 h)⟩
    refine (v.valuation_lt_one_iff_mem (K := F) b).trans ((Ideal.mem_of_liesOver 𝔓 _ b).trans ⟨fun k => ⟨_, k, rfl⟩, ?_⟩)
    rintro ⟨y, k, e⟩
    exact (RingOfIntegers.ext e : algebraMap (𝓞 F) (𝓞 (AlgebraicClosure F)) b = y) ▸ k

end ReciprocityAllWeights.RankinSelbergTransfers
