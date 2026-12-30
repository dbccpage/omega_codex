import Gln.Results.Clauses.LFunctions.Poles.Steps
import Gln.Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.Uniqueness
import Gln.Reciprocity.LocalLanglands.Characters.HeckeTwists
import Gln.Reciprocity.FontaineMazur.Traces.Galois.Cyclotomic

set_option autoImplicit false

open NumberField IsDedekindDomain Filter Matrix Polynomial
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.LFunctionPoles
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob cf sat satI localComponentClass)

section
variable (F : Type) [Field F] (ℓ : ℕ) [Fact ℓ.Prime] (j : ℤ)

def tateHom : Gal(AlgebraicClosure F/F) →* PadicAlgCl ℓ where
  toFun := tateCharacter F ℓ j
  map_one' := by
    rw [tateCharacter, show (1 : Gal(AlgebraicClosure F/F)).toRingEquiv = 1 from rfl, map_one, Units.val_one, map_one, _root_.one_zpow]
  map_mul' a b := by
    rw [tateCharacter, tateCharacter, tateCharacter, show (a * b).toRingEquiv = a.toRingEquiv * b.toRingEquiv from rfl, map_mul,
      Units.val_mul, map_mul, mul_zpow]

theorem continuous_tateCharacter : Continuous (tateCharacter F ℓ j) := by
  have a : Continuous (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)) := by
    rw [IsScalarTower.algebraMap_eq ℤ_[ℓ] ℚ_[ℓ] (PadicAlgCl ℓ)]
    exact (continuous_algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).comp continuous_subtype_val
  exact (a.comp (Units.continuous_val.comp (cyclotomicCharacter.continuous ℓ F (AlgebraicClosure F)))).zpow₀ (-j)
    fun g => .inl ((Units.isUnit _).map (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ))).ne_zero
end

theorem cyclotomic_frobenius {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [CharZero Ω] [IsAlgClosed Ω] (ℓ : ℕ) [Fact ℓ.Prime]
    {𝔓 : Ideal (𝓞 Ω)} [𝔓.IsPrime] (away : (ℓ : 𝓞 Ω) ∉ 𝔓) (g : Gal(Ω/F)) {m : ℕ} (acts : ∀ x : 𝓞 Ω, g • x - x ^ m ∈ 𝔓) :
    (cyclotomicCharacter Ω ℓ g.toRingEquiv : ℤ_[ℓ]) = m := by
  rw [← FontaineMazurTheory.Traces.Galois.normCharacter_eq (ℓ := ℓ) (σ := (g.restrictScalars ℚ)⁻¹) (m := m) away (by rw [inv_inv]; exact acts)]
  refine congrArg (fun u : ℤ_[ℓ]ˣ => (u : ℤ_[ℓ])) ?_
  rw [map_inv, MonoidHom.inv_apply, inv_inv]
  rfl

theorem tateCharacter_frobenius (F : Type) [Field F] [NumberField F] (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (j : ℤ) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal →
      ∀ g : Gal(AlgebraicClosure F/F), (∀ x : 𝓞 (AlgebraicClosure F), g • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔓) →
        tateCharacter F ℓ j g⁻¹ = (Ideal.absNorm v.asIdeal : PadicAlgCl ℓ) ^ j := by
  have ne : Ideal.span {(ℓ : 𝓞 F)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.2 hℓ.out.ne_zero
  filter_upwards [(Ideal.finite_factors ne).eventually_cofinite_notMem] with v good 𝔓 max lies g acts
  have away : (ℓ : 𝓞 (AlgebraicClosure F)) ∉ 𝔓 := fun mem => good (Ideal.dvd_span_singleton.2 (by
    rw [Ideal.mem_of_liesOver 𝔓, map_natCast]; exact mem))
  refine (map_inv (tateHom F ℓ j) g).trans ?_
  show (tateCharacter F ℓ j g)⁻¹ = _
  rw [tateCharacter, cyclotomic_frobenius ℓ away g acts, map_natCast, _root_.zpow_neg, inv_inv]

theorem map_trace {E L : Type} [Field E] [Field L] [IsAlgClosed L] (σ : E →+* L) {n : ℕ} (A : Matrix (Fin n) (Fin n) E) :
    σ A.trace = (A.charpoly.map σ).roots.sum := by
  rw [AddMonoidHom.map_trace, trace_eq_sum_roots_charpoly, charpoly_map]

theorem roots_scalar {E L : Type} [Field E] [Field L] (σ : E →+* L) (c : E) :
    ((c • (1 : Matrix (Fin 1) (Fin 1) E)).charpoly.map σ).roots = {σ c} := by
  rw [smul_one_eq_diagonal, charpoly_diagonal]
  simp

theorem rank_eq_one {G E : Type} [Group G] [Field E] {n : ℕ} {τ : G →* GL (Fin n) E} (irr : IsIrreducible τ) {χ : G → E}
    (h : ∀ g, (τ g).val = χ g • (1 : Matrix (Fin n) (Fin n) E)) : n = 1 := by
  have ne : (fun _ : Fin n => (1 : E)) ≠ 0 := fun e => one_ne_zero (congrFun e ⟨0, irr.1⟩)
  have top := (irr.2 (Submodule.span E {fun _ => 1}) fun g v m => by
    rw [h, smul_mulVec, one_mulVec]; exact Submodule.smul_mem _ _ m).resolve_left (mt Submodule.span_singleton_eq_bot.1 ne)
  have one := finrank_span_singleton (K := E) ne
  rw [top] at one
  simpa using one

variable {F : Fld} [NumberField F] {ℓ : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ}

theorem satake_eq_multiset {n : ℕ} {P : AutomorphicRepresentationsGL.Cusp F (Fin n)} {v : AutomorphicTensorProduct.Pl F} {α : Fin n → ℂ} (h : AutomorphicRepresentationsGL.HeckeM (P.loc v) α) : sat (P.loc v) = AutomorphicRepresentationsGL.ms α := by
  obtain ⟨β, b, e⟩ := Classical.epsilon_spec (p := fun t => ∃ α, AutomorphicRepresentationsGL.HeckeM (P.loc v) α ∧ t = AutomorphicRepresentationsGL.ms α) ⟨_, α, h, rfl⟩
  exact e.trans (RankinSelbergTheory.GammaVerticalStrips.ms_eq_of_heckeM b h)

set_option backward.isDefEq.respectTransparency false in
theorem sat_normPower (G : BaseChangeAndInduction.Glob) (z : ℂ) (v : AutomorphicTensorProduct.Pl F) :
    (((AutomorphicRepresentationsGL.Hecke.one F).cusp.twAbs z).loc v).Sph ∧ sat (((AutomorphicRepresentationsGL.Hecke.one F).cusp.twAbs z).loc v) = {(SymplecticTransfer.qv v : ℂ) ^ (-z)} := by
  have l : BaseChangeAndInduction.lch (AutomorphicRepresentationsGL.Hecke.one F) v = 1 := MonoidHom.ext fun y => (AutomorphicRepresentationsGL.Hecke.loc_apply (AutomorphicRepresentationsGL.Hecke.one F) v y).trans rfl
  have e (χ : AutomorphicRepresentationsGL.Hecke F) : localComponentClass χ.cusp v = BaseChangeAndInduction.ch (BaseChangeAndInduction.lch χ v) := BaseChangeAndInduction.CuspFormLocalComponents₂.loc_uniq _ v (χ.isLoc v)
  have c : (AutomorphicRepresentationsGL.Hecke.one F).cusp.twAbs z = (AutomorphicRepresentationsGL.Hecke.abs F z).cusp := (AutomorphicRepresentationsGL.Cusp.twAbs_eq _ z).trans (AutomorphicRepresentationsGL.Hecke.one_tw _)
  have k := BaseChangeAndInduction.CuspFormLocalComponents₂.localComponent_twAbs (AutomorphicRepresentationsGL.Hecke.one F).cusp v z
  rw [c, e, e, BaseChangeAndInduction.twist_charClass, l, mul_one] at k
  rw [c]
  exact LocalLanglandsTheory.Chars.sat_hecke G _ v (BaseChangeAndInduction.charClass_injective k)

theorem map_norm (j : ℤ) (v : AutomorphicTensorProduct.Pl F) : σ.toRingHom ((Ideal.absNorm v.asIdeal : PadicAlgCl ℓ) ^ j) = (SymplecticTransfer.qv v : ℂ) ^ (-(-j : ℂ)) := by
  rw [neg_neg, Complex.cpow_intCast, map_zpow₀, map_natCast, SymplecticTransfer.qv, Complex.ofReal_natCast]

theorem one_iff (G : BaseChangeAndInduction.Glob) (j : ℤ) {τ : Gal(AlgebraicClosure F/F) →* GL (Fin 1) (PadicAlgCl ℓ)} (cont : Continuous τ) {P : AutomorphicRepresentationsGL.Cusp F (Fin 1)}
    (h : ReciprocityAllWeights.GaloisAwayFromEll.Matches σ τ P) : (AutomorphicRepresentationsGL.Hecke.one F).cusp.twAbs (-j) = P ↔ ∀ g, (τ g).val = tateCharacter F ℓ j g • (1 : Matrix (Fin 1) (Fin 1) _) := by
  constructor
  · rintro rfl g
    have tr := ReciprocityAllWeights.GaloisAwayFromEll.eq_of_frobenius (f := fun g => (τ g).val.trace) (Units.continuous_val.comp cont).matrix_trace (continuous_tateCharacter F ℓ j) (by
      filter_upwards [h, tateCharacter_frobenius F ℓ j] with v ⟨α, a, e⟩ k 𝔓 max lies g acts
      refine σ.toRingHom.injective ?_
      rw [map_trace, e 𝔓 max lies g acts, k 𝔓 max lies g acts, ← satake_eq_multiset a, (sat_normPower G _ v).2, Multiset.sum_singleton, map_norm])
    ext a b
    rw [← congrFun tr g, Subsingleton.elim a 0, Subsingleton.elim b 0, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    exact (Matrix.trace_fin_one (τ g).val).symm
  · intro s
    refine ReciprocityAllWeights.GaloisAwayFromEll.form_unique one_pos ?_ h
    filter_upwards [tateCharacter_frobenius F ℓ j] with v k
    obtain ⟨α, a, e⟩ := BaseChangeAndInduction.UnitarityOfLifts.glob_sat G (cf ((AutomorphicRepresentationsGL.Hecke.one F).cusp.twAbs (-j)) one_pos) v (sat_normPower G _ v).1
    refine ⟨α, a, fun 𝔓 max lies g acts => ?_⟩
    rw [s, roots_scalar, k 𝔓 max lies g acts, map_norm]
    exact (sat_normPower G _ v).2.symm.trans e

theorem normPower_iff (G : BaseChangeAndInduction.Glob) (j : ℤ) (π : CF F) {τ : Gal(AlgebraicClosure F/F) →* GL (Fin π.rk) (PadicAlgCl ℓ)} (cont : Continuous τ)
    (irr : IsIrreducible τ) (h : ReciprocityAllWeights.GaloisAwayFromEll.Matches σ τ π.f) :
    normPower F (-j) = π ↔ ∀ g, (τ g).val = tateCharacter F ℓ j g • (1 : Matrix (Fin π.rk) (Fin π.rk) _) := by
  constructor
  · rintro rfl
    exact (one_iff G j cont h).1 rfl
  · intro s
    obtain ⟨⟨n, P⟩, pos⟩ := π
    obtain rfl : n = 1 := rank_eq_one irr s
    exact congrArg (cf · one_pos) ((one_iff G j cont h).2 s)

theorem s_tate : St_tate := by
  intro count K rec F _ ℓ _ σ r ρ A cont alg h j
  have : IsAlgClosure F CharactersWithLocalConditions.Qb := ⟨inferInstance, .tower_top (K := ℚ) F⟩
  have i := IsAlgClosure.equiv F CharactersWithLocalConditions.Qb (AlgebraicClosure F)
  have ex (π : CF F) : ∃ τ : Gal(AlgebraicClosure F/F) →* GL (Fin π.rk) (PadicAlgCl ℓ),
      π ∈ A → ReciprocityAllWeights.GaloisAwayFromEll.IsIrreducibleGeometric τ ∧ ReciprocityAllWeights.GaloisAwayFromEll.Matches σ τ π.f := by
    by_cases m : π ∈ A
    · exact ((rec.2 F i ℓ σ π.rk π.2).galois π.f (alg π m)).imp fun _ k _ => k
    · exact ⟨1, fun k => absurd k m⟩
  choose τ hτ using ex
  have irr (π) (m : π ∈ A) : IsIrreducible (τ π) := ⟨π.2, (hτ π m).1.irreducible⟩
  have tr := ReciprocityAllWeights.GaloisAwayFromEll.eq_of_frobenius (f := fun g => (ρ g).val.trace) (f' := fun g => (A.map fun π => (τ π g).val.trace).sum)
    (Units.continuous_val.comp cont).matrix_trace
    (continuous_multiset_sum A fun π m => (Units.continuous_val.comp (hτ π m).1.continuous).matrix_trace) (by
      filter_upwards [h, (eventually_all_finset A.toFinset).2 fun π m => (hτ π (Multiset.mem_toFinset.1 m)).2] with v e k 𝔓 max lies g acts
      refine σ.toRingHom.injective ?_
      rw [map_trace, e.2 𝔓 max lies g acts, map_multiset_sum, Multiset.map_map, satI, Multiset.sum_bind]
      refine congrArg Multiset.sum (Multiset.map_congr rfl fun π m => ?_)
      obtain ⟨α, a, e'⟩ := k π (Multiset.mem_toFinset.2 m)
      rw [Function.comp_apply, map_trace, e' 𝔓 max lies g acts, satake_eq_multiset a])
  have key := count _ _ r ρ (CF F) A CF.rk τ (tateHom F ℓ j) irr (congrFun tr)
  rw [Multiset.count_eq_card_filter_eq, Multiset.filter_congr fun π m => normPower_iff K.inn.glob j π (hτ π m).1.continuous (irr π m) (hτ π m).2]
  exact key

end MainClauses.ArithmeticGeometry.LFunctionPoles
