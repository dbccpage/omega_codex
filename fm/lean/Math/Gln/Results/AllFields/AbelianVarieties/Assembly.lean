import Gln.Results.AllFields.AbelianVarieties.Steps
import Gln.Results.AllFields.AbelianVarieties.DualsAndChangeOfBasis
import Gln.Results.Clauses.AbelianVarieties.AbstractNumberField.Main
import Gln.Results.Clauses.EtaleCohomology.Automorphy.WeilConjectures
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.GroupLaws

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Topology AlgebraicGeometry CategoryTheory ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.AbelGeometry
open MainClauses.AbelianCuspForms (AbelianVariety Pair Rep Constituent GaloisGroup IsInertiaAt CitedAbelianVarietyFacts CorrespondenceAllNumberFields)
open AutomorphicRepresentation (Fam)
open Model (Isobaric Matching)
open AbelianModularity (IsTate)
open _root_.MainClauses.ArithmeticGeometry.Field (Factors IsGaloisSide inputs st_galois st_factors exists_model)

namespace RepresentationIsomorphism
variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec} (L : LocalCorrespondence.IsLocalLanglandsData a ε rec) {F : Type} [Field F] [NumberField F]

section
variable {ℓ r m : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ} {w : ℤ} {ψ ψ' : Fam F r} {D : Factors F} {ρ : GaloisGroup F →* GL (Fin r) (PadicAlgCl ℓ)}

include L in
theorem matching (s : IsGaloisSide rec w ψ D m ι ρ) : Isobaric rec ψ .univ ∧ Matching ι ρ ψ := by
  obtain ⟨k, _, ⟨σ⟩⟩ := exists_model F inputs
  obtain ⟨θ, t⟩ := (st_galois F k σ).2.2.2.1
  obtain ⟨B, q⟩ := s.models k σ θ t
  have i := ((Field.forms inputs L σ).isobaric r ψ).2.1.2 ⟨B, q.has⟩
  exact ⟨i, (s.matching ψ i).2 ((((Field.forms inputs L σ).unique r ψ B q.has).2.1 ψ).1 q.has)⟩

include L in
theorem side_iso (s : IsGaloisSide rec w ψ D m ι ρ) (i : ψ.Iso ψ') (l : Field.IsLFunction ε rec w ψ D m) : IsGaloisSide rec w ψ' D m ι ρ := by
  obtain ⟨k, _, ⟨σ⟩⟩ := exists_model F inputs
  obtain ⟨θ, t⟩ := (st_galois F k σ).2.2.2.1
  obtain ⟨c⟩ := Etale.nonempty_equiv k
  obtain ⟨B, q⟩ := s.models k σ θ t
  obtain ⟨C, η, Λ, d⟩ := l.completed
  exact (Field.core inputs st_galois st_factors L t c ((((Field.forms inputs L σ).unique r ψ B q.has).2.1 ψ').2 i) ((Field.geometric_iff st_galois t c).1 s.geometric.1)
    q.compatible q.factors ⟨C, η, Λ, ((((st_factors F k σ).2 D w).1 ((s.factors D).2 rfl).1.symm).2.2 _ C η Λ).2 d⟩).2

include L in
theorem along (s : IsGaloisSide rec w ψ D m ι ρ) (ss : IsSemisimple ρ) {k : CharactersWithLocalConditions.Fld} [NumberField k] {σ : k ≃+* F} {θ} (t : Field.IsChart σ θ) :
    ∃ B, Model.Has σ ψ B ∧ Model.CompatibleAlong ι σ (ρ.comp θ.toMonoidHom) ψ B := by
  obtain ⟨c⟩ := Etale.nonempty_equiv k
  obtain ⟨B, q⟩ := s.models k σ θ t
  have x := (((inputs.adic.2 a ε rec L F ℓ r ι).models k σ).2.2 _ ρ ψ B (((st_galois F k σ).2.2.2.2 θ t).1 c) q.has).2.2.2 s.geometric.1 ss (matching L s).2 c
  rw [show (ρ.comp (c.autCongr.symm.trans θ).toMonoidHom).comp c.autCongr.toMonoidHom = ρ.comp θ.toMonoidHom from
    MonoidHom.ext fun g => congrArg (fun x => ρ (θ x)) (c.autCongr.symm_apply_apply g)] at x
  exact ⟨B, q.has, x⟩

theorem cohomology (c : St_comparison) {A : AbelianVariety F} (x : IsTate A ρ) : IsCohomology A.X.hom 1 (dual ρ) := by
  obtain ⟨T, rfl, x⟩ := x
  obtain ⟨b, h, -⟩ := c F ℓ
  refine ⟨b A T, fun g => ?_⟩
  refine .trans ?_ (congrArg (fun M => Matrix.map M (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))) (h A T g)).symm
  rw [DualFunctionalEquation.dual_val_eq, x]
  rfl

include L in
theorem inertia (l : St_local) (s : IsGaloisSide rec w ψ D m ι (dual ρ)) (v : MainClauses.AbelianCuspForms.Place F) (h : (ℓ : 𝓞 F) ∉ v.asIdeal) :
    ((ψ.fin v).Unr ↔ ∀ σ, IsInertiaAt v σ → ρ σ = 1) ∧ ((ψ.fin v).N = 0 ↔ ∀ᶠ σ in 𝓝 1, IsInertiaAt v σ → ρ σ = 1) := by
  have x := (l a ε rec L F ℓ r m ι w ψ D _ s v).1 h
  simp only [dual_eq_one] at x
  exact x
end

variable (F)

include L in
theorem modularity (pub : CitedAbelianVarietyFacts) (c : St_comparison) (p : St_projective) (l : St_local) (r : St_reduction) : Modularity ε rec F := fun A => by
  obtain ⟨g, ψ₀, D₀, M⟩ := (Field.abelianVarieties.1.2.2 a ε rec L F).1 A
  obtain ⟨g', sm, dim, -⟩ := MainClauses.AbelianCuspForms.dimension F A
  obtain rfl : g = g' := by exact_mod_cast M.dimension.symm.trans dim
  obtain ⟨var, model⟩ := p F A g sm
  obtain ⟨b, P, W, all⟩ := (Field.result.2.2 a ε rec L F).2.2.2.1 _ _ g var
  obtain ⟨ι₀⟩ := Etale.nonempty_ringEquiv 2
  obtain ⟨ρ₀, x₀⟩ := (M.tate 2).1
  have one := all 1
  rw [← (W.independent 2 1 _ _ (cohomology c x₀)).1] at one
  obtain ⟨ψ, D, m, lf⟩ := one
  have side (ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) {H} (h : IsCohomology A.X.hom 1 H) : IsGaloisSide rec 1 ψ D m ι H := lf.galois ℓ ι H h
  have s := side 2 ι₀ (cohomology c x₀)
  have s₀ := (M.galois 2 ι₀ ρ₀ x₀).2.2.1 _ ((M.galois 2 ι₀ ρ₀ x₀).2.2.2 pub)
  obtain rfl : D = D₀ := (s₀.factors D).1 ((s.factors D).2 rfl)
  obtain rfl : m = 0 := s.pole.1 odd_one
  have iso := (s₀.matching ψ (matching L s).1).1 (matching L s).2
  have red : Reduction A ψ := fun v => by
    obtain ⟨ℓ, prime, away⟩ := Etale.exists_away v
    have := Fact.mk prime
    obtain ⟨ι⟩ := Etale.nonempty_ringEquiv ℓ
    obtain ⟨ρ, x⟩ := (M.tate ℓ).1
    have y := inertia L l (side ℓ ι (cohomology c x)) v away
    have z := r F A ℓ _ ρ x v away
    exact ⟨z.1.trans y.1.symm, z.2.trans y.2.symm⟩
  refine ⟨g, ψ, D, ⟨M.dimension, ⟨lf.main, M.main.hodge, M.main.gamma, M.main.euler⟩, M.hodge, M.equation, M.tate, fun ℓ _ ι ρ x =>
      ⟨(matching L (side ℓ ι (cohomology c x))).2, (M.galois ℓ ι ρ x).2.1, fun R y => side_iso L ((M.galois ℓ ι ρ x).2.2.1 R y) iso M.main.main, (M.galois ℓ ι ρ x).2.2.2⟩⟩,
    var, fun ℓ _ ρ x => ⟨cohomology c x, (Etale.nonempty_ringEquiv ℓ).elim fun ι => (M.galois ℓ ι ρ x).2.2.2 pub⟩, ⟨_, lf⟩, red,
    fun v => ⟨model v, fun h => (red v).1.2 (lf.satake v h).1⟩, fun ℓ _ H k _ σ θ h t => ⟨fun ι => ?_, fun v => ?_⟩⟩
  · obtain ⟨ρ, x⟩ := (M.tate ℓ).1
    exact along L (side ℓ ι h) ((isomorphic h (cohomology c x)).semisimple ((M.galois ℓ ι ρ x).2.2.2 pub).2.2) t
  · obtain ⟨ι⟩ := Etale.nonempty_ringEquiv ℓ
    rw [propext (red v).1]
    exact (l a ε rec L F ℓ _ _ ι _ ψ D H (side ℓ ι h) v).2 k σ θ t

variable {F} in
include L in
theorem exists_tate (A : AbelianVariety F) (ℓ : ℕ) [Fact ℓ.Prime] : ∃ (r : ℕ) (ρ : GaloisGroup F →* GL (Fin r) (PadicAlgCl ℓ)), IsTate A ρ := by
  obtain ⟨g, ψ, D, M⟩ := (Field.abelianVarieties.1.2.2 a ε rec L F).1 A
  exact ⟨_, (M.tate ℓ).1⟩

include L in
theorem pairs (c : St_comparison) (l : St_local) (r : St_reduction) (t : St_parts) : Pairs ε rec F := fun P n ψ ⟨_, D, _, all⟩ => by
  refine ⟨fun v => ?_, fun ℓ _ lam d m _ s H x h => ?_⟩
  · obtain ⟨ℓ, prime, away⟩ := Etale.exists_away v
    have := Fact.mk prime
    obtain ⟨_, ρ, x⟩ := exists_tate L P.A ℓ
    have each (ι : PadicAlgCl ℓ ≃+* ℂ) (n' d') (s : Rep F ℓ n') (y : Constituent P.A (fun e => ι.symm (P.φ e)) d' s) :
        ((ψ.fin v).Unr ↔ ∀ σ, IsInertiaAt v σ → s σ = 1) ∧ ((ψ.fin v).N = 0 ↔ ∀ᶠ σ in 𝓝 1, IsInertiaAt v σ → s σ = 1) := by
      obtain ⟨d, -, u, z⟩ := all ℓ ι
      obtain ⟨rfl, rfl⟩ := u n' d' s y
      exact inertia L l (z s y) v away
    obtain ⟨ι₀⟩ := Etale.nonempty_ringEquiv ℓ
    obtain ⟨d₀, ⟨s₀, y₀⟩, -⟩ := all ℓ ι₀
    have down := ((t F ℓ _ ρ).1 P.A _ _ _ s₀ x y₀).2
    obtain ⟨N, ι, d, n', s, y, up⟩ := (t F ℓ _ ρ).2 P x
    have z := r F P.A ℓ _ ρ x v away
    exact ⟨z.1.trans ⟨fun h => (each ι₀ _ _ s₀ y₀).1.2 fun σ i => down σ (h σ i), fun h σ i => up σ fun j => (each _ _ _ _ (y j)).1.1 h σ i⟩,
      z.2.trans ⟨fun h => (each ι₀ _ _ s₀ y₀).2.2 (h.mono fun σ q i => down σ (q i)),
        fun h => (eventually_all.2 fun j => (each _ _ _ _ (y j)).2.1 h).mono fun σ q i => up σ fun j => q j i⟩⟩
  · obtain ⟨_, ρ, y⟩ := exists_tate L P.A ℓ
    exact (isomorphic h (cohomology c y)).subquotient ((t F ℓ _ ρ).1 P.A lam d m s y x).1

include L in
theorem fontaineMazur (one : CorrespondenceAllNumberFields) (c : St_comparison) (p : St_projective) (t : St_parts) (w : St_weights) : FontaineMazur F := fun ℓ n _ ι ρ irr => by
  tfae_have 1 → 2 := fun h => by
    let s : Rep F ℓ n := ⟨dual ρ, continuous_dual h.1.continuous⟩
    have e : dual s.toMonoidHom = ρ := Dict.dual_dual ρ
    obtain ⟨P, d, y⟩ := (((Field.abelianVarieties.1.2.2 a ε rec L F).2.2.2 one).2.2 ℓ n ι s (irreducible_dual irr)).2 (by rw [e]; exact h)
    obtain ⟨_, τ, x⟩ := exists_tate L P.A ℓ
    have z := ((t F ℓ _ τ).1 P.A _ d n s x y).1
    rw [e] at z
    exact ⟨P.A, _, _, P.simple, cohomology c x, z⟩
  tfae_have 2 → 3 := fun ⟨A, r, H, _, h⟩ => by
    obtain ⟨g, sm, -⟩ := MainClauses.AbelianCuspForms.dimension F A
    exact ⟨_, _, g, r, H, (p F A g sm).1, h⟩
  tfae_have 3 → 1 := fun ⟨X, f, d, r, H, v, h, s⟩ => by
    obtain ⟨x, y⟩ := ((Field.result.2.2 a ε rec L F).2.2.2.2.1 X f d v ℓ 1 r H 0 h).2 H (fun g => by rw [tateCharacter, neg_zero, zpow_zero, one_smul]) n ρ s
    exact ⟨x, y ι, w F X f d ℓ r n H ρ v h irr s⟩
  tfae_finish

end RepresentationIsomorphism

theorem over_of (pub : CitedAbelianVarietyFacts) (one : CorrespondenceAllNumberFields) (c : St_comparison) (p : St_projective) (l : St_local) (r : St_reduction) (t : St_parts) (w : St_weights)
    (f : St_forms) : Result := fun a ε rec L F _ _ =>
  ⟨c F, RepresentationIsomorphism.modularity L F pub c p l r, RepresentationIsomorphism.pairs L F c l r t, RepresentationIsomorphism.fontaineMazur L F one c p t w, f a ε rec L F⟩

end MainClauses.ArithmeticGeometry.AbelGeometry
