import Gln.Results.Clauses.PadicHodgeTheory.HodgeNumbers.Steps

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties ReciprocityAllWeights.EtaleCohomologyOfVarieties.HomogeneousCoordinates

namespace MainClauses.ArithmeticGeometry.Hodge

attribute [local instance] MvPolynomial.gradedAlgebra

theorem exists_quotient_isPullback {X Y : Scheme.{0}} (e : X ⟶ Y) [IsClosedImmersion e] {A : CommRingCat.{0}} (k : Spec A ⟶ Y) :
    ∃ (C : CommRingCat.{0}) (φ : A ⟶ C) (j : Spec C ⟶ X), Function.Surjective φ.hom ∧ IsPullback j (Spec.map φ) e k := by
  obtain ⟨I, ε, hε⟩ := IsClosedImmersion.Spec_iff.mp (inferInstance : IsClosedImmersion (pullback.snd e k))
  refine ⟨.of (A ⧸ I), CommRingCat.ofHom (Ideal.Quotient.mk I), ε.inv ≫ pullback.fst e k, Ideal.Quotient.mk_surjective, ?_⟩
  refine (IsPullback.of_hasPullback e k).of_iso ε (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp
  · rw [hε]; simp
  · simp
  · simp

theorem s_charts : St_charts := by
  intro R _ X n e _ i
  obtain ⟨C, φ, j, surj, sq⟩ := exists_quotient_isPullback e (Proj.awayι _ (MvPolynomial.X i) (X_mem (R := R) i) one_pos)
  have one : φ.hom (ratio i i) = 1 := by rw [ratio_self, map_one]
  refine ⟨C, φ.hom.comp (const _), j, fun l => φ.hom (ratio i l), ?_, ?_, ⟨i, φ.hom, sq.w, ?_, fun l => ?_⟩, one, fun c => ?_,
    fun B g a ha unit => ?_⟩
  · exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq.flip inferInstance
  · rw [sq.w]
    exact chart_π i φ.hom
  · change IsUnit (φ.hom (ratio i i))
    rw [one]
    exact isUnit_one
  · change φ.hom (ratio i l) * φ.hom (ratio i i) = φ.hom (ratio i l)
    rw [one, mul_one]
  · obtain ⟨y, rfl⟩ := surj c
    obtain ⟨F, rfl⟩ := exists_eval₂_ratio i y
    exact ⟨F, (MvPolynomial.eval₂_comp_left φ.hom (const _) (ratio i) F).symm⟩
  · obtain ⟨ρ, hρ⟩ := exists_base ((g ≫ e) ≫ Space.π R n)
    have w := eq_chart ha hρ unit
    obtain ⟨ψ, hψ⟩ := Spec.map_surjective (sq.lift _ _ w)
    refine ⟨ψ, by rw [hψ, sq.lift_fst], fun l => ?_⟩
    have h := sq.lift_snd _ _ w
    rw [← hψ, ← Spec.map_comp] at h
    have h' : ψ.hom (φ.hom (ratio i l)) = _ := congrArg (fun f => f.hom (ratio i l)) (Spec.map_injective h)
    exact (congrArg (· * a i) h').trans (lift_ratio ρ unit l)

theorem exists_factor {X Y : Scheme.{0}} (e : X ⟶ Y) [IsClosedImmersion e] {K : Type} [Field K] (g : Spec (.of K) ⟶ Y)
    (h : g default ∈ Set.range e) : ∃ y, y ≫ e = g := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback x default hx
  haveI : Surjective (pullback.snd e g) := ⟨fun y => ⟨z, Subsingleton.elim _ _⟩⟩
  haveI : IsIso (pullback.snd e g) := isIso_of_isClosedImmersion_of_surjective _
  exact ⟨inv (pullback.snd e g) ≫ pullback.fst e g, by rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]⟩

theorem s_points : St_points := by
  intro R _ Y n e _ S form range K _ φ
  have zero : ∀ {g : Spec (.of K) ⟶ Space R n} {a : Fin (n + 1) → K}, HasCoords (B := .of K) g a →
      g ≫ Space.π R n = Spec.map (CommRingCat.ofHom φ) → (g default ∈ Set.range e ↔ ∀ F ∈ S, MvPolynomial.eval₂ φ a F = 0) := by
    intro g a ha base
    rw [range]
    refine forall₂_congr fun F hF => ?_
    obtain ⟨m, pos, hm⟩ := form F hF
    rw [ha.mem_basicOpen base hm pos, not_not]
    refine ⟨fun h => ?_, fun h => h ▸ Ideal.zero_mem _⟩
    by_contra ne
    exact (default : Spec (.of K)).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h (IsUnit.mk0 _ ne))
  have ne : ∀ {g : Spec (.of K) ⟶ Space R n} {a : Fin (n + 1) → K}, HasCoords (B := .of K) g a → a ≠ 0 := by
    intro g a ha h
    obtain ⟨i, hi⟩ := ha.unit
    exact hi.ne_zero (congrFun h i)
  have eq : cone e φ = {x | x ≠ 0 ∧ ∀ F ∈ S, MvPolynomial.eval₂ φ x F = 0} := by
    ext a
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨ne hx, (zero hx ((Category.assoc _ _ _).trans x.2)).mp ⟨x.1 default, (Scheme.Hom.comp_apply _ _ _).symm⟩⟩
    · rintro ⟨h0, h⟩
      obtain ⟨i, hi⟩ := Function.ne_iff.mp h0
      obtain ⟨g, hg, base⟩ := exists_of_coords (B := .of K) (a := a) (Spec.map (CommRingCat.ofHom φ)) (i := i) (IsUnit.mk0 _ hi)
      obtain ⟨y, rfl⟩ := exists_factor e g ((zero hg base).mpr h)
      exact ⟨⟨y, (Category.assoc _ _ _).symm.trans base⟩, hg⟩
  refine ⟨eq, ?_⟩
  have pt : ∀ x : {x : Projectivization K (Fin (n + 1) → K) | ∀ F ∈ S, MvPolynomial.eval₂ φ x.rep F = 0},
      ∃ y : Points (e ≫ Space.π R n) φ, HasCoords (B := .of K) (y.1 ≫ e) x.1.rep := fun x =>
    eq.ge (show x.1.rep ∈ {x | x ≠ 0 ∧ ∀ F ∈ S, MvPolynomial.eval₂ φ x F = 0} from ⟨x.1.rep_nonzero, x.2⟩)
  choose f hf using pt
  rw [← Nat.card_coe_set_eq]
  refine (Nat.card_eq_of_bijective f ⟨fun x x' h => ?_, fun y => ?_⟩).symm
  · obtain ⟨u, -, hu⟩ := (hf x').exists_unit (h ▸ hf x)
    refine Subtype.ext ?_
    rw [← x.1.mk_rep, ← x'.1.mk_rep, Projectivization.mk_eq_mk_iff']
    exact ⟨u, funext fun l => (hu l).symm⟩
  · obtain ⟨a, ha⟩ := exists_coords_field (y.1 ≫ e)
    obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep K a (ne ha)
    have hr : HasCoords (B := .of K) (y.1 ≫ e) (Projectivization.mk K a (ne ha)).rep := by
      rw [← hu]
      exact ha.scale u.isUnit
    refine ⟨⟨Projectivization.mk K a (ne ha), (eq.le ⟨y, hr⟩).2⟩, Subtype.ext ((cancel_mono e).1 ((hf _).ext hr ?_))⟩
    rw [Category.assoc, Category.assoc, y.2]
    exact (f _).2

end MainClauses.ArithmeticGeometry.Hodge
