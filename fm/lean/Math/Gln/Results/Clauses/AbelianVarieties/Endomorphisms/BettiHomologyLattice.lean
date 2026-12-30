import Gln.Results.Clauses.AbelianVarieties.Statements.HomomorphismSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj NumberField IsDedekindDomain Filter Matrix Polynomial
open scoped ComplexConjugate Classical

namespace BettiHomologyLattice

theorem exists_factor {Q N P : Type} [Group Q] [Group N] [Group P] (em : N →* P) (h : Function.Injective em) (f : Q →* P)
    (hf : ∀ x, f x ∈ Set.range em) : ∃ q : Q →* N, ∀ x, em (q x) = f x := by
  choose s hs using hf
  exact ⟨MonoidHom.mk' s fun a b => h (by rw [map_mul, hs, hs, hs, map_mul]), hs⟩

theorem exists_conjugate {K : Type} [Field K] (A : AbelianVariety K) (c : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (y : A.BarPt) :
    ∃ y' : A.BarPt, y'.left = Spec.map (CommRingCat.ofHom (c : AlgebraicClosure K →+* AlgebraicClosure K)) ≫ y.left := by
  refine ⟨Over.homMk (Spec.map (CommRingCat.ofHom (c : AlgebraicClosure K →+* AlgebraicClosure K)) ≫ y.left) ?_, rfl⟩
  have hy : y.left ≫ A.X.hom = Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) := Over.w y
  have hc : (c : AlgebraicClosure K →+* AlgebraicClosure K).comp (algebraMap K (AlgebraicClosure K)) = algebraMap K (AlgebraicClosure K) :=
    RingHom.ext fun x => c.commutes x
  change (Spec.map _ ≫ y.left) ≫ A.X.hom = Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
  rw [Category.assoc, hy, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hc]

def conjLinear {g : ℕ} (T : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ)) : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) where
  toFun v := T (star v)
  map_add' v w := by rw [star_add, map_add]
  map_smul' a v := by
    have : star (a • v) = (a : ℂ) • star v := by
      ext i
      simp
    rw [this, map_smul]
    ext i
    simp

theorem conjLinear_I {g : ℕ} (T : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ)) (v : Fin g → ℂ) :
    conjLinear T (Complex.I • v) = -(Complex.I • conjLinear T v) := by
  change T (star (Complex.I • v)) = -(Complex.I • T (star v))
  rw [star_smul, map_smul, Complex.star_def, Complex.conj_I, neg_smul]

end BettiHomologyLattice

theorem betti (h₁ : ComplexUniformisation) (h₂ : St_conjugate_analytic) (h₃ : St_torus) (h₄ : St_torsion_points) (h₅ : St_dimension)
    (h₆ : St_base_change) (h₇ : St_base_hom) : St_betti := by
  intro K _ _ A κ
  obtain ⟨g, hsm, hdim, -⟩ := h₅ K A
  obtain ⟨B, pr, hB, hBs⟩ := h₆.1 K ℂ (κ.comp (algebraMap K (AlgebraicClosure K))) A.X
  obtain ⟨b, e, hes, hek, hea, hlin⟩ := h₁ B g (hBs g hsm)
  obtain ⟨q₀, J, hk₀, hr₀, hJ, hmat⟩ := h₃ g B.Pt b e hes hek
  obtain ⟨hpts, hex, hmon⟩ := h₇ K ℂ _ A.X A.X B.X B.X pr pr hB hB
  obtain ⟨E, hE⟩ := hpts ℂ (algebraMap ℂ ℂ)
  obtain ⟨em, hinj, hem, htor⟩ := h₄ K ℂ κ A
  let E' : B.Pt ≃* (specAlong (κ.comp (algebraMap K (AlgebraicClosure K))) ⟶ A.X) := E
  have hE' : ∀ y : B.Pt, (E' y).left = y.left ≫ pr := hE
  have hB' : ∀ y y' : B.Pt, y.left ≫ pr = y'.left ≫ pr → y = y' := fun y y' h =>
    E'.injective (Over.OverMorphism.ext (by rw [hE', hE', h]))
  have hA' : ∀ y y' : A.BarPt, Spec.map (CommRingCat.ofHom κ) ≫ y.left = Spec.map (CommRingCat.ofHom κ) ≫ y'.left → y = y' := fun y y' h =>
    hinj (Over.OverMorphism.ext (by rw [hem, hem, h]))
  obtain ⟨q, hq⟩ := BettiHomologyLattice.exists_factor em hinj (E'.toMonoidHom.comp q₀) fun x => by
    obtain ⟨m, hm, hx⟩ := (hr₀ (q₀ x)).1 ⟨x, rfl⟩
    refine htor _ m hm ?_
    change E' (q₀ x) ^ m = 1
    rw [← map_pow, hx, map_one]
  have hq' : ∀ x, em (q x) = E' (q₀ x) := hq
  have hql : ∀ x, Spec.map (CommRingCat.ofHom κ) ≫ (q x).left = (q₀ x).left ≫ pr := fun x => by
    rw [← hem, hq', hE']
  have hend : ∀ φ : A.X ⟶ A.X, ∃ r : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ, IsMonHom φ →
      (∀ x, q (.ofAdd (r.map Int.cast *ᵥ x)) = q (.ofAdd x) ≫ φ) ∧ r.map (Int.cast : ℤ → ℝ) * J = J * r.map Int.cast := by
    intro φ
    by_cases hφ : IsMonHom φ
    · obtain ⟨φ', hφ', -⟩ := hex φ
      obtain ⟨T, hT⟩ := hlin e φ' hes hea ((hmon φ φ' hφ').1 hφ)
      obtain ⟨r, hr, hrJ, -⟩ := hmat (· ≫ φ') (T.restrictScalars ℝ) hT
      refine ⟨r, fun _ => ⟨fun x => hA' _ _ ?_, hrJ fun v => T.map_smul _ v⟩⟩
      rw [hql, hr x, Over.comp_left, Over.comp_left, Category.assoc, hφ', ← Category.assoc, ← hql, Category.assoc]
    · exact ⟨0, fun h => absurd h hφ⟩
  choose r hr using hend
  refine ⟨g, q, r, J, hdim, fun x => ?_, fun y => ?_, hJ, hr, fun c hc => ?_⟩
  · rw [← hk₀, ← map_eq_one_iff em hinj, hq', map_eq_one_iff E' E'.injective]
  · constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨m, hm, hx⟩ := (hr₀ (q₀ x)).1 ⟨x, rfl⟩
      exact ⟨m, hm, hinj (by rw [map_pow, hq', ← map_pow, hx, map_one, map_one])⟩
    · rintro ⟨m, hm, hy⟩
      obtain ⟨x, hx⟩ := (hr₀ (E'.symm (em y))).2 ⟨m, hm, by rw [← map_pow, ← map_pow, hy, map_one, map_one]⟩
      exact ⟨x, hinj (by rw [hq', hx, E'.apply_symm_apply])⟩
  ·
    have hreal : ∀ x, conj ((κ.comp (algebraMap K (AlgebraicClosure K))) x) = (κ.comp (algebraMap K (AlgebraicClosure K))) x := fun x => by
      rw [RingHom.comp_apply, ← hc, c.commutes]
    obtain ⟨e', hes', hea', he'⟩ := h₂ K _ A B pr g e hreal hB hes hea
    obtain ⟨T, hT⟩ := hlin e' (𝟙 B.X) hes' hea' inferInstance
    have hT' : ∀ v, (e (.ofAdd (BettiHomologyLattice.conjLinear T v))).left ≫ pr =
        Spec.map (CommRingCat.ofHom (starRingEnd ℂ)) ≫ (e (.ofAdd v)).left ≫ pr := fun v => by
      have h := he' (star v)
      rw [star_star] at h
      rw [← h]
      change (e (.ofAdd (T (star v)))).left ≫ pr = _
      rw [hT, Category.comp_id]
    have hu : ∀ y : B.Pt, ∃ y' : B.Pt, y'.left ≫ pr = Spec.map (CommRingCat.ofHom (starRingEnd ℂ)) ≫ y.left ≫ pr := fun y => by
      obtain ⟨v, rfl⟩ := hes y
      exact ⟨_, hT' v.toAdd⟩
    choose u hu using hu
    obtain ⟨C, hC, -, hCJ⟩ := hmat u (BettiHomologyLattice.conjLinear T) fun v => hB' _ _ (by rw [hT', hu])
    refine ⟨C, hCJ (BettiHomologyLattice.conjLinear_I T), fun x => ?_⟩
    obtain ⟨y', hy'⟩ := BettiHomologyLattice.exists_conjugate A c (q (.ofAdd x))
    have hκ : (starRingEnd ℂ).comp κ = κ.comp (c : AlgebraicClosure K →+* AlgebraicClosure K) := RingHom.ext fun z => (hc z).symm
    rw [← hy']
    refine congrArg (·.left) (hA' _ _ ?_)
    rw [hql, hC x, hu, ← hql, hy', ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp, hκ]

end MainClauses.AbelianCuspForms
