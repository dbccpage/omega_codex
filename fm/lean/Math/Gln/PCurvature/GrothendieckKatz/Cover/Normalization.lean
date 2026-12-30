import Gln.PCurvature.GrothendieckKatz.Cover.Frames
import Gln.PCurvature.GrothendieckKatz.Cover.Pullback
import Gln.PCurvature.GrothendieckKatz.Cover.PicardVessiot
import Gln.PCurvature.GrothendieckKatz.Cover.Normalization.Sections

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Module
open scoped Matrix

namespace GrothendieckKatz

namespace Normalization

variable {k : Type} [Field k] {X : Scheme.{0}} [X.Over (Spec (.of k))] [IsIntegral X]
  {E : X.Modules} {C : BundleConnection k E} {M : Type} [Field M] [Algebra X.functionField M]
  {n : ℕ} (N : Normalization X M) (s : GenericSolutions C M n)

section Basis

variable {U : X.Opens} [Nonempty U]

def solutionMatrix (e : Fin n → Γ(E, U)) : Matrix (Fin n) (Fin n) M :=
  Matrix.of fun i j => s.form U (e j) i

theorem form_eq_sum (e : Basis (Fin n) Γ(X, U) Γ(E, U)) (m : Γ(E, U)) (i : Fin n) :
    s.form U m i = ∑ j, s.form U (e j) i * algebraMap Γ(X, U) M (e.repr m j) := by
  conv_lhs => rw [← e.sum_repr m, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => (s.smul U _ _ i).trans (mul_comm _ _)

theorem isFundamental_solutionMatrix [Algebra k M] (hU : IsAffineOpen U)
    (e : Basis (Fin n) Γ(X, U) Γ(E, U)) (hdet : (solutionMatrix s e).det ≠ 0) :
    IsFundamental ((C.onAffine U hU).matrix e) (solutionMatrix s e) :=
  ⟨hdet.isUnit, fun D D' hD => Matrix.ext fun i j =>
    (s.horizontal U hU D (D'.restrictScalars ℤ) hD (e j) i).symm.trans (form_eq_sum s e _ i)⟩

theorem algebraMap_mem_subfield (hU : IsAffineOpen U) {F : Subfield M}
    (hF : ∀ f, algebraMap Γ(X, U) M f ∈ F) (z : X.functionField) :
    algebraMap X.functionField M z ∈ F := by
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := Γ(X, U)) z
  rw [map_div₀]
  exact div_mem (hF a) (hF b)

end Basis

variable [CharZero k] [Smooth (X ↘ Spec (.of k))] [FiniteDimensional X.functionField M]

theorem exists_integral_frame (x : X) : ∃ (U : X.Opens) (_ : Nonempty U) (e : Fin n → Γ(E, U)),
    x ∈ U ∧ IsAffineOpen U ∧ Algebra.Etale Γ(X, U) (integralClosure Γ(X, U) M) ∧ IsFrame e ∧
      (solutionMatrix s e).det ≠ 0 ∧ (∀ i j, _root_.IsIntegral Γ(X, U) (solutionMatrix s e i j)) ∧
      _root_.IsIntegral Γ(X, U) (solutionMatrix s e).det⁻¹ := by
  obtain ⟨U, hne, e, hx, hU, he, hdet, hgen⟩ := s.frame x
  let _ := ((algebraMap Γ(X, U) M).comp (algebraMap k Γ(X, U))).toAlgebra
  have : IsScalarTower k Γ(X, U) M := .of_algebraMap_eq' rfl
  have := smooth_sections k hU
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  have : FaithfulSMul Γ(X, U) M := .trans _ X.functionField _
  have : Algebra.IsAlgebraic Γ(X, U) M :=
    IsFractionRing.comap_isAlgebraic_iff.2 (Algebra.IsAlgebraic.of_finite X.functionField M)
  have hZ := isFundamental_solutionMatrix s hU e hdet
  refine ⟨U, hne, e, hx, hU, (hZ.finite_etale fun F hF hmem => ?_).2, he, hdet, hZ.isIntegral⟩
  exact eq_top_iff.2 fun z _ =>
    (hgen (F.toIntermediateField (algebraMap_mem_subfield hU hF)) hmem).ge IntermediateField.mem_top

theorem form_mem_range (U : X.Opens) [Nonempty U] (m : Γ(E, U)) (i : Fin n) :
    s.form U m i ∈ (N.embed U).range := by
  refine N.mem_range_of_locally fun x hxU => ?_
  obtain ⟨V, _, e, hxV, hV, -, he, -, hint, -⟩ := exists_integral_frame s x
  obtain ⟨b, hb⟩ := he (U ⊓ V) inf_le_right
  have hne : Nonempty (U ⊓ V : X.Opens) := ⟨⟨x, hxU, hxV⟩⟩
  refine ⟨U ⊓ V, hne, ⟨hxU, hxV⟩, inf_le_left, ?_⟩
  rw [← s.restrict U (U ⊓ V) inf_le_left, form_eq_sum s b]
  refine sum_mem fun j _ => mul_mem ?_ ⟨_, N.embed_app _ _⟩
  rw [hb, s.restrict]
  exact N.range_embed_mono inf_le_right (N.mem_range V hV _ (hint i j))

theorem exists_lift_form (U : X.Opens) : ∃ t : Γ(E, U) →+ Fin n → Γ(N.Y, N.π ⁻¹ᵁ U),
    ∀ [Nonempty U] (m : Γ(E, U)) (i : Fin n), N.embed U (t m i) = s.form U m i := by
  by_cases hU : Nonempty U
  · choose t ht using fun m i => RingHom.mem_range.1 (N.form_mem_range s U m i)
    refine ⟨.mk' t fun m m' => funext fun i => N.embed_injective U ?_, @fun _ => ht⟩
    simp only [Pi.add_apply, map_add, ht]
  · exact ⟨0, @fun h => (hU h).elim⟩

def liftForm (U : X.Opens) : Γ(E, U) →+ Fin n → Γ(N.Y, N.π ⁻¹ᵁ U) :=
  (N.exists_lift_form s U).choose

theorem embed_liftForm (U : X.Opens) [Nonempty U] (m : Γ(E, U)) (i : Fin n) :
    N.embed U (N.liftForm s U m i) = s.form U m i :=
  (N.exists_lift_form s U).choose_spec m i

theorem liftForm_smul (U : X.Opens) (f : Γ(X, U)) (m : Γ(E, U)) (i : Fin n) :
    N.liftForm s U (f • m) i = N.π.app U f * N.liftForm s U m i :=
  N.section_ext fun _ => by
    rw [map_mul, embed_liftForm, embed_liftForm, N.embed_app]
    exact s.smul U f m i

theorem liftForm_restrict (U V : X.Opens) (h : V ≤ U) (m : Γ(E, U)) (i : Fin n) :
    N.liftForm s V (E.presheaf.map (homOfLE h).op m) i =
      N.Y.presheaf.map (homOfLE (N.π.preimage_mono h)).op (N.liftForm s U m i) :=
  N.section_ext fun hV => by
    have : Nonempty U := hV.map fun x => ⟨x.1, h x.2⟩
    rw [N.embed_map U V, embed_liftForm, embed_liftForm, s.restrict]

theorem liftForm_nabla {U : X.Opens} (hU : IsAffineOpen U) {D : Derivation k Γ(X, U) Γ(X, U)}
    {D' : Derivation ℤ Γ(N.Y, N.π ⁻¹ᵁ U) Γ(N.Y, N.π ⁻¹ᵁ U)}
    (hD : ∀ f, D' (N.π.app U f) = N.π.app U (D f)) (m : Γ(E, U)) (i : Fin n) :
    N.liftForm s U ((C.onAffine U hU).nabla D m) i = D' (N.liftForm s U m i) :=
  N.section_ext fun _ => by
    obtain ⟨δ, hδ⟩ := N.exists_derivation_embed hU D'
    have hext (f : Γ(X, U)) : δ (algebraMap Γ(X, U) M f) = algebraMap Γ(X, U) M (D f) := by
      rw [← N.embed_app, hδ, hD, N.embed_app]
    rw [← hδ, embed_liftForm, embed_liftForm, s.horizontal U hU D δ hext]

theorem exists_isUnit_det_liftForm (x : X) : ∃ (U : X.Opens) (e : Fin n → Γ(E, U)),
    x ∈ U ∧ IsFrame e ∧ IsUnit (Matrix.of fun i j => N.liftForm s U (e j) i).det := by
  obtain ⟨U, _, e, hx, hU, -, he, hdet, -, hinv⟩ := exists_integral_frame s x
  obtain ⟨a, ha⟩ := N.mem_range U hU _ hinv
  have hZ : (N.embed U).mapMatrix (Matrix.of fun i j => N.liftForm s U (e j) i) =
      solutionMatrix s e := Matrix.ext fun i j => N.embed_liftForm s U (e j) i
  refine ⟨U, e, hx, he, isUnit_iff_exists_inv.2 ⟨a, N.embed_injective U ?_⟩⟩
  rw [map_mul, map_one, RingHom.map_det, hZ, ha, mul_inv_cancel₀ hdet]

include s in
theorem isTrivialOn : C.IsTrivialOn N.π := by
  obtain ⟨φ, hφ⟩ := exists_pullback_iso N.π (N.liftForm s) (N.liftForm_smul s)
    (N.liftForm_restrict s) (N.exists_isUnit_det_liftForm s)
  refine ⟨n, φ, fun U hU D D' hD m i => ?_⟩
  rw [hφ, hφ, N.liftForm_nabla s hU hD]

end Normalization

variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}} [X.Over (Spec (.of k))]
  [Smooth (X ↘ Spec (.of k))] [IsIntegral X] {E : X.Modules} {C : BundleConnection k E}

theorem GenericSolutions.exists_cover {M : Type} [Field M] [Algebra X.functionField M]
    [FiniteDimensional X.functionField M] {n : ℕ} (s : GenericSolutions C M n) :
    ∃ (Y : Scheme.{0}) (π : Y ⟶ X), IsFinite π ∧ Etale π ∧ Surjective π ∧ C.IsTrivialOn π := by
  obtain ⟨N⟩ := Normalization.nonempty X M
  have hetale : Etale N.π := N.etale fun x => by
    obtain ⟨U, hne, _, hx, hU, h, -⟩ := Normalization.exists_integral_frame s x
    exact ⟨U, hne, hx, hU, h⟩
  have hfinite : IsFinite N.π :=
    (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).2 ⟨inferInstance, inferInstance⟩
  exact ⟨N.Y, N.π, hfinite, hetale, inferInstance, N.isTrivialOn s⟩

end GrothendieckKatz
