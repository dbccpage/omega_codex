import Gln.Results.Clauses.AutomorphicForms.Eigenforms.GL2Steps
import Gln.Results.AllFields.RankTwo.CapelliDeterminant
import Gln.Results.AllFields.RankTwo.MatrixCalculus
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix Filter Topology
open NumberField.mixedEmbedding (mixedSpace)
open NumberField.InfinitePlace.Completion
open scoped ContDiff Classical ComplexConjugate

namespace MainClauses.ArithmeticGeometry.Eigen
open GeneralLinearForms.MainStatements₂.Spectrum (IsSmooth Lie atInf infPart)
open FiniteCoverTheory.Statement (infiniteAdele atEmbedding near HasExponents)

variable {k : Type} [Field k] [NumberField k] {φ : RamanujanSelberg.G k 2 → ℂ}

theorem near_eq (φ : RamanujanSelberg.G k 2 → ℂ) (g y : RamanujanSelberg.G k 2) (A : Fin 2 → Fin 2 → mixedSpace k) (h : y.val = 1 + (Matrix.of A).map infiniteAdele) : near φ g A = φ (g * y) :=
  (dite_eq_left (h ▸ y.isUnit)).trans (congrArg (fun z => φ (g * z)) (Units.ext h.symm))

section
variable {𝕜 : Type} [RCLike 𝕜] {w : InfinitePlace k} {e : w.Completion ≃+* 𝕜} {L : 𝕜 →ₗ[ℝ] mixedSpace k}
  (hL : ∀ x, InfiniteAdeleRing.ringEquiv_mixedSpace k (Pi.single (M := fun w : InfinitePlace k => w.Completion) w (e.symm x)) = L x)
include hL

theorem jInf_val (h : GL (Fin 2) 𝕜) : (RamanujanSelberg.infinitePlaceEmbedding w e h).val = 1 + ((h.val - 1).map L).map infiniteAdele := by
  refine congrArg (fun A : Matrix (Fin 2) (Fin 2) (RamanujanSelberg.Ad k) => 1 + A) (Matrix.ext fun a b => ?_)
  exact Prod.ext ((InfiniteAdeleRing.ringEquiv_mixedSpace k).eq_symm_apply.2 (hL ((h.val - 1) a b))) rfl

theorem smoothAt (hs : IsSmooth φ) : RamanujanSelberg.SmoothAt (RamanujanSelberg.infinitePlaceEmbedding w e) φ := fun g => by
  obtain ⟨Φ, sm, eq⟩ := hs g
  have val (h : GL (Fin 2) 𝕜) : (infPart (RamanujanSelberg.infinitePlaceEmbedding w e h)).val = 1 + (h.val - 1).map L := by
    let f : RamanujanSelberg.Ad k →+* mixedSpace k := (InfiniteAdeleRing.ringEquiv_mixedSpace k).toRingHom.comp (RingHom.fst _ _)
    show f.mapMatrix (RamanujanSelberg.infinitePlaceEmbedding w e h).val = _
    rw [jInf_val hL, map_add, map_one]
    exact congrArg (1 + ·) (Matrix.ext fun a b => (InfiniteAdeleRing.ringEquiv_mixedSpace k).apply_symm_apply _)
  refine ⟨_, smooth_factor sm L fun h => ⟨_, val h⟩, fun h => ?_⟩
  refine Eq.trans (congrArg (fun z => φ (g * z)) (Units.ext ?_)) ((eq (infPart (RamanujanSelberg.infinitePlaceEmbedding w e h))).trans (congrArg Φ (val h)))
  show _ = 1 + ((infPart (RamanujanSelberg.infinitePlaceEmbedding w e h)).val - 1).map infiniteAdele
  rw [val, add_sub_cancel_left, jInf_val hL]

theorem along_eq (hs : RamanujanSelberg.SmoothAt (RamanujanSelberg.infinitePlaceEmbedding w e) φ) (a b : Fin 2) (x : 𝕜) (g) :
    deriv (fun t : ℝ => near φ g (t • Matrix.single a b (L x))) 0 = RamanujanSelberg.lie (RamanujanSelberg.infinitePlaceEmbedding w e) (Matrix.single a b x) φ g := by
  obtain ⟨Φ, sm, eq⟩ := hs g
  refine deriv_line (f := fun h => φ (g * RamanujanSelberg.infinitePlaceEmbedding w e h)) sm eq _ _ fun t h q => near_eq φ g _ _ ?_
  rw [jInf_val hL, q, add_sub_cancel_left]
  refine congrArg (fun A : Lie k 2 => 1 + A.map infiniteAdele) (Matrix.ext fun i j => ?_)
  show L (t • Matrix.single a b x i j) = t • Matrix.single a b (L x) i j
  rw [map_smul, Matrix.single_apply, Matrix.single_apply, apply_ite L, map_zero]

variable {τ : k →+* ℂ} (one : atEmbedding τ 1 = L 1) (im : atEmbedding τ Complex.I = L RCLike.I) (dim : (InfinitePlace.mk τ).mult = Module.finrank ℝ 𝕜)
include one im dim

theorem lie_eq (hs : RamanujanSelberg.SmoothAt (RamanujanSelberg.infinitePlaceEmbedding w e) φ) (a b : Fin 2) : FiniteCoverTheory.Statement.lie τ a b φ = RamanujanSelberg.elementaryLieDerivative (RamanujanSelberg.infinitePlaceEmbedding w e) a b φ := funext fun g => by
  show (deriv (fun t : ℝ => near φ g (t • Matrix.single a b (atEmbedding τ 1))) 0 -
    Complex.I * deriv (fun t : ℝ => near φ g (t • Matrix.single a b (atEmbedding τ Complex.I))) 0) / ((InfinitePlace.mk τ).mult : ℂ) = _
  rw [one, im, dim, along_eq hL hs, along_eq hL hs]
  rfl

theorem exponents_iff (hs : IsSmooth φ) (s t : ℂ) : HasExponents φ τ s t ↔ RamanujanSelberg.InfAt (RamanujanSelberg.infinitePlaceEmbedding w e) φ {s, t} := by
  have sm := smoothAt hL hs
  have e1 := lie_eq hL one im dim sm
  have e2 (a b c d) := lie_eq hL one im dim (smoothAt_elementaryDerivative sm c d) a b
  rw [infAt_two sm]
  refine ⟨fun h => ⟨fun g => ?_, fun g => ?_⟩, fun h => ⟨fun g => ?_, fun g => ?_, fun g => ?_⟩⟩
  · simpa only [e1] using h.centre g
  · simpa only [e1, e2] using h.casimir g
  · obtain ⟨Φ, sm', eq⟩ := hs g
    refine smooth_near sm' _ fun A u => (near_eq φ g (atInf u.unit) A ?_).trans (eq _)
    show 1 + (1 + Matrix.of A - 1).map infiniteAdele = _
    rw [add_sub_cancel_left]
  · simpa only [e1] using h.1 g
  · simpa only [e1, e2] using h.2 g
end

omit [NumberField k] in
theorem at_real {τ : k →+* ℂ} (h : (InfinitePlace.mk τ).IsReal) (z : ℂ) : atEmbedding τ z = (Pi.single ⟨_, h⟩ z.re, 0) := by
  refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
  · rcases eq_or_ne v ⟨_, h⟩ with rfl | ne
    · exact (ite_eq_left (InfinitePlace.embedding_mk_eq_of_isReal (InfinitePlace.isReal_of_mk_isReal h))).trans (Pi.single_eq_same (M := fun _ => ℝ) _ _).symm
    · exact (ite_eq_right (away (Subtype.coe_ne_coe.2 ne)).1).trans (Pi.single_eq_of_ne (M := fun _ => ℝ) ne _).symm
  · have a := away fun q : v.1 = .mk τ => InfinitePlace.not_isReal_iff_isComplex.2 v.2 (q ▸ h)
    exact (ite_eq_right a.1).trans (ite_eq_right a.2)

theorem at_complex {τ : k →+* ℂ} (h : (InfinitePlace.mk τ).IsComplex) (z : ℂ) :
    atEmbedding τ z = (0, Pi.single ⟨_, h⟩ (if (InfinitePlace.mk τ).embedding = τ then z else conj z)) := by
  refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
  · exact ite_eq_right (away fun q : v.1 = .mk τ => InfinitePlace.not_isReal_iff_isComplex.2 h (q ▸ v.2)).1
  · rcases eq_or_ne v ⟨_, h⟩ with rfl | ne
    · refine Eq.trans ?_ (Pi.single_eq_same (M := fun _ => ℂ) _ _).symm
      by_cases q : (InfinitePlace.mk τ).embedding = τ
      · exact (ite_eq_left q).trans (ite_eq_left q).symm
      · exact (ite_eq_right q).trans ((ite_eq_left ((InfinitePlace.embedding_mk_eq τ).resolve_left q)).trans (ite_eq_right q).symm)
    · have a := away (Subtype.coe_ne_coe.2 ne)
      exact ((ite_eq_right a.1).trans (ite_eq_right a.2)).trans (Pi.single_eq_of_ne (M := fun _ => ℂ) ne _).symm

theorem s_exponents : St_exponents := fun k _ _ φ τ s t hs => by
  rcases (InfinitePlace.mk τ).isReal_or_isComplex with h | h
  · refine (exponents_iff (e := ringEquivRealOfIsReal h) (L := (LinearMap.inl ℝ _ _).comp (LinearMap.single ℝ (fun _ => ℝ) ⟨_, h⟩))
      (fun x => (single_real ⟨_, h⟩ _).trans (by rw [RingEquiv.apply_symm_apply]; rfl)) (at_real h _) (at_real h _) (h.mult_eq_one.trans (Module.finrank_self ℝ).symm) hs s t).trans
      ⟨fun i => ⟨fun a => RamanujanSelberg.AdelicModelIsomorphism.real_unique _ a ▸ i, fun b => (RamanujanSelberg.AdelicModelIsomorphism.no_real_complex (ringEquivRealOfIsReal h) b).elim⟩, fun i => i.1 _⟩
  have key (E : (InfinitePlace.mk τ).Completion ≃+* ℂ) (c : Continuous E) (ext : ∀ x : k, E (algebraMap k _ x) = τ x) :
      RamanujanSelberg.InfAt (RamanujanSelberg.infinitePlaceEmbedding _ E) φ {s, t} ↔ RamanujanSelberg.HasInfinitesimalCharacter τ φ {s, t} :=
    ⟨fun i => ⟨fun a => (RamanujanSelberg.AdelicModelIsomorphism.no_real_complex a E).elim, fun b cb hb => RamanujanSelberg.AdelicModelIsomorphism.complex_unique _ E b c cb (fun x => (ext x).trans (hb x).symm) ▸ i⟩, fun i => i.2 E c ext⟩
  have dim := h.mult_eq_two.trans Complex.finrank_real_complex.symm
  have c : Continuous (ringEquivComplexOfIsComplex h) := (isometry_extensionEmbedding _).continuous
  have ext (x : k) : ringEquivComplexOfIsComplex h (algebraMap k _ x) = (InfinitePlace.mk τ).embedding x := extensionEmbedding_coe _ (WithAbs.toAbs _ x)
  let L : ℂ →ₗ[ℝ] mixedSpace k := (LinearMap.inr ℝ _ _).comp (LinearMap.single ℝ (fun _ => ℂ) ⟨_, h⟩)
  by_cases q : (InfinitePlace.mk τ).embedding = τ
  · have a (z) : atEmbedding τ z = L z := (at_complex h z).trans (by rw [ite_eq_left q]; rfl)
    exact (exponents_iff (L := L) (e := ringEquivComplexOfIsComplex h) (fun x => (single_complex ⟨_, h⟩ _).trans (congrArg L ((ringEquivComplexOfIsComplex h).apply_symm_apply x))) (a _) (a _) dim hs s t).trans
      (key _ c fun x => by rw [ext, q])
  · have a (z) : atEmbedding τ z = L.comp Complex.conjAe.toLinearMap z := (at_complex h z).trans (by rw [ite_eq_right q]; rfl)
    refine (exponents_iff (e := (ringEquivComplexOfIsComplex h).trans starRingAut) (L := L.comp Complex.conjAe.toLinearMap)
      (fun x => (single_complex ⟨_, h⟩ _).trans (congrArg L ((ringEquivComplexOfIsComplex h).apply_symm_apply (star x)) :)) (a _) (a _) dim hs s t).trans
      (key _ (continuous_star.comp c) fun x => ?_)
    show star (ringEquivComplexOfIsComplex h _) = _
    rw [ext, (InfinitePlace.embedding_mk_eq τ).resolve_left q]
    exact star_star _

end MainClauses.ArithmeticGeometry.Eigen
