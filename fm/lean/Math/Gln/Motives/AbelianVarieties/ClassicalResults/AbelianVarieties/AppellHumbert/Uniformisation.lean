import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.Defs
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ComplexUniformization.JacobianLatticeQuotient

noncomputable section
namespace AbelianMotives.ClassicalResults₂.AppellHumbert₂
open ShtukaTheory.Abelian CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation AlgebraicGeometry.RiemannForm

namespace UnifAux

variable {g : ℕ} {X : AV g}

theorem eq_one_of_mul_self (x : Pt X.f) (h : x = X.L.mul _ x x) : x = X.L.one _ := by
  have h1 := X.L.mul_assoc _ (X.L.inv _ x) x x
  rw [← h, X.L.inv_mul_cancel, X.L.one_mul] at h1
  exact h1

theorem mul_right_cancel (x y z : Pt X.f) (h : X.L.mul _ x z = X.L.mul _ y z) : x = y := by
  rw [← X.L.mul_one _ x, ← X.L.mul_one _ y, ← X.L.mul_inv_cancel _ z, ← X.L.mul_assoc, ← X.L.mul_assoc, h]

theorem zero (u : Unif X) : u.pt 0 = X.L.one _ :=
  eq_one_of_mul_self _ (by rw [← u.add, add_zero])

theorem nsmul_pt (u : Unif X) (n : ℕ) (v : E g) : u.pt (n • v) = X.L.nsmul _ n (u.pt v) := by
  induction n with
  | zero => rw [zero_nsmul, zero, RelativeGroupLaw.nsmul_zero]
  | succ n ih => rw [succ_nsmul, u.add, ih, RelativeGroupLaw.nsmul_succ]

theorem comp_idPoint (x : Pt X.f) : schemeHomOverComp x.1 x.2 (RelativeGroupLaw.idPoint (f := X.f)) = x :=
  Subtype.ext (Category.comp_id _)

theorem comp_idPt (x : Pt X.f) : schemeHomOverComp x.1 x.2 (idPt X.f) = x :=
  Subtype.ext (Category.comp_id _)

theorem comp_constPt (x y : Pt X.f) : schemeHomOverComp x.1 x.2 (constPt X.f y) = y := by
  apply Subtype.ext
  change x.1 ≫ X.f ≫ y.1 = y.1
  rw [← Category.assoc, x.2.trans specMap_algebraMap_self, Category.id_comp]

theorem nsmul (u : Unif X) (n : ℕ) (v : E g) : u.e v ≫ X.L.schemeNsmul n = u.e (n • v) := by
  have h := X.L.nsmul_natural _ _ (u.pt v).1 (u.pt v).2 n RelativeGroupLaw.idPoint
  rw [comp_idPoint, ← nsmul_pt] at h
  exact congrArg Subtype.val h

theorem neg (u : Unif X) (v : E g) : u.e v ≫ negMor X.f X.L = u.e (-v) := by
  have h := X.L.mul_natural _ _ (u.pt v).1 (u.pt v).2 (X.L.inv _ (idPt X.f)) (idPt X.f)
  rw [X.L.inv_mul_cancel, X.L.one_natural, comp_idPt, ← zero u, ← neg_add_cancel v, u.add] at h
  exact (congrArg Subtype.val (mul_right_cancel _ _ _ h)).symm

theorem translate (u : Unif X) (v w : E g) : u.e v ≫ translation X.f X.L (u.pt w) = u.e (v + w) := by
  have h := X.L.mul_natural _ _ (u.pt v).1 (u.pt v).2 RelativeGroupLaw.idPoint (constPt X.f (u.pt w))
  rw [comp_idPoint, comp_constPt, ← u.add] at h
  exact congrArg Subtype.val h

theorem appLE_top_of_eq_id {S : Scheme.{0}} (φ : S ⟶ S) (hφ : φ = 𝟙 S) (h : (⊤ : S.Opens) ≤ φ ⁻¹ᵁ ⊤) :
    φ.appLE ⊤ ⊤ h = 𝟙 _ := by
  subst hφ
  exact (Category.id_comp _).trans (S.presheaf.map_id _)

theorem const (x : Pt X.f) (c : ℂ) : val x.1 ⊤ (X.const c) = c := by
  have hx : In x.1 ⊤ := le_top
  have h1 : X.f.appLE ⊤ ⊤ le_top ≫ x.1.appLE ⊤ ⊤ hx = 𝟙 _ :=
    (Scheme.Hom.appLE_comp_appLE x.1 X.f ⊤ ⊤ ⊤ le_top hx).trans
      (appLE_top_of_eq_id _ (x.2.trans specMap_algebraMap_self) _)
  have h2 : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ (X.f.appLE ⊤ ⊤ le_top ≫ x.1.appLE ⊤ ⊤ hx) ≫
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom = 𝟙 _ := by
    rw [h1, Category.id_comp, Iso.inv_hom_id]
  rw [val, dite_eq_left hx]
  exact congrArg (fun φ : CommRingCat.of ℂ ⟶ CommRingCat.of ℂ => φ.hom c) h2

theorem ofUnitPt_mul (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) X.f) :
    ofUnitPt X.f (X.L.mul _ P Q) = X.L.mul _ (ofUnitPt X.f P) (ofUnitPt X.f Q) := by
  have hψ : 𝟙 (Spec (CommRingCat.of ℂ)) ≫ 𝟙 _ = Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) := by
    rw [specMap_algebraMap_self, Category.id_comp]
  have h : ∀ R, ofUnitPt X.f R = schemeHomOverComp (𝟙 _) hψ R := fun R => Subtype.ext (Category.id_comp _).symm
  rw [h, h, h, X.L.mul_natural]

theorem nonempty (X : AV g) : Nonempty (Unif X) := by
  obtain ⟨Λ, e, ⟨b, hb⟩, he, hAN, hCOV⟩ :=
    X.bundle.exists_submodule_pointEquiv_quotient_differentiableOn_appLE X.L X.comm X.dim
  let c : E g ≃L[ℂ] (Fin g → ℂ) := EuclideanSpace.equiv (Fin g) ℂ
  let b' : Module.Basis (HomologyBasisIndex g) ℝ (Fin g → ℂ) := b.reindex ((finCongr (two_mul g)).trans finSumFinEquiv.symm)
  have hb' : Λ = Submodule.span ℤ (Set.range b') := by rw [hb, Module.Basis.range_reindex]
  let Ω : Period g := b'.equivFun.symm.trans (c.symm.toLinearEquiv.restrictScalars ℝ)
  have hΩ : ∀ a, c (lat Ω a) = ∑ i, a i • b' i := fun a => by
    change c (c.symm (b'.equivFun.symm fun i => (a i : ℝ))) = _
    rw [c.apply_symm_apply, Module.Basis.equivFun_symm_apply]
    simp only [Int.cast_smul_eq_zsmul]
  have hinj : Function.Injective (ofUnitPt X.f) := Function.LeftInverse.injective (toUnitPt_ofUnitPt X.f)
  refine ⟨{ Ω := Ω
            pt := fun v => ofUnitPt X.f (e.symm (QuotientAddGroup.mk (c v)))
            surj := fun y => ?_, add := fun v w => ?_, eq_iff := fun v w => ?_, hol := fun U s => ?_, chart := fun v => ?_ }⟩
  · obtain ⟨z, hz⟩ := QuotientAddGroup.mk_surjective (e (toUnitPt X.f y))
    refine ⟨c.symm z, ?_⟩
    simp only [ContinuousLinearEquiv.apply_symm_apply, hz, Equiv.symm_apply_apply, ofUnitPt_toUnitPt]
  · rw [← ofUnitPt_mul]
    congr 1
    apply e.injective
    rw [he]
    simp only [Equiv.apply_symm_apply, map_add, QuotientAddGroup.mk_add]
  · rw [hinj.eq_iff, e.symm.injective.eq_iff, QuotientAddGroup.eq_iff_sub_mem, Submodule.mem_toAddSubgroup]
    have : c v - c w ∈ Λ ↔ ∃ a : HomologyBasisIndex g → ℤ, ∑ i, a i • b' i = c v - c w := by
      rw [hb', Submodule.mem_span_range_iff_exists_fun]
    rw [this]
    refine exists_congr fun a => ?_
    rw [← hΩ, ← map_sub, c.injective.eq_iff, eq_sub_iff_add_eq', eq_comm]
  · obtain ⟨ho, F, hF, hv⟩ := hAN U s
    refine ⟨ho.preimage c.continuous, ?_⟩
    refine (hF.comp c.differentiable.differentiableOn fun v hv => hv).congr fun v h => ?_
    exact (dite_eq_left h).trans (hv (c v) h).symm
  · obtain ⟨U, t, ε, D, F, hε, hU, hv, hF⟩ := hCOV (c v)
    refine ⟨U, t, c.trans D, hU _ (Metric.mem_ball_self hε), ?_⟩
    have h1 := hF.comp v c.hasFDerivAt
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [c.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (c v) hε)] with w hw
    refine Eq.trans ?_ (hv (c w) (hU _ hw) hw).symm
    funext i
    exact dite_eq_left (hU _ hw)

def changeUnif (u : Unif X) (S : E g ≃L[ℂ] E g) (Ω' : Period g) (h : ∀ a, Ω' a = S (u.Ω a)) : Unif X where
  Ω := Ω'
  pt v := u.pt (S.symm v)
  surj := u.surj.comp S.symm.surjective
  add v w := by rw [map_add, u.add]
  eq_iff v w := by
    rw [u.eq_iff]
    refine exists_congr fun a => ?_
    rw [← S.injective.eq_iff, map_add, S.apply_symm_apply, S.apply_symm_apply, lat, lat, h]
  hol U s := ⟨(u.hol U s).1.preimage S.symm.continuous,
    (u.hol U s).2.comp S.symm.differentiable.differentiableOn fun _ hv => hv⟩
  chart v := by
    obtain ⟨U, t, D, hU, hD⟩ := u.chart (S.symm v)
    exact ⟨U, t, S.symm.trans D, hU, hD.comp v S.symm.hasFDerivAt⟩

theorem isAppellHumbert_changeUnif (u : Unif X) (S : E g ≃L[ℂ] E g) (Ω' : Period g) (h : ∀ a, Ω' a = S (u.Ω a))
    (𝓛 : X.A.Modules) (T T' : E g →L[ℂ] E g) (χ : (HomologyBasisIndex g → ℤ) → ℂ) (τ : E g → SectionEvaluation₂ 𝓛)
    (hT : ∀ x y, inner ℂ (S x) (T' (S y)) = inner ℂ x (T y)) (H : IsAppellHumbertTrivialisation u 𝓛 T χ τ) :
    IsAppellHumbertTrivialisation (changeUnif u S Ω' h) 𝓛 T' χ fun v => τ (S.symm v) where
  inv := H.inv
  herm x y := by
    obtain ⟨x, rfl⟩ := S.surjective x
    obtain ⟨y, rfl⟩ := S.surjective y
    rw [← inner_conj_symm, hT, hT, inner_conj_symm, H.herm]
  norm := H.norm
  triv := ⟨fun v _ => H.triv.isEv (S.symm v) trivial, fun U s =>
    (H.triv.diff U s).comp S.symm.differentiable.differentiableOn fun _ hv => ⟨trivial, hv.2⟩⟩
  shift a v := by
    obtain ⟨v, rfl⟩ := S.surjective v
    have hl : lat (changeUnif u S Ω' h).Ω a = S (lat u.Ω a) := h _
    rw [hl, ← map_add, S.symm_apply_apply, S.symm_apply_apply, H.shift, fac, fac, hT, hT]

end UnifAux

theorem unif : StUnif where
  nonempty := UnifAux.nonempty
  zero := UnifAux.zero
  nsmul_pt := UnifAux.nsmul_pt
  nsmul := UnifAux.nsmul
  neg := UnifAux.neg
  translate := UnifAux.translate
  const := UnifAux.const
  change u S Ω' h := ⟨UnifAux.changeUnif u S Ω' h, rfl, fun v => congrArg u.pt (S.symm_apply_apply v),
    UnifAux.isAppellHumbert_changeUnif u S Ω' h⟩

end AbelianMotives.ClassicalResults₂.AppellHumbert₂
