import Gln.Results.AllFields.WeilFormLifts.Poles
import Gln.Results.AllFields.SatoTate.Models
import Gln.Results.AllFields.SatoTate.GlobalParameters
import Gln.Results.AllFields.Lifts.InfinitePlaces
import Gln.Results.AllFields.Lifts.FinitePlacesOnModels
import Gln.Results.AllFields.Covers.Continuity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical

noncomputable section
namespace SectionsAndComplements.Close.Gr.Glob
open MainClauses.ArithmeticGeometry FunctorialLifts Lin
open Model (Has)
open CharactersWithLocalConditions (Fld Gal Qb)
open AutomorphicTensorProduct (Isob)
open AutomorphicRepresentation (Fam)
open LocalLanglandsTheory (Datum inc)
open WeilDeligneTheory (WW ptV)
open Transfer (Grp)
open AllSums (Rep Given mat)
open AllSums.Core (mat_coe)
open FunctorialOperations (characterAt)
open Gb (embedding)

variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec} (L : LocalCorrespondence.IsLocalLanglandsData a ε rec) {D : Datum} {pos : D.Z → ℝ} (g : Given D pos) {F : Type} [Field F] [NumberField F]
include L g

section
variable {k k' : Fld} [NumberField k] [NumberField k'] {σ : k ≃+* F} {σ' : k' ≃+* F} {m : ℕ} {R : Grp D k → GL (Fin m) ℂ} {χ : Fam F m}

theorem _root_.SectionsAndComplements.Close.Gr.IsParameter.conj_iff (h : IsParameter σ R χ) (R') : IsParameter σ R' χ ↔ ∃ a, ∀ z, R' z = a * R z * a⁻¹ := by
  obtain ⟨ρ, rfl, h⟩ := h
  have P := ((AllSums.s_families.2 D pos g k a ε rec L F σ m).pairs ρ χ h).1
  refine ⟨fun ⟨ρ', e, h'⟩ => e ▸ (P ρ').1 h', fun ⟨b, e⟩ => ?_⟩
  exact ⟨⟨(MulAut.conj b).toMonoidHom.comp ρ.toMonoidHom, AllSums.continuous_of_val (AllSums.Cover.continuous_conj ρ.continuous b)⟩, (funext e).symm, (P _).2 ⟨b, fun _ => rfl⟩⟩

omit L in
theorem parameter_iff {ρ : Rep D k m} {Y} (p : AllSums.IsParameter Y ρ) : IsParameter σ ρ χ ↔ Has σ χ Y :=
  ⟨fun ⟨_, e, _, h, q⟩ => sum_unique g (DFunLike.coe_injective e ▸ q) p ▸ h, fun h => ⟨ρ, rfl, Y, h, p⟩⟩

theorem _root_.SectionsAndComplements.Close.Gr.IsParameter.move (h : IsParameter σ R χ) {x} (e : ∀ y, embedding σ' y = D.gal x (embedding σ y)) :
    ∃ c : Grp D k' → Grp D k, (∀ z, (c z).val = x⁻¹ * z * x) ∧ IsParameter σ' (fun z => R (c z)) χ := by
  obtain ⟨ρ, rfl, A, s, p⟩ := h
  have h := g.2.2.1
  have mem (z) : z ∈ (Gal k').comap D.gal ↔ x⁻¹ * z * x ∈ (Gal k).comap D.gal := (Gb.Par.mem_iff h σ' z).trans (.trans (forall_congr' fun y => by
    rw [e, map_mul D.gal, map_mul D.gal, map_inv D.gal]
    exact (D.gal x).symm_apply_eq.symm) (Gb.Par.mem_iff h σ _).symm)
  have back (z : D.Z) : x⁻¹ * (x * z * x⁻¹) * x = z := by group
  let c : Grp D k' →ₜ* Grp D k := ⟨.mk' (fun z => ⟨x⁻¹ * z * x, (mem z).1 z.2⟩) fun a b => Subtype.ext (show x⁻¹ * (a.1 * b.1) * x = x⁻¹ * a.1 * x * (x⁻¹ * b.1 * x) by group),
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _⟩
  have val : mat (ρ.comp c) = fun z => mat ρ (x⁻¹ * z * x) := funext fun z => by
    by_cases j : z ∈ (Gal k').comap D.gal
    · exact (mat_coe _ ⟨z, j⟩).trans (mat_coe ρ ⟨_, (mem z).1 j⟩).symm
    · exact (AllSums.Core.mat_off _ j).trans (AllSums.Core.mat_off ρ (mt (mem z).2 j)).symm
  obtain ⟨A', s', -⟩ := LiftsAlongModels.has_of L σ' (LiftsAlongModels.isobaric_univ L s)
  refine ⟨c, fun _ => rfl, ρ.comp c, rfl, A', s', (((g.2.2.2.2 k').2 m).frobenius _ _).2
    ⟨FinitePlaceParameters.semisimple_comp (κ := c.toMonoidHom) (fun z => ⟨⟨x * z * x⁻¹, (mem _).2 (by rw [back]; exact z.2)⟩, Subtype.ext (back z)⟩) p.1, (Model.eventually_equiv (AutomorphicRepresentationsGL.plE σ') _).1 ?_⟩⟩
  filter_upwards [(Model.eventually_equiv (AutomorphicRepresentationsGL.plE σ) _).2 ((((g.2.2.2.2 k).2 m).frobenius _ _).1 p).2, (Gb.frob_iff s' _).1 ((Gb.frob_iff s _).2 .rfl)] with v u f
  rw [val, show AutomorphicTensorProduct.satI A' (AutomorphicRepresentationsGL.plE σ' v) = AutomorphicTensorProduct.satI A (AutomorphicRepresentationsGL.plE σ v) from f]
  exact ((Gb.base a ε rec L F k' σ').unr D m _ v _).1 (Gb.Par.unr_conj e (((Gb.base a ε rec L F k σ).unr D m _ v _).2 u))
end

variable {s : ℕ} {E : Fin s → Type} [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)] {n : Fin s → ℕ} {ψ : ∀ i, Fam (E i) (n i)}

section
variable {k : Fld} [NumberField k] {J : Qb ≃+* AlgebraicClosure F} {φ φ' : Grp D k →* LGroup ℂ F E n}

omit L g [NumberField F] [∀ i, NumberField (E i)] [NumberField k] in
theorem fix_iff (h : ∀ z y, (φ z).right (J y) = J (D.gal z y)) {i} {t : Emb F (E i)} {K : Fld} {τ : K ≃+* E i} (e : ∀ y, t (τ y) = J y) (z : Grp D k) :
    act (φ z).right t = t ↔ z.val ∈ (Gal K).comap D.gal :=
  AlgHom.ext_iff.trans (τ.surjective.forall.trans (.trans (forall_congr' fun y => by
    rw [show act (φ z).right t (τ y) = (φ z).right (t (τ y)) from rfl, e, h, J.injective.eq_iff]) mem_gal.symm))

omit L g [NumberField F] [∀ i, NumberField (E i)] in
theorem left_mul (b b' : LGroup ℂ F E n) {i} {t u : Emb F (E i)} (e : act b.right u = t) : (b * b').left i t = b.left i t * b'.left i u :=
  congrArg (fun y => b.left i t * b'.left i y) (AlgHom.ext fun y => (congrArg (fun t : Emb F (E i) => b.right.symm (t y)) e.symm).trans (b.right.symm_apply_apply _))

omit [NumberField F] [NumberField k] in
theorem _root_.SectionsAndComplements.Close.Gr.IsGlobal.unique (h : IsGlobal J ψ φ) (h' : IsGlobal J ψ φ') : IsConjugate φ φ' := by
  let _ (i) : MulAction (Γ F) (Emb F (E i)) := Infinite.action
  let π := SemidirectProduct.rightHom.comp φ
  have r (z) : (φ' z).right = π z := AlgEquiv.ext (J.surjective.forall.2 fun y => (h'.galois z y).trans (h.galois z y).symm)
  choose c hc using fun i => Lift.cocycle π (fun z x => (φ z).left i x) (fun z x => (φ' z).left i x) (fun z z' x => by rw [map_mul]; rfl)
    (fun z z' x => by rw [map_mul, ← r]; rfl) fun t => by
      obtain ⟨K, _, τ, e⟩ := exists_model (J.symm.toRingHom.comp t.toRingHom)
      replace e (y) : t (τ y) = J y := J.symm_apply_eq.1 (e y)
      obtain ⟨R, p, v⟩ := h.entry i t K τ e
      obtain ⟨R', p', v'⟩ := h'.entry i t K τ e
      obtain ⟨b, q⟩ := (p.conj_iff L g R').1 p'
      exact ⟨b, fun z f => by rw [← v ⟨_, (fix_iff h.galois e z).1 f⟩ z rfl, ← v' ⟨_, (fix_iff h.galois e z).1 f⟩ z rfl, q]⟩
  refine ⟨⟨c, 1⟩, rfl, fun z => eq_mul_inv_of_mul_eq (SemidirectProduct.ext (funext₂ fun i x => ?_) ?_)⟩
  · have := hc i z x
    rw [← r] at this
    exact this
  · exact (mul_one _).trans ((r z).trans (one_mul _).symm)
end

variable {C : Chart F E n} {φ φ' : Grp D C.k →* LGroup ℂ F E n}

omit L [∀ i, NumberField (E i)] in
theorem continuous_right (h : ∀ z y, (φ z).right (C.J y) = C.J (D.gal z y)) : Continuous fun z => (φ z).right :=
  (C.continuous_gal.comp (((Pairs.base g.2.2.1).weil.galCont.comp continuous_subtype_val).subtype_mk fun z : Grp D C.k => z.2)).congr fun z => ((C.eq_gal_iff _ _).1 (h z)).symm

omit L g [NumberField F] [∀ i, NumberField (E i)] in
theorem continuous_act (C : Chart F E n) {X : Type} [TopologicalSpace X] {i} (b : Emb F (E i) → X) (t) : Continuous fun γ : Γ F => b (act γ t) := by
  have : DiscreteTopology (LocalLanglandsTheory.Emb C.k (C.K i)) := QuotientGroup.discreteTopology ((C.K i).fixingSubgroup_isOpen.preimage continuous_subtype_val)
  obtain ⟨u, rfl⟩ := (C.emb i).surjective t
  exact ((continuous_of_discreteTopology (f := fun y => b (C.emb i y))).comp (C.continuous_gal_symm.smul (continuous_const (y := u)))).congr
    fun γ => congrArg b ((C.act_emb ..).symm.trans (by rw [MulEquiv.apply_symm_apply]))

theorem _root_.SectionsAndComplements.Close.Gr.IsGlobal.conj (h : IsGlobal C.J ψ φ) (c : IsConjugate φ φ') : IsGlobal C.J ψ φ' := by
  obtain ⟨⟨b, _⟩, rfl, c⟩ := c
  have l (z i t) : (φ' z).left i t = b i t * (φ z).left i t * (b i (act (φ z).right⁻¹ t))⁻¹ := by
    rw [c]
    rfl
  refine ⟨continuous_pi fun i => continuous_pi fun t => ?_, fun z y => by rw [c]; exact h.galois z y, fun i t K _ τ e => ?_⟩
  · simp only [l]
    exact (continuous_const.mul ((continuous_apply t).comp ((continuous_apply i).comp h.cont))).mul
      ((continuous_act C (fun u => (b i u)⁻¹) t).comp (continuous_right g h.galois).inv)
  · obtain ⟨R, p, v⟩ := h.entry i t K τ e
    refine ⟨_, (p.conj_iff L g _).2 ⟨b i t, fun _ => rfl⟩, fun z' z j => ?_⟩
    have := (fix_iff h.galois e z⁻¹).2 (inv_mem (j ▸ z'.2))
    rw [map_inv, SemidirectProduct.inv_right] at this
    rw [l, this, v z' z j]

omit [NumberField F] in
theorem _root_.SectionsAndComplements.Close.Gr.IsGlobal.of_base (c : Continuous fun z => (φ z).left) (h : ∀ z y, (φ z).right (C.J y) = C.J (D.gal z y))
    (b : ∀ i, ∃ R : Grp D (C.K i) → GL (Fin (n i)) ℂ, IsParameter (C.τ i) R (ψ i) ∧ ∀ z' (z : Grp D C.k), z'.val = z.val → R z' = (φ z).left i (C.emb i (1 : Gal C.k))) :
    IsGlobal C.J ψ φ := ⟨c, h, fun i t K _ τ e => by
  obtain ⟨u, rfl⟩ := (C.emb i).surjective t
  obtain ⟨⟨u, m⟩, rfl⟩ := QuotientGroup.mk_surjective u
  obtain ⟨x, rfl⟩ := D.onto u
  obtain ⟨R, p, v⟩ := b i
  obtain ⟨c, q, p'⟩ := p.move L g (σ' := τ) (x := x) fun y => C.J.injective ((e (τ.symm y)).symm.trans (by
    rw [τ.apply_symm_apply, ← congrArg (C.emb i _) ((C.τ i).apply_symm_apply y), C.emb_apply]
    rfl))
  let y : Grp D C.k := ⟨x, m⟩
  refine ⟨_, (p'.conj_iff L g _).2 ⟨(φ y).left i (C.emb i (⟨_, m⟩ : Gal C.k)), fun _ => rfl⟩, fun z' z j => mul_inv_eq_of_eq_mul ?_⟩
  rw [v _ (y⁻¹ * z * y) ((q z').trans (by rw [j]; rfl)), ← left_mul _ _ ((fix_iff h e z).2 (j ▸ z'.2)), ← left_mul, ← map_mul, ← map_mul, mul_assoc, mul_inv_cancel_left]
  rw [(C.eq_gal_iff ⟨_, m⟩ _).1 (h y), C.act_emb]
  rfl⟩

end SectionsAndComplements.Close.Gr.Glob
