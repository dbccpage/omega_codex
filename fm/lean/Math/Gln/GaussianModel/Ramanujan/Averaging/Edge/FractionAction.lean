import Gln.GaussianModel.Ramanujan.Averaging.Edge.Defs
import Gln.GaussianModel.Ramanujan.Averaging.Edge.Charts

noncomputable section
namespace RamanujanBound.Average.Edge
open CategoryTheory Limits Variety

variable {k R : Type} [Field k] {X : Variety k} [CommRing R] [Algebra k R] {s : ℕ} (L : Fin s → X.System (Fin 2)) (I : Ideal X.A) (ι : X.A →+* R)

def units : Submonoid X.Form where
  carrier := {a | UnitOn L I a.val}
  one_mem' z _ _ := z.ideal.one_notMem
  mul_mem' a b z h g := z.isPrime.mul_notMem (a z h g) (b z h g)

structure IsFibre : Prop where
  commutes (c : k) : ι (algebraMap k X.A c) = algebraMap k R c
  unit {a : X.Form} : a ∈ units L I → IsUnit (ι a.val)
  surj (r : R) : ∃ a ∈ units L I, ∃ x, ι a.val * r = ι x
  ker {x : X.A} : ι x = 0 ↔ ∃ a ∈ units L I, a.val * x ∈ I

variable {L I ι} {C : Type*} [Category C] [Abelian C] {J : GrMod X.deg C} {a b d g : X.G} {x : X.A} {r r' : R} {u : X.Form}

theorem cancel (hJ : IsJets L I J) (hu : u ∈ units L I) {T : C} {f f' : T ⟶ J.obj b}
    (h : f ≫ J.act b (b + u.deg) u.val = f' ≫ J.act b (b + u.deg) u.val) : f = f' :=
  have := hJ.isIso (a := b) (b := b + u.deg) (by simpa using u.mem) hu
  (cancel_mono _).1 h

theorem mem_next (u : X.Form) (b : X.G) : u.val ∈ X.deg (b + u.deg - b) := by simpa using u.mem

namespace IsFibre
variable (h : IsFibre L I ι) (hJ : IsJets L I J)
include h

theorem eq_zero (hx : x ∈ I) : ι x = 0 := h.ker.2 ⟨1, Submonoid.one_mem _, by simpa⟩

theorem unitOn (hx : IsUnit (ι x)) : UnitOn L I x := fun z hz g m => by
  obtain ⟨r, hr⟩ := hx.exists_right_inv
  obtain ⟨a, ha, y, e⟩ := h.surj r
  obtain ⟨b, hb, q⟩ := (h.ker (x := x * y - a.val)).1 (by rw [map_sub, map_mul]; linear_combination ι a.val * hr - ι x * e)
  exact ha z hz g ((Submodule.sub_mem_iff_right _ (z.ideal.mul_mem_right y m)).1 ((z.isPrime.mem_or_mem (hz q)).resolve_left (hb z hz g)))

theorem exists_num (hr : r ∈ loc k ι (units L I) g) : ∃ a ∈ units L I, ∃ x ∈ X.deg (g + a.deg), ι a.val * r = ι x := by
  obtain ⟨a, ha, m⟩ := hr
  obtain ⟨x, hx, e⟩ := (Submodule.span_le (p := (X.deg (g + a.deg)).map (AlgHom.mk ι h.commutes).toLinearMap)).2 subset_rfl m
  exact ⟨a, ha, x, hx, e.symm⟩

theorem inv_mem (hr : r ∈ loc k ι (units L I) g) (e : r * r' = 1) : r' ∈ loc k ι (units L I) (-g) := by
  obtain ⟨a, ha, x, hx, q⟩ := h.exists_num hr
  refine ⟨⟨_, x, hx⟩, h.unitOn (q ▸ (h.unit ha).mul (.of_mul_eq_one _ e)), ?_⟩
  simpa [← q, mul_assoc, e] using mem_forms (F := k) (ι := ι) a.mem

include hJ

theorem act_congr {y : X.A} (e : ι x = ι y) : J.act a b x = J.act a b y := by
  obtain ⟨u, hu, m⟩ := (h.ker (x := x - y)).1 (by simp [e])
  exact cancel hJ hu (by simpa [J.act_comp' (mem_next u b), mul_sub, sub_eq_zero] using hJ.kills a (b + u.deg) _ m)

theorem exists_ev (a b : X.G) (r : R) : ∃ f : J.obj a ⟶ J.obj b, ∀ {d y x}, y ∈ X.deg (d - b) → ι y * r = ι x → f ≫ J.act b d y = J.act a d x := by
  obtain ⟨u, hu, w, e⟩ := h.surj r
  have := hJ.isIso (mem_next u b) hu
  refine ⟨J.act a _ w ≫ inv (J.act b (b + u.deg) u.val), fun {d y x} hy q => cancel hJ hu ?_⟩
  simp only [Category.assoc]
  rw [J.act_comp hy, mul_comm, ← J.act_comp (mem_next u b), IsIso.inv_hom_id_assoc, J.act_comp' (mem_next u d), J.act_comp' (by simpa)]
  exact h.act_congr hJ (by rw [map_mul, map_mul, ← e, ← q, mul_left_comm])

def ev (a b : X.G) : R →+ (J.obj a ⟶ J.obj b) := .mk' (fun r => (h.exists_ev hJ a b r).choose) fun r r' => by
  obtain ⟨u, hu, x, e⟩ := h.surj r
  obtain ⟨v, hv, y, e'⟩ := h.surj r'
  have q : ι (u * v).val * r = ι (v.val * x) := by simp [← e]; ring
  have q' : ι (u * v).val * r' = ι (u.val * y) := by simp [← e']; ring
  refine cancel hJ (Submonoid.mul_mem _ hu hv) ?_
  rw [Preadditive.add_comp, (h.exists_ev hJ a b r).choose_spec (mem_next ..) q, (h.exists_ev hJ a b r').choose_spec (mem_next ..) q', ← map_add]
  exact (h.exists_ev hJ a b _).choose_spec (mem_next ..) (by rw [mul_add, q, q', map_add])

theorem ev_spec {y : X.A} (hy : y ∈ X.deg (d - b)) (e : ι y * r = ι x) : h.ev hJ a b r ≫ J.act b d y = J.act a d x :=
  (h.exists_ev hJ a b r).choose_spec hy e

theorem ev_form : h.ev hJ a b (ι x) = J.act a b x := by
  simpa using h.ev_spec hJ (a := a) (b := b) (d := b) (y := 1) (r := ι x) (x := x) (by simpa using X.one_mem) (by simp)

@[reassoc] theorem act_ev (hx : x ∈ X.deg (b - a)) : J.act a b x ≫ h.ev hJ b d r = h.ev hJ a d (ι x * r) := by
  obtain ⟨u, hu, y, e⟩ := h.surj r
  refine cancel hJ hu ?_
  rw [Category.assoc, h.ev_spec hJ (mem_next ..) e, J.act_comp hx, h.ev_spec hJ (mem_next ..)]
  simp [← e]; ring

theorem ev_act (hx : x ∈ X.deg (d - b)) : h.ev hJ a b r ≫ J.act b d x = h.ev hJ a d (ι x * r) := by
  obtain ⟨u, hu, y, e⟩ := h.surj (ι x * r)
  refine cancel hJ hu ?_
  rw [Category.assoc, h.ev_spec hJ (mem_next ..) e, J.act_comp hx, h.ev_spec hJ (X.mul_mem u.mem hx)]
  simp [← e]; ring

theorem ev_mul (hr : r ∈ loc k ι (units L I) 0) : h.ev hJ a b (r * r') = h.ev hJ a b r' ≫ h.ev hJ b b r := by
  obtain ⟨u, hu, x, hx, e⟩ := h.exists_num hr
  refine cancel hJ hu ?_
  rw [Category.assoc, h.ev_spec hJ (mem_next ..) e, h.ev_act hJ (mem_next ..), h.ev_act hJ (by simpa using hx), ← mul_assoc, e]

theorem frac_eq (f : Frac L I b) (e : ι f.den * r = ι f.num) : hJ.frac f = h.ev hJ b 0 r := by
  rw [IsJets.frac, ← h.ev_spec hJ (b := 0) (by simpa using f.den_mem) e]; simp

end IsFibre

variable (L I) in
structure Model (i : Fin s) where
  F : Type
  R : Type
  [field : Field F]
  [ring : CommRing R]
  [algF : Algebra k F]
  [algR : Algebra k R]
  [alg : Algebra F R]
  [tower : IsScalarTower k F R]
  ι : X.A →+* R
  fibre : IsFibre L I ι
  τ : {j // j ≠ i} → F
  line (j : {j // j ≠ i}) : ι ((L j).val 1) = τ j • ι ((L j).val 0)
  gen (d : F) : d ∈ IntermediateField.adjoin k (.range τ)
  curve : Curve F ι
  ample (g : X.G) : ∀ᶠ n : ℕ in .atTop, ∃ x ∈ X.deg (g + n • curve.a.deg), UnitOn L I x

namespace Model
attribute [instance] field ring algF algR alg tower
variable {i : Fin s} (M : Model L I i) (hJ : IsJets L I J)

theorem const_mem (d : M.F) : algebraMap M.F M.R d ∈ loc k M.ι (units L I) 0 := by
  induction M.gen d using IntermediateField.adjoin_induction with
  | mem _ h =>
    obtain ⟨j, rfl⟩ := h
    refine ⟨(L j).form 0, fun z _ g m => MvPolynomial.X_ne_zero (R := k) (j.1, (0 : Fin 2)) ?_, ?_⟩
    · exact g ⟨_, _, MvPolynomial.isWeightedHomogeneous_X k _ (j.1, 0)⟩ (by simpa using m)
    · simpa [M.line, Algebra.smul_def, mul_comm] using mem_forms (F := k) (ι := M.ι) ((L j).mem 1)
  | algebraMap c => rw [← IsScalarTower.algebraMap_apply, ← M.fibre.commutes]; exact mem_loc (SetLike.algebraMap_mem_graded ..)
  | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
  | mul _ _ _ _ a b => rw [map_mul]; exact loc_mul a b
  | inv d _ a =>
    obtain rfl | n := eq_or_ne d 0
    · simp
    · simpa using M.fibre.inv_mem a (r' := algebraMap _ _ d⁻¹) (by simp [← map_mul, n])

theorem loc_le {r : M.R} (hr : r ∈ loc M.F M.ι M.curve.A g) : r ∈ loc k M.ι (units L I) g := by
  have key {g r} (h : r ∈ forms M.F M.ι g) : r ∈ loc k M.ι (units L I) g := by
    induction h using Submodule.span_induction with
    | mem _ h => obtain ⟨x, hx, rfl⟩ := h; exact mem_loc hx
    | zero => exact zero_mem _
    | add _ _ _ _ a b => exact add_mem a b
    | smul d _ _ a => rw [Algebra.smul_def]; exact loc_mul (M.const_mem d) a
  obtain ⟨_, ⟨n, rfl⟩, m⟩ := hr
  obtain ⟨v, hv⟩ := (M.curve.unit_a.pow n).exists_right_inv
  simpa [← mul_assoc, mul_comm v (_ ^ _), hv] using loc_mul (l := g) (M.fibre.inv_mem (r' := v) (mem_loc (M.curve.a ^ n).mem) (by simpa)) (key m)

def θ : M.F →+* End (J.obj 0) where
  toFun d := M.fibre.ev hJ 0 0 (algebraMap _ _ d)
  map_one' := by simpa using M.fibre.ev_form hJ (a := 0) (b := 0) (x := 1)
  map_mul' c d := by rw [map_mul]; exact M.fibre.ev_mul hJ (M.const_mem c)
  map_zero' := by rw [map_zero, map_zero]
  map_add' c d := by rw [map_add, map_add]

@[reassoc] theorem ev_smul (d : M.F) (r : M.R) : M.fibre.ev hJ b 0 (d • r) = M.fibre.ev hJ b 0 r ≫ M.θ hJ d := by
  rw [Algebra.smul_def]; exact M.fibre.ev_mul hJ (M.const_mem d)

theorem isCoord (j : {j // j ≠ i}) : IsCoord (L j) J (M.θ hJ (M.τ j)) :=
  M.fibre.ev_spec hJ (by simpa using (L j).mem 0) (by rw [M.line, Algebra.smul_def, mul_comm])

variable {K : Type} [Field K] [Algebra k K] [Linear K C]

theorem θ_scalar (h : Scalar K J) (c : k) : @Eq (J.obj 0 ⟶ J.obj 0) (M.θ hJ (algebraMap k _ c)) (algebraMap k K c • 𝟙 _) := by
  rw [← h, ← M.fibre.ev_form hJ, M.fibre.commutes, IsScalarTower.algebraMap_apply k M.F M.R]; rfl

theorem θ_comm {J' : GrMod X.deg C} (hJ' : IsJets L I J') (h : Scalar K J) (h' : Scalar K J') {φ : J.obj 0 ⟶ J'.obj 0}
    (hφ : ∀ j ≠ i, ∀ t t', IsCoord (L j) J t → IsCoord (L j) J' t' → t ≫ φ = φ ≫ t') (d : M.F) : M.θ hJ d ≫ φ = φ ≫ M.θ hJ' d := by
  induction M.gen d using IntermediateField.adjoin_induction with
  | mem _ h => obtain ⟨j, rfl⟩ := h; exact hφ j j.2 _ _ (M.isCoord hJ j) (M.isCoord hJ' j)
  | algebraMap c => rw [M.θ_scalar hJ h, M.θ_scalar hJ' h']; simp
  | add _ _ _ _ a b => rw [map_add, map_add]; exact (Preadditive.add_comp ..).trans (congr($a + $b).trans (Preadditive.comp_add ..).symm)
  | mul _ _ _ _ a b => rw [map_mul, map_mul, End.mul_def, End.mul_def, Category.assoc, a, reassoc_of% b]
  | inv d _ a =>
    obtain rfl | n := eq_or_ne d 0
    · rwa [inv_zero]
    have e : M.θ hJ d⁻¹ ≫ M.θ hJ d = 𝟙 _ := map_mul_eq_one (M.θ hJ) (mul_inv_cancel₀ n)
    have e' : M.θ hJ' d ≫ M.θ hJ' d⁻¹ = 𝟙 _ := map_mul_eq_one (M.θ hJ') (inv_mul_cancel₀ n)
    simpa [reassoc_of% e, e'] using (M.θ hJ d⁻¹ ≫= a =≫ M.θ hJ' d⁻¹).symm

end Model
end RamanujanBound.Average.Edge
