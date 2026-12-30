import Gln.Results.AllFields.SatoTateIndependence.Steps
import Gln.Results.AllFields.SatoTateIndependence.SurjectivePullback

set_option autoImplicit false

noncomputable section

open Function Subgroup
open GeneralLinearForms.Unique (Cpt CircleCharacters act trc Piece Good ann G0 IdentityComponentCentre₂ Der pre Hilbert)
open GeneralLinearForms.Unique.FlatP (act_apply act_act act_one)
open GeneralLinearForms.Unique.AbelP (cts realised mem_derived_of_forall_character_eq_one der_le act_mem_cts_of_normal)
open GeneralLinearForms.Unique.CharacterStabilisers (mem_ann G0_le)

namespace SectionsAndComplements.Close.Gr.Two
namespace Line

variable {G G₀ : Cpt} {p : G →ₜ* G₀} {s : G₀ →ₜ* G} {r : G →ₜ* G}

variable (p s r) in
structure IsProduct : Prop where
  sec (g) : p (s g) = g
  split (g) : s (p g) * r g = g
  comm (g h) : h * r g = r g * h
  conn : IsPreconnected (p.toMonoidHom.ker : Set G)

theorem exists_product (h : Splits p) : ∃ s r, IsProduct p s r := by
  obtain ⟨⟨s, sec⟩, cen, conn⟩ := h
  have c (g h : G) : h * ((s (p g))⁻¹ * g) = (s (p g))⁻¹ * g * h :=
    mem_center_iff.1 (cen (show p _ = 1 by rw [map_mul, map_inv, sec, inv_mul_cancel])) h
  refine ⟨s, ⟨.mk' (fun g => (s (p g))⁻¹ * g) fun a b => ?_, (s.continuous.comp p.continuous).inv.mul continuous_id⟩, sec, fun g => mul_inv_cancel_left _ _, c, conn⟩
  rw [map_mul, map_mul, mul_inv_rev, ← mul_assoc _ (s (p b))⁻¹, ← c]
  simp only [mul_assoc]

variable (h : IsProduct p s r)
include h

theorem p_r (g) : p (r g) = 1 := by
  have := congrArg p (h.split g)
  rwa [map_mul, h.sec, mul_eq_left] at this
theorem r_s (g) : r (s g) = 1 := by
  have := h.split (s g)
  rwa [h.sec, mul_eq_left] at this
theorem ker_G0 {t} (m : p t = 1) : t ∈ G0 G := h.conn.subset_connectedComponent (one_mem p.toMonoidHom.ker) m
theorem centralPart_mem_connectedCenter (g) : r g ∈ IdentityComponentCentre₂ G := ⟨ker_G0 h (p_r h g), fun y _ => h.comm g y⟩
theorem proj_mem_connectedCenter (a : IdentityComponentCentre₂ G) : p a ∈ IdentityComponentCentre₂ G₀ := ⟨map_G0 p a.2.1, fun y m => by
  have := congrArg p (a.2.2 _ (map_G0 s m))
  rwa [map_mul, map_mul, h.sec] at this⟩
theorem section_mem_connectedCenter (a : IdentityComponentCentre₂ G₀) : s a ∈ IdentityComponentCentre₂ G := ⟨map_G0 s a.2.1, fun y m => by
  have := congrArg s (a.2.2 _ (map_G0 p m))
  rw [map_mul, map_mul] at this
  rw [← h.split y, mul_assoc, ← h.comm, ← mul_assoc, this, mul_assoc]⟩
theorem conj (g x) : (s (p g))⁻¹ * x * s (p g) = g⁻¹ * x * g := by
  have : s (p g) = g * (r g)⁻¹ := eq_mul_inv_of_mul_eq (h.split g)
  rw [this, mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_eq_iff_eq_mul, h.comm]
  simp only [mul_assoc]

theorem hilbert (b : Hilbert G₀) : Hilbert G := by
  intro V g l η o n nm pr pw k
  have T {t} (m : p t = 1) : t ∈ V := G0_le o (ker_G0 h m)
  have mem (x) : s (p x) ∈ V ↔ x ∈ V := (V.mul_mem_cancel_right (T (p_r h x))).symm.trans (by rw [h.split])
  have one (x) : η ⟨r x, T (p_r h x)⟩ = 1 := by
    let χ (t : p.toMonoidHom.ker) : Circle := η ⟨t, T t.2⟩
    have := isPreconnected_iff_preconnectedSpace.1 h.conn
    have fi : (Set.range χ).Finite := by
      refine .of_finite_image (f := ((↑) : Circle → ℂ)) ((Polynomial.nthRootsFinset l (1 : ℂ)).finite_toSet.subset ?_) Subtype.val_injective.injOn
      rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      have c : Commute g t.1 := by
        have := h.split t
        rw [show p t = 1 from t.2, map_one, one_mul] at this
        exact this ▸ h.comm t g
      have := k ⟨t, T t.2⟩ (⟨_, pw⟩ * ⟨t, T t.2⟩ ^ l) (c.mul_pow l).symm
      rw [map_mul, k 1 ⟨_, pw⟩ (congrArg (· ^ l) (mul_one g).symm), one_mul, map_pow] at this
      rw [Finset.mem_coe, Polynomial.mem_nthRootsFinset pr.pos, ← Circle.coe_pow, this]; rfl
    exact fi.countable.isTotallyDisconnected _ subset_rfl (isPreconnected_range (η.continuous.comp (continuous_subtype_val.subtype_mk _))) ⟨⟨r x, p_r h x⟩, rfl⟩ ⟨1, map_one η⟩
  let j : pre s V →ₜ* V := ⟨s.toMonoidHom.subgroupComap V, (s.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let q : V →ₜ* pre s V := ⟨(p.toMonoidHom.comp V.subtype).codRestrict _ fun x => (mem x).2 x.2, (p.continuous.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨ψ, f⟩ := b (pre s V) (p g) l (η.comp j) (o.preimage s.continuous) (fun x => by
      have := (mem (g * s x * g⁻¹)).trans (n (s x))
      rwa [map_mul p, map_mul p, map_inv p, h.sec] at this) (mt (mem g).1 nm) pr (map_pow p g l ▸ (mem _).2 pw) fun y x c =>
    k ((⟨r g, T (p_r h g)⟩ : V)⁻¹ * j y) (j x) (by
      show s x.1 = (g * ((r g)⁻¹ * s y.1)) ^ l
      rw [c, map_pow, map_mul, eq_mul_inv_of_mul_eq (h.split g), mul_assoc])
  refine ⟨ψ.comp q, fun y x c => .trans ?_ (f (q y) (q x) ((congrArg p c).trans (by rw [map_mul, map_mul, map_inv]; rfl)))⟩
  rw [show y = j (q y) * ⟨r y, T (p_r h y)⟩ from Subtype.ext (h.split y).symm, map_mul, one, mul_one]
  exact congrArg (fun z => η (j z)) (Subtype.ext (show p y.1 = p (s (p y.1) * r y.1) by rw [h.split]))

theorem abel [(IdentityComponentCentre₂ G).Normal] [(IdentityComponentCentre₂ G₀).Normal] {X : Subgroup (CircleCharacters (IdentityComponentCentre₂ G₀))} (g : Good X) (a : ann X = IdentityComponentCentre₂ G₀ ⊓ Der G₀) :
    ∃ X : Subgroup (CircleCharacters (IdentityComponentCentre₂ G)), Good X ∧ ann X = IdentityComponentCentre₂ G ⊓ Der G := by
  classical
  obtain ⟨-, -, ct, loc⟩ := g
  let P : IdentityComponentCentre₂ G →ₜ* IdentityComponentCentre₂ G₀ := ⟨(p.toMonoidHom.comp (IdentityComponentCentre₂ G).subtype).codRestrict _ (proj_mem_connectedCenter h), (p.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let S : IdentityComponentCentre₂ G₀ →* IdentityComponentCentre₂ G := (s.toMonoidHom.comp (IdentityComponentCentre₂ G₀).subtype).codRestrict _ (section_mem_connectedCenter h)
  let R : G →ₜ* IdentityComponentCentre₂ G := ⟨r.toMonoidHom.codRestrict _ (centralPart_mem_connectedCenter h), r.continuous.subtype_mk _⟩
  let e : CircleCharacters (IdentityComponentCentre₂ G₀) →* CircleCharacters (IdentityComponentCentre₂ G) := .mk' (fun χ => χ.comp P.toMonoidHom) fun _ _ => rfl
  let f : CircleCharacters (IdentityComponentCentre₂ G) →* CircleCharacters (IdentityComponentCentre₂ G₀) := .mk' (fun χ => χ.comp S) fun _ _ => rfl
  let t (V : Subgroup G) (y : CircleCharacters (IdentityComponentCentre₂ G)) : CircleCharacters V := y.comp (R.toMonoidHom.comp V.subtype)
  have tc (V) {y} (c : y ∈ cts (IdentityComponentCentre₂ G)) : t V y ∈ cts V := Continuous.comp (g := y) c (R.continuous.comp continuous_subtype_val)
  have fe (χ) : f (e χ) = χ := MonoidHom.ext fun x => congrArg χ (Subtype.ext (h.sec x))
  have ft (y) : f (t _ y) = 1 := MonoidHom.ext fun x => (congrArg y (Subtype.ext (r_s h x))).trans y.map_one
  have sp (y) : t _ y * e (f y) = y := MonoidHom.ext fun x => (y.map_mul _ _).symm.trans (congrArg y (Subtype.ext ((h.comm x _).symm.trans (h.split x))))
  have hf (u y) : f (act u y) = act (p u) (f y) := MonoidHom.ext fun x => congrArg y (Subtype.ext (show u⁻¹ * s x * u⁻¹⁻¹ = s ((p u)⁻¹ * x * (p u)⁻¹⁻¹) by
    rw [inv_inv, inv_inv, map_mul, map_mul, map_inv, conj h]))
  have t1 (u y) : act u (t (IdentityComponentCentre₂ G) y) = t _ y := MonoidHom.ext fun x => congrArg y (Subtype.ext (show r (u⁻¹ * x * u⁻¹⁻¹) = r x by
    rw [map_mul, map_mul, map_inv r u⁻¹, ← h.comm, mul_inv_cancel_right]))
  have t2 (u y) : t (IdentityComponentCentre₂ G) (act u y) = t _ y := MonoidHom.ext fun x => congrArg y (Subtype.ext (show u⁻¹ * r x * u⁻¹⁻¹ = r x by rw [h.comm, mul_inv_cancel_right]))
  have inj : Injective e := LeftInverse.injective fe
  have up {Y} (l : Y ≤ X) (y) (m : y ∈ Y) : e y ∈ cts (IdentityComponentCentre₂ G) ⊓ Y.comap f := ⟨(ct y (l m)).comp P.continuous, show f (e y) ∈ Y by rwa [fe]⟩
  have tm (Y : Subgroup _) {y} (c : y ∈ cts (IdentityComponentCentre₂ G)) : t _ y ∈ cts (IdentityComponentCentre₂ G) ⊓ Y.comap f := ⟨tc _ c, show f _ ∈ Y from ft y ▸ one_mem Y⟩
  refine ⟨cts _ ⊓ X.comap f, ⟨isClosed_connectedComponent.inter (Set.isClosed_centralizer _), le_rfl, fun χ m => m.1, fun z hz => ?_⟩, le_antisymm ?_ fun x m => ?_⟩
  · obtain ⟨Y, l, hY, st, n, U, θ, pc, pr⟩ := loc (z.image f) (Finset.forall_mem_image.2 fun χ m => (hz χ m).2)
    refine ⟨cts _ ⊓ Y.comap f, inf_le_inf_left _ (comap_mono l), fun χ m => ⟨(hz χ m).1, hY _ (Finset.mem_image_of_mem _ m)⟩,
      fun u y m => ⟨act_mem_cts_of_normal u m.1, show f _ ∈ Y from hf u y ▸ st _ _ m.2⟩, n + 1, Fin.cons ⊤ fun k => pre p (U k), Fin.cons (t _) fun k y => e (θ k (f y)),
      Fin.cases ⟨⊤, 1, isOpen_univ, fun _ => Iff.rfl, (sup_top_eq _).symm, fun y m => ⟨tm Y m.1, fun _ _ => rfl, fun u _ => (t2 u y).trans (t1 u y).symm, fun u _ => t1 u y,
        fun V _ _ _ => realised (t V y) (tc V m.1) fun _ _ q => congrArg (fun w => y (R w)) q⟩⟩ fun k =>
        piece p e f (proj_mem_connectedCenter h) (fun _ _ => rfl) inj hf (fun x m => ⟨s x, map_G0 s m, h.sec x⟩) (up l) (fun _ m => m.2) (pc k), fun y m => ?_⟩
    have : Unique (G ⧸ (⊤ : Subgroup G)) := @uniqueOfSubsingleton _ QuotientGroup.subsingleton_quotient_top (1 : G)
    rw [Fin.prod_univ_succ]
    refine (congrArg₂ (· * ·) ((finprod_unique (α := G ⧸ (⊤ : Subgroup G)) _).trans ((t1 _ _).trans (t2 _ y))) ((Finset.prod_congr rfl fun k _ =>
      trace_pullback_eq_of_surjective p e f (proj_mem_connectedCenter h) (fun _ _ => rfl) inj hf (RightInverse.surjective h.sec) st (pc k) m.2).trans ?_)).trans (sp y)
    rw [← map_prod, pr _ m.2]
  · rintro _ ⟨x, m, rfl⟩
    have m := mem_ann.1 ⟨x, m, rfl⟩
    have d : p x ∈ Der G₀ := (a.le ((mem_ann (a := P x)).2 fun χ k => m _ (up le_rfl χ k))).2
    exact ⟨x.2, show x.1 ∈ Der G from h.split x ▸ mul_mem (map_Der s d) (mem_derived_of_forall_character_eq_one ⟨r x, (centralPart_mem_connectedCenter h x).1⟩ fun χ c => m _ (tm X (GeneralLinearForms.Unique.AbelP.res_mem inf_le_left c)))⟩
  · refine (mem_ann (a := ⟨x, m.1⟩)).2 fun y k => ?_
    obtain ⟨b, q, rfl⟩ := der_le (tc (G0 G) k.1) m.2
    rw [← sp y]
    exact (congrArg₂ (· * ·) q ((mem_ann (a := P ⟨_, m.1⟩)).1 (a.ge ⟨(P _).2, map_Der p m.2⟩) _ k.2)).trans (mul_one 1)

end Line

theorem s_line : St_line := fun _ G₀ _ sp a => by
  obtain ⟨s, r, h⟩ := Line.exists_product sp
  have := (GeneralLinearForms.Unique.t_centre.2 G₀).1
  obtain ⟨X, g, e⟩ := a.1
  exact ⟨Line.abel h g e, Line.hilbert h a.2⟩

end SectionsAndComplements.Close.Gr.Two
