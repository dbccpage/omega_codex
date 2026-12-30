import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTateUniqueness.ImageComparison

set_option autoImplicit false

noncomputable section

open Function Subgroup
open GeneralLinearForms.Unique (Cpt CircleCharacters act trc Piece Stable G0 Der pre)
open GeneralLinearForms.Unique.FlatP (act_apply act_act act_one)

namespace SectionsAndComplements.Close.Gr.Two.Line

variable {G H : Cpt} (i : H →ₜ* G)

theorem map_G0 {x : H} (m : x ∈ G0 H) : i x ∈ G0 G := by
  have := (map_continuous i).image_connectedComponent_subset 1 ⟨x, m, rfl⟩
  rwa [map_one] at this

theorem map_Der {x : H} (m : x ∈ Der H) : i x ∈ Der G := by
  have l : (G0 H).map i.toMonoidHom ≤ G0 G := map_le_iff_le_comap.2 fun _ => map_G0 i
  have : (Der H).map i.toMonoidHom ≤ Der G := by
    rw [GeneralLinearForms.Unique.IsoP.map_cl, map_commutator]
    exact topologicalClosure_mono (commutator_mono l l)
  exact this ⟨x, m, rfl⟩

variable {A : Subgroup G} [A.Normal] {A' : Subgroup H} [A'.Normal] (e : CircleCharacters A →* CircleCharacters A') (f : CircleCharacters A' →* CircleCharacters A) (mem : ∀ a : A', i a ∈ A)
  (he : ∀ χ (a : A'), e χ a = χ ⟨i a, mem a⟩) (inj : Injective e) (hf : ∀ h y, f (act h y) = act (i h) (f y)) {Y : Subgroup (CircleCharacters A)} {U : Subgroup G} {θ : CircleCharacters A → CircleCharacters A}
include he

theorem act_e (h : H) (χ) : act h (e χ) = e (act (i h) χ) := MonoidHom.ext fun a => by
  rw [act_apply, he, he, act_apply]
  exact congrArg χ (Subtype.ext (by simp))

include inj hf

theorem piece (cov : ∀ x ∈ G0 G, ∃ y ∈ G0 H, i y = x) {Y' : Subgroup (CircleCharacters A')} (up : ∀ y ∈ Y, e y ∈ Y') (down : ∀ y ∈ Y', f y ∈ Y) (p : Piece Y U θ) :
    Piece Y' (pre i U) fun y => e (θ (f y)) := by
  obtain ⟨U₀, u, o, n, rfl, h⟩ := p
  obtain ⟨u', n', q⟩ := GeneralLinearForms.Unique.OpenP.cyc i.toMonoidHom n
  refine ⟨_, u', o.preimage i.continuous, n', q, fun y m => ?_⟩
  obtain ⟨a, b, c, d, r⟩ := h _ (down y m)
  simp only [act_e i e mem he, hf, inj.eq_iff, ← map_mul e, map_mul f]
  refine ⟨up _ a, fun y' m' => b _ (down y' m'), fun g => c _, fun g => d _, fun T l l' x => ?_⟩
  obtain ⟨k, ρ, ir, sc⟩ := r (T.map i.toMonoidHom ⊔ U₀) le_sup_right (sup_le (map_le_iff_le_comap.2 l') le_sup_right)
    fun g t => (sup_le (map_le_iff_le_comap.2 x) d : _ ≤ GeneralLinearForms.Unique.CharacterStabilisers.fix (θ (f y))) t
  refine ⟨k, ρ.comp ⟨(i.toMonoidHom.comp T.subtype).codRestrict _ fun x => mem_sup_left ⟨x, x.2, rfl⟩, (i.continuous.comp continuous_subtype_val).subtype_mk _⟩,
    ⟨ir.1, fun M t => ir.2 M fun x g => ?_⟩, fun z x t => ?_⟩
  · obtain ⟨x, k⟩ := x
    obtain ⟨z, j, rfl⟩ := cov x g
    exact t ⟨z, l (GeneralLinearForms.Unique.CharacterStabilisers.G0_le (o.preimage i.continuous) j)⟩ j
  · rw [he]; exact sc _ _ (congrArg i t)

theorem trace_pullback_eq_of_surjective (onto : Surjective i) (st : Stable Y) (p : Piece Y U θ) {y} (m : f y ∈ Y) : trc (pre i U) (fun y => e (θ (f y))) y = e (trc U θ (f y)) := by
  obtain ⟨_, _, -, -, -, h⟩ := p
  have key (a b : H) : (i a : G ⧸ U) = i b ↔ (a : H ⧸ pre i U) = b := by rw [QuotientGroup.eq, QuotientGroup.eq, GeneralLinearForms.Unique.mem_pre, map_mul, map_inv]
  rw [trc, trc, e.map_finprod_of_injective inj]
  refine finprod_eq_of_bijective (fun x => (i x.out : G ⧸ U)) ⟨fun x x' q => ?_, fun z => ?_⟩ fun x => ?_
  · exact x.out_eq'.symm.trans (((key _ _).1 q).trans x'.out_eq')
  · obtain ⟨g, q⟩ := onto z.out
    exact ⟨g, ((key _ _).2 (QuotientGroup.out_eq' _)).trans (by rw [q, QuotientGroup.out_eq'])⟩
  · have := (h _ (st (i x.out)⁻¹ _ m)).2.2.1 _ (QuotientGroup.eq.1 (QuotientGroup.out_eq' (i x.out : G ⧸ U)))
    rw [act_act, mul_inv_cancel_right] at this
    rw [act_e i e mem he, hf, this, act_act, mul_inv_cancel_left, map_inv]

end SectionsAndComplements.Close.Gr.Two.Line
