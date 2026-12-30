import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.GraphPoints
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.CurveOverCurve
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Bands.Equation
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Laurent Maass Lin.Sub Filter Topology Powers Closed
open Grand (Arith thetaCode)
open Grand.Far (Const)
variable {L L' Ω : Lin} [World L] [Arith L] [World L'] [Sheaves L'] [Places L'] [Tensor Ω] [Complete Ω] {Z : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z}
  (R : Realisation N L') {ι : Type} [Finite ι] {k : SubField Ω}
local notation "𝔽" => CoverField.of N
local notation "𝔸" => funs R.curve

def old : SitedFieldEmbedding (𝔽).lin (𝔸).lin := (R.ext.toFieldEmbedding.comp (𝔽).incl).codRestrict _ fun _ _ A => R.alg ((𝔽).field.incl_mem A)

@[simp] theorem incl_eq_ext_incl (A : (𝔽).lin.Sub ι) : (𝔸).incl (old R A) = R.ext ((𝔽).incl A) := SitedFieldEmbedding.incl_codRestrict ..

theorem const_compatibility (C : (Const L).Sub ι) : scalars R.curve (old R ((𝔽).const C)) :=
  (congrArg (R.curve.C ·) (incl_eq_ext_incl ..)).mpr (R.const ((𝔽).incl_const C ▸ (constants L).incl_mem C))

theorem translate_const (u) {X : (𝔸).lin.Sub ι} (h : scalars R.curve X) : translate R.curve u X = X := (𝔸).incl.eq_iff.1 ((incl_translate ..).trans (R.curve.tr_const h))

theorem translate_of_act_incl {u} {A B : (𝔽).lin.Sub ι} (h : N.act u ((𝔽).incl A) = (𝔽).incl B) : translate R.curve u (old R A) = old R B :=
  (𝔸).incl.eq_iff.1 (by rw [incl_translate, incl_eq_ext_incl, incl_eq_ext_incl, R.tr_ext ((𝔽).field.incl_mem A), h])

theorem mem_scalars_sup_range (X : (𝔸).lin.Sub ι) : (scalars R.curve ⊔ (old R).range) X := by
  obtain ⟨_, q, e⟩ := R.curve.alg_le (P := ((scalars R.curve ⊔ (old R).range).image (𝔸).incl).toClass) (SubField.closed _)
    (fun _ _ X x => by obtain ⟨X, rfl⟩ := (𝔸).exists_incl (R.curve.alg_of_const x); exact ⟨X, SubField.sup_left x, rfl⟩) (fun g z => by
      obtain ⟨A, m, e⟩ := R.code
      obtain ⟨B, h⟩ := (𝔽).field.exists_incl (N.act.mem z m)
      exact ⟨_, SubField.sup_right ((old R).range_self (perm g B)), by rw [SitedFieldEmbedding.map_perm, SitedFieldEmbedding.map_perm, incl_eq_ext_incl, e, ← h]⟩) ((𝔸).incl_mem X)
  exact (𝔸).incl.eq_iff.1 e ▸ q

theorem isLeg_scalars_of_rich (rich : (Bands.consts R.curve).Rich) : IsLeg (scalars R.curve) (old R) :=
  ⟨rich.preimage fun _ _ _ x => (SitedFieldEmbedding.range_apply _).2 ((𝔸).exists_incl (R.curve.alg_of_const x)), const_compatibility R, fun t A X x => by
    obtain ⟨z, -, -, h⟩ := Closed.exists_flow N
    rw [← (translate R.curve (z t)).rk_eq (old R A ⊓ X), Hom.map_inf, translate_const R _ x, translate_of_act_incl R (h t A)]⟩

structure ContainsCurveConstants (R : Realisation N L') (k : SubField Ω) (σ : SitedFieldEmbedding (CoverField.of N).Sq Ω) where
  rich : (Bands.consts R.curve).Rich
  generic : Closed.IsGeneric k σ
  gen : k ⊔ σ.range = ⊤
  j : PartialFieldEmb (scalars R.curve) Ω
  mem {ι : Type} [Finite ι] {X : (funs R.curve).lin.Sub ι} : scalars R.curve X → k (j X)
  const {ι : Type} [Finite ι] (C : (Const L).Sub ι) : j (old R ((CoverField.of N).const C)) = σ ((CoverField.of N).sqConst C)

namespace ContainsCurveConstants
variable {R} {σ : SitedFieldEmbedding (CoverField.of N).Sq Ω} (H : ContainsCurveConstants R k σ)

theorem exists_leg (b) : ∃ a : SitedFieldEmbedding (𝔸).lin Ω, ∀ ⦃ι : Type⦄ [Finite ι], (∀ X : (𝔸).lin.Sub ι, scalars R.curve X → a X = H.j X) ∧
    ∀ A : (𝔽).lin.Sub ι, a (old R A) = σ (Closed.leg 𝔽 b A) :=
  let ⟨τ, x, y, _⟩ := exists_sup (old R) H.j (σ.comp (Closed.leg 𝔽 b)) fun _ _ A _ x =>
    (isLeg_scalars_of_rich R H.rich).unique (by simp [H.const]) A x ((H.generic.isLeg b).rk_eq · A (H.mem x))
  ⟨τ.after (.id _) fun _ _ => mem_scalars_sup_range R, fun ι _ => ⟨@x ι _, @y ι _⟩⟩

def leg (b : Bool) : SitedFieldEmbedding (𝔸).lin Ω := (H.exists_leg b).choose

theorem leg_const (b) {X : (𝔸).lin.Sub ι} : scalars R.curve X → H.leg b X = H.j X := ((H.exists_leg b).choose_spec (ι := ι)).1 X

@[simp] theorem leg_eq_closed_leg (b) (A : (𝔽).lin.Sub ι) : H.leg b (old R A) = σ (Closed.leg 𝔽 b A) := ((H.exists_leg b).choose_spec (ι := ι)).2 A

theorem translates {τ : SitedFieldEmbedding Ω Ω} {b u} (fix : k ≤ .equalizer τ (.id Ω))
    (h : ∀ ⦃ι : Type⦄ [Finite ι] (A : (𝔽).lin.Sub ι), ∃ B, N.act u ((𝔽).incl A) = (𝔽).incl B ∧ τ (σ (Closed.leg 𝔽 b A)) = σ (Closed.leg 𝔽 b B)) (Y : (𝔸).lin.Sub ι) :
    τ (H.leg b Y) = H.leg b (translate R.curve u Y) := by
  suffices scalars R.curve ⊔ (old R).range ≤ .equalizer (τ.comp (H.leg b)) ((H.leg b).comp (translate R.curve u)) from this (mem_scalars_sup_range R Y)
  refine sup_le (fun _ _ X x => ?_) ((SitedFieldEmbedding.range_le _).2 fun _ _ A => ?_) <;> change τ (H.leg b _) = H.leg b (translate R.curve u _)
  · rw [translate_const R u x, H.leg_const b x]; exact fix (H.mem x)
  · obtain ⟨B, x, y⟩ := h A; rwa [translate_of_act_incl R x, leg_eq_closed_leg, leg_eq_closed_leg]

abbrev doubled : Doubled Ω R.curve where
  k := k
  leg := H.leg
  packs := (isLeg_scalars_of_rich R H.rich).rich.packings
  const x := by simp [H.leg_const _ x, H.mem x]
  gen := top_unique <| H.gen.ge.trans <| sup_le (le_sup_of_le_left le_sup_left) <| range_le_of_legs fun b _ _ A => by
    rw [← H.leg_eq_closed_leg]; cases b
    exacts [SubField.sup_left (SubField.sup_right (SitedFieldEmbedding.range_self ..)), SubField.sup_right (SitedFieldEmbedding.range_self ..)]
  slide t := by
    obtain ⟨z, pos, -, e⟩ := Closed.exists_flow N
    have h := H.generic.isLeg_sup true
    let τ := (h.flow t).after (.id Ω) fun _ _ X => ((sup_legs k σ true).trans H.gen).ge trivial
    have fix : k ≤ .equalizer τ (.id Ω) := fun _ _ _ x => h.flow_const t (SubField.sup_left x)
    exact ⟨z t, τ, pos t, sup_le fix ((SitedFieldEmbedding.range_le _).2 fun _ _ Y => (H.translates fix (fun _ _ A => ⟨A, N.act.one_apply ((𝔽).field.incl_mem A),
      h.flow_const t (SubField.sup_right ((σ.comp _).range_self A))⟩) Y).trans (by simp)), H.translates fix fun _ _ A => ⟨_, e t A, h.flow_leg t A⟩⟩

end ContainsCurveConstants
end FormsAsCovers.Summit.Prime
