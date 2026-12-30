import Gln.Reciprocity.FontaineMazur.Extension.Symmetry
import Gln.Reciprocity.FontaineMazur.Ground.Slope.HarderNarasimhanSteps

noncomputable section

open MetricLattice

namespace FontaineMazurTheory

variable {Λ Λ' : DepthSpace}

structure NearMap (φ : DepthHom Λ Λ') (η : ℝ) (E : Bundle Λ) (F : Bundle Λ') extends BundleMap φ E F where
  slopeExcess_le : ∀ (Y : E.Lat) {S' S}, FinLE S' S → ∀ t,
    slopeExcess (lat Y).deg (sub S') (sub S) t ≤ slopeExcess Y.deg S' S t + η

@[reducible] def NearMap.toBaseChange {φ : DepthHom Λ Λ'} {E F} (b : NearMap φ 0 E F) : BaseChange φ E F where
  toBundleMap := b.toBundleMap
  lat_slopesLE {Y _ _ a} h :=
    slopesLE_of_slopeExcess_nonpos ⟨b.sub_le_sub.2 h.1, b.finDeg_sub h.2, b.finDeg_sub h.3⟩ <| by
      simpa only [h.slopeExcess_eq, add_zero] using b.slopeExcess_le Y h.finLE a

namespace Ground

structure Frame (G : Ground Λ) (φ : DepthHom Λ Λ') (η : ℝ) where
  P : Bundle Λ'
  M : Bundle Λ'
  N : Bundle Λ'
  t : Tensor M N P
  act : G.Symmetry → Embedding P P
  act_one : act 1 = .refl _
  act_mul : ∀ σ τ, act (σ * τ) = (act τ).trans (act σ)
  old : NearMap φ η G.toBundle P
  embedLeft : NearMap φ η G.toBundle M
  embedRight₂ : NearMap φ η G.toBundle N
  act_original : ∀ σ, old.Carries σ.map (act σ)
  left_embed₂ : ∀ S, t.left (embedLeft.sub S) = old.sub (G.tensor.left S)
  right_embed₂ : ∀ S, t.right (embedRight₂.sub S) = old.sub (G.tensor.right S)
  lat_embed : ∀ Y Z, t.lat (embedLeft.lat Y) (embedRight₂.lat Z) = old.lat (G.tensor.lat Y Z)

variable {G : Ground Λ} {φ : DepthHom Λ Λ'} {η : ℝ} (F : G.Frame φ η)

def Frame.OnFirst (X : F.P.Sub) : Prop :=
  ∀ σ, (F.act (.rename IndexRelabelling.even)).sub ((F.act σ).sub X) ∈ Set.range F.t.left

def Frame.OnSecond (X : F.P.Sub) : Prop :=
  ∀ σ, (F.act (.rename IndexRelabelling.odd)).sub ((F.act σ).sub X) ∈ Set.range F.t.right

end Ground

end FontaineMazurTheory
