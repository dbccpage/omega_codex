import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Sections.SectionRing

noncomputable section

namespace SteinbergRankThree.Picard

open Maass Half Lam Set Filter Topology
open Bundles (fine)
open scoped NNReal

variable [Datum] {σ : Scale} {P Γ H P' Γ' H' κ : Type} [Leaf P] [Group Γ] [MulAction Γ P] [TopologicalSpace H] [MeasureTheory.MeasureSpace H]
  [MulAction Γ H] [Leaf P'] [Group Γ'] [MulAction Γ' P'] [TopologicalSpace H'] [MeasureTheory.MeasureSpace H'] [MulAction Γ' H']
  {ν μ : Line P Γ H} {w : ℝ} {f : σ → H → P → Cl}

def Line.comap (φ : Bundles.Map P' Γ' H' P Γ H) : Line P Γ H →+ Line P' Γ' H' where
  toFun μ :=
    { factor γ z := μ.factor (φ.hom γ) (φ.leaf z)
      ω g z := μ.ω (φ.base g) (φ.leaf z)
      unit _ := (μ.unit _).comp φ.isFn
      factor_mul := by simp [μ.factor_mul, φ.leaf_smul]
      keeps := by simp [φ.leaf_smul, φ.base_smul, μ.keeps]
      step R := let ⟨R', r⟩ := φ.isFn.exists_mapsTo R; ((μ.step R').comp φ.continuous φ.measurable).map fun f (z : region P' R) => f ⟨_, r z.2⟩
      nef _ := (μ.nef _).comp φ.isFn }
  map_zero' := rfl
  map_add' _ _ := rfl

variable (φ : Bundles.Map P' Γ' H' P Γ H)

@[simp] theorem Line.comap_factor (γ z) : (μ.comap φ).factor γ z = μ.factor (φ.hom γ) (φ.leaf z) := rfl
@[simp] theorem Line.comap_ω (g z) : (μ.comap φ).ω g z = μ.ω (φ.base g) (φ.leaf z) := rfl

protected theorem IsSect.comap (h : IsSect ν μ w f) : IsSect (ν.comap φ) (μ.comap φ) w fun i g z => f i (φ.base g) (φ.leaf z) where
  toIsTimes := h.1.comp φ.continuous φ.measurable φ.isFn
  le R _ := let ⟨R', r⟩ := φ.isFn.exists_mapsTo R; (h.le R' _).mono fun _ h _ m => h _ (r m)
  smul γ g := by simpa [φ.leaf_smul, φ.base_smul] using (h.smul (φ.hom γ) (φ.base g)).comp φ.isFn

protected theorem IsPower.comap (h : IsPower ν μ w f) : IsPower (ν.comap φ) (μ.comap φ) w fun i g z => f i (φ.base g) (φ.leaf z) :=
  ⟨h.1.comap φ, fun R g => let ⟨R', r⟩ := φ.isFn.exists_mapsTo R; let ⟨n, o, c, l, _, k, h⟩ := h.power R' (φ.base g)
    ⟨n, o, c, l, _, k.comp φ.isFn, h.mono fun _ h _ m => h _ (r m)⟩⟩

protected theorem Line.Unit.comap {A} (h : ν.Unit σ μ A) : (ν.comap φ).Unit σ (μ.comap φ) (Prod.map φ.base φ.leaf ⁻¹' A) :=
  fun w o => let ⟨_, h, s⟩ := h w o; ⟨_, h.comap φ, fun x m => by simpa [units] using s (mem_preimage.1 m)⟩

protected theorem IsNet.comap {q : κ → σ → H → P → Cl} (h : IsNet μ w q) : IsNet (μ.comap φ) w fun c i g z => q c i (φ.base g) (φ.leaf z) :=
  ⟨fun c => by simpa using (h.power c).comap φ, fun x => by simpa [units] using h.cover (φ.base x.1, φ.leaf x.2)⟩

end SteinbergRankThree.Picard
