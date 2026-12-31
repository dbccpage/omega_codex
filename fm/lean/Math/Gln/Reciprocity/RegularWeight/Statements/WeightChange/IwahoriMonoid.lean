import Mathlib

noncomputable section
namespace ChangeOfWeight

structure LocalDataAtP (O : Type) [CommRing O] : Type 1 where
  m : ℕ
  Op : Type
  [cr : CommRing Op]
  ϖp : Op
  Emb : Type
  [ft : Fintype Emb]
  [de : DecidableEq Emb]
  τ : Emb → Op →+* O
attribute [instance] LocalDataAtP.cr LocalDataAtP.ft LocalDataAtP.de

section
variable {O : Type} [CommRing O] (L : LocalDataAtP O)
abbrev LocalDataAtP.IntegralMatrix₂ : Type := Matrix (Fin L.m) (Fin L.m) L.Op
def LocalDataAtP.IwahoriSet₂ : Set L.IntegralMatrix₂ := {g | IsUnit g.det ∧ ∀ i j : Fin L.m, j < i → g i j ∈ Ideal.span {L.ϖp}}
def LocalDataAtP.TpS : Set L.IntegralMatrix₂ := {g | ∃ (d : Fin L.m → L.Op) (k : ℕ), (∀ i j : Fin L.m, i ≤ j → d j ∣ d i) ∧
  (∀ i, d i ∣ L.ϖp ^ k) ∧ g = Matrix.diagonal d}
def LocalDataAtP.IwahoriTorusMonoid : Submonoid L.IntegralMatrix₂ := Submonoid.closure (L.IwahoriSet₂ ∪ L.TpS)
def LocalDataAtP.DcR (δ δ' : L.IwahoriTorusMonoid) : Prop := ∃ k ∈ L.IwahoriSet₂, ∃ k' ∈ L.IwahoriSet₂, (δ' : L.IntegralMatrix₂) = k * δ * k'
def LocalDataAtP.IwahoriDoubleCoset₃ : Type := Quot L.DcR
instance LocalDataAtP.dcOne : One L.IwahoriDoubleCoset₃ := ⟨Quot.mk _ 1⟩
def LocalDataAtP.cls (δ : L.IwahoriTorusMonoid) : L.IwahoriDoubleCoset₃ := Quot.mk _ δ
def LocalDataAtP.t0 : L.IntegralMatrix₂ := Matrix.diagonal fun i => L.ϖp ^ (L.m - 1 - (i : ℕ))
theorem LocalDataAtP.t0_mem : L.t0 ∈ L.IwahoriTorusMonoid :=
  Submonoid.subset_closure (Or.inr ⟨fun i => L.ϖp ^ (L.m - 1 - (i : ℕ)), L.m - 1, fun i j h =>
    pow_dvd_pow _ (Nat.sub_le_sub_left h _), fun i => pow_dvd_pow _ (Nat.sub_le _ _), rfl⟩)
def LocalDataAtP.t0c : L.IwahoriDoubleCoset₃ := L.cls ⟨L.t0, L.t0_mem⟩
end
end ChangeOfWeight
