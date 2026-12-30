import Gln.GaussianModel.QuaternionForms.Disc.Scaling
import Gln.GaussianModel.QuaternionForms.Disc.Group.Theorems
import Gln.GaussianModel.QuaternionForms.Rings.Main
import Gln.GaussianModel.QuaternionForms.Rings.Tensor.Results
import Gln.GaussianModel.QuaternionForms.Rings.PowerSeries.Main
import Gln.GaussianModel.QuaternionForms.Rings.Weierstrass.Main
import Gln.GaussianModel.QuaternionForms.Length.Theorems
import Gln.GaussianModel.QuaternionForms.Spectral.Main
import Gln.GaussianModel.QuaternionForms.Specialisation.Subfield.Defs

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal PowerSeries

variable {F E D R A ι : Type} [VField F] [VField E] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [NRing R]
  {c : Const F →ᵣ R} {n : ℕ}

variable (F ι) in
def ConfigurationRing : Type := RTensor fun _ : ι => 𝒪.ofConst F

namespace ConfigurationRing

instance : NRing (ConfigurationRing F ι) := inferInstanceAs (NRing (RTensor _))

variable (F ι) in
def base : Const F →ᵣ ConfigurationRing F ι := RTensor.base _

variable (F) in
def var (i : ι) : Point (base F ι) := ⟨RTensor.inj (fun _ : ι => 𝒪.ofConst F) i, RTensor.inj_base _ i⟩

def lift (x : ι → Point c) : ConfigurationRing F ι →ᵣ R := RTensor.lift c (fun i => (x i).hom) fun i => (x i).const

@[simp] theorem lift_base (x : ι → Point c) (a) : lift x (base F ι a) = c a := RTensor.lift_base ..
@[simp] theorem lift_var (x : ι → Point c) (i a) : lift x (var F i a) = x i a := RTensor.lift_inj (R := fun _ => 𝒪 F) ..

@[ext high] theorem hom_ext [Ring A] [MulSemiringAction 𝔖 A] {φ ψ : ConfigurationRing F ι →ᵣ A} (b : ∀ a, φ (base F ι a) = ψ (base F ι a))
    (h : ∀ i a, φ (var F i a) = ψ (var F i a)) : φ = ψ := RTensor.hom_ext b h

end ConfigurationRing

variable (F) in
abbrev Pair := ConfigurationRing F (Fin 2)

abbrev Point.pair (x y : Point c) : Pair F →ᵣ R := ConfigurationRing.lift ![x, y]

def Point.depthAt (x : Point c) (p : Pt R) : ℝ≥0∞ := (x.map p.hom).depth

def Point.EqAt (x y : Point c) (p : Pt R) : Prop := x.map p.hom = y.map p.hom

abbrev SLen : Gauge (MvPowerSeries ι (𝒪 E))ᵐᵒᵖ := Len.along MvPowerSeries.C

abbrev SRk [Ring A] [HasRank A] : Gauge (MvPowerSeries ι A)ᵐᵒᵖ := Rk.along MvPowerSeries.C

def deep (s : ℝ) : RIdeal (MvPowerSeries ι (𝒪 E)) :=
  .mk' {f | ∀ m, s ≤ v ((MvPowerSeries.coeff m f : 𝒪 E) : E)} (by simp) (fun _ h _ k m => le_v_add (h m) (k m)) fun f h g m => by
    classical
    rw [MvPowerSeries.coeff_mul]
    exact Finset.sum_induction _ (fun a : 𝒪 E => s ≤ v (a : E)) (fun _ _ => le_v_add) (by simp) fun _ _ => (h _).trans (v_le_mul_right (𝒪.v_nonneg _) _)

theorem mem_deep {s : ℝ} {f : MvPowerSeries ι (𝒪 E)} : f ∈ deep s ↔ ∀ m, s ≤ v ((MvPowerSeries.coeff m f : 𝒪 E) : E) := .rfl

variable (F) in
structure SeriesSpace where
  frame : Frame
  act : Act (𝒪 F) (Const F)⟦X⟧
  [unital : act.Unital]
  lies : Lies (range frame) act
  const {a : Const F} : a ⫫ frame → act (𝒪.ofConst F a) = PowerSeries.C a
  rk_eq {a : 𝒪 F} : a ⫫ frame → (∃ s, Within 0 s (a : F)) → SRk ⊤ (img (act a)) = len (a : F)
  cofinal : ∃ (ξ : 𝒪 F) (s s' : ℝ) (n : ℕ), ξ ⫫ frame ∧ 0 < s ∧ Within s s' (ξ : F) ∧ PowerSeries.X ∣ act ξ ^ n ∧ act ξ ∣ PowerSeries.X ^ n

inductive Arg (n : ℕ) (c : Const F →ᵣ R)
  | var (j : Fin n)
  | pt (x : Point c)

@[simp] def Arg.IsSubstitutable₂ {c : Const F →ᵣ 𝒪 E} (i : Fin n) : Arg n c → Prop
  | var j => j ≠ i
  | pt x => x.depth ≠ 0

def discFrames (a : Frame) : ℕ → Frame := Classical.epsilon fun f => Pairwise (f · ⫫ f ·) ∧ (f 0).fst = a

def discPerm (a : Frame) (i : ℕ) : 𝔖 := if i = 0 then 1 else Classical.epsilon fun g =>
  g • discFrames a 0 = discFrames a i ∧ g • discFrames a i = discFrames a 0 ∧ ∀ s, s ∉ range (discFrames a 0) → s ∉ range (discFrames a i) → g s = s

namespace SeriesSpace

attribute [instance] unital
variable (T : SeriesSpace F)

abbrev frames : ℕ → Frame := discFrames T.frame

abbrev perm : ℕ → 𝔖 := discPerm T.frame

variable (c) in
def actOver : Act (𝒪 F) R⟦X⟧ := c.series.toAct.comp T.act

instance : (T.actOver c).Unital := by unfold actOver; infer_instance
theorem actOver_apply (a) : T.actOver c a = c.series (T.act a) := rfl

def order (s : ℝ) : RIdeal (Const F)⟦X⟧ := ⨅ (a : 𝒪 F) (_ : a ⫫ T.frame) (_ : Within 0 s (a : F)), img (T.act a)

variable (c) in
def orderOver (s : ℝ) : RIdeal R⟦X⟧ := RIdeal.push c.series (T.order s)

def pair : Act (Pair F) (𝒪 F)⟦X⟧ := Classical.epsilon fun ρ => ρ.Unital ∧ Lies (range (T.frames 0)) ρ ∧
  ∀ a, a ⫫ T.frames 0 → ρ (ConfigurationRing.var F 0 a) = T.actOver (𝒪.ofConst F) a ∧ ρ (ConfigurationRing.var F 1 a) = PowerSeries.C a

def arg : Arg n c → Act (𝒪 F) (MvPowerSeries (Fin n) R)
  | .var j => (Series.inVarHom j).toAct.comp (T.perm j • T.actOver c)
  | .pt x => ((Series.constHom _ _).comp x.hom).toAct

def subst (i : Fin n) (y : Arg n c) : (𝒪 F)⟦X⟧ →ₙ+* MvPowerSeries (Fin n) R :=
  ((T.arg y).subst (.punit i)).toNonUnitalRingHom.comp (MulSemiringAction.toRingHom 𝔖 _ (T.perm i)).toNonUnitalRingHom

def ideal (K : RIdeal (𝒪 F)⟦X⟧) (i : Fin n) (y : Arg n c) : RIdeal (MvPowerSeries (Fin n) R) :=
  .span _ (T.subst i y '' {f | f ∈ K ∧ Lies (range (T.frames 0)) f})

structure IsKernel (K : RIdeal (𝒪 F)⟦X⟧) : Prop where
  lies : Lies (range T.frame) K
  stable {a : 𝒪 F} : a ⫫ T.frame → T.actOver (𝒪.ofConst F) a ∈ RIdeal.stab K
  lattice : ∃ (m : ℕ) (e : Fin m → 𝒪 F) (b : Fin m → (𝒪 F)⟦X⟧), IsBasisMod PowerSeries.C K e b

end SeriesSpace

variable [VComplete F] {S : Scaling F D}

variable (S) in
structure PreDisc [VComplete F] extends SeriesSpace F where
  K : Profile D → RIdeal (𝒪 F)⟦X⟧
  isKernel (P : Profile D) : toSeriesSpace.IsKernel (K P)
  len_eq (P : Profile D) {a : Pair F} : a ⫫ toSeriesSpace.frames →
    SLen ⊤ (K P ⊔ img (toSeriesSpace.pair a)) = ∫⁻ σ, len ((S.move σ (.id F)).pair (.id F) a : F) ∂P.measure
  anti : Antitone K
  shift_le (τ : D) (P : Profile D) : RIdeal.push (S.int τ).series (K P) ≤ K (P.shift τ)
  adj_le (P : Profile D) : toSeriesSpace.ideal (K P) 0 (.var 1 : Arg 2 (𝒪.ofConst F)) ≤ toSeriesSpace.ideal (K P.adj) 1 (.var 0 : Arg 2 (𝒪.ofConst F))
  binomial_le {B C P : Profile D} (A : Profile D) : B.FitsInside C P →
    toSeriesSpace.ideal (K P) 0 (.pt (.id F)) ⊓ toSeriesSpace.ideal (K A) 1 (.pt (.id F)) ≤
      toSeriesSpace.ideal (K B) 0 (.var 1 : Arg 2 (𝒪.ofConst F)) ⊔ toSeriesSpace.ideal (K (A + C)) 1 (.pt (.id F))

variable (S) in
structure Disc [VComplete F] extends PreDisc S where
  residue : ConstResidue F

namespace PreDisc

variable (Δ : PreDisc S) (P Q : Profile D)

def ker (x : Point c) : RIdeal R⟦X⟧ := RIdeal.push x.hom.series (Δ.K P)

def 𝒦 (i : Fin n) (P : Profile D) (y : Arg n c) : RIdeal (MvPowerSeries (Fin n) R) := Δ.ideal (Δ.K P) i y

def Vanishes (a : Pair F) : Prop := ∀ g : 𝔖, g • a ⫫ Δ.frames → Δ.pair (g • a) ∈ Δ.K P

def Spans (a : Pair F) : Prop := ∀ g : 𝔖, g • a ⫫ Δ.frames → Δ.K P ≤ img (Δ.pair (g • a))

structure IsEqn (f : Pair F) : Prop where
  vanishes : Δ.Vanishes P f
  spans : Δ.Spans Q f

open Classical in
def greenPt (p : Pt (Pair F)) : Measure D := if ∃ i, (ConfigurationRing.var F i).depthAt p = 0 then 0 else Classical.epsilon fun μ =>
  (∀ σ, μ {σ} = ∞ ∨ μ.FiniteAtFilter (𝓝 σ)) ∧
    ∀ P : Profile D, ∫⁻ σ, .ofReal (P σ) ∂μ = ⨆ (Q) (_ : Q ⋐ P) (f) (_ : Δ.Spans Q f), p.len f

def green {c : Const F →ᵣ 𝒪 E} (x y : Point c) : Measure D := Δ.greenPt (x.pair y).pt

def G {c : Const F →ᵣ 𝒪 E} (x y : Point c) : ℝ≥0∞ := ∫⁻ σ, .ofReal (P σ) ∂Δ.green x y

def greenAt (x y : Point c) (p : Pt R) : Measure D := Δ.greenPt (p.comap (x.pair y))

def GAt (x y : Point c) (p : Pt R) : ℝ≥0∞ := ∫⁻ σ, .ofReal (P σ) ∂Δ.greenAt x y p

def crossing : Measure D := (Δ.green (.id F) (.id F)).restrict {1}ᶜ

end PreDisc

end QuaternionForms
