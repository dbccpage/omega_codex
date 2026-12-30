import Gln.GaussianModel.QuaternionForms.Disc.PowerSeries.Defs

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function
open scoped PowerSeries

variable {F E R R' : Type} [VField F] [VField E] [NRing R] [NRing R'] {c : Const F →ᵣ R} {c' : Const F →ᵣ R'} {m n : ℕ}

def Colattice (K : RIdeal (𝒪 E)⟦X⟧) : Prop := ∃ (m : ℕ) (e : Fin m → 𝒪 E) (b : Fin m → (𝒪 E)⟦X⟧), IsBasisMod PowerSeries.C K e b

namespace Arg

@[simp] def map (φ : R →ᵣ R') (h : φ.comp c = c') : Arg n c → Arg n c'
  | var j => var j
  | pt x => pt ((x.map φ).cast h)

@[simp] def rename (d : Fin m ↪ Fin n) : Arg m c → Arg n c
  | var j => var (d j)
  | pt x => pt x

@[simp] def Plain : Arg m (𝒪.ofConst F) → Prop
  | var _ => True
  | pt x => x = .id F

@[simp] def spread (d : Fin m ↪ Fin n) (y : Arg n c) : Arg m (𝒪.ofConst F) → Arg n c
  | var j => var (d j)
  | pt _ => y

end Arg

namespace SeriesSpace

variable (T : SeriesSpace F)

def others (j : ℕ) : Frame := T.frames (j + 1)

def shuffle (d : Fin m ↪ Fin n) : 𝔖 :=
  Classical.epsilon fun g => (∀ i : Fin m, g • T.frames i = T.frames (d i)) ∧ ∀ s, (∀ i, s ∉ range (T.frames i)) → g s = s

def rename (d : Fin m ↪ Fin n) : MvPowerSeries (Fin m) R →+* MvPowerSeries (Fin n) R :=
  (Series.rename d).comp (MulSemiringAction.toRingHom 𝔖 _ (T.shuffle d))

instance unital_arg (y : Arg n c) : (T.arg y).Unital := ⟨by cases y <;> simp [arg, Act.smul_apply]⟩

def spread (d : Fin m ↪ Fin n) (y : Arg n c) : MvPowerSeries (Fin m) (𝒪 F) →+* MvPowerSeries (Fin n) R :=
  ((T.arg y).subst d).toRingHom.comp (MulSemiringAction.toRingHom 𝔖 _ (T.shuffle d))

def arg₂ : Arg n c → Arg n c → Act (Pair F) (MvPowerSeries (Fin n) R)
  | .pt x, .pt x' => ((Series.constHom _ _).comp (x.pair x')).toAct
  | .pt x, .var j => (((T.arg (.pt x)).subst (.punit j)).comp (T.perm j • T.pair)).comp ((ConfigurationRing.var F 1).pair (ConfigurationRing.var F 0)).toAct
  | .var i, w => open Classical in if w = .var i then (T.arg w).comp ((Point.id F).pair (.id F)).toAct else
      ((T.arg w).subst (.punit i)).comp (T.perm i • T.pair)

variable (c) in
def orderIn (i : Fin n) (s : ℝ) : RIdeal (MvPowerSeries (Fin n) R) := RIdeal.push (Series.inVar i) (T.perm i • T.orderOver c s)

end SeriesSpace
end QuaternionForms
