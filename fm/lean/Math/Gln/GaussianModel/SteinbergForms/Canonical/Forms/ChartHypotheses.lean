import Gln.GaussianModel.SteinbergForms.Canonical.Defs
import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Toric.CornerInjectivity
import Gln.GaussianModel.SteinbergForms.Canonical.Forms.ProportionalClasses

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations RankTwoForms Filter Filling Lifting
open SteinbergRankThree (Bop)
open Divisor (std)

variable {n : ℕ} [NeZero n]

namespace Chart
variable (C : Chart n) (Z : C.Pt → Bool)

@[simps] def steps : Langton.Scale := ⟨C.swap.symm, fun s => (C.scale (C.swap.symm s))⁻¹, fun _ => inv_pos.2 (C.scale_pos _)⟩

def factor (q : ℕ) : ℝ := letI := C.datum; C.Y.unit * (C.scale 0 * C.scale 1 * C.steps.slant q 1) ^ (n - 1)

structure Separates (t : ℝ) (w : Fin 2 → ℝ) (s : Bool → C.Fun) : Prop where
  int (b) : letI := C.datum; C.Y.Integral (std n w) (s b)
  low (b) : letI := C.datum; C.Y.Low (if Z · = b then t else 0) (s b)
  unit : letI := C.datum; ∀ θ ≥ 0, C.Y.gauss.length 0 θ (s true + s false) = θ

structure Meets : Prop where
  corner : letI := C.datum; ∃ w ≥ 0, ∃ s, C.Separates Z 1 w s ∧ Off C.sites (s true + s false) ∧ Limit.Inverts C.Y w (s true + s false)
  mass : 0 < C.mean.prob {y | Z y}
  joined : letI := C.datum; ∃ δ > 0, ∀ e, C.Y.Integral (std n fun _ => δ) e → (C.size 1 fun y => if Z y then 0 else e y) = 0 → ∀ᶠ y in C.mean.ae, Bop.Deep (1 / 4) (e y)

structure Far (S : Set Site) (q W : ℕ) (c : ℝ) where
  G : letI := C.datum; Gauge C.Y Z S
  F : letI := C.datum; Nets.Functional G.sides (farSides n q) W
  long : F.IsLong
  power : letI := C.datum; G.φ G.parts.ϖ = (pw G.δ : C.Fun)
  side : letI := C.datum; ∀ [HasRationals C.K], C.Y.Sided Z F c 1 (G.φ.codRestrict _ G.germ)

end Chart

theorem Forms.farSides_mem {m W} (h : m ≤ W) (q p) : farSides (m + 1) q p ∈ Nets.within _ W := by
  dsimp only [farSides]; split; swap; exact zero_mem _
  exact sum_mem fun _ _ => sum_mem fun a i => sum_mem fun b j => Submodule.smul_mem _ _ fun _ h => h _ (Nets.mem_window.2 (by simp; grind))

def Aligned (C : Bool → Chart n) (q : Bool → ℕ) : Prop :=
  (C true).steps.slant (q true) 0 * (C false).steps.slant (q false) 1 = (C false).steps.slant (q false) 0 * (C true).steps.slant (q true) 1

variable {ι : Type} {C : ι → Chart n} (Q : Rational C)

def Rational.Cuts (Z : ∀ p, (C p).Pt → Bool) : Prop := ∀ b, ∀ ε > 0, Q.Near ε fun p y => if Z p y = b then 1 else 0

abbrev Rational.ShadowsAt (b : Tuple C) (ε θ : ℝ) : Prop := ∀ η > 0, ∃ f : Tuple C, Q.Near η f ∧ f.Above 0 ∧ f.HasValuesOnCountablePart .univ ∧
  ∀ p, ∃ u, (C p).IsForm (fun _ => ε) u ∧ θ - ε * θ ≤ (C p).size θ u ∧
    (C p).length θ !![f p * u; b p] ≤ min ((C p).size θ (b p)) ((C p).size θ (f p * u)) + ε * θ

def Rational.Shadows (b : Tuple C) (ε : ℝ) : Prop := ∃ᶠ θ in atTop, Q.ShadowsAt b ε θ

end SteinbergForms.Canonical
