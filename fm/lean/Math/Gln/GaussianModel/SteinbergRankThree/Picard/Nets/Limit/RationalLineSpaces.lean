import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Limit.LimitSheaves
import Gln.GaussianModel.SteinbergRankThree.Lamination.Forests.BrianconSkoda

noncomputable section

namespace SteinbergRankThree.Picard

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Lam Filter Topology Set Function
open scoped NNRat NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {𝒰 : Ultrafilter ℕ} {Ω : Lin} [Tensor Ω] [Complete Ω] {P ι : Type}
  [MulAction 𝔾 P] {S : Surface Ω 𝔾 P} {v : S.Var} [Fintype ι] {B : ℕ} {μ ν : admissible ι} {r q : ℕ+}

variable (ι) in
abbrev Frac : Type := admissible ι × ℕ+

def Frac.Broad (x : Frac ι) : Prop := ∀ a, x.2 ≤ 2 * degree x.1 a

theorem ratio_eq (h : ((q : ℕ) • μ).1.Below ((r : ℕ) • ν).1) : ratio μ r = ratio ν q := funext fun a =>
  (div_eq_div_iff (by simp) (by simp)).2 (mod_cast by simpa [mul_comm] using congrFun (degree_congr h.factor) a)

def Frac.bound (D : Finset (Frac ι)) : ℕ := D.sup fun x => Finset.univ.sup (degree x.1)

theorem Frac.le_bound {D} {x : Frac ι} (m : x ∈ D) (a) : degree x.1 a ≤ bound D * x.2 :=
  (Finset.le_sup_of_le m (Finset.le_sup (Finset.mem_univ a))).trans (Nat.le_mul_of_pos_right _ x.2.2)

theorem Frac.Broad.inside {D} {x : Frac ι} (h : x.Broad) (m : x ∈ D) : Inside (bound D) x.1 x.2 := fun a => ⟨h a, le_bound m a⟩

variable [DecidableEq ι] {τ : RescaledFrameLimit K 𝒰 v}

namespace RescaledFrameLimit

namespace Scales

variable (𝒮 : τ.Scales ι B)

theorem line_mono (h : ((q : ℕ) • μ).1.Below ((r : ℕ) • ν).1) (s) : (𝒮.line μ r).space s ≤ (𝒮.line ν q).space s := τ.sub_mono fun n => by
  obtain ⟨C, l⟩ := h.le
  obtain ⟨t, c⟩ := ((IsWeight.const (σ := σ) (H := G) (P := Cl) C).power (.expo (τ.step s (r * q) n))).le 0 1
  have e (r q : ℕ+) : ∀ᶠ i : σ in σ.𝒰, expo (τ.step s r n) i = q * expo (τ.step s (r * q) n) i := by
    convert eventually_exponent_nat_mul (σ := σ) q (τ.step s (r * q) n) using 3; push_cast; field_simp
  rw [term, ratio_eq h]
  refine Label.Source.sub_mono _ (inf_le_inf_left _ (Submodule.span_le.2 fun x (m : Cuts.Le ..) => Cuts.mem_span_le.2 ⟨t, m.mono fun _ => ?_⟩))
  filter_upwards [c, e r q, e q r] with i c a b g _ z _
  simp only [AddSubmonoidClass.coe_nsmul, Line.nsmul_ω] at l
  simp only [Pi.mul_apply, Line.weight]
  grw [a, b, mul_comm q, pow_mul, pow_mul, l, mul_pow, c 0 ⟨by simp [coord], fun _ => False.elim⟩, mul_left_comm]

theorem line_congr (h : Line.Like ((q : ℕ) • μ).1 ((r : ℕ) • ν).1) : 𝒮.line μ r = 𝒮.line ν q :=
  Sheaf.ext (ratio_eq h.1) (funext fun s => (𝒮.line_mono h.1 s).antisymm (𝒮.line_mono h.2 s))

end Scales

variable (τ) (ι)

@[irreducible] def scales (B : ℕ) : τ.Scales ι B := Classical.arbitrary _

def windows : Modules.Windows v ι (Frac ι) where
  sheaves D s :=
    letI M := (τ.scales ι (Frac.bound D)).sheaves s
    letI X (x : Frac ι) := (τ.scales ι (Frac.bound D)).line x.1 x.2
    ⟨(M.frame <| X ·), (M.space <| X ·), M.unit, M.sites, M.countable, (M.mem <| X ·), (M.unit_eq <| X ·), (M.sites_le <| X ·), (M.disjoint <| X ·),
      (M.const <| X ·), (M.on <| X ·), (M.le <| X ·)⟩
  width x a := 1 ⊔ (2⁻¹ + degree x.1 a / x.2)
  good := {x | x.Broad}
  one_le _ _ := le_sup_left
  width_eq {D _ x} a l m := (Scales.width_eq _ l ..).trans <| by
    simp only [Scales.Sheaf.width, Scales.line_deg, ratio, NNRat.cast_div, NNRat.cast_natCast]
    rw [inf_of_le_left ((div_le_iff₀ (by simp)).2 (mod_cast Frac.le_bound m a))]

variable {ι} {x y : Frac ι} (D : Finset (Frac ι)) (s : ℝ)

theorem windows_frame (x) : ((τ.windows ι).sheaves D s).frame x = ((τ.scales ι (Frac.bound D)).win s).frame (ratio x.1 x.2) := rfl

theorem windows_space (x) : ((τ.windows ι).sheaves D s).space x = ((τ.scales ι (Frac.bound D)).line x.1 x.2).space s := rfl

theorem windows_width (h : x.Broad) (a) : (τ.windows ι).width x a = 2⁻¹ + (degree x.1 a / x.2 : ℝ) := sup_of_le_right <| by
  have : (x.2 : ℝ) ≤ 2 * degree x.1 a := mod_cast h a
  field_simp; linarith

theorem frame_eq (h : ((y.2 : ℕ) • x.1).1.Below ((x.2 : ℕ) • y.1).1) : ((τ.windows ι).sheaves D s).frame x = ((τ.windows ι).sheaves D s).frame y := by
  rw [windows_frame, ratio_eq h]; rfl

theorem space_le (h : ((y.2 : ℕ) • x.1).1.Below ((x.2 : ℕ) • y.1).1) : ((τ.windows ι).sheaves D s).space x ≤ ((τ.windows ι).sheaves D s).space y :=
  Scales.line_mono _ h s

end RescaledFrameLimit
end SteinbergRankThree.Picard
