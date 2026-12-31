import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Limit.FrameLimits
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Limit.LocalOperators
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Stars.Exactness.Defs
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Stars.Factors.Basic
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Degrees
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.CoxRing
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Sheaves

noncomputable section

namespace SteinbergRankThree.Picard

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Lam Filter Topology Set Function
open scoped NNRat

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {𝒰 : Ultrafilter ℕ} {Ω : Lin} [Tensor Ω] [Complete Ω] {P ι : Type}
  [MulAction 𝔾 P] {S : Surface Ω 𝔾 P} {v : S.Var} [Fintype ι] [DecidableEq ι] {B : ℕ}

def ratio (μ : admissible ι) (r : ℕ+) (a : ι) : ℚ≥0 := degree μ a / (r : ℕ)

def Inside (B : ℕ) (μ : admissible ι) (r : ℕ+) : Prop := ∀ a, r ≤ 2 * degree μ a ∧ degree μ a ≤ B * r

def widths (B : ℕ) (s : ℝ) (d : ι → ℚ≥0) (a : ι) : ℝ := (1 ⊔ s) / rate * (1 ⊔ (2⁻¹ + (d a : ℝ) ⊓ B))

theorem Inside.widths_eq {μ : admissible ι} {r} (h : Inside B μ r) (s a) : widths B s (ratio μ r) a = (1 ⊔ s) / rate * (2⁻¹ + degree μ a / r) := by
  simp only [widths, ratio, NNRat.cast_div, NNRat.cast_natCast]
  rw [inf_of_le_left ((div_le_iff₀ (by simp)).2 (mod_cast (h a).2)), sup_of_le_right (b := (2⁻¹ + _ : ℝ))]
  have : (r : ℝ) ≤ 2 * degree μ a := mod_cast (h a).1
  field_simp; linarith

namespace RescaledFrameLimit

variable (τ : RescaledFrameLimit K 𝒰 v)

abbrev step (s : ℝ) (r : ℕ+) (n : ℕ) : Width := ⟨τ.t n * (1 ⊔ s) / rate / r, have := τ.pos n; have := rate_pos; by positivity⟩

abbrev extra (s : ℝ) (n : ℕ) (_ : ι) : ℝ := τ.t n * (1 ⊔ s) / rate / 2

theorem extra_pos (s n) (a : ι) : 0 < τ.extra s n a := have := τ.pos n; have := rate_pos; by positivity

variable (ι B) in
structure Scales where
  win (s : ℝ) : τ.Window (widths (ι := ι) B s)

theorem exists_scales {R : ℝ → Set Site} (c : ∀ s, (R s).Countable) : ∃ 𝒮 : τ.Scales ι B, ∀ s a, Disjoint ((𝒮.win s).sites a) (R s) := by
  have := rate_pos
  choose 𝒲 h using fun s => τ.exists_window (w := widths (ι := ι) B s) (B := (1 ⊔ s) / rate * (1 ⊔ (2⁻¹ + B : ℝ)))
    (fun _ _ => by unfold widths; exact ⟨by positivity, by grw [inf_le_right]⟩) (c s)
  exact ⟨⟨𝒲⟩, h⟩

instance : Nonempty (τ.Scales ι B) := (τ.exists_scales fun _ => countable_empty).nonempty

namespace Scales

variable {τ} (𝒮 : τ.Scales ι B) {μ ν : admissible ι} {r : ℕ+} {s : ℝ}

abbrev sites (s : ℝ) : Set Site := ⋃ a, (𝒮.win s).sites a

@[ext] structure Sheaf where
  deg : ι → ℚ≥0
  space : ℝ → Ω.Sub Unit
  const (s : ℝ) : v.const (space s)
  «on» (s : ℝ) : On (𝒮.sites s) (space s)
  le (s : ℝ) (a) : space s ≤ ((𝒮.win s).frame deg a).space

@[simps] def sheaves (s : ℝ) : Modules.Sheaves v ι 𝒮.Sheaf where
  frame X := (𝒮.win s).frame X.deg
  space X := X.space s
  unit _ := (𝒮.win s).unit
  sites := 𝒮.sites s
  countable := countable_iUnion (𝒮.win s).countable
  mem _ _ := ((𝒮.win s).lim ..).mem
  unit_eq _ := (𝒮.win s).unit_eq _
  sites_le _ a := ((𝒮.win s).frame_sites ..).trans_subset (subset_iUnion _ a)
  disjoint _ := by simpa only [Window.frame_sites] using (𝒮.win s).disjoint
  const X := X.const s
  «on» X := X.on s
  le X := X.le s

variable {𝒮} in
def Sheaf.width (X : 𝒮.Sheaf) (a : ι) : ℝ := 1 ⊔ (2⁻¹ + (X.deg a : ℝ) ⊓ B)

variable {𝒮} in
theorem Sheaf.one_le_width (X : 𝒮.Sheaf) (a) : 1 ≤ X.width a := le_sup_left

theorem width_eq (l : 1 ≤ s) (X a) : ((𝒮.sheaves s).frame X a).width = s * X.width a := by
  have := rate_pos
  rw [sheaves_frame, Window.width_eq, widths, sup_of_le_right l, Sheaf.width]; field_simp

abbrev term (μ : admissible ι) (r : ℕ+) (s : ℝ) (n : ℕ) : ((𝒮.win s).roots n).At := (𝒮.win s).term n (ratio μ r)

theorem w_eq (h : Inside B μ r) (s n a) : (𝒮.term μ r s n).w a = τ.extra s n a + degree μ a * τ.step s r n := by
  rw [Window.w_eq, h.widths_eq]; ring

theorem holds (h : Inside B μ r) (s n) : (𝒮.term μ r s n).Holds (τ.extra s n) (τ.step s r n) μ := by
  have p (a : ι) : (0 : ℝ) ≤ degree μ a * τ.step s r n := mul_nonneg (by simp) (τ.step s r n).2.le
  refine ⟨fun a => (le_add_of_nonneg_right (p a)).trans (𝒮.w_eq h ..).ge, .trans ?_ (.mul (.refl _) (Degrees.same μ _).symm)⟩
  rw [← Cocycle.pi_mul]; exact .pi fun a => 𝒮.w_eq h s n a ▸ canonical_add (τ.extra_pos ..).le (p a)

@[simps] def line (μ : admissible ι) (r : ℕ+) : 𝒮.Sheaf where
  deg := ratio μ r
  space s := τ.sub fun n => (𝒮.term μ r s n).line (τ.extra s n) (τ.step s r n) μ
  const _ := τ.const_sub _
  «on» s := τ.on_sub fun n => by simpa only [Window.roots_sites] using (𝒮.term μ r s n).on_sub _
  le s a := ((𝒮.win s).lim _ a).space ▸ τ.sub_mono fun _ => (Roots.At.sub_le ..).trans (Roots.At.space_le _ a)

theorem width_line (h : Inside B μ r) (a) : (𝒮.line μ r).width a = 2⁻¹ + (degree μ a / r : ℝ) := by
  simpa [widths, Sheaf.width, rate_pos.ne'] using h.widths_eq 1 a

def op (μ ν : admissible ι) (r : ℕ+) (f : Scalars σ ι) (s : ℝ) : Ω.Map Unit Unit :=
  τ.map fun n => ((𝒮.term μ r s n).op (𝒮.term ν r s n) (f (τ.step s r n))).val

end Scales
end RescaledFrameLimit
end SteinbergRankThree.Picard
