import Gln.GaussianModel.SteinbergForms.Crossing.Averaging.FarNumber
import Gln.GaussianModel.SteinbergForms.Crossing.Sections.FibreSplitting
import Gln.GaussianModel.SteinbergForms.Model.AbstractVariety

noncomputable section
namespace SteinbergForms.Crossing
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology Filling Sections
open Filling.Divisor (std)

variable {G : DimGroup} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {E Fn : Lin} [Tensor E] [Complete E] [Tensor Fn] [Complete Fn] [IsRich Fn] {𝓕 : Functions G Φ E Fn}
  {𝓜 : 𝓕.Framed} {𝒰 : Ultrafilter ℕ} {size : ℝ}

variable (𝓜 𝒰 size) in
structure Terms where
  frame : SteinbergForms.Frame Fn G 𝓜.P
  cell : Cell G
  rel : ℕ → Fn.Sub Unit
  late : Late 𝓜.v.toGround size 𝒰 frame cell rel

namespace Terms
variable (y : Terms 𝓜 𝒰 size) {S : Set Site}

def fn (i : ℕ) : Fn.Sub Unit := y.frame.space ⊓ y.rel i ⊔ y.frame.K 𝓜.v.pt y.cell

def LiesOn (S : Set Site) : Prop := y.frame.sites ⊆ S ∧ ∀ i, On S (y.rel i)

omit [IsRich Fn]

theorem mem : y.frame ∈ 𝓜.v.frames := y.late.within.mem ()
theorem const (i) : 𝓜.v.const (y.frame.space ⊓ y.rel i) := 𝓜.v.const.inf (𝓜.v.const_space y.mem) (y.late.const i)

theorem translate_fn (g i) : 𝓕.translate g (y.fn i) = y.frame.space ⊓ y.rel i ⊔ y.frame.K (g • 𝓜.v.pt) y.cell := by
  obtain ⟨X, -, e⟩ := 𝓜.const_eq.le (y.const i)
  rw [fn, Hom.map_sup, 𝓜.translate_K g (𝓜.v.subset y.mem), ← e]; exact congrArg (· ⊔ _) (𝓕.translate_const g X)

variable {y} in
theorem LiesOn.fn (h : y.LiesOn S) (i) : On S (y.fn i) := (On S).sup ((On S).inf (On.mono y.frame.on_space h.1) (h.2 i)) (On.mono (y.frame.on_K ..) h.1)

theorem eventually_dist_le (g) {δ} (p : 0 < δ) : ∀ᶠ h in 𝓝 g, ∀ i, dist (𝓕.translate h (y.fn i)) (𝓕.translate g (y.fn i)) ≤ δ :=
  ((y.frame.continuous_K_smul (x := 𝓜.v.pt) y.cell).tendsto g |>.eventually_mem (Metric.closedBall_mem_nhds _ p)).mono fun h l i => by
    rw [y.translate_fn, y.translate_fn]; exact (dist_sup_sup ..).trans (by simpa using l)

end Terms

variable [SteinbergRankThree.Datum] {n q : ℕ} [n.AtLeastTwo] [NeZero q] {κ d : Width}

section
variable {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {f : Y.Pt → SitedFieldEmbedding Fn K}

variable (𝓜 κ Y f) in
def Covers : Prop := ∃ C : Covering 𝓜.v Y, C.Stretch κ ∧ ∀ y, (∀ X : Fn.Sub Unit, 𝓜.v.const X → f y X = C.hom.emb X) ∧
  ∀ B ∈ 𝓜.v.frames, ∀ ψ, f y (B.K 𝓜.v.pt ψ) = (C.hom.frame B).K (C.φ.pt y) ψ

variable (n κ size) in
def reach : Width := (n + 1) • (size + 4) • κ

theorem Covers.presented {Λ : Type} {l : Filter Λ} {K : Λ → Lin} [∀ j, Tensor (K j)] [∀ j, ValuedField (K j)] [∀ j, HasRationals (K j)] {Y : ∀ j, Fibre n (K j)}
    {f : ∀ _, _} [𝓜.S.Smooth] [u : Unbounded (𝒰 : Filter ℕ)] (h : ∀ j, Covers 𝓜 κ (Y j) (f j)) (three : 2 < n) (pos : κ.Pos) {Z : ∀ _, _} (cut : ∀ j, (Y j).HasCut (Z j) q)
    {y : Terms 𝓜 𝒰 size} (off : ∀ j, y.LiesOn (Y j).sitesᶜ) (big : n ^ 3 • reach size n κ ≤ d) {i} (t : Tendsto i l 𝒰) (g : Λ → G) :
    Presented q (std n d) (std n d + std n (reach size n κ + 1)) l Y Z fun j x => f j x (𝓕.translate (g j) (y.fn (i j))) := by
  have : Unbounded l := let ⟨_, k⟩ := u; ⟨_, k.comp t⟩
  choose C s h k using h
  unfold reach
  convert (y.late.split_about C three pos s t (fun j => ⟨Set.subset_compl_iff_disjoint_right.1 (off j).1, (off j).2 _⟩) g).presented
    (D := std n d) cut (by rwa [Divisor.deg_std]) with j x
  rw [y.translate_fn, Hom.map_sup, SteinbergForms.Frame.K_smul, h j x _ (y.const _), k j x _ y.mem]
  exact eq_of_forall_ge_iff (by simp [total, Covering.parts, Option.forall])

end
end SteinbergForms.Crossing
