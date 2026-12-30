import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Limit.Basic
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Stars.Factors.RootExistence
import Gln.GaussianModel.SteinbergRankThree.Lamination.Cells.Connected

noncomputable section

namespace SteinbergRankThree

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Filter Topology Set Function

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {𝒰 : Ultrafilter ℕ} {D ι : Type}

theorem Lam.Label.exists_unit (L : Label K Hs Γ G) {u : ℝ} (p : 0 < u) (l : u ≤ L.cellUnit) : ∃ M : Label K Hs Γ G, M.window = L.window ∧
    M.cellUnit = u ∧ ∀ w > 0, u * (rate * w) ^ 2 ≤ 1 → Nonempty (M.Source (canonical w)) := by
  have c := L.cellUnit_pos
  obtain ⟨e, r, -⟩ := L.exists_part (div_pos p c) (div_le_one_of_le₀ l c.le) countable_empty
  have k : (L.shrink e).cellUnit = u := by
    rw [← div_mul_cancel₀ u c.ne', ← r]; change L.unit * e.op.rank * _ / 2 = _; unfold Cuts.cellUnit; ring
  exact ⟨L.shrink e, rfl, k, fun w q o => ((L.shrink e).exists_source _ (((L.shrink e).dim_canonical_le q).trans (by simpa [k])) countable_empty).nonempty⟩

theorem Lam.Label.exists_scaled (L : Label K Hs Γ G) (B : ℝ) : ∃ u > 0, ∀ t ≥ (1 : ℝ), ∃ M : Label K Hs Γ G, M.window = L.window ∧
    M.cellUnit * t ^ 2 = u ∧ ∀ w ∈ Ioc 0 B, Nonempty (M.Source (canonical (t * w))) := by
  have c := L.cellUnit_pos; have r := rate_pos
  refine ⟨L.cellUnit ⊓ (1 + (rate * B) ^ 2)⁻¹, by positivity, fun t l => ?_⟩
  obtain ⟨M, a, b, h⟩ := L.exists_unit (u := (L.cellUnit ⊓ (1 + (rate * B) ^ 2)⁻¹) / t ^ 2) (by positivity) (by grw [l]; simp)
  refine ⟨M, a, by rw [b]; field_simp, fun w ⟨p, q⟩ => h _ (by positivity) ?_⟩
  grw [inf_le_right, q]; field_simp; linarith

theorem Lam.exists_limit (𝒰 : Ultrafilter ℕ) (L : Label K Hs Γ G) {S : Surface K 𝔾 Point} (e : S.frames = frames K) (b : S.Boxed) {t : ℕ → ℝ}
    (l : ∀ n, 1 ≤ t n) : ∃ S' : Surface (FieldUltrapower 𝒰 K) 𝔾 (ℕ → Point), S'.bound = S.bound ∧ S'.nhd = S.nhd ∧
      S'.frames = {U | ∃ T, (∀ i, T i ∈ S.frames) ∧ Frame.IsLim t T U} := by
  have := (S.exists_frame one_pos).nonempty
  have p (n : ℕ) := one_pos.trans_le (l n)
  set s : Set (Frame (FieldUltrapower 𝒰 K) 𝔾 (ℕ → Point)) := {U | ∃ T, (∀ i, T i ∈ S.frames) ∧ Frame.IsLim t T U}
  choose! T m h using fun U (m : U ∈ s) => m
  refine Surface.Limits.exists_surface ⟨s, T, m _, h _, fun f f' d => b.D_eq (h _ f.mem) (h _ f'.mem) d
    (fun i => (h _ f.mem).fits (m _ f.mem i) f.small f.wide) fun i => (h _ f'.mem).fits (m _ f'.mem i) f'.small f'.wide⟩ (fun n => ?_)
    (fun ⟨_, m, h⟩ g => ⟨_, fun i => S.translate_mem (m i) g, h.translate g⟩) fun ⟨_, m, h⟩ g => ⟨_, fun i => S.move_mem (m i) g, h.move g⟩
  obtain ⟨c, z⟩ := exists_cellKer_eq_bot K L.isOpen_window L.nonempty n
  refine ⟨c / rate, fun w q => ?_⟩
  have r := rate_pos
  obtain ⟨u, u0, h⟩ := L.exists_scaled (w / rate)
  choose M a k h using fun n => h _ (l n)
  let F (n) : Framing K := ⟨M n, _, mul_pos (p n) (div_pos q r), (h n _ ⟨div_pos q r, le_rfl⟩).some⟩
  have o (n : ℕ) : (F n).frame.width = t n * w := by simp only [Framing.frame_width, F]; field_simp
  obtain ⟨U, h, rfl, -⟩ := Frame.exists_isLim 𝒰 q o (countable_iUnion fun n => (F n).frame.countable) (subset_iUnion fun n => (F n).frame.sites)
    (r := u * w ^ 2) (by positivity) (.of_forall fun n => by rw [Frame.rk_space, o, ← k n, mul_pow, mul_assoc]; rfl)
  refine ⟨U, ⟨_, fun n => e ▸ (F n).frame_mem, h⟩, rfl, fun x => ?_⟩
  rw [h.K]; refine (congrArg _ (funext fun n => ?_)).trans (show ulim 𝒰 (fun _ => (⊥ : K.Sub Unit)) = ⊥ by simp)
  rw [Divisor.scale_scale (p n).le, Framing.frame_K, ← (F n).source.sub_sections_inf, show t n * (c / rate * U.width) = c * (F n).w by simp only [F]; ring,
    z _ (a n) _ (F n).pos, (F n).source.sub_bot]

namespace Picard.RescaledFrameLimit

open Lam

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {P : Type} [MulAction 𝔾 P] {S : Surface Ω 𝔾 P} {v : S.Var} (τ : RescaledFrameLimit K 𝒰 v) [Fintype ι] [DecidableEq ι]

structure Window (w : D → ι → ℝ) where
  sites : ι → Set Site
  unit : ℝ
  roots : ℕ → Roots K ι
  term (n) : D → (roots n).At
  frame : D → ι → Frame Ω 𝔾 P
  roots_sites (n) : (roots n).sites = sites
  w_eq (n d a) : (term n d).w a = τ.t n * w d a
  lim (d a) : τ.Lim (fun n => (term n d).frame a) (frame d a)
  frame_sites (d a) : (frame d a).sites = sites a
  unit_eq (d a) : (frame d a).unit = unit

theorem exists_window [Countable D] {w : D → ι → ℝ} {B : ℝ} (l : ∀ d a, w d a ∈ Ioc 0 B) {R : Set Site} (c : R.Countable) :
    ∃ 𝒲 : τ.Window w, ∀ a, Disjoint (𝒲.sites a) R := by
  obtain ⟨u, -, h⟩ := τ.label.exists_scaled B
  choose M _ k h using fun n => h _ (τ.one_le n)
  have T (n d a) := (h n _ (l d a)).some
  let Q := ⋃ n, (M n).allSites ∪ ⋃ d, ⋃ a, (T n d a).sites
  have q : Q.Countable := countable_iUnion fun n => (M n).countable_allSites.union (countable_iUnion fun d => countable_iUnion fun a => (T n d a).countable)
  obtain ⟨g, ⟨-, -, d⟩, r⟩ := GaussianFoundations.exists_copies ι countable_empty q c (empty_disjoint _)
  have s (n : ℕ) (a : ι) : ((M n).copy (g a)).allSites ⊆ g a '' Q := by
    rw [Label.allSites_copy]; exact image_mono (subset_iUnion_of_subset n subset_union_left)
  let roots (n) : Roots K ι := ⟨fun a => (M n).copy (g a), fun a => g a '' Q, fun _ => q.image _, d, fun a b e => (d e).mono (s n a) (s n b)⟩
  let A (n d) : (roots n).At := ⟨_, fun a => mul_pos (τ.pos n) (l d a).1, fun a => (T n d a).copy (g a),
    fun a => image_mono (subset_iUnion_of_subset n (subset_union_of_subset_right (subset_iUnion₂ (s := fun d a => (T n d a).sites) d a) _))⟩
  choose U e f using fun d a => τ.exists_frame (T := fun n => (A n d).frame a) (w := rate * w d a) (fun _ => Framing.frame_mem _)
    (fun _ => mul_left_comm ..) k (q.image (g a)) fun n => (A n d).subset a
  exact ⟨⟨_, u, roots, A, U, fun _ => rfl, fun _ _ _ => rfl, e, f,
    fun d a => tendsto_nhds_unique (e d a).tendsto_unit (tendsto_const_nhds.congr fun n => (k n).symm)⟩, fun a => (r a).symm⟩

namespace Window

variable {τ} {w : D → ι → ℝ} (𝒲 : τ.Window w)

theorem width_eq (d a) : (𝒲.frame d a).width = rate * w d a := mul_left_cancel₀ (τ.pos 0).ne' <| by
  rw [← (𝒲.lim d a).width, mul_left_comm, ← 𝒲.w_eq]; rfl

theorem countable (a) : (𝒲.sites a).Countable := 𝒲.roots_sites 0 ▸ (𝒲.roots 0).countable a

theorem disjoint : Pairwise fun a b => Disjoint (𝒲.sites a) (𝒲.sites b) := 𝒲.roots_sites 0 ▸ (𝒲.roots 0).disjoint

end Window
end Picard.RescaledFrameLimit
end SteinbergRankThree
