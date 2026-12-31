import Gln.GaussianModel.SteinbergForms.Variety.Cell
import Gln.GaussianModel.SteinbergForms.Variety.Frames.Kernels
noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Maass Cell Filter Topology Finset
open scoped Pointwise

variable {Ω : Lin} [Tensor Ω] {G : DimGroup} {P : Type} [MulAction G P] {I : Type*} {ψ φ A B C : Cell G} {ε : ℝ} {w : Width} {T T' : Frame Ω G P}

private theorem excess_layer_eq_rank_sub (T : Frame Ω G P) (X Y x) (l : A ≤ C) :
    exc (T.K x A ⊓ Y) (X ⊔ T.K x C ⊓ Y) = rk (X ⊔ T.K x A ⊓ Y) - rk (X ⊔ T.K x C ⊓ Y) := by
  rw [exc, sup_left_comm, sup_of_le_left (inf_le_inf_right Y (T.K_anti x l))]

namespace Frames.Fits
variable {S : Frames Ω G P}

theorem of_width_le (f : S.Fits T ψ) (m : T' ∈ S.frames) (l : T.width ≤ T'.width) : S.Fits T' ψ := ⟨m, f.small, f.wide.trans l⟩

theorem star (f : S.Fits T ψ) (s : ψ.star.supp ⊆ S.nhd) : S.Fits T ψ.star := ⟨f.mem, s, by simpa using f.wide⟩

theorem sup (f : S.Fits T ψ) (k : S.Fits T φ) : S.Fits T (ψ ⊔ φ) :=
  ⟨f.mem, supp_sup_eq ψ φ ▸ Set.union_subset f.small k.small, peak_sup ψ φ ▸ fun i => max_rec' (S.bound * · ≤ _) (f.wide i) (k.wide i)⟩

theorem isStar (f : S.Fits T ψ) (f' : S.Fits T' ψ) (d : Disjoint T.sites T'.sites) : S.IsStar T (fun _ : Unit => T') fun _ => ψ :=
  ⟨f.mem, by simpa using f.wide, fun _ => f', fun _ => d, Subsingleton.pairwise⟩

variable [Complete Ω] {S : Variety Ω G P}

theorem mono (f : S.Fits T ψ) (l : φ ≤ ψ) : S.Fits T φ :=
  ⟨f.mem, (supp_subset l).trans f.small, (smul_le_smul_of_nonneg_left (peak_mono l) (zero_le_one.trans S.one_le_bound)).trans f.wide⟩

theorem lower (f : S.Fits T ψ) (δ) : S.Fits T (ψ.lower δ) := f.mono (ψ.lower_le_self δ)

theorem translate (f : S.Fits T ψ) (g) : S.Fits (T.translate g) ψ := f.of_width_le (S.translate_mem f.mem g) le_rfl

theorem move (f : S.Fits T ψ) (g) : S.Fits (T.move g) ψ := f.of_width_le (S.move_mem f.mem g) le_rfl

end Frames.Fits

theorem Frame.exists_moves [Countable I] {Z : Set Site} (c : Z.Countable) (T : I → Frame Ω G P) : ∃ g : I → Equiv.Perm Site,
    (∀ i, Disjoint ((T i).move (g i)).sites Z) ∧ Pairwise fun i j => Disjoint ((T i).move (g i)).sites ((T j).move (g j)).sites := by
  obtain ⟨g, k, z⟩ := exists_copies I Set.countable_empty (Set.countable_iUnion fun i => (T i).countable) c (by simp)
  have l (i) := Set.image_mono (f := g i) (Set.subset_iUnion (fun i => (T i).sites) i)
  exact ⟨g, fun i => (z i).symm.mono_left (l i), fun i j n => (k.pairwise n).mono (l i) (l j)⟩

namespace Variety
variable [Complete Ω] (S : Variety Ω G P) {Z : Set Site}

theorem bound_pos : 0 < S.bound := one_pos.trans_le S.one_le_bound

theorem fits_zero (m : T ∈ S.frames) : S.Fits T 0 := ⟨m, by simp, by simp [T.width_pos.le]⟩

theorem thin_fits (m : T ∈ S.frames) : ∀ᶠ α in G.thin, S.Fits T α := by
  filter_upwards [Cell.thin_support S.nhd_mem, thin_peak_le (T.width_pos.smul (inv_pos.2 S.bound_pos))] with α a b
  exact ⟨m, a, fun i => (le_inv_mul_iff₀ S.bound_pos).1 (b i)⟩

theorem exists_grid (s : ψ.supp ⊆ S.nhd) : ∃ δ > 0, ∃ w, ∀ T ∈ S.frames, w ≤ T.width.least → ∃ n : ℕ,
    δ * G.vol T.width ≤ n ∧ ∀ ε > 0, ∃ x : Fin n → P, T.unit * (n * ψ.area) ≤ exc T.space (univ.inf fun j => T.K (x j) ψ) + ε :=
  let ⟨δ, p, w, h⟩ := S.grids s
  ⟨δ, p, w, fun T m l => by simpa using h 1 Width.pos_one T m fun i => by simpa using Width.le_least.1 l i⟩

theorem exists_list {ι : Type} [Fintype ι] {L} {α : ι → Cell G} (s : S.IsStar T L α) (p : 0 < ε) :
    ∃ (n : ℕ) (x : Fin n → P) (β : Fin n → Cell G), (∀ j, (β j).supp ⊆ S.nhd ∧ ∀ i, (β j).peak i ≤ ε) ∧
      ∑ j, (β j).area ≤ G.vol (T.width + ∑ i, ((L i).width + S.bound • (α i).peak)) + ε ∧
      T.unit * (G.vol (T.width + ∑ i, ((L i).width - S.bound • (α i).peak)) - ε) * ∏ i, ((L i).unit * (α i).area) ≤
        exc (T.space ⊓ univ.inf fun i => (L i).space) (univ.inf fun j => (univ.sup fun i => T.D (L i) (α i)) ⊔ T.K (x j) (β j)) := by
  obtain ⟨n, β, a, b, c⟩ := S.lists T.width (fun i => (L i).width) α T.width_pos (fun i => (L i).width_pos) ε p
  obtain ⟨x, h⟩ := c 1 Width.pos_one T L (by simpa) (by simp) (by simp)
  exact ⟨n, x, β, a, b, by simpa using h⟩

include S in
theorem nonempty : Nonempty P := by
  obtain ⟨δ, p, w, h⟩ := S.exists_grid (ψ := 0) (by simp)
  obtain ⟨T, m, e⟩ := S.exists_frame (w := fun _ => max w 1) (by simp)
  obtain ⟨n, l, h⟩ := h T m (by simp [e])
  obtain ⟨x, -⟩ := h 1 one_pos
  exact ⟨x ⟨0, Nat.cast_pos.1 ((mul_pos p (G.vol_pos T.width_pos)).trans_le l)⟩⟩

theorem exists_frames_off [Countable I] (c : Z.Countable) {w : I → Width} (p : ∀ i, (w i).Pos) : ∃ T : I → Frame Ω G P,
    (∀ i, T i ∈ S.frames ∧ (T i).width = w i ∧ Disjoint (T i).sites Z) ∧ Pairwise fun i j => Disjoint (T i).sites (T j).sites := by
  choose T m e using fun i => S.exists_frame (p i)
  obtain ⟨g, z, d⟩ := Frame.exists_moves c T
  exact ⟨_, fun i => ⟨S.move_mem (m i) (g i), e i, z i⟩, d⟩

theorem exists_frame_off (c : Z.Countable) (p : w.Pos) : ∃ T ∈ S.frames, T.width = w ∧ Disjoint T.sites Z :=
  let ⟨_, h, _⟩ := S.exists_frames_off c fun _ : Unit => p; ⟨_, h ()⟩

theorem exists_fits_off (c : Z.Countable) (s : ψ.supp ⊆ S.nhd) (w : ℝ) : ∃ T, S.Fits T ψ ∧ w ≤ T.width.least ∧ Disjoint T.sites Z :=
  let ⟨T, m, e, d⟩ := S.exists_frame_off (w := fun i => w ⊔ S.bound * ψ.peak i ⊔ 1) c fun _ => by simp
  ⟨T, ⟨m, s, fun _ => by simp [e]⟩, by simp [e, Width.le_least], d⟩

namespace Ground
variable {S} (F : S.Ground)

theorem exists_frames_off [Countable I] (c : Z.Countable) {w : I → Width} (p : ∀ i, (w i).Pos) : ∃ T : I → Frame Ω G P,
    (∀ i, T i ∈ F.frames ∧ (T i).width = w i ∧ Disjoint (T i).sites Z) ∧ Pairwise fun i j => Disjoint (T i).sites (T j).sites := by
  choose T m e using fun i => F.exists_frame (p i)
  obtain ⟨g, z, d⟩ := Frame.exists_moves c T
  exact ⟨_, fun i => ⟨F.move_mem (m i) (g i), e i, z i⟩, d⟩

theorem exists_frame_off (c : Z.Countable) (p : w.Pos) : ∃ T ∈ F.frames, T.width = w ∧ Disjoint T.sites Z :=
  let ⟨_, h, _⟩ := F.exists_frames_off c fun _ : Unit => p; ⟨_, h ()⟩

theorem exists_fits_off (c : Z.Countable) (s : ψ.supp ⊆ S.nhd) (w : ℝ) : ∃ T ∈ F.frames, S.Fits T ψ ∧ w ≤ T.width.least ∧ Disjoint T.sites Z :=
  let ⟨T, m, e, d⟩ := F.exists_frame_off (w := fun i => w ⊔ S.bound * ψ.peak i ⊔ 1) c fun _ => by simp
  ⟨T, m, ⟨F.subset m, s, fun _ => by simp [e]⟩, by simp [e, Width.le_least], d⟩

end Ground

theorem rk_K (f : S.Fits T ψ) (x) : rk (T.K x ψ) = T.unit * (G.vol T.width - ψ.area) := by
  linarith [S.exc_K f x, excess_of_ge₂ (T.K_le x ψ), T.rk_space]

theorem excess_kernel_kernel (f : S.Fits T C) (x) (l : A ≤ C) : exc (T.K x A) (T.K x C) = T.unit * (C.area - A.area) := by
  rw [excess_of_ge₂ (T.K_anti x l), S.rk_K f, S.rk_K (f.mono l)]; ring

section
variable (f : S.Fits T ψ) (f' : S.Fits T' ψ) (d : Disjoint T.sites T'.sites)
include f f' d

theorem excess_diagonal_le₃ : exc (T.space ⊓ T'.space) (T.D T' ψ) ≤ T.unit * G.vol (T.width + T'.width + S.bound • ψ.peak) * (T'.unit * ψ.area) := by
  simpa [add_assoc] using S.star_le (f.isStar f' d)

theorem le_excess_diagonal₂ : T.unit * G.vol (T.width + T'.width - S.bound • ψ.peak) * (T'.unit * ψ.area) ≤ exc (T.space ⊓ T'.space) (T.D T' ψ) := by
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨δ, p, q⟩ := exists_pos_mul_lt e (T.unit * (T'.unit * ψ.area))
  obtain ⟨n, x, β, -, -, h⟩ := S.exists_list (f.isStar f' d) p
  replace h := h.trans (excess_mono₃ le_rfl (Finset.le_inf fun _ _ => le_sup_left))
  simp only [univ_unique, sum_singleton, prod_singleton, inf_singleton, sup_singleton, ← add_sub_assoc] at h; linarith

theorem D_inf_le (x) (l : A ≤ C) (i : InGraphs ψ (C - A) B) : T.D T' ψ ⊓ T.K x A ≤ T.K x C ⊓ T'.space ⊔ T.K x A ⊓ T'.K x B := by
  obtain ⟨E, h⟩ := exists_le_on B.isCompact_supp (C.peak + B.peak)
  exact (inf_le_inf_right _ le_sup_left).trans (S.le_layer f f' d x (E := E) l i fun _ _ _ _ p _ q =>
    h _ (mem_supp q) _ ((pos p).add (pos q).le) (add_le_add (le_peak p) (le_peak q)))

theorem le_D_sup (c : S.Fits T C) (x) (m : ψ.Margin (C - A) B) : T.K x A ⊓ T'.K x B ≤ T.D T' ψ ⊔ T.K x C ⊓ T'.space :=
  S.le_D_sup_of_cover f f' d {1} (by simpa using c.small) (by simpa using c.wide) x m

end

theorem thin_D_inf_le (i : φ.Inside ψ) : ∀ᶠ α : Cell G in G.thin, ∀ {T T' : Frame Ω G P}, S.Fits T ψ → S.Fits T' ψ →
    Disjoint T.sites T'.sites → ∀ (x) (u : G) {A C}, A ≤ C → C - A ≤ α.about u →
      T.D T' ψ ⊓ T.K x A ≤ T.K x C ⊓ T'.space ⊔ T.K x A ⊓ T'.K (u • x) φ :=
  i.inGraphs.mono fun _ h _ T' f f' d x u _ _ l k => T'.K_smul .. ▸ S.D_inf_le f f' d x l ((h.about u).mono le_rfl k le_rfl)

theorem thin_le_D_sup (i : ψ.Inside φ) : ∀ᶠ α : Cell G in G.thin, ∀ {T T' : Frame Ω G P}, S.Fits T ψ → S.Fits T' ψ →
    Disjoint T.sites T'.sites → ∀ (x) (u : G) {A C}, S.Fits T C → C - A ≤ α.about u →
      T.K x A ⊓ T'.K (u • x) φ ≤ T.D T' ψ ⊔ T.K x C ⊓ T'.space :=
  i.margin_right.mono fun _ h _ T' f f' d x u _ _ c k =>
    T'.K_smul .. ▸ S.le_D_sup f f' d c x ((h.about u).mono le_rfl k le_rfl)

variable (f : S.Fits T ψ) (f' : S.Fits T' ψ) (d : Disjoint T.sites T'.sites)
include f f' d

theorem le_excess_layer (x) (l : A ≤ C) :
    exc (T.K x A) (T.K x C) * (T'.unit * ψ.area) ≤ exc (T.K x A ⊓ T'.space) (T.D T' ψ ⊔ T.K x C ⊓ T'.space) := by
  refine le_of_tendsto (x := 𝓝[>] 0) (((ψ.tendsto_area_lower.mono_left nhdsWithin_le_nhds).const_mul _).const_mul _)
    (eventually_nhdsWithin_of_forall fun δ p => ?_)
  refine thin_layer_induction l (p := fun C => exc _ (T.K x C) * _ ≤ exc _ (_ ⊔ T.K x C ⊓ _)) (by simp) ?_
  filter_upwards [S.thin_D_inf_le (ψ.inside_lower p)] with α h B C u a b _ c ih
  replace h := h f f' d x u b c
  have k := Frame.excess_layer_box d x b (u • x) (ψ.lower δ)
  have m : exc (T.K x B ⊓ T'.space) (T.K x C ⊓ T'.space ⊔ T.K x B ⊓ T'.K (u • x) (ψ.lower δ)) ≤
      exc (T.K x B ⊓ T'.space) (T.D T' ψ ⊔ T.K x C ⊓ T'.space) := by
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]
    refine sub_le_sub_left (rk_mono (le_inf inf_le_left ?_)) _
    rw [← inf_sup_assoc_of_le _ (inf_le_inf_right _ (T.K_anti x b))]
    exact sup_le (le_trans (by order) h) le_sup_left
  rw [k, S.exc_K (f'.lower δ)] at m
  simp only [excess_layer_eq_rank_sub, excess_of_ge₂, T.K_anti, a, b, a.trans b] at m ih ⊢; linarith

theorem excess_layer_of_cover (s : Finset G) (c : C.supp ⊆ (s : Set G) * S.nhd) (w : (S.bound * #s) • C.peak ≤ T.width) (x) (l : A ≤ C) :
    exc (T.K x A ⊓ T'.space) (T.D T' ψ ⊔ T.K x C ⊓ T'.space) = exc (T.K x A) (T.K x C) * (T'.unit * ψ.area) := by
  refine (S.le_excess_layer f f' d x l).antisymm' (le_of_forall_pos_le_add fun ε e => ?_)
  obtain ⟨δ, p, q⟩ := exists_pos_mul_lt e (exc (T.K x A) (T.K x C) * T'.unit)
  obtain ⟨φ, i, -, -, r⟩ := ψ.exists_outside univ_mem p
  refine le_trans (b := exc (T.K x A) (T.K x C) * (T'.unit * (ψ.area + δ))) ?_ (by linarith)
  refine thin_layer_induction l (p := fun C => exc _ (_ ⊔ T.K x C ⊓ _) ≤ exc _ (T.K x C) * _) (by simp [excess_layer_eq_rank_sub]) ?_
  filter_upwards [i.margin_right] with α h B B' u a b k t ih
  have m := excess_mono₃ (le_refl (T.K x B ⊓ T'.space)) (sup_le le_sup_right (S.le_D_sup_of_cover f f' d s ((supp_subset k).trans c)
    (w.trans' (by have := S.bound_pos; gcongr)) x ((h.about u).mono le_rfl t le_rfl)))
  rw [Frame.excess_layer_box d x b, ← T'.K_smul] at m
  replace m := m.trans (mul_le_mul_of_nonneg_left ((T'.excess_space_le₂ ..).trans (mul_le_mul_of_nonneg_left r T'.unit_pos.le)) (exc_nonneg ..))
  simp only [excess_layer_eq_rank_sub, excess_of_ge₂, T.K_anti, a, b, a.trans b] at m ih ⊢; linarith

theorem excess_diagonal_layer (c : S.Fits T C) (x) (l : A ≤ C) :
    exc (T.K x A ⊓ T'.space) (T.D T' ψ ⊔ T.K x C ⊓ T'.space) = T.unit * (C.area - A.area) * (T'.unit * ψ.area) := by
  rw [S.excess_layer_of_cover f f' d {1} (by simpa using c.small) (by simpa using c.wide) x l, S.excess_kernel_kernel c x l]

theorem excess_diagonal_jets (c : S.Fits T C) (x) : exc (T.space ⊓ T'.space) (T.D T' ψ ⊔ T.K x C ⊓ T'.space) = T.unit * C.area * (T'.unit * ψ.area) := by
  simpa [T.K_zero] using S.excess_diagonal_layer f f' d c x bot_le

end Variety
end SteinbergForms
