import Gln.GaussianModel.SteinbergRankThree.Surface.Profile
import Gln.GaussianModel.SteinbergRankThree.Surface.Frames.Kernels
noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass Divisor Filter Topology Finset
open scoped Pointwise

variable {Ω : Lin} [Tensor Ω] {G : HaarGroup} {P : Type} [MulAction G P] {I : Type*} {ψ φ A B C : Profile G} {ε w : ℝ} {T T' : Frame Ω G P}

theorem thin_layer_induction (l : A ≤ C) {p : Profile G → Prop} (a : p A)
    (h : ∀ᶠ α : Profile G in thin G, ∀ B (u : G), A ≤ B → B + α.about u ≤ C → p B → p (B + α.about u)) : p C := by
  obtain ⟨E, rfl⟩ := exists_add_of_le l
  obtain ⟨n, α, u, k, rfl⟩ := E.exists_cells h
  suffices ∀ s : Finset (Fin n), p (A + ∑ i ∈ s, (α i).about (u i)) from this _
  refine Finset.cons_induction (by simpa) fun i s m ih => ?_
  have l := add_le_add_right (sum_le_sum_of_subset (f := fun i => (α i).about (u i)) (s.cons i m).subset_univ) A
  rw [sum_cons, add_comm ((α i).about _), ← add_assoc] at l ⊢
  exact (k i).1 _ _ le_self_add l ih

private theorem excess_layer_eq_rank_sub (T : Frame Ω G P) (X Y x) (l : A ≤ C) :
    exc (T.K x A ⊓ Y) (X ⊔ T.K x C ⊓ Y) = rk (X ⊔ T.K x A ⊓ Y) - rk (X ⊔ T.K x C ⊓ Y) := by
  rw [exc, sup_left_comm, sup_of_le_left (inf_le_inf_right Y (T.K_anti x l))]

namespace Frames.Fits
variable {S : Frames Ω G P}

theorem of_width_le (f : S.Fits T ψ) (m : T' ∈ S.frames) (l : T.width ≤ T'.width) : S.Fits T' ψ := ⟨m, f.small, f.wide.trans l⟩

theorem star (f : S.Fits T ψ) (s : tsupport ψ.star ⊆ S.nhd) : S.Fits T ψ.star := ⟨f.mem, s, by simpa using f.wide⟩

theorem sup (f : S.Fits T ψ) (k : S.Fits T φ) : S.Fits T (ψ ⊔ φ) :=
  ⟨f.mem, tsupport_sup_eq ψ φ ▸ Set.union_subset f.small k.small, peak_sup ψ φ ▸ max_rec' (S.bound * · ≤ _) f.wide k.wide⟩

theorem isStar (f : S.Fits T ψ) (f' : S.Fits T' ψ) (d : Disjoint T.sites T'.sites) : S.IsStar T (fun _ : Unit => T') fun _ => ψ :=
  ⟨f.mem, by simpa using f.wide, fun _ => f', fun _ => d, Subsingleton.pairwise⟩

variable [Complete Ω] {S : Surface Ω G P}

theorem mono (f : S.Fits T ψ) (l : φ ≤ ψ) : S.Fits T φ :=
  ⟨f.mem, (tsupport_subset l).trans f.small, (mul_le_mul_of_nonneg_left (peak_mono l) (zero_le_one.trans S.one_le_bound)).trans f.wide⟩

theorem lower (f : S.Fits T ψ) (δ) : S.Fits T (ψ.lower δ) := f.mono (ψ.lower_le_self δ)

theorem translate (f : S.Fits T ψ) (g) : S.Fits (T.translate g) ψ := f.of_width_le (S.translate_mem f.mem g) le_rfl

theorem move (f : S.Fits T ψ) (g) : S.Fits (T.move g) ψ := f.of_width_le (S.move_mem f.mem g) le_rfl

end Frames.Fits

theorem Frame.exists_moves [Countable I] {Z : Set Site} (c : Z.Countable) (T : I → Frame Ω G P) : ∃ g : I → Equiv.Perm Site,
    (∀ i, Disjoint ((T i).move (g i)).sites Z) ∧ Pairwise fun i j => Disjoint ((T i).move (g i)).sites ((T j).move (g j)).sites := by
  obtain ⟨g, k, z⟩ := exists_copies I Set.countable_empty (Set.countable_iUnion fun i => (T i).countable) c (by simp)
  have l (i) := Set.image_mono (f := g i) (Set.subset_iUnion (fun i => (T i).sites) i)
  exact ⟨g, fun i => (z i).symm.mono_left (l i), fun i j n => (k.pairwise n).mono (l i) (l j)⟩

namespace Surface
variable [Complete Ω] (S : Surface Ω G P) {Z : Set Site}

theorem bound_pos : 0 < S.bound := one_pos.trans_le S.one_le_bound

theorem fits_zero (m : T ∈ S.frames) : S.Fits T 0 := ⟨m, by simp [tsupport, Function.support], by simp [T.width_pos.le]⟩

theorem level_fits {U : Level G} (u : S.nhd ∈ 𝓝ˢ (U : Set G)) (m : T ∈ S.frames) : ∀ᶠ α in U.thin, S.Fits T α := by
  filter_upwards [U.thin_support u, (U.tendsto_peak.const_mul S.bound).eventually_le_const (u := T.width) (by simp [T.width_pos])] with α a b
  exact ⟨m, a, b⟩

theorem thin_fits (m : T ∈ S.frames) : ∀ᶠ α in thin G, S.Fits T α := by simpa using S.level_fits (U := ⊥) (nhdsSet_singleton.le S.nhd_mem) m

include S in
theorem nonempty : Nonempty P := by
  obtain ⟨δ, p, w, h⟩ := S.exists_grid (ψ := 0) (by simp [tsupport, Function.support])
  obtain ⟨T, m, e⟩ := S.exists_frame (w := max w 1) (by simp)
  obtain ⟨n, x, l, -⟩ := h T m (by simp [e])
  exact ⟨x ⟨0, Nat.cast_pos.1 ((mul_pos p (pow_pos T.width_pos 2)).trans_le l)⟩⟩

theorem exists_frames_off [Countable I] (c : Z.Countable) {w : I → ℝ} (p : ∀ i, 0 < w i) : ∃ T : I → Frame Ω G P,
    (∀ i, T i ∈ S.frames ∧ (T i).width = w i ∧ Disjoint (T i).sites Z) ∧ Pairwise fun i j => Disjoint (T i).sites (T j).sites := by
  choose T m e using fun i => S.exists_frame (p i)
  obtain ⟨g, z, d⟩ := Frame.exists_moves c T
  exact ⟨_, fun i => ⟨S.move_mem (m i) (g i), e i, z i⟩, d⟩

theorem exists_frame_off (c : Z.Countable) (p : 0 < w) : ∃ T ∈ S.frames, T.width = w ∧ Disjoint T.sites Z :=
  let ⟨_, h, _⟩ := S.exists_frames_off c fun _ : Unit => p; ⟨_, h ()⟩

theorem exists_fits_off (c : Z.Countable) (s : tsupport ψ ⊆ S.nhd) (w : ℝ) : ∃ T, S.Fits T ψ ∧ w ≤ T.width ∧ Disjoint T.sites Z :=
  let ⟨T, m, e, d⟩ := S.exists_frame_off (w := w ⊔ S.bound * ψ.peak ⊔ 1) c (by simp); ⟨T, ⟨m, s, by simp [e]⟩, by simp [e], d⟩

namespace Ground
variable {S} (F : S.Ground)

theorem exists_frames_off [Countable I] (c : Z.Countable) {w : I → ℝ} (p : ∀ i, 0 < w i) : ∃ T : I → Frame Ω G P,
    (∀ i, T i ∈ F.frames ∧ (T i).width = w i ∧ Disjoint (T i).sites Z) ∧ Pairwise fun i j => Disjoint (T i).sites (T j).sites := by
  choose T m e using fun i => F.exists_frame (p i)
  obtain ⟨g, z, d⟩ := Frame.exists_moves c T
  exact ⟨_, fun i => ⟨F.move_mem (m i) (g i), e i, z i⟩, d⟩

theorem exists_frame_off (c : Z.Countable) (p : 0 < w) : ∃ T ∈ F.frames, T.width = w ∧ Disjoint T.sites Z :=
  let ⟨_, h, _⟩ := F.exists_frames_off c fun _ : Unit => p; ⟨_, h ()⟩

theorem exists_fits_off (c : Z.Countable) (s : tsupport ψ ⊆ S.nhd) (w : ℝ) : ∃ T ∈ F.frames, S.Fits T ψ ∧ w ≤ T.width ∧ Disjoint T.sites Z :=
  let ⟨T, m, e, d⟩ := F.exists_frame_off (w := w ⊔ S.bound * ψ.peak ⊔ 1) c (by simp); ⟨T, m, ⟨F.subset m, s, by simp [e]⟩, by simp [e], d⟩

end Ground

theorem rk_K (f : S.Fits T ψ) (x) : rk (T.K x ψ) = T.unit * (T.width ^ 2 - ψ.area) := by
  linarith [S.exc_K f x, excess_of_ge₂ (T.K_le x ψ), T.rk_space]

theorem excess_kernel_kernel (f : S.Fits T C) (x) (l : A ≤ C) : exc (T.K x A) (T.K x C) = T.unit * (C.area - A.area) := by
  rw [excess_of_ge₂ (T.K_anti x l), S.rk_K f, S.rk_K (f.mono l)]; ring

section
variable (f : S.Fits T ψ) (f' : S.Fits T' ψ) (d : Disjoint T.sites T'.sites)
include f f' d

theorem excess_diagonal_le₅ : exc (T.space ⊓ T'.space) (T.D T' ψ) ≤ T.unit * (T.width + T'.width + S.bound * ψ.peak) ^ 2 * (T'.unit * ψ.area) := by
  simpa [add_assoc] using S.star_le (f.isStar f' d)

theorem le_excess_diagonal₃ : T.unit * (T.width + T'.width - S.bound * ψ.peak) ^ 2 * (T'.unit * ψ.area) ≤ exc (T.space ⊓ T'.space) (T.D T' ψ) := by
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨δ, p, q⟩ := exists_pos_mul_lt e (T.unit * (T'.unit * ψ.area))
  obtain ⟨n, x, β, -, -, h⟩ := S.exists_list (f.isStar f' d) p
  replace h := h.trans (excess_mono₃ le_rfl (Finset.le_inf fun _ _ => le_sup_left))
  simp only [univ_unique, sum_singleton, prod_singleton, inf_singleton, sup_singleton] at h; linarith

theorem D_inf_le (x) (l : A ≤ C) (i : InGraphs ψ (C - A) B) : T.D T' ψ ⊓ T.K x A ≤ T.K x C ⊓ T'.space ⊔ T.K x A ⊓ T'.K x B := by
  obtain ⟨E, h⟩ := exists_le_on B.hasCompactSupport (C.peak + B.peak)
  exact (inf_le_inf_right _ le_sup_left).trans (S.le_layer f f' d x (E := E) l fun u v p q =>
    ⟨by simpa [p.le] using i u v (by simpa) q, (add_le_add (C.le_peak u) (B.le_peak v)).trans (h v (subset_tsupport _ q.ne'))⟩)

theorem le_D_sup_of_cover (s : Finset G) (c : tsupport C ⊆ (s : Set G) * S.nhd) (w : S.bound * (#s * C.peak) ≤ T.width) (x)
    (m : Margin ψ (C - A) B) : T.K x A ⊓ T'.K x B ≤ T.D T' ψ ⊔ T.K x C ⊓ T'.space :=
  S.mul_le_of_cover s f f' d c w x fun u v p q => by simpa [p.le, add_comm] using m v u q (by simpa)

theorem le_D_sup (c : S.Fits T C) (x) (m : Margin ψ (C - A) B) : T.K x A ⊓ T'.K x B ≤ T.D T' ψ ⊔ T.K x C ⊓ T'.space :=
  S.mul_le f f' d c x fun u v p q => by simpa [p.le, add_comm] using m v u q (by simpa)

end

theorem thin_D_inf_le (i : φ.Inside ψ) : ∀ᶠ α : Profile G in thin G, ∀ {T T' : Frame Ω G P}, S.Fits T ψ → S.Fits T' ψ →
    Disjoint T.sites T'.sites → ∀ (x) (u : G) {A C}, A ≤ C → C ≤ A + α.about u →
      T.D T' ψ ⊓ T.K x A ≤ T.K x C ⊓ T'.space ⊔ T.K x A ⊓ T'.K (u • x) φ :=
  i.inGraphs.mono fun _ h _ T' f f' d x u _ _ l k => T'.K_smul .. ▸ S.D_inf_le f f' d x l ((h.about u).mono le_rfl (tsub_le_iff_left.2 k) le_rfl)

theorem thin_le_D_sup (i : ψ.Inside φ) : ∀ᶠ α : Profile G in thin G, ∀ {T T' : Frame Ω G P}, S.Fits T ψ → S.Fits T' ψ →
    Disjoint T.sites T'.sites → ∀ (x) (u : G) {A C}, S.Fits T C → C ≤ A + α.about u →
      T.K x A ⊓ T'.K (u • x) φ ≤ T.D T' ψ ⊔ T.K x C ⊓ T'.space :=
  i.margin_right.mono fun _ h _ T' f f' d x u _ _ c k =>
    T'.K_smul .. ▸ S.le_D_sup f f' d c x (margin_mono (margin_about h u) le_rfl (tsub_le_iff_left.2 k) le_rfl)

variable (f : S.Fits T ψ) (f' : S.Fits T' ψ) (d : Disjoint T.sites T'.sites)
include f f' d

theorem le_excess_layer (x) (l : A ≤ C) :
    exc (T.K x A) (T.K x C) * (T'.unit * ψ.area) ≤ exc (T.K x A ⊓ T'.space) (T.D T' ψ ⊔ T.K x C ⊓ T'.space) := by
  refine le_of_tendsto (x := 𝓝[>] 0) (((ψ.tendsto_area_lower.mono_left nhdsWithin_le_nhds).const_mul _).const_mul _)
    (eventually_nhdsWithin_of_forall fun δ p => ?_)
  refine thin_layer_induction l (p := fun C => exc _ (T.K x C) * _ ≤ exc _ (_ ⊔ T.K x C ⊓ _)) (by simp) ?_
  filter_upwards [S.thin_D_inf_le (ψ.inside_lower p)] with α h B u a _ ih
  have b : B ≤ B + α.about u := le_self_add
  replace h := h f f' d x u b le_rfl
  generalize B + α.about u = C at b h
  have k := Frame.excess_layer_box d x b (u • x) (ψ.lower δ)
  have m : exc (T.K x B ⊓ T'.space) (T.K x C ⊓ T'.space ⊔ T.K x B ⊓ T'.K (u • x) (ψ.lower δ)) ≤
      exc (T.K x B ⊓ T'.space) (T.D T' ψ ⊔ T.K x C ⊓ T'.space) := by
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]
    refine sub_le_sub_left (rk_mono (le_inf inf_le_left ?_)) _
    rw [← inf_sup_assoc_of_le _ (inf_le_inf_right _ (T.K_anti x b))]
    exact sup_le (le_trans (by order) h) le_sup_left
  rw [k, S.exc_K (f'.lower δ)] at m
  simp only [excess_layer_eq_rank_sub, excess_of_ge₂, T.K_anti, a, b, a.trans b] at m ih ⊢; linarith

theorem excess_layer_of_cover (s : Finset G) (c : tsupport C ⊆ (s : Set G) * S.nhd) (w : S.bound * (#s * C.peak) ≤ T.width) (x) (l : A ≤ C) :
    exc (T.K x A ⊓ T'.space) (T.D T' ψ ⊔ T.K x C ⊓ T'.space) = exc (T.K x A) (T.K x C) * (T'.unit * ψ.area) := by
  refine (S.le_excess_layer f f' d x l).antisymm' (le_of_forall_pos_le_add fun ε e => ?_)
  obtain ⟨δ, p, q⟩ := exists_pos_mul_lt e (exc (T.K x A) (T.K x C) * T'.unit)
  obtain ⟨φ, i, -, -, r⟩ := ψ.exists_outside univ_mem p
  refine le_trans (b := exc (T.K x A) (T.K x C) * (T'.unit * (ψ.area + δ))) ?_ (by linarith)
  refine thin_layer_induction l (p := fun C => exc _ (_ ⊔ T.K x C ⊓ _) ≤ exc _ (T.K x C) * _) (by simp [excess_layer_eq_rank_sub]) ?_
  filter_upwards [i.margin_right] with α h B u a k ih
  have b : B ≤ B + α.about u := le_self_add
  have m := excess_mono₃ (le_refl (T.K x B ⊓ T'.space)) (sup_le le_sup_right (S.le_D_sup_of_cover f f' d s ((tsupport_subset k).trans c)
    (w.trans' (by have := S.bound_pos; gcongr)) x (margin_mono (margin_about h u) le_rfl add_tsub_le_left le_rfl)))
  rw [Frame.excess_layer_box d x b, ← T'.K_smul] at m
  replace m := m.trans (mul_le_mul_of_nonneg_left ((T'.excess_space_le₂ ..).trans (mul_le_mul_of_nonneg_left r T'.unit_pos.le)) (exc_nonneg ..))
  simp only [excess_layer_eq_rank_sub, excess_of_ge₂, T.K_anti, a, b, a.trans b] at m ih ⊢; linarith

theorem excess_layer_of_fits (c : S.Fits T C) (x) (l : A ≤ C) :
    exc (T.K x A ⊓ T'.space) (T.D T' ψ ⊔ T.K x C ⊓ T'.space) = T.unit * (C.area - A.area) * (T'.unit * ψ.area) := by
  rw [S.excess_layer_of_cover f f' d {1} (by simpa using c.small) (by simpa using c.wide) x l, S.excess_kernel_kernel c x l]

theorem excess_diagonal_jets₂ (c : S.Fits T C) (x) : exc (T.space ⊓ T'.space) (T.D T' ψ ⊔ T.K x C ⊓ T'.space) = T.unit * C.area * (T'.unit * ψ.area) := by
  simpa [T.K_zero] using S.excess_layer_of_fits f f' d c x bot_le

end Surface
end SteinbergRankThree
