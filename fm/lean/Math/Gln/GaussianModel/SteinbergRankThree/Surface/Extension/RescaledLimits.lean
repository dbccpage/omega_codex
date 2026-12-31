import Gln.GaussianModel.SteinbergRankThree.Surface.Frames
import Gln.GaussianModel.MaassForms.RichFields.UltraproductSubfields
noncomputable section

namespace Maass.Divisor
variable {G : HaarGroup} {t : ℝ}

theorem scale_scale (p : 0 ≤ t) (s : ℝ) (ψ : Profile G) : t • s • ψ = (t * s) • ψ := by
  ext; simp [p, ← mul_assoc, mul_max_of_nonneg]
theorem scale_zero (t : ℝ) : t • (0 : Profile G) = 0 := by ext; simp
theorem scale_sup (t : ℝ) (ψ φ : Profile G) : t • (ψ ⊔ φ) = t • ψ ⊔ t • φ := by ext; simp [mul_max_of_nonneg]
theorem scale_about (t : ℝ) (ψ : Profile G) (g : G) : t • ψ.about g = (t • ψ).about g := by ext; simp
theorem scale_translate (t : ℝ) (ψ : Profile G) (g : G) : t • g • ψ = g • t • ψ := rfl
theorem scale_mono (t : ℝ) {ψ φ : Profile G} (l : ψ ≤ φ) : t • ψ ≤ t • φ := by rw [← sup_eq_right, ← scale_sup, sup_eq_right.2 l]

end Maass.Divisor

namespace SteinbergRankThree.Frame
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Maass.Divisor Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] {G : HaarGroup} {P I : Type} [MulAction G P] {𝒰 : Ultrafilter I} {t : I → ℝ} {T T' : I → Frame Ω G P}
  {U U' : Frame (FieldUltrapower 𝒰 Ω) G (I → P)}

structure IsLim (t : I → ℝ) (T : I → Frame Ω G P) (U : Frame (FieldUltrapower 𝒰 Ω) G (I → P)) : Prop where
  width (i) : (T i).width = t i * U.width
  sites (i) : (T i).sites ⊆ U.sites
  space : U.space = ulim 𝒰 fun i => (T i).space
  K (x ψ) : U.K x ψ = ulim 𝒰 fun i => (T i).K (x i) (t i • ψ)

variable (𝒰) in
theorem exists_isLim {w r : ℝ} {R : Set Site} (p : 0 < w) (e : ∀ i, (T i).width = t i * w) (c : R.Countable) (s : ∀ i, (T i).sites ⊆ R)
    (q : 0 < r) (l : ∀ᶠ i in 𝒰, r ≤ rk (T i).space) : ∃ U : Frame (FieldUltrapower 𝒰 Ω) G (I → P), IsLim t T U ∧ U.width = w ∧ U.sites = R := by
  have a := HasLim.of_on c fun i => On.mono (T i).on_space (s i)
  have b (x : I → P) (ψ : I → Profile G) := HasLim.of_on c fun i => On.mono ((T i).on_K (x i) (ψ i)) (s i)
  refine ⟨⟨ulim 𝒰 fun i => (T i).space, fun x ψ => ulim 𝒰 fun i => (T i).K (x i) (t i • ψ), w, rk (ulim 𝒰 fun i => (T i).space) / w ^ 2, R, p,
    div_pos (q.trans_le (le_rk_ultralimit l)) (by positivity), c, on_ultralimit (.of_forall fun i => On.mono (T i).on_space (s i)),
    fun x ψ => on_ultralimit (.of_forall fun i => On.mono ((T i).on_K ..) (s i)), by field_simp, by simp [scale_zero, K_zero],
    by simp [scale_sup, K_sup], by simp [scale_about, K_smul], fun x ψ φ l => ?_⟩, ⟨e, s, rfl, fun _ _ => rfl⟩, rfl, rfl⟩
  refine le_of_tendsto_of_tendsto' (tendsto_exc_ultralimit 𝒰 _ _) (((tendsto_rk_ultralimit 𝒰 _).div_const _).mul_const _) fun i => ?_
  have : 0 < t i := pos_of_mul_pos_left (e i ▸ (T i).width_pos) p.le
  refine ((T i).exc_le _ (scale_mono _ l)).trans_eq ?_
  simp only [area_smul, max_eq_left this.le, rk_space, e]; field_simp

namespace IsLim
variable (h : IsLim t T U) (h' : IsLim t T' U')
include h

theorem pos (i) : 0 < t i := pos_of_mul_pos_left (h.width i ▸ (T i).width_pos) U.width_pos.le

theorem hasLim_space : HasLim fun i => (T i).space := .of_on U.countable fun i => On.mono (T i).on_space (h.sites i)

theorem hasLim_K (x : I → P) (ψ : I → Profile G) : HasLim fun i => (T i).K (x i) (ψ i) :=
  .of_on U.countable fun i => On.mono ((T i).on_K ..) (h.sites i)

theorem tendsto_unit : Tendsto (fun i => (T i).unit * t i ^ 2) 𝒰 (𝓝 U.unit) := by
  have := h.hasLim_space
  have := U.width_pos
  convert (tendsto_rk_ultralimit 𝒰 fun i => (T i).space).div_const (U.width ^ 2) using 2
  · rw [rk_space, h.width]; field_simp
  · rw [← h.space, rk_space]; field_simp

theorem translate (g : G) : IsLim t (fun i => (T i).translate g) (U.translate g) := ⟨h.width, h.sites, h.space, fun x ψ => h.K x (g • ψ)⟩

theorem move (g) : IsLim t (fun i => (T i).move g) (U.move g) :=
  have := h.hasLim_space; have := h.hasLim_K
  ⟨h.width, fun i => Set.image_mono (h.sites i), by simp [h.space], by simp [h.K]⟩

theorem unique (k : IsLim t T U') (s : U.sites = U'.sites) : U = U' :=
  let ⟨i⟩ := nonempty_of_neBot (𝒰 : Filter I)
  Frame.ext (h.space.trans k.space.symm) (by simp [funext_iff, h.K, k.K]) (mul_left_cancel₀ (h.pos i).ne' ((h.width i).symm.trans (k.width i)))
    (tendsto_nhds_unique h.tendsto_unit k.tendsto_unit) s

theorem fits {S : Frames Ω G P} {ψ : Profile G} {i} (m : T i ∈ S.frames) (s : tsupport ψ ⊆ S.nhd) (w : S.bound * ψ.peak ≤ U.width) :
    S.Fits (T i) (t i • ψ) :=
  ⟨m, (tsupport_smul_subset ..).trans s, by rw [h.width, peak_smul, max_eq_left (h.pos i).le]; nlinarith [h.pos i]⟩

include h'

theorem disjoint (d : Disjoint U.sites U'.sites) (i) : Disjoint (T i).sites (T' i).sites := d.mono (h.sites i) (h'.sites i)

theorem hasLim_box (x : I → P) (A B : I → Profile G) : HasLim fun i => (T i).box (T' i) (x i) (A i) (B i) :=
  .of_on (U.countable.union U'.countable) fun i => On.mono (on_box ..) (Set.union_subset_union (h.sites i) (h'.sites i))

theorem box (x A B) : U.box U' x A B = ulim 𝒰 fun i => (T i).box (T' i) (x i) (t i • A) (t i • B) := by
  have := h.hasLim_space; have := h.hasLim_K; have := h'.hasLim_space; have := h'.hasLim_K
  simp [Frame.box, h.space, h.K, h'.space, h'.K]

variable [Complete Ω]

theorem hasLim_D (ψ : I → Profile G) : HasLim fun i => (T i).D (T' i) (ψ i) :=
  .of_on (U.countable.union U'.countable) fun i => On.mono (on_D ..) (Set.union_subset_union (h.sites i) (h'.sites i))

theorem le_D (ψ) : (ulim 𝒰 fun i => (T i).D (T' i) (t i • ψ)) ≤ U.D U' ψ := by
  have := h.hasLim_space; have := h'.hasLim_space; have := h.hasLim_D h'; have := h.hasLim_box h'
  refine Frame.le_D.2 ⟨?_, fun x A B k => ?_⟩
  · rw [h.space, h'.space, ← ultralimit_inf]; exact ultralimit_mono₄ (.of_forall fun _ => D_le ..)
  · rw [h.box h']; exact ultralimit_mono₄ (.of_forall fun _ => D_le_box _ _ _ (k.smul _))

end IsLim

theorem exists_subgrid (T : Frame Ω G P) {ψ : Profile G} {m n : ℕ} (l : m ≤ n) {x : Fin n → P}
    (h : T.unit * (n * ψ.area) ≤ exc T.space (univ.inf fun j => T.K (x j) ψ)) :
    ∃ x : Fin m → P, T.unit * (m * ψ.area) ≤ exc T.space (univ.inf fun j => T.K (x j) ψ) := by
  induction n, l using Nat.le_induction with
  | base => exact ⟨x, h⟩
  | succ n _ ih =>
    refine ih (x := fun j => x j.succ) ?_
    rw [Fin.univ_succ, inf_cons, inf_map] at h
    have := h.trans (excess_inf_le₂ ..)
    have := T.excess_space_le₂ (x 0) ψ
    simp only [Function.comp_def, Function.Embedding.coeFn_mk] at *; push_cast at *; linarith

end SteinbergRankThree.Frame
