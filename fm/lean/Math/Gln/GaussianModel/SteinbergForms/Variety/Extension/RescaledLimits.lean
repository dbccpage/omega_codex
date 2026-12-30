import Gln.GaussianModel.SteinbergForms.Variety.Frames
import Gln.GaussianModel.SteinbergForms.Variety.Similarity.RankLimits
import Gln.GaussianModel.MaassForms.RichFields.UltraproductSubfields
noncomputable section

namespace SteinbergForms.Frame
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Cell Filter Topology Finset

variable {G : DimGroup} {I : Type} {E : I → Lin} [∀ i, Tensor (E i)] {P : I → Type} [∀ i, MulAction G (P i)] {𝒰 : Ultrafilter I} {t : I → Width}
  {T T' : ∀ i, Frame (E i) G (P i)} {U U' : Frame (FieldUltraproduct 𝒰 E) G (∀ i, P i)}

structure IsLim (t : I → Width) (T : ∀ i, Frame (E i) G (P i)) (U : Frame (FieldUltraproduct 𝒰 E) G (∀ i, P i)) : Prop where
  width (i) : (T i).width = t i * U.width
  sites (i) : (T i).sites ⊆ U.sites
  space : U.space = ulim 𝒰 fun i => (T i).space
  K (x ψ) : U.K x ψ = ulim 𝒰 fun i => (T i).K (x i) (t i • ψ)

variable (𝒰) in
theorem exists_isLim {w : Width} {r : ℝ} {R : Set Site} (p : w.Pos) (e : ∀ i, (T i).width = t i * w) (c : R.Countable) (s : ∀ i, (T i).sites ⊆ R)
    (q : 0 < r) (l : ∀ᶠ i in 𝒰, r ≤ rk (T i).space) : ∃ U : Frame (FieldUltraproduct 𝒰 E) G (∀ i, P i), IsLim t T U ∧ U.width = w ∧ U.sites = R := by
  have := G.vol_pos p
  have a := HasLim.of_on c fun i => On.mono (T i).on_space (s i)
  have b (x : ∀ i, P i) (ψ : I → Cell G) := HasLim.of_on c fun i => On.mono ((T i).on_K (x i) (ψ i)) (s i)
  refine ⟨⟨ulim 𝒰 fun i => (T i).space, fun x ψ => ulim 𝒰 fun i => (T i).K (x i) (t i • ψ), w, rk (ulim 𝒰 fun i => (T i).space) / G.vol w, R, p,
    div_pos (q.trans_le (le_rk_ultralimit l)) (by positivity), c, on_ultralimit (.of_forall fun i => On.mono (T i).on_space (s i)),
    fun x ψ => on_ultralimit (.of_forall fun i => On.mono ((T i).on_K ..) (s i)), by field_simp, by simp [K_zero],
    by simp [scale_sup, K_sup], by simp [scale_about, K_smul], fun x ψ φ l => ?_⟩, ⟨e, s, rfl, fun _ _ => rfl⟩, rfl, rfl⟩
  refine le_of_tendsto_of_tendsto' (tendsto_exc_ultralimit 𝒰 _ _) (((tendsto_rk_ultralimit 𝒰 _).div_const _).mul_const _) fun i => ?_
  have : (t i).Pos := fun k => pos_of_mul_pos_left ((e i ▸ (T i).width_pos) k) (p k).le
  refine ((T i).exc_le _ (scale_mono _ l)).trans_eq ?_
  simp only [area_scale this, rk_space, e, G.vol_mul]; field_simp

namespace IsLim
variable (h : IsLim t T U) (h' : IsLim t T' U')
include h

theorem pos (i) : (t i).Pos := fun k => pos_of_mul_pos_left ((h.width i ▸ (T i).width_pos) k) (U.width_pos k).le

theorem hasLim_space : HasLim fun i => (T i).space := .of_on U.countable fun i => On.mono (T i).on_space (h.sites i)

theorem hasLim_K (x : ∀ i, P i) (ψ : I → Cell G) : HasLim fun i => (T i).K (x i) (ψ i) :=
  .of_on U.countable fun i => On.mono ((T i).on_K ..) (h.sites i)

theorem tendsto_unit : Tendsto (fun i => (T i).unit * G.vol (t i)) 𝒰 (𝓝 U.unit) := by
  have := h.hasLim_space
  have := G.vol_pos U.width_pos
  convert (tendsto_rk_ultralimit 𝒰 fun i => (T i).space).div_const (G.vol U.width) using 2
  · rw [rk_space, h.width, G.vol_mul]; field_simp
  · rw [← h.space, rk_space]; field_simp

theorem translate (g : G) : IsLim t (fun i => (T i).translate g) (U.translate g) := ⟨h.width, h.sites, h.space, by simp [h.K, scale_translate]⟩

theorem move (g) : IsLim t (fun i => (T i).move g) (U.move g) :=
  have := h.hasLim_space; have := h.hasLim_K
  ⟨h.width, fun i => Set.image_mono (h.sites i), by simp [h.space], by simp [h.K]⟩

theorem unique (k : IsLim t T U') (s : U.sites = U'.sites) : U = U' :=
  let ⟨i⟩ := nonempty_of_neBot (𝒰 : Filter I)
  Frame.ext (h.space.trans k.space.symm) (by simp [funext_iff, h.K, k.K]) ((h.pos i).isUnit.mul_left_cancel ((h.width i).symm.trans (k.width i)))
    (tendsto_nhds_unique h.tendsto_unit k.tendsto_unit) s

theorem fits {i} {S : Frames (E i) G (P i)} {ψ : Cell G} (m : T i ∈ S.frames) (s : ψ.supp ⊆ S.nhd) (w : S.bound • ψ.peak ≤ U.width) :
    S.Fits (T i) (t i • ψ) :=
  ⟨m, (supp_scale_subset ..).trans s, by rwa [h.width, peak_scale (h.pos i), (h.pos i).smul_mul_le]⟩

include h'

theorem disjoint (d : Disjoint U.sites U'.sites) (i) : Disjoint (T i).sites (T' i).sites := d.mono (h.sites i) (h'.sites i)

theorem hasLim_box (x : ∀ i, P i) (A B : I → Cell G) : HasLim fun i => (T i).box (T' i) (x i) (A i) (B i) :=
  .of_on (U.countable.union U'.countable) fun i => On.mono (on_box ..) (Set.union_subset_union (h.sites i) (h'.sites i))

theorem box (x A B) : U.box U' x A B = ulim 𝒰 fun i => (T i).box (T' i) (x i) (t i • A) (t i • B) := by
  have := h.hasLim_space; have := h.hasLim_K; have := h'.hasLim_space; have := h'.hasLim_K
  simp [Frame.box, h.space, h.K, h'.space, h'.K]

variable [∀ i, Complete (E i)]

theorem hasLim_D (ψ : I → Cell G) : HasLim fun i => (T i).D (T' i) (ψ i) :=
  .of_on (U.countable.union U'.countable) fun i => On.mono (on_D ..) (Set.union_subset_union (h.sites i) (h'.sites i))

theorem le_D (ψ) : (ulim 𝒰 fun i => (T i).D (T' i) (t i • ψ)) ≤ U.D U' ψ := by
  have := h.hasLim_space; have := h'.hasLim_space; have := h.hasLim_D h'; have := h.hasLim_box h'
  refine Frame.le_D.2 ⟨?_, fun x A B k => ?_⟩
  · rw [h.space, h'.space, ← ultralimit_inf]; exact ultralimit_mono₄ (.of_forall fun _ => D_le ..)
  · rw [h.box h']; exact ultralimit_mono₄ (.of_forall fun _ => D_le_box _ _ _ (k.scale _))

end IsLim

end SteinbergForms.Frame
