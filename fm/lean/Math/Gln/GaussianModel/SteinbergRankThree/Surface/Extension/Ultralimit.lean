import Gln.GaussianModel.SteinbergRankThree.Surface.Extension.RescaledLimits
noncomputable section
namespace SteinbergRankThree.Surface
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Maass.Divisor Filter Topology Finset SteinbergRankThree.Frame
open scoped Pointwise

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P I : Type} [MulAction G P] {𝒰 : Ultrafilter I} {t : I → ℝ} {S : Surface Ω G P}

def IsConnected (s : Set (Frame Ω G P)) : Prop :=
  ∀ {ψ : Profile G}, ψ ≠ 0 → ∃ c : ℝ, ∀ w > 0, ∃ T ∈ s, T.width = w ∧ ∀ x, T.K x ((c * w) • ψ) = ⊥

variable (S 𝒰 t) in
structure Limits where
  set : Set (Frame (FieldUltrapower 𝒰 Ω) G (I → P))
  seq : Frame (FieldUltrapower 𝒰 Ω) G (I → P) → I → Frame Ω G P
  mem {U} : U ∈ set → ∀ i, seq U i ∈ S.frames
  lim {U} : U ∈ set → IsLim t (seq U) U
  D {U U' ψ} : Frames.Fits ⟨set, S.bound, S.nhd⟩ U ψ → Frames.Fits ⟨set, S.bound, S.nhd⟩ U' ψ → Disjoint U.sites U'.sites →
    U.D U' ψ = ulim 𝒰 fun i => (seq U i).D (seq U' i) (t i • ψ)

namespace Limits
variable (Λ : S.Limits 𝒰 t) {U U' : Frame (FieldUltrapower 𝒰 Ω) G (I → P)} {ψ A B C E : Profile G} {ι : Type} [Fintype ι]
  {L : ι → Frame (FieldUltrapower 𝒰 Ω) G (I → P)} {α : ι → Profile G}

abbrev data : Frames (FieldUltrapower 𝒰 Ω) G (I → P) := ⟨Λ.set, S.bound, S.nhd⟩

theorem fits (f : Λ.data.Fits U ψ) (i) : S.Fits (Λ.seq U i) (t i • ψ) := (Λ.lim f.mem).fits (Λ.mem f.mem i) f.small f.wide

theorem isStar (s : Λ.data.IsStar U L α) (i) : S.IsStar (Λ.seq U i) (fun k => Λ.seq (L k) i) (t i • α ·) :=
  have h := Λ.lim s.mem; have l (k) := Λ.lim (s.fits k).mem
  ⟨Λ.mem s.mem i, by simp only [peak_smul, h.width, max_eq_left (h.pos i).le, ← mul_sum]; nlinarith [h.pos i, s.wide],
    fun k => Λ.fits (s.fits k) i, fun k => h.disjoint (l k) (s.root k) i, fun _ _ n => (l _).disjoint (l _) (s.leaves n) i⟩

theorem tendsto_area (m : U ∈ Λ.set) (ψ : Profile G) : Tendsto (fun i => (Λ.seq U i).unit * (t i • ψ).area) 𝒰 (𝓝 (U.unit * ψ.area)) := by
  simpa [((Λ.lim m).pos _).le, mul_assoc] using (Λ.lim m).tendsto_unit.mul_const ψ.area

theorem excess_kernel_ultralimit (f : Λ.data.Fits U ψ) (x) : exc U.space (U.K x ψ) = U.unit * ψ.area := by
  have h := Λ.lim f.mem; have := h.hasLim_space; have := h.hasLim_K
  rw [h.space, h.K]
  exact tendsto_nhds_unique ((tendsto_exc_ultralimit 𝒰 _ _).congr fun i => S.exc_K (Λ.fits f i) _) (Λ.tendsto_area f.mem ψ)

section
variable (f : Λ.data.Fits U ψ) (f' : Λ.data.Fits U' ψ) (d : Disjoint U.sites U'.sites)
include f f' d

theorem le_layer (x) (l : A ≤ C) (k : ∀ u v, A u < C u → 0 < B v → C u - A u + B v ≤ ψ (v * u⁻¹) ∧ C u + B v ≤ E v) :
    (U.D U' ψ ⊔ U.space ⊓ U'.K x E) ⊓ U.K x A ≤ U.K x C ⊓ U'.space ⊔ U.K x A ⊓ U'.K x B := by
  have h := Λ.lim f.mem; have := h.hasLim_space; have := h.hasLim_K
  have h' := Λ.lim f'.mem; have := h'.hasLim_space; have := h'.hasLim_K; have := h.hasLim_D h'
  have r (i) := S.le_layer (Λ.fits f i) (Λ.fits f' i) (h.disjoint h' d i) (x i) (B := t i • B) (E := t i • E) (scale_mono (t i) l)
    (by simpa [(h.pos i).le, h.pos i, ← mul_sub, ← mul_add] using k)
  simpa only [Λ.D f f' d, h.K, h.space, h'.K, h'.space, ultralimit_inf, ultralimit_sup] using ultralimit_mono₄ (𝒰 := 𝒰) (.of_forall r)

theorem mul_le (s : Finset G) (c : tsupport C ⊆ (s : Set G) * S.nhd) (w : S.bound * (#s * C.peak) ≤ U.width) (x)
    (k : ∀ u v, A u < C u → 0 < ψ v → C u - A u + ψ v ≤ B (v * u)) : U.K x A ⊓ U'.K x B ≤ U.D U' ψ ⊔ U.K x C ⊓ U'.space := by
  have h := Λ.lim f.mem; have := h.hasLim_K
  have h' := Λ.lim f'.mem; have := h'.hasLim_space; have := h'.hasLim_K; have := h.hasLim_D h'
  have r (i) := S.mul_le_of_cover s (Λ.fits f i) (Λ.fits f' i) (h.disjoint h' d i) ((tsupport_smul_subset (t i) C).trans c)
    (by rw [peak_smul, h.width, max_eq_left (h.pos i).le]; nlinarith [h.pos i]) (x i) (A := t i • A) (B := t i • B)
    (by simpa [(h.pos i).le, h.pos i, ← mul_sub, ← mul_add] using k)
  simpa only [Λ.D f f' d, h.K, h'.K, h'.space, ultralimit_inf, ultralimit_sup] using ultralimit_mono₄ (𝒰 := 𝒰) (.of_forall r)

end

theorem grids (s : tsupport ψ ⊆ S.nhd) : ∃ δ > 0, ∃ w, ∀ r > 0, ∀ U ∈ Λ.set, r * w ≤ U.width → ∃ (n : ℕ) (x : Fin n → I → P),
    δ * (U.width / r) ^ 2 ≤ n ∧ U.unit * (n * (r • ψ).area) ≤ exc U.space (univ.inf fun j => U.K (x j) (r • ψ)) := by
  obtain ⟨δ, p, w, H⟩ := S.grids s
  refine ⟨δ, p, w, fun r q U m l => ⟨⌈δ * (U.width / r) ^ 2⌉₊, ?_⟩⟩
  have h := Λ.lim m; have := h.hasLim_space; have := h.hasLim_K
  choose n x a b using fun i => H (t i * r) (mul_pos (h.pos i) q) _ (Λ.mem m i) (by rw [h.width]; nlinarith [h.pos i])
  choose x b using fun i => exists_subgrid _ (m := ⌈δ * (U.width / r) ^ 2⌉₊)
    (by simpa [h.width, mul_div_mul_left _ _ (h.pos i).ne'] using a i) (b i)
  simp only [← scale_scale (h.pos _).le, mul_left_comm (Frame.unit _)] at b ⊢
  refine ⟨fun j i => x i j, Nat.le_ceil _, ?_⟩
  simpa only [h.space, h.K, ultralimit_finsetInf] using le_of_tendsto_of_tendsto' ((Λ.tendsto_area m _).const_mul _) (tendsto_exc_ultralimit 𝒰 _ _) b

theorem star_le (s : Λ.data.IsStar U L α) : exc (U.space ⊓ univ.inf fun k => (L k).space) (univ.sup fun k => U.D (L k) (α k)) ≤
    U.unit * (U.width + ∑ k, ((L k).width + S.bound * (α k).peak)) ^ 2 * ∏ k, ((L k).unit * (α k).area) := by
  have h := Λ.lim s.mem; have l (k) := Λ.lim (s.fits k).mem
  have := h.hasLim_space; have := fun k => (l k).hasLim_space; have := fun k => h.hasLim_D (l k)
  have f (k) : Λ.data.Fits U (α k) := ⟨s.mem, (s.fits k).small, le_trans
    (mul_le_mul_of_nonneg_left (single_le_sum (fun k _ => (α k).peak_nonneg) (mem_univ k)) S.bound_pos.le) s.wide⟩
  have := le_of_tendsto_of_tendsto' (tendsto_exc_ultralimit 𝒰 _ _) ((h.tendsto_unit.mul_const ((U.width + ∑ k, ((L k).width + S.bound * (α k).peak)) ^ 2)).mul
    (tendsto_finsetProd univ fun k _ => Λ.tendsto_area (s.fits k).mem (α k))) fun i => (S.star_le (Λ.isStar s i)).trans_eq <| by
      simp only [peak_smul, h.width, (l _).width, max_eq_left (h.pos i).le, mul_left_comm S.bound, ← mul_add, ← mul_sum]; ring
  simpa only [Λ.D (f _) (s.fits _) (s.root _), h.space, (l _).space, ultralimit_inf, ultralimit_finsetInf, ultralimit_finsetSup] using this

theorem lists (w₀ : ℝ) (w : ι → ℝ) (α : ι → Profile G) : ∀ ε > 0, ∃ (n : ℕ) (β : Fin n → Profile G), (∀ j, tsupport (β j) ⊆ S.nhd ∧ ∀ u, β j u ≤ ε) ∧
    ∑ j, (β j).area ≤ (w₀ + ∑ k, (w k + S.bound * (α k).peak)) ^ 2 + ε ∧
      ∀ r > 0, ∀ U L, Λ.data.IsStar U L (r • α ·) → U.width = r * w₀ → (∀ k, (L k).width = r * w k) → ∃ x : Fin n → I → P,
        U.unit * r ^ 2 * ((w₀ + ∑ k, (w k - S.bound * (α k).peak)) ^ 2 - ε) * ∏ k, ((L k).unit * (r • α k).area) ≤
          exc (U.space ⊓ univ.inf fun k => (L k).space) (univ.inf fun j => (univ.sup fun k => U.D (L k) (r • α k)) ⊔ U.K (x j) (r • β j)) := by
  intro ε p
  obtain ⟨n, β, a, b, H⟩ := S.lists w₀ w α ε p
  refine ⟨n, β, a, b, fun r q U L s e e' => ?_⟩
  have h := Λ.lim s.mem; have l (k) := Λ.lim (s.fits k).mem
  have := h.hasLim_space; have := h.hasLim_K; have := fun k => (l k).hasLim_space; have := fun k => h.hasLim_D (l k)
  have f (k) : Λ.data.Fits U (r • α k) := ⟨s.mem, (s.fits k).small, le_trans
    (mul_le_mul_of_nonneg_left (single_le_sum (fun k _ => (r • α k).peak_nonneg) (mem_univ k)) S.bound_pos.le) s.wide⟩
  choose x H using fun i => H (t i * r) (mul_pos (h.pos i) q) (Λ.seq U i) (fun k => Λ.seq (L k) i)
    (by simpa only [scale_scale (h.pos i).le] using Λ.isStar s i) (by rw [h.width, e, mul_assoc]) fun k => by rw [(l k).width, e', mul_assoc]
  simp only [← scale_scale (h.pos _).le, mul_pow, ← mul_assoc (Frame.unit _)] at H
  have := le_of_tendsto_of_tendsto' (((h.tendsto_unit.mul_const _).mul_const _).mul
    (tendsto_finsetProd univ fun k _ => Λ.tendsto_area (s.fits k).mem (r • α k))) (tendsto_exc_ultralimit 𝒰 _ _) H
  exact ⟨fun j i => x i j, by
    simpa only [Λ.D (f _) (s.fits _) (s.root _), h.space, h.K, (l _).space, ultralimit_inf, ultralimit_sup, ultralimit_finsetInf, ultralimit_finsetSup] using this⟩

theorem exists_surface (c : IsConnected Λ.set) (a : ∀ {U}, U ∈ Λ.set → ∀ g, U.translate g ∈ Λ.set) (b : ∀ {U}, U ∈ Λ.set → ∀ g, U.move g ∈ Λ.set) :
    ∃ S' : Surface (FieldUltrapower 𝒰 Ω) G (I → P), S'.bound = S.bound ∧ S'.nhd = S.nhd ∧ S'.frames = Λ.set := by
  refine ⟨{ Λ.data with
    one_le_bound := S.one_le_bound, nhd_mem := S.nhd_mem, compact_nhd := S.compact_nhd, exists_frame := fun p => ?_, translate_mem := a
    move_mem := b, exc_K := Λ.excess_kernel_ultralimit, le_layer := fun f f' d x _ _ _ _ => Λ.le_layer f f' d x
    mul_le_of_cover := fun s f f' d c w x _ _ => Λ.mul_le f f' d s c w x, grids := Λ.grids, connected := c, star_le := Λ.star_le
    lists := Λ.lists }, rfl, rfl, rfl⟩
  obtain ⟨ψ, n⟩ := (thin_ne_zero (G := G)).exists
  obtain ⟨_, h⟩ := c n
  exact (h _ p).imp fun _ h => ⟨h.1, h.2.1⟩

end Limits
end SteinbergRankThree.Surface
