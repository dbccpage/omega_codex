import Gln.GaussianModel.RankTwo.SecondReduction.Series.Layers.LayerSubspaces
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Layers.Tiles
import Gln.GaussianModel.RankTwo.Square.Margins.Basic
import Gln.GaussianModel.RankTwo.Square.Kernels.ZerosAndPoles

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations Lin.Sub Filter Topology Square

variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ]

namespace Layer
variable (Λ : Layer L) {X : L.Sub ι} {c : ℝ}

theorem subbundle_cut (b : Bdl X) : Bdl (Λ.cut X) := Bdl.sup (Bdl.inf b (Bdl.pow Λ.bundle_M)) (Bdl.pow Λ.isBundle_layer)

theorem height_top : Λ.height (⊤ : L.Sub Unit) = (ht Λ.M - ht Λ.N) / Λ.size := by simp [height]

theorem ht_cut_le (b : Bdl X) : ht (Λ.cut X) + ht (X ⊓ Λ.N.pow ι) ≤ ht (X ⊓ Λ.M.pow ι) + ht (Λ.N.pow ι) := by
  have := ht_sup_add_inf (Bdl.inf b (Bdl.pow Λ.bundle_M)) (Bdl.pow Λ.isBundle_layer)
  rwa [inf_assoc, inf_eq_right.2 (Λ.pow_le (ι := ι))] at this

variable {Λ} (h : SlopesGe 0 Λ.N Λ.M (-c))
include h

theorem le_ht_cut (p : 0 ≤ c) (b : Bdl X) : ht (Λ.M.pow ι) ≤ ht (Λ.cut X) + c * Nat.card ι * Λ.size := by
  have a := le_ht_of_pow (K' := Λ.N) (K := Λ.M) (c := c) (d := ht Λ.M - c * rk Λ.M) (fun X b l l' => by linarith [slopesGe_zero.1 h X b l l']) ι _
    (Λ.subbundle_cut b) (Λ.le_cut X) (Λ.cut_le X)
  grw [← rk_mono (Λ.le_cut X), rk_pow] at a
  rw [ht_pow Λ.bundle_M, size]; linarith

theorem height_le {S} (m : On S Λ.M) (n : On S Λ.N) (o : On Sᶜ X) (b : Bdl X) : Λ.height X ≤ ht X + c * rk X := by
  have a := Λ.ht_cut_le b
  rw [ht_inf_pow b Λ.bundle_M (by sites), ht_inf_pow b Λ.isBundle_layer (by sites)] at a
  rw [height, div_le_iff₀ Λ.size_pos, size]
  nlinarith [slopesGe_zero.1 h _ Λ.isBundle_layer le_rfl Λ.lt.le, rk_nonneg X]

end Layer

variable [Sheaves L] [Places L] {Θ : Integers.Theta L} (Q : Square Θ)

structure Room where
  w : ℝ
  mass_lt : mass tileProfile < w
  margin {χ} : χ ∈ gentleProfilesBelowTileProfile → Q.Margin χ w w

instance [Q.Margins] : Nonempty (Room Q) :=
  have ⟨C, _, h⟩ := Q.exists_margin 1
  ⟨max (C * 64) (mass tileProfile + 1), by simp, fun m => (h m.1).mono (by simp) (by simp)⟩

namespace Room
variable {Q} (r : Room Q) (F : Q.Factor) (l : r.w ≤ F.width) (T : Tile) (p : 0 < T.area) {Z : L.Sub ι} {χ : Posn → ℝ}

theorem pos : 0 < r.w := gentle_tileProfile.profile.mass_nonneg.trans_lt r.mass_lt

include l in
theorem rk_sub : F.width * (rk (F.K T.lo ⊓ F.T r.w) - rk (F.K T.hi ⊓ F.T r.w)) = T.area := by
  rw [mul_sub, F.rk_K_T T.lo_mem.1.profile (r.margin T.lo_mem).mass_le l, F.rk_K_T T.hi_mem.1.profile (r.margin T.hi_mem).mass_le l, Tile.area]; ring

theorem _root_.RankTwoForms.Integers.Tile.K_le : F.K T.hi ≤ F.K T.lo := F.K_anti T.lo_mem.1.profile T.hi_mem.1.profile T.le

def layer : Layer L where
  M := F.K T.lo ⊓ F.T r.w
  N := F.K T.hi ⊓ F.T r.w
  bundle_M := F.bundle_kernel_inf_truncation (r.margin T.lo_mem).tame _
  isBundle_layer := F.bundle_kernel_inf_truncation (r.margin T.hi_mem).tame _
  lt := (inf_le_inf_right _ (T.K_le F)).lt_of_ne fun e => p.ne (by simpa [e] using r.rk_sub F l T)

theorem size_layer : F.width * (r.layer F l T p).size = T.area := r.rk_sub F l T

theorem slopes_layer : SlopesGe 0 (r.layer F l T p).N (r.layer F l T p).M (-r.w) := (r.margin T.lo_mem).quot F le_rfl l _

theorem inf_sup (k : (F.K tileProfile).pow ι ≤ Z) : Z ⊓ (r.layer F l T p).M.pow ι ⊔ (F.K T.hi).pow ι = Z ⊓ (F.K T.lo).pow ι ⊔ (F.K T.hi).pow ι := by
  rw [← F.K_T_sup_K T.lo_mem.1.profile gentle_tileProfile.profile T.lo_mem.2 r.mass_lt.le l, Lin.Sub.pow_sup, ← inf_sup_assoc_of_le _ k, sup_assoc,
    ← Lin.Sub.pow_sup, sup_eq_right.2 (F.K_anti T.hi_mem.1.profile gentle_tileProfile.profile T.hi_mem.2), layer]

theorem image_layer (k : (F.K tileProfile).pow ι ≤ Z) (f : Mat ι κ) :
    (r.layer F l T p).image Z f = F.width * exc ((Z ⊓ (F.K T.lo).pow ι).map f) ((F.K T.hi).pow κ) / T.area := by
  have : (Z ⊓ (r.layer F l T p).M.pow ι).map f ≤ (F.T r.w).pow κ := map_le_iff.2 (inf_le_right.trans ((pow_mono inf_le_right).trans (pow_le_comap ..)))
  rw [← r.size_layer F l T p, mul_div_mul_left _ _ F.width_ne_zero, exc, ← Layer.map_sup_pow, ← r.inf_sup F l T p k, Layer.map_sup_pow,
    ← exc, Layer.image, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]
  congr 3; exact (congrArg _ (Lin.Sub.pow_inf ..)).trans (by rw [← inf_assoc, inf_right_comm, inf_eq_left.2 this])

def potential (Z : L.Sub ι) (χ : Posn → ℝ) : ℝ := F.width * (ht ((F.K χ ⊓ F.T r.w).pow ι) - ht (Z ⊓ (F.K χ ⊓ F.T r.w).pow ι)) + r.w * Nat.card ι * mass χ

theorem potential_sub (Z : L.Sub ι) : letI Λ := r.layer F l T p; r.potential F Z T.hi - r.potential F Z T.lo =
    F.width * (ht (Λ.N.pow ι) - ht (Λ.M.pow ι) + ht (Z ⊓ Λ.M.pow ι) - ht (Z ⊓ Λ.N.pow ι) + r.w * Nat.card ι * Λ.size) := by
  have := r.size_layer F l T p
  simp only [potential, Tile.area, layer] at this ⊢; linear_combination -r.w * Nat.card ι * this

include l in
theorem monotoneOn_potential (b : Bdl Z) : MonotoneOn (r.potential F Z) gentleProfilesBelowTileProfile := fun χ m χ' m' k => by
  let T : Tile := ⟨χ, χ', m, m', k⟩
  rcases lt_or_ge 0 T.area with p | p
  · refine sub_nonneg.1 ((r.potential_sub F l T p Z).ge.trans' (mul_nonneg F.width_pos.le ?_))
    linarith [(r.layer F l T p).ht_cut_le b, Layer.le_ht_cut (r.slopes_layer F l T p) r.pos.le b]
  · have e : F.K χ' ⊓ F.T r.w = F.K χ ⊓ F.T r.w := F.eq_of_le (inf_le_inf_right _ (T.K_le F)) (by linarith [r.rk_sub F l T])
    have := r.pos
    rw [potential, potential, e]; gcongr _ + _ * ?_
    exact MeasureTheory.integral_mono m.1.profile.integrable m'.1.profile.integrable k

theorem potential_le : ∃ C, ∀ (F : Q.Factor) (Z : L.Sub ι), r.w ≤ F.width → Bdl Z →
    r.potential F Z tileProfile - r.potential F Z 0 ≤ F.width * ht (Z ⊓ (F.T r.w).pow ι) + C := by
  refine ⟨Nat.card ι * ((r.w - mass tileProfile) * comass tileProfile + Q.E tileProfile + r.w * mass tileProfile), fun F Z l b => ?_⟩
  have t := (r.margin bump_mem_profilesBelowBump).tame
  have := mul_nonneg F.width_pos.le (Degrees.ht_nonneg (Bdl.inf b (Bdl.pow (F.bundle_kernel_inf_truncation t r.w))))
  rw [← F.ht_K_T t r.mass_lt l, potential, potential, ht_pow (F.bundle_kernel_inf_truncation t _)]
  simp [ht_pow]; linarith

theorem height_le {C} (b : Bdl Z) (h : r.potential F Z T.hi - r.potential F Z T.lo ≤ C * T.area) : (r.layer F l T p).height Z ≤ C := by
  rw [r.potential_sub F l T p, ← r.size_layer F l T p, mul_left_comm, mul_le_mul_iff_right₀ F.width_pos] at h
  have := Layer.le_ht_cut (r.slopes_layer F l T p) r.pos.le (Bdl.bot (ι := ι))
  rw [Layer.cut, bot_inf_eq, bot_sup_eq] at this
  rw [Layer.height, div_le_iff₀ (Layer.size_pos _)]; linarith [(r.layer F l T p).ht_cut_le b]

theorem le_height {C} (h : r.potential F (⊥ : L.Sub Unit) T.hi - r.potential F (⊥ : L.Sub Unit) T.lo ≤ C * T.area) :
    -C ≤ (r.layer F l T p).height (⊤ : L.Sub Unit) := by
  rw [r.potential_sub F l T p, ← r.size_layer F l T p, mul_left_comm, mul_le_mul_iff_right₀ F.width_pos] at h
  rw [Layer.height_top, le_div_iff₀ (Layer.size_pos _)]
  simp at h; linarith [mul_pos r.pos (r.layer F l T p).size_pos]

end Room
end RankTwoForms.Integers
