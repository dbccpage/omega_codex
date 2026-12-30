import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.ProductCover
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Quotient

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.StrongRankDescent

open CategoryTheory QuaternionForms RamanujanBound RamanujanBound.Axes Filter Topology Tests.Filtration Robustness Robustness.Link Finset
open GaussianFoundations.Laurent (UltraPower)
open GenericFibreTheory.Rational (toQuot)
open Summit.Model (dim)
open Summit.Model.Over (IsOver Kernels mem_step)
open Grand.Limit (Divisors IsConvex)
open Products.Rough (HasLengths)
open Transport (IsAmple)
open Diagonal.PartialClassEmbedding (ground groundMap ground_mem)
open Robustness.Values (Bed Hall)
open Robustness.Covers (Cvx)

variable {P : Type} [Divisors P] {d k N : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {a h : Deg H} {M F : Y.Mod H} {ε η m r c : ℝ}

structure IsSheet (F : Y.Mod H) (h : Deg H) (r c : ℝ) : Prop where
  pos : 0 ≤ r
  mem : c ∈ Set.Ioc 0 (2 * d + 2 : ℝ)
  space (a : Deg H) : IsLat Y.C (F.obj a)
  rows (a : Deg H) : IsOver F a ∧ tame F a = ⊤
  size {a : Deg H} : Cvx a → dim F a = r * X.vol (a + c • h).1
  kernels (a v : Deg H) : Kernels F a v 0

namespace IsSheet

variable (f : IsSheet F h r c) (cv : Cvx h)
include f cv

theorem dim_le {x : ℝ} (p : 0 ≤ x) (low : Cvx a) (high : Cvx (x • h - a)) : dim F a ≤ (x + (2 * d + 2)) ^ d * (r * X.vol h) := by
  rw [f.size low, mul_left_comm, ← X.vol_smul cv (by positivity)]
  exact mul_le_mul_of_nonneg_left (Robustness.Covers.vol_le X (b := (x + (2 * d + 2)) • h) (low.add (cv.smul f.mem.1.le)) (high.add (cv.smul (sub_nonneg.2 f.mem.2))).congr) f.pos

theorem exists_modulus (K : ℝ) : ∃ ω, Tendsto ω (𝓝[>] 0) (𝓝 0) ∧ HasModulus F h K ω := by
  refine ⟨fun θ => (|(1 + θ / c) ^ d - 1| + θ) * ((|K| + (2 * d + 2)) ^ d * (r * X.vol h)), (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds,
    fun a v low high θ ⟨z, _⟩ k l => ?_⟩
  have le := f.dim_le cv (abs_nonneg K) low (high.add (cv.smul (sub_nonneg.2 (le_abs_self K)))).congr
  have pos := Summit.Model.dim_nonneg (M := F) (a := a)
  have : dim F (a + v) ≤ (1 + θ / c) ^ d * dim F a := by
    have := f.mem.1
    have c0 := cv.smul f.mem.1.le
    rw [f.size low, f.size (low.add k), mul_left_comm, ← X.vol_smul (low.add c0) (by positivity)]
    exact mul_le_mul_of_nonneg_left (Robustness.Covers.vol_le X (b := (1 + θ / c) • (a + c • h)) ((low.add k).add c0) 
      ((l.add (low.smul (div_pos z this).le)).congr (by match_scalars <;> field_simp <;> ring))) f.pos
  beta_reduce
  exact ⟨(f.kernels a v).mono (mul_nonneg (by positivity) (pos.trans le)), by grw [← le, ← le_abs_self]; nlinarith, by grw [← le, ← abs_nonneg, zero_add]⟩

end IsSheet

end FormsAsCovers.Summit.Prime.StrongRankDescent
