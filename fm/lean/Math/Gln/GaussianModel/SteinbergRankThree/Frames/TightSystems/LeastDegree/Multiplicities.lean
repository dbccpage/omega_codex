import Gln.GaussianModel.SteinbergRankThree.Frames.TightSystems.TightSystem
import Gln.GaussianModel.SteinbergRankThree.Frames.TightSystems.JetBundle
import Gln.GaussianModel.SteinbergRankThree.Frames.Degrees.Basic
import Gln.GaussianModel.SteinbergRankThree.Frames.Inclusions.Basic
import Gln.GaussianModel.SteinbergRankThree.Surface.FatPointVanishing

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {T : Frame Ω G P} {β : Profile G} {Y Z : Sys Ω} {ε Λ a r d : ℝ}

theorem thin_hull_bundle_le (m : T ∈ v.frames) (f : S.Fits T β) (n : β ≠ 0) (z : Z.Over v.const v.field) (l : 0 < Λ) (e : 0 < ε) :
    ∀ᶠ α : Profile G in thin G,
      β.area * (v.bundle T β Z).hull v.const (Λ / β.area) ≤ α.area * (v.pad T α * Z).hull v.const (Λ / α.area) + ε := by
  obtain ⟨N, A, R, -, d, oN, oA, rfl⟩ := Z.exists_off T.countable
  replace oN : On T.sitesᶜ N := by sites
  replace oA : On T.sitesᶜ A := by sites
  obtain ⟨c, a, p⟩ := Sys.over_sys.1 z
  have b := Divisor.area_pos.2 n
  have u := T.unit_pos
  have near := v.excess_jets_le_excess_mark m f v.tower.small Level.bot_fixes (v.fieldAt_bot.ge a) oA (ε := ε * T.unit * exc N A * β.area / Λ) (by positivity)
  have rank := v.excess_inf_space_jets₂ m f (v.dom_iff.2 ⟨a, oA⟩) c oN
  rw [pow_unit] at rank
  rw [show v.tower.level.thin = thin G from Level.thin_bot] at near
  filter_upwards [near, S.thin_fits f.mem, thin_ne_zero] with α near f' n'
  have b' := Divisor.area_pos.2 n'
  have : rawHull v.const (Λ / β.area) (N ⊓ T.space) (v.jets T β A) - ε * T.unit * exc N A ≤
      rawHull v.const (Λ / α.area) (N ⊓ T.space) (A ⊔ T.K v.pt α) :=
    le_unnormalisedHull_of_le (v.const.inf c (v.const_space m)) (by positivity) fun K k i => by
      have i : K ≤ T.space.pow Unit := by simpa using i.trans inf_le_right
      grw [rawHull_le (by positivity) k, near v (.refl _) rfl K k i, T.excess_mark_right _ _ i, pow_unit]
      exact le_of_eq (by field)
  rw [v.bundle_sys m f oN (v.dom_iff.2 ⟨a, oA⟩), Sys.hull_sys, rank, Sys.hull_eq_div, Sys.rank_mul, v.rank_pad f', pad,
    sys_mul T.on_space (T.on_K ..) oN oA, Sys.raw_sys_eq_unnormalisedHull, Sys.rank_sys, inf_comm T.space, sup_comm]
  linear_combination (norm := (apply le_of_eq; field)) this / (T.unit * exc N A)

theorem IsFree.hull_le [v.Pointed] (h : v.IsFree ε d β Y) (y : Y.Over v.const v.field) (n : β ≠ 0) (p : 0 < a) :
    β.area * Y.hull v.const ((2 * a) ^ 2 / β.area) + 2 * (β.area * Y.hull v.const (a ^ 2 / β.area)) ≤ 3 * a * d + 6 * ε * a ^ 2 := by
  obtain ⟨T, m, Z, f, z, i⟩ := h
  have b := Divisor.area_pos.2 n
  have c (r : ℝ) : β.area * Y.hull v.const (r ^ 2 / β.area) ≤ β.area * (v.bundle T β Z).hull v.const (r ^ 2 / β.area) + ε * r ^ 2 := by
    linear_combination (norm := (apply le_of_eq; field))
      β.area * (i.covers v.rich y (v.over_bundle m f n z.over)).hull_le (Λ := r ^ 2 / β.area) (by positivity)
  refine le_of_forall_pos_le_add fun δ e => ?_
  have e : 0 < δ / 4 := by positivity
  obtain ⟨α, h, h₁, h₂⟩ := ((z.hull_le_of_le m (r := 2 * a) p (by linarith) e).and ((thin_hull_bundle_le m f n z.over (pow_pos p 2) e).and
    (thin_hull_bundle_le m f n z.over (Λ := (2 * a) ^ 2) (by positivity) e))).exists
  rw [mul_div_cancel_right₀ _ p.ne'] at h
  linarith [c a, c (2 * a)]

end SteinbergRankThree.Surface.Var

namespace Maass.Sys
open GaussianFoundations GaussianFoundations.Galois Lin.Sub SteinbergRankThree Hulls

theorem Over.exists_small {Ω : Lin} [Tensor Ω] [Complete Ω] {k F : SubField Ω} {Y : Sys Ω} {L ε : ℝ} (y : Y.Over k F) (r : k.Rich) (le : k ≤ F)
    (l : 0 < L) (e : 0 ≤ ε) (e1 : ε ≤ 1) (lo : (1 - ε) * L ≤ Y.hull k L) (hi : Y.hull k (4 * L) ≤ (1 + ε) * L) :
    ∃ N A, (sys N A).Over k F ∧ A ≤ N ∧ Into k ε Y (sys N A) ∧ rk N ≤ (1 + ε) * L * exc N A := by
  obtain ⟨N, A, rfl⟩ := Y.exists_rep
  obtain ⟨n, a, p⟩ := over_sys.1 y
  have m := isMinimiser n (Λ := 4 * L) (by positivity) A
  generalize minimiser k _ N A = D at m
  obtain ⟨f, c, ker⟩ : ∃ f : Ω.Map Unit Unit, k f.graph ∧ f.ker = D :=
    let ⟨C, c, i⟩ := r.exists_isCompl (Nullstellensatz.Constants.le_baseConstantPart m.mem); ⟨projAlong i.symm, hasMap_projAlong _ c m.mem, ker_projAlong _⟩
  rw [hull_sys, le_div_iff₀ p] at lo
  rw [hull_sys, div_le_iff₀ p] at hi
  have share : 3 * exc D A ≤ 2 * ε * exc N A := le_of_mul_le_mul_left (by linarith [m.tangent l.le]) l
  have rank : exc (f.image N) (f.image (N ⊓ A)) = exc N A - exc D A := by
    rw [Including.excess_image_eq_excess_preimage₄, f.preimage_image, ker, exc_sup_eq_sub_of_le m.le, excess_self_inf₃, excess_inf_right_of_le₂ m.le]
  have z := exc_nonneg D A
  have pos : 0 < exc (f.image N) (f.image (N ⊓ A)) := by nlinarith
  refine ⟨f.image N, f.image (N ⊓ A), over_sys.2 ⟨Class.relImage _ c n, Class.relImage _ (le c) (F.inf (le n) a), pos⟩, f.image_mono inf_le_left,
    (into_of_map (ε := ε) (δ := 0) r pos c le_rfl ?_ (by linarith) le_rfl).mono (by simp), ?_⟩
  · rw [f.preimage_image, ker, inf_of_le_right (sup_le inf_le_left m.le), dist_of_le le_sup_left, sup_comm, ← exc, excess_inf_right_of_le₂ m.le]
    nlinarith
  · rw [rank, f.rk_image, ker]
    nlinarith [m.eq, mul_nonneg l.le z]

end Maass.Sys
