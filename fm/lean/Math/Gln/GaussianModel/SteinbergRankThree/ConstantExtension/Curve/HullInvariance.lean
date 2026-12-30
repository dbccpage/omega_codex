import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Curve.Defs
import Gln.GaussianModel.Foundations.Nullstellensatz.Shadow.Defs
import Gln.GaussianModel.RankTwo.BaseChange.Slopes.FrameExtension
import Gln.GaussianModel.Foundations.CodesAndCurves.Rigidity.AnyConstant

namespace SteinbergRankThree.Constants
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub MeasureTheory Set Filter

variable {L K : Lin} {ι : Type} [Finite ι] {Z : Flow}

theorem rawHull_equivariant [Tensor L] [Complete L] [Tensor K] [Complete K] {k F : SubField L} {k' : SubField K} (j : PartialFieldEmb F K)
    (ρ : Galois.Action Z K) (le : k ≤ F) (into : ∀ X : L.Sub ι, k X → k' (j X)) (fix : ∀ z (X : K.Sub ι), k' X → ρ z X = X)
    (stable : ∀ z (X : L.Sub ι), F X → ∃ Y, F Y ∧ j Y = ρ z (j X)) (fixed : ∀ X : L.Sub ι, F X → (∀ z, ρ z (j X) = j X) → k X)
    {N A : L.Sub ι} (n : F N) (a : F A) {Λ : ℝ} (l : 0 ≤ Λ) : rawHull k' Λ (j N) (j A) = rawHull k Λ N A := by
  refine (unnormalisedHull_point_le j.toPPoint le into n a l).antisymm (le_rawHull fun S s => ?_)
  have super := Nullstellensatz.supermodular_meanOn (Nullstellensatz.Shadow.lawSupportedIn_ind S)
  obtain ⟨E, sh⟩ := super.exists_shadow (P := (j.range ·)) (Flag.isLat_class _) (j.range.closed ι)
  have inv z t : ρ z (E t) = E t := by
    have mem z {Y : K.Sub ι} : j.range Y → j.range (ρ z Y) := by rintro ⟨X, x, rfl⟩; exact stable z X x
    refine congrArg (· t) ((sh.map (Flag.Map.isEmb_ofEmb (ρ z).toEmb) (fun Y => ⟨fun y => ⟨_, mem z⁻¹ y, ?_⟩, ?_⟩) fun X => ?_).unique sh)
    · exact (ρ.mul_apply ..).symm.trans (by simp)
    · rintro ⟨X, x, rfl⟩; exact mem z x
    · simp only [Flag.meanOn_ind]; rw [← (ρ z).rk_eq (S ⊓ X), Hom.map_inf, fix z S s]; rfl
  have cost t : rawHull k Λ N A ≤ rk (j N) - rk (E t ⊓ j N) + Λ * (rk (E t ⊓ ⊤) - rk (E t ⊓ j A)) := by
    obtain ⟨X, x, e⟩ := sh.mem t
    have e : j X = E t := e
    rw [inf_top_eq, inf_comm, ← excess_eq_rank_sub_rank_inf₂, ← excess_eq_rank_sub_rank_inf₂, ← e, j.exc_apply_apply n x, j.exc_apply_apply x a]
    exact rawHull_le l (fixed X x fun z => e ▸ inv z t)
  have int Y : IntegrableOn (fun t => rk (E t ⊓ Y)) (Icc 0 1) :=
    AntitoneOn.integrableOn_isCompact isCompact_Icc fun _ _ _ _ h => rk_mono (inf_le_inf_right _ (E.antitone h))
  have mean Y : ∫ t in Icc 0 1, rk (E t ⊓ Y) = E.meanOn Y := by
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae ((volume.ae_ne 0).mono fun t ne => ?_)
    obtain neg | pos := ne.lt_or_gt
    · simp [super.eq_top neg (sh.max t (Class.top _)), neg.le, neg.not_ge]
    obtain lo | hi := le_or_gt t 1
    · simp [pos.le, pos.not_ge, lo]
    · simp [super.eq_bot hi (sh.max t (Class.bot _)), pos.not_ge, hi.not_ge, rk_bot]
  have const (x : ℝ) : IntegrableOn (fun _ => x) (Icc (0 : ℝ) 1) := integrable_const x
  have i₁ := (const (rk (j N))).fun_sub (int (j N))
  have i₂ := Integrable.const_mul ((int ⊤).fun_sub (int (j A))) Λ
  have := integral_mono (const _) (Integrable.fun_add i₁ i₂) cost
  rw [integral_add i₁ i₂, integral_const_mul, integral_sub (const _) (int _), integral_sub (int _) (int _), mean, mean, mean, Flag.meanOn_top,
    sh.mean] at this
  have b₁ := sh.le (Z := j N) ⟨N, n, rfl⟩; have b₂ := sh.le (Z := j A) ⟨A, a, rfl⟩
  simp [Flag.meanOn_ind] at this b₁ b₂
  change _ ≤ exc (j N) S + Λ * exc S (j A)
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_comm]
  linear_combination this + b₁ + Λ * b₂

theorem const_of_fixed [World L] [Sheaves L] [Places L] (c : GaussianFoundations.Curve L Z) {X : L.Sub ι} (a : c.Alg X) (h : ∀ z, c.tr z X = X) : c.C X := by
  cases isEmpty_or_nonempty ι
  · rw [show X = ⊤ by ext x; simp [Subsingleton.elim x 0]]; exact Class.top _
  obtain ⟨S, count, o⟩ := exists_on X
  obtain ⟨Φ, p, k, o'⟩ := c.C.ample.exists_packing ι count
  have b := c.Alg.pack (c.alg_of_const k) a
  have e z : c.tr z (pack Φ X) = pack Φ X := by rw [Rigid.map_pack _ (c.alg_of_const k) a, h, c.tr_const k]
  refine RankTwoForms.Slopes.mem_of_pack p k (On.indep_compl o o') ?_
  obtain ⟨y, t, d⟩ := ((Rules.distant_inf c b b).and (c.eventually_dom b)).exists
  simp only [e, inf_idem, tendsto_const_nhds_iff] at t
  rw [eq_of_le_of_rk_le (inf_eq_left.1 (eq_of_le_of_rk_le inf_le_left t.le)) (y.emb.rk_eq d).le]
  exact y.const _

end SteinbergRankThree.Constants
