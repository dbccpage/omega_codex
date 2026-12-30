import Gln.GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.BaseExtension
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Holder.LipschitzBumps
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Main
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.IndependentCopies
import Gln.GaussianModel.SteinbergRankThree.Picard.ClassTypes
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.EigenvalueCorrelation.HardSubspaces

namespace SteinbergRankThree.Descent
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass Hodge RankTwoForms.Hybrid Finsupp

def OrderedCopies.comp {B K F : Lin} [Tensor B] [Tensor K] [Tensor F] {e : SitedFieldEmbedding K F} {n} (C : OrderedCopies e n) (f : SitedFieldEmbedding B K) (g : SitedFieldEmbedding K B)
    (h : f.comp g = .id K) : OrderedCopies (e.comp f) n :=
  { C with
    low_mem := fun j l _ _ X => C.low_mem j l (f X)
    view := fun j l => by
      obtain ⟨I, 𝒰, σ, a, b⟩ := C.view j l
      refine ⟨I, 𝒰, σ, a, fun m => ?_⟩
      obtain ⟨Y, y⟩ := b m
      obtain ⟨Y, _, rfl⟩ := exists_ultralimit_eq Y
      refine ⟨g.upow 𝒰 (ulim 𝒰 Y), .trans ?_ y⟩
      simp only [SitedFieldEmbedding.uprod_ultralimit]
      exact congrArg _ (funext fun i => congrArg (e ·) (fEmb_congr h (Y i))) }

namespace Base

variable [Datum] {𝓗 : Type*} [NormedAddCommGroup 𝓗] [NormedSpace ℝ 𝓗] {v : 𝔾 → 𝓗} {A B : Base 𝔾}

theorem Shorter.ofType {y D} (h : Shorter A B y D) (t : A.IsTrue y) (d : B.OfType v D) : A.OfType v y := by
  obtain ⟨C, d⟩ := d
  obtain ⟨c, p, k⟩ := A.v.tower.timelike_H.exists_norm_le
  refine ⟨√c * C, fun a => ?_⟩
  have l := (neg_le_neg (h a.support a)).trans ((neg_le_abs _).trans (abs_dot_le ..))
  have z : A.v.tower.H ⬝ ∑ g ∈ a.support, a g • A.act g y = 0 := (A.trueClasses.sum_mem fun g _ => A.trueClasses.smul_mem (a g) (t.act g)).prim
  grw [mul_assoc, ← d a]
  refine le_of_sq_le_sq ((k _).trans ?_) (by positivity)
  simpa [linearCombination_apply, Finsupp.sum, z, mul_pow, p.le, ← sq] using mul_le_mul_of_nonneg_left l p.le

theorem Flow.Pointed.exists_flat {Φ : A.Flow} (pointed : Φ.Pointed) (hard : Strong A.k) (F : A.Over) (copies : ∀ n, Nonempty (OrderedCopies F.base n))
    {D} (ne : D ≠ 0) (t : F.IsTrue D) (d : F.OfType v D) : ∃ N : A.Over, FlatExt N.base ∧ ∃ y ≠ 0, N.IsTrue y ∧ N.OfType v y := by
  obtain ⟨I, 𝒰, B, _, ⟨f, g, e⟩, ⟨R⟩⟩ := pointed.exists_ruling
  obtain ⟨C, copies, D, ne, t, d⟩ : ∃ C : B.toBase.Over, (∀ n, Nonempty (OrderedCopies C.base n)) ∧ ∃ D ≠ 0, C.IsTrue D ∧ C.OfType v D :=
    ⟨((F.incl.upow 𝒰).comp f).toOver, fun n => ⟨((copies n).some.upow 𝒰).comp f.emb g.emb (congrArg (·.emb) e)⟩, _,
      (map_ne_zero_iff _ (F.diag 𝒰).injective).2 ne, (A.kind v).cl_mem (F.diag 𝒰) ⟨t, d⟩⟩
  replace R : B.toBase.self.Ruling := R
  obtain ⟨T, c⟩ : ∃ T, R.surf.IsChange T C.incl.emb := ⟨_, (R.ground.toMap C.base).change⟩
  obtain ⟨zero, true⟩ := R.same_isTrue C.incl c t
  obtain ⟨i⟩ := imitated (K := R.ground) (F := ⟨C.k, T⟩) ⟨_, c⟩ (R.hasTowers R.ground.id) (hard.map B.base) copies true
    fun z => ne ((R.same _ c).cl.map_eq_zero_iff.1 (Prod.ext zero z))
  obtain ⟨N, y, flat, t', n, s⟩ := R.exists_flat_true c t i
  exact ⟨B.trans N, (FlatExt.of_comp f.emb (by rw [f.comm]; exact flatExt_udiag _ 𝒰)).trans flat, y, n, t', s.ofType t' d⟩

end Base
end SteinbergRankThree.Descent
