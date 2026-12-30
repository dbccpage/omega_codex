import Gln.GaussianModel.RankTwo.Points.Values.SystemLattices
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.Main

noncomputable section
namespace RankTwoForms.Points.Sample
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Equiv ValuedField

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {ι : Type} [Finite ι]

def Steady (Q : Sample S f) (w : Weight Q.P) : Prop := ∀ ⦃α : Type⦄ [Finite α] (p : α → Perm Site) m, w.SteadyUnderRelations fun z => blockOf (Q.value z) p m

variable {Q : Sample S f} {w : Weight Q.P}

theorem Steady.allSteady [w.IsMean] (s : Q.Steady w) {X : (Fun K).Sub ι} {A} (a : Q.Values w X A) : w.SteadyUnderRelations A := .of_near fun ε e =>
  let ⟨r, _, d⟩ := a ε e
  ⟨_, (s (fun i => (r.g i).1) fun i => (r.g i).2).relImage ((Fun.const K).invOn r.K), (w.mono_ae (d.mono fun _ => le_of_lt) (.dist ..)).trans (by simp)⟩

theorem IsGeneric.smallLosses (h : Q.IsGeneric w) {X : (Fun K).Sub ι} {A} (a : Q.Values w X A) : w.MeanLossTendstoZero A := h.tendsto_loss_pi a

theorem IsGeneric.exists_flat (h : Q.IsGeneric w) {X : Sys (Fun K)} (x : X.Over (Fun.const K).range (fnField S f)) {ε : ℝ} (e : 0 < ε) :
    ∃ M, Q.IsLattice w X M ∧ (∀ z, M.rank z = X.rank) ∧
      ∀ Λ ≥ 0, (∀ θ > 0, M.hull w Λ - ε ≤ M.hullAt w θ Λ) ∧ (Q.Steady w → M.hull w Λ - ε ≤ (M.map red).hull w Λ) := by
  have := h.isMean
  obtain ⟨_, ⟨N, A, B, _, a, rfl, rfl⟩, r⟩ := h.exists_evaluates x
  obtain ⟨M, i, k⟩ := (h.smallLosses a).exists_flat N e
  refine ⟨M, ⟨_, evaluates_sys a N, i⟩, i.rank_eq ▸ r, fun Λ l => ?_⟩
  rw [← i.hull_eq w, Samp.hull_sampled ..]
  exact (k Λ l).imp_right fun k s => k (s.allSteady a)

end RankTwoForms.Points.Sample
