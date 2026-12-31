import Gln.GaussianModel.RankTwo.Points.RandomPoints.LiouvilleInequality.SmallPoints
import Gln.GaussianModel.RankTwo.Points.RandomPoints.MirrorSymmetry.Defs
import Gln.GaussianModel.RankTwo.Points.RandomPoints.Sequences
import Gln.GaussianModel.RankTwo.Points.RandomPoints.SmallNumbers.ProbabilityLaw

noncomputable section
namespace RankTwoForms.Points.RandomLegLoss
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Real
open Mass (IsTerm)
variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω}
  {α ι κ : Type} [Finite ι] [Finite κ] {n : ℕ} {X : Term α ι} {θ C : ℝ}

abbrev firstLeg : Weight Member := nearLog.map fun x => .ofLegs (.exp x) 1

abbrev secondLeg : Weight Member := nearLog.map fun x => .ofLegs 1 (.exp x)

theorem ae_secondLeg : ∀ᶠ μ in secondLeg.ae, μ.g = 1 ∧ μ.scale 0 = 1 ∧ μ.scale 1 ∈ Set.Icc 1 3 := by
  rw [Weight.ae_map, eventually_map]
  exact ae_nearLog.mono fun x h => by simp [h.1.1.le, (exp_monotone h.1.2).trans exp_one_lt_three.le]

def Liouville (Y : Rules W) (k : Fin 2) (u : Weight Member) (C : ℝ) : Prop :=
  ∀ {ν : Weight (Far W)}, IsFarLaw ν → ∀ {α ι κ : Type} [Fintype α] [Finite ι] [Finite κ] {n} (i : α → Fin n) (m : α → Member) {X} {f : Mat ι κ} {ω θ},
    HasWeights Y X f ω → 0 < θ →
    (u fun μ => ν fun F => F.w.pow n fun z => lossMod θ f (X F.K fun a => F.value Y (z (i a)) (m a * μ))) ≤ C / θ * ∑ a, ω a * legSize k (m a)

theorem exists_pointExpr (E : Lin) [Tensor E] (h : IsTerm X) (i : α → Fin n) (m : α → Member) :
    ∃ e : PointExpr E ι n, ∀ {K : Lin} [Tensor K] (j : SitedFieldEmbedding E K) A, e.value j A = X K fun a => A (i a) (m a) := by
  unfold PointExpr.value
  induction h with
  | copy g a => exact (Expr.exists_gen _ (fun _ => Unit) (g, i a, m a)).imp fun _ h _ _ _ _ => h _ _
  | top => exact ⟨.const ⊤, fun _ _ => (PointExpr.value_const ..).trans (by simp)⟩
  | inf _ _ h k =>
    obtain ⟨⟨e, h⟩, e', k⟩ := And.intro h k
    exact (e.exists_inf e').imp fun _ l _ _ _ _ => by rw [l, h, k]
  | map f _ h => exact h.elim fun e h => (e.exists_map f).imp fun _ l _ _ _ _ => by rw [l, h]
  | comap f _ h => exact h.elim fun e h => (e.exists_comap f).imp fun _ l _ _ _ _ => by rw [l, h]

theorem definable_term (F : Far W) (h : IsTerm X) {P : Type} {A : (F.I → P) → α → F.K.Sub Unit} (d : ∀ a, F.limit.Definable (A · a)) :
    F.limit.Definable fun z => X F.K (A z) := by
  induction h with
  | copy g a => exact (d a).perm g
  | top => exact .const ⊤
  | inf _ _ h k => exact h.inf k
  | map f _ h => exact h.map f
  | comap f _ h => exact h.comap f

theorem statistic_lossMod (F : Far W) (f : Mat ι κ) (p : 0 < θ) : F.Statistic (lossMod θ f) :=
  funext (lossMod_eq (K := F.K) p f) ▸ ((Far.Statistic.rk_map f).prod (.test f p)).comp measurable_sub

theorem first {Y : Rules W} (s : SameMeans Y) : ∃ C > 0, Liouville Y 0 firstLeg C := by
  obtain ⟨σ⟩ := nonempty_smallNumbers (W := W)
  obtain ⟨C, pos, k⟩ := exists_small_le σ Y
  refine ⟨C, pos, fun {ν} l _ _ _ _ _ _ n i m X f _ θ h p => (k l i m h p).trans_eq' (nearLog.congr fun x => ?_)⟩
  refine ν.congr_ae (.filter_mono l.ae_le ?_) (.of_mem fun _ => Weight.mem_Icc _ fun _ => lossMod_mem ..) (.of_mem fun _ => Weight.mem_Icc _ fun _ => lossMod_mem ..)
  filter_upwards [s.small σ] with F e
  have d := (statistic_lossMod F f p).measurable (definable_term F h.term (A := fun z : F.I → Fin n → G × Motives.Qbar => fun a => F.value Y (z · (i a)) (m a * Member.ofLegs (.exp x) 1))
    fun a => F.definable_value_pi Y (i a) (m a * Member.ofLegs (.exp x) 1))
  with_reducible exact e.pow (n := n) (fun A => lossMod θ f (X F.K fun a => A (i a) (m a * Member.ofLegs (.exp x) 1))) (by beta_reduce; with_reducible exact d) (.of_mem fun _ => lossMod_mem ..)

variable {Y : Coordinate W} {R : S.Realises Y}

theorem Liouville.mirror (k : Liouville Y.toRules 0 firstLeg C) (s : Symmetries R) (emb : ∀ᶠ F in typicalFar W, ∃ f, F.Embeds R f) :
    Liouville Y.toRules 1 secondLeg C := fun {ν} l _ _ _ _ _ _ n i m X f _ θ h p => by
  refine ((k l i (m · |>.mirror) h p).trans_eq' (nearLog.congr fun x => ?_)).trans_eq ?_
  · obtain ⟨e, v⟩ := exists_pointExpr S.const.lin h.term i (m · * .ofLegs 1 (.exp x))
    refine ν.congr_ae (l.ae_le ?_) (.of_mem fun _ => Weight.mem_Icc _ fun _ => lossMod_mem ..) (.of_mem fun _ => Weight.mem_Icc _ fun _ => lossMod_mem ..)
    filter_upwards [s.typical e, emb] with F s ⟨j, b⟩
    simpa [v] using (s j b).mirror (fun _ t => t) (statistic_lossMod F f p) measurable_snd (.of_mem fun _ => lossMod_mem ..)
  simp [legSize, Member.skew, log_div, (Member.pos ..).ne', abs_sub_comm]

theorem second (s : SameMeans Y.toRules) (h : Symmetries R) (emb : ∀ᶠ F in typicalFar W, ∃ f, F.Embeds R f) :
    ∃ C > 0, Liouville Y.toRules 1 secondLeg C := (first s).imp fun _ => .imp_right fun k => Liouville.mirror k h emb

end RankTwoForms.Points.RandomLegLoss
