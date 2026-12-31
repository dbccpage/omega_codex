import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Points.CountableKernels
import Gln.GaussianModel.MaassForms.RichFields.SupermodularMaximisers

namespace SteinbergRankThree.Constants.Small
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Lin.Sub Filter Points

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {ι : Type} [Finite ι] {A Γ : L.Sub ι} {S : Set Site} {ε : ℝ}
  {P F E : SubField L}

variable (N) in
structure IsStable (F : SubField L) : Prop where
  le : F ≤ N.field
  act_mem {ι : Type} [Finite ι] (z) {X : L.Sub ι} : F X → F (N.act z X)

theorem _root_.SteinbergRankThree.SmallField.isStable (𝔽 : SmallField N) : IsStable N 𝔽.field := ⟨𝔽.le, 𝔽.act_mem⟩

variable [HasCopies L]

namespace IsStable
variable (h : IsStable N F)
include h

theorem exists_nearest (g : Neutral Γ) : ∃ C, F C ∧ Neutral C ∧ ∀ X, F X → dist C Γ ≤ dist X Γ := by
  have super : Maass.Supermodular (F ·) fun X => 2 * rk (X ⊓ Γ) - rk X := by
    refine ⟨⟨⊤, F.top⟩, F.sup, F.inf, fun {X Y} _ _ => ?_, fun _ => (F.closed ι).inter 
      (isClosed_le (g := fun X => 2 * rk (X ⊓ Γ) - rk X) continuous_const (by fun_prop)), 2 * rk Γ, fun X _ => by linarith [rk_nonneg X, rk_mono (inf_le_right : X ⊓ Γ ≤ _)]⟩
    have := rk_sup_add_inf (X ⊓ Γ) (Y ⊓ Γ)
    rw [← inf_inf_distrib_right] at this
    linarith [rk_sup_add_inf X Y, rk_mono (sup_le (inf_le_inf_right Γ le_sup_left) (inf_le_inf_right Γ (le_sup_right : Y ≤ X ⊔ Y)))]
  have best := super.least
  have c := h.le best.mem
  have g' := N.act.constants_le g
  have fixed z := eq_of_le_of_rk_le (best.of_le (h.act_mem z best.mem) <| by
    rw [← (N.act z).rk_eq (N.field.inf c g'), (N.act z).map_inf c g', N.act.const z g, (N.act z).rk_eq c]).leastMax_le ((N.act z).rk_eq c).le
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
  refine ⟨_, best.mem, R.ext.neutral_iff.1 (R.curve.C.neutral (Rigid.const_of_fixed (R.alg c) fun _ => by rw [R.tr_ext c, ← fixed])), fun X x => ?_⟩
  simp only [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂]
  linarith [best.le x]

variable (served : ∀ ⦃ι : Type⦄ [Finite ι] ⦃A : L.Sub ι⦄, N.field A → ∀ ε > 0, Served N P ε A) (le : P ≤ F)
include served le

theorem exists_sums (a : F A) (s : S.Countable) (o : On S A) (e : 0 < ε) :
    ∃ (n w : ℕ) (m Γ : _) (K : L.Sub (Fin w)), F Γ ∧ P K ∧ Sums N S n m ε Γ K A := by
  obtain ⟨n, w, m, Γ, K, k, sums⟩ := (served (h.le a) _ (half_pos e)).exists_sums s o
  obtain ⟨C, c, neutral, best⟩ := h.exists_nearest sums.neutral
  refine ⟨n, w, m, C, K, c, k, { sums with neutral, presents := fun {z} s => { sums.presents s with near := ?_ } }⟩
  have := best (glue (fun a => N.act (z a) K) fun a => N.act (z a) A) (F.inter fun _ => F.sup (F.left (h.act_mem _ (le k))) (F.right (h.act_mem _ a)))
  rw [dist_comm (glue ..)] at this
  exact (dist_triangle _ Γ _).trans (by linarith [(sums.presents s).near])

theorem le_of_constants (stable : IsStable N E) (p : E.HasPackings) (kernels : P ≤ E) (const : F ⊓ constants L ≤ E) : F ≤ E := by
  refine fun ι _ A a => (E.closed ι).closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_)
  obtain ⟨S, s, o⟩ := exists_on A
  obtain ⟨n, w, m, Γ, K, g, k, sums⟩ := h.exists_sums served le a s o (half_pos e)
  obtain ⟨z, spread⟩ := exists_spread_tuple Z n
  obtain ⟨i, U, u, d⟩ := (sums.presents spread).exists_near p (const ⟨g, sums.neutral⟩) (fun _ => stable.act_mem _ (kernels k)) (half_lt_self e)
  rw [← (N.act (z i)⁻¹).dist_eq (N.act.mem _ sums.mem) (stable.le u)] at d
  exact ⟨_, stable.act_mem (z i)⁻¹ u, by simpa [sums.mem, N.act.one_apply] using d⟩

end IsStable
end SteinbergRankThree.Constants.Small
