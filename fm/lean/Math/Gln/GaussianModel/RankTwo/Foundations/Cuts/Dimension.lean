import Gln.GaussianModel.RankTwo.Foundations.Cuts.FromRelations
import Gln.GaussianModel.RankTwo.Foundations.Cuts.NewtonInequality

namespace RankTwoForms.Samp
open GaussianFoundations GaussianFoundations.Galois Maass Hulls
variable {K : Lin} [Tensor K] {P : Type} {X Y L V : Samp K P} {w : Weight P} {t η δ δ' d d' μ μ' s v Λ : ℝ} {N J : K.Sub Unit} {A : P → K.Sub Unit}

def DimLE (X : Samp K P) (w : Weight P) (d δ : ℝ) : Prop := ∃ L : Samp K P, L.IsSub X ∧ X.size - L.size ≤ d ∧ w L.rank ≤ δ

def MultLE (X : Samp K P) (w : Weight P) (μ δ : ℝ) : Prop := ∀ (Y : Samp K P) s, Y.IsPart X s → Y.DimLE w (μ * w Y.rank) (s * δ)

theorem dimLE_sampled_excess_share (w : Weight P) (N J : K.Sub Unit) (A) [HasLim A] : (sampledSystem₂ N A).DimLE w (exc N J) (w.share A J) :=
  ⟨_, isSub_sampled_of_le (inf_le_left (b := J)), by simp [excess_eq_rank_sub_rank_inf₂], by simpa using w.share_le_share A inf_le_right⟩

namespace DimLE

theorem mono (h : X.DimLE w d δ) (a : d ≤ d' := by linarith) (b : δ ≤ δ' := by linarith) : X.DimLE w d' δ' :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans a, h.2.2.trans b⟩

theorem hull_le (h : X.DimLE w d δ) (Λ : ℝ) (l : 0 ≤ Λ := by positivity) : X.hull w Λ ≤ d + Λ * δ := by
  obtain ⟨L, i, a, b⟩ := h; grw [i.cost_hull_le_of_isSub₂ w l, a, b]

theorem isSub (h : X.DimLE w d δ) (i : Y.IsSub X) : Y.DimLE w d δ := by
  obtain ⟨⟨C, N, A, _, l, rfl, rfl⟩, L, k, a, b⟩ := And.intro i h
  obtain ⟨J, j, rfl⟩ := isSub_iff.1 k
  exact (dimLE_sampled_excess_share w C J A).mono (by grw [l, excess_of_ge₂ j]; simpa using a) (by simpa using b)

theorem isPart (h : X.DimLE w d δ) (i : Y.IsPart X s) : Y.DimLE w (s * d) (s * δ) := by
  obtain ⟨⟨p, Q, q, rfl, l⟩, L, j, a, b⟩ := And.intro i h
  refine isSub ⟨_, j.mul_right Q, ?_, ?_⟩ l <;> simp only [size_mul, rank_mul', q _, w.mul_const]
  exacts [by linear_combination Q.size * a, by linear_combination Q.size * b]

theorem exists_cutsTo (h : (X * V).DimLE w d η) (t : ℝ) (t0 : 0 ≤ t := by positivity) (p : 0 < V.size := by positivity) :
    ∃ Y s, X.CutsTo w V t η Y s ∧ s * X.size - Y.size ≤ s * ((t + V.size⁻¹) * d) := by
  obtain ⟨L, i, a, b⟩ := h
  obtain ⟨Y, s, c, k⟩ := i.exists_cutsTo w t
  have := c.pos
  exact ⟨Y, s, c.mono le_rfl b, by grw [k, a]⟩

end DimLE

namespace MultLE

theorem dimLE (h : X.MultLE w μ δ) : X.DimLE w (μ * w X.rank) δ := by simpa using h X 1 (.refl X)

theorem mono (h : X.MultLE w μ δ) (a : μ ≤ μ' := by linarith) (b : δ ≤ δ' := by linarith) : X.MultLE w μ' δ' := fun Y s i =>
  (h Y s i).mono (mul_le_mul_of_nonneg_right a (Y.mean_rank_nonneg w)) (mul_le_mul_of_nonneg_left b i.pos.le)

theorem isPart (h : X.MultLE w μ δ) (i : Y.IsPart X s) : Y.MultLE w μ (s * δ) := fun Z _ j => (h Z _ (j.trans i)).mono

theorem isSub (h : X.MultLE w μ δ) (i : Y.IsSub X) : Y.MultLE w μ δ := (h.isPart i.isPart).mono

end MultLE

variable [Complete K]

theorem dimLE_hull (X : Samp K P) (w : Weight P) (Λ : ℝ) (p : 0 < Λ := by positivity) : X.DimLE w (X.hull w Λ) (X.hull w Λ / Λ) := by
  have h := w.isMinimiser Λ X.source X.kernel
  simpa only [sampled_source_kernel] using (dimLE_sampled_excess_share w X.source _ X.kernel).mono (d' := X.hull w Λ) (δ' := X.hull w Λ / Λ) (h.corank_le_hull p.le)
    ((le_div_iff₀' p).2 h.mul_share_le)

variable [IsRich K]

theorem _root_.RankTwoForms.Weight.IsMinimiser.multLE [HasLim A] (h : w.IsMinimiser μ N A J) (l : 0 ≤ μ := by positivity) : (sampledSystem₂ N A).MultLE w μ (w.share A J) := by
  rintro Y _ ⟨-, Q, q, rfl, i⟩
  obtain ⟨S, c, n, j, a⟩ := exists_common_sites₂ N J A
  obtain ⟨M, m, rfl⟩ := q.exists_off c
  simp only [sampledSystem_mul n a m fun _ => Class.bot _, sup_bot_eq] at i
  obtain ⟨C, le, rfl⟩ := isSub_iff.1 i
  exact (dimLE_sampled_excess_share w C (J ⊓ M) A).mono (by grw [(h.inf_const n a j m).exc_le_mul_share le, w.share_quot_le, mean_rank_sampled])
    (by simpa [mul_comm] using (w.share_inf_pow j a m).le)

theorem multLE_of_hull (h : X.hull w μ ≤ X.hull w Λ + (μ - Λ) * δ) (lt : Λ < μ) (l : 0 ≤ μ := by positivity) : X.MultLE w μ δ := by
  have m := w.isMinimiser μ X.source X.kernel
  unfold hull at h
  simpa using m.multLE.mono le_rfl (le_of_mul_le_mul_left (by linarith [m.tangent Λ]) (sub_pos.2 lt) : _ ≤ δ)

theorem IsPart.exists_isSub (h : Y.IsPart X s) : ∃ L : Samp K P, L.IsSub X ∧ Y.size = s * L.size ∧ Y.rank = fun z => s * L.rank z := by
  obtain ⟨-, Q, q, rfl, i⟩ := h
  induction X using ind with | _ N A =>
  obtain ⟨S, c, n, a⟩ := exists_common_sites N A
  obtain ⟨M, m, rfl⟩ := q.exists_off c
  simp only [sampledSystem_mul n a m fun _ => Class.bot _, sup_bot_eq] at i
  obtain ⟨C, le, rfl⟩ := isSub_iff.1 i
  obtain ⟨J, -, e⟩ := exists_spectator_pow c m C
  have ⟨i, j⟩ := le_inf_iff.1 le
  have e₁ := e N n; have e₂ z := e _ (Class.inf _ n (a z))
  simp [← inf_assoc, inf_of_le_left i, inf_of_le_left j] at e₁ e₂
  refine ⟨_, isSub_sampled_of_le (inf_le_right (a := J)), by simp only [size_sampled]; linarith, funext fun z => ?_⟩
  simp only [size_sampled, rank_sampledSystem, excess_eq_rank_sub_rank_inf₂]; linarith [e₂ z]

theorem IsPart.hull_le_add (h : Y.IsPart X s) (w : Weight P) (Λ : ℝ) (l : 0 ≤ Λ := by positivity) :
    s * X.hull w Λ ≤ Y.hull w Λ + (s * X.size - Y.size) := by
  obtain ⟨-, Q, q, rfl, i⟩ := h
  obtain ⟨M, -, rfl⟩ := q.exists_off Set.countable_empty
  simpa [mul_comm X, hull_const_mul _ _ _ _ l] using i.hull_le_add w l

theorem SurvivingShareLE.dimLE (h : X.SurvivingShareLE w V t η δ) (k : (X * V).DimLE w d η) (t0 : 0 ≤ t := by positivity) (p : 0 < V.size := by positivity) :
    X.DimLE w ((t + V.size⁻¹) * d) δ := by
  obtain ⟨Y, s, c, a⟩ := k.exists_cutsTo t
  obtain ⟨L, i, e, r⟩ := c.isPart.exists_isSub
  exact ⟨L, i, le_of_mul_le_mul_left (by linarith) c.pos, le_of_mul_le_mul_left (by simpa only [r, w.const_mul] using h Y s c) c.pos⟩

theorem SurvivingShareLE.multLE (h : X.SurvivingShareLE w V t η δ) (k : (X * V).MultLE w μ η) (r : V.RankLE w v) (t0 : 0 ≤ t := by positivity)
    (p : 0 < V.size := by positivity) (l : 0 ≤ μ := by positivity) : X.MultLE w ((t + V.size⁻¹) * v * μ) δ := fun Y s i =>
  ((h.isPart i).dimLE (k _ _ (i.mul_right V))).mono (by rw [rank_mul']; linear_combination (t + V.size⁻¹) * μ * r.mean_mul_le Y.rank_nonneg) le_rfl

theorem SurvivingShareLE.le_mean {u : ℝ} (h : X.SurvivingShareLE w V t η δ) (k : (X * V).MultLE w μ η) (r : V.RankLE w v) (c : X.CutsTo w V u η Y s) (le : u ≤ t) (Λ : ℝ)
    (l : 0 ≤ Λ := by positivity) (m : 0 ≤ μ := by positivity) : Y.hull w Λ ≤ (t - u + V.size⁻¹) * v * μ * w Y.rank + Λ * (s * δ) :=
  ((h.cutsTo c).multLE (k.isPart (c.isPart.mul_right V)) r (sub_nonneg.2 le) c.size_pos).dimLE.hull_le Λ

end RankTwoForms.Samp
