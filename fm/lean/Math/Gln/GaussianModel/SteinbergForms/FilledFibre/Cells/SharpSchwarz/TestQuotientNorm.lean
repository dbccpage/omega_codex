import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.SharpSchwarz.TaylorCoefficients

noncomputable section
namespace SteinbergForms.Filling.Cells
open GaussianFoundations Maass RankTwoForms ValuedField Filter Set Topology MeasureTheory MulOpposite SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergForms.Leaf.Potential (lg)
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop
open SteinbergRankThree.Half (Cl)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Local (p_pos p_rpow_pos p_rpow_le)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L L' : Setting K (m + 1) Γ G} {T T' : Set Site} {Φ : Pair L L' T T'} {P : CellParameters G} {S : Shape}
  {D : Discs S} {s : Leaf.Stage} {V V' : Set (Pt (m + 1))} {Z Z' : Set G} {z₀ : Pt (m + 1)} {t₁ : ℝ}

structure Patch.At (p : Patch s.2 P D V V') (z : Pt (m + 1)) : Prop where
  mem : z ∈ V
  Z_mem (i) : (fun w => p.Z i (z, w)) ∈ s.polys _
  β_mem (a) : (fun w => p.X.β a (z, w)) ∈ s.polys _
  rational (f) : s.Analytic (p.piece z) f → ∀ a J, p.X.c z a J f ∈ s.1
  fixes : s.Fixes (· ∈ p.piece z)

abbrev Patch.At.split {p : Patch s.2 P D V V'} (h : p.At z₀) : Split s (p.piece z₀) (fun i w => p.Z i (z₀, w)) (p.X.deg z₀) :=
  letI := p.X.fintype; ⟨p.X.ν, _, p.X.c z₀, _, p.X.split z₀ h.mem, h.Z_mem, h.β_mem, h.rational _, h.fixes⟩

theorem Patch.eventually_at {k} (p : Patch k P D V V') (i : z₀ ∈ V) : ∀ᶠ 𝕜 in atTop, At (s := (𝕜, k)) p z₀ := by
  let _ := p.X.fintype
  have h := p.X.split z₀ i
  filter_upwards [h.rational, h.fixes, eventually_all.2 fun i => ring_polys (h.Z_mem i), eventually_all.2 fun i => ring_polys (h.β_mem i)] with 𝕜 r f x y
  exact ⟨i, x, y, r, f⟩

namespace Rows
variable (R : Rows Z' s Φ)

def fn (p : R.Vec) (z w : Pt (m + 1)) : Cl := R.tap p z (· w)

variable (V V' t₁) in
def RowsAnalyticToDepth : Prop := ∃ a a' e : ℝ, 0 ≤ e ∧ t₁ ≤ a + a' + e ∧
  ∀ᶠ i in σ.𝒰, ∀ k, (∀ u, Almost s V (a * σ.N i) (e * σ.N i) (R.f k i u)) ∧ ∀ u, Almost s V' (a' * σ.N i) (e * σ.N i) (R.g k i u)

theorem large {k} (p : Patch k P D V V') : ∀ᶠ v in R.shadow Z, p.Large (σ.N v.1) :=
  R.tendsto.eventually ((tendsto_natCast_atTop_atTop.comp σ.tendsto_N).eventually p.eventually_large)

variable {R}

theorem RowsAnalyticToDepth.eventually (h : R.RowsAnalyticToDepth V V' t₁) (x : s.Fixes (· ∈ V')) : ∀ᶠ p in R.shadow Z, ∃ (ν : Type) (_ : Fintype ν) (f g : ν → _),
    (∀ k, Analytic V (f k) ∧ s.Analytic V' (g k)) ∧ ∀ z ∈ V, Val V' (t₁ * σ.N p.1) (R.fn p z - ∑ k, f k z • g k) ∧
      ∀ q, ∀ U ⊆ V', FormOn s U q → ‖R.tap p z q - ∑ k, f k z * q (g k)‖ ≤ ℓ * (ℓ : ℝ) ^ (-(t₁ * σ.N p.1)) := by
  obtain ⟨a, a', e, e₀, l, h⟩ := h
  filter_upwards [R.tendsto.eventually (h.and (eventually_all.2 fun k => row_bdd (R.right k))), R.integral] with ⟨i, v⟩ ⟨h, bd⟩ int
  dsimp only at *
  choose b f an d using fun y : R.α × L.Idx i × L'.Idx i => (h y.1).1 y.2.1
  choose b' H an' d' using fun y : R.α × L.Idx i × L'.Idx i => (h y.1).2 y.2.2
  have N := (σ.N i).cast_nonneg (α := ℝ)
  have n (k) : V'.indicator (H k) ∈ s.bdd _ := ⟨(an' k).indicator_mem x, (an' k).exists_le.imp fun _ l z => by by_cases m : z ∈ V' <;> simp [m, l]⟩
  replace d' (k) : Val V' (a' * σ.N i + e * σ.N i) (R.g k.1 i k.2.2 - V'.indicator (H k)) := fun z m => by simpa [m] using d' k z m
  refine ⟨_, inferInstance, fun y => v y • f y, (V'.indicator <| H ·), fun y => ⟨(analytic V).smul_mem ⟨s, an y⟩ _, (an' y).congr eqOn_indicator.symm⟩, fun z o => ?_⟩
  have key {c : ℝ} (p : 0 ≤ c) {x y : _ → Cl} (u : ∀ k, ‖x k - y k‖ ≤ c * (ℓ : ℝ) ^ (-(a' * σ.N i + e * σ.N i))) (w : ∀ k, ‖y k‖ ≤ c * (ℓ : ℝ) ^ (-(a' * σ.N i))) :
      ‖∑ k, v k * R.f k.1 i k.2.1 z * x k - ∑ k, v k * f k z * y k‖ ≤ c * (ℓ : ℝ) ^ (-(t₁ * σ.N i)) := by
    rw [← Finset.sum_sub_distrib]; refine Local.sum_le (by positivity) fun k _ => ?_
    rw [show _ - _ = v k * (R.f k.1 i k.2.1 z * (x k - y k)) + v k * ((R.f k.1 i k.2.1 - f k) z * y k) by simp only [Pi.sub_apply]; ring]
    refine Local.add_le ?_ ?_ <;> grw [norm_mul, int, one_mul, norm_mul] <;> [grw [b k z o, u]; grw [d k z o, w]] <;>
      rw [mul_left_comm, ← Real.rpow_add p_pos] <;> exact mul_le_mul_of_nonneg_left (p_rpow_le.2 (by nlinarith)) p
  have g (k) : Val V' (a' * σ.N i) (V'.indicator (H k)) := by simpa using (b' k).sub ((d' k).mono (by nlinarith))
  refine ⟨fun w j => by simpa [fn, tap] using key zero_le_one (fun k => (d' k w j).trans (one_mul _).ge) fun k => (g k w j).trans (one_mul _).ge,
    fun q U u Q => key p_pos.le (fun k => ?_) fun k => Q.norm_le (n k) (p_rpow_pos _) fun w j => g k w (u j)⟩
  have := sub_mem (bd k.1 k.2.2) (n k)
  rw [← sub_add_cancel (R.g k.1 i k.2.2) (V'.indicator (H k)), Q.add _ this _ (n k), add_sub_cancel_right]
  exact Q.norm_le this (p_rpow_pos _) fun w j => d' k w (u j)

variable {p : Patch s.2 P D V V'} {h : p.At z₀} (τ : TaylorCoefficientTests σ h.split)

variable (R t₁) in
structure Reads (v : R.Vec) (z : Pt (m + 1)) : Prop where
  tap {b t : ℝ} : Faint s.2 P D z₀ (R.fn v z) 5 (b * σ.N v.1) (t * σ.N v.1) → b ∈ Icc 0 P.depth → t + b ≤ t₁ → ∀ x, height P D x.2 ≤ b * σ.N v.1 →
    ‖R.tap v z (τ.q v.1 · x)‖ ≤ (ℓ : ℝ) ^ (-((t - 11 * P.loss) * σ.N v.1))
  faint {b b₁ t t₀ : ℝ} : (∀ x, height P D x.2 ≤ b₁ * σ.N v.1 → ‖R.tap v z (τ.q v.1 · x)‖ ≤ (ℓ : ℝ) ^ (-(t * σ.N v.1))) →
    Val (S.tube z₀ 0 S.wide) (t₀ * σ.N v.1) (R.fn v z) → b ∈ Icc 0 b₁ → b + (t - t₀) ≤ b₁ → b₁ ≤ P.depth → t₀ ≤ t₁ → t + b + P.loss ≤ t₁ →
    Faint s.2 P D z₀ (R.fn v z) 1 (b * σ.N v.1) ((t - 12 * P.loss) * σ.N v.1)

theorem RowsAnalyticToDepth.reads (k : R.RowsAnalyticToDepth V V' t₁) (x : s.Fixes (· ∈ V')) : ∀ᶠ v in R.shadow Z, ∀ z ∈ V, R.Reads t₁ τ v z := by
  have δ := P.loss_pos
  filter_upwards [k.eventually x, R.large p, R.tendsto.eventually (τ.eq.and (τ.test.formOn.and ((eventually_le_rpow ℓ δ).and (eventually_le_rpow ‖τ.d‖⁻¹ δ))))]
    with v ⟨ν, _, f, g, an, H⟩ large ⟨eq, form, z₁, z₂⟩ z i
  obtain ⟨⟨near, H⟩, N⟩ := And.intro (H z i) large.pos
  have lev : ∑ k, f k z • g k ∈ ofLevel s.2 V' := sum_mem fun k _ => Subalgebra.smul_mem _ (mem_ofLevel.2 ⟨_, (an k).2⟩) _
  have E (x) : ‖R.tap v z (τ.q v.1 · x) - τ.d * p.X.c z₀ x.1 x.2 (∑ k, f k z • g k)‖ ≤ (ℓ : ℝ) ^ (P.loss * σ.N v.1 + -(t₁ * σ.N v.1)) := by
    grw [Real.rpow_add p_pos, ← z₁]
    have s := (p.between _ h.mem).subset.trans (p.subset _ h.mem _ _ le_rfl)
    simpa [eq _ ((an _).2.subset s), Finset.mul_sum, mul_left_comm τ.d] using H _ _ s (form x)
  refine ⟨fun {b t} k ⟨b₀, b₁⟩ l x o => ?_, fun {b b₁ t t₀} k out ⟨b₀, b₂⟩ l₁ l₂ l₃ l₄ =>
    large.faint h.mem lev near out l₃ (by linarith) (by linarith) (by linarith) fun a J _ c => ?_⟩
  · rw [← sub_add_cancel (R.tap ..) _]
    refine Local.add_le ((E x).trans (p_rpow_le.2 (by nlinarith))) ?_
    grw [norm_mul, τ.d_mem.2, one_mul, large.coef h.mem lev near k b₀ l _ _ (by nlinarith), max_eq_left (by linarith), zero_sub]
  obtain o | o := le_total (height P D J) (b₁ * σ.N v.1); swap; · exact c.trans (p_rpow_le.2 (by grw [← le_max_right]; nlinarith))
  have := Local.sub_le (k (a, J) o) ((E (a, J)).trans (p_rpow_le.2 (by nlinarith)))
  rw [sub_sub_cancel, norm_mul, ← le_inv_mul_iff₀ τ.d_mem.1] at this
  grw [this, z₂, ← Real.rpow_add p_pos, p_rpow_le, ← le_max_left]; nlinarith

end Rows
end SteinbergForms.Filling.Cells
