import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Bounds
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Defs
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.WeakRegularity
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.ChainRefinement

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub Filter Topology Finset MeasureTheory
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {U I : Type} (ι : Type) [AddCommGroup U]
  [Module ℝ U] [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U] [Finite ι] {a ε : ℝ}

theorem exists_kappa_le (x v : U) : ∃ s : Finset U, ∃ C ≥ 0, ∀ g : Form U, ‖g.kappa x v‖ ^ 2 ≤ C * ∑ y ∈ s, g y ^ 2 := by
  classical
  let ev (s : Finset U) : Form U →ₗ[ℝ] s → ℝ := .pi fun y => Form.eval y.1
  obtain ⟨_, ⟨s, rfl⟩, h⟩ := IsArtinian.set_has_minimal (Set.range fun s => LinearMap.ker (ev s)) (Set.range_nonempty _)
  obtain ⟨f, e⟩ := (ev s).exists_leftInverse_of_injective <| eq_bot_iff.2 fun g m => Form.ext fun y => by
    have l : LinearMap.ker (ev (insert y s)) ≤ LinearMap.ker (ev s) := fun g m => funext fun z => congrFun m ⟨z, mem_insert_of_mem z.2⟩
    exact congrFun ((eq_of_le_of_not_lt l (h _ ⟨_, rfl⟩)).ge m) ⟨y, mem_insert_self ..⟩
  let T := (((Form.kappa.flip x).flip v ∘ₗ f) ∘ₗ (WithLp.linearEquiv 2 ℝ (s → ℝ)).toLinearMap).toContinuousLinearMap
  refine ⟨s, ‖T‖ ^ 2, sq_nonneg _, fun g => ?_⟩
  have k : g.kappa x v = T (.toLp 2 (ev s g)) := (congrArg (fun g : Form U => g.kappa x v) (LinearMap.congr_fun e g)).symm
  grw [k, T.le_opNorm, mul_pow, EuclideanSpace.real_norm_sq_eq, ← sum_coe_sort s]
  rfl

variable [c.spectrum.Growth]

theorem Member.Regular.moderate {m : Member c U Unit} (h : m.Regular) (t g) : (m.piece t g).Moderate := by
  have l := h.regular.left
  have r := h.regular.right
  have u : m.vars.amb.pow Unit = m.vars.amb := by ext; simp [Unique.forall_iff]
  refine m.moderate (fun v => ?_) (fun v => ?_) t g
  · have q : m.vars.IsFiniteDegreeSubquotient (m.probe v) ⊥ m.bot := ⟨Class.bot _, l.fin _, bot_le, l.le⟩
    refine .of_bounded q (((l.bounded _).and (eventually_ge_atTop (m.vars.ν (m.vars.lift (m.probe v))))).mono fun K k => ⟨?_, k.1.1.le⟩)
    rw [Vars.h0, PHom.map_bot, Rules.h0_of_nonpos _ (by linarith [k.2])]
  · have q : m.vars.IsFiniteDegreeSubquotient (m.probe v) m.top m.vars.amb := ⟨r.fin _, Vars.finite_ambient, r.le.trans u.le, u.ge⟩
    refine .of_bounded q (((r.bounded (m.probe v)).and (m.vars.isRegularSubobject_ambient.exact.bounded (m.probe v))).mono fun K k => ⟨(u ▸ k.1.2).le, le_trans ?_ k.2.1.le⟩)
    exact h1_quot_le (evaluated ⟨Class.bot _, r.fin _, bot_le, r.le⟩) (evaluated q) _

theorem Member.square_le (m : Member c U Unit) (t g x) : (m.piece t g).square x ≤ 2 * (m.var x t + m.size t * (g x - m.chern t x) ^ 2) := by
  have q := m.subq t x
  have : IsFiniteMeasure (m.vars.slopes (m.probe x) (m.lo t) (m.hi t)) := by unfold Vars.slopes; infer_instance
  have e : (m.vars.slopes (m.probe x) (m.lo t) (m.hi t)).real .univ = m.size t := by
    rw [Vars.slopes, map_measureReal_apply (by fun_prop) .univ, Set.preimage_univ, slopes_univ (evaluated q), PartialRankEmbedding.rk_eq _ q.left.2.1, PartialRankEmbedding.rk_eq _ q.right.2.1]; rfl
  have i (s : ℝ) : Integrable (fun σ => (σ - s) ^ 2) _ := ((m.memLp t x).sub (memLp_const s)).integrable_sq
  rw [← e, ← smul_eq_mul (Measure.real ..), ← integral_const, var, ← integral_add (i _) (integrable_const _), ← integral_const_mul]
  exact integral_mono (i _) (((i _).add (integrable_const _)).const_mul 2) fun σ => by
    simp only [Member.piece_form]; linarith [sq_nonneg (σ - m.chern t x + (g x - m.chern t x))]

namespace Stage.Cover
variable {W : Stage c U} (E : W.Cover) {S : Set Site} {q : Form U}

omit [c.spectrum.Growth] [FiniteDimensional ℝ U] in
theorem sum_le_members {f : ∀ m, (E.member m).T → ℝ} (p : ∀ m t, 0 ≤ f m t) : W.sum (fun j => f (E.index j).1 (E.index j).2) ≤ ∑ m, E.weight m * ∑ t, f m t := by
  simp only [mul_sum, sum_sigma']
  exact (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (E.weight_le j) (p ..)).trans <|
    (sum_map univ E.index fun i => E.weight i.1 * f i.1 i.2).ge.trans (sum_le_univ_sum_of_nonneg fun _ => mul_nonneg (E.nonneg _) (p ..))

omit [c.spectrum.Growth] [FiniteDimensional ℝ U] in
theorem isChern (j) : (W j).IsChern (E.chern j) := E.piece_eq j ▸ Member.deg_eq _ _

variable {E} (h : E.Good S q)
include h

theorem Good.sum_square_le (x) : W.sum (fun j => (W j).square x) ≤ 4 * q x ^ 2 := by
  have k := W.sum_le (f := fun j => (W j).square x) (g := fun j => 2 * ((E.member _).var x (E.index j).2 + (W j).size * ((W j).form x - E.chern j x) ^ 2))
    fun j => by rw [E.piece_eq j]; exact Member.square_le ..
  rw [W.sum_const_mul, W.sum_add] at k
  linarith [h.centre x, (E.sum_le_members (f := fun m => (E.member m).var x) fun _ _ => integral_nonneg fun _ => sq_nonneg _).trans (h.var x)]

theorem Good.sum_disc_le (x v) : W.sum (fun j => (W j).disc ι x v (E.chern j)) ≤ Nat.card ι * (q x * q v + 4 * (q x ^ 2 + q v ^ 2)) := by
  let P (m t) := (E.member m).piece t ((E.member m).chern t)
  have k := E.sum_le_members (f := fun m t => (P m t).disc ι x v (P m t).form + 4 * Nat.card ι * ((P m t).square x + (P m t).square v))
    fun m t => neg_le_iff_add_nonneg.1 (((h.regular m).moderate t _).le_disc ι x v (Member.deg_eq _ _))
  have e (m) : ∑ t, ((P m t).disc ι x v (P m t).form + 4 * Nat.card ι * ((P m t).square x + (P m t).square v)) ≤
      Nat.card ι * ((E.member m).disc x v + 4 * (∑ t, (E.member m).var x t + ∑ t, (E.member m).var v t)) := by
    obtain ⟨χ, r, e⟩ := (h.regular m).weaklyRegular_of_regular ι
    have s := (E.member m).fills.sum_sub fun Y => chi (E.member m).vars ((E.member m).probe x) ((E.member m).probe v) (Y.pow ι)
    have l := (e x v).ge.trans ((le_chi r _ _).trans s.ge)
    simp only [sum_add_distrib, Piece.disc, sum_sub_distrib (fun _ => _ * _), ← mul_sum, Member.disc]
    change _ * ∑ t, (E.member m).size t * ((E.member m).chern t).ch x v - _ + _ * (∑ t, (E.member m).var x t + ∑ t, (E.member m).var v t) ≤ _
    dsimp only [P, Piece.top, Piece.bot, Member.piece]
    linarith
  refine (W.sum_le fun j => ?_).trans (k.trans ((sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (e m) (E.nonneg m)).trans ?_))
  · rw [E.piece_eq j]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (add_nonneg (Piece.square_nonneg ..) (Piece.square_nonneg ..)))
  · grw [← h.disc x v, ← h.var x, ← h.var v]
    simp only [Ensemble.disc, Ensemble.var, ← sum_add_distrib (s := (univ : Finset E.M)), mul_sum (univ : Finset E.M)]
    exact sum_le_sum fun _ _ => by linarith

end Stage.Cover

namespace Stages.IsFlat
variable {W : Stages c U I} {𝒰 : Ultrafilter I} {B : ℝ≥0∞} (h : W.IsFlat 𝒰 B) {g : ∀ n, (W n).J → Form U}
include h

theorem moderate : ∀ᶠ n in 𝒰, ∀ j, (W n j).Moderate :=
  let ⟨q, p⟩ := Form.exists_posDef U
  (h.cover q p).mono fun _ ⟨E, k, _⟩ j => E.piece_eq j ▸ (k.regular _).moderate ..

theorem sections (r : W.Rounds 𝒰 g) (l : 0 ≤ a) (x v φ) (p : 0 < ε) : ∀ᶠ n in 𝒰, ∃ e₀ e₁, (W n).sum e₀ ≤ ε ∧ (W n).sum e₁ ≤ Nat.card ι * ‖φ‖ ^ 2 + ε ∧
    ∀ j, ∃ r, ∀ σ : Spot c U, σ.P = W n j → σ.x = x → r ≤ σ.pole.order → σ.w = σ.width a →
      σ.centredSectionsH0 ι v (φ - (g n j).kappa x v) 0 ≤ e₀ j ∧ σ.centredSectionsH1 ι v (φ - (g n j).kappa x v) 0 ≤ e₁ j := by
  obtain ⟨q, pos⟩ := Form.exists_posDef U
  obtain ⟨s, C, C₀, hC⟩ := exists_kappa_le (c := c) x v
  let N : ℝ := Nat.card ι
  have N₀ : 0 ≤ N := Nat.cast_nonneg _
  let b₀ (δ : ℝ) := (a + 2) * (2 * δ * (1 + δ) + 4 * δ * q v ^ 2) + 4 * (δ * q v) ^ 2 + 4 * (δ * q x) ^ 2
  let b₁ (δ : ℝ) := (δ * q x) ^ 2 + (δ * q v) ^ 2 + (1 + δ) * ‖φ‖ ^ 2 * (1 + δ) + (δ + 1) * δ * C * (4 * ∑ y ∈ s, q y ^ 2)
  let b₂ (δ : ℝ) := δ * q x * (δ * q v) + 4 * ((δ * q x) ^ 2 + (δ * q v) ^ 2)
  have t₀ : ∀ᶠ δ in 𝓝 0, N * b₀ δ < ε := ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa [b₀])
  have t₁ : ∀ᶠ δ in 𝓝 0, N * (2 * b₀ δ + b₁ δ + b₂ δ) + δ < N * ‖φ‖ ^ 2 + ε :=
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa [b₀, b₁, b₂])
  obtain ⟨δ, d, t₀, t₁⟩ := (t₀.and t₁).exists_gt
  have pd : (δ • q).PosDef := fun y n => mul_pos d (pos y n)
  filter_upwards [h.moderate, h.cover _ pd, r.near _ pd, h.size.eventually_le_const (lt_add_of_pos_right 1 d)] with n m ⟨E, k, _⟩ near size
  obtain ⟨η, η₀, small⟩ := exists_pos_mul_lt d ((W n).sum fun _ => 1)
  have c₀ : (W n).sum (fun j => (W n j).error a x v) ≤ b₀ δ := by
    have u := (W n).sum_le fun j => (m j).defect_le v d
    simp only [Stage.sum_add, Stage.sum_const_mul, div_eq_mul_inv, Stage.sum_mul_const _ _ δ⁻¹] at u
    simp only [Piece.error, Stage.sum_add, Stage.sum_const_mul]
    refine add_le_add_three (mul_le_mul_of_nonneg_left (u.trans (add_le_add (by gcongr; exact size) ?_)) (by positivity)) (k.sum_square_le v) (k.sum_square_le x)
    grw [k.sum_square_le v, Form.smul_apply]
    exact le_of_eq (by field_simp)
  let u (j y) := (W n j).size * ((W n j).form y - E.chern j y) ^ 2
  let w (j y) := (W n j).size * (g n j y - (W n j).form y) ^ 2
  let f (j) := u j x + u j v + (1 + δ) * ‖φ‖ ^ 2 * (W n j).size + (1 + δ⁻¹) * C * ∑ y ∈ s, 2 * (u j y + w j y)
  have c₁ : (W n).sum f ≤ b₁ δ := by
    simp only [f, Stage.sum_add, Stage.sum_const_mul, Stage.sum_sum]
    refine add_le_add (add_le_add_three (k.centre x) (k.centre v) (by gcongr; exact size)) ?_
    grw [sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (add_le_add (k.centre y) (near y)) zero_le_two]
    simp only [mul_sum, Form.smul_apply]
    exact sum_le_sum fun y _ => le_of_eq (by field_simp; ring)
  have e (j) : -(W n j).euler ι x v (φ - (g n j).kappa x v) (E.chern j) ≤ N * f j + (W n j).disc ι x v (E.chern j) := by
    rw [Piece.euler, neg_sub, sub_eq_neg_add, ← mul_neg, ← mul_neg, neg_sub, add_le_add_iff_right]
    refine mul_le_mul_of_nonneg_left ?_ N₀
    simp only [f, u, w, ← mul_add (W n j).size, mul_left_comm 2 (W n j).size, ← mul_sum _ _ (W n j).size]
    rw [mul_comm _ (W n j).size, mul_left_comm _ (W n j).size, ← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (W n j).size_nonneg
    have e : φ - (g n j).kappa x v + (E.chern j).kappa x v = φ + (E.chern j - g n j).kappa x v := by simp; abel
    have k := (hC (E.chern j - g n j)).trans (mul_le_mul_of_nonneg_left (sum_le_sum
      (g := fun y => 2 * (((W n j).form y - E.chern j y) ^ 2 + (g n j y - (W n j).form y) ^ 2)) fun y _ => by
        rw [Form.sub_apply]; linarith [sq_nonneg ((W n j).form y - E.chern j y - (g n j y - (W n j).form y))]) C₀)
    grw [e, norm_add_le, mul_assoc _ C, ← k]
    generalize ‖(E.chern j - g n j).kappa x v‖ = z
    have : δ * ‖φ‖ ^ 2 + δ⁻¹ * z ^ 2 - 2 * ‖φ‖ * z = δ⁻¹ * (δ * ‖φ‖ - z) ^ 2 := by field_simp; ring
    linarith [(by positivity : 0 ≤ δ⁻¹ * (δ * ‖φ‖ - z) ^ 2), sq_nonneg ((W n j).form x - E.chern j x), sq_nonneg ((W n j).form v - E.chern j v),
      sq_nonneg ((W n j).form x - E.chern j x + ((W n j).form v - E.chern j v))]
  refine ⟨fun j => N * (W n j).error a x v, fun j => 2 * N * (W n j).error a x v + (N * f j + (W n j).disc ι x v (E.chern j)) + 1 * η, ?_, ?_, fun j => ?_⟩
  · grw [Stage.sum_const_mul, c₀]; exact t₀.le
  · simp only [Stage.sum_add, Stage.sum_const_mul _ _ N, Stage.sum_const_mul _ _ (2 * N), Stage.sum_mul_const _ _ η]
    have c₂ : _ ≤ N * b₂ δ := k.sum_disc_le ι x v
    linarith [mul_le_mul_of_nonneg_left c₀ N₀, mul_le_mul_of_nonneg_left c₁ N₀]
  · refine ((m j).centredSectionsH1_le ι (E.isChern j) l x v (φ - (g n j).kappa x v) η₀).imp fun r k σ P X o w => ⟨?_, by linarith [k σ P X o w, e j]⟩
    simpa only [P, X] using σ.centredSectionsH0_le ι (P ▸ m j) w l v _

end Stages.IsFlat
end GaussianFoundations.Points.Construction.Flat
