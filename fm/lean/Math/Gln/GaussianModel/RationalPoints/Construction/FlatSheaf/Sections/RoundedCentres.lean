import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.RoundedChernForms
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Heights

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Filter Topology Finset
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {U I ι : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [Finite ι] {𝒰 : Ultrafilter I} {B : ENNReal}

@[reducible] def Piece.recentre (P : Piece c U) (g : Form U) : Piece c U := { P with form := g }

theorem Piece.Fin.recentre_near [c.spectrum.Growth] {P : Piece c U} {X Y : L.Sub ι} (h : P.Fin X) (h' : P.Fin Y) (l : X ≤ Y) (g x t) :
    |(P.recentre g).h0 x X Y t - P.h0 x X Y t| ≤ Nat.card ι * (P.size * |g x - P.form x|) ∧
      |(P.recentre g).h1 x X Y t - P.h1 x X Y t| ≤ 2 * Nat.card ι * (P.size * |g x - P.form x|) := by
  have a : |(P.recentre g).h0 x X Y t - P.h0 x X Y t| ≤ _ := abs_h0_sub_le (h.isSubbundlePair_ev_of_le h' l x) _ _
  have d := mul_le_mul_of_nonneg_right (h.toHas.dist_le h'.toHas) (abs_nonneg (g x - P.form x))
  rw [h.rk_ev, h'.rk_ev, ← dist_of_le l, add_sub_add_right_eq_sub, sub_sub_sub_cancel_left, abs_sub_comm (P.form x)] at a
  have e : (P.recentre g).h1 x X Y t - P.h1 x X Y t = (P.recentre g).h0 x X Y t - P.h0 x X Y t + dist X Y * (g x - P.form x) := by
    have := Vars.h0_sub_h1 (x := P.probe x) h.sh h'.sh
    simp only [Piece.h0, Piece.h1, dist_of_le l]; linarith [this (t - g x), this (t - P.form x)]
  refine ⟨by linarith, ?_⟩
  grw [e, abs_add_le, abs_mul, abs_dist]; linarith

theorem Piece.Fin.recentre_add [c.spectrum.Growth] {P : Piece c U} {X Y X' Y' : L.Sub ι} (h : P.Fin X) (h' : P.Fin Y) (l : X ≤ Y) (k : P.Fin X') (k' : P.Fin Y')
    (l' : X' ≤ Y') (g x s t) :
    |(P.recentre g).h0 x X Y s + (P.recentre g).h1 x X' Y' t - (P.h0 x X Y s + P.h1 x X' Y' t)| ≤ 3 * Nat.card ι * (P.size * |g x - P.form x|) := by
  rw [add_sub_add_comm]
  exact (abs_add_le ..).trans ((add_le_add (h.recentre_near h' l g x s).1 (k.recentre_near k' l' g x t).2).trans_eq (by ring))

namespace Stages

@[reducible] def recentre (W : Stages c U I) (g : ∀ n, (W n).J → Form U) : Stages c U I :=
  { W with stage n := { W n with piece j := (W n j).recentre (g n j) } }

variable {W : Stages c U I} {g : ∀ n, (W n).J → Form U} {X Y : W.Family ι}

theorem has_recentre : (W.recentre g).Has X ↔ W.Has X :=
  ⟨fun h => ⟨fun n j => { h.has n j with }, h.on⟩, fun h => ⟨fun n j => { h.has n j with }, h.on⟩⟩

theorem fin_recentre : (W.recentre g).Fin X ↔ W.Fin X := ⟨fun h => ⟨has_recentre.1 h.1, h.fin⟩, fun h => ⟨has_recentre.2 h.1, h.fin⟩⟩

variable {k : Type} [Field k] [Module k L.M] [Scalars k L] {K : Lin} [Ranked K] [Module k K.M] [Linear k K]

@[reducible] def Limit.recentre (Λ : W.Limit 𝒰 k K) (g) : (W.recentre g).Limit 𝒰 k K :=
  ⟨Λ.To, fun h => has_recentre.2 (Λ.has h), fun h => Λ.exists_lim (has_recentre.1 h), Λ.exists_to, Λ.inf, Λ.kmap, Λ.kcomap, Λ.tendsto_rk⟩

variable (W g) in
def drift (n : I) (x : U) : ℝ := (W n).sum fun j => (W n j).size * |g n j x - (W n j).form x|

theorem abs_sum_le_drift {n x C} {a b : (W n).J → ℝ} (h : ∀ j, |a j - b j| ≤ C * ((W n j).size * |g n j x - (W n j).form x|)) :
    |(W.recentre g n).sum a - (W n).sum b| ≤ C * W.drift g n x := by
  change |(W n).sum a - _| ≤ _
  rw [← Stage.sum_sub, drift, ← Stage.sum_const_mul]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => by have := (W n).nonneg j; grw [abs_mul, abs_of_nonneg this, h])

variable [FiniteDimensional ℝ U]

theorem Rounds.drift_le (r : W.Rounds 𝒰 g) (s : Tendsto (fun n => (W n).size) 𝒰 (𝓝 1)) {q : Form U} (p : q.PosDef) (C : ℝ) :
    ∀ᶠ n in 𝒰, ∀ x, C * W.drift g n x ≤ q x := by
  filter_upwards [r.near ((2 * C ^ 2 + 1)⁻¹ • q) fun x n => mul_pos (by positivity) (p x n), s.eventually_le_const one_lt_two] with n h s x
  have : W.drift g n x ^ 2 ≤ (W n).size * (W n).sum fun j => (W n j).size * (g n j x - (W n j).form x) ^ 2 :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => mul_nonneg ((W n).nonneg j) (W n j).size_nonneg)
      (fun j _ => mul_nonneg ((W n).nonneg j) (mul_nonneg (W n j).size_nonneg (sq_nonneg _))) fun j _ => by simp only [mul_pow, sq_abs]; linarith
  refine le_of_sq_le_sq ?_ (p.nonneg x)
  have := this.trans (mul_le_mul_of_nonneg s (h x) (W n).size_nonneg (sq_nonneg _))
  grw [mul_pow, this, Form.smul_apply]; field_simp; nlinarith [sq_nonneg (C ^ 2 * q x), sq_nonneg (C * q x), sq_nonneg (q x)]

@[reducible] def coverRecentre {n} (E : (W n).Cover) (g) : (W.recentre g n).Cover :=
  ⟨E.toEnsemble, E.index, fun j => congrArg (·.recentre (g n j)) (E.piece_eq j), E.weight_eq⟩

theorem Rounds.eventually_cover (r : W.Rounds 𝒰 g) {q : Form U} (p : q.PosDef) :
    ∀ᶠ n in 𝒰, ∀ E : (W n).Cover, E.Good W.sites ((2 : ℝ)⁻¹ • q) → (coverRecentre E g).Good W.sites q := by
  filter_upwards [r.near ((2 : ℝ)⁻¹ • q) fun x n => mul_pos (by positivity) (p x n)] with n h E good
  have k := Round.good_mono (q' := q) good (fun x => by simpa using p.nonneg x) fun x => by have := p.nonneg x; simp; linarith
  refine ⟨k.1, k.regular, k.on, fun x => ?_⟩
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (add_le_add (h x) (good.centre x)) two_pos.le).trans_eq (by simp; ring))
  rw [← Stage.sum_add, ← Stage.sum_const_mul]
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ ((W n).nonneg j)
  change (W n j).size * (g n j x - E.chern j x) ^ 2 ≤ _
  linarith [mul_nonneg (W n j).size_nonneg (sq_nonneg (g n j x + E.chern j x - 2 * (W n j).form x))]

theorem Rounds.recentre (r : W.Rounds 𝒰 g) : (W.recentre g).Rounds 𝒰 g where
  near _ _ := .of_forall fun _ _ => by simp [Stage.sum, sq_nonneg]
  eventuallyExistsGoodCover q p := by
    filter_upwards [r.eventually_cover p, r.eventuallyExistsGoodCover ((2 : ℝ)⁻¹ • q) fun x n => mul_pos (by positivity) (p x n)] with n h ⟨E, good, centre, T, t, s⟩
    have l (x v) {a t : ℝ} (h : a ≤ t * (2⁻¹ * q x) * (t * (2⁻¹ * q v))) : a ≤ t * q x * (t * q v) := by
      linarith [mul_nonneg (sq_nonneg t) (mul_nonneg (p.nonneg x) (p.nonneg v))]
    exact ⟨_, h E good, centre, T, t, ⟨fun x => (l x x ((s.var x).trans_eq (sq _))).trans_eq (sq _).symm, fun x v => l x v (s.disc x v)⟩⟩

theorem IsFlat.exists_recentre [Unbounded (𝒰 : Filter I)] (h : W.IsFlat 𝒰 B) : ∃ g, W.Rounds 𝒰 g ∧ (W.recentre g).IsFlat 𝒰 B ∧ (W.recentre g).Rounds 𝒰 g := by
  obtain ⟨g, r, g', m⟩ := h.exists_rounds_moments
  refine ⟨g, r, ⟨h.size, g', fun q p => ?_⟩, r.recentre⟩
  filter_upwards [r.eventually_cover p, m ((2 : ℝ)⁻¹ • q) fun x n => mul_pos (by positivity) (p x n)] with n h ⟨E, good, s, centre, m⟩
  exact ⟨_, h E good, s, centre, m.le⟩

variable [c.spectrum.Growth]

omit [FiniteDimensional ℝ U] in
theorem Fin.price_abs_slopeTail_recentre_sub_le (f : W.Fin X) (g n x t) : |(W.recentre g n).price x (X n) t - (W n).price x (X n) t| ≤ 3 * Nat.card ι * W.drift g n x :=
  abs_sum_le_drift fun j => by
    have h : (W n j).Fin (X n j) := ⟨f.has n j, f.fin n j⟩
    exact h.recentre_add (W n j).fin_top h.le_top (W n j).fin_bot h h.bot_le (g n j) x (-t) t

omit [c.spectrum.Growth] in
theorem Rounds.drift_lt (r : W.Rounds 𝒰 g) (s : Tendsto (fun n => (W n).size) 𝒰 (𝓝 1)) (x) (C : ℝ) {ε} (p : 0 < ε) : ∀ᶠ n in 𝒰, C * W.drift g n x < ε := by
  obtain ⟨q, k⟩ := Form.exists_posDef U
  obtain ⟨δ, p, l⟩ := exists_pos_mul_lt p (q x)
  exact (r.drift_le s (q := δ • q) (fun x n => mul_pos p (k x n)) C).mono fun _ h => (h x).trans_lt ((mul_comm ..).trans_lt l)

theorem Rounds.best_iff (r : W.Rounds 𝒰 g) (s : Tendsto (fun n => (W n).size) 𝒰 (𝓝 1)) (f : W.Fin X) {x} : (W.recentre g).Best 𝒰 X x ↔ W.Best 𝒰 X x := by
  constructor <;> refine fun h ε p => (h _ (half_pos p)).imp fun t h => ?_ <;>
    filter_upwards [h, r.drift_lt s x (3 * Nat.card ι) (half_pos p)] with n a b <;> linarith [abs_le.1 (f.price_abs_slopeTail_recentre_sub_le g n x t)]

theorem Limit.Gives.recentre {Λ : W.Limit 𝒰 k K} {F} (h : Λ.Gives F) (r : W.Rounds 𝒰 g) : (Λ.recentre g).Gives F := by
  have s := h.neutral.size
  have half {q : Form U} (p : q.PosDef) : ((2 : ℝ)⁻¹ • q).PosDef := fun x n => mul_pos (by positivity) (p x n)
  refine ⟨⟨s, fun q p => ?_⟩, fun {ι _ X Y x C} t f l => ?_, fun {ι _} Y => ?_, fun {ι _ X' X Y' Y x} t' t f' f b' b l a => ?_⟩
  · filter_upwards [h.neutral.defect _ (half p), r.drift_le s (half p) (3 * Nat.card Unit)] with n a b x
    have := abs_sum_le_drift (W := W) (g := g) (n := n) fun j =>
      (W n j).fin_lo.recentre_add (W n j).fin_hi (W n j).lo_le_hi (W n j).fin_lo (W n j).fin_hi (W n j).lo_le_hi (g n j) x 0 0
    change |(W.recentre g n).defect x - (W n).defect x| ≤ _ at this
    simp only [Form.smul_apply] at a b; linarith [abs_le.1 this, a x, b x]
  · rw [fin_recentre] at f
    have this (ε : ℝ) (p : 0 < ε) : F.Fin x Y ∧ F.ht x Y ≤ C + ε := h.ht_le t f <| by
      filter_upwards [l, r.drift_lt s x (Nat.card ι) p] with n a b
      have : |(W.recentre g n).ht x (X n) - (W n).ht x (X n)| ≤ Nat.card ι * W.drift g n x := abs_sum_le_drift fun j => by
        grw [← mul_assoc, ← (f.has n j).rk_le, ← abs_of_nonneg (f.has n j).rk_nonneg, ← abs_mul]
        exact (congrArg _ (by simp only [Piece.ht, Piece.rk]; ring)).le
      linarith [abs_le.1 this]
    exact ⟨(this 1 one_pos).1, le_of_forall_pos_le_add fun ε p => (this ε p).2⟩
  · obtain ⟨X, t, f, b⟩ := h.exists_best Y
    refine ⟨X, t, fin_recentre.2 f, fun q p => (b _ (half p)).elim fun t b => ⟨t * 2⁻¹, ?_⟩⟩
    filter_upwards [b, r.drift_le s (half p) (3 * Nat.card ι)] with n a b x m
    simp only [Form.smul_apply, ← mul_assoc] at a b; linarith [abs_le.1 (f.price_abs_slopeTail_recentre_sub_le g n x (t * 2⁻¹ * q x)), a x m, b x]
  rw [fin_recentre] at f f'
  refine (h.tendsto_h0 t' t f' f ((r.best_iff s f').1 b') ((r.best_iff s f).1 b) l a).congr_dist (Metric.tendsto_nhds.2 fun ε p => ?_)
  filter_upwards [r.drift_lt s x (Nat.card ι) p] with n b
  rw [Real.dist_0_eq_abs, abs_dist, _root_.dist_comm]
  exact (abs_sum_le_drift fun j => (Piece.Fin.recentre_near ⟨f'.has n j, f'.fin n j⟩ ⟨f.has n j, f.fin n j⟩ (l n j) ..).1).trans_lt b

end Stages
end GaussianFoundations.Points.Construction.Flat
