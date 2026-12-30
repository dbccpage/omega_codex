import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Restriction.CommonBundle
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Restriction.Piece
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.ExceptionalDegree

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat.Cutting
open Filter Topology Rules Lin.Sub Function Scale MeasureTheory

theorem Small.tendsto {I : Type} {l : Filter I} {f : I → ℝ} {a : ℝ} (h : Small l fun i => f i - a) (k : Small l fun i => a - f i) : Tendsto f l (𝓝 a) :=
  Metric.tendsto_nhds.2 fun ε p => by
    filter_upwards [h _ (half_pos p), k _ (half_pos p)] with i a b
    exact (abs_sub_le_iff.2 ⟨a, b⟩).trans_lt (half_lt_self p)

namespace Setting.Slice
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I ι : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U] [Finite ι] {W : Stages c U I} {M : Master W} {𝒰 : Ultrafilter I} {N : Submodule ℝ c.spectrum.N} [IsProbeSpace N] {A r : ℝ}
  {C : Setting M 𝒰 N A} (t : C.Slice) {X Y : W.Family ι}

theorem near_P (h : W.Fin X) : C.scale.Near C.filter (t.H X) (t.P X) := by
  refine Small.tendsto ?_ fun ε p => .of_forall fun i => by linarith [C.scale.sequence_excess_nonneg (t.H X) (t.P X) i]
  refine (C.small_of (r := 0) (f := fun i j => exc (t.H X i j) (t.P X i j)) fun ε p => .of_forall fun n =>
    ⟨fun _ => 0, by simpa using p.le, fun j η p => .of_forall fun m => ?_⟩).mono fun i => by rw [zero_div]; rfl
  have h₀ := M.has_spot h.1 (n, m, (nonempty_of_neBot (M.𝒱 : Filter M.Γ)).some) j
  obtain ⟨δ, q, l⟩ := exists_pos_mul_lt p (2 * (M.F m).width * (A + 1))
  filter_upwards [M.thin.eventually (h₀.val_movingSubsheaf_eq_translate.and (Grid.exc_sections_grid_le h₀.off_movingSubsheaf q))] with γ ⟨v, e⟩ k
  have has := t.has h.1 ⟨_, k⟩ j
  have a : exc (t.H X ⟨_, k⟩ j) (t.P X ⟨_, k⟩ j) ≤ degree M A γ * δ :=
    (PartialRankEmbedding.exc_apply_apply _ (Vars.moving_of_subsheaf (t.sh_sec h ⟨_, k⟩ j)) (Vars.moving_of_subsheaf (Spot.sh_values fun _ => has))).trans_le
      (has.excess_sections_Phi_le (fun k => by have := e k; rwa [v] at this) _)
  have := (M.F m).width_pos
  grw [a, (C.degree_mem γ).2, show (M.grid γ).ε ≤ 1 from k.small]; linarith

theorem tendsto_rk_H (h : W.Fin X) (lim : Tendsto (fun n => (W n).h0 M.x (W.bot n) (X n) t.a) 𝒰 (𝓝 r)) :
    Tendsto (fun i => C.scale.rk (t.H X) i - C.scale.rk (t.H (W.bot : W.Family ι)) i) C.filter (𝓝 (r / A)) := by
  have key (n j) {η : ℝ} (p : 0 < η) : ∀ᶠ m in atTop, ∀ γ (k : C.Good (n, m, γ)),
      |2 * (M.F m).width * (rk (t.H X ⟨_, k⟩ j) - rk (t.H (W.bot : W.Family ι) ⟨_, k⟩ j)) - (W n j).h0 M.x (W n j).bot (X n j) t.a| ≤ η := by
    have z : Tendsto (fun m => (W n j).vars.h1 ((W n j).probe M.x) ⊥ ((W n j).bot : L.Sub ι) (t.a - (W n j).form M.x + (M.pole m).order)) atTop (𝓝 0) := by
      simp only [Vars.h1, PHom.map_bot]
      exact (tendsto_h1 (isSubbundlePair_bot ((W n j).fin_bot.fin M.x).2.2)).comp (tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_left _ _ M.order))
    filter_upwards [z.eventually_le_const (half_pos p)] with m z γ k
    have e {X : W.Family ι} (h : W.Fin X) : (M.F m).width * rk (t.H X ⟨_, k⟩ j) = h0 ⊥ ((C.spot t.a ⟨_, k⟩ j).movingSubsheaf (X n j)) ((C.spot t.a ⟨_, k⟩ j).width t.a) := by
      rw [← (t.has h.1 ⟨_, k⟩ j).rk_H (t.w_eq ..).ge, t.H_self]; exact congrArg _ (PartialRankEmbedding.rk_eq _ (Vars.moving_of_subsheaf (t.sh_sec h ⟨_, k⟩ j)))
    obtain ⟨a, b⟩ := (t.has h.1 ⟨_, k⟩ j).h0_movingSubsheaf_bounds (h.fin ..) t.a
    rw [← e h, ← e W.fin_bot] at a b
    rw [abs_le]; constructor <;> linarith
  refine Small.tendsto ((C.small_of (r := r) (f := fun i j => rk (t.H X i j) - rk (t.H (W.bot : W.Family ι) i j)) fun ε p => ?_).mono fun i => ?_)
    ((C.small_of (r := -r) (f := fun i j => rk (t.H (W.bot : W.Family ι) i j) - rk (t.H X i j)) fun ε p => ?_).mono fun i => ?_)
  · exact (lim.eventually_le_const (lt_add_of_pos_right _ p)).mono fun n l =>
      ⟨_, l, fun j η p => (key n j p).mono fun m h => .of_forall fun γ k => by linarith [(abs_le.1 (h γ k)).2]⟩
  · rw [← sum_sub]; rfl
  · exact (lim.neg.eventually_le_const (lt_add_of_pos_right _ p)).mono fun n l =>
      ⟨_, ((W n).sum_neg _).trans_le l, fun j η p => (key n j p).mono fun m h => .of_forall fun γ k => by linarith [(abs_le.1 (h γ k)).1]⟩
  · simp only [← sum_sub, Scale.rk, neg_div]; linarith

variable (ι)

theorem subquotient_H_bot_top (i j) : IsSubbundlePair (t.H (W.bot : W.Family ι) i j) (t.H W.top i j) := (t.slopes ((C.spot t.a i j).subquotient_sections_bot_top ι C.v _ (i.2.moderate j))).1

theorem small_sections : Small C.filter (C.scale.h0 (t.H (W.bot : W.Family ι)) (t.H W.top) (comass t.ξ)) ∧
    Small C.filter fun i => C.scale.h1 (t.H (W.bot : W.Family ι)) (t.H W.top) (comass t.ξ) i - Nat.card ι * ‖t.φ.1‖ ^ 2 / A := by
  have e (i j) := (t.slopes ((C.spot t.a i j).subquotient_sections_bot_top ι C.v _ (i.2.moderate j))).2 (comass t.ξ)
  simp only [sub_self] at e
  refine ⟨(C.small_of (r := 0) fun ε p => ?_).mono fun i => (show _ ≤ C.scale.h0 (t.H (W.bot : W.Family ι)) (t.H W.top) (comass t.ξ) i - _ by simp), C.small_of fun ε p => ?_⟩ <;>
    filter_upwards [C.flat.sections ι C.rounds t.nonneg M.x C.v t.φ p] with n ⟨e₀, e₁, s₀, s₁, h⟩
  · refine ⟨e₀, by linarith, fun j η p => (h j).elim fun r h => (M.order.eventually_ge_atTop r).mono fun m l => .of_forall fun γ k => ?_⟩
    exact le_add_of_le_of_nonneg ((congrArg _ (e ⟨_, k⟩ j).1).trans_le (h (C.spot t.a ⟨_, k⟩ j) rfl rfl l (t.w_eq ..)).1) p.le
  · refine ⟨e₁, s₁, fun j η p => (h j).elim fun r h => (M.order.eventually_ge_atTop r).mono fun m l => .of_forall fun γ k => ?_⟩
    exact le_add_of_le_of_nonneg ((congrArg _ (e ⟨_, k⟩ j).2).trans_le (h (C.spot t.a ⟨_, k⟩ j) rfl rfl l (t.w_eq ..)).2) p.le

theorem small_outside (u : ℝ) : Small C.filter (C.scale.h0 (t.P (W.top : W.Family ι)) (t.P W.top ⊔ t.H W.top) u) ∧
    Small C.filter (C.scale.h1 (t.H (W.bot : W.Family ι) ⊓ t.P W.bot) (t.H W.bot) u) := by
  have key (n) (j : (W n).J) (m) {η : ℝ} (p : 0 < η) : ∀ᶠ γ in M.𝒱, ∀ k : C.Good (n, m, γ), letI i : C.Index := ⟨_, k⟩
      2 * (M.F m).width * h0 (t.P (W.top : W.Family ι) i j) (t.P W.top i j ⊔ t.H W.top i j) (C.scale.shift i j + u) ≤ 0 + η ∧
      2 * (M.F m).width * h1 (t.H (W.bot : W.Family ι) i j ⊓ t.P W.bot i j) (t.H W.bot i j) (C.scale.shift i j + u) ≤ 0 + η := by
    have w := mul_pos two_pos (M.F m).width_pos
    filter_upwards [M.thin.eventually (Spot.eventually_close ι (W n j, M.x, M.F m, M.pole m,
      t.a - (W n j).form M.x + (M.pole m).order + (W n j).vars.ν ((W n j).vars.lift ((W n j).probe M.x))) C.v (t.φ - (M.round n j).kappa M.x C.v)
        (u - comass t.ξ - (W n j).form C.v) (A + 1) (div_pos p w))] with γ h k
    let σ := C.spot t.a ⟨_, k⟩ j
    have h := h σ (congrArg (W n j, M.x, M.F m, M.pole m, ·) (t.w_eq ⟨_, k⟩ j)) rfl (k.moderate j) ((M.grid γ).even A)
      ((C.degree_mem γ).2.trans (add_le_add le_rfl k.small)) ((k.narrows j t.nonneg t.le).room.trans_eq (t.w_eq ⟨_, k⟩ j).symm)
    have q := σ.subquotient_sections_bot_top ι C.v (t.φ - (M.round n j).kappa M.x C.v) (k.moderate j)
    have v := σ.subquotient_values (s := (M.grid γ).even A) (fun _ => σ.has_bot (ι := ι)) (fun _ => σ.has_top) (fun _ => σ.P.fin_bot.isSubbundlePair_of_fin σ.P.fin_top σ.P.bot_le_top C.v)
      (t.φ - (M.round n j).kappa M.x C.v)
    have a := ((t.slopes (i := ⟨_, k⟩) ⟨v.right, Class.sup _ v.right q.right, le_sup_left, sup_le v.le_ambient_pow q.le_ambient_pow⟩).2 u).1.trans_le h.1
    have b := ((t.slopes (i := ⟨_, k⟩) ⟨Class.inf _ q.left v.left, q.left, inf_le_left, q.le.trans q.le_ambient_pow⟩).2 u).2.trans_le h.2
    rw [PHom.map_sup _ (Vars.moving_of_subsheaf v.right.1) (Vars.moving_of_subsheaf q.right.1)] at a
    rw [PHom.map_inf _ (Vars.moving_of_subsheaf q.left.1) (Vars.moving_of_subsheaf v.left.1)] at b
    rw [zero_add]; exact ⟨(le_div_iff₀' w).1 a, (le_div_iff₀' w).1 b⟩
  have of {f : ∀ i : C.Index, (W i.1.1).J → ℝ} (h : ∀ n (j : (W n).J) m, ∀ η > 0, ∀ᶠ γ in M.𝒱, ∀ k : C.Good (n, m, γ), 2 * (M.F m).width * f ⟨_, k⟩ j ≤ 0 + η) :
      Small C.filter fun i => C.scale.sum i (f i) := by
    simpa using C.small_of (f := f) (r := 0) fun ε p => .of_forall fun n => ⟨fun _ => 0, by simpa using p.le, fun j η p => .of_forall fun m => h n j m η p⟩
  exact ⟨of fun n j m _ p => (key n j m p).mono fun _ h k => (h k).1, of fun n j m _ p => (key n j m p).mono fun _ h k => (h k).2⟩

variable {ι}

def loss (t' : C.Slice) (X Y : W.Family ι) (b T : ℝ) (i : C.Index) (j : (W i.1.1).J) (E : L.Sub ι) : ℝ :=
  letI d (u : ℝ) (E : L.Sub ι) := (C.scale.shift i j + u) * rk E - ht E
  d (-T) E - d (-T) (E ⊓ t'.K i j) + (T - b) * (rk (E ⊓ C.start.H X i j) - rk (E ⊓ t'.K i j ⊓ C.start.H X i j)) +
    (b + T) * (rk (E ⊓ C.start.H Y i j) - rk (E ⊓ t'.K i j ⊓ C.start.H Y i j)) - (d T (C.start.H W.bot i j ⊓ t.K i j) - d T (C.start.H W.bot i j ⊓ t'.K i j))

theorem eventually_loss {t' : C.Slice} {ψ} {b T η : ℝ} {n} {j : (W n).J} (s : c.spectrum.Divisor ψ) (e : t'.ξ = t.ξ + ψ) (h : W.Fin X) (h' : W.Fin Y) (l : X ≤ Y)
    (mod : (W n j).Moderate) (big : |b| ≤ T) (p : 0 < η) :
    letI mean (ξ) := ∫ z, (W n j).weighted (X n j) (Y n j) b T (Probe.shift z M.x + C.v)
      (layerSlope c C.a ξ z - 2 * (M.round n j - (W n j).form).bil (Probe.shift z M.x) C.v) ∂graphs ψ
    ∀ᶠ m in atTop, ∀ γ (k : C.Good (n, m, γ)) E, Bdl E → E ≤ C.start.H W.top ⟨_, k⟩ j ⊓ t.K ⟨_, k⟩ j →
      2 * (M.F m).width * t.loss t' X Y b T ⟨_, k⟩ j E ≤ 2⁻¹ * (mean t.ξ + mean (t.ξ + ψ)) + η := by
  obtain ⟨r, cut⟩ := mod.cut (h.piece n j) (h'.piece n j) (l n j) (W.subset n j) (W.on_lo n j) (W.on_hi n j) (h.on n j) (h'.on n j) t.divisor s M.x C.v (M.round n j) C.a big p
  filter_upwards [M.order.eventually_ge_atTop r] with m large γ k
  have base (X : W.Family ι) : C.start.H X ⟨_, k⟩ j = (C.piece C.a ⟨_, k⟩ j).ev (C.v, 0) ((C.spot C.a ⟨_, k⟩ j).sec (X n j)) := by
    simp only [H, ev, emb, Spot.twist, add_zero, update_eq_self]
  have d := (C.spot C.a ⟨_, k⟩ j).vars.lifts ((C.spot C.a ⟨_, k⟩ j).probe N ((M.round n j).kappaMap M.x) (C.v, 0))
  simp only [loss, base, K, e, inv_mul_eq_div, Spot.kernel, scale, Piece.shift, Piece.ev]
  generalize (C.spot C.a ⟨_, k⟩ j).vars.lift _ = D at d ⊢
  rw [Spot.testMap_eq_update] at d
  exact cut (C.spot C.a ⟨_, k⟩ j) rfl rfl rfl large (C.start.w_eq ⟨_, k⟩ j) D d

theorem cuts {t' : C.Slice} {ψ} {B : Set U} {r₁ r₂ n₁ : ℝ} (s : c.spectrum.Divisor ψ) (e : t'.ξ = t.ξ + ψ) (h : W.Fin X) (h' : W.Fin Y) (l : X ≤ Y)
    (bX : W.BestOn 𝒰 X B) (bY : W.BestOn 𝒰 Y B) (m : ∀ z : Z, Probe.shift z M.x + C.v ∈ B)
    (tX : Tendsto (fun n => (W n).rk (X n)) 𝒰 (𝓝 r₁)) (tY : Tendsto (fun n => (W n).rk (Y n)) 𝒰 (𝓝 r₂))
    (h₀ : Tendsto (fun n => (W n).h0 M.x (W.bot n) (X n) t.a) 𝒰 (𝓝 (n₁ + mass ψ * r₁))) (h₁ : Tendsto (fun n => (W n).h0 M.x (W.bot n) (X n) t'.a) 𝒰 (𝓝 n₁))
    (low : ∀ ε > 0, ∀ᶠ n in 𝒰, ∫ z : Z, (W n).h0 (Probe.shift z M.x + C.v) (X n) (Y n) 0 - (W n).ht (Probe.shift z M.x + C.v) (X n) ∂graphs ψ ≤ r + ε) (b : ℝ) :
    letI f (ξ) := (∫ z, layerSlope c C.a ξ z + b ∂graphs ψ) * r₁ + (∫ z, max (layerSlope c C.a ξ z + b) 0 ∂graphs ψ) * (r₂ - r₁)
    C.scale.Cuts C.filter (C.start.H W.bot) (C.start.H X) (C.start.H Y) (C.start.H W.top) t.K t'.K b ((r + (f t.ξ + f t'.ξ) / 2) / A) := by
  have := finite_graphs s
  refine cuts_of_weighted (by simpa only [H_inf _ h, H_inf _ W.fin_bot] using (t.tendsto_rk_H h h₀).sub (t'.tendsto_rk_H h h₁)) fun E bE le ε p => ?_
  have q := mul_pos (half_pos p) C.pos
  have mean (ξ) := Stages.mean_weighted (δ := fun n j => M.round n j - (W n j).form) s C.flat.size C.rounds.near h h' l bX bY m tX tY low
    (continuous_layerSlope (c := c) C.a ξ) (integrable_affine s ..) b q
  obtain ⟨T, big, m₀, m₁⟩ := ((eventually_ge_atTop |b|).and ((mean t.ξ).and (mean (t.ξ + ψ)))).exists
  have int (ξ) (T : ℝ) : ∫ z, layerSlope c C.a ξ z + T ∂graphs ψ = (∫ z, layerSlope c C.a ξ z ∂graphs ψ) + mass ψ * T := by
    rw [integral_add (f := layerSlope c C.a ξ) (integrable_affine s ..) (integrable_const T), integral_const, graphs_univ s, smul_eq_mul]
  let f (ξ) := r + (∫ z, layerSlope c C.a ξ z + T ∂graphs ψ) * r₁ + (∫ z, max (layerSlope c C.a ξ z + b) 0 ∂graphs ψ) * (r₂ - r₁) + ε / 2 * A
  have key := C.small_of (r := 2⁻¹ * (f t.ξ + f (t.ξ + ψ))) (f := fun i j => t.loss t' X Y b T i j (E i j)) fun δ pos => by
    filter_upwards [m₀, m₁, C.flat.moderate] with n m₀ m₁ mod
    have sum := mul_le_mul_of_nonneg_left (add_le_add m₀ m₁) (show (0 : ℝ) ≤ 2⁻¹ by norm_num)
    rw [← Stage.sum_add, ← Stage.sum_const_mul] at sum
    exact ⟨_, le_add_of_le_of_nonneg sum pos.le, fun j η p => (t.eventually_loss s e h h' l (mod j) big p).mono fun m cut =>
      .of_forall fun γ k => cut γ k _ (bE ⟨_, k⟩ j) (le ⟨_, k⟩ j)⟩
  refine ⟨T, big, (key _ (half_pos p)).mono fun i key => (le_trans ?_ (sub_le_iff_le_add.1 key)).trans_eq ?_⟩
  · unfold gain; each_piece j; simp only [loss]; linarith
  · have := C.pos
    simp only [f, int, e]; field_simp; ring

end Setting.Slice
end GaussianFoundations.Points.Construction.Flat.Cutting
