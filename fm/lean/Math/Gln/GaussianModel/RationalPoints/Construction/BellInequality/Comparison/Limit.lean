import Gln.GaussianModel.RationalPoints.Construction.BellInequality.Comparison.Sections
import Gln.GaussianModel.RationalPoints.Construction.BellInequality.Comparison.RoundedTwists
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.SectionAlgebra

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub Filter Topology Finset Poincare Galois Stages
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I ι : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [Finite ι] [FiniteDimensional ℝ U] {k : Type} [Field k] [Module k L.M] [Scalars k L] {K K₀ : Lin} [Ranked K] [Module k K.M] [Linear k K]
  [Ranked K₀] [Module k K₀.M] [Linear k K₀] {V W₀ W : Stages c U I} {𝒰 : Ultrafilter I} {Λ : W.Limit 𝒰 k K} {Λ₀ : W₀.Limit 𝒰 k K₀}
  {F : FlatSheaf k U K} {F₀ : FlatSheaf k U K₀} {A μ : ℝ} {x v : U} {e : c.spectrum.N}
set_option linter.unusedSectionVars false

namespace Compare

def Predicts (W : Stages c U I) (𝒰 : Ultrafilter I) (f : ∀ n, (W n).J → Form U) (g : ∀ n, (W n).J → Chern) (x v : U) (e : c.spectrum.N) : Prop :=
  Null W 𝒰 fun n j => (f n j x - g n j (0, 0)) ^ 2 + (f n j v - g n j (0, 1)) ^ 2 + ‖(f n j).kappa x v - (g n j (0, 2) / ‖e‖ ^ 2) • e‖ ^ 2

variable {g : ∀ n, (W n).J → Chern} {M : Master W} {N : Submodule ℝ c.spectrum.N} [IsProbeSpace N] {l : Label K Chern}

theorem Predicts.fst {f} (h : Predicts W 𝒰 f g x v e) : Null W 𝒰 fun n j => (f n j x - g n j (0, 0)) ^ 2 :=
  Null.mono h 1 (fun _ _ => sq_nonneg _) fun _ _ => by rw [one_mul, add_assoc]; exact le_add_of_nonneg_right (by positivity)

theorem Predicts.snd {f} (h : Predicts W 𝒰 f g x v e) : Null W 𝒰 fun n j => (f n j v - g n j (0, 1)) ^ 2 :=
  Null.mono h 1 (fun _ _ => sq_nonneg _) fun _ _ => by rw [one_mul, add_right_comm]; exact le_add_of_nonneg_left (by positivity)

theorem Null.tail {f : ∀ n, (W n).J → ℝ} {i s ε} (h : Null W 𝒰 fun n j => (f n j - g n j i) ^ 2) (size : Tendsto (fun n => (W n).size) 𝒰 (𝓝 1))
    (m : ∀ᶠ n in 𝒰, (W n).sum (fun j => (W n j).size * ‖g n j‖ ^ 4) ≤ μ) (p : 0 < s) (q : 0 < ε) :
    ∀ᶠ n in 𝒰, (W n).sum (fun j => (W n j).size * max (|f n j| - s) 0) ≤ μ / s ^ 3 + ε := by
  filter_upwards [m, ((size.mul_const (ε / 2)).add (h.2.mul_const ε⁻¹)).eventually_le_const (by linarith : _ < ε)] with n m l
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right m (by positivity : 0 ≤ (s ^ 3)⁻¹)) l)
  simp only [Stage.size, ← Stage.sum_mul_const, ← Stage.sum_add, mul_assoc, ← mul_add]
  refine Stage.sum_le _ fun j => mul_le_mul_of_nonneg_left (max_le ?_ (by positivity)) (Piece.size_nonneg _)
  have a : ‖g n j‖ - s ≤ ‖g n j‖ ^ 4 * (s ^ 3)⁻¹ := by
    rcases le_total ‖g n j‖ s with h | h
    · exact (sub_nonpos.2 h).trans (by positivity)
    · rw [le_mul_inv_iff₀ (by positivity), pow_succ' _ 3]; gcongr; linarith
  have b : |f n j - g n j i| - ε / 2 ≤ (f n j - g n j i) ^ 2 * ε⁻¹ := by rw [le_mul_inv_iff₀ q, ← sq_abs]; nlinarith [sq_nonneg (|f n j - g n j i| - ε)]
  linarith [abs_sub_abs_le_abs_sub (f n j) (g n j i), (show |g n j i| ≤ _ from norm_le_pi_norm (g n j) i)]

theorem sum_values {i} (k : M.Fine (M.first A) i) (f : (W i.1).J → ℝ) :
    (M.stages N (M.first A) i).sum (fun j => (M.piece N (M.first A) i j).size * f j) = (W i.1).sum fun j => (W i.1 j).size * f j := by
  have e j : (M.piece N (M.first A) i j).size = (M.spot i j).unit * ((M.first A i j).card * (W i.1 j).size) := by
    have := Master.piece_rk N (k.room j) fun _ => (M.spot i j).has_hi
    simpa only [Piece.rk, Piece.bot, pow_unit, sum_const, nsmul_eq_mul, Piece.size] using this
  simp only [e, mul_assoc]
  exact (k.sum_eq N _).trans (Stage.sum_congr _ fun j => mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (k.nonempty j).card_pos.ne'))

theorem Null.values {f} (h : Null W 𝒰 f) (pos : 0 < A) : Null (M.stages N (M.first A)) (M.ultra 𝒰) fun i => f i.1 :=
  ⟨fun i => h.1 i.1, (h.2.comp M.tendsto_fst).congr' (((M.degree_even pos.le).fine pos).mono fun _ k => (sum_values k _).symm)⟩

theorem Predicts.tuned {f} (h : Predicts W 𝒰 f g x v e) (pos : 0 < A) (m : e ∈ N) (m' : ∀ f : Form U, f.kappa x v ∈ N) (φ : ℝ) :
    Tuned (M.stages N (M.first A)) (M.ultra 𝒰) ⟨e, m⟩ φ (g ·.1) (fun i j => φ • ⟨e, m⟩ + ⟨_, m' (f i.1 j)⟩) fun i j => f i.1 j v := by
  refine ⟨(Null.values h pos).mono 1 (fun _ _ => by positivity) fun i j => ?_, ((M.degree_even pos.le).fine pos).mono fun i k j u θ => ?_⟩
  · rw [add_smul, add_sub_add_left_eq_sub, one_mul, add_assoc]; exact le_add_of_nonneg_left (sq_nonneg _)
  have a := Master.piece_h0 N (k.room j) (fun _ => (M.spot i j).has_lo) (fun _ => Piece.fin_lo _) (fun _ => (M.spot i j).has_hi) (fun _ => Piece.fin_hi _) fun _ => Piece.lo_le_hi _
  have b := Master.piece_h1 N (k.room j) (fun _ => (M.spot i j).has_lo) (fun _ => Piece.fin_lo _) (fun _ => (M.spot i j).has_hi) (fun _ => Piece.fin_hi _) fun _ => Piece.lo_le_hi _
  exact congrArg₂ (· + ·) ((a (u, θ) 0).trans (a (u, 0) 0).symm) ((b (u, θ) 0).trans (b (u, 0) 0).symm)

theorem labels_values {G : F.Values N} (R : M.Realises Λ G A) (h : Λ.Labels g l) : R.limit.Labels (g ·.1) (l.image G.Φ) :=
  fun B m f => to_select_Φ R (h B m f)

theorem whole_values {G : F.Values N} (R : M.Realises Λ G A) (h : Λ.Labels g l) {B} (m : MeasurableSet B) (f : l.law (frontier B) = 0) :
    G.sheaf.Whole (G.Φ (l B)) (G.Φ (l Bᶜ)) := whole R.gives (to_select_Φ R (h B m f)) (to_select_Φ R (h Bᶜ m.compl (by rwa [frontier_compl])))

theorem mul_excess_T_le_sub (G : F.Untwisted x N A) {a b} (l : a ≤ b) (u : b ≤ A) : A * exc (G.T b) (G.T a) ≤ b - a := by
  rw [excess_of_ge₂ (G.T_mono l), mul_sub, G.rk_T u, G.rk_T (l.trans u)]; grind

theorem le_T (G : F.Untwisted x N A) (X) : X ≤ G.T A := le_top.trans (eq_of_le_of_rk_le le_top (le_of_mul_le_mul_left (by simp [G.rk_T le_rfl]) G.pos)).ge

theorem le_of_small {K : Lin} [Ranked K] {X Y : K.Sub Unit} (pos : 0 < A) (h : ∀ ε > 0, A * exc X Y ≤ ε) : X ≤ Y :=
  excess_eq_zero₂.1 ((nonpos_of_mul_nonpos_right (le_of_forall_pos_le_add (by simpa using h)) pos).antisymm (exc_nonneg ..))

theorem Ψ_mono (σ : Spot c U) (s) (X : L.Sub ι) {a b} (l : a ≤ b) : σ.Ψ s a X ≤ σ.Ψ s b X := by
  unfold Spot.Ψ Spot.induce; grw [pow_mono (σ.van_mono l)]

theorem uncentred {G : F.Untwisted x N A} (R : M.Realises Λ G.toValues A) (h : Λ.Labels g l) {a} {b : ∀ n, (W n).J → ℝ}
    (null : Null W 𝒰 fun n j => (b n j - a - g n j (0, 0)) ^ 2) {T} (t : R.limit.To (sections M A b) T) : G.Uncentred A l a T := by
  have mono {b b' T T' s E} (t : R.limit.To (sections M A b) T) (t' : R.limit.To (sections M A b') T') (e : Λ.To (W.select s) E)
      (l : ∀ n, ∀ j ∈ s n, b n j ≤ b' n j) : T ⊓ G.Φ E ≤ T' := (t.inf (to_select_Φ R e)).le t' fun i j => by
    by_cases m : j ∈ s i.1
    · exact inf_le_of_left_le (Ψ_mono (M.spot i j) _ _ (l _ j m))
    · refine inf_le_of_right_le (le_trans ?_ (t'.has.has i j).bot_le)
      simp only [select, m, ite_false, Piece.bot, pow_unit, le_rfl]
  have const {a} (l : a ≤ A) : R.limit.To (sections M A fun _ _ => a) (G.T a) := by
    have := R.to_T (ι := Unit) l
    rw [pow_unit] at this; exact this.of_eq fun i j => by simp only [Master.Ψ, Stages.top, Piece.top, pow_unit]
  have := G.pos
  refine ⟨fun {B a'} m f u k => le_of_small G.pos fun ε p => ?_, fun {B a'} m f u k => le_of_small G.pos fun ε p => ?_⟩
  · rcases le_total (a' + ε) A with w | w
    · grw [mono t (const w) (null.to_select (h B m f) (pow_pos p 2)) fun n j q => by linarith [k _ q.1, (abs_le_of_sq_le_sq' q.2 p.le).2], mul_excess_T_le_sub G (by linarith) w]; simp
    · grw [le_T G (T ⊓ _), mul_excess_T_le_sub G u le_rfl]; linarith
  · grw [← mono (const (by linarith : a' - ε ≤ A)) t (null.to_select (h B m f) (pow_pos p 2)) fun n j q => by linarith [k _ q.1, (abs_le_of_sq_le_sq' q.2 p.le).1],
      excess_inf_right_le, mul_excess_T_le_sub G (by linarith) u]; simp

end Compare

namespace Stages.Comparison
open Compare
variable (C : Comparison V W₀ W) {G₀ : F₀.Untwisted C.x C.N A} {G : F.Untwisted C.x C.N A} (R₀ : C.M₀.Realises Λ₀ G₀.toValues A)
  (R : C.M₁.Realises Λ G.toValues A) {gr' : Spec G₀.lin G.lin} {γ : ∀ n, (W₀ n).J → Chern} {g : ∀ n, (W n).J → Chern} {l₀ : Label K₀ Chern} {l : Label K Chern}

theorem gr_Φ {X : W₀.Family ι} (h : W₀.Has X) : (C.values A).gr (C.M₀.Φ (C.M₀.first A) X) ≤ C.M₁.Φ (C.M₁.first A) (C.gr X) := fun i j => by
  let Y t := X i.1 t ⊓ (C.part i.1 t).pow ι
  have s : (C.M.spot i (C.over₁ i.1 j)).Has ((C.regrading ι i.1).sum Y (C.over₁ i.1 j)) :=
    ⟨⟨C.in_class _ (fun t e => by rw [← e]; exact ⟨C.vars₀ _ t ▸ (h.has _ t).sh, (C.fin_part _ t).sh⟩) (Piece.sh_lo _), le_sup_right,
      (C.valid_pow _).sum_le (fun _ => inf_le_right) _⟩,
      C.in_class _ (fun t _ => ⟨On.mono (h.on _ t) C.same₀.1.le, (C.has_part i t).on⟩) (V.on_lo ..)⟩
  have y := C.M₁.has_spot (C.has_gr h) i j
  refine sup_le (le_trans (inf_le_inf ?_ Spot.pow_Φ_hi.le) (((C.under₁ i j).Φ_inf s (Spot.has_top _) _).trans_le ?_))
    (Spot.pow_Φ_lo.trans_le (Spot.Φ_mono (Spot.has_bot _) y y.bot_le))
  · refine sup_le (Finset.sup_le fun t m => ?_) (Spot.pow_Φ_lo.trans_le (Spot.Φ_mono (Spot.has_bot _) s s.bot_le))
    have e : C.over₀ i.1 t = C.over₁ i.1 j := by simpa using m
    have p : (C.M.spot i (C.over₀ i.1 t)).Has ((C.part i.1 t).pow ι) := ⟨(C.fin_part ..).toHas.pow, Class.pow _ (C.has_part i t).on⟩
    rw [← e] at s ⊢
    refine ((inf_comm ..).trans ((congrArg (· ⊓ _) (Spot.values_pow fun _ => C.has_part i t)).trans ((C.under₀ i t).Φ_inf p (C.M₀.has_spot h i t) _))).trans_le ?_
    exact Spot.Φ_mono ((C.under₀ i t).has_inf p (C.M₀.has_spot h i t)) s (le_sup_of_le_left (le_sup_of_le (b := t) (by simp) (inf_comm ..).le))
  · rw [← inf_eq_left, (C.under₁ i j).Φ_inf ((C.under₁ i j).has_inf s (Spot.has_top _)) y, inf_eq_left.2 (show _ ⊓ (W i.1 j).top ≤ C.gr X i.1 j from le_sup_left)]

variable (h' : (C.values A).IsGr (𝒰 := C.τ.ultra 𝒰) R₀.limit R.limit gr')
  (p₀ : Predicts W₀ 𝒰 (fun n j => (W₀ n j).form - (V n (C.over₀ n j)).form) γ C.x v e)
  (p : Predicts W 𝒰 (fun n j => (W n j).form - (V n (C.over₁ n j)).form) g C.x v e) (a₀ : Λ₀.Labels γ l₀) (a₁ : Λ.Labels g l)
  (moment : ∀ᶠ n in 𝒰, (W n).sum (fun j => (W n j).size * ‖g n j‖ ^ 4) ≤ μ)
include h' p₀ p a₀ a₁ moment

theorem sections (N : W.Neutral 𝒰) {a} (pos : 0 < a) : ∃ T₀ T, G₀.Uncentred A l₀ a T₀ ∧ G.Uncentred A l a T ∧ A * exc T (gr' T₀) ≤ μ / a ^ 3 := by
  obtain ⟨T₀, t₀⟩ := R₀.limit.exists_lim (has_sections C.M₀ C.N A (C.width₀ a))
  obtain ⟨T, t⟩ := R.limit.exists_lim (has_sections C.M₁ C.N A (C.width₁ a))
  refine ⟨T₀, T, uncentred R₀ a₀ (by convert p₀.fst using 4; simp only [width₀, Form.sub_apply]; ring) t₀,
    uncentred R a₁ (by convert p.fst using 4; simp only [width₁, Form.sub_apply]; ring) t, le_of_forall_pos_le_add fun ε q => (le_div_iff₀' G.pos).1 ?_⟩
  refine le_of_tendsto (t.tendsto_excess₂ (h' t₀)) (C.τ.eventually ?_)
  filter_upwards [p.fst.tail N.size moment pos (half_pos q), (N.tendsto_defect C.x).eventually_lt_const (half_pos q)] with n u w
  refine C.eventually_excess_sections_le₂ a G.pos n ?_
  rw [div_mul_cancel₀ _ G.pos.ne']
  refine lt_of_le_of_lt ((Stage.sum_le _ fun j => ?_).trans (Stage.sum_add ..).le) ((add_lt_add_of_lt_of_le w u).trans_eq (by ring))
  have s := (W n j).size_nonneg
  have f := (W n j).fin_lo; have f' := (W n j).fin_hi; have l := (W n j).lo_le_hi
  rcases le_total 0 (C.width₁ a n j) with z | z
  · linarith [f.h1_anti f' l C.x z, f.h0_nonneg f' l C.x 0, mul_nonneg s (le_max_right (|((W n j).form - (V n (C.over₁ n j)).form) C.x| - a) 0)]
  have b := f.h0_sub_h1 f'.toHas C.x
  rw [show (W n j).rk (W n j).hi - (W n j).rk (W n j).lo = (W n j).size from sub_sub_sub_cancel_right ..] at b
  have := mul_le_mul_of_nonneg_left ((sub_le_sub_right (neg_le_abs (((W n j).form - (V n (C.over₁ n j)).form) C.x)) a).trans (le_max_left _ 0)) s
  rw [show -((W n j).form - (V n (C.over₁ n j)).form) C.x - a = -C.width₁ a n j by simp only [width₁, Form.sub_apply]; ring] at this
  linarith [b 0, b (C.width₁ a n j), f.h0_mono f' l C.x z, f.h0_nonneg f' l C.x 0]

theorem degree {X : G₀.lin.Sub ι} {δ τ s ε : ℝ} (m : e ∈ C.N) (C₀ : Cells l₀.law δ) (C₁ : Cells l.law δ) (φ : ℝ) (hs : 0 < s) (d : 0 ≤ δ) (t : 0 < τ) (t' : τ ≤ 1)
    (f : ∀ θ, G₀.sheaf.Fin (v, θ) X) (le : X ≤ (G₀.Φ (l₀ C₀.restᶜ)).pow ι) (q : 0 < ε) :
    let X₀ r := X ⊓ (G₀.Φ (l₀ (C₀.cell r))).pow ι
    let X₁ r := gr' X ⊓ (G.Φ (l (C₁.cell r))).pow ι
    let ψ (r : Chern) : C.N := (φ + r (0, 2) / ‖e‖ ^ 2) • ⟨e, m⟩
    (∀ r ∈ C₁.names, ∀ θ, G.sheaf.Fin (v, θ) (X₁ r)) ∧ ∑ r ∈ C₁.names, G.sheaf.ht (v, ψ r) (X₁ r) ≤
      (1 + τ) * (∑ r ∈ C₀.names, ((1 + τ) * G₀.sheaf.ht (v, ψ r) (X₀ r) + (s - r (0, 1)) * rk (X₀ r)) + τ * (Nat.card ι * 0) + (δ + ε) * (Nat.card ι * 1) +
        Nat.card ι * (μ / s ^ 3 + ε)) + (2 + τ) * cost ⟨e, m⟩ τ (δ ^ 2 / ‖e‖ ^ 4) ε (fun θ => ∑ r ∈ C₀.names, G₀.sheaf.ht (0, θ) (X₀ r)) +
        (1 + τ) * (Nat.card ι * 0) + (δ + ε) * (Nat.card ι * 1) - ∑ r ∈ C₁.names, (s - r (0, 1)) * rk (X₁ r) := by
  obtain ⟨Y, y, fin, pure, u, lim, up⟩ := (p₀.tuned (M := C.M₀) G.pos m (C.mem · v) φ).exists_upper R₀.gives (labels_values R₀ a₀) C₀ q t t' d f le s
  have spans : ∀ᶠ i in C.τ.ultra 𝒰, (C.values A).Spans i := ((C.M.degree_even G.pos.le).fine G.pos).mono fun _ => C.spans_values
  have low : ∀ᶠ i in C.τ.ultra 𝒰, ∀ θ, (C.S₁ A i).ht (0, θ) ((C.values A).gr Y i) ≤ (C.S₀ A i).ht (0, θ) (Y i) := spans.mono fun i h θ => by
    have z f : C.twist f (0, θ) = (0, θ) := by simp [twist]
    have := h.ht_gr fin (0, θ) _ _ (C.probe_twist_eq_probe_over_zero A i · _) (C.probe_twist_eq_probe_over_one A i · _)
    simpa [z, Stage.ht] using this
  have k := (p.tuned (M := C.M₁) G.pos m (C.mem · v) φ).lower (v := v) (s := s) R.gives (labels_values R a₁) C₁ q t t' d (h' y) ((C.values A).fin_gr fin)
    (((lim.add_const (Nat.card ι * (μ / s ^ 3 + ε))).const_mul (1 + τ)).add ((cost_tendsto_roundingError (e := ⟨e, m⟩) (τ := τ) (Δ := δ ^ 2 / ‖e‖ ^ 4) (ε := ε) pure).const_mul (2 + τ))) ?_
  · refine ⟨fun r w θ => ?_, k.2⟩
    have := G.sheaf.fin_add (k.1 r w) (Class.inf _ (R.gives.ht_le_of_tendsto (h' y) ((C.values A).fin_gr fin) (low.mono fun _ h => h _)
      (pure (θ - (φ + r (0, 2) / ‖e‖ ^ 2) • ⟨e, m⟩))).1 (Class.pow _ ((whole_values R a₁ (C₁.measurable r) (C₁.frontier r w)).neutral _).1))
    simpa using this
  have mom : ∀ᶠ i in C.τ.ultra 𝒰, (C.S₁ A i).sum (fun j => (C.S₁ A i j).size * ‖g i.1 j‖ ^ 4) ≤ μ := by
    filter_upwards [C.τ.tendsto_fst.eventually moment, (C.M₁.degree_even G.pos.le).fine (𝒰 := 𝒰) G.pos] with i h k using (sum_values k _).trans_le h
  filter_upwards [up, spans, low, (p.snd.values (M := C.M₁) (N := C.N) G.pos).tail R.gives.neutral.size mom hs q] with i up h low tail
  have b := h.ht_gr fin (v, φ • ⟨e, m⟩) _ _ (C.probe_twist_eq_probe_over_zero A i · _) (C.probe_twist_eq_probe_over_one A i · _)
  have r := congrArg (s * ·) (h.rk_gr fin.toHas)
  simp only [Stage.rk, ← Stage.sum_const_mul] at r
  have b := add_le_add b r.le
  rw [← Stage.sum_add, ← Stage.sum_add] at b
  have ring (a b c d : ℝ) : a - b * c + d * c = a + (d - b) * c := by ring
  simp only [ring] at b
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (b.trans up) (mul_le_mul_of_nonneg_left tail (Nat.cast_nonneg _))) (by positivity))
    (cost_roundingError_mono t (by positivity) low)).trans_eq ?_
  ring

theorem compares {gr} (h : C.IsGr Λ₀ Λ gr) (N : W.Neutral 𝒰) (m : e ∈ C.N) : Compares G₀.toValues G.toValues A μ v m m l₀ l gr gr' where
  whole₀ := whole_values R₀ a₀
  whole := whole_values R a₁
  Φ Y := let ⟨_, t⟩ := Λ₀.exists_to Y; eq_of_le_of_rk_le ((h' (R₀.to_Φ t)).le (R.to_Φ (h t)) (C.gr_Φ t.has)) (by simp [Spec.rk_eq, Emb.rk_eq])
  sections := C.sections R₀ R h' p₀ p a₀ a₁ moment N
  degree {ι _ X δ τ} C₀ C₁ φ s hs d t t' f le := by
    have k {ε} := C.degree R₀ R h' p₀ p a₀ a₁ moment (ε := ε) m C₀ C₁ φ hs d t t' f le
    refine ⟨(k one_pos).1, ?_⟩
    have lim {a} {f : ℝ → ℝ} (h : ∀ ε > 0, a ≤ f ε) (c : Continuous f) : a ≤ f 0 :=
      ge_of_tendsto (x := 𝓝[>] 0) c.continuousWithinAt (eventually_nhdsWithin_of_forall h)
    replace k := lim (fun _ q => (k q).2) (by unfold cost; fun_prop)
    have z : 0 ≤ ∑ r ∈ C₀.names, G₀.sheaf.ht (0, ⟨e, m⟩) (X ⊓ (G₀.Φ (l₀ (C₀.cell r))).pow ι) := sum_nonneg fun r w => G₀.sheaf.ht_nonneg <|
      Class.inf _ (by simpa using G₀.sheaf.fin_add (f ⟨e, m⟩) (G₀.sheaf.fin_smul (-1) (f 0)))
        (Class.pow _ ((whole_values R₀ a₀ (C₀.measurable r) (C₀.frontier r w)).neutral _).1)
    simp only [sum_add_distrib, ← mul_sum, cost] at k ⊢
    linear_combination k + (92 + 96 * τ) * (δ ^ 2 / τ / ‖e‖ ^ 4) * z + τ * Nat.card ι * d

end Stages.Comparison
end GaussianFoundations.Points.Construction.Flat
