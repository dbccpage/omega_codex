import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Product.Embedding
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Heights

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub Filter Topology Product MeasureTheory SlopeLawConvolution
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {U U₁ U₂ I ι κ : Type} [Finite ι] [Finite κ]
  [AddCommGroup U] [Module ℝ U] [ShiftRightModule c.spectrum U] [AddCommGroup U₁] [Module ℝ U₁] [ShiftRightModule c.spectrum U₁]
  [AddCommGroup U₂] [Module ℝ U₂] [ShiftRightModule c.spectrum U₂] {S : Set Site} {f₁ : ShiftEquivariantMap U U₁} {f₂ : ShiftEquivariantMap U U₂}
  {k : Type} [Field k] [Module k L.M] [Scalars k L] [c.spectrum.Growth]

namespace Piece
variable {P : Piece c U} {P₁ : Piece c U₁} {P₂ : Piece c U₂} {A X' X : L.Sub ι} {Y' Y : L.Sub κ}

def slopeLaw (P : Piece c U) (x : U) (X' X : L.Sub ι) : Measure ℝ := (P.vars.slopes (P.probe x) X' X).map (· - P.form x)

instance (x) : IsFiniteMeasure (P.slopeLaw x X' X) := inferInstanceAs (IsFiniteMeasure (Measure.map ..))

theorem integral_slopeLaw (x) {f : ℝ → ℝ} (h : Continuous f) : ∫ σ, f σ ∂P.slopeLaw x X' X = ∫ σ, f (σ + P.shift x) ∂slopes (P.ev x X') (P.ev x X) := by
  rw [slopeLaw, integral_map (by fun_prop) (by fun_prop), Vars.slopes, integral_map (by fun_prop) (by fun_prop)]; simp only [shift, add_sub_assoc]

theorem Fin.slopeLaw_spec (a : P.Fin X') (b : P.Fin X) (l : X' ≤ X) (x) : Integrable (fun σ => σ) (P.slopeLaw x X' X) ∧ (P.slopeLaw x X' X).real .univ = P.rk X - P.rk X' ∧
    ∀ t, upper (P.slopeLaw x X' X) t = P.h0 x X' X t ∧ lower (P.slopeLaw x X' X) t = P.h1 x X' X t := by
  refine ⟨(integrable_map_measure (by fun_prop) (by fun_prop)).2 ((isLaw_slopes (a.isSubbundlePair_of_fin b l x)).2.sub (integrable_const _)), ?_, fun t => ⟨?_, ?_⟩⟩
  · rw [slopeLaw, map_measureReal_apply (by fun_prop) .univ, Set.preimage_univ, Product.slopes_univ (a.isSubbundlePair_of_fin b l x)]; simp [Piece.rk]
  · rw [SlopeLawConvolution.upper, integral_slopeLaw x (by fun_prop), h0_eq, h0_eq_integral (a.isSubbundlePair_ev_of_le b l x)]; simp only [add_assoc]
  · rw [SlopeLawConvolution.lower, integral_slopeLaw x (by fun_prop), h1_eq, h1_eq_integral (a.isSubbundlePair_ev_of_le b l x)]; simp only [neg_add', sub_sub]

theorem Fin.price_slopeTail_le_h0_add_h0_add_h1 (a : P.Fin X) (b : P.Fin A) (l : X ≤ A) (x t) : P.price x X t ≤ P.h0 x X A (-t) + P.h0 x A P.top (-t) + P.h1 x P.bot X t := by
  simp only [price, h0_eq, add_le_add_iff_right]; exact h0_subadd (a.isSubbundlePair_ev_of_le b l x) (b.isSubbundlePair_ev_of_le P.fin_top b.le_top x) _

theorem Fin.price_slopeTail_sup_le (a : P.Fin X) (b : P.Fin X') (d : P.Fin A) (l : X ⊔ X' ≤ A) (x t) :
    P.price x (X ⊔ X') t ≤ P.h0 x (X ⊔ X') A (-t) + P.price x A t + P.price x X t + P.price x X' t := by
  have h := (a.sup b).price_slopeTail_le_h0_add_h0_add_h1 d l x t
  have s := h1_sup_sup (P.fin_bot.isSubbundlePair_ev_of_le a a.bot_le x) (P.fin_bot.isSubbundlePair_ev_of_le b b.bot_le x) (P.shift x + t)
  rw [sup_idem, ← PHom.map_sup _ a.moving_of_has b.moving_of_has, ← h1_eq, ← h1_eq, ← h1_eq] at s
  unfold price at h ⊢
  linarith [a.h0_nonneg P.fin_top a.le_top x (-t), b.h0_nonneg P.fin_top b.le_top x (-t), P.fin_bot.h1_nonneg d d.bot_le x t]

theorem IsProd.law_tens (p : P.IsProd P₁ P₂ f₁ f₂) (a : P₁.Lies S) (b : P₂.Lies Sᶜ) {x} (h : P₁.vars.IsFiniteDegreeSubquotient (P₁.probe (f₁ x)) X' X)
    (k : P₂.vars.IsFiniteDegreeSubquotient (P₂.probe (f₂ x)) Y' Y) (u : P₁.Has X') (v : P₂.Has Y') (o' : On S X') (o : On S X) (q' : On Sᶜ Y') (q : On Sᶜ Y)
    (n : P.Fin (X'.tens Y ⊔ P.bot ⊔ (X.tens Y' ⊔ P.bot))) :
    P.slopeLaw x (X'.tens Y ⊔ P.bot ⊔ (X.tens Y' ⊔ P.bot)) (X.tens Y ⊔ P.bot) = P₁.slopeLaw (f₁ x) X' X ∗ P₂.slopeLaw (f₂ x) Y' Y := by
  rw [← sup_sup_distrib_right] at n ⊢
  rw [slopeLaw, slopeLaw, slopeLaw, ← map_conv, ← p.form, ← (p.joins a b x).slopes h k o' o q' q (n.fin x) le_sup_left
    (sup_le (sup_le_sup inf_le_left inf_le_right) (p.bot_le.trans (sup_le_sup (has_left u).2 (has_right v).2))), ← sup_assoc,
    sup_eq_left.2 (sup_le (tens_mono h.3 le_rfl) (tens_mono le_rfl k.3))]

end Piece

def Stage.slopeLaw (W : Stage c U) (x : U) (X' X : W.J → L.Sub ι) : Measure ℝ := ∑ j, (W.weight j).toNNReal • (W j).slopeLaw x (X' j) (X j)

namespace Stages
variable {W : Stages c U I} {W₁ : Stages c U₁ I} {W₂ : Stages c U₂ I} {𝒰 : Ultrafilter I} {K K₁ K₂ : Lin} [Ranked K] [Module k K.M] [Linear k K]
  [Ranked K₁] [Module k K₁.M] [Linear k K₁] [Ranked K₂] [Module k K₂.M] [Linear k K₂] {Λ : W.Limit 𝒰 k K} {Λ₁ : W₁.Limit 𝒰 k K₁} {Λ₂ : W₂.Limit 𝒰 k K₂}

theorem Fin.slopeLaw_spec {X' X : W.Family ι} (a : W.Fin X') (b : W.Fin X) (l : X' ≤ X) (x n) : let μ := (W n).slopeLaw x (X' n) (X n)
    IsLaw μ ∧ μ.real .univ = (W n).rk (X n) - (W n).rk (X' n) ∧ ∀ t, upper μ t = (W n).h0 x (X' n) (X n) t ∧ lower μ t = (W n).h1 x (X' n) (X n) t := by
  intro μ
  have s (j) := (a.piece n j).slopeLaw_spec (b.piece n j) (l n j) x
  have e {f : ℝ → ℝ} (i : ∀ {ν}, IsLaw ν → Integrable f ν) : ∫ σ, f σ ∂μ = (W n).sum fun j => ∫ σ, f σ ∂(W n j).slopeLaw x (X' n j) (X n j) :=
    (integral_finsetSum_measure fun j _ => (i ⟨inferInstance, (s j).1⟩).smul_measure_nnreal).trans (by simp [Stage.sum, NNReal.smul_def, (W n).nonneg])
  exact ⟨⟨inferInstanceAs (IsFiniteMeasure (∑ _, _)), integrable_finsetSum_measure.2 fun j _ => (s j).1.smul_measure_nnreal⟩,
    by simpa [(s _).2.1, Stage.sum_sub, Stage.rk] using e (f := fun _ => 1) fun ⟨_, _⟩ => integrable_const _,
    fun t => ⟨(e (·.integrable_upper t)).trans ((W n).sum_congr fun j => ((s j).2.2 t).1), (e (·.integrable_lower t)).trans ((W n).sum_congr fun j => ((s j).2.2 t).2)⟩⟩

theorem _root_.GaussianFoundations.Points.Construction.Flat.SlopeLawConvolution.Converges.small {l : Filter I} {m n μ ν} (g : SlopeLawConvolution.Converges l m μ) (h : SlopeLawConvolution.Converges l n ν) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ t in atTop, ∀ᶠ i in l, upper (m i ∗ n i) (-t) ≤ ε ∧ lower (m i ∗ n i) t ≤ ε := by
  have s := (((g.law.tendsto_tails 0).const_mul (ν.real .univ)).add ((h.law.tendsto_tails 0).const_mul (μ.real .univ))).eventually_lt_const (u := ε) (by simpa)
  filter_upwards [(tendsto_id.atTop_div_const two_pos).eventually s] with t s
  filter_upwards [((h.mass.mul ((g.upper _).add (g.lower _))).add (g.mass.mul ((h.upper _).add (h.lower _)))).eventually_le_const s] with i s
  have a := (g.term i).upper_le (h.term i) (0 - t / 2) (0 - t / 2)
  have b := (g.term i).lower_le (h.term i) (0 + t / 2) (0 + t / 2)
  rw [show 0 - t / 2 + (0 - t / 2) = -t by ring] at a; rw [show 0 + t / 2 + (0 + t / 2) = t by ring] at b
  dsimp only [id] at s
  exact ⟨by linarith [lower_nonneg (μ := m i ∗ n i) t], by linarith [upper_nonneg (μ := m i ∗ n i) (-t)]⟩

variable (W 𝒰) in
structure SlopesTo (x : U) (X' X : W.Family ι) (μ : Measure ℝ) : Prop where
  left : W.Fin X'
  right : W.Fin X
  le : X' ≤ X
  out : SlopeLawConvolution.Converges 𝒰 (fun n => (W n).slopeLaw x (X' n) (X n)) μ

namespace Prod
variable (p : W.Prod W₁ W₂ f₁ f₂) {X' X : W₁.Family ι} {Y' Y : W₂.Family κ} {x : U} {μ ν : Measure ℝ}

theorem tens_le (l : X' ≤ X) (m : Y' ≤ Y) : p.tens X' Y' ≤ p.tens X Y := fun n _ => sup_le_sup_right (tens_mono (l n _) (m n _)) _

theorem bot_tens (y : W₂.Has Y) : p.tens (W₁.bot : W₁.Family ι) Y = W.bot := funext₂ fun n j =>
  sup_eq_right.2 (by simpa only [Lin.Sub.tens, left_pow] using le_sup_left.trans ((p.piece n j).le_bot le_rfl (Piece.has_right (κ := ι) (y.has ..)).3))

theorem tens_bot (y : W₁.Has X) : p.tens X (W₂.bot : W₂.Family κ) = W.bot := funext₂ fun n j =>
  sup_eq_right.2 (by simpa only [Lin.Sub.tens, right_pow] using le_sup_right.trans ((p.piece n j).le_bot (Piece.has_left (κ := κ) (y.has ..)).3 le_rfl))

theorem top_tens : p.tens (W₁.top : W₁.Family ι) (W₂.top : W₂.Family κ) = W.top := funext₂ fun n j => by
  simpa only [tens, Lin.Sub.tens, left_pow, right_pow] using (p.piece n j).top_eq.symm

section
variable (a : W₁.SlopesTo 𝒰 (f₁ x) X' X μ) (b : W₂.SlopesTo 𝒰 (f₂ x) Y' Y ν)
include a b

theorem law_tens (n) : (W n).slopeLaw x ((p.tens X' Y ⊔ p.tens X Y') n) (p.tens X Y n) = (W₁ n).slopeLaw (f₁ x) (X' n) (X n) ∗ (W₂ n).slopeLaw (f₂ x) (Y' n) (Y n) := by
  have e (j) := (p.piece n j).law_tens (W₁.lies ..) (p.lies ..) ((a.1.piece n _).isSubbundlePair_of_fin (a.2.piece n _) (a.3 n _) (f₁ x))
    ((b.1.piece n _).isSubbundlePair_of_fin (b.2.piece n _) (b.3 n _) _) (a.1.has ..) (b.1.has ..) (a.1.on ..) (a.2.on ..) (On.compl (b.1.on ..) p.disjoint)
    (On.compl (b.2.on ..) p.disjoint) (((p.fin_tens a.1 b.2).sup (p.fin_tens a.2 b.1)).piece n j)
  rw [Measure.conv, Stage.slopeLaw.eq_1 (W₁ n), Stage.slopeLaw.eq_1 (W₂ n), ← Measure.sum_fintype, ← Measure.sum_fintype, Measure.prod_sum, Measure.map_sum (by fun_prop),
    Measure.sum_fintype, ← (p.bijective n).sum_comp]
  refine Finset.sum_congr rfl fun j _ => (congrArg _ (e j)).trans ?_
  simp only [p.weight, Real.toNNReal_mul ((W₁ n).nonneg _), ENNReal.smul_def, Measure.prod_smul_left]
  simp only [Measure.prod_smul_right, Measure.map_smul _ measurable_add.aemeasurable, ENNReal.coe_mul, mul_smul, Measure.conv]

theorem h_tens (n t) : let μ := (W₁ n).slopeLaw (f₁ x) (X' n) (X n) ∗ (W₂ n).slopeLaw (f₂ x) (Y' n) (Y n)
    upper μ t = (W n).h0 x ((p.tens X' Y ⊔ p.tens X Y') n) (p.tens X Y n) t ∧ lower μ t = (W n).h1 x ((p.tens X' Y ⊔ p.tens X Y') n) (p.tens X Y n) t := by
  rw [← p.law_tens a b]
  exact (((p.fin_tens a.1 b.2).sup (p.fin_tens a.2 b.1)).slopeLaw_spec (p.fin_tens a.2 b.2) (sup_le (p.tens_le a.3 le_rfl) (p.tens_le le_rfl b.3)) x n).2.2 t

theorem tendsto_h0 (t) : Tendsto (fun n => (W n).h0 x ((p.tens X' Y ⊔ p.tens X Y') n) (p.tens X Y n) t) 𝒰 (𝓝 (upper (μ ∗ ν) t)) :=
  (a.out.conv b.out t).congr fun n => (p.h_tens a b n t).1

theorem small {ε : ℝ} (e : 0 < ε) : ∀ᶠ t in atTop, ∀ᶠ n in 𝒰,
    (W n).h0 x ((p.tens X' Y ⊔ p.tens X Y') n) (p.tens X Y n) (-t) ≤ ε ∧ (W n).h1 x ((p.tens X' Y ⊔ p.tens X Y') n) (p.tens X Y n) t ≤ ε := by
  simpa only [(p.h_tens a b _ _).1, (p.h_tens a b _ _).2] using a.out.small b.out e

end

theorem best_tens {μ' μ'' ν'} (a : W₁.SlopesTo 𝒰 (f₁ x) W₁.bot X μ) (a' : W₁.SlopesTo 𝒰 (f₁ x) X W₁.top μ')
    (a'' : W₁.SlopesTo 𝒰 (f₁ x) W₁.bot (W₁.top : W₁.Family ι) μ'') (b : W₂.SlopesTo 𝒰 (f₂ x) W₂.bot Y ν) (b' : W₂.SlopesTo 𝒰 (f₂ x) Y W₂.top ν') :
    W.Best 𝒰 (p.tens X Y) x := fun ε e => by
  have e := div_pos e three_pos
  obtain ⟨t, u, v, w⟩ := ((p.small a' b e).and ((p.small a'' b' e).and (p.small a b e))).exists
  rw [p.tens_bot W₁.has_top, sup_eq_left.2 (show W.bot ≤ p.tens X Y from fun _ _ => le_sup_right)] at u
  rw [p.bot_tens W₂.has_top, p.top_tens, sup_eq_right.2 (show W.bot ≤ p.tens W₁.top Y from fun _ _ => le_sup_right)] at v
  rw [p.bot_tens b.2.1, p.tens_bot a.2.1, sup_idem] at w
  refine ⟨t, (u.and (v.and w)).mono fun n ⟨u, v, w⟩ => le_trans ?_ ((add_le_add (add_le_add u.1 v.1) w.2).trans (add_thirds ε).le)⟩
  gather_sums
  exact (W n).sum_le fun j => ((p.fin_tens a.2 b.2).piece n j).price_slopeTail_le_h0_add_h0_add_h1 ((p.fin_tens a'.2 b.2).piece n j) (p.tens_le a'.3 le_rfl n j) x t

theorem best_sup (a : W₁.SlopesTo 𝒰 (f₁ x) X' X μ) (b : W₂.SlopesTo 𝒰 (f₂ x) Y' Y ν) (u : W.Best 𝒰 (p.tens X Y) x) (v : W.Best 𝒰 (p.tens X' Y) x)
    (w : W.Best 𝒰 (p.tens X Y') x) : W.Best 𝒰 (p.tens X' Y ⊔ p.tens X Y') x := fun ε e => by
  have e := div_pos e four_pos
  have k {A : W.Family (ι × κ)} (f : W.Fin A) (h : W.Best 𝒰 A x) : ∀ᶠ t in atTop, ∀ᶠ n in 𝒰, (W n).price x (A n) t ≤ ε / 4 :=
    (h _ e).elim fun s h => (eventually_ge_atTop s).mono fun t l => h.mono fun n => (f.price_stageDegreeExcess_antitone n x l).trans
  have f := p.fin_tens a.2 b.2; have g := p.fin_tens a.1 b.2; have h := p.fin_tens a.2 b.1
  obtain ⟨t, s, u, v, w⟩ := ((p.small a b e).and ((k f u).and ((k g v).and (k h w)))).exists
  refine ⟨t, (s.and (u.and (v.and w))).mono fun n ⟨s, u, v, w⟩ => le_trans ?_ ((add_le_add (add_le_add (add_le_add s.1 u) v) w).trans_eq (by ring))⟩
  gather_sums
  exact (W n).sum_le fun j => (g.piece n j).price_slopeTail_sup_le (h.piece n j) (f.piece n j) (sup_le (p.tens_le a.3 le_rfl n j) (p.tens_le le_rfl b.3 n j)) x t

end Prod
end Stages
end GaussianFoundations.Points.Construction.Flat
