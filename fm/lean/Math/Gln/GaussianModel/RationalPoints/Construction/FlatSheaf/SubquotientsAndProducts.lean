import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Basic

noncomputable section
namespace GaussianFoundations.Points.Construction.FlatSheaf
open Lin.Sub MeasureTheory
open Zeros (Spectrum)
variable {Z : Flow} {S : Spectrum Z} {k : Type} [Field k] {ι κ : Type} [Finite ι] [Finite κ] {U U₁ U₂ : Type} [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U]
  [AddCommGroup U₁] [Module ℝ U₁] [ShiftRightModule S U₁] [AddCommGroup U₂] [Module ℝ U₂] [ShiftRightModule S U₂]
  {K K₁ K₂ : Lin} [Ranked K] [Module k K.M] [Linear k K] [Ranked K₁] [Module k K₁.M] [Linear k K₁] [Ranked K₂] [Module k K₂.M] [Linear k K₂]
  {W : FlatSheaf k U K} {x : U} {a b : ℝ}

section
variable (W) {Y' Y : K.Sub ι}

instance : IsFiniteMeasure (W.slopes x Y' Y) := inferInstanceAs (IsFiniteMeasure (slopes ..))

variable (h : W.IsBundleQuotientAlong x Y' Y)
include h

theorem slopes_univ : (W.slopes x Y' Y).real .univ = rk Y - rk Y' := by rw [← (W.ev x).rk_eq h.1, ← (W.ev x).rk_eq h.2]; exact GaussianFoundations.slopes_univ h.ev
theorem integrable_slopes : Integrable (fun s => s) (W.slopes x Y' Y) := GaussianFoundations.integrable_slopes h.ev
theorem integral_slopes : ∫ s, s ∂W.slopes x Y' Y = W.ht x Y' - W.ht x Y := GaussianFoundations.integral_slopes h.ev
theorem h0_eq_integral (a : ℝ) : W.h0 x Y' Y a = ∫ s, max (s + a) 0 ∂W.slopes x Y' Y := GaussianFoundations.h0_eq_integral h.ev a
theorem h1_eq_integral (a : ℝ) : W.h1 x Y' Y a = ∫ s, max (-s - a) 0 ∂W.slopes x Y' Y := GaussianFoundations.h1_eq_integral h.ev a

theorem slopes_eq {m : Measure ℝ} [IsFiniteMeasure m] (i : Integrable (fun s => s) m) (e : ∀ a, W.h0 x Y' Y a = ∫ s, max (s + a) 0 ∂m) : W.slopes x Y' Y = m :=
  GaussianFoundations.slopes_eq h.ev i e

theorem h0_eq_zero_iff : W.h0 x Y' Y a = 0 ↔ ∀ᵐ s ∂W.slopes x Y' Y, s ≤ -a := by
  rw [← (W.h0_nonneg h a).ge_iff_eq', FlatSheaf.slopes, ← slopesLe_iff_ae h.ev, slopesLe_iff h.ev, neg_neg]; rfl

theorem h1_eq_zero_iff : W.h1 x Y' Y a = 0 ↔ ∀ᵐ s ∂W.slopes x Y' Y, -a ≤ s := by
  rw [← (W.h1_nonneg h a).ge_iff_eq', FlatSheaf.slopes, ← slopesGe_iff_ae h.ev, slopesGe_iff h.ev, neg_neg]; rfl

end

namespace IsSubquot
variable {Q : Subquot K Unit} [Module k Q.lin.M] [Linear k Q.lin] {W' : FlatSheaf k U Q.lin} (h : W.IsSubquot Q W') {Y' Y : Q.lin.Sub ι} {X : K.Sub ι}
include h

theorem isBundleQuotientAlong_raise (s : W'.IsBundleQuotientAlong x Y' Y) : W.IsBundleQuotientAlong x (Q.raise Y') (Q.raise Y) := ⟨(h.fin ..).1 s.1, (h.fin ..).1 s.2, Q.raise_le_iff.2 s.3⟩

theorem h1 (s : W'.IsBundleQuotientAlong x Y' Y) (t : ℝ) : W.h1 x (Q.raise Y') (Q.raise Y) t = Q.size * W'.h1 x Y' Y t :=
  (one_mul _).symm.trans ((h.isBundleQuotientAlong_raise s).h1_eq_of_h0 s (by simpa using h.h0 s.1 s.2 s.3) (by simp [Q.rk_raise, mul_sub]) t)

theorem slopes (s : W'.IsBundleQuotientAlong x Y' Y) : W.slopes x (Q.raise Y') (Q.raise Y) = Q.size.toNNReal • W'.slopes x Y' Y :=
  W.slopes_eq (h.isBundleQuotientAlong_raise s) (W'.integrable_slopes s).smul_measure_nnreal fun a => by
    rw [h.h0 s.1 s.2 s.3, W'.h0_eq_integral s, integral_smul_nnreal_measure, NNReal.smul_def, Real.coe_toNNReal _ Q.size_pos.le]; rfl

theorem ht (n : W.Neutral x Q.bot) (f : W'.Fin x Y) : W.ht x (Q.raise Y) = Q.size * W'.ht x Y := by
  have s := W'.isBundleQuotientAlong_bot f
  simpa [W.ht_of_neutral (Class.pow _ n)] using
    (h.isBundleQuotientAlong_raise s).ht_eq_of_h0 (c := 1) (c' := Q.size) s (fun t => by rw [one_mul, h.h0 s.1 s.2 s.3]) (by simp [Q.rk_raise])

theorem neutral_iff (n : W.Neutral x Q.bot) : W'.Neutral x Y ↔ W.Neutral x (Q.raise Y) := by
  rw [W.neutral_iff, W'.neutral_iff, ← h.fin]; exact and_congr_right fun f => by simp [h.ht n f, Q.size_pos.ne']

theorem fin_lax (f : W.Fin x X) : W'.Fin x (Q.lax X) := by
  have s := h.isBundleQuotientAlong_raise (W'.isBundleQuotientAlong_bot (x := x) (Class.top (ι := ι) _))
  rw [Q.raise_bot, Q.raise_top] at s
  rw [h.fin, Q.raise_lax]; exact Class.sup _ (Class.inf _ f s.2) s.1

theorem ht_lax_le (n : W.Neutral x Q.bot) (t : W.Neutral x Q.top) (f : W.Fin x X) :
    Q.size * W'.ht x (Q.lax X) ≤ W.ht x (X ⊓ Q.top.pow ι) - W.ht x (X ⊓ Q.bot.pow ι) := by
  have := W.ht_sup_add_inf (Class.inf _ f (Class.pow _ t.1)) (Class.pow _ n.1)
  rw [inf_assoc, inf_eq_right.2 (pow_mono (κ := ι) Q.lt.le), W.ht_of_neutral (Class.pow _ n), ← Q.raise_lax, h.ht n (h.fin_lax f)] at this
  linarith

theorem neutral_lax (n : W.Neutral x Q.bot) (t : W.Neutral x Q.top) (f : W.Neutral x X) : W'.Neutral x (Q.lax X) := by
  rw [h.neutral_iff n, Q.raise_lax]; in_class

end IsSubquot

namespace IsProduct
variable {W₁ : FlatSheaf k U₁ K₁} {W₂ : FlatSheaf k U₂ K₂} {f₁ : ShiftEquivariantMap U U₁} {f₂ : ShiftEquivariantMap U U₂} {l : Emb K₁ K} {r : Emb K₂ K}
  (h : W.IsProduct W₁ W₂ f₁ f₂ l r) {X' X : K₁.Sub ι} {Y' Y : K₂.Sub κ}
include h

theorem fin_tens (s : W₁.Fin (f₁ x) X) (t : W₂.Fin (f₂ x) Y) : W.Fin x ((l X).tens (r Y)) := Class.tens _ (h.fin_left s) (h.fin_right t)

theorem isBundleQuotientAlong_tens (s : W₁.IsBundleQuotientAlong (f₁ x) X' X) (t : W₂.IsBundleQuotientAlong (f₂ x) Y' Y) : W.IsBundleQuotientAlong x ((l X').tens (r Y) ⊔ (l X).tens (r Y')) ((l X).tens (r Y)) :=
  ⟨Class.sup _ (h.fin_tens s.1 t.2) (h.fin_tens s.2 t.1), h.fin_tens s.2 t.2, sup_le (by gcongr; exact s.3) (by gcongr; exact t.3)⟩

theorem comap {U' : Type} [AddCommGroup U'] [Module ℝ U'] [ShiftRightModule S U'] (f : ShiftEquivariantMap U' U) : (W.comap f).IsProduct W₁ W₂ (f₁.comp f) (f₂.comp f) l r :=
  ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩

theorem symm : W.IsProduct W₂ W₁ f₂ f₁ r l := by
  have e {ι κ : Type} [Finite ι] [Finite κ] (X : K.Sub ι) (Y : K.Sub κ) : Y.tens X = (X.tens Y).reindex (.prodComm ..) := by ext; simp [and_comm]
  refine ⟨h.2, h.1, fun Y X => by rw [e, rk_reindex, h.rk_tens, mul_comm], h.fin_right, h.fin_left, ?_⟩
  intro κ ι _ _ Y' Y X' X x a b c d f g
  have s := h.isBundleQuotientAlong_tens ⟨d, f, g⟩ ⟨a, b, c⟩
  rw [Measure.conv_comm, ← h.slopes d f g a b c, e (l X), e (l X), e (l X'), sup_comm, ← reindex_sup, FlatSheaf.slopes, PHom.map_reindex _ _ s.1,
    PHom.map_reindex _ _ s.2, (alike_reindex _ s.ev).slopes_eq, ENNReal.ofReal_one, one_smul]
  rfl

section
variable (s : W₁.IsBundleQuotientAlong (f₁ x) X' X) (t : W₂.IsBundleQuotientAlong (f₂ x) Y' Y)
include s t

theorem h0_tens (a : ℝ) :
    W.h0 x ((l X').tens (r Y) ⊔ (l X).tens (r Y')) ((l X).tens (r Y)) a = ∫ σ, W₂.h0 (f₂ x) Y' Y (σ + a) ∂W₁.slopes (f₁ x) X' X := by
  have i := ((W.integrable_slopes (h.isBundleQuotientAlong_tens s t)).add (integrable_const a)).pos_part
  rw [W.h0_eq_integral (h.isBundleQuotientAlong_tens s t)]
  rw [h.slopes s.1 s.2 s.3 t.1 t.2 t.3] at i ⊢
  refine (integral_conv i).trans ?_
  simp only [W₂.h0_eq_integral t, Pi.add_apply, add_assoc, add_left_comm]

theorem h0_tens_eq_zero (e : W₁.h0 (f₁ x) X' X a = 0) (e' : W₂.h0 (f₂ x) Y' Y b = 0) :
    W.h0 x ((l X').tens (r Y) ⊔ (l X).tens (r Y')) ((l X).tens (r Y)) (a + b) = 0 := by
  rw [W.h0_eq_zero_iff (h.isBundleQuotientAlong_tens s t), h.slopes s.1 s.2 s.3 t.1 t.2 t.3, Measure.conv, ae_map_iff (by fun_prop) measurableSet_Iic]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ((W₁.h0_eq_zero_iff s).1 e), Measure.quasiMeasurePreserving_snd.ae ((W₂.h0_eq_zero_iff t).1 e')]
    with _ _ _ using by linarith

theorem h1_tens_eq_zero (e : W₁.h1 (f₁ x) X' X a = 0) (e' : W₂.h1 (f₂ x) Y' Y b = 0) :
    W.h1 x ((l X').tens (r Y) ⊔ (l X).tens (r Y')) ((l X).tens (r Y)) (a + b) = 0 := by
  rw [W.h1_eq_zero_iff (h.isBundleQuotientAlong_tens s t), h.slopes s.1 s.2 s.3 t.1 t.2 t.3, Measure.conv, ae_map_iff (by fun_prop) measurableSet_Ici]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ((W₁.h1_eq_zero_iff s).1 e), Measure.quasiMeasurePreserving_snd.ae ((W₂.h1_eq_zero_iff t).1 e')]
    with _ _ _ using by linarith

theorem ht_sub : W.ht x ((l X).tens (r Y)) - W.ht x ((l X').tens (r Y) ⊔ (l X).tens (r Y')) =
    (rk Y - rk Y') * (W₁.ht (f₁ x) X - W₁.ht (f₁ x) X') + (rk X - rk X') * (W₂.ht (f₂ x) Y - W₂.ht (f₂ x) Y') := by
  have i := W.integrable_slopes (h.isBundleQuotientAlong_tens s t); have e := W.integral_slopes (h.isBundleQuotientAlong_tens s t)
  rw [h.slopes s.1 s.2 s.3 t.1 t.2 t.3] at i e
  simp only [integral_conv i, integral_add (integrable_const _) (W₂.integrable_slopes t), integral_const, smul_eq_mul] at e
  rw [integral_add ((W₁.integrable_slopes s).const_mul _) (integrable_const _), integral_const_mul, integral_const, W₁.integral_slopes s,
    W₂.integral_slopes t, W₁.slopes_univ s, W₂.slopes_univ t, smul_eq_mul] at e
  linarith

end

theorem ht_tens (s : W₁.Fin (f₁ x) X) (t : W₂.Fin (f₂ x) Y) : W.ht x ((l X).tens (r Y)) = rk Y * W₁.ht (f₁ x) X + rk X * W₂.ht (f₂ x) Y := by
  simpa using h.ht_sub (W₁.isBundleQuotientAlong_bot s) (W₂.isBundleQuotientAlong_bot t)

theorem subquotient_left (s : W₁.IsBundleQuotientAlong (f₁ x) X' X) : W.IsBundleQuotientAlong x (l X') (l X) := ⟨h.fin_left s.1, h.fin_left s.2, l.mono s.3⟩

theorem h0_left (s : W₁.IsBundleQuotientAlong (f₁ x) X' X) : W.h0 x (l X') (l X) = W₁.h0 (f₁ x) X' X := funext fun a => by
  have e (X : K.Sub ι) : X.tens (⊤ : K.Sub Unit) = X.reindex (Equiv.prodPUnit ι).symm := by ext; simp [Unique.forall_iff]
  have := h.h0_tens s (W₂.isBundleQuotientAlong_bot (Class.top (ι := Unit) _)) a
  have q := h.subquotient_left s
  rw [r.map_top, r.map_bot, e, e, tens_bot, sup_bot_eq, FlatSheaf.h0, PHom.map_reindex _ _ q.1, PHom.map_reindex _ _ q.2, (alike_reindex _ q.ev).h0_eq, one_mul] at this
  exact this.trans (by simp [W₂.h0_neutral, W₁.h0_eq_integral s])

theorem h1_left (s : W₁.IsBundleQuotientAlong (f₁ x) X' X) : W.h1 x (l X') (l X) = W₁.h1 (f₁ x) X' X := funext fun a => by
  simpa using (h.subquotient_left s).h1_eq_of_h0 (c := 1) (c' := 1) s (by simp [h.h0_left s]) (by simp) a

theorem slopes_left (s : W₁.IsBundleQuotientAlong (f₁ x) X' X) : W.slopes x (l X') (l X) = W₁.slopes (f₁ x) X' X :=
  W.slopes_eq (h.subquotient_left s) (W₁.integrable_slopes s) fun a => by rw [h.h0_left s, W₁.h0_eq_integral s]

theorem ht_left (f : W₁.Fin (f₁ x) X) : W.ht x (l X) = W₁.ht (f₁ x) X := by
  have s := W₁.isBundleQuotientAlong_bot f
  simpa using (h.subquotient_left s).ht_eq_of_h0 (c := 1) (c' := 1) s (fun _ => by rw [h.h0_left s]) (by simp)

theorem neutral_left (n : W₁.Neutral (f₁ x) X) : W.Neutral x (l X) := W.neutral_iff.2 ⟨h.fin_left n.1, (h.ht_left n.1).trans (W₁.ht_of_neutral n)⟩

end IsProduct
end GaussianFoundations.Points.Construction.FlatSheaf
