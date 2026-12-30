import Gln.GaussianModel.RationalPoints.Construction.FlatPieces.CentredSheaf.SheafFibres
import Gln.GaussianModel.RationalPoints.Construction.FlatPieces.GradedFlagDegree
import Gln.GaussianModel.RationalPoints.Construction.FlatPieces.GradedFlagDegree.HarderNarasimhanLattice
import Gln.GaussianModel.RationalPoints.Construction.GradedFibre.Main

noncomputable section
namespace GaussianFoundations.Points.Construction.GaussianMixingBounds.Tuned
open Finset Lin.Sub Recording Filter Fam SlopeInstability Plane
open GaussianFoundations.Flag hiding Chain
variable (k : Type) [Field k] [Ground k] [Uncountable k] [CharZero k] {L : Lin} [World L] [Module k L.M] [Scalars k L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z}
  [c.Spectral] [c.Equipped k] [c.spectrum.Growth] {C η : ℝ} {n N : ℕ} {b : WeightedConfiguration.Bond c.spectrum} {e : c.spectrum.N} (T : Tuned e b) (s : Setup b C n N)
  (ρ : Rec N s.h.R) (v : Bool × Fin s.h.R)

def along (σ : Side) : s.Graded k ρ → ℝ := (T.bare k s ρ).V.along (entry σ (Pi.single v 1) (Pi.single v 1))

theorem eventually_localDeg_eq_along {X} (h : (T.bare k s ρ).V.Fin X) :
    ∀ᶠ p in general _, s.localDeg (s.lines p) ρ v ((T.κ / √(#(kept ρ v))) • e) (s.fibreAt k ρ p X) = T.along k s ρ v .A X := by
  let x := flips ρ v • realVectorEmbedding e (Pi.single v 1)
  have E : T.along k s ρ v .A X = ((T.sheaf k s ρ).sheaf.data.deg X).1 x - rk X * (T.centre s ρ).1 (realVectorEmbedding e (Pi.single v 1)) := by
    rw [Form.apply_smul, flips_sq, one_mul]; exact (Form.apply_realVectorEmbedding ((T.bare k s ρ).V.deg X).1 _).symm
  filter_upwards [s.val_fibreAt k ρ X, s.fibre_lower k ρ, (s.fibres k ρ).rk_eq X, Vars.deg_general (h.1 x).fin,
    Vars.deg_general ((T.sheaf k s ρ).fin_lo.1 x).fin] with p a l r d₁ d₂
  rw [E, FamSheaf.deg_fst_eq_famDeg_probe_sub h, ← d₁, ← d₂, Setup.localDeg, a, r, ← l, ← T.probe_smul_pi_single_eq, centre_fst_apply_eq_neg_sum, Fintype.sum_eq_single v fun w m => by simp [m]]
  simp only [realVectorEmbedding_apply, Pi.single_eq_same, _root_.one_smul, coef, _root_.norm_smul, mul_pow, flips_sq, Real.norm_eq_abs, sq_abs, x]; ring

theorem along_vector {X} (h : (T.bare k s ρ).V.Fin X) :
    T.along k s ρ v .M X = Fam.deg (Pi.single v 1) X.1 - Fam.deg (Pi.single v 1) ((s.layout k).lower ρ) - rk X * (2 * lineSign ρ v) := by
  rw [along, ← cast_single, ← ev_dir]
  exact congrArg₂ (· - rk X * ·) (FamSheaf.deg_vector h _) ((T.centre_vector s ρ _).trans (by simp [Pi.single_apply]))

theorem along_top (pos : 0 < n) (σ) : T.along k s ρ v σ ⊤ = 0 := by
  rw [along, ← DegreeData.mean_linear _ (T.bare k s ρ).split, Member.mean_split]
  exact sum_eq_zero fun a _ => by rw [((T.realises k s ρ).mild pos).diag, mul_zero]

theorem loss_vector (pos : 0 < n) (hη : 0 ≤ η) (rec : ∀ᶠ p in general (s.Pt k), (s.fibre (s.lines p)).Recorded η) :
    -(4 * η * √s.h.R * Nat.card s.ι) ≤ ∑ ρ, ∑ v, flagDeg (T.along k s ρ v .M) (s.F₁ k ρ) := by
  have h := T.realises k s
  obtain ⟨p, rec, B, g⟩ := (rec.and <| (s.binomial k).and <| eventually_all.2 fun ρ =>
    (h ρ).rk_top.and <| (h ρ).fibre_F₁.and (eventually_steps (h ρ).finite (h ρ).fibres.rk_eq)).exists
  have zero v : ∑ ρ, rk (⊤ : s.Graded k ρ) * lineSign ρ v = 0 := by
    simpa only [(g _).1, mul_zero] using Setup.sum_rk_top (x := 0) fun π => (B.sum_sign π v).trans (mul_zero _).symm
  have key v : 0 ≤ ∑ ρ, (flagDeg (T.along k s ρ v .M) (s.F₁ k ρ) + 2 * lineSign ρ v * (s.F₁ k ρ).mean) := by
    refine Integrates.zero.le (.sum univ fun ρ => (hasDeg_of_finite (d := T.along k s ρ v .M) (h ρ).finite (DegreeData.along_bot ..)).integrates.add
      ((s.F₁ k ρ).integrates_mean.mul _)) fun u => ?_
    have := Super.grade (C := fun X : (Fam (s.Pt k) L).Sub s.ι => Fam.Fin (Pi.single v 1) X) ⟨isLat_class _, Fam.deg_bot, Fam.deg_super⟩
      (s.layout_fin k _).upper (s.sup_upper k) (fin_const ((s.h.F u).pow s.ι))
    rw [Fam.deg_const, Fam.deg_top, sub_self] at this
    have z := congrArg ((if u ≤ 0 then 0 else 2) * ·) (zero v)
    simp only [mul_sum, mul_zero] at z
    refine (add_nonneg this z.ge).trans_eq (sum_add_distrib.symm.trans (sum_congr rfl fun ρ _ => ?_))
    have t := T.along_vector k s ρ v (T.bare k s ρ).V.isLat.top
    rw [T.along_top k s ρ v pos, Between.val_top] at t
    rw [T.along_top k s ρ v pos, T.along_vector k s ρ v ((h ρ).mem u), s.val_F₁ k, Layout.grade, Layout.below]
    split <;> linarith
  have m ρ : ((s.fibre (s.lines p)).F₁ ρ).mean = (s.F₁ k ρ).mean := by
    rw [mean, law_eq _ (μ := (s.F₁ k ρ).law) fun t => by rw [(g ρ).2.1, (g ρ).2.2, law_Ici]]; rfl
  have le := rec.pair_le (G := fun ρ => .const (∑ v, lineSign ρ v)) (μ := 0) (fun ρ t => by
    rw [const_apply]; split
    · exact Fibre.free_sup _ _ fun _ _ => Fibre.on_word ..
    · rw [Between.val_bot, inf_eq_left.2 (Layout.lower_le_upper ..)]; exact Fibre.free_sup _ _ fun _ _ => Fibre.on_rest ..) fun π => by
    simp only [meanOn_const, Fibre.rk_summands, mul_comm (∑ _, _), mul_sum]; rw [sum_comm]; simp only [B.sum_sign, sum_const_zero, mul_zero]
  simp only [neg_zero, Flag.shift_zero, ← pair_self, pair_const_right, m, mean_const, mul_left_comm (∑ _, _) (rk _), ← sq] at le
  grw [B.sum_sign_sq, show Nat.card s.ι * (Nat.card s.ι * (4 * s.h.R : ℝ)) = (2 * Nat.card s.ι) ^ 2 * s.h.R by ring, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by positivity)] at le
  have := sum_nonneg (s := univ) fun v _ => key v
  rw [sum_comm] at this
  simp only [sum_add_distrib, mul_assoc, ← mul_sum, ← sum_mul] at this
  linarith

variable (N) in
theorem loss : ∃ K : ℝ, ∀ {C η : ℝ} {n : ℕ} (s : Setup b C n N), 0 < n → 0 ≤ η → (∀ᶠ p in general (s.Pt k), (s.fibre (s.lines p)).Recorded η) →
    -(K * η * √s.h.R * Nat.card s.ι) ≤ ∑ ρ, ∑ σ, ∑ v, flagDeg (T.along k s ρ v σ) (s.F₁ k ρ) := by
  obtain ⟨K, h⟩ := GaussianMixingBounds.loss b fun A : Finset (Fin N) => (T.κ / √(#A)) • e
  refine ⟨K + 4, fun s pos hη rec => ?_⟩
  obtain ⟨p, r, g⟩ := (rec.and <| eventually_all.2 fun ρ => (s.fibreAt_F₁ k ρ).and <| eventually_all.2 fun v =>
    eventually_steps (s.isFinite_F₁ k ρ) fun X => eventually_imp_distrib_left.2 (T.eventually_localDeg_eq_along k s ρ v (X := X))).exists
  have q ρ v : flagDeg (s.localDeg (s.lines p) ρ v ((T.κ / √(#(kept ρ v))) • e)) ((s.fibre (s.lines p)).F₁ ρ) = flagDeg (T.along k s ρ v .A) (s.F₁ k ρ) := by
    have a t := (g ρ).1 t ▸ (g ρ).2 v t ((T.realises k s ρ).mem t)
    have z := a 0
    rw [(lawSupportedIn_Icc_iff.1 (s.levels_F₁ k ρ)).1, (lawSupportedIn_Icc_iff.1 (show ((s.fibre (s.lines p)).F₁ ρ).LawSupportedIn _ from (s.h.levels.map _).map _)).1] at z
    simp only [flagDeg, a, z]
  have := h s _ hη r
  simp only [q, sum_side, sum_add_distrib] at this ⊢
  linarith [T.loss_vector k s pos hη rec]

end GaussianFoundations.Points.Construction.GaussianMixingBounds.Tuned
