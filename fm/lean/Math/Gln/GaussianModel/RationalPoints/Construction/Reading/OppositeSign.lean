import Gln.GaussianModel.RationalPoints.Construction.Reading.EqualAxisSteps
import Gln.GaussianModel.RationalPoints.Construction.Reading.SubquotientDescent
import Gln.GaussianModel.RationalPoints.Construction.Reading.HeightLattice

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub MeasureTheory Galois Topology
open Filter hiding mem_bot mem_top mem_map mem_comap mem_sup map comap pi ker
open Zeros (Spectrum)
variable {Z : Flow} {S : Spectrum Z} {k : Type} [Field k] [Ground k] {ι κ σ τ E U X : Type} [Finite ι] [Finite κ] [Fintype σ] [Fintype τ] [Variety k X]
  [AddCommGroup E] [Module ℝ E] [ShiftRightModule S E] [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U] {K : Lin} [Ranked K] [Module k K.M] [Linear k K]
  [Uncountable k]

theorem le_of_small_steps {f : ℝ → ℝ} {a b δ : ℝ} (l : a ≤ b) (p : 0 < δ) (h : ∀ t s, a ≤ t → t ≤ s → s ≤ b → s - t ≤ δ → f s ≤ f t) : f b ≤ f a := by
  obtain ⟨n, big⟩ := Archimedean.arch (b - a) p
  induction n generalizing b with
  | zero => exact h a b le_rfl l le_rfl (by simp at big; linarith)
  | succ n ih =>
    have := nsmul_nonneg p.le n
    rw [succ_nsmul] at big
    exact (h (max a (b - δ)) b (by simp) (by grind) le_rfl (by grind)).trans (ih (by simp) (fun t s x y z => h t s x y (by grind)) (by grind))

namespace FlatSheafReading
variable {W : FlatSheaf k (Fin 2 → E) K} {y : FlatSheafReading σ W} {H : ℕ+} {i j : Fin 2} {a : σ → GaussianInt} {u : E} {x : Fin 2 → E} {G : ℝ → K.Sub Unit}
  {N N' N'' : K.Sub Unit} {b s t : ℝ}

variable (y) in
abbrev piece (H : ℕ+) (i : Fin 2) (a : σ → GaussianInt) (N N' : K.Sub Unit) : K.Sub (Fin 2) := y.point H i a pencil ⊓ N'.pow _ ⊔ N.pow _

namespace Invariant
variable (h : y.Invariant N) (h' : y.Invariant N') (l : N ≤ N')
include h h' l

theorem subquotient_point_inf : W.IsBundleQuotientAlong x (y.point H i a pencil ⊓ N.pow _) (y.point H i a pencil ⊓ N'.pow _) := ⟨h.fin_inf, h'.fin_inf, by gcongr⟩

theorem isSubbundlePair_piece_pow : W.IsBundleQuotientAlong x (y.piece H i a N N') (N'.pow _) :=
  ⟨Class.sup _ h'.fin_inf (Class.pow _ (h.fin x)), Class.pow _ (h'.fin x), sup_le inf_le_right (pow_mono l)⟩

theorem h0_piece (t) : W.h0 x (y.point H i a pencil ⊓ N.pow _) (y.point H i a pencil ⊓ N'.pow _) t = W.h0 x (N.pow _) (y.piece H i a N N') t :=
  (W.h0_eq_of_bijective (f := 1) (h.subquotient_point_inf h' l) ⟨Class.pow _ (h.fin x), (h.isSubbundlePair_piece_pow h' l).1, le_sup_right⟩ (by simp)
    (by rw [scalarComap_one, inf_assoc, inf_of_le_right (pow_mono (κ := Fin 2) l)])
    (by simp [h.ht_piece h' l, h.ht_pencil, h'.ht_pencil, W.ht_of_neutral (Class.pow _ (h.1 x))]) t).1

theorem h0_sub_h1 (t) : W.h0 x (y.piece H i a N N') (N'.pow _) t - W.h1 x (y.piece H i a N N') (N'.pow _) t =
    y.eta H a N' (x i) - y.eta H a N (x i) + t * (rk N' - rk N) := by
  rw [W.h0_sub_h1 (h.isSubbundlePair_piece_pow h' l), h.ht_piece h' l, h.rk_piece h' l, W.ht_of_neutral (Class.pow _ (h'.1 x))]; simp [two_mul]

theorem h0_exact (h'' : y.Invariant N'') (l' : N' ≤ N'') (t) :
    W.h0 x (y.piece H i a N N') (N'.pow _) t ≤ W.h0 x (y.piece H i a N N'') (N''.pow _) t ∧
      W.h0 x (y.piece H i a N N'') (N''.pow _) t ≤ W.h0 x (y.piece H i a N N') (N'.pow _) t + W.h0 x (y.piece H i a N' N'') (N''.pow _) t := by
  have p := h'.isSubbundlePair_piece_pow (x := x) (H := H) (i := i) (a := a) h'' l'
  have q : W.IsBundleQuotientAlong x (y.piece H i a N N'') _ := ⟨(h.isSubbundlePair_piece_pow h'' (l.trans l')).1, p.1, sup_le_sup_left (pow_mono l) _⟩
  rw [(W.h0_eq_of_bijective (f := 1) (h.isSubbundlePair_piece_pow h' l) q ?_ ?_ ?_ t).1]
  · exact ⟨W.h0_sub_le q p t, W.h0_subadd q p t⟩
  · rw [scalarMap_one, sup_left_comm, sup_of_le_left (pow_mono (κ := Fin 2) l)]
  · rw [scalarComap_one, inf_comm, piece, sup_comm, sup_inf_assoc_of_le _ (pow_mono l), inf_assoc, inf_of_le_right (pow_mono (κ := Fin 2) l'), sup_comm]
  · simp [h.ht_piece h' l, h'.ht_piece h'' l', h.ht_piece h'' (l.trans l'), W.ht_of_neutral (Class.pow _ (h'.1 x))]

end Invariant

namespace Peaks
variable (h : y.Peaks H a u G)
include h

theorem h0_low (n : y.Invariant N) (l : G t ≤ N) : W.h0 (Pi.single i u) (y.point H i a pencil ⊓ (G t).pow _) (y.point H i a pencil ⊓ N.pow _) t = 0 :=
  have q := (h.1 t).subquotient_point_inf n l
  ((W.h0_sub_le q ⟨q.2, y.fin_point, inf_le_left⟩ t).trans (h.2 i t).h0_eq.le).antisymm (W.h0_nonneg q t)

variable [FiniteDimensional ℝ E] (flat : W.IsFlat)
include flat

theorem thin {ψ} (bal : Balanced S ψ) (n) (p : 0 < t) (l : t ≤ s) (l' : t < b) :
    W.h1 (Pi.single j u) (y.piece H j a (G t) (G s)) ((G s).pow _) (-b) ≤
      (rk (G s) - rk (G t)) * (b * drift ψ + (b - t) * (selfPair S ψ + 1) + b * (s - t) / (b - t)) +
        (y.eta H a (G s) - y.eta H a (G t)).bil (errorVector ψ n u) u := by
  obtain e | lt := (h.mono l).eq_or_lt
  · simp [e, piece, W.h1_self (Class.pow _ ((h.1 s).fin _))]
  obtain ⟨Q, bot, top⟩ : ∃ Q : Subquot K Unit, Q.bot = G t ∧ Q.top = G s := ⟨{ bot := G t, top := G s, lt := lt }, rfl, rfl⟩
  have hb := bot ▸ h.1 t
  have ht := top ▸ h.1 s
  obtain ⟨W', w, flat⟩ := flat.subquot Q hb.1 ht.1
  obtain ⟨y', ind⟩ := exists_subquot w hb ht
  obtain ⟨i, d⟩ := exists_ne j
  have raise i : Q.raise (y'.point H i a pencil) = y.piece H i a Q.bot Q.top := by rw [ind.pencil, Q.raise_lax]
  have pen x i : W'.ht x (y'.point H i a pencil) = y'.eta H a ⊤ (x i) := by simpa using (Invariant.top (y := y')).ht_pencil
  have eta : y.eta H a (G s) - y.eta H a (G t) = Q.size • y'.eta H a ⊤ := Form.ext fun v => by
    rw [Form.smul_apply, ← pen (fun _ => v) 0, ← w.ht (hb.1 _) y'.fin_point, raise, hb.ht_piece ht Q.lt.le, bot, top]; rfl
  have low i : W'.h0 (Pi.single i u) ⊥ (y'.point H i a pencil) t = 0 := by
    have := w.h0 (x := Pi.single i u) (Class.bot _) (y'.fin_point (H := H) (i := i) (a := a) (A := pencil)) bot_le t
    rw [raise, Q.raise_bot, ← hb.h0_piece ht Q.lt.le, bot, top, h.h0_low (h.1 s) lt.le] at this
    exact (mul_eq_zero.1 this.symm).resolve_left Q.size_pos.ne'
  have size : rk (G s) - rk (G t) = Q.size := by rw [← bot, ← top]; rfl
  have := (y'.crossed d).thin bal (y'.near d bal H a u n) flat (s := s) p l' (low i) ?_ ?_
  · rw [size, eta, ← bot, ← top, ← raise, ← Q.raise_top, w.h1 (W'.isBundleQuotientAlong_top y'.fin_point)]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_add]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (this.trans (by linarith))) Q.size_pos.le
    refine W'.h1_le_of_surjective (f := scalarMatrixOf k fun z l => ∑ m, ![-(y'.point H i a).coords.c, 1] m • z (m, l))
      ⟨Class.right _ y'.fin_point, Class.sup _ (Class.left _ y'.fin_point) (Class.right _ y'.fin_point), le_sup_right⟩ (W'.isBundleQuotientAlong_top y'.fin_point)
      (scalarMap_le_iff_le_scalarComap.2 fun z m => ?_) (top_unique (le_sup_of_le_left fun z _ => ?_)) _
    · rw [mem_scalarComap, act_scalarMatrix_of_formula]; exact fun_sum_mem fun l _ => Lin.Sub.smul_mem _ (![-(y'.point H i a).coords.c, 1] l) (mem_right.1 m l)
    · have p := (y'.point H i a).coords.pencil
      exact mem_scalarMap.2 ⟨fun m => ![(y'.point H i a).coords.s, (y'.point H i a).coords.t] m.1 (z m.2), SetLike.le_def.1 le_sup_left (mem_left.2 fun l => p.mem (z l)),
        by simp only [act_scalarMatrix_of_formula, p.sum]⟩
  · have := W.le_h1 (W.isBundleQuotientAlong_bot (h.2 i s).fin) (h.2 i t).fin bot_le ((h.2 i t).mono (h.2 i s) l) s
    simp only [(h.2 i s).h1_eq, (h.1 _).ht_pencil, (h.1 _).rk_pencil, size, ← Form.sub_apply, eta, Form.smul_apply] at this
    rw [pen]; nlinarith [Q.size_pos]
  · obtain ⟨f, e⟩ := (y'.point H i a).coords.pencil.exists_image le_rfl (y'.point H j a pencil)
    obtain ⟨r, le⟩ := e _ le_rfl
    have q := W'.isBundleQuotientAlong_bot (Class.tens _ (y'.crossed (H := H) (a := a) (u := u) d).neutral_left.1 (y'.crossed (H := H) (a := a) d).fin_right)
    refine ((W'.h0_le_of_injective q (W'.isBundleQuotientAlong_bot y'.fin_point) (le.trans inf_le_left) (rk_eq_zero.1 ?_) t).trans (low j).le).antisymm (W'.h0_nonneg q t)
    exact add_eq_right.1 ((rk_kexact f _).trans r.symm)

variable [S.Growth]

theorem add_thin (f : ℝ → ℝ) {t₀ T η : ℝ} (p : 0 < t₀) (l : t₀ ≤ T) (q : 0 < η) (step : ∀ t s b, t₀ ≤ t → t ≤ s → s ≤ b → b ≤ T + η →
    f s - f t ≤ W.h1 (Pi.single j u) (y.piece H j a (G t) (G s)) ((G s).pow _) (-b)) : f T ≤ f t₀ := by
  suffices ∀ ε > 0, f T ≤ f t₀ + 3 * ε from le_of_forall_pos_le_add fun ε p => by linarith [this (ε / 3) (by positivity)]
  intro ε pos
  obtain ⟨ψ, n, bal, small⟩ := exists_error_le (y.eta H a (G T) - y.eta H a (G t₀)) (fun _ => sub_nonneg.2 ((h.1 _).eta_mono (h.1 _) (h.mono l))) u (T + η) pos
  have pick (C : ℝ) {η ε : ℝ} (q : 0 < η) (p : 0 < ε) : ∃ δ ∈ Set.Ioo 0 η, C * δ < ε :=
    (Eventually.and (Ioo_mem_nhdsGT q) ((continuous_const_mul C).continuousWithinAt.eventually_lt_const (by simpa))).exists
  obtain ⟨δ, ⟨d, d'⟩, e⟩ := pick (selfPair S ψ + 1) q pos
  obtain ⟨θ, ⟨o, o'⟩, e'⟩ := pick (T + η) d (mul_pos pos d)
  have dr := bal.drift_nonneg
  have := le_of_small_steps (f := fun t => f t - rk (G t) * ((T + η) * drift ψ + 2 * ε) - (y.eta H a (G t)).bil (errorVector ψ n u) u) l o fun t s x y z w => by
    have a := (step t s (t + δ) x y (by linarith) (by linarith)).trans (h.thin flat bal n (p.trans_le x) y (by linarith))
    have b : (t + δ) * (s - t) / δ ≤ ε := (div_le_iff₀ d).2 (le_trans (mul_le_mul (by linarith) w (by linarith) (by linarith)) e'.le)
    have c : (t + δ) * drift ψ + δ * (selfPair S ψ + 1) + (t + δ) * (s - t) / δ ≤ (T + η) * drift ψ + 2 * ε := by
      linarith [mul_le_mul_of_nonneg_right (by linarith : t + δ ≤ T + η) dr]
    simp only [add_sub_cancel_left, map_sub, LinearMap.sub_apply] at a
    linarith [mul_le_mul_of_nonneg_left c (sub_nonneg.2 (rk_mono (h.mono y)))]
  simp only [map_sub, LinearMap.sub_apply] at small
  have c : 0 ≤ (T + η) * drift ψ + 2 * ε := by have := p.trans_le l; positivity
  linarith [mul_nonneg (rk_nonneg (G t₀)) c, mul_le_of_le_one_left c (rk_le_one (G T))]

theorem h0_piece (l : t ≤ s) : W.h0 (Pi.single j u) (y.piece H j a (G t) (G s)) ((G s).pow _) (-s) = 0 := by
  have q {r} (l : t ≤ r) := (h.1 t).isSubbundlePair_piece_pow (x := Pi.single j u) (H := H) (i := j) (a := a) (h.1 r) (h.mono l)
  have c := W.continuous_h0 (q l)
  refine le_antisymm ?_ (W.h0_nonneg (q l) _)
  suffices ∀ η > 0, W.h0 (Pi.single j u) (y.piece H j a (G t) (G s)) ((G s).pow _) (-(s + 2 * η)) ≤ η by
    simpa using le_of_tendsto_of_tendsto (Continuous.continuousWithinAt (by fun_prop)) continuousWithinAt_id (eventually_nhdsWithin_of_forall (a := 0) (s := .Ioi 0) this)
  intro η p
  obtain z | z := lt_or_ge s 0
  · simp [h.bot z, h.bot (l.trans_lt z), piece, p.le]
  refine ((h.1 t).h0_exact (h.1 s) (h.mono l) (h.1 (s + η)) (h.mono (by linarith)) _).1.trans <|
    (h.add_thin (j := j) flat (fun r => W.h0 (Pi.single j u) (y.piece H j a (G t) (G r)) ((G r).pow _) (-(s + 2 * η))) (t₀ := max t η) (by positivity) (by grind) p
      fun r r' b x v w o => ?_).trans ?_
  · have e := (h.1 r).h0_sub_h1 (x := Pi.single j u) (H := H) (i := j) (a := a) (h.1 r') (h.mono v) (-b)
    have d := W.le_h1 (W.isBundleQuotientAlong_bot (h.2 j r').fin) (h.2 j r).fin bot_le ((h.2 j r).mono (h.2 j r') v) b
    simp only [W.h1_eq_zero (W.isBundleQuotientAlong_bot (h.2 j r').fin) (h.2 j r').h1_eq w, (h.1 _).ht_pencil, (h.1 _).rk_pencil] at d
    grw [((h.1 t).h0_exact (h.1 r) (h.mono (le_of_max_le_left x)) (h.1 r') (h.mono v) _).2, add_sub_cancel_left]
    exact (W.h0_mono ((h.1 r).isSubbundlePair_piece_pow (h.1 r') (h.mono v)) (by linarith : _ ≤ -b)).trans (by linarith)
  obtain m | m := le_total η t
  · simp [m, piece, W.h0_self (Class.pow _ ((h.1 t).fin _)), p.le]
  grw [max_eq_right m, W.h0_le_ht (q m), (h.1 t).ht_piece (h.1 η) (h.mono m), max_eq_right (by linarith), ← y.eta_nonneg (G := G t), Pi.single_eq_same, h.eta_le, rk_le_one]
  simp

theorem h1_quot (s) : W.h1 (Pi.single j u) (y.point H j a pencil ⊔ (G s).pow _) ⊤ (-s) = 0 := by
  have q r := W.isBundleQuotientAlong_top (Class.sup _ (y.fin_point (x := Pi.single j u) (H := H) (i := j) (a := a) (A := pencil)) (Class.pow _ ((h.1 r).fin _)))
  obtain z | z := le_or_gt s 0
  · exact W.h1_of_nonneg (q s) (Class.top _) (by simpa)
  have c : Continuous fun N : K.Sub Unit => s * (2 - 2 * rk N) := by fun_prop
  refine le_antisymm ((ge_of_tendsto ((c.tendsto _).comp h.top) ((eventually_ge_atTop s).mono fun T l => ?_)).trans (by simp)) (W.h1_nonneg (q s) _)
  have := h.add_thin (j := j) flat (fun r => -W.h1 (Pi.single j u) (y.point H j a pencil ⊔ (G r).pow _) ⊤ (-s)) z l one_pos fun r r' b x v w _ => by
    have p := (h.1 r).isSubbundlePair_piece_pow (x := Pi.single j u) (H := H) (i := j) (a := a) (h.1 r') (h.mono v)
    have := W.h1_sup_le p (y.fin_point (H := H) (i := j) (a := a) (A := pencil)) (-s)
    rw [sup_right_comm, sup_of_le_right (inf_le_left (a := y.point H j a pencil)), sup_comm ((G r').pow _)] at this
    linarith [W.h1_anti p (by linarith : -b ≤ -s), W.h1_subadd ⟨(q r).1, (q r').1, sup_le_sup_left (pow_mono (h.mono v)) _⟩ (q r') (-s)]
  have e := W.h0_sub_h1 (q T) (-s)
  have b := W.h0_le_ht (q T) (-s)
  have r := rk_mono (le_sup_right (a := y.point H j a pencil) (b := (G T).pow _))
  simp [z.le] at e b r ⊢; nlinarith

theorem isStep (i s) : W.IsStep (Pi.single i u) (y.point H i a pencil) s (G s) := by
  refine ⟨(h.2 i s).h1_eq, ?_, (h.2 i s).h0_eq, h.h1_quot flat s⟩
  simpa [h.bot (s := min s (-1)) (by simp), piece] using h.h0_piece (j := i) flat (min_le_left s (-1))

theorem scale : Scale y.Invariant (y.eta H a · u) G := by
  refine ⟨⟨.bot, .top, .inf, .sup⟩, Invariant.eta_modular, Invariant.eta_mono, h.1, h.mono, h.bot, h.right, h.top, fun {t s N} l n p q => ⟨?_, ?_⟩⟩
  · have r := (h.1 t).subquotient_point_inf (x := Pi.single 0 u) (H := H) (i := 0) (a := a) n p
    have := W.le_h0 r r.2 r.3 le_rfl t
    simp only [h.h0_low n p, (h.1 t).ht_pencil, n.ht_pencil, (h.1 t).rk_pencil, n.rk_pencil, Pi.single_eq_same] at this; linarith
  · have e := (h.1 t).h0_sub_h1 (x := Pi.single 0 u) (H := H) (i := 0) (a := a) n p (-s)
    rw [Pi.single_eq_same] at e
    linarith [((h.1 t).h0_exact n p (h.1 s) q _).1.trans (h.h0_piece (j := 0) flat l).le,
      W.h1_nonneg ((h.1 t).isSubbundlePair_piece_pow (x := Pi.single 0 u) (H := H) (i := 0) (a := a) n p) (-s)]

end Peaks
end FlatSheafReading
end GaussianFoundations.Points.Construction
