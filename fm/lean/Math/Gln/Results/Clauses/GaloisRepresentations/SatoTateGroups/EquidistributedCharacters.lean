import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.FirstPart
import Gln.Reciprocity.FontaineMazur.SatoTate.Mean

set_option autoImplicit false

noncomputable section

open NumberField MeasureTheory Filter Topology Function
open FontaineMazurTheory.SatoTate (IsEquidistributed HasNaturalMean)
open GeneralLinearForms.Unique (Cpt tr IsUnitaryRepCharacter IrrOn SameFrobeniusEigenvalues Alike Gives Cheb t_char)
open scoped ComplexConjugate

namespace MainClauses.ArithmeticGeometry.Name
open Lift (U)

namespace Alike

variable {F : Type} [Field F] [NumberField F] {G G' : Cpt} {x : RamanujanSelberg.Pl F → G} {x' : RamanujanSelberg.Pl F → G'}

theorem cheb (h : IsEquidistributed x) : Cheb (InConjClassAt x) := by
  refine ⟨.of_forall fun v => ⟨x v, IsConj.refl _⟩, fun O open' ⟨g₀, h₀⟩ none => ?_⟩
  let _ := borel G
  have : BorelSpace G := ⟨rfl⟩
  obtain ⟨μ, haar, prob, h⟩ := h
  obtain ⟨φ, zero, one, mem⟩ := exists_continuous_zero_one_of_isClosed open'.isClosed_compl (isClosed_singleton (x := g₀))
    (Set.disjoint_singleton_right.2 fun a => a h₀)
  have c (k : G) : Continuous fun g : G => φ (g⁻¹ * k * g) := φ.continuous.comp (by fun_prop)
  let f : G → ℝ := fun k => ∫ g, φ (g⁻¹ * k * g) ∂μ
  have hf : Continuous f := continuous_of_dominated (bound := fun _ => 1) (fun k => (c k).aestronglyMeasurable)
    (fun k => .of_forall fun g => (Real.norm_of_nonneg (mem _).1).trans_le (mem _).2) (integrable_const _)
    (.of_forall fun g => φ.continuous.comp (by fun_prop))
  have cl (a k : G) : f (a * k * a⁻¹) = f k := by
    refine Eq.trans ?_ (integral_mul_left_eq_self (μ := μ) (fun g : G => φ (g⁻¹ * k * g)) a⁻¹)
    refine congrArg (integral μ) (funext fun g => congrArg φ ?_)
    group
  have pos₀ : 0 < f g₀ := (c g₀).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) (.of_compactSpace _) (fun g => (mem _).1)
    (by rw [inv_one, one_mul, mul_one, one (Set.mem_singleton g₀)]; exact one_ne_zero)
  have pos : 0 < ∫ k, f k ∂μ := hf.integral_pos_of_hasCompactSupport_nonneg_nonzero (.of_compactSpace _)
    (fun k => integral_nonneg fun g => (mem _).1) pos₀.ne'
  have m := h (fun k => (f k : ℂ)) (Complex.continuous_ofReal.comp hf) fun a k => congrArg _ (cl a k)
  have m₀ := h (fun _ => 0) continuous_const fun _ _ => rfl
  have e := tendsto_nhds_unique (m.congr (none.mono fun v hv => show (f (x v) : ℂ) = 0 by
    have z (g : G) : φ (g⁻¹ * x v * g) = 0 := zero fun a => hv ⟨_, a, isConj_iff.2 ⟨g⁻¹, by rw [inv_inv]⟩⟩
    simp only [f, z, integral_zero, Complex.ofReal_zero])) m₀
  rw [integral_complex_ofReal, integral_zero, Complex.ofReal_eq_zero] at e
  exact pos.ne' e

theorem continuous_tr {d : ℕ} (t : G →ₜ* U d) : Continuous (tr t) :=
  have : ContinuousAdd ℂ := (SeminormedAddCommGroup.toIsTopologicalAddGroup (E := ℂ)).toContinuousAdd
  (continuous_subtype_val.comp (map_continuous t)).matrix_trace

theorem tr_conj {d : ℕ} (t : G →ₜ* U d) (g k : G) : tr t (g * k * g⁻¹) = tr t k := by
  have e (a b : G) : tr t (a * b) = tr t (b * a) := by
    have m (a b : G) : (t (a * b)).val = (t a).val * (t b).val := congrArg Subtype.val (map_mul t a b)
    exact (congrArg _ (m a b)).trans ((Matrix.trace_mul_comm _ _).trans (congrArg _ (m b a)).symm)
  rw [e, ← mul_assoc, inv_mul_cancel, one_mul]

theorem irr (norm : St_norm) (h : IsEquidistributed x) (h' : IsEquidistributed x') {d : ℕ} {t : G →ₜ* U d} {t' : G' →ₜ* U d}
    (tw : SameFrobeniusEigenvalues (InConjClassAt x) (InConjClassAt x') (tr t) (tr t')) (i : IrrOn Set.univ t') : IrrOn Set.univ t := by
  let _ := borel G
  have : BorelSpace G := ⟨rfl⟩
  let _ := borel G'
  have : BorelSpace G' := ⟨rfl⟩
  obtain ⟨μ, haar, prob, h⟩ := h
  obtain ⟨μ', haar', prob', h'⟩ := h'
  have : ContinuousMul ℂ := NonUnitalSeminormedRing.toContinuousMul (α := ℂ)
  have m := h (fun g => tr t g * conj (tr t g)) ((continuous_tr t).mul (Complex.continuous_conj.comp (continuous_tr t))) fun g k => by rw [tr_conj]
  have m' := h' (fun g => tr t' g * conj (tr t' g)) ((continuous_tr t').mul (Complex.continuous_conj.comp (continuous_tr t'))) fun g k => by rw [tr_conj]
  refine (norm G d t μ).2 (Eq.trans (tendsto_nhds_unique (m.congr (Eventually.mono tw fun v hv => ?_)) m') ((norm G' d t' μ').1 i))
  have e := hv _ _ (IsConj.refl _) (IsConj.refl _) 1
  rw [pow_one, pow_one] at e
  exact congrArg (fun z : ℂ => z * conj z) e

theorem gives (tensor : St_tensor) (h : IsEquidistributed x) {n : ℕ} {j : G →ₜ* U n} (inj : Injective j)
    (split : ∀ a b : ℕ, ∃ (s : ℕ) (e : Fin s → ℕ) (t : ∀ i, G →ₜ* U (e i)) (t' : ∀ i, G' →ₜ* U (e i)),
      (∀ i, IrrOn Set.univ (t i) ∧ SameFrobeniusEigenvalues (InConjClassAt x) (InConjClassAt x') (tr (t i)) (tr (t' i))) ∧ ∀ g, ∑ i, tr (t i) g = tr j g ^ a * conj (tr j g) ^ b) :
    Gives (InConjClassAt x) (InConjClassAt x') := by
  refine ⟨cheb h, fun f hf => ?_⟩
  replace hf := ((t_char G).1 f).1 hf
  induction hf using AddSubmonoid.closure_induction with
  | mem f hf =>
    obtain ⟨d, r, hr, rfl⟩ := hf
    obtain ⟨a, b, occurs⟩ := tensor G n d j r inj hr
    obtain ⟨s, e, t, t', ht, sum⟩ := split a b
    obtain ⟨i, hi⟩ := occurs s e t (fun i => (ht i).1) sum
    exact ⟨tr (t' i), ⟨_, _, rfl⟩, hi ▸ (ht i).2⟩
  | zero => exact ⟨0, ((t_char G').1 _).2 (zero_mem _), Eventually.of_forall fun _ _ _ _ _ _ => rfl⟩
  | add f g _ _ hf hg =>
    obtain ⟨f', cf, tf⟩ := hf
    obtain ⟨g', cg, tg⟩ := hg
    exact ⟨f' + g', ((t_char G').1 _).2 (add_mem (((t_char G').1 _).1 cf) (((t_char G').1 _).1 cg)),
      (Eventually.and tf tg).mono fun v p u u' a a' k => congrArg₂ (· + ·) (p.1 u u' a a' k) (p.2 u u' a a' k)⟩

end Alike

theorem s_alike (tw : St_tw) (norm : St_norm) (tensor : St_tensor) : St_alike := by
  intro F _ _ G G' n j j' x x' inj inj' h h' split
  refine ⟨Alike.gives tensor h inj fun a b => ?_, Alike.gives tensor h' inj' fun a b => ?_⟩
  · obtain ⟨s, e, t, t', ht, sum, -⟩ := split a b
    have twin (i) := tw _ G G' _ (t i) (t' i) x x' (ht i).2
    exact ⟨s, e, t, t', fun i => ⟨Alike.irr norm h h' (twin i) (ht i).1, twin i⟩, sum⟩
  · obtain ⟨s, e, t, t', ht, -, sum⟩ := split a b
    exact ⟨s, e, t', t, fun i => ⟨(ht i).1, tw _ G' G _ (t' i) (t i) x' x (Eventually.mono (ht i).2 fun _ => Eq.symm)⟩, sum⟩

end MainClauses.ArithmeticGeometry.Name
