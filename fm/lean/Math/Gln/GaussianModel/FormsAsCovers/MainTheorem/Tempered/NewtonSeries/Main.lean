import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.NewtonSeries.RightDerivatives
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.ExponentBound.Defs

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Series

open Infinity NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change
open FormsAsCovers.Infinity.True.ResonantSeries
open Capelli (Mat Weights IsOrbit Takes HasCharacter leftDer envelope)
open Newton (invertibles times wirtingerDeriv tw)
open Tail (shiftW commute_apply)
open scoped Classical MatrixGroups ContDiff

variable {n k N : ℕ} {K : ℕ} {b : Mat n → ℂ} {σ : ℝ} {D : Module.End ℂ (Weights n)}

def convEnd (h : IsKernel K b) : Module.End ℂ (Weights n) where
  toFun := h.conv
  map_add' f f' := Weights.ext fun g m => by simp only [h.conv_apply m, Weights.add_apply, mul_add]; exact integral_add (h.integrable_times m f) (h.integrable_times m f')
  map_smul' c f := Weights.ext fun g m => by simp [h.conv_apply m, mul_left_comm _ c, integral_const_mul]

theorem exists_convs (L : List {b : Mat n → ℂ // IsKernel K b}) : ∃ T : Module.End ℂ (Weights n), (∀ D ∈ envelope n, Commute T D) ∧ ∀ f, convs L f = T f := by
  induction L with
  | nil => exact ⟨1, by simp, fun _ => rfl⟩
  | cons b L h =>
    obtain ⟨T, c, e⟩ := h
    exact ⟨convEnd b.2 * T, fun D m => (commute_envelope (fun e i j => LinearMap.ext fun f => (b.2.left_conv f e i j).symm) m).mul_left (c D m), fun f => congrArg b.2.conv (e f)⟩

def moved (n K : ℕ) : Submodule ℂ (Weights n × invertibles n → Mat n → ℂ) where
  carrier := {H | ∃ b, IsKernel K b ∧ ∀ i, Integrable (H i) ∧ ∫ h, H i h = ∫ h, b h * i.1 (times i.2 h)}
  zero_mem' := ⟨0, ⟨contDiff_const, .zero, by simp⟩, by simp⟩
  add_mem' := fun ⟨a, k, p⟩ ⟨b, l, q⟩ => ⟨a + b, ⟨k.1.add l.1, k.2.add l.2, (tsupport_add a b).trans (Set.union_subset k.3 l.3)⟩, fun i => ⟨(p i).1.add (q i).1, by
    simp only [Pi.add_apply, add_mul]; rw [integral_add (p i).1 (q i).1, integral_add (k.integrable_times i.2.2 _) (l.integrable_times i.2.2 _), (p i).2, (q i).2]⟩⟩
  smul_mem' := fun c _ ⟨_, k, p⟩ => ⟨_, k.mul fun _ _ => contDiffAt_const (c := c), fun i => ⟨(p i).1.smul c, by simp [mul_comm _ c, mul_assoc, integral_const_mul, (p i).2]⟩⟩

theorem fderiv_moved (k : IsKernel (K + 1 : ℕ) b) (v) : (fun i h => b h * fderiv ℝ i.1 (times i.2 h) (times i.2 v)) ∈ moved n K := by
  have l : IsKernel K (fderiv ℝ b · v) :=
    ⟨(k.smooth.fderiv_right (by simp)).clm_apply contDiff_const, k.compact.fderiv_apply ℝ v, (tsupport_fderiv_apply_subset ℝ v).trans k.inside⟩
  refine ⟨_, l.mul fun _ _ => contDiffAt_const (c := -1), fun ⟨f, g, m⟩ => ?_⟩
  have sm (h s) : ContDiffAt ℝ ∞ (fun h => f (times g h)) h := (smooth_times f m s).comp (f := fun h => (g, h)) h (by fun_prop)
  have i : Integrable fun h => b h * fderiv ℝ (fun h => f (times g h)) h v :=
    k.integrable (E := ℂ) fun h s => ((sm h s).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const
  simp only [← k.congr fun h s => (fderiv_times f m s v).2, mul_neg, mul_one, neg_mul, integral_neg]
  exact ⟨i, integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (l.integrable_times m f) i (k.integrable_times m f) (fun h _ => k.smooth.differentiable (by simp) h)
    fun h s => (sm h (k.inside s)).differentiableAt (by simp)⟩

theorem exists_right (k : IsKernel (K + 1 : ℕ) b) (e p q) : ∃ (c : Mat n → ℂ) (l : IsKernel K c), ∀ f, rightF e p q (k.conv f) = l.conv f := by
  obtain ⟨X, eX⟩ : ∃ X : Mat n, ∀ f, rightF e p q f = rightDerivAlong e X f := ⟨single q p - if p = q then (n : ℂ)⁻¹ • one else 0, fun f => by
    by_cases z : p = q <;> simp [rightF, Capelli.traceless, Capelli.less_apply, z, rightDerivAlong, single, one, apply_ite (tw e), sub_smul, ite_and, Finset.smul_sum, rightEnd]⟩
  have ker (a : Fin n × Fin n) := fderiv_moved (k.mul fun h _ => (smooth_entry (X := times X) (g := h) (by fun_prop) e a.1 a.2).of_le (mod_cast le_top))
  obtain ⟨c, l, eq⟩ := (moved n K).sum_mem (t := .univ) fun a _ =>
    Submodule.smul_mem _ (2⁻¹ : ℂ) (sub_mem (ker a (single a.1 a.2)) (Submodule.smul_mem _ (tw e .I) (ker a (Complex.I • single a.1 a.2))))
  refine ⟨c, l, fun f => Weights.ext fun g m => ?_⟩
  rw [eX, rightDeriv_apply_eq_wirt m, k.wirt_conv_eq_integral m, l.conv_apply m]
  refine Eq.trans (congrArg _ (funext fun h => ?_)) (eq (f, ⟨g, m⟩)).2
  have split (Y : Mat n) : times g Y = ∑ a : Fin n × Fin n, Y a.1 a.2 • times g (single a.1 a.2) := by ext; simp [times, single, ite_and, Fintype.sum_prod_type, mul_comm]
  have turn (Y : Mat n) : times g (Complex.I • Y) = Complex.I • times g Y := Matrix.mul_smul (.of g) _ (.of Y)
  rw [times_assoc, split (times X h)]
  simp only [Newton.wirtinger_sum_right, Newton.wirtinger_smul_right, Finset.mul_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun a _ => by simp only [wirtingerDeriv, turn, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

theorem exists_rights (L : List _) (k : IsKernel (K + L.length : ℕ) b) : ∃ (c : Mat n → ℂ) (l : IsKernel K c), ∀ f, rights L (k.conv f) = l.conv f := by
  induction L generalizing K with
  | nil => exact ⟨b, k, fun _ => rfl⟩
  | cons q L h =>
    obtain ⟨_, l, e⟩ := h (K := K + 1) (by rwa [add_right_comm])
    obtain ⟨_, l, h⟩ := exists_right l q.1 q.2.1 q.2.2
    exact ⟨_, l, fun f => (congrArg (rightF q.1 q.2.1 q.2.2) (e f)).trans (h f)⟩

theorem exists_special (k) (o : 0 ≤ σ) (M) : ∃ C, ∀ g ∈ boundedDeterminantSet (k + 2) M, ∃ z ≠ (0 : ℂ), ∃ γ : SL(k + 2, ℂ), (z * γ · ·) = g ∧ harish σ (γ · ·) ≤ C * harish σ g := by
  obtain ⟨N, -, C, le⟩ := harish_moderate (n := k + 2) o
  refine ⟨|C| * (1 + max 1 M + M) ^ N, fun g ⟨m, a, b⟩ => ?_⟩
  replace m : (Matrix.of g).det ≠ 0 := m
  obtain ⟨z, e⟩ := IsAlgClosed.exists_pow_nat_eq (n := k + 2) (Matrix.of g).det⁻¹ (by omega)
  have ne : z ≠ 0 := ne_zero_pow (by omega) (e.trans_ne (inv_ne_zero m))
  obtain ⟨h, eq⟩ : ∃ h : Mat (k + 2), Matrix.of h = z • 1 := ⟨_, rfl⟩
  have det : (Matrix.of h).det = (Matrix.of g).det⁻¹ := by simp [eq, e]
  have small : ‖h‖ ≤ max 1 M := by
    have : ‖z‖ ≤ max 1 M := le_max_iff.2 ((le_total _ _).imp_right fun l => (le_self_pow₀ (n := k + 2) l (by omega)).trans (by rwa [← norm_pow, e, norm_inv]))
    simp only [pi_norm_le_iff_of_nonempty]; intro i j; rw [← Matrix.of_apply h, eq]; by_cases h : i = j <;> simp [h, this]
  have product : Matrix.of (times h g) = z • .of g := (congrArg (· * Matrix.of g) eq).trans (by simp)
  refine ⟨z⁻¹, inv_ne_zero ne, ⟨.of (times h g), by rw [product, Matrix.det_smul]; simp [e, m]⟩,
    funext₂ fun i j => (inv_mul_eq_iff_eq_mul₀ ne).2 (congrFun₂ product i j), (le h (det.trans_ne (inv_ne_zero m)) g m).trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ harish_nonneg
  rw [det, norm_inv, inv_inv]; gcongr; exact le_abs_self C

variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {ι : GL (Fin (k + 2)) ℂ ≃ₜ* GL (Fin (k + 2)) (mixedEmbedding.mixedSpace E)}
  (e : ∀ w g a b, (ι g a b).2 w = g a b) (ne : N ≠ 0) {φ : GA (k + 2) E → ℂ} (h : IsBelow ι σ φ) (cusp : IsCuspFormOfLevel N φ)

def scaled (ι : GL (Fin n) ℂ ≃ₜ* GL (Fin n) (mixedEmbedding.mixedSpace E)) (x : GA n E) (a : ℕ) (γ : SL(n, ℂ)) : Module.End ℂ (Weights n) :=
  (((Newton.heightOn ι x (γ · ·))⁻¹ ^ a : ℝ) : ℂ)⁻¹ • Capelli.translate 1 γ.toGL

omit [IsTotallyComplex E] in
theorem levelled_op {F} (all : Orbits ι F) (ne : N ≠ 0) (l : IsCuspFormOfLevel N (F · one)) {D} (m : D ∈ envelope (k + 2)) : IsCuspFormOfLevel N fun x => D (F x) one := by
  induction m using Algebra.adjoin_induction generalizing F with
  | mem _ m => obtain ⟨e, a, b, rfl⟩ := m; exact all.levelled l ne e a b
  | algebraMap c => exact ⟨l.1.const_mul c, fun k m y => congrArg (c * ·) (l.2 k m y)⟩
  | add _ _ _ _ a b => exact ⟨(a all l).1.add (b all l).1, fun k m y => congrArg₂ (· + ·) ((a all l).2 k m y) ((b all l).2 k m y)⟩
  | mul _ _ _ m a b => exact a (all.op m) (b all l)

include e ne h cusp

theorem exists_below (o : 0 ≤ σ) {F} (orbit : ∀ x, IsOrbit ι φ x (F x)) (all : Orbits ι F) (x a) : ∃ K r : ℕ, ∀ L : List {b : Mat (k + 2) → ℂ // IsKernel K b},
    L.length = r + 1 → ∀ D ∈ envelope _, Below (harish σ) fun γ => convs L (scaled ι x a γ (D (F x))) := by
  obtain ⟨K, bound⟩ := h
  obtain ⟨r, decay⟩ := exists_iteratedConvolution (K := (K + 1 : ℕ)) e (by omega) ne (by simp) (-a)
  refine ⟨K + 1, r, fun L len D mem M => ?_⟩
  have level : IsCuspFormOfLevel N fun x => D (F x) one := levelled_op all ne (by simpa [orbit_one (orbit _)]) mem
  obtain ⟨b, L, rfl, rest⟩ := List.length_eq_succ_iff.1 len
  obtain ⟨⟨A, bound⟩, ⟨B, special⟩, C, pC, decay⟩ := And.intro (bound D mem _ (fun x => ⟨_, orbit x, (all.op mem).orbit x⟩) _ (b.2.mono (by simp)))
    (And.intro (exists_special k o M) (decay L rest))
  refine ⟨C * (|A| * |B|) * Real.exp |detPos x|, by positivity, fun γ g m => ?_⟩
  have unit : (γ · ·) ∈ invertibles _ := γ.2.trans_ne one_ne_zero
  obtain ⟨⟨z, nz, δ, same, le⟩, v, vec, eq⟩ := And.intro (special g m) (exists_vector (ι := ι) (level.translate ι g) b.2)
  replace bound := (bound v vec z nz δ).trans (mul_le_mul (le_abs_self A) (le.trans (mul_le_mul_of_nonneg_right (le_abs_self B) harish_nonneg)) harish_nonneg (abs_nonneg _))
  rw [same] at bound
  replace decay := decay ((norm_nonneg _).trans bound) ((level.translate ι _).smear ι b.2) (eq.trans_le (ENNReal.ofReal_le_ofReal bound)) (x * (lift ι (γ · ·))⁻¹)
  have height : Newton.heightOn ι x (γ · ·) = Grand.Cusp.height (x * (lift ι (γ · ·))⁻¹) := by simp [Newton.heightOn, lift, toGL, unit]
  have flat : detPos (x * (lift ι (γ · ·))⁻¹) = detPos x := by
    simpa [detPos_lift e γ] using (detPos_mul (x * (lift ι (γ · ·))⁻¹) (lift ι (γ · ·))).symm
  have := Grand.Cusp.height_pos (x * (lift ι (γ · ·))⁻¹)
  have start (g) (m : g ∈ invertibles _) : Capelli.translate 1 γ.toGL (D (F x)) g = D (F (x * (lift ι (γ · ·))⁻¹ * (lift ι g)⁻¹)) one := by
    rw [← shiftW_eq, shiftW_apply m, orbit_apply ((all.op mem).orbit x) (times_mem m unit), lift_times ι m unit, mul_inv_rev, mul_assoc]
  dsimp only
  rw [convs_apply (ι := ι) (f := scaled ι x a γ (D (F x))) level (fun g m => (Weights.smul_apply ..).trans (congrArg _ (start g m))) _ _ m.1]
  refine (norm_mul_le_of_le le_rfl decay).trans_eq ?_
  rw [True.ResonantSeries.gauge, flat, height, norm_inv, Complex.norm_of_nonneg (by positivity), Real.rpow_neg this.le, Real.rpow_natCast, inv_pow]; field_simp

theorem isTempered {μ} (projects : Projects σ μ) (m : σ ∈ Set.Ico 0 4⁻¹) (character : ∀ x, ∃ f, IsOrbit ι φ x f ∧ HasCharacter μ f)
    (smooth : ∀ D ∈ envelope _, ∃ ψ, Takes ι D φ ψ ∧ Grand.Cusp.Decays ψ) : True.IsTempered ι φ := by
  choose F orbit character using character
  have all : Orbits ι F := fun D m => (smooth D m).imp fun _ h => ⟨fun x => let ⟨_, a, b⟩ := h.1 x; orbit_unique a (orbit x) ▸ b, by simpa using h.2 0⟩
  obtain ⟨u, half, J, works⟩ := exists_works projects m
  refine ⟨u, half, fun x _ => ⟨_, orbit x, fun a q => ?_⟩⟩
  suffices mem : (scaled ι x a · (F x)) ∈ served J _ σ u μ by
    obtain ⟨p, costs⟩ := mem 1 (one_mem _)
    refine (works (q + p)).imp fun π w => ?_
    rintro _ ⟨A, o, g, rfl⟩ L l z
    simpa only [scaled, Module.End.one_apply, LinearMap.smul_apply, ← shiftW_eq, map_smul, Tail.W_shift, commute_apply ((π.fine _).right _),
      commute_apply (Capelli.right_extend ..), commute_apply (Newton.right_ops _ o)] using costs q π w A o g L l z
  obtain ⟨K, r, below⟩ := exists_below e ne h cusp m.1 orbit all x a
  suffices ∀ L : List {b : Mat _ → ℂ // IsKernel K b}, L.length = r → (fun γ => convs L (scaled ι x a γ (F x))) ∈ served J _ σ u μ by
    clear below
    induction r with
    | zero => exact this [] rfl
    | succ j ih => exact ih fun L eq => ConvolutionsMem.mem served_stable fun k => this (⟨_, k⟩ :: L) (congrArg (· + 1) eq)
  have comm {K : ℕ} (L : List {b : Mat _ → ℂ // IsKernel K b}) (γ) :
      ∃ T : Module.End ℂ (Weights _), (∀ D ∈ envelope _, Commute T D) ∧ ∀ f, convs L (scaled ι x a γ f) = T f :=
    let ⟨T, c, e⟩ := exists_convs L; ⟨T * scaled ι x a γ, fun D m => (c D m).mul_left ((Capelli.envelope_translate m _).smul_left _), fun _ => e _⟩
  refine fun L len => ConvolutionsMem.mem (K := K + J) served_stable fun ker => mem_served ((isCoef_iff m.1).2 ⟨fun γ => ?_, fun R le D mem => ?_⟩) m.1
  · obtain ⟨⟨T, c, e⟩, U, d, (f : ∀ f, ker.conv f = _)⟩ := And.intro (comm L γ) (exists_convs [⟨_, ker⟩])
    rw [e, f]
    exact hasCharacter_of_commute (hasCharacter_of_commute (character x) fun _ _ => (c _ (Capelli.capAt_envelope _ _)).symm) fun _ _ => (d _ (Capelli.capAt_envelope _ _)).symm
  obtain ⟨_, l, eq⟩ := exists_rights (K := K) R (ker.mono (by gcongr))
  convert below (⟨_, l⟩ :: L) (congrArg (· + 1) len) D mem using 2 with γ
  obtain ⟨T, c, e⟩ := comm (⟨_, l⟩ :: L) γ
  rw [e, ← Module.End.mul_apply T, c D mem, Module.End.mul_apply, ← e]
  exact congrArg D (eq _)

end FormsAsCovers.Summit.Tempered.Series
