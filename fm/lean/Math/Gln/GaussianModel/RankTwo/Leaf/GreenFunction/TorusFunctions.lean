import Gln.GaussianModel.RankTwo.Leaf.CyclicNets
import Gln.GaussianModel.RankTwo.Lattices.DegreeOnePrimes
import Mathlib.Topology.ContinuousMap.Lattice
import Mathlib.Algebra.Category.Grp.Injective

noncomputable section
namespace RankTwoForms.Leaf.Green
open Filter Topology Finset MeasureTheory
open scoped BigOperators ComplexConjugate

scoped notation "𝕋" => Angle

variable {E X α : Type*} [NormedAddCommGroup E] [TopologicalSpace X] {k : FldInt} {I J : Ideal FldInt} {θ φ : 𝕋} {f g : C(𝕋, ℝ)}

theorem integrable {f : 𝕋 → E} (h : Continuous f := by fun_prop) : Integrable f := h.integrable_of_hasCompactSupport (.of_compactSpace _)

def ex (θ : 𝕋) : ℂ := (Angle.char θ).toCircle

theorem ex_add (θ φ) : ex (θ + φ) = ex θ * ex φ := by simp [ex, AddCircle.toCircle_add]
@[simp] theorem ex_zero : ex 0 = 1 := by simp [ex]
theorem ex_neg (θ) : ex (-θ) = conj (ex θ) := by rw [ex, map_neg, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj, ex]
@[simp] theorem norm_ex (θ) : ‖ex θ‖ = 1 := Circle.norm_coe _
@[fun_prop] theorem continuous_ex : Continuous ex := continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp Angle.continuous_char)

theorem exists_turn (a : ℂ) : ∃ θ : UnitAddCircle, a * θ.toCircle = ‖a‖ := by
  obtain ⟨θ, e⟩ := (AddCircle.homeomorphCircle one_ne_zero).surjective (Circle.exp (-a.arg))
  refine ⟨θ, ?_⟩
  rw [← AddCircle.homeomorphCircle_apply one_ne_zero, e]
  nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I a]
  rw [Circle.coe_exp, mul_assoc, ← Complex.exp_add]; simp

theorem exists_basis_free_phases (l : ¬I ≤ J) : ∃ (d : ℕ) (β : Fin d → FldInt), (∀ i, β i ∈ I ∧ β i ∉ J) ∧
    (∀ θ φ, (∀ i, ex (β i • θ) = ex (β i • φ)) → ∀ k ∈ I, k • θ = k • φ) ∧ ∀ a : _ → ℂ, ∃ θ, ∀ i, a i * ex (β i • θ) = ‖a i‖ := by
  classical
  obtain ⟨d, b⟩ := (I.restrictScalars ℤ).basisOfPid intBasis
  have all {S : AddSubgroup FldInt} (h : ∀ i, (b i).1 ∈ S) (k) (m : k ∈ I) : k ∈ S := by
    rw [show k = _ from congrArg Subtype.val (b.sum_repr ⟨k, m⟩).symm, Submodule.coe_sum]; exact sum_mem fun i _ => zsmul_mem (h i) _
  obtain ⟨j, n⟩ : ∃ j, (b j).1 ∉ J := not_forall.1 fun h => l (all (S := J.toAddSubgroup) h)
  refine ⟨d, fun i => if (b i).1 ∈ J then (b i).1 + b j else b i, fun i => ?_, fun θ φ e k m => ?_, fun a => ?_⟩
  · dsimp only; split_ifs with d; exacts [⟨(b i + b j).2, by rwa [J.add_mem_iff_right d]⟩, ⟨(b i).2, d⟩]
  · replace e i := AddCircle.injective_toCircle one_ne_zero (Subtype.ext (e i))
    have h := e j; simp [n] at h
    refine sub_eq_zero.1 (Angle.eq_zero_of_char fun c => ?_)
    simpa [smul_sub, mul_smul] using all (S := (Angle.char.comp ((smulAddHom FldInt 𝕋).flip (θ - φ))).ker)
      (fun i => by by_cases d : (b i).1 ∈ J <;> simpa [d, add_smul, h, smul_sub, sub_eq_zero] using e i) _ (I.mul_mem_left c m)
  choose y t using fun i => exists_turn (a i)
  obtain ⟨χ, x⟩ := (Module.Baer.of_divisible UnitAddCircle).extension_property _ (I.restrictScalars ℤ).injective_subtype
    (b.constr ℤ fun i => if (b i).1 ∈ J then y i - y j else y i)
  replace x i : χ (b i) = _ := congr($x (b i)).trans (b.constr_basis ..)
  obtain ⟨θ, h⟩ : ∃ θ, ∀ k, Angle.char (k • θ) = χ k := by
    obtain ⟨e, h⟩ := Angle.exists_modeEquiv
    refine ⟨Angle.torus.symm fun i => χ (e.symm (Pi.single i 1)), fun k => ?_⟩
    simp only [h, Angle.torus.apply_symm_apply, ← map_zsmul, ← map_sum, ← pi_eq_sum_univ', e.symm_apply_apply]
  exact ⟨θ, fun i => by by_cases d : (b i).1 ∈ J <;> simp [ex, add_smul, h, x, d, n, t]⟩

theorem exists_ex (h : k ≠ 0) (a : ℂ) : ∃ θ, a * ex (k • θ) = ‖a‖ := by
  obtain ⟨e, c⟩ := Angle.exists_modeEquiv
  obtain ⟨y, t⟩ := exists_turn a
  obtain ⟨θ, s⟩ := Angle.smul_surjective h (e.symm (Pi.single ⟨0, fldDeg_pos⟩ 1) • Angle.torus.symm fun _ => y)
  exact ⟨θ, by rw [show k • θ = _ from s]; simpa [ex, c, Pi.single_apply]⟩

def avg : C(𝕋, ℝ) →L[ℝ] ℝ := LinearMap.mkContinuous ⟨⟨fun f => ∫ θ, f θ, fun _ _ => integral_add integrable integrable⟩, fun c _ => integral_smul c _⟩ 1
  fun f => by simpa using norm_integral_le_of_norm_le_const (μ := volume) (.of_forall f.norm_coe_le_norm)

theorem avg_apply (f : C(𝕋, ℝ)) : avg f = ∫ θ, f θ := rfl

@[fun_prop] theorem continuous_mean {f : X → 𝕋 → ℝ} (h : Continuous fun p : X × 𝕋 => f p.1 p.2) : Continuous fun x => ∫ θ, f x θ :=
  avg.continuous.comp (ContinuousMap.curry ⟨_, h⟩).continuous

@[fun_prop] theorem continuous_least {P : Type*} [TopologicalSpace P] [CompactSpace P] {f : X → P → ℝ} (h : Continuous fun p : X × P => f p.1 p.2) :
    Continuous fun x => ⨅ a, f x a := by simpa [iInf] using isCompact_univ.continuous_sInf (f := f) h

theorem exists_least {P : Type*} [TopologicalSpace P] [CompactSpace P] [Nonempty P] (f : P → ℝ) (h : Continuous f := by fun_prop) :
    ∃ a, ⨅ a, f a = f a ∧ ∀ b, f a ≤ f b :=
  have ⟨a, h⟩ := h.exists_forall_le (by simp)
  ⟨a, IsLeast.csInf_eq ⟨⟨a, rfl⟩, Set.forall_mem_range.2 h⟩, h⟩

theorem eq_zero_of_integral {f : 𝕋 → ℝ} (p : ∀ θ, 0 ≤ f θ) (h : ∫ θ, f θ ≤ 0) (θ) (c : Continuous f := by fun_prop) : f θ = 0 :=
  by_contra fun n => h.not_gt (c.integral_pos_of_hasCompactSupport_nonneg_nonzero (.of_compactSpace _) p n)

def rot (φ : 𝕋) : C(𝕋, ℝ) →L[ℝ] C(𝕋, ℝ) :=
  ⟨⟨⟨fun f => f.comp ⟨(· + φ), by fun_prop⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩, ContinuousMap.continuous_precomp _⟩

@[simp] theorem rot_apply : rot φ f θ = f (θ + φ) := rfl
@[simp] theorem avg_rot : avg (rot φ f) = avg f := integral_add_right_eq_self f φ

@[fun_prop] theorem continuous_rot {φ : X → 𝕋} {f : X → C(𝕋, ℝ)} (h : Continuous φ) (c : Continuous f) : Continuous fun x => rot (φ x) (f x) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (by simp only [Function.uncurry_def, rot_apply]; fun_prop)

def mode (k : FldInt) : ℂ →L[ℝ] C(𝕋, ℝ) := LinearMap.toContinuousLinearMap
  ⟨⟨fun a => ⟨fun θ => (a * ex (k • θ)).re, by fun_prop⟩, fun _ _ => by ext; simp [add_mul]⟩, fun _ _ => by ext; simp [mul_assoc]⟩

theorem mode_apply (a : ℂ) : mode k a θ = (a * ex (k • θ)).re := rfl
theorem abs_mode_le (k a θ) : |mode k a θ| ≤ ‖a‖ := (Complex.abs_re_le_norm _).trans (by simp)
theorem mode_add (a : ℂ) : mode k a (θ + φ) = mode k (a * ex (k • φ)) θ := by simp only [mode_apply, smul_add, ex_add]; ring_nf
theorem rot_mode (a : ℂ) : rot φ (mode k a) = mode k (a * ex (k • φ)) := ContinuousMap.ext fun _ => mode_add a

@[simp] theorem avg_mode (h : k ≠ 0) (a : ℂ) : avg (mode k a) = 0 := by
  obtain ⟨φ, e⟩ := exists_ex h (-1)
  have := avg_rot (φ := φ) (f := mode k a)
  simp [neg_eq_iff_eq_neg] at e; simp [rot_mode, e] at this; linarith

theorem avg_mode_mul_mode (h : k ≠ 0) (a b : ℂ) : avg (mode k a * mode k b) = (conj a * b).re / 2 := by
  have : mode k a * mode k b = mode (2 * k) (a * b / 2) + .const _ ((conj a * b).re / 2) := by
    ext θ
    have := Complex.sq_norm (ex (k • θ))
    simp [mode_apply, two_mul, add_smul, ex_add, Complex.normSq_apply] at this ⊢
    linear_combination -(a.re * b.re + a.im * b.im) / 2 * this
  rw [this, map_add, avg_mode (by simpa)]; simp [avg_apply]

def coef (k : FldInt) (f : C(𝕋, ℝ)) : ℂ := ⟨avg (mode k 1 * f), avg (mode k .I * f)⟩

theorem avg_mode_mul (k a f) : avg (mode k a * f) = (conj a * coef k f).re := by
  nth_rw 1 [show a = a.re • 1 + a.im • .I by simp]
  simp only [map_add, map_smul, add_mul, smul_mul_assoc]; simp [coef]

theorem integral_mode_mul (k a) (f : C(𝕋, ℝ)) (θ) : ∫ φ, mode k a φ * f (θ + φ) = mode k (conj a * coef k f) θ := by
  have := avg_rot (φ := θ) (f := rot (-θ) (mode k a) * f)
  nth_rw 2 [rot_mode] at this
  rw [avg_mode_mul, smul_neg, ex_neg, map_mul conj, Complex.conj_conj, mul_right_comm] at this
  exact .trans (by simp [avg_apply, add_comm θ]) this

def Kills (I : Ideal FldInt) (ω : 𝕋) : Prop := ∀ k ∈ I, k • ω = 0

def Per (I : Ideal FldInt) (f : 𝕋 → α) : Prop := ∀ ω, Kills I ω → ∀ θ, f (θ + ω) = f θ

@[simp] theorem kills_span : Kills (.span {k}) θ ↔ k • θ = 0 := Ideal.span_singleton_le_iff_mem (Ideal.torsionOf FldInt 𝕋 θ)
theorem Per.eq {f : 𝕋 → α} (h : Per I f) (e : ∀ k ∈ I, k • θ = k • φ) : f θ = f φ := by simpa using h (θ - φ) (fun k m => by simp [smul_sub, e k m]) φ
theorem Per.mono {f : 𝕋 → α} (h : Per I f) (l : I ≤ J) : Per J f := fun ω e => h ω fun k m => e k (l m)
theorem per_top (f : 𝕋 → α) : Per ⊤ f := fun ω e => by simp [show ω = 0 by simpa using e 1]
theorem per_mode (m : k ∈ I) (a) : Per I (mode k a) := fun ω e θ => by simp [mode_apply, e k m]

theorem mem_of_kills (n : I ≠ ⊥) (h : ∀ ω, Kills I ω → Angle.char (k • ω) = 0) : k ∈ I := by
  obtain ⟨a, m, z⟩ := I.ne_bot_iff.1 n
  obtain ⟨J, e⟩ := Ideal.dvd_span_singleton.2 m
  rw [← Ideal.dvd_span_singleton, ← mul_dvd_mul_iff_right (c := J) (by rintro rfl; simp [z] at e), ← e, Ideal.dvd_iff_le, Ideal.span_singleton_mul_le_iff]
  exact fun j m => Ideal.mem_span_singleton.2 <| Angle.dvd_iff_char.2 fun θ z => mul_smul k j θ ▸ h _ fun i l =>
    mul_smul i j θ ▸ kills_span.2 z _ (e ▸ Ideal.mul_mem_mul l m)

theorem exists_killed (I) : ∃ s : Finset 𝕋, ∀ ω, ω ∈ s ↔ I ≠ ⊥ ∧ Kills I ω := by
  obtain rfl | n := eq_or_ne I ⊥
  · exact ⟨∅, by simp⟩
  obtain ⟨k, m, z⟩ := I.ne_bot_iff.1 n
  have : Set.Finite {ω : 𝕋 | k • ω = 0} := Nat.finite_of_card_ne_zero ((Angle.card_torsion z).trans_ne (by simpa))
  exact ⟨(this.subset (t := {ω | Kills I ω}) fun _ h => h k m).toFinset, by simp [n]⟩

irreducible_def killed (I : Ideal FldInt) : Finset 𝕋 := (exists_killed I).choose
theorem mem_killed : θ ∈ killed I ↔ I ≠ ⊥ ∧ Kills I θ := killed_def I ▸ (exists_killed I).choose_spec θ
@[simp] theorem killed_ne (n : I ≠ ⊥) : killed I ≠ ∅ := ne_empty_of_mem (mem_killed.2 ⟨n, fun _ _ => smul_zero _⟩)

def torsionAverage (I : Ideal FldInt) : C(𝕋, ℝ) →L[ℝ] C(𝕋, ℝ) := (#(killed I) : ℝ)⁻¹ • ∑ ω ∈ killed I, rot ω

theorem torsionAverage_apply : torsionAverage I f θ = (#(killed I) : ℝ)⁻¹ * ∑ ω ∈ killed I, f (θ + ω) := by simp [torsionAverage]
theorem Per.torsionAverage_eq_self_of_periodic (h : Per I f) (n : I ≠ ⊥) : torsionAverage I f = f := by ext; simp +contextual [torsionAverage_apply, fun ω m => h ω (mem_killed.1 m).2, n]
theorem avg_torsionAverage (n : I ≠ ⊥) : avg (torsionAverage I f) = avg f := by simp [torsionAverage, n]
theorem torsionAverage_rot : torsionAverage I (rot φ f) = rot φ (torsionAverage I f) := by ext; simp [torsionAverage_apply, add_right_comm]

theorem periodic_torsionAverage (I f) : Per I (torsionAverage I f) := fun ω e θ => by
  simp only [torsionAverage_apply]; congr 1
  exact sum_equiv (.addLeft ω) (by simp +contextual [mem_killed, Kills, e _]) (by simp [add_assoc])

theorem Per.avg_mul (h : Per I f) (n : I ≠ ⊥) (g) : avg (f * Green.torsionAverage I g) = avg (f * g) := by
  rw [← avg_torsionAverage n (f := f * g)]; congr 1; ext; simp +contextual [torsionAverage_apply, fun ω m => h ω (mem_killed.1 m).2, ← mul_sum]; ring

theorem avg_torsionAverage_mul (n : I ≠ ⊥) (f g) : avg (torsionAverage I f * g) = avg (f * torsionAverage I g) := by
  rw [← (periodic_torsionAverage I f).avg_mul n, mul_comm, (periodic_torsionAverage I g).avg_mul n, mul_comm]

theorem norm_torsionAverage_le (I f) : ‖torsionAverage I f‖ ≤ ‖f‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun θ => ?_
  grw [torsionAverage_apply, norm_mul, norm_sum_le_of_le _ fun _ _ => f.norm_coe_le_norm _]
  by_cases h : killed I = ∅ <;> simp [h]

open Classical in
theorem torsionAverage_mode (n : I ≠ ⊥) (k a) : torsionAverage I (mode k a) = if k ∈ I then mode k a else 0 := by
  split_ifs with d
  · exact (per_mode d a).torsionAverage_eq_self_of_periodic n
  obtain ⟨ω, e, z⟩ := by simpa only [not_forall] using mt (mem_of_kills n) d
  have (s : Finset 𝕋) (h : ∀ θ, θ ∈ s ↔ ω + θ ∈ s) : ∑ θ ∈ s, ex (k • θ) = 0 := eq_zero_of_mul_eq_self_left (b := ex (k • ω))
    (fun h => z (AddCircle.injective_toCircle one_ne_zero (Subtype.ext (by simpa [ex] using h)))) ((mul_sum ..).trans (sum_equiv (.addLeft ω) h (by simp [ex_add])))
  simp [torsionAverage, rot_mode, ← map_sum, ← mul_sum, this (killed I) (by simp +contextual [mem_killed, Kills, e _])]

def trigonometricPolynomials₂ (I : Ideal FldInt) : AddSubmonoid C(𝕋, ℝ) := .closure {f | ∃ k a, k ∈ I ∧ mode k a = f}

theorem mode_mem (d : k ∈ I) (a) : mode k a ∈ trigonometricPolynomials₂ I := AddSubmonoid.subset_closure ⟨k, a, d, rfl⟩

theorem Per.mem_closure (h : Per I f) (n : I ≠ ⊥) : f ∈ closure (trigonometricPolynomials₂ I : Set _) := by
  rw [← h.torsionAverage_eq_self_of_periodic n]
  let R := Complex.reCLM.compLeftContinuous ℝ 𝕋
  have : (⟨(f ·), by fun_prop⟩ : C(𝕋, ℂ)) ∈ (Submodule.span ℂ (.range Angle.angleCharacter)).topologicalClosure := by simp [Angle.closure_span_angleCharacter]
  refine map_mem_closure (f := fun g => Green.torsionAverage I (R g)) (by fun_prop) this fun g s => ?_
  suffices ∀ a : ℂ, Green.torsionAverage I (R (a • g)) ∈ trigonometricPolynomials₂ I by simpa using this 1
  have b (k a) : Green.torsionAverage I (mode k a) ∈ trigonometricPolynomials₂ I := by rw [torsionAverage_mode n]; split_ifs with d; exacts [mode_mem d a, zero_mem _]
  induction s using Submodule.span_induction with intro a
  | mem _ s =>
    obtain ⟨k, rfl⟩ := s
    exact b k a
  | zero => simp
  | add _ _ _ _ i j => convert add_mem (i a) (j a) using 1; rw [← map_add]; congr 1; ext; simp [R]
  | smul c _ _ i => simpa [smul_smul] using i (a * c)

theorem dense_trigonometricPolynomials : Dense (trigonometricPolynomials₂ ⊤ : Set C(𝕋, ℝ)) := fun f => (per_top f).mem_closure top_ne_bot

theorem per_of_coef (n : I ≠ ⊥) (h : ∀ k, k ∉ I → coef k f = 0) : Per I f := by
  have (g : C(𝕋, ℝ)) : avg ((g - torsionAverage I g) * f) = 0 := by
    refine dense_trigonometricPolynomials.induction (P := fun g => avg ((g - torsionAverage I g) * f) = 0) (fun g s => ?_) (isClosed_eq (by fun_prop) continuous_const) g
    induction s using AddSubmonoid.closure_induction with
    | mem _ s => obtain ⟨k, a, -, rfl⟩ := s; rw [torsionAverage_mode n]; split_ifs with d <;> simp [avg_mode_mul, h k, d]
    | zero => simp
    | add _ _ _ _ i j => rw [map_add, add_sub_add_comm, add_mul, map_add, i, j, add_zero]
  have z : avg ((f - torsionAverage I f) * (f - torsionAverage I f)) = 0 := by
    rw [mul_sub, map_sub, ← avg_torsionAverage_mul n, ← map_sub, ← sub_mul, this]
  convert periodic_torsionAverage I f using 2; ext θ; simpa [sub_eq_zero] using eq_zero_of_integral (fun θ => mul_self_nonneg ((f - torsionAverage I f) θ)) z.le θ

def simplex (α : Type*) [Fintype α] : Set (α → ℝ) := {χ | (∀ i, 0 ≤ χ i) ∧ ∑ i, χ i = 1}

theorem integral_iSup_le [Fintype α] [Nonempty α] {f : α → C(𝕋, ℝ)} {n : ℝ} (per : ∀ i, Per I (f i))
    (h : ∀ χ : α → C(𝕋, ℝ), (∀ θ, (χ · θ) ∈ simplex α) → (∀ i, Per I (χ i)) → ∑ i, avg (χ i * f i) ≤ n) : ∫ θ, ⨆ i, f i θ ≤ n := by
  refine le_of_forall_pos_le_add fun ε p => ?_
  let g : C(𝕋, ℝ) := ⟨fun θ => ⨆ i, f i θ, by simp only [← sup'_univ_eq_ciSup]; fun_prop⟩
  let b (i θ) := max (f i θ - g θ + ε) 0
  have pos (θ) : 0 < ∑ i, b i θ :=
    have ⟨i, e⟩ := exists_eq_ciSup_of_finite (f := (f · θ))
    sum_pos' (by simp [b]) ⟨i, by simp [b, g, e, p]⟩
  specialize h (fun i => ⟨fun θ => b i θ / ∑ i, b i θ, .div (by fun_prop) (by fun_prop) fun θ => (pos θ).ne'⟩)
    (fun θ => ⟨fun i => by dsimp [b]; positivity, by simp [← sum_div, (pos θ).ne']⟩) fun i ω e θ => by simp [b, g, per _ ω e]
  grw [← h, ← map_sum, ← sub_le_iff_le_add]
  refine le_trans (by simp [integral_sub (integrable g.continuous)]; rfl) (integral_mono (f := fun θ => g θ - ε) integrable integrable fun θ => ?_)
  simp only [ContinuousMap.sum_apply, ContinuousMap.mul_apply, ContinuousMap.coe_mk, div_mul_eq_mul_div, ← sum_div, le_div_iff₀' (pos θ), sum_mul]
  refine sum_le_sum fun i _ => ?_
  obtain l | l := max_cases (f i θ - g θ + ε) 0 <;> simp only [b, l.1] <;> nlinarith

end RankTwoForms.Leaf.Green
