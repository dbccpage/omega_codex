import Gln.GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.Representation.Pairings
import Gln.GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.Representation.Cochains

noncomputable section
set_option maxSynthPendingDepth 3

namespace SteinbergRankThree.Descent.Representation
open GaussianFoundations Filter Topology MeasureTheory InnerProductSpace BoundedContinuousFunction Finsupp

section
variable {ι L N : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup N] [InnerProductSpace ℝ N]
  {b : ι → L} {T T' : L →L[ℝ] N}

theorem ext_of_span (h : ∀ i, T (b i) = T' (b i)) (k : ∀ x, (∀ i, ⟪b i, x⟫_ℝ = 0) → T x = T' x) : T = T' :=
  sub_eq_zero.1 (eq_zero_of_span (fun i => sub_eq_zero.2 (h i)) fun x z => sub_eq_zero.2 (k x z))

theorem exists_extensions [CompleteSpace N] {S : Type*} [AddCommGroup S] [Module ℝ S] {a : ι → S →ₗ[ℝ] N}
    (h : ∀ y, ∃ C, ∀ c, ‖linearCombination ℝ (a · y) c‖ ≤ C * ‖linearCombination ℝ b c‖) :
    ∃ T : S →ₗ[ℝ] L →L[ℝ] N, (∀ y i, T y (b i) = a i y) ∧ ∀ y x, (∀ i, ⟪b i, x⟫_ℝ = 0) → T y x = 0 := by
  choose T val zero using fun y => exists_extension (h y)
  refine ⟨⟨⟨T, fun _ _ => ?_⟩, fun _ _ => ?_⟩, val, zero⟩ <;> exact ext_of_span (b := b) (by simp [val]) fun _ o => by simp [zero _ _ o]

theorem apply_eq_of_inner {e : ι → ι} (onto : e.Surjective) (gram : ∀ i j, ⟪b (e i), b (e j)⟫_ℝ = ⟪b i, b j⟫_ℝ) (P : N →L[ℝ] N)
    (h : ∀ i, T (b (e i)) = P (T (b i))) (z : ∀ x, (∀ i, ⟪b i, x⟫_ℝ = 0) → T x = 0) {x x'} (k : ∀ i, ⟪b (e i), x'⟫_ℝ = ⟪b i, x⟫_ℝ) : T x' = P (T x) := by
  obtain ⟨R, r, s⟩ := exists_extension (a := b ∘ e) (b := b) ⟨1, fun c => by
    simp only [norm_eq_sqrt_real_inner, linearCombination_apply, Finsupp.sum, _root_.sum_inner, _root_.inner_sum, inner_smul_left, inner_smul_right,
      Function.comp, gram, one_mul, le_rfl]⟩
  refine (sub_eq_zero.1 (map_sub T .. ▸ z (x' - R x) (onto.forall.2 fun i => ?_))).trans
    congr($(ext_of_span (b := b) (T := T ∘L R) (T' := P ∘L T) (by simp [r, h]) fun x o => by simp [s x o, z x o]) x)
  rw [inner_sub_right, k, sub_eq_zero]
  exact congr($(ext_of_span (b := b) (T := innerSL ℝ (b i)) (T' := innerSL ℝ (b (e i)) ∘L R) (by simp [r, gram]) fun x o => by simp [s x o, o]) x)

end

variable [Datum] {Z : Flow} {W : Weil Z} {N : Type} [NormedAddCommGroup N] [InnerProductSpace ℝ N] {π : W.pairs →* N →ₗᵢ[ℝ] N} {f : SteinbergForm}

variable (W) in
def ofGt : Gt →* W.pairs := ((MonoidHom.inr Z Addrˣ).comp Gt.subtype).codRestrict _ fun g => W.one_mem_pairs.2 g.2

theorem apply_central {B} (m : B ∈ pairings π f) (z h w) : B (central z * h) w = f.ω z * B h w := by
  simpa [add_neg_eq_zero] using m.2 ![1, -f.ω z] ![central z * h, h] (fun x s => by
    simp [← mul_assoc, show x * central z = central z * x from Units.ext (Algebra.commutes ..).symm, ← f.centre]) w

theorem ext_re {x y : ℂ} (h : ∀ c, (c * x).re = (c * y).re) : x = y := Complex.ext (by simpa using h 1) (by simpa using h .I)

variable (N) in
theorem exists_pair {L : Type} [NormedAddCommGroup L] [NormedSpace ℝ L] (v : ℂ →ₗ[ℝ] Addrˣ →ᵇ L) :
    ∃ β : (L →L[ℝ] N) →ₗ[ℝ] Pairing N, ∀ T c h w, (c * β T h w).re = ⟪T (v c h), w⟫_ℝ := by
  obtain ⟨j, e⟩ : ∃ j : N →L[ℝ] N →L[ℝ] ℂ, ∀ x w, j x w = ⟪x, w⟫_ℝ := ⟨ContinuousLinearMap.compL ℝ N ℝ ℂ Complex.ofRealCLM ∘L innerSL ℝ, fun _ _ => rfl⟩
  have k (c) : ∃ β : (L →L[ℝ] N) →ₗ[ℝ] Pairing N, ∀ T h, β T h = j (T (v c h)) :=
    ⟨⟨⟨fun T => (j ∘L T).compLeftContinuousBounded _ (v c), fun _ _ => by ext1; simp⟩, fun _ _ => by ext1; simp⟩, fun _ _ => rfl⟩
  choose β k using k
  refine ⟨β 1 - Complex.I • β .I, fun T c h w => ?_⟩
  conv_rhs => rw [show c = c.re • 1 + c.im • .I by simp, map_add, map_smul, map_smul]
  simp [inner_add_left, inner_smul_left, k, e]

variable {v : Gt → Lp ℝ 2 Γ.prob} (o : Occurs f v)
include o

theorem mem_pairings {B : Pairing N} {T : Lp ℝ 2 Γ.prob →L[ℝ] N} {y} (re : ∀ c h w, (c * B h w).re = ⟪T (vector f c h), w⟫_ℝ)
    (val : ∀ g, T (v g) = π (ofGt W g)⁻¹ y) (zero : ∀ x, (∀ g, ⟪v g, x⟫_ℝ = 0) → T x = 0) : B ∈ pairings π f := by
  refine ⟨fun φ e => ?_, fun c h z w => ext_re fun t => ?_⟩
  · obtain ⟨g, rfl⟩ : ∃ g, ofGt W g = φ := ⟨⟨φ.1.2, W.one_mem_pairs.1 (e ▸ φ.2)⟩, Subtype.ext (Prod.ext e.symm rfl)⟩
    ext h w; refine ext_re fun c => ?_
    rw [move_apply, re, re, ← (π (ofGt W g)).inner_map_map _ w]
    exact congrArg (⟪·, _⟫_ℝ) (apply_eq_of_inner (b := v) (mul_right_surjective g⁻¹) (fun _ _ => o.inner_mul ..)
      (π (ofGt W g)).toContinuousLinearMap (fun i => by rw [val, val]; simp) zero fun _ => o.inner_vector ..)
  · simp only [Finset.mul_sum, Complex.re_sum, ← mul_assoc, re, ← _root_.sum_inner, ← map_sum]
    rw [sum_vector f fun x s => by simp [mul_assoc, ← Finset.mul_sum, z]]; simp

variable [CompleteSpace N] (S : Submodule ℝ N) (stable : ∀ s, ∀ y ∈ S, π (W.Fr s)⁻¹ y ∈ S)
  (typed : ∀ y ∈ S, ∃ C, ∀ c, ‖linearCombination ℝ (fun g => π (ofGt W g)⁻¹ y) c‖ ≤ C * ‖linearCombination ℝ v c‖)
include stable typed

theorem exists_pairings : ∃ B : S →ₗ[ℝ] Pairing N, ∀ y, B y ∈ pairings π f ∧ (B y = 0 → y = 0) ∧ ∀ s, ∃ (c : ℂ) (x : S), move π (W.Fr s) (B y) = c • B x := by
  obtain ⟨T, val, zero⟩ : ∃ T : S →ₗ[ℝ] Lp ℝ 2 Γ.prob →L[ℝ] N, (∀ y g, T y (v g) = π (ofGt W g)⁻¹ y) ∧ ∀ y x, (∀ g, ⟪v g, x⟫_ℝ = 0) → T y x = 0 :=
    exists_extensions (a := fun g => (π (ofGt W g)⁻¹).toLinearMap ∘ₗ S.subtype) fun y => typed y y.2
  obtain ⟨β, re⟩ := exists_pair N (vector f)
  refine ⟨β ∘ₗ T, fun y => ?_⟩
  simp only [LinearMap.comp_apply]
  have mem := mem_pairings o (re _) (val y) (zero y)
  refine ⟨mem, fun z => ?_, fun s => ?_⟩
  · have : T y (v 1) = 0 := Submodule.topologicalClosure_minimal _ (t := (T y).ker) (Submodule.span_le.2 (by
      rintro _ ⟨c, h, rfl⟩
      exact ext_inner_right ℝ fun w => (re (T y) c h w).symm.trans (by simp [z]))) (T y).isClosed_ker o.mem
    simpa [val] using this
  obtain ⟨z, e⟩ := W.Fr_snd s
  have flow : T ⟨_, stable s y y.2⟩ = (π (W.Fr s)⁻¹).toContinuousLinearMap ∘L T y := ext_of_span (b := v)
    (fun g => by simpa [val] using congr(π $((Commute.inv_inv (W.Fr_comm s (ofGt W g))).eq.symm) y)) fun _ o => by simp [zero _ _ o]
  refine ⟨f.ω z, ⟨_, stable s y y.2⟩, ?_⟩
  ext h w
  rw [move_apply, e, apply_central mem, flow]
  refine congrArg _ (ext_re fun c => (re ..).trans (Eq.trans ?_ (re ..).symm))
  rw [← (π (W.Fr s)).inner_map_map _ w]; exact congrArg (⟪·, _⟫_ℝ) (apply_inv ..).symm

theorem nonempty_family_of_typed [FiniteDimensional ℝ S] (ne : S ≠ ⊥) (cont : ∀ w, Continuous (π · w)) : Nonempty (Family π f) := by
  obtain ⟨B, k⟩ := exists_pairings o S stable typed
  have : FiniteDimensional ℂ (Submodule.span ℂ (LinearMap.range B : Set (Pairing N))) := .of_fg (Submodule.FG.of_finite (N := LinearMap.range B)).span
  obtain ⟨y, m, n⟩ := S.ne_bot_iff.1 ne
  obtain ⟨B', m, n, eigen⟩ := exists_eigenvector (fun s => move π (W.Fr s)) (fun s t v => by simp only [← move_mul, W.Fr_comm s])
    (Submodule.span ℂ (LinearMap.range B : Set (Pairing N))) (fun z => n congr(($((k ⟨y, m⟩).2.1 (Submodule.span_eq_bot.1 z _ ⟨_, rfl⟩))).1))
    fun s => Submodule.span_le.2 <| by
      rintro _ ⟨y, rfl⟩
      obtain ⟨c, x, e⟩ := (k y).2.2 s
      rw [SetLike.mem_coe, Submodule.mem_comap, e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  exact nonempty_family cont (Submodule.span_le.2 (by rintro _ ⟨y, rfl⟩; exact (k y).1) m) n eigen

end SteinbergRankThree.Descent.Representation
