import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Complex.AdditionFormula
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Complex.Product

noncomputable section
namespace SteinbergForms.Abelian
open MvPowerSeries Matrix Module
open scoped ComplexOrder ComplexConjugate Real
set_option linter.unusedSectionVars false

variable {V W ι κ : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] [Fintype ι] [Fintype κ] {H H' : Matrix ι ι ℂ} {f g : (ι → ℂ) → ℂ}

theorem mem_range_toComplex {z : ℂ} (h : IsAlgebraic ℚ z) : z ∈ Set.range toC := by
  obtain ⟨p, n, e⟩ := h
  refine (IsAlgClosed.splits (p.map (Rat.castHom Qbar))).mem_range_of_isRoot (i := toC) (Polynomial.map_ne_zero n) ?_
  rwa [Polynomial.map_map, Subsingleton.elim (toC.comp _) (algebraMap ℚ ℂ), Polynomial.IsRoot, Polynomial.eval_map_algebraMap]

def phase (x : ℝ) : Qbar := Function.invFun toC (Complex.exp (π * x * .I))

theorem toC_phase_eq_cis_of_rat {x : ℝ} (h : ∃ q : ℚ, x = q) : toC (phase x) = cis x :=
  let ⟨q, e⟩ := h; Function.invFun_eq (mem_range_toComplex (z := cis x) (.of_pow (n := 2 * q.den) (by positivity) (by rw [e, cis_rat_pow_two_mul_den]; exact isAlgebraic_one)))

theorem toComplex_phase {x : ℝ} (h : ∃ q : ℚ, x = q) : toC (phase x) = Complex.exp (π * x * .I) := toC_phase_eq_cis_of_rat h

theorem series_map_injective {K L : Type*} [Field K] [Field L] (j : K →+* L) : Function.Injective (MvPowerSeries.map (σ := ι) j) :=
  fun _ _ e => MvPowerSeries.ext fun d => j.injective congr(coeff d $e)

theorem series_map_smul {K L : Type*} [CommRing K] [CommRing L] (j : K →+* L) (c : K) (F : MvPowerSeries ι K) : (c • F).map j = j c • F.map j := by ext; simp

theorem map_linear_pull {K L : Type*} [CommRing K] [CommRing L] (j : K →+* L) (P : Matrix ι κ K) (F) :
    ((Germ.ofMatrix P).pull F).map j = (Germ.ofMatrix (P.map j)).pull (F.map j) := by
  rw [Germ.map_pull]; congr 2; ext1; simp [Germ.ofMatrix_apply, series_map_smul]

structure Retraction extends ℂ →+ Qbar where
  mul (q : Qbar) (z : ℂ) : toAddMonoidHom (toC q * z) = q * toAddMonoidHom z

theorem exists_retraction {z : ℂ} (n : z ≠ 0) : ∃ l : Retraction, l.1 z = 1 :=
  let _ := toC.toAlgebra
  let ⟨l, e⟩ := Module.Projective.exists_dual_eq_one Qbar n
  ⟨⟨l, l.map_smul⟩, e⟩

namespace Torus
variable {A : Torus V ι} {B : Torus W κ} {Λ Λ' : Submodule ℤ V} {F G : V → MvPowerSeries ι Qbar}

variable (A H f F) in
def HasJet : Prop := ∀ a, HasTaylor (shift H (A.emb a) f) ((F a).map toC)

theorem IsJet.hasJet (j : A.IsJet H f F) (d : Differentiable ℂ f) : A.HasJet H f F := fun a => j a ▸ hasTaylor_taylor (differentiable_shift d _)
theorem HasJet.isJet (j : A.HasJet H f F) : A.IsJet H f F := fun a => (j a).taylor_eq.symm
theorem HasJet.origin (j : A.HasJet H f F) : HasTaylor f ((F 0).map toC) := by simpa using j 0
theorem HasJet.value (j : A.HasJet H f F) (a) : toC (constantCoeff (F a)) = shift H (A.emb a) f 0 := (j a).constantCoeff_eq
theorem HasJet.unique (j : A.HasJet H f F) (k : A.HasJet H f G) : F = G := funext fun a => series_map_injective toC ((j.isJet a).trans (k.isJet a).symm)
theorem HasJet.zero : A.HasJet H 0 0 := fun _ => by simpa using .zero
theorem HasJet.add (j : A.HasJet H f F) (k : A.HasJet H g G) : A.HasJet H (f + g) (F + G) := fun a => by simpa using (j a).add (k a)
theorem HasJet.smul (j : A.HasJet H f F) (c) : A.HasJet H (toC c • f) (c • F) := fun a => by simpa [series_map_smul] using (j a).smul (toC c)
theorem HasJet.mul (j : A.HasJet H f F) (k : A.HasJet H' g G) : A.HasJet (H + H') (f * g) (F * G) := fun a => by simpa [shift_mul] using (j a).mul (k a)

theorem eq_of_values (a : Differentiable ℂ f) (b : Differentiable ℂ g) (h : ∀ a, shift H (A.emb a) f 0 = shift H (A.emb a) g 0) : f = g :=
  A.denseRange_emb.equalizer a.continuous b.continuous (funext (by simpa using h))

theorem HasJet.mem (j : A.HasJet H f F) (m : f ∈ A.theta Λ H) : F ∈ A.Θ Λ H := Submodule.subset_span ⟨f, m, j.isJet⟩

theorem exists_hasJet (m : F ∈ A.Θ Λ H) : ∃ f ∈ A.theta Λ H, A.HasJet H f F := by
  induction m using Submodule.span_induction with
  | mem F h => exact h.imp fun f h => ⟨h.1, h.2.hasJet h.1.1⟩
  | zero => exact ⟨0, zero_mem _, .zero⟩
  | add _ _ _ _ u v => obtain ⟨f, m, j⟩ := u; obtain ⟨g, n, k⟩ := v; exact ⟨_, add_mem m n, j.add k⟩
  | smul c _ _ u => obtain ⟨f, m, j⟩ := u; exact ⟨_, Submodule.smul_mem _ _ m, j.smul c⟩

theorem mem_Θ : F ∈ A.Θ Λ H ↔ ∃ f ∈ A.theta Λ H, A.IsJet H f F := ⟨fun m => (exists_hasJet m).imp fun _ h => ⟨h.1, h.2.isJet⟩, (Submodule.subset_span ·)⟩

theorem Θ_mono (l : Λ' ≤ Λ) : A.Θ Λ H ≤ A.Θ Λ' H := fun _ m => let ⟨_, m, j⟩ := exists_hasJet m; j.mem (theta_mono l m)

theorem mul_mem_Θ (a : F ∈ A.Θ Λ H) (b : G ∈ A.Θ Λ H') : F * G ∈ A.Θ Λ (H + H') :=
  let ⟨_, m, j⟩ := exists_hasJet a; let ⟨_, n, k⟩ := exists_hasJet b; (j.mul k).mem (mul_mem_theta m n)

theorem HasJet.pull {K f F} (j : B.HasJet K f F) (φ : A.Hom B) : A.HasJet (φ.cls K) (fun z => f (φ.mat.map toC *ᵥ z)) (φ.pull F) := fun a => by
  rw [Hom.cls, shift_linear, ← φ.emb_map, φ.pull_apply, map_linear_pull]; exact (j _).linear _

theorem Hom.pull_mem_Θ (φ : A.Hom B) {L : Submodule ℤ W} (l : ∀ a ∈ Λ, φ.map a ∈ L) {K F} (m : F ∈ B.Θ L K) : φ.pull F ∈ A.Θ Λ (φ.cls K) :=
  let ⟨_, m, j⟩ := exists_hasJet m; (j.pull φ).mem (φ.comp_mem_theta l m)

theorem eq_zero_of_jet (m : F ∈ A.Θ Λ H) {a} (h : F a = 0) : F = 0 := by
  obtain ⟨f, -, j⟩ := exists_hasJet m
  obtain rfl := shift_eq_zero.1 ((j a).unique (by simpa [h] using .zero))
  exact j.unique .zero

theorem eq_zero_of_values [Λ'.IsLattice ℚ] (m : F ∈ A.Θ Λ H) {q : ℕ} (l : 1 < q) (h : ∀ a (j : ℕ), q ^ j • a ∈ Λ' → constantCoeff (F a) = 0) : F = 0 := by
  obtain ⟨f, m, j⟩ := exists_hasJet m
  obtain rfl : f = 0 := m.1.continuous.ext_on (A.dense_pow Λ' l) continuous_const <| Set.forall_mem_image.2 fun a ⟨k, m⟩ => by
    simpa [h a k m] using j.value a
  exact j.unique .zero

variable (A H) in
@[simps] def translate (b : V) : (V → MvPowerSeries ι Qbar) →ₗ[Qbar] V → MvPowerSeries ι Qbar where
  toFun F a := phase (A.form H b a) • F (a + b)
  map_add' _ _ := by ext1; simp
  map_smul' _ _ := by ext1; simp [smul_smul, mul_comm]

theorem Rational.shift_shift (r : A.Rational H) (a b f) : shift H (A.emb a) (shift H (A.emb b) f) = toC (phase (A.form H b a)) • shift H (A.emb (a + b)) f := by
  rw [shift_add r.1, toC_phase_eq_cis_of_rat (r.2 ..), map_add, form]

theorem HasJet.translate (r : A.Rational H) (j : A.HasJet H f F) (b) : A.HasJet H (shift H (A.emb b) f) (A.translate H b F) := fun a => by
  rw [r.shift_shift, translate_apply, series_map_smul]; exact (j _).smul _

theorem IsJet.translate (r : A.Rational H) (d : Differentiable ℂ f) (j : A.IsJet H f F) (b) : A.IsJet H (shift H (A.emb b) f) (A.translate H b F) :=
  ((j.hasJet d).translate r b).isJet

theorem translate_eq (r : A.Rational H) (m : F ∈ A.Θ Λ H) {b} (h : b ∈ Λ) : A.translate H b F = F :=
  let ⟨_, m, j⟩ := exists_hasJet m; (j.translate r b).unique (by rwa [m.2 b h])

theorem translate_mem_Θ (r : A.Rational H) (m : F ∈ A.Θ Λ H) {b : V} (i : ∀ a ∈ Λ, ∃ k : ℤ, A.form H b a = k) : A.translate H b F ∈ A.Θ Λ H :=
  let ⟨_, m, j⟩ := exists_hasJet m; (j.translate r b).mem (shift_mem_theta r.1 m i)

theorem mem_Θ_of_translate (r : A.Rational H) (m : F ∈ A.Θ Λ H) (h : ∀ b ∈ Λ', A.translate H b F = F) : F ∈ A.Θ Λ' H :=
  let ⟨_, m, j⟩ := exists_hasJet m; j.mem ⟨m.1, fun b k => (j.translate r b).origin.unique (by rw [h b k]; exact j.origin)⟩

theorem slice_mem_Θ [DecidableEq ι] (h : H.IsHermitian) (h' : H'.IsHermitian) (a : F ∈ A.Θ Λ H) (b : G ∈ A.Θ Λ H') {P Q : Matrix ι κ Qbar}
    (z : H * P.map toC + H' * Q.map toC = 0) (e : κ →₀ ℕ) :
    (fun a => slice e ((Germ.ofMatrix (fromCols 1 P)).pull (F a) * (Germ.ofMatrix (fromCols 1 Q)).pull (G a))) ∈ A.Θ Λ (H + H') := by
  obtain ⟨f, m, j⟩ := exists_hasJet a
  obtain ⟨g, n, k⟩ := exists_hasJet b
  let S (f g : (ι → ℂ) → ℂ) (x : ι → ℂ) := coeff e (taylor fun v => f (x + P.map toC *ᵥ v) * g (x + Q.map toC *ᵥ v))
  have s (a) : shift (H + H') a (S f g) = S (shift H a f) (shift H' a g) := funext fun x => by
    have := m.1; have := n.1
    rw [shift_apply, ← coeff_smul, ← taylor_smul _ (by fun_prop)]
    exact congr(coeff e (taylor fun v => $(shift_square (f := f) (g := g) (H' := H') (x := P.map toC *ᵥ v) (y := Q.map toC *ᵥ v) h (by simp [← add_mulVec, z]) a) x))
  have t : A.HasJet (H + H') (S f g) fun a => slice e ((Germ.ofMatrix (fromCols 1 P)).pull (F a) * (Germ.ofMatrix (fromCols 1 Q)).pull (G a)) := fun a => by
    convert (((j a).linear ((fromCols 1 P).map toC)).mul ((k a).linear ((fromCols 1 Q).map toC))).slice e using 1
    · simp [s, S, fromCols_map, -shift_apply]
    · rw [← map_linear_pull, ← map_linear_pull, ← map_mul]; rfl
  exact t.mem ⟨t.origin.differentiable, fun a l => by rw [s, m.2 a l, n.2 a l]⟩

variable (A H f) in
def descend (l : Retraction) (a : V) : MvPowerSeries ι Qbar := fun d => l.1 (coeff d (A.jet H f a))

theorem coeff_descend (l a d) : coeff d (A.descend H f l a) = l.1 (coeff d (A.jet H f a)) := rfl

theorem descend_mem {S : Submodule Qbar (V → MvPowerSeries ι Qbar)} (m : f ∈ Submodule.span ℂ {g | ∃ G ∈ S, A.HasJet H g G}) (l) : A.descend H f l ∈ S := by
  obtain ⟨n, c, g, rfl⟩ := Submodule.mem_span_set'.1 m
  choose G m j using fun i => (g i).2
  convert S.sum_mem (t := .univ) fun i _ => S.smul_mem (l.1 (c i)) (m i)
  ext a d
  simp only [coeff_descend, jet, map_sum, map_smul]
  simp [(HasTaylor.sum .univ fun i => (j i a).smul (c i)).taylor_eq, mul_comm (c _), l.mul, mul_comm (l.1 _)]

theorem HasJet.mem_of_span {S : Submodule Qbar (V → MvPowerSeries ι Qbar)} (j : A.HasJet H f F) (m : f ∈ Submodule.span ℂ {g | ∃ G ∈ S, A.HasJet H g G}) : F ∈ S := by
  obtain ⟨l, e⟩ := exists_retraction one_ne_zero
  convert descend_mem m l
  ext a d; simpa [coeff_descend, ← j.isJet a, e] using (l.mul (coeff d (F a)) 1).symm

variable [Λ.IsLattice ℚ] [A.Algebraic]

theorem exists_descent (p : H.PosDef) (r : A.Rational H) (m : f ∈ A.theta Λ H) (l : Retraction) :
    ∃ g G, A.HasJet H g G ∧ ∀ a, shift H (A.emb a) g 0 = toC (l.1 (shift H (A.emb a) f 0)) := by
  obtain ⟨L, k, _, a⟩ := r.exists_lattice p Λ
  obtain ⟨g, -, j⟩ := exists_hasJet (descend_mem (S := A.Θ L H) (Submodule.span_mono (by exact fun g ⟨m, G, j⟩ => ⟨G, (j.hasJet m.1).mem m, j.hasJet m.1⟩)
    (Algebraic.span_jet L a (theta_mono k m))) l)
  exact ⟨g, _, j, fun a => by rw [← j.value, ← constantCoeff_taylor (differentiable_shift m.1 _)]; rfl⟩

theorem exists_hasJet_of_values (p : H.PosDef) (r : A.Rational H) (m : f ∈ A.theta Λ H) (h : ∀ a, shift H (A.emb a) f 0 ∈ Set.range toC) : ∃ F, A.HasJet H f F := by
  obtain ⟨l, e⟩ := exists_retraction one_ne_zero
  obtain ⟨g, G, j, k⟩ := exists_descent p r m l
  exact ⟨G, eq_of_values (A := A) (H := H) j.origin.differentiable m.1 (fun a => by obtain ⟨q, h⟩ := h a; rw [k, ← h, ← mul_one (toC q), l.mul, e]; simp) ▸ j⟩

theorem exists_hasJet_of_points (p : H.PosDef) (r : A.Rational H) (m : f ∈ A.theta Λ H)
    (h : ∀ g ∈ A.theta Λ H, (∀ a, shift H (A.emb a) f 0 ∈ Set.range toC → shift H (A.emb a) g 0 = shift H (A.emb a) f 0) → g = f) : ∃ F, A.HasJet H f F := by
  obtain ⟨l, e⟩ := exists_retraction one_ne_zero
  obtain ⟨g, G, j, k⟩ := exists_descent p r m l
  have d := j.origin.differentiable
  refine ⟨G, h g ⟨d, fun b n => eq_of_values (A := A) (H := H) (differentiable_shift d _) d fun a => ?_⟩ (fun a ⟨q, h⟩ => ?_) ▸ j⟩
  · rw [k a, ← m.2 b n]; simp only [r.shift_shift, Pi.smul_apply, smul_eq_mul, l.mul, map_mul, k]
  · rw [k, ← h, ← mul_one (toC q), l.mul, e]; simp

theorem exists_basis_Θ (p : H.PosDef) (d : A.Divisible Λ H 2) : ∃ (r : ℕ) (b : Basis (Fin r) Qbar (A.Θ Λ H)) (c : Basis (Fin r) ℂ (A.theta Λ H)) (a : Fin r → V),
    (∀ i, A.IsJet H (c i) (b i)) ∧ ∀ i j, constantCoeff ((b i).1 (a j)) = if i = j then 1 else 0 := by
  have := finite_theta p d
  obtain ⟨r, c, a, h⟩ := exists_dual_points (fun a => .proj 0 ∘ₗ shift H (A.emb a) ∘ₗ (A.theta Λ H).subtype) fun f h =>
    Subtype.ext (eq_of_values (A := A) (H := H) f.2.1 (differentiable_const 0) fun a => (h a).trans (by simp))
  replace h (f) (m : f ∈ A.theta Λ H) (i) : shift H (A.emb (a i)) f 0 = c.repr ⟨f, m⟩ i := (h ⟨f, m⟩ i).symm
  choose F j using fun i => exists_hasJet_of_points p (d.rational p.1) (c i).2 fun g m e => congrArg Subtype.val <| c.ext_elem (x := ⟨g, m⟩) fun k => by
    rw [← h, e _ ⟨if i = k then 1 else 0, by rw [h _ (c i).2]; simp [Finsupp.single_apply]⟩, h _ (c i).2]
  have v (i k) : constantCoeff (F i (a k)) = if i = k then 1 else 0 := toC.injective (by rw [(j i).value, h _ (c i).2]; simp [Finsupp.single_apply])
  suffices s : ⊤ ≤ Submodule.span Qbar (Set.range fun i => (⟨F i, (j i).mem (c i).2⟩ : A.Θ Λ H)) from
    ⟨r, .mk (Fintype.linearIndependent_iff.2 fun x e k => by simpa [v] using congr(constantCoeff ($(e).1 (a k)))) s,
      c, a, fun i => by simpa using (j i).isJet, by simpa using v⟩
  refine ((Submodule.span_range_subtype_eq_top_iff ..).2 (le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => (j i).mem (c i).2)) fun G m => ?_)).ge
  obtain ⟨g, m, k⟩ := exists_hasJet m
  obtain ⟨x, rfl⟩ := c.mem_submodule_iff'.1 m
  exact k.mem_of_span (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, Submodule.subset_span ⟨i, rfl⟩, j i⟩))

theorem theta_le_span_jet (p : H.PosDef) (d : A.Divisible Λ H 2) : A.theta Λ H ≤ .span ℂ {g | ∃ G ∈ A.Θ Λ H, A.HasJet H g G} := fun g m => by
  obtain ⟨r, b, c, -, j, -⟩ := exists_basis_Θ p d
  obtain ⟨x, rfl⟩ := c.mem_submodule_iff'.1 m
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (b i).2, (j i).hasJet (c i).2.1⟩)

theorem finite_Θ (p : H.PosDef) (d : A.Divisible Λ H 2) : FiniteDimensional Qbar (A.Θ Λ H) := let ⟨_, b, _⟩ := exists_basis_Θ p d; .of_basis b

theorem finrank_Θ (p : H.PosDef) (d : A.Divisible Λ H 2) : finrank Qbar (A.Θ Λ H) = A.vol Λ H := by
  obtain ⟨_, b, c, -⟩ := exists_basis_Θ p d; rw [← finrank_theta p d, finrank_eq_card_basis b, finrank_eq_card_basis c]

theorem exists_Θ_unit (p : H.PosDef) (d : A.Divisible Λ H 2) (s : Finset V) : ∃ F ∈ A.Θ Λ H, ∀ a ∈ s, constantCoeff (F a) ≠ 0 := by
  simpa using Dual.exists_forall_mem_ne_zero_of_forall_exists (A.Θ Λ H) (fun a : s => coeff 0 ∘ₗ .proj a.1) fun a => by
    obtain ⟨f, m, n⟩ := exists_theta_ne p d (A.emb a)
    contrapose! n
    refine (show A.theta Λ H ≤ LinearMap.ker (.proj (A.emb a)) from (theta_le_span_jet p d).trans (Submodule.span_le.2 ?_)) m
    exact fun g ⟨G, m, j⟩ => by simpa [show constantCoeff (G a) = 0 from n G m] using j.value a

theorem Θ_mul_of_theta (a : A.Ample Λ H) (b : A.Ample Λ H') (e : A.theta Λ H * A.theta Λ H' = A.theta Λ (H + H')) : A.Θ Λ H * A.Θ Λ H' = A.Θ Λ (H + H') := by
  refine le_antisymm (Submodule.mul_le.2 fun _ m _ => mul_mem_Θ m) fun F m => ?_
  obtain ⟨f, m, j⟩ := exists_hasJet m
  refine j.mem_of_span (Submodule.span_mono ?_ ((Submodule.span_mul_span ..).le (mul_le_mul' (theta_le_span_jet a.1 a.even) (theta_le_span_jet b.1 b.even) (e.ge m))))
  rintro _ ⟨f, ⟨F, m, j⟩, g, ⟨G, n, k⟩, rfl⟩
  exact ⟨_, Submodule.mul_mem_mul m n, j.mul k⟩

theorem Ample.Θ_sq (a : A.Ample Λ H) : A.Θ Λ H * A.Θ Λ H = A.Θ Λ (2 • H) := two_nsmul H ▸ Θ_mul_of_theta a a (two_nsmul H ▸ a.theta_sq)

theorem Ample.Θ_mul (a : A.Ample Λ H) (b : A.Ample Λ H') (p : (H' - H).PosDef) : A.Θ Λ H * A.Θ Λ H' = A.Θ Λ (H + H') := Θ_mul_of_theta a b (a.theta_mul b p)

theorem Principal.exists_isJet (P : A.Principal H) : ∃ (Q : A.Principal H) (T : V → MvPowerSeries ι Qbar), Q.level = P.level ∧ A.IsJet H Q.θ T := by
  have r := P.integral.rational P.posDef.1
  obtain ⟨L, -, _, m⟩ := P.exists_mem_theta
  obtain ⟨a, n⟩ := not_forall.1 (mt (eq_of_values (A := A) (H := H) m.1 (differentiable_const 0)) P.ne_zero)
  obtain ⟨l, e⟩ := exists_retraction (z := shift H (A.emb a) P.θ 0) (by simpa using n)
  obtain ⟨g, G, j, k⟩ := exists_descent P.posDef r m l
  have d := j.origin.differentiable
  have s (b) (n : b ∈ P.level) : shift H (A.emb b) g = P.sign b • g := eq_of_values (A := A) (H := H) (differentiable_shift d _) (d.const_smul _) fun a => by
    have := congr(toC (l.1 (shift H (A.emb a) $(P.shift_eq b n) 0)))
    obtain e | e := sq_eq_one_iff.1 (P.sign_sq b) <;> simpa [r.shift_shift, l.mul, k, e, -shift_apply, -map_add] using this
  obtain ⟨c, h⟩ := P.unique d s
  have z : g ≠ 0 := fun z => by simpa [z, e, -shift_apply] using k a
  exact ⟨{ P with θ := g, differentiable := d, ne_zero := z, shift_eq := s, unique d s :=
    let ⟨b, e⟩ := P.unique d s; ⟨b / c, by rw [e, h, smul_smul, div_mul_cancel₀ _ (left_ne_zero_of_smul (h ▸ z))]⟩ }, G, rfl, j.isJet⟩

theorem Principal.Θ_eq (P : A.Principal H) {T} (j : A.IsJet H P.θ T) (m : P.θ ∈ A.theta Λ H) (l : Λ ≤ P.level) :
    A.Θ Λ H = .span Qbar ((fun b => A.translate H b T) '' {b | ∀ a ∈ Λ, ∃ k : ℤ, A.form H b a = k}) := by
  have r := P.integral.rational P.posDef.1
  refine le_antisymm (fun F n => ?_) (Submodule.span_le.2 (Set.image_subset_iff.2 fun _ => translate_mem_Θ r ((j.hasJet m.1).mem m)))
  obtain ⟨f, n, k⟩ := exists_hasJet n
  exact k.mem_of_span (Submodule.span_mono (Set.image_subset_iff.2 fun b i => by exact ⟨_, Submodule.subset_span ⟨b, i, rfl⟩, (j.hasJet m.1).translate r b⟩)
    ((P.theta_eq m l).le n))

theorem exists_addition_Θ [DecidableEq ι] (p : H.PosDef) (d : A.Divisible Λ H 2) (f : F ∈ A.Θ Λ H) (g : G ∈ A.Θ Λ H) :
    ∃ (r : ℕ) (u v : Fin r → A.Θ Λ (2 • H)), ∀ a b,
      (Germ.ofMatrix (fromCols (1 : Matrix ι ι Qbar) 1)).pull (F (a + b)) * (Germ.ofMatrix (fromCols 1 (-1))).pull (G (a - b)) =
        ∑ i, (Germ.proj .inl).pull ((u i).1 a) * (Germ.proj .inr).pull ((v i).1 b) := by
  obtain ⟨f, m, j⟩ := exists_hasJet f
  obtain ⟨g, n, k⟩ := exists_hasJet g
  have q : (2 • H).PosDef := two_nsmul H ▸ p.add p
  obtain ⟨r, U, u, a, t, δ⟩ := exists_basis_Θ q (d.nsmul 2)
  replace t (i) := (t i).hasJet (u i).2.1
  obtain ⟨v, h⟩ : ∃ v : Fin r → A.theta Λ (2 • H), ∀ x y, f (x + y) * g (x - y) = ∑ i, (u i).1 x * (v i).1 y := by
    obtain ⟨s, u', v, h⟩ := exists_addition p d m n
    refine ⟨fun i => ∑ j, u.repr (u' j) i • v j, fun x y => ?_⟩
    conv_lhs => rw [h]; enter [2, j]; rw [← u.sum_repr (u' j)]
    simp [-Basis.sum_repr, Finset.mul_sum, Finset.sum_mul, Finset.sum_comm (γ := Fin s), mul_assoc, mul_left_comm]
  choose V w using fun i => exists_hasJet_of_values q ((d.nsmul 2).rational q.1) (v i).2 fun b => ⟨constantCoeff (F (a i + b)) * constantCoeff (G (a i - b)), by
    simpa [j.value, k.value, ← (t _).value, δ, -shift_apply, -nsmul_eq_mul] using addition_shift (H := H) h (A.emb (a i)) (A.emb b) 0 0⟩
  refine ⟨r, U, fun i => ⟨V i, (w i).mem (v i).2⟩, fun a b => series_map_injective toC ?_⟩
  rw [map_mul, map_linear_pull, map_linear_pull, ← (((j _).linear _).mul ((k _).linear _)).taylor_eq]
  refine HasTaylor.taylor_eq ?_
  convert HasTaylor.sum .univ fun i => ((t i a).comp (u := (· ∘ Sum.inl)) (ψ := .proj .inl) fun _ => .coord _).mul
    ((w i b).comp (u := (· ∘ Sum.inr)) (ψ := .proj .inr) fun _ => .coord _) using 1
  · ext z; simp [-shift_apply, -nsmul_eq_mul, ← addition_shift h, fromCols_map, fromCols_mulVec, Matrix.map_neg, neg_mulVec, sub_eq_add_neg]
  · simp [Germ.map_pull]

theorem Ample.exists_linear [DecidableEq ι] (a : A.Ample Λ H) (i) :
    ∃ F ∈ A.Θ Λ (2 • H), constantCoeff (F 0) = 0 ∧ ∀ j, coeff (.single j 1) (F 0) = if i = j then 1 else 0 := by
  obtain ⟨l, e⟩ := exists_retraction one_ne_zero
  obtain ⟨f, m, z, d⟩ := a.exists_fderiv (.proj i)
  refine ⟨_, descend_mem (theta_le_span_jet (a.nsmul two_pos).1 (a.nsmul two_pos).even m) l, ?_, fun j => ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_descend]; simp [jet, constantCoeff_taylor m.1, z]
  · simp [coeff_descend, jet, (hasTaylor_taylor m.1).coeff_single, d, Pi.single_apply, apply_ite l.1, e]

theorem Ample.exists_immersion [DecidableEq ι] (a : A.Ample Λ H) : ∃ k : ℕ, 0 < k ∧ ∃ F : ι → V → MvPowerSeries ι Qbar,
    (∀ i, F i ∈ A.Θ Λ (k • H) ∧ constantCoeff (F i 0) = 0) ∧ jacobian (F · 0) = 1 := by
  choose F m z d using a.exists_linear
  exact ⟨2, two_pos, F, fun i => ⟨m i, z i⟩, Matrix.ext d⟩

end Torus
end SteinbergForms.Abelian
