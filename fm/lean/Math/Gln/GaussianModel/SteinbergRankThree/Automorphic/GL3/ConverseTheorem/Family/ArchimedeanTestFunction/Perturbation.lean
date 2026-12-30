import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.ArchimedeanTestFunction.CasimirWhittaker

noncomputable section
namespace AutomorphicGLn.Family.Ground
open AutomorphicGLn.Statement.Adelic
open Matrix (single unitaryGroup)
open scoped ContDiff

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {c : ℝ} {f f' : G k n → ℂ} {w : ℕ+ → G k n → ℂ}

section Abstract
open Polynomial
variable {V : Type} [AddCommGroup V] [Module ℂ V] {T E : Module.End ℂ V}

theorem aeval_mem {W : Submodule ℂ V} (h : ∀ w ∈ W, T w ∈ W) (q : ℂ[X]) {w} (hw : w ∈ W) : aeval T q w ∈ W :=
  aeval_apply_smul_mem_of_le_comap hw q T h

theorem exists_poly (comm : Commute T E) {S : Set V} (hE : ∀ w ∈ S, E w ∈ Submodule.span ℂ S)
    (hT : ∀ w ∈ S, ∃ d : ℂ, ∃ w' ∈ Submodule.span ℂ S, T w = d • w + E w') (J : ℕ) {w w₁ : V}
    (hw : w ∈ Submodule.span ℂ S) (hw₁ : w₁ ∈ Submodule.span ℂ S) (e : T w = E w₁) : ∃ q : ℂ[X],
    (∃ w' ∈ Submodule.span ℂ S, aeval T q w = w + E w') ∧ ∃ w' ∈ Submodule.span ℂ S, (T ^ J) (aeval T q w) = (E ^ J) w' := by
  have st : ∀ w ∈ Submodule.span ℂ S, T w ∈ Submodule.span ℂ S :=
    (Submodule.span_le (p := (Submodule.span ℂ S).comap T)).2 fun w hw => by
      obtain ⟨d, w', h, e⟩ := hT w hw
      change T w ∈ Submodule.span ℂ S
      exact e ▸ add_mem (Submodule.smul_mem _ _ (Submodule.subset_span hw))
        ((Submodule.span_le (p := (Submodule.span ℂ S).comap E)).2 hE h)
  have cm (q : ℂ[X]) (J : ℕ) (w) : aeval T q ((E ^ J) w) = (E ^ J) (aeval T q w) :=
    LinearMap.congr_fun ((Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton ℂ T (p := q))
      comm.symm).pow_left J).symm.eq w
  have cm1 (q : ℂ[X]) (w) : aeval T q (E w) = E (aeval T q w) := by simpa using cm q 1 w
  have mul (q q' : ℂ[X]) (w) : aeval T (q * q') w = aeval T q (aeval T q' w) := by simp
  have one : ∀ w ∈ Submodule.span ℂ S, ∃ q : ℂ[X], q.eval 0 = 1 ∧ ∃ w' ∈ Submodule.span ℂ S, aeval T (X * q) w = E w' := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨d, w', h, e⟩ := hT w hw
      by_cases hd : d = 0
      · exact ⟨1, by simp, w', h, by simp [e, hd]⟩
      refine ⟨1 - C d⁻¹ * X, by simp, aeval T (X : ℂ[X]) (-d⁻¹ • w'), aeval_mem st _ (Submodule.smul_mem _ _ h), ?_⟩
      rw [mul, ← cm1]; congr 1; simp [e, hd]
    | zero => exact ⟨1, by simp, 0, by simp⟩
    | add w w' _ _ h h' =>
      obtain ⟨q, h0, v, hv, e⟩ := h; obtain ⟨q', h0', v', hv', e'⟩ := h'
      refine ⟨q * q', by simp [h0, h0'], _, add_mem (aeval_mem st q' hv) (aeval_mem st q hv'), ?_⟩
      rw [map_add, map_add, ← cm1, ← cm1, ← e, ← e', ← mul, ← mul]; congr 3 <;> ring
    | smul a w _ h =>
      obtain ⟨q, h0, v, hv, e⟩ := h
      exact ⟨q, h0, a • v, Submodule.smul_mem _ _ hv, by rw [map_smul, e, map_smul]⟩
  obtain ⟨q, h0, v, hv, e'⟩ : ∃ q : ℂ[X], q.eval 0 = 1 ∧ ∃ w' ∈ Submodule.span ℂ S, aeval T (X ^ J * q) w = (E ^ J) w' := by
    induction J with
    | zero => exact ⟨1, by simp, w, hw, by simp⟩
    | succ J ih =>
      obtain ⟨q, h0, v, hv, e⟩ := ih; obtain ⟨q', h0', v', hv', e'⟩ := one v hv
      refine ⟨q * q', by simp [h0, h0'], v', hv', ?_⟩
      rw [show X ^ (J + 1) * (q * q') = X * q' * (X ^ J * q) by ring, mul, e, cm, e', pow_succ]; rfl
  refine ⟨q, ⟨_, aeval_mem st q.divX hw₁, ?_⟩, v, hv, by simpa using e'⟩
  conv_lhs => rw [← q.divX_mul_X_add, coeff_zero_eq_eval_zero, h0]
  simp [e, cm1, add_comm]

end Abstract

variable (k n) in
def smooths : Submodule ℂ (G k n → ℂ) where
  carrier := {f | IsSmooth f}
  zero_mem' := isSmooth_zero
  add_mem' := IsSmooth.add
  smul_mem' c _ h := IsSmooth.smul h c

theorem box_mem {W : Submodule ℂ (G k n → ℂ)} (h : ∀ L, derivs L f ∈ W) (H) : box H f ∈ W :=
  W.smul_mem _ (sub_mem (W.smul_mem _ (h [])) (add_mem (sum_mem fun _ _ => sum_mem fun _ _ => sub_mem (h _) (h _))
    (W.smul_mem _ (h []))))

theorem exists_boxLinearExtension (H : ℕ) : ∃ B : Module.End ℂ (G k n → ℂ), ∀ f, IsSmooth f → B f = box H f := by
  have (L : List (Lie n)) : ∃ D : Module.End ℂ (G k n → ℂ), ∀ f, IsSmooth f → D f = derivs L f := by
    obtain ⟨D, h⟩ := LinearMap.exists_extend (p := smooths k n)
      ⟨⟨fun f => derivs L f.1, fun f g => derivs_add f.2 g.2 L⟩, fun c f => derivs_smul L c f.1⟩
    exact ⟨D, fun f hf => LinearMap.congr_fun h ⟨f, hf⟩⟩
  choose D h using this
  exact ⟨(2 * H : ℂ)⁻¹ • ((topSq n H : ℂ) • 1 - (∑ i, ∑ j, (D [single i j 1, single j i 1] - D [single i j .I, single j i .I]) +
    (∑ i : Fin n, (n - 1 - 2 * i.1 : ℂ) ^ 2) • 1)), fun f hf => by simp [box, casimir, h _ f hf]⟩

def boxLinearExtension (H : ℕ) : Module.End ℂ (G k n → ℂ) := (exists_boxLinearExtension H).choose

theorem boxLinearExtension_eq (h : IsSmooth f) (H) : boxLinearExtension H f = box H f := (exists_boxLinearExtension H).choose_spec f h

def boxSeq : Module.End ℂ (ℕ+ → G k n → ℂ) := .pi fun m => boxLinearExtension (2 * (m : ℕ)) ∘ₗ .proj m

def epsSeq : Module.End ℂ (ℕ+ → G k n → ℂ) := .pi fun m => eps m • .proj m

theorem boxSeq_apply (m) : boxSeq w m = boxLinearExtension (2 * (m : ℕ)) (w m) := rfl

theorem epsSeq_apply (m) : epsSeq w m = eps m • w m := rfl

def HasWeight (β : Fin n → ℂ) (p : ℕ+ → Pol n) : Prop :=
  ∀ m i, lie (single i i 1) (p m) = (2 * (m : ℕ) * (i.1 + 1) + β i) • p m

variable (k n) in
def terms (c : ℝ) : Set (ℕ+ → G k n → ℂ) :=
  {w | ∃ a p β, ContDiff ℝ ∞ a ∧ Mild p ∧ HasWeight β p ∧ w = fun m => archWhittaker c a (p m)}

variable {a : (Fin n → ℝ) → ℂ} {p : ℕ+ → Pol n} {β : Fin n → ℂ}

theorem archWhittaker_smul (z : ℂ) (p : Pol n) (g : G k n) : archWhittaker c a (z • p) g = z * archWhittaker c a p g := by
  simp only [archWhittaker, map_smul, smul_eq_mul]; ring

theorem epsSeq_terms (h : w ∈ terms k n c) : epsSeq w ∈ Submodule.span ℂ (terms k n c) := by
  obtain ⟨a, p, β, ha, hp, hβ, rfl⟩ := h
  refine Submodule.subset_span ⟨a, _, β, ha, hp.smul eps norm_eps_le, fun m i => ?_, ?_⟩
  · rw [Derivation.map_smul, hβ, smul_comm]
  · ext m g; simp [epsSeq_apply, archWhittaker_smul]

theorem boxSeq_whittaker_eq (ha : ContDiff ℝ ∞ a) (hp : Mild p) (hβ : HasWeight β p) : ∃ w ∈ Submodule.span ℂ (terms k n c),
    boxSeq (fun m => archWhittaker c a (p m)) = (-∑ i : Fin n, (i.1 + 1) * β i) • (fun m => archWhittaker c a (p m)) + epsSeq w := by
  have h1 {a} (ha : ContDiff ℝ ∞ a) := epsSeq_terms (k := k) (c := c) ⟨a, p, β, ha, hp, hβ, rfl⟩
  have h2 (i j) : (fun m => archWhittaker c (casimirSecondCoefficient c a i j) (eps m • lie (single i j 1) (p m))) ∈ Submodule.span ℂ (terms k n c) := by
    by_cases h : i = j
    · convert Submodule.zero_mem _
      ext; simp [archWhittaker, casimirSecondCoefficient, simpleRootCoefficient, h]
    refine Submodule.subset_span ⟨_, _, fun l => β l + (if j = l then 1 else 0) - if l = i then 1 else 0,
      contDiff_casimirSecondCoefficient ha, hp.lie_root h, fun m l => ?_, rfl⟩
    have e : single i j (1 : ℂ) * single l l 1 - single l l (1 : ℂ) * single i j 1 =
        ((if j = l then 1 else 0) - if l = i then 1 else 0 : ℂ) • single i j (1 : ℂ) := by
      by_cases h1 : j = l <;> by_cases h2 : l = i <;> simp_all
    simp only [Derivation.map_smul]
    rw [lie_lie, hβ, e, lie.map_smul, Derivation.map_smul, Derivation.smul_apply]; module
  refine ⟨_, Submodule.smul_mem _ (-1 / 4 : ℂ) (add_mem
    (Submodule.smul_mem _ (∑ i, β i ^ 2 + ∑ i : Fin n, (n - 1 - 2 * i.1 : ℂ) ^ 2) (h1 ha))
    (Submodule.sum_mem _ (t := .univ) fun i _ => Submodule.sum_mem _ (t := .univ) fun j _ =>
      add_mem (add_mem (h1 (contDiff_casimirFirstCoefficient (c := c) (i := i) (j := j) ha)) (h2 i j)) (h2 j i))), ?_⟩
  ext m g
  have sy (i j) : archWhittaker c (casimirSecondCoefficient c a j i) (lie (single j i 1) (p m)) g = archWhittaker c (casimirSecondCoefficient c a i j) (lie (single j i 1) (p m)) g := by
    simp only [archWhittaker, casimirSecondCoefficient, add_comm]
  have wt : ∑ i, archWhittaker c a (lie (single i i 1) (lie (single i i 1) (p m))) g =
      (topSq n (2 * (m : ℕ)) + 4 * (m : ℕ) * ∑ i : Fin n, (i.1 + 1) * β i + ∑ i, β i ^ 2) * archWhittaker c a (p m) g := by
    simp only [hβ m, Derivation.map_smul, archWhittaker_smul, topSq]; push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [boxSeq_apply, boxLinearExtension_eq (isSmooth_whittaker ha)]
  simp only [box, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, casimir_archWhittaker ha, wt, epsSeq_apply, Finset.sum_apply,
    archWhittaker_smul, ← mul_add (eps m), ← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg (_ + ·) (sy i j).symm,
    show (2 * ((2 * (m : ℕ) : ℕ) : ℂ))⁻¹ = eps m ^ 2 / 4 from inv_eq_of_mul_eq_one_left (by push_cast; linear_combination eps_sq m)]
  linear_combination -(∑ i : Fin n, (i.1 + 1) * β i) * archWhittaker c a (p m) g * eps_sq m

theorem exists_state (c : ℝ) (ha : ContDiff ℝ ∞ a) (J : ℕ) :
    let w : ℕ+ → G k n → ℂ := fun m => archWhittaker c a (topPol n ^ (m : ℕ))
    w ∈ terms k n c ∧ ∃ q : Polynomial ℂ,
      (∃ w' ∈ Submodule.span ℂ (terms k n c), Polynomial.aeval boxSeq q w = w + epsSeq w') ∧
      ∃ w' ∈ Submodule.span ℂ (terms k n c), (boxSeq ^ J) (Polynomial.aeval boxSeq q w) = (epsSeq ^ J) w' := by
  intro w
  have hp : Mild fun m => topPol n ^ (m : ℕ) := .base 0
  have hβ : HasWeight 0 fun m => topPol n ^ (m : ℕ) := fun m i => by
    simp only [Derivation.leibniz_pow, lie_topPol le_rfl, ite_true, smul_eq_mul, mul_smul_comm, pow_sub_one_mul m.ne_zero,
      Pi.zero_apply]
    module
  have hw : w ∈ terms k n c := ⟨a, _, 0, ha, hp, hβ, rfl⟩
  obtain ⟨w₁, h₁, e⟩ := boxSeq_whittaker_eq (k := k) (c := c) ha hp hβ
  refine ⟨hw, exists_poly ?_ (fun _ => epsSeq_terms) ?_ J (Submodule.subset_span hw) h₁ (by simpa using e)⟩
  · exact LinearMap.ext fun w => funext fun m => by simp [boxSeq_apply, epsSeq_apply]
  · rintro _ ⟨a, p, β, ha, hp, hβ, rfl⟩
    exact ⟨_, boxSeq_whittaker_eq ha hp hβ⟩

end AutomorphicGLn.Family.Ground
