import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.NefWeights

noncomputable section

namespace SteinbergRankThree.Lam

open Half Filter
open scoped NNReal

variable [Datum] {P : Type} [Leaf P] {𝕜 𝕜' : Coef} {y z : P} {R : ℕ}

variable (𝕜) in
def Conjugate (y z : P) : Prop := ∀ f : P → Cl, IsFn 𝕜 f → ‖f y‖₊ = ‖f z‖₊

theorem Conjugate.mem (h : Conjugate 𝕜 y z) (m : z ∈ region P R) : y ∈ region P R :=
  mem_region.2 fun g k => (h g (isFn_of_mem k)).trans_le (mem_region.1 m g k)

theorem Conjugate.eq {ρ : P → ℝ≥0} (h : Conjugate 𝕜 y z) (m : z ∈ region P R) (n : NefOn 𝕜 (region P R) ρ) : ρ y = ρ z := by
  obtain ⟨s, a, e⟩ := n
  rw [← e m, ← e (h.mem m)]; exact Finset.sup_congr rfl fun g k => h g (a g k)

private theorem nnnorm_conj (τ : Cl ≃ₐ[𝕜.field] Cl) (x : Cl) : ‖τ x‖₊ = ‖x‖₊ :=
  NNReal.eq (spectralNorm_eq_of_equiv (τ.restrictScalars ℚ_[ℓ]) x).symm

private theorem exists_conj (τ : Cl ≃ₐ[𝕜.field] Cl) (z : P) : ∃ y : P, ∀ f : P → Cl, IsFn 𝕜 f → f y = τ (f z) := by
  have w (a) (h : a ∈ walls (P := P)) : a (fun i => τ (coord z i)) = τ (a (coord z)) := by
    obtain ⟨c, -, e⟩ := Leaf.isWall a h
    change a (fun i => τ.restrictScalars ℚ_[ℓ] _) = τ.restrictScalars ℚ_[ℓ] _
    simp only [e, map_add, map_sum, Algebra.smul_def, map_mul, AlgEquiv.commutes]
  obtain ⟨y, e⟩ := (exists_coord (P := P) fun i => τ (coord z i)).2 fun a h => by simpa [w a h] using wall_ne_zero h z
  refine ⟨y, fun f h => ?_⟩
  induction h using IsFn.induction with
  | const c h => exact (τ.commutes ⟨c, h⟩).symm
  | coord i => simp [e]
  | wall a h => simp [e, w a h]
  | add f g _ _ a b => simp [a, b]
  | mul f g _ _ a b => simp [a, b]

variable (P 𝕜 𝕜') in
structure Descends {n : ℕ} (e : Fin n → Cl) : Prop where
  split : ∀ c ∈ 𝕜', ∃ a : Fin n → Cl, (∀ j, a j ∈ 𝕜 ∧ ‖a j‖₊ ≤ ‖c‖₊) ∧ ∑ j, e j * a j = c
  le {f : Fin n → P → Cl} {z B} : (∀ j, IsFn 𝕜 (f j)) → (∀ y, Conjugate 𝕜 y z → ‖(∑ j, e j • f j) y‖₊ ≤ B) → ∀ j, ‖f j z‖₊ ≤ B

variable (P 𝕜 𝕜') in
theorem exists_descends : ∃ (n : ℕ) (e : Fin n → Cl), Descends P 𝕜 𝕜' e := by
  obtain ⟨E, _, l⟩ : ∃ E : IntermediateField 𝕜.field Cl, FiniteDimensional 𝕜.field E ∧ ∀ c ∈ 𝕜', c ∈ E := by
    let E := IntermediateField.extendScalars (le_sup_left : 𝕜.field ≤ 𝕜.field ⊔ 𝕜'.field)
    have : FiniteDimensional ℚ_[ℓ] E := (𝕜 ⊔ 𝕜').finite
    exact ⟨E, .right ℚ_[ℓ] _ _, fun c m => (le_sup_right : 𝕜'.field ≤ 𝕜.field ⊔ 𝕜'.field) m⟩
  obtain ⟨n, b, k⟩ : ∃ (n : ℕ) (b : Module.Basis (Fin n) 𝕜.field E), ∀ j, ‖(b j : Cl)‖₊ ≤ 1 := by
    let b := Module.finBasis 𝕜.field E
    choose m h using fun j => pow_unbounded_of_one_lt ‖(b j : Cl)‖₊ one_lt_ell
    have z : (ℓ : 𝕜.field) ≠ 0 := by exact_mod_cast ell_pos.ne'
    refine ⟨_, b.unitsSMul fun j => .mk0 _ z ^ m j, fun j => ?_⟩
    simpa [Module.Basis.unitsSMul_apply, Units.smul_def, Algebra.smul_def] using inv_mul_le_one_of_le₀ (h j).le zero_le
  obtain ⟨T, _, τ, t⟩ : ∃ (T : Type) (_ : Fintype T) (τ : T → Cl ≃ₐ[𝕜.field] Cl), ∀ x : E, (Algebra.trace 𝕜.field E x : Cl) = ∑ a, τ a x :=
    ⟨E →ₐ[𝕜.field] Cl, inferInstance, fun a => .ofBijective (a.liftNormal Cl) (AlgHom.normal_bijective ..), fun x =>
      (trace_eq_sum_embeddings (K := 𝕜.field) Cl).trans (Finset.sum_congr rfl fun a _ => (a.liftNormal_commutes Cl x).symm)⟩
  refine ⟨n, fun j => b.traceDual j, fun c m => ⟨fun j => Algebra.trace 𝕜.field E (⟨c, l c m⟩ * b j), fun j => ⟨Coef.field_mem _, ?_⟩, ?_⟩, ?_⟩
  · simp only [t]; refine IsUltrametricDist.nnnorm_sum_le_of_forall_le fun a _ => ?_
    rw [nnnorm_conj]; exact (nnnorm_mul c _).trans_le (mul_le_of_le_one_right' (k j))
  · simpa [Algebra.smul_def, mul_comm] using congrArg E.val (b.traceDual.sum_repr ⟨c, l c m⟩)
  intro f z B h s j
  choose y e using fun a => exists_conj (τ a).symm z
  have : ∑ a, τ a (b j * (∑ k, (b.traceDual k : Cl) • f k) (y a)) = f j z := calc
    _ = ∑ k, (Algebra.trace 𝕜.field E (b j * b.traceDual k) : Cl) * f k z := by
      simp only [t, Finset.sum_mul]; rw [Finset.sum_comm]; simp [e _ _ (h _), Finset.mul_sum, mul_assoc]
    _ = _ := by simp [apply_ite Subtype.val]
  rw [← this]; refine IsUltrametricDist.nnnorm_sum_le_of_forall_le fun a _ => ?_
  rw [nnnorm_conj, nnnorm_mul]; exact mul_le_of_le_one_of_le (k j) (s _ fun f h => by rw [e a f h, nnnorm_conj])

namespace Descends

variable {n : ℕ} {e : Fin n → Cl} {V : Type*} [AddCommGroup V] [Module Cl V]

private theorem split_sum {M : Submodule 𝕜.int V} {m : ℕ} {v : Fin m → V} (h : ∀ k, ∃ f : Fin n → V, (∀ j, f j ∈ M) ∧ ∑ j, e j • f j = v k) :
    ∃ f : Fin n → V, (∀ j, f j ∈ M) ∧ ∑ j, e j • f j = ∑ k, v k := by
  choose f a b using h
  exact ⟨fun j => ∑ k, f k j, fun j => sum_mem fun k _ => a k j, by simp only [← b, Finset.smul_sum]; exact Finset.sum_comm⟩

theorem of_span (d : Descends P 𝕜 𝕜' e) {M : Submodule 𝕜.int V} {v} (h : v ∈ Submodule.span 𝕜'.int (M : Set V)) :
    ∃ f : Fin n → V, (∀ j, f j ∈ M) ∧ ∑ j, e j • f j = v := by
  obtain ⟨m, c, v, rfl⟩ := Submodule.mem_span_set'.1 h
  refine split_sum fun k => ?_
  obtain ⟨a, l, s⟩ := d.split _ (c k).2.1
  exact ⟨fun j => a j • (v k).1, fun j => M.smul_mem ⟨a j, (l j).1, (l j).2.trans (c k).2.2⟩ (v k).2, by simp only [smul_smul, ← Finset.sum_smul, s]; rfl⟩

theorem of_sec (d : Descends P 𝕜 𝕜' e) {ρ : P → ℝ≥0} (k : ∀ y, ∀ z ∈ region P R, Conjugate 𝕜 y z → ρ y ≤ ρ z) {g} (h : g ∈ Sec 𝕜' (region P R) ρ) :
    ∃ f : Fin n → P → Cl, (∀ j, f j ∈ Sec 𝕜 (region P R) ρ) ∧ ∑ j, e j • f j = g := by
  obtain ⟨f, a, rfl⟩ : ∃ f : Fin n → P → Cl, (∀ j, f j ∈ Sec 𝕜 ∅ ρ) ∧ ∑ j, e j • f j = g := by
    obtain ⟨m, c, v, rfl⟩ := Submodule.mem_span_set'.1 ((Algebra.adjoin_eq_span ..).le (mem_Fn.2 h.1))
    refine split_sum fun k => ?_
    obtain ⟨a, l, s⟩ := d.split _ (c k).2
    have : IsFn 𝕜 (v k).1 := mem_Fn.1 ((Algebra.adjoin_eq_span ..).ge (Submodule.subset_span (v k).2))
    exact ⟨fun j => a j • (v k).1, fun j => ⟨(isFn_const (l j).1).mul this, nofun⟩, by simp only [smul_smul, ← Finset.sum_smul, s]; rfl⟩
  exact ⟨f, fun j => ⟨(a j).1, fun z m => d.le (fun j => (a j).1) (fun y c => (h.2 y (c.mem m)).trans (k y z m c)) j⟩, rfl⟩

end Descends

end SteinbergRankThree.Lam
