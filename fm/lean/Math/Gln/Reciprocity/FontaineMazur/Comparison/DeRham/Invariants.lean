import Mathlib

open TensorProduct Module Matrix

namespace FontaineMazurTheory.Checks.DeRhamExamples

variable {Q B I J V W : Type*} [Field Q] [AddCommGroup V] [Module Q V] [AddCommGroup W] [Module Q W]

section Ring

variable [CommRing B] [Algebra Q B]

def invariants (a : I → B →ₐ[Q] B) (τ : I → V →ₗ[Q] V) : Set (B ⊗[Q] V) :=
  {d | ∀ i, TensorProduct.map (a i).toLinearMap (τ i) d = d}

def Spanned (a : I → B →ₐ[Q] B) (τ : I → V →ₗ[Q] V) : Prop :=
  Submodule.span B (invariants a τ) = ⊤

theorem map_smul_left (φ : B →ₐ[Q] B) (f : V →ₗ[Q] W) (b : B) (d : B ⊗[Q] V) :
    TensorProduct.map φ.toLinearMap f (b • d) = φ b • TensorProduct.map φ.toLinearMap f d := by
  induction d using TensorProduct.induction_on with
  | zero => simp
  | tmul x v => simp [smul_tmul']
  | add x y hx hy => simp [hx, hy]

def invariantSpace (K : Type*) [Field K] [Algebra K B] (a : I → B →ₐ[Q] B) (τ : I → V →ₗ[Q] V)
    (h : ∀ i k, a i (algebraMap K B k) = algebraMap K B k) : Submodule K (B ⊗[Q] V) where
  carrier := invariants a τ
  zero_mem' _ := map_zero _
  add_mem' hx hy i := by rw [map_add, hx i, hy i]
  smul_mem' k d hd i := by rw [← algebraMap_smul B k d, map_smul_left, h, hd i]

variable {a : I → B →ₐ[Q] B} {τ : I → V →ₗ[Q] V}

theorem spanned_iff : Spanned a τ ↔ ∀ v : V, (1 : B) ⊗ₜ[Q] v ∈ Submodule.span B (invariants a τ) := by
  refine ⟨fun h v => Submodule.eq_top_iff'.1 h _, fun h => Submodule.eq_top_iff'.2 fun d => ?_⟩
  induction d using TensorProduct.induction_on with
  | zero => simp
  | tmul x v => simpa [smul_tmul'] using Submodule.smul_mem _ x (h v)
  | add x y hx hy => exact add_mem hx hy

theorem Spanned.mem {a' : J → B →ₐ[Q] B} {τ' : J → W →ₗ[Q] W} (h : Spanned a τ) (φ : B →ₐ[Q] B)
    (f : V →ₗ[Q] W) (hf : ∀ j, ∃ i, (∀ b, a' j (φ b) = φ (a i b)) ∧ ∀ v, τ' j (f v) = f (τ i v))
    (v : V) : (1 : B) ⊗ₜ[Q] f v ∈ Submodule.span B (invariants a' τ') := by
  have key : ∀ d ∈ Submodule.span B (invariants a τ),
      TensorProduct.map φ.toLinearMap f d ∈ Submodule.span B (invariants a' τ') := by
    intro d hd
    induction hd using Submodule.span_induction with
    | mem d hd =>
      refine Submodule.subset_span fun j => ?_
      obtain ⟨i, h1, h2⟩ := hf j
      conv_rhs => rw [← hd i]
      clear hd
      induction d using TensorProduct.induction_on with
      | zero => simp
      | tmul x v => simp [h1, h2]
      | add x y hx hy => simp only [map_add, hx, hy]
    | zero => simp
    | add x y _ _ hx hy => simpa using add_mem hx hy
    | smul b x _ hx => rw [map_smul_left]; exact Submodule.smul_mem _ _ hx
  simpa using key _ (spanned_iff.1 h v)

theorem spanned_map_iff {E L : Type*} [Field E] [Field L] [Algebra Q E] [Algebra Q L] (j : E →ₐ[Q] L)
    {r : ℕ} (M : I → Matrix (Fin r) (Fin r) E) :
    Spanned a (fun i => ((M i).map j).mulVecLin.restrictScalars Q) ↔
      Spanned a fun i => (M i).mulVecLin.restrictScalars Q := by
  constructor
  · intro h
    letI := j.toRingHom.toAlgebra
    have : IsScalarTower Q E L := .of_algebraMap_eq fun x => (j.commutes x).symm
    obtain ⟨p, hp⟩ := Module.Projective.exists_dual_eq_one E (one_ne_zero' L)
    have hj (x : E) (y : L) : p (j x * y) = x * p y := p.map_smul x y
    refine spanned_iff.2 fun v => ?_
    have := h.mem (a' := a) (τ' := fun i => (M i).mulVecLin.restrictScalars Q) (.id Q B)
      ((p.restrictScalars Q).compLeft (Fin r)) (fun i => ⟨i, fun _ => rfl, fun v => by
        ext n; simp [mulVec, dotProduct, hj]⟩) fun n => j (v n) * 1
    convert this using 2
    ext n
    change _ = p (j (v n) * 1)
    rw [hj, hp, mul_one]
  · intro h
    refine spanned_iff.2 fun v => ?_
    rw [← Finset.univ_sum_single v, tmul_sum]
    refine Submodule.sum_mem _ fun n _ => ?_
    have := h.mem (a' := a) (τ' := fun i => ((M i).map j).mulVecLin.restrictScalars Q) (.id Q B)
      ((LinearMap.mulRight Q (v n) ∘ₗ j.toLinearMap).compLeft (Fin r))
      (fun i => ⟨i, fun _ => rfl, fun v => by
        ext n; simp [mulVec, dotProduct, mul_assoc, Finset.sum_mul]⟩) (Pi.single n 1)
    convert this using 2
    ext k
    by_cases hk : k = n <;> simp [hk]

end Ring

variable [Field B] [Algebra Q B] {a : I → B →ₐ[Q] B} {τ : I → V →ₗ[Q] V}

theorem spanned_iff_finrank [FiniteDimensional Q V] (K : Type*) [Field K] [Algebra K B]
    (h : ∀ i k, a i (algebraMap K B k) = algebraMap K B k)
    (hK : ∀ b, (∀ i, a i b = b) → ∃ k : K, algebraMap K B k = b) :
    Spanned a τ ↔ finrank K (invariantSpace K a τ h) = finrank Q V := by
  obtain ⟨s, hs, hspan, hli⟩ := exists_linearIndependent B (invariants a τ)
  have : Finite s := hli.finite
  have := Fintype.ofFinite s
  rw [← Subtype.range_coe (s := s)] at hspan
  have h1 : invariantSpace K a τ h = Submodule.span K (Set.range ((↑) : s → B ⊗[Q] V)) := by
    refine le_antisymm (fun d hd => ?_) (Submodule.span_le.2 (Set.range_subset_iff.2 fun x => hs x.2))
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun B).1
      (hspan.ge (Submodule.subset_span hd))
    refine Submodule.sum_mem _ fun x _ => ?_
    obtain ⟨k, hk⟩ := hK (c x) fun i => by
      have h2 := hd i
      simp only [map_sum, map_smul_left, fun y : s => hs y.2 i] at h2
      exact Fintype.linearIndependent_iffₛ.1 hli _ _ h2 x
    rw [← hk, algebraMap_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  rw [h1, finrank_span_eq_card (hli.restrict_scalars' K), ← finrank_span_eq_card hli, hspan,
    ← Module.finrank_baseChange (R := B) (S := Q) (M' := V), Spanned]
  exact ⟨fun h => by rw [h, finrank_top], Submodule.eq_top_of_finrank_eq⟩

theorem Spanned.twist (h : Spanned a τ) {c : I → Q} {t : B} (ht : t ≠ 0)
    (hc : ∀ i, a i t = algebraMap Q B (c i) * t) (k : ℤ) : Spanned a fun i => c i ^ k • τ i := by
  refine top_unique (h.ge.trans (Submodule.span_le.2 fun d hd => ?_))
  refine (Submodule.smul_mem_iff _ (inv_ne_zero (zpow_ne_zero k ht))).1
    (Submodule.subset_span fun i => ?_)
  have h0 : algebraMap Q B (c i) ≠ 0 := left_ne_zero_of_mul (hc i ▸ (map_ne_zero (a i)).2 ht)
  rw [map_smul_left, TensorProduct.map_smul_right, LinearMap.smul_apply, hd i,
    ← algebraMap_smul B (c i ^ k) d, smul_smul, map_inv₀, map_zpow₀, map_zpow₀, hc, mul_zpow]
  congr 1
  field_simp

theorem spanned_of_finite {F K : Type*} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
    (f : K →+* B) (ρ : Gal(K/F) → V → V) (h1 : ∀ v, ρ 1 v = v)
    (h : ∀ i, ∃ s : Gal(K/F), (∀ x, a i (f x) = f (s x)) ∧ ∀ u v, τ i (ρ u v) = ρ (s * u) v) :
    Spanned a τ := by
  refine spanned_iff.2 fun v => ?_
  by_contra hv
  obtain ⟨p, hp, hker⟩ := Submodule.exists_le_ker_of_notMem hv
  have hli := (linearIndependent_monoidHom K B).comp
    (fun s : Gal(K/F) => (f.comp s.toRingHom).toMonoidHom)
    fun s u h => AlgEquiv.ext fun x => f.injective (DFunLike.congr_fun h x)
  have := Fintype.linearIndependent_iff.1 hli (fun s => p (1 ⊗ₜ ρ s v)) (funext fun x => by
    have hx : ∑ s : Gal(K/F), f (s x) • (1 : B) ⊗ₜ[Q] ρ s v ∈ invariants a τ := fun i => by
      obtain ⟨s, hs, hτ⟩ := h i
      rw [map_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft s) _ _ fun u => by simp [map_smul_left, hs, hτ]
    simpa [mul_comm] using hker (Submodule.subset_span hx)) 1
  exact hp (by simpa [h1] using this)

theorem Spanned.exists_period [Nontrivial V] (h : Spanned a τ) {c : I → Q}
    (hc : ∀ i v, τ i v = c i • v) : ∃ x : B, x ≠ 0 ∧ ∀ i, algebraMap Q B (c i) * a i x = x := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨p, hp⟩ := Module.Projective.exists_dual_eq_one Q hv
  let q : B ⊗[Q] V →ₗ[B] B := (Algebra.linearMap Q B ∘ₗ p).liftBaseChange B
  by_contra! hno
  have : Submodule.span B (invariants a τ) ≤ LinearMap.ker q := Submodule.span_le.2 fun d hd => by
    by_contra h0
    obtain ⟨i, hi⟩ := hno (q d) h0
    apply hi
    conv_rhs => rw [← hd i]
    clear hd hi h0
    induction d using TensorProduct.induction_on with
    | zero => simp
    | tmul x v =>
      rw [TensorProduct.map_tmul, hc]
      simp only [q, LinearMap.liftBaseChange_tmul]
      simp [Algebra.smul_def]; ring
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
  simpa [q, hp] using this (spanned_iff.1 h v)

end FontaineMazurTheory.Checks.DeRhamExamples
