import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.Defs

set_option autoImplicit false

noncomputable section

open Matrix

namespace MainClauses.ArithmeticGeometry.SatoTateMaximalCompact

namespace Jordan

def shift : Module.End ℂ (ℕ → ℂ) := LinearMap.funLeft ℂ ℂ Nat.succ

def D (α : ℂ) : Module.End ℂ (ℕ → ℂ) := shift - α • 1

theorem D_apply (α : ℂ) (a : ℕ → ℂ) (k : ℕ) : D α a k = a (k + 1) - α * a k := rfl

def E (α : ℂ) : Submodule ℂ (ℕ → ℂ) := shift.maxGenEigenspace α

theorem mem_E {α : ℂ} {a : ℕ → ℂ} : a ∈ E α ↔ ∃ k : ℕ, (D α ^ k) a = 0 := Module.End.mem_maxGenEigenspace _ _ _

theorem mem_E_of {α : ℂ} {a : ℕ → ℂ} (h : D α a ∈ E α) : a ∈ E α := by
  obtain ⟨k, hk⟩ := mem_E.1 h
  exact mem_E.2 ⟨k + 1, by rw [pow_succ, Module.End.mul_apply, hk]⟩

theorem mul_aux (α β : ℂ) : ∀ (i j : ℕ) (a b : ℕ → ℂ), (D α ^ i) a = 0 → (D β ^ j) b = 0 → a * b ∈ E (α * β) := by
  intro i
  induction i with
  | zero =>
    intro j a b ha _
    have : a = 0 := by simpa using ha
    rw [this, zero_mul]; exact zero_mem _
  | succ i ih =>
    intro j a b ha
    induction j generalizing b with
    | zero =>
      intro hb
      have : b = 0 := by simpa using hb
      rw [this, mul_zero]; exact zero_mem _
    | succ j ih' =>
      intro hb
      have ha' : (D α ^ i) (D α a) = 0 := by rw [← Module.End.mul_apply, ← pow_succ, ha]
      have hb' : (D β ^ j) (D β b) = 0 := by rw [← Module.End.mul_apply, ← pow_succ, hb]
      apply mem_E_of
      have e : D (α * β) (a * b) = D α a * D β b + β • (D α a * b) + α • (a * D β b) := by
        funext k
        simp only [D_apply, Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [e]
      exact add_mem (add_mem (ih _ _ _ ha' hb') (Submodule.smul_mem _ _ (ih _ _ _ ha' hb))) (Submodule.smul_mem _ _ (ih' _ hb'))

theorem mul_mem_E {α β : ℂ} {a b : ℕ → ℂ} (ha : a ∈ E α) (hb : b ∈ E β) : a * b ∈ E (α * β) := by
  obtain ⟨i, hi⟩ := mem_E.1 ha
  obtain ⟨j, hj⟩ := mem_E.1 hb
  exact mul_aux α β i j a b hi hj

theorem one_mem_E : (1 : ℕ → ℂ) ∈ E 1 := mem_E.2 ⟨1, by funext k; rw [pow_one, D_apply]; simp⟩

def IsForm (ψ : ℂ → ℂ) (φ : (ℕ → ℂ) →ₗ[ℂ] ℂ) : Prop := ∀ α, ∀ a ∈ E α, φ a = ψ α * a 0

theorem exists_form (ψ : ℂ → ℂ) : ∃ φ, IsForm ψ φ := by
  classical
  have hi : iSupIndep E := Module.End.independent_maxGenEigenspace shift
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (DFinsupp.lsum ℕ fun α => (E α).subtype)
    (LinearMap.ker_eq_bot.2 hi.dfinsupp_lsum_injective)
  refine ⟨(DFinsupp.lsum ℕ fun α => ψ α • ((LinearMap.proj 0 : (ℕ → ℂ) →ₗ[ℂ] ℂ) ∘ₗ (E α).subtype)) ∘ₗ g, fun α a ha => ?_⟩
  have h1 := LinearMap.congr_fun hg (DFinsupp.single α ⟨a, ha⟩)
  rw [LinearMap.comp_apply, DFinsupp.lsum_single] at h1
  have h2 : g a = DFinsupp.single α ⟨a, ha⟩ := h1
  rw [LinearMap.comp_apply, h2, DFinsupp.lsum_single]
  rfl

def W : Submodule ℂ (ℕ → ℂ) := Submodule.span ℂ {a | ∃ α ≠ 0, a ∈ E α}

variable {ψ : ℂ → ℂ} {φ : (ℕ → ℂ) →ₗ[ℂ] ℂ}

theorem mul_W (hψ : IsMult ψ) (hφ : IsForm ψ φ) {a b : ℕ → ℂ} (ha : a ∈ W) (hb : b ∈ W) : a * b ∈ W ∧ φ (a * b) = φ a * φ b := by
  induction ha using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul, map_add, map_add, hx.2, hy.2, add_mul]; exact ⟨add_mem hx.1 hy.1, rfl⟩
  | smul c x _ hx => rw [smul_mul_assoc, map_smul, map_smul, hx.2, smul_mul_assoc]; exact ⟨Submodule.smul_mem _ _ hx.1, rfl⟩
  | mem a ha =>
    induction hb using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, map_add, map_add, hx.2, hy.2, mul_add]; exact ⟨add_mem hx.1 hy.1, rfl⟩
    | smul c x _ hx => rw [mul_smul_comm, map_smul, map_smul, hx.2, mul_smul_comm]; exact ⟨Submodule.smul_mem _ _ hx.1, rfl⟩
    | mem b hb =>
      obtain ⟨α, hα, ha⟩ := ha
      obtain ⟨β, hβ, hb⟩ := hb
      refine ⟨Submodule.subset_span ⟨α * β, mul_ne_zero hα hβ, mul_mem_E ha hb⟩, ?_⟩
      rw [hφ _ _ (mul_mem_E ha hb), hφ _ _ ha, hφ _ _ hb, hψ.2 α hα β hβ, Pi.mul_apply]
      ring

variable {n : Type} [Fintype n] [DecidableEq n]

theorem orbit_mem_E (M : Matrix n n ℂ) (α : ℂ) (i : n) : ∀ (r : ℕ) (v : n → ℂ), (M - α • 1) ^ r *ᵥ v = 0 →
    (fun k : ℕ => (M ^ k *ᵥ v) i) ∈ E α := by
  intro r
  induction r with
  | zero =>
    intro v hv
    have : v = 0 := by simpa using hv
    subst this
    simp only [mulVec_zero]
    exact zero_mem _
  | succ r ih =>
    intro v hv
    apply mem_E_of
    have e : D α (fun k : ℕ => (M ^ k *ᵥ v) i) = fun k : ℕ => (M ^ k *ᵥ ((M - α • 1) *ᵥ v)) i := by
      funext k
      rw [D_apply, sub_mulVec, mulVec_sub, smul_mulVec, one_mulVec, mulVec_smul, mulVec_mulVec, ← pow_succ]
      rfl
    rw [e]
    exact ih _ (by rw [mulVec_mulVec, ← pow_succ, hv])

theorem orbit (hφ : IsForm ψ φ) {M s : Matrix n n ℂ} (hM : IsUnit M) (hs : IsPart ψ M s) (i : n) (v : n → ℂ) :
    (fun k : ℕ => (M ^ k *ᵥ v) i) ∈ W ∧ φ (fun k : ℕ => (M ^ k *ᵥ v) i) = (s *ᵥ v) i := by
  have hv : v ∈ ⨆ α, Module.End.maxGenEigenspace (toLinAlgEquiv' M) α := by
    rw [Module.End.iSup_maxGenEigenspace_eq_top]; trivial
  have zero : (fun k : ℕ => (M ^ k *ᵥ (0 : n → ℂ)) i) ∈ W ∧ φ (fun k : ℕ => (M ^ k *ᵥ (0 : n → ℂ)) i) = (s *ᵥ (0 : n → ℂ)) i := by
    simp only [mulVec_zero]
    exact ⟨zero_mem _, map_zero φ⟩
  refine Submodule.iSup_induction (motive := fun v => (fun k : ℕ => (M ^ k *ᵥ v) i) ∈ W ∧ φ (fun k : ℕ => (M ^ k *ᵥ v) i) = (s *ᵥ v) i)
    _ hv ?_ zero ?_
  · intro α v hv
    obtain ⟨r, hr⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hv
    have h : (M - α • 1) ^ r *ᵥ v = 0 := by
      rw [← toLinAlgEquiv'_apply, map_pow, map_sub, map_smul, map_one]; exact hr
    by_cases hα : α = 0
    · subst hα
      obtain ⟨u, hu⟩ := (hM.pow r).exists_left_inv
      rw [zero_smul, sub_zero] at h
      have : v = 0 := by rw [← one_mulVec v, ← hu, ← mulVec_mulVec, h, mulVec_zero]
      rw [this]; exact zero
    · have he := orbit_mem_E M α i r v h
      refine ⟨Submodule.subset_span ⟨α, hα, he⟩, ?_⟩
      rw [hφ _ _ he, hs α r v h]
      simp
  · intro x y hx hy
    have e : (fun k : ℕ => (M ^ k *ᵥ (x + y)) i) = (fun k : ℕ => (M ^ k *ᵥ x) i) + fun k : ℕ => (M ^ k *ᵥ y) i := by
      funext k; rw [mulVec_add]; rfl
    rw [e, map_add, hx.2, hy.2, mulVec_add]
    exact ⟨add_mem hx.1 hy.1, rfl⟩

theorem entry (hφ : IsForm ψ φ) {M s : Matrix n n ℂ} (hM : IsUnit M) (hs : IsPart ψ M s) (i j : n) :
    (fun k : ℕ => (M ^ k) i j) ∈ W ∧ φ (fun k : ℕ => (M ^ k) i j) = s i j := by
  simpa using orbit hφ hM hs i (Pi.single j 1)

theorem poly (hψ : IsMult ψ) (hφ : IsForm ψ φ) {M s : Matrix n n ℂ} (hM : IsUnit M) (hs : IsPart ψ M s) (f : MvPolynomial (n × n) ℂ) :
    (fun k : ℕ => f.eval fun p => (M ^ k) p.1 p.2) ∈ W ∧ φ (fun k : ℕ => f.eval fun p => (M ^ k) p.1 p.2) = f.eval fun p => s p.1 p.2 := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.eval_C]
    have e : (fun _ : ℕ => c) = c • (1 : ℕ → ℂ) := by funext k; simp
    rw [e, map_smul, hφ _ _ one_mem_E, hψ.1]
    exact ⟨Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, one_ne_zero, one_mem_E⟩), by simp⟩
  | add f g hf hg =>
    simp only [map_add]
    rw [← hf.2, ← hg.2, ← map_add]
    exact ⟨add_mem hf.1 hg.1, rfl⟩
  | mul_X f p hf =>
    simp only [map_mul, MvPolynomial.eval_X]
    have h := entry hφ hM hs p.1 p.2
    rw [← hf.2, ← h.2]
    exact mul_W hψ hφ hf.1 h.1

theorem exists_det (N : ℕ) : ∃ d : MvPolynomial (n × n) ℂ, ∀ x : Matrix n n ℂ, (d.eval fun p => x p.1 p.2) = x.det ^ N := by
  refine ⟨(mvPolynomialX n n ℂ).det ^ N, fun x => ?_⟩
  rw [map_pow, RingHom.map_det]
  congr 2
  ext i j
  simp

end Jordan

open Jordan in
theorem st_jordan : St_Zar → St_Part → St_Jordan := fun hZ hP =>
  { mem := fun {n} _ _ {ψ} g s hψ hs f hf => by
      obtain ⟨φ, hφ⟩ := exists_form ψ
      rw [← (poly hψ hφ g.isUnit hs f).2, ← map_zero φ]
      congr 1
      funext k
      have := hf (g ^ k) ⟨k, rfl⟩
      rwa [Units.val_pow_eq_pow_val] at this
    map := fun {n m} _ _ _ _ {ψ H} T g s hT hψ hs => by
      obtain ⟨φ, hφ⟩ := exists_form ψ
      obtain ⟨s', hs', -⟩ := hP.existsUnique ψ (T g)
      have e : T s = s' := by
        ext i j
        obtain ⟨f, hf, hTf⟩ := hT i j
        obtain ⟨N, p, hp⟩ := hZ.clear f hf
        obtain ⟨d, hd⟩ := exists_det (n := n) N
        have h1 := poly hψ hφ g.val.isUnit hs d
        have h2 := entry hφ ((Group.isUnit g).map T) hs' i j
        have h3 := (mul_W hψ hφ h1.1 h2.1).2
        have h4 := (poly hψ hφ g.val.isUnit hs p).2
        have h5 : ((fun k : ℕ => d.eval fun q => (g.val.val ^ k) q.1 q.2) * fun k : ℕ => (T g ^ k) i j) =
            fun k : ℕ => p.eval fun q => (g.val.val ^ k) q.1 q.2 := by
          funext k
          rw [Pi.mul_apply, hd, ← map_pow, hTf, ← Units.val_pow_eq_pow_val, ← hp, Subgroup.coe_pow]
        rw [h5, h4, h1.2, h2.2, ← hp, hd, ← hTf] at h3
        exact mul_left_cancel₀ (pow_ne_zero N ((isUnit_iff_isUnit_det _).1 s.val.isUnit).ne_zero) h3
      rw [e]; exact hs' }

end MainClauses.ArithmeticGeometry.SatoTateMaximalCompact
