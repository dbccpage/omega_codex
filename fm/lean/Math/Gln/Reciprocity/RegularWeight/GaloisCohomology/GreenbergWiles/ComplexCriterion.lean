import Gln.Reciprocity.RegularWeight.GaloisCohomology.GreenbergWiles.SahLemma

open scoped Classical Matrix

noncomputable section
namespace FramedDeformation.GreenbergWiles₄
namespace ComplexCriterionCoordChange

theorem part1 {Λ I f₁ f₂ f₃ : Type} [CommRing Λ] [Fintype f₁] [Fintype f₂] [Fintype f₃]
    (S : ∀ (D : Type) [AddCommGroup D] [Module Λ D], Set (I → D)) (β γ : Λ)
    (d₁ : Matrix f₂ f₁ Λ) (d₂ : Matrix f₃ f₂ Λ) (s₂ : Matrix f₁ f₂ Λ) (s₃ : Matrix f₂ f₃ Λ)
    (u : I → f₁ → Λ) (ω : f₁ → I →₀ Λ) (h₁ : d₂ * d₁ = 0)
    (h₂ : d₁ * s₂ + s₃ * d₂ = β • (1 : Matrix f₂ f₂ Λ))
    (h₅ : ∀ v : f₁ → Λ, d₁ *ᵥ v = 0 → (fun a => ∑ j, u a j • v j) ∈ S Λ)
    (h₆ : ∀ (D : Type) [AddCommGroup D] [Module Λ D] [Finite D], ∀ σ ∈ S D,
      (∀ i, ∑ j, d₁ i j • evalFinsupp (ω j) σ = 0) ∧ ∀ a, σ a = ∑ j, u a j • evalFinsupp (ω j) σ) :
    ∃ (n : ℕ) (s : Fin n → I → Λ) (ω' : Fin n → I →₀ Λ), (∀ i, s i ∈ S Λ) ∧
      ∀ (D : Type) [AddCommGroup D] [Module Λ D] [Finite D], ∀ σ ∈ S D, ∀ a,
        (β * γ) • σ a = ∑ i, s i a • (ω' i).sum fun b c => c • σ b := by
  set π : Matrix f₁ f₁ Λ := β • (1 : Matrix f₁ f₁ Λ) - s₂ * d₁ with hπ
  have hd : d₁ * π = 0 := by
    have e : d₁ * s₂ = β • (1 : Matrix f₂ f₂ Λ) - s₃ * d₂ := eq_sub_of_add_eq h₂
    rw [hπ, Matrix.mul_sub, ← Matrix.mul_assoc, e, Matrix.sub_mul, Matrix.mul_assoc, h₁]
    simp
  let e := Fintype.equivFin f₁
  refine ⟨Fintype.card f₁, fun i a => ∑ j, u a j • (γ * π j (e.symm i)), fun i => ω (e.symm i),
    fun i => h₅ _ ?_, ?_⟩
  · funext k
    have h := congrFun (congrFun hd k) (e.symm i)
    simp only [Matrix.mul_apply, Matrix.zero_apply] at h
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    calc _ = γ * ∑ j, d₁ k j * π j (e.symm i) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [h, mul_zero]
  · intro D _ _ _ σ hσ a
    obtain ⟨hx, hu⟩ := h₆ D σ hσ
    change (β * γ) • σ a = ∑ i, _ • evalFinsupp (ω (e.symm i)) σ
    rw [e.symm.sum_comp (fun k => (∑ j, u a j • (γ * π j k)) • evalFinsupp (ω k) σ)]
    have hp : ∀ j, ∑ k, π j k • evalFinsupp (ω k) σ = β • evalFinsupp (ω j) σ := by
      intro j
      simp only [hπ, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply,
        sub_smul, Finset.sum_sub_distrib, Finset.sum_smul]
      have z : ∑ k, ∑ l, (s₂ j l * d₁ l k) • evalFinsupp (ω k) σ = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun l _ => ?_
        simp only [mul_smul]
        rw [← Finset.smul_sum, hx l, smul_zero]
      rw [z, sub_zero]
      simp [ite_smul]
    rw [hu a, Finset.smul_sum]
    simp only [Finset.sum_smul, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := congrArg (fun y => (u a j * γ) • y) (hp j)
    simp only [Finset.smul_sum, smul_smul] at h
    rw [smul_smul, show β * γ * u a j = u a j * γ * β by ring, ← h]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc]

theorem evf_sum_smul_eq_evf_evf {Λ I I' D : Type} [CommRing Λ] [AddCommGroup D] [Module Λ D] (ν : I' →₀ Λ)
    (u' : I' → I →₀ Λ) (σ : I → D) :
    evalFinsupp (ν.sum fun b c => c • u' b) σ = evalFinsupp ν fun b => evalFinsupp (u' b) σ := by
  have e : ∀ (μ : I →₀ Λ), evalFinsupp μ σ = Finsupp.linearCombination Λ σ μ := fun μ => by
    rw [Finsupp.linearCombination_apply]; rfl
  rw [e, map_finsuppSum]
  simp only [map_smul]
  simp only [← e]
  rfl

theorem smul_evalFinsupp {Λ I D : Type} [CommRing Λ] [AddCommGroup D] [Module Λ D] (ν : I →₀ Λ) (β : Λ)
    (τ : I → D) : β • evalFinsupp ν τ = evalFinsupp ν fun b => β • τ b := by
  simp only [evalFinsupp, Finsupp.sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun b _ => smul_comm _ _ _

theorem evalFinsupp_sum_smul {Λ I D : Type} [CommRing Λ] [AddCommGroup D] [Module Λ D] {n : ℕ} (ν : I →₀ Λ)
    (s : Fin n → I → Λ) (y : Fin n → D) :
    evalFinsupp ν (fun b => ∑ i, s i b • y i) = ∑ i, evalFinsupp ν (s i) • y i := by
  simp only [evalFinsupp, Finsupp.sum, Finset.smul_sum, Finset.sum_smul, smul_smul, smul_eq_mul]
  exact Finset.sum_comm

end ComplexCriterionCoordChange

open ComplexCriterionCoordChange ComplexRankInequality in
theorem complexCriterion_holds : CxQ := by
  intro Λ I f₁ f₂ f₃ _ _ _ _ S β β' G d₁ d₂ s₂ s₃ u ω h₁ h₂ h₃ h₄ h₅ h₆
  refine ⟨?_, ?_⟩
  · obtain ⟨γ, rfl⟩ := h₄
    exact part1 S β γ d₁ d₂ s₂ s₃ u ω h₁ h₂ h₅ h₆
  · intro Λ' _ _ _ _ _ hne r s hs hsp
    set φ := algebraMap Λ Λ' with hφ
    have hβ : φ β ≠ 0 := by
      obtain ⟨γ, rfl⟩ := h₄
      intro h
      apply hne
      rw [map_mul, h]
      simp
    obtain ⟨w, c, t, hk, hc, hwc, hcb⟩ := exists_annihilator_generator hβ
    let v : Matrix f₁ (Fin r) Λ' := fun j i => evalFinsupp (ω j) (s i)
    have hv : d₁.map φ * v = 0 := by
      ext k i
      have h := (h₆ Λ' (s i) (hs i)).1 k
      simp only [Algebra.smul_def] at h
      rw [Matrix.mul_apply]
      exact h
    have hsp' : Submodule.span Λ' (Set.range fun j i => v j i) = ⊤ := by
      rw [eq_top_iff, ← hsp, Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      have e : (fun i => s i a) = ∑ j, φ (u a j) • fun i => v j i := by
        funext i
        have h := (h₆ Λ' (s i) (hs i)).2 a
        simp only [Algebra.smul_def] at h
        simpa [Finset.sum_apply, v] using h
      change (fun i => s i a) ∈ _
      rw [e]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hex : ∀ i₀ : Fin r, ∃ p : f₁ → Λ', ∑ j, p j • (fun i => v j i) = Pi.single i₀ 1 := fun i₀ =>
      (Submodule.mem_span_range_iff_exists_fun Λ').1 (hsp' ▸ Submodule.mem_top)
    choose P hP using hex
    have hPv : Matrix.of P * v = 1 := by
      ext i₀ i
      have h := congrFun (hP i₀) i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
      rw [Matrix.mul_apply]
      simp only [Matrix.of_apply]
      rw [h, Matrix.one_apply, Pi.single_apply]
      simp [eq_comm]
    have hb : d₁.map φ * s₂.map φ + s₃.map φ * d₂.map φ =
        φ β • (1 : Matrix f₂ f₂ Λ') := by
      rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add φ (map_add φ), h₂]
      ext i j
      simp [Matrix.one_apply, apply_ite φ]
    have key := core hk hc hwc t _ hcb _ _ _ _ hb r v hv _ hPv
    simp only [Nat.card_eq_fintype_card] at h₃
    omega

open ComplexCriterionCoordChange in
theorem qTr_holds : QTr := by
  intro Λ I I' _ _ S S' β G u u' h₁ h₂ h₃
  obtain ⟨⟨n, s', ω', hs', hω'⟩, hr⟩ := h₃
  refine ⟨⟨n, fun i a => evalFinsupp (u a) (s' i), fun i => (ω' i).sum fun b c => c • u' b,
    fun i => h₁ _ (hs' i), ?_⟩, ?_⟩
  · intro D _ _ _ σ hσ a
    obtain ⟨hτ, he⟩ := h₂ D σ hσ
    have h := hω' D _ hτ
    change β • σ a = ∑ i, evalFinsupp (u a) (s' i) • evalFinsupp ((ω' i).sum fun b c => c • u' b) σ
    simp only [evf_sum_smul_eq_evf_evf]
    rw [he a, smul_evalFinsupp, ← evalFinsupp_sum_smul]
    exact congrArg (evalFinsupp (u a)) (funext h)
  · intro Λ' _ _ _ _ _ hne r s hs hsp
    refine hr Λ' hne r (fun i b => evalFinsupp (u' b) (s i)) (fun i => (h₂ Λ' (s i) (hs i)).1) ?_
    rw [eq_top_iff, ← hsp, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    have e : (fun i => s i a) = (u a).sum fun b c => c • fun i => evalFinsupp (u' b) (s i) := by
      funext i
      rw [(h₂ Λ' (s i) (hs i)).2 a]
      simp [evalFinsupp, Finsupp.sum, Finset.sum_apply]
    change (fun i => s i a) ∈ _
    rw [e]
    exact Submodule.sum_mem _ fun b _ =>
      Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)

end FramedDeformation.GreenbergWiles₄
