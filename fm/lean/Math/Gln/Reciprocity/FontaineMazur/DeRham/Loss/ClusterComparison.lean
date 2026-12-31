import Gln.Reciprocity.FontaineMazur.DeRham.Loss.LinearCombinations

noncomputable section

open Filter Topology RealFiltration Discrete CatZeroCone EuclideanCone FontaineMazurTheory.Registers FontaineMazurTheory.Registers.Point Finset
open scoped BigOperators NNReal

namespace FontaineMazurTheory.DeRham.Loss

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {V Z Ω β Γ Γ' : Type} [AddCommGroup V] [Finite V] [Finite Z] [Nonempty Z]
  [Finite Ω] [Nonempty Ω] [Fintype β] [Nonempty β] [Fintype Γ] [Nonempty Γ] [Fintype Γ'] [Nonempty Γ'] {ϖ : Λ} {A Δ Δ' Δ₁ : ℝ} {μ : ℝ≥0}

def Pulls (A : ℝ) (L : (Γ → RealFiltration G.Sub) → ℝ) (B : (β → RealFiltration G.Sub) → ℝ) (π : Γ → β → Γ) : Prop :=
  IsTame A fun y => L y - 𝔼 γ, B fun b => y (π γ b)

theorem Pulls.extend {L : (Γ → RealFiltration G.Sub) → ℝ} {B} {π : Γ → β → Γ} (h : Pulls A L B π) : Pulls A (extend L) (extend B) π := by
  have e {a} {y : Γ → RealFiltration G.Sub} (p : ∀ γ, (y γ).IsBounded a) (γ) := extend_eq (g := B) fun b => p (π γ b)
  exact ⟨h.1, fun ha p q le => by simpa only [extend_eq p, extend_eq q, e p, e q] using h.2 ha p q le⟩

theorem loss_coneAdd_neg (L : Energy G Γ ϖ Δ) {x : Γ → Point G Ω} (fin : ∀ γ, height (x γ).filt ≠ ⊤) (pos : 0 < μ) :
    L (μ • fun γ => (x γ ∔ block G Ω (-1)).filt) = L (μ • fun γ => (x γ).filt) := by
  have ht (x : Point G Ω) (c : ℝ) : height (x ∔ block G Ω c).filt ≤ height x.filt :=
    (height_coneAdd_le x.filt (block G Ω c).filt).trans (by rw [htLE_zero_iff.1 (htLE_block c), add_zero])
  have back (γ) : x γ ∔ block G Ω (-1) ∔ block G Ω 1 = x γ := G.points.coneAdd_neg_whole _
  have same (γ) : height (x γ ∔ block G Ω (-1)).filt = height (x γ).filt := (ht ..).antisymm (by simpa only [back] using ht (x γ ∔ block G Ω (-1)) 1)
  have le {x : Γ → Point G Ω} (fin : ∀ γ, height (x γ).filt ≠ ⊤) (c : ℝ) := Energy.FiltrationFunctionalLECost.height_add_le
    (PointFunctionalLE.fixed (L := L) (μ := μ) (x := x) ⟨_, fun γ => htLE_toReal (fin γ), le_rfl⟩ pos (htLE_block c))
  have one := le fin (-1)
  have two := le (fun γ => (same γ).trans_ne (fin γ)) 1
  simp only [back, same, add_le_add_iff_left, Real.toNNReal_coe] at one two
  exact mul_left_cancel₀ (div_pos (size_pos L.isEnergy.pos) pos).ne' (one.antisymm two)

theorem Pulls.abs_sub_le {L : Energy G Γ ϖ Δ} {B : Energy G β ϖ Δ₁} {π : Γ → β → Γ} (h : Pulls A L B π) {f : Γ → Z → V} {f' : β → Z → V}
    (symmetric : ∀ γ, ∃ σ : V ≃+ V, ∀ b z, σ (f' b z) = f (π γ b) z) {α : Point G Z} (on : OnSample α) (fin : height α.filt ≠ ⊤) (pos : 0 < μ) :
    |L (μ • fun γ => (lift (f γ) α).filt) - B (μ • fun b => (lift (f' b) α).filt)| ≤ 2 * A * μ ^ 2 * (‖α‖ ^ 2 + Real.log (Nat.card Z)) := by
  have fin (f : Z → V) := (on.height_lift f).trans_ne fin
  have each (γ) : B (fun b => (μ • fun γ => (lift (f γ) α ∔ block G _ (-1)).filt) (π γ b)) = B (μ • fun b => (lift (f' b) α).filt) := by
    obtain ⟨σ, hσ⟩ := symmetric γ
    refine (loss_coneAdd_neg B (fun b => fin (f (π γ b))) pos).trans (.trans ?_ (B.perm ((Placement.std _ 0).perm (σ.toEquiv.prodCongr (.refl Z))) _))
    rw [smul_comm]
    congr 2; funext b
    rw [Pi.smul_apply, ← filt_relabel_perm, relabel_lift (f' := f (π γ b)) _ fun v z => by simp [hσ]]
  have nonneg := Real.log_natCast_nonneg (Nat.card Z)
  have := IsTame.abs_extend_sub_le h (y := 0) (y' := μ • fun γ => (lift (f γ) α ∔ block G _ (-1)).filt)
    (ε := μ * √(2 * (‖α‖ ^ 2 + Real.log (Nat.card Z)))) le_rfl (fun _ => isInterleaved_self 0 le_rfl) fun γ =>
      (EuclideanCone.norm_smul μ _).trans_le (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (norm_lift_neg (f γ) α)) μ.2)
  rw [extend_of_continuous (by simp only [expect_eq_sum_div_card]; fun_prop)] at this
  simp only [each, loss_coneAdd_neg L (fun γ => fin (f γ)) pos, Fintype.expect_const, L.zero, Pi.zero_apply, B.fixed, sub_zero] at this
  refine this.trans_eq ?_
  linear_combination A * μ ^ 2 * Real.sq_sqrt (show 0 ≤ 2 * (‖α‖ ^ 2 + Real.log (Nat.card Z)) by positivity)

variable {K K' T : Type} [Group K] [DistribMulAction K V] {N k : ℕ} [NeZero N] {χ : K' → ZMod N} {ψ : K' → T} {C C' : ℝ}

theorem compares_of_pulls {L : Energy G Γ ϖ Δ} {L' : Energy G Γ' ϖ Δ'} {B : Energy G β ϖ Δ₁} (hk : 0 < k) {s : Γ → K} {s' : Γ' → K'}
    {π : Γ → β → Γ} {π' : Fin k → Γ' → β → Γ'} (pulls : Pulls A L B π) (pulls' : ∀ i, Pulls A L' B (π' i)) {c : β → K}
    {κ : Fin k → β → ZMod N} (symm : ∀ γ, ∃ g, ∀ b, s (π γ b) = c b * g) (symm' : ∀ i γ, ∃ u : (ZMod N)ˣ, ∀ b, χ (s' (π' i γ b)) = u * κ i b)
    (relations : ∀ n : β → ℤ, (∀ i, ∑ b, n b * κ i b = 0) → ∀ v : V, ∑ b, n b • (c b)⁻¹ • v = 0) {τ : T} (same : ∀ γ, ψ (s' γ) = τ) :
    Compares V χ ψ k (4 * A * k ^ 2) (fun y => L fun γ => y (s γ)) fun y => L' fun γ => y (s' γ) := by
  intro Z m _ _ _ e ξ α g μ (on : OnSample α) fin
  obtain rfl | pos := eq_zero_or_pos μ
  · simp [RealFiltration.zero_smul, Energy.fixed]
  have down := le_of_abs_le <| pulls.abs_sub_le (f := fun γ z => (s γ)⁻¹ • ∑ j, e z j • ξ j) (f' := fun b z => ∑ j, e z j • (c b)⁻¹ • ξ j)
    (fun γ => (symm γ).elim fun g h => ⟨DistribMulAction.toAddEquiv V g⁻¹, fun b z => by
      simp only [DistribMulAction.toAddEquiv_apply, h, mul_inv_rev, mul_smul, Finset.smul_sum, smul_comm (c b)⁻¹ (e z _)]⟩)
    (on.onSample_nnreal_smul k) (by rw [filt_smul, height_smul]; finiteness) pos
  have up (i) := neg_le_of_abs_le <| (pulls' i).abs_sub_le (μ := k * μ) (f := fun γ z j => χ (s' γ) * e z j) (f' := fun b z j => κ i b * e z j)
    (fun γ => (symm' i γ).elim fun u h => ⟨DistribMulAction.toAddEquiv _ u, fun b z => by ext; simp [h, Units.smul_def, mul_assoc]⟩) on fin (by positivity)
  have middle := loss_lift_le (L := B) hk (t := fun b j => (c b)⁻¹ • ξ j) (fun n h j => relations n h _) e on fin pos fun i => neg_le_sub_iff_le_add.1 (up i)
  have moved := L'.perm (g τ) ((k * μ) • fun γ => (lift (fun z j => χ (s' γ) * e z j) α).filt)
  rw [smul_comm] at moved
  simp only [Pi.smul_def, same, EuclideanCone.norm_smul, NNReal.coe_mul, NNReal.coe_natCast] at down middle moved ⊢
  have := pulls.1
  have := Real.log_natCast_nonneg (Nat.card Z)
  linarith [mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) (show (1 : ℝ) ≤ k from mod_cast hk)) (show 0 ≤ A * μ ^ 2 * Real.log (Nat.card Z) by positivity)]

namespace Compares

variable {L : (K → RealFiltration G.Sub) → ℝ} {L' : (K' → RealFiltration G.Sub) → ℝ} {ι ι' : Type}

theorem mono (h : Compares V χ ψ k C L L') (le : C ≤ C') : Compares V χ ψ k C' L L' := by
  intro Z m _ _ _ e ξ α g μ on fin
  have := Real.log_natCast_nonneg (Nat.card Z)
  exact (h e ξ α g μ on fin).trans (by gcongr)

theorem div (h : Compares V χ ψ k C L L') {r : ℝ} (hr : 0 ≤ r) : Compares V χ ψ k (C / r) (L · / r) (L' · / r) :=
  fun e ξ α g μ on fin => (div_le_div_of_nonneg_right (h e ξ α g μ on fin) hr).trans_eq (by ring)

theorem expect [Fintype ι] [Nonempty ι] [Fintype ι'] [Nonempty ι'] {L : ι → (K → RealFiltration G.Sub) → ℝ}
    {L' : ι' → (K' → RealFiltration G.Sub) → ℝ} (h : ∀ i i', Compares V χ ψ k C (L i) (L' i')) :
    Compares V χ ψ k C (fun y => 𝔼 i, L i y) fun y => 𝔼 i, L' i y :=
  fun e ξ α g μ on fin => expect_le univ_nonempty fun i _ => sub_le_iff_le_add.1 <|
    le_expect univ_nonempty fun i' _ => sub_le_iff_le_add.2 (h i i' e ξ α g μ on fin)

theorem sum {s : Finset ι} {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) {L : ι → (K → RealFiltration G.Sub) → ℝ}
    {L' : ι → (K' → RealFiltration G.Sub) → ℝ} (h : ∀ i ∈ s, Compares V χ ψ k C (L i) (L' i)) :
    Compares V χ ψ k ((∑ i ∈ s, w i) * C) (fun y => ∑ i ∈ s, w i * L i y) fun y => ∑ i ∈ s, w i * L' i y := by
  intro Z m _ _ _ e ξ α g μ on fin
  simp only [sum_mul, ← sum_add_distrib]
  exact sum_le_sum fun i hi => (mul_le_mul_of_nonneg_left (h i hi e ξ α g μ on fin) (hw i hi)).trans_eq (by ring)

end Compares

end FontaineMazurTheory.DeRham.Loss
