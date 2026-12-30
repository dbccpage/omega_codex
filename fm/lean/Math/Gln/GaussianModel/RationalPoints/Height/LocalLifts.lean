import Gln.GaussianModel.RationalPoints.Height.LinearSystemDegrees

noncomputable section
namespace GaussianFoundations.Points.Height
open Submodule
variable {k : Type} [Field k] {ι κ μ : Type} {L : Lin} [World L] [Module k L.M] [Scalars k L] {P : Point k L} {σ : ι → M k → k}
  {E : M k → Submodule k (ι → k)} {F : M k → Submodule k (κ → k)} {G : M k → Submodule k (μ → k)} {U : Submodule k (M k → k)}

def emb (κ : Type) (σ : ι → M k → k) (p : M k) : (κ → k) →ₗ[k] κ × ι → k := .pi fun a => σ a.2 p • .proj a.1

theorem emb_apply (p w a) : emb κ σ p w a = σ a.2 p * w a.1 := rfl

theorem range_emb (p) : LinearMap.range (emb κ σ p) = familySum₂ fun _ => ray σ p := by
  ext v; simp [mem_ray, Classical.skolem, funext_iff, emb_apply, mul_comm]

def Lifts (U : Submodule k (M k → k)) (f : (ι → k) →ₗ[k] κ → k) (E : M k → Submodule k (ι → k)) (F : M k → Submodule k (κ → k)) (S : M k → k) : Prop :=
  ∃ A : M k → (κ → k) →ₗ[k] ι → k, (∀ w i, (A · w i) ∈ U) ∧ (∀ p w, A p w ∈ E p) ∧ ∀ p, ∀ w ∈ F p, f (A p w) = S p • w

variable [Finite ι] [Finite κ] [Finite μ]

theorem exists_factor {μ : Type} (A : M k → (κ → k) →ₗ[k] μ → k) (h : ∀ w i, (A · w i) ∈ span k (Set.range σ)) :
    ∃ B : (κ × ι → k) →ₗ[k] μ → k, ∀ p w, B (emb κ σ p w) = A p w := by
  classical
  have := Fintype.ofFinite ι; have := Fintype.ofFinite κ
  choose c hc using fun a i => (mem_span_range_iff_exists_fun k).1 (h (Pi.single a 1) i)
  refine ⟨.pi fun i => ∑ a, ∑ j, c a i j • .proj (a, j), fun p w => funext fun i => ?_⟩
  conv_rhs => rw [pi_eq_sum_univ' w]
  simp [emb_apply, ← fun a => congrFun (hc a i) p, Finset.mul_sum, mul_comm, mul_left_comm]

variable [Ground k]

theorem Free.subbundle_emb (h : Free (span k (Set.range σ))) : Subbundle fun p => LinearMap.range (emb κ σ p) := by
  simp only [range_emb]; exact .subbundle_familySum fun _ => h.subbundle

theorem pull_piSubmodule_const (P : Point k L) (h : Subbundle E) : P (fun p => familySum₂ fun _ : κ => E p) = (P E).right κ := P.toL.apply_dpi_eq_pi fun _ => h

variable (hP : Bdl (P line))
include hP

theorem ht_emb (h : Free (span k (Set.range σ))) :
    ht (P fun p => LinearMap.range (emb κ σ p)) = Nat.card κ * (plain k L).system P (span k (Set.range σ)) := by
  simp only [range_emb]; rw [pull_piSubmodule_const P h.subbundle, ht_right (bundle_pull_of_line hP _), Gauge.system_eq _ hP h rfl]; rfl

theorem ht_image (φ : (ι → k) →ₗ[k] κ → k) (hE : Subbundle E) (hF : Subbundle F) (e : ∀ p, (E p).map φ = F p) : ht (P F) ≤ ht (P E) := by
  convert ht_scalarMap_le (matrixOf φ) (bundle_pull_of_line hP E)
  exact SetLike.coe_injective (P.image _ (isBundle_iff.2 hE) (isBundle_iff.2 hF) fun p => by simp [← e]).symm

theorem exists_fibre (φ : (ι → k) →ₗ[k] μ → k) (ψ : (κ → k) →ₗ[k] μ → k) (hE : Subbundle E) (hF : Subbundle F) (hG : Subbundle G)
    (e : ∀ p, (E p).map φ ⊔ (F p).map ψ = G p) :
    ∃ (ν : Type) (_ : Finite ν) (Z : M k → Submodule k (ν → k)) (α : (ν → k) →ₗ[k] ι → k) (β : (ν → k) →ₗ[k] κ → k), Subbundle Z ∧
      (∀ p, ∀ z ∈ Z p, α z ∈ E p ∧ β z ∈ F p ∧ φ (α z) = ψ (β z)) ∧ (∀ p, ∀ v ∈ E p, ∀ w ∈ F p, φ v = ψ w → ∃ z ∈ Z p, α z = v ∧ β z = w) ∧
      ht (P Z) + ht (P G) ≤ ht (P E) + ht (P F) := by
  let f := (matrixOf φ).fromCols (-matrixOf ψ)
  have onto p : (submoduleDirectSum (E p) (F p)).map (actₗ k f) = G p := by
    rw [← e]; ext x; simp only [mem_sup, mem_map, mem_submoduleDirectSum]; constructor
    · rintro ⟨z, m, rfl⟩; exact ⟨_, ⟨_, m.1, rfl⟩, _, ⟨_, neg_mem m.2, rfl⟩, by simp [f]⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨Sum.elim v (-w), ⟨hv, neg_mem hw⟩, by simp only [f, actₗ_apply, act_fromCols, Sum.elim_inl, Sum.elim_inr]; simp [-Pi.neg_apply]⟩
  refine ⟨ι ⊕ κ, inferInstance, _, .funLeft k k .inl, .funLeft k k .inr, (hE.subbundle_directSum hF).ker hG f onto,
    fun p z m => ⟨m.1.1, m.1.2, by simpa [f, add_neg_eq_zero, LinearMap.funLeft, Function.comp_def] using m.2⟩, fun p v hv w hw e => ⟨Sum.elim v w, by simp [f, hv, hw, e], rfl, rfl⟩, ?_⟩
  rw [← ht_prod (bundle_pull_of_line hP E) (bundle_pull_of_line hP F), ← P.prod (G := fun p => submoduleDirectSum (E p) (F p)) (isBundle_iff.2 hE) (isBundle_iff.2 hF) fun _ _ => .rfl]
  exact (plain k L).pull_exact hP f (isBundle_iff.2 (hE.subbundle_directSum hF)) (isBundle_iff.2 hG) (fun p => congrArg SetLike.coe (onto p)) fun _ _ => .rfl

theorem ht_le_of_lifts (f : (ι → k) →ₗ[k] κ → k) (hE : Subbundle E) (hF : Subbundle F) (e : ∀ p, (E p).map f = F p) {S T : M k → k}
    (hU : Free U) (hS : S ∈ U) (hT : T ∈ U) (lS : Lifts U f E F S) (lT : Lifts U f E F T) (h₁ : Free (span k (Set.range ![S, T])))
    (h₂ : Free (span k (Set.range ![S * S, S * T, T * T]))) :
    ht (P E) ≤ ht (P fun p => E p ⊓ LinearMap.ker f) + ht (P F) + Nat.card κ * (3 * (plain k L).system P U -
      (plain k L).system P (span k (Set.range ![S, T])) - (plain k L).system P (span k (Set.range ![S * S, S * T, T * T]))) := by
  obtain ⟨τ, _, σ, rfl, -⟩ := (plain k L).exists_system P hU
  obtain ⟨A, mA, iA, fA⟩ := lS; obtain ⟨B, mB, iB, fB⟩ := lT
  obtain ⟨A', hA⟩ := exists_factor A mA; obtain ⟨B', hB⟩ := exists_factor B mB
  have mul {S} (h : S ∈ span k (Set.range σ)) : ∃ S' : (κ × τ → k) →ₗ[k] κ → k, ∀ p w, S' (emb κ σ p w) = S p • w :=
    exists_factor (S · • .id) fun w i => by convert smul_mem _ (w i) h; simp [mul_comm]
  obtain ⟨S', hS⟩ := mul hS; obtain ⟨T', hT⟩ := mul hT
  have unit (p) : ∃ u v, S p * u + T p * v = 1 := by
    obtain n | n := Fin.exists_fin_two.1 (h₁.exists_ne p)
    exacts [⟨(S p)⁻¹, 0, by simpa using mul_inv_cancel₀ n⟩, ⟨0, (T p)⁻¹, by simpa using mul_inv_cancel₀ n⟩]
  have inF {p v} (h : v ∈ E p) : f v ∈ F p := e p ▸ mem_map_of_mem h
  have hΛ := hU.subbundle_emb (κ := κ)
  obtain ⟨ν₀, _, Z₀, α, β, b₀, m₀, x₀, d₀⟩ := exists_fibre hP (μ := Unit) 0 0 hΛ hΛ (.const ⊥) (by simp)
  obtain ⟨ν₁, _, Z₁, ε, π₁, b₁, m₁, x₁, d₁⟩ := exists_fibre hP .id (S' ∘ₗ α + T' ∘ₗ β) hF b₀ (.const ⊤) fun p => eq_top_iff'.2 fun w => by
    obtain ⟨u, v, e⟩ := unit p
    obtain ⟨z, m, ea, eb⟩ := x₀ p _ ⟨u • w, rfl⟩ _ ⟨v • w, rfl⟩ rfl
    exact mem_sup_right ⟨z, m, by simp only [LinearMap.add_apply, LinearMap.comp_apply, ea, eb, hS, hT, smul_smul, ← add_smul, e, one_smul]⟩
  have pair {p z} (m : z ∈ Z₁ p) : ∃ a b, α (π₁ z) = emb κ σ p a ∧ β (π₁ z) = emb κ σ p b ∧ S p • a + T p • b ∈ F p := by
    obtain ⟨h, m, q⟩ := m₁ p z m
    obtain ⟨⟨a, ea⟩, ⟨b, eb⟩, -⟩ := m₀ p _ m
    exact ⟨a, b, ea.symm, eb.symm, by simp [← ea, ← eb, hS, hT] at q; exact q ▸ h⟩
  obtain ⟨ψ, hψ⟩ := exists_factor (σ := σ) (emb κ ![S, T]) fun w i => by
    convert smul_mem (span k (Set.range σ)) (w i.1) (x := ![S, T] i.2) (by generalize i.2 = j; fin_cases j <;> assumption); simp [emb_apply, mul_comm]
  let φ : (ν₁ → k) →ₗ[k] κ × Fin 2 → k := .pi fun i => .proj i.1 ∘ₗ ![(f ∘ₗ A' - S') ∘ₗ β, (S' - f ∘ₗ A') ∘ₗ α] i.2 ∘ₗ π₁
  have hφ {p z a b} (ea : α (π₁ z) = emb κ σ p a) (eb : β (π₁ z) = emb κ σ p b) (c) :
      φ z = emb κ ![S, T] p c ↔ f (A p b) - S p • b = S p • c ∧ S p • a - f (A p a) = T p • c := by
    simp [funext_iff, φ, ea, eb, hA, hS, emb_apply, forall_and]
  have third {p z} (m : z ∈ Z₁ p) : ∃ c, φ z = emb κ ![S, T] p c := by
    obtain ⟨a, b, ea, eb, m⟩ := pair m
    obtain ⟨u, v, e⟩ := unit p
    have q := fA p _ m; simp only [map_add, map_smul] at q
    refine ⟨u • (f (A p b) - S p • b) + v • (S p • a - f (A p a)), (hφ ea eb _).2 ⟨?_, ?_⟩⟩
    · linear_combination (norm := module) v • q - e • (f (A p b) - S p • b)
    · linear_combination (norm := module) -u • q - e • (S p • a - f (A p a))
  obtain ⟨ν₂, _, Z₂, π₂, γ, b₂, m₂, x₂, d₂⟩ := exists_fibre hP φ ψ b₁ hΛ h₁.subbundle_emb fun p => by
    rw [← LinearMap.range_comp, show ψ ∘ₗ _ = _ from LinearMap.ext (hψ p), sup_eq_right]
    rintro _ ⟨z, m, rfl⟩; exact (third m).imp fun _ => Eq.symm
  have triple {p a b} (m : S p • a + T p • b ∈ F p) : ∃ z ∈ Z₂ p, α (π₁ (π₂ z)) = emb κ σ p a ∧ β (π₁ (π₂ z)) = emb κ σ p b := by
    obtain ⟨z, h, ea, eb⟩ := x₀ p _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ rfl
    obtain ⟨z, h', -, rfl⟩ := x₁ p _ m z h (by simp [ea, eb, hS, hT])
    obtain ⟨c, q⟩ := third h'
    obtain ⟨z, h'', rfl, -⟩ := x₂ p z h' _ ⟨c, rfl⟩ (by rw [q, hψ])
    exact ⟨z, h'', ea, eb⟩
  obtain ⟨g, hg⟩ : ∃ g : (ν₂ → k) →ₗ[k] ι → k, ∀ p, ∀ z ∈ Z₂ p, g z ∈ E p ∧ f (g z) = S' (α (π₁ (π₂ z))) + T' (β (π₁ (π₂ z))) := by
    refine ⟨(A' ∘ₗ α + B' ∘ₗ β) ∘ₗ π₁ ∘ₗ π₂ + B' ∘ₗ γ, fun p z m => ?_⟩
    obtain ⟨m, ⟨c, ec⟩, q⟩ := m₂ p z m
    obtain ⟨a, b, ea, eb, m⟩ := pair m
    rw [← ec, hψ, hφ ea eb] at q
    simp only [LinearMap.add_apply, LinearMap.comp_apply, ea, eb, ← ec, hA, hB, hS, hT]
    refine ⟨add_mem (add_mem (iA ..) (iB ..)) (iB ..), ?_⟩
    obtain ⟨u, v, e⟩ := unit p
    have := fB p (b + c) (by
      convert add_mem (smul_mem _ u (inF (iA p b))) (smul_mem _ v (sub_mem m (inF (iA p a)))) using 1
      linear_combination (norm := module) -u • q.1 - v • q.2 - e • (b + c))
    simp only [map_add] at this ⊢; linear_combination (norm := module) this - q.2
  have hK : Subbundle fun p => E p ⊓ LinearMap.ker f := by
    have q : actₗ k (matrixOf f) = f := LinearMap.ext (by simp)
    exact q ▸ hE.ker hF (matrixOf f) (q.symm ▸ e)
  obtain ⟨ν₃, _, Z₃, π₃, _, b₃, m₃, x₃, d₃⟩ := exists_fibre hP g .id b₂ hK hE fun p => by
    rw [map_id]; refine le_antisymm (sup_le (map_le_iff_le_comap.2 fun z m => (hg p z m).1) inf_le_left) fun x m => ?_
    obtain ⟨u, v, e⟩ := unit p
    have q : S p • u • f x + T p • v • f x = f x := by simp only [smul_smul, ← add_smul, e, one_smul]
    obtain ⟨z, h, ea, eb⟩ := triple (q.symm ▸ inF m)
    exact mem_sup.2 ⟨g z, mem_map_of_mem h, x - g z, ⟨sub_mem m (hg p z h).1, by
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, (hg p z h).2, ea, eb, hS, hT, q, sub_self]⟩, by simp⟩
  let ρ : (ν₃ → k) →ₗ[k] κ × Fin 3 → k := .pi fun i => .proj i.1 ∘ₗ ![-S' ∘ₗ β, S' ∘ₗ α, T' ∘ₗ α] i.2 ∘ₗ π₁ ∘ₗ π₂ ∘ₗ π₃
  have hρ {p z w} (ea : α (π₁ (π₂ (π₃ z))) = emb κ σ p (T p • w)) (eb : β (π₁ (π₂ (π₃ z))) = emb κ σ p (-S p • w)) :
      ρ z = emb κ ![S * S, S * T, T * T] p w := by
    ext ⟨i, j⟩; fin_cases j <;> simp [ρ, ea, eb, hS, hT, emb_apply] <;> ring
  have d₄ := ht_image hP ρ b₃ h₂.subbundle_emb fun p => le_antisymm
    (by
      rintro _ ⟨z, m, rfl⟩
      obtain ⟨m, ⟨-, o⟩, q⟩ := m₃ p z m
      obtain ⟨a, b, ea, eb, -⟩ := pair (m₂ p _ m).1
      replace o : S p • a + T p • b = 0 := by rw [← hS, ← hT, ← ea, ← eb, ← (hg p _ m).2, q]; exact o
      obtain ⟨u, v, e⟩ := unit p
      refine ⟨v • a - u • b, (hρ (ea.trans (congrArg _ ?_)) (eb.trans (congrArg _ ?_))).symm⟩
      · linear_combination (norm := module) u • o - e • a
      · linear_combination (norm := module) v • o - e • b)
    (by
      rintro _ ⟨w, rfl⟩
      have q : S p • T p • w + T p • -S p • w = 0 := by module
      obtain ⟨z, h, ea, eb⟩ := triple (q.symm ▸ zero_mem (F p))
      obtain ⟨z, h', rfl, -⟩ := x₃ p z h _ ⟨(hg p z h).1, (hg p z h).2.trans (by rw [ea, eb, hS, hT, q])⟩ rfl
      exact ⟨z, h', hρ ea eb⟩)
  simp only [ht_emb hP hU, ht_emb hP h₁, ht_emb hP h₂, pull_bot, Point.pull_top, ht_bot, ht_top] at d₀ d₁ d₂ d₄
  linarith

end GaussianFoundations.Points.Height
