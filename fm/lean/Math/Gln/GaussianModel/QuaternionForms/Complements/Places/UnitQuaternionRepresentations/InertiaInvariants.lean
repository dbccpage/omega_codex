import Gln.GaussianModel.QuaternionForms.Complements.Places.UnitQuaternionRepresentations.Representations

noncomputable section
set_option maxSynthPendingDepth 3
namespace QuaternionForms.Text.Spins
open Complex Spin MeasureTheory Module Factors TensorProduct
variable {G V W : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {π : Representation ℂ G V}

theorem unitary_tprod {ρ : Representation ℂ G W} (u : IsUnitaryRep π) (v : IsUnitaryRep ρ) : IsUnitaryRep (V := V ⊗[ℂ] W) (π.tprod ρ) := by
  refine ⟨fun g => (mapIsometry ⟨π g, u.norm g⟩ ⟨ρ g, v.norm g⟩).norm_map, fun x => ?_⟩
  induction x with
  | tmul x y => exact (mkL ℂ V W).continuous₂.comp₂ (u.continuous x) (v.continuous y)
  | add x y a b => simpa only [map_add] using a.fun_add b

variable [FiniteDimensional ℂ V]

def withSpin (π : Representation ℂ G V) (u : G →* S3) (n : ℕ) : Representation ℂ G (V ⊗[ℂ] Tensors n) := π.tprod ((spin n).comp u)

omit [TopologicalSpace G] in
theorem trace_withSpin (u n g) : (withSpin π u n g).trace ℂ _ = (π g).trace ℂ V * spinChar n (u g) :=
  (LinearMap.trace_tensorProduct' ..).trans (congrArg _ (trace_spin n _))

omit [TopologicalSpace G] in
theorem finrank_fixed_le {u : G →* S3} {N : Subgroup G} (l : circle ≤ N.map u) (n : ℕ) :
    finrank ℂ (Representation.invariants ((withSpin π u n).comp N.subtype)) ≤ finrank ℂ V := by
  obtain ⟨τ, m, e⟩ := l ⟨.exp 1, rfl⟩
  have inj : Function.Injective fun k : ℤ => (Circle.exp 1).1 ^ k := fun a b e => by
    obtain ⟨k, e⟩ := Circle.exp_eq_exp.1 (show Circle.exp (a * 1) = .exp (b * 1) by simp only [Circle.exp_intCast_mul]; exact Circle.ext e)
    by_contra n
    exact (irrational_pi.intCast_mul (m := k * 2) (by rintro h; simp_all)).ne_int (a - b) (by push_cast; linarith)
  generalize Circle.exp 1 = z at e inj
  let C := equivFinsuppOfBasisRight (M := V) (weights n)
  have diag (y k) : (weights n).repr (spin n (ofCircle z) y) k = z.1 ^ (n - 2 * k.1 : ℤ) * (weights n).repr y k := congr($((weights n).ext
    (f₁ := (weights n).coord k ∘ₗ spin n (ofCircle z)) (f₂ := z.1 ^ (n - 2 * k.1 : ℤ) • (weights n).coord k) fun i => by
      by_cases h : i = k <;> simp [spin_weights, h]) y)
  have act (x k) : C (withSpin π u n τ x) k = z.1 ^ (n - 2 * k.1 : ℤ) • π τ (C x k) := by
    induction x with
    | tmul x y => simp [C, withSpin, e, diag, mul_smul]
    | add x y a b => simp [a, b]
  refine LinearMap.finrank_le_finrank_of_injective (f := (∑ k, Finsupp.lapply k ∘ₗ C.toLinearMap) ∘ₗ Submodule.subtype _)
    ((injective_iff_map_eq_zero _).2 fun x h => Subtype.ext (C.map_eq_zero_iff.1 (Finsupp.ext fun k => ?_)))
  refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1 ((End.eigenspaces_iSupIndep (π τ)).comp (f := fun k : Fin (n + 1) => (z.1 ^ (n - 2 * k.1 : ℤ))⁻¹)
    fun a b e => by have := inj (inv_injective e); omega) .univ (C x) (fun k _ => ?_) (by simpa using h) k (by simp)
  exact End.mem_eigenspace_iff.2 ((eq_inv_smul_iff₀ (zpow_ne_zero _ z.coe_ne_zero)).2 ((act x k).symm.trans (congrArg (C · k) (x.2 ⟨τ, m⟩))))

omit [TopologicalSpace G] [FiniteDimensional ℂ V] in
open Classical in
theorem finrank_diagonal {ι : Type} [Fintype ι] (b : Basis ι ℂ V) {c : ι → G → ℂ} (e : ∀ i g, π g (b i) = c i g • b i) :
    finrank ℂ π.invariants = Finset.card {i | ∀ g, c i g = 1} := by
  rw [← Fintype.card_subtype, ← finrank_span_eq_card (b.linearIndependent.comp (Subtype.val (p := fun i => ∀ g, c i g = 1)) Subtype.val_injective)]
  refine congrArg (fun U : Submodule ℂ V => finrank ℂ U) (le_antisymm (fun x m => ?_) (Submodule.span_le.2 (Set.range_subset_iff.2 fun i g => by simp [e, i.2])))
  rw [Set.range_comp, b.mem_span_image]
  refine fun i n => ⟨⟨i, fun g => mul_left_injective₀ (Finsupp.mem_support_iff.1 n) ?_⟩, rfl⟩
  simpa [m g] using congr($(b.ext (f₁ := c i g • b.coord i) (f₂ := b.coord i ∘ₗ π g) fun k => by by_cases h : k = i <;> simp [e, h]) x)

omit [TopologicalSpace G] [FiniteDimensional ℂ V] in
theorem finrank_toInvariants (N : Subgroup G) [N.Normal] : finrank ℂ (π.toInvariants N).invariants = finrank ℂ π.invariants :=
  LinearEquiv.finrank_eq ⟨⟨⟨fun x => ⟨x.1.1, fun g => congrArg Subtype.val (x.2 g)⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩,
    fun x => ⟨⟨x.1, fun g => x.2 g⟩, fun g => Subtype.ext (x.2 g)⟩, fun _ => rfl, fun _ => rfl⟩

variable [MeasurableSpace G] [Scaled G]

theorem exists_eq_exp_mul_pos (ψ : G →* Circle) (c : Continuous ψ) (t : ∀ σ, pos σ = 0 → ψ σ = 1) : ∃ β, ∀ σ, ψ σ = .exp (β * pos σ) := by
  have same {σ τ : G} (e : pos σ = pos τ) : ψ σ = ψ τ := div_eq_one.1 ((map_div ..).symm.trans (t _ (by simp [e])))
  obtain l | ⟨ℓ, h⟩ := Scaled.line_or_cyclic G
  · have e (σ) : ψ (Function.surjInv l (pos σ)) = ψ σ := same (Function.surjInv_eq l _)
    obtain ⟨β, f⟩ := real_char (ψ <| Function.surjInv l ·) ((isProperMap_pos.isClosedMap.isQuotientMap continuous_pos l).continuous_iff.2 (c.congr fun σ => (e σ).symm))
      (l.forall₂.2 fun σ τ => by simp only [← pos_mul, e, map_mul])
    exact ⟨β, fun σ => (e σ).symm.trans (f _)⟩
  obtain ⟨θ, e⟩ := h.exists_frobenius
  refine ⟨(ψ θ).1.arg / ℓ, fun σ => ?_⟩
  obtain ⟨k, f : _ * _ = _⟩ := h.range_eq.le ⟨σ, rfl⟩
  rw [same (τ := θ ^ k) (σ := σ) (by simp [e, f]), ← f, mul_left_comm, div_mul_cancel₀ _ h.pos.ne', Circle.exp_intCast_mul, Circle.exp_arg, map_zpow]

theorem exists_waves (u : IsUnitaryRep π) (t : ∀ σ, pos σ = 0 → ∀ x, π σ x = x) :
    ∃ (b : Basis (Fin (finrank ℂ V)) ℂ V) (β : Fin (finrank ℂ V) → ℝ), ∀ i σ, π σ (b i) = exp (β i * pos σ * I) • b i := by
  let S := {x : V | ∃ β : ℝ, ∀ σ, π σ x = exp (β * pos σ * I) • x}
  suffices h : ⊤ ≤ Submodule.span ℂ S by
    let b := (Basis.ofSpan h).reindex ((Basis.ofSpan h).indexEquiv (finBasis ℂ V))
    choose β e using fun i => show b i ∈ S from Basis.ofSpan_subset h (by simp [b])
    exact ⟨b, β, e⟩
  refine (Submodule.orthogonal_eq_bot_iff.1 (by_contra fun n => ?_)).ge
  let _ : CommGroup (G ⧸ inertia G) := { mul_comm := QuotientGroup.mk_surjective.forall₂.2 fun σ τ => QuotientGroup.eq.2 (by simp; ring) }
  have : Representation.IsTrivial (π.comp (inertia G).subtype) := ⟨fun σ => LinearMap.ext (t σ σ.2)⟩
  have st (σ) : Submodule.span ℂ S ≤ (Submodule.span ℂ S).comap (π σ) := Submodule.span_le.2 fun x ⟨β, e⟩ =>
    show π σ x ∈ Submodule.span ℂ S from e σ ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, e⟩)
  obtain ⟨ψ, x, c, m, ne, e⟩ := exists_eigen (π := π.ofQuotient (inertia G)) ⟨QuotientGroup.mk_surjective.forall.2 u.norm,
    fun x => (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 (u.continuous x)⟩ (.id _) continuous_id
    (QuotientGroup.mk_surjective.forall.2 fun σ x (m : x ∈ (Submodule.span ℂ S)ᗮ) y k =>
      show inner ℂ y (π σ x) = 0 by rw [← u.inner σ⁻¹, π.inv_self_apply, m _ (st _ k)]) n
  obtain ⟨β, f⟩ := exists_eq_exp_mul_pos (ψ.comp (QuotientGroup.mk' _)) (c.comp continuous_quot_mk) fun σ z => (congrArg ψ ((QuotientGroup.eq_one_iff σ).2 z)).trans ψ.map_one
  exact ne (inner_self_eq_zero.1 (m x (Submodule.subset_span ⟨β, fun σ => (e σ).trans (by rw [show ψ σ = _ from f σ]; simp)⟩)))

theorem exists_waves_fixed (u : IsUnitaryRep π) : ∃ (b : Basis (Fin (finrank ℂ (Representation.invariants (π.comp (inertia G).subtype)))) ℂ _) (β : _ → ℝ),
    ∀ i σ, π.toInvariants (inertia G) σ (b i) = exp (β i * pos σ * I) • b i :=
  exists_waves (unitary_sub u) fun σ z x => Subtype.ext (x.2 ⟨σ, z⟩)

end QuaternionForms.Text.Spins
