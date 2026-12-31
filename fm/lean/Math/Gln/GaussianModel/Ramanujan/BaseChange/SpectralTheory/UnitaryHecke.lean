import Gln.GaussianModel.Ramanujan.BaseChange.HeckeOperators

noncomputable section
namespace RamanujanBound.Change.Spectral
open RamanujanBound.Lat MeasureTheory
open scoped InnerProductSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H} {w y : H}

theorem inner_star : ⟪star A y, w⟫_ℂ = ⟪y, A w⟫_ℂ := A.adjoint_inner_left ..

theorem commute_projection {M : Submodule ℂ H} [M.HasOrthogonalProjection] (a : ∀ w ∈ M, A w ∈ M) (b : ∀ w ∈ M, star A w ∈ M) :
    Commute A M.starProjection :=
  ContinuousLinearMap.ext fun w => .symm <| M.eq_starProjection_of_mem_orthogonal (a _ (M.starProjection_apply_mem w)) fun y m => by
    change ⟪y, A w - A _⟫_ℂ = 0
    rw [← map_sub, ← inner_star]; exact M.sub_starProjection_mem_orthogonal w _ (b y m)

theorem mem_of_commute {M : Submodule ℂ H} [M.HasOrthogonalProjection] (c : Commute A M.starProjection) (m : w ∈ M) : A w ∈ M := by
  rw [← M.starProjection_eq_self_iff.2 m, show A (M.starProjection w) = _ from congr($c w)]; exact M.starProjection_apply_mem _

theorem compact_of_kernel {X : Type} [MeasurableSpace X] {μ : Measure X} {A : H →L[ℂ] Lp ℂ 2 μ} {k : X → H →L[ℂ] ℂ} (m : MemLp k 2 μ)
    (e : ∀ w, A w =ᵐ[μ] (k · w)) : IsCompactOperator A := by
  obtain ⟨B, b⟩ : ∃ B : Lp (H →L[ℂ] ℂ) 2 μ →L[ℂ] H →L[ℂ] Lp ℂ 2 μ, ∀ k w, B k w =ᵐ[μ] (k · w) :=
    ⟨((ContinuousLinearMap.apply ℂ ℂ (E := H)).compLpL₂ 2 μ).flip, fun k w => (ContinuousLinearMap.apply ℂ ℂ w).coeFn_compLp k⟩
  rw [show A = B m.toLp from ContinuousLinearMap.ext fun w => Lp.ext <| by
    filter_upwards [e w, b m.toLp w, m.coeFn_toLp] with x p q r using by rw [p, q, r]]
  refine Lp.induction (by simp) (fun k => IsCompactOperator (B k)) (fun c s p q => ?_) (fun _ _ _ _ _ p q => by rw [map_add]; exact p.add q)
    (isClosed_setOfPred_isCompactOperator.preimage B.continuous) _
  rw [show B _ = ContinuousLinearMap.toSpanSingleton ℂ (indicatorConstLp 2 p q.ne (1 : ℂ)) ∘L c from ContinuousLinearMap.ext fun w => Lp.ext ?_]
  · exact (isCompactOperator_of_locallyCompactSpace_dom c).clm_comp (.toSpanSingleton ℂ (indicatorConstLp 2 p q.ne (1 : ℂ)))
  filter_upwards [b (indicatorConstLp 2 p q.ne c) w, indicatorConstLp_coeFn (p := 2) (hs := p) (hμs := q.ne) (c := c),
    indicatorConstLp_coeFn (p := 2) (hs := p) (hμs := q.ne) (c := (1 : ℂ)), Lp.coeFn_smul (c w) (indicatorConstLp 2 p q.ne (1 : ℂ))] with x a b c d
  refine a.trans (.trans ?_ d.symm)
  by_cases h : x ∈ s <;> simp [b, c, h]

def IsUnitary {G : Type} [Group G] (π : G →* H →L[ℂ] H) : Prop := ∀ g, star (π g) = π g⁻¹

variable {n d : ℕ} {h h' : Hecke n} {m m' : ℤ} {O K : Type} [CommRing O] [Field K] [Algebra O K] [IsDomain O] [IsDiscreteValuationRing O]
  [IsFractionRing O K] {π π' : GL (Fin n) K →* H →L[ℂ] H} {k : GL (Fin n) K}

variable (O π) in
def fixed : Submodule ℂ H := ⨅ (k) (_ : k • std O K n = std O K n), (π k - 1).ker

omit [CompleteSpace H] in
theorem mem_fixed : w ∈ fixed O π ↔ ∀ k, k • std O K n = std O K n → π k w = w := by simp [fixed, sub_eq_zero]

omit [CompleteSpace H] in
theorem isClosed_fixed : IsClosed (fixed O π : Set H) := by
  simp only [fixed, Submodule.coe_iInf]; exact isClosed_iInter fun _ => isClosed_iInter fun _ => ContinuousLinearMap.isClosed_ker _

instance : CompleteSpace (fixed O π) := isClosed_fixed.completeSpace_coe

theorem apply_projection (e : k • std O K n = std O K n) : π k ((fixed O π).starProjection w) = (fixed O π).starProjection w :=
  mem_fixed.1 (Submodule.starProjection_apply_mem ..) k e

theorem spherical_inner : Spherical O fun x => ⟪y, π x ((fixed O π).starProjection w)⟫_ℂ := fun k e g => by simp [apply_projection e]

variable [Finite (IsLocalRing.ResidueField O)]

variable (O π h m) in
def op : H →L[ℂ] H := (∑ x ∈ (exists_sum h m O K).choose, (exists_sum h m O K).choose_spec.choose x • π x) * (fixed O π).starProjection

theorem map_op (L : H →L[ℂ] ℂ) : L (op h m O π w) = atOne O h m fun x => L (π x ((fixed O π).starProjection w)) := by
  rw [(exists_sum h m O K).choose_spec.choose_spec.1]; simp [op]

theorem inner_op (g) : ⟪y, π g (op h m O π w)⟫_ℂ = atOne O h m fun x => ⟪y, π (g * x) ((fixed O π).starProjection w)⟫_ℂ := by
  simpa using map_op (innerSL ℂ y ∘L π g)

theorem op_mem : op h m O π w ∈ fixed O π := mem_fixed.2 fun k e => ext_inner_left ℂ fun y => by
  simpa [-map_mul, ← inner_op] using! (spherical_inner.atOne k e 1).trans (inner_op (h := h) (m := m) (π := π) (w := w) (y := y) 1).symm

theorem op_mul : op (h * h') (m + m') O π = op h m O π * op h' m' O π := ContinuousLinearMap.ext fun w => ext_inner_left ℂ fun y => by
  refine (map_op (innerSL ℂ y)).trans (spherical_inner.atOne_mul.trans (.trans ?_ (map_op (innerSL ℂ y)).symm))
  simp only [← inner_op, ContinuousLinearMap.coe_coe, Submodule.starProjection_eq_self_iff.2 op_mem]; rfl

theorem op_comm : Commute (op h m O π) (op h' m' O π) := by rw [commute_iff_eq, ← op_mul, mul_comm, add_comm, op_mul]

theorem op_congr (e : ∀ x, (x • std O K n).level = 0 → π x = π' x) {m : ℕ} (d : HasDegree (n * m) h) : op h m O π = op h m O π' := by
  have : fixed O π = fixed O π' := iInf_congr fun k => iInf_congr fun p => by rw [e k (by simp [p])]
  unfold op
  congr 1
  · exact Finset.sum_congr rfl fun x p => by rw [e x (by simp [(exists_sum h m O K).choose_spec.choose_spec.2 _ d x p])]
  · simp only [this]

namespace IsUnitary
variable (u : IsUnitary π)
include u

theorem star_op (e : HasDegree d h) : star (op h m O π) = op (adjoint h) (d - m) O π := by
  have flip (x y w) : star ⟪y, π x⁻¹ w⟫_ℂ = ⟪w, π x y⟫_ℂ := by rw [← u x, ← inner_star (A := π x)]; exact inner_conj_symm ..
  have proj (h m y w) : ⟪y, op h m O π w⟫_ℂ = atOne O h m fun x => ⟪(fixed O π).starProjection y, π x ((fixed O π).starProjection w)⟫_ℂ := by
    rw [← Submodule.starProjection_eq_self_iff.2 op_mem, ← Submodule.inner_starProjection_left_eq_right]; exact map_op (innerSL ℂ _)
  refine ContinuousLinearMap.ext fun w => ext_inner_left ℂ fun y => ?_
  rw [← inner_conj_symm, inner_star, proj, proj, spherical_inner.atOne_adjoint (fun k e g => star_injective ?_) e]
  · simp only [flip]; rfl
  · simp only [flip]; exact spherical_inner k e g

theorem star_mul_op (e : HasDegree d h) : star (op h m O π) * op h m O π = op (adjoint h * h) d O π := by
  rw [u.star_op e, ← op_mul, sub_add_cancel]

theorem commute_fixed (c : ∀ g, Commute A (π g)) : Commute A (fixed O π).starProjection := by
  have key {A : H →L[ℂ] H} (c : ∀ g, Commute A (π g)) (w) (m : w ∈ fixed O π) : A w ∈ fixed O π :=
    mem_fixed.2 fun k e => congr($(c k) w).symm.trans congr(A $(mem_fixed.1 m k e))
  exact commute_projection (key c) (key fun g => by simpa [u _] using (c g⁻¹).star_star)

theorem commute_op (c : ∀ g, Commute A (π g)) : Commute A (op h m O π) :=
  .mul_right (.sum_right _ _ _ fun x _ => (c x).smul_right _) (u.commute_fixed c)

theorem commute_compact (e : k • std O K n = std O K n) : Commute (π k) (op h m O π) := by
  have : π k⁻¹ * (fixed O π).starProjection = (fixed O π).starProjection :=
    ContinuousLinearMap.ext fun _ => apply_projection (inv_smul_eq_iff.2 e.symm)
  replace := congr(star $this)
  rw [star_mul, u, inv_inv, (isSelfAdjoint_starProjection _).star_eq] at this
  exact (ContinuousLinearMap.ext fun _ => mem_fixed.1 op_mem k e : π k * _ = op h m O π).trans (by rw [op, mul_assoc, this])

end IsUnitary

attribute [irreducible] op fixed

end RamanujanBound.Change.Spectral
