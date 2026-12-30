import Gln.Reciprocity.FontaineMazur.JetTransfer.Curve.Main

open Filter Topology MetricLattice CompleteMetricLattice MeasureTheory Real Set NumberField IsDedekindDomain
open scoped NNReal BigOperators
noncomputable section
namespace FontaineMazurTheory.Transfer
open Cover DeRham Window

variable {F F₁ : Type} [Field F] [NumberField F] [IsGalois ℚ F] [Field F₁] [NumberField F₁] [IsGalois ℚ F₁] [Algebra F F₁]
  {Λ : DepthSpace} {P : PrimeDepths Λ} {G : Ground Λ} {V : FieldDepths P F} {V₁ : FieldDepths P F₁} {X : FiltrationCone F₁}

open AlgEquiv (restrictNormalHom)

open Classical in
variable (V V₁) in
def Refines : Prop := ∀ᶠ p in atTop, ∀ g, V.galois p g = ∑ k with restrictNormalHom F k = g, V₁.galois p k

theorem refines_places (V : FontaineMazurTheory.Places Λ) (σ : F₁ →+* AlgebraicClosure ℚ) :
    Refines (V.field (σ.comp (algebraMap F F₁))) (V.field σ) := by
  filter_upwards [Nat.cofinite_eq_atTop ▸ (Primes.ramified F₁).eventually_cofinite_notMem] with p good g
  convert V.galois_comp σ good g

theorem refines_self : Refines V V := .of_forall fun p g => by
  classical
  simp [AlgEquiv.restrictNormalHom_id, Finset.sum_filter]

omit [IsGalois ℚ F₁] in
theorem smul_algebraMap (k : Gal(F₁/ℚ)) (z : 𝓞 F) :
    k • algebraMap (𝓞 F) (𝓞 F₁) z = algebraMap (𝓞 F) (𝓞 F₁) (restrictNormalHom F k • z) :=
  RingOfIntegers.ext (k.restrictNormal_commutes F z).symm

section Descent
variable {x : Pt Gal(F₁/ℚ) → RealFiltration G.Sub} {κ : ℝ} {s : Gal(F/ℚ) → Gal(F₁/ℚ)} (refines : Refines V V₁)
  (lifts : ∀ γ, restrictNormalHom F (s γ) = γ)
  (fixed : ∀ u k k', restrictNormalHom F k = restrictNormalHom F k' → x ⟨u, k⟩ = x ⟨u, k'⟩)
include refines lifts fixed

theorem IsFunction.descend (h : IsFunction V₁.galois.toPlaces x) : IsFunction V.galois.toPlaces fun y => x ⟨y.u, s y.sheet⟩ where
  uniformContinuous γ := h.uniformContinuous (s γ)
  congruent γ ε pos := by
    classical
    filter_upwards [h.congruent (s γ) ε pos, refines] with p hp eq g u
    simp only [PlaceDepths.toPlaces_above_singleton] at hp ⊢
    rw [eq, Finset.smul_sum, defect, pairing_sum_depth (fun k _ => smul_nonneg (exp_nonneg u) (V₁.galois.nonneg p k))
      fun _ _ _ _ ne => Depth.smul_inf_smul_eq_zero (V₁.galois.disjoint p ne) (exp_nonneg u) (exp_nonneg u),
      size_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k mem => le_of_eq_of_le (congrArg (defect (exp u • V₁.galois p k) (x ⟨u, s γ⟩)) (fixed _ _ (k * s γ) ?_)) (hp k u)
    simp [lifts, (Finset.mem_filter.1 mem).2]

theorem IsMoving.descend (h : IsMoving V₁.galois.toPlaces κ x) : IsMoving V.galois.toPlaces κ fun y => x ⟨y.u, s y.sheet⟩ :=
  ⟨h.toIsFunction.descend refines lifts fixed, fun _ => h.val_step _, h.pos, fun γ => h.height (s γ)⟩

end Descent

theorem Plane.onCurve_subfield [Registers G] (W : ReceivesPaths X G V₁) (ℓ : ℕ) [Fact ℓ.Prime] (refines : Refines V V₁)
    (Q : Form Gal(F/ℚ)) (z₀ : 𝓞 F) {δ₀ : Λ} {p : ℕ} {b : ℝ} (pos : 0 < δ₀) (le : δ₀ ≤ b • P p) :
    (Plane.pencil W ℓ).OnCurve δ₀ (Short.filter G V.galois.toPlaces Q) Short.unit Short.jets
      fun γ => algebraMap (𝓞 F) (𝓞 F₁) (γ • z₀) := by
  intro κ a δ ν a' δ' ε hκ ha hδ hν ha' hδ' hε
  choose s lifts using AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := F) F₁
  obtain ⟨z, conj⟩ : ∃ z, ∀ k : Gal(F₁/ℚ), k • z = algebraMap (𝓞 F) (𝓞 F₁) (restrictNormalHom F k • z₀) :=
    ⟨_, fun k => smul_algebraMap k z₀⟩
  have h := (isMoving_movingAt W ℓ z hκ).descend refines lifts fun u k k' eq => by simp only [movingAt, windowAt, conj, eq]
  have steep := (isFunction_windowAt W ℓ z hκ isSupportedIn_steep isLow_steep).descend refines lifts fun u k k' eq => by
    simp only [windowAt, conj, eq]
  have above {t : ℝ} (ht : 0 < t) : t • δ₀ ≤ (t * b) • P p := mul_smul t b (P p) ▸ smul_le_smul_of_nonneg_left le ht.le
  have positive {t : ℝ} (ht : 0 < t) : 0 < t • δ₀ := (smul_nonneg ht.le pos.le).lt_of_ne' (smul_ne_zero ht.ne' pos.ne')
  have zero (x r) : weight ((windowAt W ℓ κ z (Plane.steep ℓ) x).truncate r) ((movingAt W ℓ κ z x).step 0) = 0 := by
    have := weight_truncate_m_A (ℓ := ℓ) W (κ * exp x.u) (.some (x.sheet • z)) ((exp x.u).toNNReal * r)
    rw [← (smul_movingAt W ℓ z hκ x).2, ← RealFiltration.smul_truncate, weight, EuclideanCone.inner_smul_right] at this
    rw [step_movingAt W ℓ z hκ, zero_mul]
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  rw [Short.eventually_iff]
  filter_upwards [h.eventually_generates Q 1 ha (positive hδ) (above hδ) hε,
    h.eventually_generates Q ν ha' (positive hδ') (above hδ') hε,
    h.eventually_follows Q steep (fun _ => zero _) 1 ha hε, self_mem_nhdsWithin] with η h1 h2 h3 η0
  filter_upwards [exists_of_choices (h1.and (h2.and h3)), eventually_gt_atTop (η * (Fintype.card Gal(F/ℚ) * a))] with d all lt S hS
  refine ⟨Short.isJets hS.toIsPrecurve 1 η0 lt, ?_⟩
  simpa only [step_movingAt W ℓ z hκ, exp_log hν, log_one, exp_zero, mul_one, zero_mul, pencil_A, pencil_m, A, m,
    windowAt, add_zero, conj, lifts] using all S hS

end FontaineMazurTheory.Transfer
