import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.GroupTheory.NoncommCoprod

set_option autoImplicit false

open Matrix Filter Topology Function
open Matrix.GeneralLinearGroup (det)

noncomputable section
namespace SectionsAndComplements.Close.Gu.Grp
section
variable {N Γ Δ G : Type} [Group N] [Group Γ] [Group Δ] [Group G] (i : N →* Γ) (q : Γ →* G) (χ : N →* ℂˣ)

structure Exact : Prop where
  inj : Injective i
  onto : Surjective q
  ker (γ) : q γ = 1 ↔ ∃ n, i n = γ

def Splits (β : Γ → ℂˣ) (c : G → G → ℂˣ) : Prop := (∀ n γ, β (i n * γ) = χ n * β γ) ∧ ∀ γ δ, β (γ * δ) = c (q γ) (q δ) * (β γ * β δ)

abbrev sc (m : ℕ) : ℂˣ →* GL (Fin m) ℂ := GeneralLinearGroup.scalar _

theorem sc_mul {m : ℕ} (a : ℂˣ) (A : GL (Fin m) ℂ) : (sc m a * A).val = (a : ℂ) • A.val := (smul_eq_diagonal_mul _ _).symm

theorem continuous_sc (m : ℕ) : Continuous (sc m) := Continuous.units_map _ (continuous_pi fun _ => continuous_id).matrix_diagonal

theorem continuous_det {X : Type} [TopologicalSpace X] {r : X → GL (Fin 1) ℂ} (h : Continuous r) : Continuous fun x => det (r x) :=
  GeneralLinearGroup.continuous_det.comp h

omit [Group G] in
theorem stable {m : ℕ} (ρ : Δ →* GL (Fin m) ℂ) (P : G → GL (Fin m) ℂ) {p : Δ → G} (hp : Surjective p) (h : ∀ γ, ∃ a, ρ γ = sc m a * P (p γ)) (W : Submodule ℂ (Fin m → ℂ)) :
    (∀ γ, ∀ v ∈ W, (ρ γ).val *ᵥ v ∈ W) ↔ ∀ g, ∀ v ∈ W, ((Subgroup.closure (Set.range P)).subtype g).val *ᵥ v ∈ W := by
  refine ⟨fun s g v hv => ?_, fun s γ v hv => ?_⟩
  · obtain ⟨⟨a, γ⟩, e⟩ : g.1 ∈ ((sc m).noncommCoprod ρ fun a γ => (commute_iff_eq _ _).2 (GeneralLinearGroup.scalar_commute a _)).range := by
      refine (Subgroup.closure_le _).2 ?_ g.2
      rintro _ ⟨x, rfl⟩
      obtain ⟨γ, rfl⟩ := hp x
      obtain ⟨a, e⟩ := h γ
      exact ⟨(a⁻¹, γ), by rw [MonoidHom.noncommCoprod_apply, e, map_inv, inv_mul_cancel_left]⟩
    rw [Subgroup.subtype_apply, ← e, MonoidHom.noncommCoprod_apply, sc_mul, smul_mulVec]
    exact W.smul_mem _ (s γ v hv)
  · obtain ⟨a, e⟩ := h γ
    rw [e, sc_mul, smul_mulVec]
    exact W.smul_mem _ (s ⟨_, Subgroup.subset_closure ⟨_, rfl⟩⟩ v hv)

theorem circle [Finite G] {c : G → G → ℂˣ} (co : ∀ x y z, c x y * c (x * y) z = c y z * c x (y * z)) : ∃ (a : G → ℂˣ) (u : G → G → Circle),
    (∀ x y, (u x y).toUnits = c x y * a (x * y) / (a x * a y)) ∧ ∀ x y z, u x y * u (x * y) z = u y z * u x (y * z) := by
  have := Fintype.ofFinite G
  have root (w : ℂˣ) : ∃ a : ℂˣ, a ^ Fintype.card G = w := by
    obtain ⟨a, e⟩ := IsAlgClosed.exists_pow_nat_eq (w : ℂ) (Fintype.card_pos (α := G))
    exact ⟨Units.mk0 a fun h => w.ne_zero (by rw [← e, h, zero_pow Fintype.card_ne_zero]), Units.ext (by simpa using e)⟩
  choose a ha using fun g => root (∏ z, c g z)
  have one (x y) : (c x y * a (x * y) / (a x * a y)) ^ Fintype.card G = 1 := by
    rw [div_pow, mul_pow, mul_pow, ha, ha, ha, div_eq_one, ← Equiv.prod_comp (Equiv.mulLeft y) (c x), ← Finset.prod_mul_distrib, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun z _ => (co x y z).trans (mul_comm _ _)
  obtain ⟨u, hu⟩ : ∃ u : G → G → Circle, ∀ x y, (u x y : ℂ) = (c x y * a (x * y) / (a x * a y)).val :=
    ⟨fun x y => ⟨_, mem_sphere_zero_iff_norm.2 (Complex.norm_eq_one_of_pow_eq_one (congrArg Units.val (one x y)) Fintype.card_ne_zero)⟩, fun _ _ => rfl⟩
  refine ⟨a, u, fun x y => Units.ext (hu x y), fun x y z => Circle.ext ?_⟩
  rw [Circle.coe_mul, Circle.coe_mul, hu, hu, hu, hu, ← div_eq_iff_eq_mul'.2 (co x y z), mul_assoc x]
  push_cast
  field_simp

variable {i q χ} {β β' : Γ → ℂˣ} {c c' : G → G → ℂˣ} (E : Exact i q)
include E

theorem Exact.over {γ δ : Γ} (h : q γ = q δ) : ∃ n, γ = i n * δ := ((E.ker (γ * δ⁻¹)).1 (by simp [h])).imp fun n e => by simp [e]

theorem Exact.q_i (n) : q (i n) = 1 := (E.ker _).2 ⟨n, rfl⟩

theorem Exact.sect : ∃ (s : G → Γ) (n : G → G → N), (∀ g, q (s g) = g) ∧ ∀ g h, s g * s h = i (n g h) * s (g * h) := by
  choose s hs using E.onto
  choose n hn using fun g h => E.over (γ := s g * s h) (δ := s (g * h)) (by simp [hs])
  exact ⟨s, n, hs, hn⟩

theorem Exact.splits (inv : ∀ γ n n', γ * i n = i n' * γ → χ n = χ n') {s : G → Γ} {n : G → G → N} (hs : ∀ g, q (s g) = g)
    (hn : ∀ g h, s g * s h = i (n g h) * s (g * h)) : ∃ β, Splits i q χ β fun g h => χ (n g h) := by
  choose ν hν using fun γ => E.over (hs (q γ)).symm
  have key (m g) : ν (i m * s g) = m := by
    have := hν (i m * s g)
    rw [map_mul q, E.q_i, one_mul, hs] at this
    exact (E.inj (mul_right_cancel this)).symm
  refine ⟨fun γ => χ (ν γ), fun m γ => ?_, fun γ δ => ?_⟩ <;> beta_reduce
  · rw [← map_mul χ, ← key (m * ν γ) (q γ), map_mul i, mul_assoc, ← hν]
  · obtain ⟨m, hm⟩ := E.over (γ := s (q γ) * i (ν δ)) (δ := s (q γ)) (by simp [E.q_i])
    have e : γ * δ = i (ν γ * m * n (q γ) (q δ)) * s (q γ * q δ) := by
      rw [map_mul i, map_mul i, mul_assoc, ← hn, mul_assoc, ← mul_assoc (i m), ← hm, mul_assoc, ← hν δ, ← mul_assoc, ← hν γ]
    rw [e, key, map_mul, map_mul, inv _ _ _ hm, mul_comm]

theorem Exact.cocycle (h : Splits i q χ β c) (x y z) : c x y * c (x * y) z = c y z * c x (y * z) := by
  obtain ⟨x, rfl⟩ := E.onto x
  obtain ⟨y, rfl⟩ := E.onto y
  obtain ⟨z, rfl⟩ := E.onto z
  have := congrArg β (mul_assoc x y z)
  simp only [h.2, map_mul] at this
  refine mul_right_cancel (b := β x * β y * β z) ?_
  simpa only [mul_comm, mul_left_comm, mul_assoc] using this

theorem Exact.compare (h : Splits i q χ β c) (h' : Splits i q χ β' c') : ∃ b : G → ℂˣ, ∀ x y, c' x y * (b x * b y) = c x y * b (x * y) := by
  obtain ⟨s, -, hs, -⟩ := E.sect
  obtain ⟨b, hb⟩ : ∃ b : G → ℂˣ, ∀ γ, β' γ = b (q γ) * β γ := ⟨fun g => β' (s g) / β (s g), fun γ => by
    obtain ⟨n, e⟩ := E.over (hs (q γ)).symm
    rw [congrArg β e, congrArg β' e, h.1, h'.1, mul_left_comm, div_mul_cancel]⟩
  refine ⟨b, fun x y => mul_right_cancel (b := β (s x) * β (s y)) ?_⟩
  have := h'.2 (s x) (s y)
  simp only [hb, h.2, map_mul, hs] at this
  simpa only [mul_comm, mul_left_comm, mul_assoc] using this.symm

theorem Exact.move (h : Splits i q χ β c) {b : G → ℂˣ} (hb : ∀ x y, c' x y * (b x * b y) = c x y * b (x * y)) : Splits i q χ (fun γ => b (q γ) * β γ) c' :=
  ⟨fun n γ => by simp only [map_mul, E.q_i, one_mul, h.1, mul_left_comm], fun γ δ => by
    beta_reduce
    rw [h.2, map_mul, ← mul_assoc, mul_comm (b _), ← hb, mul_assoc, mul_mul_mul_comm]⟩

variable [Finite G] [TopologicalSpace N] [CompactSpace N] [TopologicalSpace Δ] [IsTopologicalGroup Δ] [T2Space Δ] (θ : Γ ≃* Δ) (hθ : Continuous fun n => θ (i n))
include hθ

theorem Exact.continuous {Y : Type} [TopologicalSpace Y] (f : Γ → Y) (hf : ∀ γ, Continuous fun n => f (i n * γ)) : Continuous fun γ => f (θ.symm γ) := by
  obtain ⟨s, -, hs, -⟩ := E.sect
  let _ : TopologicalSpace G := ⊥
  have := discreteTopology_bot G
  refine (IsQuotientMap.of_surjective_continuous (f := fun p : N × G => θ (i p.1) * θ (s p.2)) (fun γ => ?_)
    (continuous_prod_of_discrete_right.2 fun g => hθ.mul_const (θ (s g)))).continuous_iff.2 (continuous_prod_of_discrete_right.2 fun g => by simpa using hf (s g))
  obtain ⟨n, e⟩ := E.over (hs (q (θ.symm γ))).symm
  exact ⟨(n, _), (map_mul θ _ _).symm.trans ((congrArg θ e.symm).trans (θ.apply_symm_apply γ))⟩

theorem Exact.lift (hχ : Continuous χ) (h : Splits i q χ β c) {m : ℕ} {P : G → GL (Fin m) ℂ} (hP : ∀ x y, (P x * P y).val = (c x y : ℂ) • (P (x * y)).val) :
    ∃ ρ : Δ →* GL (Fin m) ℂ, Continuous ρ ∧ (∀ n, (ρ (θ (i n))).val = (χ n : ℂ) • 1) ∧ ∀ γ, ∃ a, ρ γ = sc m a * P (q (θ.symm γ)) := by
  let ρ : Γ →* GL (Fin m) ℂ := .mk' (fun γ => sc m (β γ) * P (q γ)) fun γ δ => Units.ext (by
    rw [Units.val_mul (_ * _), sc_mul, sc_mul, sc_mul, smul_mul_smul_comm, ← Units.val_mul (P _), hP, smul_smul, h.2, map_mul, mul_comm (c _ _)]; rfl)
  have e (n γ) : ρ (i n * γ) = sc m (χ n) * ρ γ := show sc m (β _) * P (q _) = _ by rw [h.1, map_mul, map_mul, E.q_i, one_mul, mul_assoc]; rfl
  refine ⟨ρ.comp θ.symm.toMonoidHom, E.continuous θ hθ ρ fun γ => ?_, fun n => ?_, fun γ => ⟨_, rfl⟩⟩
  · simp only [e]
    exact ((continuous_sc m).comp hχ).mul_const _
  · change (ρ (θ.symm _)).val = _
    rw [θ.symm_apply_apply, ← mul_one (i n), e, map_one, sc_mul, Units.val_one]

theorem Exact.tate (T : ∀ u : Δ → Δ → Circle, Continuous (uncurry u) → (∀ x y z, u x y * u (x * y) z = u y z * u x (y * z)) →
      ∃ b : Δ → Circle, Continuous b ∧ ∀ x y, u x y * b (x * y) = b x * b y) (co : ∀ x y z, c x y * c (x * y) z = c y z * c x (y * z)) :
    ∃ r : N →* GL (Fin 1) ℂ, Continuous r ∧ (∀ γ n n', γ * i n = i n' * γ → r n = r n') ∧ ∃ β, Splits i q (det.comp r) β c := by
  obtain ⟨a, u, hu, cu⟩ := circle co
  let _ : TopologicalSpace G := ⊥
  have := discreteTopology_bot G
  have cq := E.continuous θ hθ q fun γ => by simpa only [map_mul, E.q_i] using continuous_const
  obtain ⟨b, cb, hb⟩ := T (fun x y => u (q (θ.symm x)) (q (θ.symm y))) ((continuous_of_discreteTopology (f := uncurry u)).comp (cq.prodMap cq))
    fun x y z => by simp only [map_mul, cu]
  obtain ⟨β, cβ, h⟩ : ∃ β : Γ → ℂˣ, Continuous (fun n => β (i n)) ∧ ∀ γ δ, β (γ * δ) = c (q γ) (q δ) * (β γ * β δ) := by
    refine ⟨fun γ => (a (q γ) * (b (θ γ)).toUnits)⁻¹, ?_, fun γ δ => Units.ext ?_⟩
    · simp only [E.q_i]
      exact (((Units.isEmbedding_val₀.continuous_iff.2 continuous_subtype_val : Continuous Circle.toUnits).comp (cb.comp hθ)).const_mul _).inv
    · simp only [map_mul, eq_div_iff_mul_eq''.2 (hb (θ γ) (θ δ)), map_div, hu, θ.symm_apply_apply]
      push_cast
      field_simp
  have l (n γ) : β (i n * γ) = β (i n) / β 1 * β γ := by
    have := h 1 γ
    rw [one_mul, map_one, ← mul_assoc, right_eq_mul] at this
    rw [h, E.q_i, eq_inv_of_mul_eq_one_left this, div_eq_inv_mul, mul_assoc]
  have r (n γ) : β (γ * i n) = β (i n) / β 1 * β γ := by
    have := h γ 1
    rw [mul_one, map_one, mul_comm (β γ), ← mul_assoc, right_eq_mul] at this
    rw [h, E.q_i, eq_inv_of_mul_eq_one_left this, div_eq_inv_mul, mul_assoc, mul_comm (β γ)]
  refine ⟨(sc 1).comp (.mk' (fun n => β (i n) / β 1) fun n n' => by rw [map_mul, l, mul_div_assoc]), (continuous_sc 1).comp (cβ.div' continuous_const),
    fun γ n n' e => congrArg (sc 1) (mul_right_cancel ((r n γ).symm.trans ((congrArg β e).trans (l n' γ)))), β, fun n γ => ?_, h⟩
  rw [l, MonoidHom.comp_apply, MonoidHom.comp_apply, GeneralLinearGroup.det_scalar, Fintype.card_fin, pow_one]
  rfl
end

variable {E F L M : Type} [Field E] [Field F] [Field L] [Field M] [Algebra F L] [Algebra E M]

theorem continuous_conj [Algebra.IsIntegral F L] (θ : Gal(L/F) →* Gal(M/E)) (J : L ≃+* M) (c : ∀ g z, θ g (J z) = J (g z)) : Continuous θ := by
  refine continuous_of_continuousAt_one θ fun s hs => ?_
  rw [map_one, krullTopology_mem_nhds_one_iff] at hs
  obtain ⟨D, _, hD⟩ := hs
  let b := Module.finBasis E D
  have near : ∀ᶠ g in 𝓝 (1 : Gal(L/F)), ∀ i, g ∈ MulAction.stabilizer Gal(L/F) (J.symm (b i)) :=
    eventually_all.2 fun i => (stabilizer_isOpen_of_isIntegral _).mem_nhds (one_mem _)
  refine mem_map.2 (mem_of_superset near fun g hg => hD ((IntermediateField.mem_fixingSubgroup_iff ..).2 fun x hx => ?_))
  have e : (θ g).toLinearMap ∘ₗ D.val.toLinearMap = D.val.toLinearMap := b.ext fun i =>
    (congrArg (θ g) (J.apply_symm_apply _).symm).trans ((c g _).trans ((congrArg J (hg i)).trans (J.apply_symm_apply _)))
  exact LinearMap.congr_fun e ⟨x, hx⟩

variable [Algebra E F] [Algebra E L] [IsScalarTower E F L]

theorem restrict_iff [Normal E F] (s : Gal(L/E)) (g : Gal(F/E)) : AlgEquiv.restrictNormalHom F s = g ↔ ∀ a, s (algebraMap F L a) = algebraMap F L (g a) :=
  AlgEquiv.ext_iff.trans (forall_congr' fun a => by rw [← s.restrictNormal_commutes F a, (algebraMap F L).injective.eq_iff]; rfl)

theorem galois [Normal E F] [Normal E L] : Exact (AlgEquiv.restrictScalarsHom E : Gal(L/F) →* Gal(L/E)) (AlgEquiv.restrictNormalHom F) :=
  ⟨AlgEquiv.restrictScalarsHom_injective E, AlgEquiv.restrictNormalHom_surjective L, fun γ => (restrict_iff γ 1).trans
    ⟨fun h => ⟨AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) h, rfl⟩, fun ⟨n, e⟩ => e ▸ n.commutes⟩⟩

variable (F) in
theorem chart (J : L ≃ₐ[E] M) : ∃ (k : IntermediateField E M) (_ : F ≃+* k) (θ : Gal(L/F) ≃* k.fixingSubgroup), ∀ g z, (θ g).1 (J z) = J (g z) := by
  let f := J.toAlgHom.comp (IsScalarTower.toAlgHom E F L)
  let φ : Gal(L/F) →* Gal(M/E) := J.autCongr.toMonoidHom.comp (AlgEquiv.restrictScalarsHom E)
  have h (g z) : φ g (J z) = J (g z) := congrArg (fun y => J (g y)) (J.symm_apply_apply z)
  refine ⟨f.fieldRange, f.equivFieldRange.toRingEquiv, (MonoidHom.ofInjective (f := φ) (J.autCongr.injective.comp (AlgEquiv.restrictScalarsHom_injective E))).trans
    (.subgroupCongr (Subgroup.ext fun γ => ?_)), h⟩
  rw [IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨?_, fun e => ⟨AlgEquiv.ofRingEquiv (f := (J.autCongr.symm γ).toRingEquiv) fun a => J.symm_apply_eq.2 (e _ ⟨a, rfl⟩), J.autCongr.apply_symm_apply γ⟩⟩
  rintro ⟨g, rfl⟩ _ ⟨a, rfl⟩
  exact (h g _).trans (congrArg J (g.commutes a))

end SectionsAndComplements.Close.Gu.Grp
