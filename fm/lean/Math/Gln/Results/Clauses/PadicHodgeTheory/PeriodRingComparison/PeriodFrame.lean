import Gln.Results.Clauses.PadicHodgeTheory.PeriodRingComparison.InvariantsAgree
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodRingComparison.CompatibilityAtEll

set_option autoImplicit false

noncomputable section

open TensorProduct Matrix Filter Topology FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters FontaineMazurTheory.Local.Parameters.AtEll

namespace MainClauses.ArithmeticGeometry.Ring.WordsLocal

open Same ReciprocityAllWeights.LocalGlobalCompatibility

variable {ℓ : ℕ} [Fact ℓ.Prime] {n : ℕ}

local notation "𝕜" => PadicAlgCl ℓ
local notation "𝔹" => AtEll.PeriodRing ℓ

theorem span_top {B B' : Type} [CommRing B] [CommRing B'] (γ : B →+* B') {s : Set (Fin n → B)} {s' : Set (Fin n → B')}
    (h : ∀ d ∈ s, (fun a => γ (d a)) ∈ s') (top : Submodule.span B s = ⊤) : Submodule.span B' s' = ⊤ := by
  have all (d) (mem : d ∈ Submodule.span B s) : (fun a => γ (d a)) ∈ Submodule.span B' s' := by
    induction mem using Submodule.span_induction with
    | mem d m => exact Submodule.subset_span (h d m)
    | zero => exact (funext fun _ => map_zero γ : _ = (0 : Fin n → B')) ▸ zero_mem _
    | add x y _ _ hx hy => exact (funext fun a => map_add γ (x a) (y a) : _ = (fun a => γ (x a)) + fun a => γ (y a)) ▸ add_mem hx hy
    | smul c x _ hx => exact (funext fun a => map_mul γ c (x a) : _ = γ c • fun a => γ (x a)) ▸ Submodule.smul_mem _ _ hx
  rw [eq_top_iff, ← (Pi.basisFun B' (Fin n)).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  convert all (Pi.single i 1) (top.ge Submodule.mem_top) using 1
  refine iff_of_eq (congrArg (· ∈ Submodule.span B' s') (funext fun a => ?_))
  rw [Pi.basisFun_apply, Pi.apply_single (fun _ => γ) fun _ => map_zero γ, map_one]

variable {L : PadicHodge.PadicCoeffField ℓ} {ρ : PadicHodge.Γ ℓ → GL (Fin n) (PadicAlgCl ℓ)}

theorem nonempty_equiv {j} (S : PeriodRingInvariantsAgree (ℓ := ℓ) j) (rep : IsRep L ρ) (A : Admissibility L ρ) : Nonempty (GaussRingInvariants L ρ ≃ₗ[𝕜] FontaineDst L ρ) := by
  obtain ⟨J, -, inj, -, -, same⟩ := S
  exact ⟨(Submodule.equivMapOfInjective (J.toLinearMap.compLeft (Fin n)) (fun _ _ e => funext fun a => inj (congrFun e a)) _).trans
    ((LinearEquiv.ofEq _ _ (same n L ρ rep)).trans (Submodule.equivMapOfInjective _ A.overK_le.1 _).symm)⟩

theorem mem_one {y : Fin n → 𝔹} : y ∈ GaussRingInvariants L 1 ↔ ∀ g ∈ L.fixingSubgroup, ∀ a, act g (y a) = y a := by
  simp [mem_DGauss, Fixed, Matrix.one_apply]

variable (L ρ) in
structure IsFree (η : 𝔹) (Z : Matrix (Fin n) (Fin n) 𝔹) : Prop where
  idem : η * η = η
  fixed : ∀ g ∈ L.fixingSubgroup, act g η = η ∧ Fixes (fun g => (ρ g).val) g Z
  free : ∀ y ∈ GaussRingInvariants L 1, η • Z *ᵥ y = 0 → η • y = 0

theorem IsFree.frob [FiniteDimensional 𝕜 (GaussRingInvariants (n := n) L 1)] {η Z} (h : IsFree L ρ η Z) : IsFree L ρ (frob ℓ η) (Z.map (frob ℓ)) := by
  refine ⟨by rw [← map_mul, h.idem], fun g m => ⟨by rw [← frob_act, (h.fixed g m).1], ?_⟩, fun y mem zero => ?_⟩
  · have := congrArg (·.map (AtEll.frob ℓ)) (h.fixed g m).2
    simp only [map_mul_alg, map_up] at this
    exact (congrArg _ (Matrix.ext fun _ _ => (frob_act ..).symm)).trans this
  obtain ⟨y, mem', e⟩ := exists_frob_eq mem
  obtain rfl := funext e
  have := h.free y mem' (funext fun a => frob_injective <| by
    have := congrFun zero a
    simpa [mulVec, dotProduct] using this)
  funext a
  simpa using congrArg (AtEll.frob ℓ) (congrFun this a)

theorem exists_injective {η : ℕ → 𝔹} (top : ∀ J : Ideal 𝔹, (∀ a, η a ∈ J) → 1 ∈ J) (part : ∀ a, ∃ Z, IsFree L ρ (η a) Z) :
    ∃ f : GaussRingInvariants (n := n) L 1 →ₗ[𝕜] GaussRingInvariants L ρ, Function.Injective f := by
  have step (k) : ∃ Z : Matrix (Fin n) (Fin n) 𝔹, (∀ g ∈ L.fixingSubgroup, Fixes (fun g => (ρ g).val) g Z) ∧
      ∀ y ∈ GaussRingInvariants L 1, Z *ᵥ y = 0 → ∀ a < k, η a • y = 0 := by
    induction k with
    | zero => exact (part 0).imp fun Z h => ⟨fun g m => (h.fixed g m).2, fun _ _ _ _ lt => absurd lt (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨Y, fixes, free⟩ := ih
      obtain ⟨Z, h⟩ := part k
      refine ⟨η k • Z + (1 - η k) • Y, fun g m => ?_, fun y mem zero => ?_⟩
      · rw [Fixes, Matrix.map_add _ (map_add _), map_smul_alg, map_smul_alg, map_sub, map_one, (h.fixed g m).1, Matrix.mul_add, Matrix.mul_smul,
          Matrix.mul_smul, (h.fixed g m).2, fixes g m]
      rw [add_mulVec, smul_mulVec, smul_mulVec] at zero
      have first : η k • Z *ᵥ y = 0 := by
        have := congrArg (η k • ·) zero
        simpa only [smul_add, smul_smul, h.idem, mul_sub, mul_one, sub_self, zero_smul, add_zero, smul_zero] using this
      have last := h.free y mem first
      rw [first, zero_add, ← mulVec_smul, sub_smul, last, sub_zero, one_smul] at zero
      exact fun a lt => (Nat.lt_succ_iff_lt_or_eq.1 lt).elim (free y mem zero a) fun e => e ▸ last
  obtain ⟨k, hk⟩ := top
    { carrier := {c | ∃ k, ∀ y : Fin n → 𝔹, (∀ a < k, η a • y = 0) → c • y = 0}
      add_mem' := fun ⟨k, h⟩ ⟨k', h'⟩ => ⟨max k k', fun y e => by
        rw [add_smul, h y fun a lt => e a (lt_max_of_lt_left lt), h' y fun a lt => e a (lt_max_of_lt_right lt), add_zero]⟩
      zero_mem' := ⟨0, fun _ _ => zero_smul ..⟩
      smul_mem' := fun c x ⟨k, h⟩ => ⟨k, fun y e => by rw [smul_assoc, h y e, smul_zero]⟩ }
    fun a => ⟨a + 1, fun y e => e a a.lt_succ_self⟩
  obtain ⟨Z, fixes, free⟩ := step k
  have into : ∀ y ∈ GaussRingInvariants (n := n) L 1, Z.mulVecLin.restrictScalars 𝕜 y ∈ GaussRingInvariants L ρ := fun y mem => mem_DGauss.2 fun g m =>
    (weilAction_iff (M := fun g => (ρ g).val)).1 <| fixes_iff.2 <| by
      have : (replicateCol Unit y).map (act g) = replicateCol Unit y := Matrix.ext fun a _ => mem_one.1 mem g m a
      change Fixes _ g (replicateCol Unit (Z *ᵥ y))
      rw [Fixes, replicateCol_mulVec, map_mul_alg, this, ← Matrix.mul_assoc, fixes g m]
  refine ⟨LinearMap.restrict _ into, (injective_iff_map_eq_zero _).2 fun y zero => Subtype.ext ?_⟩
  exact (one_smul 𝔹 _).symm.trans (hk y (free y y.2 (congrArg Subtype.val zero)))

variable (w : St_words ℓ) {j} (S : PeriodRingInvariantsAgree (ℓ := ℓ) j)
  (A : ∀ (n : ℕ) (K : PadicHodge.PadicCoeffField ℓ) (ρ : PadicHodge.Γ ℓ → GL (Fin n) (PadicAlgCl ℓ)), IsRep K ρ → Admissibility K ρ)
  {I f Φ} (G : Descent.Generates (ℓ := ℓ) ⊤ I f Φ) {Z : Matrix (Fin n) (Fin n) (PeriodRing ℓ)}
  (free : ∀ η ∈ constants ℓ, value ℓ η = 1 → ∀ y : Fin n → PadicAlgCl ℓ, η • (Z * up (replicateCol Unit y)) = 0 → y = 0)
include w S A G free

theorem isSemistable (rep : IsRep L ρ) (fixes : ∀ g ∈ L.fixingSubgroup, Fixes (fun g => (ρ g).val) g Z) : IsSemistable L ρ := by
  have := rep.finite
  have one : IsRep (n := n) L 1 := ⟨this, fun _ _ _ _ => (mul_one _).symm, continuousOn_const⟩
  have trivial : IsSemistable (E := 𝕜) (n := n) L 1 := (A n L 1 one).semistable.2.1.2 ((w.adm n L 1).2.1.2 ⟨one, 1, fun g _ => by
    rw [Pi.one_apply, Units.val_one, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_one _ (map_zero _) (map_one _), mul_one]⟩)
  obtain ⟨e⟩ := nonempty_equiv S rep (A n L ρ rep)
  obtain ⟨e'⟩ := nonempty_equiv S one (A n L 1 one)
  have := (A n L ρ rep).finite.2.1
  have := (A n L 1 one).finite.2.1
  have := e.symm.finiteDimensional
  have := e'.symm.finiteDimensional
  have near := L.fixingSubgroup_isOpen.mem_nhds L.fixingSubgroup.one_mem
  obtain ⟨η, mem, val, scalar⟩ := exists_idempotent (ℓ := ℓ) near
  have const := fixed_le (ℓ := ℓ) near mem
  obtain ⟨u, inj⟩ := exists_injective (L := L) (ρ := ρ) (fun J h => Descent.eq_top G const val h) fun a => by
    induction a with
    | succ a ih => exact ih.elim fun Y h => ⟨_, by rw [pow_succ']; exact h.frob⟩
    | zero =>
      refine ⟨Z, show IsFree L ρ η Z from ⟨by rw [scalar η mem, val, one_smul], fun g m => ⟨mem g m, fixes g m⟩, fun y m zero => ?_⟩⟩
      have eq : η • y = η • fun a => algebraMap 𝕜 𝔹 (value ℓ (y a)) := funext fun a => by
        rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, mul_comm, scalar _ fun g k => mem_one.1 m g k a, Algebra.smul_def, mul_comm, smul_eq_mul]
      rw [← mulVec_smul, eq, mulVec_smul] at zero
      have := free η const val (fun a => value ℓ (y a)) (Matrix.ext fun a _ => congrFun zero a)
      rw [eq]
      funext a
      rw [Pi.smul_apply, show value ℓ (y a) = 0 from congrFun this a, map_zero, smul_zero, Pi.zero_apply]
  refine le_antisymm (A n L ρ rep).le.1 ?_
  rw [← trivial, ← e.finrank_eq, ← e'.finrank_eq]
  exact LinearMap.finrank_le_finrank_of_injective inj

omit w S A G free in
theorem exists_field (K : PadicHodge.PadicCoeffField ℓ) [FiniteDimensional ℚ_[ℓ] K] {P : PadicHodge.Γ ℓ → Prop} (near : ∀ᶠ g in 𝓝 1, P g) :
    ∃ L : PadicHodge.PadicCoeffField ℓ, K ≤ L ∧ FiniteDimensional ℚ_[ℓ] L ∧ ∀ g ∈ L.fixingSubgroup, P g := by
  obtain ⟨E, _, le⟩ := (krullTopology_mem_nhds_one_iff ..).1 near
  exact ⟨K ⊔ E, le_sup_left, inferInstance, fun g m => le (IntermediateField.fixingSubgroup_antitone le_sup_right m)⟩

theorem nonempty_frame (rep : IsRep L ρ) {M : PadicHodge.Γ ℓ → Matrix (Fin n) (Fin n) 𝕜} (hM : ∀ g ∈ L.fixingSubgroup, (ρ g).val = M g)
    (fixes : ∀ᶠ g in 𝓝 1, Fixes M g Z) : Nonempty (Frame M) := by
  have := rep.finite
  obtain ⟨L', le, fin, h⟩ := exists_field L fixes
  have sub := IntermediateField.fixingSubgroup_antitone le
  have rep' : IsRep L' ρ := ⟨fin, fun a ha b hb => rep.mul a (sub ha) b (sub hb), rep.continuous.mono sub⟩
  obtain ⟨-, W, hW⟩ := (w.adm n L' ρ).2.1.1 ((A n L' ρ rep').semistable.2.1.1
    (isSemistable w S A G free rep' fun g m => by rw [Fixes, hM g (sub m)]; exact h g m))
  obtain ⟨β, hβ⟩ := exists_fromFontaine ℓ
  refine ⟨.ofUnit (W.val.map β) ((isUnit_iff_isUnit_det _).1 (W.isUnit.map β.toRingHom.mapMatrix)) ?_⟩
  refine eventually_of_mem (L'.fixingSubgroup_isOpen.mem_nhds L'.fixingSubgroup.one_mem) fun g m => ?_
  refine Eq.trans ?_ (congrArg (Matrix.map · β) (hW g m))
  refine Eq.trans ?_ (Matrix.map_mul (f := β.toRingHom)).symm
  rw [hM g (sub m), ← w.inducedMapEq]
  exact congrArg₂ (· * ·) (Matrix.ext fun a b => (β.commutes _).symm) (Matrix.ext fun a b => (hβ.act g _).symm)

end MainClauses.ArithmeticGeometry.Ring.WordsLocal
