import Gln.Results.AllFields.Constituents.Defs
import Gln.Results.AllFields.WeightFiltration.OperatorMatrices
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.TraceAdditivity

set_option autoImplicit false

noncomputable section

open Function Module

namespace MainClauses.ArithmeticGeometry.FiniteType.Bound

open Mixed Mixed.Gr Proper Proper.Trace

variable {G K : Type} [Field K]

section

variable [Group G] {χ χ' : G → K} {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V] {a : G → End K V}

theorem congr (h : IsCharacter χ) (e : ∀ g, χ' g = χ g) : IsCharacter χ' := funext e ▸ h

theorem ofMatrix {n : ℕ} (M : G → Matrix (Fin n) (Fin n) K) (one : M 1 = 1) (mul : ∀ g h, M (g * h) = M g * M h) : IsCharacter fun g => (M g).trace :=
  ⟨n, MonoidHom.toHomUnits ⟨⟨M, one⟩, mul⟩, fun _ => rfl⟩

theorem ofEnd (one : a 1 = 1) (mul : ∀ g h, a (g * h) = a g * a h) : IsCharacter fun g => LinearMap.trace K V (a g) :=
  congr (ofMatrix (fun g => LinearMap.toMatrixAlgEquiv (finBasis K V) (a g)) (by rw [one, map_one]) fun g h => by rw [mul, map_mul])
    fun g => LinearMap.trace_eq_matrix_trace K (finBasis K V) (a g)

theorem zero : IsCharacter fun _ : G => (0 : K) := ⟨0, 1, fun _ => (Matrix.trace_fin_zero _).symm⟩

theorem add (h : IsCharacter χ) (h' : IsCharacter χ') : IsCharacter fun g => χ g + χ' g := by
  obtain ⟨n, ρ, h⟩ := h
  obtain ⟨m, τ, h'⟩ := h'
  refine congr (ofEnd (a := fun g => (Matrix.toLin' (ρ g).val).prodMap (Matrix.toLin' (τ g).val)) ?_ fun g g' => ?_) fun g => ?_
  · simp only [map_one, Units.val_one, Matrix.toLin'_one]
    rfl
  · simp only [map_mul, Units.val_mul, Matrix.toLin'_mul]
    rfl
  · rw [LinearMap.trace_prodMap', Matrix.trace_toLin'_eq, Matrix.trace_toLin'_eq, h, h']

theorem dual (h : IsCharacter χ) {c : G → K} (one : c 1 = 1) (mul : ∀ g h, c (g * h) = c g * c h) : IsCharacter fun g => c g * χ g⁻¹ := by
  obtain ⟨n, ρ, h⟩ := h
  refine congr (ofMatrix (fun g => c g • (ρ g⁻¹).val.transpose) ?_ fun g g' => ?_) fun g => ?_
  · rw [one, inv_one, map_one, Units.val_one, Matrix.transpose_one, one_smul]
  · rw [mul, mul_inv_rev, map_mul, Units.val_mul, Matrix.transpose_mul, smul_mul_smul_comm]
  · rw [Matrix.trace_smul, Matrix.trace_transpose, h, smul_eq_mul]

theorem sub (one : a 1 = 1) (mul : ∀ g h, a (g * h) = a g * a h) {W : Submodule K V} (st : ∀ g, ∀ x ∈ W, a g x ∈ W) : IsCharacter fun g => tr (a g) W :=
  congr (ofEnd (a := fun g => (a g).restrict (st g)) (LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun one x.1))
    fun g h => LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (mul g h) x.1)) fun g => dite_eq_left (st g)

theorem quot (one : a 1 = 1) (mul : ∀ g h, a (g * h) = a g * a h) {W : Submodule K V} (st : ∀ g, ∀ x ∈ W, a g x ∈ W) :
    IsCharacter fun g => LinearMap.trace K V (a g) - tr (a g) W := by
  refine congr (sub (a := fun g => W.mapQ W (a g) (st g)) (W := ⊤) (W.linearMap_qext (LinearMap.ext fun x => congrArg W.mkQ (LinearMap.congr_fun one x)))
    (fun g h => W.linearMap_qext (LinearMap.ext fun x => congrArg W.mkQ (LinearMap.congr_fun (mul g h) x))) fun _ _ _ => trivial) fun g => ?_
  rw [trace_eq (b := W.mapQ W (a g) (st g)) W.mkQ fun _ => rfl, W.ker_mkQ, W.range_mkQ, add_sub_cancel_left]

end

variable {A B C : OperatorSpace G K}

theorem character_zero [Subsingleton A.V] (g) : character A g = 0 := by
  rw [character, Subsingleton.elim (A.act g) 0, map_zero]

theorem iso_symm : A.Iso B → B.Iso A := fun ⟨e, h⟩ =>
  ⟨e.symm, fun g x => e.injective (by
    have := h g (e.symm x)
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this ⊢
    exact this.symm)⟩

theorem iso_sq : A.Iso B → B.IsSubquotient A := fun ⟨e, h⟩ =>
  ⟨⊤, _, e.toLinearMap, by rw [Submodule.map_top, LinearEquiv.range], rfl, fun g x _ => ⟨trivial, h g x⟩⟩

theorem trace_congr {U V : Type} [AddCommGroup U] [AddCommGroup V] [Module K U] [Module K V] {a : End K U} {b : End K V} (e : U ≃ₗ[K] V)
    (h : ∀ x, e (a x) = b (e x)) : LinearMap.trace K U a = LinearMap.trace K V b := by
  rw [← LinearMap.trace_conj' a e]
  exact congrArg _ (LinearMap.ext fun y => by simp [h])

theorem iso_character : A.Iso B → ∀ g, character A g = character B g := fun ⟨e, h⟩ g => trace_congr e (h g)

theorem subsingleton_mid {φ : A.V →ₗ[K] B.V} {ψ : B.V →ₗ[K] C.V} (e : Exact φ ψ) (_ : Subsingleton A.V) (_ : Subsingleton C.V) : Subsingleton B.V :=
  subsingleton_of_forall_eq 0 fun x => by
    obtain ⟨y, rfl⟩ := (e x).1 (Subsingleton.elim _ _)
    rw [Subsingleton.elim y 0, map_zero]

theorem finite_mid {φ : A.V →ₗ[K] B.V} {ψ : B.V →ₗ[K] C.V} (e : Exact φ ψ) (_ : Module.Finite K A.V) (_ : Module.Finite K C.V) : Module.Finite K B.V :=
  have := isNoetherian_of_range_eq_ker φ ψ e.linearMap_ker_eq.symm
  inferInstance

theorem euler_stable (H : ℕ → OperatorSpace G K) {n N : ℕ} (h : ∀ i, n ≤ i → Subsingleton (H i).V) (le : n ≤ N) (g) : euler H N g = euler H n g :=
  (Finset.sum_subset (Finset.range_mono le) fun i _ hi =>
    have := h i (not_lt.1 (Finset.mem_range.not.1 hi))
    mul_eq_zero_of_right _ (character_zero g)).symm

variable [Group G]

theorem rep_zero [Subsingleton A.V] : IsRep A := ⟨inferInstance, Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩

theorem exact {φ : A.V →ₗ[K] B.V} {ψ : B.V →ₗ[K] C.V} (m : A.IsMap B φ) (m' : B.IsMap C ψ) (e : Exact φ ψ) (hA : IsRep A) (hC : IsRep C) :
    IsCharacter fun g => character A g + character C g - character B g := by
  have := hA.1
  have := hC.1
  have := finite_mid e hA.1 hC.1
  refine congr (add (sub hA.2.1 hA.2.2 (W := LinearMap.ker φ) fun g x (hx : φ x = 0) => show φ _ = 0 by rw [m, hx, map_zero])
    (quot hC.2.1 hC.2.2 (W := LinearMap.range ψ) ?_)) fun g => ?_
  · rintro g _ ⟨x, rfl⟩
    exact ⟨_, m' g x⟩
  · rw [character, character, character, trace_eq φ (m g), trace_eq ψ (m' g), e.linearMap_ker_eq]
    ring

theorem subquotient (sq : B.IsSubquotient A) (hA : IsRep A) : IsCharacter fun g => character A g - character B g := by
  have := hA.1
  have := (hA.sq sq).1
  obtain ⟨W, -, p, top, -, act⟩ := sq
  have m (g) (x : W) : p.domRestrict W ((A.act g).restrict (fun x hx => (act g x hx).1) x) = B.act g (p.domRestrict W x) := (act g x.1 x.2).2
  refine congr (add (quot hA.2.1 hA.2.2 fun g x hx => (act g x hx).1) (sub (a := fun g => (A.act g).restrict fun x hx => (act g x hx).1) (W := LinearMap.ker (p.domRestrict W))
    (LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun hA.2.1 x.1)) (fun g h => LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (hA.2.2 g h) x.1))
    fun g x (hx : p.domRestrict W x = 0) => show p.domRestrict W _ = 0 by rw [m, hx, map_zero])) fun g => ?_
  have e : tr (A.act g) W = _ := (dite_eq_left fun x hx => (act g x hx).1).trans (trace_eq _ (m g))
  have e' := trace_eq (a := B.act g) (b := B.act g) .id fun _ => rfl
  rw [LinearMap.ker_id, LinearMap.range_id, tr_zero] at e'
  rw [e, LinearMap.range_domRestrict, top, character, character, e']
  ring

theorem pairing {β : A.V →ₗ[K] B.V →ₗ[K] K} (bij : Bijective β) {c : G → K} (h : ∀ g x y, c g * β (A.act g x) (B.act g y) = β x y) (hB : IsRep B) :
    Module.Finite K A.V ∧ ∀ g, c g * character A g = character B g⁻¹ := by
  have := hB.1
  refine ⟨.of_injective β bij.1, fun g => ?_⟩
  rw [character, character, ← LinearMap.trace_transpose' (B.act g⁻¹), ← smul_eq_mul, ← map_smul]
  refine trace_congr (.ofBijective β bij) fun x => LinearMap.ext fun y => ?_
  have e := h g x (B.act g⁻¹ y)
  rw [← End.mul_apply, ← hB.2.2, mul_inv_cancel, hB.2.1] at e
  change β (c g • A.act g x) y = β x (B.act g⁻¹ y)
  rw [map_smul]
  exact e

end MainClauses.ArithmeticGeometry.FiniteType.Bound
