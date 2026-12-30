import Gln.GaussianModel.Ramanujan.Laminations.Symbols.Ratios
import Gln.GaussianModel.Ramanujan.Laminations.Symbols.Construction
import Gln.GaussianModel.Ramanujan.Laminations.Symbols.RandomOperators
import Gln.GaussianModel.Ramanujan.Laminations.Symbols.ScalarExtension

noncomputable section

namespace RamanujanBound.Symbols

open CategoryTheory TensorProduct Variety Covering Labels MeasureTheory

variable {k Γ Ω R M : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) k] [Ring R] [Algebra (ZMod p) R] [Ring M] [Algebra (ZMod p) M]
  [Group Γ] [MeasurableSpace Ω] [MulAction Γ Ω] {𝒞 : Colours Ω} [𝒞.Invariant Γ] [MeasurableConstSMul Γ Ω] [SMulInvariantMeasure Γ Ω 𝒞.μ] {F : Fld p}

variable (k p) in
def rep (ρ : Γ →* R) : Γ →* k ⊗[ZMod p] R := .comp (Algebra.TensorProduct.includeRight (R := ZMod p) (A := k) (B := R)).toMonoidHom ρ

theorem rep_apply (ρ : Γ →* R) (γ) : rep k p ρ γ = 1 ⊗ₜ ρ γ := rfl

abbrev covariant (L : StateLabel F k Γ 𝒞.μ) : Covariant (k ⊗[ZMod p] L.R) Γ 𝒞 where
  ρ := rep k p L.ρ
  col A := 1 ⊗ₜ L.e A
  top := congrArg _ L.e_univ
  inf A B := by rw [inf_comm, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← L.e_inter (Colours.measurableSet B) (Colours.measurableSet A)]; rfl
  sup {A B} d := by rw [← tmul_add, ← L.e_union (Colours.measurableSet A) (Colours.measurableSet B) (Colours.disjoint_coe.2 d)]; rfl
  move γ A := by simp [rep_apply, L.e_smul γ (Colours.measurableSet A)]

variable [IsAlgClosed k] [CharP k p]

variable (k p R) in
def twist : Twist k (k ⊗[ZMod p] R) p where
  root e := (Algebra.TensorProduct.map (overPrime p (iterateFrobeniusEquiv k p e).symm.toRingHom) (.id (ZMod p) R)).toRingHom
  root_smul e c x := by
    have : (iterateFrobeniusEquiv k p e).symm (c ^ p ^ e) = c := (iterateFrobeniusEquiv k p e).symm_apply_apply c
    generalize c ^ p ^ e = d at this
    induction x <;> simp_all [smul_tmul']

theorem twist_tmul (x : R) (e) : (twist k R p).root e (1 ⊗ₜ x) = 1 ⊗ₜ x := by simp [twist]

variable (k p) in
def overField (f : M →+* M) : k ⊗[ZMod p] M →ₐ[k] k ⊗[ZMod p] M := Algebra.TensorProduct.map (.id k k) (overPrime p f)

theorem twist_overField (f : M →+* M) (e x) : (twist k M p).root e (overField k p f x) = overField k p f ((twist k M p).root e x) := by
  induction x with
  | tmul _ _ => rfl
  | add _ _ a b => simp only [map_add, a, b]

omit [IsAlgClosed k] [CharP k p] in
theorem baseChange_mul_right (α : R →ₗ[ZMod p] M) {f : M →+* M} {y c} (h : ∀ x, α (x * y) = f (α x) * c) (x : k ⊗[ZMod p] R) :
    α.baseChange k (x * 1 ⊗ₜ y) = overField k p f (α.baseChange k x) * 1 ⊗ₜ c := by
  induction x with
  | tmul _ _ => simp [h, overField]
  | add _ _ a b => simp only [add_mul, map_add, a, b]

omit [IsAlgClosed k] [CharP k p] in
theorem baseChange_mul_left (α : R →ₗ[ZMod p] M) {y m} (h : ∀ x, α (x * y) = m * α x) (x : k ⊗[ZMod p] R) :
    α.baseChange k (x * 1 ⊗ₜ y) = 1 ⊗ₜ m * α.baseChange k x := by
  induction x with
  | tmul _ _ => simp [h]
  | add _ _ a b => simp only [add_mul, mul_add, map_add, a, b]

variable {X : Variety k} [X.Projective] [X.Integral] {C : X.Covering Γ} [C.Small] (smooth : X.SmoothAlong C.I) (B : X.PBasis p X.dim) {a : X.Form}
  (L : StateLabel F k Γ 𝒞.μ) (U : Column C (rep k p L.ρ) a.deg)

omit [IsAlgClosed k] [CharP k p] [X.Projective] [X.Integral] [C.Small] in
theorem exists_linear_symbol {Λ : Type} [Ring Λ] [Algebra k Λ] {g} (ρ : Γ →* R) (f : Γ → Λ →ₗ[k] Λ) (σ : k ⊗[ZMod p] R →+ C.Germs (X.A ⊗[k] Λ))
    (mem : ∀ x, σ x ∈ C.formal (X.const Λ) g) (shift : ∀ γ x, C.shift γ (σ (rep k p ρ γ * x * rep k p ρ γ⁻¹)) = change C (f γ) (σ x)) :
    ∃ l : k ⊗[ZMod p] R →ₗ[k] C.Germs (X.A ⊗[k] Λ), (∀ x, l x ∈ C.formal (X.const Λ) g) ∧
      (∀ γ x, C.shift γ (l (rep k p ρ γ * x * rep k p ρ γ⁻¹)) = change C (f γ) (l x)) ∧ ∀ x, l (1 ⊗ₜ x) = σ (1 ⊗ₜ x) :=
  exists_linear_of_add k p σ _ mem (fun γ => (C.shift γ).restrictScalars k) (fun γ => (change C (f γ)).restrictScalars k) ρ (fun γ => ρ γ⁻¹) shift

include smooth U

theorem framed [Countable (Spot C)] : (covariant L).Framed C (pole B a ^ 4) (Idx p X.dim) (3 • (pole B a).deg) := by
  obtain ⟨u, mem, shift, unit⟩ := U.exists_row fun v h => let ⟨g, u⟩ := L.exists_row v h; ⟨fun i => 1 ⊗ₜ g i, u⟩
  rw [Covariant.Framed, show (pole B a ^ 4).deg - 3 • (pole B a).deg = (pole B a).deg by rw [Form.deg_pow]; module]
  exact exists_frame B (twist k L.R p) smooth (rep k p L.ρ) (fun _ => twist_tmul _) mem shift unit

theorem exists_label [Countable (Spot C)] {K : Type} [Field K] {F'} (l : F ≤ F') (ι : k →+* K) (D : LenCat K) (h : D.Over F') :
    ∃ V : C.Label 𝒞 (pole B a ^ 4) ι D F', V.deg = 3 • (pole B a).deg := by
  obtain ⟨E, J, ρ, o, nat, rk⟩ := exists_op_action l h
  refine (covariant L).exists_label ι J o (framed smooth B L U) (fun W => extend p ι ((ρ W).comp L.op)) (fun _ => extend_algebraMap p ι _)
    (fun {W W'} f x => ?_) fun W A => ?_
  · simpa using extend_natural p ι ((ρ W).comp L.op) (ρ' := (ρ W').comp L.op) (.id _ _) (fun _ => (nat f _).symm) x
  · simpa [L.norm_e (Colours.measurableSet A), Colours.mass] using rk (L.op (L.e A)) (𝟙 W)

theorem symbols_of_action {K : Type} [Field K] {F' : Fld p} (ι : k →+* K) {D E : LenCat K} (J : LenFunctor K D E 1) (o : E.Over F') {c}
    (Φ : C.Factorisation (rep k p L.ρ) c) (α : ℕ → L.R →ₗ[ZMod p] M) (move : Γ → M →+* M) (z : Γ → M) (col : 𝒞 → M)
    (unit : ∀ {n} (φ ψ : Fin n → k ⊗[ZMod p] L.R), ∑ i, ψ i * φ i = 1 → IsUnit (∑ i : Fin n, (α i).baseChange k (φ i)))
    (hρ : ∀ i γ x, α i (x * L.ρ γ⁻¹) = move γ (α i x) * z γ) (he : ∀ i (A : 𝒞) x, α i (x * L.e A) = col A * α i x)
    (ρ : ∀ W : Coloured 𝒞 D, M →+* End (J.obj W.obj)) (colour : ∀ W B, ρ W (col B) = J.map (W.e B))
    (nat : ∀ γ W W' f, W.IsMap γ W' f → ∀ x, (ρ W x).asHom ≫ J.map f = J.map f ≫ (ρ W' (move γ x)).asHom) :
    Nonempty (((covariant L).coordinates Φ).Symbols (c ^ 2 * pole B a ^ 4) ι D F') := by
  obtain ⟨σ, mem, shift, symbol⟩ := U.exists_symbol B (twist k M p) smooth (fun i => (α i).baseChange k) (fun γ => overField k p (move γ))
    (fun γ => 1 ⊗ₜ z γ) (fun _ => twist_tmul _) (fun _ => twist_overField _) unit fun i x γ => baseChange_mul_right (α i) (hρ i γ) x
  obtain ⟨l, mem, shift, e⟩ := exists_linear_symbol L.ρ _ σ mem shift
  exact (covariant L).nonempty_symbols (s := pole B a ^ 4) ι J o Φ (fun γ => overField k p (move γ)) (fun A => 1 ⊗ₜ col A) (fun W => extend p ι (ρ W))
    (fun _ => extend_algebraMap p ι _) (fun W A => (extend_one_tmul ..).trans (colour W A))
    (fun γ W W' f m => extend_natural p ι (ρ W) (overPrime p (move γ)) (nat γ W W' f m)) l mem shift
    fun A => (e _).trans (symbol _ _ (twist_tmul _) fun i => baseChange_mul_left (α i) (he i A))

theorem exists_symbols (all : ∀ B, MeasurableSet B → B ∈ 𝒞.sets) {c} (Φ : C.Factorisation (rep k p L.ρ) c) {K : Type} [Field K] {F'} (l : F ≤ F')
    (ι : k →+* K) (D : LenCat K) (h : D.Over F') : Nonempty (((covariant L).coordinates Φ).Symbols (c ^ 2 * pole B a ^ 4) ι D F') :=
  let ⟨_, J, ρ, o, colour, nat⟩ := exists_random_action (Γ := Γ) all l h L.𝒰
  symbols_of_action smooth B L U ι J o Φ L.α (fun γ => Random.pull γ⁻¹) (fun γ => L.c γ⁻¹) (fun A => .colour A) L.isUnit_α
    (fun i γ x => L.α_ρ i x γ⁻¹) (fun i A x => L.α_e i x (Colours.measurableSet A)) ρ colour nat

end RamanujanBound.Symbols
