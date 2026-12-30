import Gln.PCurvature.GrothendieckKatz.Basic.Defs

noncomputable section

open Module
open scoped Matrix

namespace GrothendieckKatz

namespace Scalar

variable {k L : Type} [Field k] [Field L] [Algebra k L]

section Invariance

variable {V σ : Type} [AddCommGroup V] [Module L V] {N : σ → End L V} {χ : σ → L}
  {δ : Derivation k L L} {θ : V →+ V}

theorem trace_commutator [FiniteDimensional L V] (hθ : ∀ a v, θ (a • v) = δ a • v + a • θ v)
    {f g : End L V} (h : ∀ w, θ (f w) = f (θ w) + g w) :
    LinearMap.trace L V g = δ (LinearMap.trace L V f) := by
  obtain ⟨n, ⟨b⟩⟩ : ∃ n, Nonempty (Basis (Fin n) L V) := ⟨_, ⟨finBasis L V⟩⟩
  obtain ⟨B, hB⟩ : ∃ B : End L V, ∀ i, θ (b i) = B (b i) :=
    ⟨b.constr L fun i => θ (b i), fun i => (b.constr_basis L (fun i => θ (b i)) i).symm⟩
  have hrepr (w : V) : θ w = ∑ i, δ (b.repr w i) • b i + B w := by
    have e : θ (∑ i, b.repr w i • b i) =
        ∑ i, δ (b.repr w i) • b i + B (∑ i, b.repr w i • b i) := by
      simp only [map_sum, hθ, hB, map_smul, Finset.sum_add_distrib]
    rwa [b.sum_repr] at e
  have hcol (j) : (f * B + g - B * f) (b j) = ∑ i, δ (b.repr (f (b j)) i) • b i := by
    change f (B (b j)) + g (b j) - B (f (b j)) = _
    rw [← hB, ← h, hrepr, add_sub_cancel_right]
  have e : LinearMap.trace L V (f * B + g - B * f) = δ (LinearMap.trace L V f) := by
    rw [LinearMap.trace_eq_matrix_trace L b, LinearMap.trace_eq_matrix_trace L b]
    simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, hcol, b.repr_sum_self]
    rw [map_sum]
  rwa [map_sub, map_add, LinearMap.trace_mul_comm L f B, add_sub_cancel_left] at e

def weightFiltration (N : σ → End L V) (χ : σ → L) : ℕ → Submodule L V
  | 0 => ⊥
  | m + 1 => ⨅ s, (weightFiltration N χ m).comap (N s - χ s • (1 : End L V))

theorem mem_weightFiltration_zero {w : V} : w ∈ weightFiltration N χ 0 ↔ w = 0 :=
  Submodule.mem_bot L

theorem mem_weightFiltration_succ {m : ℕ} {w : V} :
    w ∈ weightFiltration N χ (m + 1) ↔ ∀ s, N s w - χ s • w ∈ weightFiltration N χ m := by
  simp [weightFiltration]

theorem monotone_weightFiltration : Monotone (weightFiltration N χ) := by
  refine monotone_nat_of_le_succ fun m => ?_
  induction m with
  | zero => exact bot_le
  | succ m ih =>
    exact fun w hw => mem_weightFiltration_succ.2 fun s => ih (mem_weightFiltration_succ.1 hw s)

variable (N χ) in
theorem apply_mem_weightFiltration (s : σ) (m : ℕ) :
    ∀ w ∈ weightFiltration N χ m, N s w ∈ weightFiltration N χ m := fun w hw => by
  rw [← sub_add_cancel (N s w) (χ s • w)]
  exact add_mem (mem_weightFiltration_succ.1 (monotone_weightFiltration m.le_succ hw) s)
    (Submodule.smul_mem _ _ hw)

theorem trace_restrict_weightFiltration [FiniteDimensional L V] (s : σ) (m : ℕ) :
    LinearMap.trace L _ ((N s).restrict (apply_mem_weightFiltration N χ s m)) =
      χ s * finrank L (weightFiltration N χ m) := by
  let f : End L (weightFiltration N χ m) := (N s).restrict (apply_mem_weightFiltration N χ s m)
  have hpow (n : ℕ) (w : weightFiltration N χ m) (hw : w.1 ∈ weightFiltration N χ n) :
      ((f - χ s • 1) ^ n) w = 0 := by
    induction n generalizing w with
    | zero => exact Subtype.ext (mem_weightFiltration_zero.1 hw)
    | succ n ih =>
      rw [pow_succ, End.mul_apply]
      exact ih _ (mem_weightFiltration_succ.1 hw s)
  have hnil : IsNilpotent (f - χ s • 1) := ⟨m, LinearMap.ext fun w => hpow m w w.2⟩
  have e := (LinearMap.isNilpotent_trace_of_isNilpotent hnil).eq_zero
  rwa [map_sub, map_smul, LinearMap.trace_one, sub_eq_zero] at e

variable (hθ : ∀ a v, θ (a • v) = δ a • v + a • θ v)
  (hN : ∀ s, ∃ t, ∀ w, θ (N s w) = N s (θ w) + N t w)
include hθ hN

theorem derivative_mem_weightFiltration {m : ℕ} {w : V} (hw : w ∈ weightFiltration N χ m) :
    θ w ∈ weightFiltration N χ (m + 1) := by
  induction m generalizing w with
  | zero => simp [mem_weightFiltration_zero.1 hw]
  | succ m ih =>
    refine mem_weightFiltration_succ.2 fun s => ?_
    obtain ⟨t, ht⟩ := hN s
    have e : N s (θ w) - χ s • θ w = θ (N s w - χ s • w) - N t w + δ (χ s) • w := by
      rw [map_sub, ht, hθ]
      abel
    rw [e]
    exact add_mem (sub_mem (ih (mem_weightFiltration_succ.1 hw s))
      (apply_mem_weightFiltration N χ t _ w hw)) (Submodule.smul_mem _ _ hw)

theorem eigenvector_derivative [CharZero L] [FiniteDimensional L V] {v w : V} (hv : v ≠ 0)
    (hχ : ∀ s, N s v = χ s • v) (hw : ∀ s, N s w = χ s • w) (s : σ) : N s (θ w) = χ s • θ w := by
  obtain ⟨t, ht⟩ := hN s
  obtain ⟨m, hm⟩ : ∃ m, weightFiltration N χ m = weightFiltration N χ (m + 1) :=
    (monotone_stabilizes_iff_noetherian.2 inferInstance
      ⟨weightFiltration N χ, monotone_weightFiltration⟩).imp fun m hm => hm _ m.le_succ
  have hmem : v ∈ weightFiltration N χ m :=
    hm.ge (mem_weightFiltration_succ.2 fun s => by simp [hχ])
  have hrank : (finrank L (weightFiltration N χ m) : L) ≠ 0 := by
    rw [Nat.cast_ne_zero, Ne, Submodule.finrank_eq_zero]
    exact (Submodule.ne_bot_iff _).2 ⟨v, hmem, hv⟩
  let θ' : weightFiltration N χ m →+ weightFiltration N χ m :=
    .mk' (fun u => ⟨θ u, hm.ge (derivative_mem_weightFiltration hθ hN u.2)⟩)
      fun u u' => Subtype.ext (θ.map_add u u')
  have htrace := trace_commutator (δ := δ) (θ := θ') (fun a u => Subtype.ext (hθ a u))
    (f := (N s).restrict (apply_mem_weightFiltration N χ s m))
    (g := (N t).restrict (apply_mem_weightFiltration N χ t m)) fun u => Subtype.ext (ht u)
  rw [trace_restrict_weightFiltration, trace_restrict_weightFiltration, Derivation.leibniz,
    δ.map_natCast, smul_zero, zero_add, smul_eq_mul, mul_comm] at htrace
  have e := ht w
  rw [hw, hw, hθ, mul_left_cancel₀ hrank htrace, add_comm] at e
  exact (add_right_cancel e).symm

end Invariance

section Covariant

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def covariant (δ : Derivation k L L) (A : Matrix ι ι L) : (ι → L) →+ ι → L :=
  .mk' (fun w => δ ∘ w + A *ᵥ w) fun v w => funext fun a => by
    simp only [Matrix.mulVec_add, Pi.add_apply, Function.comp_apply, map_add]
    ring

theorem covariant_apply (δ : Derivation k L L) (A : Matrix ι ι L) (w : ι → L) :
    covariant δ A w = δ ∘ w + A *ᵥ w := rfl

theorem covariant_smul (δ : Derivation k L L) (A : Matrix ι ι L) (f : L) (w : ι → L) :
    covariant δ A (f • w) = δ f • w + f • covariant δ A w := by
  ext a
  simp only [covariant_apply, Matrix.mulVec_smul, Pi.add_apply, Function.comp_apply,
    Pi.smul_apply, smul_eq_mul, Derivation.leibniz]
  ring

theorem covariant_mulVec (δ : Derivation k L L) (A : Matrix ι ι L) (P : Matrix ι κ L) (u : κ → L) :
    covariant δ A (P *ᵥ u) = P *ᵥ (δ ∘ u) + (P.map δ + A * P) *ᵥ u := by
  rw [covariant_apply, Matrix.add_mulVec, Matrix.mulVec_mulVec, ← add_assoc, add_left_inj]
  ext a
  simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib, mul_comm (u _)]

theorem covariant_commutator (δ δ' : Derivation k L L) (A A' : Matrix ι ι L) (w : ι → L) :
    covariant δ A (covariant δ' A' w) - covariant δ' A' (covariant δ A w) =
      covariant ⁅δ, δ'⁆ (A'.map δ - A.map δ' + (A * A' - A' * A)) w := by
  rw [covariant_apply δ' A' w, covariant_apply δ A w, map_add, map_add, covariant_mulVec,
    covariant_mulVec]
  ext a
  simp only [covariant_apply, Matrix.add_mulVec, Matrix.sub_mulVec, Pi.add_apply, Pi.sub_apply,
    Function.comp_apply, Derivation.commutator_apply]
  ring

theorem semiconj_covariant {δ : Derivation k L L} {A : Matrix ι ι L} {A' : Matrix κ κ L}
    {P : Matrix ι κ L} (h : P.map δ + A * P = P * A') :
    Function.Semiconj P.mulVec (covariant δ A') (covariant δ A) := fun u => by
  rw [covariant_mulVec, h, covariant_apply, Matrix.mulVec_add, Matrix.mulVec_mulVec]

variable {A : Derivation k L L → Matrix ι ι L}

def differential (hA : IsConnection A) (w : ι → L) : Derivation k L L →ₗ[L] ι → L where
  toFun δ := covariant δ (A δ) w
  map_add' δ δ' := by
    rw [covariant_apply, hA.add, Matrix.add_mulVec]
    exact add_add_add_comm (δ ∘ w) (δ' ∘ w) _ _
  map_smul' f δ := by
    rw [covariant_apply, hA.smul, Matrix.smul_mulVec]
    exact (smul_add f (δ ∘ w) _).symm

theorem commute_covariant (hA : IsConnection A) {δ δ' : Derivation k L L} (h : ⁅δ, δ'⁆ = 0) :
    Function.Commute (covariant δ (A δ)) (covariant δ' (A δ')) := fun w => by
  rw [← sub_eq_zero, covariant_commutator, ← hA.lie, h]
  exact map_zero (differential hA w)

theorem isConnection_of_injective (hA : IsConnection A) {A' : Derivation k L L → Matrix κ κ L}
    {P : Matrix ι κ L} (hP : Function.Injective P.mulVec)
    (h : ∀ δ : Derivation k L L, P.map δ + A δ * P = P * A' δ) : IsConnection A' := by
  have cancel {B C : Matrix κ κ L} (e : P * B = P * C) : B = C :=
    Matrix.ext_iff_mulVec.2 fun u => hP (by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, e])
  refine ⟨fun δ δ' => cancel ?_, fun f δ => cancel ?_, fun δ δ' => ?_⟩
  · rw [Matrix.mul_add, ← h, ← h, ← h, hA.add, Matrix.add_mul]
    exact add_add_add_comm (P.map δ) (P.map δ') _ _
  · rw [Matrix.mul_smul, ← h, ← h, hA.smul, Matrix.smul_mul]
    exact (smul_add f (P.map δ) _).symm
  · refine Matrix.ext_iff_mulVec.2 fun u => add_left_cancel (a := ⇑⁅δ, δ'⁆ ∘ u) (hP ?_)
    rw [← covariant_apply, ← covariant_apply, ← covariant_commutator, Matrix.mulVec_sub]
    simp only [fun δ => (semiconj_covariant (h δ)).eq]
    rw [covariant_commutator, hA.lie]

theorem exists_frame (W : Submodule L (ι → L)) :
    ∃ (r : ℕ) (P : Matrix ι (Fin r) L) (Q : Matrix (Fin r) ι L),
      Q * P = 1 ∧ ∀ w, w ∈ W ↔ ∃ u, w = P *ᵥ u := by
  classical
  obtain ⟨r, f, hf, rfl⟩ : ∃ (r : ℕ) (f : (Fin r → L) →ₗ[L] ι → L),
      Function.Injective f ∧ LinearMap.range f = W :=
    ⟨_, W.subtype ∘ₗ (finBasis L W).equivFun.symm.toLinearMap,
      W.injective_subtype.comp (finBasis L W).equivFun.symm.injective, by simp⟩
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hf)
  refine ⟨r, LinearMap.toMatrix' f, LinearMap.toMatrix' g, ?_, fun w => ?_⟩
  · rw [← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]
  · exact exists_congr fun u => by rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix', eq_comm]

theorem exists_restriction {δ : Derivation k L L} {B : Matrix ι ι L} {W : Submodule L (ι → L)}
    {P : Matrix ι κ L} (hP : ∀ w, w ∈ W ↔ ∃ u, w = P *ᵥ u) (hW : ∀ w ∈ W, covariant δ B w ∈ W) :
    ∃ B' : Matrix κ κ L, P.map δ + B * P = P * B' := by
  classical
  have hmem (u : κ → L) : (P.map δ + B * P) *ᵥ u ∈ W := by
    rw [← W.add_mem_iff_right ((hP _).2 ⟨δ ∘ u, rfl⟩), ← covariant_mulVec]
    exact hW _ ((hP _).2 ⟨u, rfl⟩)
  choose u hu using fun b => (hP _).1 (hmem (Pi.single b 1))
  refine ⟨(Matrix.of u)ᵀ, Matrix.ext_of_mulVec_single fun b => ?_⟩
  rw [hu, Matrix.mulVec_single_one]
  rfl

end Covariant

section Contraction

variable {V V' ι : Type} [AddCommGroup V] [Module L V] [FiniteDimensional L V] [AddCommGroup V']
  [Module L V'] [FiniteDimensional L V'] [Fintype ι] (φ : Dual L (ℕ → L))

def contract (u : ℕ → V) : V :=
  (evalEquiv L V).symm (φ ∘ₗ LinearMap.pi fun p => Dual.eval L V (u p))

theorem apply_contract (ℓ : V →ₗ[L] L) (u : ℕ → V) : ℓ (contract φ u) = φ fun p => ℓ (u p) :=
  apply_evalEquiv_symm_apply L V ℓ _

theorem map_contract (f : V →ₗ[L] V') (u : ℕ → V) :
    f (contract φ u) = contract φ fun p => f (u p) :=
  (evalEquiv L V').injective <| LinearMap.ext fun ℓ =>
    (apply_contract φ (ℓ ∘ₗ f) u).trans (apply_contract φ ℓ fun p => f (u p)).symm

theorem contract_apply (u : ℕ → ι → L) (a : ι) : contract φ u a = φ fun p => u p a :=
  apply_contract φ (LinearMap.proj a) u

theorem mulVec_contract {κ : Type} [Fintype κ] (P : Matrix ι κ L) (u : ℕ → κ → L) :
    P *ᵥ contract φ u = contract φ fun p => P *ᵥ u p :=
  map_contract φ P.mulVecLin u

theorem contract_mulVec (M : ℕ → Matrix ι ι L) (w : ι → L) :
    contract φ M *ᵥ w = contract φ fun p => M p *ᵥ w :=
  map_contract φ ((Matrix.mulVecBilin L L).flip w) M

def dualDerivative (δ : Derivation k L L) : Dual L (ℕ → L) where
  toFun c := δ (φ c) - φ (δ ∘ c)
  map_add' c c' := by
    have e : δ ∘ (c + c') = δ ∘ c + δ ∘ c' := funext fun p => map_add δ _ _
    simp only [e, map_add]
    ring
  map_smul' f c := by
    have e : δ ∘ (f • c) = f • (δ ∘ c) + δ f • c := funext fun p => by simp [mul_comm]
    simp only [e, map_add, φ.map_smul, smul_eq_mul, Derivation.leibniz, RingHom.id_apply]
    ring

theorem covariant_contract (δ : Derivation k L L) (A : Matrix ι ι L) (u : ℕ → ι → L) :
    covariant δ A (contract φ u) =
      contract φ (fun p => covariant δ A (u p)) + contract (dualDerivative φ δ) u := by
  ext a
  simp only [covariant_apply, mulVec_contract, Pi.add_apply, Function.comp_apply, contract_apply]
  change _ = φ ((fun p => δ (u p a)) + fun p => (A *ᵥ u p) a) +
    (δ (φ fun p => u p a) - φ fun p => δ (u p a))
  rw [map_add]
  ring

theorem powersIn_iff [DecidableEq ι] {δ : L → L} {A : Matrix ι ι L} {𝔥 : Set (Matrix ι ι L)} :
    PowersIn δ A 𝔥 ↔
      ∀ φ ∈ (zeroModP L).dualAnnihilator, contract φ (iterMatrix δ A) ∈ Submodule.span L 𝔥 := by
  refine ⟨fun h φ hφ => ?_, fun h ℓ hℓ => ?_⟩
  · refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun ℓ hℓ => ?_
    rw [Submodule.mem_dualAnnihilator] at hφ hℓ
    rw [apply_contract]
    exact hφ _ (h ℓ fun N hN => hℓ N (Submodule.subset_span hN))
  · refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (zeroModP L) _).1 fun φ hφ => ?_
    rw [← apply_contract]
    exact (Submodule.span_le (p := LinearMap.ker ℓ)).2 hℓ (h φ hφ)

end Contraction

variable {ι : Type} [Fintype ι] [DecidableEq ι] {φ : Dual L (ℕ → L)}

theorem iterate_covariant_single (δ : Derivation k L L) (A : Matrix ι ι L) (b : ι) (m : ℕ) :
    (covariant δ A)^[m] (Pi.single b 1) = iterMatrix δ A m *ᵥ Pi.single b 1 := by
  induction m with
  | zero => exact (Matrix.one_mulVec _).symm
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, Matrix.mulVec_single_one, Matrix.mulVec_single_one]
    rfl

theorem exists_eigenvalue {δ : L → L} {A : Matrix ι ι L} {v : ι → L}
    (h : PowersIn δ A {N | ∃ a : L, N *ᵥ v = a • v}) (hφ : φ ∈ (zeroModP L).dualAnnihilator) :
    ∃ a : L, contract φ (iterMatrix δ A) *ᵥ v = a • v := by
  have hle : Submodule.span L {N : Matrix ι ι L | ∃ a : L, N *ᵥ v = a • v} ≤
      (Submodule.span L {v}).comap ((Matrix.mulVecBilin L L).flip v) :=
    Submodule.span_le.2 fun N ⟨a, ha⟩ => Submodule.mem_span_singleton.2 ⟨a, ha.symm⟩
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hle (powersIn_iff.1 h φ hφ))
  exact ⟨a, ha.symm⟩

variable [CharZero k] {d : ℕ} {x : Fin d → L} {D : Fin d → Derivation k L L}
  (hx : IsTranscendenceBasis k x)
include hx

theorem zeroModP_derivation (δ : Derivation k L L) {c : ℕ → L} (h : ZeroModP c) :
    ZeroModP (δ ∘ c) := by
  obtain ⟨_, p₀, ⟨s, rfl⟩, h⟩ := h
  obtain ⟨R, hR, hs, hδ⟩ := exists_stable hx δ s.finite_toSet
  refine ⟨R, p₀, hR, fun p hle hp => ?_⟩
  obtain ⟨r, hr, e⟩ := h p hle hp
  exact ⟨δ r, hδ r (Algebra.adjoin_le hs hr), by simp [e]⟩

theorem dualDerivative_mem (hφ : φ ∈ (zeroModP L).dualAnnihilator) (δ : Derivation k L L) :
    dualDerivative φ δ ∈ (zeroModP L).dualAnnihilator := by
  rw [Submodule.mem_dualAnnihilator] at hφ ⊢
  intro c hc
  change δ (φ c) - φ (δ ∘ c) = 0
  rw [hφ c hc, hφ (δ ∘ c) (zeroModP_derivation hx δ hc), map_zero, sub_zero]

variable (hD : IsDual x D)
include hD

omit [DecidableEq ι] in
theorem zeroModP_iterate_smul (i : Fin d) (A : Matrix ι ι L) (f : L) (w : ι → L) (a : ι) :
    ZeroModP fun p => (covariant (D i) A)^[p] (f • w) a - f * (covariant (D i) A)^[p] w a := by
  obtain ⟨R, hR, hs, hδ⟩ := exists_stable hx (D i)
    (((Set.finite_range w).union (Set.finite_range fun t : ι × ι => A t.1 t.2)).insert f)
  have hstable (u : ι → L) (hu : ∀ b, u b ∈ R) (b : ι) : covariant (D i) A u b ∈ R :=
    R.add_mem (hδ _ (hu b))
      (R.sum_mem fun c _ => R.mul_mem (hs (.inr (.inr ⟨(b, c), rfl⟩))) (hu c))
  have h := zeroModP_leibniz (covariant_smul (D i) A) (LinearMap.proj a) hR (f := f) (v := w)
    (iterate_of_stable (· ∈ R) hδ (hs (.inl rfl))) fun m =>
      iterate_of_stable (fun u : ι → L => ∀ b, u b ∈ R) hstable (z := w)
        (fun b => hs (.inr (.inl ⟨b, rfl⟩))) m a
  refine zeroModP_congr (zeroModP_add h (zeroModP_mul (zeroModP_dual hx hD i f) (w a))) fun p => ?_
  simp only [LinearMap.proj_apply]
  ring

theorem contract_iterMatrix_mulVec (hφ : φ ∈ (zeroModP L).dualAnnihilator) (i : Fin d)
    (A : Matrix ι ι L) (w : ι → L) :
    contract φ (iterMatrix (D i) A) *ᵥ w = contract φ fun p => (covariant (D i) A)^[p] w := by
  ext a
  rw [contract_mulVec, contract_apply, contract_apply, eq_comm, ← sub_eq_zero, ← map_sub]
  refine (Submodule.mem_dualAnnihilator φ).1 hφ _ ?_
  change ZeroModP fun p => (covariant (D i) A)^[p] w a - (iterMatrix (D i) A p *ᵥ w) a
  induction w using Pi.single_induction with
  | zero => exact zeroModP_of_eq_zero fun p _ => by simp
  | add u w hu hw =>
    refine zeroModP_congr (zeroModP_add hu hw) fun p => ?_
    simp only [iterate_map_add, Matrix.mulVec_add, Pi.add_apply]
    ring
  | single b f =>
    have e : Pi.single b f = f • (Pi.single b 1 : ι → L) := by
      rw [← Pi.single_smul', smul_eq_mul, mul_one]
    refine zeroModP_congr (zeroModP_iterate_smul hx hD i A f (Pi.single b 1) a) fun p => ?_
    rw [e, iterate_covariant_single, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]

variable {A : Derivation k L L → Matrix ι ι L} (hA : IsConnection A)
include hA

theorem covariant_contract_iterMatrix (hφ : φ ∈ (zeroModP L).dualAnnihilator) (i j : Fin d)
    (w : ι → L) : covariant (D j) (A (D j)) (contract φ (iterMatrix (D i) (A (D i))) *ᵥ w) =
      contract φ (iterMatrix (D i) (A (D i))) *ᵥ covariant (D j) (A (D j)) w +
        contract (dualDerivative φ (D j)) (iterMatrix (D i) (A (D i))) *ᵥ w := by
  rw [contract_iterMatrix_mulVec hx hD hφ, contract_iterMatrix_mulVec hx hD hφ,
    contract_iterMatrix_mulVec hx hD (dualDerivative_mem hx hφ _), covariant_contract, add_left_inj]
  exact congrArg _ (funext fun p => (commute_covariant hA (lie_dual hx hD j i)).iterate_right p w)

omit [DecidableEq ι] in
theorem covariant_mem {W : Submodule L (ι → L)} {w : ι → L}
    (h : ∀ j, covariant (D j) (A (D j)) w ∈ W) (δ : Derivation k L L) :
    covariant δ (A δ) w ∈ W := by
  have e : δ = ∑ j, δ (x j) • D j := Derivation.ext fun z => by
    rw [chain_rule hx hD δ z]
    refine Eq.trans ?_
      (map_sum (AddMonoidHom.mk' (fun δ' : Derivation k L L => δ' z) fun _ _ => rfl) _ _).symm
    exact Finset.sum_congr rfl fun j _ => mul_comm (D j z) (δ (x j))
  change differential hA w δ ∈ W
  rw [e, map_sum]
  exact W.sum_mem fun j _ => by rw [map_smul]; exact W.smul_mem _ (h j)

theorem exists_horizontal_eigenspace {v : ι → L} (hv : v ≠ 0)
    (h : ∀ i, PowersIn (D i) (A (D i)) {N | ∃ a : L, N *ᵥ v = a • v}) :
    ∃ W : Submodule L (ι → L), v ∈ W ∧ (∀ δ, ∀ w ∈ W, covariant δ (A δ) w ∈ W) ∧
      ∀ i, ∀ φ ∈ (zeroModP L).dualAnnihilator, ∃ a : L,
        ∀ w ∈ W, contract φ (iterMatrix (D i) (A (D i))) *ᵥ w = a • w := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  let N (s : Fin d × (zeroModP L).dualAnnihilator) : End L (ι → L) :=
    Matrix.mulVecLin (contract s.2.1 (iterMatrix (D s.1) (A (D s.1))))
  have hN (s) : ∃ a : L, N s v = a • v := exists_eigenvalue (h s.1) s.2.2
  choose χ hχ using hN
  obtain ⟨W, hW⟩ : ∃ W : Submodule L (ι → L), ∀ w, w ∈ W ↔ ∀ s, N s w = χ s • w :=
    ⟨⨅ s, (N s).eigenspace (χ s), by simp only [Submodule.mem_iInf, End.mem_eigenspace_iff,
      implies_true]⟩
  refine ⟨W, (hW v).2 hχ, fun δ w hw => covariant_mem hx hD hA (fun j => (hW _).2 ?_) δ,
    fun i φ hφ => ⟨χ (i, ⟨φ, hφ⟩), fun w hw => (hW w).1 hw (i, ⟨φ, hφ⟩)⟩⟩
  refine eigenvector_derivative (covariant_smul (D j) (A (D j))) (fun s => ?_) hv hχ ((hW w).1 hw)
  exact ⟨(s.1, ⟨_, dualDerivative_mem hx s.2.2 (D j)⟩),
    covariant_contract_iterMatrix hx hD hA s.2.2 s.1 j⟩

end Scalar

variable {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
  {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} {x : Fin d → L} {D : Fin d → Derivation k L L}

theorem exists_scalar_subconnection (hx : IsTranscendenceBasis k x) (hD : IsDual x D)
    {A : Derivation k L L → Matrix ι ι L} (hA : IsConnection A) {v : ι → L} (hv : v ≠ 0)
    (h : ∀ i, PowersIn (D i) (A (D i)) {N | ∃ a : L, N *ᵥ v = a • v}) :
    ∃ (r : ℕ) (P : Matrix ι (Fin r) L) (Q : Matrix (Fin r) ι L)
      (A' : Derivation k L L → Matrix (Fin r) (Fin r) L), Q * P = 1 ∧ (∃ u, v = P *ᵥ u) ∧
      IsConnection A' ∧ (∀ δ : Derivation k L L, P.map δ + A δ * P = P * A' δ) ∧
      ∀ i, PowersIn (D i) (A' (D i)) {N | ∃ a : L, N = a • 1} := by
  obtain ⟨W, hvW, hW, hscalar⟩ := Scalar.exists_horizontal_eigenspace hx hD hA hv h
  obtain ⟨r, P, Q, hQP, hP⟩ := Scalar.exists_frame W
  choose A' hA' using fun δ => Scalar.exists_restriction hP (hW δ)
  have hinj : Function.Injective P.mulVec := fun u u' e => by
    simpa [hQP] using congrArg Q.mulVec e
  refine ⟨r, P, Q, A', hQP, (hP v).1 hvW, Scalar.isConnection_of_injective hA hinj hA', hA',
    fun i => Scalar.powersIn_iff.2 fun φ hφ => ?_⟩
  obtain ⟨a, ha⟩ := hscalar i φ hφ
  refine Submodule.subset_span ⟨a, Matrix.ext_iff_mulVec.2 fun u => hinj ?_⟩
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, ← ha _ ((hP _).2 ⟨u, rfl⟩),
    Scalar.contract_iterMatrix_mulVec hx hD hφ, Scalar.contract_iterMatrix_mulVec hx hD hφ,
    Scalar.mulVec_contract]
  exact congrArg _ (funext fun p => (Scalar.semiconj_covariant (hA' (D i))).iterate_right p u)

end GrothendieckKatz
