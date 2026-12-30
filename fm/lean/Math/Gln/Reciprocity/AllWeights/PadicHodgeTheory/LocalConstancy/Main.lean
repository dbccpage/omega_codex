import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalConstancy.Statement
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalConstancy.AlgebraicPoint
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalConstancy.DenseNumberField
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalConstancy.CrystallineMap
import Gln.Reciprocity.AllWeights.EtaleCohomology.KisinLocalConstancy.Correspondence

set_option maxHeartbeats 200000

noncomputable section

open AlgebraicGeometry CategoryTheory Limits UnitarySimilitudeShimura

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace Loc.Final

open DeRhamLocal Matrix TensorProduct Constancy

section Linear

variable {R K M N : Type} [CommRing R] [CommRing K] [Algebra R K] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {r : ℕ}

theorem exists_coordinates (b : Module.Basis (Fin r) K (K ⊗[R] M)) : ∃ c : M →ₗ[R] Fin r → K, IsBaseChange K c ∧
    ∀ (u : M →ₗ[R] M) (t : M), c (u t) = LinearMap.toMatrix b b (u.baseChange K) *ᵥ c t :=
  ⟨(b.equivFun.toLinearMap.restrictScalars R).comp (TensorProduct.mk R K M 1), IsBaseChange.of_equiv b.equivFun fun _ => rfl,
    fun u t => (LinearMap.toMatrix_mulVec_repr b b (u.baseChange K) (1 ⊗ₜ t)).symm⟩

theorem exists_basis {c : M →ₗ[R] Fin r → K} (h : IsBaseChange K c) : ∃ b : Module.Basis (Fin r) K (K ⊗[R] M),
    ∀ (u : M →ₗ[R] M) (P : Matrix (Fin r) (Fin r) K), (∀ t, c (u t) = P *ᵥ c t) → LinearMap.toMatrix b b (u.baseChange K) = P := by
  refine ⟨Module.Basis.ofEquivFun h.equiv, fun u P hP => ?_⟩
  have key : ∀ z, h.equiv (u.baseChange K z) = P *ᵥ h.equiv z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x t => rw [LinearMap.baseChange_tmul, h.equiv_tmul, h.equiv_tmul, hP, Matrix.mulVec_smul]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, Matrix.mulVec_add]
  ext i j
  rw [LinearMap.toMatrix_apply, Module.Basis.ofEquivFun_repr_apply, key, Module.Basis.coe_ofEquivFun]
  simp

theorem isBaseChange_comp {c : N →ₗ[R] Fin r → K} (h : IsBaseChange K c) (e : M ≃ₗ[R] N) : IsBaseChange K (c.comp e.toLinearMap) :=
  IsBaseChange.of_equiv ((e.baseChange R K M N).trans h.equiv) fun t => by
    simp [h.equiv_tmul]

theorem exists_transfer (e : M ≃ₗ[R] N) {c : N →ₗ[R] Fin r → K} (h : IsBaseChange K c) : ∃ c' : M →ₗ[R] Fin r → K, IsBaseChange K c' ∧
    ∀ (u : M →ₗ[R] M) (v : N →ₗ[R] N) (P : Matrix (Fin r) (Fin r) K), (∀ t, e (u t) = v (e t)) → (∀ t, c (v t) = P *ᵥ c t) →
      ∀ t, c' (u t) = P *ᵥ c' t :=
  ⟨_, isBaseChange_comp h e, fun _ _ _ he hc t => (congrArg c (he t)).trans (hc (e t))⟩

theorem symm_apply (e : M ≃ₗ[R] N) {u : M →ₗ[R] M} {v : N →ₗ[R] N} (he : ∀ t, e (u t) = v (e t)) (t : N) :
    e.symm (v t) = u (e.symm t) := by
  rw [LinearEquiv.symm_apply_eq, he, e.apply_symm_apply]

theorem tmul_one_eq {L B : Type} [IsFractionRing R K] [CommRing L] [Algebra R L] [Algebra K L] [IsScalarTower R K L] [CommRing B]
    [Algebra R B] (β : K →+* B) (h : ∀ c : R, β (algebraMap R K c) = algebraMap R B c) (c : K) :
    algebraMap K L c ⊗ₜ[R] (1 : B) = (1 : L) ⊗ₜ[R] β c := by
  have same : (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := L) (B := B)).comp (algebraMap K L) =
      (Algebra.TensorProduct.includeRight (R := R) (A := L) (B := B)).toRingHom.comp β :=
    IsLocalization.ringHom_ext (nonZeroDivisors R) (RingHom.ext fun x => by
      change algebraMap K L (algebraMap R K x) ⊗ₜ[R] (1 : B) = (1 : L) ⊗ₜ[R] β (algebraMap R K x)
      rw [h, ← IsScalarTower.algebraMap_apply, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_tmul])
  exact RingHom.congr_fun same c

end Linear

variable {p r : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

section Cohomology

variable {X Y : Scheme.{0}} {i : ℕ}

theorem exists_coordinates_pull (b : Module.Basis (Fin r) ℚ_[p] ((EtaleCohomologyTheory.W p).H X i)) :
    ∃ c : EtaleCohomologyTheory.IntegralAdicCohomology p X i →ₗ[ℤ_[p]] Fin r → ℚ_[p], IsBaseChange ℚ_[p] c ∧
      ∀ (u : X ⟶ X) t, c (integralCohomologyPullback p u i t) = LinearMap.toMatrix b b ((EtaleCohomologyTheory.W p).pull u i) *ᵥ c t := by
  obtain ⟨c, hc, h⟩ := exists_coordinates (R := ℤ_[p]) (K := ℚ_[p]) (M := EtaleCohomologyTheory.IntegralAdicCohomology p X i) b
  refine ⟨c, hc, fun u => ?_⟩
  rw [pull_eq]
  generalize integralCohomologyPullback p u i = u'
  exact h u'

theorem exists_basis_pull {c : EtaleCohomologyTheory.IntegralAdicCohomology p X i →ₗ[ℤ_[p]] Fin r → ℚ_[p]} (h : IsBaseChange ℚ_[p] c) :
    ∃ b : Module.Basis (Fin r) ℚ_[p] ((EtaleCohomologyTheory.W p).H X i), ∀ (u : X ⟶ X) (P : Matrix (Fin r) (Fin r) ℚ_[p]),
      (∀ t, c (integralCohomologyPullback p u i t) = P *ᵥ c t) → LinearMap.toMatrix b b ((EtaleCohomologyTheory.W p).pull u i) = P := by
  obtain ⟨b, hb⟩ := exists_basis h
  refine ⟨b, fun u => ?_⟩
  rw [pull_eq]
  generalize integralCohomologyPullback p u i = u'
  exact hb u'

variable {A : Type} [CommRing A] [Algebra ℚ A] {d : ℕ} {f₁ : Y ⟶ Spec (.of A)}

theorem isRep_iff (h₁ : SP d f₁) {B I : Type} [CommRing B] {a : A →+* B} {γ : I → B →+* B} {ρ : I → Matrix (Fin r) (Fin r) ℚ_[p]} :
    IsRep (family p h₁ i) a γ ρ ↔ ∃ c : EtaleCohomologyTheory.IntegralAdicCohomology p (bc f₁ a) i →ₗ[ℤ_[p]] Fin r → ℚ_[p], IsBaseChange ℚ_[p] c ∧
      ∀ j, ∃ h : (γ j).comp a = a, ∀ t, c (integralCohomologyPullback p (along f₁ (γ j) h) i t) = ρ j *ᵥ c t := Iff.rfl

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {a : A →+* K} {f : X ⟶ Spec (.of K)} {g₁ : X ⟶ Y}

theorem exists_isRep (h₁ : SP d f₁) (square : IsPullback g₁ f f₁ (spectrumMap₂ a)) {ρ : Gal(Ω/K) →* GL (Fin r) 𝕂} (h : IsCohomology f i ρ) :
    ∃ ρ' : Gal(Ω/K) → Matrix (Fin r) (Fin r) ℚ_[p], (∀ g, (ρ g).val = (ρ' g).map (algebraMap ℚ_[p] 𝕂)) ∧
      IsRep (family p h₁ i) ((algebraMap K Ω).comp a) (fun g : Gal(Ω/K) => (g : Ω →+* Ω)) ρ' := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨e, he⟩ := exists_equiv (ℓ := p) (Ω := Ω) square i
  obtain ⟨c, hc, h⟩ := exists_coordinates_pull b
  obtain ⟨c', hc', h'⟩ := exists_transfer e hc
  refine ⟨_, hb, (isRep_iff h₁).2 ⟨c', hc', fun g => ?_⟩⟩
  have fix : (g : Ω →+* Ω).comp ((algebraMap K Ω).comp a) = (algebraMap K Ω).comp a := RingHom.ext fun z => g.commutes (a z)
  exact ⟨fix, h' _ _ _ (he g fix) (h _)⟩

theorem exists_isCohomology [IsAlgClosed Ω] [CharZero Ω] (h₁ : SP d f₁) (square : IsPullback g₁ f f₁ (spectrumMap₂ a)) {I : Type}
    (s : I → Gal(Ω/K)) (ρ' : I → Matrix (Fin r) (Fin r) ℚ_[p])
    (h : IsRep (family p h₁ i) ((algebraMap K Ω).comp a) (fun j => (s j : Ω →+* Ω)) ρ') :
    ∃ ρ : Gal(Ω/K) →* GL (Fin r) 𝕂, IsCohomology f i ρ ∧ ∀ j, (ρ (s j)).val = (ρ' j).map (algebraMap ℚ_[p] 𝕂) := by
  obtain ⟨c, hc, h⟩ := (isRep_iff h₁).1 h
  obtain ⟨e, he⟩ := exists_equiv (ℓ := p) (Ω := Ω) square i
  obtain ⟨c', hc', h'⟩ := exists_transfer e.symm hc
  obtain ⟨b, hb⟩ := exists_basis_pull hc'
  obtain ⟨ρ, hρ⟩ := exists_isCohomology_of_basis b
  refine ⟨ρ, ⟨b, hρ⟩, fun j => ?_⟩
  obtain ⟨fix, same⟩ := h j
  rw [hρ, hb _ _ (h' _ _ _ (symm_apply e (he (s j) fix)) same)]

end Cohomology

section Point

variable {A : Type} [CommRing A] {𝓕 : Family p A}

theorem reindex {B I J : Type} [CommRing B] {a : A →+* B} {γ : I → B →+* B} {ρ : I → Matrix (Fin r) (Fin r) ℚ_[p]}
    (h : IsRep 𝓕 a γ ρ) (φ : J → I) {γ' : J → B →+* B} (same : ∀ j, γ' j = γ (φ j)) : IsRep 𝓕 a γ' (ρ ∘ φ) := by
  obtain rfl : γ' = fun j => γ (φ j) := funext same
  obtain ⟨c, hc, h⟩ := h
  exact ⟨c, hc, fun j => h (φ j)⟩

abbrev Pair (F : IntermediateField ℚ_[p] 𝕂) (ε : AlgebraicClosure ℚ →+* 𝕂) (k : IntermediateField ℚ (AlgebraicClosure ℚ)) : Type :=
  {x : Gal(𝕂/F) × Gal(AlgebraicClosure ℚ/k) // ∀ z, ε (x.2 z) = x.1 (ε z)}

theorem exists_point [Algebra ℚ A] [Algebra.FiniteType ℚ A] (F : IntermediateField ℚ_[p] 𝕂) [FiniteDimensional ℚ_[p] F]
    (ε : AlgebraicClosure ℚ →+* 𝕂) {a : A →+* F} {ρ : Gal(𝕂/F) → Matrix (Fin r) (Fin r) ℚ_[p]}
    (h : IsRep 𝓕 ((algebraMap F 𝕂).comp a) (fun g : Gal(𝕂/F) => (g : 𝕂 →+* 𝕂)) ρ) :
    ∃ (k : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField k) (b : A →+* k) (ρ₀ : Pair F ε k → Matrix (Fin r) (Fin r) ℚ_[p]),
      (∀ g : PadicAbsoluteGaloisGroup₃ p, g ∈ F.fixingSubgroup ↔ ∀ x ∈ k, g (ε x) = ε x) ∧
      IsRep 𝓕 ((algebraMap k (AlgebraicClosure ℚ)).comp b) (fun x : Pair F ε k => (x.1.2 : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ)) ρ₀ ∧
      Sim (fun x : Pair F ε k => x.1.1.restrictScalars ℚ_[p]) (fun x => ρ x.1.1) ρ₀ := by
  have := finiteIndex_fixingSubgroup F
  have fibre : IsFibre 𝓕 F.fixingSubgroup ((algebraMap F 𝕂).comp a) (ρ ∘ F.fixingSubgroupEquiv) :=
    reindex h _ fun g => RingHom.ext fun _ => rfl
  obtain ⟨b, ρ', fibre', sim⟩ := exists_algebraic 𝓕 ε fibre
  obtain ⟨k, nf, b₀, rfl, dense⟩ := Loc.exists_numberField F ε b fun g hg z => by
    obtain ⟨c, -, hc⟩ := fibre'
    obtain ⟨fix, -⟩ := hc ⟨g, hg⟩
    exact RingHom.congr_fun fix z
  obtain ⟨e, he⟩ := Induction.exists_closed 𝓕 (a := (algebraMap k (AlgebraicClosure ℚ)).comp b₀) (j := ε) rfl
  refine ⟨k, nf, b₀, ρ' ∘ fun x : Pair F ε k => F.fixingSubgroupEquiv.symm x.1.1, dense, ?_, ?_⟩
  · refine (reindex fibre' _ (γ' := fun x : Pair F ε k => (x.1.1 : 𝕂 →+* 𝕂)) fun x => RingHom.ext fun _ => rfl).of_matches e.symm
      fun x => (he _ _ (RingHom.ext x.2)).2
  · have sim' := sim.comp fun x : Pair F ε k => F.fixingSubgroupEquiv.symm x.1.1
    have left : (ρ ∘ F.fixingSubgroupEquiv) ∘ (fun x : Pair F ε k => F.fixingSubgroupEquiv.symm x.1.1) = fun x => ρ x.1.1 :=
      funext fun x => congrArg ρ (F.fixingSubgroupEquiv.apply_symm_apply _)
    rw [left] at sim'
    exact sim'

end Point

theorem exists_period {I : Type} {g : I → PadicAbsoluteGaloisGroup₃ p} {ρ ρ' : I → Matrix (Fin r) (Fin r) ℚ_[p]} (h : Sim g ρ ρ') :
    ∃ τ : GL (Fin r) (PadicHodge.Bcris p), τ.val.map PadicHodge.φB = τ.val ∧ ∀ j,
      ((ρ j).map (algebraMap ℚ_[p] 𝕂)).map (· ⊗ₜ[ℤ_[p]] (1 : PadicHodge.Bcris p)) * τ.val.map (fun z => (1 : 𝕂) ⊗ₜ[ℤ_[p]] PadicHodge.σB (g j) z) =
        τ.val.map (fun z => (1 : 𝕂) ⊗ₜ[ℤ_[p]] z) * ((ρ' j).map (algebraMap ℚ_[p] 𝕂)).map (· ⊗ₜ[ℤ_[p]] (1 : PadicHodge.Bcris p)) := by
  obtain ⟨τ, τ', mem, inv, comm⟩ := h
  obtain ⟨α, scalar, galois, frob⟩ := exists_toCris (p := p)
  obtain ⟨ν, inj, hν⟩ : ∃ ν : FrobeniusFixedRing p →+* ExtendedRobbaField p, Function.Injective ν ∧ ∀ z, ν z = z := ⟨(FrobeniusFixedRing p).val.toRingHom, Subtype.val_injective, fun _ => rfl⟩
  obtain ⟨T, rfl⟩ : ∃ T : Matrix (Fin r) (Fin r) (FrobeniusFixedRing p), T.map ν = τ := ⟨fun i j => ⟨_, (mem i j).1⟩, Matrix.ext fun _ _ => hν _⟩
  obtain ⟨T', rfl⟩ : ∃ T' : Matrix (Fin r) (Fin r) (FrobeniusFixedRing p), T'.map ν = τ' := ⟨fun i j => ⟨_, (mem i j).2⟩, Matrix.ext fun _ _ => hν _⟩
  have one : T * T' = 1 := Matrix.map_injective inj (by
    change (T * T').map ν = (1 : Matrix (Fin r) (Fin r) (FrobeniusFixedRing p)).map ν
    rw [Matrix.map_mul, inv, Matrix.map_one _ (map_zero ν) (map_one ν)])
  have unit : T.map α * T'.map α = 1 := by rw [← Matrix.map_mul, one, Matrix.map_one _ (map_zero α) (map_one α)]
  refine ⟨⟨T.map α, T'.map α, unit, mul_eq_one_comm.1 unit⟩, Matrix.ext fun i j => frob _, fun j => ?_⟩
  obtain ⟨G, hG⟩ : ∃ G : Matrix (Fin r) (Fin r) (FrobeniusFixedRing p), G.map ν = (T.map ν).map (g j • ·) :=
    ⟨fun a b => ⟨_, smul_mem_frobeniusFixedRing (g j) (mem a b).1⟩, Matrix.ext fun _ _ => hν _⟩
  have const : ∀ P : Matrix (Fin r) (Fin r) ℚ_[p], (P.map (algebraMap ℚ_[p] (FrobeniusFixedRing p))).map ν = P.map (algebraMap ℚ_[p] (ExtendedRobbaField p)) :=
    fun P => Matrix.ext fun _ _ => hν _
  have rel : (ρ j).map (algebraMap ℚ_[p] (FrobeniusFixedRing p)) * G = T * (ρ' j).map (algebraMap ℚ_[p] (FrobeniusFixedRing p)) := Matrix.map_injective inj (by
    change (_ * G).map ν = (T * _).map ν
    rw [Matrix.map_mul, Matrix.map_mul, hG, const, const, comm])
  obtain ⟨β, hβ⟩ : ∃ β : FrobeniusFixedRing p →+* 𝕂 ⊗[ℤ_[p]] PadicHodge.Bcris p, ∀ z, β z = (1 : 𝕂) ⊗ₜ[ℤ_[p]] α z :=
    ⟨(Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := 𝕂) (B := PadicHodge.Bcris p)).toRingHom.comp α, fun _ => rfl⟩
  have const' : ∀ P : Matrix (Fin r) (Fin r) ℚ_[p], (P.map (algebraMap ℚ_[p] 𝕂)).map (· ⊗ₜ[ℤ_[p]] (1 : PadicHodge.Bcris p)) =
      (P.map (algebraMap ℚ_[p] (FrobeniusFixedRing p))).map β := fun P => Matrix.ext fun a b =>
    (tmul_one_eq (α.comp (algebraMap ℚ_[p] (FrobeniusFixedRing p))) scalar (P a b)).trans (hβ _).symm
  have left : (T.map α).map (fun z => (1 : 𝕂) ⊗ₜ[ℤ_[p]] PadicHodge.σB (g j) z) = G.map β := Matrix.ext fun a b => by
    have entry : ν (G a b) = g j • ν (T a b) := congrFun (congrFun hG a) b
    rw [hν, hν] at entry
    exact (congrArg (fun z => (1 : 𝕂) ⊗ₜ[ℤ_[p]] z) (galois _ _ _ entry).symm).trans (hβ _).symm
  have right : (T.map α).map (fun z => (1 : 𝕂) ⊗ₜ[ℤ_[p]] z) = T.map β := Matrix.ext fun a b => (hβ _).symm
  change _ * (T.map α).map _ = (T.map α).map _ * _
  rw [const', const', left, right, ← Matrix.map_mul, ← Matrix.map_mul, rel]

end Loc.Final

open Loc.Final in
theorem localConstancyAtP : LocalConstancyAtP := by
  intro p _ F _ X f d hf i ε
  refine ⟨EtaleCohomologyOfVarieties.exists_isCohomology p (PadicAlgCl p) hf.sp i, fun r ρ hρ => ?_⟩
  obtain ⟨A, _, _, _, a, Y, f₁, g₁, h₁, square⟩ := hf.exists_model
  have sp := h₁.sp
  obtain ⟨ρ', hρ', rep⟩ := exists_isRep sp square hρ
  obtain ⟨k, nf, b, ρ₁, dense, rep₀, sim⟩ := exists_point F ε rep
  obtain ⟨ρ₀, coh, hρ₀⟩ := Loc.Final.exists_isCohomology sp (IsPullback.of_hasPullback f₁ (spectrumMap₂ b))
    (fun x : Pair F ε k => x.1.2) ρ₁ rep₀
  obtain ⟨τ, frob, comm⟩ := exists_period sim
  refine ⟨k, nf, _, pullback.snd f₁ (spectrumMap₂ b), ρ₀, τ, dense, h₁.of_isPullback (IsPullback.of_hasPullback _ _), coh, frob, fun g σ h => ?_⟩
  rw [hρ' g, show (ρ₀ σ).val = _ from hρ₀ ⟨(g, σ), h⟩]
  exact comm ⟨(g, σ), h⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
