import Gln.Results.Clauses.IntegralRepresentations.IntermediateStatements

set_option autoImplicit false

noncomputable section
namespace MainClauses.IntegralRep
open NumberField IsDedekindDomain Polynomial Filter Topology Matrix Asymptotics
open scoped Classical

namespace TransportOfStructure

section Transport
variable {D D' : Datum} (M : D.Matches D') {ℓ r d : ℕ} [Fact ℓ.Prime]

def pushCont (R : D.G →ₜ* Mat r ℚ_[ℓ]) : D'.G →ₜ* Mat r ℚ_[ℓ] :=
  R.comp ⟨M.e.symm.toMulEquiv.toMonoidHom, M.e.symm.continuous⟩

def push (T : D.G →* Mat d ℂ) : D'.G →* Mat d ℂ := T.comp M.e.symm.toMulEquiv.toMonoidHom

def pull (T : D'.G →* Mat d ℂ) : D.G →* Mat d ℂ := T.comp M.e.toMulEquiv.toMonoidHom

@[simp] lemma pushCont_apply (R : D.G →ₜ* Mat r ℚ_[ℓ]) (σ) : pushCont M R (M.e σ) = R σ := congrArg R (M.e.symm_apply_apply σ)

@[simp] lemma push_apply (T : D.G →* Mat d ℂ) (σ) : push M T (M.e σ) = T σ := congrArg T (M.e.symm_apply_apply σ)

@[simp] lemma pull_apply (T : D'.G →* Mat d ℂ) (σ) : pull M T σ = T (M.e σ) := rfl

lemma forall_group {q : D'.G → Prop} : (∀ σ, q σ) ↔ ∀ σ, q (M.e σ) := M.e.surjective.forall

lemma forall_place {q : D'.P → Prop} : (∀ v, q v) ↔ ∀ v, q (M.b v) := M.b.surjective.forall

lemma densityOne_iff (s : Set D'.P) : D'.DensityOne s ↔ D.DensityOne {v | M.b v ∈ s} := by
  have h (t : Set D'.P) : t.ncard = {v | M.b v ∈ t}.ncard :=
    (Set.ncard_preimage_of_injective_subset_range M.b.injective (by simp)).symm
  simp only [Datum.DensityOne, h, Set.mem_ofPred_eq, M.norm]

variable {R : D.G →ₜ* Mat r ℚ_[ℓ]} {ι : ℚ_[ℓ] →+* ℂ}

lemma small {β : ℝ} (h : D.Small R β) : D'.Small (pushCont M R) β := by
  simpa only [Datum.Small, densityOne_iff M, Set.mem_ofPred_eq, forall_group M, M.frob, M.norm, pushCont_apply] using h

lemma admissible (h : D.Admissible R) : D'.Admissible (pushCont M R) := by
  refine ⟨(M.b.symm.injective.tendsto_cofinite.eventually h.1).mono ?_, h.2.imp fun _ => small M⟩
  simp only [forall_place M, forall_group M, M.inert, pushCont_apply, Equiv.symm_apply_apply]
  exact fun _ => id

lemma good {v} (h : D.Good R v) : D'.Good (pushCont M R) (M.b v) := by
  obtain ⟨p, hp, hv, hl, hu, h⟩ := h
  refine ⟨p, hp, (M.lies v p).2 hv, hl, M.unram p hp hu, ?_⟩
  simpa only [forall_place M, forall_group M, M.inert, M.lies, pushCont_apply] using h

lemma irred_push {T : D.G →* Mat d ℂ} (h : Irred T) : Irred (push M T) := by
  simpa only [Irred, Stable, forall_group M, push_apply] using h

lemma occurs_push {T : D.G →* Mat d ℂ} (h : D.Occurs R ι T) : D'.Occurs (pushCont M R) ι (push M T) := by
  obtain ⟨hT, e, B, h⟩ := h
  exact ⟨irred_push M hT, e, push M B, fun σ => h _⟩

lemma occurs_pull {T : D'.G →* Mat d ℂ} (h : D'.Occurs (pushCont M R) ι T) : D.Occurs R ι (pull M T) := by
  obtain ⟨hT, e, B, h⟩ := h
  refine ⟨?_, e, pull M B, fun σ => by simpa using h (M.e σ)⟩
  simpa only [Irred, Stable, forall_group M, pull_apply] using hT

include M

lemma integerTraces (h : D'.IntegerTraces) : D.IntegerTraces := by
  intro ℓ r _ R v hR hv
  obtain ⟨Q, h₁, h₂⟩ := h ℓ r _ _ (admissible M hR) (good M hv)
  exact ⟨Q, fun σ hσ => by simpa using h₁ _ ((M.frob v σ).2 hσ), fun β hβ => M.norm v ▸ h₂ β (small M hβ)⟩

lemma isPure (h : D'.FrobeniusEigenvaluesWeilNumbers) : D.FrobeniusEigenvaluesWeilNumbers := by
  intro ℓ r d _ R ι T hR hT
  obtain ⟨w, hw⟩ := h ℓ r d _ ι _ (admissible M hR) (occurs_push M hT)
  exact ⟨w, fun v σ hv hσ => by simpa only [push_apply, M.norm] using hw _ _ (good M hv) ((M.frob v σ).2 hσ)⟩

lemma polynomialFields (h : D'.PolynomialFields) : D.PolynomialFields := by
  intro ℓ r d _ R ι T hR hT
  obtain ⟨E, P, hE, h₁, h₂⟩ := h ℓ r d _ ι _ (admissible M hR) (occurs_push M hT)
  refine ⟨E, fun v => P (M.b v), hE, fun v σ hv hσ => by simpa using h₁ _ _ (good M hv) ((M.frob v σ).2 hσ), fun τ => ?_⟩
  obtain ⟨d', T', hT', h₃⟩ := h₂ τ
  exact ⟨d', pull M T', occurs_pull M hT', fun v σ hv hσ => h₃ _ _ (good M hv) ((M.frob v σ).2 hσ)⟩

lemma riemannUnitary (h : D'.RiemannUnitary) : D.RiemannUnitary := by
  intro ℓ r d _ R ι T S hR hT hS hg
  obtain ⟨α, F, hα, hF⟩ := h ℓ r d _ ι _ (M.b '' S) (admissible M hR) (occurs_push M hT) (hS.image _)
    ((forall_place M).2 fun v hv => good M (hg v (by simpa using hv)))
  simp only [forall_group M, push_apply, M.cyc] at hF
  refine ⟨fun v => α (M.b v), F, fun v hv σ hσ => by simpa using hα _ (by simpa using hv) _ ((M.frob v σ).2 hσ),
    fun s hs => ?_, hF.holomorphic, hF.riemann, hF.count⟩
  let c : (Sᶜ : Set D.P) ≃ ((M.b '' S)ᶜ : Set D'.P) := M.b.subtypeEquiv (by simp)
  refine (c.hasProd_iff.2 (hF.hasProd s hs)).congr_fun fun v => ?_
  exact congrArg (fun q => factorOf (α (M.b v)) q s) (M.norm v).symm

lemma primeSum (h : D'.PrimeSum) : D.PrimeSum := by
  intro ℓ r _ R ι θ C a S I _ d T hθ hS ha hT htr
  refine (h ℓ r (pushCont M R) ι θ C (fun v => a (M.b.symm v)) (M.b '' S) I d (fun i => push M (T i)) hθ (hS.image _)
    ((forall_place M).2 fun v hv => ?_) (fun i => irred_push M (hT i)) fun σ => htr _).congr_left fun x => ?_
  · obtain ⟨h₁, h₂⟩ := ha v (by simpa using hv)
    exact ⟨good M h₁, by simpa only [forall_group M, M.frob, M.norm, pushCont_apply, Equiv.symm_apply_apply] using h₂⟩
  · rw [← finsum_comp_equiv M.b]
    simp only [forall_group M, push_apply, M.cyc, Set.mem_ofPred_eq, M.norm, Equiv.symm_apply_apply, M.b.injective.mem_set_image]

lemma chebotarev (h : D'.Chebotarev) : D.Chebotarev := by
  intro s hs
  refine ((h (M.b '' s) ((densityOne_iff M _).2 (by simpa using hs))).preimage M.e.toHomeomorph.isOpenMap).mono ?_
  rintro σ ⟨_, ⟨v, hv, rfl⟩, hp, hσ⟩
  exact ⟨v, hv, M.norm v ▸ hp, (M.frob v σ).1 hσ⟩

end Transport
end TransportOfStructure

theorem transport : St_transport := fun _ _ ⟨M⟩ h =>
  ⟨TransportOfStructure.integerTraces M h.integerTraces, TransportOfStructure.isPure M h.pure, TransportOfStructure.polynomialFields M h.polynomialFields,
    TransportOfStructure.riemannUnitary M h.riemannUnitary, TransportOfStructure.primeSum M h.primeSum, TransportOfStructure.chebotarev M h.chebotarev⟩

namespace TransportOfStructure

lemma continuous_of_fixes {G F L : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Field F] [Field L] [Algebra F L]
    (f : G →* (L ≃ₐ[F] L)) (h : ∀ x, ∀ᶠ g in 𝓝 1, f g x = x) : Continuous f := by
  refine continuous_of_continuousAt_one f fun s hs => ?_
  rw [map_one, krullTopology_mem_nhds_one_iff] at hs
  obtain ⟨E, _, hE⟩ := hs
  let b := Module.finBasis F E
  refine (eventually_all.2 fun i => h (b i)).mono fun g hg => hE fun x => ?_
  have : (f g).toLinearMap.comp E.val.toLinearMap = E.val.toLinearMap := b.ext hg
  exact LinearMap.congr_fun this x

lemma cyclotomicCharacter_congr {L L' : Type} [Field L] [Field L'] [IsAlgClosed L] [IsAlgClosed L'] [CharZero L] [CharZero L']
    (ℓ : ℕ) [Fact ℓ.Prime] (φ : L ≃+* L') (σ : L ≃+* L) (σ' : L' ≃+* L') (h : ∀ x, σ' (φ x) = φ (σ x)) :
    cyclotomicCharacter L' ℓ σ' = cyclotomicCharacter L ℓ σ := by
  refine Units.ext (PadicInt.ext_of_toZModPow.1 fun n => ZMod.val_injective _ ?_)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot L (ℓ ^ n)
  have hζ' := hζ.map_of_injective φ.injective
  refine hζ'.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ?_
  rw [← cyclotomicCharacter.spec ℓ σ' _ hζ'.pow_eq_one, h, cyclotomicCharacter.spec ℓ σ _ hζ.pow_eq_one, map_pow]

section Field
variable {K : Type} [Field K] [NumberField K] {k : IntermediateField ℚ Qbar} (f : K ≃+* k) (φ : AlgebraicClosure K ≃+* Qbar)
  (hφ : ∀ x, φ (algebraMap K _ x) = f x)

def galEquiv : Gal K ≃* k.fixingSubgroup where
  toFun σ := ⟨AlgEquiv.ofRingEquiv (f := φ.symm.trans (σ.toRingEquiv.trans φ)) fun q => by simp,
    (f.surjective.forall).2 fun x => by
      change φ (σ (φ.symm (f x))) = f x
      rw [← hφ, φ.symm_apply_apply, σ.commutes]⟩
  invFun τ := AlgEquiv.ofRingEquiv (f := φ.trans (τ.1.toRingEquiv.trans φ.symm)) fun x => by
    change φ.symm (τ.1 (φ _)) = _
    rw [φ.symm_apply_eq, hφ]
    exact τ.2 (f x)
  left_inv σ := by ext; simp
  right_inv τ := by ext; simp
  map_mul' σ τ := by ext; simp

omit [NumberField K] in
lemma galEquiv_apply (σ : Gal K) (x) : (galEquiv f φ hφ σ).1 (φ x) = φ (σ x) :=
  congrArg (fun y => φ (σ y)) (φ.symm_apply_apply x)

omit [NumberField K] in
lemma continuous_galEquiv : Continuous (galEquiv f φ hφ) := by
  refine continuous_induced_rng.2 (continuous_of_fixes (k.fixingSubgroup.subtype.comp (galEquiv f φ hφ).toMonoidHom) fun y => ?_)
  obtain ⟨x, rfl⟩ := φ.surjective y
  filter_upwards [(stabilizer_isOpen_of_isIntegral (K := K) x).mem_nhds (one_mem _)] with σ hσ
  exact (galEquiv_apply f φ hφ σ x).trans (congrArg φ hσ)

def galHomeo : Gal K ≃ₜ* k.fixingSubgroup :=
  { galEquiv f φ hφ with
    continuous_toFun := continuous_galEquiv f φ hφ
    continuous_invFun := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := (galEquiv f φ hφ).toEquiv) (continuous_galEquiv f φ hφ) }

def placeEquiv : Place K ≃ Place k := HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv f)

omit [NumberField K] in
lemma mem_placeEquiv (v : Place K) (x) : RingOfIntegers.mapRingEquiv f x ∈ (placeEquiv f v).asIdeal ↔ x ∈ v.asIdeal := by
  change (RingOfIntegers.mapRingEquiv f).symm _ ∈ v.asIdeal ↔ _
  rw [RingEquiv.symm_apply_apply]

lemma norm_placeEquiv [NumberField k] (v : Place K) : norm (placeEquiv f v) = norm v :=
  (Nat.card_congr (Ideal.quotientEquiv v.asIdeal (placeEquiv f v).asIdeal (RingOfIntegers.mapRingEquiv f)
    (Ideal.comap_symm _)).toEquiv).symm

lemma exists_prime_iff (v : Place K) (σ : Gal K) (n : ℕ) :
    (∃ 𝔓 : Ideal (𝓞 Qbar), 𝔓.IsPrime ∧ 𝔓.LiesOver (placeEquiv f v).asIdeal ∧ ∀ x, (galHomeo f φ hφ σ).1 • x - x ^ n ∈ 𝔓) ↔
      ∃ 𝔓, IsPrimeOver 𝔓 v ∧ ∀ x, σ • x - x ^ n ∈ 𝔓 := by
  let Φ := RingOfIntegers.mapRingEquiv φ
  have h₁ (x) : (galHomeo f φ hφ σ).1 • Φ x = Φ (σ • x) := RingOfIntegers.ext (galEquiv_apply f φ hφ σ x)
  have h₂ (x : 𝓞 K) : Φ (algebraMap _ _ x) = algebraMap _ _ (RingOfIntegers.mapRingEquiv f x) := RingOfIntegers.ext (hφ x)
  have hs : Function.Surjective (Ideal.comap Φ) := fun I => ⟨I.map Φ, Ideal.comap_map_of_bijective Φ Φ.bijective⟩
  rw [hs.exists]
  refine exists_congr fun 𝔓 => ?_
  rw [IsPrimeOver, and_assoc]
  refine and_congr ⟨fun _ => inferInstance, fun _ => ?_⟩ (and_congr ?_ ?_)
  · rw [← Ideal.map_comap_eq_self_of_equiv Φ 𝔓]
    infer_instance
  · simp only [Ideal.liesOver_iff, Ideal.ext_iff, (RingOfIntegers.mapRingEquiv f).surjective.forall, mem_placeEquiv, Ideal.mem_comap, h₂]
  · simp only [Φ.surjective.forall, h₁, Ideal.mem_comap, map_sub, map_pow]

def matching (hd : St_discr) [NumberField k] : (ofField K).Matches (ofSub k) where
  e := galHomeo f φ hφ
  b := placeEquiv f
  norm := norm_placeEquiv f
  frob v σ := by
    dsimp only
    rw [norm_placeEquiv]
    exact exists_prime_iff f φ hφ v σ _
  inert v σ := by simpa only [pow_one, InInertiaOf] using exists_prime_iff f φ hφ v σ 1
  lies v p := by simpa only [map_natCast, LiesOver] using mem_placeEquiv f v p
  unram p hp h := hd k p hp (discr_eq_discr_of_ringEquiv K f ▸ h)
  cyc ℓ _ σ := congrArg (fun u : ℤ_[ℓ]ˣ => (u.1 : ℚ_[ℓ])) (cyclotomicCharacter_congr ℓ φ _ _ (galEquiv_apply f φ hφ σ))

end Field
end TransportOfStructure

theorem «matches» (h₁ : St_discr) : St_matches := by
  intro K _ _
  have : IsAlgClosure ℚ (AlgebraicClosure K) := ⟨inferInstance, Algebra.IsAlgebraic.trans ℚ K _⟩
  let φ := IsAlgClosure.equiv ℚ (AlgebraicClosure K) Qbar
  let g : K →ₐ[ℚ] Qbar := φ.toAlgHom.comp (IsScalarTower.toAlgHom ℚ K _)
  let f : K ≃+* g.fieldRange := (AlgEquiv.ofInjectiveField g).toRingEquiv
  have := NumberField.of_ringEquiv _ _ f
  exact ⟨g.fieldRange, this, ⟨TransportOfStructure.matching f φ.toRingEquiv (fun _ => rfl) h₁⟩⟩

end MainClauses.IntegralRep
