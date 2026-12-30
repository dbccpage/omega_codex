import Gln.Reciprocity.RegularWeight.Families.Patching.AutomorphicDataStatements
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.UltraproductPowers
section

noncomputable section
namespace ChangeOfWeight
namespace KillingAfterLocalization

theorem coords {O C A X : Type} [CommRing O] [AddCommGroup C] [Module O C] [CommRing A] [Algebra O A] [AddCommGroup X]
    [Module A X] (I : Ideal A) {n : ℕ} (b : Module.Basis (Fin n) O C) (ε : X ≃+ (C →ₗ[O] A ⧸ I))
    (h : ∀ (a : A) x f, ε (a • x) f = Ideal.Quotient.mk I a * ε x f) :
    ∃ e : X ≃ₗ[A] (Fin n → A ⧸ I), ∀ x i, e x i = ε x (b i) := by
  let e₀ : X ≃+ (Fin n → A ⧸ I) := ε.trans (b.constr ℕ (M' := A ⧸ I)).symm.toAddEquiv
  have he : ∀ x i, e₀ x i = ε x (b i) := fun x i => rfl
  refine ⟨{ e₀ with map_smul' := fun a x => funext fun i => ?_ }, he⟩
  show e₀ (a • x) i = a • e₀ x i
  rw [he, he, h, Algebra.smul_def]
  rfl

theorem stdRedHolds : ChangeOfWeight.T.StdRed := by
  rintro F _ O _ L s ϖ hL lam hlam A _ _ _ I 𝔞 V M₀ n ⟨b⟩ ⟨ε, h1, h2, -⟩ ⟨ε', h1', h2', -⟩
  obtain ⟨e, he⟩ := coords I b ε h1
  obtain ⟨e', he'⟩ := coords (I ⊔ 𝔞) b ε' h1'
  let r : (A ⧸ I) →ₐ[A] A ⧸ (I ⊔ 𝔞) := Ideal.Quotient.factorₐ A le_sup_left
  have hr : Function.Surjective r := Ideal.Quotient.factor_surjective le_sup_left
  let g : V.X →ₗ[A] M₀.X := e'.symm.toLinearMap ∘ₗ (r.toLinearMap.compLeft (Fin n)) ∘ₗ e.toLinearMap
  have hg : ∀ v i, e' (g v) i = r (e v i) := fun v i => by
    simp [g]
  have hgf : ∀ v f, ε' (g v) f = r (ε v f) := by
    intro v
    have : ε' (g v) = (r.toLinearMap.restrictScalars O) ∘ₗ ε v := b.ext fun i => by
      rw [← he', hg, he]; rfl
    intro f
    rw [this]; rfl
  refine ⟨g, ?_, ?_, fun δ v => ε'.injective (LinearMap.ext fun f => ?_)⟩
  · intro y
    choose c hc using fun i => hr (e' y i)
    exact ⟨e.symm c, e'.injective (funext fun i => by rw [hg, e.apply_symm_apply, hc])⟩
  · refine le_antisymm (fun v hv => ?_) (Submodule.smul_le.2 fun a ha v _ => ?_)
    · have h0 : ∀ i, ∃ a ∈ 𝔞, Ideal.Quotient.mk I a = e v i := by
        intro i
        obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (e v i)
        have h3 : r (e v i) = 0 := by rw [← hg, LinearMap.mem_ker.1 hv, map_zero]; rfl
        rw [← hx] at h3
        obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (Ideal.Quotient.eq_zero_iff_mem.1 h3)
        exact ⟨z, hz, by rw [← hx, map_add, Ideal.Quotient.eq_zero_iff_mem.2 hy, zero_add]⟩
      choose a ha hae using h0
      have hv' : v = ∑ i, a i • e.symm (Pi.single i 1) := by
        apply e.injective
        rw [map_sum]
        funext j
        simp only [map_smul, LinearEquiv.apply_symm_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_ite,
          smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        rw [← hae, ← Algebra.algebraMap_eq_smul_one]
        rfl
      rw [hv']
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (ha i) trivial
    · rw [LinearMap.mem_ker, map_smul]
      apply e'.injective
      funext i
      rw [map_smul, map_zero, Pi.smul_apply, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_right ha), zero_mul]
      rfl
  · rw [hgf, h2, h2', hgf]

theorem stdPhiHolds : ChangeOfWeight.T.StdPhi := by
  rintro F _ O _ L s ϖ hL lam hlam A _ _ _ I V n S _ sA ⟨b⟩ ⟨ε, h1, -, -⟩ hb
  obtain ⟨e, -⟩ := coords I b ε h1
  refine ⟨Module.Finite.equiv e.symm, fun a => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hb.2 (Ideal.Quotient.mk I a)
    refine ⟨x, fun v => e.injective (funext fun i => ?_)⟩
    rw [map_smul, map_zero, Pi.smul_apply, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_sub, ← hx]
    simp
  · let _ := sA.toAlgebra
    let u : S ≃+* A ⧸ I := RingEquiv.ofBijective _ hb
    let w : (Fin n → S) ≃ₗ[S] RestrictedScalarsCarrier S V :=
      { ((AddEquiv.piCongrRight fun _ : Fin n => u.toAddEquiv).trans e.symm.toAddEquiv) with
        map_smul' := fun x c => by
          show e.symm (fun i => u (x * c i)) = sA x • e.symm (fun i => u (c i))
          rw [← map_smul]
          congr 1
          funext i
          rw [map_mul, Pi.smul_apply, Algebra.smul_def]
          rfl }
    exact Module.Flat.of_linearEquiv w.symm

end KillingAfterLocalization
end ChangeOfWeight

end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial TensorProduct

noncomputable section
namespace ChangeOfWeight
namespace KillingAfterLocalization

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] (S : Type) [CommRing S] [Algebra S A] (V M₀ : ProfiniteCoefficientModule A Δ)
  (𝔫 : Ideal S)

theorem fibEquiv (h : RedBy (𝔫.map (algebraMap S A)) V M₀) :
    ∃ e : CoefficientTensorProduct S V (ModuleCat.of S (S ⧸ 𝔫)) ≃ₗ[A] M₀.X,
      ∀ δ w, e (tAct S V (ModuleCat.of S (S ⧸ 𝔫)) δ w) = M₀.act δ (e w) := by
  obtain ⟨g, hs, hk, hδ⟩ := h
  let p : V.X →ₗ[A] CoefficientTensorProduct S V (ModuleCat.of S (S ⧸ 𝔫)) :=
    { toFun := fun v => (show RestrictedScalarsCarrier S V from v) ⊗ₜ[S] (1 : S ⧸ 𝔫)
      map_add' := fun a b => add_tmul _ _ _
      map_smul' := fun a v => (smul_tmul' a (show RestrictedScalarsCarrier S V from v) (1 : S ⧸ 𝔫)).symm }
  have hp : Function.Surjective p := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | tmul v n =>
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective n
      refine ⟨(s • v : RestrictedScalarsCarrier S V), ?_⟩
      show (s • v) ⊗ₜ[S] (1 : S ⧸ 𝔫) = _
      rw [smul_tmul, ← Algebra.algebraMap_eq_smul_one]
      rfl
    | add a b ha hb =>
      obtain ⟨x, rfl⟩ := ha
      obtain ⟨y, rfl⟩ := hb
      exact ⟨x + y, map_add _ _ _⟩
  have hker : LinearMap.ker p = LinearMap.ker g := by
    rw [hk]
    ext v
    have h1 : (show RestrictedScalarsCarrier S V from v) ⊗ₜ[S] (1 : S ⧸ 𝔫) = 0 ↔ (show RestrictedScalarsCarrier S V from v) ∈ (𝔫 • ⊤ : Submodule S (RestrictedScalarsCarrier S V)) := by
      rw [← (tensorQuotEquivQuotSMul (RestrictedScalarsCarrier S V) 𝔫).map_eq_zero_iff, ← map_one (Ideal.Quotient.mk 𝔫),
        tensorQuotEquivQuotSMul_tmul_mk, one_smul, Submodule.Quotient.mk_eq_zero]
    refine h1.trans ?_
    rw [← Submodule.restrictScalars_top S A, ← Ideal.smul_restrictScalars]
    rfl
  refine ⟨((p.quotKerEquivOfSurjective hp).symm.trans (Submodule.quotEquivOfEq _ _ hker)).trans
    (g.quotKerEquivOfSurjective hs), fun δ w => ?_⟩
  have key : ∀ v, (((p.quotKerEquivOfSurjective hp).symm.trans (Submodule.quotEquivOfEq _ _ hker)).trans
      (g.quotKerEquivOfSurjective hs)) (p v) = g v := by
    intro v
    have : (p.quotKerEquivOfSurjective hp).symm (p v) = Submodule.Quotient.mk v :=
      (LinearEquiv.symm_apply_eq _).2 rfl
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, this]
    rfl
  obtain ⟨v, rfl⟩ := hp w
  rw [show tAct S V (ModuleCat.of S (S ⧸ 𝔫)) δ (p v) = p (V.act δ v) from rfl, key, key, hδ]
end

theorem cmpFibHolds : ChangeOfWeight.T.CmpFib := by
  intro h1 h5 hF0 hQ hK l _ E m q k D U A Δ Tp _ _ _ _ _ _ F aug M₀ 𝒢 Γ I₀ _ _ K a₀ ι d W PP _ β σ Ψ hA hS hres hcpl hV hthr
    hred hM hc
  let _ := F.algS
  have hp : l.Prime := Fact.out
  have hN : Module.Finite F.S.R (ModuleCat.of F.S.R (F.S.R ⧸ RingHom.ker aug)) :=
    inferInstanceAs (Module.Finite F.S.R (F.S.R ⧸ RingHom.ker aug))
  obtain ⟨e, he⟩ := fibEquiv F.S.R F.V M₀ (RingHom.ker aug) hred
  have hq := tF_eq_pow_smul_top F.S.R F.V _ _ (h1 A Δ F.S.R F.V _ hres hV hN)
  have hiso := coefficientIsoInvariance_holds hK A Δ Tp U F.𝒜.𝔇 l F.𝒜.𝒦
    (F.Phi (maximalIdeal A) (ModuleCat.of F.S.R (F.S.R ⧸ RingHom.ker aug))) M₀ e hp hA hS he
    (fun i => ⟨i, fun v hv => by rw [hM]; exact mapAdic e.toLinearMap _ v (hq i ▸ hv)⟩)
    (fun i => ⟨i, fun v hv => by
      have h := mapAdic e.symm.toLinearMap _ v (hM i ▸ hv)
      rw [← hq i] at h
      exact h⟩)
  have hkill : ∀ j (t : F.𝒜.𝔇.Tr l), (∀ v : F.𝒜.𝒦.K j
      (F.Phi (maximalIdeal A) (ModuleCat.of F.S.R (F.S.R ⧸ RingHom.ker aug))), t • v = 0) ↔
      ∀ v : F.𝒜.𝒦.K j M₀, t • v = 0 := by
    intro j t
    obtain ⟨u⟩ := hiso j
    exact ⟨fun h v => u.symm.injective (by rw [map_smul, h, map_zero]), fun h v => u.injective (by rw [map_smul, h, map_zero])⟩
  obtain ⟨c1, c2, c3, c4⟩ := hc
  refine ⟨h5 hF0 hQ hK A Δ Tp U F.𝒜.𝔇 l hp hres hcpl F.S.R (F.sA : F.S.R →+* A) F.𝒜.𝒦 _ hA (tensor_module_finite F.S.R F.V _ hV hN)
      (fun a => by
        obtain ⟨s, hs⟩ := hthr a
        exact ⟨s, tensor_smul_eq_zero_left F.S.R F.V _ _ hs⟩),
    fun s hs => (hK A Δ Tp U F.𝒜.𝔇 l hp 1 0 F.𝒜.𝒦 (Or.inr hA)).2.1 (F.sA s) _ (tensor_smul_eq_zero_right F.S.R F.V _ s fun n => ?_),
    c1, fun c j => (hkill j _).2 ?_, fun j b hb => (hkill j _).2 (c3 j b hb), fun j b hb => c4 j b ((hkill j _).1 hb)⟩
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective n
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ hs)
  · have e1 : (F.ιS.comp (algebraMap (OE E) F.S.R)) c = ((F.𝒜.𝔇.alg l).comp (algebraMap (OE E) A)) c :=
      congrArg (F.𝒜.𝔇.alg l) (F.sA.commutes c)
    rw [e1]
    exact c2 c j

end KillingAfterLocalization
end ChangeOfWeight

end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace ChangeOfWeight
namespace BallPointValues

section
variable {A Δ : Type} [CommRing A] [Monoid Δ]

theorem smul_top_map_le {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (J : Ideal A)
    (φ : M →ₗ[A] N) : J • (⊤ : Submodule A M) ≤ (J • (⊤ : Submodule A N)).comap φ := by
  rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'']
  exact Submodule.smul_mono le_rfl le_top

def idealQuotientAction (V : ProfiniteCoefficientModule A Δ) (J : Ideal A) : Δ →* Module.End A (V.X ⧸ J • (⊤ : Submodule A V.X)) where
  toFun δ := Submodule.mapQ _ _ (V.act δ) (smul_top_map_le J (V.act δ))
  map_one' := by
    ext x
    simp
  map_mul' δ δ' := by
    ext x
    simp

def idealQuotientPMod (V : ProfiniteCoefficientModule A Δ) (J 𝔪 : Ideal A) (hF : ∀ i, V.F i = 𝔪 ^ i • ⊤) : ProfiniteCoefficientModule A Δ where
  X := V.X ⧸ J • (⊤ : Submodule A V.X)
  act := idealQuotientAction V J
  F i := 𝔪 ^ i • ⊤
  anti := fun i j hij => Submodule.smul_mono_left (Ideal.pow_le_pow_right hij)
  stab := fun i δ v hv => smul_top_map_le (𝔪 ^ i) (idealQuotientAction V J δ) hv
  fin := fun i => by
    have := V.fin i
    let ψ := Submodule.mapQ (V.F i) (𝔪 ^ i • (⊤ : Submodule A (V.X ⧸ J • (⊤ : Submodule A V.X))))
      (Submodule.mkQ _) (by rw [hF i]; exact smul_top_map_le _ _)
    refine Finite.of_surjective ψ ?_
    intro y
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
    exact ⟨Submodule.Quotient.mk x, rfl⟩

theorem idealQuotientPMod_X (V : ProfiniteCoefficientModule A Δ) (J 𝔪 : Ideal A) (hF : ∀ i, V.F i = 𝔪 ^ i • ⊤) :
    (idealQuotientPMod V J 𝔪 hF).X = (V.X ⧸ J • (⊤ : Submodule A V.X)) := rfl

theorem idealQuotientPMod_F (V : ProfiniteCoefficientModule A Δ) (J 𝔪 : Ideal A) (hF : ∀ i, V.F i = 𝔪 ^ i • ⊤) (i : ℕ) :
    (idealQuotientPMod V J 𝔪 hF).F i = 𝔪 ^ i • ⊤ := rfl

theorem redBy_idealQuotientPMod (V : ProfiniteCoefficientModule A Δ) (J 𝔪 : Ideal A) (hF : ∀ i, V.F i = 𝔪 ^ i • ⊤) : RedBy J V (idealQuotientPMod V J 𝔪 hF) :=
  ⟨Submodule.mkQ _, Submodule.mkQ_surjective _, Submodule.ker_mkQ _, fun _ _ => rfl⟩

theorem mem_smul_pi {M : Type} [AddCommGroup M] [Module A M] (J : Ideal A) {d : ℕ} (v : Fin d → M) :
    v ∈ J • (⊤ : Submodule A (Fin d → M)) ↔ ∀ k, v k ∈ J • (⊤ : Submodule A M) := by
  constructor
  · intro hv k
    exact smul_top_map_le J (LinearMap.proj k) hv
  · intro h
    rw [← Finset.univ_sum_single v]
    refine Submodule.sum_mem _ fun k _ => ?_
    have := smul_top_map_le J (LinearMap.single A (fun _ : Fin d => M) k) (h k)
    simpa using this

end
end BallPointValues
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace ChangeOfWeight
namespace BallPointValues

section
variable {A O Δ : Type} [CommRing A] [CommRing O] [Monoid Δ]

theorem mem_smul_quot (I J : Ideal A) (f : A →+* O) (hker : RingHom.ker f = I ⊔ J) (x : A) :
    Ideal.Quotient.mk I x ∈ J • (⊤ : Submodule A (A ⧸ I)) ↔ f x = 0 := by
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, ← Ideal.mem_comap, Ideal.Quotient.algebraMap_eq,
    Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker, ← RingHom.mem_ker, hker, sup_comm]

theorem e0_ex (I J 𝔪 : Ideal A) (f : A →+* O) (s : O →+* A) (hs : ∀ o, f (s o) = o)
    (hker : RingHom.ker f = I ⊔ J) {d : ℕ} (V : ProfiniteCoefficientModule A Δ) (hF : ∀ i, V.F i = 𝔪 ^ i • ⊤)
    (eV : V.X ≃ₗ[A] (Fin d → A ⧸ I)) :
    ∃ e₀ : (idealQuotientPMod V J 𝔪 hF).X ≃+ (Fin d → O), (∀ x v, e₀ (x • v) = f x • e₀ v) ∧
      ∀ (δ : Δ) (M : Matrix (Fin d) (Fin d) O),
        (∀ x, eV (V.act δ x) = (M.map ((Ideal.Quotient.mk I).comp s)).mulVec (eV x)) →
        ∀ y, e₀ ((idealQuotientPMod V J 𝔪 hF).act δ y) = M.mulVec (e₀ y) := by
  have hI : I ≤ RingHom.ker f := hker ▸ le_sup_left
  let fq : A ⧸ I →+* O := Ideal.Quotient.lift I f (fun a ha => hI ha)
  have hfq : ∀ a, fq (Ideal.Quotient.mk I a) = f a := fun a => Ideal.Quotient.lift_mk _ _ _
  letI : Module A (Fin d → O) := Module.compHom _ f
  let φ : V.X →ₗ[A] (Fin d → O) :=
    { toFun := fun x k => fq (eV x k)
      map_add' := fun x y => by
        funext k
        simp
      map_smul' := fun a x => by
        show (fun k => fq (eV (a • x) k)) = fun k => f a * fq (eV x k)
        funext k
        rw [map_smul, Pi.smul_apply, Algebra.smul_def, map_mul, Ideal.Quotient.algebraMap_eq, hfq] }
  have hφ : ∀ x k, φ x k = fq (eV x k) := fun _ _ => rfl
  have hsurj : Function.Surjective φ := fun w =>
    ⟨eV.symm (fun k => Ideal.Quotient.mk I (s (w k))), by
      funext k
      rw [hφ, LinearEquiv.apply_symm_apply, hfq, hs]⟩
  have hk : J • (⊤ : Submodule A V.X) = LinearMap.ker φ := by
    ext x
    rw [LinearMap.mem_ker]
    have h1 : x ∈ J • (⊤ : Submodule A V.X) ↔ eV x ∈ J • (⊤ : Submodule A (Fin d → A ⧸ I)) := by
      constructor
      · intro h
        exact smul_top_map_le J eV.toLinearMap h
      · intro h
        have := smul_top_map_le J eV.symm.toLinearMap h
        simpa using this
    rw [h1, mem_smul_pi, funext_iff]
    refine forall_congr' fun k => ?_
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (eV x k)
    rw [← hz, mem_smul_quot I J f hker, Pi.zero_apply, hφ, ← hz, hfq]
  let e := (Submodule.quotEquivOfEq _ _ hk).trans (φ.quotKerEquivOfSurjective hsurj)
  have he : ∀ x, e (Submodule.Quotient.mk x) = φ x := fun x => rfl
  refine ⟨e.toAddEquiv, fun x v => e.map_smul x v, fun δ M hM y => ?_⟩
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
  change e (Submodule.Quotient.mk (V.act δ y)) = M.mulVec (e (Submodule.Quotient.mk y))
  rw [he, he]
  funext k
  rw [hφ, hM, RingHom.map_mulVec, Matrix.map_map]
  have hm : M.map (⇑fq ∘ ⇑((Ideal.Quotient.mk I).comp s)) = M := by
    ext i j
    simp [hfq, hs]
  rw [hm]
  rfl

end
end BallPointValues
end ChangeOfWeight
end
end
