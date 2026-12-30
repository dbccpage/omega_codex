import Gln.Reciprocity.RegularWeight.Families.Patching.FiniteSlopeFunctor
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.OneParameterDatum
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.AbstractStep
section

noncomputable section
namespace ChangeOfWeight
namespace T
def HeckeGenerationHypothesis : Prop := ForAllPatchedFunctors fun A _ Δ _ Tp _ U 𝔇 p => ∀ (𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ)) (V : ProfiniteCoefficientModule A Δ) (r : ℕ)
  (tY : Fin r → Tp), IsAnchoredToPlainComplexes 𝔇 p 𝒦 →
  (∀ t, ∃ e : Fin r → ℕ, ∀ n (a : FiniteCoefficientModule A Δ) j (v : (𝔇.D n a).X j), 𝔇.ut n t • v = (∏ i, 𝔇.ut n (tY i) ^ e i) • v) →
  (∀ i, ∃ P : Polynomial A, P.Monic ∧ ∀ j (v : 𝒦.K j V), P.eval₂ (𝔇.alg p) (𝔇.utT p (tY i)) • v = 0) →
  ∀ f : 𝔇.Tr p, ∃ g ∈ Subring.closure (PrimeToPHeckeImage 𝔇 p ∪ Set.range (𝔇.utT p)), ∃ N : ℕ,
    ∀ j (v : 𝒦.K j V), (((p : ℕ) : 𝔇.Tr p) ^ N * f) • v = g • v
end T
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace ChangeOfWeight
namespace T
def ConeIsoTopNilpotentSummand : Prop := ∀ (A Δ Tp : Type) [CommRing A] [Monoid Δ] [One Tp] (U : Ultrafilter ℕ) (𝔇 : PatchedFunctor A Δ Tp U)
  (p : ℕ) [Fact p.Prime] (𝒦₀ 𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ)) (t : Tp) (u₀ yA : A) (Vy V₀ : ProfiniteCoefficientModule A Δ) (δ : ℕ)
  (A₀ : Subring A) (B : ∀ n, Subring (𝔇.H n)) (eV : Vy.X ≃+ (ℕ → V₀.X)),
  (∀ (M : ProfiniteCoefficientModule A Δ) j, Nonempty (𝒦₀.K j M ≃ₗ[𝔇.Tr p]
      LocalizedModule (Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n)) (Pk.PlainCohomologyLimit 𝔇 M j))) →
  (∀ (M : ProfiniteCoefficientModule A Δ) j, Nonempty (𝒦.K j M ≃ₗ[𝔇.Tr p]
      LocalizedModule (Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n)) (Pk.FiniteSlopeCohomologyLimit 𝔇 t (u₀ * (1 + yA)) M j))) →
  ProfiniteCoefficientModule.IsCokernelOfSmul yA Vy V₀ →
  (∀ v : V₀.X, yA • v = 0) → (∀ δ' v, eV (Vy.act δ' v) = fun m => V₀.act δ' (eV v m)) →
  (∀ c ∈ A₀, ∀ v, eV (c • v) = fun m => c • eV v m) →
  (∀ v m, eV (yA • v) m = if m = 0 then 0 else eV v (m - 1)) →
  (∀ i, ∃ k, ∀ v ∈ Vy.F k, ∀ m < i, eV v m ∈ V₀.F i) →
  (∀ i, ∃ k, ∀ v, (∀ m < k, eV v m ∈ V₀.F k) → v ∈ Vy.F i) →
  u₀ ∈ A₀ → (∀ a : A, ∃ b ∈ A₀, ∃ c : A, a = b + yA * c) →
  (∀ n, ∀ c ∈ A₀, 𝔇.s n c ∈ B n) → (∀ n, B n ≤ 𝔇.H0 n) →
  (∀ n, Algebra.adjoin (B n) (insert (𝔇.s n yA) (Set.range (𝔇.ut n))) = ⊤) →
  (∀ n (a b : FiniteCoefficientModule A Δ) (k : ℕ) (e : b.X ≃+ (Fin k → a.X)), (∀ v : a.X, yA • v = 0) →
      (∀ δ' v, e (b.act δ' v) = fun i => a.act δ' (e v i)) → (∀ c ∈ A₀, ∀ v, e (c • v) = fun i => c • e v i) →
      (∀ v i, e (yA • v) i = if h : (i : ℕ) = 0 then 0 else e v ⟨i - 1, by omega⟩) →
      (𝔇.I ^ 𝔇.κ n • ⊤ : Submodule A b.X) = ⊥ → (𝔇.I ^ 𝔇.κ n • ⊤ : Submodule A a.X) = ⊥ →
      ∃ E : ∀ j, (𝔇.D n b).X j ≃+ (Fin k → (𝔇.D n a).X j),
        (∀ j v, E (j + 1) ((𝔇.D n b).d j v) = fun i => (𝔇.D n a).d j (E j v i)) ∧
        (∀ j (h : 𝔇.H n), h ∈ B n ∨ h ∈ Set.range (𝔇.ut n) → ∀ v, E j (h • v) = fun i => h • E j v i) ∧
        ∀ j v i, E j (𝔇.s n yA • v) i = if h : (i : ℕ) = 0 then 0 else E j v ⟨i - 1, by omega⟩) →
  (∀ n, Transcendental (Algebra.adjoin (B n) (Set.range (𝔇.ut n))) (𝔇.s n yA)) →
  ∀ (hu : IsUnit (𝔇.alg p u₀)),
  (∀ j, IsFiniteAfterInvertingP (𝔇.alg p) p (𝒦₀.K j V₀)) → (∀ j, IsFiniteAfterInvertingP (𝔇.alg p) p (𝒦.K j Vy)) →
  Subsingleton (𝒦.K 0 Vy) ∧ (∀ j (v : 𝒦₀.K j V₀), 𝔇.alg p yA • v = 0) ∧
  (∀ x : 𝔇.Tr p, ∃ s ∈ (Subring.closure ((𝔇.alg p '' (A₀ : Set A)) ∪ {x | ∃ g : ∀ n, 𝔇.H n, (∀ n, g n ∈ B n) ∧ x = algebraMap _ (𝔇.Tr p) g} ∪
      (Set.range (𝔇.utT p) ∪ {↑(hu.unit⁻¹), (IsLocalization.Away.invSelf ((p : ℕ) : ∀ n, 𝔇.H n) : 𝔇.Tr p)}))), ∀ j (v : 𝒦₀.K j V₀), x • v = s • v) ∧
  (∀ x : 𝔇.Tr p, ∃ s ∈ (Subring.closure ((𝔇.alg p '' (A₀ : Set A)) ∪ {x | ∃ g : ∀ n, 𝔇.H n, (∀ n, g n ∈ B n) ∧ x = algebraMap _ (𝔇.Tr p) g} ∪
      (Set.range (𝔇.utT p) ∪ {↑(hu.unit⁻¹), (IsLocalization.Away.invSelf ((p : ℕ) : ∀ n, 𝔇.H n) : 𝔇.Tr p)}))), ∀ j (v : 𝒦.K j Vy), x • v = s • v) ∧
  (∀ (z' : 𝔇.Tr p →+* Ql p) (ξ : Ideal (𝔇.Tr p)) (_ : ξ.IsPrime), ξ ≤ RingHom.ker z' → (∃ j, lgP ξ (𝒦.K j Vy) ≠ 0) →
    ‖z' (𝔇.alg p yA)‖ < 1) ∧
  ∀ j, ∃ (N C : Submodule (𝔇.Tr p) (𝒦₀.K j V₀)) (Ψ : 𝒦.K (j + 1) Vy ≃+ N), IsCompl N C ∧
    (∀ s ∈ (Subring.closure ((𝔇.alg p '' (A₀ : Set A)) ∪ {x | ∃ g : ∀ n, 𝔇.H n, (∀ n, g n ∈ B n) ∧ x = algebraMap _ (𝔇.Tr p) g} ∪
      (Set.range (𝔇.utT p) ∪ {↑(hu.unit⁻¹), (IsLocalization.Away.invSelf ((p : ℕ) : ∀ n, 𝔇.H n) : 𝔇.Tr p)}))), ∀ v, ((Ψ (s • v) : N) : 𝒦₀.K j V₀) = s • (Ψ v : 𝒦₀.K j V₀)) ∧
    (∀ v, ((Ψ (𝔇.alg p yA • v) : N) : 𝒦₀.K j V₀) = (↑(hu.unit⁻¹) * 𝔇.utT p t - 1) • (Ψ v : 𝒦₀.K j V₀)) ∧
    ∀ (z : 𝔇.Tr p →+* Ql p) (ξ : Ideal (𝔇.Tr p)) (_ : ξ.IsPrime), ξ ≤ RingHom.ker z →
      ‖z (𝔇.utT p t) / z (𝔇.alg p u₀) - 1‖ < 1 → lgP ξ C = 0
def PlainConeAlgebraComparison : Prop := ∀ (T A : Type) [CommRing T] [CommRing A] (Ob : Type 1) (𝒦₀ 𝒦 : DeltaFunctor T Ob) (V₀ Vy : Ob)
  (α : A →+* T) (p : ℕ) [Fact p.Prime] (A₀ : Subring A) (yA : A) (S : Subring T) (uT u0 : T) (δ : ℕ) (hu : IsUnit u0),
  IsUnit ((p : ℕ) : T) → (∀ a ∈ A₀, α a ∈ S) → (∀ a : A, ∃ b ∈ A₀, ∃ c : A, a = b + yA * c) → uT ∈ S →
  ↑(hu.unit⁻¹) ∈ S → (∀ j, IsFiniteAfterInvertingP α p (𝒦₀.K j V₀)) → (∀ j, IsFiniteAfterInvertingP α p (𝒦.K j Vy)) →
  (∀ j (v : 𝒦₀.K j V₀), α yA • v = 0) →
  (∀ x : T, ∃ s ∈ S, ∀ j (v : 𝒦₀.K j V₀), x • v = s • v) → (∀ x : T, ∃ s ∈ S, ∀ j (v : 𝒦.K j Vy), x • v = s • v) →
  Subsingleton (𝒦.K 0 Vy) →
  (∀ (z' : T →+* Ql p) (ξ : Ideal T) (_ : ξ.IsPrime), ξ ≤ RingHom.ker z' → (∃ j, lgP ξ (𝒦.K j Vy) ≠ 0) →
    ‖z' (α yA)‖ < 1) →
  (∀ j, ∃ (N C : Submodule T (𝒦₀.K j V₀)) (Ψ : 𝒦.K (j + 1) Vy ≃+ N), IsCompl N C ∧
    (∀ s ∈ S, ∀ v, ((Ψ (s • v) : N) : 𝒦₀.K j V₀) = s • (Ψ v : 𝒦₀.K j V₀)) ∧
    (∀ v, ((Ψ (α yA • v) : N) : 𝒦₀.K j V₀) = (↑(hu.unit⁻¹) * uT - 1) • (Ψ v : 𝒦₀.K j V₀)) ∧
    ∀ (z : T →+* Ql p) (ξ : Ideal T) (_ : ξ.IsPrime), ξ ≤ RingHom.ker z → ‖z uT / z u0 - 1‖ < 1 → lgP ξ C = 0) →
  (∀ (z : T →+* Ql p), z (α yA) = 0 → ‖z uT / z u0 - 1‖ < 1 → Good 𝒦₀ V₀ (RingHom.ker z) δ →
    ∃ z' : T →+* Ql p, (∀ s ∈ S, z' s = z s) ∧ z' (α yA) = z uT / z u0 - 1 ∧ Good 𝒦 Vy (RingHom.ker z') δ) ∧
  ∀ (z' : T →+* Ql p), Good 𝒦 Vy (RingHom.ker z') δ →
    ∃ z : T →+* Ql p, (∀ s ∈ S, z s = z' s) ∧ z (α yA) = 0 ∧ Good 𝒦₀ V₀ (RingHom.ker z) δ
end T
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace PlainFunctorLocalLength

variable {T : Type} [CommRing T]

theorem lengthAtPrime_eq_zero_iff (ξ : Ideal T) [ξ.IsPrime] (X : Type) [AddCommGroup X] [Module T X] :
    lgP ξ X = 0 ↔ ∀ m : X, ∃ t ∉ ξ, t • m = 0 := by
  unfold lgP
  rw [Module.length_eq_zero_iff]
  constructor
  · intro h m
    have h0 : LocalizedModule.mk m (1 : ξ.primeCompl) = LocalizedModule.mk 0 1 := Subsingleton.elim _ _
    rw [LocalizedModule.mk_eq] at h0
    obtain ⟨u, hu⟩ := h0
    refine ⟨u, u.2, ?_⟩
    simpa [Submonoid.smul_def] using hu
  · intro h
    refine subsingleton_of_forall_eq 0 (fun a => ?_)
    induction a using LocalizedModule.induction_on with
    | h m s =>
      obtain ⟨t, ht, htm⟩ := h m
      rw [← LocalizedModule.zero_mk s, LocalizedModule.mk_eq]
      refine ⟨⟨t, ht⟩, ?_⟩
      simp only [Submonoid.smul_def, smul_zero]
      rw [smul_comm, htm, smul_zero]

theorem mem_of_lengthAtPrime_ne_zero (ξ : Ideal T) [ξ.IsPrime] (X : Type) [AddCommGroup X] [Module T X]
    (h : lgP ξ X ≠ 0) (x : T) (hx : ∀ v : X, x • v = 0) : x ∈ ξ := by
  by_contra hn
  exact h ((lengthAtPrime_eq_zero_iff ξ X).2 fun m => ⟨x, hn, hx m⟩)

theorem lengthAtPrime_eq_of_isCompl (ξ : Ideal T) [ξ.IsPrime] (M : Type) [AddCommGroup M] [Module T M]
    (N C : Submodule T M) (hNC : IsCompl N C) (hC : lgP ξ C = 0) : lgP ξ M = lgP ξ N := by
  have hC' := (lengthAtPrime_eq_zero_iff ξ C).1 hC
  let f := LocalizedModule.map ξ.primeCompl N.subtype
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    induction a using LocalizedModule.induction_on with
    | h n s =>
      have h1 : f (LocalizedModule.mk n s) = LocalizedModule.mk (n : M) s := by
        simp [f, LocalizedModule.map_mk]
      rw [h1, ← LocalizedModule.zero_mk s, LocalizedModule.mk_eq] at ha
      obtain ⟨u, hu⟩ := ha
      rw [← LocalizedModule.zero_mk s, LocalizedModule.mk_eq]
      refine ⟨u, ?_⟩
      apply Subtype.ext
      simpa using hu
  have hsurj : Function.Surjective f := by
    intro a
    induction a using LocalizedModule.induction_on with
    | h m s =>
      have hm : m ∈ N ⊔ C := by rw [hNC.sup_eq_top]; trivial
      obtain ⟨n, hn, c, hc, rfl⟩ := Submodule.mem_sup.1 hm
      obtain ⟨t, ht, htc⟩ := hC' ⟨c, hc⟩
      have htc' : t • c = 0 := by
        have := congrArg Subtype.val htc
        simpa using this
      refine ⟨LocalizedModule.mk ⟨n, hn⟩ s, ?_⟩
      simp only [f, LocalizedModule.map_mk, Submodule.subtype_apply]
      rw [LocalizedModule.mk_eq]
      refine ⟨⟨t, ht⟩, ?_⟩
      simp only [Submonoid.smul_def, smul_add]
      rw [smul_comm (t : T) (s : T) c, htc', smul_zero, add_zero]
  unfold lgP
  exact ((LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).length_eq).symm

theorem dim_eq (S : Subring T) (ξ ξ' : Ideal T) [ξ.IsPrime] [ξ'.IsPrime]
    (h1 : ∀ x : T, ∃ s ∈ S, x - s ∈ ξ) (h2 : ∀ x : T, ∃ s ∈ S, x - s ∈ ξ')
    (hS : ∀ s ∈ S, s ∈ ξ ↔ s ∈ ξ') : ringKrullDim (T ⧸ ξ) = ringKrullDim (T ⧸ ξ') := by
  let φ : S →+* T ⧸ ξ := (Ideal.Quotient.mk ξ).comp S.subtype
  let φ' : S →+* T ⧸ ξ' := (Ideal.Quotient.mk ξ').comp S.subtype
  have sφ : Function.Surjective φ := by
    intro q
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨s, hs, hx⟩ := h1 x
    refine ⟨⟨s, hs⟩, ?_⟩
    simp only [φ, RingHom.comp_apply, Subring.subtype_apply]
    rw [Ideal.Quotient.eq, ← neg_sub]
    exact ξ.neg_mem hx
  have sφ' : Function.Surjective φ' := by
    intro q
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨s, hs, hx⟩ := h2 x
    refine ⟨⟨s, hs⟩, ?_⟩
    simp only [φ', RingHom.comp_apply, Subring.subtype_apply]
    rw [Ideal.Quotient.eq, ← neg_sub]
    exact ξ'.neg_mem hx
  have hk : RingHom.ker φ = RingHom.ker φ' := by
    ext s
    simp only [RingHom.mem_ker, φ, φ', RingHom.comp_apply, Subring.subtype_apply,
      Ideal.Quotient.eq_zero_iff_mem]
    exact hS s s.2
  let e : T ⧸ ξ ≃+* T ⧸ ξ' :=
    ((RingHom.quotientKerEquivOfSurjective sφ).symm.trans (Ideal.quotEquivOfEq hk)).trans
      (RingHom.quotientKerEquivOfSurjective sφ')
  exact ringKrullDim_eq_of_ringEquiv e

end PlainFunctorLocalLength
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight.WeightStepBaseData

section
variable {T : Type} [CommRing T]

def familyAnnihilator {ι : Type} (M : ι → Type) [∀ j, AddCommGroup (M j)] [∀ j, Module T (M j)] : Ideal T where
  carrier := {f | ∀ j (v : M j), f • v = 0}
  add_mem' := by
    intro a b ha hb j v
    rw [add_smul, ha j v, hb j v, add_zero]
  zero_mem' := by
    intro j v
    exact zero_smul _ _
  smul_mem' := by
    intro c f hf j v
    rw [smul_eq_mul, mul_smul, hf j v, smul_zero]

theorem mem_familyAnnihilator {ι : Type} (M : ι → Type) [∀ j, AddCommGroup (M j)] [∀ j, Module T (M j)] (f : T) :
    f ∈ familyAnnihilator M ↔ ∀ j (v : M j), f • v = 0 := Iff.rfl

theorem lengthAtPrime_ne_zero_of_le {P P' : Ideal T} [P.IsPrime] [P'.IsPrime] (h : P ≤ P') (X : Type) [AddCommGroup X] [Module T X]
    (hP : lgP P X ≠ 0) : lgP P' X ≠ 0 := by
  intro hQ
  apply hP
  rw [PlainFunctorLocalLength.lengthAtPrime_eq_zero_iff] at hQ ⊢
  intro m
  obtain ⟨t, ht, htm⟩ := hQ m
  exact ⟨t, fun h' => ht (h h'), htm⟩

theorem sup_of_good {Ob : Type 1} (𝒦 : DeltaFunctor T Ob) (V : Ob) (P : Ideal T) [P.IsPrime] (δ : ℕ)
    (h : Good 𝒦 V P δ) : 𝒦.Sup P V := by
  obtain ⟨ξ, hξ, hle, -, -, hchi⟩ := h
  haveI := hξ
  have hex : ∃ j, lgP ξ (𝒦.K j V) ≠ 0 := by
    by_contra hn
    have hn' : ∀ j, lgP ξ (𝒦.K j V) = 0 := fun j => not_not.1 (not_exists.1 hn j)
    apply hchi
    unfold DeltaFunctor.chi alternatingLength
    simp [hn']
  obtain ⟨j, hj⟩ := hex
  exact ⟨j, lengthAtPrime_ne_zero_of_le hle _ hj⟩

theorem mem_of_sup {Ob : Type 1} (𝒦 : DeltaFunctor T Ob) (V : Ob) (P : Ideal T) [P.IsPrime] (hs : 𝒦.Sup P V) (f : T)
    (hf : ∀ j (v : 𝒦.K j V), f • v = 0) : f ∈ P := by
  obtain ⟨j, hj⟩ := hs
  exact PlainFunctorLocalLength.mem_of_lengthAtPrime_ne_zero P _ hj f (hf j)

theorem monic_of_fin {S A : Type} [CommRing S] [CommRing A] {I : Type} (sA : S →+* A) (alg : A →+* T)
    (e : I → T) {M : ℕ → Type} [∀ j, AddCommGroup (M j)] [∀ j, Module T (M j)]
    (h : ∃ s : Finset (MvPolynomial I S), ∀ g, ∃ c : MvPolynomial I S → S, ∀ j (v : M j),
      MvPolynomial.eval₂Hom (alg.comp sA) e (g - ∑ x ∈ s, MvPolynomial.C (c x) * x) • v = 0) (i : I) :
    ∃ P : Polynomial A, P.Monic ∧ ∀ j (v : M j), P.eval₂ alg (e i) • v = 0 := by
  classical
  obtain ⟨s, hs⟩ := h
  let π : T →+* T ⧸ familyAnnihilator M := Ideal.Quotient.mk (familyAnnihilator M)
  letI : Algebra S (T ⧸ familyAnnihilator M) := (π.comp (alg.comp sA)).toAlgebra
  let φ : MvPolynomial I S →ₐ[S] T ⧸ familyAnnihilator M := MvPolynomial.aeval fun i => π (e i)
  have hφ : ∀ g, φ g = π (MvPolynomial.eval₂Hom (alg.comp sA) e g) := by
    intro g
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left]
    rfl
  have hC : ∀ (a : S) (x : MvPolynomial I S), φ (MvPolynomial.C a * x) = a • φ x := by
    intro a x
    rw [map_mul, Algebra.smul_def]
    congr 1
    exact MvPolynomial.aeval_C _ _
  have hmem : ∀ g, φ g ∈ Submodule.span S (φ '' (s : Set (MvPolynomial I S))) := by
    intro g
    obtain ⟨c, hc⟩ := hs g
    have h0 : φ (g - ∑ x ∈ s, MvPolynomial.C (c x) * x) = 0 := by
      rw [hφ]
      exact Ideal.Quotient.eq_zero_iff_mem.2 ((mem_familyAnnihilator M _).2 hc)
    rw [map_sub, sub_eq_zero] at h0
    rw [h0, map_sum]
    refine Submodule.sum_mem _ fun x hx => ?_
    rw [hC]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)
  have hfg : (Subalgebra.toSubmodule φ.range).FG := by
    have heq : Subalgebra.toSubmodule φ.range = Submodule.span S (φ '' (s : Set (MvPolynomial I S))) := by
      apply le_antisymm
      · intro y hy
        obtain ⟨g, rfl⟩ := (AlgHom.mem_range φ).1 ((Subalgebra.mem_toSubmodule _).1 hy)
        exact hmem g
      · rw [Submodule.span_le]
        rintro _ ⟨x, -, rfl⟩
        exact (Subalgebra.mem_toSubmodule _).2 ((AlgHom.mem_range φ).2 ⟨x, rfl⟩)
    rw [heq]
    exact Submodule.fg_span (s.finite_toSet.image _)
  have hint : IsIntegral S (π (e i)) :=
    IsIntegral.of_mem_of_fg φ.range hfg _ ((AlgHom.mem_range φ).2 ⟨MvPolynomial.X i, MvPolynomial.aeval_X _ _⟩)
  obtain ⟨p, hpm, hp⟩ := hint
  refine ⟨p.map sA, hpm.map sA, fun j v => ?_⟩
  have h1 : π ((p.map sA).eval₂ alg (e i)) = 0 := by
    rw [Polynomial.eval₂_map, Polynomial.hom_eval₂]
    exact hp
  exact (mem_familyAnnihilator M _).1 (Ideal.Quotient.eq_zero_iff_mem.1 h1) j v
end

end ChangeOfWeight.WeightStepBaseData
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight
section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A Δ Tp : Type} [CommRing A] [IsLocalRing A] [Algebra (OE E) A] [Monoid Δ] [One Tp] {Wt : Type}
  {V : Wt → ProfiniteCoefficientModule A Δ} {J : Wt → Ideal D.R₀.R} {Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop}
  {x₀ : (ℕ → G) → Ql l} {r : ℕ}
def OneParameterSetting.HeckeComponentThrough (W : OneParameterSetting E m q k D U ex Q Dn A Δ Tp Wt V J Ref x₀ r) (ξ : OPt W.𝓔) (B : CompleteNoetherianLocalAlgebra E)
    (cB : W.PP →+* B.R) (z₀ : OPt B) (D₀ : ℕ) : Prop :=
  IsDomain B.R ∧ Function.Surjective cB ∧
  (∀ o : OE E, cB (MvPolynomial.C (algebraMap (OE E) A o)) = algebraMap (OE E) B.R o) ∧
  (∀ p, z₀ (cB p) = ξ (W.β p)) ∧
  ∀ M : ℕ, ∃ (B' : CompleteNoetherianLocalAlgebra E) (ι' : B.R →ₐ[OE E] B'.R) (z' : OPt B'), DilAt W.ϖ M D₀ B B' ι' z₀ z' ∧
    ∀ x : B'.R, x ≠ 0 → ∃ (w : Pt B') (z : W.𝒜.𝔇.Tr l →+* Ql l) (e : Fin r → A), w x ≠ 0 ∧
      (∀ p, w (ι' (cB p)) = z (W.α p)) ∧ e ∈ W.L.Cls ∧
      (∀ i, ∃ o : OE E, e i = algebraMap (OE E) A o ∧ z (W.𝒜.𝔇.alg l (W.L.σ i)) = (o : Ql l)) ∧
      W.𝒜.𝒦.Sup (RingHom.ker z) (W.L.Vc e) ∧ z W.𝒜.g ≠ 0
end

namespace T
def FullComponentInFamily : Prop := ∀ {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp] {Wt : Type}
  {V : Wt → ProfiniteCoefficientModule A'.R Δ} {J : Wt → Ideal D.R₀.R} {Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop}
  {x₀ : (ℕ → G) → Ql l} {r : ℕ} (W : OneParameterSetting E m q k D U ex Q Dn A'.R Δ Tp Wt V J Ref x₀ r) (δ : ℕ) (c₀ : G)
  (hc : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L) (a : (ℕ → G) → OE E) (ε₀ : ℝ),
  W.Hyp δ c₀ hc a ε₀ → ∀ (s : Fin 2) (c' : ℕ) (ξ : OPt W.𝓔), W.c - W.b ≤ c' → ξ ∈ W.DiagonalGaloisPoints s c' →
  ∀ (B : CompleteNoetherianLocalAlgebra E) (cB : W.PP →+* B.R) (z₀ : OPt B) (D₀ : ℕ), W.HeckeComponentThrough ξ B cB z₀ D₀ →
  ∃ (Ω : CompleteNoetherianLocalAlgebra E) (w : W.𝓔.R →ₐ[OE E] Ω.R) (ι : B.R →ₐ[OE E] Ω.R), IsDomain Ω.R ∧ ((l : ℕ) : Ω.R) ≠ 0 ∧
    Function.Injective ι ∧ (∀ p, w (W.β p) = ι (cB p)) ∧ RingHom.ker w ≤ RingHom.ker ξ ∧
    (D₀ + W.fr + 1 : ℕ) ≤ quotientKrullDim W.𝓔 (RingHom.ker w) ∧ W.J₁ ≤ RingHom.ker (w.comp W.f')
def HeckeB : Prop := ∀ {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp] {Wt : Type}
  {V : Wt → ProfiniteCoefficientModule A'.R Δ} {J : Wt → Ideal D.R₀.R} {Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop}
  {x₀ : (ℕ → G) → Ql l} {r : ℕ} (W : OneParameterSetting E m q k D U ex Q Dn A'.R Δ Tp Wt V J Ref x₀ r) (δ : ℕ) (c₀ : G)
  (hc : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L) (a : (ℕ → G) → OE E) (ε₀ : ℝ),
  W.Hyp δ c₀ hc a ε₀ → ∀ (s : Fin 2) (c' : ℕ) (ξ : OPt W.𝓔), W.c - W.b ≤ c' → ξ ∈ W.DiagonalGaloisPoints s c' →
  ∀ (t : ℕ) (ht : t < r) (z : W.𝒜.𝔇.Tr l →+* Ql l), W.HeckeGaloisLinked z (OPt.pt ξ) →
  ∀ (P : Ideal (W.𝒜.𝔇.Tr l)) (_ : P.IsPrime), P ≤ RingHom.ker z →
    W.𝒜.𝒦.Sup P (W.L.Dp t fun i => (if s = 0 then W.L.e₀ else W.L.e₁) ⟨i, lt_trans i.2 ht⟩) →
    ((δ + (r - t) : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (W.𝒜.𝔇.Tr l ⧸ P) →
  ∃ (B : CompleteNoetherianLocalAlgebra E) (cB : W.PP →+* B.R) (z₀ : OPt B), W.HeckeComponentThrough ξ B cB z₀ (δ + (r - t)) ∧
    ∀ p, cB p = 0 ↔ W.α p ∈ P
end T
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace ChangeOfWeight
namespace LocalizedLimitAnnihilation

def psSh (R X : Type) [CommRing R] [AddCommGroup X] [Module R X] : (ℕ → X) →ₗ[R] (ℕ → X) where
  toFun f m := if m = 0 then 0 else f (m - 1)
  map_add' f g := funext fun m => by by_cases h : m = 0 <;> simp [h]
  map_smul' c f := funext fun m => by by_cases h : m = 0 <;> simp [h]

def psSer (R X : Type) [CommRing R] [AddCommGroup X] [Module R X] (P : ℕ → R) : (ℕ → X) →ₗ[R] (ℕ → X) where
  toFun f m := ∑ i ∈ Finset.range (m + 1), P i • f (m - i)
  map_add' f g := funext fun m => by simp [Finset.sum_add_distrib, smul_add]
  map_smul' c f := funext fun m => by simp [Finset.smul_sum, smul_comm c]

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ}

def sR (𝔇 : PatchedFunctor A Δ Tp U) (p : ℕ) (A₀ : Subring A) (B : ∀ n, Subring (𝔇.H n)) (u₀ : A)
    (hu : IsUnit (𝔇.alg p u₀)) : Subring (𝔇.Tr p) :=
  Subring.closure ((𝔇.alg p '' (A₀ : Set A)) ∪ {x | ∃ g : ∀ n, 𝔇.H n, (∀ n, g n ∈ B n) ∧ x = algebraMap _ (𝔇.Tr p) g} ∪
      (Set.range (𝔇.utT p) ∪ {↑(hu.unit⁻¹), (IsLocalization.Away.invSelf ((p : ℕ) : ∀ n, 𝔇.H n) : 𝔇.Tr p)}))

abbrev DegreeLimitModule (𝔇 : PatchedFunctor A Δ Tp U) (M : ProfiniteCoefficientModule A Δ) (j : ℕ) : Type := ↥(Pk.plainCohomologySystem 𝔇 M j).lim

def Hyp (𝔇 : PatchedFunctor A Δ Tp U) (p : ℕ) (𝒦₀ 𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ)) (t : Tp) (u₀ yA : A)
    (Vy V₀ : ProfiniteCoefficientModule A Δ) (A₀ : Subring A) (B : ∀ n, Subring (𝔇.H n)) (eV : Vy.X ≃+ (ℕ → V₀.X)) : Prop :=
  (∀ (M : ProfiniteCoefficientModule A Δ) j, Nonempty (𝒦₀.K j M ≃ₗ[𝔇.Tr p]
      LocalizedModule (Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n)) (Pk.PlainCohomologyLimit 𝔇 M j))) ∧
  (∀ (M : ProfiniteCoefficientModule A Δ) j, Nonempty (𝒦.K j M ≃ₗ[𝔇.Tr p]
      LocalizedModule (Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n)) (Pk.FiniteSlopeCohomologyLimit 𝔇 t (u₀ * (1 + yA)) M j))) ∧
  ProfiniteCoefficientModule.IsCokernelOfSmul yA Vy V₀ ∧
  (∀ v : V₀.X, yA • v = 0) ∧ (∀ δ' v, eV (Vy.act δ' v) = fun m => V₀.act δ' (eV v m)) ∧
  (∀ c ∈ A₀, ∀ v, eV (c • v) = fun m => c • eV v m) ∧
  (∀ v m, eV (yA • v) m = if m = 0 then 0 else eV v (m - 1)) ∧
  (∀ i, ∃ k, ∀ v ∈ Vy.F k, ∀ m < i, eV v m ∈ V₀.F i) ∧
  (∀ i, ∃ k, ∀ v, (∀ m < k, eV v m ∈ V₀.F k) → v ∈ Vy.F i) ∧
  u₀ ∈ A₀ ∧ (∀ a : A, ∃ b ∈ A₀, ∃ c : A, a = b + yA * c) ∧
  (∀ n, ∀ c ∈ A₀, 𝔇.s n c ∈ B n) ∧ (∀ n, B n ≤ 𝔇.H0 n) ∧
  (∀ n, Algebra.adjoin (B n) (insert (𝔇.s n yA) (Set.range (𝔇.ut n))) = ⊤) ∧
  (∀ n (a b : FiniteCoefficientModule A Δ) (k : ℕ) (e : b.X ≃+ (Fin k → a.X)), (∀ v : a.X, yA • v = 0) →
      (∀ δ' v, e (b.act δ' v) = fun i => a.act δ' (e v i)) → (∀ c ∈ A₀, ∀ v, e (c • v) = fun i => c • e v i) →
      (∀ v i, e (yA • v) i = if h : (i : ℕ) = 0 then 0 else e v ⟨i - 1, by omega⟩) →
      (𝔇.I ^ 𝔇.κ n • ⊤ : Submodule A b.X) = ⊥ → (𝔇.I ^ 𝔇.κ n • ⊤ : Submodule A a.X) = ⊥ →
      ∃ E : ∀ j, (𝔇.D n b).X j ≃+ (Fin k → (𝔇.D n a).X j),
        (∀ j v, E (j + 1) ((𝔇.D n b).d j v) = fun i => (𝔇.D n a).d j (E j v i)) ∧
        (∀ j (h : 𝔇.H n), h ∈ B n ∨ h ∈ Set.range (𝔇.ut n) → ∀ v, E j (h • v) = fun i => h • E j v i) ∧
        ∀ j v i, E j (𝔇.s n yA • v) i = if h : (i : ℕ) = 0 then 0 else E j v ⟨i - 1, by omega⟩)
end

end LocalizedLimitAnnihilation

namespace T
def PiCone : Prop := ∀ (A Δ Tp : Type) [CommRing A] [Monoid Δ] [One Tp] (U : Ultrafilter ℕ) (𝔇 : PatchedFunctor A Δ Tp U)
  (t : Tp) (u : A) (M : ProfiniteCoefficientModule A Δ),
  ∃ (α : ∀ j, Pk.FiniteSlopeCohomologyLimit 𝔇 t u M j →ₗ[∀ n, 𝔇.H n] Pk.PlainCohomologyLimit 𝔇 M j)
    (β : ∀ j, Pk.PlainCohomologyLimit 𝔇 M j →ₗ[∀ n, 𝔇.H n] Pk.FiniteSlopeCohomologyLimit 𝔇 t u M (j + 1)),
    Function.Injective (α 0) ∧ ∀ j,
      LinearMap.range (α j) = LinearMap.ker ((fun n => 𝔇.ut n t - 𝔇.s n u) • LinearMap.id :
        Pk.PlainCohomologyLimit 𝔇 M j →ₗ[∀ n, 𝔇.H n] Pk.PlainCohomologyLimit 𝔇 M j) ∧
      LinearMap.range ((fun n => 𝔇.ut n t - 𝔇.s n u) • LinearMap.id :
        Pk.PlainCohomologyLimit 𝔇 M j →ₗ[∀ n, 𝔇.H n] Pk.PlainCohomologyLimit 𝔇 M j) = LinearMap.ker (β j) ∧
      LinearMap.range (β j) = LinearMap.ker (α (j + 1))

def PiPow : Prop := ∀ (A Δ Tp : Type) [CommRing A] [Monoid Δ] [One Tp] (U : Ultrafilter ℕ) (𝔇 : PatchedFunctor A Δ Tp U)
  (p : ℕ) [Fact p.Prime] (𝒦₀ 𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ)) (t : Tp) (u₀ yA : A) (Vy V₀ : ProfiniteCoefficientModule A Δ)
  (A₀ : Subring A) (B : ∀ n, Subring (𝔇.H n)) (eV : Vy.X ≃+ (ℕ → V₀.X)),
  LocalizedLimitAnnihilation.Hyp 𝔇 p 𝒦₀ 𝒦 t u₀ yA Vy V₀ A₀ B eV → ∀ j,
  ∃ Θ : LocalizedLimitAnnihilation.DegreeLimitModule 𝔇 Vy j ≃+ (ℕ → LocalizedLimitAnnihilation.DegreeLimitModule 𝔇 V₀ j),
    (∀ g : ∀ n, 𝔇.H n, (∀ n, g n ∈ Algebra.adjoin (B n) (Set.range (𝔇.ut n))) → ∀ v m, Θ (g • v) m = g • Θ v m) ∧
    (∀ v, Θ ((fun n => 𝔇.s n yA) • v) = LocalizedLimitAnnihilation.psSh (∀ n, 𝔇.H n) (LocalizedLimitAnnihilation.DegreeLimitModule 𝔇 V₀ j) (Θ v)) ∧
    ∀ g : ∀ n, 𝔇.H n, ∃ P : ℕ → ∀ n, 𝔇.H n, (∀ i n, P i n ∈ Algebra.adjoin (B n) (Set.range (𝔇.ut n))) ∧
      ∀ v, Θ (g • v) = LocalizedLimitAnnihilation.psSer (∀ n, 𝔇.H n) (LocalizedLimitAnnihilation.DegreeLimitModule 𝔇 V₀ j) P (Θ v)

def PiDec : Prop := PiCone → PiPow → ∀ (A Δ Tp : Type) [CommRing A] [Monoid Δ] [One Tp] (U : Ultrafilter ℕ)
  (𝔇 : PatchedFunctor A Δ Tp U) (p : ℕ) [Fact p.Prime] (𝒦₀ 𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ)) (t : Tp) (u₀ yA : A)
  (Vy V₀ : ProfiniteCoefficientModule A Δ) (A₀ : Subring A) (B : ∀ n, Subring (𝔇.H n)) (eV : Vy.X ≃+ (ℕ → V₀.X)),
  LocalizedLimitAnnihilation.Hyp 𝔇 p 𝒦₀ 𝒦 t u₀ yA Vy V₀ A₀ B eV → ∀ (hu : IsUnit (𝔇.alg p u₀)),
  Subsingleton (𝒦.K 0 Vy) ∧
  ∀ j, ∃ (N C : Submodule (𝔇.Tr p) (𝒦₀.K j V₀)) (Ψ : 𝒦.K (j + 1) Vy ≃+ N), IsCompl N C ∧
    (∀ s ∈ LocalizedLimitAnnihilation.sR 𝔇 p A₀ B u₀ hu, ∀ v, ((Ψ (s • v) : N) : 𝒦₀.K j V₀) = s • (Ψ v : 𝒦₀.K j V₀)) ∧
    (∀ v, ((Ψ (𝔇.alg p yA • v) : N) : 𝒦₀.K j V₀) = (↑(hu.unit⁻¹) * 𝔇.utT p t - 1) • (Ψ v : 𝒦₀.K j V₀)) ∧
    ∀ (z : 𝔇.Tr p →+* Ql p) (ξ : Ideal (𝔇.Tr p)) (_ : ξ.IsPrime), ξ ≤ RingHom.ker z →
      ‖z (𝔇.utT p t) / z (𝔇.alg p u₀) - 1‖ < 1 → lgP ξ C = 0

def PiAct : Prop := PiCone → PiPow → ∀ (A Δ Tp : Type) [CommRing A] [Monoid Δ] [One Tp] (U : Ultrafilter ℕ)
  (𝔇 : PatchedFunctor A Δ Tp U) (p : ℕ) [Fact p.Prime] (𝒦₀ 𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ)) (t : Tp) (u₀ yA : A)
  (Vy V₀ : ProfiniteCoefficientModule A Δ) (A₀ : Subring A) (B : ∀ n, Subring (𝔇.H n)) (eV : Vy.X ≃+ (ℕ → V₀.X)),
  LocalizedLimitAnnihilation.Hyp 𝔇 p 𝒦₀ 𝒦 t u₀ yA Vy V₀ A₀ B eV → ∀ (hu : IsUnit (𝔇.alg p u₀)),
  (∀ x : 𝔇.Tr p, ∃ s ∈ LocalizedLimitAnnihilation.sR 𝔇 p A₀ B u₀ hu, ∀ j (v : 𝒦₀.K j V₀), x • v = s • v) ∧
  (∀ x : 𝔇.Tr p, ∃ s ∈ LocalizedLimitAnnihilation.sR 𝔇 p A₀ B u₀ hu, ∀ j (v : 𝒦.K j Vy), x • v = s • v)

def PiPt : Prop := PiCone → PiPow → ∀ (A Δ Tp : Type) [CommRing A] [Monoid Δ] [One Tp] (U : Ultrafilter ℕ)
  (𝔇 : PatchedFunctor A Δ Tp U) (p : ℕ) [Fact p.Prime] (𝒦₀ 𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ)) (t : Tp) (u₀ yA : A)
  (Vy V₀ : ProfiniteCoefficientModule A Δ) (A₀ : Subring A) (B : ∀ n, Subring (𝔇.H n)) (eV : Vy.X ≃+ (ℕ → V₀.X)),
  LocalizedLimitAnnihilation.Hyp 𝔇 p 𝒦₀ 𝒦 t u₀ yA Vy V₀ A₀ B eV → IsUnit (𝔇.alg p u₀) →
  ∀ (z' : 𝔇.Tr p →+* Ql p) (ξ : Ideal (𝔇.Tr p)) (_ : ξ.IsPrime), ξ ≤ RingHom.ker z' →
    (∃ j, lgP ξ (𝒦.K j Vy) ≠ 0) → ‖z' (𝔇.alg p yA)‖ < 1
end T
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace PlainFunctorLocalLength

variable {T : Type} [CommRing T]

def IsSaturatedAwayPrime (ξ : Ideal T) {X : Type} [AddCommGroup X] [Module T X] (N : Submodule T X) : Prop :=
  ∀ m : X, ∀ t ∉ ξ, t • m ∈ N → m ∈ N

theorem sat_comap (ξ : Ideal T) [ξ.IsPrime] (X : Type) [AddCommGroup X] [Module T X]
    (P : Submodule (Localization.AtPrime ξ) (LocalizedModule ξ.primeCompl X)) :
    IsSaturatedAwayPrime ξ ((P.restrictScalars T).comap (LocalizedModule.mkLinearMap ξ.primeCompl X)) := by
  intro m t ht hm
  simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, LocalizedModule.mkLinearMap_apply] at hm ⊢
  have key : LocalizedModule.mk m (1 : ξ.primeCompl) =
      (Localization.mk 1 ⟨t, ht⟩ : Localization.AtPrime ξ) • LocalizedModule.mk (t • m) 1 := by
    rw [LocalizedModule.mk_smul_mk, LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    simp [Submonoid.smul_def]
  rw [key]
  exact P.smul_mem _ hm

theorem comap_localized' (ξ : Ideal T) [ξ.IsPrime] (X : Type) [AddCommGroup X] [Module T X]
    (N : Submodule T X) (hN : IsSaturatedAwayPrime ξ N) :
    ((N.localized' (Localization.AtPrime ξ) ξ.primeCompl
      (LocalizedModule.mkLinearMap ξ.primeCompl X)).restrictScalars T).comap
      (LocalizedModule.mkLinearMap ξ.primeCompl X) = N := by
  apply le_antisymm
  · intro m hm
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem] at hm
    rw [Submodule.mem_localized'] at hm
    obtain ⟨n, hn, s, hs⟩ := hm
    have h1 := IsLocalizedModule.mk'_cancel' (LocalizedModule.mkLinearMap ξ.primeCompl X) n s
    rw [hs, ← LinearMap.map_smul_of_tower] at h1
    obtain ⟨u, hu⟩ := IsLocalizedModule.exists_of_eq (S := ξ.primeCompl)
      (f := LocalizedModule.mkLinearMap ξ.primeCompl X) h1
    have hmem : ((u : T) * (s : T)) • m ∈ N := by
      rw [mul_smul]
      have : (u : T) • ((s : T) • m) = u • n := by simpa [Submonoid.smul_def] using hu
      rw [this, Submonoid.smul_def]
      exact N.smul_mem _ hn
    exact hN m _ (ξ.primeCompl.mul_mem u.2 s.2) hmem
  · exact (Submodule.localized'gi (Localization.AtPrime ξ) ξ.primeCompl
      (LocalizedModule.mkLinearMap ξ.primeCompl X)).gc.le_u_l N

def satIso (ξ : Ideal T) [ξ.IsPrime] (X : Type) [AddCommGroup X] [Module T X] :
    Submodule (Localization.AtPrime ξ) (LocalizedModule ξ.primeCompl X) ≃o
      {N : Submodule T X // IsSaturatedAwayPrime ξ N} where
  toFun P := ⟨(P.restrictScalars T).comap (LocalizedModule.mkLinearMap ξ.primeCompl X), sat_comap ξ X P⟩
  invFun N := N.1.localized' (Localization.AtPrime ξ) ξ.primeCompl (LocalizedModule.mkLinearMap ξ.primeCompl X)
  left_inv P := (Submodule.localized'gi (Localization.AtPrime ξ) ξ.primeCompl
      (LocalizedModule.mkLinearMap ξ.primeCompl X)).l_u_eq P
  right_inv N := Subtype.ext (comap_localized' ξ X N.1 N.2)
  map_rel_iff' := by
    intro a b
    constructor
    · intro h
      have gi := Submodule.localized'gi (Localization.AtPrime ξ) ξ.primeCompl
        (LocalizedModule.mkLinearMap ξ.primeCompl X)
      rw [← gi.l_u_eq a, ← gi.l_u_eq b]
      exact gi.gc.monotone_l h
    · intro h x hx
      exact h hx

theorem lengthAtPrime_eq_krullDim_saturated (ξ : Ideal T) [ξ.IsPrime] (X : Type) [AddCommGroup X] [Module T X] :
    (lgP ξ X : WithBot ℕ∞) = Order.krullDim {N : Submodule T X // IsSaturatedAwayPrime ξ N} := by
  unfold lgP
  rw [Module.coe_length, Order.krullDim_eq_of_orderIso (satIso ξ X)]

end PlainFunctorLocalLength
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace PlainFunctorLocalLength

variable {T : Type} [CommRing T]

theorem symm_smul {X Y : Type} [AddCommGroup X] [Module T X] [AddCommGroup Y] [Module T Y]
    (S : Subring T) (Ψ : X ≃+ Y) (hΨ : ∀ s ∈ S, ∀ v, Ψ (s • v) = s • Ψ v) :
    ∀ s ∈ S, ∀ v, Ψ.symm (s • v) = s • Ψ.symm v := by
  intro s hs v
  apply Ψ.injective
  rw [hΨ s hs, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

def preSub {X Y : Type} [AddCommGroup X] [Module T X] [AddCommGroup Y] [Module T Y]
    (S : Subring T) (Ψ : X ≃+ Y) (hY : ∀ x : T, ∃ s ∈ S, ∀ v : Y, x • v = s • v)
    (hΨ : ∀ s ∈ S, ∀ v, Ψ (s • v) = s • Ψ v) (N : Submodule T X) : Submodule T Y where
  carrier := {y | Ψ.symm y ∈ N}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢
    exact N.add_mem ha hb
  zero_mem' := by simp
  smul_mem' := by
    intro x y hy
    obtain ⟨s, hs, hsx⟩ := hY x
    simp only [Set.mem_ofPred_eq] at hy ⊢
    rw [hsx, symm_smul S Ψ hΨ s hs]
    exact N.smul_mem s hy

theorem mem_preSub {X Y : Type} [AddCommGroup X] [Module T X] [AddCommGroup Y] [Module T Y]
    (S : Subring T) (Ψ : X ≃+ Y) (hY : ∀ x : T, ∃ s ∈ S, ∀ v : Y, x • v = s • v)
    (hΨ : ∀ s ∈ S, ∀ v, Ψ (s • v) = s • Ψ v) (N : Submodule T X) (y : Y) :
    y ∈ preSub S Ψ hY hΨ N ↔ Ψ.symm y ∈ N := Iff.rfl

theorem sat_preSub {X Y : Type} [AddCommGroup X] [Module T X] [AddCommGroup Y] [Module T Y]
    (S : Subring T) (ξX ξY : Ideal T) (Ψ : X ≃+ Y)
    (hY : ∀ x : T, ∃ s ∈ S, (∀ v : Y, x • v = s • v) ∧ (x ∈ ξY ↔ s ∈ ξY))
    (hS : ∀ s ∈ S, s ∈ ξX → s ∈ ξY)
    (hΨ : ∀ s ∈ S, ∀ v, Ψ (s • v) = s • Ψ v) (N : Submodule T X) (hN : IsSaturatedAwayPrime ξX N) :
    IsSaturatedAwayPrime ξY (preSub S Ψ (fun x => (hY x).imp fun s h => ⟨h.1, h.2.1⟩) hΨ N) := by
  intro m t ht htm
  obtain ⟨s, hs, hsx, hsi⟩ := hY t
  rw [mem_preSub, hsx, symm_smul S Ψ hΨ s hs] at htm
  rw [mem_preSub]
  refine hN _ s ?_ htm
  intro h
  exact ht (hsi.2 (hS s hs h))

def satMap {X Y : Type} [AddCommGroup X] [Module T X] [AddCommGroup Y] [Module T Y]
    (S : Subring T) (ξX ξY : Ideal T) (Ψ : X ≃+ Y)
    (hX : ∀ x : T, ∃ s ∈ S, (∀ v : X, x • v = s • v) ∧ (x ∈ ξX ↔ s ∈ ξX))
    (hY : ∀ x : T, ∃ s ∈ S, (∀ v : Y, x • v = s • v) ∧ (x ∈ ξY ↔ s ∈ ξY))
    (hS : ∀ s ∈ S, s ∈ ξX ↔ s ∈ ξY)
    (hΨ : ∀ s ∈ S, ∀ v, Ψ (s • v) = s • Ψ v) :
    {N : Submodule T X // IsSaturatedAwayPrime ξX N} ≃o {N : Submodule T Y // IsSaturatedAwayPrime ξY N} where
  toFun N := ⟨_, sat_preSub S ξX ξY Ψ hY (fun s hs => (hS s hs).1) hΨ N.1 N.2⟩
  invFun N := ⟨_, sat_preSub S ξY ξX Ψ.symm hX (fun s hs => (hS s hs).2)
    (symm_smul S Ψ hΨ) N.1 N.2⟩
  left_inv N := by
    apply Subtype.ext
    ext x
    simp [mem_preSub]
  right_inv N := by
    apply Subtype.ext
    ext x
    simp [mem_preSub]
  map_rel_iff' := by
    intro a b
    constructor
    · intro h x hx
      have h1 : Ψ x ∈ preSub S Ψ (fun x => (hY x).imp fun s h => ⟨h.1, h.2.1⟩) hΨ a.1 := by
        rw [mem_preSub, AddEquiv.symm_apply_apply]; exact hx
      have h2 : Ψ.symm (Ψ x) ∈ b.1 := h h1
      rwa [AddEquiv.symm_apply_apply] at h2
    · intro h x hx
      exact h hx

theorem lengthAtPrime_eq_of_addEquiv (S : Subring T) (ξX ξY : Ideal T) [ξX.IsPrime] [ξY.IsPrime]
    (X Y : Type) [AddCommGroup X] [Module T X] [AddCommGroup Y] [Module T Y]
    (hX : ∀ x : T, ∃ s ∈ S, (∀ v : X, x • v = s • v) ∧ (x ∈ ξX ↔ s ∈ ξX))
    (hY : ∀ x : T, ∃ s ∈ S, (∀ v : Y, x • v = s • v) ∧ (x ∈ ξY ↔ s ∈ ξY))
    (hS : ∀ s ∈ S, s ∈ ξX ↔ s ∈ ξY)
    (Ψ : X ≃+ Y) (hΨ : ∀ s ∈ S, ∀ v, Ψ (s • v) = s • Ψ v) : lgP ξX X = lgP ξY Y := by
  apply WithBot.coe_injective
  rw [lengthAtPrime_eq_krullDim_saturated, lengthAtPrime_eq_krullDim_saturated, Order.krullDim_eq_of_orderIso (satMap S ξX ξY Ψ hX hY hS hΨ)]

end PlainFunctorLocalLength
end ChangeOfWeight
end
end
