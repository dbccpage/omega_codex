import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.InAbelianSchemes.Basic
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open MvPolynomial Pre

theorem derivation_bijective (S A A' K : Type) [CommRing S] [CommRing A] [CommRing A'] [CommRing K] [Algebra S A] [Algebra S A']
    [Algebra A A'] [IsScalarTower S A A'] [Algebra.FormallyEtale A A'] [Algebra S K] [Algebra A K] [Algebra A' K]
    [IsScalarTower S A K] [IsScalarTower S A' K] [IsScalarTower A A' K] :
    Function.Bijective fun D : Derivation S A' K => D.compAlgebraMap A := by
  have hb := KaehlerDifferential.isBaseChange_of_formallyEtale S A A'
  constructor
  · intro D D' h
    have : D.liftKaehlerDifferential = D'.liftKaehlerDifferential := by
      refine hb.algHom_ext' _ _ (Derivation.liftKaehlerDifferential_unique _ _ ?_)
      ext a
      simpa [KaehlerDifferential.map_D, Derivation.liftKaehlerDifferential_comp_D] using Derivation.congr_fun h a
    rw [← D.liftKaehlerDifferential_comp, this, D'.liftKaehlerDifferential_comp]
  · intro D
    refine ⟨(hb.lift D.liftKaehlerDifferential).compDer (KaehlerDifferential.D S A'), ?_⟩
    ext a
    change hb.lift D.liftKaehlerDifferential (KaehlerDifferential.D S A' (algebraMap A A' a)) = D a
    rw [← KaehlerDifferential.map_D S S A A', hb.lift_eq, Derivation.liftKaehlerDifferential_comp_D]

theorem etale_of_quotient {P P' A B L : Type} [CommRing P] [CommRing P'] [CommRing A] [CommRing B] [Finite L] (f : P →+* A)
    (f' : P' →+* B) (π : P →+* P') (α : A →+* B) (u : L → P) (e : α.comp f = f'.comp π) (hπ : Function.Surjective π)
    (hα : Function.Surjective α) (hu : ∀ l, π (u l) = 0) (hk : RingHom.ker α = Ideal.span (Set.range (f ∘ u))) (hf : f.Etale) :
    f'.Etale := by
  let := f.toAlgebra
  let := f'.toAlgebra
  let := π.toAlgebra
  let := (f'.comp π).toAlgebra
  have : IsScalarTower P P' B := .of_algebraMap_eq' rfl
  have : Algebra.Etale P A := hf
  let α' : A →ₐ[P] B := ⟨α, fun x => RingHom.congr_fun e x⟩
  have : Algebra.FormallyUnramified P B := .of_surjective α' hα
  have : Algebra.FormallyUnramified P' B := .of_restrictScalars P P' B
  have : Algebra.FinitePresentation P B := .of_surjective (f := α') hα (by
    change (RingHom.ker α).FG
    rw [hk]; exact Submodule.fg_span (Set.finite_range _))
  have : Algebra.FiniteType P P' := .of_surjective (Algebra.ofId P P') hπ
  have : Algebra.FinitePresentation P' B := .of_restrict_scalars_finitePresentation P P' B
  have : Algebra.FormallySmooth P' B := .of_comp_surjective fun C _ _ I hI c => by
    let := ((algebraMap P' C).comp π).toAlgebra
    have : IsScalarTower P P' C := .of_algebraMap_eq' rfl
    obtain ⟨d, hd⟩ := Algebra.FormallySmooth.comp_surjective P A I hI ((c.restrictScalars P).comp α')
    have H : RingHom.ker α'.toRingHom ≤ RingHom.ker d.toRingHom := by
      change RingHom.ker α ≤ _
      rw [hk, Ideal.span_le]
      rintro _ ⟨l, rfl⟩
      change d (algebraMap P A (u l)) = 0
      rw [d.commutes]
      change algebraMap P' C (π (u l)) = 0
      rw [hu, map_zero]
    let d' := α'.liftOfSurjective hα d H
    refine ⟨⟨d'.toRingHom, fun x => ?_⟩, AlgHom.ext fun b => ?_⟩
    · obtain ⟨x, rfl⟩ := hπ x
      exact d'.commutes x
    · obtain ⟨a, rfl⟩ := hα b
      have h1 : d' (α a) = d a := AlgHom.liftOfSurjective_apply α' hα d H a
      change Ideal.Quotient.mk I (d' (α a)) = c (α a)
      rw [h1]
      exact AlgHom.congr_fun hd a
  have : Algebra.FormallyEtale P' B := .of_formallyUnramified_and_formallySmooth
  exact (⟨inferInstance, inferInstance⟩ : Algebra.Etale P' B)

theorem etale_line {S A B L : Type} [CommRing S] [CommRing A] [CommRing B] [Algebra S A] [Algebra S B] [Finite L]
    (α : A →ₐ[S] B) (x : Option L → A) (h : A) (hα : Function.Surjective α)
    (hk : RingHom.ker α = Ideal.span (Set.range fun l => x (some l)))
    (he : (aeval (R := S) fun k => algebraMap A (Localization.Away h) (x k)).toRingHom.Etale) :
    (aeval (R := S) fun _ : Unit => algebraMap B (Localization.Away (α h)) (α (x none))).toRingHom.Etale := by
  have h0 (l) : α (x (some l)) = 0 := by
    have : x (some l) ∈ RingHom.ker α := hk ▸ Ideal.subset_span ⟨l, rfl⟩
    exact this
  let α' : Localization.Away h →+* Localization.Away (α h) := Localization.awayMap α.toRingHom h
  have eα (a) : α' (algebraMap A _ a) = algebraMap B _ (α a) := IsLocalization.map_eq _ a
  let π : MvPolynomial (Option L) S →ₐ[S] MvPolynomial Unit S := aeval fun k => k.elim (X ()) fun _ => 0
  refine etale_of_quotient _ _ π.toRingHom α' (fun l => X (some l)) ?_ ?_ ?_ (fun l => by simp [π]) ?_ he
  · refine ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp [π, IsScalarTower.algebraMap_apply S A (Localization.Away h), eα,
        IsScalarTower.algebraMap_apply S B (Localization.Away (α h))]
    · cases i <;> simp [π, eα, h0]
  · have : π.comp (rename fun _ => none) = AlgHom.id _ _ := by
      apply algHom_ext; intro i; simp [π]
    exact fun q => ⟨_, AlgHom.congr_fun this q⟩
  · refine Localization.awayMap_surjective_iff.2 fun b => ?_
    obtain ⟨a, rfl⟩ := hα b
    exact ⟨a, 0, by simp⟩
  · have : RingHom.ker α' = (RingHom.ker α).map (algebraMap A (Localization.Away h)) :=
      IsLocalization.ker_map (Localization.Away (α.toRingHom h)) α.toRingHom (Submonoid.map_powers α.toRingHom h)
    rw [this, hk, Ideal.map_span, ← Set.range_comp]
    congr 2
    funext l
    simp

variable {R S : Type} [CommRing R] [CommRing S] {n g : ℕ} {M : Pre R n} {φ : R →+* S} {σ τ : V n R} {υ : Fin (g - 1) → V n R}
  {N : ℕ}

theorem self_mem_tangent (hM : M.IsModel g) {p : V n S} (hp : M.IsOnCone φ p) : p ∈ M.tangent φ p := by
  refine mem_tangent.2 fun a => ?_
  obtain ⟨e, he⟩ := hM.homog a
  have := congrArg (eval₂Hom φ p) he.sum_X_mul_pderiv
  rw [map_nsmul, map_sum, coe_eval₂Hom, hp a, smul_zero] at this
  simpa [mul_comm] using this

theorem exists_unram (hM : M.IsModel g) {K : Type} [Field K] {φ : R →+* K} {p : V n K} (hp : M.IsOnCone φ p) (h1 : lin φ σ p = 1)
    (h0 : ∀ k, lin φ (υ k) p = 0) {i k} (h : M.Unram φ (Pi.single i 1) (Pi.single k 1) υ p) :
    ∃ j, M.Unram φ σ (Pi.single j 1) υ p := by
  by_contra hc
  have hc' (j) : ∃ v ∈ M.tangent φ p, lin φ σ v = 0 ∧ v j = 0 ∧ (∀ k, lin φ (υ k) v = 0) ∧ v ≠ 0 := by
    by_contra hj
    refine hc ⟨j, fun v hv a b c => ?_⟩
    by_contra d
    exact hj ⟨v, hv, a, by rwa [lin_single] at b, c, d⟩
  obtain ⟨v, v1, v2, v3, v4, v5⟩ := hc' i
  obtain ⟨w, w1, w2, w3, w4, w5⟩ := hc' k
  have vk : v k ≠ 0 := fun e => v5 (h v v1 (by rwa [lin_single]) (by rwa [lin_single]) v4)
  have wi : w i ≠ 0 := fun e => w5 (h w w1 (by rwa [lin_single]) (by rwa [lin_single]) w4)
  have := h (p - (p i / w i) • w - (p k / v k) • v)
    (sub_mem (sub_mem (self_mem_tangent hM hp) (Submodule.smul_mem _ _ w1)) (Submodule.smul_mem _ _ v1))
    (by simp [lin_single, v3, wi]) (by simp [lin_single, w3, vk]) (fun l => by simp [lin_sub, lin_smul, h0, v4, w4])
  have h2 := congrArg (lin φ σ) this
  rw [lin_sub, lin_sub, lin_smul, lin_smul, h1, v2, w2] at h2
  simp [lin] at h2

theorem unram_surj (hM : M.IsModel g) {K : Type} [Field K] {φ : R →+* K} {p : V n K} (hp : M.IsOnCone φ p) (h1 : lin φ σ p = 1)
    (h : M.Unram φ σ τ υ p) (w : Option (Fin (g - 1)) → K) :
    ∃ v ∈ M.tangent φ p, lin φ σ v = 0 ∧ ∀ k, lin φ (k.elim τ υ) v = w k := by
  let f : M.tangent φ p →ₗ[K] K × (Option (Fin (g - 1)) → K) :=
    { toFun v := (lin φ σ v, fun k => lin φ (k.elim τ υ) v)
      map_add' v v' := by ext <;> simp [lin_add]
      map_smul' c v := by ext <;> simp [lin_smul] }
  have hp0 : p ≠ 0 := by rintro rfl; simp [lin] at h1
  have hd : Module.finrank K (M.tangent φ p) = Module.finrank K (K × (Option (Fin (g - 1)) → K)) := by
    have := hM.pos
    rw [hM.dim φ hp0 hp]
    simp
    omega
  have hi : Function.Injective f := (injective_iff_map_eq_zero f).2 fun v hv =>
    Subtype.ext (h v v.2 (congrArg Prod.fst hv) (congrFun (congrArg Prod.snd hv) none) fun k =>
      congrFun (congrArg Prod.snd hv) (some k))
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).1 hi (0, w)
  exact ⟨v, v.2, congrArg Prod.fst hv, congrFun (congrArg Prod.snd hv)⟩

theorem derivation_fn {L T : Type} [CommRing T] {l : V n R} {μ : L → V n R} (B : M.Rep φ l μ N) [Algebra B.B T] [Algebra S T]
    [IsScalarTower S B.B T] (D : Derivation S B.B T) (a : V n R) :
    D (B.fn a) = lin ((algebraMap S T).comp φ) a fun i => D (B.p i) := by
  simp only [Rep.fn, lin, map_sum, RingHom.comp_apply, ← Algebra.smul_def, Derivation.map_smul]

theorem etale_chart (hM : M.IsModel g) (hJ : LJacobi) (hS : RepSmooth M) (hN : IsUnit (N : S)) (A : M.Rep₀ φ σ N) (h : A.B)
    (hh : ∀ (K : Type) [Field K] (ψ : A.B →+* K), ψ h ≠ 0 → M.Unram (ψ.comp ((algebraMap S A.B).comp φ)) σ τ υ (ψ ∘ A.p)) :
    (aeval (R := S) fun k => algebraMap _ (Localization.Away h) (A.tu τ υ k)).toRingHom.Etale := by
  have := hS.smooth A hN
  have : Algebra.Etale A.B (Localization.Away h) := .of_isLocalizationAway h
  have : Algebra.Smooth S (Localization.Away h) := .comp S A.B _
  refine hJ S (Localization.Away h) _ _ fun K _ _ _ _ => ?_
  let : Algebra A.B K := ((algebraMap (Localization.Away h) K).comp (algebraMap A.B _)).toAlgebra
  have : IsScalarTower A.B (Localization.Away h) K := .of_algebraMap_eq' rfl
  have : IsScalarTower S A.B K := .of_algebraMap_eq fun s => by
    rw [IsScalarTower.algebraMap_apply S (Localization.Away h) K, IsScalarTower.algebraMap_apply S A.B (Localization.Away h)]; rfl
  have e : (algebraMap A.B K).comp ((algebraMap S A.B).comp φ) = (algebraMap S K).comp φ := by
    rw [← RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]
  have hu := hh K (algebraMap A.B K)
    ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away h) h).map (algebraMap (Localization.Away h) K)).ne_zero
  rw [e] at hu
  have hon := (hM.has_on A.fits.1).2.map e
  have h1 : lin ((algebraMap S K).comp φ) σ (algebraMap A.B K ∘ A.p) = 1 := by rw [← map_lin e, A.fits.2.1, map_one]
  have ht := hS.tangent (T := K) A hN
  have hb : Function.Bijective fun (D : Derivation S A.B K) k => D (A.tu τ υ k) := by
    constructor
    · intro D D' hD
      rw [← sub_eq_zero]
      obtain ⟨a, b, -⟩ := ht.mapsTo (Set.mem_univ (D - D'))
      have c (k : Option (Fin (g - 1))) : lin ((algebraMap S K).comp φ) (k.elim τ υ) (fun i => (D - D') (A.p i)) = 0 := by
        rw [← derivation_fn, Derivation.sub_apply, sub_eq_zero]
        exact congrFun hD k
      exact ht.injOn (Set.mem_univ _) (Set.mem_univ _) (hu _ a b (c none) fun k => c (some k))
    · intro w
      obtain ⟨v, v1, v2, v3⟩ := unram_surj hM hon h1 hu w
      obtain ⟨D, -, rfl⟩ := ht.surjOn (show v ∈ _ from ⟨v1, v2, fun k => k.elim⟩)
      exact ⟨D, funext fun k => (derivation_fn A D _).trans (v3 k)⟩
  exact hb.comp (derivation_bijective S A.B (Localization.Away h) K)

variable (τ υ) in
theorem exists_ramification (hM : M.IsModel g) (hJ : LJacobi) (hS : RepSmooth M) (hN : IsUnit (N : S)) (A : M.Rep₀ φ σ N) :
    ∃ J : Ideal A.B, (∀ h ∈ J, (aeval (R := S) fun k => algebraMap _ (Localization.Away h) (A.tu τ υ k)).toRingHom.Etale) ∧
      ∀ (K : Type) [Field K] (ψ : A.B →+* K), M.Unram (ψ.comp ((algebraMap S A.B).comp φ)) σ τ υ (ψ ∘ A.p) → ∃ h ∈ J, ψ h ≠ 0 := by
  obtain ⟨ι, H, -, hH⟩ := hS.minors σ τ υ
  refine ⟨Ideal.span (Set.range fun j => eval₂ ((algebraMap S A.B).comp φ) A.p (H j)), fun h hh =>
    etale_chart hM hJ hS hN A h fun K _ ψ h0 => (hH K _ _).2 ?_, fun K _ ψ hu => ?_⟩
  · by_contra hc
    refine h0 ((Ideal.span_le (I := RingHom.ker ψ)).2 ?_ hh)
    rintro _ ⟨j, rfl⟩
    by_contra hj
    exact hc ⟨j, by rwa [← eval₂_comp_left]⟩
  · obtain ⟨j, hj⟩ := (hH K _ _).1 hu
    exact ⟨_, Ideal.subset_span ⟨j, rfl⟩, by rwa [eval₂_comp_left]⟩

theorem eq_top_of_fields {A : Type} [CommRing A] (I : Ideal A)
    (h : ∀ (K : Type) [Field K] (ψ : A →+* K), ∃ a ∈ I, ψ a ≠ 0) : I = ⊤ := by
  by_contra hI
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal I hI
  let := Ideal.Quotient.field m
  obtain ⟨a, ha, h0⟩ := h (A ⧸ m) (Ideal.Quotient.mk m)
  exact h0 (Ideal.Quotient.eq_zero_iff_mem.2 (hle ha))

theorem pencilEtale_of (hM : M.IsModel g) (hJ : LJacobi) (hB : RepBasic M) (hS : RepSmooth M) : PencilEtale M g := by
  intro σ τ υ hP S _ φ N hN
  have pt (A : M.Rep₀ φ σ N) (K : Type) [Field K] (ψ : A.B →+* K) (h0 : ∀ k, ψ (A.fn (υ k)) = 0) :
      (∃ j, M.Unram (ψ.comp ((algebraMap S A.B).comp φ)) σ (Pi.single j 1) υ (ψ ∘ A.p)) ∧
      (ψ (A.fn τ) = 0 → M.Unram (ψ.comp ((algebraMap S A.B).comp φ)) σ τ υ (ψ ∘ A.p)) := by
    have hon := (hM.has_on A.fits.1).2.map (α := ψ) rfl
    have h1 : lin (ψ.comp ((algebraMap S A.B).comp φ)) σ (ψ ∘ A.p) = 1 := by rw [← map_lin rfl, A.fits.2.1, map_one]
    have h2 (k) : lin (ψ.comp ((algebraMap S A.B).comp φ)) (υ k) (ψ ∘ A.p) = 0 := (map_lin rfl _ _).symm.trans (h0 k)
    obtain ⟨-, ⟨i, k, hu⟩, hc⟩ := hP K _ (ψ ∘ A.p) (fun e => by rw [e] at h1; simp [lin] at h1) hon h2
    exact ⟨exists_unram hM hon h1 h2 hu, fun e => hc (mul_eq_zero_of_right _ ((map_lin rfl _ _).symm.trans e))⟩
  have hA (A : M.Rep₀ φ σ N) : ∃ h : A.B, h - 1 ∈ Ideal.span (Set.range (A.tu τ υ)) ∧
      (aeval (R := S) fun k => algebraMap _ (Localization.Away h) (A.tu τ υ k)).toRingHom.Etale := by
    obtain ⟨J, hJ1, hJ2⟩ := exists_ramification τ υ hM hJ hS hN A
    have : J ⊔ Ideal.span (Set.range (A.tu τ υ)) = ⊤ := eq_top_of_fields _ fun K _ ψ => by
      by_cases h0 : ∀ k, ψ (A.tu τ υ k) = 0
      · obtain ⟨h, a, b⟩ := hJ2 K ψ ((pt A K ψ fun k => h0 (some k)).2 (h0 none))
        exact ⟨h, Ideal.mem_sup_left a, b⟩
      · obtain ⟨k, hk⟩ := not_forall.1 h0
        exact ⟨_, Ideal.mem_sup_right (Ideal.subset_span ⟨k, rfl⟩), hk⟩
    obtain ⟨h, a, y, b, c⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 this)
    refine ⟨h, ?_, hJ1 h a⟩
    rw [← c, sub_add_cancel_left]
    exact neg_mem b
  refine ⟨hA, fun B => ?_⟩
  obtain ⟨A⟩ := hB.nonempty φ σ (Empty.elim : Empty → V n R) N hN
  obtain ⟨α₀, ⟨e, hα⟩, -⟩ := A.univ B.B (algebraMap S B.B) _ B.Q B.p rfl ⟨B.fits.1, B.fits.2.1, fun k => k.elim⟩
  let α : A.B →ₐ[S] B.B := ⟨α₀, fun s => RingHom.congr_fun e s⟩
  obtain ⟨hs, hk⟩ := hB.quot A B α hα
  have hfn (a) : α (A.fn a) = B.fn a := hM.rep_fn A hα B.fits.1 B.fits.2.1 a
  constructor
  · choose J hJ1 hJ2 using fun j => exists_ramification (Pi.single j 1) υ hM hJ hS hN A
    rw [← RingHom.smooth_algebraMap]
    refine RingHom.Smooth.ofLocalizationSpanTarget _ {b | ∃ j, ∃ h ∈ J j, α h = b} (eq_top_of_fields _ fun K _ ψ => ?_) ?_
    · obtain ⟨j, hj⟩ := (pt A K (ψ.comp α₀) fun k => by
        change ψ (α _) = 0
        rw [hfn, Rep.fn, B.fits.2.2, map_zero]).1
      obtain ⟨h, a, b⟩ := hJ2 j K _ hj
      exact ⟨α h, Ideal.subset_span ⟨j, h, a, rfl⟩, b⟩
    · rintro ⟨_, j, h, a, rfl⟩
      have h0 := etale_line α (A.tu (Pi.single j 1) υ) h hs hk (hJ1 j h a)
      have h1 := ((RingHom.etale_iff_formallyUnramified_and_smooth _).1 h0).2
      have h2 : (algebraMap S (MvPolynomial Unit S)).Smooth := RingHom.smooth_algebraMap.2 ⟨inferInstance, inferInstance⟩
      have h3 := h2.comp h1
      rwa [AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap, IsScalarTower.algebraMap_eq S B.B] at h3
  · obtain ⟨h, a, b⟩ := hA A
    refine ⟨α h, ?_, ?_⟩
    · have : Ideal.span (Set.range (A.tu τ υ)) ≤ (Ideal.span (Set.range fun _ : Unit => B.fn τ)).comap α := by
        rw [Ideal.span_le]
        rintro _ ⟨k, rfl⟩
        change α (A.fn (k.elim τ υ)) ∈ Ideal.span (Set.range fun _ : Unit => B.fn τ)
        rw [hfn]
        cases k with
        | none => exact Ideal.subset_span ⟨(), rfl⟩
        | some k => rw [Option.elim_some, show B.fn (υ k) = 0 from B.fits.2.2 k]; exact zero_mem _
      simpa using Ideal.mem_comap.1 (this a)
    · rw [← hfn]
      exact etale_line α (A.tu τ υ) h hs hk b

end AbelianMotives.ClassicalResults₂.Cv
