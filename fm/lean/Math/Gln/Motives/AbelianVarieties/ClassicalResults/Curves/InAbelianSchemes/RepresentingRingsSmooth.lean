import Gln.Motives.AbelianVarieties.ClassicalResults.Schemes.AffineLemmas.ModelBaseChange

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open MvPolynomial Pre

section Algebra
variable {R S A B T : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing T]

theorem derivation_eval₂ {σ : Type} [Fintype σ] [Algebra S B] [Algebra B T] [Algebra S T] [IsScalarTower S B T]
    (D : Derivation S B T) (φ : R →+* S) (p : σ → B) (F : MvPolynomial σ R) :
    D (eval₂ ((algebraMap S B).comp φ) p F) =
      ∑ i, eval₂ ((algebraMap S T).comp φ) (algebraMap B T ∘ p) (pderiv i F) * D (p i) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add F G hF hG => simp only [eval₂_add, map_add, hF, hG, add_mul, Finset.sum_add_distrib]
  | mul_X F j hF =>
    have e : algebraMap B T (eval₂ ((algebraMap S B).comp φ) p F) =
        eval₂ ((algebraMap S T).comp φ) (algebraMap B T ∘ p) F := by
      rw [eval₂_comp_left, ← RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]
    rw [eval₂_mul, eval₂_X, D.leibniz, hF, Algebra.smul_def, Algebra.smul_def, e]
    simp only [Derivation.leibniz, smul_eq_mul, eval₂_add, eval₂_mul, eval₂_X, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
      Function.comp_apply, mul_assoc]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ h
      simp [pderiv_X_of_ne h.symm]
    · simp

theorem derivation_lin {n : ℕ} [Algebra S B] [Algebra B T] [Algebra S T] [IsScalarTower S B T]
    (D : Derivation S B T) (φ : R →+* S) (p : V n B) (l : V n R) :
    D (lin ((algebraMap S B).comp φ) l p) = lin ((algebraMap S T).comp φ) l fun i => D (p i) := by
  simp only [lin, map_sum, RingHom.comp_apply, ← Algebra.smul_def, Derivation.map_smul]

variable [Algebra S A] [Algebra S B] [Algebra A B] [Algebra B T] [Algebra S T] [Algebra A T] [IsScalarTower S A B]
  [IsScalarTower S B T] [IsScalarTower A B T] [IsScalarTower S A T]

theorem derivation_bijective_of_etale [Algebra.FormallyEtale A B] :
    Function.Bijective fun D : Derivation S B T => D.compAlgebraMap A := by
  have h := KaehlerDifferential.isBaseChange_of_formallyEtale S A B
  refine ⟨fun D D' e => ?_, fun D => ⟨(h.lift D.liftKaehlerDifferential).compDer (KaehlerDifferential.D S B), ?_⟩⟩
  · have : D.liftKaehlerDifferential = D'.liftKaehlerDifferential := by
      refine h.algHom_ext' _ _ (Derivation.liftKaehlerDifferential_unique _ _ (Derivation.ext fun a => ?_))
      change D.liftKaehlerDifferential (KaehlerDifferential.map S S A B (KaehlerDifferential.D S A a)) =
        D'.liftKaehlerDifferential (KaehlerDifferential.map S S A B (KaehlerDifferential.D S A a))
      rw [KaehlerDifferential.map_D, Derivation.liftKaehlerDifferential_comp_D, Derivation.liftKaehlerDifferential_comp_D]
      exact Derivation.congr_fun e a
    rw [← D.liftKaehlerDifferential_comp, this, D'.liftKaehlerDifferential_comp]
  · refine Derivation.ext fun a => ?_
    change h.lift D.liftKaehlerDifferential (KaehlerDifferential.D S B (algebraMap A B a)) = D a
    rw [← KaehlerDifferential.map_D S S A B, h.lift_eq, Derivation.liftKaehlerDifferential_comp_D]

omit [IsScalarTower S B T] [IsScalarTower S A T] in
theorem derivation_descend (hs : Function.Surjective (algebraMap A B)) {s : Set A}
    (hk : RingHom.ker (algebraMap A B) = Ideal.span s) (d : Derivation S A T) (hd : ∀ x ∈ s, d x = 0) :
    ∃ D : Derivation S B T, ∀ a, D (algebraMap A B a) = d a := by
  have h0 : ∀ x ∈ Ideal.span s, d x = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x h => exact hd x h
    | zero => exact map_zero d
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul a x h hx =>
      have : algebraMap A B x = 0 := by rw [← RingHom.mem_ker, hk]; exact h
      rw [smul_eq_mul, d.leibniz, hx, smul_zero, zero_add, ← algebraMap_smul B x, this, zero_smul]
  let f : A →ₗ[S] B := (IsScalarTower.toAlgHom S A B).toLinearMap
  have hf : LinearMap.ker f ≤ LinearMap.ker d.toLinearMap := fun x hx => h0 x (hk ▸ hx)
  let D : B →ₗ[S] T := ((LinearMap.ker f).liftQ d.toLinearMap hf).comp (f.quotKerEquivOfSurjective hs).symm.toLinearMap
  have hD : ∀ a, D (algebraMap A B a) = d a := fun a => by
    have : (f.quotKerEquivOfSurjective hs).symm (algebraMap A B a) = Submodule.Quotient.mk a := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    change (LinearMap.ker f).liftQ d.toLinearMap hf ((f.quotKerEquivOfSurjective hs).symm (algebraMap A B a)) = _
    rw [this]; rfl
  refine ⟨Derivation.mk' D fun a b => ?_, hD⟩
  obtain ⟨a, rfl⟩ := hs a
  obtain ⟨b, rfl⟩ := hs b
  rw [← map_mul, hD, hD, hD, d.leibniz, algebraMap_smul, algebraMap_smul]

end Algebra

theorem exists_minor_ne_zero_iff {K ρ m : Type} [Field K] [Fintype m] [DecidableEq m] (w : ρ → m → K) :
    (∀ v : m → K, (∀ r, ∑ i, w r i * v i = 0) → v = 0) ↔ ∃ j : m → ρ, (Matrix.of fun a i => w (j a) i).det ≠ 0 := by
  constructor
  · intro h
    have hs : Submodule.span K (Set.range w) = ⊤ := by
      by_contra hne
      obtain ⟨f, f0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
      have := h (fun i => f fun j => if i = j then 1 else 0) fun r => by
        have h1 : f (w r) = 0 := hf (Submodule.subset_span ⟨r, rfl⟩)
        rwa [LinearMap.pi_apply_eq_sum_univ] at h1
      refine f0 (LinearMap.ext fun x => ?_)
      rw [LinearMap.pi_apply_eq_sum_univ]
      exact Finset.sum_eq_zero fun i _ => by rw [congrFun this i]; simp
    obtain ⟨κ, a, -, h1, h2⟩ := exists_linearIndependent' K w
    let e := (Pi.basisFun K m).indexEquiv (Module.Basis.mk h2 (h1.trans hs).ge)
    refine ⟨a ∘ e, ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 ?_)).ne_zero⟩
    exact h2.comp e e.injective
  · rintro ⟨j, hj⟩ v hv
    exact Matrix.eq_zero_of_mulVec_eq_zero hj (funext fun a => hv (j a))

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {g n : ℕ} {M : Pre R n} {φ : R →+* S} {L : Type} {l : V n R}
  {μ : L → V n R} {N : ℕ}

theorem exists_etale_over_one (hM : M.IsModel g) (hB : RepBasic M) (B : M.Rep φ l μ N) (hN : IsUnit (N : S)) :
    ∃ (A : M.Rep φ l μ 1) (α : A.B →ₐ[S] B.B), α.toRingHom.Etale ∧ ∀ i, α (A.p i) = B.p i := by
  obtain ⟨A⟩ := hB.nonempty φ l μ 1 (by simp)
  have hf : M.Fits l μ (1 • N • B.Q) B.p := by rw [one_smul]; exact B.fits
  obtain ⟨α, ⟨h1, h2⟩, -⟩ := A.univ B.B (algebraMap S B.B) _ (N • B.Q) B.p rfl hf
  exact ⟨A, ⟨α, RingHom.congr_fun h1⟩, (hB.cover N A B ⟨α, RingHom.congr_fun h1⟩ (one_mul N).symm hN h2).2.1,
    congrFun (hM.rep_p A h2 hf.1 hf.2.1)⟩

theorem rep_smooth_single (hM : M.IsModel g) (hB : RepBasic M) (i) (B : M.Rep₀ φ (Pi.single i 1) N) (hN : IsUnit (N : S)) :
    Algebra.Smooth S B.B := by
  obtain ⟨A, α, h, -⟩ := exists_etale_over_one hM hB B hN
  obtain ⟨h1, h2⟩ := hB.one A
  have e : linearFormPolynomial₂ (Pi.single i (1 : R)) = X i := by simp [linearFormPolynomial₂, Pi.single_apply, apply_ite C]
  rw [e, Set.range_eq_empty (linearFormPolynomial₂ ∘ _), Set.union_empty] at h2
  have := smooth_quotient_map φ _ (hM.smooth i)
  rw [← h2] at this
  have hA : Algebra.Smooth S A.B := Algebra.Smooth.of_equiv (Ideal.quotientKerAlgEquivOfSurjective h1)
  rw [← RingHom.smooth_algebraMap] at hA ⊢
  rw [← α.comp_algebraMap]
  exact hA.comp ((RingHom.etale_iff_formallyUnramified_and_smooth _).1 h).2

theorem rep_smooth (hM : M.IsModel g) (hB : RepBasic M) (A : M.Rep₀ φ l N) (hN : IsUnit (N : S)) :
    Algebra.Smooth S A.B := by
  rw [← RingHom.smooth_algebraMap]
  refine RingHom.Smooth.ofLocalizationSpanTarget _ _ (hM.has_on A.fits.1).1 ?_
  rintro ⟨_, i, rfl⟩
  obtain ⟨B⟩ := hB.nonempty φ (Pi.single i 1) (Empty.elim : Empty → V n R) N hN
  obtain ⟨e, -⟩ := hB.overlap A B
  have := rep_smooth_single hM hB i B hN
  have := Algebra.Smooth.of_isLocalization_Away (A := Localization.Away (B.fn l)) (B.fn l)
  have := Algebra.Smooth.comp S B.B (Localization.Away (B.fn l))
  have h := Algebra.Smooth.of_equiv e.symm
  rw [Rep.fn, lin_single] at h
  rw [← IsScalarTower.algebraMap_eq, RingHom.smooth_algebraMap]
  exact h

theorem rep_tangent_one (hM : M.IsModel g) (hB : RepBasic M) (B : M.Rep φ l μ 1) [Algebra B.B T]
    [Algebra S T] [IsScalarTower S B.B T] : Set.BijOn (fun (D : Derivation S B.B T) i => D (B.p i)) Set.univ
      {v | v ∈ M.tangent ((algebraMap S T).comp φ) (algebraMap B.B T ∘ B.p) ∧ lin ((algebraMap S T).comp φ) l v = 0 ∧
        ∀ k, lin ((algebraMap S T).comp φ) (μ k) v = 0} := by
  obtain ⟨h1, h2⟩ := hB.one B
  refine ⟨fun D _ => ⟨mem_tangent.2 fun a => ?_, ?_, fun k => ?_⟩, fun D _ D' _ e => Derivation.ext fun b => ?_,
    fun v ⟨v1, v2, v3⟩ => ?_⟩
  · rw [← derivation_eval₂, (hM.has_on B.fits.1).2 a, map_zero]
  · rw [← derivation_lin, B.fits.2.1, D.map_one_eq_zero]
  · rw [← derivation_lin, B.fits.2.2 k, map_zero]
  · obtain ⟨F, rfl⟩ := h1 b
    refine (derivation_eval₂ D (RingHom.id S) B.p F).trans (Eq.trans ?_ (derivation_eval₂ D' (RingHom.id S) B.p F).symm)
    exact Finset.sum_congr rfl fun i _ => congrArg _ (congrFun e i)
  · let : Algebra (MvPolynomial (Fin (n + 1)) S) B.B := (aeval (R := S) B.p).toRingHom.toAlgebra
    let : Algebra (MvPolynomial (Fin (n + 1)) S) T := ((algebraMap B.B T).comp (aeval (R := S) B.p).toRingHom).toAlgebra
    have : IsScalarTower S (MvPolynomial (Fin (n + 1)) S) B.B :=
      .of_algebraMap_eq fun s => ((aeval (R := S) B.p).commutes s).symm
    have : IsScalarTower (MvPolynomial (Fin (n + 1)) S) B.B T := .of_algebraMap_eq fun _ => rfl
    have : IsScalarTower S (MvPolynomial (Fin (n + 1)) S) T := .of_algebraMap_eq fun s => by
      rw [IsScalarTower.algebraMap_apply S B.B T, IsScalarTower.algebraMap_apply S (MvPolynomial (Fin (n + 1)) S) B.B]; rfl
    have hX : ∀ i, algebraMap (MvPolynomial (Fin (n + 1)) S) B.B (X i) = B.p i := fun i => aeval_X _ i
    have hX' : algebraMap (MvPolynomial (Fin (n + 1)) S) T ∘ X = algebraMap B.B T ∘ B.p :=
      funext fun i => congrArg (algebraMap B.B T) (hX i)
    have hm : ∀ F : MvPolynomial (Fin (n + 1)) R, MvPolynomial.map φ F =
        eval₂ ((algebraMap S (MvPolynomial (Fin (n + 1)) S)).comp φ) X F := fun F => by
      rw [map_eq_eval₂Hom_C_comp]; rfl
    have hl : ∀ a : V n R, mkDerivation S v (MvPolynomial.map φ (linearFormPolynomial₂ a)) = lin ((algebraMap S T).comp φ) a v := fun a => by
      rw [hm, eval_linearFormPolynomial₂, derivation_lin]
      simp only [mkDerivation_X]
    rw [Ideal.map_span] at h2
    obtain ⟨D, hD⟩ := derivation_descend (S := S) (B := B.B) h1 h2 (mkDerivation S v) (by
      rintro _ ⟨_, rfl | ⟨a, rfl⟩ | ⟨k, rfl⟩, rfl⟩
      · rw [map_sub, map_one, map_sub, hl, v2, Derivation.map_one_eq_zero, sub_zero]
      · rw [hm, derivation_eval₂, hX']
        simp only [mkDerivation_X]
        exact mem_tangent.1 v1 a
      · exact (hl _).trans (v3 k))
    exact ⟨D, trivial, funext fun i => by rw [← mkDerivation_X S v i, ← hD, hX]⟩

theorem rep_tangent (hM : M.IsModel g) (hB : RepBasic M) (B : M.Rep φ l μ N) [Algebra B.B T]
    [Algebra S T] [IsScalarTower S B.B T] (hN : IsUnit (N : S)) :
    Set.BijOn (fun (D : Derivation S B.B T) i => D (B.p i)) Set.univ
      {v | v ∈ M.tangent ((algebraMap S T).comp φ) (algebraMap B.B T ∘ B.p) ∧ lin ((algebraMap S T).comp φ) l v = 0 ∧
        ∀ k, lin ((algebraMap S T).comp φ) (μ k) v = 0} := by
  obtain ⟨A, α, h, hp⟩ := exists_etale_over_one hM hB B hN
  let : Algebra A.B B.B := α.toRingHom.toAlgebra
  let : Algebra A.B T := ((algebraMap B.B T).comp α.toRingHom).toAlgebra
  have : IsScalarTower S A.B B.B := .of_algebraMap_eq fun s => (α.commutes s).symm
  have : IsScalarTower A.B B.B T := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower S A.B T := .of_algebraMap_eq fun s => by
    rw [IsScalarTower.algebraMap_apply S B.B T, IsScalarTower.algebraMap_apply S A.B B.B]; rfl
  have : Algebra.Etale A.B B.B := h
  have h1 := rep_tangent_one (T := T) hM hB A
  have e : algebraMap A.B T ∘ A.p = algebraMap B.B T ∘ B.p := funext fun i => congrArg (algebraMap B.B T) (hp i)
  rw [e] at h1
  exact (h1.comp (Set.bijOn_univ.2 (derivation_bijective_of_etale (S := S) (A := A.B) (B := B.B) (T := T)))).congr
    fun D _ => funext fun i => congrArg D (hp i)

theorem rep_domain {K : Type} [Field K] [IsAlgClosed K] {φ : R →+* K} (hM : M.IsModel g) (A : M.Rep₀ φ l N) :
    NoZeroDivisors A.B := by
  refine hM.integral φ (algebraMap K A.B) A.Q (fun T _ α β χ P e a b => hM.rep_ext A e a b)
    fun T F _ _ _ ψ ρ _ P β χ P' _ a b => ?_
  obtain ⟨p, hp⟩ := hM.has_local (N • P)
  have h1 := hM.fits_map (a.nsmul N) A.fits
  obtain ⟨c, hc⟩ := (hM.has_iff (hM.has_map (b.nsmul N) hp) h1.1).1 rfl
  have h2 := h1.2.1
  rw [hc, Units.smul_def, lin_smul, ← map_lin b.1, mul_comm] at h2
  obtain ⟨u, hu⟩ := isUnit_of_map_unit ρ _ (IsUnit.of_mul_eq_one _ h2)
  exact (A.univ T ψ _ P (u⁻¹ • p) rfl ⟨hM.has_smul hp _, by rw [Units.smul_def, lin_smul, ← hu, Units.inv_mul],
    fun k => k.elim⟩).exists

theorem rep_minors (hM : M.IsModel g) (a b : V n R) (υ : L → V n R) : ∃ (ι : Type) (H : ι → MvPolynomial (Fin (n + 1)) R),
    (∀ j, ∃ e, (H j).IsHomogeneous e) ∧
      ∀ (K : Type) [Field K] (φ : R →+* K) p, M.Unram φ a b υ p ↔ ∃ j, eval₂ φ p (H j) ≠ 0 := by
  let w : Fin M.k ⊕ Option (Option L) → V n (MvPolynomial (Fin (n + 1)) R) :=
    Sum.elim (fun c i => pderiv i (M.G c)) fun o i => C (o.elim a (fun o => o.elim b υ) i)
  have hw : ∀ r, ∃ e, ∀ i, (w r i).IsHomogeneous e := by
    rintro (c | o)
    · obtain ⟨e, he⟩ := hM.homog c
      exact ⟨e - 1, fun i => he.pderiv⟩
    · exact ⟨0, fun i => isHomogeneous_C _ _⟩
  choose e he using hw
  refine ⟨Fin (n + 1) → _, fun j => (Matrix.of fun c i => w (j c) i).det, fun j => ⟨∑ c, e (j c), ?_⟩, fun K _ φ p => ?_⟩
  · change (Matrix.of fun c i => w (j c) i).det.IsHomogeneous _
    rw [← Matrix.det_transpose, Matrix.det_apply']
    refine IsHomogeneous.sum _ _ _ fun s _ => ?_
    rw [← map_intCast (C : R →+* MvPolynomial (Fin (n + 1)) R)]
    exact (IsHomogeneous.prod _ _ _ fun c _ => he (j c) (s c)).C_mul _
  · have : ∀ j : Fin (n + 1) → _, eval₂ φ p (Matrix.of fun c i => w (j c) i).det =
        (Matrix.of fun c i => eval₂ φ p (w (j c) i)).det := fun j => (eval₂Hom φ p).map_det _
    simp only [this]
    rw [← exists_minor_ne_zero_iff fun r i => eval₂ φ p (w r i)]
    refine forall_congr' fun v => ?_
    simp only [mem_tangent, Sum.forall, Option.forall, w, Sum.elim_inl, Sum.elim_inr, eval₂_C, Option.elim, lin, and_imp]

theorem repSmooth_of (hM : M.IsModel g) (hB : RepBasic M) : RepSmooth M where
  smooth A := rep_smooth hM hB A
  tangent B _ _ _ := rep_tangent hM hB B
  domain A := rep_domain hM A
  minors := rep_minors hM

end AbelianMotives.ClassicalResults₂.Cv
