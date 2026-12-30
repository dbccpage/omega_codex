import Gln.PadicHodgeTheory.PeriodRings.DeRhamPeriodRing
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.PadicHodgeTheory.PeriodRings.AbsoluteValue

open WittVector
noncomputable section
namespace PeriodRingTheory

theorem isAdicComplete_of_pow_le {O : Type} [CommRing O] {I J : Ideal O} [IsAdicComplete I O]
    (h : J ≤ I) {e : ℕ} (he : I ^ e ≤ J) : IsAdicComplete J O where
  haus' x hx := IsHausdorff.haus' (I := I) x fun n =>
    (hx n).mono (Submodule.smul_mono_left (Ideal.pow_right_mono h n))
  prec' f hf := by
    obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) f fun {m n} hmn =>
      (hf hmn).mono (Submodule.smul_mono_left (Ideal.pow_right_mono h m))
    refine ⟨L, fun n => (hf (Nat.le_add_left n (e * n))).trans ((hL _).mono ?_)⟩
    apply Submodule.smul_mono_left
    rw [pow_add, pow_mul]
    exact Ideal.mul_le_left.trans (Ideal.pow_right_mono he n)

theorem isPrecomplete_pi {W M ι : Type} [CommRing W] [AddCommGroup M] [Module W M] [Finite ι]
    (I : Ideal W) [IsPrecomplete I M] : IsPrecomplete I (ι → M) where
  prec' f hf := by
    classical
    have := Fintype.ofFinite ι
    choose L hL using fun i => IsPrecomplete.prec' (I := I) (fun n => f n i) fun {m n} hmn =>
      SModEq.sub_mem.2 (Submodule.smul_top_le_comap_smul_top _ (LinearMap.proj i : (ι → M) →ₗ[W] M)
        (SModEq.sub_mem.1 (hf hmn)))
    refine ⟨L, fun n => SModEq.sub_mem.2 ?_⟩
    rw [← Finset.univ_sum_single (f n - L)]
    exact sum_mem fun i _ => Submodule.smul_top_le_comap_smul_top _
      (LinearMap.single W (fun _ => M) i) (SModEq.sub_mem.1 (hL i n))

theorem finite_of_quotient {W O : Type} [CommRing W] [CommRing O] [Algebra W O] (I : Ideal W)
    [IsPrecomplete I W] {J : Ideal O} (hJ : I.map (algebraMap W O) = J) [IsHausdorff J O]
    [Module.Finite W (O ⧸ J)] : Module.Finite W O := by
  subst hJ
  have : IsHausdorff I O := IsHausdorff.map_algebraMap_iff.1 ‹_›
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' W (O ⧸ I.map (algebraMap W O))
  obtain ⟨g', hg'⟩ := Module.projective_lifting_property (Ideal.Quotient.mkₐ W _).toLinearMap g
    Ideal.Quotient.mk_surjective
  have := isPrecomplete_pi (M := W) (ι := Fin n) I
  refine .of_surjective g' (surjective_of_mkQ_comp_surjective (I := I) fun y => ?_)
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
  obtain ⟨x, hx⟩ := hg (Ideal.Quotient.mk _ y)
  refine ⟨x, (Submodule.Quotient.eq _).2 ?_⟩
  rw [Ideal.smul_top_eq_map]
  exact Ideal.Quotient.eq.1 ((DFunLike.congr_fun hg' x).trans hx)

theorem thetaMod_map {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [Fact (¬ IsUnit (p : R))]
    [CommRing S] [Fact (¬ IsUnit (p : S))] (σ : R →+* S) (τ : PreTilt R p →+* PreTilt S p)
    (h : ∀ n x r, Ideal.Quotient.mk _ r = PreTilt.coeff n x →
      Ideal.Quotient.mk _ (σ r) = PreTilt.coeff n (τ x)) (n : ℕ) (a : Ainf p R) (r : R)
    (hr : Ideal.Quotient.mk _ r = fontaineThetaModPPow R p n a) :
    Ideal.Quotient.mk _ (σ r) = fontaineThetaModPPow S p n (WittVector.map τ a) := by
  have teich : ∀ (R : Type) [CommRing R] [Fact (¬ IsUnit (p : R))] (x : PreTilt R p) (r : R),
      Ideal.Quotient.mk _ r = PreTilt.coeff n x →
      fontaineThetaModPPow R p n (teichmuller p x) = Ideal.Quotient.mk _ (r ^ p ^ n) := by
    intro R _ _ x r h
    have := ghostComponentModPPow_map_mk (p := p) n (teichmuller p r)
    simp only [map_teichmuller, h] at this
    simpa [fontaineThetaModPPow] using this
  have hle : Ideal.span {(p : R)} ^ (n + 1) ≤ (Ideal.span {(p : S)} ^ (n + 1)).comap σ := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, Ideal.map_span]
    simp
  have := eq_of_apply_teichmuller_eq ((Ideal.quotientMap _ σ hle).comp (fontaineThetaModPPow R p n))
    ((fontaineThetaModPPow S p n).comp (WittVector.map τ))
    ⟨n + 1, Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self (p : S)) _)⟩ fun x => by
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff n x)
      simp [teich _ _ _ hr, teich _ _ _ (h _ _ _ hr)]
  simpa [← hr] using DFunLike.congr_fun this a

theorem exists_section (p : ℕ) [Fact p.Prime] {O : Type} [CommRing O] [IsLocalRing O]
    [Fact (¬ IsUnit (p : O))] [CharP (IsLocalRing.ResidueField O) p]
    [PerfectField (IsLocalRing.ResidueField O)] {e : ℕ}
    (he : IsLocalRing.maximalIdeal O ^ e ≤ Ideal.span {(p : O)}) :
    ∃ s : IsLocalRing.ResidueField O →+* PreTilt O p, ∀ a r,
      Ideal.Quotient.mk _ r = PreTilt.coeff 0 (s a) → IsLocalRing.residue O r = a := by
  let F : IsLocalRing.ResidueField O →+* ModP O p := Ideal.Quotient.lift _
    ((iterateFrobenius (ModP O p) p e).comp (Ideal.Quotient.mk _)) fun a ha => by
      rw [RingHom.comp_apply, iterateFrobenius_def, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact he (Ideal.pow_le_pow_right (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
        (Ideal.pow_mem_pow ha _))
  refine ⟨Perfection.lift p _ _ (F.comp (iterateFrobeniusEquiv _ p e).symm.toRingHom),
    fun a r h => ?_⟩
  obtain ⟨a, rfl⟩ := (iterateFrobeniusEquiv _ p e).surjective a
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective a
  have h2 : Ideal.Quotient.mk (Ideal.span {(p : O)}) r = Ideal.Quotient.mk _ (a ^ p ^ e) := by
    rw [h, map_pow]
    exact congrArg F (RingEquiv.symm_apply_apply _ _)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 h2)
  rw [iterateFrobeniusEquiv_def, ← map_pow, ← sub_eq_zero, ← map_sub, ← hc]
  simp

variable (p : ℕ) [Fact p.Prime] (O K : Type) [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  [Field K] [CharZero K] [Algebra O K] [IsFractionRing O K]
  [CharP (IsLocalRing.ResidueField O) p] [PerfectField (IsLocalRing.ResidueField O)]

local notation "Ω" => AlgebraicClosure K
local notation "R" => AlgClosureIntegers O K
local notation "k" => IsLocalRing.ResidueField O

theorem exists_witt : ∃ (s : k →+* PreTilt R p) (f : WittVector p k →+* O),
    (∀ (g : GalK K) x, tiltMap p R (MulSemiringAction.toRingHom _ R g) (s x) = s x) ∧
    (∀ w, theta p R (CompletedAlgebraicClosure O K) (WittVector.map s w) = toC O K (algebraMap O Ω (f w))) ∧
    (∀ w, IsLocalRing.residue O (f w) = w.coeff 0) ∧ f.Finite := by
  have hp : (p : O) ∈ IsLocalRing.maximalIdeal O := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero]
  have : Fact (¬ IsUnit (p : O)) := ⟨hp⟩
  have : CharZero O := (algebraMap O K).charZero_iff (IsFractionRing.injective O K) |>.2 ‹_›
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨e, he⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
    (s := Ideal.span {(p : O)}) (by simpa using (Fact.out : p.Prime).ne_zero) hπ
  rw [← Ideal.span_singleton_pow, ← hπ.maximalIdeal_eq] at he
  have := isAdicComplete_of_pow_le ((Ideal.span_singleton_le_iff_mem _).2 hp) he.ge
  obtain ⟨s, hs⟩ := exists_section p he.ge
  let τ : PreTilt O p →+* PreTilt R p := Perfection.map p (Ideal.quotientMap
    (Ideal.span {(p : R)}) (algebraMap O R) (by simp [Ideal.mem_span_singleton_self]))
  let f := (fontaineTheta O p).comp (WittVector.map s)
  have hres : ∀ w, IsLocalRing.residue O (f w) = w.coeff 0 := fun w =>
    hs _ _ (mk_fontaineTheta _)
  refine ⟨τ.comp s, f, fun g x => Perfection.ext fun n => ?_, fun w => ?_, hres, ?_⟩
  · obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff n (s x))
    erw [Perfection.coeff_map, RingHom.comp_apply, Perfection.coeff_map]
    change _ = Perfection.coeff _ p n (s x) at hr
    simp [← hr]
  · rw [← sub_eq_zero, ← norm_le_zero_iff]
    refine ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : CompletedAlgebraicClosure O K))
      (IsC.norm_p R)).comp (Filter.tendsto_add_atTop_nat 1)) fun n => ?_
    refine (exists_theta p R (CompletedAlgebraicClosure O K)).choose_spec _ n (algebraMap O R (f w)) ?_
    refine (thetaMod_map (algebraMap O R) τ (fun n x r h => ?_) n _ _
      (mk_pow_fontaineTheta n _)).trans (congrArg _ (by ext; simp))
    exact congrArg (Ideal.quotientMap _ (algebraMap O R)
      (by simp [Ideal.mem_span_singleton_self])) h
  · let _ := f.toAlgebra
    have hI : (Ideal.span {(p : WittVector p k)}).map (algebraMap _ O) = Ideal.span {(p : O)} := by
      simp [Ideal.map_span]
    have : Module.Finite (WittVector p k) (O ⧸ IsLocalRing.maximalIdeal O) :=
      .of_surjective (Algebra.linearMap _ _) fun a => ⟨teichmuller p a, hres _⟩
    have hle := (Ideal.span_singleton_le_iff_mem _).2 hp
    have : Module.Finite (WittVector p k) (O ⧸ Ideal.span {(p : O)}) := by
      refine Module.finite_of_surjective_of_ker_le_nilradical (Ideal.Quotient.factorₐ _ hle)
        (Ideal.Quotient.factor_surjective hle) (fun a ha => ?_) (IsNoetherian.noetherian _)
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact ⟨e, Ideal.Quotient.eq_zero_iff_mem.2
        (he.ge (Ideal.pow_mem_pow (Ideal.Quotient.eq_zero_iff_mem.1 ha) e))⟩
    exact finite_of_quotient _ hI

def resSec : k →+* PreTilt R p := (exists_witt p O K).choose

def wittToIntegers : WittVector p k →+* O := (exists_witt p O K).choose_spec.choose

theorem witt_spec :
    (∀ (g : GalK K) x, tiltMap p R (MulSemiringAction.toRingHom _ R g) (resSec p O K x) =
      resSec p O K x) ∧
    (∀ w, theta p R (CompletedAlgebraicClosure O K) (WittVector.map (resSec p O K) w) =
      toC O K (algebraMap O Ω (wittToIntegers p O K w))) ∧
    (∀ w, IsLocalRing.residue O (wittToIntegers p O K w) = w.coeff 0) ∧ (wittToIntegers p O K).Finite :=
  (exists_witt p O K).choose_spec.choose_spec

theorem exists_emb : ∃ i : Ω →+* DeRhamPeriodRingPlus₂ p R, (∀ x, thetaP p R (CompletedAlgebraicClosure O K) (i x) = toC O K x) ∧
    (∀ (g : GalK K) x, deRhamPlusAction p R g (i x) = i (g x)) ∧
    ∀ w, i (algebraMap O Ω (wittToIntegers p O K w)) = iota p R (WittVector.map (resSec p O K) w) := by
  obtain ⟨hs, hθ, -, hfin⟩ := witt_spec p O K
  let F := FractionRing (WittVector p k)
  have lift : ∀ {B : Type} [CommRing B] (f : WittVector p k →+* B), IsUnit (p : B) →
      ∀ y : nonZeroDivisors (WittVector p k), IsUnit (f y) := by
    intro B _ f hp y
    obtain ⟨m, u, hu⟩ := exists_eq_pow_p_mul' y.1 (nonZeroDivisors.coe_ne_zero y)
    rw [hu, map_mul, map_pow, map_natCast]
    exact (hp.pow m).mul (u.isUnit.map f)
  let a := (algebraMap O Ω).comp (wittToIntegers p O K)
  let b := (iota p R).comp (WittVector.map (resSec p O K))
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have ha := lift a (by simpa using (Fact.out : p.Prime).ne_zero)
  have hb := lift b (by simpa using hp0.isUnit.map (qp p R))
  let _ : Algebra F Ω := (IsLocalization.lift ha).toAlgebra
  let _ : Algebra F (DeRhamPeriodRingPlus₂ p R) := (IsLocalization.lift hb).toAlgebra
  have ha' : ∀ w, algebraMap F Ω (algebraMap _ F w) = a w := IsLocalization.lift_eq ha
  have hb' : ∀ w, algebraMap F (DeRhamPeriodRingPlus₂ p R) (algebraMap _ F w) = b w := IsLocalization.lift_eq hb
  have : Algebra.IsAlgebraic F Ω := by
    let _ := (wittToIntegers p O K).toAlgebra
    let _ := a.toAlgebra
    have : IsScalarTower (WittVector p k) O Ω := .of_algebraMap_eq' rfl
    have : IsScalarTower (WittVector p k) F Ω := .of_algebraMap_eq fun w => (ha' w).symm
    have : Module.Finite (WittVector p k) O := hfin
    have : Algebra.IsAlgebraic O Ω := (IsFractionRing.comap_isAlgebraic_iff (K := K)).2 inferInstance
    have : Algebra.IsAlgebraic (WittVector p k) Ω := Algebra.IsAlgebraic.trans _ O _
    exact (IsFractionRing.comap_isAlgebraic_iff (A := WittVector p k)).1 this
  have : CharZero F := (algebraMap F Ω).charZero
  have := Algebra.FormallyEtale.of_isSeparable F Ω
  have : IsAdicComplete (fil p R 1) _ := isAdicComplete_fil (CompletedAlgebraicClosure O K)
  have ext : ∀ {B : Type} [CommRing B] (j l : F →+* B),
      (∀ w : WittVector p k, j (algebraMap _ F w) = l (algebraMap _ F w)) → ∀ y, j y = l y :=
    fun j l h => DFunLike.congr_fun (IsLocalization.ringHom_ext (nonZeroDivisors _) (RingHom.ext h))
  let e := (Ideal.quotEquivOfEq (exists_thetaP p R (CompletedAlgebraicClosure O K)).choose_spec.2.symm).trans
    (RingHom.quotientKerEquivOfSurjective (thetaP_surjective (C := CompletedAlgebraicClosure O K)))
  have he : ∀ x, e (Ideal.Quotient.mk _ x) = thetaP p R (CompletedAlgebraicClosure O K) x := fun _ => rfl
  obtain ⟨i, hi⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (⟨e.symm.toRingHom.comp (toC O K), ext ((e.symm.toRingHom.comp (toC O K)).comp (algebraMap F Ω))
      (algebraMap F _) fun w => e.injective (by
        simpa [ha', ← Ideal.Quotient.mk_algebraMap, hb', he, a, b] using (hθ w).symm)⟩ :
      Ω →ₐ[F] DeRhamPeriodRingPlus₂ p R ⧸ fil p R 1)
  have hθi : ∀ x, thetaP p R (CompletedAlgebraicClosure O K) (i x) = toC O K x := fun x => by
    simpa [he] using congrArg e (DFunLike.congr_fun hi x)
  refine ⟨i, hθi, fun g => ?_, fun w => ((congrArg i (ha' w)).symm.trans (i.commutes _)).trans (hb' w)⟩
  let u : Ω →ₐ[F] DeRhamPeriodRingPlus₂ p R := ⟨(deRhamPlusAction p R g : DeRhamPeriodRingPlus₂ p R →+* DeRhamPeriodRingPlus₂ p R).comp (i : Ω →+* _),
    ext (((deRhamPlusAction p R g : DeRhamPeriodRingPlus₂ p R →+* DeRhamPeriodRingPlus₂ p R).comp (i : Ω →+* _)).comp (algebraMap F Ω))
      (algebraMap F (DeRhamPeriodRingPlus₂ p R)) fun w => by
      change deRhamPlusAction p R g (i (algebraMap F Ω _)) = _
      rw [i.commutes, hb', RingHom.comp_apply, deRhamPlusAction_iota]
      exact congrArg (iota p R) (WittVector.ext fun n => hs g (w.coeff n))⟩
  let v : Ω →ₐ[F] Ω := ⟨g, ext ((g : Ω →+* Ω).comp (algebraMap F Ω)) (algebraMap F _) fun w => by
    simp [ha', a, IsScalarTower.algebraMap_apply O K Ω]⟩
  refine DFunLike.congr_fun (Algebra.FormallyUnramified.ext_of_iInf (fil p R 1) (g₁ := u)
    (g₂ := i.comp v) (by simpa using (IsHausdorff.iInf_pow_smul (I := fil p R 1) (M := DeRhamPeriodRingPlus₂ p R) inferInstance)) fun x => e.injective ?_)
  change thetaP p R (CompletedAlgebraicClosure O K) (deRhamPlusAction p R g (i x)) = thetaP p R (CompletedAlgebraicClosure O K) (i (g x))
  rw [theta_deRhamPlusAction, hθi, hθi, smul_toCompletion]

def emb : Ω →+* DeRhamPeriodRingPlus₂ p R := (exists_emb p O K).choose

variable {p O K}

@[simp] theorem thetaP_emb (x : Ω) : thetaP p R (CompletedAlgebraicClosure O K) (emb p O K x) = toC O K x :=
  (exists_emb p O K).choose_spec.1 x

theorem deRhamPlusAction_embedding (g : GalK K) (x : Ω) : deRhamPlusAction p R g (emb p O K x) = emb p O K (g x) :=
  (exists_emb p O K).choose_spec.2.1 g x

theorem isIntegral_emb (x : R) :
    ((iota p R).comp (WittVector.map (resSec p O K))).IsIntegralElem (emb p O K x) := by
  let _ := (wittToIntegers p O K).toAlgebra
  let _ := ((algebraMap O Ω).comp (wittToIntegers p O K)).toAlgebra
  have : IsScalarTower (WittVector p k) O Ω := .of_algebraMap_eq' rfl
  have : Module.Finite (WittVector p k) O := (witt_spec p O K).2.2.2
  obtain ⟨P, hP, h⟩ : IsIntegral (WittVector p k) (x : Ω) := isIntegral_trans _ x.2
  refine ⟨P, hP, ?_⟩
  have := congrArg (emb p O K) h
  rw [Polynomial.hom_eval₂, map_zero] at this
  rw [← this]
  congr 1
  exact RingHom.ext fun w => ((exists_emb p O K).choose_spec.2.2 w).symm

theorem exists_quadratic {x : Ω} (h2 : ∀ g : GalK K, g (x ^ 2) = x ^ 2)
    (hx : x ∉ (algebraMap K Ω).range) :
    ∃ ρ : GalK K →* GL (Fin 1) ℚ_[p], Continuous ρ ∧ ρ ≠ 1 ∧ Admissible p R ⊤ ⊤ ρ ∧
      CAdmissible p R ρ ∧ ∀ g, deRhamRepMatrix p R ρ g 0 0 * toB p R (emb p O K (g x)) =
        toB p R (emb p O K x) := by
  classical
  have h0 : x ≠ 0 := fun h => hx (h ▸ zero_mem _)
  have hne : -x ≠ x := fun h => h0 (CharZero.neg_eq_self_iff.1 h)
  have hpm : ∀ g : GalK K, g x = x ∨ g x = -x := fun g =>
    sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, h2])
  let ρ : GalK K →* GL (Fin 1) ℚ_[p] := MonoidHom.mk' (fun g => if g x = x then 1 else -1) fun a b => by
    rcases hpm a with ha | ha <;> rcases hpm b with hb | hb <;> simp [ha, hb, hne]
  have key : ∀ {B : Type} [CommRing B] (j : ℚ_[p] →+* B) (i : Ω →+* B) (g : GalK K),
      j ((ρ g : Matrix (Fin 1) (Fin 1) ℚ_[p]) 0 0) * i (g x) = i x := by
    intro B _ j i g
    rcases hpm g with h | h <;> simp [ρ, h, hne]
  have keyB := key ((toB p R).comp (qp p R)) ((toB p R).comp (emb p O K))
  refine ⟨ρ, ?_, fun h => hx ?_, ?_, ?_, keyB⟩
  · refine continuous_of_continuousAt_one ρ ((continuousAt_const (y := 1)).congr ?_)
    filter_upwards [(stabilizer_isOpen_of_isIntegral (K := K) x).mem_nhds (one_mem _)] with g hg
    exact (if_pos hg).symm
  · refine (InfiniteGalois.mem_range_algebraMap_iff_fixed x).2 fun g => ?_
    exact (toC O K).injective (by simpa [h] using key (qC p R (CompletedAlgebraicClosure O K)) (toC O K) g)
  · refine (admissible_iff (CompletedAlgebraicClosure O K) _ _ _).2 ⟨Matrix.of fun _ _ => toB p R (emb p O K x),
      Matrix.of fun _ _ => toB p R (emb p O K x⁻¹), by simp, by simp, ?_, fun g _ => ?_⟩
    · ext i j
      simp [Matrix.mul_apply, ← map_mul, h0, Matrix.one_apply, Subsingleton.elim i j]
    · ext i j
      simpa [Matrix.mul_apply, act_toB, deRhamPlusAction_embedding, deRhamRepMatrix, Subsingleton.elim i 0] using keyB g
  · refine (cAdmissible_iff (C := CompletedAlgebraicClosure O K) _).2 ⟨Matrix.of fun _ _ => toC O K x, by simpa using h0,
      fun g => ?_⟩
    ext i j
    simpa [Matrix.mul_apply, smul_toCompletion, Subsingleton.elim i 0] using key (qC p R (CompletedAlgebraicClosure O K)) (toC O K) g

variable (O K) in
theorem exists_ramified : ∃ x : Ω, (∀ g : GalK K, g (x ^ 2) = x ^ 2) ∧
    ∀ a : K, ‖toC O K x‖ ≠ ‖toC O K (algebraMap K Ω a)‖ := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap O Ω π) two_pos
  have hK := IsScalarTower.algebraMap_apply O K Ω
  have int : ∀ a : K, ‖toC O K (algebraMap K Ω a)‖ ≤ 1 ↔ ∃ b : O, algebraMap O K b = a := fun a => by
    rw [norm_toCompletion_le_one_iff, CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap K Ω).injective,
      IsIntegrallyClosed.isIntegral_iff]
  refine ⟨x, fun g => by rw [hx, hK, AlgEquiv.commutes], fun a ha => ?_⟩
  have hsq : ‖toC O K (algebraMap K Ω a)‖ ^ 2 = ‖toC O K (algebraMap K Ω (algebraMap O K π))‖ := by
    rw [← ha, ← hK, ← hx, map_pow, norm_pow]
  have hπ0 : algebraMap O K π ≠ 0 := by simpa using hπ.ne_zero
  obtain ⟨b, rfl⟩ := (int a).1 (by
    rw [← sq_le_one_iff₀ (norm_nonneg _), hsq]
    exact (int _).2 ⟨π, rfl⟩)
  have hb0 : algebraMap O K b ≠ 0 := fun h => hπ0 (by simpa [h] using hsq.symm)
  obtain ⟨c, hc⟩ := (int (algebraMap O K b ^ 2 / algebraMap O K π)).1 (by
    rw [map_div₀, map_div₀, norm_div, map_pow, map_pow, norm_pow, hsq]
    exact div_self_le_one _)
  obtain ⟨d, hd⟩ := (int (algebraMap O K π / algebraMap O K b ^ 2)).1 (by
    rw [map_div₀, map_div₀, norm_div, map_pow, map_pow, norm_pow, hsq]
    exact div_self_le_one _)
  have h1 : π ∣ b := hπ.prime.dvd_of_dvd_pow (n := 2) ⟨c, IsFractionRing.injective O K (by
    simp only [map_mul, map_pow, hc]
    field_simp)⟩
  have h2 : b ^ 2 ∣ π := ⟨d, IsFractionRing.injective O K (by
    simp only [map_mul, map_pow, hd]
    field_simp)⟩
  exact hπ.not_isUnit (hπ.squarefree π (by simpa [sq] using (pow_dvd_pow_of_dvd h1 2).trans h2))

end PeriodRingTheory
