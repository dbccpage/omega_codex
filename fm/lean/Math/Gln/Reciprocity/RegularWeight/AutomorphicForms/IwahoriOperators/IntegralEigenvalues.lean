import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriOperators.Statements
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.FixedVectors
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.SmallIwahoriLevels
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.LocalBound
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.AutomorphicModule
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriOperators.IwahoriFixedVectors
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.DoubleCosetHeckeEigenvalueIntegrality
variable {l : ℕ} [Fact l.Prime] {Γ : Type} [Group Γ] {ι : Type} [Fintype ι]

theorem form_mul_level {Δ V : Subgroup Γ} {τ : Γ → Matrix ι ι (Ql l)} {f : Γ → ι → Ql l} (hf : f ∈ TameTaylorWilesSystems.AlgebraicForms₃ Δ V τ)
    {k : Γ} (hk : k ∈ V) (x : Γ) : f (x * k) = τ k⁻¹ *ᵥ f x := by
  have := hf.2 k⁻¹ (inv_mem hk) (x * k)
  rw [mul_inv_cancel_right] at this
  exact this.symm

theorem form_mul_mul_level {Δ V : Subgroup Γ} {τ : Γ → Matrix ι ι (Ql l)} {f : Γ → ι → Ql l} (hf : f ∈ TameTaylorWilesSystems.AlgebraicForms₃ Δ V τ)
    {δ y k : Γ} (hδ : δ ∈ Δ) (hk : k ∈ V) : f (δ * y * k) = τ k⁻¹ *ᵥ f y := by
  rw [form_mul_level hf hk, hf.1 δ hδ]

theorem exists_eigenvalue_smul_eq_sum {V : Subgroup Γ} {τ : Γ → Matrix ι ι (Ql l)} {g : Γ} {f : Γ → ι → Ql l} {u : Ql l}
    (hne : u • f ≠ 0) (h : TameTaylorWilesSystems.hk V V τ g f = u • f) :
    ∃ S : Finset (V ⧸ TameTaylorWilesSystems.cap V V g), ∀ x, u • f x = ∑ c ∈ S, τ (c.out : Γ) *ᵥ f (x * (c.out : Γ) * g) := by
  unfold TameTaylorWilesSystems.hk at h
  by_cases hs : (Function.support fun c : V ⧸ TameTaylorWilesSystems.cap V V g => TameTaylorWilesSystems.sh τ (c.out : Γ) g).Finite
  · refine ⟨hs.toFinset, fun x => ?_⟩
    rw [finsum_eq_sum _ hs] at h
    have := congrFun h x
    rw [LinearMap.sum_apply, Finset.sum_apply] at this
    rw [Pi.smul_apply] at this
    rw [← this]
    rfl
  · rw [finsum_of_infinite_support hs] at h
    exact absurd h.symm (by simpa using hne)

theorem sum_ite_mul_eq_mulVec [DecidableEq ι] (X : Finset Γ) {y0 : Γ} (hy0 : y0 ∈ X) (A : Matrix ι ι (Ql l))
    (F : Γ → ι → Ql l) (i : ι) :
    ∑ q : X × ι, (if y0 = (q.1 : Γ) then A i q.2 else 0) * F q.1 q.2 = (A *ᵥ F y0) i := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (⟨y0, hy0⟩ : X)]
  · simp [Matrix.mulVec, dotProduct]
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg, zero_mul]
    intro e; exact hb (Subtype.ext e.symm)
  · intro h; exact absurd (Finset.mem_univ _) h

theorem isIntegral_hecke_eigenvalue [DecidableEq ι] {E : Cf l} {Δ V : Subgroup Γ} {τ : Γ → Matrix ι ι (Ql l)} {g : Γ}
    {f : Γ → ι → Ql l} {u : Ql l} (hX : ∃ X : Finset Γ, ∀ x, ∃ δ ∈ Δ, ∃ y ∈ X, ∃ k ∈ V, x = δ * y * k)
    (hτ : ∀ k ∈ V, ∀ i j, τ k i j ∈ OE E) (hf : f ∈ TameTaylorWilesSystems.AlgebraicForms₃ Δ V τ) (hf0 : f ≠ 0) (hu : u ≠ 0)
    (h : TameTaylorWilesSystems.hk V V τ g f = u • f) : IsIntegral (OE E) u := by
  obtain ⟨X, hX⟩ := hX
  choose dl hdl yy hyy kk hkk hx using hX
  obtain ⟨S, hS⟩ := exists_eigenvalue_smul_eq_sum (smul_ne_zero hu hf0) h
  have hval : ∀ x, f x = τ (kk x)⁻¹ *ᵥ f (yy x) := fun x => by
    conv_lhs => rw [hx x]
    exact form_mul_mul_level hf (hdl x) (hkk x)
  let M : Matrix (X × ι) (X × ι) (Ql l) := fun p q => ∑ c ∈ S,
    if yy ((p.1 : Γ) * (c.out : Γ) * g) = (q.1 : Γ) then
      (τ (c.out : Γ) * τ (kk ((p.1 : Γ) * (c.out : Γ) * g))⁻¹) p.2 q.2 else 0
  let v : X × ι → Ql l := fun p => f p.1 p.2
  have hMv : M *ᵥ v = u • v := by
    funext p
    obtain ⟨y, i⟩ := p
    change ∑ q, M (y, i) q * v q = u * f y i
    simp only [M, v, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun c _ => sum_ite_mul_eq_mulVec X (hyy _) _ f i]
    have e := congrFun (hS y) i
    rw [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at e
    rw [e]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hval ((y : Γ) * _ * g), Matrix.mulVec_mulVec]
  have hv : v ≠ 0 := by
    obtain ⟨x, hx0⟩ := Function.ne_iff.1 hf0
    have h1 : f (yy x) ≠ 0 := fun e => hx0 (by rw [hval x, e, Matrix.mulVec_zero]; rfl)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h1
    exact Function.ne_iff.2 ⟨(⟨yy x, hyy x⟩, i), hi⟩
  have hdet : (Matrix.scalar (X × ι) u - M).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨v, hv, ?_⟩
    rw [Matrix.sub_mulVec, hMv, Matrix.scalar_apply]
    funext p
    simp [Matrix.mulVec_diagonal]
  have hM : ∀ p q, M p q ∈ OE E := fun p q => by
    refine Subring.sum_mem _ fun c _ => ?_
    split_ifs
    · rw [Matrix.mul_apply]
      exact Subring.sum_mem _ fun j _ => Subring.mul_mem _ (hτ _ (c.out).2 _ _) (hτ _ (inv_mem (hkk _)) _ _)
    · exact Subring.zero_mem _
  let M' : Matrix (X × ι) (X × ι) (OE E) := fun p q => ⟨M p q, hM p q⟩
  have hmap : M'.map (algebraMap (OE E) (Ql l)) = M := rfl
  refine ⟨M'.charpoly, M'.charpoly_monic, ?_⟩
  rw [← Polynomial.eval_map, ← Matrix.charpoly_map, hmap, Matrix.eval_charpoly, hdet]

theorem norm_le_of_int {E : Cf l} {x : Ql l} (h : IsIntegral (OE E) x) : ‖x‖ ≤ 1 := by
  by_contra hx
  push_neg at hx
  obtain ⟨p, hp, e⟩ := h
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul] at e
  set n := p.natDegree
  have hS : ‖∑ i ∈ Finset.range n, algebraMap (OE E) (Ql l) (p.coeff i) * x ^ i‖ ≤ ‖x‖ ^ (n - 1) := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
    rw [norm_mul, norm_pow]
    have h1 : ‖algebraMap (OE E) (Ql l) (p.coeff i)‖ ≤ 1 := LocalLiftingRing.nle _
    have h2 : ‖x‖ ^ i ≤ ‖x‖ ^ (n - 1) :=
      pow_le_pow_right₀ hx.le (by have := Finset.mem_range.1 hi; omega)
    calc _ ≤ 1 * ‖x‖ ^ i := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ ‖x‖ ^ (n - 1) := by rw [one_mul]; exact h2
  have hxn : x ^ n = -∑ i ∈ Finset.range n, algebraMap (OE E) (Ql l) (p.coeff i) * x ^ i := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact e
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · rw [h0, pow_zero] at hxn
    rw [Finset.sum_range_zero, neg_zero] at hxn
    exact one_ne_zero hxn
  · have : ‖x‖ ^ (n - 1) < ‖x‖ ^ n := pow_lt_pow_right₀ hx (by omega)
    have h3 : ‖x‖ ^ n = ‖∑ i ∈ Finset.range n, algebraMap (OE E) (Ql l) (p.coeff i) * x ^ i‖ := by
      rw [← norm_pow, hxn, norm_neg]
    linarith

end FramedDeformation.DoubleCosetHeckeEigenvalueIntegrality
end
end
section

open scoped Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.LevelClassFiniteness

theorem exists_finset_doubleCoset_reps {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] (𝒢 : TameTaylorWilesSystems.DefiniteUnitaryGroupDatum l a K ∅) (Q : Finset (TameTaylorWilesSystems.Pl K))
    (J : ∀ w : TameTaylorWilesSystems.Pl K, Subgroup (TameTaylorWilesSystems.Gv w a)) {η : ∀ w : TameTaylorWilesSystems.Pl K, TameTaylorWilesSystems.Gv w a → Ql l}
    (hA : TameTaylorWilesSystems.IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η) :
    ∃ X : Finset 𝒢.Γ, ∀ x, ∃ δ ∈ 𝒢.Δ, ∃ y ∈ X, ∃ k ∈ 𝒢.D.levelAtPlaces Q J, x = δ * y * k := by
  have hm : ∀ w ∈ Q, ∃ m, TameTaylorWilesSystems.PrincipalCongruenceSubgroup₅ w a m ≤ J w := fun w hw => by
    obtain ⟨m, h, -⟩ := (hA.1 w hw).2.2.2.2
    exact ⟨m, h⟩
  choose! mm hmm using hm
  obtain ⟨X, hX⟩ := TameTaylorWilesSystems.HeckeEigensystems.finite_double_cosets_principal_congruence 𝒢 Q (fun w hw => (hA.1 w hw).1) (Q.sup mm)
  refine ⟨X, fun x => ?_⟩
  obtain ⟨δ, hδ, y, hy, k, hk, e⟩ := hX x
  refine ⟨δ, hδ, y, hy, k, ?_, e⟩
  rw [TameTaylorWilesSystems.Fac.levelAtPlaces, Subgroup.mem_inf] at hk ⊢
  refine ⟨hk.1, ?_⟩
  rw [Subgroup.mem_iInf]; intro w; rw [Subgroup.mem_iInf]; intro hw
  have h3 := Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hk.2 w) hw)
  rw [Subgroup.mem_comap]
  exact hmm w hw (TameTaylorWilesSystems.A2.principalCongruenceSubgroupGL_le (mm w) (SymplecticTransfer.principalCongruenceSubgroupGL_anti (Finset.le_sup hw) h3))

end FramedDeformation.LevelClassFiniteness
end
end
section

open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res

noncomputable section
namespace FramedDeformation.IwahoriEigenvalueIntegrality

theorem not_mem_smul {l : ℕ} [Fact l.Prime] {P : Ideal Zb} (h : (l : Zb) ∉ P) (g : G) : (l : Zb) ∉ g • P := by
  have h1 : Off {l} P := fun p hp _ => by rw [Finset.mem_singleton] at hp; subst hp; exact h
  exact PlacesAwayLemmas.off_smul h1 g l (Finset.mem_singleton_self l) (Fact.out)

theorem intU_of (hU : AutomorphyLifting.E.UnitaryFormsExistEveryRank) (hL : FramedDeformation.IwahoriPlaceInputs.T.LocalChoiceIwahoriPlace) (hS : FramedDeformation.IwahoriPlaceInputs.T.IwahoriJointEigenformExists) (hF : PolarisedDeformation.K.Fl) :
    FramedDeformation.IwahoriPlaceInputs.T.IwahoriEigenvaluesIntegral := by
  intro l m _ K _ ι wt π r B₀ U₀ w P₀ ϖ u hR hP₀ hOv hϖ hE
  have sd := hR.seed
  obtain ⟨hP₀m, hP₀o, hlP₀, -⟩ := hR.iwahoriPlaces P₀ hP₀
  have hcm := sd.bf.fd.1
  have hfF : FiniteDimensional ℚ (kp K) := hcm.tr.1
  obtain ⟨T, hP₀T, hreps, hTm, hout⟩ := FramedDeformation.ZGlA.tEx_holds hF (kp K) B₀ P₀ hfF hP₀m hP₀o
  have hlB : ∀ P : Ideal Zb, Off B₀ P → (l : Zb) ∉ P := fun P h => h l hR.ell (Fact.out)
  obtain ⟨P₁, hP₁m, hP₁o, hP₁U, hlP₁⟩ := hR.deep
  have hdeep : ∀ g ∈ Gal (kp K), g • P₀ ≠ P₁ := fun g hg e => hP₁U (e ▸ hR.inv P₀ hP₀ g hg)
  have hE' := hE
  obtain ⟨y, hy, hy0, hu⟩ := hE'
  obtain ⟨Q, J, -, hAdm, -, -, -, hIso, hSph, hwQ, hJw⟩ := hL l m K T π w P₀ (fun _ => 0) sd.bf hcm hreps
    (fun P hP => hR.spl P (hTm P hP).1 (hTm P hP).2) (fun P hP ho => hlB P ((hout P hP).1 ho))
    (fun P hP hl => sd.lvl P hP hl) (fun P hP ho => (hR.off P hP ((hout P hP).1 ho)).1)
    ⟨P₁, hP₁m, fun ho => hP₁o ((hout P₁ hP₁m).1 ho), hlP₁, hdeep⟩ hOv hP₀m
    (fun ho => ho P₀ hP₀T (Same.refl _ _)) hlP₀ (Submodule.ne_bot_iff _ |>.2 ⟨y, hy, hy0⟩)
  obtain ⟨𝒢, -, hρ, h𝒢⟩ := hU l m K ι sd.one sd.bf
  obtain ⟨𝒟⟩ := h𝒢 wt (AutomorphyLifting.AdmissibleWeightFixedVector.wtOk_of_conjSelfDual sd.conjSelfDual₂ sd.wt)
  obtain ⟨x₀, hgd, hπ⟩ := 𝒟.desc π ⟨sd.conjSelfDual₂, sd.wt, fun P hP hns => by
    by_cases ho : Off B₀ P
    · exact (hR.off P hP ho).1
    · exact absurd (hR.spl P hP ho) hns⟩
  have hlw : (l : 𝓞 K) ∉ w.asIdeal := fun h => hlP₀ (by
    rw [← hOv.2, Ideal.under, Ideal.mem_comap, map_natCast] at h
    exact h)
  obtain ⟨f, hf, hf0, hfu⟩ := hS l m K ι wt 𝒢 𝒟 x₀ Q J w ϖ u (𝒢.τ 𝒟.ξ) (fun _ _ => rfl) hgd hAdm hwQ hJw hlw
    hϖ (by rw [hπ]; exact fun w' hw' => hIso ι w' hw') (by rw [hπ]; exact hSph) (by rw [hπ]; exact hE)
  obtain ⟨E₂, -, hξ⟩ := 𝒟.int
  have hτ : ∀ k ∈ 𝒢.D.levelAtPlaces Q J, ∀ i j, 𝒢.τ 𝒟.ξ k i j ∈ OE E₂ := by
    intro k hk i j
    have hkU : k ∈ 𝒢.U := by
      rw [TameTaylorWilesSystems.Fac.levelAtPlaces, Subgroup.mem_inf] at hk; exact hk.1
    rw [TameTaylorWilesSystems.DefiniteUnitaryGroupDatum.τ, Matrix.kroneckerMap_apply, hρ k, Matrix.one_apply]
    split_ifs
    · rw [one_mul]; exact hξ k hkU _ _
    · rw [zero_mul]; exact Subring.zero_mem _
  have hnorm : ∀ j ≤ m, ‖u j‖ ≤ 1 := fun j hj => FramedDeformation.DoubleCosetHeckeEigenvalueIntegrality.norm_le_of_int
    (FramedDeformation.DoubleCosetHeckeEigenvalueIntegrality.isIntegral_hecke_eigenvalue (FramedDeformation.LevelClassFiniteness.exists_finset_doubleCoset_reps 𝒢 Q J hAdm) hτ (Submodule.mem_inf.1 hf).2 hf0 (hu j hj).1 (hfu j hj))
  refine ⟨IntermediateField.adjoin ℚ_[l] (((Finset.range (m + 1)).image u : Finset (Ql l)) : Set (Ql l)),
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, fun j hj => ?_⟩
  refine LocalLiftingRing.mem_coefficientRing_iff.2 ⟨IntermediateField.subset_adjoin _ _ ?_, hnorm j hj⟩
  simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
  exact ⟨j, by omega, rfl⟩

end FramedDeformation.IwahoriEigenvalueIntegrality
end
end
section

theorem FramedDeformation.IwahoriPlaceInputs.iwahoriPlaceFactor_holds : FramedDeformation.IwahoriPlaceInputs.T.IwahoriPlaceFactor₂ := FramedDeformation.LocalFactorisationAtPlace.iwahoriPlaceFactor

theorem FramedDeformation.IwahoriPlaceInputs.intU_holds (hU : AutomorphyLifting.E.UnitaryFormsExistEveryRank) (hL : FramedDeformation.IwahoriPlaceInputs.T.LocalChoiceIwahoriPlace) (hS : FramedDeformation.IwahoriPlaceInputs.T.IwahoriJointEigenformExists)
    (hF : PolarisedDeformation.K.Fl) : FramedDeformation.IwahoriPlaceInputs.T.IwahoriEigenvaluesIntegral :=
  FramedDeformation.IwahoriEigenvalueIntegrality.intU_of hU hL hS hF

end
