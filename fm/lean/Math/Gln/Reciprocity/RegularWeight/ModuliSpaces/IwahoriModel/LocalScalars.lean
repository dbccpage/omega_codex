import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.Rank
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.GenericFibre
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.ModelsOverTrait
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.Defs
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open scoped Classical
noncomputable section
namespace IwahoriModel.IntegralBaseValuation
open UnitarySimilitudeShimura DefiniteUnitaryGroup CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Matrix IwahoriModel.IwahoriLevelModel₂
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {w : Pl k} {ψ : Spl B N w}
theorem exists_intUnifW (k : Fld) [NumberField k] (w : Pl k) :
    ∃ π : 𝓞 k, Valued.v (algebraMap k (Ew k w) (algebraMap (𝓞 k) k π)) = WithZero.exp (-1 : ℤ) := by
  obtain ⟨π, hπ⟩ := w.intValuation_exists_uniformizer
  refine ⟨π, ?_⟩
  have := HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (v := w) (algebraMap (𝓞 k) k π)
  rw [show (algebraMap k (Ew k w) (algebraMap (𝓞 k) k π)) = ((algebraMap (𝓞 k) k π : k) : w.adicCompletion k)
    from rfl, this, HeightOneSpectrum.valuation_of_algebraMap, hπ]
theorem ev_pow_mul (ϖ x : Ew k w) (hϖ : Valued.v ϖ = WithZero.exp (-1 : ℤ)) :
    ∀ᶠ m : ℕ in Filter.atTop, Valued.v (ϖ ^ m * x) ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact Filter.Eventually.of_forall fun m => by simp
  obtain ⟨n, hn⟩ : ∃ n : ℤ, Valued.v x = WithZero.exp n :=
    ⟨WithZero.log (Valued.v x), (WithZero.exp_log (by simpa using hx)).symm⟩
  refine Filter.eventually_atTop.2 ⟨n.toNat, fun m hm => ?_⟩
  rw [map_mul, map_pow, hϖ, hn, ← WithZero.exp_nsmul, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]
  have := Int.self_le_toNat n
  rw [nsmul_eq_mul]
  omega
theorem exists_pow_smul_integralMatrix (ϖ : Ew k w) (hϖ : Valued.v ϖ = WithZero.exp (-1 : ℤ)) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Ew k w)) : ∃ m : ℕ, IsIntegralLocalMatrix₂ (ϖ ^ m • A) := by
  have : ∀ᶠ m : ℕ in Filter.atTop, ∀ i j, Valued.v (ϖ ^ m * A i j) ≤ 1 :=
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ev_pow_mul ϖ (A i j) hϖ
  obtain ⟨m, hm⟩ := this.exists
  exact ⟨m, fun i j => by simpa [Matrix.smul_apply] using hm i j⟩
theorem exists_localComponent_inv_eq_smul_one (hCw : LocalComponentSurjective C ψ) (c : Ew k w) (hc : c ≠ 0) :
    ∃ ε : UnitarySimilitudeGroupType B C, cw ψ ε⁻¹ = c • (1 : Matrix (Fin N) (Fin N) (Ew k w)) := by
  obtain ⟨ε, -, hε⟩ := hCw (Units.map (Matrix.scalar (Fin N) : Ew k w →+* _).toMonoidHom (Units.mk0 c⁻¹ (inv_ne_zero hc)))
  refine ⟨ε, ?_⟩
  have h1 := localComponent_inv_mul (ψ := ψ) ε
  have h2 : cw ψ ε * (c • (1 : Matrix (Fin N) (Fin N) (Ew k w))) = 1 := by
    rw [hε]
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, Units.val_mk0, Matrix.scalar_apply,
      Matrix.smul_one_eq_diagonal, Matrix.diagonal_mul_diagonal, inv_mul_cancel₀ hc, Matrix.diagonal_one]
  calc cw ψ ε⁻¹ = cw ψ ε⁻¹ * (cw ψ ε * (c • 1)) := by rw [h2, Matrix.mul_one]
    _ = c • 1 := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {E₀ : Fld} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)} {M : Model T E₀ K ψ}
  [∀ v : Over k w, EtaleCohomologyTheory.Trait (ClosureValuationRing v.P) Qb] {Z : ITower M} {KI : Subgroup (UnitarySimilitudeGroupType B C)}
theorem theta_one_self (D : TorsionValuationDeterminantData M) (p : T.Pt) (a : D.A) (h : ⊤ ≤ ((T.pt K p).1 ≫ M.j) ⁻¹ᵁ D.U a) : D.θ p 1 a a = 1 := by
  have h' : ⊤ ≤ ((T.pt K (T.act p 1)).1 ≫ M.j) ⁻¹ᵁ D.U a := by rw [T.act_one]; exact h
  have e := D.θ_mul p 1 1 a a a h'
  rw [mul_one, T.act_one] at e
  have hne := D.θ_ne p 1 a a h h'
  have : D.θ p 1 a a * (D.θ p 1 a a - 1) = 0 := by rw [mul_sub, mul_one, ← e, sub_self]
  rcases mul_eq_zero.1 this with h0 | h0
  · exact absurd h0 hne
  · exact sub_eq_zero.1 h0
theorem top_le_preimage_of_closedPoint_mem {O : Type} [CommRing O] [IsLocalRing O] {X : SmallScheme₃} (y : Sp O ⟶ X) (U : X.Opens)
    (h : y.base (IsLocalRing.closedPoint O) ∈ U) : ⊤ ≤ y ⁻¹ᵁ U := by
  intro x _
  have hs : x ⤳ IsLocalRing.closedPoint O :=
    (PrimeSpectrum.le_iff_specializes x _).1 (IsLocalRing.le_maximalIdeal x.2.ne_top)
  exact hs.mem_open (y ⁻¹ᵁ U).2 h
theorem exists_const_mul_theta_integral (D : TorsionValuationDeterminantData M) (hs : IsStandardIwahoriSetup E₀ T K KI ψ) (δ : UnitarySimilitudeGroupType B C) (hδ : IsIntegralLocalMatrix₂ (cw ψ δ⁻¹))
    (hK : ∀ a ∈ KI, δ⁻¹ * a * δ ∈ K) (a a' : D.A) :
    ∃ t : LocalizedIntegers w, t ≠ 0 ∧ ∀ (v' : Over k w) q, ⊤ ≤ ((Z.pt K v' q).1 ≫ Z.e.hom) ⁻¹ᵁ D.U a →
      ⊤ ≤ ((Z.pt K v' (T.act q δ)).1 ≫ Z.e.hom) ⁻¹ᵁ D.U a' →
      algebraMap k Qb (LocalizedIntegers.toK w t) * D.θ (T.act q δ) δ⁻¹ a' a ∈ (ClosureValuationRing.toQ v'.P).range := by
  obtain ⟨π₀, hπ₀⟩ := exists_intUnifW k w
  set ϖ := algebraMap k (Ew k w) (algebraMap (𝓞 k) k π₀) with hϖd
  have hϖ0 : ϖ ≠ 0 := by
    intro h; rw [h, map_zero] at hπ₀; exact WithZero.exp_ne_zero hπ₀.symm
  obtain ⟨m, hm⟩ := exists_pow_smul_integralMatrix ϖ hπ₀ (cw ψ δ)
  obtain ⟨ε, hε⟩ := exists_localComponent_inv_eq_smul_one (B := B) (C := C) hs.2.2.2.2 (ϖ ^ m) (pow_ne_zero _ hϖ0)
  have hvc : Valued.v (ϖ ^ m) = WithZero.exp (-(m : ℤ)) := by
    rw [map_pow, hπ₀, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg, mul_one]
  have hint : IsIntegralLocalMatrix₂ (cw ψ (δ⁻¹ * ε)⁻¹) := by
    rw [_root_.mul_inv_rev, inv_inv, localComponent_mul, hε, Matrix.smul_mul, Matrix.one_mul]; exact hm
  have hπk : algebraMap (𝓞 k) k π₀ ≠ 0 := fun h => hϖ0 (by rw [hϖd, h, map_zero])
  have htK : LocalizedIntegers.toK w (algebraMap (𝓞 k) (LocalizedIntegers w) π₀ ^ (N * m)) = algebraMap (𝓞 k) k π₀ ^ (N * m) := by
    rw [map_pow, LocalizedIntegers.toK, IsLocalization.lift_eq]
  refine ⟨algebraMap (𝓞 k) (LocalizedIntegers w) π₀ ^ (N * m), fun h0 => ?_, ?_⟩
  · have := congrArg (LocalizedIntegers.toK w) h0
    rw [htK, map_zero] at this
    exact pow_ne_zero _ hπk this
  intro v' q ha ha'
  have gen : ∀ q' (U0 : M.X.Opens), ⊤ ≤ ((Z.pt K v' q').1 ≫ Z.e.hom) ⁻¹ᵁ U0 → ⊤ ≤ ((T.pt K q').1 ≫ M.j) ⁻¹ᵁ U0 := by
    intro q' U0 h
    rw [← Z.j_K hs.1 (level_self_of_standard hs), ← Category.assoc, ← Z.pt_j K hs.1 (level_self_of_standard hs) v' q', Category.assoc]
    exact fun z _ => h trivial
  have red : ∀ q' (U0 : M.X.Opens), ⊤ ≤ ((Z.pt K v' q').1 ≫ Z.e.hom) ⁻¹ᵁ U0 → ⊤ ≤ (M.red v' q').1 ⁻¹ᵁ U0 := by
    intro q' U0 h
    rw [red_eq_pt hs Z v' q']
    exact fun z _ => h trivial
  obtain ⟨a'', hc''⟩ := D.cov (((Z.pt K v' (T.act q ε)).1 ≫ Z.e.hom).base (IsLocalRing.closedPoint _))
  have ha'' : ⊤ ≤ ((Z.pt K v' (T.act q ε)).1 ≫ Z.e.hom) ⁻¹ᵁ D.U a'' := top_le_preimage_of_closedPoint_mem _ _ hc''
  have e2 : T.act (T.act q δ) (δ⁻¹ * ε) = T.act q ε := by rw [← T.act_mul, mul_inv_cancel_left]
  have ha3 : ⊤ ≤ ((Z.pt K v' (T.act (T.act q δ) (δ⁻¹ * ε))).1 ≫ Z.e.hom) ⁻¹ᵁ D.U a'' := by rw [e2]; exact ha''
  have hXY : D.θ q δ a a' * D.θ (T.act q δ) δ⁻¹ a' a = 1 := by
    have e := D.θ_mul q δ δ⁻¹ a a' a (gen _ _ ha')
    rw [mul_inv_cancel, theta_one_self D q a (gen _ _ ha)] at e
    exact e.symm
  have hYW : D.θ q ε a a'' = D.θ q δ a a' * D.θ (T.act q δ) (δ⁻¹ * ε) a' a'' := by
    have e := D.θ_mul q δ (δ⁻¹ * ε) a a' a'' (gen _ _ ha')
    rwa [mul_inv_cancel_left] at e
  have hW0 := D.θ_ne _ _ _ _ (gen _ _ ha') (gen _ _ ha3)
  have hY0 := left_ne_zero_of_mul_eq_one hXY
  have hX0 := right_ne_zero_of_mul_eq_one hXY
  have νW : 0 ≤ D.ν v' (D.θ (T.act q δ) (δ⁻¹ * ε) a' a'') := by
    rw [D.θ_val v' _ _ a' a'' hint (red _ _ ha') (red _ _ ha3)]
    exact mul_nonneg (Nat.cast_nonneg _) (finsum_nonneg fun x => finsum_nonneg fun _ => D.val_nn v' _ x)
  have νε := D.θ_pi v' q ε a a'' (ϖ ^ m) m hε hvc (red _ _ ha) (red _ _ ha'')
  have ν1 : D.ν v' 1 = 0 := by
    have := D.ν_mul v' 1 1 one_ne_zero one_ne_zero
    rw [mul_one] at this; linarith
  have νXY := D.ν_mul v' _ _ hY0 hX0
  have νYW := D.ν_mul v' _ _ hY0 hW0
  rw [hXY, ν1] at νXY
  rw [← hYW, νε] at νYW
  have hw : Valued.v (algebraMap k (Ew k w) (algebraMap (𝓞 k) k π₀ ^ (N * m))) = WithZero.exp (-((N * m : ℕ) : ℤ)) := by
    rw [map_pow, ← hϖd, map_pow, hπ₀, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg, mul_one]
  have νt := D.ν_w v' _ _ hw
  have ht0 : algebraMap k Qb (algebraMap (𝓞 k) k π₀ ^ (N * m)) ≠ 0 :=
    (map_ne_zero _).2 (pow_ne_zero _ hπk)
  rw [htK]
  refine (D.ν_int v' _ (mul_ne_zero ht0 hX0)).1 ?_
  rw [D.ν_mul v' _ _ ht0 hX0]
  have : D.ν v' (algebraMap k Qb (algebraMap (𝓞 k) k π₀ ^ (N * m))) = (((N * m : ℕ) : ℤ) : ℝ) := νt
  rw [this]
  push_cast at νYW ⊢
  linarith
end
end IwahoriModel.IntegralBaseValuation
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open scoped Classical
noncomputable section
namespace IwahoriModel.IntegralBaseValuation
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry UnitarySimilitudeShimura DefiniteUnitaryGroup CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Matrix IwahoriModel.IwahoriLevelModel₂
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ} [∀ v : Over k w, EtaleCohomologyTheory.Trait (ClosureValuationRing v.P) Qb]
  {Z : ITower M} {KI : Subgroup (UnitarySimilitudeGroupType B C)} {v : Over k w}
theorem evalAtPoint_mul₂ {Y : SmallScheme₃} (x : Sp Qb ⟶ Y) {U : Y.Opens} (h : ⊤ ≤ x ⁻¹ᵁ U) (s t : Γ(Y, U)) :
    evQ x h (s * t) = evQ x h s * evQ x h t := by
  simp only [evQ, map_mul]
theorem evalAtPoint_restrict {Y : SmallScheme₃} (x : Sp Qb ⟶ Y) {U U' : Y.Opens} (hle : U' ≤ U) (h : ⊤ ≤ x ⁻¹ᵁ U') (h2 : ⊤ ≤ x ⁻¹ᵁ U)
    (s : Γ(Y, U)) : evQ x h (NearbyCycles.rsF hle s) = evQ x h2 s := by
  simp only [evQ]; congr 1; rw [NearbyCycles.rsF, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE]
theorem toQ_ev (v : Over k w) {Y : SmallScheme₃} (y : Sp (ClosureValuationRing v.P) ⟶ Y) (U : Y.Opens) (s : Γ(Y, U)) (h : ⊤ ≤ y ⁻¹ᵁ U)
    (h2 : ⊤ ≤ (spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ y) ⁻¹ᵁ U) :
    ClosureValuationRing.toQ v.P ((Scheme.ΓSpecIso (.of (ClosureValuationRing v.P))).hom (y.appLE U ⊤ h s)) = evQ (spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ y) h2 s := by
  simp only [evQ]
  rw [← Scheme.Hom.appLE_comp_appLE _ _ U ⊤ ⊤ h le_top, CommRingCat.comp_apply]
  have := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (ClosureValuationRing.toQ v.P))
  exact (congrArg (fun φ => φ (y.appLE U ⊤ h s)) (congrArg CommRingCat.Hom.hom this)).symm
theorem genericPoint_comp_translateMap (hs : IsStandardIwahoriSetup E₀ T K KI ψ) (Z : ITower M) (v : Over k w) (p : T.Pt) (g : UnitarySimilitudeGroupType B C)
    (hg : ∀ a ∈ KI, g⁻¹ * a * g ∈ K) :
    (spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ (Z.pt KI v p).1) ≫ mpZ hs Z g hg = (T.pt K (T.act p g)).1 ≫ M.j := by
  simp only [mpZ, Category.assoc]
  rw [← Category.assoc (Z.pt KI v p).1, Z.pt_τ, ← Category.assoc, Z.pt_j K hs.1 (level_self_of_standard hs), Category.assoc, Z.j_K]
theorem zFun (D : TorsionValuationDeterminantData M) (hs : IsStandardIwahoriSetup E₀ T K KI ψ) (hic : IntCrit) (b : IwahoriBase Z KI v) (δ : UnitarySimilitudeGroupType B C)
    (hK : ∀ a ∈ KI, δ⁻¹ * a * δ ∈ K) (a a' : D.A) (F : T.Pt → Qb)
    (hreg : ∃ Θ : Γ(T.S b.K', (T.t 1 b.K' K b.smK' hs.1 (fun x hx => conj_one_mem_of_mem_iwahori hs x (b.le hx)) ≫ M.j) ⁻¹ᵁ D.U a ⊓
      (T.t δ b.K' K b.smK' hs.1 (fun x hx => hK x (b.le hx)) ≫ M.j) ⁻¹ᵁ D.U a'),
      ∀ p h, evQ (T.pt b.K' p).1 h Θ = F p)
    (hinv : ∀ p, ∀ x ∈ KI, F (T.act p x) = F p)
    (hint : ∀ (v' : Over k w) q, ⊤ ≤ ((Z.pt K v' q).1 ≫ Z.e.hom) ⁻¹ᵁ D.U a →
      ⊤ ≤ ((Z.pt K v' (T.act q δ)).1 ≫ Z.e.hom) ⁻¹ᵁ D.U a' → F q ∈ (ClosureValuationRing.toQ v'.P).range) :
    ∃ S : Γ(Z.Z KI, frZ D hs Z δ hK a a'),
      ∀ p (h : ⊤ ≤ (spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ (Z.pt KI v p).1) ⁻¹ᵁ frZ D hs Z δ hK a a'),
        evQ (spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ (Z.pt KI v p).1) h S = F p := by
  have hL' : IsOpenCompactConjugateInto K b.K' := ⟨(T.small_isOpen_isCompact _ b.smK').1, (T.small_isOpen_isCompact _ b.smK').2, 1, fun a ha => conj_one_mem_of_mem_iwahori hs a (b.le ha)⟩
  have h3 : ∀ a ∈ b.K', (1 : UnitarySimilitudeGroupType B C)⁻¹ * a * 1 ∈ KI := fun a ha => by simpa using b.le ha
  have h1 : ∀ a ∈ b.K', (1 : UnitarySimilitudeGroupType B C)⁻¹ * a * 1 ∈ K := fun a ha => conj_one_mem_of_mem_iwahori hs a (b.le ha)
  have h2 : ∀ a ∈ b.K', δ⁻¹ * a * δ ∈ K := fun a ha => hK a (b.le ha)
  let j' := Z.j b.K' b.smK' hL'
  let τ1 := Z.τ 1 b.K' KI hL' (level_iwahori_of_standard hs) h3
  let U' := τ1 ⁻¹ᵁ frZ D hs Z δ hK a a'
  have hpb := Z.j_isPullback b.K' b.smK' hL'
  haveI := UnitaryShimuraModels.GenericFibreUniqueness.localRing_dvr w
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (LocalizedIntegers w)
  haveI : IsOpenImmersion (spectrumMap₂ (LocalizedIntegers.toK w)) := by
    letI := UnitaryShimuraModels.GenericFibreUniqueness.localRingAlgebra w
    haveI := PointLiftGluing.loc_k w ϖ hϖ
    exact IsOpenImmersion.of_isLocalization (S := k) ϖ
  haveI : IsOpenImmersion j' := by
    show IsOpenImmersion (Z.j b.K' b.smK' hL')
    rw [← hpb.isoPullback_hom_fst]; infer_instance
  have E : ∀ (g : UnitarySimilitudeGroupType B C) (hg : ∀ a ∈ KI, g⁻¹ * a * g ∈ K),
      j' ≫ τ1 ≫ mpZ hs Z g hg = T.t g b.K' K b.smK' hs.1 (fun a ha => hg a (b.le ha)) ≫ M.j := by
    intro g hg
    rw [translate_factors_through_iwahoriLevel hs b hL' h3 g hg, ← Category.assoc, Z.j_t g b.K' K b.smK' hs.1 hL' (level_self_of_standard hs), Category.assoc,
      Z.j_K hs.1 (level_self_of_standard hs)]
  obtain ⟨Θ, hΘ⟩ := hreg
  have hle : j' ⁻¹ᵁ U' ≤ (T.t 1 b.K' K b.smK' hs.1 h1 ≫ M.j) ⁻¹ᵁ D.U a ⊓
      (T.t δ b.K' K b.smK' hs.1 h2 ≫ M.j) ⁻¹ᵁ D.U a' := by
    intro z hz
    refine ⟨?_, ?_⟩
    · show z ∈ (T.t 1 b.K' K b.smK' hs.1 h1 ≫ M.j) ⁻¹ᵁ D.U a
      rw [← E 1 (conj_one_mem_of_mem_iwahori hs)]; exact hz.1
    · show z ∈ (T.t δ b.K' K b.smK' hs.1 h2 ≫ M.j) ⁻¹ᵁ D.U a'
      rw [← E δ hK]; exact hz.2
  have ptE : ∀ v' q (g : UnitarySimilitudeGroupType B C) (hg : ∀ a ∈ KI, g⁻¹ * a * g ∈ K),
      (Z.pt b.K' v' q).1 ≫ τ1 ≫ mpZ hs Z g hg = (Z.pt K v' (T.act q g)).1 ≫ Z.e.hom := by
    intro v' q g hg
    rw [translate_factors_through_iwahoriLevel hs b hL' h3 g hg, ← Category.assoc, Z.pt_τ]
  obtain ⟨s₀, hs₀⟩ := hic k w (Z.Z b.K') (T.S b.K') (Z.f b.K') (T.f b.K') j' U' (NearbyCycles.rsF hle Θ)
    (Z.flat _ hL') (by haveI := UnitaryShimuraModels.GenericFibreUniqueness.isProper_of_isProj (Z.proj _ hL'); infer_instance) (Z.norm _ hL') hpb
    (by
      intro v' y x h hyU hxj
      obtain ⟨q, rfl⟩ := Z.pt_surj b.K' v' hL' y
      have hx : x = (T.pt b.K' q).1 := (cancel_mono j').1 (hxj.trans (Z.pt_j b.K' b.smK' hL' v' q))
      subst hx
      rw [evalAtPoint_restrict _ hle h (fun z hz => hle (h hz))]
      refine (congrArg (· ∈ (ClosureValuationRing.toQ v'.P).range) (hΘ q (fun z hz => hle (h hz)))).mpr ?_
      refine hint v' q ?_ ?_
      · have e1 := ptE v' q 1 (conj_one_mem_of_mem_iwahori hs)
        rw [T.act_one] at e1
        rw [← e1]; exact fun z _ => (hyU trivial).1
      · rw [← ptE v' q δ hK]; exact fun z _ => (hyU trivial).2)
  have val : ∀ q (h : ⊤ ≤ (spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ (Z.pt b.K' v q).1) ⁻¹ᵁ U'), evQ _ h s₀ = F q := by
    intro q h
    have hx' : (T.pt b.K' q).1 ≫ j' = spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ (Z.pt b.K' v q).1 := (Z.pt_j b.K' b.smK' hL' v q).symm
    have h1' : ⊤ ≤ (T.pt b.K' q).1 ⁻¹ᵁ (j' ⁻¹ᵁ U') := by rw [← hx'] at h; exact h
    rw [← evalAtPoint_app (T.pt b.K' q).1 j' U' s₀ h1' _ hx' h, hs₀, evalAtPoint_restrict _ hle h1' (fun z hz => hle (h1' hz))]
    exact hΘ q _
  obtain ⟨S, hS⟩ := Z.desc b.K' KI hL' (level_iwahori_of_standard hs) h3 v (frZ D hs Z δ hK a a') s₀ b.nor (by
    intro q x hx h h'
    have e : evQ _ h s₀ = evQ _ h' s₀ := by
      rw [val, val]
      exact (hinv q x hx).symm
    simpa [evQ] using congrArg (Scheme.ΓSpecIso (.of Qb)).inv.hom e)
  refine ⟨S, fun p h => ?_⟩
  have hx : (spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ (Z.pt b.K' v p).1) ≫ τ1 = spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ (Z.pt KI v p).1 := by
    rw [Category.assoc, Z.pt_τ, T.act_one]
  have h'' : ⊤ ≤ (spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ (Z.pt b.K' v p).1) ⁻¹ᵁ (τ1 ⁻¹ᵁ frZ D hs Z δ hK a a') := by
    rw [← hx] at h; exact h
  rw [← evalAtPoint_app _ τ1 _ S h'' _ hx h, hS, val]
theorem zReg (D : TorsionValuationDeterminantData M) (hs : IsStandardIwahoriSetup E₀ T K KI ψ) (hic : IntCrit) (b : IwahoriBase Z KI v) (δ : UnitarySimilitudeGroupType B C)
    (hδ : IsIntegralLocalMatrix₂ (cw ψ δ⁻¹)) (hK : ∀ a ∈ KI, δ⁻¹ * a * δ ∈ K) (a a' : D.A) :
    ∃ S : Γ(Z.Z KI, frZ D hs Z δ hK a a'),
      ∀ p (h : ⊤ ≤ (spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ (Z.pt KI v p).1) ⁻¹ᵁ frZ D hs Z δ hK a a'),
        evQ (spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ (Z.pt KI v p).1) h S = D.θ p δ a a' := by
  refine zFun D hs hic b δ hK a a' _ (D.θ_reg δ b.K' b.smK' hs.1 _ _ a a') (fun q x hx => ?_)
    (fun v' q ha ha' => θ_int (Z := Z) D hs δ hδ a a' v' q ha ha')
  have := D.θ_K q δ a a' x ((hs.2.2.1 x).1 hx).1 (δ⁻¹ * x * δ) (hK x hx)
  rw [show x⁻¹ * δ * (δ⁻¹ * x * δ) = δ by group] at this
  exact this
theorem section_ext_of_geometric_points (hs : IsStandardIwahoriSetup E₀ T K KI ψ) (Z : ITower M) (v : Over k w) (U : (Z.Z KI).Opens) (s s' : Γ(Z.Z KI, U))
    (h : ∀ p (hp : ⊤ ≤ (spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ (Z.pt KI v p).1) ⁻¹ᵁ U),
      evQ (spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ (Z.pt KI v p).1) hp s = evQ (spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ (Z.pt KI v p).1) hp s') : s = s' := by
  have hL : IsOpenCompactConjugateInto K KI := hs.2.2.2.1.1
  haveI := Z.red KI hL
  refine secEq v (Z.f KI) (Z.proj KI hL) (Z.norm KI hL) U s s' fun y hy => ?_
  obtain ⟨p, rfl⟩ := Z.pt_surj KI v hL y
  exact h p hy
theorem evalAtPoint_const {R : Type} [CommRing R] {Y : SmallScheme₃} (fY : Y ⟶ Sp R) (x : Sp Qb ⟶ Y) (φ : R →+* Qb)
    (hx : x ≫ fY = spectrumMap₂ φ) (U : Y.Opens) (h : ⊤ ≤ x ⁻¹ᵁ U) (c : R) :
    evQ x h (fY.appLE ⊤ U le_top ((Scheme.ΓSpecIso (.of R)).inv c)) = φ c := by
  show (Scheme.ΓSpecIso (.of Qb)).hom (x.appLE U ⊤ h (fY.appLE ⊤ U le_top ((Scheme.ΓSpecIso (.of R)).inv c))) = φ c
  rw [← CommRingCat.comp_apply (fY.appLE ⊤ U le_top), Scheme.Hom.appLE_comp_appLE x fY ⊤ U ⊤ le_top h]
  have key : ∀ (g : Sp Qb ⟶ Sp R) (e : g = spectrumMap₂ φ) (hg : (⊤ : (Sp Qb).Opens) ≤ g ⁻¹ᵁ ⊤),
      (Scheme.ΓSpecIso (.of Qb)).hom (g.appLE ⊤ ⊤ hg ((Scheme.ΓSpecIso (.of R)).inv c)) = φ c := by
    rintro g rfl hg
    have h1 : (spectrumMap₂ φ).appTop ((Scheme.ΓSpecIso (.of R)).inv c) = (Scheme.ΓSpecIso (.of Qb)).inv (φ c) := by
      have := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)
      exact (congrArg (fun ψ' => ψ' c) (congrArg CommRingCat.Hom.hom this)).symm
    rw [Scheme.Hom.appLE, CommRingCat.comp_apply]
    erw [h1]
    simp
  exact key _ hx _
theorem zInvReg (D : TorsionValuationDeterminantData M) (hs : IsStandardIwahoriSetup E₀ T K KI ψ) (b : IwahoriBase Z KI v) (δ : UnitarySimilitudeGroupType B C)
    (hK : ∀ a ∈ KI, δ⁻¹ * a * δ ∈ K) (a a' : D.A) :
    ∃ Θ : Γ(T.S b.K', (T.t 1 b.K' K b.smK' hs.1 (fun x hx => conj_one_mem_of_mem_iwahori hs x (b.le hx)) ≫ M.j) ⁻¹ᵁ D.U a ⊓
      (T.t δ b.K' K b.smK' hs.1 (fun x hx => hK x (b.le hx)) ≫ M.j) ⁻¹ᵁ D.U a'),
      ∀ p h, evQ (T.pt b.K' p).1 h Θ = D.θ (T.act p δ) δ⁻¹ a' a := by
  let K'' := b.K'.map (MulAut.conj δ⁻¹).toMonoidHom
  have sm'' : T.sm K'' := T.sm_conj b.K' δ⁻¹ b.smK'
  have mem : ∀ x ∈ K'', ∃ y ∈ b.K', x = δ⁻¹ * y * δ := by
    rintro x ⟨y, hy, rfl⟩
    exact ⟨y, hy, by simp [MulAut.conj_apply]⟩
  have g1 : ∀ x ∈ K'', (1 : UnitarySimilitudeGroupType B C)⁻¹ * x * 1 ∈ K := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := mem x hx
    simpa using hK y (b.le hy)
  have g2 : ∀ x ∈ K'', δ⁻¹⁻¹ * x * δ⁻¹ ∈ K := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := mem x hx
    simpa [mul_assoc] using conj_one_mem_of_mem_iwahori hs y (b.le hy)
  have hc : ∀ x ∈ b.K', δ⁻¹ * x * δ ∈ K'' := fun x hx => ⟨x, hx, by simp [MulAut.conj_apply]⟩
  obtain ⟨Θ₁, hΘ₁⟩ := D.θ_reg δ⁻¹ K'' sm'' hs.1 g1 g2 a' a
  let tδ := T.t δ b.K' K'' b.smK' sm'' hc
  have tq : ∀ (g1 g2 : UnitarySimilitudeGroupType B C) h h', g1 = g2 → T.t g1 b.K' K b.smK' hs.1 h = T.t g2 b.K' K b.smK' hs.1 h' := by
    rintro g1 g2 h h' rfl; rfl
  have c1 : tδ ≫ T.t 1 K'' K sm'' hs.1 g1 = T.t δ b.K' K b.smK' hs.1 (fun x hx => hK x (b.le hx)) := by
    rw [T.t_comp δ 1 b.K' K'' K b.smK' sm'' hs.1 hc g1 (by simpa using fun x hx => hK x (b.le hx))]
    exact tq _ _ _ _ (mul_one δ)
  have c2 : tδ ≫ T.t δ⁻¹ K'' K sm'' hs.1 g2 = T.t 1 b.K' K b.smK' hs.1 (fun x hx => conj_one_mem_of_mem_iwahori hs x (b.le hx)) := by
    rw [T.t_comp δ δ⁻¹ b.K' K'' K b.smK' sm'' hs.1 hc g2 (by simpa using fun x hx => conj_one_mem_of_mem_iwahori hs x (b.le hx))]
    exact tq _ _ _ _ (mul_inv_cancel δ)
  have hle : (T.t 1 b.K' K b.smK' hs.1 (fun x hx => conj_one_mem_of_mem_iwahori hs x (b.le hx)) ≫ M.j) ⁻¹ᵁ D.U a ⊓
      (T.t δ b.K' K b.smK' hs.1 (fun x hx => hK x (b.le hx)) ≫ M.j) ⁻¹ᵁ D.U a' ≤
      tδ ⁻¹ᵁ ((T.t 1 K'' K sm'' hs.1 g1 ≫ M.j) ⁻¹ᵁ D.U a' ⊓ (T.t δ⁻¹ K'' K sm'' hs.1 g2 ≫ M.j) ⁻¹ᵁ D.U a) := by
    intro z hz
    refine ⟨?_, ?_⟩
    · show z ∈ (tδ ≫ T.t 1 K'' K sm'' hs.1 g1 ≫ M.j) ⁻¹ᵁ D.U a'
      rw [← Category.assoc, c1]; exact hz.2
    · show z ∈ (tδ ≫ T.t δ⁻¹ K'' K sm'' hs.1 g2 ≫ M.j) ⁻¹ᵁ D.U a
      rw [← Category.assoc, c2]; exact hz.1
  refine ⟨NearbyCycles.rsF hle (tδ.app _ Θ₁), fun p h => ?_⟩
  have hx : (T.pt b.K' p).1 ≫ tδ = (T.pt K'' (T.act p δ)).1 := T.pt_t δ b.K' K'' b.smK' sm'' hc p
  have h2 : ⊤ ≤ (T.pt b.K' p).1 ⁻¹ᵁ (tδ ⁻¹ᵁ ((T.t 1 K'' K sm'' hs.1 g1 ≫ M.j) ⁻¹ᵁ D.U a' ⊓
      (T.t δ⁻¹ K'' K sm'' hs.1 g2 ≫ M.j) ⁻¹ᵁ D.U a)) := fun z hz => hle (h hz)
  have h3 : ⊤ ≤ (T.pt K'' (T.act p δ)).1 ⁻¹ᵁ ((T.t 1 K'' K sm'' hs.1 g1 ≫ M.j) ⁻¹ᵁ D.U a' ⊓
      (T.t δ⁻¹ K'' K sm'' hs.1 g2 ≫ M.j) ⁻¹ᵁ D.U a) := by rw [← hx]; exact h2
  rw [evalAtPoint_restrict _ hle h h2, evalAtPoint_app _ tδ _ Θ₁ h2 _ hx h3]
  exact hΘ₁ _ _
theorem exists_scalar_mul_theta_integral (D : TorsionValuationDeterminantData M) (hs : IsStandardIwahoriSetup E₀ T K KI ψ) (δ : UnitarySimilitudeGroupType B C) (hδ : IsIntegralLocalMatrix₂ (cw ψ δ⁻¹))
    (hK : ∀ a ∈ KI, δ⁻¹ * a * δ ∈ K) (a a' : D.A) :
    ∃ t : LocalizedIntegers w, t ≠ 0 ∧ ∀ (v' : Over k w) q, ⊤ ≤ ((Z.pt K v' q).1 ≫ Z.e.hom) ⁻¹ᵁ D.U a →
      ⊤ ≤ ((Z.pt K v' (T.act q δ)).1 ≫ Z.e.hom) ⁻¹ᵁ D.U a' →
      algebraMap k Qb (LocalizedIntegers.toK w t) * D.θ (T.act q δ) δ⁻¹ a' a ∈ (ClosureValuationRing.toQ v'.P).range := by
  exact exists_const_mul_theta_integral D hs δ hδ hK a a'
theorem θ_one (D : TorsionValuationDeterminantData M) (p : T.Pt) (a : D.A) (h : ⊤ ≤ ((T.pt K p).1 ≫ M.j) ⁻¹ᵁ D.U a) : D.θ p 1 a a = 1 := by
  have h' : ⊤ ≤ ((T.pt K (T.act p 1)).1 ≫ M.j) ⁻¹ᵁ D.U a := by rw [T.act_one]; exact h
  have e := D.θ_mul p 1 1 a a a h'
  rw [mul_one, T.act_one] at e
  have hne := D.θ_ne p 1 a a h h'
  have : D.θ p 1 a a * (D.θ p 1 a a - 1) = 0 := by rw [mul_sub, mul_one, ← e, sub_self]
  rcases mul_eq_zero.1 this with h0 | h0
  · exact absurd h0 hne
  · exact sub_eq_zero.1 h0
theorem zDv (D : TorsionValuationDeterminantData M) (hs : IsStandardIwahoriSetup E₀ T K KI ψ) (hic : IntCrit) (b : IwahoriBase Z KI v) (δ : UnitarySimilitudeGroupType B C)
    (hδ : IsIntegralLocalMatrix₂ (cw ψ δ⁻¹)) (hK : ∀ a ∈ KI, δ⁻¹ * a * δ ∈ K) (a a' : D.A) (S : Γ(Z.Z KI, frZ D hs Z δ hK a a'))
    (hS : ∀ p (h : ⊤ ≤ (spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ (Z.pt KI v p).1) ⁻¹ᵁ frZ D hs Z δ hK a a'),
        evQ (spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ (Z.pt KI v p).1) h S = D.θ p δ a a') :
    ∃ t : LocalizedIntegers w, t ≠ 0 ∧ S ∣ (Z.f KI).appLE ⊤ _ le_top ((Scheme.ΓSpecIso (.of (LocalizedIntegers w))).inv t) := by
  obtain ⟨t, ht0, hbd⟩ := exists_scalar_mul_theta_integral (Z := Z) D hs δ hδ hK a a'
  obtain ⟨Θ, hΘ⟩ := zInvReg D hs b δ hK a a'
  obtain ⟨R, hR⟩ := zFun D hs hic b δ hK a a' (fun q => algebraMap k Qb (LocalizedIntegers.toK w t) * D.θ (T.act q δ) δ⁻¹ a' a)
    ⟨(T.f b.K').appLE ⊤ _ le_top ((Scheme.ΓSpecIso (CommRingCat.of k)).inv (LocalizedIntegers.toK w t)) * Θ, fun p h => by
      rw [evalAtPoint_mul₂, evalAtPoint_const _ _ _ (T.pt b.K' p).2, hΘ]⟩
    (fun q x hx => by
      congr 1
      have := D.θ_K (T.act q δ) δ⁻¹ a' a (δ⁻¹ * x * δ) (hK x hx) x ((hs.2.2.1 x).1 hx).1
      rw [show (δ⁻¹ * x * δ)⁻¹ * δ⁻¹ * x = δ⁻¹ by group, ← T.act_mul,
        show δ * (δ⁻¹ * x * δ) = x * δ by group, T.act_mul] at this
      exact this)
    hbd
  refine ⟨t, ht0, R, ?_⟩
  apply section_ext_of_geometric_points hs Z v
  intro p hp
  have hq : (spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ (Z.pt KI v p).1) ≫ Z.f KI = spectrumMap₂ ((ClosureValuationRing.toQ v.P).comp v.toO) := by
    rw [Category.assoc, (Z.pt KI v p).2]
    simp only [spectrumMap₂, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rw [evalAtPoint_const _ _ _ hq, evalAtPoint_mul₂, hS, hR]
  have k1 : ⊤ ≤ ((T.pt K p).1 ≫ M.j) ⁻¹ᵁ D.U a := by
    rw [← T.act_one p, ← genericPoint_comp_translateMap hs Z v p 1 (conj_one_mem_of_mem_iwahori hs)]; exact comp_pre_top _ _ _ (fun y hy => (hp hy).1)
  have k2 : ⊤ ≤ ((T.pt K (T.act p δ)).1 ≫ M.j) ⁻¹ᵁ D.U a' := by
    rw [← genericPoint_comp_translateMap hs Z v p δ hK]; exact comp_pre_top _ _ _ (fun y hy => (hp hy).2)
  have e := D.θ_mul p δ δ⁻¹ a a' a k2
  rw [mul_inv_cancel, θ_one D p a k1] at e
  rw [RingHom.congr_fun (UnitaryCusps.NormalisationTower.LocalRingMapComposition.toQ_eq v) t, RingHom.comp_apply]
  rw [mul_left_comm, ← e, mul_one]
theorem zOne (D : TorsionValuationDeterminantData M) (hs : IsStandardIwahoriSetup E₀ T K KI ψ) (hic : IntCrit) (b : IwahoriBase Z KI v) (δ : UnitarySimilitudeGroupType B C)
    (hδ : IsIntegralLocalMatrix₂ (cw ψ δ⁻¹)) (hK : ∀ a ∈ KI, δ⁻¹ * a * δ ∈ K) (a a' : D.A) :
    ∃ S : Γ(Z.Z KI, frZ D hs Z δ hK a a'),
      (∃ t : LocalizedIntegers w, t ≠ 0 ∧ S ∣ (Z.f KI).appLE ⊤ _ le_top ((Scheme.ΓSpecIso (.of (LocalizedIntegers w))).inv t)) ∧
      ∀ p (h : ⊤ ≤ (spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ (Z.pt KI v p).1) ⁻¹ᵁ frZ D hs Z δ hK a a'),
        evQ (spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ (Z.pt KI v p).1) h S = D.θ p δ a a' := by
  obtain ⟨S, hS⟩ := zReg D hs hic b δ hδ hK a a'
  exact ⟨S, zDv D hs hic b δ hδ hK a a' S hS, hS⟩
theorem zGen (D : TorsionValuationDeterminantData M) (hs : IsStandardIwahoriSetup E₀ T K KI ψ) (hic : IntCrit) (b : IwahoriBase Z KI v) (δ : Fin (N - 1) → UnitarySimilitudeGroupType B C)
    (hδ : ∀ j, IsIntegralLocalMatrix₂ (cw ψ (δ j)⁻¹)) (hK : ∀ j, ∀ a ∈ KI, (δ j)⁻¹ * a * δ j ∈ K) :
    ∃ S : ∀ j a a', Γ(Z.Z KI, frZ D hs Z (δ j) (hK j) a a'),
      (∀ j a a' c c', Associated (NearbyCycles.rsF (inf_le_left : frZ D hs Z (δ j) (hK j) a a' ⊓ frZ D hs Z (δ j) (hK j) c c' ≤ _)
        (S j a a')) (NearbyCycles.rsF inf_le_right (S j c c'))) ∧
      (∀ j a a', ∃ t : LocalizedIntegers w, t ≠ 0 ∧
        S j a a' ∣ (Z.f KI).appLE ⊤ _ le_top ((Scheme.ΓSpecIso (.of (LocalizedIntegers w))).inv t)) ∧
      ∀ j a a' p (h : ⊤ ≤ (Z.pt KI v p).1 ⁻¹ᵁ frZ D hs Z (δ j) (hK j) a a'),
        ClosureValuationRing.toQ v.P ((Scheme.ΓSpecIso (.of (ClosureValuationRing v.P))).hom ((Z.pt KI v p).1.appLE _ ⊤ h (S j a a'))) =
          D.θ p (δ j) a a' := by
  choose S hdv hval using fun j a a' => zOne D hs hic b (δ j) (hδ j) (hK j) (v := v) a a'
  refine ⟨S, fun j a a' c c' => ?_, hdv, fun j a a' p h => ?_⟩
  · let m1 := mpZ hs Z 1 (conj_one_mem_of_mem_iwahori hs)
    let md := mpZ hs Z (δ j) (hK j)
    have l1 : frZ D hs Z (δ j) (hK j) a a' ⊓ frZ D hs Z (δ j) (hK j) c c' ≤ m1 ⁻¹ᵁ (D.U a ⊓ D.U c) :=
      fun x hx => ⟨hx.1.1, hx.2.1⟩
    have l2 : frZ D hs Z (δ j) (hK j) a a' ⊓ frZ D hs Z (δ j) (hK j) c c' ≤ md ⁻¹ᵁ (D.U a' ⊓ D.U c') :=
      fun x hx => ⟨hx.1.2, hx.2.2⟩
    let u1 := Units.map (m1.app _ ≫ (Z.Z KI).presheaf.map (homOfLE l1).op).hom.toMonoidHom (D.g a c)
    let u2 := Units.map (md.app _ ≫ (Z.Z KI).presheaf.map (homOfLE l2).op).hom.toMonoidHom (D.g a' c')
    have key : NearbyCycles.rsF (inf_le_right : frZ D hs Z (δ j) (hK j) a a' ⊓ frZ D hs Z (δ j) (hK j) c c' ≤ _) (S j c c') * u1.val =
        NearbyCycles.rsF (inf_le_left : frZ D hs Z (δ j) (hK j) a a' ⊓ frZ D hs Z (δ j) (hK j) c c' ≤ _) (S j a a') * u2.val := by
      apply section_ext_of_geometric_points hs Z v
      intro p hp
      have hx1 : (spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ (Z.pt KI v p).1) ≫ m1 = (T.pt K p).1 ≫ M.j := by
        rw [genericPoint_comp_translateMap, T.act_one]
      have hx2 := genericPoint_comp_translateMap hs Z v p (δ j) (hK j)
      have k1 : ⊤ ≤ ((T.pt K p).1 ≫ M.j) ⁻¹ᵁ (D.U a ⊓ D.U c) := by
        rw [← hx1]; exact comp_pre_top _ _ _ (fun y hy => l1 (hp hy))
      have k2 : ⊤ ≤ ((T.pt K (T.act p (δ j))).1 ≫ M.j) ⁻¹ᵁ (D.U a' ⊓ D.U c') := by
        rw [← hx2]; exact comp_pre_top _ _ _ (fun y hy => l2 (hp hy))
      have hpc : ⊤ ≤ (spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ (Z.pt KI v p).1) ⁻¹ᵁ frZ D hs Z (δ j) (hK j) c c' := fun y hy => (hp hy).2
      have hpa : ⊤ ≤ (spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ (Z.pt KI v p).1) ⁻¹ᵁ frZ D hs Z (δ j) (hK j) a a' := fun y hy => (hp hy).1
      rw [evalAtPoint_mul₂, evalAtPoint_mul₂, evalAtPoint_restrict _ _ hp hpc, evalAtPoint_restrict _ _ hp hpa, hval, hval]
      have e1 : evQ _ hp u1.val = evQ ((T.pt K p).1 ≫ M.j) k1 (D.g a c : Γ(M.X, _)) := by
        show evQ _ hp (NearbyCycles.rsF l1 (m1.app _ (D.g a c : Γ(M.X, _)))) = _
        rw [evalAtPoint_restrict _ _ hp (show ⊤ ≤ (spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ (Z.pt KI v p).1) ⁻¹ᵁ (m1 ⁻¹ᵁ (D.U a ⊓ D.U c)) from
          fun y hy => l1 (hp hy))]
        exact evalAtPoint_app _ m1 _ _ _ _ hx1 k1
      have e2 : evQ _ hp u2.val =
          evQ ((T.pt K (T.act p (δ j))).1 ≫ M.j) k2 (D.g a' c' : Γ(M.X, _)) := by
        show evQ _ hp (NearbyCycles.rsF l2 (md.app _ (D.g a' c' : Γ(M.X, _)))) = _
        rw [evalAtPoint_restrict _ _ hp (show ⊤ ≤ (spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ (Z.pt KI v p).1) ⁻¹ᵁ (md ⁻¹ᵁ (D.U a' ⊓ D.U c')) from
          fun y hy => l2 (hp hy))]
        exact evalAtPoint_app _ md _ _ _ _ hx2 k2
      rw [e1, e2]
      exact D.θ_chg p (δ j) a c a' c' k1 k2
    refine ⟨u2 * u1⁻¹, ?_⟩
    rw [Units.val_mul, ← mul_assoc, ← key, mul_assoc, Units.mul_inv, mul_one]
  · have h2 : ⊤ ≤ (spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ (Z.pt KI v p).1) ⁻¹ᵁ frZ D hs Z (δ j) (hK j) a a' :=
      comp_pre_top _ _ _ (fun x _ => h trivial)
    rw [toQ_ev v _ _ _ h h2, hval]
end IwahoriModel.IntegralBaseValuation
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open scoped Classical
noncomputable section
namespace IwahoriModel.IntegralBaseValuation
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry UnitarySimilitudeShimura DefiniteUnitaryGroup CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Matrix IwahoriModel.IwahoriLevelModel₂
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ} [∀ v : Over k w, EtaleCohomologyTheory.Trait (ClosureValuationRing v.P) Qb]
  {Z : ITower M} {KI : Subgroup (UnitarySimilitudeGroupType B C)} {v : Over k w}
theorem frmGen (D : TorsionValuationDeterminantData M) (hs : IsStandardIwahoriSetup E₀ T K KI ψ) (hic : IntCrit) (b : IwahoriBase Z KI v) (δ : Fin (N - 1) → UnitarySimilitudeGroupType B C)
    (hδ : ∀ j, IsIntegralLocalMatrix₂ (cw ψ (δ j)⁻¹)) (hK : ∀ j, ∀ a ∈ KI, (δ j)⁻¹ * a * δ j ∈ K) :
    ∃ G : ∀ j a a', Γ(b.X.M, frW D hs b (δ j) (hK j) a a'),
      (∃ S : ∀ j a a', Γ(Z.Z KI, frZ D hs Z (δ j) (hK j) a a'), (∀ j a a', G j a a' = b.e.app _ (S j a a')) ∧
        ∀ j a a', ∃ t : LocalizedIntegers w, t ≠ 0 ∧ S j a a' ∣ (Z.f KI).appLE ⊤ _ le_top ((Scheme.ΓSpecIso (.of (LocalizedIntegers w))).inv t)) ∧
      (∀ j a a' c c', Associated (NearbyCycles.rsF (inf_le_left : frW D hs b (δ j) (hK j) a a' ⊓ frW D hs b (δ j) (hK j) c c' ≤ _)
        (G j a a')) (NearbyCycles.rsF inf_le_right (G j c c'))) ∧
      (∀ j a a', ∃ t : ClosureValuationRing v.P, t ≠ 0 ∧ G j a a' ∣ b.X.cst _ t) ∧
      ∀ j a a' p (h : ⊤ ≤ (b.ptI p).1 ⁻¹ᵁ frW D hs b (δ j) (hK j) a a'),
        ClosureValuationRing.toQ v.P ((b.ptI p).ev h (G j a a')) = D.θ p (δ j) a a' := by
  obtain ⟨S, hass, hdv, hval⟩ := zGen D hs hic b δ hδ hK
  refine ⟨fun j a a' => b.e.app _ (S j a a'), ⟨S, fun _ _ _ => rfl, hdv⟩, fun j a a' c c' => ?_, fun j a a' => ?_, fun j a a' p h => ?_⟩
  · have e1 := restrict_app_eq_app_restrict b.e (inf_le_left : frZ D hs Z (δ j) (hK j) a a' ⊓ frZ D hs Z (δ j) (hK j) c c' ≤ _) (S j a a')
    have e2 := restrict_app_eq_app_restrict b.e (inf_le_right : frZ D hs Z (δ j) (hK j) a a' ⊓ frZ D hs Z (δ j) (hK j) c c' ≤ _) (S j c c')
    have := (hass j a a' c c').map (b.e.app (frZ D hs Z (δ j) (hK j) a a' ⊓ frZ D hs Z (δ j) (hK j) c c')).hom
    show Associated (NearbyCycles.rsF (b.e.preimage_mono inf_le_left) (b.e.app _ (S j a a')))
      (NearbyCycles.rsF (b.e.preimage_mono inf_le_right) (b.e.app _ (S j c c')))
    rw [e1, e2]; exact this
  · obtain ⟨t, ht, hd⟩ := hdv j a a'
    refine ⟨v.toO t, fun h0 => ht (toValuationRing_injective v (h0.trans (map_zero _).symm)), ?_⟩
    have := map_dvd (b.e.app (frZ D hs Z (δ j) (hK j) a a')).hom hd
    have e := app_constSection_pullback b.e b.X.f (Z.f KI) v.toO b.e_isPullback.w (frZ D hs Z (δ j) (hK j) a a') t
    erw [e] at this
    exact this
  · have hp : (b.ptI p).1 ≫ b.e = (Z.pt KI v p).1 := b.ptI_e p
    have h' : ⊤ ≤ (Z.pt KI v p).1 ⁻¹ᵁ frZ D hs Z (δ j) (hK j) a a' := by
      rw [← hp]; exact comp_pre_top _ _ _ h
    rw [← hval j a a' p h']
    simp only [NearbyCycles.IntegralModel₂.Pt.ev]
    congr 2
    exact appLE_app _ b.e _ _ h _ hp h'
theorem frmFam (D : TorsionValuationDeterminantData M) (hs : IsStandardIwahoriSetup E₀ T K KI ψ) (hic : IntCrit) (b : IwahoriBase Z KI v) (δ : Fin (N - 1) → UnitarySimilitudeGroupType B C)
    (hδ : ∀ j, IsIntegralLocalMatrix₂ (cw ψ (δ j)⁻¹)) (hK : ∀ j, ∀ a ∈ KI, (δ j)⁻¹ * a * δ j ∈ K) :
    ∃ G : ∀ j a a', Γ(b.X.M, frW D hs b (δ j) (hK j) a a'),
      (∃ S : ∀ j a a', Γ(Z.Z KI, frZ D hs Z (δ j) (hK j) a a'), (∀ j a a', G j a a' = b.e.app _ (S j a a')) ∧
        ∀ j a a', ∃ t : LocalizedIntegers w, t ≠ 0 ∧ S j a a' ∣ (Z.f KI).appLE ⊤ _ le_top ((Scheme.ΓSpecIso (.of (LocalizedIntegers w))).inv t)) ∧
      (∀ j a a' c c', Associated (NearbyCycles.rsF (inf_le_left : frW D hs b (δ j) (hK j) a a' ⊓ frW D hs b (δ j) (hK j) c c' ≤ _)
        (G j a a')) (NearbyCycles.rsF inf_le_right (G j c c'))) ∧
      (∀ j a a', ∃ t : ClosureValuationRing v.P, t ≠ 0 ∧ G j a a' ∣ b.X.cst _ t) ∧
      ∀ j a a' (y : b.X.Pt) p, b.ptI p = y → ∀ h : ⊤ ≤ y.1 ⁻¹ᵁ frW D hs b (δ j) (hK j) a a',
        D.ν v (ClosureValuationRing.toQ v.P (y.ev h (G j a a'))) = N * ∑ᶠ x ∈ kerS ψ (δ j), D.val v p x := by
  obtain ⟨G, hGS, hass, hdv, hval⟩ := frmGen D hs hic b δ hδ hK
  refine ⟨G, hGS, hass, hdv, fun j a a' y p hp h => ?_⟩
  subst hp
  rw [hval j a a' p h]
  have ha : ⊤ ≤ (M.red v p).1 ⁻¹ᵁ D.U a := by
    have := red_top hs b 1 (conj_one_mem_of_mem_iwahori hs) p (D.U a) (fun x hx => (h hx).1)
    rwa [T.act_one] at this
  exact D.θ_val v p (δ j) a a' (hδ j) ha (red_top hs b (δ j) (hK j) p (D.U a') (fun x hx => (h hx).2))
end IwahoriModel.IntegralBaseValuation
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open scoped Classical
noncomputable section
namespace IwahoriModel.IntegralBaseValuation
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry UnitarySimilitudeShimura DefiniteUnitaryGroup CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Matrix IwahoriModel.IwahoriLevelModel₂
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ} [∀ v : Over k w, EtaleCohomologyTheory.Trait (ClosureValuationRing v.P) Qb]
theorem top_le_of_closed {O : Type} [CommRing O] [IsLocalRing O] {X : SmallScheme₃} (y : Sp O ⟶ X) (U : X.Opens)
    (h : y.base (IsLocalRing.closedPoint O) ∈ U) : ⊤ ≤ y ⁻¹ᵁ U := by
  intro x _
  have hs : x ⤳ IsLocalRing.closedPoint O :=
    (PrimeSpectrum.le_iff_specializes x _).1 (IsLocalRing.le_maximalIdeal x.2.ne_top)
  exact hs.mem_open (y ⁻¹ᵁ U).2 h
def degreeDataValuation (D : TorsionValuationDeterminantData M) (v : Over k w) : NearbyCycles.TraitValuation (ClosureValuationRing v.P) :=
  normalizedValuationOf N v (D.ν v) (D.ν_mul v) (D.ν_int v) (D.ν_w v)
theorem restrict_app_eq_appLE_restrict {X Y : SmallScheme₃} (e : X ⟶ Y) {U V : Y.Opens} {W : X.Opens} (l : V ≤ U) (hW : W ≤ e ⁻¹ᵁ U)
    (h : W ≤ e ⁻¹ᵁ V) (s : Γ(Y, U)) : NearbyCycles.rsF hW (e.app U s) = e.appLE V W h (NearbyCycles.rsF l s) := by
  have h1 : NearbyCycles.rsF hW (e.app U s) = e.appLE U W hW s := by
    rw [Scheme.Hom.app_eq_appLE, NearbyCycles.rsF, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
  have h2 : e.appLE V W h (NearbyCycles.rsF l s) = e.appLE U W hW s := by
    rw [NearbyCycles.rsF, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE]
  rw [h1, h2]
theorem restrict_appLE {X Y : SmallScheme₃} (f : X ⟶ Y) {U : Y.Opens} {V V' : X.Opens} (e : V ≤ f ⁻¹ᵁ U) (l : V' ≤ V) (s : Γ(Y, U)) :
    NearbyCycles.rsF l (f.appLE U V e s) = f.appLE U V' (l.trans e) s := by
  rw [NearbyCycles.rsF, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
theorem frmEx {Z : ITower M} {KI : Subgroup (UnitarySimilitudeGroupType B C)} {v : Over k w} (D : TorsionValuationDeterminantData M)
    (hs : IsStandardIwahoriSetup E₀ T K KI ψ) (hic : IntCrit) (b : IwahoriBase Z KI v) (δ : Fin (N - 1) → UnitarySimilitudeGroupType B C)
    (hδ : ∀ j, IsIntegralLocalMatrix₂ (cw ψ (δ j)⁻¹)) (hK : ∀ j, ∀ a ∈ KI, (δ j)⁻¹ * a * δ j ∈ K) :
    ∃ (Ix : Type) (Uo : Ix → b.X.M.Opens) (F : ∀ i, Fin (N - 1) → Γ(b.X.M, Uo i)),
      (∀ i, IsAffineOpen (Uo i)) ∧ (∀ x, ∃ i, x ∈ Uo i) ∧
      (∀ i i' j, Associated (NearbyCycles.rsF (inf_le_left : Uo i ⊓ Uo i' ≤ _) (F i j)) (NearbyCycles.rsF inf_le_right (F i' j))) ∧
      (∀ i j, ∃ t : ClosureValuationRing v.P, t ≠ 0 ∧ F i j ∣ b.X.cst (Uo i) t) ∧
      (∀ i j (y : b.X.Pt) p, b.ptI p = y → ∀ h : ⊤ ≤ y.1 ⁻¹ᵁ Uo i,
        D.ν v (ClosureValuationRing.toQ v.P (y.ev h (F i j))) = N * ∑ᶠ x ∈ kerS ψ (δ j), D.val v p x) ∧
      ∀ i, ∃ (V : (Z.Z KI).Opens) (δ₀ : Fin (N - 1) → Γ(Z.Z KI, V)) (h : Uo i ≤ b.e ⁻¹ᵁ V),
        ∀ j, F i j = b.e.appLE V (Uo i) h (δ₀ j) ∧
          ∃ c : LocalizedIntegers w, c ≠ 0 ∧ δ₀ j ∣ (Z.f KI).appLE ⊤ V le_top ((Scheme.ΓSpecIso (.of (LocalizedIntegers w))).inv c) := by
  obtain ⟨G, ⟨S, hGS, hSd⟩, hass, hdv, hval⟩ := frmFam D hs hic b δ hδ hK
  let W := fun j a a' => frW D hs b (δ j) (hK j) a a'
  let Ix := Σ (a : D.A) (a' : Fin (N - 1) → D.A), {V : b.X.M.Opens // IsAffineOpen V ∧ ∀ j, V ≤ W j a (a' j)}
  refine ⟨Ix, fun i => i.2.2.1, fun i j => NearbyCycles.rsF (i.2.2.2.2 j) (G j i.1 (i.2.1 j)), fun i => i.2.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨a, ha⟩ := D.cov ((mpG hs b 1 (conj_one_mem_of_mem_iwahori hs)).base x)
    choose a' ha' using fun j => D.cov ((mpG hs b (δ j) (hK j)).base x)
    let O : b.X.M.Opens := ⟨⋂ j, (W j a (a' j) : Set b.X.M), isOpen_iInter_of_finite fun j => (W j a (a' j)).isOpen⟩
    have hx : x ∈ O := Set.mem_iInter.2 fun j => ⟨ha, ha' j⟩
    obtain ⟨V, hVa, hxV, hVO⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.1 b.X.M.isBasis_affineOpens) hx
    exact ⟨⟨a, a', V, hVa, fun j y hy => Set.mem_iInter.1 (hVO hy) j⟩, hxV⟩
  · intro i i' j
    have hle : i.2.2.1 ⊓ i'.2.2.1 ≤ W j i.1 (i.2.1 j) ⊓ W j i'.1 (i'.2.1 j) := inf_le_inf (i.2.2.2.2 j) (i'.2.2.2.2 j)
    have e1 : NearbyCycles.rsF (inf_le_left : i.2.2.1 ⊓ i'.2.2.1 ≤ _) (NearbyCycles.rsF (i.2.2.2.2 j) (G j i.1 (i.2.1 j))) =
        NearbyCycles.rsF hle (NearbyCycles.rsF inf_le_left (G j i.1 (i.2.1 j))) := by simp only [restrict_restrict_section]
    have e2 : NearbyCycles.rsF (inf_le_right : i.2.2.1 ⊓ i'.2.2.1 ≤ _) (NearbyCycles.rsF (i'.2.2.2.2 j) (G j i'.1 (i'.2.1 j))) =
        NearbyCycles.rsF hle (NearbyCycles.rsF inf_le_right (G j i'.1 (i'.2.1 j))) := by simp only [restrict_restrict_section]
    rw [e1, e2]
    exact (hass j _ _ _ _).map (b.X.M.presheaf.map (homOfLE hle).op).hom
  · intro i j
    obtain ⟨t, ht, hd⟩ := hdv j i.1 (i.2.1 j)
    refine ⟨t, ht, ?_⟩
    have := map_dvd (b.X.M.presheaf.map (homOfLE (i.2.2.2.2 j)).op).hom hd
    convert this using 1
    simp only [NearbyCycles.IntegralModel₂.cst]
    rw [← Scheme.Hom.appLE_map]
    rfl
  · intro i j y p hp h
    have hW : ⊤ ≤ y.1 ⁻¹ᵁ W j i.1 (i.2.1 j) := fun x hx => i.2.2.2.2 j (h hx)
    rw [← hval j i.1 (i.2.1 j) y p hp hW]
    congr 2
    simp only [NearbyCycles.IntegralModel₂.Pt.ev]
    congr 1
    rw [NearbyCycles.rsF, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE]
  · rintro ⟨a, a', V, hVa, hV⟩
    let VZ : (Z.Z KI).Opens := ⟨⋂ j, (frZ D hs Z (δ j) (hK j) a (a' j) : Set (Z.Z KI)),
      isOpen_iInter_of_finite fun j => (frZ D hs Z (δ j) (hK j) a (a' j)).isOpen⟩
    have l : ∀ j, VZ ≤ frZ D hs Z (δ j) (hK j) a (a' j) := fun j x hx => Set.mem_iInter.1 hx j
    refine ⟨VZ, fun j => NearbyCycles.rsF (l j) (S j a (a' j)), fun x hx => Set.mem_iInter.2 fun j => hV j hx, fun j => ?_⟩
    refine ⟨?_, ?_⟩
    · show NearbyCycles.rsF (hV j) (G j a (a' j)) = _
      rw [hGS]
      exact restrict_app_eq_appLE_restrict b.e (l j) (hV j) _ _
    · obtain ⟨c, hc, hd⟩ := hSd j a (a' j)
      refine ⟨c, hc, ?_⟩
      have := map_dvd ((Z.Z KI).presheaf.map (homOfLE (l j)).op).hom hd
      rw [← restrict_appLE]
      exact this
theorem exists_degree_eq_sum_valuation_kernel {Z : ITower M} {KI : Subgroup (UnitarySimilitudeGroupType B C)} {v : Over k w} (D : TorsionValuationDeterminantData M)
    (hs : IsStandardIwahoriSetup E₀ T K KI ψ) (hic : IntCrit) (b : IwahoriBase Z KI v) (δ : Fin (N - 1) → UnitarySimilitudeGroupType B C)
    (hδ : ∀ j, IsIntegralLocalMatrix₂ (cw ψ (δ j)⁻¹)) (hK : ∀ j, ∀ a ∈ KI, (δ j)⁻¹ * a * δ j ∈ K) :
    ∃ Δ : NearbyCycles.DegreeFunctions (degreeDataValuation D v) b.X (Fin (N - 1)),
      (∀ j p, Δ.deg j (b.ptI p) = ∑ᶠ x ∈ kerS ψ (δ j), D.val v p x) ∧ IsPulledBackFromIwahoriModel b Δ := by
  obtain ⟨Ix, Uo, F, isAffineOpen_coverInter, hcov, hass, hdv, hval, hZ⟩ := frmEx D hs hic b δ hδ hK
  have hpt : ∀ y : b.X.Pt, ∃ i, ⊤ ≤ y.1 ⁻¹ᵁ Uo i := fun y => by
    obtain ⟨i, hi⟩ := hcov (y.1.base (IsLocalRing.closedPoint _))
    exact ⟨i, top_le_of_closed y.1 (Uo i) hi⟩
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  let pre : b.X.Pt → T.Pt := fun y => Classical.choose (b.ptI_surj y)
  have hpre : ∀ y, b.ptI (pre y) = y := fun y => Classical.choose_spec (b.ptI_surj y)
  refine ⟨NearbyCycles.DegreeFunctions.mk Ix Uo isAffineOpen_coverInter hcov F hass hdv (fun j y => ∑ᶠ x ∈ kerS ψ (δ j), D.val v (pre y) x)
    (fun i j y h => ?_), fun j p => ?_, hZ⟩
  · show _ = D.ν v (ClosureValuationRing.toQ v.P (y.ev h (F i j))) / N
    rw [hval i j y (pre y) (hpre y) h, mul_div_cancel_left₀ _ hN]
  · show ∑ᶠ x ∈ kerS ψ (δ j), D.val v (pre (b.ptI p)) x = _
    obtain ⟨i, h⟩ := hpt (b.ptI p)
    have e1 := hval i j (b.ptI p) (pre (b.ptI p)) (hpre _) h
    have e2 := hval i j (b.ptI p) p rfl h
    exact mul_left_cancel₀ hN (e1.symm.trans e2)
end IwahoriModel.IntegralBaseValuation
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura DefiniteUnitaryGroup CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Matrix IwahoriModel.IntegralBaseValuation
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ} [∀ v : Over k w, EtaleCohomologyTheory.Trait (ClosureValuationRing v.P) Qb]
theorem degreeFunctionsExist_holds (Z : ITower M) (KI : Subgroup (UnitarySimilitudeGroupType B C)) (v : Over k w) (D : TorsionValuationDeterminantData M) : DegreeFunctionsExist Z KI v D := by
  intro hs hic b
  obtain ⟨π, hπ⟩ := exists_uniformiser_at_place k w
  have hd : ∀ j : Fin (N - 1), ∃ δ : UnitarySimilitudeGroupType B C, cw ψ δ = dgMat (algebraMap k (Ew k w) π) N (j.val + 1) ∧
      IsIntegralLocalMatrix₂ (cw ψ δ⁻¹) ∧ ∀ a ∈ KI, δ⁻¹ * a * δ ∈ K := fun j => exists_diag_element_conj_mem hs _ hπ _
  choose δ h1 h2 h3 using hd
  obtain ⟨Δ, hΔ, hZ⟩ := exists_degree_eq_sum_valuation_kernel D hs hic b δ h2 h3
  exact ⟨degreeDataValuation D v, Δ, fun j p => by rw [hΔ, kerS_eq_Hf ψ (δ j) _ _ hπ (h1 j)], hZ⟩
end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry EtaleCohomologyTheory NearbyCycles
noncomputable section
variable [Rank]
namespace IwahoriModel.DegreeCellExistence

theorem smoothOfRelativeDimension_iSup {X S : SmallScheme₂} (f : X ⟶ S) (n : ℕ) {ι : Type} (F : ι → X.Opens)
    (hF : ∀ i, SmoothOfRelativeDimension n ((F i).ι ≫ f)) : SmoothOfRelativeDimension n ((iSup F).ι ≫ f) := by
  let U : ι → (iSup F).toScheme.Opens := fun i => (iSup F).ι ⁻¹ᵁ F i
  have hU : iSup U = ⊤ := by
    ext x
    simp only [TopologicalSpace.Opens.iSup_def, SetLike.mem_coe, TopologicalSpace.Opens.coe_top, Set.mem_univ,
      iff_true]
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp x.2
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension n) := HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @SmoothOfRelativeDimension n) U hU fun i => ?_
  have hW : F i ≤ iSup F := le_iSup F i
  have hr : Set.range (((iSup F).ι ⁻¹ᵁ F i).ι ≫ (iSup F).ι) = Set.range (F i).ι := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι, Scheme.Opens.range_ι]
    exact Set.image_preimage_eq_of_subset (by rw [Scheme.Opens.range_ι]; exact hW)
  show SmoothOfRelativeDimension n (((iSup F).ι ⁻¹ᵁ F i).ι ≫ (iSup F).ι ≫ f)
  rw [← Category.assoc, ← IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hr, Category.assoc]
  have h2 : SmoothOfRelativeDimension (0 + n)
      ((IsOpenImmersion.isoOfRangeEq _ _ hr).hom ≫ (F i).ι ≫ f) := inferInstance
  simpa using h2

theorem smoothOfRelativeDimension_preimage {X Y S S' : SmallScheme₂} {e : X ⟶ Y} {f : X ⟶ S'} {g : Y ⟶ S} {h : S' ⟶ S} (hp : IsPullback e f g h)
    (n : ℕ) (W : Y.Opens) (hW : SmoothOfRelativeDimension n (W.ι ≫ g)) :
    SmoothOfRelativeDimension n ((e ⁻¹ᵁ W).ι ≫ f) := by
  have h1 : IsPullback (e ∣_ W) (e ⁻¹ᵁ W).ι W.ι e := isPullback_morphismRestrict e W
  have h2 : IsPullback (e ∣_ W) ((e ⁻¹ᵁ W).ι ≫ f) (W.ι ≫ g) h := h1.paste_vert hp
  have := smoothOfRelativeDimension_isStableUnderBaseChange (n := n)
  exact MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension n) h2 hW

variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem exists_smooth_open_red_mem (A : IntegralModel₂ O K) (n : ℕ) (P : A.Pt → Prop)
    (h : ∀ y : A.Pt, P y → ∃ W : A.M.Opens, SmoothOfRelativeDimension n (W.ι ≫ A.f) ∧ y.red.pt ∈ W) :
    ∃ V : A.M.Opens, SmoothOfRelativeDimension n (V.ι ≫ A.f) ∧ ∀ y : A.Pt, P y → y.red.pt ∈ V := by
  choose W hW hy using h
  refine ⟨⨆ y : {y : A.Pt // P y}, W y.1 y.2, smoothOfRelativeDimension_iSup A.f n _ fun y => hW y.1 y.2, fun y hP => ?_⟩
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨y, hP⟩, hy y hP⟩
end IwahoriModel.DegreeCellExistence
end
end
