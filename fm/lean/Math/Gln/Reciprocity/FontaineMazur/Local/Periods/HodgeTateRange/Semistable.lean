import Gln.Reciprocity.FontaineMazur.Local.Periods.HodgeTateRange.Action
import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.Weights

noncomputable section

open PeriodRingTheory Filter Topology Polynomial Matrix
open FontaineMazurTheory.DeRham.Kummer (action positive admissibleAlong mem_admissibleAlong)

namespace FontaineMazurTheory.Local.Periods.Range

section

variable {p : ℕ} [Fact p.Prime] {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Field K] [CharZero K] [Algebra O K] [IsFractionRing O K]
  [CharP (IsLocalRing.ResidueField O) p] [PerfectField (IsLocalRing.ResidueField O)] {B : Type} [CommRing B]
  [TopologicalSpace B] [IsTopologicalRing B] [IsDomain B] (P : Plus p O K B) {d : ℕ}

theorem exists_polynomial_periods {M : Matrix (Fin d) (Fin d) (DeRhamPeriodRingPlus₂ p (AlgClosureIntegers O K))} (split : ∃ h s E, P.IsEigen M h s E)
    (ext : ∀ (H : Subgroup (GalK K)) h, IsOpen (H : Set (GalK K)) →
      (∀ g ∈ H, ∀ ζ : CompletedAlgebraicClosure O K, ζ ^ p ^ 2 = 1 → g • ζ = ζ) → 0 < h → P.Ext (H ⊓ inertia O K) h)
    (ρ : GalK K →* Matrix (Fin d) (Fin d) ℚ_[p]) (hρ : Continuous ρ)
    (hM : ∀ g, (ρ g).map (qp p (AlgClosureIntegers O K)) * M.map (deRhamPlusAction p (AlgClosureIntegers O K) g) = M) :
    ∃ (A : Matrix (Fin d) (Fin d) B[X]) (c : Matrix (Fin d) (Fin d) (DeRhamPeriodRingPlus₂ p (AlgClosureIntegers O K))),
      A.map (P.j.comp constantCoeff) * c = M ∧ ∀ᶠ g in 𝓝 1, ((ρ g).map P.q).map C * A.map (P.act g) = A := by
  obtain ⟨h, s, E, hE⟩ := split
  obtain ⟨U, hU, hc, h1, hmul, htri, hφ, hW⟩ := P.exists_cocycle ρ.toHomUnits
    (Units.continuous_iff.2 ⟨hρ, hρ.comp continuous_inv⟩) hM hE
  obtain ⟨bc, b1, bmul, bφ, bW⟩ := P.blocks_cocycle hc h1 hmul htri hφ hW
  obtain ⟨H₁, hH₁, hI₁⟩ := P.sen hE.pos bc b1 bmul bφ bW
  obtain ⟨H₂, hH₂, hμ⟩ := exists_fix_roots p O K
  let H := H₁ ⊓ H₂
  have hH : IsOpen (H : Set (GalK K)) := hH₁.inter hH₂
  have hI := fun g (hg : g ∈ H ⊓ inertia O K) => hI₁ g ⟨hg.1.1, hg.2⟩
  obtain ⟨H', hle, hH', V, hV, hUV⟩ := P.unram hE.pos bc b1 bmul bφ hH hI
  let _ : Algebra ℚ B := (P.q.comp (algebraMap ℚ ℚ_[p])).toAlgebra
  obtain ⟨Y, hY, hUY⟩ := P.devissage _ h (Fact.out : p.Prime).ne_zero hE.pos
    (ext H h hH (fun g hg => hμ g hg.2) hE.pos) s U hc hmul htri hφ hI hW
  obtain ⟨W, -, eq⟩ := hE.lattice 0 hE.pos
  have unit : IsUnit (Y * V.map C).det := by
    rw [Matrix.det_mul]
    exact hY.mul (by simpa [RingHom.map_det] using hV.map C)
  refine ⟨E.map C * (Y * V.map C), (Y * V.map C)⁻¹.map (P.j.comp constantCoeff) * W, ?_, ?_⟩
  · rw [← mul_assoc, ← Matrix.map_mul, mul_nonsing_inv_cancel_right _ _ unit, ← eq]
    congr 1
    exact Matrix.ext fun _ _ => by simp
  filter_upwards [hH'.mem_nhds H'.one_mem] with g hg
  have hn : ∀ x ∈ H ⊓ inertia O K, g⁻¹ * x * g ∈ H ⊓ inertia O K := fun x hx =>
    ⟨H.mul_mem (H.mul_mem (H.inv_mem (hle hg)) hx.1) (hle hg),
      (inferInstance : (inertia O K).Normal).conj_mem' x hx.2 g⟩
  have hC (V : Matrix (Fin d) (Fin d) B) : (V.map C).map (P.act g) = (V.map (P.a g)).map C :=
    Matrix.ext fun _ _ => by simp [Per.act]
  rw [Matrix.map_mul, hC, ← mul_assoc, ← Matrix.map_mul, ← ρ.coe_toHomUnits, hU, Matrix.map_mul, Matrix.map_mul, hC,
    mul_assoc, ← mul_assoc _ (Y.map _), hUY g hn, mul_assoc, ← Matrix.map_mul, hUV g hg]

end

section

variable {k B G : Type} [Field k] [Field B] [Algebra k B] [Group G] (α : G →* B ≃ₐ[k] B)

theorem exists_matrix_of_stable {T : Submodule k (G → k)} (right : ∀ f ∈ T, ∀ γ, (fun g => f (g * γ)) ∈ T)
    (inv : ∀ f ∈ T, (fun g => f g⁻¹) ∈ T) (H : Subgroup G) [H.FiniteIndex] (U₀ : Submodule k B)
    [FiniteDimensional k U₀] (stable : ∀ g ∈ H, ∀ x ∈ U₀, α g x ∈ U₀)
    (coeff : ∀ x ∈ U₀, ∀ φ : B →ₗ[k] k, (H : Set G).indicator (fun g => φ (α g⁻¹ x)) ∈ T) :
    ∃ (m : ℕ) (R : G →* Matrix (Fin m) (Fin m) k) (u : Fin m → B) (p : B →ₗ[k] Fin m → k),
      (∀ a b, (R · a b) ∈ T) ∧ (∀ g a, ∑ b, R g a b • α g (u b) = u a) ∧
      ∀ x ∈ U₀, ∑ a, p x a • u a = x ∧ ∀ g, p (α g x) ᵥ* R g = p x := by
  classical
  let _ := Fintype.ofFinite (G ⧸ H)
  have mul g h x : α g (α h x) = α (g * h) x := by simp
  let U := ⨆ q : G ⧸ H, U₀.map (α q.out).toLinearMap
  have mem g {x} (hx : x ∈ U₀) : α g x ∈ U := by
    obtain ⟨h, eq⟩ := QuotientGroup.mk_out_eq_mul H g
    exact Submodule.mem_iSup_of_mem (g : G ⧸ H) ⟨_, stable _ h⁻¹.2 x hx, by simp [eq]⟩
  have st g : U ≤ U.comap (α g).toLinearMap := iSup_le fun q => Submodule.map_le_iff_le_comap.2 fun x hx => by
    simpa using mem (g * q.out) hx
  have co (φ : B →ₗ[k] k) : U ≤ T.comap (.pi fun g => φ ∘ₗ (α g⁻¹).toLinearMap) :=
    iSup_le fun q => Submodule.map_le_iff_le_comap.2 fun x hx => by
      have : (fun g => φ (α g⁻¹ x)) ∈ T := by
        convert T.sum_mem (t := .univ) fun (q : G ⧸ H) _ => right _ (coeff x hx (φ ∘ₗ (α q.out).toLinearMap)) q.out with g
        have (q : G ⧸ H) : g * q.out ∈ H ↔ ((g⁻¹ : G) : G ⧸ H) = q := by
          conv_rhs => rw [← q.out_eq', QuotientGroup.eq, inv_inv]
        simp [Set.indicator_apply, this, mul, -map_mul, -map_inv]
      change (fun g => φ (α g⁻¹ (α q.out x))) ∈ T
      simpa only [inv_inv, mul] using inv _ (right _ (inv _ this) q.out)
  let b := Module.finBasis k U
  obtain ⟨p, hp⟩ := LinearMap.exists_extend b.equivFun.toLinearMap
  replace hp (x : U) : p x = b.equivFun x := LinearMap.congr_fun hp x
  have sum {x} (hx : x ∈ U) : ∑ a, p x a • (b a : B) = x := by
    simpa only [hp ⟨x, hx⟩, Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val (b.sum_equivFun ⟨x, hx⟩)
  let R g := Matrix.of fun a => p (α g⁻¹ (b a))
  have key g {x} (hx : x ∈ U) : p x ᵥ* R g = p (α g⁻¹ x) := by
    conv_rhs => rw [← sum hx]
    ext c
    simp [R, vecMul, dotProduct]
  refine ⟨_, ⟨⟨R, ?_⟩, fun g h => funext fun a => ?_⟩, (b ·), p, fun a c => co (LinearMap.proj c ∘ₗ p) (b a).2,
    fun g a => ?_, fun x hx => ⟨sum (by simpa using mem 1 hx), fun g => (key g (mem g hx)).trans (by simp)⟩⟩
  · ext a c; simp [R, hp, Matrix.one_apply, Finsupp.single_apply, -map_inv]
  · exact ((key h (st g⁻¹ (b a).2)).trans (congrArg p (by simp))).symm
  · simpa [R] using congrArg (α g) (sum (st g⁻¹ (b a).2))

theorem exists_combination (fixed : ∀ b : B, (∀ g, α g b = b) → ∃ c, algebraMap k B c = b) {m : ℕ}
    {R : G → Matrix (Fin m) (Fin m) k} {M : Matrix (Fin m) (Fin m) B} (det : M.det ≠ 0)
    (hM : ∀ g, (R g).map (algebraMap k B) * M.map (α g) = M) {u : Fin m → B}
    (hu : ∀ g a, ∑ b, R g a b • α g (u b) = u a) : ∃ c : Fin m → k, ∀ a, u a = ∑ j, M a j * algebraMap k B (c j) := by
  have unit := (isUnit_iff_isUnit_det M).2 det.isUnit
  obtain ⟨v, rfl⟩ := mulVec_surjective_iff_isUnit.2 unit u
  have inv g : (fun j => α g (v j)) = v := mulVec_injective_of_isUnit unit <| funext fun a => by
    conv_lhs => rw [← hM g, ← mulVec_mulVec]
    rw [← hu g a]
    simp [mulVec, dotProduct, Algebra.smul_def]
  choose c hc using fun j => fixed (v j) fun g => congrFun (inv g) j
  exact ⟨c, fun a => by simp only [hc]; rfl⟩

end

variable {ℓ : ℕ} [Fact ℓ.Prime]

local notation "𝔻" => DeRhamPeriodRingPlus₂ ℓ (PadicAlgClosureIntegers₄ ℓ)

variable (ℓ) in
def deRhamFunctions : Submodule ℚ_[ℓ] (GalK ℚ_[ℓ] → ℚ_[ℓ]) :=
  continuousSubmodule _ ℚ_[ℓ] ℚ_[ℓ] ⊓ (admissibleAlong (action ℓ) ⊤ (MonoidHom.id _)).toSubmodule

theorem mem_deRhamFunctions {f : GalK ℚ_[ℓ] → ℚ_[ℓ]} : f ∈ deRhamFunctions ℓ ↔
    Continuous f ∧ (fun g => algebraMap _ (DeRhamPeriods ℓ) (f g)) ∈ DeRham.Kummer.admissible (action ℓ) ⊤ :=
  and_congr Iff.rfl (mem_admissibleAlong (α := action ℓ) (i := MonoidHom.id _))

theorem inv_mem_deRhamFunctions (f) (h : f ∈ deRhamFunctions ℓ) : (fun g => f g⁻¹) ∈ deRhamFunctions ℓ := by
  rw [mem_deRhamFunctions] at h ⊢
  exact ⟨h.1.comp continuous_inv, by simpa only [AlgEquiv.commutes] using DeRham.Kummer.inv_mem_admissible h.2⟩

theorem right_mem_deRhamFunctions (f) (h : f ∈ deRhamFunctions ℓ) (γ) : (fun g => f (g * γ)) ∈ deRhamFunctions ℓ := by
  rw [mem_deRhamFunctions] at h ⊢
  exact ⟨h.1.comp (by fun_prop), by simpa only [AlgEquiv.commutes] using DeRham.Kummer.translate_mem_admissible h.2 γ⟩

theorem toDeRhamPeriods_padic_eq_algebraMap (c : ℚ_[ℓ]) : toB ℓ (PadicAlgClosureIntegers₄ ℓ) (qp ℓ (PadicAlgClosureIntegers₄ ℓ) c) = algebraMap _ (DeRhamPeriods ℓ) c := rfl

variable (ℓ) in
def toDeRham : (Bmax ℓ)[X] →ₐ[ℚ_[ℓ]] DeRhamPeriods ℓ where
  toRingHom := (toB ℓ (PadicAlgClosureIntegers₄ ℓ)).comp ((jB ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ)).comp constantCoeff)
  commutes' c := congrArg (toB ℓ (PadicAlgClosureIntegers₄ ℓ)) ((congrArg (jB ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ)) coeff_C_zero).trans (jB_algebraMap_eq_qp c))

theorem toDeRham_apply (f : (Bmax ℓ)[X]) : toDeRham ℓ f = toB ℓ (PadicAlgClosureIntegers₄ ℓ) (jB ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ) (f.coeff 0)) := rfl

theorem toB_mem (x : 𝔻) : toB ℓ (PadicAlgClosureIntegers₄ ℓ) x ∈ positive ℓ := ⟨x, rfl⟩

variable (ℓ) in
def deRhamFontainePeriod : DeRhamPeriods ℓ := toB ℓ (PadicAlgClosureIntegers₄ ℓ) (jB ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ) (twoPiI ℓ))

theorem toDeRham_twoPiI (n : ℕ) : toDeRham ℓ (C (twoPiI ℓ ^ n)) = deRhamFontainePeriod ℓ ^ n := by
  rw [toDeRham_apply, coeff_C_zero, RingHom.map_pow, RingHom.map_pow, deRhamFontainePeriod]

theorem toB_injective : Function.Injective (toB ℓ (PadicAlgClosureIntegers₄ ℓ)) := IsFractionRing.injective 𝔻 (DeRhamPeriods ℓ)

theorem irreducible_twoPiI : Irreducible (jB ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ) (twoPiI ℓ)) := irreducible_of_fil (fil_eq_span (ℓ := ℓ))

theorem deRhamFontainePeriod_ne_zero : deRhamFontainePeriod ℓ ≠ 0 :=
  (map_ne_zero_iff _ (toB_injective (ℓ := ℓ))).2 (irreducible_twoPiI (ℓ := ℓ)).ne_zero

theorem smul_twoPiI_chi (g : GalK ℚ_[ℓ]) : g • twoPiI ℓ = chi g • twoPiI ℓ := by
  rw [smul_twoPiI, chi_apply, algebraMap_smul]

theorem action_deRhamFontainePeriod (g : GalK ℚ_[ℓ]) : action ℓ g (deRhamFontainePeriod ℓ) = algebraMap _ _ (chi g) * deRhamFontainePeriod ℓ := by
  rw [deRhamFontainePeriod, DeRham.Kummer.action_toB, ← toDeRham_smul₂, smul_twoPiI_chi, Algebra.smul_def, RingHom.map_mul,
    RingHom.map_mul, jB_algebraMap_eq_qp, toDeRhamPeriods_padic_eq_algebraMap]

set_option maxHeartbeats 800000 in
theorem exists_semistable {m : ℕ} (R : GalK ℚ_[ℓ] →* Matrix (Fin m) (Fin m) ℚ_[ℓ])
    (hR : ∀ a b, (R · a b) ∈ deRhamFunctions ℓ) {u : Fin m → DeRhamPeriods ℓ}
    (hu : ∀ g a, ∑ b, R g a b • action ℓ g (u b) = u a) :
    ∃ (N : ℕ) (A : Fin m → Fin m → (Bmax ℓ)[X]) (c : Fin m → DeRhamPeriods ℓ), (∀ j, c j ∈ positive ℓ) ∧
      (∀ a, deRhamFontainePeriod ℓ ^ N * u a = ∑ j, toDeRham ℓ (A a j) * c j) ∧
      ∀ᶠ g in 𝓝 1, ∀ a j, ∑ b, R g a b • polynomialGaloisAction g (A b j) = chi g ^ N • A a j := by
  simp only [mem_deRhamFunctions] at hR
  have fixed := DeRham.Kummer.exists_of_fixed_action (ℓ := ℓ)
  obtain ⟨M, -, det, hM⟩ := DeRham.Kummer.exists_periodMatrix (α := action ℓ) fixed R fun a b => (hR a b).2
  obtain ⟨v, hv⟩ := exists_combination (action ℓ) fixed det hM hu
  obtain ⟨N, hN⟩ := (eventually_all.2 fun a => eventually_all.2 fun b =>
    DeRham.Kummer.eventually_pow_mul_mem (irreducible_twoPiI (ℓ := ℓ)) (M a b)).exists
  obtain ⟨M', hM'⟩ : ∃ M' : Matrix (Fin m) (Fin m) 𝔻, ∀ a b, toB ℓ (PadicAlgClosureIntegers₄ ℓ) (M' a b) = deRhamFontainePeriod ℓ ^ N * M a b := by
    choose M' h using hN
    exact ⟨M', h⟩
  obtain ⟨R', cont, hR'⟩ : ∃ R' : GalK ℚ_[ℓ] →* Matrix (Fin m) (Fin m) ℚ_[ℓ], Continuous R' ∧
      ∀ g a b, R g a b = chi g ^ N * R' g a b :=
    ⟨⟨⟨fun g => chi g⁻¹ ^ N • R g, by simp⟩, fun g h => by simp [smul_smul, mul_pow]⟩,
      (((continuous_chi (ℓ := ℓ)).comp continuous_inv).pow N).smul (continuous_matrix fun a b => (hR a b).1),
      fun g a b => by simp [chi_ne_zero]⟩
  have det' : M'.det ≠ 0 := fun zero => by
    have := (toB ℓ (PadicAlgClosureIntegers₄ ℓ)).map_det M'
    rw [zero, RingHom.map_zero, show (toB ℓ (PadicAlgClosureIntegers₄ ℓ)).mapMatrix M' = deRhamFontainePeriod ℓ ^ N • M from Matrix.ext hM', det_smul] at this
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (deRhamFontainePeriod_ne_zero (ℓ := ℓ)))) det this.symm
  obtain ⟨A, c, eq, inv⟩ := exists_polynomial_periods (plus ℓ ℤ_[ℓ] ℚ_[ℓ]) (plus_split ℓ ℤ_[ℓ] ℚ_[ℓ] m M' det')
    plus_ext R' cont fun g => Matrix.ext fun a b => toB_injective (ℓ := ℓ) <| by
      rw [hM', ← congrFun₂ (hM g) a b, Matrix.mul_apply, Matrix.mul_apply, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.map_apply]
      rw [RingHom.map_mul, ← DeRham.Kummer.action_toB, hM', map_mul, map_pow, action_deRhamFontainePeriod, toDeRhamPeriods_padic_eq_algebraMap, hR',
        RingHom.map_mul, RingHom.map_pow]
      ring
  refine ⟨N, A, fun j => ∑ b, toB ℓ (PadicAlgClosureIntegers₄ ℓ) (c j b) * algebraMap _ _ (v b),
    fun j => (positive ℓ).sum_mem fun b _ => (positive ℓ).mul_mem (toB_mem (c j b)) ((positive ℓ).algebraMap_mem _),
    fun a => ?_, inv.mono fun g h a j => ?_⟩
  · have e b : deRhamFontainePeriod ℓ ^ N * M a b = ∑ j, toDeRham ℓ (A a j) * toB ℓ (PadicAlgClosureIntegers₄ ℓ) (c j b) := by
      rw [← hM', ← eq, Matrix.mul_apply, map_sum]
      exact Finset.sum_congr rfl fun j _ => RingHom.map_mul ..
    simp only [hv, Finset.mul_sum, ← mul_assoc, e, Finset.sum_mul]
    exact Finset.sum_comm
  · rw [← congrFun₂ h a j, Matrix.mul_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hR', mul_smul, Algebra.smul_def (R' g a b)]
    rfl

end FontaineMazurTheory.Local.Periods.Range
