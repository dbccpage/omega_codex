import Gln.Reciprocity.FontaineMazur.Gaussian.Defs
import Gln.Reciprocity.FontaineMazur.Gaussian.DigitPointCongruences
import Gln.Reciprocity.FontaineMazur.Gaussian.Residue.Chain

noncomputable section

open Filter Topology NumberField Discrete CatZeroCone EuclideanCone ModP DigitProfile FiltrationCone
  LatticeBox HeightUpperBound FontaineMazurTheory.Weil
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Gaussian

open Function IsDedekindDomain
open scoped Matrix

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {ι κ Γ Δ : Type} [Fintype ι] [Fintype κ]
  {α : DigitProfile} {V : SampleSpace → κ → ℤ} {E : SampleSpace → Γ} {Z : SampleSpace → Δ} {o : X}

omit [NumberField F] [Fintype ι] in
theorem toLin_cast [DecidableEq κ] (T : (κ → ℤ) →+ ι → ℤ) (V : SampleSpace → κ → ℤ) :
    (T.toIntLinearMap.toMatrix'.map (Int.castRingHom (𝓞 F))).toLin' ∘ (fun o k => (V o k : 𝓞 F)) =
      fun o i => (T (V o) i : 𝓞 F) := by
  funext o i
  have := (Int.castRingHom (𝓞 F)).map_mulVec T.toIntLinearMap.toMatrix' (V o) i
  rw [LinearMap.toMatrix'_mulVec] at this
  exact this.symm

theorem digit_comp {T : (κ → ℤ) →+ κ → ℤ} (hT : Injective T) (hV : IsLocal V) :
    digit X α (T ∘ V) = digit X α V := by
  classical
  refine (congrArg _ (toLin_cast T V).symm).trans
    (X.digitPoint_linearMap (hV.comp fun v k => (v k : 𝓞 F)) ?_ fun _ _ _ => le_rfl)
  rw [LinearMap.det_toLin', ← RingHom.mapMatrix_apply, ← RingHom.map_det, eq_intCast, Int.cast_ne_zero]
  intro zero
  obtain ⟨v, ne, zero⟩ := Matrix.exists_mulVec_eq_zero_iff.2 zero
  exact ne (hT (by simpa using zero))

structure Enlarges (V W : SampleSpace → κ → ℤ) (o : X) : Prop where
  full : ∀ {α}, Full X α V → Full X α W
  opposite : IsOpposite (info X V) o
  centred : IsCentered o
  height : HeightLE o 0
  splits : ∀ α, Splits (info X V) o (digit X α V)
  eq : ∀ {α} {ϱ : ℝ≥0}, Full X α V → α ≤ ϱ • 1 → digit X α W ∔ ϱ • o = digit X α V ∔ ϱ • o

theorem dependsOnVar_digit_comp (f : Γ → κ → ℤ) : DependsOnVar (digit X α (f ∘ E)) E :=
  dependsOnVar_digitPoint.mono fun _ _ e => by simp only [comp_apply, e]

section

variable (joint : Uniform (pair E Z)) (ho : IsOppositeInfo (pair E Z) o)
include joint ho

theorem enlarges_add {f : Γ → κ → ℤ} (hf : Injective f) {T : (κ → ℤ) →+ κ → ℤ} (hT : Injective T)
    (ψ : Δ → κ → ℤ) : Enlarges (f ∘ E) (T ∘ f ∘ E + ψ ∘ Z) (info X Z ∔ o) := by
  have indep := joint.independent
  have onE := dependsOnVar_info (X := X) indep.left
  have onZ := dependsOnVar_info (X := X) indep.right
  have opposite := (ho.splits (onE.pair_left Z)).isOpposite_coneAdd ho.isOpposite
    (ho.splits (onZ.pair_right E)) (info_pair indep).symm
  have moved {α} (full : Full X α (f ∘ E)) : Full X α (T ∘ f ∘ E) :=
    full.of_digitPoint_eq (indep.left.comp fun x k => (T (f x) k : 𝓞 F)) (digit_comp hT (indep.left.comp f))
  refine ⟨fun full => ?_, by rwa [info_comp_of_injective hf], ?_,
    by simpa using (heightLE_info_zero Z).coneAdd ho.heightLE, fun α => ?_, fun {α ϱ} full le => ?_⟩
  · simp only [Full, Pi.add_apply, Int.cast_add]
    exact (moved full).add_of_independent
      (indep.comp (fun x k => (T (f x) k : 𝓞 F)) fun z k => (ψ z k : 𝓞 F))
  · obtain ⟨g, I, -, rfl⟩ := ho
    infer_instance
  · have hx := dependsOnVar_digit_comp (X := X) (α := α) (E := E) f
    rw [info_comp_of_injective hf]
    refine (ho.splits (hx.pair_left Z)).of_inner_le opposite ?_
    rw [indep.inner_eq_zero hx onZ, add_zero, info_pair indep, coneAdd_comm, inner_comm,
      indep.symm.inner_coneAdd_left onZ onE hx, inner_comm]
  · have assoc {x : X} [IsCentered x] (hx : DependsOnVar x (pair E Z)) :
        x ∔ ϱ • (info X Z ∔ o) = x ∔ ϱ • info X Z ∔ ϱ • o := by
      rw [smul_coneAdd, ((ho.splits hx).symm.smul_pair ϱ).coneAdd_assoc (ho.isOpposite.symm.smul ϱ)
        (((ho.splits (onZ.pair_right E)).symm.smul ϱ).smul_pair ϱ)]
    rw [assoc (x := digit X α (T ∘ f ∘ E + ψ ∘ Z)) (dependsOnVar_digit_comp (E := pair E Z) fun x => T (f x.1) + ψ x.2),
      assoc ((dependsOnVar_digit_comp f).pair_left Z), ← digit_comp hT (indep.left.comp f)]
    refine congrArg (· ∔ ϱ • o) ?_
    simp only [digit, Pi.add_apply, Int.cast_add]
    exact (moved full).digitPoint_add_coneAdd_info (V' := fun o k => (ψ (Z o) k : 𝓞 F))
      (indep.comp_left fun x k => (T (f x) k : 𝓞 F)) (fun _ _ e => by simp only [e]) fun _ => le

theorem pair_coneAdd_info_le {x : X} [IsCentered x] (hx : DependsOnVar x E) (s : ℝ≥0)
    (𝔭 : HeightOneSpectrum (𝓞 F)) : (limitLatticePairing 𝔭).pair (x ∔ (info X Z ∔ o)) (s • info X Z) ≤
      (limitLatticePairing 𝔭).pair (info X Z ∔ o) (s • info X Z) := by
  have indep := joint.independent
  have onE := dependsOnVar_info (X := X) indep.left
  have onZ := dependsOnVar_info (X := X) indep.right
  have ho' : IsOppositeInfo (pair Z E) o := ho.comp Prod.swap_injective
  have acute : 0 ≤ ⟪x ∔ (info X Z ∔ o), info X E ∔ o⟫ := by
    have h₁ := ho'.inner_info_coneAdd_nonneg indep.symm hx
    have h₂ := (ho.splits (onE.pair_left Z)).symm.inner_left_coneAdd ho.isOpposite.symm
      (ho.splits (onZ.pair_right E)).symm
    rw [← info_pair indep, ho.isOpposite.symm.inner_eq_neg_norm_sq, ← inner_self] at h₂
    rw [inner_comm] at h₁ ⊢
    linarith [inner_add_inner_le (info X E ∔ o) x (info X Z ∔ o), indep.inner_eq_zero onE onZ,
      le_inner_coneAdd_coneAdd (info X E) o (info X Z) o, inner_comm o (info X E)]
  rw [← localPairingAt_pair, ← localPairingAt_pair]
  refine le_trans (b := 0) ?_ ?_
  · grw [LocalPairing.pair_le_inner_red, ResiduePoint.red_smul, EuclideanCone.inner_smul_right]
    refine mul_nonpos_of_nonneg_of_nonpos s.2 ?_
    linarith [(𝔭.point.isOpposite_red_info ho' joint.swap).inner_add_inner_nonpos
      (𝔭.point.red (x ∔ (info X Z ∔ o))), acute.trans (𝔭.point.inner_le_inner_red ..)]
  · grw [← LocalPairing.inner_le_pairing, EuclideanCone.inner_smul_right, inner_comm]
    exact mul_nonneg s.2 (ho.inner_info_coneAdd_nonneg indep onZ)

end

theorem le_pair_residue (𝔭 : HeightOneSpectrum (𝓞 F)) {r n : ℕ} {t : ℝ} {t' s : ℝ≥0} (ht : 0 < t)
    (inside : α.IsSupportedIn r t t') (short : t' ≤ 𝔭.residueChar * t) (hr : r ≤ n) (hs : n * t' ≤ s)
    (hV : IsLocal V) (full : Full X α V) (R : (κ → ℤ) →+ ι → ℤ) {Z} (hZ : Uniform Z)
    (eq : cubeMod (𝔭.residueChar ^ n) ∘ R ∘ V = Z) : (n - r) * (Fintype.card ι * lebesgueWeight α) ≤
      (limitLatticePairing 𝔭).pair (digit X α V) (s • info X Z) := by
  classical
  subst eq
  have := residue_contact_vector (A := X) (Φ := ⟨.intCoordinates F ι, 𝔭.point, Pi.basisFun ℤ ι⟩) (V := R ∘ V)
    (isFrobenius_intCoordinates 𝔭.point) ht ⟨hV.comp R, hZ, hZ.isLocal.independent_unit⟩ inside short hr hs
    full _ (toLin_cast R V)
  rw [Finset.sum_const, nsmul_eq_mul] at this
  exact this.trans_eq (localPairingAt_pair ..)

variable (X) in
theorem exists_enlarges {A ℓ c k m : ℕ} (hA : 0 < A) (hℓ : 0 < ℓ) (e : ℕ) (hm : m = c * k)
    {E : SampleSpace → Fin m → ZMod A} (hE : Uniform E) : ∃ W, ∃ o J : X, Enlarges (leastResidue ∘ E) W o ∧
    (UniformMod (Pi.basisFun ℤ _) (ℓ ^ e * A) W ∧ ∀ o k, |(W o k : ℝ)| ≤ (ℓ ^ e * A : ℕ)) ∧
    ‖J‖ ^ 2 = m * e * Real.log ℓ ∧ ∀ 𝔭 : HeightOneSpectrum (𝓞 F), 𝔭.residueChar = ℓ →
      ∀ {α} {r : ℕ} {t : ℝ} {t' s : ℝ≥0}, Full X α (leastResidue ∘ E) → α ≤ 1 → 0 < t →
        α.IsSupportedIn r t t' → t' ≤ ℓ * t → r ≤ e * c → e * c * t' ≤ s →
        (e * c - r) * (k * lebesgueWeight α) ≤ (limitLatticePairing 𝔭).pair (digit X α W) (s • J) +
          (limitLatticePairing 𝔭).pair o (s • J) - (limitLatticePairing 𝔭).pair (digit X α W ∔ o) (s • J) := by
  have : NeZero A := ⟨hA.ne'⟩
  have : NeZero ℓ := ⟨hℓ.ne'⟩
  obtain ⟨T, R, ψ, hT, residue, small, bijective⟩ := exists_chains (κ := Fin m) (ι := Fin k)
    (Fintype.equivOfCardEq (by simp [hm, mul_comm])) A (pow_mul ℓ e c)
  obtain ⟨Z, hZ, fresh⟩ := hE.isLocal.exists_uniform_independent (Fin k → ZMod (ℓ ^ (e * c)))
  have joint := uniform_pair_iff.2 ⟨hE, hZ, fresh.symm⟩
  obtain ⟨o, ho⟩ := joint.exists_isOppositeInfo X
  have enlarges := enlarges_add joint ho leastResidue_injective hT ψ
  have loc := ((hE.isLocal.comp leastResidue).comp T).add (hZ.isLocal.comp ψ)
  refine ⟨_, _, info X Z, enlarges, ⟨⟨loc, joint.comp (.of_bijective bijective), (loc.comp _).independent_unit⟩,
    fun o k => mod_cast small (E o) (Z o) k⟩, ?_, ?_⟩
  · rw [hZ.norm_info_sq]
    simp [hm]
    ring
  rintro 𝔭 rfl α r t t' s full le ht inside short hr hs
  have contact := le_pair_residue 𝔭 (s := s) ht inside short hr (mod_cast hs) loc (enlarges.full full) R hZ
    (funext fun _ => residue ..)
  have eq := enlarges.eq (ϱ := 1) full (by simpa using le)
  rw [one_smul] at eq
  rw [Fintype.card_fin, Nat.cast_mul] at contact
  rw [eq]
  linarith [pair_coneAdd_info_le joint ho (dependsOnVar_digit_comp (α := α) leastResidue) s 𝔭]

end FontaineMazurTheory.Gaussian
