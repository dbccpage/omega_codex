import Gln.Reciprocity.FontaineMazur.Windows.Congruence
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.Liouville
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.Product
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.Embedding

open Filter Topology NumberField IsDedekindDomain Discrete CatZeroCone EuclideanCone ModP FiltrationCone
open Real (exp log)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Window

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {ι κ α β : Type} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {P : PrimeDepths Λ} {V : FieldDepths P F}

open LatticeBox Module FontaineMazurTheory.Primes

section Bundle
variable {E : Bundle Λ} [E.IsNeutral] {δ δ' : Λ} {x x' y y' z w n i : RealFiltration E.Sub} {r D B η : ℝ}

theorem excess_le (disjoint : δ ⊓ δ' = 0) (near : dist y z ≤ r) (hz : HtLE z D) (hn : HtLE n 0) (hi : HtLE i 0)
    (nw : 0 ≤ ⟪n, w⟫) (iw : 0 ≤ ⟪i, w⟫) (last : pairing δ' (y ∔ n ∔ i) w ≤ 0) {t : ℝ≥0} (ht : t ≤ 1)
    (hy : ‖y‖ ≤ B) (hw : ‖w‖ ≤ B) (short : ‖n‖ ≤ B) : t * (pairing δ n y - size δ * ⟪n, y⟫) ≤
      size δ * (t * B) ^ 2 / 2 + D - pairing δ' y w + 2 * r * B * (size δ + size δ') := by
  have hδ : 0 ≤ δ := disjoint ▸ inf_le_left
  have hδ' : 0 ≤ δ' := disjoint ▸ inf_le_right
  obtain ⟨t', sum⟩ := exists_add_of_le ht
  have h0 := (((hz.coneAdd_pairing₂ (hn.smul t) disjoint y w).coneAdd_pairing (hn.smul t') hδ' w).coneAdd_pairing hi hδ' w).nonneg
  simp only [coneAdd_smul_coneAdd_smul, ← sum, one_smul, pairing_smul_left hδ, pairing_smul_left hδ'] at h0
  have move {δ : Λ} (hδ : 0 ≤ δ) {u u' v : RealFiltration E.Sub} (hv : ‖v‖ ≤ B) (le : dist u u' ≤ r) :
      -(size δ * B * r) ≤ pairing δ u v - pairing δ u' v ∧ pairing δ u v - pairing δ u' v ≤ size δ * B * r := by
    have := size_nonneg hδ
    have := (EuclideanCone.norm_nonneg _).trans hv
    refine abs_le.1 ((abs_pairing_sub_le hδ ..).trans ?_)
    simp only [dist_self, mul_zero, add_zero]
    gcongr
  have h1 := defect_nonneg hδ (y ∔ t • n) y
  rw [defect, norm_coneAdd_sq, EuclideanCone.norm_smul, EuclideanCone.inner_smul_right, EuclideanCone.inner_comm] at h1
  have acute {u : RealFiltration E.Sub} (h : 0 ≤ ⟪u, w⟫) := (mul_nonneg (size_nonneg hδ') h).trans (inner_le_pairing hδ' u w)
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (EuclideanCone.norm_nonneg n) short 2) (mul_nonneg (size_nonneg hδ) (sq_nonneg (t : ℝ)))
  linarith [(move hδ hy near).2, (move hδ' hw near).2, (move hδ hy ((dist_coneAdd_right_le y z (t • n)).trans near)).1,
    (move hδ' hw ((dist_coneAdd_right_le _ _ i).trans ((dist_coneAdd_right_le y z n).trans near))).1, pairing_self hδ y, acute iw,
    mul_nonneg t.coe_nonneg (acute nw), mul_nonneg t'.coe_nonneg (acute nw)]

omit [E.IsNeutral] in
theorem norm_sq_le_pairing_coneAdd (hδ : 0 ≤ δ) (hη : 0 ≤ η) (same : CongruentMod δ y y')
    (le : pairing δ n y' ≤ size δ * ⟪n, y'⟫ + size δ * η ^ 2 / 2) (short : ‖y ∔ n‖ ≤ B) :
    size δ * ‖y ∔ n‖ ^ 2 ≤ pairing δ (y ∔ n) (y' ∔ n) + B * (size δ * η) := by
  have nonneg := mul_nonneg (size_nonneg hδ) hη
  have := le_pairing_coneAdd hδ le (y ∔ n)
  rw [← same, show size δ * (2 * (size δ * η ^ 2 / 2)) = (size δ * η) ^ 2 by ring, Real.sqrt_sq nonneg] at this
  rw [norm_coneAdd_sq_eq_inner_add_inner]
  linarith [inner_le_pairing hδ (y ∔ n) y, mul_le_mul_of_nonneg_right short nonneg]

end Bundle

theorem pairing_eq_zero_of_independent {Z : SampleSpace → α} {Z' : SampleSpace → β} (h : Independent Z Z') {δ : Λ} (hδ : 0 ≤ δ)
    {x y : RealFiltration G.Sub} [IsCentered x] [IsCentered y] (hx : DependsOnVar x Z) (hy : DependsOnVar y Z') : pairing δ x y = 0 := by
  obtain ⟨g, left, right⟩ := G.exists_smul_eq_inl_inr h
  rw [← (G.perm g).pairing_filt hδ, Ground.perm_filt, Ground.perm_filt, left x (Registers.onSites x) hx,
    right y (Registers.onSites y) hy, Tensor.pairing_inl_inr _ hδ, Registers.mean_eq_zero, zero_mul, mul_zero]

namespace ReceivesPaths

variable (W : ReceivesPaths X G V) {E : SampleSpace → α} {Z : SampleSpace → β} {ϱ : ℝ≥0}

theorem exists_centre (joint : Uniform (pair E Z)) (ϱ : ℝ≥0) : ∃ n : RealFiltration G.Sub, HtLE n 0 ∧ IsOpposite n (ϱ • info _ E) ∧
    (∀ w, IsCentered w → DependsOnVar w Z → 0 ≤ ⟪n, w⟫) ∧
    ∀ {a : κ → DigitProfile} {U T}, AlwaysFull X a U → a ≤ ϱ • 1 → U.FactorsThrough E → T.FactorsThrough Z →
      Splits n (ϱ • info _ E) (W.window a U) ∧ W.window a (U + T) ∔ n = W.window a U ∔ n := by
  obtain ⟨o, ho⟩ := joint.exists_isOppositeInfo (RealFiltration G.Sub)
  have indep := joint.independent
  have onE := (dependsOnVar_info (X := RealFiltration G.Sub) indep.left).nnreal_smul ϱ
  have onZ := (dependsOnVar_info (X := RealFiltration G.Sub) indep.right).nnreal_smul ϱ
  have opposite := ho.isOpposite_of_coneAdd_eq (ϱ := ϱ) (onE.pair_left Z) (onZ.pair_right E) (by rw [info_pair indep, smul_coneAdd])
  refine ⟨_, by simpa using ((W.htLE_info indep.right).smul ϱ).coneAdd ((W.htLE_opposite ho).smul ϱ), opposite.symm,
    fun w _ hw => ?_, fun {a U T} h le hU hT => ?_⟩
  · rw [← smul_coneAdd, EuclideanCone.inner_smul_left, EuclideanCone.inner_comm]
    exact mul_nonneg ϱ.2 (ho.inner_info_coneAdd_nonneg indep hw)
  have h' := h.add_of_independent (indep.mono hU hT)
  have := W.isCentered_window h
  have := W.isCentered_window h'
  have hx := (W.dependsOnVar_window h).mono hU
  have assoc {y : RealFiltration G.Sub} [IsCentered y] (hy : DependsOnVar y (pair E Z)) :=
    ((ho.splits hy).smul_pair ϱ).symm.coneAdd_assoc (ho.isOpposite.smul ϱ).symm ((ho.splits (onZ.pair_right E)).smul_pair ϱ).symm
  refine ⟨(((ho.splits (hx.pair_left Z)).smul_pair ϱ).of_inner_le opposite ?_).symm, ?_⟩
  · rw [indep.inner_eq_zero hx onZ, EuclideanCone.inner_smul_right, EuclideanCone.inner_smul_right,
      W.inner_window_info h joint.fst hU, W.inner_window_info h joint fun _ _ e => hU (congrArg Prod.fst e), add_zero]
  rw [← assoc (hx.pair_left Z), ← assoc ((W.dependsOnVar_window h').mono fun _ _ e =>
    congrArg₂ (· + ·) (hU (congrArg Prod.fst e)) (hT (congrArg Prod.snd e))), W.window_add_coneAdd_info h (indep.mono hU .rfl) hT le]

theorem removal {R : Type} [CommRing R] {C : SplittingHoms F R κ} {ω : Basis κ ℤ R} {𝔭 : HeightOneSpectrum (𝓞 F)}
    {φ : Frobenius κ 𝔭.point.p} (h : (Windows.frame X C ω 𝔭).IsFrobenius φ) {Q : ℕ} (hQ : Q.Prime) (good : Q ∉ ramified F)
    (lt : 𝔭.point.p < Q) (sep : ∀ 𝔮 : HeightOneSpectrum (𝓞 F), 𝔮.residueChar = Q → ∃ φ, (Windows.frame X C ω 𝔮).IsFrobenius φ)
    {Y : SampleSpace → R} (hE : Uniform E) (factors : Y.FactorsThrough E) {a γ : κ → DigitProfile} {lo s B r D η : ℝ} {j : ℕ}
    (pos : 0 < lo) (hs : 0 ≤ s) (inside : ∀ k, (γ k).IsSupportedIn 1 lo (𝔭.point.p * lo)) (le : a ≤ γ)
    (low : ∀ k, ∀ μ > 0, s * γ k 0 μ ≤ μ) (bounded : a ≤ ϱ • 1) (full : AlwaysFull X a (C.hom ∘ Y))
    (full' : AlwaysFull X (twist φ j a) (C.hom ∘ Y)) (hB : √(profileInner γ γ) ≤ B) (hB' : ϱ * √(entropy E) ≤ B)
    (height : ∀ Y', (∀ o, ∃ (e : κ → ZMod (𝔭.point.p ^ 2)) (e' : κ → ZMod Q), Y' o = boxRep ω e + boxRep ω e' + Q • Y o) →
      AlwaysFull X a (C.hom ∘ Y') → ∃ z, dist (W.window a (C.hom ∘ Y')) z ≤ r ∧ HtLE z D)
    {t : ℝ≥0} (t0 : 0 < t) (t1 : t ≤ 1) (hη : 0 ≤ η)
    (small : size (s • V 𝔭) * (t * B) ^ 2 / 2 + D - size (s • P Q) * profileInner a γ +
      2 * r * B * (size (s • V 𝔭) + size (s • P Q)) ≤ t * (size (s • V 𝔭) * η ^ 2 / 2)) :
    defect (s • V 𝔭) (W.window a (C.hom ∘ Y)) (W.window (twist φ j a) (C.hom ∘ Y)) +
      defect (s • V 𝔭) (W.window (twist φ j a) (C.hom ∘ Y)) (W.window a (C.hom ∘ Y)) ≤ 4 * B * η * size (s • V 𝔭) := by
  have : NeZero Q := ⟨hQ.ne_zero⟩
  have hδ := smul_nonneg hs (V.nonneg 𝔭)
  have hδ' := smul_nonneg hs (P.nonneg Q)
  have disjoint : s • V 𝔭 ⊓ s • P Q = 0 := by
    classical
    refine Depth.smul_inf_smul_eq_zero (le_antisymm ?_ (le_inf (V.nonneg 𝔭) (P.nonneg Q))) hs hs
    rw [← V.sum_primesAbove good]
    exact (Depth.inf_sum_eq_zero (V.nonneg 𝔭) fun 𝔮 mem => V.disjoint fun e => lt.ne (show 𝔭.residueChar = Q by simpa [e] using mem)).le
  obtain ⟨Z, hZ, fresh⟩ := hE.isLocal.exists_uniform_independent ((κ → ZMod (𝔭.point.p ^ 2)) × (κ → ZMod Q))
  have hZ' : Uniform (pair (Prod.fst ∘ Z) (Prod.snd ∘ Z)) := hZ
  obtain ⟨T, hT, modQ, modp, shape⟩ : ∃ T : SampleSpace → R, T.FactorsThrough Z ∧ UniformMod ω Q T (fun _ => ()) ∧
      UniformMod ω (𝔭.point.p ^ 2) (T + Q • Y) (fun _ => ()) ∧ ∀ o, (T + Q • Y) o = boxRep ω (Z o).1 + boxRep ω (Z o).2 + Q • Y o :=
    ⟨boxRep ω ∘ Prod.fst ∘ Z + boxRep ω ∘ Prod.snd ∘ Z, fun _ _ e => by simp [e],
      ((uniformMod_boxRep ω hZ'.snd hZ'.independent.symm).add_left fun _ _ e => congrArg (boxRep ω) e).unconditional,
      (((uniformMod_boxRep ω hZ'.fst (hZ'.independent_pair fresh)).add fun _ _ e => congrArg (boxRep ω ·.2) e).add
        fun _ _ e => congrArg (Q • ·) (factors (congrArg Prod.fst e))).unconditional, fun _ => rfl⟩
  have hY := hE.isLocal.of_factorsThrough factors
  have hU : (C.hom ∘ Y).FactorsThrough E := factors.comp_left _
  obtain ⟨n, hn, opposite, acute, centre⟩ := W.exists_centre (κ := κ) (uniform_pair_iff.2 ⟨hE, hZ, fresh.symm⟩) ϱ
  have hi : HtLE (ϱ • info (RealFiltration G.Sub) E) 0 := by simpa using (W.htLE_info hE.isLocal).smul ϱ
  have short : ‖n‖ ≤ B := by grw [← opposite.norm_eq, EuclideanCone.norm_smul, norm_info_le hE.isLocal, hB']
  have project {b} (full : AlwaysFull X b (C.hom ∘ Y)) (le : b ≤ ϱ • 1) : Splits n (ϱ • info _ E) (W.window b (C.hom ∘ Y)) ∧
      W.window b (C.hom ∘ (T + Q • Y)) ∔ n = W.window b (C.hom ∘ Y) ∔ n ∧ ⟪n, W.window b (C.hom ∘ (T + Q • Y))⟫ = -(ϱ * profileMass b) := by
    have := centre (full.smul_right (NeZero.ne (Q : 𝓞 F))) le (hU.comp_left ((Q : 𝓞 F) • ·)) (hT.comp_left C.hom)
    rw [W.window_smul_right full.isLocal (NeZero.ne _), show (Q : 𝓞 F) • (C.hom ∘ Y) + C.hom ∘ T = C.hom ∘ (T + Q • Y) by
      ext o k : 2; simp [add_comm]] at this
    refine ⟨this.1, this.2, ?_⟩
    have eq := congrArg (⟪n, ·⟫) this.2
    simp only [coneAdd_comm _ n, inner_self_coneAdd, add_right_inj] at eq
    rw [eq, EuclideanCone.inner_comm, this.1.symm.inner_eq_neg, EuclideanCone.inner_smul_right, W.inner_window_info full hE hU]
  obtain ⟨splits, eq, mass⟩ := project full bounded
  obtain ⟨splits', eq', mass'⟩ := project full' fun k => dilate_mono _ (bounded _)
  have twisted (b) : profileInner (twist φ j a) (twist φ j b) = profileInner a b :=
    (profileInner_dilate (fun _ => full.oneDigit _) ..).trans (Equiv.sum_comp (φ.c ^ j) fun k => logInner (a k) (b k))
  rw [← profileInner_one_right, show profileInner _ 1 = profileInner a 1 from twisted 1, profileInner_one_right, ← mass] at mass'
  have inside' (k) : (γ k).IsSupportedIn 1 lo (Q * lo) := (inside k).mono le_rfl le_rfl (by gcongr)
  have fullT : AlwaysFull X γ (C.hom ∘ T) := alwaysFull_hom C (n := 1) (ω := ω) (Z := fun _ => ()) hQ pos (by simp) inside' (by simpa using modQ)
  have fullY := alwaysFull_period (X := X) (C := C) pos inside (modp.mono (dvd_pow_self _ two_ne_zero) .rfl)
  have norm {b U} (h : AlwaysFull X (κ := κ) b U) (le : profileInner b b ≤ profileInner γ γ) : ‖W.window b U‖ ≤ B :=
    (Real.le_sqrt_of_sq_le ((W.norm_window_sq h).trans_le le)).trans hB
  have mono := profileInner_mono (fun k => (fullT.oneDigit k).isCompactlySupported) le le
  have same := W.congruentMod_twist (a := a) pos hs (fun k μ h => le_trans (by gcongr; exact le k 0 μ) (low k μ h)) h
    (fun k => (inside k).of_le (le k)) modp j
  have test : CongruentMod (s • P Q) (W.window γ (C.hom ∘ T)) (W.window γ (C.hom ∘ (T + Q • Y))) :=
    congruentMod_prime (V := V) hs good <| by
      rintro 𝔮 rfl
      exact W.congruentMod_add_smul pos hs low (sep 𝔮 rfl).choose_spec inside' modQ hY
  obtain ⟨z, near, hz⟩ := height _ (fun o => ⟨_, _, shape o⟩) (fullY.of_le le)
  have := W.isCentered_window full
  have := W.isCentered_window fullT
  have onZ := (W.dependsOnVar_window fullT).mono (hT.comp_left _)
  have excess := excess_le disjoint near hz hn hi (acute _ this onZ)
    (fresh.symm.inner_eq_zero ((dependsOnVar_info hE.isLocal).nnreal_smul ϱ) onZ).ge
    (by rw [eq, splits.coneAdd_coneAdd_eq_self opposite, pairing_eq_zero_of_independent fresh.symm hδ' ((W.dependsOnVar_window full).mono hU) onZ])
    t1 (norm (fullY.of_le le) mono) (norm fullT le_rfl) short
  grw [test _, ← inner_le_pairing hδ', W.inner_window fullY le le_rfl, small, mul_le_mul_iff_right₀ (NNReal.coe_pos.2 t0), sub_le_iff_le_add'] at excess
  have h1 := norm_sq_le_pairing_coneAdd hδ hη same.symm excess
    (eq' ▸ (norm_coneAdd_le ..).trans (add_le_add (norm full' ((twisted a).trans_le mono)) short))
  rw [same n, ← mass'] at excess
  have h2 := norm_sq_le_pairing_coneAdd hδ hη same excess (eq ▸ (norm_coneAdd_le ..).trans (add_le_add (norm full mono) short))
  rw [← defect_coneAdd_of_splits hδ opposite hn hi splits splits', ← defect_coneAdd_of_splits hδ opposite hn hi splits' splits,
    ← eq, ← eq', defect, defect]
  linarith

end ReceivesPaths

end FontaineMazurTheory.Window
