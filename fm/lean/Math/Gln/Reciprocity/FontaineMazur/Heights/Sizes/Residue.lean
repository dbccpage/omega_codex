import Gln.Reciprocity.FontaineMazur.Heights.DigitPointsBoxes
import Gln.Reciprocity.FontaineMazur.Heights.Absorption
import Gln.GaussianModel.AbcAndZeta.Zeta.FixedPrime.DigitExchange
import Gln.ForMathlib.LFunction.Artin.PrimeSums

open Finset Filter Topology NumberField Discrete CatZeroCone EuclideanCone ModP FiltrationCone
open scoped NNReal RealInnerProductSpace Matrix
noncomputable section
namespace FontaineMazurTheory.Heights

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {ι κ Γ Δ : Type} [Fintype ι]
  [Fintype κ] [Finite Γ] [Nonempty Γ] [Finite Δ] [Nonempty Δ]

open CenteredFamily LatticeBox IsDedekindDomain

theorem le_pairing_residue (Q : ResiduePoint (𝓞 F)) {y : X} [IsCentered y] (hy : IsFinitelySupported y)
    {a : κ → DigitProfile} {V : SampleSpace → κ → ℤ} {t : ℝ} {C : ℝ≥0} {r e : ℕ} (ht : 0 < t)
    (inside : ∀ k, (a k).IsSupportedIn r t C) (short : C ≤ Q.p * t) (hr : r ≤ e)
    (hV : UniformMod (Pi.basisFun ℤ κ) (Q.p ^ e) V)
    (absorbs : X.AbsorbsTranslation a (fun o k => V o k) (X.reduce y)) :
    (e - r) * ∑ k, lebesgueWeight (a k) ≤ (FiltrationCone.localPairing (X := X) Q).pair y
      ((e * C : ℝ≥0) • info X (coordMod (Pi.basisFun ℤ κ) (Q.p ^ e) ∘ V)) := by
  classical
  let φ : Frobenius κ Q.p := ⟨1, Q.prime.out.one_lt⟩
  let γ (_ : κ) := ModP.Profile.ramp C
  let R : ℝ≥0 := (e - r : ℕ)
  let o := φ.weightedDigits ht (.replicate r 0) γ
  let σ := φ.weightedDigits ht (.replicate r 0) (R • γ)
  have value {k j μ} (ne : a k j μ ≠ 0) : (o k j μ : ℝ) = μ := by
    obtain ⟨lt, lower, upper⟩ := inside k ne
    simp [o, γ, φ.weightedDigits_replicate_apply, ModP.Profile.ramp, lt, lower, upper,
      upper.trans short, (ht.trans lower).le]
  have window : HasWindowModulus Q.p (Q.p ^ (e * 1)) σ :=
    hasWindowModulus_of_isSupportedIn (hi := Q.p * t) Q.prime.out ht (by simp) fun k j μ ne => by
      rw [φ.weightedDigits_replicate_apply] at ne
      obtain ⟨lt, mem⟩ := (ite_ne_right_iff.1 ne).1
      exact ⟨lt.trans_le hr, mem⟩
  rw [mul_one] at window
  have full := window.hasFullNorm_intCast (X := X) hV
  have law := full.profileInner_le_inner absorbs fun k => ⟨r, t, ht, C, inside k⟩
  rw [← full.reduce_digitPoint, X.isConeEmbedding_reduce.map_inner, profileInner_comm,
    EuclideanCone.inner_comm] at law
  have cited := (isFrobenius_intCoordinates (A := X) (κ := κ) Q).pairing_digitPoint_le_pairing_info
    ht (γ := γ) (fun k μ lt => by simp [γ, ModP.Profile.ramp, (ht.trans lt).le]) hV (R := e - r) (r := r)
    (s := e * C) (by omega)
    (fun _ _ => (mul_le_mul' (Nat.cast_le.2 (e.sub_le r)) (min_le_right ..)).trans (by simp)) hy
  refine le_trans ?_ (law.trans (le_trans ?_ cited))
  · simp [σ, R, profileInner, DigitProfile.logInner_smul_right, Finset.mul_sum, hr,
      DigitProfile.logInner_eq_lebesgueWeight fun _ _ => value, o]
  · exact (FiltrationCone.localPairing (X := X) Q).inner_le_pairing _ _

theorem localPairing_le_add (𝔭 : HeightOneSpectrum (𝓞 F)) (y y' u : X) :
    (X.localPairingAt 𝔭).pair y u ≤ (X.localPairingAt 𝔭).pair y' u + dist y y' * ‖u‖ := by
  have := (X.localPairingAt 𝔭).sub_sub_le_sqrt y y' u 0
  rw [BusemannPairing.defect, BusemannPairing.zero_right, BusemannPairing.zero_right,
    BusemannPairing.zero_right, EuclideanCone.norm_zero] at this
  refine sub_le_iff_le_add'.1 (le_trans (by simp) (this.trans (mul_le_mul_of_nonneg_left ?_ dist_nonneg)))
  exact Real.sqrt_le_iff.2 ⟨EuclideanCone.norm_nonneg u, by linarith⟩

theorem add_pairing_le_penalisedHeight_for_cost {Λ Λ' W b c : ℝ} (h : 0 ≤ Λ) (h' : 0 < Λ') {y u : CenteredFamily X Γ}
    (free : ∀ D, Uniform D → HeightLE (u D) 0) {S : Finset (HeightOneSpectrum (𝓞 F))}
    (hW : ∑ 𝔭 ∈ S, 𝔭.normalizedLogNorm = W) (pos : 0 < W) (obtuse : ⟪y, u⟫ ≤ 0)
    (pairing : ∀ (M : ℕ) (D : SampleSpace → Fin M → Γ), Uniform D → ∀ 𝔭 ∈ S, M * c ≤
      (X.localPairingAt 𝔭).pair (CenteredFamily.pi (fun _ => y) D) (CenteredFamily.pi (fun _ => u) D))
    (le : ∀ t : ℝ≥0, b ≤ cost Λ (y ∔ t • u)) :
    b + W * c ≤ cost (Λ + Λ') y + W ^ 2 * ‖u‖ ^ 2 / Λ' := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨M, z, D, hM, H⟩ :=
    exists_proLApproximants (Λ := Λ + Λ') (by positivity) (fun _ : Unit => y) (half_pos hε)
  obtain ⟨height, good⟩ := H ()
  have hE := uniform_uniformVariable (Fin M → Γ)
  generalize uniformVariable (Fin M → Γ) = E at hE
  specialize pairing M E hE
  set Y := CenteredFamily.pi fun _ : Fin M => y
  set U := CenteredFamily.pi fun _ : Fin M => u
  set d := dist (z ()) Y with hd
  have freeU : HeightLE (U E) 0 := by
    rw [pi_apply _ hE]
    simpa using NearHeightLE.coneSum (s := univ) fun i _ => free (E · i) (hE.comp (isBalanced_eval i))
  obtain ⟨t, saved⟩ := (height E).exists_coneAdd_smul (c := M * c - d * ‖U‖) (ε := M * (ε / 2) / W) freeU le_rfl hW
    (fun 𝔭 mem => by
      have := localPairing_le_add 𝔭 (Y E) (z () E) (U E)
      rw [dist_apply, norm_apply, dist_comm] at this
      linarith [pairing 𝔭 mem]) (by positivity)
  rw [← nnreal_smul_apply, ← CenteredFamily.add_apply, CenteredFamily.inner_apply, mul_sub W,
    mul_div_cancel₀ _ pos.ne'] at saved
  have h₁ := cost_card_mul_penalisedHeight_le_of_heightLE (x := y ∔ t • u) h saved
  rw [pi_coneAdd, pi_smul, Fintype.card_fin] at h₁
  have h₂ := pow_le_pow_left₀ dist_nonneg (dist_coneAdd_right_le (z ()) Y (t • U)) 2
  have h₃ : ⟪z (), U⟫ ≤ d * ‖U‖ := (inner_le_inner_add_of_dist_le (dist_comm Y _).le U).trans
    (add_le_of_nonpos_left (inner_pi.trans_le (sum_nonpos fun _ _ => obtuse)))
  have h₄ : ‖U‖ ^ 2 = M * ‖u‖ ^ 2 := by simp [← EuclideanCone.inner_self, U, inner_pi]
  have h₅ : Λ' * d ^ 2 + M * (W ^ 2 * ‖u‖ ^ 2 / Λ') - 2 * W * (d * ‖U‖) = (Λ' * d - W * ‖U‖) ^ 2 / Λ' := by
    field_simp
    linear_combination -W ^ 2 * h₄
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 hM)
  rw [← hd] at h₂
  linarith [mul_le_mul_of_nonneg_left h₂ h, mul_le_mul_of_nonneg_left h₃ pos.le,
    mul_le_mul_of_nonneg_left (le t) M.cast_nonneg, div_nonneg (sq_nonneg (Λ' * d - W * ‖U‖)) h'.le]

theorem cost_penalisedHeight_add_residue {p E r : ℕ} [hp : Fact p.Prime] (unramified : ¬(p : ℤ) ∣ discr F) {t Λ Λ' : ℝ} {C : ℝ≥0}
    (ht : 0 < t) (short : C ≤ p * t) (hr : r ≤ E) (h : 0 ≤ Λ) (h' : 0 < Λ') {α : κ → DigitProfile}
    {a : ι → DigitProfile} (inside : ∀ i, (a i).IsSupportedIn r t C) {φ : Δ → κ → ℤ} (full : Full X α φ)
    (R : Matrix ι κ ℤ) (graded : ∀ i k, R i k ≠ 0 → a i ≤ α k) (ψ : (ι → ZMod (p ^ E)) → κ → ℤ)
    (residue : ∀ d z i, ((R *ᵥ (φ d + ψ z)) i : ZMod (p ^ E)) = z i) :
    cost Λ (zeta X α φ) + Real.log p * ((E - r) * ∑ i, lebesgueWeight (a i)) ≤
      cost (Λ + Λ') (zeta X α fun x : Δ × (ι → ZMod (p ^ E)) => φ x.1 + ψ x.2) +
        (E * Real.log p) ^ 3 * C ^ 2 * Fintype.card ι / Λ' := by
  classical
  refine (add_pairing_le_penalisedHeight_for_cost h h' (y := zeta X α fun x : Δ × (ι → ZMod (p ^ E)) => φ x.1 + ψ x.2)
    (heightLE_smul_comap_one isBalanced_snd (E * C)) (sum_normalizedLogNorm_eq_log hp.out unramified)
    (Real.log_pos (mod_cast hp.out.one_lt)) ?_ (fun M D hD 𝔭 mem => ?_) fun s => ?_).trans_eq ?_
  · obtain ⟨D, Z, hP⟩ := exists_uniform_pair Δ (ι → ZMod (p ^ E))
    rw [EuclideanCone.inner_comm, ← CenteredFamily.inner_apply _ _ (pair D Z), zeta_apply _ _ hP,
      ← comap_smul, comap_apply _ _ _ hP]
    simp only [Pi.add_apply, Int.cast_add]
    exact (full D hP.fst).inner_digitPoint_add_nonpos (V' := fun o k => (ψ (Z o) k : 𝓞 F))
      (hP.independent.comp_left fun d k => (φ d k : 𝓞 F)) (fun o o' e => by simp only [e])
      (CenteredFamily.dependsOnVar _ hP.snd)
  · obtain rfl : 𝔭.point.p = p := mem_singleton.1 (mem_primesAbove.1 mem)
    obtain ⟨all, eq⟩ := Full.pi fun _ : Fin M => full.add_fresh ψ
    let V (d : Fin M → Δ × (ι → ZMod (𝔭.point.p ^ E))) (s : Fin M × ι) := (R *ᵥ (φ (d s.1).1 + ψ (d s.1).2)) s.2
    have absorbs : Absorbs (a ·.2) V
        (.pi fun _ => zeta X α fun x : Δ × (ι → ZMod (𝔭.point.p ^ E)) => φ x.1 + ψ x.2) := by
      rw [← eq]
      convert all.absorbs.mulVec (β := fun s : Fin M × ι => a s.2)
        (.of fun s k => if s.1 = k.1 then R s.2 k.2 else 0)
        (fun s k ne => graded _ _ (ite_ne_right_iff.1 ne).2) using 1
      funext d s
      simp [V, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    have snd := IsBalanced.piMap fun _ : Fin M => isBalanced_snd (α := Δ) (β := ι → ZMod (𝔭.point.p ^ E))
    have balanced : IsBalanced fun d s => (V d s : ZMod (𝔭.point.p ^ E)) := by
      simp only [V, residue]
      exact (IsBalanced.of_bijective (Equiv.curry ..).symm.bijective).comp snd
    refine le_trans (le_of_eq ?_) ((le_pairing_residue 𝔭.point (isFinitelySupported _ hD) ht
      (fun s : Fin M × ι => inside s.2) short hr (uniformMod_of_isBalanced balanced hD)
      (absorbs D hD)).trans_eq (congrArg _ ?_))
    · simp [Fintype.sum_prod_type, mul_left_comm]
    rw [pi_smul, nnreal_smul_apply, pi_apply _ hD]
    refine congrArg _ (.trans (info_congr ?_ ?_)
      ((info_tuple (Z := fun i o => (D o i).2) (hD.comp snd)).trans (coneSum_congr fun i _ => ?_)))
    · intro o o'; simp [coordMod, V, residue, funext_iff]
    · intro o o'; simp [coordMod, V, residue, funext_iff]
    have hi : Uniform (D · i) := hD.comp (isBalanced_eval i)
    rw [comap_apply _ _ _ hi, CenteredFamily.one_apply (hi.comp isBalanced_snd)]
    rfl
  · rw [smul_smul]
    exact full.cost_penalisedHeight_le_add_independent h ψ _
  · rw [EuclideanCone.norm_smul, norm_comap, mul_pow _ _ 2, norm_one_sq]
    simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow, NNReal.coe_mul, NNReal.coe_natCast]
    ring

end FontaineMazurTheory.Heights
