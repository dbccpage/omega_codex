import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily.TransportA
open ShtukaTheory.Abelian Matrix Complex Filter Topology
open scoped Real

variable {g d : ℕ}

def mat (τ : sym g) : Matrix (Fin g) (Fin g) ℂ := Matrix.of τ.1

def lo (a : HomologyBasisIndex g → ℝ) : Fin g → ℂ := fun j => a (.inl j)

def hi (a : HomologyBasisIndex g → ℝ) : Fin g → ℂ := fun j => a (.inr j)

def IsIntegerVector (v : Fin g → ℂ) : Prop := ∀ i, ∃ k : ℤ, v i = k

theorem continuous_mat : Continuous (mat : sym g → _) := continuous_subtype_val

theorem pos_eq (τ : sym g) (a : HomologyBasisIndex g → ℝ) : pos τ a = mat τ *ᵥ lo a + hi a := rfl

theorem mat_symm (τ : sym g) (v w : Fin g → ℂ) : v ⬝ᵥ mat τ *ᵥ w = w ⬝ᵥ mat τ *ᵥ v := by
  have h : (mat τ)ᵀ = mat τ := by
    ext i j
    exact τ.2 j i
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, h]

theorem mat_single (τ : sym g) (j) : mat τ *ᵥ Pi.single j 1 = τ.1 j := by
  ext i
  rw [mulVec_single_one]
  exact τ.2 i j

theorem intg_pi_single_one (j : Fin g) : IsIntegerVector (Pi.single j 1) := fun i => by
  by_cases h : i = j
  · exact ⟨1, by simp [h]⟩
  · exact ⟨0, by simp [h]⟩

theorem isIntegerVector_zero : IsIntegerVector (0 : Fin g → ℂ) := fun _ => ⟨0, by simp⟩

theorem IsIntegerVector.mem {v : Fin g → ℂ} (hv : IsIntegerVector v) (S : AddSubgroup (Fin g → ℂ)) (h : ∀ j, Pi.single j 1 ∈ S) : v ∈ S := by
  choose k hk using hv
  have e : v = ∑ j, k j • Pi.single j (1 : ℂ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply, hk]
  rw [e]
  exact sum_mem fun j _ => zsmul_mem (h j) _

theorem law {τ : sym g} {u : Fin g → ℂ} {f : (Fin g → ℂ) → ℂ} (h : IsClassicalThetaFunction d τ u f) {p q : Fin g → ℂ} (hp : IsIntegerVector p) (hq : IsIntegerVector q)
    (z) : f (z + (mat τ *ᵥ p + q)) = exp (-(π * I * d * (p ⬝ᵥ mat τ *ᵥ p)) - 2 * π * I * d * (p ⬝ᵥ (z + u))) * f z := by
  let S : AddSubgroup (Fin g → ℂ) :=
    { carrier := {q | ∀ z, f (z + q) = f z}
      add_mem' := fun {a b} ha hb z => by rw [← add_assoc, hb, ha]
      zero_mem' := fun z => by rw [add_zero]
      neg_mem' := fun {a} ha z => by rw [← ha (z + -a), neg_add_cancel_right] }
  let S' : AddSubgroup (Fin g → ℂ) :=
    { carrier := {p | ∀ z, f (z + mat τ *ᵥ p) =
        exp (-(π * I * d * (p ⬝ᵥ mat τ *ᵥ p)) - 2 * π * I * d * (p ⬝ᵥ (z + u))) * f z}
      add_mem' := fun {a b} ha hb z => by
        rw [mulVec_add, ← add_assoc, hb, ha, ← mul_assoc, ← exp_add]
        congr 2
        simp only [dotProduct_add, add_dotProduct, mat_symm τ a b]
        ring
      zero_mem' := fun z => by simp
      neg_mem' := fun {a} ha z => by
        have e := ha (z + mat τ *ᵥ (-a))
        rw [mulVec_neg, neg_add_cancel_right] at e
        rw [e, ← mul_assoc, ← exp_add, mulVec_neg]
        simp only [dotProduct_add, neg_dotProduct, dotProduct_neg]
        refine (one_mul _).symm.trans ?_
        rw [← exp_zero]
        congr 2
        ring }
  have h1 : q ∈ S := hq.mem S fun j z => h.one j z
  have h2 : p ∈ S' := hp.mem S' fun j z => by
    rw [mat_single, h.tau, single_one_dotProduct, single_one_dotProduct]
    rfl
  rw [← add_assoc, h1, h2]

structure Symp (A B C D : Matrix (Fin g) (Fin g) ℂ) : Prop where
  iA (j) : IsIntegerVector (A *ᵥ Pi.single j 1)
  iB (j) : IsIntegerVector (B *ᵥ Pi.single j 1)
  iC (j) : IsIntegerVector (C *ᵥ Pi.single j 1)
  iD (j) : IsIntegerVector (D *ᵥ Pi.single j 1)
  ac (v w) : A *ᵥ v ⬝ᵥ C *ᵥ w = A *ᵥ w ⬝ᵥ C *ᵥ v
  bd (v w) : B *ᵥ v ⬝ᵥ D *ᵥ w = B *ᵥ w ⬝ᵥ D *ᵥ v
  ad (v w) : A *ᵥ v ⬝ᵥ D *ᵥ w - B *ᵥ w ⬝ᵥ C *ᵥ v = v ⬝ᵥ w

variable (A B C D : Matrix (Fin g) (Fin g) ℂ)

def dg : Fin g → ℂ := fun j => B *ᵥ Pi.single j 1 ⬝ᵥ D *ᵥ Pi.single j 1

def quad (d : ℕ) (t : Matrix (Fin g) (Fin g) ℂ) (u z : Fin g → ℂ) : ℂ :=
  π * I * d * (B *ᵥ z ⬝ᵥ (t * B + D) *ᵥ z) + 2 * π * I * d * (B *ᵥ z ⬝ᵥ u - dg B D ⬝ᵥ z / 2)

def transformedTranslation (t : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℂ) (r : Fin g → Fin g → ℂ) : Fin g → ℂ := fun j =>
  -r j j / 2 + (A *ᵥ Pi.single j 1 ⬝ᵥ t *ᵥ A *ᵥ Pi.single j 1) / 2 + A *ᵥ Pi.single j 1 ⬝ᵥ u -
    (B *ᵥ r j ⬝ᵥ (t * B + D) *ᵥ r j) / 2 - B *ᵥ r j ⬝ᵥ u + dg B D ⬝ᵥ r j / 2

variable {A B C D}

theorem differentiable_mulVec (M : Matrix (Fin g) (Fin g) ℂ) : Differentiable ℂ fun z : Fin g → ℂ => M *ᵥ z :=
  (LinearMap.toContinuousLinearMap M.mulVecLin).differentiable

theorem Symp.bm (h : Symp A B C D) (τ : sym g) (v w) :
    B *ᵥ v ⬝ᵥ (mat τ * B + D) *ᵥ w = B *ᵥ w ⬝ᵥ (mat τ * B + D) *ᵥ v := by
  simp only [add_mulVec, ← mulVec_mulVec, dotProduct_add, h.bd v w, mat_symm τ (B *ᵥ v)]

theorem Symp.an (h : Symp A B C D) (τ : sym g) (v w) :
    A *ᵥ v ⬝ᵥ (mat τ * A + C) *ᵥ w = A *ᵥ w ⬝ᵥ (mat τ * A + C) *ᵥ v := by
  simp only [add_mulVec, ← mulVec_mulVec, dotProduct_add, h.ac v w, mat_symm τ (A *ᵥ v)]

theorem Symp.am (h : Symp A B C D) (τ : sym g) (v w) :
    A *ᵥ v ⬝ᵥ (mat τ * B + D) *ᵥ w - B *ᵥ w ⬝ᵥ (mat τ * A + C) *ᵥ v = v ⬝ᵥ w := by
  simp only [add_mulVec, ← mulVec_mulVec, dotProduct_add, mat_symm τ (A *ᵥ v)]
  linear_combination h.ad v w

theorem Symp.symm (h : Symp A B C D) (τ : sym g) {X : Matrix (Fin g) (Fin g) ℂ}
    (hX : (mat τ * B + D) * X = mat τ * A + C) (i j) : X i j = X j i := by
  have e (v w) : v ⬝ᵥ X *ᵥ w = A *ᵥ v ⬝ᵥ (mat τ * A + C) *ᵥ w - B *ᵥ X *ᵥ w ⬝ᵥ (mat τ * B + D) *ᵥ X *ᵥ v := by
    rw [← h.am τ v, mulVec_mulVec _ (mat τ * B + D), mulVec_mulVec _ (mat τ * B + D), hX]
  have e' (v w) : v ⬝ᵥ X *ᵥ w = w ⬝ᵥ X *ᵥ v := by rw [e, e, h.an, h.bm]
  simpa using e' (Pi.single i 1) (Pi.single j 1)

theorem Symp.cl (h : Symp A B C D) {τ' τ : sym g} (hX : (mat τ' * B + D) * mat τ = mat τ' * A + C) {u : Fin g → ℂ}
    {f : (Fin g → ℂ) → ℂ} (hf : IsClassicalThetaFunction d τ' u f) :
    IsClassicalThetaFunction d τ (transformedTranslation A B D (mat τ') u τ.1) fun z => exp (quad B D d (mat τ') u z) * f ((mat τ' * B + D) *ᵥ z) where
  diff := by
    have e : Differentiable ℂ fun z => quad B D d (mat τ') u z := by
      simp only [quad, mulVec, dotProduct]
      fun_prop
    exact e.cexp.mul (hf.diff.comp (differentiable_mulVec _))
  one j z := by
    have e : (mat τ' * B + D) *ᵥ Pi.single j 1 = mat τ' *ᵥ B *ᵥ Pi.single j 1 + D *ᵥ Pi.single j 1 := by
      rw [add_mulVec, ← mulVec_mulVec]
    have e1 : B *ᵥ Pi.single j 1 ⬝ᵥ (mat τ' * B + D) *ᵥ Pi.single j 1 =
        B *ᵥ Pi.single j 1 ⬝ᵥ mat τ' *ᵥ B *ᵥ Pi.single j 1 + dg B D j := by rw [e, dotProduct_add, dg]
    rw [mulVec_add, e, law hf (h.iB j) (h.iD j), ← mul_assoc, ← exp_add]
    congr 2
    simp only [quad, mulVec_add, dotProduct_add, add_dotProduct, dotProduct_single_one]
    linear_combination π * I * d * e1 + π * I * d * h.bm τ' z (Pi.single j 1)
  tau j z := by
    have e0 : (mat τ' * B + D) *ᵥ τ.1 j = (mat τ' * A + C) *ᵥ Pi.single j 1 := by
      rw [← mat_single, mulVec_mulVec, hX]
    have e : (mat τ' * B + D) *ᵥ τ.1 j = mat τ' *ᵥ A *ᵥ Pi.single j 1 + C *ᵥ Pi.single j 1 := by
      rw [e0, add_mulVec, ← mulVec_mulVec]
    have e1 := h.am τ' (Pi.single j 1) z
    rw [← e0, single_one_dotProduct] at e1
    rw [mulVec_add, e, law hf (h.iA j) (h.iC j), ← mul_assoc, ← exp_add, ← mul_assoc, ← exp_add]
    congr 2
    simp only [quad, transformedTranslation, mulVec_add, dotProduct_add, add_dotProduct]
    linear_combination (-2) * π * I * d * e1 - π * I * d * h.bm τ' z (τ.1 j)

theorem shift {τ : sym g} {u : Fin g → ℂ} {f : (Fin g → ℂ) → ℂ} (hf : IsClassicalThetaFunction d τ u f) (hd : 0 < d) {b : HomologyBasisIndex g → ℝ}
    (hb : ∀ x, exp (-(2 * π * I * b x)) = 1) (c : ℂ) :
    IsClassicalThetaFunction d τ (u + (d : ℂ)⁻¹ • pos τ b) fun z => c * exp (-(2 * π * I * (lo b ⬝ᵥ z))) * f z where
  diff := by
    refine Differentiable.mul (Differentiable.const_mul (Differentiable.cexp ?_) _) hf.diff
    simp only [dotProduct]
    fun_prop
  one j z := by
    rw [hf.one, dotProduct_add, mul_add, neg_add, exp_add, dotProduct_single_one, lo, hb, mul_one]
  tau j z := by
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    have e : pos τ b j = lo b ⬝ᵥ τ.1 j + b (.inr j) := by
      rw [dotProduct_comm]
      rfl
    have e1 : exp (-(2 * π * I * (lo b ⬝ᵥ (z + τ.1 j)))) * exp (-(π * I * d * τ.1 j j) - 2 * π * I * d * (z j + u j)) *
        exp (-(2 * π * I * b (.inr j))) = exp (-(π * I * d * τ.1 j j) - 2 * π * I * d *
          (z j + (u + (d : ℂ)⁻¹ • pos τ b) j)) * exp (-(2 * π * I * (lo b ⬝ᵥ z))) := by
      rw [← exp_add, ← exp_add, ← exp_add, Pi.add_apply, Pi.smul_apply, e, dotProduct_add, smul_eq_mul]
      congr 1
      field_simp
      ring
    rw [hb, mul_one] at e1
    rw [hf.tau]
    linear_combination c * f z * e1

theorem ratio {ι : Type} {τ : sym g} {u u₀ : Fin g → ℂ} {P R : (Fin g → ℂ) → ι → ℂ} (hd : 0 < d)
    (hτ : Function.Surjective (pos τ)) (hP : ∀ i, IsClassicalThetaFunction d τ u fun z => P z i) (hR : ∀ i, IsClassicalThetaFunction d τ u₀ fun z => R z i)
    (h : ∀ z, Same (P z) (R z)) : ∃ (b : HomologyBasisIndex g → ℝ) (c : ℂ), (∀ x, exp (-(2 * π * I * b x)) = 1) ∧
      u₀ + (d : ℂ)⁻¹ • pos τ b = u ∧ ∀ z i, c * exp (-(2 * π * I * (lo b ⬝ᵥ z))) * R z i = P z i := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  choose hne c hc using h
  replace hc (z i) : P z i = c z * R z i := congrFun (hc z) i
  have hR0 (z) : ∃ i, c z ≠ 0 ∧ R z i ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (hne z)
    exact ⟨i, mul_ne_zero_iff.1 (hc z i ▸ hi)⟩
  have hcd : Differentiable ℂ c := fun z => by
    obtain ⟨i, -, hi⟩ := hR0 z
    refine (((hP i).diff z).fun_mul (((hR i).diff z).fun_inv hi)).congr_of_eventuallyEq ?_
    filter_upwards [((hR i).diff z).continuousAt.eventually_ne hi] with w hw
    exact (eq_mul_inv_iff_mul_eq₀ hw).2 (hc w i).symm
  obtain ⟨b, hb⟩ := hτ ((d : ℂ) • (u - u₀))
  set K : (Fin g → ℂ) → ℂ := fun z => c z * exp (2 * π * I * (lo b ⬝ᵥ z)) with hK
  have hKd : Differentiable ℂ K := by
    refine hcd.mul (Differentiable.cexp ?_)
    simp only [dotProduct]
    fun_prop
  have hper (p q) (hp : IsIntegerVector p) (hq : IsIntegerVector q) (z) :
      K (z + (mat τ *ᵥ p + q)) = exp (2 * π * I * (lo b ⬝ᵥ q - p ⬝ᵥ hi b)) * K z := by
    obtain ⟨i, -, hi'⟩ := hR0 z
    have e := hc (z + (mat τ *ᵥ p + q)) i
    rw [law (hP i) hp hq, law (hR i) hp hq, hc z i, ← mul_assoc, ← mul_assoc] at e
    replace e := mul_right_cancel₀ hi' e
    have e2 : p ⬝ᵥ mat τ *ᵥ lo b + p ⬝ᵥ hi b = d * (p ⬝ᵥ u - p ⬝ᵥ u₀) := by
      rw [← dotProduct_add, ← pos_eq, hb, dotProduct_smul, dotProduct_sub, smul_eq_mul]
    have e1 : exp (-(π * I * d * (p ⬝ᵥ mat τ *ᵥ p)) - 2 * π * I * d * (p ⬝ᵥ (z + u))) *
        exp (2 * π * I * (lo b ⬝ᵥ (z + (mat τ *ᵥ p + q)))) =
        exp (-(π * I * d * (p ⬝ᵥ mat τ *ᵥ p)) - 2 * π * I * d * (p ⬝ᵥ (z + u₀))) *
        exp (2 * π * I * (lo b ⬝ᵥ q - p ⬝ᵥ hi b)) * exp (2 * π * I * (lo b ⬝ᵥ z)) := by
      rw [← exp_add, ← exp_add, ← exp_add]
      congr 1
      simp only [dotProduct_add, mat_symm τ (lo b) p]
      linear_combination 2 * π * I * e2
    refine mul_left_cancel₀ (exp_ne_zero (-(π * I * d * (p ⬝ᵥ mat τ *ᵥ p)) - 2 * π * I * d * (p ⬝ᵥ (z + u₀)))) ?_
    simp only [hK]
    linear_combination c z * e1 - exp (2 * π * I * (lo b ⬝ᵥ (z + (mat τ *ᵥ p + q)))) * e
  have hpos : Continuous (pos τ) := by
    refine continuous_pi fun i => ?_
    simp only [pos]
    fun_prop
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : HomologyBasisIndex g → ℝ)) (b := 1)).bddAbove_image
    (hKd.continuous.comp hpos).norm.continuousOn
  have hconst (z) : K z = K 0 := by
    refine hKd.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.2 ⟨M, ?_⟩) z 0
    rintro _ ⟨x, rfl⟩
    obtain ⟨a, rfl⟩ := hτ x
    have e : pos τ a = pos τ (fun i => Int.fract (a i)) + (mat τ *ᵥ lo (fun i => ⌊a i⌋) + hi fun i => ⌊a i⌋) := by
      rw [pos_eq, pos_eq, add_add_add_comm, ← mulVec_add]
      congr 2 <;> ext i <;> simp only [lo, hi, Pi.add_apply, ← ofReal_add, Int.fract_add_floor]
    rw [e, hper (lo fun i => ⌊a i⌋) (hi fun i => ⌊a i⌋) (fun i => ⟨_, ofReal_intCast _⟩) (fun i => ⟨_, ofReal_intCast _⟩),
      norm_mul, norm_exp]
    have e1 : (2 * π * I * (lo b ⬝ᵥ hi (fun i => ⌊a i⌋) - lo (fun i => ⌊a i⌋) ⬝ᵥ hi b)).re = 0 := by
      simp [lo, hi, dotProduct]
    rw [e1, Real.exp_zero, one_mul]
    exact hM ⟨fun i => Int.fract (a i), ⟨fun i => Int.fract_nonneg _, fun i => (Int.fract_lt_one _).le⟩, rfl⟩
  have hK0 : K 0 ≠ 0 := mul_ne_zero (hR0 0).choose_spec.1 (exp_ne_zero _)
  have hone (p q) (hp : IsIntegerVector p) (hq : IsIntegerVector q) : exp (2 * π * I * (lo b ⬝ᵥ q - p ⬝ᵥ hi b)) = 1 := by
    have e := hper p q hp hq 0
    rw [hconst] at e
    exact mul_right_cancel₀ hK0 (e.symm.trans (one_mul _).symm)
  refine ⟨b, K 0, ?_, ?_, fun z i => ?_⟩
  · rintro (j | j)
    · have e := hone _ _ isIntegerVector_zero (intg_pi_single_one j)
      rw [dotProduct_single_one, zero_dotProduct, sub_zero, lo] at e
      rw [Complex.exp_neg, e, inv_one]
    · have e := hone _ _ (intg_pi_single_one j) isIntegerVector_zero
      rwa [single_one_dotProduct, dotProduct_zero, zero_sub, mul_neg, hi] at e
  · rw [hb, inv_smul_smul₀ hd', add_sub_cancel]
  · rw [← hconst z, hc, hK, mul_assoc (c z), ← exp_add, add_neg_cancel, exp_zero, mul_one]

theorem continuousAt_inv {κ : Type} [Fintype κ] [DecidableEq κ] {M : Matrix κ κ ℂ} (h : M.det ≠ 0) :
    ContinuousAt Inv.inv M := continuousAt_matrix_inv M (NormedRing.inverse_continuousAt (Units.mk0 _ h))

theorem coeff {X κ Z : Type} [TopologicalSpace X] [Fintype κ] {x : X} {v : X → κ → Z → ℂ} {G : X → Z → ℂ} {k : X → κ → ℂ}
    (hv : LinearIndependent ℂ (v x)) (hvc : ∀ c z, ContinuousAt (fun y => v y c z) x)
    (hG : ∀ z, ContinuousAt (fun y => G y z) x) (h : ∀ᶠ y in 𝓝 x, ∀ z, G y z = ∑ c, k y c * v y c z) :
    ContinuousAt k x := by
  classical
  have hs (c : κ) : ∃ l : Z →₀ ℂ, (l.sum fun z a => a • flip (v x) z) = Pi.single c 1 :=
    Finsupp.mem_span_range_iff_exists_finsupp.1 (span_flip_eq_top_iff_linearIndependent.2 hv ▸ Submodule.mem_top)
  choose l hl using hs
  let V : X → Matrix κ κ ℂ := fun y => Matrix.of fun c' c => ∑ z ∈ (l c').support, l c' z * v y c z
  let H : X → κ → ℂ := fun y c' => ∑ z ∈ (l c').support, l c' z * G y z
  have hV : ContinuousAt V x := continuousAt_pi.2 fun c' => continuousAt_pi.2 fun c =>
    tendsto_finsetSum _ fun z _ => (hvc c z).const_mul _
  have hH : ContinuousAt H x := continuousAt_pi.2 fun c' => tendsto_finsetSum _ fun z _ => (hG z).const_mul _
  have hV1 : V x = 1 := by
    ext c' c
    have e := congrFun (hl c') c
    rw [Finsupp.sum, Finset.sum_apply, Pi.single_apply] at e
    rw [one_apply, if_congr eq_comm rfl rfl, ← e]
    rfl
  have hdet : (V x).det ≠ 0 := by simp [hV1]
  have hc : ContinuousAt (fun y => (V y)⁻¹ *ᵥ H y) x :=
    (continuous_fst.matrix_mulVec continuous_snd).continuousAt.comp₂ ((continuousAt_inv hdet).comp hV) hH
  refine hc.congr ?_
  filter_upwards [h, (continuous_id.matrix_det.continuousAt.comp hV).eventually_ne hdet] with y hy hy'
  have e : H y = V y *ᵥ k y := by
    ext c'
    simp only [H, V, hy, mulVec, dotProduct, of_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [e, mulVec_mulVec, nonsing_inv_mul (V y) (Ne.isUnit hy'), one_mulVec]

end AbelianMotives.ClassicalResults₂.SiegelFamily.TransportA
