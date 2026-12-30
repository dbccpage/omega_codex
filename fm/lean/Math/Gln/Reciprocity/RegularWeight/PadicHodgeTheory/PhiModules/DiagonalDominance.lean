import Mathlib
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PhiModules.AbstractAnnuli
section

open scoped Matrix BigOperators Topology
open Filter

namespace PhiModuleTheory.C.SuccessiveApproximation₂

theorem solveIter {X Y Z : Type} [NormedAddCommGroup X] [CompleteSpace X] [IsUltrametricDist X]
    [NormedAddCommGroup Y] [NormedAddCommGroup Z] [IsUltrametricDist Z]
    (T : X →+ Y) (hT : Continuous T) (l : X →+ Z) (hl : Continuous l)
    (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ < 1) (g : ℝ → ℝ) (hg : Tendsto g (𝓝 0) (𝓝 0))
    (hstep : ∀ y, ∃ x, ‖T x - y‖ ≤ θ * ‖y‖ ∧ ‖l x‖ ≤ ‖y‖ ∧ ‖x‖ ≤ g ‖y‖) (y : Y) :
    ∃ x, T x = y ∧ ‖l x‖ ≤ ‖y‖ := by
  choose f hf1 hf2 hf3 using hstep
  let u : ℕ → Y := fun m => Nat.rec y (fun _ v => v - T (f v)) m
  have hu0 : u 0 = y := rfl
  have hus : ∀ m, u (m + 1) = u m - T (f (u m)) := fun m => rfl
  have hu : ∀ m, ‖u m‖ ≤ θ ^ m * ‖y‖ := by
    intro m
    induction m with
    | zero => simp [hu0]
    | succ m ih =>
      rw [hus, norm_sub_rev]
      calc _ ≤ θ * ‖u m‖ := hf1 _
        _ ≤ θ * (θ ^ m * ‖y‖) := by gcongr
        _ = _ := by ring
  have hule : ∀ m, ‖u m‖ ≤ ‖y‖ := fun m =>
    (hu m).trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ h0 h1.le))
  have hut : Tendsto (fun m => ‖u m‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) hu ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const ‖y‖
  have hxt : Tendsto (fun m => f (u m)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun m => hf3 (u m)) (hg.comp hut)
  have hs : Summable (fun m => f (u m)) :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (by rwa [Nat.cofinite_eq_atTop])
  refine ⟨∑' m, f (u m), ?_, ?_⟩
  · have h2 : HasSum (fun m => T (f (u m))) (T (∑' m, f (u m))) := hs.hasSum.map T hT
    have h3 := h2.tendsto_sum_nat
    have h4 : ∀ N, ∑ m ∈ Finset.range N, T (f (u m)) = y - u N := by
      intro N
      induction N with
      | zero => simp [hu0]
      | succ N ih => rw [Finset.sum_range_succ, ih, hus]; abel
    have h5 : Tendsto (fun N => y - u N) atTop (𝓝 (y - 0)) :=
      tendsto_const_nhds.sub (tendsto_zero_iff_norm_tendsto_zero.2 hut)
    simp only [h4] at h3
    rw [sub_zero] at h5
    exact tendsto_nhds_unique h3 h5
  · have h2 : HasSum (fun m => l (f (u m))) (l (∑' m, f (u m))) := hs.hasSum.map l hl
    rw [← h2.tsum_eq]
    exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg _)
      fun m => (hf2 _).trans (hule m)

theorem normMulVec {R : Type} [NormedCommRing R] [IsUltrametricDist R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (K : ℝ) (hK : 0 ≤ K) (h : ∀ i j, ‖M i j‖ ≤ K)
    (v : Fin n → R) : ‖M *ᵥ v‖ ≤ K * ‖v‖ := by
  have h0 : 0 ≤ K * ‖v‖ := mul_nonneg hK (norm_nonneg _)
  refine (pi_norm_le_iff_of_nonneg h0).2 fun i => ?_
  change ‖∑ j, M i j * v j‖ ≤ _
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun j _ => ?_
  exact (norm_mul_le _ _).trans (mul_le_mul (h i j) (norm_le_pi_norm v j) (norm_nonneg _) hK)

theorem detNeZero {R : Type} [NormedCommRing R] [IsUltrametricDist R] [IsDomain R]
    (hm : ∀ f g : R, ‖f * g‖ = ‖f‖ * ‖g‖) {n : ℕ} (W : Matrix (Fin n) (Fin n) R) (d : R)
    (hd : d ≠ 0) (θ : ℝ) (h1 : θ < 1)
    (h : ∀ i j, ‖W i j + (if i = j then d else 0)‖ ≤ θ * ‖d‖) : W.det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hW⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  obtain ⟨i0, hi0⟩ := Function.ne_iff.1 hv
  have : Nonempty (Fin n) := ⟨i0⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖v i‖
  have hpos : 0 < ‖v i‖ := (norm_pos_iff.2 hi0).trans_le (hi i0)
  have hdpos : 0 < ‖d‖ := norm_pos_iff.2 hd
  have e1 : d * v i = ∑ j, (W i j + (if i = j then d else 0)) * v j := by
    have e2 : ∑ j, W i j * v j = 0 := congrFun hW i
    simp [add_mul, Finset.sum_add_distrib, e2]
  have e3 : ‖d * v i‖ ≤ θ * ‖d‖ * ‖v i‖ := by
    rw [e1]
    have h3 : 0 ≤ θ * ‖d‖ * ‖v i‖ :=
      mul_nonneg ((norm_nonneg _).trans (h i i)) (norm_nonneg _)
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h3 fun j _ => ?_
    rw [hm]
    exact mul_le_mul (h i j) (hi j) (norm_nonneg _) ((norm_nonneg _).trans (h i j))
  rw [hm] at e3
  have e4 : 0 < ‖d‖ * ‖v i‖ := by positivity
  nlinarith

end PhiModuleTheory.C.SuccessiveApproximation₂
end
section

open scoped Matrix BigOperators Topology

namespace PhiModuleTheory.C.FrobeniusOperatorContinuity
noncomputable section

variable {p : ℕ} {F : Type} [NormedField F] (A : AnnulusRings p F)

theorem normA1 (f : A.B) : ‖A.a1 f‖ ≤ ‖f‖ := by rw [A.nm f]; exact le_max_left _ _
theorem normA2 (f : A.B) : ‖A.a2 f‖ ≤ ‖f‖ := by rw [A.nm f]; exact le_max_right _ _

theorem norm_frobenius_annulus (f : A.B) : ‖A.fa f‖ = ‖A.a2 f‖ ^ p := A.nφ _

theorem frobenius_teichmuller_eq_pow (c : F) : A.fa (A.tm c) = A.a1 (A.tm (c ^ p)) := A.φtm c

theorem frob_uniformizer_zpow : Units.map (A.fa : A.B →* A.B1) A.π = Units.map (A.a1 : A.B →* A.B1) A.π := by
  ext
  exact A.φπ

theorem frobenius_uniformizer_zpow (i : ℤ) : A.fa ((A.π ^ i : A.Bˣ) : A.B) = A.a1 ((A.π ^ i : A.Bˣ) : A.B) := by
  have h1 : ∀ (f : A.B →+* A.B1), f ((A.π ^ i : A.Bˣ) : A.B) =
      ((Units.map (f : A.B →* A.B1) A.π ^ i : A.B1ˣ) : A.B1) := by
    intro f
    rw [← map_zpow]
    rfl
  rw [h1, h1, frob_uniformizer_zpow]

theorem frobenius_term (c : F) (i : ℤ) : A.fa (A.trm c i) = A.a1 (A.trm (c ^ p) i) := by
  simp only [AnnulusRings.trm, map_mul, frobenius_teichmuller_eq_pow, frobenius_uniformizer_zpow]

theorem uniformizerPow_mul_uniformizerPow (a b : ℤ) : A.pw a * A.pw b = A.pw (a + b) := by
  simp only [AnnulusRings.pw, zpow_add, Units.val_mul, map_mul]

theorem power_zero_eq_one : A.pw 0 = 1 := by simp [AnnulusRings.pw]

theorem norm_uniformizer_pow (k : ℤ) : ‖A.pw k‖ = (A.ρ ^ p) ^ k := by
  have h := A.term1 1 k
  simpa [AnnulusRings.pw] using h

theorem continuousA1 : Continuous A.a1 :=
  AddMonoidHomClass.continuous_of_bound A.a1 1 fun x => by simpa using normA1 A x

theorem continuousA2 : Continuous A.a2 :=
  AddMonoidHomClass.continuous_of_bound A.a2 1 fun x => by simpa using normA2 A x

theorem continuous_frobenius_annulus (hp : 0 < p) : Continuous A.fa := by
  refine continuous_of_continuousAt_zero A.fa ?_
  rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
  have h1 : Filter.Tendsto (fun f : A.B => ‖f‖ ^ p) (𝓝 0) (𝓝 0) := by
    have : Continuous fun f : A.B => ‖f‖ ^ p := by fun_prop
    simpa [hp.ne'] using this.tendsto 0
  refine squeeze_zero (fun _ => norm_nonneg _) (fun f => ?_) h1
  rw [norm_frobenius_annulus]
  exact pow_le_pow_left₀ (norm_nonneg _) (normA2 A f) p

theorem digitSum_eq_sum_term (x : ℤ →₀ F) : A.ds x = ∑ i ∈ x.support, A.trm (x i) i := rfl

theorem frobenius_dense_range [IsAlgClosed F] (hp : 0 < p) (g : A.B1) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : A.B, ‖g - A.fa Q‖ < ε := by
  obtain ⟨x, hx⟩ := A.dense1 g ε hε
  have hr : ∀ c : F, ∃ b : F, b ^ p = c := fun c => IsAlgClosed.exists_pow_nat_eq c hp
  choose rt hrt using hr
  refine ⟨∑ i ∈ x.support, A.trm (rt (x i)) i, ?_⟩
  have : A.fa (∑ i ∈ x.support, A.trm (rt (x i)) i) = A.a1 (A.ds x) := by
    rw [digitSum_eq_sum_term, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [frobenius_term, hrt]
  rwa [this]

def vecMap {R : Type} [Ring R] (f : A.B →+* R) (n : ℕ) : (Fin n → A.B) →+ (Fin n → R) :=
  AddMonoidHom.mk' (fun x i => f (x i)) fun a b => by ext i; simp

def frobeniusSubId {n : ℕ} (G : Matrix (Fin n) (Fin n) A.B1) : (Fin n → A.B) →+ (Fin n → A.B1) :=
  AddMonoidHom.mk' (fun x => G *ᵥ (fun i => A.fa (x i)) - fun i => A.a1 (x i)) fun a b => by
    ext i
    simp only [Pi.add_apply, map_add, Pi.sub_apply]
    have : (fun i => A.fa (a i) + A.fa (b i)) =
      (fun i => A.fa (a i)) + (fun i => A.fa (b i)) := rfl
    rw [this, Matrix.mulVec_add, Pi.add_apply]
    ring

theorem frobeniusSubId_apply {n : ℕ} (G : Matrix (Fin n) (Fin n) A.B1) (x : Fin n → A.B) :
    frobeniusSubId A G x = G *ᵥ (fun i => A.fa (x i)) - fun i => A.a1 (x i) := rfl

theorem continuousVec {R : Type} [NormedRing R] (f : A.B →+* R) (hf : Continuous f) (n : ℕ) :
    Continuous (vecMap A f n) :=
  continuous_pi fun i => hf.comp (continuous_apply i)

theorem continuous_frobeniusSubId (hp : 0 < p) {n : ℕ} (G : Matrix (Fin n) (Fin n) A.B1) :
    Continuous (frobeniusSubId A G) := by
  have h1 : Continuous fun x : Fin n → A.B => fun i => A.fa (x i) :=
    continuousVec A A.fa (continuous_frobenius_annulus A hp) n
  have h2 : Continuous fun x : Fin n → A.B => fun i => A.a1 (x i) :=
    continuousVec A A.a1 (continuousA1 A) n
  have h3 : Continuous fun v : Fin n → A.B1 => G *ᵥ v := by
    refine continuous_pi fun i => ?_
    change Continuous fun v : Fin n → A.B1 => ∑ j, G i j * v j
    fun_prop
  exact (h3.comp h1).sub h2

end
end PhiModuleTheory.C.FrobeniusOperatorContinuity
end
section

open scoped Matrix BigOperators Topology

namespace PhiModuleTheory.C.OneStepSolvability
noncomputable section

open PhiModuleTheory.C.FrobeniusOperatorContinuity

variable {p : ℕ} {F : Type} [NormedField F] (A : AnnulusRings p F)

structure ApproxRightInverse {n : ℕ} (G : Matrix (Fin n) (Fin n) A.B1) (R : Matrix (Fin n) (Fin n) A.B)
    (θ g d f μ : ℝ) : Prop where
  θ0 : 0 < θ
  θ1 : θ < 1
  g0 : 0 < g
  d0 : 0 < d
  f0 : 0 ≤ f
  μ1 : 1 < μ
  hG : ∀ i j, ‖G i j‖ ≤ g
  hE : ∀ i j, ‖(G * R.map A.fa - 1) i j‖ ≤ θ
  hD : ∀ i j, ‖A.a1 (R i j)‖ ≤ d
  hF : ∀ i j, ‖A.fa (R i j)‖ ≤ f
  gap : g * (d * μ / θ) ^ p ≤ θ

def Good {n : ℕ} (G : Matrix (Fin n) (Fin n) A.B1) (θ C W : ℝ) (x : Fin n → A.B)
    (y : Fin n → A.B1) : Prop :=
  ‖frobeniusSubId A G x - y‖ ≤ θ * W ∧ (∀ i, ‖A.a1 (x i)‖ ≤ W) ∧ ∀ i, ‖A.a2 (x i)‖ ^ p ≤ C * W

theorem normSubMax {M : Type} [NormedAddCommGroup M] [IsUltrametricDist M] (x y : M) :
    ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg, ← norm_neg y]
  exact IsUltrametricDist.norm_add_le_max _ _

theorem normSingle {R : Type} [NormedRing R] {n : ℕ} (j : Fin n) (t : R) :
    ‖(Pi.single j t : Fin n → R)‖ ≤ ‖t‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem norm_inner_term (c : F) (i : ℤ) : ‖A.a1 (A.trm c i)‖ = ‖c‖ * (A.ρ ^ p) ^ i := A.term1 c i

theorem rpos (i : ℤ) : 0 < (A.ρ ^ p) ^ i := zpow_pos (pow_pos A.ρ0 p) i

variable {A}

theorem optOne {n : ℕ} (hp : 0 < p) {G : Matrix (Fin n) (Fin n) A.B1}
    {R : Matrix (Fin n) (Fin n) A.B} {θ g d f μ C W : ℝ} (hS : ApproxRightInverse A G R θ g d f μ)
    (c : F) (i : ℤ) (j : Fin n) (hw : ‖c‖ * (A.ρ ^ p) ^ i ≤ W)
    (h1 : g * ‖c‖ ^ (p - 1) ≤ θ) (hC : ‖c‖ ^ (p - 1) ≤ C) :
    Good A G θ C W (-Pi.single j (A.trm c i)) (Pi.single j (A.a1 (A.trm c i))) := by
  have hW0 : 0 ≤ W := le_trans (mul_nonneg (norm_nonneg _) (rpos A i).le) hw
  have hC0 : 0 ≤ C := le_trans (by positivity) hC
  have hpow : ‖c‖ ^ p * (A.ρ ^ p) ^ i = ‖c‖ ^ (p - 1) * (‖c‖ * (A.ρ ^ p) ^ i) := by
    rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp]
  have hfa : (fun l => A.fa ((-Pi.single j (A.trm c i) : Fin n → A.B) l)) =
      -Pi.single j (A.a1 (A.trm (c ^ p) i)) := by
    ext l
    by_cases h : l = j
    · subst h; simp [frobenius_term]
    · simp [h]
  have ha1 : (fun l => A.a1 ((-Pi.single j (A.trm c i) : Fin n → A.B) l)) =
      -Pi.single j (A.a1 (A.trm c i)) := by
    ext l
    by_cases h : l = j
    · subst h; simp
    · simp [h]
  refine ⟨?_, fun l => ?_, fun l => ?_⟩
  · rw [frobeniusSubId_apply, hfa, ha1, sub_neg_eq_add, add_sub_cancel_right]
    refine (PhiModuleTheory.C.SuccessiveApproximation₂.normMulVec G g hS.g0.le hS.hG _).trans ?_
    rw [norm_neg]
    have h3 : ‖(Pi.single j (A.a1 (A.trm (c ^ p) i)) : Fin n → A.B1)‖ ≤
        ‖c‖ ^ (p - 1) * (‖c‖ * (A.ρ ^ p) ^ i) := by
      refine (normSingle j _).trans ?_
      rw [norm_inner_term, norm_pow, hpow]
    calc g * _ ≤ g * (‖c‖ ^ (p - 1) * (‖c‖ * (A.ρ ^ p) ^ i)) := by
            exact mul_le_mul_of_nonneg_left h3 hS.g0.le
      _ = (g * ‖c‖ ^ (p - 1)) * (‖c‖ * (A.ρ ^ p) ^ i) := by ring
      _ ≤ θ * W := mul_le_mul h1 hw (mul_nonneg (norm_nonneg _) (rpos A i).le) hS.θ0.le
  · by_cases h : l = j
    · subst h
      simpa [norm_inner_term] using hw
    · simpa [Pi.single_apply, h] using hW0
  · by_cases h : l = j
    · subst h
      have h4 : ‖A.a2 ((-Pi.single l (A.trm c i) : Fin n → A.B) l)‖ ^ p =
          ‖c‖ ^ (p - 1) * (‖c‖ * (A.ρ ^ p) ^ i) := by
        rw [← norm_frobenius_annulus]
        have := congrFun hfa l
        change ‖A.fa ((-Pi.single l (A.trm c i) : Fin n → A.B) l)‖ = _
        rw [this, ← hpow]
        simp [norm_inner_term]
      rw [h4]
      exact mul_le_mul hC hw (mul_nonneg (norm_nonneg _) (rpos A i).le) hC0
    · simp only [Pi.neg_apply, Pi.single_apply, h, if_false, neg_zero, map_zero, norm_zero]
      rw [zero_pow hp.ne']
      exact mul_nonneg hC0 hW0

theorem optTwo {n : ℕ} (hp : 0 < p) {G : Matrix (Fin n) (Fin n) A.B1}
    {R : Matrix (Fin n) (Fin n) A.B} {θ g d f μ C W : ℝ} (hS : ApproxRightInverse A G R θ g d f μ)
    (b : F) (i : ℤ) (j : Fin n) (hw : ‖b‖ ^ p * (A.ρ ^ p) ^ i ≤ W)
    (h2 : d ≤ θ * ‖b‖ ^ (p - 1)) (hC : f ≤ C) :
    Good A G θ C W (fun l => R l j * A.trm b i) (Pi.single j (A.a1 (A.trm (b ^ p) i))) ∧
      ∀ l, ‖A.a1 (R l j * A.trm b i)‖ ≤ θ * W := by
  have hW0 : 0 ≤ W := le_trans (mul_nonneg (by positivity) (rpos A i).le) hw
  have hC0 : 0 ≤ C := hS.f0.trans hC
  set t := A.a1 (A.trm (b ^ p) i) with ht
  have hnt : ‖t‖ ≤ W := by rw [ht, norm_inner_term, norm_pow]; exact hw
  have hx1 : ∀ l, ‖A.a1 (R l j * A.trm b i)‖ ≤ θ * W := by
    intro l
    rw [map_mul]
    refine (norm_mul_le _ _).trans ?_
    rw [norm_inner_term]
    calc _ ≤ (θ * ‖b‖ ^ (p - 1)) * (‖b‖ * (A.ρ ^ p) ^ i) :=
          mul_le_mul ((hS.hD l j).trans h2) le_rfl
            (mul_nonneg (norm_nonneg _) (rpos A i).le) (hS.d0.le.trans h2)
      _ = θ * (‖b‖ ^ p * (A.ρ ^ p) ^ i) := by
          rw [mul_assoc, ← mul_assoc (‖b‖ ^ (p - 1)), ← pow_succ, Nat.sub_add_cancel hp]
      _ ≤ θ * W := mul_le_mul_of_nonneg_left hw hS.θ0.le
  have hfa : ∀ l, A.fa (R l j * A.trm b i) = A.fa (R l j) * t := by
    intro l
    rw [map_mul, frobenius_term]
  refine ⟨⟨?_, fun l => (hx1 l).trans ?_, fun l => ?_⟩, hx1⟩
  · refine (pi_norm_le_iff_of_nonneg (mul_nonneg hS.θ0.le hW0)).2 fun l => ?_
    have e1 : ((frobeniusSubId A G (fun l => R l j * A.trm b i) - Pi.single j t : Fin n → A.B1)) l =
        (G * R.map A.fa - 1) l j * t - A.a1 (R l j * A.trm b i) := by
      rw [frobeniusSubId_apply]
      simp only [Pi.sub_apply, hfa]
      have e2 : (G *ᵥ fun m => A.fa (R m j) * t) l = (G * R.map A.fa) l j * t := by
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul,
          mul_assoc]
      rw [e2, Matrix.sub_apply, sub_mul, Matrix.one_apply]
      by_cases h : l = j
      · subst h; simp; ring
      · simp [h]
    rw [e1]
    refine (normSubMax _ _).trans (max_le ?_ (hx1 l))
    exact (norm_mul_le _ _).trans (mul_le_mul (hS.hE l j) hnt (norm_nonneg _) hS.θ0.le)
  · exact mul_le_of_le_one_left hW0 hS.θ1.le
  · rw [← norm_frobenius_annulus, hfa]
    refine (norm_mul_le _ _).trans ?_
    exact mul_le_mul ((hS.hF l j).trans hC) hnt (norm_nonneg _) hC0

theorem termGood [IsAlgClosed F] {n : ℕ} (hp : 0 < p) {G : Matrix (Fin n) (Fin n) A.B1}
    {R : Matrix (Fin n) (Fin n) A.B} {θ g d f μ C W : ℝ} (hS : ApproxRightInverse A G R θ g d f μ)
    (hC1 : θ / g ≤ C) (hC2 : f ≤ C)
    (c : F) (i : ℤ) (j : Fin n) (hw : ‖c‖ * (A.ρ ^ p) ^ i ≤ W) :
    ∃ x, Good A G θ C W x (Pi.single j (A.a1 (A.trm c i))) := by
  by_cases h1 : g * ‖c‖ ^ (p - 1) ≤ θ
  · refine ⟨_, optOne hp hS c i j hw h1 ?_⟩
    refine le_trans ?_ hC1
    rw [le_div_iff₀ hS.g0]
    linarith
  · obtain ⟨b, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hp
    rw [norm_pow] at hw h1
    have e1 : (‖b‖ ^ p) ^ (p - 1) = (‖b‖ ^ (p - 1)) ^ p := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [e1] at h1
    have h3 : (d * μ / θ) ^ p < (‖b‖ ^ (p - 1)) ^ p := by
      have := hS.gap
      exact lt_of_mul_lt_mul_left (this.trans_lt (not_le.1 h1)) hS.g0.le
    have h4 : d * μ / θ < ‖b‖ ^ (p - 1) := lt_of_pow_lt_pow_left₀ p (by positivity) h3
    have h5 : d ≤ θ * ‖b‖ ^ (p - 1) := by
      rw [div_lt_iff₀ hS.θ0] at h4
      have : d ≤ d * μ := le_mul_of_one_le_right hS.d0.le hS.μ1.le
      linarith
    exact ⟨_, (optTwo hp hS b i j hw h5 hC2).1⟩

end
end PhiModuleTheory.C.OneStepSolvability
end
section

open scoped Matrix BigOperators Topology

namespace PhiModuleTheory.C.FrobeniusEquationSolution
noncomputable section

open PhiModuleTheory.C.FrobeniusOperatorContinuity PhiModuleTheory.C.OneStepSolvability

variable {p : ℕ} {F : Type} [NormedField F] {A : AnnulusRings p F}

theorem goodAdd {n : ℕ} {G : Matrix (Fin n) (Fin n) A.B1} {θ C W : ℝ}
    {x x' : Fin n → A.B} {y y' : Fin n → A.B1} (h : Good A G θ C W x y)
    (h' : Good A G θ C W x' y') : Good A G θ C W (x + x') (y + y') := by
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · have e : frobeniusSubId A G (x + x') - (y + y') = (frobeniusSubId A G x - y) + (frobeniusSubId A G x' - y') := by
      rw [map_add]; abel
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h.1 h'.1)
  · simp only [Pi.add_apply, map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h.2.1 i) (h'.2.1 i))
  · simp only [Pi.add_apply, map_add]
    have h1 := IsUltrametricDist.norm_add_le_max (A.a2 (x i)) (A.a2 (x' i))
    rcases le_max_iff.1 h1 with h2 | h2
    · exact (pow_le_pow_left₀ (norm_nonneg _) h2 p).trans (h.2.2 i)
    · exact (pow_le_pow_left₀ (norm_nonneg _) h2 p).trans (h'.2.2 i)

theorem goodZero {n : ℕ} (hp : 0 < p) {G : Matrix (Fin n) (Fin n) A.B1} {θ C W : ℝ}
    (hθ : 0 ≤ θ) (hC : 0 ≤ C) (hW : 0 ≤ W) : Good A G θ C W 0 0 := by
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · simpa using mul_nonneg hθ hW
  · simpa using hW
  · simpa [hp.ne'] using mul_nonneg hC hW

theorem goodSum {n : ℕ} {ι : Type} (hp : 0 < p) {G : Matrix (Fin n) (Fin n) A.B1} {θ C W : ℝ}
    (hθ : 0 ≤ θ) (hC : 0 ≤ C) (hW : 0 ≤ W) (s : Finset ι) (x : ι → Fin n → A.B)
    (y : ι → Fin n → A.B1) (h : ∀ t ∈ s, Good A G θ C W (x t) (y t)) :
    Good A G θ C W (∑ t ∈ s, x t) (∑ t ∈ s, y t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using goodZero hp hθ hC hW
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact goodAdd (h a (Finset.mem_insert_self _ _))
      (ih fun t ht => h t (Finset.mem_insert_of_mem ht))

theorem stepSolve [IsAlgClosed F] {n : ℕ} (hp : 0 < p) {G : Matrix (Fin n) (Fin n) A.B1}
    {R : Matrix (Fin n) (Fin n) A.B} {θ g d f μ C : ℝ} (hS : ApproxRightInverse A G R θ g d f μ)
    (hC1 : θ / g ≤ C) (hC2 : f ≤ C) (y : Fin n → A.B1) :
    ∃ x, Good A G θ C ‖y‖ x y := by
  have hC0 : 0 ≤ C := hS.f0.trans hC2
  by_cases hy : y = 0
  · subst hy
    exact ⟨0, by simpa using goodZero hp hS.θ0.le hC0 (le_refl (0 : ℝ))⟩
  have hpos : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hε : 0 < θ * ‖y‖ := mul_pos hS.θ0 hpos
  have h1 : ∀ j, ∃ z, ‖y j - A.a1 (A.ds z)‖ < θ * ‖y‖ := fun j => A.dense1 (y j) _ hε
  choose z hz using h1
  have hbd : ∀ j, ‖A.a1 (A.ds (z j))‖ ≤ ‖y‖ := by
    intro j
    have e : A.a1 (A.ds (z j)) = y j - (y j - A.a1 (A.ds (z j))) := by abel
    rw [e]
    refine (normSubMax _ _).trans (max_le (norm_le_pi_norm y j) ?_)
    exact (hz j).le.trans (mul_le_of_le_one_left hpos.le hS.θ1.le)
  have hterm : ∀ (j : Fin n) (i : ℤ), ∃ x, Good A G θ C ‖y‖ x
      (Pi.single j (A.a1 (A.trm (z j i) i))) := fun j i =>
    termGood hp hS hC1 hC2 _ i j ((A.orth1 (z j) i).trans (hbd j))
  choose X hX using hterm
  have hg := goodSum hp hS.θ0.le hC0 hpos.le Finset.univ
    (fun j => ∑ i ∈ (z j).support, X j i)
    (fun j => ∑ i ∈ (z j).support, Pi.single j (A.a1 (A.trm (z j i) i)))
    fun j _ => goodSum hp hS.θ0.le hC0 hpos.le _ _ _ fun i _ => hX j i
  have hy' : (∑ j, ∑ i ∈ (z j).support, (Pi.single j (A.a1 (A.trm (z j i) i)) : Fin n → A.B1)) =
      fun j => A.a1 (A.ds (z j)) := by
    ext l
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single l]
    · simp [digitSum_eq_sum_term, map_sum]
    · intro j _ hj
      exact Finset.sum_eq_zero fun i _ => by simp [hj.symm]
    · simp
  rw [hy'] at hg
  refine ⟨_, ?_, hg.2⟩
  have e : frobeniusSubId A G (∑ j, ∑ i ∈ (z j).support, X j i) - y =
      (frobeniusSubId A G (∑ j, ∑ i ∈ (z j).support, X j i) - fun j => A.a1 (A.ds (z j))) +
        ((fun j => A.a1 (A.ds (z j))) - y) := by abel
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hg.1 ?_)
  refine (pi_norm_le_iff_of_nonneg hε.le).2 fun j => ?_
  rw [Pi.sub_apply, norm_sub_rev]
  exact (hz j).le

theorem solveAll [IsAlgClosed F] {n : ℕ} (hp : 0 < p) {G : Matrix (Fin n) (Fin n) A.B1}
    {R : Matrix (Fin n) (Fin n) A.B} {θ g d f μ C : ℝ} (hS : ApproxRightInverse A G R θ g d f μ)
    (hC1 : θ / g ≤ C) (hC2 : f ≤ C) (y : Fin n → A.B1) :
    ∃ x, frobeniusSubId A G x = y ∧ ∀ i, ‖A.a1 (x i)‖ ≤ ‖y‖ := by
  have hC0 : 0 ≤ C := hS.f0.trans hC2
  have hpn : (p : ℝ)⁻¹ ≥ 0 := by positivity
  have hpne : (p : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hp.ne')
  let gg : ℝ → ℝ := fun t => max t ((C * t) ^ ((p : ℝ)⁻¹))
  have hgc : Continuous gg :=
    continuous_id.max ((continuous_const.mul continuous_id).rpow_const fun _ => Or.inr hpn)
  have hg0 : gg 0 = 0 := by simp [gg, Real.zero_rpow hpne]
  have hgt : Filter.Tendsto gg (𝓝 0) (𝓝 0) := by
    have := hgc.tendsto 0
    rwa [hg0] at this
  obtain ⟨x, h1, h2⟩ := PhiModuleTheory.C.SuccessiveApproximation₂.solveIter (frobeniusSubId A G) (continuous_frobeniusSubId A hp G)
    (vecMap A A.a1 n) (continuousVec A A.a1 (continuousA1 A) n) θ hS.θ0.le hS.θ1 gg hgt
    (fun y => by
      obtain ⟨x, hx1, hx2, hx3⟩ := stepSolve hp hS hC1 hC2 y
      refine ⟨x, hx1, (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hx2, ?_⟩
      have h0 : 0 ≤ gg ‖y‖ := (norm_nonneg y).trans (le_max_left _ _)
      refine (pi_norm_le_iff_of_nonneg h0).2 fun i => ?_
      rw [A.nm]
      refine max_le ((hx2 i).trans (le_max_left _ _)) (le_trans ?_ (le_max_right _ _))
      have h3 := Real.rpow_le_rpow (by positivity) (hx3 i) hpn
      rwa [Real.pow_rpow_inv_natCast (norm_nonneg _) hp.ne'] at h3) y
  exact ⟨x, h1, fun i => (norm_le_pi_norm (vecMap A A.a1 n x) i).trans h2⟩

end
end PhiModuleTheory.C.FrobeniusEquationSolution
end
section

open scoped Matrix BigOperators Topology

namespace PhiModuleTheory.C.OverlapDigitColumns
noncomputable section

open PhiModuleTheory.C.FrobeniusOperatorContinuity PhiModuleTheory.C.OneStepSolvability PhiModuleTheory.C.FrobeniusEquationSolution

variable {p : ℕ} {F : Type} [NormedField F] {A : AnnulusRings p F}

theorem overlapDigit [IsAlgClosed F] {θ g d μ : ℝ} (hp : 1 < p) (θ0 : 0 < θ) (g0 : 0 < g)
    (d0 : 0 < d) (ϖ : F) (hϖ : ‖ϖ‖ = μ) (μ1 : 1 < μ) (gap : g * (d * μ / θ) ^ p ≤ θ) :
    ∃ b : F, b ≠ 0 ∧ d ≤ θ * ‖b‖ ^ (p - 1) ∧ g * ‖b ^ p‖ ^ (p - 1) ≤ θ := by
  obtain ⟨m, hm1, hm2⟩ := exists_mem_Ico_zpow (x := d / θ) (y := μ) (by positivity) μ1
  have hμ0 : 0 < μ := by linarith
  have hϖ0 : ϖ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hϖ
    linarith
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (ϖ ^ (m + 1)) (n := p - 1) (by omega)
  have hnb : ‖b‖ ^ (p - 1) = μ ^ (m + 1) := by
    rw [← norm_pow, hb, norm_zpow, hϖ]
  have hb0 : b ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega)] at hb
    exact zpow_ne_zero _ hϖ0 hb.symm
  refine ⟨b, hb0, ?_, ?_⟩
  · rw [hnb]
    rw [div_lt_iff₀ θ0] at hm2
    linarith
  · have h1 : ‖b ^ p‖ ^ (p - 1) = (‖b‖ ^ (p - 1)) ^ p := by
      rw [norm_pow, ← pow_mul, ← pow_mul, mul_comm]
    rw [h1, hnb]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ g0.le) gap
    refine pow_le_pow_left₀ (by positivity) ?_ p
    rw [zpow_add_one₀ hμ0.ne']
    calc μ ^ m * μ ≤ d / θ * μ := mul_le_mul_of_nonneg_right hm1 hμ0.le
      _ = d * μ / θ := by ring

theorem colExists [IsAlgClosed F] {n : ℕ} (hp : 0 < p) {G : Matrix (Fin n) (Fin n) A.B1}
    {R : Matrix (Fin n) (Fin n) A.B} {θ g d f μ C : ℝ} (hS : ApproxRightInverse A G R θ g d f μ)
    (hC1 : θ / g ≤ C) (hC2 : f ≤ C) (b : F) (h2 : d ≤ θ * ‖b‖ ^ (p - 1))
    (h1 : g * ‖b ^ p‖ ^ (p - 1) ≤ θ) (j : Fin n) :
    ∃ u : Fin n → A.B, frobeniusSubId A G u = 0 ∧ ∀ l, ‖A.a1 (u l) +
      (if l = j then A.a1 (A.trm (b ^ p) 0) else 0)‖ ≤ θ * ‖A.a1 (A.trm (b ^ p) 0)‖ := by
  set t := A.a1 (A.trm (b ^ p) 0) with ht
  have hnt : ‖t‖ = ‖b ^ p‖ := by rw [ht, norm_inner_term]; simp
  have hC3 : ‖b ^ p‖ ^ (p - 1) ≤ C := by
    refine le_trans ?_ hC1
    rw [le_div_iff₀ hS.g0]
    linarith
  have g1 := optOne (W := ‖t‖) hp hS (b ^ p) 0 j (by simp [hnt]) h1 hC3
  obtain ⟨g2, g3⟩ := optTwo (W := ‖t‖) hp hS b 0 j (by simp [hnt]) h2 hC2
  rw [← ht] at g1 g2
  obtain ⟨x1, e1, b1⟩ := solveAll hp hS hC1 hC2
    (Pi.single j t - frobeniusSubId A G (-Pi.single j (A.trm (b ^ p) 0)))
  obtain ⟨x2, e2, b2⟩ := solveAll hp hS hC1 hC2
    (Pi.single j t - frobeniusSubId A G (fun l => R l j * A.trm b 0))
  have n1 : ‖Pi.single j t - frobeniusSubId A G (-Pi.single j (A.trm (b ^ p) 0))‖ ≤ θ * ‖t‖ := by
    rw [norm_sub_rev]; exact g1.1
  have n2 : ‖Pi.single j t - frobeniusSubId A G (fun l => R l j * A.trm b 0)‖ ≤ θ * ‖t‖ := by
    rw [norm_sub_rev]; exact g2.1
  refine ⟨(-Pi.single j (A.trm (b ^ p) 0) + x1) - ((fun l => R l j * A.trm b 0) + x2), ?_,
    fun l => ?_⟩
  · rw [map_sub, map_add, map_add, e1, e2]
    abel
  · have e3 : A.a1 ((((-Pi.single j (A.trm (b ^ p) 0) + x1) -
        ((fun l => R l j * A.trm b 0) + x2) : Fin n → A.B)) l) + (if l = j then t else 0) =
        A.a1 (x1 l) - (A.a1 (R l j * A.trm b 0) + A.a1 (x2 l)) := by
      by_cases h : l = j
      · subst h
        simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.single_eq_same, map_sub, map_add,
          map_neg, if_true, ← ht]
        abel
      · simp [h]
    rw [e3]
    refine (normSubMax _ _).trans (max_le ((b1 l).trans n1) ?_)
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (g3 l) ((b2 l).trans n2))

theorem genCore [IsAlgClosed F] [IsDomain A.B1] (hm : ∀ f g : A.B1, ‖f * g‖ = ‖f‖ * ‖g‖)
    {n : ℕ} (hp : 1 < p) {G : Matrix (Fin n) (Fin n) A.B1}
    {R : Matrix (Fin n) (Fin n) A.B} {θ g d f μ : ℝ} (hS : ApproxRightInverse A G R θ g d f μ)
    (ϖ : F) (hϖ : ‖ϖ‖ = μ) :
    ∃ U : Matrix (Fin n) (Fin n) A.B, U.det ≠ 0 ∧ G * U.map A.fa = U.map A.a1 := by
  have hp0 : 0 < p := by omega
  obtain ⟨b, hb0, h2, h1⟩ := overlapDigit hp hS.θ0 hS.g0 hS.d0 ϖ hϖ hS.μ1 hS.gap
  have hcol := colExists hp0 hS (le_max_left _ (f)) (le_max_right (θ / g) f) b h2 h1
  choose u hu1 hu2 using hcol
  have ht0 : A.a1 (A.trm (b ^ p) 0) ≠ 0 := by
    rw [← norm_pos_iff, norm_inner_term]
    simp [hb0]
  refine ⟨Matrix.of fun l j => u j l, ?_, ?_⟩
  · intro h0
    have h3 := PhiModuleTheory.C.SuccessiveApproximation₂.detNeZero hm ((Matrix.of fun l j => u j l).map A.a1) _ ht0 θ hS.θ1
      (fun i j => by simpa using hu2 j i)
    apply h3
    have h4 := RingHom.map_det A.a1 (Matrix.of fun l j => u j l)
    rw [h0, map_zero] at h4
    exact h4.symm
  · ext l j
    have h5 := congrFun (hu1 j) l
    rw [frobeniusSubId_apply] at h5
    have h6 : (G *ᵥ fun i => A.fa (u j i)) l = A.a1 (u j l) := sub_eq_zero.1 h5
    rw [Matrix.map_apply]
    change _ = A.a1 (u j l)
    rw [← h6]
    rfl

theorem entryBound {R : Type} [NormedRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    ∃ K : ℝ, 0 < K ∧ ∀ i j, ‖M i j‖ ≤ K := by
  refine ⟨1 + ∑ i, ∑ j, ‖M i j‖, by positivity, fun i j => ?_⟩
  have h1 : ‖M i j‖ ≤ ∑ j, ‖M i j‖ :=
    Finset.single_le_sum (f := fun j => ‖M i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  have h2 : ∑ j, ‖M i j‖ ≤ ∑ i, ∑ j, ‖M i j‖ :=
    Finset.single_le_sum (f := fun i => ∑ j, ‖M i j‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  linarith

end
end PhiModuleTheory.C.OverlapDigitColumns
end
section

open scoped Matrix BigOperators Topology

namespace PhiModuleTheory.C

namespace GenerationMatrix
noncomputable section

open PhiModuleTheory.C.FrobeniusOperatorContinuity PhiModuleTheory.C.OneStepSolvability PhiModuleTheory.C.OverlapDigitColumns

variable {p : ℕ} {F : Type} [NormedField F] {A : AnnulusRings p F}

theorem genMat [IsAlgClosed F] [IsDomain A.B1] (hm : ∀ f g : A.B1, ‖f * g‖ = ‖f‖ * ‖g‖)
    (hp : 1 < p) (ϖ : F) (hϖ : 1 < ‖ϖ‖) {n : ℕ} (M : Matrix (Fin n) (Fin n) A.B1)
    (hM : IsUnit M.det) :
    ∃ (k : ℕ) (U : Matrix (Fin n) (Fin n) A.B), U.det ≠ 0 ∧
      M * U.map A.fa = A.pw k • U.map A.a1 := by
  have hp0 : 0 < p := by omega
  obtain ⟨K, K0, hK⟩ := entryBound M
  have hMN : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM
  have hQ : ∀ i j, ∃ Q : A.B, ‖M⁻¹ i j - A.fa Q‖ < (1 / 2) / K := fun i j =>
    frobenius_dense_range A hp0 _ _ (by positivity)
  choose Q hQ using hQ
  let Qm : Matrix (Fin n) (Fin n) A.B := Matrix.of Q
  have hE : ∀ i j, ‖(M * Qm.map A.fa - 1) i j‖ ≤ 1 / 2 := by
    intro i j
    have e : M * Qm.map A.fa - 1 = M * (Qm.map A.fa - M⁻¹) := by rw [mul_sub, hMN]
    rw [e, Matrix.mul_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by norm_num) fun l _ => ?_
    refine (norm_mul_le _ _).trans ?_
    have h1 : ‖(Qm.map A.fa - M⁻¹) l j‖ ≤ (1 / 2) / K := by
      rw [Matrix.sub_apply, norm_sub_rev]
      exact (hQ l j).le
    calc _ ≤ K * ((1 / 2) / K) := mul_le_mul (hK i l) h1 (norm_nonneg _) K0.le
      _ = 1 / 2 := by field_simp
  obtain ⟨D, D0, hD⟩ := entryBound (Qm.map A.a1)
  obtain ⟨K', K'0, hK'⟩ := entryBound (Qm.map A.fa)
  have hr1 : A.ρ ^ p < 1 := pow_lt_one₀ A.ρ0.le A.ρ1 hp0.ne'
  have hr0 : 0 < A.ρ ^ p := pow_pos A.ρ0 p
  have hμ0 : 0 < ‖ϖ‖ := by linarith
  have hE0 : 0 < K * (D * ‖ϖ‖ / (1 / 2)) ^ p := by positivity
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one
    (show 0 < (1 / 2) / (K * (D * ‖ϖ‖ / (1 / 2)) ^ p) by positivity) hr1
  have hr : 0 < (A.ρ ^ p) ^ k := pow_pos hr0 k
  have hr2 : (A.ρ ^ p) ^ k ≤ 1 := pow_le_one₀ hr0.le hr1.le
  have hnk : ‖A.pw (k : ℤ)‖ = (A.ρ ^ p) ^ k := by rw [norm_uniformizer_pow, zpow_natCast]
  have hnk' : ‖A.pw (-(k : ℤ))‖ = ((A.ρ ^ p) ^ k)⁻¹ := by rw [norm_uniformizer_pow, zpow_neg, zpow_natCast]
  generalize (A.ρ ^ p) ^ k = r at hk hr hr2 hnk hnk'
  let Pk : A.B := ((A.π ^ (k : ℤ) : A.Bˣ) : A.B)
  have hfaP : A.fa Pk = A.pw k := frobenius_uniformizer_zpow A k
  have ha1P : A.a1 Pk = A.pw k := rfl
  have hRf : (Pk • Qm).map A.fa = A.pw k • Qm.map A.fa := by
    ext i j
    simp [Matrix.map_apply, hfaP]
  have hGR : (A.pw (-(k : ℤ)) • M) * (Pk • Qm).map A.fa = M * Qm.map A.fa := by
    rw [hRf, Matrix.smul_mul, Matrix.mul_smul, smul_smul, uniformizerPow_mul_uniformizerPow]
    simp [power_zero_eq_one]
  have hS : ApproxRightInverse A (A.pw (-(k : ℤ)) • M) (Pk • Qm) (1 / 2) (K / r) (r * D) (r * K') ‖ϖ‖ :=
    { θ0 := by norm_num
      θ1 := by norm_num
      g0 := by positivity
      d0 := by positivity
      f0 := by positivity
      μ1 := hϖ
      hG := fun i j => by
        rw [Matrix.smul_apply, smul_eq_mul]
        refine (norm_mul_le _ _).trans ?_
        rw [hnk', div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (hK i j) (by positivity)
      hE := fun i j => by rw [hGR]; exact hE i j
      hD := fun i j => by
        rw [Matrix.smul_apply, smul_eq_mul, map_mul, ha1P]
        refine (norm_mul_le _ _).trans ?_
        rw [hnk]
        exact mul_le_mul_of_nonneg_left (hD i j) hr.le
      hF := fun i j => by
        rw [Matrix.smul_apply, smul_eq_mul, map_mul, hfaP]
        refine (norm_mul_le _ _).trans ?_
        rw [hnk]
        exact mul_le_mul_of_nonneg_left (hK' i j) hr.le
      gap := by
        have e1 : r * D * ‖ϖ‖ / (1 / 2) = r * (D * ‖ϖ‖ / (1 / 2)) := by ring
        have e2 : r ^ (p - 1) ≤ r := pow_le_of_le_one hr.le hr2 (by omega)
        have e3 : r ^ p = r ^ (p - 1) * r := by
          rw [← pow_succ, Nat.sub_add_cancel hp0]
        rw [lt_div_iff₀ hE0] at hk
        rw [e1, mul_pow, e3]
        calc K / r * (r ^ (p - 1) * r * (D * ‖ϖ‖ / (1 / 2)) ^ p)
            = r ^ (p - 1) * (K * (D * ‖ϖ‖ / (1 / 2)) ^ p) := by field_simp
          _ ≤ r * (K * (D * ‖ϖ‖ / (1 / 2)) ^ p) := mul_le_mul_of_nonneg_right e2 hE0.le
          _ ≤ 1 / 2 := hk.le }
  obtain ⟨U, hU, hGU⟩ := genCore hm hp hS ϖ rfl
  refine ⟨k, U, hU, ?_⟩
  rw [← hGU, Matrix.smul_mul, smul_smul, uniformizerPow_mul_uniformizerPow]
  simp [power_zero_eq_one]

end
end GenerationMatrix

variable (p : ℕ) [Fact p.Prime] (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
  [IsAlgClosed F] [CharP F p]

theorem tGen (h : T.AnnulusIndexTheory p F) : T.TGen p F := by
  intro A n M hM
  have hI := h A
  have := hI.dom1
  obtain ⟨ϖ, hϖ⟩ := NormedField.exists_one_lt_norm F
  exact GenerationMatrix.genMat hI.s1.mul (Fact.out : p.Prime).one_lt ϖ hϖ M hM

end PhiModuleTheory.C
end
section

open scoped Matrix BigOperators

namespace PhiModuleTheory.C

namespace SectionExistence
noncomputable section

open PhiModuleTheory.C.FrobeniusOperatorContinuity

variable {p : ℕ} [Fact p.Prime] {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
  [IsAlgClosed F] [CharP F p] {A : AnnulusRings p F}

theorem eigNonneg (hl : T.LineBundleCohomology p F A) (k : ℤ) (f : A.B) (hf : f ≠ 0)
    (h : A.fa f = A.pw k * A.a1 f) : 0 ≤ k := by
  by_contra hk
  exact hf (hl.neg k f (not_le.1 hk) h)

theorem dualForm {n : ℕ} (M : Matrix (Fin n) (Fin n) A.B1) (hM : IsUnit M.det) (k : ℕ)
    (V : Matrix (Fin n) (Fin n) A.B)
    (h : M⁻¹ᵀ * V.map A.fa = A.pw k • V.map A.a1) :
    Vᵀ.map A.fa = A.pw k • (Vᵀ.map A.a1 * M) := by
  have h1 := congrArg Matrix.transpose h
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_smul] at h1
  have h2 := congrArg (· * M) h1
  simp only [Matrix.mul_assoc, Matrix.smul_mul] at h2
  rw [Matrix.nonsing_inv_mul M hM, Matrix.mul_one] at h2
  exact h2

theorem sectBound (hl : T.LineBundleCohomology p F A) (hB : IsDomain A.B) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) A.B1) (k : ℕ) (W : Matrix (Fin n) (Fin n) A.B) (hW : W.det ≠ 0)
    (h : W.map A.fa = A.pw k • (W.map A.a1 * M)) (c : ℤ) (x : Fin n → A.B) (hx : x ≠ 0)
    (hs : A.Sect M c x) : c ≤ k := by
  have hy : W *ᵥ x ≠ 0 := fun h0 => hW (Matrix.exists_mulVec_eq_zero_iff.1 ⟨x, hx, h0⟩)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  have e : A.fa ((W *ᵥ x) i) = A.pw (k - c) * A.a1 ((W *ᵥ x) i) := by
    rw [RingHom.map_mulVec, RingHom.map_mulVec, h, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
    have e1 : M *ᵥ (A.fa ∘ x) = A.pw (-c) • (A.a1 ∘ x) := hs
    rw [e1, Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, uniformizerPow_mul_uniformizerPow, sub_eq_add_neg]
  have := eigNonneg hl _ _ hi e
  omega

theorem homoEq {n : ℕ} (M : Matrix (Fin n) (Fin n) A.B1) (d : ℤ) (U : Matrix (Fin 1) (Fin n) A.B)
    (h : A.Homo M (A.line d) U) : U.map A.fa = A.pw d • (U.map A.a1 * M) := by
  have e : A.line d = A.pw (-d) • (1 : Matrix (Fin 1) (Fin 1) A.B1) := by
    ext i j
    simp [AnnulusRings.line, Matrix.diagonal_apply, Matrix.one_apply]
  unfold AnnulusRings.Homo at h
  rw [← h, e, Matrix.smul_mul, Matrix.one_mul, smul_smul, uniformizerPow_mul_uniformizerPow]
  simp [power_zero_eq_one]

theorem homoBound (hl : T.LineBundleCohomology p F A) (hB : IsDomain A.B) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) A.B1) (k : ℕ) (V : Matrix (Fin n) (Fin n) A.B) (hV : V.det ≠ 0)
    (h : M * V.map A.fa = A.pw k • V.map A.a1) (d : ℤ) (U : Matrix (Fin 1) (Fin n) A.B)
    (hU : U ≠ 0) (hh : A.Homo M (A.line d) U) : -(k : ℤ) ≤ d := by
  have h1 : U * V ≠ 0 := by
    intro h0
    apply hU
    have h2 : U 0 ᵥ* V = 0 := by
      ext l
      exact congrFun (congrFun h0 0) l
    by_contra h3
    have h4 : U 0 ≠ 0 := by
      intro h5
      apply h3
      ext i j
      rw [Subsingleton.elim i 0]
      exact congrFun h5 j
    exact hV (Matrix.exists_vecMul_eq_zero_iff.1 ⟨_, h4, h2⟩)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h1
  obtain ⟨l, hl'⟩ := Function.ne_iff.1 hi
  have e : (U * V).map A.fa = A.pw (d + k) • (U * V).map A.a1 := by
    rw [Matrix.map_mul, Matrix.map_mul, homoEq M d U hh, Matrix.smul_mul, Matrix.mul_assoc, h,
      Matrix.mul_smul, smul_smul, uniformizerPow_mul_uniformizerPow]
  have e2 : A.fa ((U * V) i l) = A.pw (d + k) * A.a1 ((U * V) i l) := by
    exact congrFun (congrFun e i) l
  have := eigNonneg hl _ _ hl' e2
  omega

theorem sectEx (hl : T.LineBundleCohomology p F A) (hB : IsDomain A.B) (hB1 : IsDomain A.B1) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) A.B1) (k1 k : ℕ) (hk : k1 ≤ k) (V : Matrix (Fin n) (Fin n) A.B)
    (hV : V.det ≠ 0) (h : M * V.map A.fa = A.pw k1 • V.map A.a1) (hn : 0 < n) :
    ∃ x, x ≠ 0 ∧ A.Sect M (-(k : ℤ)) x := by
  obtain ⟨f, hf1, hf2⟩ := hl.ex ((k : ℤ) - k1) (by omega)
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [map_zero] at hf1
    exact not_isUnit_zero hf1
  have hcol : ∃ i, V i ⟨0, hn⟩ ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hV (Matrix.det_eq_zero_of_column_eq_zero _ h0)
  obtain ⟨i0, hi0⟩ := hcol
  refine ⟨fun i => V i ⟨0, hn⟩ * f, fun h0 => mul_ne_zero hi0 hf0 (congrFun h0 i0), ?_⟩
  ext i
  have e := congrFun (congrFun h i) ⟨0, hn⟩
  have e1 : (M *ᵥ fun i => A.fa (V i ⟨0, hn⟩ * f)) i = (M * V.map A.fa) i ⟨0, hn⟩ * A.fa f := by
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul,
      mul_assoc, map_mul]
  rw [e1, e, hf2]
  have e2 : A.pw (-(-(k : ℤ))) = A.pw k1 * A.pw ((k : ℤ) - k1) := by
    rw [uniformizerPow_mul_uniformizerPow]
    congr 1
    ring
  simp only [Pi.smul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, e2]
  ring

theorem homoEx (hl : T.LineBundleCohomology p F A) (hB : IsDomain A.B) (hB1 : IsDomain A.B1) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) A.B1) (k2 k : ℕ) (hk : k2 ≤ k) (W : Matrix (Fin n) (Fin n) A.B)
    (hW : W.det ≠ 0) (h : W.map A.fa = A.pw k2 • (W.map A.a1 * M)) (hn : 0 < n) :
    ∃ U : Matrix (Fin 1) (Fin n) A.B, U ≠ 0 ∧ A.Homo M (A.line k) U := by
  obtain ⟨f, hf1, hf2⟩ := hl.ex ((k : ℤ) - k2) (by omega)
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [map_zero] at hf1
    exact not_isUnit_zero hf1
  have hrow : ∃ l, W ⟨0, hn⟩ l ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hW (Matrix.det_eq_zero_of_row_eq_zero _ h0)
  obtain ⟨l0, hl0⟩ := hrow
  refine ⟨Matrix.of fun _ l => W ⟨0, hn⟩ l * f,
    fun h0 => mul_ne_zero hl0 hf0 (congrFun (congrFun h0 0) l0), ?_⟩
  unfold AnnulusRings.Homo
  ext i l
  have e := congrFun (congrFun h ⟨0, hn⟩) l
  have e0 : A.fa (W ⟨0, hn⟩ l) = A.pw k2 * (W.map A.a1 * M) ⟨0, hn⟩ l := e
  have e1 : ((Matrix.of fun _ l => W ⟨0, hn⟩ l * f : Matrix (Fin 1) (Fin n) A.B).map A.a1 * M) i l =
      (W.map A.a1 * M) ⟨0, hn⟩ l * A.a1 f := by
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, Finset.sum_mul, map_mul]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [e1, AnnulusRings.line, Matrix.diagonal_mul]
  simp only [Matrix.map_apply, Matrix.of_apply, map_mul]
  rw [e0, hf2]
  have e2 : A.pw (-(k : ℤ)) * A.pw k2 * A.pw ((k : ℤ) - k2) = 1 := by
    rw [uniformizerPow_mul_uniformizerPow, uniformizerPow_mul_uniformizerPow, ← power_zero_eq_one A]
    congr 1
    ring
  calc _ = (A.pw (-(k : ℤ)) * A.pw k2 * A.pw ((k : ℤ) - k2)) *
        ((W.map A.a1 * M) ⟨0, hn⟩ l * A.a1 f) := by ring
    _ = _ := by rw [e2, one_mul]

end
end SectionExistence

variable (p : ℕ) [Fact p.Prime] (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
  [IsAlgClosed F] [CharP F p]

theorem lineSlopesBounded_of_indexTheory_tGen_tLine (h1 : T.AnnulusIndexTheory p F) (h2 : T.TGen p F) (h3 : T.LineBundleCohomologyTheorem p F) : T.LineSlopesBounded p F := by
  intro A n M hM
  have hI := h1 A
  have hl := h3 A
  obtain ⟨k1, U1, d1, e1⟩ := h2 A n M hM
  have hM' : IsUnit (M⁻¹ᵀ).det := by
    rw [Matrix.det_transpose]
    exact Matrix.isUnit_nonsing_inv_det M hM
  obtain ⟨k2, V, d2, e2⟩ := h2 A n _ hM'
  have e3 := SectionExistence.dualForm M hM k2 V e2
  have d3 : Vᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  refine ⟨max k1 k2, fun c x hx hs => ?_, fun d U hU hh => ?_, fun hn =>
    ⟨SectionExistence.sectEx hl hI.dom hI.dom1 M k1 _ (le_max_left _ _) U1 d1 e1 hn,
      SectionExistence.homoEx hl hI.dom hI.dom1 M k2 _ (le_max_right _ _) _ d3 e3 hn⟩⟩
  · have h4 := SectionExistence.sectBound hl hI.dom M k2 _ d3 e3 c x hx hs
    have h5 : (k2 : ℤ) ≤ (max k1 k2 : ℕ) := by exact_mod_cast le_max_right _ _
    exact h4.trans h5
  · have h4 := SectionExistence.homoBound hl hI.dom M k1 U1 d1 e1 d U hU hh
    have h5 : (k1 : ℤ) ≤ (max k1 k2 : ℕ) := by exact_mod_cast le_max_left _ _
    omega

end PhiModuleTheory.C
end
