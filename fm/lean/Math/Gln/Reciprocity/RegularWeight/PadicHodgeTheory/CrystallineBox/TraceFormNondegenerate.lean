import Gln.Functoriality.SmallRank.GroupTheory.Adequacy.TruncatedExpLog
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineBox.Statements
section
open scoped Matrix Classical
noncomputable section
namespace FramedDeformation.CrystallineBox.TraceFormRadical
variable {K : Type} [Field K] {N : ℕ} {S : Set (Matrix (Fin N) (Fin N) K)}

theorem mul_mem (hm : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) {a b : Matrix (Fin N) (Fin N) K}
    (ha : a ∈ Submodule.span K S) (hb : b ∈ Submodule.span K S) : a * b ∈ Submodule.span K S := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    induction hb using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span (hm x hx y hy)
    | zero => simp
    | add y z _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
    | smul t y _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h
  | zero => simp
  | add y z _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
  | smul t y _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h

def IsInTraceFormRadical (S : Set (Matrix (Fin N) (Fin N) K)) (X : Matrix (Fin N) (Fin N) K) : Prop :=
  X ∈ Submodule.span K S ∧ ∀ Z ∈ Submodule.span K S, (Z * X).trace = 0

theorem mul_mul_mem_traceRadical (hm : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) {X A B : Matrix (Fin N) (Fin N) K} (h : IsInTraceFormRadical S X)
    (hA : A ∈ Submodule.span K S) (hB : B ∈ Submodule.span K S) : IsInTraceFormRadical S (A * X * B) := by
  refine ⟨mul_mem hm (mul_mem hm hA h.1) hB, fun Z hZ => ?_⟩
  have e : Z * (A * X * B) = (Z * A * X) * B := by simp only [mul_assoc]
  rw [e, Matrix.trace_mul_comm]
  have e2 : B * (Z * A * X) = (B * Z * A) * X := by simp only [mul_assoc]
  rw [e2]
  exact h.2 _ (mul_mem hm (mul_mem hm hB hZ) hA)

theorem isNilpotent_of_mem_traceRadical [CharZero K] (h1 : 1 ∈ S) (hm : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S)
    {X : Matrix (Fin N) (Fin N) K} (h : IsInTraceFormRadical S X) : IsNilpotent X := by
  refine AutomorphyLifting.Q.CartanCriterionCasimir.nilp_of_trace_pow X fun k hk => ?_
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hp : ∀ j : ℕ, X ^ j ∈ Submodule.span K S := fun j => by
    induction j with
    | zero => simpa using Submodule.subset_span h1
    | succ j ih => rw [pow_succ]; exact mul_mem hm ih h.1
  rw [pow_succ]
  exact h.2 _ (hp j)

theorem stable_span {W : Submodule K (Fin N → K)} (hW : ∀ a ∈ S, ∀ v ∈ W, a *ᵥ v ∈ W)
    {a : Matrix (Fin N) (Fin N) K} (ha : a ∈ Submodule.span K S) {v : Fin N → K} (hv : v ∈ W) :
    a *ᵥ v ∈ W := by
  induction ha using Submodule.span_induction with
  | mem x hx => exact hW x hx v hv
  | zero => simp
  | add y z _ _ h1 h2 => rw [Matrix.add_mulVec]; exact add_mem h1 h2
  | smul t y _ h => rw [Matrix.smul_mulVec]; exact Submodule.smul_mem _ _ h

def radicalCommonKernel (S : Set (Matrix (Fin N) (Fin N) K)) : Submodule K (Fin N → K) where
  carrier := {v | ∀ X, IsInTraceFormRadical S X → X *ᵥ v = 0}
  add_mem' := fun ha hb X hX => by rw [Matrix.mulVec_add, ha X hX, hb X hX, add_zero]
  zero_mem' := fun X _ => by simp
  smul_mem' := fun t v hv X hX => by rw [Matrix.mulVec_smul, hv X hX, smul_zero]

def orb (S : Set (Matrix (Fin N) (Fin N) K)) (u : Fin N → K) : Submodule K (Fin N → K) where
  carrier := {y | ∃ a ∈ Submodule.span K S, y = a *ᵥ u}
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, add_mem ha hb, (Matrix.add_mulVec _ _ _).symm⟩
  zero_mem' := ⟨0, zero_mem _, by simp⟩
  smul_mem' := by
    rintro t _ ⟨a, ha, rfl⟩
    exact ⟨t • a, Submodule.smul_mem _ _ ha, (Matrix.smul_mulVec _ _ _).symm⟩

theorem kill [CharZero K] (h1 : 1 ∈ S) (hm : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S)
    {W : Submodule K (Fin N → K)} (hW : ∀ a ∈ S, ∀ v ∈ W, a *ᵥ v ∈ W)
    (hmin : ∀ U : Submodule K (Fin N → K), U ≠ ⊥ → U ≤ W → (∀ a ∈ S, ∀ v ∈ U, a *ᵥ v ∈ U) → U = W)
    {X : Matrix (Fin N) (Fin N) K} (hX : IsInTraceFormRadical S X) {w : Fin N → K} (hw : w ∈ W) : X *ᵥ w = 0 := by
  by_contra hne
  have h1' : (1 : Matrix (Fin N) (Fin N) K) ∈ Submodule.span K S := Submodule.subset_span h1
  have hu : X *ᵥ w ∈ W := stable_span hW hX.1 hw
  have hU := hmin (orb S (X *ᵥ w))
    (fun h => hne (by
      have : X *ᵥ w ∈ orb S (X *ᵥ w) := ⟨1, h1', by simp⟩
      rw [h] at this; simpa using this))
    (by rintro _ ⟨a, ha, rfl⟩; exact stable_span hW ha hu)
    (by
      rintro a ha _ ⟨b, hb, rfl⟩
      exact ⟨a * b, mul_mem hm (Submodule.subset_span ha) hb, by rw [Matrix.mulVec_mulVec]⟩)
  have hw' : w ∈ orb S (X *ᵥ w) := hU ▸ hw
  obtain ⟨a, ha, e⟩ := hw'
  rw [Matrix.mulVec_mulVec] at e
  have hT : IsInTraceFormRadical S (a * X * 1) := mul_mul_mem_traceRadical hm hX ha h1'
  rw [mul_one] at hT
  obtain ⟨n, hn⟩ := isNilpotent_of_mem_traceRadical h1 hm hT
  have hk : ∀ k : ℕ, w = ((a * X) ^ k) *ᵥ w := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, ← e]; exact ih
  have : w = 0 := by rw [hk n, hn]; simp
  apply hne; rw [this]; simp

theorem rad_zero [CharZero K] (h1 : 1 ∈ S) (hm : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S)
    (hss : ∀ V : Submodule K (Fin N → K), (∀ a ∈ S, ∀ v ∈ V, a *ᵥ v ∈ V) →
      ∃ V' : Submodule K (Fin N → K), (∀ a ∈ S, ∀ v ∈ V', a *ᵥ v ∈ V') ∧ IsCompl V V')
    {X : Matrix (Fin N) (Fin N) K} (hX : IsInTraceFormRadical S X) : X = 0 := by
  have h1' : (1 : Matrix (Fin N) (Fin N) K) ∈ Submodule.span K S := Submodule.subset_span h1
  have st : ∀ a ∈ S, ∀ v ∈ radicalCommonKernel S, a *ᵥ v ∈ radicalCommonKernel S := fun a ha v hv Y hY => by
    rw [Matrix.mulVec_mulVec]
    have := mul_mul_mem_traceRadical hm hY h1' (Submodule.subset_span ha)
    rw [one_mul] at this
    exact hv _ this
  obtain ⟨W', hW', hc⟩ := hss _ st
  have hbot : W' = ⊥ := by
    by_contra hne
    let F : Set (Submodule K (Fin N → K)) := {W | W ≠ ⊥ ∧ W ≤ W' ∧ ∀ a ∈ S, ∀ v ∈ W, a *ᵥ v ∈ W}
    obtain ⟨W, ⟨hW0, hWle, hWs⟩, hmin⟩ :=
      (wellFounded_lt (α := Submodule K (Fin N → K))).has_min F ⟨W', hne, le_rfl, hW'⟩
    have hle : W ≤ radicalCommonKernel S := fun w hw Y hY => kill h1 hm hWs
      (fun U h0 hU hs => by
        by_contra hUW
        exact hmin U ⟨h0, hU.trans hWle, hs⟩ (lt_of_le_of_ne hU hUW)) hY hw
    exact hW0 (eq_bot_iff.2 (hc.disjoint.le_bot.trans' (le_inf hle hWle)))
  have htop : radicalCommonKernel S = ⊤ := by
    have := hc.sup_eq_top
    rwa [hbot, sup_bot_eq] at this
  refine Matrix.mulVec_injective (funext fun v => ?_)
  have hv : v ∈ radicalCommonKernel S := htop ▸ Submodule.mem_top
  rw [hv X hX]; simp

end FramedDeformation.CrystallineBox.TraceFormRadical
end
end
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace FramedDeformation.CrystallineBox.TraceFormBound
open FramedDeformation.CrystallineBox.TraceFormRadical

theorem bound {K : Type} [NormedField K] [CharZero K] {N : ℕ} {S : Set (Matrix (Fin N) (Fin N) K)}
    (h1 : 1 ∈ S) (hm : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S)
    (hss : ∀ V : Submodule K (Fin N → K), (∀ a ∈ S, ∀ v ∈ V, a *ᵥ v ∈ V) →
      ∃ V' : Submodule K (Fin N → K), (∀ a ∈ S, ∀ v ∈ V', a *ᵥ v ∈ V') ∧ IsCompl V V') :
    ∃ (b : Finset (Matrix (Fin N) (Fin N) K)) (C : ℝ), (b : Set _) ⊆ S ∧ 0 < C ∧
      ∀ X ∈ Submodule.span K S, ∀ ε : ℝ, 0 ≤ ε → (∀ Z ∈ b, ‖(Z * X).trace‖ ≤ ε) →
        ∀ i j, ‖X i j‖ ≤ C * ε := by
  obtain ⟨b', hbS, hsp, hli⟩ := exists_linearIndependent K S
  have hfin : b'.Finite := hli.setFinite
  set b := hfin.toFinset with hb
  have hbe : (b : Set (Matrix (Fin N) (Fin N) K)) = b' := hfin.coe_toFinset
  set V := Submodule.span K S with hV
  let Φ : V →ₗ[K] (b → K) := LinearMap.pi fun Z =>
    (Matrix.traceLinearMap (Fin N) K K) ∘ₗ (LinearMap.mulLeft K Z.1) ∘ₗ V.subtype
  have hΦ : ∀ (X : V) (Z : b), Φ X Z = (Z.1 * X.1).trace := fun _ _ => rfl
  have hk : LinearMap.ker Φ = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun X hX => Subtype.ext ?_
    refine rad_zero h1 hm hss ⟨X.2, fun Z hZ => ?_⟩
    rw [← hV, ← hsp] at hZ
    induction hZ using Submodule.span_induction with
    | mem Z hZ =>
      have : Z ∈ b := by rw [← Finset.mem_coe, hbe]; exact hZ
      have := congrFun hX ⟨Z, this⟩
      rwa [hΦ] at this
    | zero => simp
    | add y z _ _ h1 h2 => rw [add_mul, Matrix.trace_add, h1, h2, add_zero]
    | smul t y _ h => rw [smul_mul_assoc, Matrix.trace_smul, h, smul_zero]
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective Φ hk
  let e : b → V := fun Z => L fun j => if Z = j then 1 else 0
  refine ⟨b, 1 + ∑ Z : b, ∑ i, ∑ j, ‖(e Z).1 i j‖, hbe ▸ hbS, by positivity, fun X hX ε h0 hε i j => ?_⟩
  have eX : (⟨X, hX⟩ : V) = ∑ Z : b, (Z.1 * X).trace • e Z := by
    have := LinearMap.congr_fun hL ⟨X, hX⟩
    rw [LinearMap.comp_apply, LinearMap.pi_apply_eq_sum_univ] at this
    exact this.symm
  have e2 : X i j = ∑ Z : b, (Z.1 * X).trace * (e Z).1 i j := by
    have := congrArg (fun y : V => y.1 i j) eX
    simpa [Matrix.sum_apply] using this
  rw [e2]
  refine (norm_sum_le _ _).trans ?_
  have t1 : ∀ Z : b, ‖(Z.1 * X).trace * (e Z).1 i j‖ ≤ ε * ‖(e Z).1 i j‖ := fun Z => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hε _ Z.2) (norm_nonneg _)
  refine (Finset.sum_le_sum fun Z _ => t1 Z).trans ?_
  rw [← Finset.mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ h0
  have t2 : ∀ Z : b, ‖(e Z).1 i j‖ ≤ ∑ i, ∑ j, ‖(e Z).1 i j‖ := fun Z =>
    (Finset.single_le_sum (f := fun j => ‖(e Z).1 i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ‖(e Z).1 i j‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))
  exact (Finset.sum_le_sum fun Z _ => t2 Z).trans (by linarith)

theorem traceForm_auxiliary_statement : TQs := by
  intro p _ N H r hr hss
  let f : G → Matrix (Fin N) (Fin N) (Ql p) := fun g => (r g).val
  have h1 : (1 : Matrix (Fin N) (Fin N) (Ql p)) ∈ f '' H :=
    ⟨1, H.one_mem, by simp only [f, hr.one]; rfl⟩
  have hm : ∀ a ∈ f '' H, ∀ b ∈ f '' H, a * b ∈ f '' H := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨a * b, H.mul_mem ha hb, by simp only [f, hr a ha b hb]; rfl⟩
  obtain ⟨b, C, hb, hC, hB⟩ := bound h1 hm fun V hV => by
    obtain ⟨V', h, hc⟩ := hss V fun g hg v hv => hV _ ⟨g, hg, rfl⟩ v hv
    refine ⟨V', ?_, hc⟩
    rintro _ ⟨g, hg, rfl⟩ v hv
    exact h g hg v hv
  obtain ⟨s, hs, rfl⟩ := Finset.subset_set_image_iff.1 hb
  refine ⟨s, C, hs, hC, fun X hX ε h0 hε => hB X hX ε h0 fun Z hZ => ?_⟩
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hZ
  exact hε g hg

end FramedDeformation.CrystallineBox.TraceFormBound
end
end
