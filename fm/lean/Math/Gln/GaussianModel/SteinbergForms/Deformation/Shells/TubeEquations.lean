import Gln.GaussianModel.SteinbergForms.Deformation.Shells.QuasiLogarithmMatrix
import Gln.GaussianModel.SteinbergForms.Deformation.Shells.Defs

noncomputable section

namespace SteinbergForms.Deform.Shell

open Abelian SteinbergRankThree.Half Filter IsUltrametricDist Topology Matrix
open scoped NNReal Matrix.Norms.Elementwise

variable [Datum] {ι : Type} [Fintype ι] {x : ι → Cl} {B : ℝ≥0} {𝕜 : Coef}

def frame : Option (Fin 2) → LocalGL₂ →* Mat Cl
  | none => 1
  | some i => (twist i).comp (Pi.evalMonoidHom _ i)

def filt (z : Fin 2 → Hs m) : Option (Fin 2) → Mat Cl
  | none => 1
  | some i => hodge i (z i)

def filtConst : Option (Fin 2) → Mat Cl
  | none => 1
  | some i => if i = 0 then 1 - single (.last m) (.last m) 1 else single (.last m) (.last m) 1

def filtSlope (i : Fin 2) (j : Fin m) (o : Option (Fin 2)) : Mat Cl :=
  if o = some i then if i = 0 then -single (.last m) j.castSucc 1 else single j.castSucc (.last m) 1 else 0

def cocycle (a : LocalGL₂) (z : Fin 2 → Hs m) : Option (Fin 2) → Mat Cl
  | none => 1
  | some i => if i = 0 then twist i (a i) * hodge i (z i) else (z i).factor (a i) • 1

theorem hodge_apply (i z j k) : hodge i z j k = if i = 0 then (if j = k then 1 else 0) - if j = .last m then z.vec k else 0 else if k = .last m then z.vec j else 0 := by
  by_cases h : i = 0 <;> simp [hodge, h, vecMulVec_apply, Matrix.one_apply, Pi.single_apply]

theorem filt_eq (z o) : filt z o = filtConst o + ∑ v : Var (Fin 2 → Hs m), coord z v • filtSlope v.1 v.2 o := by
  change _ = _ + ∑ v : (_ : Fin 2) × Fin m, (z v.1).vec v.2.castSucc • filtSlope v.1 v.2 o
  obtain _ | i := o
  · simp [filt, filtConst, filtSlope]
  ext j k
  obtain rfl | rfl := zero_or_one i <;> induction j using Fin.lastCases <;> induction k using Fin.lastCases <;>
    simp [filt, filtConst, filtSlope, hodge_apply, Fintype.sum_sigma, Matrix.sum_apply, single_apply, Matrix.one_apply, (Fin.castSucc_ne_last _).symm]

theorem filt_int (𝕜 : Coef) (o j k) : filtConst o j k ∈ 𝕜.int ∧ ∀ i v, filtSlope i v o j k ∈ 𝕜.int := by
  have s (a b : Fin n) : single a b 1 j k ∈ 𝕜.int := by rw [single_apply]; split_ifs <;> simp
  have u : (1 : Mat Cl) j k ∈ 𝕜.int := by rw [Matrix.one_apply]; split_ifs <;> simp
  refine ⟨?_, fun i v => by unfold filtSlope; split_ifs; exacts [neg_mem (s ..), s .., zero_mem _]⟩
  obtain _ | i := o
  · exact u
  rw [filtConst]; split_ifs; exacts [sub_mem u (s ..), s ..]

theorem filt_eq_zero (z) {o} {k : Fin n} (h : ¬InType o k) (j) : filt z o j k = 0 := by
  obtain _ | i := o
  · simp [InType, stair] at h
  obtain rfl | rfl := zero_or_one i <;> simp [inType_some] at h <;> simp [filt, hodge_apply, h]

theorem hodge_le (i) (z : Hs m) : ‖hodge i z‖₊ ≤ height z := nnnorm_le_iff.2 fun j k => by
  have o : ‖(1 : Cl)‖₊ ≤ height z := z.vec_last ▸ z.vec_le_height _
  rw [hodge_apply]; split
  · apply sub_le <;> split_ifs; exacts [o, by simp, z.vec_le_height _, by simp]
  · split_ifs; exacts [z.vec_le_height _, by simp]

theorem frame_mul_filt (o a z) : frame o a * filt z o = filt (a • z) o * cocycle a z o := by
  obtain _ | i := o
  · rfl
  change twist i (a i) * hodge i (z i) = hodge i (a i • z i) * _
  rw [cocycle]; generalize a i = a, z i = z
  have e : twist 1 a *ᵥ z.vec = z.factor a • (a • z).vec := by ext; simp [Hs.vec_smul, mulVec, dotProduct, twist_one, Hs.form_apply, Algebra.smul_def]
  obtain rfl | rfl := zero_or_one i
  · have : (a • z).vec ᵥ* (twist 0 a * hodge 0 z) = 0 := by
      have t : (twist 1 a)ᵀ = twist 0 a⁻¹ := by ext; rw [twist_zero, inv_inv]; exact twist_one ..
      rw [← smul_eq_zero_iff_right (z.factor_ne_zero a), ← smul_vecMul, ← e, ← vecMul_transpose, vecMul_vecMul, t, ← mul_assoc, ← map_mul]
      ext; simp [vecMul, dotProduct, hodge_apply, mul_sub]
    rw [ite_eq_left rfl, hodge.eq_1 0 (a • z), ite_eq_left rfl, sub_mul, vecMulVec_mul, this]; simp
  · simp [hodge, mul_vecMulVec, e]

theorem twist_unitMat (i γ) : twist i (unitMat γ i) = baseChangeMatrixHom i γ := by
  ext j k; obtain rfl | rfl := zero_or_one i
  · have : IsUnit (matL 0 γ).det := (γ.isUnit.map (matL 0)).map detMonoidHom
    simp [twist_zero, baseChangeMatrixHom_apply, ← transpose_nonsing_inv, nonsing_inv_nonsing_inv _ this]
  · simp [twist_one, baseChangeMatrixHom_apply]

namespace Formal

variable (S : Formal ι)

theorem sum_eq {E : Type*} [AddCommMonoid E] {p r} {f : ι → E} {g : Fin n → E} (e : ∀ c, f c = if S.pr c = p ∧ S.col c = r then g (S.emb c) else 0)
    (z : ∀ j : Fin n, ¬InType (S.kind p) j → g j = 0) : ∑ c, f c = ∑ j, g j := by
  simp only [e, ← Finset.sum_filter]
  refine Finset.sum_of_injOn S.emb (fun a x b y h => ?_) (by simp) (fun j _ h => z j fun t => h ?_) fun _ _ => rfl
  · simp at x y; exact S.eq_of (x.1.trans y.1.symm) h (x.2.trans y.2.symm)
  · exact (S.exists_eq r t).imp (by simp +contextual)

def blocks (J : S.Pr → Fin n → Mat Cl) : Matrix ι ι Cl :=
  .of fun b c => if S.pr c = S.pr b ∧ S.col c = S.col b then J (S.pr b) (S.col b) (S.emb c) (S.emb b) else 0

theorem blocks_apply (J b c) : S.blocks J b c = if S.pr c = S.pr b ∧ S.col c = S.col b then J (S.pr b) (S.col b) (S.emb c) (S.emb b) else 0 := rfl

theorem blocks_eq_zero (J) {b c} (h : S.block b ≠ S.block c) : S.blocks J b c = 0 := ite_eq_right fun e => h (congrArg S.kind e.1.symm)

theorem blocks_scalar [DecidableEq ι] {J b} (t : Cl) (h : ∀ j : Fin n, InType (S.block b) j → J (S.pr b) (S.col b) j (S.emb b) = if j = S.emb b then t else 0) (c) :
    S.blocks J b c = if b = c then t else 0 := by
  rw [blocks_apply]; by_cases e : S.pr c = S.pr b ∧ S.col c = S.col b
  · rw [ite_eq_left e, h _ (by rw [block, ← e.1]; exact S.inType c)]; exact if_congr ⟨fun x => (S.eq_of e.1 x e.2).symm, (· ▸ rfl)⟩ rfl rfl
  · rw [ite_eq_right e, ite_eq_right]; rintro rfl; simp at e

end Formal

namespace Dieudonne

variable (S : Dieudonne ι)

def ser (k : ℕ) (b : ι) : Mat Cl →ₗ[Cl] MvPowerSeries ι Cl where
  toFun A := S.π (S.pr b) ^ k • comb A (S.Y (S.pr b) (S.col b)) (S.emb b)
  map_add' _ _ := by simp [comb, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [comb, Finset.smul_sum, smul_smul, mul_left_comm]

theorem ser_apply (k b A) : S.ser k b A = S.π (S.pr b) ^ k • comb A (S.Y (S.pr b) (S.col b)) (S.emb b) := rfl

theorem ser_mem (k b A) : S.ser k b A ∈ analytic ι := Subalgebra.smul_mem _ (sum_mem fun _ _ => Subalgebra.smul_mem _ (S.Y_mem ..) _) _

theorem constantCoeff_ser (k b A) : (S.ser k b A).constantCoeff = 0 := by simp [ser_apply, comb, Y, row]

theorem ev_ser (l : ‖x‖₊ < 1) (k b A) : ev (S.ser k b A) x = (S.mat (S.pr b) k x * A) (S.col b) (S.emb b) := by rw [ser_apply, ev_smul, S.ev_comb l]

theorem eventually_ser : ∀ᶠ 𝕜 : Coef in atTop, ∀ (k : ℕ) p r j (A : Mat Cl), (∀ i j, A i j ∈ 𝕜) → S.π p ^ k • comb A (S.Y p r) j ∈ Over ι 𝕜 := by
  filter_upwards [eventually_all.2 fun p => Coef.eventually_mem (S.π p), eventually_all.2 fun a : S.Pr × Fin n × Fin n => eventually_over (S.Y_mem a.1 a.2.1 a.2.2).1]
    with 𝕜 p y k _ _ _ A a d
  simp only [comb, map_sum, MvPowerSeries.coeff_smul]
  exact mul_mem (pow_mem (p _) _) (sum_mem fun _ _ => mul_mem (a ..) (y (_, _, _) d))

def equations : Equations S.block where
  const k h b := S.ser k b (frame (S.block b) h * filtConst (S.block b))
  slope k h b v := S.ser k b (frame (S.block b) h * filtSlope v.1 v.2 (S.block b))
  inner k z := {x | ‖x‖₊ < 1 ∧ S.Rest k x ∧ ∀ i, InBall i (z i) 1 (S.mat (S.lam i) k x)}
  radius R := lev (3 * R + 5)

theorem eqn_eq (k h z b) : S.equations.eqn k h z b = S.ser k b (frame (S.block b) h * filt z (S.block b)) := by
  simp only [filt_eq, mul_add, Finset.mul_sum, mul_smul_comm, map_add, map_sum, map_smul]; rfl

theorem sum_blocks (J k h z b) : ∑ c, S.blocks J b c • S.equations.eqn k h z c = S.ser k b (frame (S.block b) h * filt z (S.block b) * J (S.pr b) (S.col b)) := by
  rw [ser_apply, ← comb_comb, comb, Finset.smul_sum]
  refine S.sum_eq (p := S.pr b) (r := S.col b) (fun c => ?_) fun j t => by simp [comb, Matrix.mul_apply, filt_eq_zero z t]
  rw [S.blocks_apply]; split_ifs with e
  · simp only [eqn_eq, ser_apply, Formal.block, e]; exact smul_comm ..
  · simp

theorem mem_inner {k h} {z : Fin 2 → Hs m} : x ∈ S.equations.inner k ((h : LocalGL₂) • z) ↔
    ‖x‖₊ < 1 ∧ S.Rest k x ∧ ∀ i, InBall i (z i) ‖(h i).1.det‖₊ (S.mat (S.lam i) k x * twist i (h i)) :=
  .and .rfl (.and .rfl (forall_congr' fun _ => inBall_smul))

theorem zero_mem (k z) : 0 ∈ S.equations.inner k z := by
  have (p : S.Pr) : S.mat p k 0 = 0 := by
    ext r j; refine mul_eq_zero_of_right _ (nnnorm_eq_zero.1 (nonpos_iff_eq_zero.1 (GaussLe.ev_le (r := 0) (fun d => ?_) (by simp))))
    by_cases e : d = 0 <;> simp [e, comb, Y, row, Finsupp.degree_eq_zero_iff]
  exact ⟨by simp, fun b _ => by simp [zero_pow (M₀ := ℝ≥0) (S.q_pos k).ne'], fun i => this _ ▸ inBall_zero⟩

theorem filt_le (l : ‖x‖₊ < 1) {k h z} (e : ∀ b, ‖ev (S.equations.eqn k h z b) x‖₊ ≤ B) (p) : ‖S.mat p k x * frame (S.kind p) h * filt z (S.kind p)‖₊ ≤ B :=
  nnnorm_le_iff.2 fun r j => by
    by_cases t : InType (S.kind p) j
    · obtain ⟨b, rfl, rfl, rfl⟩ := S.exists_eq r t; simpa only [eqn_eq, S.ev_ser l, mul_assoc] using e b
    · rw [Matrix.mul_apply]; simp [filt_eq_zero z t]

def change (a : LocalGL₂) (z : Fin 2 → Hs m) : Matrix ι ι Cl := S.blocks fun p _ => cocycle a z (S.kind p)

theorem eqn_mul (k h a z b) : S.equations.eqn k (h * a) z b = ∑ c, S.change a z b c • S.equations.eqn k h (a • z) c := by
  rw [change, sum_blocks, eqn_eq, map_mul (frame _), mul_assoc, frame_mul_filt, mul_assoc]

theorem change_mem (a z b c) (h : 𝕜.Has z) : S.change a z b c ∈ 𝕜 := by
  have v (i j) : (z i).vec j ∈ 𝕜 := by induction j using Fin.lastCases with | last => simp | cast j => exact h ⟨i, j⟩
  have o (j k) : (1 : Mat Cl) j k ∈ 𝕜 := (filt_int 𝕜 none j k).1.1
  rw [change, S.blocks_apply]; refine ite_mem.2 ⟨fun _ => ?_, by simp⟩
  obtain _ | i := S.kind (S.pr b)
  · exact o ..
  rw [cocycle]; split_ifs
  · rw [Matrix.mul_apply]; refine sum_mem fun j _ => mul_mem (𝕜.algebraMap_mem (flipMat i (a i) _ j)) ?_
    rw [hodge_apply]; split_ifs <;> simp [v, sub_mem]
  · exact mul_mem (by rw [Hs.factor, Hs.form_apply]; exact sum_mem fun j _ => 𝕜.field.smul_mem (v i j)) (o ..)

theorem change_scalar [DecidableEq ι] (a : LocalGL₂) (z b c) {t : ℚ_[ℓ]} (h : ∀ i ∈ S.block b, (a i).1 = t • 1) :
    S.change a z b c = (S.block b).elim 1 ![t⁻¹, t] • (1 : Matrix ι ι Cl) b c := by
  refine (S.blocks_scalar ((S.block b).elim 1 ![t⁻¹, t] • 1) (fun j y => ?_) c).trans (by simp [Matrix.one_apply])
  simp only [Formal.block] at h y ⊢; generalize S.kind (S.pr b) = o at h y
  obtain _ | i := o
  · simp [cocycle, Matrix.one_apply]
  specialize h i rfl
  obtain rfl | rfl := zero_or_one i
  · have n : t ≠ 0 := left_ne_zero_of_smul (h ▸ (a 0).ne_zero)
    have : (a 0)⁻¹.1 = t⁻¹ • 1 := Units.inv_eq_of_mul_eq_one_right (by simp [h, n])
    have : twist 0 (a 0) = t⁻¹ • 1 := by ext j k; rw [twist_zero, this]; by_cases e : k = j <;> simp [e, Ne.symm, Algebra.algebraMap_eq_smul_one, -map_inv₀]
    simp [inType_some] at y; simp [cocycle, this, hodge_apply, y]
  · simp [cocycle, Hs.factor, Hs.form_apply, h, Matrix.one_apply]

theorem change_le (a : LocalGL₂) (z : Fin 2 → Hs m) (b c) {i} (e : S.block b = some i) (h : ∀ j k, ‖(a i).1 j k‖₊ ≤ B ∧ ‖(a i)⁻¹.1 j k‖₊ ≤ B) :
    ‖S.change a z b c‖₊ ≤ B * height (z i) := by
  rw [change, S.blocks_apply, show S.kind _ = _ from e, cocycle]; split_ifs with _ o
  · subst o; exact nnnorm_le_iff.1 (nnnorm_mul_le (nnnorm_le_iff.2 fun j k => by rw [twist_zero, nnnorm_algebraMap']; exact (h ..).2) (hodge_le ..)) ..
  · rw [Matrix.smul_apply, nnnorm_smul]
    exact mul_le_of_le_of_le_one (Hs.nnnorm_form_le fun j => mul_le_mul' (h ..).1 (Hs.vec_le_height ..)) (filt_int ⊥ none ..).1.2
  · simp

end Dieudonne

end SteinbergForms.Deform.Shell
