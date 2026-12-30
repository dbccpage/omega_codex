import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.SubquotientComplexes

noncomputable section
namespace SteinbergForms.Cycle.Split
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass

variable {Ω : Lin} {m n E : Type} [AddCommGroup E] {ε δ : ℝ} {U : Set Site} {P Q : ℕ → Prop}

theorem app_fun_smul (f : Mat m n) (c : ℤ) (v : m → E) : (f.app fun x => c • v x) = c • f.app v := map_zsmul f.app c v

theorem map_app [Finite m] (r : Ω.Map m m) (f : Mat n n) (v : m → n → Ω.M) (x y) : r (fun x => f.app (v x) y) x = f.app (fun y => r (v · y) x) y := by
  simpa [f.app_pi] using (congrFun (f.app_natural (AddMonoidHomClass.toAddMonoidHom r) (fun y x => v x y) y) x).symm

namespace Cx
variable (X : Cx m) (Y : Cx n)

theorem d_sign (v : m → E) (y) : X.d.app (fun x => (-1 : ℤ) ^ X.deg x • v x) y = -((-1 : ℤ) ^ X.deg y • X.d.app v y) :=
  (Along.congr X.along (w := -((-1 : ℤ) ^ X.deg y • v)) fun x e => by simp [e, pow_succ]).trans (by rw [map_neg, map_zsmul]; rfl)

def prod : Cx (m × n) where
  d := .of (fun v p => X.d.app (fun x => v (x, p.2)) p.1 + (-1 : ℤ) ^ X.deg p.1 • Y.d.app (fun y => v (p.1, y)) p.2) (by simp [Mat.app_natural])
  deg p := X.deg p.1 + Y.deg p.2
  sq v := by ext p; simp [Mat.app_fun_add, app_fun_smul, d_sign, X.d.app_comm Y.d]
  along H v p h := by
    rw [Mat.of_app]
    exact add_mem (X.along H _ _ fun x e => h _ (by grind)) (zsmul_mem (Y.along H _ _ fun y e => h _ (by grind)) _)

theorem prod_d (v : m × n → E) (p) :
    (X.prod Y).d.app v p = X.d.app (fun x => v (x, p.2)) p.1 + (-1 : ℤ) ^ X.deg p.1 • Y.d.app (fun y => v (p.1, y)) p.2 := by simp [prod]

@[simp] theorem prod_deg (p) : (X.prod Y).deg p = X.deg p.1 + Y.deg p.2 := rfl

theorem prod_along {R R'} (a : Along X.d R) (b : Along Y.d R') : Along (X.prod Y).d fun p q => R p.1 q.1 ∧ p.2 = q.2 ∨ p.1 = q.1 ∧ R' p.2 q.2 :=
  fun H v p h => X.prod_d Y v p ▸ add_mem (a H _ _ fun x e => h (x, p.2) (.inl ⟨e, rfl⟩)) (zsmul_mem (b H _ p.2 fun y e => h (p.1, y) (.inr ⟨rfl, e⟩)) _)

variable [Fintype m] [Fintype n] {A B : Ω.Sub m} {A' B' : Ω.Sub n}

def rest (r : Ω.Map m m) : Ω.Map m m := 1 - .ofMat X.d * r - r * .ofMat X.d

theorem rest_apply (r : Ω.Map m m) (v) : X.rest r v = v - X.d.app (r v) - r (X.d.app v) := rfl

def Lowers (r : Ω.Map m m) : Prop := ∀ P v, r ((X.pr P).app v) = (X.pr fun k => P (k + 1)).app (r v)

omit [Fintype m] in
theorem sign_eq (v : m → E) : (fun x => (-1 : ℤ) ^ X.deg x • v x) = (X.pr Even).app v - (X.pr (¬Even ·)).app v := by
  ext x; by_cases e : Even (X.deg x) <;> simp [-Nat.not_even_iff_odd, degreeProjection_app, neg_one_pow_eq_ite, e]

variable {X} in
theorem IsSub.sign (a : X.IsSub A) {v} (h : v ∈ A) : (fun x => (-1 : ℤ) ^ X.deg x • v x) ∈ A := X.sign_eq v ▸ sub_mem (a.pr _ h) (a.pr _ h)

variable {X} in
theorem Lowers.sign {r : Ω.Map m m} (h : X.Lowers r) (v : m → Ω.M) (y) : r (fun x => (-1 : ℤ) ^ X.deg x • v x) y = -((-1 : ℤ) ^ X.deg y • r v y) := by
  rw [sign_eq, map_sub, h, h]
  by_cases e : Even (X.deg y) <;> simp [-Nat.not_even_iff_odd, degreeProjection_app, neg_one_pow_eq_ite, Nat.even_add_one, e]

variable [Tensor Ω] [Complete Ω] [IsRich Ω]

theorem exists_homotopy {C : Class Ω} (c : Roomy C) (x : C A) (y : C B) (a : X.IsSub A) (b : X.IsSub B) :
    ∃ r, C.HasMap r ∧ X.Lowers r ∧ (∀ v, r v ∈ A) ∧ (∀ v ∈ B, r v = 0) ∧ ∀ P, exc (A ⊓ X.only P) ((X.rest r).preimage B) ≤ X.coh A B P := by
  classical
  obtain ⟨s, cs, sa, sb, sd⟩ := c.exists_section (.ofMat X.d) x y
  let r : Ω.Map m m := ∑ k ∈ Finset.univ.image X.deg, .ofMat (X.pr (· = k)) * s * .ofMat (X.pr (· = k + 1))
  have e (v x) : r v x = s ((X.pr (· = X.deg x + 1)).app v) x := by simp [r, degreeProjection_app]
  have cr : C.HasMap r := .sum fun _ _ => .comp (.comp (.ofMat _) cs) (.ofMat _)
  have low : X.Lowers r := fun P v => funext fun x => by
    rw [degreeProjection_app, e, e, degreeProjection_comp]
    split_ifs with h
    · congr 4; grind
    · rw [show Mat.app _ v = 0 by ext; simp [degreeProjection_app]; grind]; simp
  have ra (v) : r v ∈ A := by rw [Lin.Map.sum_apply]; exact sum_mem fun _ _ => a.pr _ (sa _)
  have rb (v) (h : v ∈ B) : r v = 0 := funext fun x => by rw [e, sb _ (b.pr _ h)]
  have rd (v) (h : v ∈ A) : X.d.app v - X.d.app (r (X.d.app v)) ∈ B := by
    nth_rw 1 [show v = ∑ k ∈ Finset.univ.image X.deg, (X.pr (· = k)).app v by ext; simp [degreeProjection_app]]
    rw [Lin.Map.sum_apply, map_sum, map_sum, ← Finset.sum_sub_distrib]
    exact sum_mem fun k _ => by simpa [pr_app_d_app] using b.pr (· = k + 1) (sd _ (inr (Lin.Map.mem_image.2 ⟨_, a.pr (· = k) h, rfl⟩)))
  clear_value r
  refine ⟨r * (1 - r * .ofMat X.d), cr.comp (.sub .one (cr.comp (.ofMat _))), fun P v => ?_, fun _ => ra _, fun v h => by simp [rb, h, b.d], fun P => ?_⟩
  · have := X.pr_app_d_app (P := fun k => P (k - 1)) v
    simp only [add_tsub_cancel_right] at this
    simp [← this, low _]
  refine ((X.nearly_coh A B P).comp (1 - r * .ofMat X.d)).excess_le_of_nearly fun v h k => ?_
  have := low (fun k => P (k - 1)) (X.d.app v)
  simp only [pr_app_d_app, add_tsub_cancel_right, X.mem_only.1 h.2] at this
  obtain ⟨u, p, q⟩ := k (sub_mem h.1 (ra _)) (by simp [← this, X.mem_only.1 h.2]) (by simpa using rd v h.1)
  have z := rb _ q
  rw [map_sub, sub_eq_zero] at z
  rw [Lin.Map.mem_preimage, rest_apply, Lin.Map.mul_apply, z]
  convert add_mem q (rd u p) using 1; simp; abel

omit [IsRich Ω] in
theorem quotRank_tensor_le_mul (a : On U A) (b : On U B) (a' : On Uᶜ A') (b' : On Uᶜ B') : exc (A.tens A') (B.left n ⊔ B'.right m) ≤ exc A B * exc A' B' := by
  refine (excess_mono₃ le_rfl (d := (A ⊓ B).tens A' ⊔ A.tens (A' ⊓ B')) (sup_le_sup (fun _ => by simp +contextual) fun _ => by simp +contextual)).trans ?_
  rw [excess_of_ge₂ (sup_le (fun _ => by simp +contextual) fun _ => by simp +contextual),
    rk_tens_sup_tens (by sites) (by sites) (by sites) inf_le_left inf_le_left, GaussianFoundations.rk_tens (by sites), excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, sub_sub_cancel]

theorem coh_prod (a : X.IsSub A) (b : X.IsSub B) (a' : Y.IsSub A') (b' : Y.IsSub B') (sa : (X.prod Y).IsSub (A.tens A'))
    (sb : (X.prod Y).IsSub (B.left n ⊔ B'.right m)) (u : ¬U.Countable) (u' : ¬Uᶜ.Countable) (oa : On U A) (ob : On U B) (oa' : On Uᶜ A') (ob' : On Uᶜ B')
    (j k l) : (X.prod Y).coh (A.tens A') (B.left n ⊔ B'.right m) (· < l) ≤ X.coh A B (· < l) * Y.coh A' B' (· < l) ∧ (j + k ≤ l →
      (X.prod Y).coh (A.tens A') (B.left n ⊔ B'.right m) (· < j + k) ≤
        X.coh A B (· < j) * Y.coh A' B' (· < l) + X.coh A B (· < l) * Y.coh A' B' (· < k)) := by
  obtain ⟨r, cr, low, ra, rb, rc⟩ := X.exists_homotopy (roomy_on u) oa ob a b
  obtain ⟨s, cs, -, sa', sb', sc⟩ := Y.exists_homotopy (roomy_on u') oa' ob' a' b'
  have hr : On U (X.rest r).graph := Class.HasMap.sub (.sub .one (.comp (.ofMat _) cr)) (cr.comp (.ofMat _))
  have hs : On Uᶜ (Y.rest s).graph := Class.HasMap.sub (.sub .one (.comp (.ofMat _) cs)) (cs.comp (.ofMat _))
  change On _ _ at cr cs
  set T := A.tens A'; set N := B.left n ⊔ B'.right m; set Z := X.prod Y
  have step (R : Ω.Map _ _) (t : ∀ v ∈ T, R v ∈ T) (z : ∀ v ∈ N, R v ∈ N) (v) (p : v ∈ T) (q : Z.d.app v ∈ N)
      (h : Z.rest R v ∈ T → Z.d.app (Z.rest R v) ∈ N → Z.rest R v ∈ N ⊔ T.map Z.d) : v ∈ N ⊔ T.map Z.d := by
    have := h (sub_mem (sub_mem p (sa.d (t v p))) (t _ (sa.d p))) (by simpa [rest_apply] using sub_mem q (sb.d (z _ q)))
    simpa [rest_apply] using add_mem (add_mem this (inl (z _ q))) (inr (mem_map.2 ⟨_, t v p, rfl⟩))
  have e₁ (v) : Z.rest (r.left n) v = (X.rest r).left n v := by
    ext p; simp [Z, rest_apply, prod_d, ← Pi.add_def, low.sign, map_app r Y.d]; abel
  let R : Ω.Map (m × n) (m × n) := .pi fun x => (-1 : ℤ) ^ X.deg x • s
  have e₂ (v) : Z.rest R v = (Y.rest s).right m v := by
    ext p; simp [Z, R, -zsmul_eq_mul, rest_apply, prod_d, d_sign, ← Pi.add_def, ← Pi.smul_def, map_app s X.d, smul_smul, ← mul_pow]; abel
  let K := ((X.rest r).preimage B).left n ⊔ ((Y.rest s).preimage B').right m
  have key (P) : Z.coh T N P ≤ exc (T ⊓ Z.only P) K := (nearly_subset_quotRank _ _).excess_le_of_nearly fun v h k => by
    refine step (r.left n) (fun v h => ?_) (fun v => map_mem_sup (f := AddMonoidHomClass.toAddMonoidHom (r.left n)) (fun h => ?_) fun h => ?_) v h.1.1 h.2
      fun p q => step R (fun v h => ?_) (fun v => map_mem_sup (f := AddMonoidHomClass.toAddMonoidHom R) (fun h => ?_) fun h => ?_) _ p q fun _ _ => inl ?_
    · exact mem_tens.2 ⟨by simp [ra], by simpa using left_mem (f := r) (by sites) (mem_tens.1 h).2⟩
    · simp [rb _ (mem_left.1 h _)]
    · simpa using left_mem (f := r) (by sites) (mem_right.1 h)
    · refine mem_tens.2 ⟨fun y => ?_, fun x => by simpa [R, -zsmul_eq_mul, ← Pi.smul_def] using zsmul_mem (sa' _) _⟩
      simpa [R, -zsmul_eq_mul] using a.sign (left_mem (f := s) (by sites) (mem_tens.1 h).1 y)
    · exact mem_left.2 fun y => by simpa [R, -zsmul_eq_mul] using b.sign (left_mem (f := s) (by sites) (mem_left.1 h) y)
    · simp [R, -zsmul_eq_mul, sb' _ (mem_right.1 h _)]
    rw [e₁, e₂]
    refine map_mem_sup (f := AddMonoidHomClass.toAddMonoidHom ((Y.rest s).right m * (X.rest r).left n)) (fun {v} h => ?_) (fun h => ?_) (k h.1)
    · simpa using left_mem (f := Y.rest s) (by sites) fun y => Lin.Map.mem_preimage.1 (mem_left.1 h y)
    · simpa using left_mem (f := X.rest r) (by sites) (mem_right.1 h)
  have le (P Q) : exc ((A ⊓ X.only P).tens (A' ⊓ Y.only Q)) K ≤ X.coh A B P * Y.coh A' B' Q :=
    (quotRank_tensor_le_mul (U := U) (by unfold only; sites) (by sites) (by unfold only; sites) (by sites)).trans (mul_le_mul (rc P) (sc Q) (by simp) (by simp))
  have mem {P Q : ℕ → Prop} {v} (h : v ∈ T) (z : ∀ p, v p = 0 ∨ P (X.deg p.1) ∧ Q (Y.deg p.2)) : v ∈ (A ⊓ X.only P).tens (A' ⊓ Y.only Q) := by
    classical
    rw [← tens_inf_tens]; refine Lin.Sub.mem_inf.2 ⟨h, ?_⟩
    simp only [mem_tens, mem_only, funext_iff, degreeProjection_app]
    constructor <;> intro _ _ <;> split_ifs <;> grind only
  have deg {l v} (h : v ∈ T ⊓ Z.only (· < l)) (p) : v p = 0 ∨ X.deg p.1 + Y.deg p.2 < l := by
    have := congrFun (Z.mem_only.1 h.2) p
    simp only [Z, degreeProjection_app, prod_deg] at this; grind only
  refine ⟨(key _).trans (.trans (excess_mono₃ (fun v h => mem h.1 fun p => (deg h p).imp_right (by omega)) le_rfl) (le _ _)),
    fun _ => (key _).trans (.trans (excess_mono₃ (fun v h => ?_) le_rfl) ((excess_sup_le₂ ..).trans (add_le_add (le _ _) (le _ _))))⟩
  have t : ((X.pr (· < j)).left n).app v ∈ T := mem_tens.2 ⟨fun y => by simpa using a.pr _ ((mem_tens.1 h.1).1 y),
    fun x => by by_cases l : X.deg x < j <;> simp [degreeProjection_app, l, (mem_tens.1 h.1).2]⟩
  rw [sup_comm]
  refine mem_sup_iff.2 ⟨_, mem t fun p => ?_, mem (sub_mem (H := T) h.1 t) fun p => ?_⟩ <;> rcases deg h p with z | z <;>
    by_cases l : X.deg p.1 < j <;> simp [degreeProjection_app, l, z] <;> right <;> omega

end Cx
end SteinbergForms.Cycle.Split
