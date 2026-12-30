import Gln.Reciprocity.FontaineMazur.Automorphy.Hecke.Blocks
import Gln.Reciprocity.FontaineMazur.Automorphy.Hecke.RaisingLowering

noncomputable section

open NumberField Finset
open scoped Classical

namespace FontaineMazurTheory.Automorphy.Hecke

variable {K : Type} [Field K] [NumberField K] {v : Place K} {k l n N : ℕ} {a : Place K → Fin n → ℂ} {s D : ℝ} {F : G K (k + l) → ℂ}

open Geometry Matrix in
theorem degree_levi (m : G K k × G K l) : degree (levi m) = degree m.1 + degree m.2 := by
  simp only [degree_eq_neg_logIdeleNorm_det, levi_val, det_glue, det_fromBlocks_zero₂₁, logIdeleNorm_mul₃ (isUnits_det_units _) (isUnits_det_units _), neg_add]

theorem single_levi (x : Local v k) (y : Local v l) : single v (levi (x, y)) = levi (single v x, single v y) := by
  have h1 (m : G K k × G K l) : infinite (levi m) = levi (infinite m.1, infinite m.2) := map_levi _ _
  have h2 (w : Place K) (m : G K k × G K l) : component w (levi m) = levi (component w m.1, component w m.2) := map_levi _ _
  exact ext_components (by simp [h1, Prod.mk_one_one]) fun w => by
    rcases eq_or_ne w v with rfl | ne <;> simp [component_single_ne, Prod.mk_one_one, *]

theorem single_shear (x : Matrix (Fin k) (Fin l) (v.adicCompletion K)) :
    single v (shear x) = shear (x.map fun y => ((0, AutomorphicRepresentationsGL.upd v 0 y) : Adele K)) := by
  refine ext_components ?_ fun w => ?_
  · rw [infinite_single, infinite, map_shear, ← shear_zero]; rfl
  rcases eq_or_ne w v with rfl | ne
  · rw [component_single, component, map_shear]; exact congrArg _ (Matrix.ext fun _ _ => (AutomorphicRepresentationsGL.ev_update_self ..).symm)
  · rw [component_single_ne ne, component, map_shear, ← shear_zero]
    exact congrArg _ (Matrix.ext fun _ _ => (AutomorphicRepresentationsGL.ev_update_ne ne 0 _).symm)

def FixedByRadical (k : ℕ) (s : ℝ) (F : G K n → ℂ) : Prop :=
  s = 1 ∧ (∀ x g, F (radical k x * g) = F g) ∨ s = -1 ∧ ∀ x g, F (dual (radical k x) * g) = F g

protected theorem FixedByRadical.act (h : FixedByRadical k s F) (t) : FixedByRadical k s (act t F) := by
  refine h.imp (.imp_right ?_) (.imp_right ?_) <;> intro h x g <;> simp only [act_left, h]

protected theorem FixedByRadical.dual (h : FixedByRadical k s F) : FixedByRadical k (-s) fun g => F (dual g) := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  exacts [.inr (by simp [h]), .inl (by simp [h])]

def descend (s : ℝ) (F : G K (k + l) → ℂ) (m : G K k × G K l) : ℂ :=
  Real.exp (s * (l * degree m.1 - k * degree m.2) / 2) * F (levi m)

def both (t : Alg (G K k)) (t' : Alg (G K l)) : Alg (G K k × G K l) := push (.inl _ _) t * push (.inr _ _) t'

theorem act_both (t : Alg (G K k)) (t' : Alg (G K l)) (f : G K k × G K l → ℂ) (m : G K k × G K l) :
    act (both t t') f m = act t (fun x => act t' (fun y => f (x, y)) m.2) m.1 := by
  conv_rhs => rw [← mul_one m.1, ← mul_one m.2]; simp only [act_left]
  simp only [both, map_mul, Module.End.mul_apply, act_push, MonoidHom.inl_apply, MonoidHom.inr_apply, Prod.mul_def, mul_one]

private theorem commute_blocks (t : Alg (G K k)) (t' : Alg (G K l)) :
    Commute (push (.inr _ _) t') (push (.inl (G K k) (G K l)) t) := (commute_push MonoidHom.commute_inl_inr t t').symm

private theorem descend_complete (h : FixedByRadical k s F) (hF : IsSpherical N F) (hv : ¬Divides v N) (m : ℕ) :
    descend s (act (push (single v) (complete v (k + l) m)) F) =
      act (∑ p ∈ antidiagonal m, both (push (single v) (complete v k p.1)) (push (single v) (complete v l p.2))) (descend s F) := by
  ext g
  have move (g : G K k × G K l) (x) : ∃ X, levi g * single v (shear x) = radical k X * levi g := by
    rw [single_shear, levi_mul_shear, shear_eq_radical]; exact ⟨_, rfl⟩
  have split : Splits s fun y => F (levi g * single v y) := by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · refine splits_upper (hF.fixed hv _) fun x y => ?_
      obtain ⟨X, e⟩ := move g x
      rw [map_mul, ← mul_assoc, e, mul_assoc, h]
    · refine splits_lower (hF.fixed hv _) fun x y => ?_
      obtain ⟨X, e⟩ := move (dual g.1, dual g.2) x
      replace e := congrArg dual e
      simp only [← dual_levi, map_mul, dual_dual, dual_single] at e
      rw [map_mul, ← mul_assoc, e, mul_assoc, h]
  rw [descend, act_push, split m, mul_sum, map_sum, LinearMap.sum_apply, Finset.sum_apply]
  refine sum_congr rfl fun p _ => ?_
  simp only [act_both, act_push, ← act_const_mul]
  refine hasMass_complete.act_congr fun x hx => hasMass_complete.act_congr fun y hy => ?_
  simp only [one_mul, descend, single_levi, ← map_mul, Prod.mul_def, degree_mul, degree_single, hx.2, hy.2]
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 3; push_cast; ring

private theorem descend_sublattices (h : FixedByRadical k s F) (hF : IsSpherical N F) {e : Place K →₀ ℕ}
    (he : ∀ v, Divides v N → e v = 0) : descend s (act (sublattices (k + l) e) F) =
      act (∑ p ∈ antidiagonal e, both (sublattices k p.1) (sublattices l p.2)) (descend s F) := by
  induction e using ideal_induction with
  | zero => simp [both]
  | step v m e z hm ih =>
    have he' (w) (hw : Divides w N) : e w = 0 := Nat.eq_zero_of_add_eq_zero_left (he w hw)
    rw [sublattices_step z, map_mul, Module.End.mul_apply, descend_complete (h.act _) (hF.act (sublattices_mem he'))
      (by simpa [hm] using he v), ih he', ← Module.End.mul_apply, ← map_mul, sum_antidiagonal_step z, sum_mul_sum]
    refine congrArg (act · _) (sum_congr rfl fun i _ => sum_congr rfl fun p hp => ?_)
    rw [← mem_antidiagonal.1 hp, Finsupp.add_apply, add_eq_zero] at z
    simp only [sublattices_step z.1, sublattices_step z.2, both, map_mul]
    exact (commute_blocks _ _).mul_mul_mul_comm _ _

private theorem exchange {σ R : Type} [DecidableEq σ] [Semiring R] (A B C D : MvPowerSeries σ R) (h : ∀ i j, Commute (B i) (C j)) (e : σ →₀ ℕ) :
    ∑ p ∈ antidiagonal e, (∑ q ∈ antidiagonal p.1, A q.1 * B q.2) * ∑ q ∈ antidiagonal p.2, C q.1 * D q.2 =
      ∑ p ∈ antidiagonal e, (∑ q ∈ antidiagonal p.1, A q.1 * C q.2) * ∑ q ∈ antidiagonal p.2, B q.1 * D q.2 := by
  have comm : Commute B C := MvPowerSeries.ext fun e => by
    rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, Finsupp.sum_antidiagonal_swap e fun i j => B.coeff i * C.coeff j]
    exact sum_congr rfl fun _ _ => h _ _
  simpa only [MvPowerSeries.coeff_mul] using! congrArg (MvPowerSeries.coeff e) (comm.mul_mul_mul_comm A D)

theorem descend_graded (h : FixedByRadical k s F) (ha : Omits N a) (hF : IsSpherical N F) (e : Place K →₀ ℕ) :
    descend s (act (graded (k + l) a e) F) = act (∑ p ∈ antidiagonal e, both (graded k a p.1) (graded l a p.2)) (descend s F) := by
  induction n generalizing e with
  | zero =>
    by_cases he : e = 0
    · simp [he, both]
    rw [sum_eq_zero fun p hp => ?_]
    · ext; simp [graded, he, descend]
    rw [← mem_antidiagonal.1 hp, add_eq_zero, not_and_or] at he
    rcases he with he | he <;> simp [graded, both, he]
  | succ n ih =>
    have ex := exchange (fun e => push (.inl (G K k) (G K l)) (power (a · 0) e • sublattices k e))
      (fun e => push (.inr _ _) (power (a · 0) e • sublattices l e)) (fun e => push (.inl _ _) (graded k (fun v i => a v i.succ) e))
      (fun e => push (.inr _ _) (graded l (fun v i => a v i.succ) e)) (fun _ _ => commute_blocks _ _) e
    conv_rhs at ex => simp only [← map_mul, ← map_sum, smul_mul_assoc]
    simp only [both, graded]
    rw [← ex]
    ext m
    rw [descend, map_sum, map_sum, LinearMap.sum_apply, LinearMap.sum_apply, Finset.sum_apply, Finset.sum_apply, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_congr rfl (g := fun q => power (a · 0) p.1 • both (sublattices k q.1) (sublattices l q.2)) fun q hq => by
      rw [map_smul, map_smul, smul_mul_smul_comm, ← power_add, mem_antidiagonal.1 hq, both], ← smul_sum, smul_mul_assoc]
    simp only [map_smul, map_mul, LinearMap.smul_apply, Pi.smul_apply, Module.End.mul_apply, smul_eq_mul]
    rw [mul_left_comm, mul_eq_mul_left_iff, or_iff_not_imp_right]
    intro z
    rw [← descend, descend_sublattices (h.act _) (hF.act (graded_mem (ha.comp _) _))
      (fun v hv => not_imp_comm.1 (power_eq_zero (b := (a · 0)) (congrFun (ha v hv) 0)) z), ih (ha.comp _)]
    rfl

theorem hasSum_raise_raise {f : G K k → G K l → ℂ} (hf : ∀ x y, f x y ≠ 0 → degree x + degree y ≤ D) (a : Place K → Fin n → ℂ) (g h) :
    HasSum (fun e => ∑ p ∈ antidiagonal e, act (graded k a p.1) (fun x => act (graded l a p.2) (f x) h) g)
      (raise a (fun x => raise a (f x) h) g) := by
  have inner (x) : DegreeLE (D - degree x) (f x) := fun y ne => by linarith [hf x y ne]
  refine hasSum_antidiagonal (f := fun e e' => act (graded k a e) (fun x => act (graded l a e') (f x) h) g)
    (below K (D - degree h - degree g)) (fun e he e' => ?_)
    (fun e => hasSum_act (graded k a e) (fun x => hasSum_raise (inner x) a h) g)
    (hasSum_raise (D := D - degree h) (fun x ne => by linarith [(inner x).raise a h ne]) a g)
  exact DegreeLE.act_eq_zero (fun x ne => by linarith [(inner x).act_shell (exists_hasMass_graded l a e').choose_spec h ne])
    (exists_hasMass_graded k a e).choose_spec he

theorem raise_swap {f : G K k → G K l → ℂ} (hf : ∀ x y, f x y ≠ 0 → degree x + degree y ≤ D) (a : Place K → Fin n → ℂ) (g h) :
    raise a (fun x => raise a (f x) h) g = raise a (fun y => raise a (f · y) g) h :=
  (hasSum_raise_raise hf a g h).unique <| (hasSum_raise_raise (fun y x ne => (add_comm ..).trans_le (hf x y ne)) a h g).congr_fun
    fun _ => sum_equiv (.prodComm _ _) (by simp [add_comm]) fun _ _ => act_swap ..

theorem lower_swap {f : G K k → G K l → ℂ} (hf : ∀ x y, f x y ≠ 0 → D ≤ degree x + degree y) (a : Place K → Fin n → ℂ) (g h) :
    lower a (fun x => lower a (f x) h) g = lower a (fun y => lower a (f · y) g) h := by
  simp only [lower_eq]
  exact raise_swap (D := -D) (fun x y ne => by linarith [hf _ _ ne, degree_dual x, degree_dual y]) a _ _

theorem descend_raise (h : FixedByRadical k s F) (ha : Omits N a) (hD : DegreeLE D F) (hF : IsSpherical N F) (m : G K k × G K l) :
    descend s (raise a F) m = raise a (fun x => raise a (fun y => descend s F (x, y)) m.2) m.1 := by
  refine ((hasSum_raise hD a (levi m)).mul_left _).unique <| (hasSum_raise_raise (D := D)
    (fun x y ne => (degree_levi (x, y)).ge.trans (hD _ (right_ne_zero_of_mul ne))) a _ _).congr_fun fun e => ?_
  rw [← descend, descend_graded h ha hF]
  simp only [map_sum, LinearMap.sum_apply, Finset.sum_apply, act_both]; rfl

theorem descend_lower (h : FixedByRadical k s F) (ha : Omits N a) (hD : DegreeGE D F) (hF : IsSpherical N F) (m : G K k × G K l) :
    descend s (lower a F) m = lower a (fun x => lower a (fun y => descend s F (x, y)) m.2) m.1 := by
  have flip (s : ℝ) (F : G K (k + l) → ℂ) (m) : descend s (fun g => F (dual g)) m = descend (-s) F (dual m.1, dual m.2) := by
    simp only [descend, dual_levi, degree_dual]; congr 3; ring
  simp only [lower_eq, flip, descend_raise h.dual ha hD.dual hF.dual, neg_neg]

end FontaineMazurTheory.Automorphy.Hecke
