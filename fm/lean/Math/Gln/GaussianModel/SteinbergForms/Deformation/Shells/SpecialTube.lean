import Gln.GaussianModel.SteinbergForms.Deformation.Shells.TubeEquations

noncomputable section

namespace SteinbergForms.Deform.Shell

open Abelian SteinbergRankThree.Half Filter IsUltrametricDist Topology Matrix
open scoped NNReal Matrix.Norms.Elementwise

variable [Datum] {ι : Type} [Fintype ι] {x : ι → Cl} {B : ℝ≥0} {k : ℕ}

theorem inBall_vertex {z : Hs m} (h : z ∈ region (Hs m) 0) {i Y} : InBall i z 1 Y ↔ ∀ r j : Fin n, ‖Y r j‖₊ ≤ lev (excess i r) := by
  have A : Adapted z 1 1 (stair (some 1) ·) := ⟨by simpa [dim] using (isStair (some 1)).rising, by simp,
    fun j => by rw [stair, coe_div]; simp [Hs.nnnorm_vec_eq_one h], fun a j => by rw [stair, coe_div]; simp [Lam.mem_region_zero.1 h, nnnorm_le_pi_nnnorm]⟩
  refine A.inBall_iff.trans (forall₂_congr fun r j => ?_)
  have s (j : Fin n) : stair (some 1) j = 0 := coe_div j
  have t : stair (some 0) r = r := by rw [stair, coe_div, sub_zero]
  rw [inv_one, map_one, mul_one]; congr! 2
  obtain rfl | rfl := zero_or_one i <;> simp [rad, excess, s, t, mean_zero, cyclo]; ring

theorem excess_mem (i : Fin 2) (r c : Fin n) : stair i r - stair i (r - pivot i + c) + (c - pivot i) * (1 - i.1) + excess i r ∈
    Set.Ioc (excess i (r - pivot i + c) - 1) (excess i (r - pivot i + c)) := by
  have h := (isStair (some 1)).rising
  have s : StrictMono (mean (stair (some 1) ·)) := strictMono_int_of_lt_succ fun k =>
    (lt_add_of_pos_right _ (by have := pos; simp only [dim]; positivity)).trans_le (h.mean_gap k)
  have k {a b : ℤ} (x : a ≤ b) (y : b < a + n) := And.intro (s.monotone x) ((s y).trans_eq (h.mean_period a))
  simp only [dim, Nat.cast_one] at k
  have := n_eq
  obtain rfl | rfl := zero_or_one i <;> simp only [excess, mean_zero, pivot] <;> norm_num
  · have := k (a := r - m + c) (b := r) (by omega) (by omega); constructor <;> linarith
  · have := k (a := r) (b := r + c) (by omega) (by omega); constructor <;> linarith

theorem one_lt_excess {o k} (h : InType o k) : 1 < excess o k := lt_sub_iff_add_lt'.2 ((isStair o).lt_mean h)

theorem smul_eq_of_eigen {g : GL (Fin n) ℚ_[ℓ]} {z : Hs m} {c} (h : ∀ j, z.form (g.1 j) = c * z.vec j) : g • z = z := by
  obtain rfl : z.factor g = c := by simpa using! h (.last m)
  ext j; simp [Hs.vec_smul, h]

theorem Formal.nnnorm_ev_lg_le (S : Formal ι) (l : ‖x‖₊ ≤ lev 1) (b) : ‖ev (S.lg b) x‖₊ ≤ ‖x‖₊ := by
  refine (GaussLe.sum fun c _ => typical_induction (P := fun d c => ‖c‖₊ * ‖x‖₊ ^ d.degree ≤ ‖x‖₊) (by simp) fun i => ?_).ev_le le_rfl
  grw [S.coef_le, Finsupp.degree_single, pow_le_pow_of_le_one zero_le (l.trans (lev_le_one.2 zero_le_one)) (Nat.lt_pow_self (Fact.out : Nat.Prime ℓ).one_lt),
    pow_succ, ← mul_assoc, ← mul_pow]
  exact mul_le_of_le_one_left' (pow_le_one' ((le_inv_mul_iff₀ ell_pos).1 (by rwa [mul_one, ← lev_one])) _)

namespace Frobenius

variable (S : Frobenius ι)

theorem iterate_pull {p f} (h : f ∈ Submodule.span Cl (S.lg '' {b | S.pr b = p})) (k) : (S.φ.iterate k).pull f = S.π p ^ k • f := by
  have : S.φ.pull f = S.π p • f := LinearMap.eqOn_span (f := S.φ.pull.toLinearMap) (g := S.π p • LinearMap.id (R := Cl) (M := MvPowerSeries ι Cl)) (by rintro _ ⟨b, rfl, rfl⟩; exact S.pull_formalLog b) h
  induction k with
  | zero => simp [Germ.iterate]
  | succ k e => rw [Germ.iterate, Function.iterate_succ_apply', Germ.comp_pull, this, map_smul, ← Germ.iterate, e, pow_succ', mul_smul]

theorem ev_iterate (l : ‖x‖₊ < 1) (k b) : ev (S.lg b) ((S.φ.iterate k).ev x) = S.val k x (S.pr b) (S.emb b) (S.col b) := by
  rw [← (S.isInt.iterate k).ev_pull (S.L_mem ..) l, S.iterate_pull (Submodule.subset_span ⟨b, rfl, rfl⟩), ev_smul, val]

theorem iterate_lt (l : ‖x‖₊ < 1) : ‖(S.φ.iterate k).ev x‖₊ < lev 1 ↔ ∀ b, ‖x b‖₊ ^ S.q ^ k < lev 1 := by
  simp only [pi_nnnorm_lt_iff lev_pos, lt_congr (S.iterate_near l ..), nnnorm_pow]

end Frobenius

namespace Dieudonne

variable (S : Dieudonne ι)

theorem exists_special (i) : ∃ y ∈ region (Hs m) 0, (∀ (γ : D'ˣ) x, γ.1 = ofM x → unitMat γ i • y = y) ∧
    ∀ j l : Fin n, InType (some i) l → (hodge i y * (S.V i).1) j l = (S.V i).1 j l := by
  have E := S.isEigen i
  generalize S.V i = V at E
  obtain rfl | rfl := zero_or_one i
  · obtain ⟨y, r, c, o, e⟩ := E.row (.last m)
    replace o := nnnorm_ne_zero_iff.1 (ne_zero_of_eq_one o)
    have k (A : Mat Cl) (j) : (V⁻¹.1 * A) (.last m) j = c * (y.vec ᵥ* A) j := by rw [mul_apply_eq_vecMul, e, smul_vecMul]; rfl
    refine ⟨y, r, fun γ x h => (inv_smul_eq_iff.1 (smul_eq_of_eigen (c := chr (S.base (S.lam 0)) (.last m) x) fun j => ?_)).symm, fun j l t => ?_⟩
    · have := congr($(SemiconjBy.units_inv_symm_left (E.mul x).symm) (.last m) j)
      rw [k, diagonal_mul, e, Pi.smul_apply, smul_eq_mul, mul_left_comm, mul_right_inj' o, ← h, ← twist_unitMat] at this
      rw [← this]; simp only [vecMul, dotProduct, twist_zero, Hs.form_apply, Algebra.smul_def, mul_comm]
    · have := k V l
      rw [Units.inv_mul, one_apply_ne' (by simpa [inType_some] using t)] at this
      simp [hodge, sub_mul, vecMulVec_mul, vecMulVec_apply, (mul_eq_zero_iff_left o).1 this.symm]
  · obtain ⟨y, r, e⟩ := E.col (.last m)
    refine ⟨y, r, fun γ x h => smul_eq_of_eigen (c := chr (S.base (S.lam 1)) (.last m) x) fun j => ?_, fun j l t => ?_⟩
    · have := congr($(E.mul x) j (.last m))
      rw [mul_diagonal] at this; simpa [Matrix.mul_apply, e, Hs.form_apply, Algebra.smul_def, h, baseChangeMatrixHom_apply, mul_comm] using this
    · simp [inType_some] at t; simp [hodge, vecMulVec_mul, vecMulVec_apply, t, e]

def special (i : Fin 2) : Hs m := (S.exists_special i).choose

theorem special_mem (i) : S.special i ∈ region (Hs m) 0 := (S.exists_special i).choose_spec.1

theorem filt_mul_P {p} {r c : Fin n} (t : InType (S.kind p) (r - pivot (S.kind p) + c : Fin n)) (j) :
    (filt S.special (S.kind p) * (S.P p r).1) j c = (S.P p r).1 j c ∧ ‖(S.P p r).1 j c‖₊ ≤ lev (-2) := by
  obtain h | ⟨i, h⟩ := (S.kind p).eq_none_or_eq_some
  · rw [P, (S.exists_rows p r).choose_spec.1 h, h]; exact ⟨by simp [filt], (filt_int ⊥ none ..).1.2.trans (by rw [← lev_zero, lev_le]; simp)⟩
  obtain ⟨e, -, E, N⟩ := ((S.exists_rows p r).choose_spec.2 i (S.kind_eq.1 h)).2
  rw [← P] at E; rw [h] at t ⊢
  refine ⟨?_, ?_⟩
  · rw [E, ← (S.exists_special i).choose_spec.2.2 j _ t]; simp only [Matrix.mul_apply, E, Finset.sum_mul, mul_assoc]; rfl
  rw [E, nnnorm_mul, (S.isEigen i).bounds.2.1, one_mul, N, lev_le]
  linarith [(excess_mem i r c).1, one_lt_excess (o := i) (k := r - pivot i + c) (inType_idx.1 (by rwa [idx_add, idx_sub, idx_coe])),
    show excess i r ≤ 2 from sub_le_iff_le_add'.2 ((isStair _).mean_le _)]

theorem lg_eq (b) : ∃ (r : Fin n) (a : Fin n → Cl), (∀ j, ‖a j‖₊ ≤ lev (-2)) ∧ S.lg b = ∑ j, a j • comb (filt S.special (S.block b)) (S.Y (S.pr b) r) j := by
  have h := S.filt_mul_P (p := S.pr b) (r := S.emb b - S.col b + pivot (S.block b)) (c := S.col b) (by simpa using S.inType b)
  refine ⟨S.emb b - S.col b + pivot (S.block b), _, fun j => (h j).2, ?_⟩
  rw [← comb, comb_comb, comb]; simp only [(h _).1]; rw [← comb, comb_Y]; simp [row]

theorem val_le (l : ‖x‖₊ < 1) (e : ∀ b, ‖ev (S.equations.eqn k 1 S.special b) x‖₊ ≤ B) (b) : ‖S.val k x (S.pr b) (S.emb b) (S.col b)‖₊ ≤ lev (-2) * B := by
  obtain ⟨r, a, h, E⟩ := S.lg_eq b
  rw [Frobenius.val, ← Formal.lg, E, ev_sum (fun _ _ => Subalgebra.smul_mem _ (by unfold comb; exact sum_mem fun _ _ => Subalgebra.smul_mem _ (S.Y_mem ..) _) _) l,
    Finset.mul_sum]
  refine nnnorm_sum_le_of_forall_le fun j _ => ?_
  rw [ev_smul, mul_left_comm, S.ev_comb l, nnnorm_mul]; exact mul_le_mul' (h j) (by simpa using nnnorm_le_iff.1 (S.filt_le l e (S.pr b)) r j)

theorem eqn_special [DecidableEq ι] {log : ι → MvPowerSeries ι Cl} (I : LinearIndependent Cl log) (h : ∀ b, log b ∈ Submodule.span Cl (S.lg '' {c | S.pr c = S.pr b})) :
    ∃ A : GL ι Cl, (∀ b c, S.block b ≠ S.block c → A.1 b c = 0) ∧ ∀ k b, S.equations.eqn k 1 S.special b = ∑ c, A.1 b c • (S.φ.iterate k).pull (log c) := by
  have T (k b) : S.equations.eqn k 1 S.special b = S.π (S.pr b) ^ k • comb (filt S.special (S.block b)) (S.Y (S.pr b) (S.col b)) (S.emb b) := by
    rw [eqn_eq, map_one, one_mul, ser_apply]
  have (b : ι) : log b ∈ Submodule.span Cl (S.equations.eqn 0 1 S.special '' {c | S.pr c = S.pr b}) := by
    refine Submodule.span_le.2 ?_ (h b); rintro _ ⟨c, e, rfl⟩
    obtain ⟨r, a, -, E⟩ := S.lg_eq c
    rw [E]; refine sum_mem fun j _ => Submodule.smul_mem _ _ ?_
    by_cases t : InType (S.block c) j
    · obtain ⟨d, u, rfl, rfl⟩ := S.exists_eq r t; exact Submodule.subset_span ⟨d, u.trans e, by simp [T, Formal.block, u]⟩
    · simp [comb, filt_eq_zero _ t]
  choose a z e using fun b => (Finsupp.mem_span_image_iff_linearCombination Cl).1 (this b)
  simp only [Finsupp.linearCombination_apply, Finsupp.sum_fintype, zero_smul, implies_true] at e
  have V (v : ι → Cl) : ∑ b, v b • log b = ∑ c, (v ᵥ* .of (a · ·)) c • S.equations.eqn 0 1 S.special c := by
    simp only [← e, vecMul, dotProduct, of_apply, Finset.smul_sum, Finset.sum_smul, smul_smul]; exact Finset.sum_comm
  obtain ⟨A, hA⟩ := (vecMul_injective_iff_isUnit (A := .of (a · ·))).1 fun u v e => funext (Fintype.linearIndependent_iffₛ.1 I u v (by simp only [V, e]))
  have Z (b c) (n : S.pr c ≠ S.pr b) : A⁻¹.1 b c = 0 := by
    have : Commute A.1 (diagonal fun d => if S.pr d = S.pr b then 1 else 0) := by
      ext i j; rw [mul_diagonal, diagonal_mul, hA, of_apply]
      by_cases e : S.pr j = S.pr i; exacts [by rw [e, mul_comm], by simp [(Finsupp.mem_supported' ..).1 (z i) j e]]
    simpa [n] using congr($(this.units_inv_left.eq.symm) b c)
  refine ⟨A⁻¹, fun b c n => Z b c fun e => n (congrArg S.kind e.symm), fun k b => ?_⟩
  trans S.π (S.pr b) ^ k • ∑ c, A⁻¹.1 b c • log c
  · rw [V, ← hA, ← mul_apply_eq_vecMul, Units.inv_mul]; simp [Matrix.one_apply, T]
  rw [Finset.smul_sum]; congr! 1 with c
  by_cases e : S.pr c = S.pr b; exacts [by rw [S.iterate_pull (h c), e, smul_comm], by rw [Z b c e]; simp]

theorem inBall_special {i Y} : InBall i (S.special i) 1 Y ↔ ∀ r j : Fin n, ‖(Y * (S.V i).1) r j‖₊ ≤ lev (excess i r) := by
  have k {Y V : Mat Cl} (l : ‖V‖₊ ≤ 1) {r B} (h : ∀ j, ‖Y r j‖₊ ≤ B) (j) : ‖(Y * V) r j‖₊ ≤ B := by
    rw [Matrix.mul_apply]; exact nnnorm_sum_le_of_forall_le fun _ _ => (nnnorm_mul ..).trans_le (mul_le_of_le_of_le_one (h _) (nnnorm_le_iff.1 l ..))
  exact (inBall_vertex (S.special_mem i)).trans (forall_congr' fun r => ⟨k (S.V_le i), fun h => by simpa only [Units.mul_inv_cancel_right] using k (S.V_inv_le i) h⟩)

theorem inner_special (l : ‖x‖₊ < 1) (t : 3 ≤ k) (z : ∀ b, ‖S.val k x (S.pr b) (S.emb b) (S.col b)‖₊ ≤ lev 3) :
    x ∈ S.equations.inner k S.special ↔ ‖(S.φ.iterate k).ev x‖₊ < lev 1 := by
  have T (p c) := S.torsion l t p c fun j t => by obtain ⟨b, rfl, rfl, rfl⟩ := S.exists_eq c t; exact z b
  rw [S.iterate_lt l]; refine ⟨fun ⟨_, r, B⟩ b => ?_, fun h => ?_⟩
  · obtain a | a := T (S.pr b) (S.col b)
    · exact (a.1 b rfl rfl).trans_lt (lev_lt.2 (one_lt_excess (S.inType b)))
    obtain o | ⟨i, o⟩ := (S.block b).eq_none_or_eq_some
    · exact (r b o).trans_lt (lev_lt.2 one_lt_cyclo)
    obtain ⟨j, t⟩ : ∃ j : Fin n, ¬InType (some i) j := by by_cases e : i = 1 <;> simp [inType_some, e, exists_ne]
    obtain ⟨r, rfl⟩ : ∃ r, r - pivot i + S.col b = j := ⟨j - S.col b + pivot i, by simp⟩
    obtain ⟨e, -, N, E⟩ := S.val_lam l i k r (S.col b)
    have := a.2 (r - pivot i + S.col b)
    rw [← inType_idx, S.kind_eq.1 o, S.kind_lam, idx_add, idx_sub, idx_coe, E, nnnorm_mul, N] at this
    have := (this t).trans (mul_le_mul_right (S.inBall_special.1 (B i) ..) _)
    rw [← lev_add, lev_le] at this; cases this.not_gt (excess_mem ..).1
  replace T (p c) := (T p c).resolve_right fun a => by
    have s := isStair (S.kind p)
    obtain ⟨b, u, -, v⟩ := S.exists_eq (p := p) (j := idx (s.inv 0)) c (inType_idx.2 (by have := s.apply_inv 0; unfold InType; omega))
    exact (h b).not_ge (a.1 b u v)
  refine ⟨l, fun b (o : S.kind _ = _) => by simpa only [o, excess_none] using (T ..).1 b rfl rfl, fun i => S.inBall_special.2 fun r j => ?_⟩
  obtain ⟨c, rfl⟩ := add_left_surjective (r - pivot i) j
  obtain ⟨e, -, N, E⟩ := S.val_lam l i k r c
  have := (T (S.lam i) c).2 (r - pivot i + c)
  rw [S.kind_lam, idx_add, idx_sub, idx_coe, E, nnnorm_mul, N, lev_mul_le] at this
  exact this.trans (lev_le.2 (le_sub_iff_add_le'.2 (excess_mem ..).2))

theorem iterate_le (t : 3 ≤ k) (r : B ≤ S.equations.radius 0) (h : x ∈ S.equations.tube k 1 S.special fun _ => B) : ‖(S.φ.iterate k).ev x‖₊ ≤ lev (-2) * B := by
  have l := h.1.1
  refine S.nnnorm_le_of_nnnorm_ev_lg_le ((S.inner_special l t fun b => ?_).1 (by simpa only [one_smul] using h.1)) fun b => S.ev_iterate l k b ▸ S.val_le l h.2 b
  grw [S.val_le l h.2, r]; norm_num [equations, ← lev_add]

theorem mem_inner_special (t : 3 ≤ k) (l : ‖x‖₊ < 1) (h : ‖(S.φ.iterate k).ev x‖₊ ≤ lev 3) : x ∈ S.equations.inner k S.special :=
  have o := h.trans_lt (lev_lt.2 (show (1 : ℝ) < 3 by simp))
  (S.inner_special l t fun b => S.ev_iterate l k b ▸ (S.nnnorm_ev_lg_le o.le b).trans h).2 o

end Dieudonne

end SteinbergForms.Deform.Shell
