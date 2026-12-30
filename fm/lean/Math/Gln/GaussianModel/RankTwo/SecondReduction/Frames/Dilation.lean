import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Jets.Defs
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Operators

noncomputable section
namespace RankTwoForms.Integers.Frames
open GaussianFoundations GaussianFoundations.Galois Maass Planes Orbits ValuedField Filter Polynomial Topology Finset
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {Q : Width τ} {R : (τ → Qbar) → Prop} {K : Lin} [Tensor K] [ValuedField K] {α κ κ' : Type} [Finite κ] [Finite κ']
  {𝒜 : Ordinary Q R K} {T : τ → Qbar[X] → Qbar[X]} {a : ℝ}

variable (𝒜) in
structure Uniformiser where
  val : τ → Qbar
  powers {n} : Short n → R fun i => val i ^ n i
  act_ball {θ} : 0 ≤ θ → (𝒜.act fun i => val i ^ Q.len θ i • 1).act (ball 0) = ball θ

variable (κ) in
def diagonal {L : Lin} (f : L.Map Unit Unit) : L.Map κ κ := .comp (.ofMat (.pull (·, ()))) (.comp (f.right κ) (.ofMat (.pull Prod.fst)))

theorem diagonal_apply {L : Lin} (f : L.Map Unit Unit) (x) : diagonal κ f x = fun k => f (fun _ => x k) () := by ext; simp [diagonal]

theorem act_diagonal (f : K.Map Unit Unit) (M : K.Mod Unit) : (diagonal κ f).act (M.pow κ) = (f.act M).pow κ := by
  have a (M : K.Mod Unit) : (M.pow κ).map (.pull (Prod.fst : κ × Unit → κ)) = M.right κ := by
    ext y; simpa [Lin.Sub.mem_pow, Lin.Sub.right] using ⟨by rintro ⟨y, h, rfl⟩; exact h, fun h => ⟨fun k => y (k, ()), h, rfl⟩⟩
  rw [diagonal, act_comp, act_comp, act_ofMat, act_ofMat, a, act_right, ← a]; ext; simp [-Lin.Sub.map_map]

variable [PolyClosed R] [Q.Linear]

theorem act_oper_le (h : IsOper R T) {M : K.Mod κ} (l : M ≤ ball a) : (𝒜.oper κ κ' T).act M ≤ ball a := act_le_ball (𝒜.red_oper h) l

theorem exists_newton [DecidableEq α] {s : Finset α} {m : α → τ → Qbar[X]} {t : α → ℝ} (q : ∀ j ∈ s, IsMonic R Q (m j) (t j))
    (d : (s : Set α).Pairwise fun j k => Bezout R (m j) (m k)) (l : ∑ j ∈ s, t j ≤ Nat.card κ) {k} (n : k ∈ s) :
    ∃ W ≤ 𝒜.polys κ (∑ j ∈ s, t j), (∀ j ∈ s, j ≠ k → W ≤ (𝒜.rem κ (m j)).ker) ∧ ball 0 ≤ lat W ⊔ sub (𝒜.rem κ (m k)).ker := by
  obtain ⟨T, o, -, h⟩ := 𝒜.exists_chinese (κ := κ) q d
  let U := (𝒜.rem κ fun i => ∏ j ∈ s, m j i).comp (𝒜.oper κ κ (T k))
  have e (x j) (i : j ∈ s) : 𝒜.rem κ (m j) (U x) = 𝒜.rem κ (m j) (if j = k then x else 0) := by
    rw [← h l (fun j => if j = k then x else 0) j i]
    simpa [U, apply_ite, n] using 𝒜.rem_rem (q j i) (.prod q) (.of_forall fun _ => dvd_prod_of_mem _ i) _
  refine ⟨U.image ⊤, Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 (𝒜.rem_mem_polys (.prod q) _),
    fun j i ne => Lin.Map.image_le_iff.2 fun x _ => by simp [e x j i, ne], ?_⟩
  refine le_trans (by simp) ((act_add_le U (1 - U) (ball 0)).trans (sup_le_sup (le_lat_iff.2 ⟨by simp, ?_⟩) (span_le_iff.1 ?_)))
  · rw [act_comp]; exact act_oper_le (IsMonic.prod q).rem (act_oper_le (o k n) le_rfl)
  · rw [span_act]; exact Lin.Map.image_le_iff.2 fun x _ => by simp [e x k n]

namespace Uniformiser
variable (t : Uniformiser 𝒜)

theorem isOper : IsOper R fun i p => p.comp (C (t.val i) * X) :=
  .of_monomials (fun _ => ⟨by simp, by simp⟩) fun n s => by simpa [mul_pow] using (Planes.IsPoly.const (t.powers s)).mul (.X_pow s)

variable (κ) in
def dilate : K.Map κ κ := 𝒜.oper κ κ fun i p => p.comp (C (t.val i) * X)

variable (κ) in
def lattice : K.Mod κ := (t.dilate κ).act (ball 0)

theorem act_mul (z : 0 ≤ a) : (𝒜.mul κ fun i => C (t.val i ^ Q.len a i)).act (ball 0) = ball a := by
  have : (𝒜.mul κ fun i => C (t.val i ^ Q.len a i)) = diagonal κ (𝒜.act fun i => t.val i ^ Q.len a i • 1) := by
    ext x k
    exact (𝒜.oper_C_mul (t.powers (Q.short_len a)) .id x k).trans (by simp [diagonal_apply])
  rw [this, ← ball_pow, act_diagonal, t.act_ball z, ball_pow]

theorem act_deep_le (z : 0 ≤ a) : (t.dilate κ).act (lat (𝒜.deep κ a)) ≤ ball a := by
  have q := IsMonic.X_pow (R := R) (Q.ratio_len z)
  have c := IsOper.mul (Planes.IsPoly.const (t.powers (Q.short_len a)))
  have o := (IsOper.mul q.poly).comp (t.isOper.comp q.quo)
  rw [act_congr (b := (𝒜.mul κ fun i => C (t.val i ^ Q.len a i)).comp (𝒜.oper κ κ fun i p => X ^ Q.len a i * (p /ₘ X ^ Q.len a i).comp (C (t.val i) * X))),
    act_comp, ← t.act_mul z]
  · exact act_mono _ (act_oper_le o (lat_le_ball _))
  · intro x m
    rw [span_lat, Acts.deep, Lin.Map.mem_preimage, Lin.Sub.mem_bot, Acts.cut_eq] at m
    have h := 𝒜.oper_rem (κ' := κ) t.isOper q x
    have e {T} (h : IsOper R T) : (𝒜.mul κ fun i => C (t.val i ^ Q.len a i)) (𝒜.oper κ κ T x) = 𝒜.oper κ κ (fun i p => C (t.val i ^ Q.len a i) * T i p) x := by
      ext k
      rw [𝒜.oper_C_mul (t.powers (Q.short_len a)) h, Acts.mul, 𝒜.oper_C_mul (t.powers (Q.short_len a)) .id]; simp
    rw [m, map_zero] at h
    rw [Lin.Map.mem_preimage, Lin.Sub.mem_bot, Lin.Map.sub_apply, sub_eq_zero, Lin.Map.comp_apply, e o, ← sub_zero (t.dilate κ x), h, dilate, ← Lin.Map.sub_apply,
      ← 𝒜.oper_sub t.isOper (t.isOper.comp q.rem)]
    exact 𝒜.oper_ext fun i p => by simp [modByMonic_eq_sub_mul_div, mul_pow, mul_assoc]

theorem twist_polys_le (z : 0 ≤ a) (l : a ≤ Nat.card κ) : twist a (lat (𝒜.polys κ a)) ≤ t.lattice κ := by
  have s := Q.short_len a
  let H (i) (p : Qbar[X]) : Qbar[X] := ∑ j ∈ range (Q.len a i), monomial j (t.val i ^ (Q.len a i - j) * p.coeff j)
  have co (i p j) : (H i p).coeff j = if j < Q.len a i then t.val i ^ (Q.len a i - j) * p.coeff j else 0 := by simp only [H, finsetSum_coeff, coeff_monomial]; simp
  clear_value H
  have deg (i p) : (H i p).degree < Q.len a i := (degree_lt_iff_coeff_zero ..).2 fun j h => by simp [co, h.not_gt]
  have o : IsOper R H := ⟨fun i => ⟨fun _ _ => by ext; simp [co]; grind, fun _ _ => by ext; simp [co]; grind⟩, fun f =>
    ⟨s.mono (.of_forall fun _ => natDegree_le_of_degree_le (deg ..).le), fun n => by
      simp only [co]
      exact SumClosed.ite (fun _ => RingClosed.mul (t.powers (s.mono (.of_forall fun _ => Nat.sub_le ..))) (f.coeffs n)) fun _ => SumClosed.zero⟩⟩
  have e : (t.dilate κ).comp (𝒜.oper κ κ H) = (𝒜.cut κ a).comp (𝒜.mul κ fun i => C (t.val i ^ Q.len a i)) := by
    ext1 x
    rw [Lin.Map.comp_apply, Lin.Map.comp_apply, dilate, 𝒜.oper_oper_on t.isOper o (v := Nat.card κ) (by simp [𝒜.polys_eq_top]) (Q.ratio_len (by simp))
      (Q.ratio_len z) (.of_forall fun _ _ _ => deg ..) l, Acts.cut_eq, Acts.rem, Acts.mul,
      𝒜.oper_oper (.cut _) (.mul (.const (t.powers s))) fun _ _ => by rw [← smul_eq_C_mul]; exact degree_smul_le ..]
    refine 𝒜.oper_ext fun i p => ext fun j => ?_
    rw [comp_C_mul_X_coeff, co, coeff_modByMonic_X_pow, coeff_C_mul]
    split_ifs with h
    · rw [mul_right_comm, pow_sub_mul_pow _ h.le]
    · simp
  have h := congrArg (·.act (ball 0)) e
  simp only [act_comp, t.act_mul z] at h
  refine le_trans ?_ (act_mono _ (act_oper_le (𝒜 := 𝒜) (κ := κ) o le_rfl))
  rw [h, ← act_one (twist a _), act_congr (b := 𝒜.cut κ a) fun x m => by simp_all [𝒜.mem_polys]]
  exact act_mono _ (by simp [twist_lat])

theorem lattice_le : t.lattice κ ≤ ball 0 := act_oper_le t.isOper le_rfl

theorem ball_le_lattice : ball (Nat.card κ) ≤ t.lattice κ := by
  simpa [𝒜.polys_eq_top] using t.twist_polys_le (κ := κ) (Nat.cast_nonneg _) le_rfl

theorem range_dilate : (t.dilate κ).range = ⊤ := by simpa [lattice] using (t.ball_le_lattice (κ := κ)).within.span_le

theorem ker_dilate : (t.dilate κ).ker = ⊥ := by simpa [t.range_dilate] using (t.dilate κ).rk_ker_add_range

theorem on_dilate : (On 𝒜.sites).HasMap (t.dilate κ) := 𝒜.on_oper t.isOper

theorem lies_lattice : Lies 𝒜.sites (t.lattice κ) := Lies.act (lies_ball ..) t.on_dilate

end Uniformiser
end RankTwoForms.Integers.Frames
