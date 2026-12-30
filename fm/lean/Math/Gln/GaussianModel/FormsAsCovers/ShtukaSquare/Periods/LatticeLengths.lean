import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Periods.LocalLattices

noncomputable section
namespace FormsAsCovers.Blur.Periods
open Grand Grand.Toric QuaternionForms Submodule Filter Topology
open Grand.Chow (of)
open scoped ENNReal

variable {E ι : Type} [AddCommGroup E] {D D' P W k k' K : Val E → ℝ} {d : ℕ}

theorem of_hull_pow [Fintype ι] [Nonempty ι] (z : ι → E) : of (hull z) ^ Fintype.card ι = 0 := by
  simpa [Chow.of_sub_unit (isPolytope_hull z).toric] using Chow.prod_eq_zero (s := .univ) (D := fun i G => hull z G - G (z i))
    fun G => (exists_hull z G).imp fun i e => ⟨Finset.mem_univ _, by simp [e]⟩

structure IsFlat (d : ℕ) (D : Val E → ℝ) : Prop where
  polytope : IsPolytope D
  pow : of D ^ (d + 1) = 0

theorem isFlat_hull [Fintype ι] [Nonempty ι] (z z' : ι → E) (l : 2 * Fintype.card ι ≤ d + 2) : IsFlat d (hull z + hull z') :=
  ⟨by fun_prop, by
    rw [Chow.of_add (isPolytope_hull z).toric (isPolytope_hull z').toric]
    exact (Commute.all _ _).add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero (of_hull_pow z) (of_hull_pow z') (by omega)⟩

theorem Point.of_B_sq {S : Set (Val E)} (𝔅 : Point S) : of 𝔅.B ^ 2 = 0 := by
  simpa [Chow.of_sub_unit 𝔅.isPolytope_B.toric, sq] using Chow.of_mul_of_eq_zero (D := fun G => 𝔅.B G - G 𝔅.ϖ) (D' := fun G => 𝔅.B G - G 𝔅.ϖ')
    fun G => (max_choice ..).imp sub_eq_zero.2 sub_eq_zero.2

theorem Point.of_A_cube {S : Set (Val E)} (𝔅 : Point S) : of 𝔅.A ^ 3 = 0 := by
  have := Chow.of_mul_of_eq_zero (D := 𝔅.A - 𝔅.B) (D' := 𝔅.A) fun G => (max_choice ..).imp_left sub_eq_zero.2
  rw [Chow.of_sub 𝔅.isPolytope_A.toric 𝔅.isPolytope_B.toric] at this
  linear_combination (of 𝔅.A + of 𝔅.B) * this + of 𝔅.A * 𝔅.of_B_sq

variable [Module ℚ E] {M t : ℚ}

theorem of_affine (p : IsPolytope D) (t : ℚ) (φ) : of ((t : ℝ) • D + lin φ) = (t : ℝ) • of D :=
  (Chow.of_add_unit (p.toric.ratCast_smul t) φ).trans (Chow.of_ratCast_smul p.toric t)

theorem IsFlat.affine (h : IsFlat d D) (z : 0 ≤ t) (φ) : IsFlat d ((t : ℝ) • D + lin φ) :=
  ⟨(h.1.ratCast_smul z).add (by fun_prop), by rw [of_affine h.1, smul_pow, h.2, smul_zero]⟩

namespace Total
variable {R : Type} [Ring R] {S : Set (Val E)} (X : Total R S d) (𝔅 : Point S) {σ : R} {ε r : ℝ}

theorem vol_add (p : IsPolytope D) (q : IsPolytope P) (c : of P ^ 3 = 0) (z : 0 ≤ M) : X.G (X.Γ (D + (M : ℝ) • P)) ⊥ = .ofReal
    (X.numbers.num (of D ^ (d + 1) * of D) / (d + 2).factorial + M * (X.numbers.num (of D ^ (d + 1) * of P) / (d + 1).factorial) +
      M ^ 2 * (X.numbers.num (of D ^ d * of P ^ 2) / (2 * d.factorial))) := by
  have (x a : Chow E) (c : a ^ 3 = 0) (d : ℕ) : 2 • (x + a) ^ (d + 2) = 2 • (x ^ (d + 1) * x) + (2 * (d + 2)) • (x ^ (d + 1) * a) + ((d + 2) * (d + 1)) • (x ^ d * a ^ 2) := by
    simp only [nsmul_eq_mul]; push_cast
    induction d with
    | zero => push_cast; ring
    | succ d h => push_cast; linear_combination (x + a) * h + (d + 2) * (d + 1) * x ^ d * c
  have := congrArg X.numbers.num (this (of D) ((M : ℝ) • of P) (by rw [smul_pow, c, smul_zero]) d)
  simp only [map_add, map_nsmul, smul_pow, mul_smul_comm, LinearMap.map_smul] at this
  rw [X.vol (p.add (q.ratCast_smul z)), Chow.of_add p.toric (q.toric.ratCast_smul M), Chow.of_ratCast_smul q.toric]
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.factorial_succ] at this ⊢
  push_cast at this ⊢
  congr 1; field_simp; linear_combination this

def deg (D : Val E → ℝ) : ℝ := X.numbers.num (of D ^ d * of 𝔅.A ^ 2) / (2 * d.factorial)

omit [Module ℚ E] in
theorem deg_nonneg (p : IsPolytope D) : 0 ≤ X.deg 𝔅 D := div_nonneg (by
  simpa using X.numbers.prod_nonneg (s := .univ) (F := Sum.elim (fun _ : Fin d => D) fun _ : Fin 2 => 𝔅.A) Finset.univ_nonempty
    (by rintro (_ | _) -; exacts [p, 𝔅.isPolytope_A])) (by positivity)

theorem deg_affine (p : IsPolytope D) (t : ℚ) (φ) : X.deg 𝔅 ((t : ℝ) • D + lin φ) = t ^ d * X.deg 𝔅 D := by
  simp only [deg, of_affine p, smul_pow, smul_mul_assoc, LinearMap.map_smul, smul_eq_mul, mul_div_assoc]

theorem vol_A (h : IsFlat d D) (z : 0 ≤ M) : X.G (X.Γ (D + (M : ℝ) • 𝔅.A)) ⊥ = .ofReal (M ^ 2 * X.deg 𝔅 D) := by
  rw [X.vol_add h.1 𝔅.isPolytope_A 𝔅.of_A_cube z]; simp [h.2, deg]

theorem Γ_B (h : IsFlat d D) (z : 0 ≤ M) : X.Γ (D + (M : ℝ) • 𝔅.B) ≤ ⊥ := X.closed_bot <| by
  rw [X.vol_add h.1 𝔅.isPolytope_B (by rw [pow_succ, 𝔅.of_B_sq, zero_mul]) z]; simp [h.2, 𝔅.of_B_sq]

theorem eventually_vol_B (p : IsPolytope D) (pos : 0 < ε) : ∀ᶠ M : ℚ in atTop, X.G (X.Γ (D + (M : ℝ) • 𝔅.B)) ⊥ ≤ .ofReal (M ^ 2 * ε) := by
  have (a b : ℝ) : ∀ᶠ M : ℝ in atTop, a + M * b ≤ M ^ 2 * ε := by
    filter_upwards [eventually_ge_atTop 1, (tendsto_id.atTop_mul_const pos).eventually_ge_atTop (|a| + b)] with M l h
    rw [id] at h; nlinarith [le_abs_self a, abs_nonneg a]
  filter_upwards [eventually_ge_atTop 0, tendsto_ratCast_atTop_iff.2 tendsto_id |>.eventually (this _ _)] with M z l
  rw [X.vol_add p 𝔅.isPolytope_B (by rw [pow_succ, 𝔅.of_B_sq, zero_mul]) z, 𝔅.of_B_sq, mul_zero, map_zero, zero_div, mul_zero, add_zero]
  exact ENNReal.ofReal_le_ofReal l

variable {X 𝔅}

theorem len_le (h : IsFlat d k) (z : 0 ≤ M) (l : ∀ c, k (𝔅 c) ≤ k' (𝔅 c)) : X.G (X.V 𝔅 k) (X.V 𝔅 (k' + (M : ℝ) • 𝔅.B)) ≤ .ofReal (M ^ 2 * X.deg 𝔅 k) := by
  grw [V_le_sup (X := X) (𝔅 := 𝔅) h.1 z, X.G.sup_le_add, X.G.eq_zero (V_le fun c => by simpa using l c), add_zero, ← X.vol_A 𝔅 h z]
  exact X.G.anti_right bot_le

theorem coker_le {Z} (h : IsFlat d k) (z : 0 ≤ M) (l : ∀ c, k (𝔅 c) ≤ k' (𝔅 c)) (sub : X.G Z (X.V 𝔅 k ⊔ X.V 𝔅 (k' + (M : ℝ) • 𝔅.B)) = 0)
    (long : .ofReal (M ^ 2 * r) ≤ X.G Z (X.V 𝔅 (k' + (M : ℝ) • 𝔅.B))) :
    X.G (X.V 𝔅 k) (Z ⊔ X.V 𝔅 (k' + (M : ℝ) • 𝔅.B)) ≤ .ofReal (M ^ 2 * (X.deg 𝔅 k - r)) := by
  refine (ENNReal.add_le_add_iff_left (ENNReal.ofReal_ne_top (r := M ^ 2 * r))).1 (le_trans ?_ ENNReal.ofReal_add_le)
  grw [long, ← X.G.sup_left, sup_comm, X.G.sup_left, sub, add_zero, len_le h z l]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem IsSection.vol_le (h : X.IsSection σ W) (u : IsUnit σ) (p : IsPolytope D) (q : IsPolytope K) (l : ∀ G, W G + D G ≤ K G) (z : 0 ≤ M) :
    X.G (X.Γ (D + (M : ℝ) • 𝔅.A)) ⊥ ≤ X.G ((X.V 𝔅 D).map (X.act σ)) (X.V 𝔅 (K + (M : ℝ) • 𝔅.B)) + X.G (X.Γ (K + (M : ℝ) • 𝔅.B)) ⊥ := by
  rw [h.image_eq p q l z, ← X.G.map_eq (f := X.act σ) (fun _ _ => u.smul_left_cancel.1) _ ⊥, Submodule.map_bot]
  exact X.G.triangle ..

theorem IsSection.eventually_long (h : X.IsSection σ W) (u : IsUnit σ) (p : IsFlat d D) (q : IsPolytope k) (pos : 0 < ε) : ∀ᶠ M : ℚ in atTop,
    .ofReal (M ^ 2 * (X.deg 𝔅 D - ε)) ≤ X.G ((X.V 𝔅 D).map (X.act σ)) (X.V 𝔅 (k + (M : ℝ) • 𝔅.B)) := by
  have q := (h.1.add p.1).sup q
  filter_upwards [eventually_ge_atTop 0, X.eventually_vol_B 𝔅 q pos] with M z l
  rw [mul_sub, ENNReal.ofReal_sub _ (by positivity), tsub_le_iff_right, ← X.vol_A 𝔅 p z]
  exact (h.vol_le u p.1 q (fun _ => le_sup_left) z).trans (add_le_add (X.G.anti_right (V_le (by simp))) l)

theorem deg_mono (p : IsFlat d D) (q : IsFlat d k) (l : ∀ c, D (𝔅 c) ≤ k (𝔅 c)) : X.deg 𝔅 D ≤ X.deg 𝔅 k := le_of_forall_pos_le_add fun ε pos => by
  obtain ⟨M, z, h⟩ := ((eventually_gt_atTop 0).and (X.isSection_one.eventually_long (𝔅 := 𝔅) isUnit_one p q.1 pos)).exists
  have := h.trans ((X.G.mono_left (X.isSection_one.map_le (by simpa using l))).trans (len_le q z.le fun _ => le_rfl))
  rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg _) (X.deg_nonneg 𝔅 q.1))] at this
  linarith [le_of_mul_le_mul_left this (by positivity)]

theorem mem_V_of_flat {M' : ℚ} {ξ} (p : IsPolytope D) (q : IsFlat d K) (z : 0 ≤ M) (z' : 0 ≤ M') (l : ∀ G, D G + M * 𝔅.A G ≤ K G + M' * 𝔅.A G)
    (l' : ∀ c, D (𝔅 c) + M * 𝔅.B (𝔅 c) ≤ K (𝔅 c) + M' * 𝔅.B (𝔅 c)) (m : ξ ∈ X.V 𝔅 D) (m' : ξ ∈ X.V 𝔅 (K + (M' : ℝ) • 𝔅.B)) : ξ ∈ X.V 𝔅 (D + (M : ℝ) • 𝔅.B) := by
  obtain ⟨a, ma, b, mb, rfl⟩ := mem_sup.1 (V_le_sup p z m)
  obtain rfl : a = 0 := X.Γ_B 𝔅 q z' <| inf_V_le q.1 z'
    ⟨X.Γ_le (p.add (𝔅.isPolytope_A.ratCast_smul z)) (q.1.add (𝔅.isPolytope_A.ratCast_smul z')) l ma, (Submodule.add_mem_iff_left _ (V_le l' mb)).1 m'⟩
  rwa [zero_add]

omit [Module ℚ E] in
theorem map_x (φ : E) (D) : (X.V 𝔅 D).map (X.act (X.x φ)) = X.V 𝔅 (D + lin φ) := le_antisymm ((X.isSection_x φ).map_le fun _ => (add_comm ..).le) fun ξ m =>
  ⟨X.x (-φ) • ξ, (X.isSection_x _).mem_V m (by simp), by simp [← mul_smul, ← AddChar.map_add_eq_mul]⟩

omit [Module ℚ E] in
theorem image_x (φ ψ : E) (σ : R) (D k P) :
    X.G ((X.V 𝔅 (D + lin φ)).map (X.act σ)) (X.V 𝔅 (k + lin ψ + P)) = X.G ((X.V 𝔅 D).map (X.act (σ * X.x (φ - ψ)))) (X.V 𝔅 (k + P)) := by
  rw [← X.G.map_eq (f := X.act (X.x ψ)) (fun _ _ => (X.x.val_isUnit ψ).smul_left_cancel.1) _ (X.V 𝔅 (k + P)), map_x, ← map_x φ, add_right_comm, ← map_comp, ← map_comp]
  congr 2; ext ξ
  simp [← mul_smul, (X.commute ψ _).eq, mul_assoc, ← AddChar.map_add_eq_mul]

theorem generate_V [Fintype ι] [Nonempty ι] (y : ι → E) {a : ι → ℚ} {T : ℚ} {Z} (p : IsPolytope D) (pos : 0 ≤ a) (sum : ∑ i, a i ≤ T) (z : 0 ≤ M)
    (l : ∀ c, D (𝔅 c) + T * hull y (𝔅 c) ≤ k (𝔅 c)) (le : ∀ i, X.V 𝔅 (D + ((T - a i : ℚ) : ℝ) • hull y + (a i : ℝ) • lin (y i)) ≤ Z ⊔ X.V 𝔅 (k + (M : ℝ) • 𝔅.B)) :
    X.G (X.V 𝔅 (D + (T : ℝ) • hull y)) (Z ⊔ X.V 𝔅 (k + (M : ℝ) • 𝔅.B)) = 0 := by
  have pA := 𝔅.isPolytope_A.ratCast_smul z
  have pT := (isPolytope_hull y).ratCast_smul ((Finset.sum_nonneg fun i _ => pos i).trans sum)
  refine le_zero_iff.1 ?_
  grw [V_le_sup (X := X) (𝔅 := 𝔅) (p.add pT) z, X.G.sup_le_add, X.G.eq_zero (X := X.V ..) (le_sup_of_le_right (V_le fun c => by simpa using l c)), add_zero, add_right_comm]
  refine le_trans (X.G.anti_right (iSup_le fun i => le_trans (Γ_le_V ?_ (by simp)) (le i))) (X.generate y (p.add pA) pos sum).le
  exact ((p.add pA).add ((isPolytope_hull y).ratCast_smul (sub_nonneg.2 ((Finset.single_le_sum (fun i _ => pos i) (Finset.mem_univ i)).trans sum)))).add
    ((isPolytope_lin _).ratCast_smul (pos i))

end Total

variable {𝔾 : Type} [Group 𝔾] [DistribMulAction 𝔾 E] {S : Set (Val E)} {𝔅 : Point S} [MulAction 𝔾 𝔅.C]

variable (𝔾 𝔅) in
structure Point.Fixed : Prop where
  val (g : 𝔾) (c φ) : 𝔅 (g • c) (g • φ) = 𝔅 c φ
  base (g : 𝔾) : ∀ G ∈ S, G (g • 𝔅.ϖ) = G 𝔅.ϖ ∧ G (g • 𝔅.ϖ') = G 𝔅.ϖ'
  mem (c) : 𝔅 c ∈ S

omit [Module ℚ E] in
theorem Point.Fixed.val_smul (f : 𝔅.Fixed 𝔾) (g : 𝔾) (c φ) : 𝔅 c (g • φ) = 𝔅 (g⁻¹ • c) φ := by simpa using f.val g (g⁻¹ • c) φ

omit [Module ℚ E] in
theorem Point.Fixed.push_val (f : 𝔅.Fixed 𝔾) (g : 𝔾) (D : Val E → ℝ) (c) : push g D (𝔅 c) = D (𝔅 (g⁻¹ • c)) := congrArg D (AddMonoidHom.ext (f.val_smul g c))

omit [Module ℚ E] in
theorem Point.Fixed.B_smul (f : 𝔅.Fixed 𝔾) (g : 𝔾) (c) : 𝔅.B (𝔅 (g • c)) = 𝔅.B (𝔅 c) := by
  simp only [Point.B, ← f.val g c, f.base g _ (f.mem _)]

omit [Module ℚ E] in
@[fun_prop] theorem isPolytope_push (p : IsPolytope D) (g : 𝔾) : IsPolytope (push g D) := p.comp _

namespace Total
variable {R : Type} [Ring R] [MulSemiringAction 𝔾 R] {X : Total R S d} {σ : R}

omit [Module ℚ E] in
theorem IsSection.smul (h : X.IsSection σ W) (sym : X.Symmetric 𝔾) (g : 𝔾) : X.IsSection (g • σ) (push g W) := by
  refine ⟨isPolytope_push h.1 g, fun {D ξ} p m => ?_⟩
  have q := isPolytope_push p g⁻¹
  have e : push g (push g⁻¹ D) = D := funext fun G => congrArg D (by ext; simp)
  have := (sym g σ q (h.1.add q)).trans (X.G.eq_zero (map_le_iff_le_comap.2 fun _ => h.2 q)).le
  rw [show push g (W + push g⁻¹ D) = push g W + push g (push g⁻¹ D) from rfl, e] at this
  exact X.closed _ (le_zero_iff.1 this) ⟨ξ, m, rfl⟩

theorem IsSection.image_smul (h : X.IsSection σ W) (sym : X.Symmetric 𝔾) (f : 𝔅.Fixed 𝔾) (g : 𝔾) (p : IsPolytope D) (q : IsPolytope k)
    (l : ∀ c, W (𝔅 c) + D (𝔅 c) ≤ k (𝔅 c)) (z : 0 ≤ M) :
    X.G ((X.V 𝔅 (push g D)).map (X.act (g • σ))) (X.V 𝔅 (push g k + (M : ℝ) • 𝔅.B)) ≤ X.G ((X.V 𝔅 D).map (X.act σ)) (X.V 𝔅 (k + (M : ℝ) • 𝔅.B)) := by
  have pA := 𝔅.isPolytope_A.ratCast_smul z
  have pB := 𝔅.isPolytope_B.ratCast_smul z
  have q := (h.1.add p).sup q
  have p' := isPolytope_push p g
  have q' := isPolytope_push q g
  calc _ ≤ _ := X.G.anti_right (V_le fun c => by simp [f.push_val, l])
    _ = _ := (h.smul sym g).image_eq (𝔅 := 𝔅) p' q' (fun _ => le_sup_left) z
    _ ≤ _ := X.G.mono (map_mono (X.mono (p'.add pA) (isPolytope_push (p.add pA) g) fun G m => by simp [push, Point.A, Point.B, f.base g G m]))
        (X.mono (isPolytope_push (q.add pB) g) (q'.add pB) fun G m => by simp [push, Point.B, f.base g G m])
    _ ≤ _ := sym g σ (p.add pA) (q.add pB)
    _ = _ := (h.image_eq p q (fun _ => le_sup_left) z).symm
    _ ≤ _ := X.G.anti_right (V_le (by simp))

end Total
end FormsAsCovers.Blur.Periods
