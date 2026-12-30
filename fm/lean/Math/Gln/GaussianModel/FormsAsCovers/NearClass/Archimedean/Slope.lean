import Gln.GaussianModel.FormsAsCovers.NearClass.NormBound.Tame

namespace FormsAsCovers.Near

open Tests Space Sheaves Filter Topology Finset
open MvPolynomial (X aeval)

variable {P ι : Type} [Fintype ι] {T : Sheaves P} {Y : Space P} {C : ℕ} {K : ℝ} {Z E : P → ℝ}

theorem eventually_dom_smul (d : E ∈ T.Div) (c : ℝ) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), T.Dom 1 ((c * δ) • E) := by
  obtain ⟨R, -, dom⟩ := exists_dom d
  exact (((by fun_prop : Continuous fun δ => |c * δ| * R).tendsto' 0 0 (by simp)).eventually_le_const one_pos).filter_mono nhdsWithin_le_nhds
    |>.mono fun _ => (dom.smul le_rfl).mono

theorem abs_op_le_cone (e : T.Eff E) {δ a c t} (p : 0 < δ) (d : T.Dom 1 (δ • E)) (h : T.IsTest (fun _ => True) c t) (k : T.IsTest (T.LiesOn E) a t) (M) :
    δ * |T.op (X E) t M| ≤ T.price 1 * a * T.mass (T.cone (δ • E) M) := by
  have e' := eff_smul e p.le
  conv_lhs => rw [← abs_of_pos p]
  rw [← abs_mul, ← thick_top.op_X_smul h trivial e.1, op_X, Sheaves.log, map_mul, Module.End.mul_apply,
    thick_top.act_cone (thick_top.additive_act h.additive _) e' trivial]
  exact ((normLE_todd_log le_rfl d).1 (thick_liesOn E) k).le (liesOn_cone e' M).of_smul

theorem sum_mass_layers (d : Z ∈ Y.Div) (n : 0 ≤ Z) {u : ι → P → ℝ} (du : ∀ j, u j ∈ Y.Div) {μ : ℝ} (pμ : 0 ≤ μ)
    (few : ∀ p, 0 < Z p → #{j | -Z p < u j p} ≤ μ) : ∀ᶠ T in Y.rich, Rules T C K → ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ M,
      ∑ j, T.mass (T.cone ((2⁻¹ * δ) • ((u j ⊔ 0) ⊓ Z)) M) ≤ μ * (1 + T.cost 1) * (T.cost 1 * T.mass (T.cone (δ • Z) M)) := by
  classical
  let F (S : Finset ι) := (Z - ∑ j, ((if j ∈ S then -1 else 1 : ℝ) • ((2 : ℝ) • u j + Z) ⊔ 0)) ⊔ 0
  have eF S p : F S p = max (Z p - ∑ j, max ((if j ∈ S then -1 else 1) * (2 * u j p + Z p)) 0) 0 := by
    simp only [F, Pi.sup_apply, Pi.sub_apply, Finset.sum_apply]; rfl
  have pF S : 0 ≤ F S := le_sup_right
  have cover p : Z p ≤ ∑ S, F S p := le_trans (by
    rw [eF, sum_eq_zero fun j _ => max_eq_right (by simp only [mem_filter_univ]; split_ifs <;> linarith)]; simp)
    (single_le_sum (fun S _ => pF S p) (mem_univ ({j | 0 ≤ 2 * u j p + Z p} : Finset ι)))
  have on {S p} (h : 0 < F S p) j : max ((if j ∈ S then -1 else 1) * (2 * u j p + Z p)) 0 < Z p :=
    (single_le_sum (f := fun j => max ((if j ∈ S then -1 else 1) * (2 * u j p + Z p)) 0) (fun _ _ => le_max_right ..) (mem_univ j)).trans_lt
      (sub_pos.1 ((lt_max_iff.1 (eF S p ▸ h)).resolve_right (lt_irrefl _)))
  filter_upwards [eventually_div d, eventually_all.2 fun S => eventually_div (Y := Y) (u := F S) (by simp only [F]; divisor),
    eventually_all.2 fun j => eventually_div (Y := Y) (u := (u j ⊔ 0) ⊓ Z) (by divisor)] with T dZ dF dE r
  filter_upwards [self_mem_nhdsWithin, eventually_all.2 fun j => eventually_dom_smul (dE j) 2⁻¹,
    eventually_all.2 fun s : Finset (Finset ι) => eventually_dom_smul (T.Div.sum_mem (t := s) fun S _ => dF S) 2] with δ (pδ : 0 < δ) domE domF M
  have eE j : T.Eff ((u j ⊔ 0) ⊓ Z) := ⟨dE j, le_inf le_sup_right n⟩
  have e j := eff_smul (eE j) (show 0 ≤ 2⁻¹ * δ by positivity)
  have eZ := eff_smul ⟨dZ, n⟩ pδ.le
  have := T.cost_cut_constant_pos le_rfl
  have crude j N : T.mass (T.cone ((2⁻¹ * δ) • ((u j ⊔ 0) ⊓ Z)) N) ≤ (1 + T.cost 1) * T.mass N := by
    grw [mass_ext₃ (T.ext_cone (e j) N), (domE j).neg.mass_le le_rfl, one_add_mul]
  refine (sum_le_sum fun j _ => (r.summand eZ (T.kills_mono (T.kills_cone (e j) M) fun p _ => ?_)).trans_eq congr(T.mass $(T.cone_comm eZ (e j) M))).trans ?_
  · simpa [← mul_assoc] using mul_le_mul_of_nonneg_left (min_le_right (max (u j p) 0) (Z p)) pδ.le
  have built := cut_sum (D := fun S => (2 * δ) • F S) le_rfl (fun S => smul_nonneg (by positivity) (pF S)) (fun s => by rw [← smul_sum]; exact domF s)
    (T.kills_mono (T.kills_cone eZ M) fun p _ => by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; grw [← mul_sum, ← cover, mul_assoc])
  suffices x : ∀ c N, T.Built (fun N => ∃ i, T.Kills ((2 * δ) • F i) N) c N →
      ∑ j, T.mass (T.cone ((2⁻¹ * δ) • ((u j ⊔ 0) ⊓ Z)) N) ≤ μ * (1 + T.cost 1) * c from x _ _ built
  clear built
  intro c N built
  induction built with
  | zero z p => exact (sum_nonpos fun j _ => (crude j _).trans (by simp [z])).trans (by positivity)
  | ext t _ _ l a b => grw [sum_le_sum fun j _ => T.mass_ext (T.cone_ext (e j) t), sum_add_distrib, a, b, ← l, ← mul_add]
  | @of c N k l =>
    obtain ⟨S, k⟩ := k
    have := T.mass_nonneg N
    have zero j (h : ∀ p, 0 < F S p → j ∉ S) : T.mass (T.cone ((2⁻¹ * δ) • ((u j ⊔ 0) ⊓ Z)) N) = 0 := by
      have x : (u j ⊔ 0) ⊓ Z ⊓ F S = 0 := le_antisymm (fun p => (le_or_gt (F S p) 0).elim (min_le_right ..).trans fun q => by
        have := on q j
        simp only [h p q, ite_false, max_lt_iff] at this
        exact (min_le_left ..).trans ((min_le_left ..).trans (max_le (show u j p ≤ 0 by linarith) le_rfl))) (le_inf (eE j).2 (pF S))
      exact ((liesOn_cone (e j) N).of_smul.inf ((thick_liesOn _).cone (e j) k.liesOn.of_smul) (eE j) ⟨dF S, pF S⟩ (by rw [x]; exact zero_mem _)).mass_eq x.le
    grw [← l]
    by_cases! h : ∃ p, 0 < F S p
    · obtain ⟨p, q⟩ := h
      have card : #S ≤ μ := S.eq_empty_or_nonempty.elim (by rintro rfl; simpa) fun ⟨j, _⟩ => le_trans (Nat.cast_le.2 (card_le_card fun j m => by
        have := on q j
        simp only [m, ite_true, max_lt_iff] at this
        exact (mem_filter_univ _).2 (by linarith))) (few p (max_lt_iff.1 (on q j)).2)
      grw [← sum_subset S.subset_univ fun j _ m => zero j fun _ _ => m, sum_le_card_nsmul _ _ _ fun j _ => crude j N, nsmul_eq_mul, card, mul_assoc]
    · rw [sum_eq_zero fun j _ => zero j fun p q => ((h p).not_gt q).elim]; positivity

theorem sum_layers {x y : ℝ} (p : 0 ≤ x) (q : 0 ≤ y) (n : ℕ) : ∑ k ∈ range n, min (max (x - k * y) 0) y = min x (n * y) := by
  induction n with
  | zero => simp [p]
  | succ n i => rw [sum_range_succ, i, Nat.cast_succ, add_one_mul]; generalize n * y = t; grind

omit [Fintype ι] in
theorem op_X_sum {t c} (h : T.IsTest (fun _ => True) c t) (S : Finset ι) {u : ι → P → ℝ} (d : ∀ i, u i ∈ T.Div) (M) :
    T.op (X (∑ i ∈ S, u i)) t M = ∑ i ∈ S, T.op (X (u i)) t M := by
  induction S using Finset.cons_induction with
  | empty => simpa using thick_top.op_X_smul (M := M) h trivial (zero_mem _) 0
  | cons i S _ x => rw [sum_cons, sum_cons, ← x, thick_top.op_X_add h.additive trivial (d i) (sum_mem fun i _ => d i)]

theorem sum_abs_op_le (d : Z ∈ Y.Div) {v : ι → P → ℝ} (dv : ∀ i, v i ∈ Y.Div) (pv : ∀ i, 0 ≤ v i) (le : ∑ i, v i ≤ Z) :
    ∀ᶠ T in Y.rich, Rules T C K → ∀ᶠ δ in 𝓝[>] 0, ∀ (t : ι → T.Ob → ℝ) a M, 0 ≤ a → (∀ i, ∃ c, T.IsTest (fun _ => True) c (t i)) →
      (∀ i, T.IsTest (T.LiesOn (v i)) a (t i)) → ∑ i, |T.op (X (v i)) (t i) M| ≤ 6 * T.price 1 * (1 + T.cost 1) * T.cost 1 * a * slope T δ M Z := by
  obtain ⟨n, big⟩ := exists_gt (Fintype.card ι)
  have pn : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have pZ := (sum_nonneg fun i _ => pv i).trans le
  let u (j : ι × Fin n) := (n : ℝ) • v j.1 - (j.2 : ℝ) • Z
  have du j : u j ∈ Y.Div := by simp only [u]; divisor
  have sum i : ∑ k, (u (i, k) ⊔ 0) ⊓ Z = (n : ℝ) • v i := funext fun p => by
    have := sum_layers (mul_nonneg pn.le (pv i p)) (pZ p) n
    rw [sum_range, min_eq_left (mul_le_mul_of_nonneg_left (((single_le_sum (fun i _ => pv i) (mem_univ i)).trans le) p) pn.le)] at this
    simpa [u] using this
  have few p (q : 0 < Z p) : #{j | -Z p < u j p} ≤ (3 * n : ℝ) := by
    have one i : (#{k | -Z p < u (i, k) p} : ℝ) ≤ n / Z p * v i p + 2 := by
      have : 0 ≤ v i p := pv i p
      grw [card_le_card_of_injOn (t := range ⌈n / Z p * v i p + 1⌉₊) Fin.val (fun k m => mem_range.2 (Nat.lt_ceil.2 ?_)) Fin.val_injective.injOn,
        card_range, (Nat.ceil_lt_add_one (by positivity)).le]
      · linarith
      have : -Z p < n * v i p - k * Z p := by simpa [u] using m
      field_simp; linarith
    rw [card_filter, Fintype.sum_prod_type]
    simp only [← card_filter, Nat.cast_sum]
    grw [sum_le_sum fun i _ => one i, sum_add_distrib, ← mul_sum, ← Finset.sum_apply, le p, sum_const, card_univ, nsmul_eq_mul, big.le]
    apply le_of_eq; field_simp; ring
  filter_upwards [sum_mass_layers (C := C) (K := K) d pZ du (by positivity) few, eventually_all.2 fun i => eventually_div (dv i),
    eventually_all.2 fun j => eventually_div (Y := Y) (u := (u j ⊔ 0) ⊓ Z) (by divisor)] with T h dv dE r
  filter_upwards [h r, self_mem_nhdsWithin, eventually_all.2 fun j => eventually_dom_smul (dE j) 2⁻¹] with δ h (pδ : 0 < δ) dom t a M pa all on
  choose c all using all
  have pE j : 0 ≤ (u j ⊔ 0) ⊓ Z := le_inf le_sup_right pZ
  have one i : 2⁻¹ * δ * n * |T.op (X (v i)) (t i) M| ≤ T.price 1 * a * ∑ k, T.mass (T.cone ((2⁻¹ * δ) • ((u (i, k) ⊔ 0) ⊓ Z)) M) := by
    rw [mul_assoc, ← abs_of_pos pn, ← abs_mul, ← thick_top.op_X_smul (all i) trivial (dv i), ← sum, op_X_sum (all i) _ fun k => dE (i, k)]
    grw [abs_sum_le_sum_abs, mul_sum, mul_sum]
    exact sum_le_sum fun k _ => abs_op_le_cone ⟨dE _, pE _⟩ (by positivity) (dom _) (all i) ((on i).mono fun N m => m.of_le n fun p _ =>
      ((single_le_sum (fun k _ => pE (i, k)) (mem_univ k)).trans_eq (sum i)) p) M
  have := T.price_degreeNormBound_pos le_rfl
  refine le_of_mul_le_mul_left ?_ (show 0 < 2⁻¹ * δ * n by positivity)
  grw [mul_sum, sum_le_sum fun i _ => one i, ← mul_sum, ← Fintype.sum_prod_type', h M, mass_cone_eq pδ]
  apply le_of_eq; ring

end FormsAsCovers.Near
