import Gln.GaussianModel.FormsAsCovers.NearClass.NormBound.EdgeBound

noncomputable section
namespace FormsAsCovers.Near
open Tests Space Sheaves Filter Topology Finset
open MvPolynomial (X aeval)
variable {P Λ ι : Type} [PseudoMetricSpace Λ] {Y : Space P} {k : ℕ} {z W A V D e m ξ η : P → ℝ} {a b : Fin k → P → ℝ} {g : P → Λ}

theorem eventually_local [Fintype ι] (h : -A ∈ Y.Convex) (F : ι → P → ℝ) (d : ∀ i, F i ∈ Y.Div) {c : ℝ} (one : 1 ≤ c) (l : ∀ p, 0 < A p → ∃ i, A p ≤ c * F i p) :
    ∀ᶠ T in Y.rich, ∀ t a, 0 ≤ a → T.Additive (fun _ => True) t → (∀ i N, KilledByDominatedDivisor T 2⁻¹ (F i ⊓ A) N → |t N| ≤ a * T.mass N) →
      ∀ M, T.LiesOn A M → |t M| ≤ T.cost 1 ^ 2 * a * T.mass M := by
  have dA : A ∈ Y.Div := by simpa using Space.mem_div h
  have pos i : 0 ≤ c • F i ⊔ 0 := le_sup_right
  obtain ⟨G, hG, e⟩ := exists_parts (Y := Y) (D := A ⊔ 0) univ (fun i => by divisor) pos (by divisor) le_sup_right fun p => by
    rw [Finset.sum_apply]
    obtain q | q := le_or_gt (A p) 0
    · exact (max_eq_right q).trans_le (sum_nonneg fun i _ => pos i p)
    obtain ⟨i, x⟩ := l p q
    exact (max_le_max x le_rfl).trans (single_le_sum (f := fun i => (c • F i ⊔ 0) p) (fun i _ => pos i p) (mem_univ i))
  filter_upwards [eventually_nef h, eventually_nef (Y.sup_mem h (zero_mem _)), eventually_all.2 fun i => eventually_div (hG i).1] with T n n' dG t a pa add x M on
  obtain ⟨R, pR, dom⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun s : Finset ι => eventually_dom (sum_mem (t := s) fun i _ => dG i))).exists
  obtain ⟨ε, pε, dom⟩ : ∃ ε > (0 : ℝ), ∀ s : Finset ι, T.Dom 2⁻¹ (∑ i ∈ s, ε • G i) := ⟨(2 * R)⁻¹, by positivity, fun s => by
    rw [← smul_sum]; exact ((dom s).smul (abs_of_pos (by positivity)).le).mono (le_of_eq (by field_simp))⟩
  have sup (u : P → ℝ) : ε • u ⊔ 0 = ε • (u ⊔ 0) := by ext p; simp [mul_max_of_nonneg _ _ pε.le]
  have := T.cost_cut_constant_pos le_rfl
  refine ((T.layers (A := ε • A) (by simpa using T.Nef.smul_mem pε.le n) (by rw [← smul_neg, sup]; exact T.Nef.smul_mem pε.le n')
    (on.of_le ε⁻¹ (by simp [pε.ne']))).abs_le (a := a * T.cost 1) thick_top (by simp) add (by positivity) fun N kill => ?_).trans_eq (by ring)
  rw [mul_assoc]
  refine (T.cut_sum le_rfl (fun i => smul_nonneg pε.le (hG i).2.1) (fun s => (dom s).mono (by norm_num))
    (T.kills_mono kill fun p _ => by rw [← smul_sum, e, ← sup]; exact le_max_left ..)).abs_le thick_top (by simp) add pa ?_
  rintro N ⟨i, kill⟩
  refine x i N ⟨_, smul_nonneg pε.le (hG i).2.1, by simpa using dom {i}, kill, fun N on => on.of_smul.of_le c fun p q => ?_⟩
  have y := le_min_iff.1 ((hG i).2.2 p)
  have y₁ := (le_max_iff.1 y.1).resolve_right q.not_ge
  rw [Pi.inf_apply, mul_min_of_nonneg _ _ (by positivity)]
  exact le_min ((le_max_iff.1 y.2).resolve_right q.not_ge) (by nlinarith)

variable (Y z W) in
def NearWeighs (e : P → ℝ) (g : P → Λ) (u : P → ℝ) : Prop :=
  ∃ H ∈ Y.Div, ∀ w : Weight Λ, (∀ x, |w x| ≤ 1) → NearConvex Y z W {p | 0 < e p} (H + weigh g w u)

variable (Y z W) in
structure IsTube (D e m : P → ℝ) (g : P → Λ) (ξ η : P → ℝ) (a b : Fin k → P → ℝ) : Prop where
  div : D ∈ Y.Div ∧ e ∈ Y.Div
  nonneg : 0 ≤ D
  le : D ≤ W ⊔ 0
  edge : IsEdge Y z W (e ⊓ m) ξ η a b
  compact : ∃ K, IsCompact K ∧ ∀ p, 0 < e p → g p ∈ K
  weighs : NearWeighs Y z W e g e
  weighs_inf : NearWeighs Y z W e g (D ⊓ e)

namespace IsTube
variable (π : IsTube Y z W D e m g ξ η a b) (h : IsBand Y z W)
include π h

theorem exists_narrow (U : Λ → Set Λ) (n : ∀ x, U x ∈ 𝓝 x) :
    ∃ (t : Finset Λ) (F : t → P → ℝ) (l : ℕ), (∀ x, F x ∈ Y.Div ∧ ∀ p, 0 < F x p → 0 < W p ∧ W p < 4 * e p ∧ g p ∈ U x) ∧
      ∀ p, l * z p < W p → W p ≤ 3 * e p → ∃ x, W p - l * z p ≤ 12 * F x p := by
  obtain ⟨⟨K, cK, mK⟩, H, dH, near⟩ := And.intro π.compact π.weighs
  choose w one hw using fun x => Weight.exists_bump x (n x)
  choose v cv near using fun x => near (w x).clip (w x).abs_clip_apply_le_one
  obtain ⟨t, -, cover⟩ := cK.elim_nhds_subcover (fun x => {y | 1 < w x y}) fun x _ => (w x).continuous.continuousAt.eventually_const_lt (one x)
  obtain ⟨l, le, near⟩ := ((eventually_ge_atTop 16).and (eventually_all.2 fun x : t => near x 1 one_pos)).exists
  have deep p : 0 ≤ z p ∧ 16 * z p ≤ l * z p := ⟨h.nonneg p, mul_le_mul_of_nonneg_right (mod_cast le) (h.nonneg p)⟩
  simp only [Pi.sub_apply, Pi.add_apply, weigh, abs_le, Set.mem_ofPred_eq] at near
  refine ⟨t, fun x => (v x - H - (2⁻¹ : ℝ) • e) ⊓ ((4 : ℝ) • e - W) ⊓ (W - (l : ℝ) • z), l, fun x => ⟨?_, fun p q => ?_⟩, fun p q s => ?_⟩
  · have := Space.mem_div (cv x); have := π.div.2; have := h.dW; have := h.dz; divisor
  · simp only [Pi.inf_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, lt_min_iff] at q
    refine ⟨by linarith [deep p], by linarith, (hw x _).2 fun zero => ?_⟩
    have := near x p (by linarith [deep p]) (by linarith)
    rw [show (w x).clip (g p) = 0 by simp [Weight.clip_apply, zero]] at this
    linarith [deep p]
  · have pos : 0 < e p := by linarith [deep p]
    obtain ⟨x, mx, lt : 1 < w x (g p)⟩ := Set.mem_iUnion₂.1 (cover (mK p pos))
    have := near ⟨x, mx⟩ p pos q
    rw [show (w x).clip (g p) = 1 by simp [Weight.clip_apply, lt.le]] at this
    refine ⟨⟨x, mx⟩, (div_le_iff₀' (by simp)).1 (le_min (le_min ?_ ?_) ?_)⟩ <;> dsimp at this ⊢ <;> linarith [deep p]

theorem deepNorm {Θ} (thom : IsThom Y k z ξ η Θ) (C : ℕ) (K : ℝ) : ∃ B > 0, ∃ H ∈ Y.Convex, ∀ (V : P → ℝ) (w : Weight Λ), -V ∈ Y.Convex → (∀ x, |w x| ≤ 1) →
    (∀ p, 0 < e p → w (g p) ≠ 0 → W p ≤ e p + m p) → weigh g w (D ⊓ e) ∈ Y.Div →
    ∀ᶠ T in Y.rich, Rules T C K → T.H - H ∈ T.Nef → T.Dom 1 (weigh g w (D ⊓ e)) → ∀ s > 0, T.Dom s z → DeepNorm T z W (T.LiesOn V) (X D) s →
      DeepNorm T z W (fun M => T.LiesOn z M ∧ KilledByDominatedDivisor T 1 (e ⊓ m) M) Θ s →
      DeepNorm T z W (fun M => T.LiesOn z M ∧ T.LiesOn V M) (X (weigh g w (D ⊓ e)) * Θ) s →
      DeepNorm T z W (T.LiesOn V) (X (weigh g w (D ⊓ e)) * Θ) (B * s) := by
  obtain ⟨B, pB, edge⟩ := π.edge.small thom h C K (c := 4 * 4) (by simp)
  obtain ⟨γ, eq⟩ := thom.exists_eq π.edge.left.div π.edge.right.div
  obtain ⟨R, pR, norm⟩ := ample_normLE (Y := Y) C K γ
  obtain ⟨A, pA, tame⟩ := exists_tame C K
  obtain ⟨H₁, dH, near⟩ := π.weighs_inf
  obtain ⟨E, pE, price⟩ : ∃ E > 0, ∀ T : Sheaves P, T.C = C → 2 * T.price 2 * (1 + T.cost 2) = E := by
    obtain ⟨n, x⟩ := price_exists_degreeNormBound_eq_pow C
    exact ⟨2 * (2 * 2) ^ n * (1 + (2 * 2) ^ C), by positivity, fun T c => by rw [x T c, Objects.cost, c]⟩
  have dG := π.edge.div; have ⟨dD, de⟩ := π.div; have dW := h.dW
  obtain ⟨H, cH, all⟩ := edge.and (norm.and ((ample_dom dH one_pos).and ((ample_dom h.dz one_pos).and
    ((ample_dom (Y.Div.smul_mem 4 dG) one_pos).and (ample_dom (u := D - D ⊓ e) (by divisor) one_pos)))))
  refine ⟨(2 ^ C) ^ 2 * (|K| * (A * R + R + E * B + 1 + R) + E * B), by positivity, H, cH, fun V w cV le main du => ?_⟩
  have nn p : 0 ≤ D p ∧ D p ≤ max (W p) 0 ∧ 0 ≤ e p ∧ 0 ≤ m p := ⟨π.nonneg p, π.le p, le_min_iff.1 (π.edge.nonneg p)⟩
  have clip {F u} (f : F ∈ Y.Div) (d : u ∈ Y.Div) (l : ∀ p, 0 < F p → |u p| ≤ 4 * min (e p) (m p)) :
      ∀ᶠ T in Y.rich, ∃ v ∈ T.Div, (∀ p, |v p| ≤ ((4 : ℝ) • (e ⊓ m)) p) ∧ ∀ M, T.LiesOn F M → T.twist (-u) M = T.twist (-v) M := by
    have dv : (u ⊓ (4 : ℝ) • (e ⊓ m)) ⊔ -((4 : ℝ) • (e ⊓ m)) ∈ Y.Div := by divisor
    filter_upwards [eventually_div dv, eventually_twist f (neg_mem d) (neg_mem dv) fun p q => by have := l p q; dsimp; clear * - this; grind] with T d x
    exact ⟨_, d, fun p => by have := nn p; dsimp; clear * - this; grind, x⟩
  suffices x : ∀ ε > (0 : ℝ), ∀ᶠ T in Y.rich, Rules T C K → T.H - H ∈ T.Nef → T.Dom 1 (weigh g w (D ⊓ e)) → ∀ s ≥ ε, T.Dom s z →
      DeepNorm T z W (T.LiesOn V) (X D) s → DeepNorm T z W (fun M => T.LiesOn z M ∧ KilledByDominatedDivisor T 1 (e ⊓ m) M) Θ s →
      DeepNorm T z W (fun M => T.LiesOn z M ∧ T.LiesOn V M) (X (weigh g w (D ⊓ e)) * Θ) s →
      DeepNorm T z W (T.LiesOn V) (X (weigh g w (D ⊓ e)) * Θ) ((2 ^ C) ^ 2 * (|K| * (A * R + R + E * B + 1 + R) + E * B) * s) from
    (eventually_countable_forall.2 fun n : ℕ => x (1 / (n + 1)) (by positivity)).mono fun T x r n d s p => let ⟨i, l⟩ := exists_nat_one_div_lt p; x i r n d s l.le
  intro ε pε
  obtain ⟨t, F, l₀, hF, cover⟩ := π.exists_narrow h (fun x => {y | |w y - w x| ≤ ε ∧ (w x ≠ 0 → w y ≠ 0)}) fun x =>
    ((w.continuous.tendsto x).eventually (Metric.closedBall_mem_nhds _ pε)).and (eventually_imp_distrib_left.2 w.continuous.continuousAt.eventually_ne)
  obtain ⟨u, hu⟩ : ∃ u : t → P → ℝ, u = fun x : t => ε⁻¹ • (weigh g w (D ⊓ e) - w x • (D ⊓ e)) := ⟨_, rfl⟩
  have dv x : u x ∈ Y.Div := by rw [hu]; divisor
  have label (x : t) (c : ℝ) (one : |c| = 1) : NearConvex Y z W {p | 0 < F x p} (H₁ + c • u x) :=
    (near (c • (ε⁻¹ • (w - .const (w x))).clip) fun y => by simpa [one] using Weight.abs_clip_apply_le_one _ y).congr fun p q => by
      obtain ⟨pos, lt, s, -⟩ := (hF x).2 p q
      have := Weight.mul_clip_inv_smul_of_abs_le (w := w - .const (w x)) (x := g p) pε s
      refine ⟨show 0 < e p by linarith, ?_⟩
      simp only [hu, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, weigh, Weight.smul_apply, smul_eq_mul, (eq_inv_mul_iff_mul_eq₀ pε.ne').2 this,
        Weight.sub_apply, Weight.const_apply]
      ring
  have loc := eventually_rich_atTop_swap ((eventually_ge_atTop l₀).mono fun l le => eventually_local (Y := Y) (A := V ⊓ (W - (l : ℝ) • z))
    (by rw [neg_inf, neg_sub, sub_eq_add_neg]; exact Y.sup_mem cV (add_mem (Y.Convex.smul_mem l.cast_nonneg h.convex) h.concave))
    (fun x : Option t => x.elim (W - (2 : ℝ) • e) F) (Option.forall.2 ⟨by dsimp; divisor, fun x => (hF x).1⟩) (c := 12) (by simp) fun p q => by
      have x : l₀ * z p ≤ l * z p := mul_le_mul_of_nonneg_right (mod_cast le) (h.nonneg p)
      have y : 0 ≤ l₀ * z p := mul_nonneg l₀.cast_nonneg (h.nonneg p)
      replace q : l * z p < W p := sub_pos.1 (lt_min_iff.1 q).2
      obtain c | c := le_total (W p) (3 * e p)
      · obtain ⟨i, s⟩ := cover p (x.trans_lt q) c
        exact ⟨some i, (min_le_right ..).trans (by dsimp; linarith)⟩
      · exact ⟨none, (min_le_right ..).trans (by dsimp; linarith)⟩)
  have outer := clip (F := W - (2 : ℝ) • e) (by divisor) du fun p (q : 0 < W p - 2 * e p) => by
    have n := nn p
    by_cases c : w (g p) = 0
    · simpa [weigh, c] using n.2.2
    have := fun x => main p x c
    grw [weigh, abs_mul, le, Pi.inf_apply]; clear * - this n q; grind
  have inner (x : t) := eventually_imp_distrib_left.2 fun ne : w x ≠ 0 => clip (u := D - D ⊓ e) (hF x).1 (by divisor) fun p q => by
    obtain ⟨pos, lt, -, c⟩ := (hF x).2 p q
    have n := nn p; have := main p (by linarith) (c ne)
    dsimp; clear * - this n pos lt; grind
  filter_upwards [eventually_countable_forall.2 fun l : ℕ => eventually_inf (D := V) (by simpa using Space.mem_div cV) (h.deep l),
    all, loc, outer, eventually_all.2 inner, eventually_div dD, eventually_all.2 fun x => (eventually_div (dv x)).and
    (tame h (hF x).1 dH (dv x) (by simpa using label x 1 (by simp)) (by simpa [sub_eq_add_neg] using label x (-1) (by simp)))]
    with T inf all loc outer inner dD tame r n dom s ls dz small flags infty
  obtain ⟨edge, norm, dH, dz₁, dG, dμ⟩ := all r n
  replace norm : T.NormLE (aeval T.log Θ) R := by rwa [← eq, MvPolynomial.aeval_rename]
  have ps := pε.trans_le ls; have pK := r.pos
  filter_upwards [loc, small, infty, edge s ps dz flags, eventually_all.2 fun x => (((tame x).2 r dz₁ dH ε⁻¹ (by positivity)).log_smul (tame x).1 ε).mul norm]
    with l loc small infty edge label c χ test M on
  have add := thick_top.additive_op test.additive (X (weigh g w (D ⊓ e)) * Θ)
  have pc := test.nonneg
  refine (loc _ ((K * (A * R + R + E * B + 1 + R) + E * B) * s * c) (by positivity) add ?_ M (inf l M on.1 on.2)).trans_eq
    (by rw [Objects.cost, r.const, abs_of_pos pK]; ring)
  rw [mul_smul] at edge
  have side {F u v N} (d : T.Dom 1 u) (dv : v ∈ T.Div) (b) (f : KilledByDominatedDivisor T 2⁻¹ (F ⊓ (V ⊓ (W - (l : ℝ) • z))) N) (x) :=
    price T r.const ▸ edge.abs_mul_le (mul_pos pB ps).le dG d dv b (f.mono (inf_le_right.trans inf_le_right)) x test
  rintro (_ | x) N f
  · obtain ⟨v, dv, b, same⟩ := outer
    have := T.mass_nonneg N
    refine (side dom dv b f (same N (f.mono inf_le_left).liesOn)).trans ?_
    rw [← mul_assoc E]; gcongr; exact le_add_of_nonneg_left (by positivity)
  have lies {N'} (i : Inherits T N N') : T.LiesOn V N' ∧ T.LiesOn (W - (l : ℝ) • z) N' :=
    ⟨((f.inherits i).mono (inf_le_right.trans inf_le_left)).liesOn, ((f.inherits i).mono (inf_le_right.trans inf_le_right)).liesOn⟩
  have := T.mass_nonneg N
  refine (r.abs_le h.nonneg dz ps add (a := (A * R + R + E * B + 1) * s * c) (b := R * c) (by positivity) (by positivity) (fun N' i q => ?_)
    ((label x).mono fun δ label N' i => ?_)).trans (le_of_sub_nonneg (le_of_le_of_eq (b := E * B * s * c * T.mass N) (by positivity) (by ring)))
  · have := T.mass_nonneg N'
    grw [infty test ⟨⟨q, (lies i).1⟩, (lies i).2⟩]; gcongr; exact le_mul_of_one_le_left ps.le (le_add_of_nonneg_left (by positivity))
  have pN := T.mass_nonneg N'
  have add := thick_top.additive_op test.additive Θ
  have x₁ : |T.op (X (ε • u x) * Θ) χ N'| ≤ A * R * s * c * T.mass N' + R * c * slope T δ N' z := by
    grw [op_apply, map_mul, MvPolynomial.aeval_X, label c χ N' test ((f.inherits i).mono (inf_le_inf_left _ inf_le_right)).liesOn, abs_of_pos pε,
      mul_inv_cancel₀ pε.ne', ← show ε ≤ s from ls]
    apply le_of_eq; ring
  have x₂ : |w x * T.op (X D * Θ) χ N'| ≤ s * (R * c) * T.mass N' := by
    grw [abs_mul, le, one_mul, op_mul]; exact small (norm thick_top test) (lies i)
  have x₃ : |w x * T.op (X (D - D ⊓ e) * Θ) χ N'| ≤ E * (B * s) * c * T.mass N' := by
    by_cases ne : w x = 0
    · rw [ne, zero_mul, abs_zero]; positivity
    obtain ⟨v, dv, b, same⟩ := inner x ne
    grw [abs_mul, le, one_mul]; exact side dμ dv b (f.inherits i) (same _ ((f.inherits i).mono inf_le_left).liesOn)
  have dE := sub_mem dD dμ.div
  have y := thick_top.op_X_add (M := N') add trivial dE dμ.div
  rw [sub_add_cancel] at y
  rw [show weigh g w (D ⊓ e) = ε • u x + w x • (D - (D - D ⊓ e)) by simp [hu, pε.ne'], op_mul, thick_top.op_X_add add trivial (T.Div.smul_mem _ (tame x).1) (T.Div.smul_mem _ dE),
    thick_top.op_X_smul (thick_top.exists_op test _).choose_spec trivial dE]
  rw [op_mul] at x₁ x₂ x₃
  rw [y] at x₂
  have : 0 ≤ s * c * T.mass N' := by positivity
  rw [abs_le] at x₁ x₂ x₃ ⊢; constructor <;> linarith

end IsTube
end FormsAsCovers.Near
