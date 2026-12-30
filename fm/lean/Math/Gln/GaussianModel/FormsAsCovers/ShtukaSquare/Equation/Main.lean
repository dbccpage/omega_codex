import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Equation.Local
namespace FormsAsCovers.Blur.Equation
open Grand GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Set Filter Topology MeasureTheory Diagonal Skoda
open QuaternionForms hiding red ulim Profile
open Grand.Variety (late Consts)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {S : Square L n} {𝓖 : Setting L n} {K : Type} [OpField K] [Consts K S.F]
  {a : Size n} {𝔾 : Subgroup (Label n)} {A A' A₁ A₂ : Set (Label n)} {θ θ' r t t' C : ℝ} {b b' : S.R} {P : Places S 𝓖}

theorem IsEqn.ae_hasMean (e : IsEqn S A (t, t) b θ r) (p : 0 ≤ t) (P : Places S 𝓖) : ∀ᵐ x ∂P.μ, HasMean (P.val x b) := by
  obtain ⟨C, -, mod⟩ := P.moderate
  have k := mod t p _ e.deg
  rw [theta_mul (-_), neg_add_cancel, theta_zero, one_mul] at k
  filter_upwards [k.1, ae_lt_top (P.measurable _).len (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (k.2 ((isUnit_theta _).mul e.unit)))] with x a b
  exact ⟨b.ne, Valued.LengthLaw.pole_ne_top a⟩

theorem Under.mono {w w'} (h : Under A (t, t) θ r P w) (a : A ⊆ A') (b : t' ≤ t) (c : θ ≤ θ') (d : w' ≤ w) : Under A' (t', t') θ' r P w' := fun s e =>
  (h s ⟨e.deg.mono ⟨b, b⟩, e.unit, (e.near.subset a).mono c le_rfl⟩).mono fun x k η m => k η (d x m)

theorem Under.union {w} (h : Under (A ∪ A') (t + t', t + t') θ r P w) (p : 0 ≤ t) (p' : 0 ≤ t') :
    ∃ w₁ w₂, Under A (t, t) θ r P w₁ ∧ Under A' (t', t') θ r P w₂ ∧ ∀ x, ∀ η ∈ w x, η / 2 ∈ w₁ x ∨ η / 2 ∈ w₂ x := by
  let Z (q : ℚ) (b : S.R) := {x | QuaternionForms.mean (P.val x b) < q}
  have (q : ℚ) := Measure.exists_ae_subset_biUnion_countable P.μ (C := Z q '' {b | IsEqn S A (t, t) b θ r})
    (forall_mem_image.2 fun b _ => measurableSet_lt (P.measurable b).mean measurable_const)
  choose 𝓩 sub count all using this
  refine ⟨fun x => {η | ∀ q : ℚ, x ∈ ⋃₀ 𝓩 q → η ≤ q}, fun x => {η | 2 * η ∈ w x ∧ ∃ q : ℚ, x ∈ ⋃₀ 𝓩 q ∧ q < η}, fun b e => ?_, fun b' e' => ?_,
    fun x η m => or_iff_not_imp_left.2 fun k => ⟨by rwa [mul_div_cancel₀ _ two_ne_zero], by simpa only [mem_ofPred, not_forall, not_le, exists_prop] using k⟩⟩
  · filter_upwards [ae_all_iff.2 fun q => all q _ (mem_image_of_mem _ e)] with x k η m
    exact le_of_forall_lt_rat_imp_le fun q l => m q (k q l)
  have key (q) (Y) (m : Y ∈ 𝓩 q) : ∀ᵐ x ∂P.μ, x ∈ Y → ∀ η ∈ w x, η ≤ q + QuaternionForms.mean (P.val x b') := by
    obtain ⟨b, e, rfl⟩ := sub q m
    filter_upwards [h (b * b') ⟨e.deg.mul e'.deg, e.unit.mul e'.unit, (e.near.mul_right e'.deg.poly).union (e'.near.mul_left e.deg.poly)⟩, e.ae_hasMean p P, e'.ae_hasMean p' P,
      P.mul e.deg.isFunction e'.deg.isFunction] with x l a a' mul (k : _ < (q : ℝ)) η m
    grw [l η m, mul, mean_mul a a', k]
  filter_upwards [ae_all_iff.2 fun q => (ae_ball_iff (count q)).2 (key q)] with x k η ⟨m, q, ⟨Y, i, j⟩, l⟩
  linarith [k q Y i j _ m]

namespace Parted
variable {h : Facts S 𝓖 K}

protected theorem symm (k : Parted h a r A A') : Parted h a r A' A :=
  have ⟨θ, p, t, q, C, c, k⟩ := k; ⟨θ, p, t, q, C, c, fun P w x y => k P w y x⟩

theorem subset (k : Parted h a r A₂ A') (l : A₁ ⊆ A₂) : Parted h a r A₁ A' :=
  have ⟨θ, p, t, q, C, c, k⟩ := k; ⟨θ, p, t, q, C, c, fun P w x => k P w (x.mono l le_rfl le_rfl le_rfl)⟩

theorem empty : Parted h a r ∅ A' :=
  ⟨1, one_pos, 0, le_rfl, 0, le_rfl, fun P w k _ => by simpa [P.one] using k 1 ⟨.of_sec S.one_mem, isUnit_one, .empty⟩⟩

theorem union (x : Parted h a r A₁ A') (y : Parted h a r A₂ A') : Parted h a r (A₁ ∪ A₂) A' := by
  obtain ⟨θ, p, t, q, C, c, k⟩ := x
  obtain ⟨θ', p', t', q', C', c', k'⟩ := y
  refine ⟨min θ θ', by positivity, t + t', by positivity, 2 * (C + C'), by positivity, fun P w low low' => ?_⟩
  obtain ⟨w₁, w₂, l₁, l₂, split⟩ := low.union q q'
  replace low' : Under A' (t + t', t + t') (min θ θ') r P fun x => {η | ∃ τ ∈ w x, η ≤ τ} := fun b e => (low' b e).mono fun x k η ⟨τ, m, l⟩ => l.trans (k τ m)
  filter_upwards [k P _ (l₁.mono le_rfl le_rfl (by simp) inf_le_left) (low'.mono le_rfl (by linarith) (by simp) inf_le_right),
    k' P _ (l₂.mono le_rfl le_rfl (by simp) inf_le_left) (low'.mono le_rfl (by linarith) (by simp) inf_le_right)] with x k k' η m
  have a₁ := mul_nonneg c (heights_nonneg h a P x); have a₂ := mul_nonneg c' (heights_nonneg h a P x)
  by_contra! big
  obtain s | s := split x η m
  exacts [by linarith [k _ ⟨s, η, m, by linarith⟩], by linarith [k' _ ⟨s, η, m, by linarith⟩]]

theorem of_local (c : IsCompact A) (k : ∀ l ∈ A, ∃ N ∈ 𝓝 l, Parted h a r N A') : Parted h a r A A' :=
  c.induction_on (p := (Parted h a r · A')) empty (fun _ _ l k => k.subset l) (fun _ _ => union) fun l m => (k l m).imp fun _ => .imp_left mem_nhdsWithin_of_mem_nhds

end Parted

theorem deg_of_mem {D} (m : b ∈ S.sec D) : Deg S D (S.theta (-D) * b) := by simpa [Deg]

theorem below_iff {w} : P.Below w (S.eqns A) (C, C) ↔ ∀ θ ≥ 0, ∀ s, Deg S (θ * C, θ * C) s → S.Nearly A θ 0 s → ∀ᵐ x ∂P.μ, (θ * w x : ℝ) ≤ v (P.val x s) :=
  forall₂_congr fun θ _ => ⟨fun h s d e => by
    simpa only [Prod.smul_mk, smul_eq_mul, theta_mul, neg_add_cancel, theta_zero, one_mul] using h _ ⟨d, e.mul_left (theta_poly _)⟩,
    fun h _ m => h _ (deg_of_mem m.1) (m.2.mul_left (theta_poly _))⟩

theorem below_mono {w} (h : P.Below w (S.eqns A) (C, C)) (l : t ≤ C) : P.Below w (S.eqns A) (t, t) :=
  below_iff.2 fun θ p s d => below_iff.1 h θ p s (d.mono ⟨by dsimp only; gcongr, by dsimp only; gcongr⟩)

theorem HasOrder.le_v {E : Type} [VField E] {m s : E} (h : HasOrder t m) (l : (r : ℝ) ≤ v (m * s)) (e : t' + t ≤ r) : (t' : ℝ) ≤ v s :=
  le_v_iff_rks.2 fun u k => by simpa [h.rks_mul_left] using le_v_iff_rks.1 l (u + t) (by linarith)

theorem IsTranslation.below {g g' φ m w} {ρ : P.Index → ℝ} (tr : IsTranslation S 𝓖 a g g' φ m) (order : ∀ t ≥ 0, ∀ᵐ x ∂P.μ, HasOrder (t * ρ x) (P.val x (m t))) (pt : 0 ≤ t)
    (low : P.Below w (S.eqns A) (t + C, t + C)) : P.Below (fun x => w x - t * ρ x) (S.eqns A) (C, C) := below_iff.2 fun θ p s d near => by
  have deg := tr.deg_self (mul_nonneg p pt)
  filter_upwards [below_iff.1 low θ p _ (by rw [mul_add]; exact deg.mul d) (near.mul_left deg.poly), order _ (mul_nonneg p pt), P.mul deg.isFunction d.isFunction] with x l o mul
  exact o.le_v (mul ▸ l) (by linarith)

variable (h : Facts S 𝓖 K)

theorem IsTranslation.exists_order {g g' φ m} (tr : IsTranslation S 𝓖 a g g' φ m) (P : Places S 𝓖) : ∃ ρ : P.Index → ℝ, Measurable ρ ∧
    (∀ᵐ x ∂P.μ, ρ x = a (g.1⁻¹ • chain h P S.y (by simp) x) + a (g'.1⁻¹ • chain h P S.x (by simp) x) - heights h a P x) ∧
    ∀ t ≥ 0, ∀ᵐ x ∂P.μ, HasOrder (t * ρ x) (P.val x (m t)) := by
  have order := tr.order (isChainAt h P S.y) (isChainAt h P S.x)
  have e := (order 1 zero_le_one).mono fun x k => (le_antisymm k.mean_mem.2 k.mean_mem.1).trans (one_mul _)
  exact ⟨_, (P.measurable (m 1)).mean, e, fun t p => by filter_upwards [order t p, e] with x k e; rwa [e]⟩

variable (flows : HasFlows S) (hodge : IsHodge S 𝓖 a 𝔾) (frames : HasFrames S 𝓖)
include h flows hodge frames

theorem exists_cell : ∃ β ∈ 𝓝 (1 : Label n), ∀ A ⊆ β, ∀ A' ⊆ β, IsCompact A → IsCompact A' → Disjoint A A' → ∀ᶠ C in atTop,
    ∀ (P : Places S 𝓖) w, Measurable w → P.Below w (S.eqns A) (C, C) → P.Below w (S.eqns A') (C, C) → ∀ᵐ x ∂P.μ, w x ≤ 0 := by
  obtain ⟨r, pr, loc⟩ := exists_local h hodge frames
  obtain ⟨β, mem, loc⟩ := mem_prod_self_iff.1 (nhds_prod_eq.ge loc)
  refine ⟨β, mem, fun A sub A' sub' c c' dis => ?_⟩
  obtain ⟨θ, pθ, t, -, C, pC, key⟩ : Parted h a r A A' := .of_local c fun l m =>
    c'.induction_on (p := fun A' => ∃ N ∈ 𝓝 l, Parted h a r N A') ⟨_, univ_mem, Parted.empty.symm⟩ (fun _ _ l ⟨N, m, k⟩ => ⟨N, m, (k.symm.subset l).symm⟩)
      (fun _ _ ⟨N, m, k⟩ ⟨N', m', k'⟩ => ⟨_, inter_mem m m', ((k.subset inter_subset_left).symm.union (k'.subset inter_subset_right).symm).symm⟩) fun l' m' =>
      have ⟨N, a, N', b, k⟩ := loc (mk_mem_prod (sub m) (sub' m')) (dis.ne_of_mem m m'); ⟨N', mem_nhdsWithin_of_mem_nhds b, N, a, k⟩
  obtain ⟨C₁, p₁, l₁⟩ := exists_ge_ge 0 ((θ * r)⁻¹ * t)
  have pos := mul_pos pθ pr
  obtain ⟨C₂, p₂, rfl⟩ : ∃ C₂ ≥ 0, θ * r * C₂ = C := ⟨_, by positivity, mul_div_cancel₀ _ pos.ne'⟩
  obtain ⟨T, fin, group, halves⟩ := hodge.halves _ one_half_pos
  filter_upwards [eventually_ge_atTop (2 * C₂ + C₁)] with C big P w mw low low'
  have step (g) (mem : g ∈ T) : ∀ᵐ x ∂P.μ, w x + C₂ * heights h a P x ≤
      2 * C₂ * (a (g.1⁻¹ • chain h P S.y (by simp) x) + a (g.1⁻¹ • chain h P S.x (by simp) x)) := by
    obtain ⟨φ, m, tr⟩ := hodge.act (group mem) (group mem)
    obtain ⟨ρ, mρ, e, order⟩ := tr.exists_order h P
    have under {A} (low : P.Below w (S.eqns A) (C, C)) : Under A (t, t) θ r P fun x => {θ * r * (w x - 2 * C₂ * ρ x)} := fun b eqn => by
      simp only [mem_singleton_iff, forall_eq]
      exact eqn.ae_le_mean h pr flows (mw.fun_sub (mρ.const_mul _)) pθ (below_mono (tr.below order (by positivity) (below_mono low big)) l₁)
    filter_upwards [key P _ (under low) (under low'), e] with x k e
    linear_combination le_of_mul_le_mul_left ((k _ rfl).trans_eq (mul_assoc ..)) pos + 2 * C₂ * e
  filter_upwards [fin.eventually_all.2 step, hodge.generic (by simp) (isChainAt h P S.y), hodge.generic (by simp) (isChainAt h P S.x)] with x step gen gen'
  obtain ⟨g, mem, l, l'⟩ := halves _ _ gen gen'
  have k := step g mem
  rw [heights] at k; linear_combination k + 2 * C₂ * (l + l')

end FormsAsCovers.Blur.Equation
