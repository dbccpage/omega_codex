import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.PointTests
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.Independence
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Counts.Cosets

noncomputable section

namespace SteinbergRankThree.Coordinates.Many.Change
open Filter Topology GaussianFoundations Maass RankTwoForms Half Real Matrix
open Fintype (card)

variable [Datum] {σ : Scale} {α : Type} {𝕜 : Coef} {z : Fin 3 → Cl} {m : σ → ℕ} {B w w' H M : ℝ} {V : Set Addr} {A : α → Addr → ℝ}

theorem coeff_smul {c : Cl} (h : c ≠ 0) (m a k n) :
    (shifted (site z a) (binom₃ z m k)).coeff n = c ^ n.degree * (shifted (site (c • z) a) (binom₃ (c • z) m k)).coeff n := by
  have e (k x) : (binom z m k).taylor (dot z x) = ((binom (c • z) m k).taylor (dot (c • z) x)).comp (.C c * .X) := Polynomial.funext fun t => by
    simp only [Polynomial.taylor_eval, Polynomial.eval_comp, binom, Polynomial.eval_prod, dot_smul_left, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X]
    exact Finset.prod_congr rfl fun _ _ => by field_simp
  change (shifted _ (pure₃ _)).coeff n = _ * (shifted _ (pure₃ _)).coeff n
  simp only [shifted_pure₃, coeff_pure₃, site_apply, e, Polynomial.comp_C_mul_X_coeff, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finsupp.degree_eq_sum]
  ring

def widen (l : w ≤ w') (i : σ) : Idx m w i ↪ Idx m w' i :=
  ⟨fun k j => (k j).castLE (by gcongr), fun _ _ h => funext fun j => Fin.castLE_injective _ (congrFun h j)⟩

theorem point_widen (l : w ≤ w') (a i r k) : point z m w' A a i r (widen l i k) = point z m w A a i r k := rfl

theorem tendsto_ratio {m' : σ → ℕ} (P : σ.Poly fun i => ℓ ^ m i) (P' : σ.Poly fun i => ℓ ^ m' i) (p : 0 < w) (q : 0 < w') :
    Tendsto (fun i => (card (Idx m w i) / ((ℓ ^ (3 * m i) / ℓ ^ (3 * m' i)) ^ 3 * card (Idx m' w' i)) : ℝ)) σ.𝒰 (𝓝 (w ^ 3 / w' ^ 3)) := by
  refine ((hasSize_idx P p.le).tendsto.div (hasSize_idx P' q.le).tendsto (by positivity)).congr fun i => ?_
  have : (0 : ℝ) < ℓ := mod_cast ell_pos
  have : (0 : ℝ) < σ.N i := mod_cast (σ.base_pos i).trans_le (σ.base_le i)
  simp only [Pi.div_apply, unitDeg, Nat.cast_pow, Nat.cast_mul]; field_simp

theorem exists_window [Finite α] (h : ∀ a, IsThickness (A a)) : ∃ V H, IsCompact V ∧ 0 ≤ H ∧ Window V H A := by
  choose V c v using fun a => (h a).compact
  choose H _ l using fun a => (h a).exists_le
  obtain ⟨T, t⟩ := (Set.finite_range H).bddAbove
  exact ⟨_, max T 0, isCompact_iUnion c, le_sup_right, fun a u p => ⟨le_sup_of_le_left ((l a u).trans (t ⟨a, rfl⟩)),
    Set.mem_iUnion.2 ⟨a, by_contra fun n => (v a u n).not_gt p⟩⟩⟩

variable {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] [Finite α] (Y : α → K.Sub Unit)

theorem exists_length_bound (B : ℝ) (p : 0 < w) (n : 0 ≤ M) : ∃ C, ∀ {m : σ → ℕ} {z} (A), (σ.Poly fun i => ℓ ^ m i) → HasBoundedDistortion z B →
    length Y M (point z m w A) ≤ C := by
  obtain ⟨C, c, h⟩ := exists_atMost (σ := σ) B w
  refine ⟨M + C, fun {m z} A P b => ?_⟩
  obtain ⟨𝕜, k⟩ := exists_coef z
  exact (length_le_passing Y (over_point A P p b k) (h A P b) (by positivity)).trans
    (mul_le_of_le_one_left (by positivity) (sub_le_self _ (portion_nonneg _)))

theorem length_le_smul (P : σ.Poly fun i => ℓ ^ m i) (p : 0 < w) (b : HasBoundedDistortion z B) (win : Window V H A) (h : 0 ≤ H) {c : Cl} {t : ℝ}
    (n : c ≠ 0) (t₀ : 0 ≤ t) (l : ‖c‖ ≤ exp t) : length Y M (point z m w A) ≤ length Y M (point (c • z) m w A) + 2 * (t * H) := by
  obtain ⟨𝕜, k, k'⟩ := ((eventually_all.2 fun j => Coef.eventually_mem (z j)).and (Coef.eventually_mem c)).exists
  have o := over_point A P p b k
  rw [← one_mul (length ..)]
  refine length_le Y o (over_point A P p (b.smul n) fun j => mul_mem k' (k j)) (HasSize.self o.poly o.nonempty).tendsto (by positivity)
    (.of_forall fun i => ⟨1, fun u v => ?_, fun a x _ le r => ?_⟩)
  · rw [one_apply]; split <;> simp <;> positivity
  specialize le r
  rw [one_mulVec] at le; rw [point_mulVec] at le ⊢
  split_ifs at le ⊢ with j
  swap; simpa using (exp_pos _).le
  have N : (0 : ℝ) ≤ σ.N i := Nat.cast_nonneg _
  have d := j.2.le.trans (mul_le_mul_of_nonneg_right (win a _ (pos_of_mul_pos_left ((Nat.cast_nonneg _).trans_lt j.2) N)).1 N)
  have e : (shifted (site z (matL r.1)) (poly z i x)).coeff r.2 = c ^ r.2.degree * (shifted (site (c • z) (matL r.1)) (poly (c • z) i x)).coeff r.2 := by
    simp only [poly, Fintype.linearCombination_apply, map_sum, map_smul, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, coeff_smul (z := z) n,
      Finset.mul_sum, mul_smul_comm]
  grw [e, norm_mul, norm_pow, l, le]
  rw [← exp_nat_mul, ← exp_add, exp_le_exp]; nlinarith

theorem eventually_degree (B : ℝ) (p : 0 < w) (n : 0 ≤ M) : ∀ᶠ w' in 𝓝[>] w, ∀ {m : σ → ℕ} {z} (A), (σ.Poly fun i => ℓ ^ m i) → HasBoundedDistortion z B →
    length Y M (point z m w' A) ≤ length Y M (point z m w A) + 1 := by
  classical
  obtain ⟨C, c, most⟩ := exists_atMost (σ := σ) B (w + 1)
  have near : ∀ᶠ w' in 𝓝 w, 1 - (M + C + 1)⁻¹ < w ^ 3 / w' ^ 3 :=
    continuousAt_const.eventually_lt (by fun_prop (disch := positivity)) (by rw [div_self (by positivity), sub_lt_self_iff]; positivity)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (near.and (gt_mem_nhds (lt_add_one w)))] with w' (l : w < w') ⟨near, l'⟩ m z A P b
  obtain ⟨𝕜, k⟩ := exists_coef z
  have q := p.trans l
  have o := over_point A P q b k
  have top : AtMost (point z m w' A) C := (most A P b).mono fun i h a r u => h a r (widen l'.le i u)
  let T : Tests α (Rows σ) (Idx m w') := fun a i => .of fun r u => if u ∈ Set.range (widen l.le i) then point z m w' A a i r u else 0
  have o' : Over 𝕜 T := ⟨o.poly, o.nonempty, ⟨C, top.mono fun i h a r u => by simp only [T, of_apply]; split; exacts [h .., by simpa using (exp_pos _).le]⟩,
    o.mem.mono fun i h a r u => by simp only [T, of_apply]; split; exacts [h .., zero_mem _]⟩
  have one (i) : ((ℓ : ℝ) ^ (3 * m i) / ℓ ^ (3 * m i)) ^ 3 = 1 := by rw [div_self (pow_pos (mod_cast ell_pos) _).ne', one_pow]
  have t := tendsto_ratio P P p q
  have t' := tendsto_ratio P P q p
  simp only [one, one_mul] at t t'
  have h₁ := length_le Y (M := M) o' (over_point A P p b k) t' le_rfl <| .of_forall fun i => by
    refine ⟨.of fun u => Pi.single (widen l.le i u) 1, fun u v => by rw [of_apply, Pi.single_apply]; split <;> simp, fun a x _ le r => ?_⟩
    convert le r using 2
    · refine (Fintype.sum_of_injective _ (widen l.le i).injective _ _ (fun u n => ?_) fun u => ?_).symm
      · simp only [T, of_apply, n, ↓reduceIte, zero_mul]
      · simp [T, point_widen, mulVec]
    · simp
  have h₂ := length_le_add Y (ε := (M + C + 1)⁻¹) (M := M) o o' top (by positivity) <| by
    filter_upwards [t.eventually (lt_mem_nhds near), o.nonempty] with i h _
    refine ⟨(Finset.univ.map (widen l.le i))ᶜ.image (Pi.single · 1), ?_, Finset.forall_mem_image.2 fun u _ v => by rw [Pi.single_apply]; split <;> simp,
      fun a x _ zero le r => ?_⟩
    · grw [Finset.card_image_le, Finset.card_compl, Nat.cast_sub (Finset.card_le_univ _), Finset.card_map, Finset.card_univ]
      linarith [(lt_div_iff₀ (mod_cast Fintype.card_pos)).1 h]
    · refine le_of_eq_of_le (congrArg _ (Finset.sum_congr rfl fun u _ => ?_)) (le r)
      simp only [T, of_apply]; split_ifs with n; rfl
      simp [show x u = 0 by simpa using Finset.forall_mem_image.1 zero (x := u) (by simpa using n)]
  have := le_mul_of_one_le_left (length_nonneg Y (M := M) (b := T)) ((one_le_div (by positivity)).2 (by gcongr) : 1 ≤ w' ^ 3 / w ^ 3)
  linarith [(inv_mul_le_one_of_le₀ (by linarith) (by positivity) : (M + C + 1)⁻¹ * (M + C) ≤ 1)]

theorem cutMap_mem (h : ∀ j, z j ∈ 𝕜) (γ m' i a u v) : cutMap (m := m) (w := w) z γ m' w' i a (Pi.single u 1) v ∈ 𝕜 := by
  obtain ⟨q, e⟩ := exists_map_shifted h (m i) a fun j => u j
  rw [cutMap_apply, poly, Fintype.linearCombination_apply_single, one_smul, ← e]
  have := map_coef₃ (z := fun j => ⟨_, site_mem h γ j⟩) (m := m' i) (f := q) 𝕜.field.val (v ·)
  exact Set.mem_of_eq_of_mem (s := (𝕜 : Set Cl)) this.symm (Subtype.prop _)

theorem length_le_cut {m' : ℕ} (γ : Γ) {A' : α → Addr → ℝ} (P : σ.Poly fun i => ℓ ^ m i) (p : 0 < w) (q : 0 < w') (b : HasBoundedDistortion z B)
    (cut : ∀ᶠ i in σ.𝒰, IsCut w w' m (fun _ => m') z (matL γ.1) 1 M 1 i)
    (h : ∀ᶠ i in σ.𝒰, ∃ (n : ℕ) (c : Fin (n + 1) → D), (Represents (matL γ.1) m' (m i) fun s => matL (c s)) ∧
      ∀ s a d, 0 < A a (addr (d * γ.1 + c s)) → A a (addr (d * γ.1 + c s)) ≤ A' a (addr d)) :
    w ^ 3 / w' ^ 3 * length Y M (point z m w A) ≤ length Y M (point (site z (matL γ.1)) (fun _ : σ => m') w' A') + 2 * 1 := by
  obtain ⟨n, h⟩ := h.choice
  obtain ⟨c, h⟩ := Filter.skolem.1 h
  obtain ⟨𝕜, k⟩ := exists_coef z
  have P' : σ.Poly fun _ => ℓ ^ m' := .const _
  have det : (matL γ.1.1).det = 1 := (Γ.toSL γ).2
  have o := over_point A' P' q (b.site (det_matL_ne_zero γ.1)) (site_mem k _)
  have N : ∀ᶠ i in σ.𝒰, (card (Fin (n i + 1)) : ℝ) = (ℓ ^ (3 * m i) / ℓ ^ (3 * m')) ^ 3 := h.mono fun i h => by
    simpa only [det, norm_one, one_mul, Fintype.card_fin, Nat.cast_succ] using h.1.card
  have S : σ.Poly fun i => card (Fin (n i + 1)) := (P.pow 9).imp fun j e => by
    filter_upwards [e, N] with i e N
    refine le_trans (Nat.cast_le (α := ℝ).1 ?_) e
    grw [N, div_le_self (by positivity) (one_le_pow₀ (mod_cast one_lt_ell.le))]; push_cast; ring_nf; rfl
  rw [← length_copies Y S (.of_forall fun _ => inferInstance) o]
  refine length_le Y (over_point A P p b k) ⟨by simpa only [Fintype.card_prod] using S.mul o.poly, o.nonempty.mono fun _ _ => inferInstance, ?_, ?_⟩
    ((tendsto_ratio P P' p q).congr' (N.mono fun i e => by simp only [Fintype.card_prod, Nat.cast_mul, e])) zero_le_one ?_
  · exact o.bounded.imp fun C h => Eventually.mono h fun i h a r u => by
      simp only [copies, kroneckerMap_apply, one_apply]; split <;> simp [h, (exp_pos _).le]
  · exact o.mem.mono fun i h a r u => by simp only [copies, kroneckerMap_apply, one_apply]; split <;> simp [h]
  filter_upwards [cut, h] with i cut ⟨rep, le⟩
  refine ⟨LinearMap.toMatrix' (.pi fun u => .proj u.2 ∘ₗ cutMap z (matL γ.1) (fun _ => m') w' i (matL (c i u.1))), fun u v => ?_, fun a x int small r => ?_⟩
  · rw [LinearMap.toMatrix'_apply]
    exact ⟨cutMap_mem k .., (norm_le_pi_norm _ u.2).trans ((cut.norm_le _ (rep.mem _) _).trans (by simp [Pi.norm_single]))⟩
  rw [point_mulVec]; split_ifs with j
  swap; simpa using (exp_pos _).le
  obtain ⟨s, y, cl, e⟩ := rep.cover _ j.1
  obtain ⟨d, f⟩ : ∃ d, r.1 = d * γ.1 + c i s := ⟨(r.1 - c i s) * (γ.1⁻¹ : Dˣ), by simp⟩
  obtain rfl : matL d = y := (Units.mul_left_inj (unitMat γ.1)).1 (by simpa [f] using e)
  have N : (0 : ℝ) ≤ σ.N i := Nat.cast_nonneg _
  have lt := j.2
  rw [f] at lt
  have j' : (d, r.2) ∈ jetsOf m' (σ.N i) (A' a) :=
    ⟨cl, lt.trans_le (mul_le_mul_of_nonneg_right (le s a d (pos_of_mul_pos_left ((Nat.cast_nonneg _).trans_lt lt) N)) N)⟩
  have one {ι κ : σ → Type} [∀ i, Fintype (ι i)] (b : Tests α κ ι) (y r) :
      (copies (fun i => Fin (n i + 1)) b a i *ᵥ y) (s, r) = (b a i *ᵥ fun u => y (s, u)) r := by
    simp [copies, mulVec, dotProduct, Fintype.sum_prod_type, one_apply]
  specialize small (s, d, r.2)
  rw [one, LinearMap.toMatrix'_mulVec, point_mulVec, ite_eq_left j'] at small
  have err := (size_one_le_iff.1 (cut.error _ (rep.mem s) x) _ cl r.2).trans
    (mul_le_of_le_one_right (exp_pos _).le ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun u => (int u).2))
  rw [map_sub, MvPolynomial.coeff_sub, shifted_shifted] at err
  nth_rw 1 [site_site, ← map_add, ← e] at err
  have := (IsUltrametricDist.norm_add_le_max ..).trans (max_le err (small.trans (exp_le_exp.2 (by linarith))))
  exact le_of_eq_of_le (congrArg _ (sub_add_cancel ..).symm) this

open scoped Pointwise in
theorem eventually_length_le (γ : Γ) (hA : ∀ a, IsThickness (A a)) {𝒞 : Set G} (c : IsCompact 𝒞) (B : ℝ) (p : 0 < w) (n : 0 ≤ M) :
    ∀ᶠ m' : ℕ in atTop, ∀ {m : σ → ℕ} {z}, (σ.Poly fun i => ℓ ^ m i) → (∀ᶠ i in σ.𝒰, Inside (matL γ.1) m' (m i)) → HasBoundedDistortion z B → ∀ g ∈ 𝒞,
      length Y M (point z m w (seen g A)) ≤ length Y M (point (site z (matL γ.1)) (fun _ : σ => m') w (seen (Γ.toG γ * g) A)) + 5 := by
  classical
  obtain ⟨V, H, cV, H₀, win⟩ := exists_window hA
  obtain ⟨U, cU, nU⟩ := exists_compact_mem_nhds (0 : Addr)
  obtain ⟨C, bound⟩ := exists_length_bound Y B p n
  have near : ∀ᶠ w' in 𝓝 w, (1 - w ^ 3 / w' ^ 3) * C < 1 :=
    ContinuousAt.eventually_lt (by fun_prop (disch := positivity)) continuousAt_const (by simp [p.ne'])
  obtain ⟨w', ⟨deg, near⟩, l : w < w'⟩ := (((eventually_degree Y (stretch (matL γ.1) * B) p n).and (nhdsWithin_le_nhds near)).and self_mem_nhdsWithin).exists
  obtain ⟨η, η₀, lip⟩ := exists_length_le Y ((cV.add cU.neg).mul (c.image (f := fun g => (Γ.toG γ * g)⁻¹.1.1) (by fun_prop))) (H + 1)
    (stretch (matL γ.1) * B) M p n
  have small : ∀ᶠ v in 𝓝 (0 : Addr), v ∈ U ∧ ∀ a u, A a u - min η 1 ≤ max (A a (u + -v)) 0 := .and nU <| eventually_all.2 fun a =>
    (continuous_neg.tendsto' 0 0 neg_zero).eventually ((hA a).eventually_le (by positivity))
  have all := c.eventually_forall_of_forall_eventually (x₀ := (0 : Addr)) (P := fun v g => v * g.1.1 ∈ {v | v ∈ U ∧ ∀ a u, A a u - min η 1 ≤ max (A a (u + -v)) 0})
    fun g _ => (Continuous.tendsto' (f := fun x : Addr × G => x.1 * x.2.1.1) (by fun_prop) (0, g) 0 (by simp)).eventually small
  obtain ⟨m₀, cut⟩ := exists_isCut (w := w) (w' := w') B (det_matL_ne_zero γ.1) (by simpa using l) 1 M
  filter_upwards [eventually_ge_atTop m₀, eventually_represents γ.1 all] with m' big rep m z P ins b g mem
  let A' a u := if u ∈ V + -U then max (A a u) 0 + min η 1 else 0
  have b' := b.site (det_matL_ne_zero γ.1)
  have h₁ := length_le_cut Y γ (A := seen g A) (A' := seen (Γ.toG γ * g) A') P p (p.trans l) b
    ((cut Cl P (.const _) (.of_forall fun _ => big) ins 1 one_pos).mono fun _ h => h z b) <| ins.mono fun i h =>
      (rep _ h).imp fun _ => Exists.imp fun c => And.imp_right fun h s a d pos => by
        obtain ⟨u, le⟩ := h s g mem
        have e : addr d * (Γ.toG γ * g).1.1 = addr (d * γ.1 + c s) * g.1.1 + -(addr (c s) * g.1.1) := by simp [add_mul, mul_assoc]
        simp only [seen, A', e]
        rw [ite_eq_left (Set.add_mem_add (win a _ pos).2 (Set.neg_mem_neg.2 u))]; exact sub_le_iff_le_add.1 (le ..)
  have h₂ := lip m' (A := seen (Γ.toG γ * g) A') (A' := fun a u => max (seen (Γ.toG γ * g) A a u) 0) b' (fun a u pos => by
    simp only [seen, A'] at pos ⊢
    split_ifs at pos ⊢ with h
    · exact ⟨add_le_add (max_le (le_of_not_gt fun l => l.not_ge (win _ _ (H₀.trans_lt l)).1) H₀) inf_le_right, _, h, _, ⟨g, mem, rfl⟩, Units.mul_inv_cancel_right ..⟩
    · cases pos.false) fun a u _ => by simp only [seen, A']; split; exacts [by simp, by positivity]
  have same (m N) (A : Addr → ℝ) : jetsOf m N (fun u => max (A u) 0) = jetsOf m N A :=
    (jetsOf_subset (fun _ => le_rfl) ..).antisymm (jetsOf_subset (by simp) ..)
  conv_rhs at h₂ => unfold point jetTestFamily; simp only [same]
  change _ ≤ length Y M (point (site z (matL γ.1)) (fun _ : σ => m') w (seen (Γ.toG γ * g) A)) + 1 at h₂
  have := mul_le_mul_of_nonneg_left (bound (seen g A) P b) (sub_nonneg.2 (div_le_one_of_le₀ (by gcongr) (pow_pos (p.trans l) _).le : w ^ 3 / w' ^ 3 ≤ 1))
  linarith [deg (m := fun _ => m') (seen (Γ.toG γ * g) A') (.const _) b']

end SteinbergRankThree.Coordinates.Many.Change
