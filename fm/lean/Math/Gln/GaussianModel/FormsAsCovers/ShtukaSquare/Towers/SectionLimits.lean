import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.StructureModule
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Ultrapower.DiagonalLimits

noncomputable section
namespace FormsAsCovers.Blur.True
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal
open Model (slow along)
variable {K F ι ι' α β σ : Type} [OpField K] [OpField F] [Consts K F] [Fintype σ] [Fintype ι] [Fintype ι'] {a t : σ → ℝ} {r ε : ℝ} {d : ℕ} [NeZero d]

theorem exists_fast [Countable α] {p : α → ℕ × ℕ → Prop} (h : ∀ a, ∀ᶠ q in iteratedPairUltrafilter, p a q) : ∃ i : ℕ → ℕ, ∀ a, ∀ᶠ n in late, p a (n, i n) := by
  obtain ⟨f, inj⟩ := exists_injective_nat α
  obtain ⟨i, k⟩ := GaussianFoundations.exists_diagonal_nat (l := late) (A := fun _ => ℕ) (p := fun k n i => ∀ a, f a = k → p a (n, i)) fun k =>
    (eventually_pair_iff_eventually_eventually.1 (((finite_Iic k).preimage inj.injOn).eventually_all.2 fun a _ => h a)).mono fun n h => h.exists.imp fun i h _ l a e => h a (e.trans_le l)
  exact ⟨i, fun a => (k (f a)).mono fun _ h => h a rfl⟩

namespace Tower
variable (X : Tower K F late σ d)
local notation "R" => UltraPower F late

theorem Rk_along {x : ι → ℕ → R} {x' : ι' → ℕ → R} {t t'} (z : 0 ≤ r) (h : ∀ ε > 0, ∀ᶠ n in late, Rk (X.image (x · n) t) (X.image (x' · n) t') ≤ .ofReal (r + ε)) :
    ∀ᶠ k in slow, Rk (X.image (fun j => along k (x j)) t) (X.image (fun j => along k (x' j)) t') ≤ .ofReal r := by
  choose y e using fun j => Model.exists_terms (x j)
  obtain rfl : (fun j n => UltraPower.mk late (y j n)) = x := funext e
  choose y' e using fun j => Model.exists_terms (x' j)
  obtain rfl : (fun j n => UltraPower.mk late (y' j n)) = x' := funext e
  have : ∀ᶠ k in slow, ∀ ε > 0, ∀ᶠ m in late, ∀ᶠ i in late,
      Close K ε (X.κ i * (r + ε)) (X.row (y · (k m) m) (fun j => approx (t j) m) i) (X.row (y' · (k m) m) (fun j => approx (t' j) m) i) := by
    refine Model.eventually_pos (fun ε p => ?_) fun k ε δ l h => h.mono fun _ h => h.mono fun _ h => h.weaken l (by gcongr)
    exact (Model.eventually_slow ((h _ (half_pos p)).mono fun n l => (X.Rk_le_iff (by positivity)).1 l _ (half_pos p))).mono fun k h =>
      h.mono fun _ h => h.mono fun _ h => h.weaken (by linarith) (by linarith)
  filter_upwards [this, eventually_all.2 fun j => Model.along_mk (y j), eventually_all.2 fun j => Model.along_mk (y' j)] with k h a b
  simp only [a, b]; exact (X.Rk_le_iff z).2 h

theorem along_mem {x : ℕ → R} (h : ∀ t, ∀ ε > 0, ∀ᶠ n in late, Rk (X.im (x n) t) (X.Γ (a + t)) ≤ .ofReal ε) : ∀ᶠ k in slow, along k x ∈ X.𝒜 a := by
  filter_upwards [Model.along_const (1 : R), eventually_countable_forall.2 fun e : σ → ℚ =>
    X.Rk_along (x := fun _ : Unit => x) (x' := fun (_ : Unit) _ => 1) (t := fun _ => real e) (t' := fun _ => a + real e) le_rfl (by simpa using h (real e))] with k one l
  exact X.mem_of_rat fun e _ => X.saturated_Γ _ (by simpa [one] using l e)

theorem lim_mem {x : ℕ → R} (h : ∀ n, x n ∈ X.𝒜 a) : ∀ᶠ k in slow, along k x ∈ X.𝒜 a :=
  X.along_mem fun t _ _ => .of_forall fun n => (Rk.eq_zero (X.mem_𝒜.1 (h n) t)).trans_le bot_le

theorem tendsto_len {x : ι → ℕ → R} {t} (h : ∀ j n, x j n ∈ X.𝒜 (a - t j)) :
    ∀ᶠ k in slow, Tendsto (fun n => (Rk (X.image (x · n) t) ⊥).toReal) late (𝓝 (Rk (X.image (fun j => along k (x j)) t) ⊥).toReal) := by
  have sum {s : ι → R} (m : ∀ j, s j ∈ X.𝒜 (a - t j)) : (Rk (X.Γ a) (X.image s t)).toReal + (Rk (X.image s t) ⊥).toReal = X.len a := by
    rw [← ENNReal.toReal_add (Rk_ne_top (X.fg_Γ a) _) (Rk_ne_top (X.fg_image ..) _),
      Rk.add_of_le (show X.image s t ≤ _ from iSup_le fun j => by simpa using X.mem_𝒜.1 (m j) (t j)) bot_le, Rk_Γ, ENNReal.toReal_ofReal (X.len_nonneg a)]
  have bound (n) := (le_add_of_nonneg_left ENNReal.toReal_nonneg).trans_eq (sum (h · n))
  obtain ⟨c, lim⟩ := Model.exists_tendsto fun n => ⟨ENNReal.toReal_nonneg, bound n⟩
  have pos : 0 ≤ c := ge_of_tendsto' lim fun _ => ENNReal.toReal_nonneg
  have le := sub_nonneg.2 (le_of_tendsto' lim bound)
  have up := X.Rk_along (x := x) (t := t) (x' := fun (_ : Empty) _ => 0) (t' := 0) pos fun ε p => (lim.eventually_le_const (lt_add_of_pos_right c p)).mono fun n l =>
    (Rk.anti_right bot_le).trans ((ENNReal.le_ofReal_iff_toReal_le (Rk_ne_top (X.fg_image ..) _) (by positivity)).2 l)
  have low := X.Rk_along (x := fun (_ : Unit) _ => 1) (t := fun _ => a) (x' := x) (t' := t) le fun ε p => (lim.eventually_const_le (sub_lt_self c p)).mono fun n l =>
    (ENNReal.le_ofReal_iff_toReal_le (Rk_ne_top (X.fg_image ..) _) (by positivity)).2 (by rw [image_unit, im_one]; linarith [sum (h · n)])
  filter_upwards [up, low, Model.along_const (1 : R), eventually_all.2 fun j => X.lim_mem (h j)] with k up low one m
  rw [one, image_unit, im_one] at low
  convert lim
  linarith [sum m, ENNReal.toReal_le_of_le_ofReal le low, ENNReal.toReal_le_of_le_ofReal pos ((Rk.anti_right (Y := ⊥) (iSup_le Empty.rec)).trans up)]

def inside (w : ℕ × ℕ → F) : Submodule (Values K)ᵐᵒᵖ X.AmbientFunctions := Ambient.lim _ _ fun q => (ideal K (w q)).comap (lmul K (cut K F (X.κ q.2)))

theorem share_one (p : Pos t) {w} (l : X.Γ t ≤ X.inside w) (q : 0 < ε) : ∀ᶠ q in iteratedPairUltrafilter, 1 ≤ X.κ q.2 * ‖w q‖ + ε := by
  have z : 0 < X.len t := X.len_of_pos p ▸ mul_pos X.v_pos (Finset.prod_pos fun j _ => pow_pos (p j) d)
  have s := X.stable_real t
  generalize X.len t = v at z s
  filter_upwards [Ambient.eventually_cut_le (r := v * (ε / 2)) (fun _ => (X.finite ..).image _) s.dimLe z ((Rk.eq_zero l).trans_lt (by positivity)),
    stable_lower s z le_rfl (sub_lt_self 1 (half_pos q))] with i a b
  set c := lmul K (cut K F (X.κ i.2))
  have e Λ T : excess K Λ (c '' (ideal K (w i)).comap c) T ≤ ‖w i‖ := excess_le_norm (image_subset_iff.2 fun _ m => Submodule.mem_sup_right m)
  grw [excess_le_cut (X.κ_pos i.2) ((X.finite ..).image _) (by simp), excess_triangle _ (c '' (ideal K (w i)).comap c), e] at b
  rw [mul_comm _ v, mul_assoc, mul_le_mul_iff_right₀ z, mul_comm v] at a
  linarith

variable [Serves K F] [Finite β] {D : ι → σ → ℝ} {g : β → ι → UltraPower F late} {p : ι → UltraPower F late}
def IsSample (b : R) : Prop := ∃ s, UltraPower.mk late s = b ∧ ∀ n, ∃ t i, ∃ γ : 𝔖, γ • s n ∈ span Kᵐᵒᵖ (X.pad t i)

theorem exists_samples [Fintype α] {ξ : α → ι → X.AmbientFunctions} (m : ∀ a j, ξ a j ∈ X.Γ (D j)) (e : ∀ a k, ∑ j, g k j • ξ a j = 0)
    (share : ∀ w, (∀ a, ∑ j, p j • ξ a j ∈ X.inside w) → ∀ ε > 0, ∀ᶠ q in iteratedPairUltrafilter, r ≤ X.κ q.2 * ‖w q‖ + ε) :
    ∃ b : ι → R, (∀ j, X.IsSample (b j)) ∧ (∀ j, b j ∈ X.𝒜 (D j)) ∧ (∀ k, ∑ j, g k j * b j = 0) ∧ r ≤ ‖∑ j, p j * b j‖ := by
  have := Fintype.ofFinite β
  obtain ⟨g, rfl⟩ := (UltraPower.mk_surjective (F := F) late).comp_left.comp_left g
  obtain ⟨p, rfl⟩ := (UltraPower.mk_surjective (F := F) late).comp_left p
  suffices ∃ b : ι → ℕ × ℕ → F, (∀ j q, ∃ γ : 𝔖, γ • b j q ∈ span Kᵐᵒᵖ (X.pad (approx (D j) q.1) q.2)) ∧
      ∀ ε > 0, ∀ᶠ q in iteratedPairUltrafilter, (∀ k, ‖∑ j, g k j q.1 * b j q‖ ≤ ε) ∧ r ≤ ‖∑ j, p j q.1 * b j q‖ + ε by
    obtain ⟨b, m, k⟩ := this
    have term (j) {t : σ → ℚ} (z : Pos t) {ε} (p : 0 < ε) : ∀ᶠ q in iteratedPairUltrafilter, ∀ᶠ i in late, excess K (X.κ i) (tens {b j q} (X.pad t i)) (od '' X.pad (approx (D j) q.1 + t) i) ≤ ε := by
      refine eventually_pair_iff_eventually_eventually.2 (.of_forall fun n => ?_)
      have : ∀ᶠ l in late, ∀ᶠ i in late, excess K (X.κ i) (tens (X.pad (approx (D j) n) l) (X.pad t i)) (od '' X.pad (approx (D j) n + t) i) ≤ ε :=
        by_cases (X.mul · z p) fun h => by simp [X.empty h, excess_eq_zero, p.le]
      refine this.mono fun l h => h.mono fun i => le_trans ?_
      obtain ⟨γ, m⟩ := m j (n, l)
      rw [← excess_tens_copy γ]; exact excess_le_of_span (tens_subset_span (by simpa using m) subset_span) subset_span
    obtain ⟨i, h⟩ := exists_fast fun a : ℕ × {t : σ → ℚ // Pos t} =>
      (k _ (Nat.one_div_pos_of_nat (n := a.1))).and (eventually_all.2 fun j => term j a.2.2 (Nat.one_div_pos_of_nat (n := a.1)))
    refine ⟨fun j => .mk late fun n => b j (n, i n), fun j => ⟨_, rfl, fun n => ⟨_, _, m j _⟩⟩, fun j => X.mem_of_rat fun t z => X.mk_im_le fun ε q => ?_,
      fun c => (Pads.sum_mk ..).trans ((UltraPower.mk_eq_zero _).2 (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε q => ?_)), le_of_forall_pos_le_add fun ε q => ?_⟩
    all_goals obtain ⟨N, l⟩ := exists_nat_one_div_lt q
    · exact (h (N, ⟨t, z⟩)).mono fun n h => (h.2 j).mono fun _ h => by simpa using h.trans l.le
    · exact (h (N, ⟨1, fun _ => one_pos⟩)).mono fun _ h => by simpa using (h.1.1 c).trans l.le
    simp only [comp_apply, Pads.sum_mk]
    exact ge_of_tendsto ((UltraPower.tendsto_rank late _).add_const ε) ((h (N, ⟨1, fun _ => one_pos⟩)).mono fun _ h => h.1.2.trans (add_le_add le_rfl l.le))
  choose z m k using m
  have sum (s : ι → ℕ → F) a : ∑ j, UltraPower.mk late (s j) • ξ a j = Ambient.mk K _ _ fun q => ∑ j, ev (ev (s j q.1)) * z a j q := by
    simp only [← k, mk_smul, ← map_sum, Finset.sum_fn]
  obtain ⟨c, one, small⟩ := exists_trim (fun q : ℕ × ℕ => X.κ_pos q.2) fun b : α × β => (sum (g b.2) b.1).symm.trans (e ..)
  choose S comm mem norm w dvd le using fun q : ℕ × ℕ => exists_fullSupportLabelSampler K (X.κ_pos q.2) fun a => (∑ j, ev (ev (p j q.1)) * z a j q) * emb K F (c q)
  choose γ a using fun n => exists_move_on (GaussianFoundations.TestsBoundedBy.even.trans GaussianFoundations.TestsBoundedBy.even) (countable_range (Sum.elim (p · n) fun b : β × ι => g b.1 b.2 n))
  simp only [forall_mem_range, Sum.forall, Prod.forall, Sum.elim_inl, Sum.elim_inr, ← move_move'] at a
  refine ⟨fun j q => (γ q.1)⁻¹ • S q fun a => z a j q * emb K F (c q), fun j q => ?_, fun ε q => ?_⟩
  · obtain ⟨τ, e⟩ := exists_move_on (GaussianFoundations.TestsBoundedBy.odd.trans GaussianFoundations.TestsBoundedBy.even) (X.finite (approx (D j) q.1) q.2).countable
    have := copy_mem_span τ⁻¹ (mem q _ _ fun a => Submodule.smul_mem _ (MulOpposite.op (c q)) (m a j q))
    rw [image_image ev, image_congr (f := fun s => ev (od s)) fun s m => (move_move' ..).trans (e s m)] at this
    exact ⟨τ⁻¹ * γ q.1, by simpa [-image_smul, image_image, mul_smul] using this⟩
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt q (Fintype.card α)
  filter_upwards [share w (fun a => ⟨_, (dvd · a), (Ambient.op_smul ..).symm.trans (by simp [one, sum])⟩) ε q, small δ d] with q share small
  have eq {s : ι → F} (e : ∀ j, ev (ev (s j)) = γ q.1 • s j) : ‖∑ j, s j * (γ q.1)⁻¹ • S q fun a => z a j q * emb K F (c q)‖ =
      ‖S q fun a => (∑ j, ev (ev (s j)) * z a j q) * emb K F (c q)‖ := by
    rw [← rank_smul (γ q.1)]; simp only [Finset.smul_sum, smul_mul', smul_inv_smul, ← e, comm, ← map_sum, Finset.sum_fn, Finset.sum_mul, mul_assoc]
  exact ⟨fun k => (eq ((a _).2 k)).trans_le <| (norm ..).trans ((Finset.sum_le_card_nsmul _ _ δ fun a _ => small (a, k)).trans (by simpa using l.le)),
    by rw [eq (a _).1]; linarith [le q]⟩

theorem exists_sections [Fintype α] {ξ : α → ι → X.AmbientFunctions} (m : ∀ a j, ξ a j ∈ X.Γ (D j)) (e : ∀ a k, ∑ j, g k j • ξ a j = 0)
    (share : ∀ w, (∀ a, ∑ j, p j • ξ a j ∈ X.inside w) → ∀ ε > 0, ∀ᶠ q in iteratedPairUltrafilter, r ≤ X.κ q.2 * ‖w q‖ + ε) :
    ∃ b : ι → R, (∀ j, b j ∈ X.𝒜 (D j)) ∧ (∀ k, ∑ j, g k j * b j = 0) ∧ r ≤ ‖∑ j, p j * b j‖ := (X.exists_samples m e share).imp fun _ => And.right

theorem kernel {ξ : ι → X.AmbientFunctions} (m : ∀ j, ξ j ∈ X.Γ (D j)) (e : ∀ k, ∑ j, g k j • ξ j = 0) (n : ∑ j, p j • ξ j ≠ 0) :
    ∃ b : ι → R, (∀ j, b j ∈ X.𝒜 (D j)) ∧ (∀ k, ∑ j, g k j * b j = 0) ∧ ∑ j, p j * b j ≠ 0 := by
  obtain ⟨z, k⟩ := Ambient.mk_surjective K _ _ (∑ j, p j • ξ j)
  obtain ⟨r, q, big⟩ : ∃ r > 0, ∀ᶠ q in iteratedPairUltrafilter, r ≤ size K (X.κ q.2) (z q) := by
    simpa [← k, Ambient.mk_eq_zero, Metric.tendsto_nhds, abs_of_nonneg, size_nonneg, Ultrafilter.frequently_iff_eventually] using n
  obtain ⟨b, m, e, l⟩ := X.exists_sections (α := Unit) (p := p) (r := r) (fun _ => m) (fun _ => e) fun w i ε q =>
    (big.and (Ambient.exists_of_mem (mem_of_eq_of_mem k (i ())) q)).mono <| by
      rintro i ⟨l, b, ⟨c, d⟩, e⟩
      grw [l, ← add_sub_cancel b (z i), size_add_le, e, size_le_norm, ← rank_mul_le_left (w i) c, ← d]; rfl
  exact ⟨b, m, e, norm_pos_iff.1 (q.trans_le l)⟩

theorem exists_solution {a : β → R} (e : ∀ᶠ n : ℕ in atTop, ∀ ξ ∈ X.Γ (const σ (n : ℝ)⁻¹), ∃ η : ι → X.AmbientFunctions,
    (∀ j, η j ∈ X.Γ (D j + const σ (n : ℝ)⁻¹)) ∧ ∀ k, ∑ j, g k j • η j = a k • ξ) : ∃ b : ι → R, (∀ j, b j ∈ X.𝒜 (D j)) ∧ ∀ k, ∑ j, g k j * b j = a k := by
  have : ∀ᶠ n : ℕ in atTop, ∃ b : {b : ι → R // ∀ k, ∑ j, g k j * b j = a k}, ∀ j t, Rk (X.im (b.1 j) t) (X.Γ (D j + t)) ≤ .ofReal (X.len t - X.len (t - const σ (n : ℝ)⁻¹)) := by
    filter_upwards [e, eventually_gt_atTop 0] with n e n0
    have pos : Pos (const σ (n : ℝ)⁻¹) := fun _ => by simpa
    generalize const σ (n : ℝ)⁻¹ = u at e pos
    obtain ⟨_, ξ, sp⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (X.fg_Γ u)
    choose η m e using fun c => e (ξ c) (sp.le (subset_span ⟨c, rfl⟩))
    obtain ⟨b, m, e, l⟩ := X.exists_sections (ι := Option ι) (D := (·.elim 0 D + u)) (g := fun k j => j.elim (-a k) (g k)) (p := (·.elim 1 0))
      (ξ := fun c j => j.elim (ξ c) (η c)) (r := 1) (fun c => Option.forall.2 ⟨by simpa using sp.le (subset_span ⟨c, rfl⟩), m c⟩) (by simp [e]) fun w i ε =>
        X.share_one pos (by simpa [← sp, span_le, range_subset_iff] using i)
    obtain ⟨τ, k⟩ : IsUnit (b none) := isUnit_iff_rank.2 ((GaussianFoundations.Laurent.rank_le_one _).antisymm (by simpa using l))
    refine ⟨⟨fun j => b (some j) * τ⁻¹.1, fun k' => by
      simpa [← mul_assoc, ← Finset.sum_mul, Units.mul_inv_eq_iff_eq_mul, k, neg_add_eq_zero, eq_comm (a := a k' * _)] using e k'⟩, fun j t => ?_⟩
    rw [im, Rk.map_left, ENNReal.ofReal_sub _ (X.len_nonneg _), ← Rk_Γ, ← Rk_Γ]
    refine (Rk.anti_right (Y' := X.im τ (t - u)) ?_).trans (ENNReal.le_sub_of_add_le_right (Rk_ne_top (X.fg_Γ _) _) ?_)
    · rw [← Submodule.map_le_iff_le_comap, ← im_mul]; simpa using X.mem_𝒜.1 (m (some j)) (t - u)
    · rw [← X.Rk_map τ.isUnit (X.Γ (t - u))]; exact (Rk.add_of_le (Y := X.im τ (t - u)) (by simpa [k] using X.mem_𝒜.1 (m none) (t - u)) bot_le).le
  obtain ⟨b, l⟩ := this.choice
  have sum (c) (S : Finset ι) : ∀ᶠ k in slow, ∑ j ∈ S, g c j * along k (fun n => (b n).1 j) = along k fun n => ∑ j ∈ S, g c j * (b n).1 j := by
    classical
    induction S using Finset.induction with
    | empty => exact (Model.along_const (0 : R)).mono fun _ => Eq.symm
    | insert j S n i =>
      simp only [Finset.sum_insert n]
      filter_upwards [i, Model.along_const (g c j), Model.along_mul (fun _ => g c j) fun n => (b n).1 j,
        Model.along_add ((fun _ => g c j) * fun n => (b n).1 j) fun n => ∑ j ∈ S, g c j * (b n).1 j] with k i x y z
      rw [y, x, ← i] at z; exact z.symm
  obtain ⟨k, m, e⟩ := ((eventually_all.2 fun j => X.along_mem (x := fun n => (b n).1 j) (a := D j) fun t ε p => Nat.hyperfilter_le_atTop <| by
    have c : Continuous fun u : ℝ => X.len t - X.len (t - const σ u) := by unfold const; fun_prop
    filter_upwards [l, ((c.tendsto' 0 0 (by simp)).comp tendsto_inv_atTop_nhds_zero_nat).eventually_le_const p] with n l k
    exact (l j t).trans (ENNReal.ofReal_le_ofReal k)).and (eventually_all.2 fun c => (sum c .univ).and (Model.along_const (a c)))).exists
  exact ⟨_, m, fun c => (e c).1.trans ((congrArg _ (funext fun n => (b n).2 c)).trans (e c).2)⟩

end Tower
end FormsAsCovers.Blur.True
