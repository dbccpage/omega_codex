import Gln.GaussianModel.Varieties.Relation.GenericSurjectivity
import Gln.GaussianModel.Varieties.Heart.Main

noncomputable section
namespace GaussianVarieties
open GaussianCohomology Filter Topology GaussianFoundations.Laurent Marked TensorProduct Omega Finset
open Heart (toric)
open RamanujanBound (IsHard)
variable {S : Blocks} {F R K : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [Fintype K] {α : K → Type} [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]

namespace Omega

set_option maxHeartbeats 400000 in
open RamanujanBound.Koszul MvPolynomial in
variable (R) in
theorem exists_koszul (r : ℕ) : ∃ L : Jets.Cx (toric R r) fun p => (r + 2 - p : ℕ), (∀ n, L.Split 1 n) ∧ ∀ p, Fintype.card (L.V p) = if p ≤ r + 2 then (r + 1).choose (r + 2 - p) else 0 := by
  let x := X (R := Qbar) (σ := Fin (r + 1))
  let φ : _ →ₐ[Qbar] Heart.Toric R r := Algebra.TensorProduct.includeRight
  let V (p : ℕ) := {T : Finset (Fin (r + 1)) // #T + p = r + 2}
  let e (T : Finset (Fin (r + 1))) : _ → MvPolynomial (Fin (r + 1)) Qbar := Pi.single T 1
  have coef (T U) : d x (e T) U = coef x U T := by simp [d_eq_sum, e, Pi.single_apply]
  have sum {p} {f : Finset (Fin (r + 1)) → _} (g : _ → _) (h : ∀ U, #U + p ≠ r + 2 → f U = 0) : ∑ U : V p, φ (f U) * φ (g U.1) = φ (∑ U, f U * g U) := by
    rw [map_sum]; exact Fintype.sum_of_injective _ Subtype.val_injective _ _ (fun U n => by simp [h U (by simpa using n)]) (by simp)
  have up {p} (T : V (p + 1)) (U) (n : #U + p ≠ r + 2) : d x (e T) U = 0 := (coef ..).trans (coef_eq_zero _ (by have := T.2; omega))
  have one (c : _ → MvPolynomial _ Qbar) (T) : ∑ U, c U * d x (e U) T = d x c T := by simp only [coef]; simp [d_eq_sum, mul_comm]
  have two (j) (c : _ → MvPolynomial _ Qbar) (T) : ∑ U, c U * RamanujanBound.Koszul.contract j (e U) T = RamanujanBound.Koszul.contract j c T := by
    simp [RamanujanBound.Koszul.contract, e, Pi.single_apply, mul_comm]
  refine ⟨⟨fun p => .of (V p), fun p => .of fun T U => φ (d x (e T.1) U.1), fun p T U => ?_, fun p => Matrix.ext fun T U => (sum (fun V => d x (e V) U.1) (up T)).trans (by simp [one])⟩,
    fun n j => ⟨fun p => .of fun U T => φ (RamanujanBound.Koszul.contract j (e U.1) T.1), fun p U T => ?_, fun p _ => Matrix.ext fun T U => ?_⟩, fun p => ?_⟩
  · rw [show ((r + 2 - p : ℕ) - (r + 2 - (p + 1) : ℕ) : ℤ) = 1 by have := T.2; omega, Matrix.of_apply, coef, RamanujanBound.Koszul.coef, map_sum]
    exact sum_mem fun j _ => by split_ifs; exacts [map_zsmul φ .. ▸ zsmul_mem ((toric R r).axis_mem j) _, map_zero φ ▸ zero_mem _]
  · rw [show ((r + 2 - (p + 1) : ℕ) + (1 : ℕ) - (r + 2 - p : ℕ) : ℤ) = 0 by have := T.2; omega]
    simp only [Matrix.of_apply, RamanujanBound.Koszul.contract, e, Pi.single_apply]
    split_ifs <;> simp only [smul_zero, map_zero, zero_mem, map_zsmul, map_one, zsmul_mem (toric R r).one_mem]
  · refine (congrArg₂ (· + ·) (sum (fun V => RamanujanBound.Koszul.contract j (e V) U.1) (up T))
      (sum (p := p + 2) (f := RamanujanBound.Koszul.contract j (e T.1)) (fun V => d x (e V) U.1) fun U n => ?_)).trans ?_
    · have := T.2; simp only [RamanujanBound.Koszul.contract, e, Pi.single_apply]; split_ifs <;> grind
    rw [one, two, ← map_add, add_comm (RamanujanBound.Koszul.contract _ _ _), d_contract]
    by_cases h : T = U; exacts [by simp [h, e, Jets.Scale.pow, φ, x], by simp [h, e, Jets.Scale.pow, Subtype.val_injective.ne h]]
  · split_ifs with l
    exacts [(Fintype.card_congr (Equiv.subtypeEquivRight (q := (#· = r + 2 - p)) (by omega))).trans (by simp), Fintype.card_eq_zero_iff.2 ⟨fun T => by have := T.2; omega⟩]

theorem exists_constant {r} (B : Heart.Bundle R r) : ∃ (p : _) (m : Matrix _ _ R), B.tw (p + 2) = B.tw (p + 1) ∧ m.map (· ⊗ₜ 1) = B.cx.d (p + 1) := by
  obtain ⟨p, e⟩ := B.finite
  choose c h using fun a b => exists_expansion (B.cx.maps (p + 1) a b)
  exact ⟨p, .of (c · · 0), e, Matrix.ext fun a b => by simp [h, e, Nat.antidiagonalTuple_zero_right]⟩

theorem eq_zero_of_euler {tw} {L : Jets.Cx (toric R S.width) tw} {p last} {t b : ℤ} (high : ∀ p, t ≤ tw p + b) (rank : euler L p last 1 0 ≠ 0) (k : ℕ) {τ : ℤ → ℝ}
    (poly : ∀ a ≥ t, (fwdDiff 1)^[k] τ a = 0) (h : ∀ q < k, euler L p last τ (b + q) = 0) : ∀ a ≥ t, τ a = 0 := by
  induction k generalizing τ with
  | zero => exact poly
  | succ k ih =>
    have step := ih poly fun q l => .trans (by simp only [euler, fwdDiff, mul_sub, sum_sub_distrib, add_assoc, Nat.cast_succ]; ring)
      (sub_eq_zero.2 ((h (q + 1) (by omega)).trans (h q (by omega)).symm))
    have same (a) (l : t ≤ a) : τ a = τ t := by induction a, l using Int.leInduction with | base => rfl | succ a l e => exact (sub_eq_zero.1 (step a l)).trans e
    exact fun a l => (same a l).trans (eq_zero_of_ne_zero_of_mul_left_eq_zero rank (.trans (by simp [euler, same _ (high _), add_mul, sum_mul]) (h 0 (by omega))))

theorem sum_euler {tw} (L : Jets.Cx (toric R S.width) tw) (p last a) (c : K → ℝ) (τ : K → ℤ → ℝ) : euler L p last (∑ k, c k * τ k ·) a = ∑ k, c k * euler L p last (τ k) a := by
  simp only [euler, mul_add, mul_sum, sum_add_distrib, mul_left_comm (c _)]; rw [sum_comm]

end Omega

namespace Germs
variable {γ : Germs F R} {W : ∀ k, Problem S F (α k)} {μ : ∀ ⦃α : Type⦄ [Fintype α], Problem S F α → ℝ} {δ : ℝ}

variable (γ) in
theorem exists_top_le {α : Type} [Fintype α] (P : ℕ → Problem S R α) (B a) : ∃ C, ∀ i, rdim R (boxed (γ.n i) (P i) B a).top ≤ C * γ.scale S i :=
  let ⟨C, h⟩ := (γ.eventually_finrank_le (S := S) fun _ => (B.tw 1 + a : ℤ)).exists
  ⟨Fintype.card α * Fintype.card (B.cx.V 1) * C, fun i => by
    have := h i; rw [γ.round_int] at this
    refine (realModuleDim_mono (B := .pi .univ fun _ => rows S R _ (S.degree (γ.n i) (B.tw 1 + a))) (by exact inf_le_left.trans inf_le_left)).trans ?_
    grw [Marked.rdim_submodule_pi_eq_sum, rdim_rows_eq_card_mul, sum_const, this]; simp; linarith⟩

variable [IsHard (lin F)] [IsHard (lin R)] [γ.HasSections]

namespace Setting
variable (h : γ.Setting W)

theorem eventually_models : ∀ᶠ c : ℕ in atTop, (∃ (f : _) (g : Bool → _), γ.IsModel (γ.scale S) h.source c f ∧ ∀ p, γ.IsModel (γ.scale S) (h.target p) c (g p)) ∧
    ∀ f (g : Bool → _), γ.IsModel (γ.scale S) h.source c f → (∀ p, γ.IsModel (γ.scale S) (h.target p) c (g p)) →
    (∀ s, ∀ ε > 0, ∃ s', ∃ η > 0, ∀ p ψ, Carries s' η f (g p) ψ → ∀ w (β : Type) [Fintype β] (P : Conds S.Spot F β) o, P.Finite →
      gain (ofTuple f) (ofTuple (g !p)) s w P o ≤ pair s w (kernel f ψ) + ε) ∧
    ∀ G, γ.Transverse G → ∀ p, ∀ ε > 0, ∀ᶠ s in atTop, ∀ (β : Type) [Fintype β] (P : Conds S.Spot F β) o, P.Finite →
      gain (ofTuple f) (ofTuple (g p)) s G P o ≤ pair s G f - pair s G (g p) + ε := by
  classical
  have tight {α : Type} [Fintype α] {W : Problem S F α} (c : W.Countable) := (lifts_honest_of_countable (γ := γ) c).tight.copy od
  obtain ⟨_, _, _⟩ := h.good.le_tw 1
  have x : γ.IsRational (γ.scale S) h.source := (tight Set.countable_empty).isRational_sheaf (by omega) (e := h.B.src.tw 0) (h.B.src.cx.maps 0).cast
  have y (p) : γ.IsRational (γ.scale S) (h.target p) := .sum fun
    | none => (tight Set.countable_empty).isRational_sheaf (by dsimp; omega) (e := h.B.tgt.tw 0) ((h.B.tgt.cx.maps 0).cast (by simp))
    | some k => ((tight (h.regular k).1).union (fun _ : α k => .zero) (x := fun _ a b => Matrix.diagonal (fun _ => evens (1 - h.e p k)) b a) (c := fun _ _ => γ.const _)
      fun _ _ => (DFunLike.congr_fun γ.emb_const _).symm).isRational_sheaf (by dsimp; omega) (e := h.B.mid.tw 0 + h.b) ((h.B.mid.cx.maps 0).cast (by simp))
  obtain ⟨A, hA⟩ := γ.exists_top_le (γ.lifted (∅ : Problem S F (Fin 2))) h.B.src 0
  choose B hB using fun p j => γ.exists_top_le (h.problem p · j) (h.term j).2.1 (h.term j).2.2
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ((x.eventually_isModel.and (eventually_ge_atTop A)).and
    (eventually_all.2 fun p => (y p).eventually_isModel.and (eventually_ge_atTop (∑ j, B p j))))] with c ⟨⟨⟨f, x⟩, a⟩, b⟩
  choose g y using (b · |>.1)
  refine ⟨⟨f, g, x, y⟩, fun f g x y => ?_⟩
  have lim (p s v) {β : Type} [Fintype β] {P : Conds S.Spot F β} (fin : P.Finite) (o) := (x.tendsto_sub s v fin o).sub ((y p).tendsto_sub s v fin o)
  refine ⟨fun t ε pos => ?_, fun G tr p ε pos => (h.onto tr p (mul_pos x.1 pos)).mono fun t k β _ P o fin => ?_⟩
  · obtain ⟨s, η, ep, low⟩ := h.low t (mul_pos x.1 (half_pos pos))
    choose ρ rp move using fun p => x.transport (y p) (fun i => plain_sheaf _ ((tight Set.countable_empty).1 i) ..)
      (fun i => .sum _ fun | none => plain_sheaf _ ((tight Set.countable_empty).1 i) .. | some k => plain_sheaf _ (((tight (h.regular k).1).1 i).union (Set.finite_range _)) ..)
      (fun i => ⟨c * (Fintype.card (turn S.width (γ.n i)).μ * S.volume (γ.n i)), Nat.cast_pos.1 (by push_cast; exact mul_pos x.1 (γ.scale_pos S i)), by simp,
        by push_cast; grw [hA, a], by rw [rdim_sum_top_eq_sum]; push_cast; grw [← (b p).2, sum_mul]; exact sum_le_sum fun j _ => hB ..⟩) (s ∪ t) (lt_min ep (mul_pos x.1 (half_pos pos)))
    refine ⟨s ∪ t, _, lt_min (rp true) (rp false), fun p ψ car v β _ P o fin => le_of_mul_le_mul_left ((mul_sub ..).trans_le (le_of_tendsto (lim (!p) t v fin o) ?_)) x.1⟩
    obtain ⟨u, uses⟩ := Conds.exists_uses fin
    filter_upwards [low β u, move p ψ (car.mono le_rfl (by cases p <;> simp)) t (by simp) v] with i low ⟨G, lin, loss, ker⟩
    have wp := γ.scale_pos S i
    grw [← sub_div, div_le_iff₀ wp, low p G lin ((sum_le_sum_of_subset_of_nonneg (insertNone.monotone subset_union_left) fun _ _ _ => excess_nonneg₅).trans
      (loss.trans (by grw [min_le_left]))) _ _ _ (uses.map _), ker, min_le_right]; linarith
  · obtain ⟨u, uses⟩ := Conds.exists_uses fin
    refine le_of_mul_le_mul_left ?_ x.1
    rw [gain, mul_add, mul_sub, mul_sub]
    refine le_of_tendsto_of_tendsto (lim p t G fin o) (((x.tendsto t G).sub ((y p).tendsto t G)).add_const _) ((k β u).mono fun i k => ?_)
    have wp := γ.scale_pos S i
    dsimp only; grw [← sub_div, k _ _ (uses.map _), add_div, sub_div, mul_div_cancel_right₀ _ wp.ne']

theorem _root_.GaussianVarieties.Germs.exists_free (t : γ.Test (2 * S.room) μ) (d : δ ∈ Set.Ioc 0 1) (α : Type) [Fintype α] [DecidableEq α] (B : Heart.Bundle R S.width)
    (l : ∀ p, 2 * S.room ≤ B.tw p) : ∃ r, γ.ToricBundleValue μ (∅ : Problem S F α) δ (B.tw 1 + 0) (B.cx.d 0) r :=
  let ⟨_, _, _, k⟩ := exists_toricBundleValue_euler t d (γ.regular_empty S); let ⟨_, _, _, e⟩ := exists_constant B; ⟨_, k B.split.choose_spec e 0 (by simpa)⟩

theorem val_target (t : γ.Test (2 * S.room) μ) {y} (tgt : γ.ToricBundleValue μ (∅ : Problem S F Unit) δ (h.B.tgt.tw 1 + 0) (h.B.tgt.cx.d 0) y) {r : K → ℝ}
    (w : ∀ k, γ.ToricBundleValue μ (W k) δ (h.B.mid.tw 1 + h.b) (h.B.mid.cx.d 0) (r k)) (p) :
    γ.Val (2 * S.room) μ (Blocks.Spot.dual δ) (γ.type (γ.scale S) (h.target p)) (y + ∑ k, ‖h.e p k‖ * r k) := by
  have lim {α : Type} [Fintype α] {W : Problem S F α} (c : W.Countable) (B : Heart.Bundle R S.width) (l : 2 * S.room ≤ B.tw 1) (a : ℕ) :=
    (((lifts_honest_of_countable (γ := γ) c).tight.copy od).isRational_sheaf (d := B.tw 1 + a) (e := B.tw 0 + a) (by omega) (B.cx.maps 0).cast).tendsto
  · convert tgt.add t (.sum t fun k => (w k).smul (norm_nonneg (h.e p k)))
    ext s v; rw [Pi.add_apply, Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
    refine (((lim Set.countable_empty _ (h.good.le_tw 1).2.1 0 s v).add
      (tendsto_finsetSum _ fun k _ => (lim (h.regular k).1 _ (h.good.le_tw 1).2.2 h.b s v).const_mul ‖h.e p k‖)).congr fun i => ?_).limUnder_eq
    simp only [← mul_div_assoc, ← sum_div, ← add_div, rdim_solve_eq_dim]
    rw [dim_sum, Fintype.sum_option]
    exact congrArg (fun x => (_ + x) / _) (sum_congr rfl fun k _ => .symm ((dim_over _).trans ((rdim_cross_solutions_share ((graded_solved _).stable _) (h.idem p k) (γ.pos i)).trans
      (congrArg _ (by rw [← solutions_oddPart]; exact (dim_over _).symm)))))

theorem sum_eq (t : γ.Test (2 * S.room) μ) (d : δ ∈ Set.Ioc 0 1) {r : K → ℝ} (w : ∀ k, γ.ToricBundleValue μ (W k) δ (h.B.mid.tw 1 + h.b) (h.B.mid.cx.d 0) (r k)) :
    ∑ k, ‖h.e true k‖ * r k = ∑ k, ‖h.e false k‖ * r k := by
  obtain ⟨x, src⟩ := exists_free t d (Fin 2) h.B.src (h.good.le_tw · |>.1)
  obtain ⟨y, tgt⟩ := exists_free t d Unit h.B.tgt (h.good.le_tw · |>.2.1)
  have val := h.val_target t tgt w
  obtain ⟨c, ⟨⟨f, g, mf, mg⟩, key⟩, ⟨-, a⟩, b⟩ :=
    (h.eventually_models.and (tendsto_natCast_atTop_atTop.eventually ((src.eventually t).and (eventually_all.2 (val · |>.eventually t))))).exists
  obtain ⟨low, onto⟩ := key f g mf mg
  replace b (p) := (b p).2 _ (mg p).type_eq
  rw [← add_right_inj y, (b _).2, (b _).2, t.of_kernels (a _ mf.type_eq).1 (b · |>.1) low fun _ l => let ⟨c, G, m, tr⟩ := γ.exists_transverse d l; ⟨c, G, m, onto G tr⟩]

end Setting

theorem sum_mul_eq_zero_of_isOmega {c : K → ℝ} (reg : ∀ k, γ.RegularFrom S.room (W k)) (h : ∀ᶠ b : ℕ in atTop, ∀ᶠ L : ℕ in atTop, ∀ (B : Heart.Probes R S.width) C grid,
      B.Good S L C (2 * S.room) grid → ∀ r : K → ℝ, (∀ k, γ.ToricBundleValue μ (W k) δ (B.mid.tw 1 + b) (B.mid.cx.d 0) (r k)) → ∑ k, c k * r k = 0)
    (t : γ.Test (2 * S.room) μ) (d : δ ∈ Set.Ioc 0 1) {a} (high : 2 * S.room ≤ a) {N : K → ℕ} {W' : ∀ k, _} (o : ∀ k, γ.IsOmega (W k) (a, δ) (N k) (W' k) ∧ γ.RegularFrom S.room (W' k)) :
    ∑ k, c k * (N k * μ (W' k)) = 0 := by
  choose τ eq worth using fun k => exists_toricBundleValue_euler t d (reg k)
  simp only [← fun k => eq k _ _ _ high (o k).1 (o k).2]
  obtain ⟨b, h⟩ := eventually_atTop.1 h
  obtain ⟨L, h⟩ := ((eventually_all_finset (range (S.width + 1))).2 fun q _ => h (b + q) (by omega)).exists
  obtain ⟨B, C, grid, good⟩ := Heart.exists_bundleTriple_good R S (2 * S.room) L
  obtain ⟨p, m, tw, last⟩ := exists_constant B.mid
  refine eq_zero_of_euler (L := B.mid.cx) (p := p) (last := mrank m) (τ := (∑ k, c k * τ k ·)) (t := 2 * S.room) (b := b) (fun p => by have := (good.le_tw p).2.2; omega)
    (by simpa [euler] using (good.rank_pos p tw m last).ne') (S.width + 1) (fun a l => ?_) (fun q l => ?_) a (by omega)
  · obtain ⟨L, split, count⟩ := exists_koszul R S.width
    have e₀ : IsEmpty (L.V 0) := Fintype.card_eq_zero_iff.1 (by simp [count])
    have e₁ : IsEmpty (L.V (S.width + 1 + 1 + 1)) := Fintype.card_eq_zero_iff.1 (by simp [count])
    have : euler L (S.width + 1) 0 (∑ k, c k * τ k ·) a = ∑ k, c k * τ k ((S.width + 1 : ℕ) + a) := (sum_euler ..).trans <| sum_congr rfl fun k _ => congrArg _ <| by
      have x := (worth k).2 (p := S.width + 1) split (m := 0) (Subsingleton.elim ..) a (by omega)
      rw [show L.d 0 = Matrix.map 0 (· ⊗ₜ 1) from Subsingleton.elim ..] at x
      simpa [count] using x.unique t ((worth k).1 _ (by omega) _ _ 0)
    rw [fwdDiff_iter_eq_sum_shift, sum_range_succ, ← sum_range_reflect, add_comm a ((S.width + 1) • 1), nsmul_one, ← this]
    simp only [euler, mul_zero, zero_mul, add_zero, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul, one_smul, ← sum_add_distrib]
    refine Finset.sum_eq_zero fun q m => ?_
    have le : q ≤ S.width := mem_range_succ_iff.1 m
    simp [count, le, show S.width + 1 - (S.width - q) = q + 1 by omega, pow_succ, add_comm a]
  · exact (sum_euler ..).trans (h q (mem_range.2 l) B C grid good _ fun k => (worth k).2 B.mid.split.choose_spec last (b + q : ℕ) fun p => by have := (good.le_tw p).2.2; omega)

theorem sum_eq_zero {c : K → ℝ} (reg : ∀ k, γ.RegularFrom S.room (W k)) (h : ∀ᶠ b in atTop, ∀ᶠ L : ℕ in atTop, γ.Balanced W c b L ∧ ∀ k, γ.Lipschitz (W k) b L L ∧ γ.IsKernel (W k) L)
    (t : γ.Test (2 * S.room) μ) (d : δ ∈ Set.Ioc 0 1) {a} (high : 2 * S.room ≤ a) {N : K → ℕ} {W' : ∀ k, _} (o : ∀ k, γ.IsOmega (W k) (a, δ) (N k) (W' k) ∧ γ.RegularFrom S.room (W' k)) :
    ∑ k, c k * (N k * μ (W' k)) = 0 :=
  sum_mul_eq_zero_of_isOmega reg (t := t) (d := d) (high := high) (o := o) <| h.mono fun b h => (h.and (eventually_ge_atTop b)).mono fun L ⟨⟨bal, rest⟩, le⟩ B C grid good r worth => by
    obtain ⟨η, pos, lt⟩ := exists_pos_mul_lt one_pos ((∑ k, |c k|) * max 1 (L * C))
    let w (s : Bool) (k) := η * max (bif s then c k else -c k) 0
    have small (s) : (∑ k, w s k) * max 1 (L * C) ≤ 1 := lt.le.trans' (by
      rw [← mul_sum, mul_rotate]; gcongr; cases s <;> simp [le_abs_self, neg_le_abs])
    replace small (s) := max_le_iff.1 ((mul_max_of_nonneg _ _ (by positivity)).ge.trans (small s))
    simp only [mul_one] at small
    choose e idem norm using fun s k => exists_idempotent R (by positivity : 0 ≤ w s k) ((single_le_sum (by intros; positivity) (mem_univ k)).trans (small s).1)
    have diff (k) : ‖e true k‖ - ‖e false k‖ = η * c k := by simp [norm, w, ← mul_sub]
    have := Setting.sum_eq ⟨b, L, B, C, grid, e, le, good, reg, (rest · |>.1), (rest · |>.2), idem, by simpa only [norm], fun t l ε p =>
      (bal t l _ (div_pos p pos)).mono fun _ h => h.mono fun i h _ _ _ w => by
        simp only [diff, mul_assoc η, ← mul_sum]; grw [abs_mul, h w, abs_of_pos pos, ← mul_assoc, mul_div_cancel₀ _ pos.ne']⟩ t d worth
    rw [← sub_eq_zero, ← sum_sub_distrib] at this
    simpa [← sub_mul, diff, mul_assoc η, ← mul_sum, pos.ne'] using this

end Germs
end GaussianVarieties
