import Gln.GaussianModel.SteinbergForms.Sheets.ZeroEstimates.PolynomialMatrix
import Gln.GaussianModel.SteinbergForms.Sheets.ZeroEstimates.TameLengths
import Gln.GaussianModel.SteinbergForms.Sheets.Defs

noncomputable section
namespace SteinbergForms.Sheets.Zeros
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology SteinbergRankThree SteinbergRankThree.Bop Matrix Polynomial Stack
open SteinbergRankThree.Half (Cl Coef)
open SteinbergRankThree.Datum (ℓ)
open scoped Kronecker

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {α β : Type} [Fintype α] [Fintype β] {k : ℕ} {π : Cl}
  {S T : Set Site} {η : ℝ}

def jetEquiv (n : ℕ) : Jet Cl n ≃ Fin n :=
  ((Finsupp.uniqueEquiv ()).subtypeEquiv fun d : Unit →₀ ℕ => show d.degree < n ↔ _ by simp [Finsupp.degree_eq_sum]).trans Fin.equivSubtype.symm

theorem hasTaylor_poly (z : Cl) (f : Cl[X]) : Half.HasTaylor z (f.eval ·) (Polynomial.taylor z f : PowerSeries Cl) := by
  induction f using Polynomial.induction_on with
  | C a => simp only [eval_C, taylor_C, coe_C]; exact Half.hasTaylor_const z a
  | add f g a b => simp only [eval_add, map_add, Polynomial.coe_add]; exact a.add b
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc]; generalize C a * X ^ n = f at *
    simp only [eval_mul, eval_X, taylor_mul, taylor_X, Polynomial.coe_mul, Polynomial.coe_add, coe_X, coe_C, add_comm PowerSeries.X]
    exact ih.mul (Half.taylor_coord z () ▸ (Half.isFn_coord (P := Cl) (𝕜 := ⊥) ()).hasTaylor z)

theorem jetMul_poly {n} (z : Cl) (f : Cl[X]) (d e) :
    jetMul n z (f.eval ·) d e = aeval (jordan Cl n) (Polynomial.taylor z f) (jetEquiv n d) (jetEquiv n e) := by
  have : (f.eval ·) * monomialAt z e.1 = ((f * (X - C z) ^ (jetEquiv n e).1).eval ·) := funext fun y => by
    simp only [Pi.mul_apply, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    exact congrArg _ (Fintype.prod_eq_single (α := Half.Var Cl) () fun _ h => (h rfl).elim)
  rw [jetMul, of_apply, jetOf, this, (hasTaylor_poly ..).eq, aeval_jordan]
  refine (congr($(PowerSeries.coeff_def (s := d.1) (n := jetEquiv n d) rfl) _)).symm.trans ?_
  rw [coeff_coe]; simp

structure Lifts (S : Set Site) (a : Cl → Bop K) (A : ∀ P : Stack σ, P.Mat → Bop K) : Prop extends IsNatural S A where
  on_value (w) : (a w).On S
  norm_value {w} : ‖w‖ ≤ 1 → ‖a w‖ ≤ 1
  slow : ∀ ε > 0, ∀ᶠ η in 𝓝[>] 0, ∀ P : Stack σ, P.η = η → P.Fits K S → ∀ w, ‖w‖ ≤ 1 → (A P (P.thin fun _ => w) - a w).rank ≤ ε

namespace Lifts
variable {a b : Cl → Bop K} {A B : ∀ P : Stack σ, P.Mat → Bop K}
theorem const {c : Bop K} (o : c.On S) (n : ‖c‖ ≤ 1) : Lifts S (fun _ => c) fun (_ : Stack σ) _ => c :=
  ⟨.const o n, fun _ => o, fun _ => n, fun _ p => by simp [p.le]⟩
theorem mono (h : Lifts S a A) (l : S ⊆ T) : Lifts T a A :=
  ⟨h.1.mono l, fun w => (h.2 w).mono l, h.3, fun ε p => (h.slow ε p).mono fun _ H P e f => H P e (f.mono l)⟩
theorem add (h : Lifts S a A) (k : Lifts S b B) : Lifts S (fun w => a w + b w) fun P W => A P W + B P W :=
  ⟨h.1.add k.1, fun w => (h.2 w).add (k.2 w), fun l => add_le (h.3 l) (k.3 l), fun ε p => by
    filter_upwards [h.slow _ (half_pos p), k.slow _ (half_pos p)] with η x y P e f w l
    grw [add_sub_add_comm, Bop.rank_add_le, x P e f w l, y P e f w l, add_halves]⟩
theorem mul (h : Lifts S a A) (k : Lifts S b B) : Lifts S (fun w => a w * b w) fun P W => A P W * B P W :=
  ⟨h.1.mul k.1, fun w => (h.2 w).mul (k.2 w), fun l => mul_le (h.3 l) (k.3 l), fun ε p => by
    filter_upwards [h.slow _ (half_pos p), k.slow _ (half_pos p)] with η x y P e f w l
    grw [rank_mul_sub_mul_le, x P e f w l, y P e f w l, add_halves]⟩
end Lifts

theorem ordinary_powers {V : σ → Type} [∀ i, DecidableEq (V i)] (c : Cl) (d : ∀ i, V i → Fin ⌊η * σ.N i⌋₊) :
    Ordinary fun i => diagonal fun u => c ^ (d i u).1 := by
  obtain ⟨𝕜, m⟩ := (Coef.eventually_mem c).exists
  refine .of_le (r := max ‖c‖ 1 ^ ⌈η⌉₊) 𝕜 (.of_forall fun i u v => ?_)
  rw [diagonal_apply]; split
  · refine ⟨pow_mem m _, ?_⟩
    rw [norm_pow, ← pow_mul]
    exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ 1) _).trans (pow_le_pow_right₀ (le_max_right ..)
      ((d i u).2.le.trans (Nat.floor_le_of_le (by push_cast; gcongr; exact Nat.le_ceil _))))
  · exact ⟨zero_mem _, by rw [norm_zero]; positivity⟩

variable (hπ : ∀ w, ‖w‖ ≤ 1 → 1 + π * w ∈ disc k) (nz : π ≠ 0)
include hπ nz

theorem lifts_poly {κ : σ → Type} [∀ i, Fintype (κ i)] {m} (h : IsSlowPoly k m) (R : Chart κ) :
    Lifts R.sites (fun w => ordOp K R fun i => (m i).map (eval (1 + π * w))) (liftOp K R fun i => (m i).map (·.comp (C 1 + C π * X))) := by
  classical
  have I (w) (l : ‖w‖ ≤ 1) : IntPoly fun i => (m i).map (·.comp (C (1 + π * w) + C π * X)) := by
    obtain ⟨𝕜, c⟩ := h.coef
    obtain ⟨𝕜, le, a, b⟩ := ((eventually_ge_atTop 𝕜).and ((Coef.eventually_mem (1 + π * w)).and (Coef.eventually_mem π))).exists
    refine ⟨𝕜, h.integral.mono fun i H u v n => ⟨comp_mem (fun n => le (c i u v n)) (linear_mem a b) n, norm_coeff_le (r := 1) (fun x k => ?_) n⟩⟩
    simpa [mul_add, add_assoc] using H _ (hπ _ (add_le l k)) u v
  have I₀ := I 0 (by simp)
  rw [mul_zero, add_zero] at I₀
  refine ⟨I₀.isNatural K R, fun _ => on_ordOp .., fun l => norm_ordOp_le_one R (h.integral.mono fun _ H => H _ (hπ _ l)), fun ε p => ?_⟩
  filter_upwards [h.slow ε p]
  rintro _ H P rfl f w l
  specialize H _ (hπ w l)
  have I := I w l
  generalize hz : 1 + π * w = z at H I
  let M (i) := lift (jordan Cl ⌊P.η * σ.N i⌋₊) ((m i).map (·.comp (C z + C π * X))) - 1 ⊗ₖ (m i).map (eval z)
  obtain ⟨𝕜, I⟩ := I
  have oz : Ordinary fun i => (m i).map (eval z) := .of_le (r := 1) 𝕜 (I.mono fun i H u v => by
    simpa [coeff_zero_eq_eval_zero, Coef.mem_int, ← NNReal.coe_le_coe] using H u v 0)
  have oM : Ordinary M := .sub (.of_le (r := 1) 𝕜 (I.mono fun i H u v => by
    rw [one_pow]; exact aeval_entry (H _ _) (fun _ _ => ite_mem ..) ..)) (.kronecker .one oz)
  rw [liftOp, dite_eq_left f.disjoint, ← ordOp_one_kronecker (R := R) f.one f.disjoint oz,
    ← ordOp_sub _ (I₀.ordinary (isInt_thin fun _ => l)) (.kronecker .one oz)]
  obtain ne | ne := σ.𝒰.em fun i => Nonempty (κ i)
  swap
  · rw [ordOp_congr _ (b := fun _ => 0) (ne.mono fun i n => by ext u; exact (n ⟨u.2⟩).elim)]; simpa using p.le
  have nP := nonempty_of_chart_one f.one
  have D (c : Cl) := ordinary_powers (V := fun i => Fin ⌊P.η * σ.N i⌋₊ × κ i) c fun _ => Prod.fst
  have E : (onJets P.η z fun y i => (m i).map (eval y) - (m i).map (eval z)) = fun i =>
      (diagonal (fun u : Fin _ × κ i => π⁻¹ ^ u.1.1) * M i * diagonal fun u : Fin _ × κ i => π ^ u.1.1).submatrix ((jetEquiv _).prodCongr (.refl _)) ((jetEquiv _).prodCongr (.refl _)) := by
    ext i ⟨d, u⟩ ⟨e, v⟩
    refine .trans (by simp [onJets, actOn]) ((jetMul_poly z (m i u v - C ((m i u v).eval z)) d e).trans ?_)
    simp only [M, ← lift_C (W := jordan Cl _), ← lift_sub]
    simp only [submatrix_apply, mul_diagonal, diagonal_mul, lift, of_apply, Equiv.prodCongr_apply, Prod.map, Equiv.coe_refl, id, Matrix.sub_apply, map_apply]
    rw [show (m i u v).comp (C z + C π * X) - C ((m i u v).eval z) = (Polynomial.taylor z (m i u v - C ((m i u v).eval z))).comp (C π * X) by
      simp [taylor_apply, Polynomial.comp_assoc, add_comm]]
    simp only [aeval_jordan, coeff_mul_X_pow', comp_C_mul_X_coeff]
    split
    · rw [pow_sub₀ _ nz ‹_›, inv_pow]; field_simp
    · simp
  rw [E, ordRank_reindex _ _ (((D _).mul oM).mul (D _))] at H
  refine (rank_ordOp_le ..).trans (le_trans (le_of_eq ?_) ((ordRank_mul_le_right (D π)).trans ((ordRank_mul_le_left (((D _).mul oM).mul (D _)) (D π⁻¹)).trans H)))
  have k := (ordRank_reindex (fun i => Equiv.prodAssoc ..) (fun i => Equiv.prodAssoc ..) ((Ordinary.one (ι := fun _ => Fin P.n)).kronecker oM)).trans
    (ordRank_kronecker (nP.mono fun _ ⟨u⟩ => ⟨u.1⟩) ((nP.and ne).mono fun _ ⟨⟨u⟩, ⟨v⟩⟩ => ⟨u.2, v⟩) .one oM)
  rw [ordRank_one, one_mul] at k
  convert k using 3 with i i
  · ext u v
    have : Polynomial.taylor w ((m i u.2 v.2).comp (C 1 + C π * X)) = (m i u.2 v.2).comp (C z + C π * X) := by
      rw [taylor_apply, Polynomial.comp_assoc, ← hz]; congr 1; simp; ring
    rw [← one_kronecker_one]
    simp only [M, lift, Matrix.sub_apply, of_apply, map_apply, aeval_thin, this, kroneckerMap_apply, submatrix_apply, Equiv.prodAssoc_apply]; ring
  · simp only [mul_assoc]; simp [← mul_assoc, nz]

theorem exists_lifts {a} (h : a ∈ holo K k) : ∃ S A, S.Countable ∧ Lifts S (fun w => a (1 + π * w)) A := by
  induction h using Subring.closure_induction with
  | mem a m =>
    obtain ⟨c, l, rfl⟩ | ⟨α, _, R, m, s, rfl⟩ := m
    · obtain ⟨S, s, o⟩ := c.exists_on
      exact ⟨S, _, s, .const o l⟩
    · exact ⟨_, _, R.sites.countable_toSet, lifts_poly hπ nz s R⟩
  | zero => exact ⟨∅, _, by simp, .const (c := 0) .zero (by simp)⟩
  | one => exact ⟨∅, _, by simp, .const (c := 1) .one (by simp)⟩
  | neg a _ h =>
    obtain ⟨S, A, s, h⟩ := h
    exact ⟨S, _, s, by simpa using (Lifts.const (c := -1) (.neg .one) (by simp)).mul h⟩
  | add a b _ _ h k =>
    obtain ⟨⟨S, A, s, h⟩, T, B, t, k⟩ := And.intro h k
    exact ⟨_, _, s.union t, (h.mono Set.subset_union_left).add (k.mono Set.subset_union_right)⟩
  | mul a b _ _ h k =>
    obtain ⟨⟨S, A, s, h⟩, T, B, t, k⟩ := And.intro h k
    exact ⟨_, _, s.union t, (h.mono Set.subset_union_left).mul (k.mono Set.subset_union_right)⟩

theorem exists_lifts_family {J : Type} [Countable J] (a : J → holo K k) :
    ∃ (S : Set Site) (A : J → _), S.Countable ∧ ∀ j, Lifts S (fun w => (a j).1 (1 + π * w)) (A j) := by
  choose S A s h using fun j => exists_lifts hπ nz (a j).2
  exact ⟨_, A, Set.countable_iUnion s, fun j => (h j).mono (Set.subset_iUnion S j)⟩

theorem isTame_holo (M : Matrix α β (holo K k)) (Θ) : IsTame σ K Θ fun θ w => matLen (M.map (·.1 (1 + π * w))) θ := by
  obtain ⟨S, A, s, h⟩ := exists_lifts_family hπ nz fun p : α × β => M p.1 p.2
  refine fun x k => ⟨α, β, ‹_›, ‹_›, S, fun P W => .of fun u v => A (u, v) P W, s, fun u v => (h (u, v)).1, fun θ m ε p => ?_⟩
  obtain ⟨d, q, l⟩ := exists_pos_mul_lt p (Fintype.card (α × β) * θ)
  filter_upwards [eventually_all.2 fun j => (h j).slow d q] with η H P e f
  have N (j) {w} (k) := add_le ((h j).norm_le f (isInt_thin fun _ => k)) ((norm_neg _).trans_le ((h j).3 (w := w) k))
  simp only [← sub_eq_add_neg] at N
  refine ⟨?_, fun w k => ?_⟩ <;> grw [← l]
  · exact matLen_le_add_rank (fun u v => (norm_sub_rev ..).trans_le (N (u, v) k)) (fun u v => (rank_sub_comm ..).trans_le (H (u, v) P e f x k)) m.1.le
  · exact matLen_le_add_rank (fun u v => N (u, v) k) (fun u v => H (u, v) P e f w k) m.1.le

omit hπ nz

theorem exists_param (k : ℕ) : ∃ π : Cl, π ≠ 0 ∧ ‖π‖ ≤ 1 ∧ ‖π‖ ^ ℓ ^ k = (ℓ : ℝ) ^ (-4⁻¹ : ℝ) ∧ ∀ w, ‖w‖ ≤ 1 → 1 + π * w ∈ disc k := by
  obtain ⟨π, e⟩ := IsAlgClosed.exists_pow_nat_eq (ℓ : Cl) (NeZero.pos (4 * ℓ ^ k))
  have n : ‖π‖ ^ (4 * ℓ ^ k) = (ℓ : ℝ)⁻¹ := by rw [← norm_pow, e, Half.norm_ell]
  refine ⟨π, ne_zero_pow (NeZero.ne (4 * ℓ ^ k)) (e ▸ NeZero.ne _), (pow_le_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne _)).1
    (n.trans_le (Nat.cast_inv_le_one _)), ?_, fun w l => ?_⟩
  · rw [Real.rpow_neg_eq_inv_rpow, ← n, pow_mul']; exact (Real.pow_rpow_inv_natCast (n := 4) (by positivity) (by simp)).symm
  · grw [disc, Set.mem_ofPred, add_sub_cancel_left, norm_mul, l, mul_one, n]

def half : ℝ := (ℓ : ℝ) ^ (-2⁻¹ : ℝ)
theorem half_eq : half = (ℓ : ℝ) ^ (-4⁻¹ : ℝ) * (ℓ : ℝ) ^ (-4⁻¹ : ℝ) := by rw [← Real.rpow_add (one_pos.trans Bop.one_lt), half]; norm_num
theorem pos_half : 0 < half := Real.rpow_pos_of_pos (one_pos.trans Bop.one_lt) _
theorem le_half {x : ℝ} (h : 0 ≤ x) : x ≤ half ↔ x ^ 2 ≤ (ℓ : ℝ)⁻¹ := by
  rw [half, Real.rpow_neg_eq_inv_rpow, Real.le_rpow_inv_iff_of_pos h (by positivity) (by positivity), Real.rpow_two]

theorem harnackProperty_holo (M : Matrix α β (holo K k)) (Θ) : HarnackProperty (4⁻¹ / ℓ ^ k) (discOf half k) Θ fun θ z => matLen (M.map (·.1 z)) θ / θ :=
  let ⟨_, z, l, e, h⟩ := exists_param k
  IsTame.harnackProperty_level (L := fun θ z => matLen (M.map (·.1 z)) θ) (by simp) z l (by rw [e, half_eq]) (isTame_holo h z M Θ)

end SteinbergForms.Sheets.Zeros
