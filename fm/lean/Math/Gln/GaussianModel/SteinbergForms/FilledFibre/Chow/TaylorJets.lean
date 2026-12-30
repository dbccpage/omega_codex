import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.Jets
import Gln.GaussianModel.SteinbergForms.Sheets.ZeroEstimates.HarnackHolomorphic

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Half Filter Topology Matrix Polynomial Local Local.Lengths
open SteinbergRankThree.Datum (ℓ)
open Sheets.Zeros (idx jordan Stack Lifts)
open scoped Kronecker
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {S : Type} {n o : ℕ} {w : Cl} {θ ε r s : ℝ}

def jetMat (n o : ℕ) (w : Cl) : Matrix (Fin (n + 1) × Fin o) (Fin (n + 1) × Fin o) Cl :=
  .of fun u v => if u.1 = 0 then (taylor w (X ^ idx v)).coeff u.2 else 0

theorem jetMat_mulVec (x u) : (jetMat n o w *ᵥ x) u = if u.1 = 0 then (taylor w (∑ v, x v • X ^ idx v)).coeff u.2 else 0 := by
  split <;> simp [jetMat, mulVec, dotProduct, mul_comm, *]

theorem coeff_taylor_pow (w : Cl) (a b : ℕ) : (taylor w (X ^ a)).coeff b = w ^ (a - b) * a.choose b := by simp [coeff_X_add_C_pow]

theorem norm_taylor_pow (h : ‖w‖ ≤ r) (l : r ≤ 1) {a b c : ℕ} (k : c ≤ a - b) : ‖(taylor w (X ^ a)).coeff b‖ ≤ r ^ c := by
  have := (norm_nonneg _).trans h
  grw [coeff_taylor_pow, norm_mul, IsUltrametricDist.norm_natCast_le_one, norm_pow, h, mul_one]; exact pow_le_pow_of_le_one this l k

theorem isInt_jetMat (h : ‖w‖ ≤ 1) (o : σ → ℕ) : IsInt fun i => jetMat n (o i) w := (Coef.eventually_mem w).exists.imp fun 𝕜 m i u v => by
  simp only [jetMat, of_apply, coeff_taylor_pow]; split
  exacts [mul_mem (pow_mem (show w ∈ 𝕜.int from ⟨m, h⟩) _) (natCast_mem ..), zero_mem _]

theorem single_mul_jetMat : (single 0 0 1 ⊗ₖ 1) * jetMat n o w = jetMat n o w := by
  ext u v; by_cases h : u.1 = 0 <;> simp [mul_apply, Fintype.sum_prod_type, single, one_apply, jetMat, eq_comm, h]

theorem jetMat_neg : jetMat n o (-w) * (jetMat n o w * (single 0 0 1 ⊗ₖ 1 : Matrix (Fin (n + 1) × Fin o) (Fin (n + 1) × Fin o) Cl)) = single 0 0 1 ⊗ₖ 1 := by
  ext u v
  have e : ∑ x : Fin o, (taylor w (X ^ v.2.1)).coeff x • (X ^ x.1 : Cl[X]) = taylor w (X ^ v.2.1) := by
    conv_rhs => rw [as_sum_range' (taylor w (X ^ v.2.1)) o (by rw [natDegree_taylor]; simp), Finset.sum_range]
    simp only [smul_X_eq_monomial]
  have f (x) : (jetMat n o w * (single 0 0 1 ⊗ₖ 1 : Matrix (Fin (n + 1) × Fin o) (Fin (n + 1) × Fin o) Cl)) x v = if v.1 = 0 then jetMat n o w x (0, v.2) else 0 := by
    by_cases h : v.1 = 0 <;> simp [mul_apply, Fintype.sum_prod_type, single, one_apply, eq_comm, h]
  refine (jetMat_mulVec _ u).trans ?_
  simp only [f]
  by_cases a : u.1 = 0; swap; · simp [a, Ne.symm a]
  by_cases b : v.1 = 0; swap; · simp [b, Ne.symm b]
  simp only [a, b, ↓reduceIte, Fintype.sum_prod_type_right, jetMat, of_apply, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, idx, Fin.val_zero, mul_zero, add_zero, e,
    taylor_taylor]
  simp [one_apply, Fin.ext_iff, a, b]

theorem jetMat_shift (h : ‖w‖ ≤ r) (l : r ≤ 1) (u v) :
    ‖((diagonal (fun _ => w) + 1 ⊗ₖ jordan Cl o) * jetMat n o w - jetMat n o w * Sheets.Zeros.shift Cl (n + 1) o :) u v‖ ≤ r ^ (n * o) := by
  have := (norm_nonneg _).trans h
  have a : ((diagonal (fun _ => w) + 1 ⊗ₖ jordan Cl o) * jetMat n o w :) u v = if u.1 = 0 then (taylor w (X ^ (idx v + 1))).coeff u.2 else 0 := by
    rw [Matrix.add_mul, Matrix.add_apply, diagonal_mul, pow_succ' X, taylor_mul, taylor_X, add_mul]
    by_cases h : u.1 = 0 <;> simp [mul_apply, Fintype.sum_prod_type_right, one_apply, jetMat, h, Sheets.Zeros.sum_jordan, add_comm]
  have b : (jetMat n o w * Sheets.Zeros.shift Cl (n + 1) o) u v = if u.1 = 0 ∧ idx v + 1 < (n + 1) * o then (taylor w (X ^ (idx v + 1))).coeff u.2 else 0 := by
    refine (finProdFinEquiv.sum_comp fun x => (if u.1 = 0 then (taylor w (X ^ x.1)).coeff u.2 else 0) * if x.1 = idx v + 1 then 1 else 0).trans ?_
    rw [← Finset.sum_range fun x => (if u.1 = 0 then (taylor w (X ^ x)).coeff u.2 else 0) * if x = idx v + 1 then 1 else 0]
    by_cases h : u.1 = 0 <;> simp [h]
  rw [Matrix.sub_apply, a, b]
  by_cases c : u.1 = 0; swap; · simpa [c] using pow_nonneg this _
  by_cases d : idx v + 1 < (n + 1) * o; · simpa [c, d] using pow_nonneg this _
  simpa only [c, d, ↓reduceIte, and_false, sub_zero] using norm_taylor_pow h l (by rw [add_mul] at d; omega)

theorem norm_taylor_le {p : Cl[X]} {b : ℝ} {c j : ℕ} (h : ‖w‖ ≤ r) (l : r ≤ 1) (all : ∀ m, ‖p.coeff m‖ ≤ b) (low : ∀ m < j + c, ‖p.coeff m‖ ≤ s) (k : b * r ^ c ≤ s) :
    ‖(taylor w p).coeff j‖ ≤ s := by
  have a := (norm_nonneg _).trans h; have := (norm_nonneg _).trans (all 0)
  rw [p.as_sum_support, map_sum, finsetSum_coeff]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (k.trans' (by positivity)) fun m _ => ?_
  rw [← smul_X_eq_monomial, map_smul, coeff_smul]
  obtain d | d := lt_or_ge m (j + c)
  · exact (norm_mul_le_of_le (low m d) (norm_taylor_pow h l (Nat.zero_le _))).trans (by simp)
  · exact (norm_mul_le_of_le (all m) (norm_taylor_pow h l (by omega))).trans k

theorem margins_jetMat {𝒜 : Subalgebra Cl (S → Cl)} {f : S → Cl} {η : ℝ} (m : f ∈ 𝒜) (l : ∀ y, ‖f y‖ ≤ 1) (p : 0 < η) (θ) :
    Margins 𝒜 (comap (fun p => f p.1 - f p.2) (𝓝 0)) θ fun y (i : σ) => jetMat n ⌊η * σ.N i⌋₊ (f y) := by
  refine ⟨fun y => isInt_jetMat (l y) _, fun i u v => ?_, fun ε e => ?_⟩
  · by_cases h : u.1 = 0 <;> simp only [jetMat, of_apply, coeff_taylor_pow, h, ↓reduceIte]
    exacts [mul_mem (pow_mem m _) (natCast_mem ..), zero_mem _]
  obtain ⟨t, t0, big⟩ := ((eventually_ge_atTop 0).and ((tendsto_id.atTop_mul_const (r := ε * η / 2) (by positivity)).eventually_ge_atTop θ)).exists
  refine ⟨_, preimage_mem_comap (Metric.closedBall_mem_nhds _ (Real.rpow_pos_of_pos Lengths.ell_pos (-t))), ?_⟩
  filter_upwards [((tendsto_natCast_atTop_atTop.comp σ.tendsto_N).const_mul_atTop (r := ε * η / 2) (by positivity)).eventually_ge_atTop (1 + ε)] with i (h : _ ≤ _ * (σ.N i : ℝ))
  let c := ⌈ε * η / 2 * σ.N i⌉₊
  refine ⟨{0} ×ˢ ({j | j.rev.1 < c} : Finset (Fin _)), ?_, fun y near v s b d u o => ?_⟩
  · have a : Finset.card {j : Fin ⌊η * σ.N i⌋₊ | j.rev.1 < c} ≤ (Finset.range c).card :=
      Finset.card_le_card_of_injOn (·.rev.1) (fun _ => by simp) (Fin.val_injective.comp Fin.rev_injective).injOn
    have x : (c : ℝ) < _ := Nat.ceil_lt_add_one (by positivity)
    have : 0 ≤ ε * n * ⌊η * σ.N i⌋₊ := by positivity
    grw [Finset.card_product, a]; simp only [Finset.card_singleton, Finset.card_range, Fintype.card_prod, Fintype.card_fin]; push_cast
    nlinarith [Nat.lt_floor_add_one (η * σ.N i)]
  rw [jetMat_mulVec]; split; swap; · simpa using (small_gt ..).le
  rw [← sub_add_cancel (f y.1) (f y.2), ← taylor_taylor]
  refine (norm_taylor_le (c := c) (b := small (s - θ) i) (mem_closedBall_zero_iff.1 near) (Real.rpow_le_one_of_one_le_of_nonpos ell_gt.le (by linarith)) (fun m => ?_)
    (fun m k => ?_) ?_).trans (small_le_small (sub_le_self s e.le) i)
  · simp only [map_sum, finsetSum_coeff, map_smul, coeff_smul]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (small_gt ..).le fun x _ =>
      (norm_mul_le_of_le ((norm_le_pi_norm v x).trans b) (norm_taylor_pow (l _) le_rfl (Nat.zero_le _))).trans (by simp)
  · simpa only [jetMat_mulVec, ↓reduceIte] using d (0, ⟨m, by
      simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_filter_univ, Fin.val_rev, ‹u.1 = 0›, true_and] at o; omega⟩)
  · rw [small, small, ← Real.rpow_mul_natCast Lengths.ell_pos.le, ← Real.rpow_add Lengths.ell_pos, Real.rpow_le_rpow_left_iff ell_gt]
    linarith [mul_le_mul_of_nonneg_left (Nat.le_ceil (ε * η / 2 * σ.N i)) t0, mul_le_mul_of_nonneg_right (show θ ≤ t * _ from big) (σ.N i).cast_nonneg]

theorem exists_const_acts_on_jets {Z T : Set Site} {a : Cl → Bop K} {A} (h : Lifts (σ := σ) Z a A) (z : Z.Countable) (c : T.Countable) (r0 : 0 < r) (r1 : r < 1) (e : 0 < ε) (p : 0 < θ) :
    ∃ (n : ℕ) (η : ℝ) (R : Chart fun i : σ => Fin (n + 1) × Fin ⌊η * σ.N i⌋₊) (E X : Bop K), 0 < η ∧ Full K R ∧ Disjoint (Z ∪ T) R.sites ∧
      Bop.IsProj E ∧ E.On R.sites ∧ (n + 1) * E.rank = 1 ∧ ‖X‖ ≤ 1 ∧ X.On (Z ∪ R.sites) ∧ ∀ w, ‖w‖ ≤ 1 →
        let J := ordOp K R fun _ => jetMat n _ w
        E * J = J ∧ (‖w‖ ≤ r → ∀ u v : Bop K, ‖u‖ ≤ 1 → (a w * (E * u) - E * v).len θ ≤ (J * (X * (E * u) - E * v)).len θ + θ * ε * E.rank) := by
  obtain ⟨η, slow, (q : 0 < η)⟩ := ((h.slow ε e).and self_mem_nhdsWithin).exists
  obtain ⟨n, deep⟩ := exists_pow_lt_of_lt_one (Real.rpow_pos_of_pos Lengths.ell_pos (-θ)) (Real.rpow_lt_one r0.le r1 q)
  obtain ⟨R, f⟩ := Sheets.Zeros.exists_fits (σ := σ) (K := K) n.succ_pos q (z.union c)
  have f' := f.mono Set.subset_union_left
  let U (x y : Fin (n + 1)) (i : σ) := single x y (1 : Cl) ⊗ₖ (1 : Matrix (Fin ⌊η * σ.N i⌋₊) (Fin ⌊η * σ.N i⌋₊) Cl)
  obtain ⟨𝕜, -⟩ := (Coef.eventually_mem 0).exists
  have int (x y) : IsInt (U x y) := isInt_kronecker ⟨𝕜, fun _ _ _ => by simp only [single_apply]; split; exacts [one_mem _, zero_mem _]⟩ isInt_one
  have mul (x y u v) : ordOp K R (U x y) * ordOp K R (U u v) = if y = u then ordOp K R (U x v) else 0 := by
    rw [← ordOp_mul R (ordinary (int ..)) (ordinary (int ..))]; split <;> simp [U, ← mul_kronecker_mul, *]
  have share {a : Bop K} := Sheets.Zeros.len_unit_mul (a := a) (fun x y => norm_op (R := R) (int x y)) mul <| by
    rw [← ordOp_sum R fun x _ => ordinary (int x x), ← ordOp_eq_one.2 f.one]
    congr with i u v; simp [U, Matrix.sum_apply, single_apply, one_apply, Prod.ext_iff, ite_and]; split_ifs <;> rfl
  have proj : Bop.IsProj (ordOp K R (U 0 0)) := ⟨by simpa using norm_op (int 0 0), by simp [mul]⟩
  have rank : (n + 1) * (ordOp K R (U 0 0)).rank = 1 := by simpa [proj.len, Bop.IsProj.one.len] using @share 1 (by simp) 0 1
  have sh : Stack.IsInt (P := ⟨n + 1, η, R⟩) fun _ => Sheets.Zeros.shift Cl _ _ := ⟨𝕜, fun _ _ _ => by
    simp only [Sheets.Zeros.shift, of_apply]; split; exacts [one_mem 𝕜.int, zero_mem _]⟩
  refine ⟨n, η, R, _, _, q, ⟨fun {_} => ordOp_eq_one.2 (by convert f.one), fun _ => Class.bot _⟩, f.off, proj, on_ordOp .., rank, h.norm_le f' sh, h.on ⟨n + 1, η, R⟩ _, fun w l => ?_⟩
  have j (w) (l : ‖w‖ ≤ 1) := isInt_jetMat (n := n) l fun i : σ => ⌊η * σ.N i⌋₊
  have j' := j (-w) (by simpa); replace j := j w l
  intro J
  have left : ordOp K R (U 0 0) * J = J := by rw [← ordOp_mul R (ordinary (int ..)) (ordinary j)]; simp only [U, single_mul_jetMat, J]
  refine ⟨left, fun k u v hu => ?_⟩
  have th : Stack.IsInt (Stack.thin ⟨n + 1, η, R⟩ fun _ => w) := Stack.isInt_thin fun _ => l
  have near := (h.natural (r := (r ^ η) ^ n) (r ^ (-n : ℝ)) f' th sh (ordinary j) (by positivity) fun i u v => (jetMat_shift k r1.le u v).trans <| by
    simp only [← Real.rpow_natCast, ← Real.rpow_mul r0.le, ← Real.rpow_add r0]
    exact Real.rpow_le_rpow_of_exponent_ge r0 r1.le (by push_cast; nlinarith [Nat.lt_floor_add_one (η * σ.N i), n.cast_nonneg (α := ℝ)])).trans deep.le
  have com (m) := (h.on_value w).commute_ordOp R f'.off m
  have small := @share (A _ (Stack.thin ⟨n + 1, η, R⟩ fun _ => w) - a w)
  have units (x y) : Commute (A _ (Stack.thin ⟨n + 1, η, R⟩ fun _ => w) - a w) (ordOp K R (U x y)) := .sub_left (sub_eq_zero.1 <| norm_le_zero_iff.1 <|
    h.natural 0 f' th th (ordinary (int x y)) le_rfl fun i _ _ => by
      simp [Stack.thin, U, Matrix.add_mul, Matrix.mul_add, ← mul_kronecker_mul, mul_comm w]) (com _)
  replace small := (small units 0 θ).trans_le <| Bop.len_le_rank (t := 0) (Bop.Deep.sub (by simpa using h.norm_le f' th) (by simpa using h.norm_value l)) p.le
  grw [sub_zero, slow _ rfl f' w l, ← (units 0 0).eq, Fintype.card_fin, Nat.cast_succ] at small
  have inv : (ordOp K R fun _ => jetMat n _ (-w)) * (J * ordOp K R (U 0 0)) = ordOp K R (U 0 0) := by
    rw [← ordOp_mul R (ordinary j) (ordinary (int ..)), ← ordOp_mul R (ordinary j') (ordinary (isInt_mul j (int ..)))]; simp only [U, jetMat_neg]
  have nJ : ‖J‖ ≤ 1 := norm_op j; have nE := norm_op (K := K) (R := R) (int 0 0)
  change ‖_ * J - J * _‖ ≤ _ at near
  generalize A _ (Stack.thin ⟨n + 1, η, R⟩ fun _ => w) = B, A ⟨n + 1, η, R⟩ (fun _ => Sheets.Zeros.shift Cl _ _) = X, ordOp K R (U 0 0) = E at *
  calc _ = ((ordOp K R fun _ => jetMat n _ (-w)) * (J * (a w * (E * u) - E * v))).len θ := by
        rw [mul_sub, ← (com _).left_comm, mul_sub, ← (com _).left_comm, ← mul_assoc J, ← mul_assoc J, ← mul_assoc _ (J * E), ← mul_assoc _ (J * E), inv]
    _ ≤ _ := Bop.len_mul_le_right (norm_op j') ..
    _ = (J * (X * (E * u) - E * v) - (B - a w) * (E * J) * (E * u)).len θ :=
        Bop.len_congr (le_of_eq_of_le (by rw [left, mul_sub J (a w * _), ← (com _).left_comm]; congr 1; noncomm_ring) (Sheets.Zeros.mul_le' near (mul_int nE hu)))
    _ ≤ _ := by
        have := E.rank_nonneg
        grw [Bop.len_sub_le, ← mul_assoc _ E J, mul_assoc _ J, Bop.len_mul_le_left (mul_int nJ (mul_int nE hu)), ← small, mul_right_comm, rank, one_mul]

end SteinbergForms.Filling.Chow
