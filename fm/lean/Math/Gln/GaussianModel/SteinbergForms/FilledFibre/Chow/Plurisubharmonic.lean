import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.TensorPowers

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Half Filter Matrix Topology Local Local.Lengths
open SteinbergRankThree.Datum (ℓ)
open Fintype (card)
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {J S : Type} [Finite J] {κ μ : σ → Type} [∀ i, Fintype (κ i)]
  (𝒜 : Subalgebra Cl (S → Cl)) (𝓤 : Filter (S × S)) {θ ε t : ℝ}

def HasFlatMinorants (φ : S → ℝ) : Prop := ∃ C, ∀ ε > 0, ∃ U ∈ 𝓤, ∀ (y₀) (s : Finset S), ∃ f ∈ 𝒜, ∃ k > (0 : ℝ), (∀ y, ‖f y‖ ≤ (ℓ : ℝ) ^ (C * k)) ∧
  (∀ o ∈ s, ∀ y, (y, o) ∈ U → ‖f y‖ ≤ (ℓ : ℝ) ^ ((φ o + ε) * k)) ∧ (ℓ : ℝ) ^ ((φ y₀ - ε) * k) ≤ ‖f y₀‖

structure Margins (θ : ℝ) (A : S → ∀ i, Matrix (μ i) (κ i) Cl) : Prop where
  int (y : S) : IsInt (A y)
  mem (i u v) : (A · i u v) ∈ 𝒜
  slow : ∀ ε > (0 : ℝ), ∃ U ∈ 𝓤, ∀ᶠ i in σ.𝒰, ∃ E : Finset (μ i), E.card ≤ ε * card (κ i) ∧
    ∀ p ∈ U, ∀ v s, ‖v‖ ≤ small (s - θ) i → ApproxAnnihilates (A p.2 i) (small s i) v → ∀ u ∉ E, ‖(A p.1 i *ᵥ v) u‖ ≤ small (s - ε) i

variable {𝒜 𝓤}

theorem eventually_pow {k : ℝ} (p : 0 < k) (q : 0 < ε) (a : ℝ) : ∀ᶠ i : σ in σ.𝒰,
    small (-(a - ε)) i ≤ ((ℓ : ℝ) ^ (a * k)) ^ ⌈σ.N i / k⌉₊ ∧ ((ℓ : ℝ) ^ (a * k)) ^ ⌈σ.N i / k⌉₊ ≤ small (-(a + ε)) i := by
  filter_upwards [((tendsto_natCast_atTop_atTop.comp σ.tendsto_N).const_mul_atTop q).eventually_ge_atTop (|a| * k)] with i (h : _ ≤ ε * σ.N i)
  have b : |a * (k * ⌈σ.N i / k⌉₊ - σ.N i)| ≤ ε * σ.N i := by
    have u := (div_le_iff₀' p).1 (Nat.le_ceil (σ.N i / k))
    have v := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (a := σ.N i / k) (by positivity)).le p.le
    rw [mul_add, mul_div_cancel₀ _ p.ne'] at v
    grw [← h, abs_mul, abs_of_nonneg (sub_nonneg.2 u)]; gcongr; linarith
  rw [← Real.rpow_mul_natCast Lengths.ell_pos.le, small, small, Real.rpow_le_rpow_left_iff ell_gt, Real.rpow_le_rpow_left_iff ell_gt]
  constructor <;> linarith [abs_le.1 b]

theorem dies_one_iff {n : Type} [Fintype n] [DecidableEq n] {v : n → Cl} {i : σ} : ApproxAnnihilates (1 : Matrix n n Cl) (small t i) v ↔ ‖v‖ ≤ small t i := by
  simp [approxAnnihilates_iff (small_gt t i).le]

open Classical in
def omitRows (E : ∀ i, Finset (μ i)) (a : ∀ i, Matrix (μ i) (κ i) Cl) (i : σ) : Matrix (μ i) (κ i) Cl := .of fun u => if u ∈ E i then 0 else a i u

theorem omitRows_mulVec [∀ i, DecidableEq (μ i)] (E) (a : ∀ i, Matrix (μ i) (κ i) Cl) (i v u) : (omitRows E a i *ᵥ v) u = if u ∈ E i then 0 else (a i *ᵥ v) u := by
  split <;> simp [omitRows, mulVec, *]

omit [∀ i, Fintype (κ i)] in
theorem isInt_omitRows (E) {a : ∀ i, Matrix (μ i) (κ i) Cl} (h : IsInt a) : IsInt (omitRows E a) :=
  h.imp fun 𝕜 h i u v => by by_cases m : u ∈ E i <;> simp only [omitRows, of_apply, m, ↓reduceIte]; exacts [zero_mem _, h ..]

variable [HasChart κ] {R : Chart κ} {X : J → Bop K} {ρ : J → σ → Type}

theorem exists_omit {a : ∀ i, Matrix (μ i) (κ i) Cl} {E : ∀ i, Finset (μ i)} (h : IsInt a) (c : ∀ᶠ i in σ.𝒰, (E i).card ≤ ε * card (κ i)) :
    ∃ φ : Bop K, ‖φ‖ ≤ 1 ∧ φ.On R.sites ∧ φ.rank ≤ ε ∧ ∀ t, ∀ M ≤ ball 0, (ordOp K R (square (omitRows E a))).val.act M ≤ ball t →
      φ.val.act M ≤ ball t → (ordOp K R (square a)).val.act M ≤ ball t := by
  classical
  obtain ⟨𝕜, e⟩ := id h
  choose φ x r z using fun i => exists_kernel (E i) (x := a i) fun u v => (e i u v).1
  have o : IsInt fun i => 1 - φ i := isInt_sub isInt_one ⟨𝕜, x⟩
  refine ⟨_, norm_op (R := R) o, on_ordOp .., (rank_ordOp_le ..).trans (ordRank_le_of_rank HasChart.nonempty fun s l => c.mono fun i c => by grw [r, c, l.lt]),
    fun t M m p q => act_le_ball_of_vanishing (s := ![square (omitRows E a), fun i => 1 - φ i]) (w := fun _ => t) (Fin.forall_fin_two.2 ⟨isInt_square _, o⟩) (isInt_square _) m
      (Fin.forall_fin_two.2 ⟨p, q⟩) (.of_forall fun i v _ d => (approxKernel_square_iff h (small_gt ..).le).2 fun u => ?_)⟩
  by_cases m : u ∈ E i
  · refine le_trans ?_ (dot_le (small_gt t i).le (entry_le h i u) (d 1))
    change ‖a i u ⬝ᵥ _‖ ≤ _
    simp [dotProduct_mulVec, vecMul_sub, z i u m]
  · simpa [omitRows_mulVec, m] using (approxKernel_square_iff (isInt_omitRows E h) (small_gt ..).le).1 (d 0) u

theorem len_sol_le_omit {a : ∀ j i, Matrix (ρ j i) (κ i) Cl} {E : ∀ j i, Finset (ρ j i)} {w : J → ℝ} (h : ∀ j, IsInt (a j)) (n : ∀ j, ‖X j‖ ≤ 1)
    (c : ∀ j, ∀ᶠ i in σ.𝒰, (E j i).card ≤ ε * card (κ i)) (l : ∀ j, w j ≤ θ) (p : 0 ≤ θ) :
    len (ball 0) (sol (fun j => ordOp K R (square (a j)) * X j) w) ≤
      len (ball 0) (sol (fun j => ordOp K R (square (omitRows (E j) (a j))) * X j) w) + Nat.card J * (θ * ε) := by
  have := Fintype.ofFinite J
  choose φ i _ r z using fun j => exists_omit (K := K) (R := R) (h j) (c j)
  have k : sol (fun j => ordOp K R (square (omitRows (E j) (a j))) * X j) w ⊓ sol (fun j => φ j * X j) (fun _ => θ) ⊓ ball 0 ≤
      sol (fun j => ordOp K R (square (a j)) * X j) w := le_sol.2 fun j => by
    rw [map_mul, act_mul]
    exact z j _ _ ((act_mono _ inf_le_right).trans (Bop.norm_le_one_iff.1 (n j)))
      (act_act_le (fun j => ordOp K R (square (omitRows (E j) (a j)))) X w (inf_le_left.trans inf_le_left) j)
      ((act_act_le φ X (fun _ => θ) (inf_le_left.trans inf_le_right) j).trans (by gcongr; exact l j))
  have := within_sol (fun j => ordOp K R (square (omitRows (E j) (a j))) * X j) w .rfl; have := within_sol (fun j => φ j * X j) (fun _ => θ) .rfl
  refine (len_mono_right _ k).trans ?_
  grw [len_inf', len_inf_le _ _ _, add_le_add_iff_left]
  refine (len_finsetInf_le _ _ _ fun j _ => (within_sol _ fun _ => θ).trans (.of_le (sol_le (fun j => φ j * X j) _ j))).trans
    ((Finset.sum_le_sum (g := fun _ => θ * ε) fun j _ => ?_).trans (by simp [← Nat.card_eq_fintype_card]))
  rw [← Bop.lattice_one, ← Bop.len_mul, mul_one]
  grw [Bop.len_le_rank (t := 0) (by simpa using norm_mul_le_of_le (i j) (n j)) p, sub_zero, Bop.rank_mul_le_left, r]

theorem len_sol_shift (T : J → Bop K) (w : J → ℝ) (p : 0 ≤ t) : len (ball 0) (sol T (t + w ·)) ≤ len (ball 0) (sol T w) + t := by
  have := within_sol T w .rfl; have := within_sol T (t + w ·) .rfl
  grw [len_triangle (ball 0) (ball t) (sol T _), len_ball_ball p, ← twist_sol, len_twist_right t _ (sol T w)]
  simp [add_comm]

theorem subnorm_len [∀ i, DecidableEq (κ i)] (o : ordOp K R (fun _ => 1) = 1) {A : ∀ j, S → ∀ i, Matrix (ρ j i) (κ i) Cl} {w : J → S → ℝ}
    (h : ∀ j, Margins 𝒜 𝓤 θ (A j)) (n : ∀ j, ‖X j‖ ≤ 1) (k : ∀ j, HasFlatMinorants 𝒜 𝓤 (w j)) (l : ∀ j y, w j y ≤ θ) (p : 0 ≤ θ) :
    HasFlatMinorants 𝒜 𝓤 fun y => len (ball 0) (sol (fun j => ordOp K R (square (A j y)) * X j) (w · y)) := by
  classical
  choose C k using k
  obtain ⟨D, hD, D0⟩ := ((eventually_all.2 fun j => eventually_ge_atTop (C j + 1)).and (eventually_ge_atTop 0)).exists
  refine ⟨D, fun δ q => ?_⟩
  obtain ⟨ε, e, rfl⟩ : ∃ ε > 0, δ = (5 + Nat.card J * θ) * ε := ⟨δ / (5 + Nat.card J * θ), by positivity, by field_simp⟩
  have z : 0 ≤ Nat.card J * θ * ε := by positivity
  choose U u k using fun j => k j ε e
  choose V v slow using fun j => (h j).slow ε e
  choose E slow using fun j => Filter.skolem.1 (slow j)
  refine ⟨⋂ j, U j ∩ V j, iInter_mem.2 fun j => inter_mem (u j) (v j), fun y₀ s => ?_⟩
  choose f mem k pos all near low using fun j => k j y₀ s
  let hi (j y) (i : σ) : Matrix (ρ j i ⊕ κ i) (κ i) Cl := fromRows (A j y i) (ellPow θ i • 1)
  have np (i : σ) : small θ i ≤ ‖ellPow θ i‖ ∧ ‖ellPow θ i‖ ≤ ℓ * small θ i ∧ ‖ellPow θ i‖ ≤ 1 := by
    rw [ellPow, norm_zpow, Half.norm_ell, _root_.inv_zpow', ← Real.rpow_intCast, small, mul_comm (ℓ : ℝ), ← Real.rpow_add_one Lengths.ell_pos.ne']
    simp only [Real.rpow_le_rpow_left_iff ell_gt, Int.cast_neg]
    exact ⟨by linarith [Int.floor_le (θ * σ.N i)], by linarith [Int.lt_floor_add_one (θ * σ.N i)],
      Real.rpow_le_one_of_one_le_of_nonpos ell_gt.le (neg_nonpos.2 (by positivity))⟩
  have int (j y) : IsInt (hi j y) := ((h j).int y).imp fun 𝕜 h i u v => by
    obtain u | u := u; · exact h ..
    exact mul_mem (a := ellPow θ i) ⟨ellPow_mem .., (np i).2.2⟩ (Entries.one u v)
  let B (a : Option s) : Set S := a.elim .univ fun o => {y | (y, o.1) ∈ ⋂ j, U j ∩ V j}
  let φ (y) := len (ball 0) (sol (fun j => ordOp K R (square (A j y)) * X j) (w · y))
  by_contra! no
  have key := len_sol_le (𝒜 := 𝒜) (B := B) (y₀ := y₀) (c := fun a => a.elim D fun o => φ o + (5 + Nat.card J * θ) * ε) (c₀ := φ y₀ - (5 + Nat.card J * θ) * ε) o
    (M := fun j a => a.elim (square (omitRows (E j) (A j y₀))) fun a => a.elim (fun _ => 1) fun o => square (hi j o))
    (w := fun j a => a.elim (w j y₀ - ε - ε) fun a => a.elim (C j + 1) fun o => 4 * ε + (w j o - ε))
    (by rintro j (_ | _ | _); exacts [isInt_square _, isInt_one, isInt_square _]) n (fun j => ?_)
    (fun f m k p b => (no f m k p (b none · trivial) fun o m => b (some ⟨o, m⟩)).le) ?_
  · have a := len_sol_le_omit (R := R) (fun j => (h j).int y₀) n (fun j => (slow j).mono fun _ => And.left) (l · y₀) p
    have b := len_sol_shift (t := ε + ε) (fun j => ordOp K R (square (omitRows (E j) (A j y₀))) * X j) (w · y₀ - ε - ε) (by positivity)
    simp only [Option.elim, φ, sub_sub, add_sub_cancel] at key b
    linarith
  · filter_upwards [slow j, eventually_pow (pos j) e (w j y₀ - ε), eventually_pow (pos j) one_pos (C j),
      eventually_all.2 fun o : s => eventually_pow (σ := σ) (pos j) e (w j o + ε)] with i slow a b c
    refine ⟨ρ j i, fun y => f j y ^ ⌈σ.N i / k j⌉₊ • omitRows (E j) (A j y) i, fun u v => mul_mem (pow_mem (mem j) _) ?_, fun v t d => ?_, ?_⟩
    · by_cases m : u ∈ E j i <;> simp only [omitRows, of_apply, m, ↓reduceIte]; exacts [zero_mem _, (h j).mem ..]
    · refine (approxKernel_square_iff (isInt_omitRows _ ((h j).int _)) (small_gt ..).le).2 fun u => le_of_mul_le_mul_left ?_ (small_gt (-(w j y₀ - ε - ε)) i)
      rw [Lengths.small_mul]; dsimp only [Option.elim]; rw [neg_add_cancel_comm_assoc]
      grw [← d u, a.1, low j, smul_mulVec, Pi.smul_apply, norm_smul, norm_pow]
    rintro (_ | o) y m v t d u <;> rw [smul_mulVec, Pi.smul_apply, norm_smul, norm_pow, omitRows_mulVec] <;> split
    any_goals simpa using (small_gt ..).le
    · rw [add_comm, ← Lengths.small_mul]
      exact mul_le_mul (by grw [all j]; exact b.2) (dot_le (small_gt ..).le (entry_le ((h j).int y) i u) fun x => by simpa using d x) (norm_nonneg _) (small_gt ..).le
    replace d := (approxKernel_square_iff (int j o) (small_gt ..).le).1 d
    replace m := Set.mem_iInter.1 m j
    have b : ‖v‖ ≤ small (t - θ) i := (pi_norm_le_iff_of_nonneg (small_gt ..).le).2 fun x => le_of_mul_le_mul_left (by
      grw [Lengths.small_mul, add_sub_cancel, ← d (.inr x), (np i).1]; simp [hi, smul_mulVec]) (small_gt θ i)
    refine (mul_le_mul (by grw [near j o o.2 y m.1]; exact (c o).2) (slow.2 _ m.2 v t b (fun x => d (.inl x)) u ‹_›) (norm_nonneg _) (small_gt ..).le).trans_eq ?_
    rw [Lengths.small_mul]; congr 1; simp only [Option.elim]; ring
  rintro (_ | y)
  · exact (len_mono_right _ (ball_le_sol (t := D) (by simpa [o]) hD)).trans (by simp [len_ball_ball D0])
  have := within_sol (fun j => ordOp K R (square (A j y)) * X j) (w · y) .rfl
  refine (len_sol_shift _ _ (by positivity)).trans (add_le_add (le_trans (len_mono_right _ (le_sol.2 fun j => ?_)) (len_inf' ..).le) (by linarith))
  rw [map_mul, act_mul]
  refine act_le_ball_of_vanishing (s := fun _ : Unit => square (A j y)) (w := fun _ => w j y) (fun _ => isInt_square _) (isInt_square _)
    ((act_mono _ inf_le_right).trans (Bop.norm_le_one_iff.1 (n j))) (fun _ => act_act_le (fun j => ordOp K R (square (A j y))) X (w · y) inf_le_left j) ?_
  filter_upwards [mul_small_le (σ := σ) ℓ (show w j y - ε < θ by linarith [l j y])] with i b v c d
  refine (approxKernel_square_iff (int j y) (small_gt ..).le).2 ?_
  rintro (u | u)
  · exact ((approxKernel_square_iff ((h j).int y) (small_gt ..).le).1 (d ()) u).trans (small_le_small (by linarith) i)
  · simpa [hi, smul_mulVec] using mul_le_mul ((np i).2.1.trans b) (le_one_iff.1 c u) (norm_nonneg _) (small_gt ..).le

end SteinbergForms.Filling.Chow
