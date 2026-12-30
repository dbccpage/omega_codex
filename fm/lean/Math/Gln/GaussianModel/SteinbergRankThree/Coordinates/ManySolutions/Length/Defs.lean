import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.MarkedTests
import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.Length.Lattices

noncomputable section

namespace SteinbergRankThree.Coordinates.Many
open Filter Topology GaussianFoundations Maass RankTwoForms ValuedField Half Half.Coef Real Matrix
open Fintype (card)

attribute [-instance] NumberField.IsCMField.starRing

variable [Datum] {σ : Scale} {α : Type} [Finite α] {ι ι' κ κ' : σ → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (ι' i)]
  {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {𝕜 : Coef} {M C p : ℝ} (Y : α → K.Sub Unit) {b : Tests α κ ι} {c : Tests α ι ι}

def Length.Alike (b : Tests α κ ι) (c : Tests α κ' ι) : Prop :=
  ∀ᶠ i in σ.𝒰, ∀ a x t, (∀ r, ‖(b a i *ᵥ x) r‖ ≤ exp t) ↔ ∀ r, ‖(c a i *ᵥ x) r‖ ≤ exp t

@[irreducible] def length (M : ℝ) (b : Tests α κ ι) : ℝ := log ℓ * Length.cost Y fun a i =>
  ellPow (-(M / log ℓ)) i • Classical.epsilon (fun c : Tests α ι ι => (∀ a, Ordinary (c a)) ∧ Length.Alike b c) a i

namespace Length

theorem log_ell_pos : 0 < log ℓ := log_pos Bop.one_lt

theorem ell_rpow (C : ℝ) : (ℓ : ℝ) ^ (C / log ℓ) = exp C := by
  rw [rpow_def_of_pos (one_pos.trans Bop.one_lt), mul_div_cancel₀ _ log_ell_pos.ne']

def small (C : ℝ) (i : σ) : Cl := (ellPow (-(C / log ℓ)) i)⁻¹

theorem norm_small (C : ℝ) (i : σ) : ‖small C i‖ ≤ exp (-C * σ.N i) ∧ exp (-C * σ.N i) ≤ ℓ * ‖small C i‖ := by
  have : ‖small C i‖ = (ℓ : ℝ) ^ (⌊-(C / log ℓ) * σ.N i⌋ : ℝ) := by simp [small, ellPow]
  rw [this, ← ell_rpow, mul_comm (ℓ : ℝ), ← rpow_add_one (one_pos.trans Bop.one_lt).ne', mul_div_right_comm, neg_div]
  simp only [rpow_le_rpow_left_iff Bop.one_lt]
  exact ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩

theorem small_mem (h : 0 ≤ C) (i : σ) : small C i ∈ 𝕜.int :=
  mem_int'.2 ⟨inv_mem (ellPow_mem ..), (norm_small C i).1.trans (by simp; positivity)⟩

theorem norm_scalarOp_small (C : ℝ) : ‖scalarOp K (small C)‖ = (ℓ : ℝ) ^ (-(C / log ℓ)) := norm_scalarOp_ellPow_inv _

theorem norm_small_mul {x : Cl} {i : σ} (h : ‖x‖ ≤ exp ((M + C) * σ.N i)) : ‖small C i * x‖ ≤ exp (M * σ.N i) := by
  grw [norm_mul, h, (norm_small C i).1, ← exp_add]; exact le_of_eq (by ring_nf)

def shrunk (𝕜 : Coef) {m n : Type} [Fintype n] (b : Matrix m n Cl) (t : ℝ) : Submodule 𝕜.int (n → Cl) where
  carrier := {x | ∀ r, ‖(b *ᵥ x) r‖ ≤ exp t}
  zero_mem' := by simp [exp_nonneg]
  add_mem' h k r := by rw [mulVec_add]; exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (h r) (k r))
  smul_mem' c x h r := by rw [mulVec_smul]; exact (norm_mul c.1 _).trans_le ((mul_le_of_le_one_left (norm_nonneg _) c.2.2).trans (h r))

def lattice (𝕜 : Coef) (M : ℝ) (b : Tests α κ ι) (a i) := shrunk 𝕜 (b a i) (-M * σ.N i)

omit [Finite α] in
theorem isFull_lattice (h : Over 𝕜 b) (M a) : IsFull (lattice 𝕜 M b a) :=
  let ⟨C, h⟩ := h.bounded
  ⟨-M - C, h.mono fun i h x _ l r =>
    (Adic.norm_dotProduct_le (by positivity) (by positivity) (h a r) l).trans_eq (by rw [← exp_add]; ring_nf)⟩

omit [Finite α] in
theorem isSpace (h : Over 𝕜 b) : IsSpace ι := ⟨h.poly, h.nonempty⟩

theorem exists_square (h : Over 𝕜 b) : ∃ c : Tests α ι ι, (∀ a, OrdOver 𝕜 (c a)) ∧ Alike b c := by
  choose c o e using fun a => (isOrdLat_columns.2 (OrdOver.transpose (𝕜 := 𝕜) (a := b a)
    ⟨h.bounded.imp fun _ h => h.mono fun _ h => h a, h.mem.mono fun _ h => h a⟩)).exists_columns
  refine ⟨fun a i => (c a i)ᵀ, fun a => (o a).transpose, (eventually_all.2 e).mono fun i e a x t => ?_⟩
  have k {m : Type} (b : Matrix m (ι i) Cl) : (∀ r, ‖(b *ᵥ x) r‖ ≤ exp t) ↔ 𝕜.columns bᵀ ≤ shrunk 𝕜 (.of fun _ : Unit => x) t := by
    simp [columns_le, shrunk, mulVec, dotProduct, mul_comm]
  rw [k, k, transpose_transpose, e]

theorem cost_length_eq_log_mul_colength (s : IsSpace ι) (o : ∀ a, Ordinary (c a)) (h : Alike b c) :
    length Y M b = log ℓ * cost Y fun a i => ellPow (-(M / log ℓ)) i • c a i := by
  have k {c d : Tests α ι ι} (t) (h : (∀ a, Ordinary (c a)) ∧ Alike b c) (k : (∀ a, Ordinary (d a)) ∧ Alike b d) :
      (cost Y fun a i => ellPow t i • c a i) ≤ cost Y fun a i => ellPow t i • d a i := by
    classical
    obtain ⟨𝕜, m⟩ := (eventually_all.2 fun a => ((h.1 a).smul (.ellPow t)).eventually_over.and ((k.1 a).smul (.ellPow t)).eventually_over).exists
    refine cost_colength_le_colength_of_square Y s (.of_forall fun _ => .one) (fun a => (m a).1.ordinary) (fun a => (m a).2) fun a => ?_
    filter_upwards [h.2, k.2, (m a).1.coef] with i h k m x n l u
    have z : 0 < ‖ellPow t i‖ := by simp
    have e (c : Matrix (ι i) (ι i) Cl) (u) : ‖((ellPow t i • c) *ᵥ x) u‖ ≤ ‖(1 : Cl)‖ ↔ ‖(c *ᵥ x) u‖ ≤ exp (log (1 / ‖ellPow t i‖)) := by
      rw [exp_log (by positivity), le_div_iff₀' z]; simp [smul_mulVec]
    rw [one_mulVec] at l
    exact ⟨Entries.mulVec m (fun u => (n u).1) u, (e ..).2 ((h ..).1 ((k ..).2 fun r => (e ..).1 (l r).2) u)⟩
  have e := Classical.epsilon_spec (p := fun c : Tests α ι ι => (∀ a, Ordinary (c a)) ∧ Alike b c) ⟨c, o, h⟩
  rw [length, (k _ e ⟨o, h⟩).antisymm (k _ ⟨o, h⟩ e)]

theorem length_eq (h : Over 𝕜 b) : length Y M b = log ℓ * colength Y (lattice 𝕜 M b) := by
  classical
  obtain ⟨⟨c, o, same⟩, d, k, od, e⟩ := And.intro (exists_square h) (exists_colength Y (isFull_lattice h M))
  have s := isSpace h
  have m (a) := (o a).smul (.ellPow (-(M / log ℓ))) fun _ => ellPow_mem ..
  have z (i : σ) : 0 < ‖small M i‖ := by simp [small]
  have n (a i x u) : ‖((ellPow (-(M / log ℓ)) i • c a i) *ᵥ x) u‖ = ‖(c a i *ᵥ x) u‖ / ‖small M i‖ := by simp [smul_mulVec, small, mul_comm]
  rw [cost_length_eq_log_mul_colength Y s (fun a => (o a).ordinary) same, e]
  refine congrArg _ (le_antisymm ?_ (cost_colength_le_colength_of_square Y s (.of_forall fun _ => .one) od m fun a => ?_))
  · have m' (a) := (m a).smul (.const ℓ) fun _ => natCast_mem ..
    rw [← cost_colength_const_smul Y s (fun a => (m a).ordinary) (NeZero.ne (ℓ : Cl))]
    refine cost_colength_le_colength_of_square Y s (.of_forall fun _ => .one) (fun a => (m' a).ordinary) (fun a => (k a).ord) fun a => ?_
    filter_upwards [same, (k a).iff, (m' a).coef] with i same k m x int l u
    rw [one_mulVec, k x int] at l
    refine ⟨Entries.mulVec m (fun u => (int u).1) u, ?_⟩
    rw [smul_mulVec, Pi.smul_apply, norm_smul, n, norm_ell, norm_one, inv_mul_le_one₀ (one_pos.trans Bop.one_lt), div_le_iff₀ (z i)]
    exact ((same ..).1 l u).trans (norm_small M i).2
  · filter_upwards [same, (k a).iff] with i same k x int l
    rw [one_mulVec] at l
    exact (k x int).2 ((same ..).2 fun u => ((div_le_one (z i)).1 (by simpa only [n, norm_one] using (l u).2)).trans (norm_small M i).1)

theorem passing_eq [∀ i, DecidableEq (ι i)] {R : Chart ι} (one : ordMap K R (fun _ => 1) = 1) (off : ∀ a, On (↑R.sites)ᶜ (Y a))
    (o : ∀ a, OrdOver 𝕜 (c a)) (h : Alike b c) : passing 𝕜 Y b = rk (core (passes Y fun a => ordOp K R (c a))) := by
  have k (a) : ∀ᶠ i in σ.𝒰, ∃ d : Matrix (ι i) (ι i) 𝕜.field, c a i = d.map (algebraMap _ _) :=
    (o a).coef.mono fun i h => ⟨fun u v => ⟨_, h u v⟩, rfl⟩
  choose d e using fun a => Filter.skolem.1 (k a)
  have bd (a) : Adic.Bounded (d a) := (o a).bounded.congr (e a)
  have t : (adic K 𝕜).top R = ⊤ := by simp [adic_top, one]
  have := rk_solve (adic K 𝕜) (R := R) (Y := Y) Set.finite_univ (fun a _ => Adic.isCond_kills (bd a)) fun a _ => off a
  rw [t, show rk (⊤ : K.Sub Unit) = 1 by simp, one_mul] at this
  refine (portion_congr _ fun a _ x _ => forall_congr' fun C => eventually_congr ?_).trans (this.symm.trans (congrArg rk ?_))
  · filter_upwards [h, e a] with i h e
    refine (h ..).trans (forall_congr' fun r => ?_)
    erw [e, ← (algebraMap 𝕜.field Cl).map_mulVec]; rfl
  · ext x
    have m : x ∈ (adic K 𝕜).top R := by simp [t]
    simp [mem_solve _ Set.finite_univ, m, mem_ker_sup _ (bd _) (off _) m, core_passes, adic_op, ordMap_congr R (e _)]

theorem exists_operators (h : Over 𝕜 b) : ∃ c : α → Bop K, passing 𝕜 Y b = rk (core (passes Y c)) ∧
    (∀ M, length Y M b = log ℓ * len (ball (-(M / log ℓ))) (passes Y c)) ∧ ∀ C, AtMost b C → ∀ a, ‖c a‖ ≤ exp C := by
  classical
  obtain ⟨⟨c, o, same⟩, R, one, off, e⟩ := And.intro (exists_square h) ((isSpace h).cost_exists_chart_markedLength_eq Y)
  have k (a) := (o a).ordinary
  refine ⟨_, passing_eq Y one off o same, fun M => ?_, fun C l a => norm_ordOp_le R (exp_nonneg _) ?_⟩
  · rw [cost_length_eq_log_mul_colength Y (isSpace h) k same, e fun a => (k a).smul (.ellPow _), opLen_smul Y R k (.ellPow _) (norm_scalarOp_ellPow _)]
  · filter_upwards [same, l] with i same l u v
    rw [← exp_nat_mul, mul_comm]
    simpa using (same a (Pi.single v 1) _).1 (fun r => by simpa using l a r v) u

theorem colength_le_length (s : IsSpace ι') (h : Over 𝕜 b) (t : Tendsto (fun i => (card (ι' i) / card (ι i) : ℝ)) σ.𝒰 (𝓝 p)) (c : 0 ≤ C)
    {Θ : ∀ i, Matrix (ι i) (ι' i) Cl} (n : ∀ᶠ i in σ.𝒰, ∀ u v, Θ i u v ∈ 𝕜 ∧ ‖Θ i u v‖ ≤ exp (C * σ.N i))
    {Λ : α → ∀ i, Submodule 𝕜.int (ι' i → Cl)} (f : ∀ a, IsFull (Λ a))
    (l : ∀ᶠ i in σ.𝒰, ∀ a, ∀ x ∈ 𝕜.cube _ 1, Θ i *ᵥ x ∈ lattice 𝕜 (M + C) b a i → x ∈ Λ a i) :
    p * (log ℓ * colength Y Λ) ≤ length Y M b + 2 * C := by
  classical
  have pos := log_ell_pos
  have z (i : σ) : small C i ≠ 0 := by simp [small]
  have g (a) := isFull_comap (isFull_lattice h (M + C) a)
    (OrdOver.one.smul (c := fun i => (small C i)⁻¹) (by simp [small]) (by simp [small]))
  have x := colength_le Y s (isSpace h) t (θ := fun i => small C i • Θ i) (n.mono fun i n u v =>
    mem_int'.2 ⟨mul_mem (small_mem c i).1 (n u v).1, by simpa using norm_small_mul (M := 0) (by simpa using (n u v).2)⟩) f g
    fun a => l.mono fun i l x m k => l a x m (by simpa [smul_mulVec, z] using k)
  have y := colength_le_of_smul Y (isSpace h) (small_mem c) (norm_scalarOp_small C) (by positivity) g (isFull_lattice h (M + C))
    fun a i x m => by simpa [smul_mulVec, z]
  have w := colength_le_of_smul Y (isSpace h) (small_mem c) (norm_scalarOp_small C) (by positivity) (isFull_lattice h (M + C)) (isFull_lattice h M)
    fun a i x m r => by rw [mulVec_smul]; exact norm_small_mul ((m r).trans_eq (by ring_nf))
  grw [mul_left_comm, x, y, w, length_eq Y h]
  exact le_of_eq (by field_simp; ring)

theorem exists_fix {n : Type} [Fintype n] (s : Finset (n → Cl)) (h : ∀ v ∈ s, ∀ u, v u ∈ 𝕜) :
    ∃ q : Matrix n n Cl, Entries 𝕜.int q ∧ q.rank ≤ s.card ∧ ∀ v ∈ s, v ᵥ* q = v := by
  classical
  let f (v : s) (u : n) : 𝕜.field := ⟨_, h v v.2 u⟩
  obtain ⟨t, q, k, c, -, e⟩ := Adic.exists_pivots (.span 𝕜.field (.range f))
  refine ⟨(q.map (algebraMap _ Cl))ᵀ, fun u v => mem_int'.2 ⟨(q v u).2, k.norm_le v u⟩, ?_, fun v m => funext fun u => ?_⟩
  · rw [rank_transpose, ← e, Matrix.map_mul]
    refine (rank_mul_le_right ..).trans (le_trans ?_ (c.trans_le (by simpa [Set.finrank] using finrank_range_le_card (R := 𝕜.field) f)))
    rw [Adic.coords, diagonal_map (map_zero _), Matrix.rank_diagonal]; simp
  · rw [vecMul_transpose]
    exact ((algebraMap 𝕜.field Cl).map_mulVec q (f ⟨v, m⟩) u).symm.trans (by rw [k.fix _ (Submodule.subset_span ⟨_, rfl⟩)]; rfl)

end Length

end SteinbergRankThree.Coordinates.Many
