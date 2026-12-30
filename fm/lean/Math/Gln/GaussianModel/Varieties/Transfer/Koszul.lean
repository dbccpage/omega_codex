import Gln.GaussianModel.Varieties.Transfer.Symmetry
import Gln.GaussianModel.Varieties.MarkedSpace.DivisionBySection
import Gln.GaussianModel.Varieties.Jets.ChangeOfAxes
noncomputable section
namespace GaussianVarieties.Transfer
open Filter Topology GaussianCohomology GaussianFoundations.Laurent Blocks
open Fintype (card)
open scoped TensorProduct
attribute [local irreducible] Problem.sol Germs.dim Germs.defect
variable {S : Blocks} {F R J α : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [Fintype J] [Fintype α] [DecidableEq α]
  {m : J → S.Mark} {m' : ℕ → J → S.Mark} {a : S.ι → ℝ} {u : S.ι → ℕ} {b : ℕ} {s t : ℝ}

abbrev Face (S : Blocks) := Finset (Fin (S.width + 1))

def outside (T : Face S) (j : Fin (S.width + 1)) : ℕ := if j ∈ Tᶜ then 1 else 0

def cycleMarks (α : Type) (m : J → S.Mark) : Face S × (J ⊕ Option S.ι × α) → S.Mark
  | (T, .inl j) => (m j).shift (S.exponents (outside T))
  | (T, .inr (some k, _)) => .divisor (S.exponents (outside T)) k
  | (_, .inr (none, _)) => .zero

def cycleCoefs {F : Type} [Ring F] (f : J → α → F) : Face S × (J ⊕ Option S.ι × α) → Face S × α → F
  | (T, .inl j), p => if p.1 = T then f j p.2 else 0
  | (T, .inr (some _, a)), p => if p = (T, a) then 1 else 0
  | (T, .inr (none, a)), p => if p.2 = a then (RamanujanBound.Koszul.coef 1 T p.1 : ℤ) else 0

theorem map_cycleCoefs {F F' H : Type} [Ring F] [Ring F'] [FunLike H F F'] [RingHomClass H F F'] (φ : H) (f : J → α → F) (j) (p : Face S × α) :
    φ (cycleCoefs f j p) = cycleCoefs (φ <| f · ·) j p := by
  rcases j with ⟨_, _ | ⟨_ | _, _⟩⟩ <;> simp [cycleCoefs, apply_ite φ]

set_option maxHeartbeats 400000 in
theorem homology_eq (d : S.Divides b) (pos : ∀ k, 0 < u k) {g} (l : ∀ k, b * u k ≤ (g k : ℤ)) (m : J → S.Mark) (f : J → α → R) :
    Problem.homology (.range fun j => (m j, f j)) u g = 2 * rdim R (Problem.sol (.range fun j => (cycleMarks α m j, cycleCoefs f j)) u fun k => g k + (S.width + 1 : ℕ) * u k) -
      ∑ T : Face S, rdim R (Problem.sol (.range fun j => (m j, f j)) u fun k => g k + T.card * u k) := by
  set W : Problem S R α := .range fun j => (m j, f j)
  let μ (T : Face S) : R ⊗[Qbar] S.Ring := 1 ⊗ₜ S.toric u (outside T)
  let i : (Face S → α → R ⊗[Qbar] S.Ring) →ₗ[R] Face S × α → R ⊗[Qbar] S.Ring := ⟨⟨fun c p => c p.1 p.2 * μ p.1, fun _ _ => funext fun _ => add_mul ..⟩,
    fun _ _ => funext fun p => (LinearMap.mulRight R (μ p.1)).map_smul ..⟩
  have hi (c p) : i c p = c p.1 p.2 * μ p.1 := rfl
  have inj : Function.Injective i := (injective_iff_map_eq_zero i).2 fun c z => funext₂ fun T a => eq_zero_of_toric congr($z (T, a))
  suffices Problem.sol (.range fun j => (cycleMarks α m j, cycleCoefs f j)) u (fun k => g k + (S.width + 1 : ℕ) * u k) = (W.chains u g ⊓ (Problem.koszul S R α u).ker).map i by
    rw [this, ← realModuleDim_congr (Submodule.equivMapOfInjective i inj _), ← Problem.realDim_chains, Problem.homology]
    linarith [realModuleDim_inf_ker_add_map (Problem.koszul S R α u) (W.chains u g)]
  have dvd (T : Face S) (v : R ⊗[Qbar] S.Ring) := d.iff (v := v) (ν := outside T) (g := fun k => g k + T.card * u k) (h := fun k => g k + (S.width + 1 : ℕ) * u k) pos
    (fun k => (l k).trans (le_add_of_nonneg_right (by positivity))) fun k => by
      rw [add_assoc, ← add_mul, ← Nat.cast_add]; simp only [outside, ← Finset.card_eq_sum_ite (Finset.subset_univ _), Finset.card_add_card_compl, Fintype.card_fin]
  have e₁ (c T j) : ∑ p, i c p * cycleCoefs f (T, .inl j) p ⊗ₜ 1 = (∑ a, c T a * f j a ⊗ₜ 1) * μ T := by
    simp [hi, μ, cycleCoefs, Fintype.sum_prod_type_right, TensorProduct.ite_tmul, Finset.sum_mul, mul_assoc]
  have e₂ (y : _ → R ⊗[Qbar] S.Ring) (T k a) : ∑ p, y p * cycleCoefs (S := S) f (T, .inr (some k, a)) p ⊗ₜ 1 = y (T, a) := by
    simp [cycleCoefs, TensorProduct.ite_tmul, ← Algebra.TensorProduct.one_def]
  have e₃ (c T a) : ∑ p, i c p * cycleCoefs f (T, .inr (none, a)) p ⊗ₜ 1 = Problem.koszul S R α u c T a * μ T := by
    simp only [hi, cycleCoefs, Fintype.sum_prod_type, TensorProduct.ite_tmul, mul_ite, mul_zero, Fintype.sum_ite_eq', Problem.koszul_apply, Finset.sum_mul, mul_assoc, μ,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    refine Finset.sum_congr rfl fun U _ => congrArg _ ?_
    rw [← zsmul_one, TensorProduct.smul_tmul, RamanujanBound.Koszul.coef, RamanujanBound.Koszul.coef, Finset.sum_smul, map_sum, Finset.sum_mul]
    refine congrArg _ (Finset.sum_congr rfl fun j m => ?_)
    split_ifs with e
    · rw [show outside U = Pi.single j 1 + outside T by ext k; by_cases h : k = j <;> simp [outside, ← e, h, m], toric_add]
      simp [toric, Pi.single_apply, mul_assoc]
    · simp
  have zero (v : R ⊗[Qbar] S.Ring) : v ∈ ((((Mark.zero : S.Mark).ideal u).map S.reduce).restrictScalars Qbar).baseChange R ↔ v = 0 := by simp [Mark.map_zero pos]
  clear_value i
  refine le_antisymm (fun y h => ?_) (Submodule.map_le_iff_le_comap.2 fun c ⟨h, z⟩ => ?_)
  · rw [Problem.mem_sol, Set.forall_mem_range] at h
    choose c mem e using fun T a => (dvd T _).1 ⟨h.1 (T, a), fun k => e₂ y T k a ▸ h.2 (T, .inr (k, a))⟩
    obtain rfl : i c = y := funext fun p => (hi ..).trans (e ..)
    exact ⟨c, ⟨fun T _ => Problem.mem_sol.2 ⟨mem T, Set.forall_mem_range.2 fun j => mul_toric_mem.1 (e₁ c T j ▸ h.2 (T, .inl j))⟩,
      funext₂ fun T a => eq_zero_of_toric ((e₃ c T a).symm.trans ((zero _).1 (h.2 (T, .inr (none, a)))))⟩, rfl⟩
  replace h (T) := Problem.mem_sol.1 (h T trivial)
  have k (T a) := (dvd T _).2 ⟨_, (h T).1 a, (hi c (T, a)).symm⟩
  refine Problem.mem_sol.2 ⟨fun p => (k p.1 p.2).1, Set.forall_mem_range.2 ?_⟩
  rintro ⟨T, j | ⟨_ | j, a⟩⟩ <;> dsimp only
  · have := (h T).2 (m j, f j) ⟨j, rfl⟩
    dsimp only at this
    rw [e₁]; generalize ∑ a, c T a * f j a ⊗ₜ 1 = v at this
    exact (mul_toric_mem (v := v) (m := m j)).2 this
  · rw [e₃, LinearMap.mem_ker.1 z]; simp
  · rw [e₂]; exact (k T a).2 j

variable (γ : Germs F R) {g : ℕ → S.ι → ℤ}

def Degrees (g : ℕ → S.ι → ℤ) (a : S.ι → ℝ) : Prop := ∀ k, if S.moving k then Tendsto (fun i => (g i k / γ.n i : ℝ)) γ.filter (𝓝 (a k)) else ∀ i, g i k = ⌈a k⌉

theorem degrees_ceil (a : S.ι → ℝ) : Degrees γ (fun i k => ⌈a k * S.units (γ.n i) k⌉) a := fun k => by
  split_ifs with h
  · simpa [Blocks.units, h] using ((course (J := Empty) nofun a γ (.id _) one_pos).moving k h).2.1
  · simp [Blocks.units, h]

variable {γ}

theorem Degrees.add (h : Degrees γ g a) (c : ℕ) : Degrees γ (fun i k => g i k + c * (S.units (γ.n i) k : ℕ)) (a · + c) := fun k => by
  specialize h k
  split_ifs at * with e
  · exact (h.add_const _).congr fun i => by simp [Blocks.units, e, add_div, (γ.pos i).ne']
  · simp [Blocks.units, e, h]

theorem near_self (m : S.Mark) {η} (pos : 0 < η) : m.Near η m := fun k => List.forall₂_same.2 fun _ _ => ⟨rfl, .rfl, by split_ifs <;> simp [pos.le]⟩

theorem Degrees.tendsto_sol (h : Degrees γ g a) (pos : ∀ k, 0 < a k) (near : ∀ j, ∀ η > 0, ∀ᶠ i in γ.filter, (m j).Near η (m' i j)) {f : J → α → F} {x : J → α → ℕ → R}
    (e : ∀ j p, ultraMk Qbar R γ.filter (x j p) = γ.emb (f j p)) :
    Tendsto (fun i => rdim R (Problem.sol (.range fun j => (m' i j, (x j · i))) (S.units (γ.n i)) (g i)) / S.vol (S.units (γ.n i))) γ.filter
      (𝓝 (γ.dim (.range fun j => (m j, f j)) a)) := (γ.tendsto_dim m f x e a).congr_dist <| Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε => by
  obtain ⟨η, hη, k⟩ := Problem.exists_near R α m (fun k _ => pos k) hε
  filter_upwards [γ.tendsto.eventually k, eventually_all.2 (near · η hη),
    eventually_all.2 fun k : Moving S => ((ite_eq_left k.2).mp (h k)).eventually (eventually_abs_sub_lt _ hη)] with i k near deg
  have p : (0 : ℝ) < γ.n i := mod_cast γ.pos i
  rw [mem_closedBall_zero_iff, Real.norm_of_nonneg dist_nonneg, dist_comm, Real.dist_eq, ← sub_div, abs_div, abs_of_pos (γ.vol_pos S i), div_le_iff₀ (γ.vol_pos S i)]
  refine k _ _ _ near fun k => ?_
  split_ifs with e
  · simpa [div_sub' p.ne', abs_div, div_le_iff₀ p, mul_comm] using (deg ⟨k, e⟩).le
  · exact (ite_eq_right e).mp (h k) i

variable (γ m a) in
def expected (f : J → α → F) : ℝ := 2 * γ.dim (.range fun j => (cycleMarks α m j, cycleCoefs f j)) (a · + (S.width + 1 : ℕ)) - ∑ T : Face S, γ.dim (.range fun j => (m j, f j)) (a · + T.card)

theorem Degrees.tendsto_homology (h : Degrees γ g a) (d : S.Divides b) (big : ∀ k, b < a k) (near : ∀ j, ∀ η > 0, ∀ᶠ i in γ.filter, (m j).Near η (m' i j)) (f : J → α → F) :
    Tendsto (fun i => Problem.homology (.range fun j => (m' i j, fun p => γ.lift (f j p) i)) (S.units (γ.n i)) (g i) / S.vol (S.units (γ.n i))) γ.filter (𝓝 (expected m a γ f)) := by
  have pos (c : ℕ) (k) : 0 < a k + c := by linarith [big k, b.cast_nonneg (α := ℝ), c.cast_nonneg (α := ℝ)]
  refine ((((h.add _).tendsto_sol (pos _) (m' := (cycleMarks α <| m' ·)) ?_ (x := cycleCoefs (γ.lift <| f · ·)) fun _ _ => by simp [map_cycleCoefs]).const_mul 2).sub
    (tendsto_finsetSum _ fun T _ => (h.add _).tendsto_sol (pos _) near fun _ _ => γ.mk_lift _)).congr' ?_
  · rintro ⟨_, j | ⟨_ | _, _⟩⟩ η p
    · exact (near j η p).mono fun i h k => .cons ⟨rfl, .rfl, by split_ifs <;> simp [p.le]⟩ (h k)
    all_goals exact .of_forall fun _ => near_self _ p
  have (k : S.ι) : ∀ᶠ i in γ.filter, b * (S.units (γ.n i) k : ℕ) ≤ g i k := by
    specialize h k
    unfold Blocks.units; split_ifs at *
    · exact (h.eventually_const_le (big k)).mono fun i l => by exact_mod_cast (le_div_iff₀ (Nat.cast_pos.2 (γ.pos i))).1 l
    · simpa [h] using (Int.lt_ceil.2 (big k)).le
  filter_upwards [eventually_all.2 this] with i l
  rw [homology_eq d (S.units_pos (γ.pos i)) l, sub_div, Finset.sum_div, mul_div_assoc]
  rw [show cycleCoefs (S := S) (fun j p => γ.lift (f j p) i) = fun j p => cycleCoefs (γ.lift <| f · ·) j p i from
    (funext₂ (map_cycleCoefs (Pi.evalRingHom (fun _ => R) i) (γ.lift <| f · ·))).symm]

theorem defect_eq (d : S.Divides b) (big : ∀ k, b < a k) (f : J → α → F) : γ.defect (.range fun j => (m j, f j)) a = expected m a γ f :=
  tendsto_nhds_unique (γ.tendsto_defect m f _ (fun _ _ => γ.mk_lift _) a) ((degrees_ceil γ a).tendsto_homology d big (fun _ _ p => .of_forall fun _ => near_self _ p) f)

theorem move_move (m : S.Mark) (σ τ) : (m.move σ s).move τ t = m.move (τ.comp σ) (t * s) := funext fun k => by
  by_cases h : S.moving k <;> simp [Mark.move, h, Set.image_image, MvPolynomial.map_map, mul_assoc]

theorem near_move (m : S.Mark) {l : Filter ℕ} {τ : ℕ → ℝ} (h : Tendsto τ l (𝓝 t)) (pos : 0 < t) (η) (hη : 0 < η) : ∀ᶠ i in l, (m.move (.id _) t).Near η (m.move (.id _) (τ i)) :=
  eventually_all.2 fun k => by
    filter_upwards [h.eventually_const_lt pos, (m k).finite_toSet.eventually_all.2 fun p _ => (h.mul_const p.2).eventually (eventually_abs_sub_lt _ hη)] with i p h
    unfold Mark.move; split_ifs
    · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      exact fun x m => ⟨rfl, by simp [p, pos], (abs_sub_comm ..).trans_le (h x m).le⟩
    · simp

theorem sol_rescale {n v : ℕ} (pos : 0 < v) (f : J → α → R) :
    Problem.sol (.range fun j => ((m j).move (.id _) (n / v), f j)) (S.units v) = Problem.sol (.range fun j => (m j, f j)) (S.units n) := by
  have (m : S.Mark) : (m.move (.id _) (n / v)).ideal (S.units v) = m.ideal (S.units n) := iSup_congr fun k => congrArg _ <| Ideal.ext fun _ => by
    by_cases h : S.moving k <;> simp [Factor.Mark.mem_ideal, Mark.move, Blocks.units, h, Factor.Mark.product, Function.comp_def, MvPolynomial.map_id, mul_right_comm _ _ (v : ℝ), pos.ne', mul_comm (n : ℝ)]
  ext; simp only [Problem.mem_sol, Set.forall_mem_range, this]

def solutionGradedModule (W : Problem S R α) (u : S.ι → ℕ) : Jets.GradedSubspaceAction (fun g => (S.sections g : Set S.Ring)) R (α → R ⊗[Qbar] S.Ring) where
  deg := W.sol u
  act := ⟨⟨⟨fun y => (LinearMap.mulRight R ((1 : R) ⊗ₜ[Qbar] y)).compLeft α, LinearMap.ext fun _ => funext fun _ => mul_one _⟩,
    fun x y => LinearMap.ext fun _ => funext fun _ => by simp [mul_assoc, mul_comm x]⟩, LinearMap.ext fun _ => funext (by simp),
    fun _ _ => LinearMap.ext fun _ => funext (by simp [TensorProduct.tmul_add, mul_add])⟩
  act_mem {_ _ y s} h k := by
    rw [Problem.mem_sol] at k ⊢
    refine ⟨fun a => mul_mem_values 1 (k.1 a) h fun _ => rfl, fun c m => Marked.mem_baseChange.2 fun l => ?_⟩
    simpa [← Marked.slice_mul, Finset.sum_mul, mul_assoc] using Ideal.mul_mem_right y _ (Marked.mem_baseChange.1 (k.2 c m) l)
  finite _ := FinDim.ne_top

theorem defect_eq_homology {W W' : Problem S R α} {v} (e : W'.sol v = W.sol u) (g) :
    (solutionGradedModule W u).defect (fun j => S.reduce (S.axes Qbar v j)) (fun _ k => v k) g = W'.homology v g := by
  have a : Jets.strand (solutionGradedModule W u).deg (fun (_ : Fin (S.width + 1)) k => v k) g = W'.chains v g := by rw [Problem.chains, e]; simp [solutionGradedModule, Jets.strand]; rfl
  have b : (Jets.kos fun j => (solutionGradedModule W u).act (S.reduce (S.axes Qbar v j))) = Problem.koszul S R α v := LinearMap.ext fun c => funext₂ fun U a => by
    simp only [Jets.kos_apply, Problem.koszul_apply, RamanujanBound.Koszul.coef, map_sum, TensorProduct.tmul_sum, Finset.mul_sum]
    rw [Finset.sum_comm]; simp [solutionGradedModule, apply_ite S.reduce, TensorProduct.tmul_ite, -zsmul_eq_mul]
  rw [Jets.GradedSubspaceAction.defect, a, b]; rfl

theorem homology_le {n v c : ℕ} (pos : 0 < v) (hc : 0 < c) (l : v ≤ c * n) (f : J → α → R) (g) :
    Problem.homology (.range fun j => ((m j).move (.id _) (n / v), f j)) (S.units v) g ≤ Jets.loss (Fin (S.width + 1)) c * (2 ^ card (Fin (S.width + 1)) *
      ∑ x : Face S × Fin (card (Fin (S.width + 1)) * c + 1),
        Problem.homology (.range fun j => (m j, f j)) (S.units n) fun k => g k + x.1.card * (S.units v k : ℕ) + x.2 * (S.units n k : ℕ)) := by
  have mem (u : S.ι → ℕ) (j) : (solutionGradedModule (.range fun j => (m j, f j)) (S.units n)).Raises (u ·) (S.reduce (S.axes Qbar u j)) := Jets.GradedSubspaceAction.raises _ ⟨_, S.axes_mem Qbar u j, rfl⟩
  obtain ⟨w, e⟩ := exists_add_of_le (show S.units v ≤ c • S.units n from fun k => by by_cases h : S.moving k <;> simpa [Blocks.units, h])
  rw [← defect_eq_homology (sol_rescale pos f)]
  refine Jets.GradedSubspaceAction.defect_le _ (mem (S.units n)) (mem (S.units v)) (fun j => ⟨j, S.reduce (S.axes Qbar w j), ?_, ?_⟩) fun T q h => ?_
  · convert mem w j using 1
    exact funext fun k => sub_eq_of_eq_add' (congrArg (Nat.cast (R := ℤ)) congr($e k))
  · have (k : S.ι) : S.units n k * c = S.units v k + w k := (mul_comm ..).trans congr($e k)
    simp [axes, ← Finset.prod_pow, ← pow_mul, this, pow_add, Finset.prod_mul_distrib]
  rw [defect_eq_homology rfl]
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => Problem.homology_nonneg) (Finset.mem_univ (T, ⟨q, Nat.lt_succ_of_le h⟩)))
  congr 1; ext; simp

variable (γ) in
abbrev rescale (pos : 0 < s) : Germs F R := { γ with
  n i := ⌈s * γ.n i⌉₊
  pos i := by have := γ.pos i; positivity
  tendsto := tendsto_nat_ceil_atTop.comp ((tendsto_n γ).const_mul_atTop pos) }

theorem Degrees.rescale {pos : 0 < s} (h : Degrees (rescale γ pos) g a) : Degrees γ g (S.units s * a) := fun k => by
  specialize h k
  rw [Pi.mul_apply, Blocks.units]; split_ifs at *
  · exact ((Tendsto.comp (Rate.ceil pos.le) (tendsto_n γ)).mul h).congr fun i => div_mul_div_cancel₀' (Nat.cast_ne_zero.2 ((Transfer.rescale γ pos).pos i).ne') ..
  · simpa

theorem dim_rescale {σ : Qbar ≃+* Qbar} {φ : F →ₒ[Qbar] F} (h : γ.IsSymmetry σ t φ) (pos : ∀ k, 0 < a k) (f : J → α → F) :
    γ.dim (.range fun j => ((m j).move σ 1, (φ <| f j ·))) a = (rescale γ (inv_pos.2 h.pos)).dim (.range fun j => (m j, f j)) a := by
  have p := inv_pos.2 h.pos
  have r := Tendsto.comp (Rate.ceil p.le) (tendsto_n γ)
  have x := (degrees_ceil (rescale γ p) a).rescale.tendsto_sol (fun k => mul_pos (S.units_pos p k) (pos k)) (fun j => near_move (m j) r p) fun j p => γ.mk_lift (f j p)
  have c : Continuous fun s : ℝ => S.vol (S.units s) := continuous_finsetProd _ fun k _ => (continuous_id.if_const _ continuous_const).pow _
  refine Eq.trans ?_ (tendsto_nhds_unique ((((c.tendsto _).comp (r.inv₀ p.ne')).mul x).congr fun i => ?_) ((rescale γ p).tendsto_dim m f _ (fun _ _ => γ.mk_lift _) a))
  · rw [inv_inv, ← h.dim_move _ (S.units t⁻¹ * a) fun k => mul_pos (S.units_pos p k) (pos k), Problem.move, ← Set.range_comp]
    congr 1
    · simp [Function.comp_def, move_move, h.pos.ne']
    · ext k; simp only [Pi.mul_apply, Blocks.units]; split_ifs <;> simp [h.pos.ne']
  simp only [Function.comp, Germs.scaled]
  rw [sol_rescale (γ.pos i), mul_div_left_comm, div_eq_mul_inv (Problem.size ..)]
  refine congrArg _ (eq_inv_of_mul_eq_one_left ?_)
  rw [div_mul_eq_mul_div, ← vol_units_mul, inv_div, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 ((rescale γ p).pos i).ne'), div_self (γ.vol_pos ..).ne']

variable (γ) in
theorem _root_.GaussianVarieties.Germs.defect_move {t₀ : ℝ} (_ : 0 < t₀) (t₁ : ℝ) (a₀ : S.ι → ℝ) : ∀ᶠ a in atTop, ∀ σ t φ, γ.IsSymmetry σ t φ → t ∈ Set.Icc t₀ t₁ →
    ∃ (grid : Finset (S.ι → ℝ)) (C : ℝ), (∀ b ∈ grid, a₀ ≤ b) ∧
      ∀ (α : Type) [Fintype α] (W : Problem S F α), γ.defect (W.move σ t φ) a ≤ C * ∑ b ∈ grid, γ.defect W b := by
  classical
  obtain ⟨b, d⟩ := S.eventually_divides.exists
  filter_upwards [eventually_ge_atTop fun _ => (b + 1 : ℝ), eventually_ge_atTop a₀, eventually_ge_atTop fun k => t₁ * max (a₀ k) (b + 1)] with a l₁ l₂ l₃ σ t φ h ht
  have big (k) := (lt_add_one _).trans_le (l₁ k)
  have pos (c : ℕ) (k) : 0 < a k + c := by linarith [big k, b.cast_nonneg (α := ℝ), c.cast_nonneg (α := ℝ)]
  have p := inv_pos.2 h.pos
  let G (x : Face S × Fin (card (Fin (S.width + 1)) * ⌈t⁻¹⌉₊ + 1)) (k) := S.units t⁻¹ k * (a k + x.1.card) + x.2
  have high (x k) : max (a₀ k) (b + 1) ≤ G x k := by
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    unfold Blocks.units; split_ifs
    · rw [le_inv_mul_iff₀ h.pos]; grw [ht.2]; exact (l₃ k).trans (by simp)
    · exact (max_le (l₂ k) (l₁ k)).trans (by simp)
  obtain ⟨C, hC, key⟩ : ∃ C ≥ 0, ∀ {α : Type} [Fintype α] {W : Problem S F α}, W.Finite → γ.defect (W.move σ t φ) a ≤ C * ∑ x, γ.defect W (G x) := by
    have v := S.vol_pos (S.units_pos p)
    have := Jets.loss_pos (σ := Fin (S.width + 1)) ⌈t⁻¹⌉₊
    refine ⟨Jets.loss (Fin (S.width + 1)) ⌈t⁻¹⌉₊ * 2 ^ card (Fin (S.width + 1)) / S.vol (S.units t⁻¹), by positivity, fun {α _ W} fin => ?_⟩
    obtain ⟨n, m, f, rfl⟩ := exists_range fin
    have r := (Tendsto.comp (Rate.ceil p.le) (tendsto_n γ)).inv₀ p.ne'
    simp only [inv_inv, Function.comp, inv_div] at r
    have deg := degrees_ceil (rescale γ p) a
    have lt (x k) := ((lt_add_one _).trans_le le_sup_right).trans_le (high x k)
    rw [Problem.move, ← Set.range_comp]
    simp only [Function.comp_def, Prod.map_apply, defect_eq d big, defect_eq d (lt _)]
    refine le_trans (le_of_eq ?_) (le_of_tendsto_of_tendsto' (deg.tendsto_homology d big (fun j => near_move (m j) r h.pos) f) ((tendsto_finsetSum _ fun x _ =>
      ((deg.add x.1.card).rescale.add x.2).tendsto_homology d (lt x) (fun j _ p => .of_forall fun _ => near_self (m j) p) f).const_mul _) fun i => ?_)
    · simp only [expected, ← dim_rescale h (pos _), move_move, RingHom.comp_id, one_mul, map_cycleCoefs]
      congr! 6 with ⟨_, _ | ⟨_ | k', _⟩⟩ <;> funext k
      · by_cases e : S.moving k <;> simp [cycleMarks, Mark.move, Mark.shift, e, MvPolynomial.map_id]
      · simp [cycleMarks, Mark.move, Mark.zero]
      · obtain rfl | e := eq_or_ne k k' <;> simp [cycleMarks, Mark.move, Mark.zero, Mark.divisor, *]
    simp only [← Finset.sum_div]
    rw [div_mul_div_comm, mul_assoc]
    refine div_le_div₀ (mul_nonneg this.le (mul_nonneg (by simp) (Finset.sum_nonneg fun _ _ => Problem.homology_nonneg)))
      (homology_le ((rescale γ p).pos i) (Nat.ceil_pos.2 p) (Nat.ceil_le.2 (by push_cast; gcongr; exact Nat.le_ceil _)) ..) (mul_pos v (γ.vol_pos ..)) ?_
    rw [← vol_units_mul]
    refine Finset.prod_le_prod₀ (fun k _ => ?_) fun k _ => ?_ <;> unfold Blocks.units <;> split_ifs <;> first | positivity | rfl | (gcongr; exact Nat.le_ceil _)
  refine ⟨.image G .univ, C * card (Face S × Fin (card (Fin (S.width + 1)) * ⌈t⁻¹⌉₊ + 1)), Finset.forall_mem_image.2 fun x _ k => le_sup_left.trans (high x k), fun α _ W => ?_⟩
  refine (le_of_tendsto_of_tendsto' (γ.tendsto_defect_of_subset (fun s => Set.image_mono (W.part_subset s)) (Set.forall_mem_image.2 fun w m => ?_) _)
    ((tendsto_finsetSum _ fun x _ => γ.tendsto_defect_part W (G x)).const_mul C) fun s => key (W.part_finite s)).trans ?_
  · exact (Problem.eventually_subset_part (Set.finite_singleton w) (by simpa)).mono fun _ h => ⟨w, h rfl, rfl⟩
  rw [mul_assoc, ← nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _ fun x m => Finset.single_le_sum (f := γ.defect W) (fun _ _ => γ.defect_nonneg) (Finset.mem_image_of_mem G m)) hC

omit [DecidableEq α] in
theorem _root_.GaussianVarieties.Germs.IsSymmetry.isCycle {σ φ} (h : γ.IsSymmetry σ t φ) {W : Problem S F α} (c : γ.IsCycle W) : γ.IsCycle (W.move σ t φ) := by
  obtain ⟨a₀, z⟩ := eventually_atTop.1 c
  filter_upwards [γ.defect_move h.pos t a₀] with a k
  obtain ⟨grid, C, l, k⟩ := k σ t φ h (by simp)
  exact ((k α W).trans (by rw [Finset.sum_eq_zero fun b m => z b (l b m), mul_zero])).antisymm γ.defect_nonneg

end GaussianVarieties.Transfer
