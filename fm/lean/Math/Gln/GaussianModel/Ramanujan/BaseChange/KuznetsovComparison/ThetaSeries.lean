import Gln.GaussianModel.Ramanujan.BaseChange.KuznetsovComparison.ChangeOfAlgebra
import Gln.GaussianModel.Ramanujan.BaseChange.KuznetsovComparison.Unfolding
import Gln.GaussianModel.Ramanujan.BaseChange.QuadraticField.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Compare
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Filter Topology
open scoped ENNReal
variable {n : ℕ} {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] {u v : Place E} {a c : E} (M : Model c v L)
  {Φ : Matrix (Fin n) (Fin n) (Adele E) → ℂ}

def turn (g : GA n L) (X : Matrix (Fin n) (Fin n) (Adele E)) := move (g.1.map M.equiv) X

def theta (Φ : Matrix (Fin n) (Fin n) (Adele E) → ℂ) (g : GA n L) : ℂ := ∑' X : Matrix (Fin n) (Fin n) E, Φ (turn M g (X.map (algebraMap E _)))

theorem turn_mul (g h : GA n L) (X) : turn M (g * h) X = turn M h (turn M g X) := by
  simp only [turn, ← move_mul]; exact congrArg (move · X) (Matrix.map_mul (f := M.equiv.toRingHom))

@[simp] theorem turn_one (X) : turn M (1 : GA n L) X = X := by rw [turn, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), move_one]

@[simp] theorem turn_inv (g : GA n L) (X) : turn M g⁻¹ (turn M g X) = X := by rw [← turn_mul, mul_inv_cancel, turn_one]

@[fun_prop] theorem continuous_re : Continuous fun x => (M.equiv x).re := M.homeomorph.continuous.snd

@[fun_prop] theorem continuous_im : Continuous fun x => (M.equiv x).im :=
  (M.homeomorph.continuous.fst.sub (continuous_re M)).congr fun _ => add_sub_cancel_left ..

@[fun_prop] theorem continuous_turn {α : Type} [TopologicalSpace α] {g : α → GA n L} {X} (s : Continuous g) (t : Continuous X) :
    Continuous fun x => turn M (g x) (X x) :=
  have k := (Units.continuous_val.comp s).matrix_elem
  continuous_move (fun i j => (continuous_re M).comp (k i j)) (fun i j => (continuous_im M).comp (k i j)) t

theorem finite_terms (k : HasCompactSupport Φ) {K : Set (GA n L)} (k' : IsCompact K) :
    {X : Matrix (Fin n) (Fin n) E | ∃ g ∈ K, Φ (turn M g (X.map (algebraMap E _))) ≠ 0}.Finite :=
  (finite_matrices ((k'.prod k).image (continuous_turn M continuous_fst.inv continuous_snd))).subset
    fun _ ⟨g, m, h⟩ => ⟨(g, _), ⟨m, subset_closure h⟩, turn_inv ..⟩

theorem summable_terms (k : HasCompactSupport Φ) (g : GA n L) : Summable fun X : Matrix (Fin n) (Fin n) E => Φ (turn M g (X.map (algebraMap E _))) :=
  summable_of_hasFiniteSupport ((finite_terms M k isCompact_singleton).subset fun _ h => ⟨g, rfl, h⟩)

theorem continuous_theta (k : HasCompactSupport Φ) (s : ∀ X, Continuous fun g => Φ (turn M g X)) : Continuous (theta M Φ) :=
  continuous_iff_continuousAt.2 fun g => by
    obtain ⟨K, k', m⟩ := exists_compact_mem_nhds g
    refine (continuous_finsetSum (finite_terms M k k').toFinset fun X _ => s (X.map (algebraMap E _))).continuousAt.congr ?_
    filter_upwards [m] with g m
    exact (tsum_eq_sum fun X => not_imp_comm.1 fun h => (finite_terms M k k').mem_toFinset.2 ⟨g, m, h⟩).symm

theorem exists_rational : ∃ q : L ≃ Quad c, ∀ x, M.equiv (algebraMap L _ x) = quadMap (algebraMap E (Adele E)) rfl (q x) := by
  have inj : Function.Injective (quadMap (c := c) (algebraMap E (Adele E)) rfl) := fun x y e =>
    QuadraticAlgebra.ext (AdeleRing.algebraMap_injective (𝓞 E) E congr(($e).re)) (AdeleRing.algebraMap_injective (𝓞 E) E congr(($e).im))
  choose s t e using fun x => (M.rational _).1 ⟨x, rfl⟩
  simp only [← quadMap_pair (c := c) (algebraMap E (Adele E)) rfl] at e
  refine ⟨.ofBijective (fun x => pair c (s x) (t x)) ⟨fun x y h => ?_, fun z => ?_⟩, e⟩
  · exact AdeleRing.algebraMap_injective (𝓞 L) L (M.equiv.injective ((e x).trans ((congrArg _ h).trans (e y).symm)))
  · obtain ⟨x, h⟩ := (M.rational _).2 ⟨first z, z.re, M.equiv.apply_symm_apply _⟩
    exact ⟨x, inj (by rw [← e, h, M.equiv.apply_symm_apply, ← quadMap_pair _ rfl, pair_first])⟩

theorem theta_left (γ) (g : GA n L) : theta M Φ (global γ * g) = theta M Φ g := by
  obtain ⟨q, e⟩ := exists_rational M
  have key (γ : GL (Fin n) L) (X : Matrix (Fin n) (Fin n) E) : turn M (global γ) (X.map (algebraMap E _)) = (move (γ.1.map q) X).map (algebraMap E _) := by
    rw [map_move _ rfl]; exact congrArg (move · _) (Matrix.ext fun i j => e _)
  have inv (γ : GL (Fin n) L) (X) : move (γ⁻¹.1.map q) (move (γ.1.map q) X) = X :=
    Matrix.map_injective (AdeleRing.algebraMap_injective (𝓞 E) E) (by dsimp only; rw [← key, ← key, map_inv, turn_inv])
  simp only [theta, turn_mul, key]
  exact Equiv.tsum_eq ⟨_, _, inv γ, inv γ⁻¹⟩ fun X => Φ (turn M g (X.map (algebraMap E _)))

theorem whittaker_theta {b : L} (tr : ∀ x, adeleClassCharacter b x = adeleClassCharacter a (first (M.equiv x) + (M.equiv x).re)) : ∃ z : ℂ, z ≠ 0 ∧
    ∀ Φ : Matrix (Fin n) (Fin n) (Adele E) → ℂ, HasCompactSupport Φ → (∀ X, Continuous fun g => Φ (turn M g X)) →
    (∀ X, Φ X ≠ 0 → Cell (algebraMap E _ c) (X.map (ev u))) → whittaker b (theta M Φ) 1 = z * ∑' t, total a c Φ t := by
  let j (y : Above n → Adele L) : Twice n → Adele E := (pairs _).symm fun p => M.equiv (y p)
  have : IsHomeomorph j := by
    let h : (Above n → Adele E × Adele E) ≃ₜ (Twice n → Adele E) :=
      ⟨⟨fun y => Sum.elim (fun p => (y p).1) fun p => (y p).2, fun y p => (y (.inl p), y (.inr p)), fun _ => rfl, fun y => Sum.elim_comp_inl_inr y⟩,
        continuous_pi (by rintro (p | p) <;> dsimp <;> fun_prop), by fun_prop⟩
    exact h.isHomeomorph.comp (.pi_map fun _ => M.homeomorph)
  obtain ⟨z, h⟩ := exists_jacobian this fun x y => by
    funext p; rcases p with p | p <;> simp [j, pairs, first, add_add_add_comm]
  refine ⟨z, (h 0).2, fun Φ k s o => ?_⟩
  have := countable L
  obtain ⟨K, k', ae⟩ := cell_compact n L
  obtain ⟨q, e⟩ := exists_rational M
  have up (y : Above n → Adele L) (X) : turn M (upper y) X = move (upper fun p => M.equiv (y p)).1 X :=
    congr(move $(map_upper M.equiv.toRingHom y).1 X)
  let r : (Above n → L) ≃ (Twice n → E) := (Equiv.piCongrRight fun _ => q).trans (pairs c).symm
  simp only [whittaker, theta, mul_one, ← tsum_mul_right, ← tsum_mul_left, total, ← (h _).1]
  refine integral_unfold (τ := fun γ => umul (rat γ)) (G := fun (X : Matrix _ _ E) y => Φ (turn M (upper y) (X.map (algebraMap E _))) * adeleClassCharacter b (-simple y))
    (fun γ => (unipotentMulLeft (rat γ)).measurableEmbedding) sum_cell_left
    (fun X => integrable_cell (((s _).comp continuous_upper).mul (by fun_prop))) ae
    ((finite_terms M k (k'.image continuous_upper)).subset fun X ⟨y, m, h⟩ => ⟨_, ⟨y, m, rfl⟩, left_ne_zero_of_mul h⟩)
    (fun p => chart c (r p.2, p.1)) (fun p q h => ?_) (fun X y h => ?_) fun t γ y => ?_
  · have := chart_injective _ h
    exact Prod.ext congr($this.2) (r.injective congr($this.1))
  · have h := o _ (left_ne_zero_of_mul h)
    rw [up, map_move_upper (ev u) (ev_algebraMap u c), cell_move] at h
    obtain ⟨p, rfl⟩ := (mem_range_chart c).2 ((cell_map (X := X) _).1 h)
    exact ⟨(p.2, r.symm p.1), by simp⟩
  have orb (y) : orbit c t (j y) = turn M (upper y) (diagonal fun i => algebraMap E _ (t i)) := by rw [up, orbit, form, Equiv.apply_symm_apply]
  have ph (y) : adeleClassCharacter a (phase (j y)) = adeleClassCharacter b (-simple y) := by
    let f : Adele L →+ Adele E := .mk' (fun x => first (M.equiv x) + (M.equiv x).re) fun x y => by simp [first]; ring
    rw [tr]
    exact congrArg _ ((map_neg f _).trans (congrArg _ (map_sum f _ _))).symm
  rw [orb, ph, simple_unipotentMul, simple_rat, neg_add, AddChar.map_add_eq_mul, ← map_neg, addChar_algebraMap_eq_one, one_mul, upper_unipotentMul, turn_mul, up (rat γ)]
  simp [chart, form, r, map_move_upper (algebraMap E (Adele E)) rfl, e]

theorem theta_near [NeZero n] (k : HasCompactSupport Φ) {C : ℝ} (b : ∀ X, ‖Φ X‖ ≤ C) (o : ∀ X, Φ X ≠ 0 → Cell (algebraMap E _ c) (X.map (ev u)))
    (T : ℝ) {p : ℝ} (l : 1 ≤ p) (lt : p < 2) : ∫⁻ g in boundedDeterminantSet₂ n L T, ‖theta M Φ g‖ₑ ^ p ∂vol n L < ⊤ := by
  have pos := zero_le_one.trans l
  have top : ENNReal.ofReal C ^ p < ⊤ := ENNReal.rpow_lt_top_of_nonneg pos ENNReal.ofReal_ne_top
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top top (M.count k T l lt))
  rw [← lintegral_const_mul' _ _ top.ne]
  refine lintegral_mono fun g => ?_
  rw [← ENNReal.mul_rpow_of_nonneg _ _ pos, mul_comm, ← ENNReal.tsum_set_const, tsum_subtype _ fun _ => ENNReal.ofReal C]
  refine ENNReal.rpow_le_rpow (enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun X => ?_)) pos
  by_cases h : Φ (turn M g (X.map (algebraMap E _))) = 0
  · simp [h]
  rw [Set.indicator_of_mem, ← ofReal_norm]
  · exact ENNReal.ofReal_le_ofReal (b _)
  refine ⟨fun z => (o _ h).disc.ne_zero ?_, subset_closure h⟩
  rw [← ev_algebraMap, ← map_disc, turn, disc_move, ← map_disc, z, map_zero, mul_zero, map_zero]

end RamanujanBound.Change.Compare
