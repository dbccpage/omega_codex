import Gln.Reciprocity.FontaineMazur.Local.Infinity.Windows.WindowPairings
import Gln.Reciprocity.FontaineMazur.Windows.Congruence

open Filter Topology CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Fine FontaineMazurTheory.Window FontaineMazurTheory.Registers
open Real (exp log)
open FontaineMazurTheory.Local.Infinity.Poles (Ball)
open FontaineMazurTheory.Local.Lattice (levels)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Local.Infinity.Legs

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {P : PrimeDepths Λ} {V : FieldDepths P ℚ} {X : FiltrationCone ℚ}
  (W : ReceivesPaths X G V) {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']

namespace Sparse
open ModP Discrete

variable {A B : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B] {δ δ' : Λ} {a l e H : ℝ} {Q k : ℕ}

theorem constant_sum {x : G.points.Point A} {y : G.points.Point B} (hx : HtLE x.filt 0) (hy : HtLE y.filt 0) :
    HtLE (G.points.sum x y).filt 0 := by simpa [Point.filt_sum] using (tensorAt G _).htLE_sum hx hy

theorem noise_htLE_lowInfoSubWhole : HtLE (negFirstVariableNoise G A B).filt 0 := constant_sum (htLE_point _) htLE_zero

theorem noise_lowInfoSubWhole_eq_sum_coneAdd_neg : negFirstVariableNoise G A B = G.points.sum 0 (G.points.whole B) ∔ G.points.neg _ := by
  rw [negFirstVariableNoise, ← G.points.noise_infoSubWhole_snd, Points.noise, G.points.info_snd]

theorem mul_pair (pos : 0 < δ) (y x : G.points.Point Ω) : pairing δ y.filt x.filt = size δ * (G.pairingAt δ).pair y x := by
  rw [Ground.pairingAt_pair pos, mul_div_cancel₀ _ (size_pos pos).ne']

theorem product_formula (pos : 0 < δ) (pos' : 0 < δ') (apart : δ ⊓ δ' = 0) {y y₁ o : G.points.Point Ω} (opposite : y ∔ o = 0)
    (constant : HtLE o.filt 0) (near : dist y y₁ ≤ e) (height : HtLE y₁.filt H) (z z' : G.points.Point Ω) :
    size δ * ((G.pairingAt δ).pair y z + (G.pairingAt δ).pair o z - 2 * e * ‖z‖) +
      size δ' * ((G.pairingAt δ').pair y z' + (G.pairingAt δ').pair o z' - 2 * e * ‖z'‖) ≤ H := by
  have key := (height.coneAdd_pairing₂ constant apart z.filt z'.filt).nonneg
  have short : dist (y₁ ∔ o) 0 ≤ e := by
    rw [← opposite, dist_comm]
    exact (dist_coneAdd_coneAdd_le ..).trans (by simpa using near)
  have each (β : G.points.Pairing) (z) : β.pair y z - β.pair y₁ z + β.pair (y₁ ∔ o) z ≤ 2 * e * ‖z‖ := by
    have h₁ := (le_abs_self _).trans (β.abs_pair_sub_le_left y y₁ z)
    have h₂ := (le_abs_self _).trans (β.abs_pair_sub_le_left (y₁ ∔ o) 0 z)
    rw [β.zero_pair] at h₂
    nlinarith [EuclideanCone.norm_nonneg z]
  simp only [← Point.filt_coneAdd, mul_pair pos, mul_pair pos'] at key
  have := size_pos pos
  have := size_pos pos'
  linear_combination key + size δ * each (G.pairingAt δ) z + size δ' * each (G.pairingAt δ') z'

theorem wide_digit {r : ℤ} (ne : r ≠ 0) (k : ℕ) : Wide X (k * log 2) fun x => r * value k x :=
  (wide_value (by positivity) le_rfl).const_mul ne

theorem noise_legs_coneAdd_lowInfoSubWhole {r : ℤ} (ne : r ≠ 0) (g : Ω → ℤ) :
    (legs W a (k * log 2) fun x : Ball k × Ω => r * value k x.1 + g x.2) ∔ negFirstVariableNoise G _ _ = 0 := by
  rw [noise_lowInfoSubWhole_eq_sum_coneAdd_neg, ← G.points.coneAdd_neg_assoc, (wide_digit ne k).drop W, legs_const_mul W ne, legs_value, G.points.sum_whole,
    G.points.whole_coneAdd_neg]

theorem exists_steep (a : ℝ) (nonneg : 0 ≤ l) : ∃ m : DigitProfile, m.IsSupportedIn 1 (exp a) (exp (a + l)) ∧
    (∀ μ > 0, (m 0 μ : ℝ) ≤ μ) ∧ logInner m (interval a l) = exp (a + l) - exp a ∧ logInner m m ≤ exp (a + l) ^ 2 := by
  have le : exp a ≤ exp (a + l) := by simpa
  let m : DigitProfile := .onLowDigits 1 ((Profile.ramp (exp (a + l)).toNNReal).indicator (Set.Ioc (exp a) (exp (a + l))) measurableSet_Ioc)
  have eq (j μ) : (m j μ : ℝ) = if j < 1 ∧ μ ∈ Set.Ioc (exp a) (exp (a + l)) then μ else 0 := by
    by_cases h : j = 0 <;> by_cases mem : μ ∈ Set.Ioc (exp a) (exp (a + l)) <;> simp [m, h, mem, Profile.ramp, -Set.mem_Ioc]
    have := Real.exp_pos a
    grind
  have inside : m.IsSupportedIn 1 (exp a) (exp (a + l)) := fun j μ ne => (ite_ne_right_iff.1 (eq j μ ▸ NNReal.coe_ne_zero.2 ne)).1
  have integral (b : DigitProfile) (f : ℝ → ℝ) (h : ∀ μ ∈ Set.Ioc (exp a) (exp (a + l)), b 0 μ = f μ) :
      logInner m b = ∫ μ in exp a..exp (a + l), f μ := by
    rw [OneDigit.logInner_eq ⟨_, Real.exp_pos a, _, inside⟩, intervalIntegral.integral_of_le le,
      MeasureTheory.setIntegral_eq_of_subset_of_forall_diff_eq_zero (s := Set.Ioc (exp a) (exp (a + l))) measurableSet_Ioi
        (fun μ h => (Real.exp_pos a).trans h.1) fun μ h => by rw [eq, if_neg fun mem => h.2 mem.2]; simp]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun μ mem => by
      rw [eq, if_pos ⟨one_pos, mem⟩, h μ mem, mul_div_cancel_left₀ _ ((Real.exp_pos a).trans mem.1).ne']
  refine ⟨m, inside, fun μ pos => by rw [eq]; split_ifs <;> linarith, ?_, ?_⟩
  · simpa using integral (interval a l) (fun _ => 1) fun μ h => by simp [interval, DigitProfile.window_apply, h.1, h.2]
  · rw [integral m (fun μ => μ) fun μ h => by rw [eq, if_pos ⟨one_pos, h⟩], integral_id]
    linarith [sq_nonneg (exp a), sq_nonneg (exp (a + l))]

theorem uniformMod_of_equiv [NeZero Q] (e : Ω ≃ A × ZMod Q) (p : Placement Ω) {Y : SampleSpace → Unit → ℤ} (isLocal : IsLocal Y)
    (eq : ∀ o i, (Y o i : ZMod Q) = (e (p.get o)).2) : LatticeBox.UniformMod (Pi.basisFun ℤ Unit) Q Y := by
  refine ⟨isLocal, ?_, (isLocal.comp _).independent_unit⟩
  convert ((p.map e).snd.map (Equiv.funUnique Unit (ZMod Q)).symm).uniform
  funext o i
  exact Eq.trans (by simp [LatticeBox.coordMod]) (eq o i)

theorem exists_lattice [prime : Fact Q.Prime] (e : Ω' ≃ A × ZMod Q) {f : Ω → ℤ} {g : Ω' → ℤ} (eq : ∀ x, (g x : ZMod Q) = (e x).2)
    (wide : Wide X l fun x : Ω × Ω' => Q * f x.1 + g x.2) (le : exp l ≤ Q) (a : ℝ) : ∃ m : G.points.Point (Ω × Ω'),
      ‖m‖ ≤ exp (a + l) ∧ exp (a + l) - exp a ≤ ⟪legs W a l fun x : Ω × Ω' => Q * f x.1 + g x.2, m⟫ ∧
      0 ≤ (G.pairingAt (P Q)).pair (negFirstVariableNoise G _ _) m := by
  obtain ⟨m, inside, low, inner, norm⟩ := exists_steep a wide.nonneg
  replace inside := inside.mono le_rfl le_rfl (show exp (a + l) ≤ Q * exp a by rw [Real.exp_add, mul_comm]; gcongr)
  let p := Placement.std (Ω × Ω') 0
  have u₁ := uniformMod_of_equiv e p.snd (p.uniform.isLocal.comp fun x _ => Q * f x.1 + g x.2) fun o _ => Eq.trans (by simp) (eq (p.get o).2)
  have u₂ := uniformMod_of_equiv e p.snd (p.snd.uniform.isLocal.comp fun x _ => g x) fun o _ => eq _
  have full {Y : SampleSpace → Unit → ℤ} (h : LatticeBox.UniformMod (Pi.basisFun ℤ Unit) Q Y) : AlwaysFull X (fun _ => m) fun o k => Y o k :=
    alwaysFull_intCast (n := 1) (Z := fun _ => ()) prime.out (Real.exp_pos a) (by simp) (fun _ => inside) (by rwa [pow_one])
  have filt := W.windowPoint_filt (f := fun (x : Ω × Ω') _ => ((Q * f x.1 + g x.2 : ℤ) : _)) (full u₁) p.uniform
  refine ⟨W.windowPoint (fun _ : Unit => m) fun x _ => ((Q * f x.1 + g x.2 : ℤ) : _), le_of_sq_le_sq ?_ (by positivity), ?_, ?_⟩
  · rw [← Point.norm_filt, filt]
    exact (W.norm_window_sq (full u₁)).trans_le (by simpa [FiltrationCone.profileInner] using norm)
  · rw [EuclideanCone.inner_comm, ← Point.inner_filt, filt, ← Point.read_std, wide.read_legs]
    exact le_trans (by simp [FiltrationCone.profileInner, inner]) (W.profileInner_le (full u₁) (wide.alwaysFull a p.uniform))
  have same := W.congruentMod_of_modEq (a := fun _ => m) (Real.exp_pos a) zero_le_one (fun _ μ pos => by simpa using low μ pos)
    notMem_ramified_rat u₂ (fun _ => inside) u₁.isLocal fun o _ => show g (p.get o).2 ≡ Q * f (p.get o).1 + g (p.get o).2 [ZMOD Q] by
      simp [Int.ModEq]
  rw [one_smul] at same
  rw [Ground.pairingAt_pair (P.pos prime.out), filt]
  refine div_nonneg (le_of_le_of_eq (le_trans (le_of_eq ?_) (inner_le_pairing (P.nonneg Q) ..)) (same _)) (size_nonneg (P.nonneg Q))
  have zero := Point.inner_read_fst_snd (G.points.neg Ω) (W.windowPoint (fun _ : Unit => m) fun x _ => (g x : _)) p
  rw [W.windowPoint_read (f := fun x _ => (g x : _)) (full u₂) p.snd.uniform] at zero
  rw [← Point.read_std, negFirstVariableNoise]
  refine (mul_eq_zero_of_right _ (Eq.trans ?_ zero)).symm
  simp only [Point.sum_read, Point.zero_read, coneAdd_zero]
  rfl

theorem pair_filling_le [prime : Fact Q.Prime] (pos : 0 < δ) (apart : δ ⊓ P Q = 0) (le : 2 ^ k ≤ Q) (g : A → B → ℤ)
    {y y₁ : G.points.Point (Ball k × A × B × ZMod Q)}
    (eq : y = legs W a (k * log 2) fun x => Q * value k x.1 + (g x.2.1 x.2.2.1 + x.2.2.2.val)) (near : dist y y₁ ≤ e) (height : HtLE y₁.filt H) :
    size δ * ((G.pairingAt δ).pair (G.points.info fun x => x.2.2) y - 2 * e * √(k * log 2)) +
      log Q * (exp (a + k * log 2) - exp a - 2 * e * exp (a + k * log 2)) ≤ H := by
  have ne : (Q : ℤ) ≠ 0 := Nat.cast_ne_zero.2 prime.out.ne_zero
  let g' (x : A × B × ZMod Q) : ℤ := g x.1 x.2.1 + x.2.2.val
  have wide := (wide_digit (X := X) ne k).add_right g'
  obtain ⟨m, norm, inner, zero⟩ := exists_lattice W (g := g') (f := value k)
    ((Equiv.prodAssoc ..).symm.trans (.prodShear (.refl _) fun x => .addLeft (g x.1 x.2 : ZMod Q))) (by simp [g']) wide
    (by rw [Real.exp_nat_mul, Real.exp_log two_pos]; exact_mod_cast le) a
  have key := product_formula pos (P.pos prime.out) apart (eq ▸ noise_legs_coneAdd_lowInfoSubWhole W ne g') noise_htLE_lowInfoSubWhole near height y m
  have norm_y : ‖y‖ ^ 2 = k * log 2 := eq ▸ wide.norm_sq W a
  have mass : G.points.mass y = k * log 2 := eq ▸ wide.mass_eq W a
  have e0 := dist_nonneg.trans near
  rw [← eq] at inner
  rw [P.size_eq prime.out] at key
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (size_pos pos).le) (mul_le_mul_of_nonneg_left ?_ (by positivity))) key
  · have acute : 0 ≤ (G.pairingAt δ).pair (G.points.info fun x => x.2.1) y :=
      (eq ▸ inner_info_legs_nonneg W _).trans ((G.pairingAt δ).inner_le_pair ..)
    have super := ((constant_sum (x := (0 : G.points.Point (Ball k))) htLE_zero
      (constant_sum (x := G.points.whole A) (y := (0 : G.points.Point (B × ZMod Q))) (htLE_point _) htLE_zero)).coneAdd_pairing
      (constant_sum (x := (0 : G.points.Point (Ball k))) htLE_zero
      (constant_sum (x := (0 : G.points.Point A)) (y := G.points.whole (B × ZMod Q)) htLE_zero (htLE_point _))) pos.le y.filt).nonneg
    rw [← Point.filt_coneAdd, G.points.sum_coneAdd_sum, G.points.sum_coneAdd_sum, coneAdd_zero, coneAdd_zero, zero_coneAdd,
      G.points.sum_whole, mul_pair pos, mul_pair pos, mul_pair pos] at super
    rw [G.points.info_comp_snd Prod.fst, G.points.info_fst] at acute
    rw [G.points.info_comp_snd Prod.snd, G.points.info_snd, Points.Pairing.pair_self, noise_lowInfoSubWhole_eq_sum_coneAdd_neg, Points.Pairing.coneAdd_neg_pair, mass,
      ← norm_y, Real.sqrt_sq (EuclideanCone.norm_nonneg _)]
    nlinarith [size_pos pos]
  · linear_combination inner + zero + (G.pairingAt (P Q)).inner_le_pair y m + 2 * e * norm

theorem pair_le_drop (β : G.points.Pairing) [β.IsLocal] {f : Ω → ℤ} (wide : Wide X l f) (g : Ω' → ℤ) {M : ℝ}
    (le : β.pair (G.points.info Prod.snd) (legs W a l fun x : Ω × Ω' => f x.1 + g x.2) ≤ M) (u : G.points.Point Ω) :
    β.pair (G.points.sum u 0) (legs W a l fun x : Ω × Ω' => f x.1 + g x.2) ≤ β.pair u (legs W a l f) + ‖u‖ * (2 * √M) := by
  have splits (x : G.points.Point Ω) : Splits (G.points.info Prod.snd) (G.points.noise Prod.fst) (G.points.sum x (0 : G.points.Point Ω')) := by
    rw [Splits, G.points.info_snd, G.points.noise_infoSubWhole_fst, G.points.inner_sum, G.points.inner_sum]
    simp
  refine ((β.opposed_of_isFrame isFrame_fst_snd.symm).pair_le_pair_add_norm_mul_slip (splits u) (splits (legs W a l f)) _).trans ?_
  rw [β.pair_sum, β.pair_zero, add_zero, G.points.norm_sum_zero, Points.Pairing.degenerationError]
  have := EuclideanCone.norm_nonneg u
  grw [le, ← inner_info_legs_nonneg W]
  rw [G.points.info_snd, wide.drop W, G.points.sum_coneAdd_sum, coneAdd_zero, zero_coneAdd, dist_self, zero_add, sub_zero]

end Sparse

end FontaineMazurTheory.Local.Infinity.Legs
