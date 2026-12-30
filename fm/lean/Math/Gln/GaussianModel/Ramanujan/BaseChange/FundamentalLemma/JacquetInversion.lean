import Gln.GaussianModel.Ramanujan.BaseChange.FundamentalLemma.Defs
import Gln.GaussianModel.Ramanujan.BaseChange.FundamentalLemma.WeilFormula
import Gln.GaussianModel.Ramanujan.BaseChange.FundamentalLemma.UncertaintyPrinciple

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Lemma
open NumberField MeasureTheory GaussianFoundations.Ideles Matrix Filter Topology Metric Quadratic
set_option synthInstance.maxSize 1000
attribute [local irreducible] upper
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {v : Place E} {ψ : AddChar (Loc v) ℂ} {c : Loc v}

scoped instance : SecondCountableTopology (Mat n (Loc v)) := inferInstanceAs (SecondCountableTopology (_ → _ → _))

scoped instance : LocallyCompactSpace (Mat n (Loc v)) := inferInstanceAs (LocallyCompactSpace (_ → _ → _))

section
variable {T : Type} [TopologicalSpace T] {p : T → Loc v} {z : T → Fin n → Quad c} {X Y : T → Mat n (Loc v)} {g : T → Mat n (Quad c)}

@[fun_prop] theorem continuous_block (a : Continuous p) (b : Continuous z) (k : Continuous Y) : Continuous fun x => block (p x) (z x) (Y x) :=
  continuous_matrix fun i j => by cases i using Fin.cases <;> cases j using Fin.cases <;> simp [block] <;> fun_prop

@[fun_prop] theorem continuous_outer : Continuous (outer (n := n) (c := c)) := continuous_matrix fun _ _ => by simp [outer]; fun_prop

@[fun_prop] theorem continuous_herm : Continuous (herm (n := n) c) := continuous_matrix fun _ _ => by simp [herm]; fun_prop

@[fun_prop] theorem continuous_move (a : Continuous g) (b : Continuous X) : Continuous fun x => move (g x) (X x) :=
  .matrix_map (by fun_prop) continuous_first

@[fun_prop] theorem continuous_dot (a : Continuous X) (b : Continuous Y) : Continuous fun x => dot c (X x) (Y x) := by unfold dot; fun_prop

@[fun_prop] theorem continuous_head : Continuous (head (n := n) (S := Quad c)) := by cases n; exacts [continuous_const, continuous_apply 0]

@[fun_prop] theorem continuous_trace : Continuous fun z : Quad c => z.trace := by simp only [QuadraticAlgebra.trace_def]; fun_prop

@[fun_prop] theorem continuous_quad_norm : Continuous fun z : Quad c => z.norm := by simp only [QuadraticAlgebra.norm_def]; fun_prop

end

variable (c n) in
def blockEquiv : Loc v × (Fin n → Quad c) × Mat n (Loc v) ≃ₜ+ Mat (n + 1) (Loc v) where
  toFun x := block x.1 x.2.1 x.2.2
  invFun X := (X 0 0, fun j => herm c X 0 j.succ, X.submatrix .succ .succ)
  left_inv x := Prod.ext rfl (Prod.ext (by simp [herm_block]) rfl)
  right_inv X := by ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;> simp [block, herm]
  map_add' _ _ := by ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;> simp [block, first, add_add_add_comm]

@[simp] theorem symm_block (p z Y) : (blockEquiv n c).symm (block p z Y) = (p, z, Y) := (blockEquiv n c).symm_apply_apply (p, z, Y)

variable (c) in
def haar : ∀ n, Measure (Mat n (Loc v))
  | 0 => .dirac 0
  | n + 1 => (volume.prod (volume.prod (haar n))).map (blockEquiv n c)

instance : (haar c n).IsAddHaarMeasure := by
  induction n with
  | zero =>
    rw [haar]
    exact { map_add_left_eq_self g := by simp [Subsingleton.elim g 0], open_pos U _ ne := by simp [ne.eq_univ] }
  | succ n ih => exact (blockEquiv n c).isAddHaarMeasure_map _

def Whole (X : Mat n (Loc v)) : Prop := ∀ i j, ‖X i j‖ ≤ 1

theorem whole_eq : {X : Mat n (Loc v) | Whole X} = closedBall (0 : Fin n → Fin n → Loc v) 1 := Set.ext fun X =>
  .symm <| (mem_closedBall_zero_iff (E := Fin n → Fin n → Loc v)).trans (by simp only [pi_norm_le_iff_of_nonneg zero_le_one]; rfl)

theorem isCompact_whole : IsCompact {X : Mat n (Loc v) | Whole X} := by rw [whole_eq]; exact isCompact_closedBall (0 : Fin n → Fin n → Loc v) 1

variable (ψ c) in
def four (Φ : Mat n (Loc v) → ℂ) (Y : Mat n (Loc v)) : ℂ := ∫ X, Φ X * ψ (dot c X Y) ∂haar c n

abbrev unitDiagonal (t : Fin n → (Loc v)ˣ) : Mat n (Loc v) := diagonal fun i => t i

theorem dia_cons_eq_diagonal (p) (t : Fin n → (Loc v)ˣ) : unitDiagonal (Fin.cons p t) = diagonal (Fin.cons p.1 fun i => t i) := congrArg _ (Fin.comp_cons Units.val ..)

variable (ψ c) in
def orb (Φ : Mat n (Loc v) → ℂ) (t : Fin n → (Loc v)ˣ) : ℂ := ∫ y : Above n → Quad c, Φ (move (upper y).1 (unitDiagonal t)) * ψ (-(simple y).trace)

variable (ψ c) in
def oppositeOrbitalIntegral (Φ : Mat n (Loc v) → ℂ) (t : Fin n → (Loc v)ˣ) : ℂ := ∫ y : Above n → Quad c, Φ (move (upper y).1ᴴ (unitDiagonal t)) * ψ (simple y).trace

variable (ψ c) in
def reduce (Φ : Mat (n + 1) (Loc v) → ℂ) (p : (Loc v)ˣ) (Y : Mat n (Loc v)) : ℂ :=
  ∫ z : Fin n → Quad c, Φ (block p.1 (p.1 • z) (Y + p.1 • outer z)) * ψ (-(head z).trace)

theorem integral_split (F : (Above n → Quad c) × (Fin n → Quad c) → ℂ) : ∫ y, F (rest y, top y) = ∫ x, F x :=
  (((volume_measurePreserving_piCongrLeft (fun _ => Quad c) ((Equiv.sumComm ..).trans (aboveEquiv n))).symm _).trans
    (volume_measurePreserving_sumPiEquivProdPi _)).integral_comp' F

theorem proper_split : IsProperMap fun y : Above (n + 1) → Quad c => (rest y, top y) :=
  ((Homeomorph.piCongrLeft (Y := fun _ => Quad c) ((Equiv.sumComm ..).trans (aboveEquiv n))).symm.trans .sumArrowHomeomorphProdArrow).isProperMap

theorem proper_reduce (p : (Loc v)ˣ) : IsProperMap fun x : Mat n (Loc v) × (Fin n → Quad c) => block p.1 (p.1 • x.2) (x.1 + p.1 • outer x.2) :=
  proper_of_leftInverse ((fun x => (x.2.2 - p.1 • outer (p.1⁻¹ • x.2.1), p.1⁻¹ • x.2.1)) ∘ (blockEquiv n c).symm) (by fun_prop) (by fun_prop) (by simp)

theorem proper_orb (t : Fin n → (Loc v)ˣ) : IsProperMap fun y : Above n → Quad c => move (upper y).1 (unitDiagonal t) := by
  induction t using Fin.consInduction with
  | elim0 => exact Continuous.isProperMap (by fun_prop)
  | cons p t ih => simpa only [dia_cons_eq_diagonal, move_upper, Function.comp_def, Prod.map, id] using ((proper_reduce (c := c) p).comp (ih.prodMap isProperMap_id)).comp proper_split

def point (b : Fin n → (Loc v)ˣ) (a : Loc v) (y : Above n → Quad c) (z : Fin n → Quad c) : Mat (n + 1) (Loc v) :=
  block (a + ∑ j, b j * (z j).norm) ((fun j => (b j).1 • z j) ᵥ* (upper y).1ᴴ) (move (upper y).1ᴴ (unitDiagonal b))

theorem proper_point (b : Fin n → (Loc v)ˣ) : IsProperMap fun x : Loc v × (Above n → Quad c) × (Fin n → Quad c) => point b x.1 x.2.1 x.2.2 := by
  have key {n} {b : Fin n → (Loc v)ˣ} (h : IsProperMap fun y : Above n → Quad c => move (upper y).1ᴴ (unitDiagonal b)) :
      IsProperMap fun x : Loc v × (Above n → Quad c) × (Fin n → Quad c) => point b x.1 x.2.1 x.2.2 :=
    ((blockEquiv n c).toHomeomorph.isProperMap.comp (isProperMap_id.prodMap (isProperMap_id.prodMap h))).comp <|
      proper_of_leftInverse (e := fun x : Loc v × (Above n → Quad c) × (Fin n → Quad c) => (x.1 + ∑ j, b j * (x.2.2 j).norm, (fun j => (b j).1 • x.2.2 j) ᵥ* (upper x.2.1).1ᴴ, x.2.1))
        (fun x => let z j := (b j).1⁻¹ • (x.2.1 ᵥ* (upper x.2.2)⁻¹.1ᴴ) j; (x.1 - ∑ j, b j * (z j).norm, x.2.2, z)) (by fun_prop) (by dsimp only; fun_prop)
        (by simp [← conjTranspose_mul])
  refine key ?_
  induction b using Fin.consInduction with
  | elim0 => exact Continuous.isProperMap (by fun_prop)
  | cons a b ih =>
    simpa only [dia_cons_eq_diagonal, move_lower, Function.comp_def, point] using
      ((key ih).comp (proper_of_leftInverse (e := (a.1, ·)) Prod.snd (by fun_prop) continuous_snd fun _ => rfl)).comp proper_split

variable (u : Unramified ψ c)
include u

theorem whole_of_dot {Y : Mat n (Loc v)} (h : ∀ X, Whole X → ψ (dot c X Y) = 1) : Whole Y := fun i j => by
  have k (i j) : ‖(1 + 2 * c) * Y j i - 2 * c * Y i j‖ ≤ 1 := (u.1 _).1 fun x l => by
    simpa [dot, single_apply, ite_and] using h (single i j x) fun _ _ => by rw [single_apply]; split <;> simp [l]
  have two : ‖2 * c‖ ≤ 1 := two_mul c ▸ norm_add_le_of u.2 u.2
  rw [← one_mul ‖_‖]; nth_rw 1 [← u.3, ← norm_mul]
  convert norm_add_le_of (norm_mul_le_of (norm_add_le_of norm_one.le two) (k j i)) (norm_mul_le_of two (k i j)) using 2; ring

omit u in
theorem four_period {Φ : Mat n (Loc v) → ℂ} {Y} (ne : four ψ c Φ Y ≠ 0) {Z} (p : ∀ X, Φ (X + Z) = Φ X) : ψ (dot c Z Y) = 1 :=
  eq_one_of_period ne Z p fun _ => by rw [dot_add, ψ.map_add_eq_mul]

theorem step_four {Φ : Mat n (Loc v) → ℂ} (h : Step Φ) : Step (four ψ c Φ) := by
  refine ⟨constant_integral _ (F := fun x : Mat n _ × Mat n _ => Φ x.2 * ψ (dot c x.2 x.1)) ((h.1.comp_continuous continuous_snd).mul (constant_char u.1)) h.2
    fun _ _ m => mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport m) _, ?_⟩
  have : ∀ᶠ r : Loc v in 𝓝 0, ∀ Z ∈ {X | Whole X}, ∀ X, Φ (X + r • Z) = Φ X := isCompact_whole.eventually_forall_of_forall_eventually fun Z _ =>
    (continuous_smul.tendsto' ((0 : Loc v), Z) 0 (zero_smul ..)).eventually h.periodic
  obtain ⟨r, p, ne : r ≠ 0⟩ := ((this.filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
  exact .intro (isCompact_whole.smul r⁻¹) fun Y m => by_contra fun k => m ⟨r • Y, whole_of_dot u fun X w => by
    rw [dot_comm, dot_smul, dot_comm, ← dot_smul, four_period k (p X w)], inv_smul_smul₀ ne Y⟩

section
variable {Φ : Mat (n + 1) (Loc v) → ℂ} (h : Step Φ) (p : (Loc v)ˣ)
include h

theorem step_row : Step fun x : Mat n (Loc v) × (Fin n → Quad c) => Φ (block p.1 (p.1 • x.2) (x.1 + p.1 • outer x.2)) * ψ (-(head x.2).trace) :=
  (h.comp (proper_reduce p)).mul (constant_char u.1)

theorem step_reduce : Step (reduce ψ c Φ p) := (step_row u h p).integral _

theorem orb_cons (t) : orb ψ c Φ (Fin.cons p t) = orb ψ c (reduce ψ c Φ p) t := by
  simp only [orb, reduce, ← integral_mul_const]
  refine .trans ?_ (integral_prod _ (((step_row u h p).comp ((proper_orb t).prodMap isProperMap_id)).mul
    (constant_char u.1 (g := fun x : (Above n → Quad c) × _ => -(simple x.1).trace))).integrable)
  refine .trans (congrArg _ (funext fun y => ?_)) (integral_split _)
  rw [dia_cons_eq_diagonal, move_upper, simple_eq, map_add, neg_add, ψ.map_add_eq_mul, ← mul_assoc]; rfl

theorem step_block (Y) : Step fun x : Loc v × (Fin n → Quad c) => four ψ c (fun X => Φ (block x.1 x.2 X)) Y :=
  (((h.comp ((Homeomorph.prodAssoc ..).trans (blockEquiv n c).toHomeomorph).isProperMap).mul (constant_char u.1 (g := fun x => dot c x.2 Y))).integral (haar c n) :)

theorem four_block (a) (w : Fin n → Quad c) (Y) : four ψ c Φ (block a w Y) =
    hat ψ (fun p => ∫ z, four ψ c (fun X => Φ (block p z X)) Y * ψ (z ⬝ᵥ star w).trace) (-a) := by
  have s := (h.mul (constant_char u.1 (g := fun X => dot c X (block a w Y)))).comp (blockEquiv n c).toHomeomorph.isProperMap
  simp only [hat, four, ← integral_mul_const]
  refine ((blockEquiv n c).toHomeomorph.measurableEmbedding.integral_map _).trans ((integral_prod _ s.integrable).trans ?_)
  refine congrArg _ (funext fun p => (integral_prod _ (s.slice p).integrable).trans (congrArg _ (funext fun z => congrArg _ (funext fun X => ?_))))
  simp only [mul_assoc, ← ψ.map_add_eq_mul]
  exact congrArg (_ * ψ ·) ((dot_block ..).trans (by ring))

theorem four_reduce (Y) : four ψ c (reduce ψ c Φ p) Y =
    ∫ z : Fin n → Quad c, four ψ c (fun X => Φ (block p.1 (p.1 • z) X)) Y * ψ (-(p * dot c (outer z) Y + (head z).trace)) := by
  simp only [four, reduce, ← integral_mul_const]
  rw [integral_integral_swap ((step_row u h p).mul (constant_char u.1 (g := fun x => dot c x.1 Y))).integrable]
  refine congrArg _ (funext fun z => .trans (congrArg _ (funext fun X => ?_)) (integral_add_right_eq_self _ (p.1 • outer z)))
  simp only [mul_assoc, ← ψ.map_add_eq_mul, dot_add, dot_smul]; ring_nf

theorem step_point (b : Fin n → (Loc v)ˣ) : Step fun x : Loc v × (Above n → Quad c) × (Fin n → Quad c) =>
    four ψ c Φ (point b x.1 x.2.1 x.2.2) * ψ (head x.2.2 + simple x.2.1).trace := ((step_four u h).comp (proper_point b)).mul (constant_char u.1)

theorem hat_point (b : Fin n → (Loc v)ˣ) :
    hat ψ (fun a => ∫ x : (Above n → Quad c) × (Fin n → Quad c), four ψ c Φ (point b a x.1 x.2) * ψ (head x.2 + simple x.1).trace) p =
      oppositeOrbitalIntegral ψ c (four ψ c (reduce ψ c Φ p)) b * (chi c p ^ n / (∏ j, chi c (b j)) * ψ (-head fun j => (p * b j)⁻¹.1)) := by
  have s := (step_point u h b).mul (constant_char u.1 (g := fun x => -(p * x.1)))
  simp only [hat, oppositeOrbitalIntegral, ← integral_mul_const]
  rw [integral_integral_swap s.integrable]
  refine (integral_prod _ (s.swap.integral _).integrable).trans (congrArg _ (funext fun y => ?_))
  have k := ((s.swap.integral volume).slice y).2
  dsimp only at k ⊢
  let Y := move (upper y).1ᴴ (unitDiagonal b)
  let H (z : Fin n → Quad c) := four ψ c (fun X => Φ (block p.1 (p.1 • z) X)) Y * ψ (-(p * dot c (outer z) Y + (head z).trace))
  let ℓ (z : Fin n → Quad c) (j : Fin n) := (z ᵥ* (upper y).1) j + if j.1 = 0 then algebraMap (Loc v) (Quad c) (p * b j)⁻¹.1 else 0
  let κ := ((‖p.1‖ : ℂ) ^ 2) ^ n * ψ ((simple y).trace + -head fun j => (p * b j)⁻¹.1)
  have e (x : Fin n → Quad c) : ∫ a, four ψ c Φ (point b a y x) * ψ (head x + simple y).trace * ψ (-(p * a)) =
      κ * ∫ z, H z * ψ (∑ j, (p * b j).1 * (x j + ℓ z j).norm) := by
    have := (((step_block u h Y).mul (constant_char u.1 (g := fun z => (z.2 ⬝ᵥ star ((fun j => (b j).1 • x j) ᵥ* (upper y).1ᴴ)).trace))).integral volume).inversion u.1 p
    replace := congr($this.symm * ψ (p * ∑ j, b j * (x j).norm + (head x + simple y).trace))
    refine .trans ?_ (this.trans ?_)
    · rw [← integral_mul_const, ← integral_sub_left_eq_self _ _ (-∑ j, b j * (x j).norm)]
      refine congrArg _ (funext fun a => ?_)
      simp only [point, four_block u h, mul_assoc, ← ψ.map_add_eq_mul]
      congr 2 <;> ring
    rw [integral_quads p]
    simp only [← integral_const_mul, ← integral_mul_const]
    refine congrArg _ (funext fun z => ?_)
    simp only [κ, H, ℓ, Y, complete_square, dot_outer, head_vecMul, star_vecMul, conjTranspose_conjTranspose, dotProduct_mulVec, mul_assoc,
      mul_left_comm (ψ _) (four ..), ← ψ.map_add_eq_mul]
    congr 3; simp only [map_add, smul_vecMul, smul_dotProduct, map_smul, smul_eq_mul]; ring
  simp only [e] at k ⊢
  have ne : κ ≠ 0 := mul_ne_zero (by simp) (ψ.val_isUnit _).ne_zero
  rw [integral_const_mul, weil u (p * b ·) (H := H) ((((step_block u h Y).slice p).comp (Homeomorph.smul p).isProperMap).mul (constant_char u.1))
    (by fun_prop) (k.mono fun _ => mul_ne_zero ne), ← four_reduce u h]
  simp only [κ, ← chi_sq (c := c), map_mul, Finset.prod_mul_distrib, Fin.prod_const, ψ.map_add_eq_mul, Y]
  field_simp [chi_ne_zero]; ring

end

omit u in
theorem minors_cons {M : Type} [CommMonoid M] (p : M) (t : Fin n → M) : minors (Fin.cons p t : Fin (n + 1) → M) = p ^ n * minors t := by
  simp [minors, Fin.prod_univ_succ, Nat.sub_sub, add_comm]

theorem pair_four {Φ : Mat n (Loc v) → ℂ} (h : Step Φ) (κ : ℂ) :
    Pair ψ (fun t => κ * chi c (minors t) * orb ψ c Φ t) fun b => κ * (∏ i, chi c (b i) ^ i.1) * oppositeOrbitalIntegral ψ c (four ψ c Φ) b := by
  induction n generalizing κ with
  | zero => exact funext fun t => by simp [minors, orb, oppositeOrbitalIntegral, four, haar, dot, Subsingleton.eq_zero (α := Mat 0 (Loc v)) (move _ _), simple]
  | succ n ih =>
    refine ⟨_, fun p => by simpa only [minors_cons, orb_cons u h, map_mul, map_pow, ← mul_assoc] using ih (step_reduce u h p) (κ * chi c p ^ n), fun b => ?_⟩
    refine ⟨_, (steps _).smul_mem (κ * ∏ i, chi c (b i) ^ (i.1 + 1)) ((step_point u h b).integral volume), fun a => ?_, fun p => ?_⟩
    · simp [oppositeOrbitalIntegral, Fin.prod_univ_succ, ← integral_split, dia_cons_eq_diagonal, move_lower, simple_eq, point]
    have := hat_point u h p b
    simp only [hat] at this
    simp only [hat, Pi.smul_apply, smul_mul_assoc, integral_smul, this]
    simp only [smul_eq_mul, pow_succ, Finset.prod_mul_distrib]
    have : ∏ i, chi c (b i) ≠ 0 := by simp [Finset.prod_eq_zero_iff]
    field_simp

end RamanujanBound.Change.Lemma
