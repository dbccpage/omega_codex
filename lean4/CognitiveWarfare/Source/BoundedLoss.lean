/-! Sharp finite loss transfer using exact integer units. -/
-- Lean 4.33 port shim (omega_codex, 2026-11-17): 4.35 names for if_pos/if_neg/dif_pos.
private theorem ite_eq_left {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := if_pos h
private theorem ite_eq_right {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := if_neg h
private theorem dite_eq_left {α : Sort _} {c : Prop} [Decidable c] {a : c → α} {b : ¬c → α}
    (h : c) : dite c a b = a h := dif_pos h


namespace BoundedLoss

def total {I : Type} (rows : List I) (value : I → Int) : Int :=
  (rows.map value).sum

def positivePart (x : Int) : Int := max x 0

private theorem total_mono {I : Type} (rows : List I) (f g : I → Int)
    (bound : ∀ i, f i ≤ g i) : total rows f ≤ total rows g := by
  induction rows with
  | nil => exact Int.le_refl 0
  | cons i rest ih =>
    exact Int.add_le_add (bound i) ih

private theorem total_scale {I : Type} (rows : List I) (f : I → Int) (scale : Int) :
    total rows (fun i => f i * scale) = total rows f * scale := by
  induction rows with
  | nil => simp [total]
  | cons i rest ih =>
    change f i * scale + total rest (fun j => f j * scale) = (f i + total rest f) * scale
    rw [ih, Int.add_mul]

private theorem positive_sub_negative {I : Type} (rows : List I) (delta : I → Int) :
    total rows (fun i => positivePart (delta i)) -
      total rows (fun i => positivePart (-delta i)) = total rows delta := by
  induction rows with
  | nil => rfl
  | cons i rest ih =>
    change positivePart (delta i) + total rest (fun j => positivePart (delta j)) -
      (positivePart (-delta i) + total rest (fun j => positivePart (-delta j))) =
      delta i + total rest delta
    unfold positivePart at ih ⊢
    omega

theorem balanced_mass_is_half_l1 {I : Type} (rows : List I) (delta : I → Int)
    (balanced : total rows delta = 0) :
    2 * total rows (fun i => positivePart (delta i)) =
      total rows (fun i => max (delta i) (-delta i)) := by
  have parts (items : List I) : total items (fun i => positivePart (delta i)) +
      total items (fun i => positivePart (-delta i)) =
      total items (fun i => max (delta i) (-delta i)) := by
    induction items with
    | nil => rfl
    | cons i rest ih =>
      change positivePart (delta i) + total rest (fun j => positivePart (delta j)) +
        (positivePart (-delta i) + total rest (fun j => positivePart (-delta j))) =
        max (delta i) (-delta i) + total rest (fun j => max (delta j) (-delta j))
      unfold positivePart at ih ⊢
      omega
  have mass := positive_sub_negative rows delta
  have partsEq := parts rows
  omega

theorem bounded_loss {I : Type} (rows : List I) (delta loss : I → Int) (scale : Int)
    (balanced : total rows delta = 0)
    (range : ∀ i, 0 ≤ loss i ∧ loss i ≤ scale) :
    let bound := total rows (fun i => positivePart (delta i)) * scale;
    let gap := total rows (fun i => delta i * loss i);
    -bound ≤ gap ∧ gap ≤ bound := by
  dsimp
  have upper (d l : Int) (lo : 0 ≤ l) (hi : l ≤ scale) :
      d * l ≤ positivePart d * scale := by
    by_cases sign : 0 ≤ d
    · rw [positivePart, Int.max_eq_left sign]
      exact Int.mul_le_mul_of_nonneg_left hi sign
    · have neg : d ≤ 0 := by omega
      rw [positivePart, Int.max_eq_right neg, Int.zero_mul]
      exact Int.mul_nonpos_of_nonpos_of_nonneg neg lo
  have lowerPoint (i : I) :
      -(positivePart (-delta i) * scale) ≤ delta i * loss i := by
    have h := upper (-delta i) (loss i) (range i).1 (range i).2
    rw [Int.neg_mul] at h
    omega
  have lower := total_mono rows (fun i => positivePart (-delta i) * (-scale))
    (fun i => delta i * loss i) (fun i => by simpa only [Int.mul_neg] using lowerPoint i)
  have hi := total_mono rows (fun i => delta i * loss i)
    (fun i => positivePart (delta i) * scale) (fun i => upper _ _ (range i).1 (range i).2)
  rw [total_scale] at hi lower
  rw [Int.mul_neg] at lower
  have eq : total rows (fun i => positivePart (delta i)) =
      total rows (fun i => positivePart (-delta i)) := by
    have mass := positive_sub_negative rows delta
    omega
  rw [← eq] at lower
  exact ⟨lower, hi⟩

def attainingLoss (delta scale : Int) : Int := if 0 < delta then scale else 0

theorem attaining_loss {I : Type} (rows : List I) (delta : I → Int) (scale : Int)
    (nonneg : 0 ≤ scale) :
    (∀ i, 0 ≤ attainingLoss (delta i) scale ∧ attainingLoss (delta i) scale ≤ scale) ∧
      total rows (fun i => delta i * attainingLoss (delta i) scale) =
        total rows (fun i => positivePart (delta i)) * scale := by
  constructor
  · intro i
    unfold attainingLoss
    split <;> exact ⟨by omega, by omega⟩
  · rw [← total_scale]
    unfold total
    congr 1
    apply List.map_congr_left
    intro i _
    unfold attainingLoss positivePart
    split
    next pos => rw [Int.max_eq_left (by omega)]
    next notPos => rw [Int.max_eq_right (by omega), Int.mul_zero, Int.zero_mul]

#print axioms bounded_loss
#print axioms attaining_loss
#print axioms balanced_mass_is_half_l1

def simulate {I J : Type} (inputs : List I) (source : I → Int)
    (kernel : I → J → Int) (j : J) : Int :=
  total inputs (fun i => source i * kernel i j)

private theorem total_add {I : Type} (rows : List I) (f g : I → Int) :
    total rows (fun i => f i + g i) = total rows f + total rows g := by
  induction rows with
  | nil => rfl
  | cons i rest ih =>
    change f i + g i + total rest (fun j => f j + g j) =
      f i + total rest f + (g i + total rest g)
    omega

private theorem total_sub {I : Type} (rows : List I) (f g : I → Int) :
    total rows (fun i => f i - g i) = total rows f - total rows g := by
  induction rows with
  | nil => rfl
  | cons i rest ih =>
    change f i - g i + total rest (fun j => f j - g j) =
      f i + total rest f - (g i + total rest g)
    omega

theorem simulation_nonnegative {I J : Type} (inputs : List I) (source : I → Int)
    (kernel : I → J → Int) (nonnegSource : ∀ i, 0 ≤ source i)
    (nonnegKernel : ∀ i j, 0 ≤ kernel i j) (j : J) :
    0 ≤ simulate inputs source kernel j := by
  have zero : total inputs (fun _ => 0) = 0 := by
    induction inputs with
    | nil => rfl
    | cons _ rest ih =>
      change 0 + total rest (fun _ => 0) = 0
      omega
  rw [← zero]
  exact total_mono inputs _ _ (fun i => Int.mul_nonneg (nonnegSource i) (nonnegKernel i j))

private theorem simulation_sum {I J : Type} (inputs : List I) (outputs : List J)
    (source : I → Int) (kernel : I → J → Int) :
    total outputs (simulate inputs source kernel) =
      total inputs (fun i => source i * total outputs (kernel i)) := by
  induction inputs with
  | nil =>
    change total outputs (fun _ => 0) = 0
    induction outputs with
    | nil => rfl
    | cons _ rest ih =>
      change 0 + total rest (fun _ => 0) = 0
      omega
  | cons i rest ih =>
    change total outputs (fun j => source i * kernel i j + simulate rest source kernel j) =
      source i * total outputs (kernel i) +
        total rest (fun k => source k * total outputs (kernel k))
    rw [total_add, ih]
    congr 1
    simpa only [Int.mul_comm] using total_scale outputs (kernel i) (source i)

theorem simulation_mass {I J : Type} (inputs : List I) (outputs : List J)
    (source : I → Int) (kernel : I → J → Int) (denominator : Int)
    (rowMass : ∀ i, total outputs (kernel i) = denominator) :
    total outputs (simulate inputs source kernel) = total inputs source * denominator := by
  rw [simulation_sum]
  simp only [rowMass]
  exact total_scale inputs source denominator

theorem simulation_risk_transfer {T I J : Type} (inputs : List I) (outputs : List J)
    (source : T → I → Int) (target loss : T → J → Int) (kernel : I → J → Int)
    (denominator lossScale epsilon : Int)
    (rowMass : ∀ i, total outputs (kernel i) = denominator)
    (mass : ∀ t, total inputs (source t) = total outputs (target t))
    (lossScaleNonneg : 0 ≤ lossScale)
    (range : ∀ t j, 0 ≤ loss t j ∧ loss t j ≤ lossScale)
    (error : ∀ t, total outputs (fun j =>
      positivePart (simulate inputs (source t) kernel j - target t j * denominator)) ≤ epsilon)
    (t : T) :
    let gap := total outputs (fun j =>
      (simulate inputs (source t) kernel j - target t j * denominator) * loss t j);
    -(epsilon * lossScale) ≤ gap ∧ gap ≤ epsilon * lossScale := by
  intro gap
  let delta := fun j => simulate inputs (source t) kernel j - target t j * denominator
  have balance : total outputs delta = 0 := by
    dsimp [delta]
    rw [total_sub, simulation_mass inputs outputs _ kernel denominator rowMass,
      total_scale, mass]
    omega
  obtain ⟨lower, upper⟩ := bounded_loss outputs delta (loss t) lossScale balance (range t)
  have variation : total outputs (fun j => positivePart (delta j)) ≤ epsilon := error t
  have bound := Int.mul_le_mul_of_nonneg_right variation lossScaleNonneg
  change -(epsilon * lossScale) ≤ total outputs (fun j => delta j * loss t j) ∧
    total outputs (fun j => delta j * loss t j) ≤ epsilon * lossScale
  exact ⟨Int.le_trans (by omega) lower, Int.le_trans upper bound⟩

#print axioms simulation_nonnegative
#print axioms simulation_mass
#print axioms simulation_risk_transfer

private theorem total_zero {I : Type} (rows : List I) :
    total rows (fun _ => 0) = 0 := by
  induction rows with
  | nil => rfl
  | cons _ rest ih =>
    change 0 + total rest (fun _ => 0) = 0
    rw [ih, Int.add_zero]

/-- The score seen by a kernel entry is the weighted source mass on its scored output. -/
def eventScore {T I J : Type} (parameters : List T) (source : T → I → Int)
    (weight : T → Int) (event : T → J → Int) (i : I) (j : J) :=
  total parameters (fun t => weight t * source t i * event t j)

private theorem weighted_simulation_sum {T I J : Type} (parameters : List T)
    (inputs : List I) (outputs : List J) (source : T → I → Int)
    (weight : T → Int) (event : T → J → Int) (kernel : I → J → Int) :
    total parameters (fun t => total outputs (fun j =>
      simulate inputs (source t) kernel j * event t j) * weight t) =
    total inputs (fun i => total outputs (fun j =>
      eventScore parameters source weight event i j * kernel i j)) := by
  induction parameters with
  | nil =>
    change 0 = total inputs (fun i => total outputs (fun j => 0 * kernel i j))
    simp only [Int.zero_mul, total_zero]
  | cons t rest ih =>
    change total outputs (fun j => simulate inputs (source t) kernel j * event t j) *
        weight t + total rest (fun u => total outputs (fun j =>
          simulate inputs (source u) kernel j * event u j) * weight u) = _
    simp only [eventScore] at ih ⊢
    rw [ih]
    have splitScore (i : I) :
        total outputs (fun j => total (t :: rest)
          (fun u => weight u * source u i * event u j) * kernel i j) =
        total outputs (fun j => weight t * source t i * event t j * kernel i j) +
        total outputs (fun j => total rest
          (fun u => weight u * source u i * event u j) * kernel i j) := by
      change total outputs (fun j => (weight t * source t i * event t j + total rest
        (fun u => weight u * source u i * event u j)) * kernel i j) = _
      simp only [Int.add_mul, total_add]
    simp only [splitScore, total_add]
    congr 1
    calc
      _ = total outputs (fun j => simulate inputs (source t) kernel j * (event t j * weight t)) := by
        rw [← total_scale]
        simp only [Int.mul_assoc]
      _ = total outputs (simulate inputs (source t)
          (fun i j => kernel i j * (event t j * weight t))) := by
        apply congrArg (total outputs)
        funext j
        unfold simulate
        rw [← total_scale]
        simp only [Int.mul_assoc]
      _ = _ := by
        rw [simulation_sum]
        apply congrArg (total inputs)
        funext i
        rw [Int.mul_comm (source t i), ← total_scale]
        simp only [Int.mul_left_comm, Int.mul_comm]

/-- Weighted events and row-wise score caps give a lower bound for any kernel. -/
theorem deficiency_event_lower {T I J : Type} (parameters : List T) (inputs : List I)
    (outputs : List J) (source : T → I → Int) (target : T → J → Int)
    (weight : T → Int) (event : T → J → Int) (cap : I → Int)
    (kernel : I → J → Int) (denominator epsilon : Int)
    (rowMass : ∀ i, total outputs (kernel i) = denominator)
    (nonnegKernel : ∀ i j, 0 ≤ kernel i j)
    (mass : ∀ t, total inputs (source t) = total outputs (target t))
    (nonnegWeight : ∀ t, 0 ≤ weight t)
    (eventRange : ∀ t j, 0 ≤ event t j ∧ event t j ≤ 1)
    (scoreCap : ∀ i j, eventScore parameters source weight event i j ≤ cap i)
    (error : ∀ t, total outputs (fun j =>
      positivePart (simulate inputs (source t) kernel j - target t j * denominator)) ≤ epsilon) :
    (total parameters (fun t => total outputs (fun j => target t j * event t j) *
        weight t) - total inputs cap) * denominator ≤ total parameters weight * epsilon := by
  have risk := total_mono parameters
    (fun t => -(epsilon * 1) * weight t)
    (fun t => total outputs (fun j =>
      (simulate inputs (source t) kernel j - target t j * denominator) * event t j) * weight t)
    (fun t => Int.mul_le_mul_of_nonneg_right
      (simulation_risk_transfer inputs outputs source target event kernel denominator 1 epsilon
        rowMass mass (by decide) eventRange error t).1 (nonnegWeight t))
  have capBound := total_mono inputs
    (fun i => total outputs (fun j => eventScore parameters source weight event i j * kernel i j))
    (fun i => cap i * denominator) (fun i => by
      have h := total_mono outputs _ _
        (fun j => Int.mul_le_mul_of_nonneg_right (scoreCap i j) (nonnegKernel i j))
      simpa only [Int.mul_comm (cap i), total_scale, rowMass] using h)
  have riskExpand (t : T) : total outputs (fun j =>
        (simulate inputs (source t) kernel j - target t j * denominator) * event t j) * weight t =
      total outputs (fun j => simulate inputs (source t) kernel j * event t j) * weight t -
      (total outputs (fun j => target t j * event t j) * weight t) * denominator := by
    simp only [Int.sub_mul, total_sub]
    congr 1
    have h : total outputs (fun j => target t j * denominator * event t j) =
        total outputs (fun j => target t j * event t j) * denominator := by
      rw [← total_scale]
      simp only [Int.mul_left_comm, Int.mul_comm]
    rw [h]
    simp only [Int.mul_left_comm, Int.mul_comm]
  simp only [riskExpand, total_sub, total_scale, Int.mul_one] at risk
  rw [weighted_simulation_sum] at risk
  rw [total_scale] at capBound
  rw [Int.sub_mul]
  have neg : total parameters weight * (-epsilon) =
      -(total parameters weight * epsilon) := Int.mul_neg _ _
  rw [show (fun t => -epsilon * weight t) = (fun t => weight t * (-epsilon)) from
    funext (fun t => Int.mul_comm _ _), total_scale, neg] at risk
  omega

/-- Matching an attained upper bound with the event lower bound excludes every smaller error. -/
theorem matching_deficiency_bound (lower weight attainedDen attainedError candidateDen candidateError : Int)
    (positiveWeight : 0 < weight)
    (matched : lower * attainedDen = weight * attainedError)
    (candidateBound : lower * candidateDen ≤ weight * candidateError)
    (positiveDen : 0 < attainedDen) :
    attainedError * candidateDen ≤ candidateError * attainedDen := by
  have upper := Int.mul_le_mul_of_nonneg_right candidateBound (Int.le_of_lt positiveDen)
  have eq := congrArg (fun n : Int => n * candidateDen) matched
  have ordered : (attainedError * candidateDen) * weight ≤
      (candidateError * attainedDen) * weight := by
    rw [Int.mul_assoc, Int.mul_comm candidateDen weight, ← Int.mul_assoc,
      Int.mul_comm attainedError weight, ← eq]
    simpa only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using upper
  exact Int.le_of_mul_le_mul_right ordered positiveWeight

/-- One source observation loses the parameter. Targets are distinct point masses. -/
theorem binary_erasure_lower (left right epsilon : Int)
    (nonnegative : 0 ≤ left ∧ 0 ≤ right)
    (error : ∀ t : Bool, total [false, true] (fun j =>
      positivePart (simulate [()] (fun _ => 1) (fun _ b => if b then right else left) j -
        (if t = j then 1 else 0) * (left + right))) ≤ epsilon) :
    left + right ≤ 2 * epsilon := by
  let source : Bool → Unit → Int := fun _ _ => 1
  let target : Bool → Bool → Int := fun t j => if t = j then 1 else 0
  let kernel : Unit → Bool → Int := fun _ j => if j then right else left
  have bound := deficiency_event_lower [false, true] [()] [false, true] source target
    (fun _ => 1) target (fun _ => 1) kernel (left + right) epsilon
    (fun _ => by simp [total, kernel])
    (fun _ (j : Bool) => by
      cases j
      · exact nonnegative.1
      · exact nonnegative.2)
    (fun t => by cases t <;> decide)
    (fun _ => by decide) (fun t j => by cases t <;> cases j <;> decide)
    (fun i j => by cases i; cases j <;> decide) error
  have leftScore : total [false, true] (fun t =>
      total [false, true] (fun j => target t j * target t j) * 1) -
      total [()] (fun _ => 1) = 1 := by decide
  have weightSum : total [false, true] (fun _ => 1) = 2 := by decide
  rw [leftScore, weightSum, Int.one_mul] at bound
  exact bound

theorem binary_erasure_attainment (t : Bool) :
    total [false, true] (fun j =>
      positivePart (simulate [()] (fun _ => 1) (fun _ _ => 1) j -
        (if t = j then 1 else 0) * 2)) = 1 := by
  cases t <;> decide

#print axioms deficiency_event_lower
#print axioms matching_deficiency_bound
#print axioms binary_erasure_lower
#print axioms binary_erasure_attainment

def absoluteSlack (difference : Int) : Int := max difference (-difference)

/-- The two linear inequalities give the least admissible coordinate slack. -/
theorem absolute_slack_le_iff (difference slack : Int) :
    absoluteSlack difference ≤ slack ↔
      difference ≤ slack ∧ -difference ≤ slack := by
  unfold absoluteSlack
  constructor
  · intro bound
    exact ⟨Int.le_trans (Int.le_max_left _ _) bound, Int.le_trans (Int.le_max_right _ _) bound⟩
  · intro bounds
    exact Int.max_le.mpr bounds

/-- The primal inequalities certify a uniform half-L1 bound on the original experiments. -/
theorem simulation_slack_sound {T I J : Type} (inputs : List I) (outputs : List J)
    (source : T → I → Int) (target slack : T → J → Int) (kernel : I → J → Int)
    (denominator epsilon : Int)
    (rowMass : ∀ i, total outputs (kernel i) = denominator)
    (mass : ∀ t, total inputs (source t) = total outputs (target t))
    (upper : ∀ t j, simulate inputs (source t) kernel j - target t j * denominator ≤ slack t j)
    (lower : ∀ t j, -(simulate inputs (source t) kernel j - target t j * denominator) ≤ slack t j)
    (budget : ∀ t, total outputs (slack t) ≤ 2 * epsilon) :
    ∀ t, total outputs (fun j =>
      positivePart (simulate inputs (source t) kernel j - target t j * denominator)) ≤ epsilon := by
  intro t
  let delta := fun j => simulate inputs (source t) kernel j - target t j * denominator
  have balance : total outputs delta = 0 := by
    dsimp [delta]
    rw [total_sub, simulation_mass inputs outputs _ kernel denominator rowMass,
      total_scale, mass]
    omega
  have exactL1 := balanced_mass_is_half_l1 outputs delta balance
  have bounded := total_mono outputs (fun j => absoluteSlack (delta j)) (slack t)
    (fun j => (absolute_slack_le_iff _ _).mpr ⟨upper t j, lower t j⟩)
  change total outputs (fun j => positivePart (delta j)) ≤ epsilon
  unfold absoluteSlack at bounded
  have limit := Int.le_trans bounded (budget t)
  omega

/-- Absolute discrepancies furnish primal slack variables for every feasible kernel. -/
theorem simulation_slack_complete {T I J : Type} (inputs : List I) (outputs : List J)
    (source : T → I → Int) (target : T → J → Int) (kernel : I → J → Int)
    (denominator epsilon : Int)
    (rowMass : ∀ i, total outputs (kernel i) = denominator)
    (mass : ∀ t, total inputs (source t) = total outputs (target t))
    (error : ∀ t, total outputs (fun j =>
      positivePart (simulate inputs (source t) kernel j - target t j * denominator)) ≤ epsilon) :
    ∃ slack : T → J → Int,
      (∀ t j, simulate inputs (source t) kernel j - target t j * denominator ≤ slack t j) ∧
      (∀ t j, -(simulate inputs (source t) kernel j - target t j * denominator) ≤ slack t j) ∧
      (∀ t, total outputs (slack t) ≤ 2 * epsilon) := by
  let delta := fun t j => simulate inputs (source t) kernel j - target t j * denominator
  let slack := fun t j => absoluteSlack (delta t j)
  refine ⟨slack, ?_, ?_, ?_⟩
  · intro t j
    exact ((absolute_slack_le_iff _ _).mp (Int.le_refl (slack t j))).1
  · intro t j
    exact ((absolute_slack_le_iff _ _).mp (Int.le_refl (slack t j))).2
  · intro t
    have balance : total outputs (delta t) = 0 := by
      dsimp [delta]
      rw [total_sub, simulation_mass inputs outputs _ kernel denominator rowMass,
        total_scale, mass]
      omega
    have exactL1 := balanced_mass_is_half_l1 outputs (delta t) balance
    have bound : total outputs (fun j => positivePart (delta t j)) ≤ epsilon := error t
    change total outputs (fun j => max (delta t j) (-delta t j)) ≤ 2 * epsilon
    omega

#print axioms absolute_slack_le_iff
#print axioms simulation_slack_sound
#print axioms simulation_slack_complete

/-- Turning a linear inequality into equality with a nonnegative surplus. -/
theorem nonnegative_surplus_iff (value bound : Int) :
    value ≤ bound ↔ ∃ surplus : Int, 0 ≤ surplus ∧ value + surplus = bound := by
  constructor
  · intro h
    exact ⟨bound - value, by omega, by omega⟩
  · rintro ⟨surplus, h, eq⟩
    omega

/-- A standard-form dual numerator bounds every primal numerator at its own scale. -/
theorem standard_weak_duality_scaled {I J : Type} (rows : List I) (columns : List J)
    (matrix : I → J → Int) (rhs dual : I → Int) (cost primal : J → Int)
    (primalScale dualScale : Int)
    (nonnegative : ∀ j, 0 ≤ primal j)
    (primalRows : ∀ i, total columns (fun j => matrix i j * primal j) =
      rhs i * primalScale)
    (dualColumns : ∀ j, total rows (fun i => matrix i j * dual i) ≤ cost j * dualScale) :
    total rows (fun i => rhs i * dual i) * primalScale ≤
      total columns (fun j => cost j * primal j) * dualScale := by
  calc
    _ = total rows (fun i => total columns (fun j => matrix i j * primal j) * dual i) := by
      rw [← total_scale]
      apply congrArg (total rows)
      funext i
      rw [primalRows]
      simp only [Int.mul_left_comm, Int.mul_comm]
    _ = total columns (fun j => total rows (fun i => matrix i j * dual i) * primal j) := by
      change total rows (fun i => total columns (fun j => matrix i j * primal j) * dual i) = _
      have commute (i : I) : total columns (fun j => matrix i j * primal j) * dual i =
          simulate columns primal (fun j i => matrix i j * dual i) i := by
        rw [← total_scale]
        unfold simulate
        simp only [Int.mul_left_comm, Int.mul_comm]
      simp only [commute]
      rw [simulation_sum]
      simp only [Int.mul_comm (primal _)]
    _ ≤ total columns (fun j => (cost j * dualScale) * primal j) :=
      total_mono columns _ _ (fun j =>
        Int.mul_le_mul_of_nonneg_right (dualColumns j) (nonnegative j))
    _ = _ := by
      rw [← total_scale]
      simp only [Int.mul_left_comm, Int.mul_comm]

/-- A feasible primal matching the dual value cannot be improved by another scaled primal. -/
theorem standard_zero_gap_optimal_scaled (value candidate primalScale dualScale
    candidateScale dualValue : Int) (dualPositive : 0 < dualScale)
    (primalNonnegative : 0 ≤ primalScale)
    (matched : dualValue * primalScale = value * dualScale)
    (lower : dualValue * candidateScale ≤ candidate * dualScale) :
    value * candidateScale ≤ candidate * primalScale := by
  have comparison := Int.mul_le_mul_of_nonneg_right lower primalNonnegative
  have scaled : (value * candidateScale) * dualScale ≤
      (candidate * primalScale) * dualScale := by
    rw [Int.mul_assoc value, Int.mul_comm candidateScale dualScale, ← Int.mul_assoc value, ← matched]
    simpa only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using comparison
  exact Int.le_of_mul_le_mul_right scaled dualPositive

#print axioms nonnegative_surplus_iff
#print axioms standard_weak_duality_scaled
#print axioms standard_zero_gap_optimal_scaled

/-- A successful replay binds a feasible candidate and a matching dual witness. -/
def scaledCertificateValid {I J : Type} (rows : List I) (columns : List J)
    (matrix : I → J → Int) (rhs dual : I → Int) (cost primal : J → Int)
    (primalScale dualScale : Int) : Prop :=
  0 < primalScale ∧ 0 < dualScale ∧
  (∀ j, 0 ≤ primal j) ∧
  (∀ i, total columns (fun j => matrix i j * primal j) = rhs i * primalScale) ∧
  (∀ j, total rows (fun i => matrix i j * dual i) ≤ cost j * dualScale) ∧
  total rows (fun i => rhs i * dual i) * primalScale =
    total columns (fun j => cost j * primal j) * dualScale

theorem replayed_candidate_optimal {I J : Type} (rows : List I) (columns : List J)
    (matrix : I → J → Int) (rhs dual : I → Int) (cost primal candidate : J → Int)
    (primalScale dualScale candidateScale : Int)
    (accepted : scaledCertificateValid rows columns matrix rhs dual cost primal primalScale dualScale)
    (candidateNonneg : ∀ j, 0 ≤ candidate j)
    (candidateRows : ∀ i, total columns (fun j => matrix i j * candidate j) =
      rhs i * candidateScale) :
    total columns (fun j => cost j * primal j) * candidateScale ≤
      total columns (fun j => cost j * candidate j) * primalScale := by
  obtain ⟨primalPositive, dualPositive, _, _, dualColumns, matched⟩ := accepted
  exact standard_zero_gap_optimal_scaled _ _ _ _ _ _ dualPositive (Int.le_of_lt primalPositive)
    matched (standard_weak_duality_scaled rows columns matrix rhs dual cost candidate
      candidateScale dualScale candidateNonneg candidateRows dualColumns)

/-- Each available pivot consumes one unit of the shared budget. -/
def spendPivots : Nat → Nat → Option Nat
  | 0, remaining => some remaining
  | _ + 1, 0 => none
  | used + 1, remaining + 1 => spendPivots used remaining

theorem pivot_budget_exact (used available remaining : Nat) :
    spendPivots used available = some remaining ↔ used + remaining = available := by
  induction used generalizing available with
  | zero => simp [spendPivots, eq_comm]
  | succ used ih =>
    cases available with
    | zero => simp [spendPivots]
    | succ available =>
      rw [spendPivots, ih]
      constructor <;> intro h <;> omega

/-- A uniform bound equal to the supplied total mass is feasible for every kernel. -/
theorem simulation_error_le_mass {I J : Type} (inputs : List I) (outputs : List J)
    (source : I → Int) (target : J → Int) (kernel : I → J → Int)
    (denominator : Int) (nonnegDen : 0 ≤ denominator)
    (nonnegSource : ∀ i, 0 ≤ source i) (nonnegTarget : ∀ j, 0 ≤ target j)
    (nonnegKernel : ∀ i j, 0 ≤ kernel i j)
    (rowMass : ∀ i, total outputs (kernel i) = denominator) :
    total outputs (fun j =>
      positivePart (simulate inputs source kernel j - target j * denominator)) ≤
      total inputs source * denominator := by
  rw [← simulation_mass inputs outputs source kernel denominator rowMass]
  apply total_mono
  intro j
  unfold positivePart
  apply Int.max_le.mpr
  have h := Int.mul_nonneg (nonnegTarget j) nonnegDen
  exact ⟨by omega, simulation_nonnegative inputs source kernel nonnegSource nonnegKernel j⟩

#print axioms replayed_candidate_optimal
#print axioms pivot_budget_exact
#print axioms simulation_error_le_mass

def composeKernel {I J K : Type} (middle : List J) (first : I → J → Int)
    (second : J → K → Int) (i : I) : K → Int :=
  simulate middle (first i) second

theorem compose_kernel_stochastic {I J K : Type} (middle : List J) (outputs : List K)
    (first : I → J → Int) (second : J → K → Int) (d₁ d₂ : Int)
    (nonnegFirst : ∀ i j, 0 ≤ first i j) (nonnegSecond : ∀ j k, 0 ≤ second j k)
    (rowsFirst : ∀ i, total middle (first i) = d₁)
    (rowsSecond : ∀ j, total outputs (second j) = d₂) :
    (∀ i k, 0 ≤ composeKernel middle first second i k) ∧
      (∀ i, total outputs (composeKernel middle first second i) = d₁ * d₂) := by
  exact ⟨fun i k => simulation_nonnegative middle (first i) second (nonnegFirst i) nonnegSecond k,
    fun i => by
      unfold composeKernel
      rw [simulation_mass middle outputs _ second d₂ rowsSecond, rowsFirst]⟩

theorem simulation_composes {I J K : Type} (inputs : List I) (middle : List J)
    (source : I → Int) (first : I → J → Int) (second : J → K → Int) (k : K) :
    simulate inputs source (composeKernel middle first second) k =
      simulate middle (simulate inputs source first) second k := by
  have single (i : I) : source i * composeKernel middle first second i k =
      total middle (fun j => source i * (first i j * second j k)) := by
    unfold composeKernel simulate
    rw [Int.mul_comm (source i), ← total_scale]
    simp only [Int.mul_comm (source i)]
  change total inputs (fun i => source i * composeKernel middle first second i k) = _
  simp only [single]
  have h := simulation_sum inputs middle source (fun i j => first i j * second j k)
  have finish (j : J) :
      simulate inputs source (fun i j => first i j * second j k) j =
        simulate inputs source first j * second j k := by
    unfold simulate
    rw [← total_scale]
    simp only [Int.mul_assoc]
  have factor (i : I) :
      source i * total middle (fun j => first i j * second j k) =
        total middle (fun j => source i * (first i j * second j k)) := single i
  change _ = total middle (fun j => simulate inputs source first j * second j k)
  change total middle (fun j => simulate inputs source
    (fun i j => first i j * second j k) j) = _ at h
  simp only [finish, factor] at h
  exact h.symm

def positiveMass {I : Type} (indices : List I) (delta : I → Int) : Int :=
  total indices (fun i => positivePart (delta i))

theorem simulation_contracts_positive_mass {I J : Type} (inputs : List I) (outputs : List J)
    (delta : I → Int) (kernel : I → J → Int) (denominator : Int)
    (nonneg : ∀ i j, 0 ≤ kernel i j)
    (rowMass : ∀ i, total outputs (kernel i) = denominator) :
    positiveMass outputs (simulate inputs delta kernel) ≤ positiveMass inputs delta * denominator := by
  let positive := fun i => positivePart (delta i)
  change total outputs (fun j => positivePart (simulate inputs delta kernel j)) ≤ _
  rw [show positiveMass inputs delta = total inputs positive from rfl,
    ← simulation_mass inputs outputs positive kernel denominator rowMass]
  apply total_mono
  intro j
  unfold positivePart
  apply Int.max_le.mpr
  exact ⟨total_mono inputs _ _ (fun i =>
    Int.mul_le_mul_of_nonneg_right (Int.le_max_left _ _) (nonneg i j)),
    simulation_nonnegative inputs positive kernel (fun i => Int.le_max_right _ _) nonneg j⟩

private theorem positiveMass_add_scaled_le {I : Type} (indices : List I)
    (f g : I → Int) (scale : Int) (nonnegative : 0 ≤ scale) :
    positiveMass indices (fun i => f i + g i * scale) ≤
      positiveMass indices f + positiveMass indices g * scale := by
  unfold positiveMass
  rw [← total_scale, ← total_add]
  apply total_mono
  intro i
  change positivePart (f i + g i * scale) ≤ positivePart (f i) + positivePart (g i) * scale
  have bound := Int.mul_le_mul_of_nonneg_right (Int.le_max_left (g i) 0) nonnegative
  have zero := Int.mul_nonneg (Int.le_max_right (g i) 0) nonnegative
  unfold positivePart
  exact Int.max_le.mpr ⟨Int.add_le_add (Int.le_max_left _ _) bound,
    Int.add_nonneg (Int.le_max_right _ _) zero⟩

theorem composed_error_bound {I J K : Type} (inputs : List I) (middle : List J)
    (outputs : List K) (source : I → Int) (intermediate : J → Int) (target : K → Int)
    (first : I → J → Int) (second : J → K → Int) (d₁ d₂ e₁ e₂ : Int)
    (denFirst : 0 ≤ d₁) (denSecond : 0 ≤ d₂)
    (nonneg : ∀ j k, 0 ≤ second j k)
    (rowsSecond : ∀ j, total outputs (second j) = d₂)
    (firstBound : positiveMass middle (fun j =>
      simulate inputs source first j - intermediate j * d₁) ≤ e₁)
    (secondBound : positiveMass outputs (fun k =>
      simulate middle intermediate second k - target k * d₂) ≤ e₂) :
    positiveMass outputs (fun k =>
      simulate inputs source (composeKernel middle first second) k - target k * (d₁ * d₂)) ≤
      e₁ * d₂ + e₂ * d₁ := by
  let delta₁ := fun j => simulate inputs source first j - intermediate j * d₁
  let delta₂ := fun k => simulate middle intermediate second k - target k * d₂
  have split (k : K) :
      simulate inputs source (composeKernel middle first second) k - target k * (d₁ * d₂) =
        simulate middle delta₁ second k + delta₂ k * d₁ := by
    rw [simulation_composes]
    unfold delta₂
    have firstResidual : simulate middle delta₁ second k =
        simulate middle (simulate inputs source first) second k -
          simulate middle intermediate second k * d₁ := by
      unfold simulate delta₁
      simp only [Int.sub_mul, total_sub]
      congr 1
      rw [← total_scale]
      simp only [Int.mul_left_comm, Int.mul_comm]
    rw [firstResidual, Int.sub_mul]
    rw [Int.mul_assoc (target k), Int.mul_comm d₂ d₁]
    omega
  simp only [split]
  have contract := simulation_contracts_positive_mass middle outputs delta₁ second d₂
    nonneg rowsSecond
  have loss₁ := Int.le_trans contract
    (Int.mul_le_mul_of_nonneg_right firstBound denSecond)
  have loss₂ := Int.mul_le_mul_of_nonneg_right secondBound denFirst
  exact Int.le_trans (positiveMass_add_scaled_le outputs
    (simulate middle delta₁ second) delta₂ d₁ denFirst) (Int.add_le_add loss₁ loss₂)

#print axioms compose_kernel_stochastic
#print axioms simulation_composes
#print axioms simulation_contracts_positive_mass
#print axioms composed_error_bound

/-- Dual residual prices become a payoff numerator within its prior weight. -/
theorem dual_prices_bounded_payoff (a b t : Int)
    (aNonpos : a ≤ 0) (bNonpos : b ≤ 0) (slackColumn : t ≤ a + b) :
    0 ≤ a - b - t ∧ a - b - t ≤ -2 * t := by
  exact ⟨by omega, by omega⟩

/-- Shifting payoffs by a parameter-specific constant preserves score gaps. -/
theorem common_mass_payoff_shift {T I : Type} (parameters : List T) (outcomes : List I)
    (p q payoff : T → I → Int) (shift : T → Int)
    (mass : ∀ t, total outcomes (p t) = total outcomes (q t)) :
    total parameters (fun t => total outcomes (fun j => p t j * (payoff t j + shift t))) -
      total parameters (fun t => total outcomes (fun j => q t j * (payoff t j + shift t))) =
    total parameters (fun t => total outcomes (fun j => p t j * payoff t j)) -
      total parameters (fun t => total outcomes (fun j => q t j * payoff t j)) := by
  simp only [Int.mul_add, total_add, total_scale, mass]
  omega

/-- A feasible kernel upper bounds the payoff advantage of the target identity rule. -/
theorem decision_payoff_gap_le {T I J : Type} (parameters : List T) (inputs : List I)
    (outputs : List J) (source : T → I → Int) (target payoff : T → J → Int)
    (kernel : I → J → Int) (weight : T → Int) (denominator epsilon : Int)
    (rowMass : ∀ i, total outputs (kernel i) = denominator)
    (mass : ∀ t, total inputs (source t) = total outputs (target t))
    (weightNonneg : ∀ t, 0 ≤ weight t)
    (range : ∀ t j, 0 ≤ payoff t j ∧ payoff t j ≤ weight t)
    (error : ∀ t, positiveMass outputs (fun j =>
      simulate inputs (source t) kernel j - target t j * denominator) ≤ epsilon) :
    total parameters (fun t => total outputs (fun j =>
      (target t j * denominator - simulate inputs (source t) kernel j) * payoff t j)) ≤
      epsilon * total parameters weight := by
  rw [Int.mul_comm epsilon, ← total_scale]
  apply total_mono
  intro t
  let delta := fun j => simulate inputs (source t) kernel j - target t j * denominator
  have balance : total outputs delta = 0 := by
    dsimp [delta]
    rw [total_sub, simulation_mass inputs outputs _ kernel denominator rowMass, total_scale, mass]
    omega
  have negative := (bounded_loss outputs delta (payoff t) (weight t) balance (range t)).1
  have bound := Int.mul_le_mul_of_nonneg_right (error t) (weightNonneg t)
  have flip (k : J) :
      (target t k * denominator - simulate inputs (source t) kernel k) * payoff t k =
        delta k * payoff t k * (-1) := by
    unfold delta
    simp only [Int.sub_mul, Int.mul_neg, Int.mul_one]
    omega
  simp only [flip, total_scale]
  rw [Int.mul_neg, Int.mul_one]
  rw [Int.mul_comm (weight t)]
  change -(positiveMass outputs delta * weight t) ≤
    total outputs (fun k => delta k * payoff t k) at negative
  change positiveMass outputs delta * weight t ≤ epsilon * weight t at bound
  omega

/-- The kernel-column inequalities bound each deterministic source rule by the dual. -/
theorem decision_dual_lower {T I J : Type} (parameters : List T) (inputs : List I)
    (outputs : List J) (source : T → I → Int) (target a b : T → J → Int)
    (rowPrice : I → Int) (rule : I → J)
    (column : ∀ i j, rowPrice i +
      total parameters (fun t => source t i * (a t j - b t j)) ≤ 0) :
    total inputs rowPrice +
        total parameters (fun t => total outputs (fun j => target t j * (a t j - b t j))) ≤
      total parameters (fun t => total outputs (fun j => target t j * (a t j - b t j))) -
        total inputs (fun i => total parameters (fun t => source t i * (a t (rule i) - b t (rule i)))) := by
  have h := total_mono inputs
    (fun i => rowPrice i + total parameters
      (fun t => source t i * (a t (rule i) - b t (rule i))))
    (fun _ => 0) (fun i => column i (rule i))
  rw [total_add, total_zero] at h
  omega

#print axioms dual_prices_bounded_payoff
#print axioms common_mass_payoff_shift
#print axioms decision_payoff_gap_le
#print axioms decision_dual_lower

/-- A weighted sum of balanced absolute residuals is twice weighted variation. -/
theorem prior_slack_iff {T I : Type} (parameters : List T) (outputs : List I)
    (delta : T → I → Int) (weight : T → Int) (epsilon : Int)
    (balanced : ∀ t, total outputs (delta t) = 0)
    (nonneg : ∀ t, 0 ≤ weight t) :
    (∃ slack : T → I → Int, (∀ t j, absoluteSlack (delta t j) ≤ slack t j) ∧
      total parameters (fun t => total outputs (slack t) * weight t) ≤ 2 * epsilon) ↔
    total parameters (fun t => positiveMass outputs (delta t) * weight t) ≤ epsilon := by
  have each (t : T) : total outputs (fun j => absoluteSlack (delta t j)) * weight t =
      (positiveMass outputs (delta t) * weight t) * 2 := by
    have h := balanced_mass_is_half_l1 outputs (delta t) (balanced t)
    change 2 * positiveMass outputs (delta t) =
      total outputs (fun j => absoluteSlack (delta t j)) at h
    rw [← h]
    simp only [Int.mul_assoc, Int.mul_comm]
  have aggregate : total parameters (fun t => total outputs
      (fun j => absoluteSlack (delta t j)) * weight t) =
      total parameters (fun t => positiveMass outputs (delta t) * weight t) * 2 := by
    simp only [each, total_scale]
  constructor
  · rintro ⟨slack, covers, budget⟩
    have h := total_mono parameters
      (fun t => total outputs (fun j => absoluteSlack (delta t j)) * weight t)
      (fun t => total outputs (slack t) * weight t)
      (fun t => Int.mul_le_mul_of_nonneg_right (total_mono outputs _ _ (covers t)) (nonneg t))
    rw [aggregate] at h
    omega
  · intro h
    refine ⟨fun t j => absoluteSlack (delta t j), fun _ _ => Int.le_refl _, ?_⟩
    rw [aggregate]
    omega

/-- The mean simulation error of a kernel cannot exceed its uniform allowance. -/
theorem prior_error_le_uniform {T I : Type} (parameters : List T) (outputs : List I)
    (delta : T → I → Int) (weight : T → Int) (epsilon : Int)
    (nonneg : ∀ t, 0 ≤ weight t) (uniform : ∀ t, positiveMass outputs (delta t) ≤ epsilon) :
    total parameters (fun t => positiveMass outputs (delta t) * weight t) ≤
      total parameters weight * epsilon := by
  rw [← total_scale]
  exact total_mono parameters _ _ (fun t => by
    rw [Int.mul_comm (weight t)]
    exact Int.mul_le_mul_of_nonneg_right (uniform t) (nonneg t))

/-- The shared budget dual price gives a payoff bounded by the original prior weight. -/
theorem fixed_prior_payoff_range (a b budget weight scale : Int)
    (aNonpos : a ≤ 0) (bNonpos : b ≤ 0)
    (slackColumn : budget * weight ≤ a + b)
    (errorColumn : -2 * budget ≤ scale) (weightNonneg : 0 ≤ weight) :
    0 ≤ a - b - budget * weight ∧ a - b - budget * weight ≤ scale * weight := by
  obtain ⟨lower, upper⟩ := dual_prices_bounded_payoff a b (budget * weight)
    aNonpos bNonpos slackColumn
  have bound := Int.mul_le_mul_of_nonneg_right errorColumn weightNonneg
  rw [Int.mul_assoc] at bound
  exact ⟨lower, Int.le_trans upper bound⟩

/-- Binary erasure has optimum weighted error equal to the smaller prior weight. -/
theorem binary_prior_mass_lower (w₀ w₁ left right : Int)
    (nonnegative : 0 ≤ left ∧ 0 ≤ right) :
    min w₀ w₁ * (left + right) ≤ w₀ * right + w₁ * left := by
  rw [Int.mul_add]
  have bound₀ := Int.mul_le_mul_of_nonneg_right (Int.min_le_left w₀ w₁) nonnegative.2
  have bound₁ := Int.mul_le_mul_of_nonneg_right (Int.min_le_right w₀ w₁) nonnegative.1
  omega

theorem binary_prior_mass_attains (w₀ w₁ denominator : Int) :
    (if w₀ ≤ w₁ then w₀ * denominator else w₁ * denominator) =
      min w₀ w₁ * denominator := by
  split
  next h => rw [Int.min_eq_left h]
  next h => rw [Int.min_eq_right (by omega)]

#print axioms prior_slack_iff
#print axioms prior_error_le_uniform
#print axioms fixed_prior_payoff_range
#print axioms binary_prior_mass_lower
#print axioms binary_prior_mass_attains

/-- Weights from the uniform budget prices satisfy the shared-budget dual columns. -/
theorem least_favorable_dual_columns (a b price padding : Int)
    (aNonpos : a ≤ 0) (bNonpos : b ≤ 0)
    (slackColumn : price ≤ a + b) (paddingNonneg : 0 ≤ padding) :
    let weight := -2 * price + padding
    0 ≤ weight ∧ -weight ≤ 2 * a + 2 * b := by
  dsimp
  exact ⟨by omega, by omega⟩

/-- Weighting the original budget rows supplies the new primal budget row. -/
theorem least_favorable_primal_budget {T : Type} (parameters : List T)
    (slack surplus weight : T → Int) (error : Int)
    (row : ∀ t, slack t + surplus t = 2 * error) :
    total parameters (fun t => slack t * weight t) +
      total parameters (fun t => surplus t * weight t) =
        2 * (error * total parameters weight) := by
  rw [← total_add]
  have h : (fun t => slack t * weight t + surplus t * weight t) =
      (fun t => weight t * (2 * error)) := by
    funext t
    rw [← Int.add_mul, row, Int.mul_comm]
  rw [h, total_scale]
  simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

/-- With weights summing to the old dual scale, matching objectives are preserved. -/
theorem least_favorable_zero_gap (error primalScale dual dualScale mass : Int)
    (matched : dual * primalScale = error * dualScale) :
    (2 * dual) * primalScale = (error * dualScale) * 2 ∧
      (error * dualScale) * (primalScale * mass) =
        error * (primalScale * mass * dualScale) := by
  constructor
  · rw [Int.mul_assoc, matched, Int.mul_comm]
  · simp only [Int.mul_left_comm, Int.mul_comm]

#print axioms least_favorable_dual_columns
#print axioms least_favorable_primal_budget
#print axioms least_favorable_zero_gap

/-- A task constant on the observations identified by a report has an exact
    decoder wherever a representative of each report is supplied. -/
theorem report_task_recovers {I J A : Type} (report : I → J) (task : I → A)
    (representative : J → I) (inFiber : ∀ i, report (representative (report i)) = report i)
    (fiber : ∀ i i', report i = report i' → task i = task i') :
    ∀ i, task (representative (report i)) = task i :=
  fun i => fiber _ _ (inFiber i)

def compressionTask (observation : Fin 4) : Bool :=
  2 ≤ observation.val

def compressionReport : Fin 4 → Bool := compressionTask

def compressionDecoder (report : Bool) : Bool := report

theorem compression_nonconstant_task :
    (∀ observation, compressionDecoder (compressionReport observation) =
       compressionTask observation) ∧
    compressionTask 0 ≠ compressionTask 2 := by
  exact ⟨fun _ => rfl, by decide⟩

/-- If a stochastic recovery works on every point observation, reports are injective. -/
theorem point_recovery_forces_injective {I J : Type} (report : I → J)
    [DecidableEq I] (recovery : J → I → Int) (denominator : Int) (positive : 0 < denominator)
    (exact : ∀ i j, recovery (report i) j = if j = i then denominator else 0)
    {i i' : I} (collision : report i = report i') : i = i' := by
  by_cases same : i = i'
  · exact same
  · have first := exact i i
    have second := exact i' i
    simp [collision] at first
    simp [same, first] at second
    omega

/-- Parameters 0 and 1 give the same compressed observation.
    Their fine observations remain distinct even with two more target outputs. -/
theorem compression_reverse_lower (kernel : Bool → Fin 4 → Int)
    (denominator epsilon : Int)
    (nonneg : ∀ j, 0 ≤ kernel false j)
    (row : total ([0, 1, 2, 3] : List (Fin 4)) (kernel false) = denominator)
    (error : ∀ t : Bool, positiveMass ([0, 1, 2, 3] : List (Fin 4)) (fun j =>
      kernel false j - (if j = (if t then 1 else 0) then denominator else 0)) ≤ epsilon) :
    denominator ≤ 2 * epsilon := by
  have h₀ := error false
  have h₁ := error true
  have k0 := nonneg 0
  have k1 := nonneg 1
  have k2 := nonneg 2
  have k3 := nonneg 3
  have not01 : (0 : Fin 4) ≠ 1 := by decide
  have not10 : (1 : Fin 4) ≠ 0 := by decide
  have not20 : (2 : Fin 4) ≠ 0 := by decide
  have not21 : (2 : Fin 4) ≠ 1 := by decide
  have not30 : (3 : Fin 4) ≠ 0 := by decide
  have not31 : (3 : Fin 4) ≠ 1 := by decide
  simp only [positiveMass, total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Bool.false_eq_true, ite_false, ite_true, not01, not10, not20, not21, not30, not31,
    Int.sub_zero, positivePart] at h₀ h₁
  change kernel false 0 + (kernel false 1 + (kernel false 2 +
    (kernel false 3 + 0))) = denominator at row
  omega

def compressionRecoveryNumerator (report : Bool) (j : Fin 4) : Int :=
  if report = compressionReport j then 1 else 0

theorem compression_recovery_stochastic (report : Bool) :
    (∀ j, 0 ≤ compressionRecoveryNumerator report j) ∧
    total ([0, 1, 2, 3] : List (Fin 4)) (compressionRecoveryNumerator report) = 2 := by
  constructor
  · intro j
    unfold compressionRecoveryNumerator
    split <;> decide
  · cases report <;> decide

theorem compression_reverse_attains (observation : Fin 4) :
    positiveMass ([0, 1, 2, 3] : List (Fin 4)) (fun j =>
      compressionRecoveryNumerator (compressionReport observation) j -
        (if j = observation then 2 else 0)) = 1 := by
  have range := observation.isLt
  have val : observation.val = 0 ∨ observation.val = 1 ∨
      observation.val = 2 ∨ observation.val = 3 := by omega
  rcases val with v | v | v | v
  · have h : observation = 0 := Fin.ext v
    subst observation
    decide
  · have h : observation = 1 := Fin.ext v
    subst observation
    decide
  · have h : observation = 2 := Fin.ext v
    subst observation
    decide
  · have h : observation = 3 := Fin.ext v
    subst observation
    decide

#print axioms report_task_recovers
#print axioms compression_nonconstant_task
#print axioms compression_reverse_lower
#print axioms compression_reverse_attains
#print axioms compression_recovery_stochastic
#print axioms point_recovery_forces_injective

/-- For a stochastic numerator row, variation to a point is its missing mass there. -/
theorem point_variation_eq_missing_mass {I : Type} [DecidableEq I] (indices : List I)
    (row : I → Int) (point : I) (denominator : Int)
    (once : total indices (fun j => if j = point then 1 else 0) = 1)
    (nonnegative : ∀ j, 0 ≤ row j) (pointBound : row point ≤ denominator)
    (rowMass : total indices row = denominator) :
    positiveMass indices (fun j => row j - (if j = point then denominator else 0)) =
      denominator - row point := by
  let indicator := fun j => if j = point then (1 : Int) else 0
  have pointMass (scale : Int) :
      total indices (fun j => if j = point then scale else 0) = scale := by
    have expand : (fun j => if j = point then scale else 0) =
        (fun j => indicator j * scale) := by
      funext j
      by_cases h : j = point <;> simp [indicator, h]
    rw [expand, total_scale]
    change total indices indicator = 1 at once
    rw [once, Int.one_mul]
  let delta := fun j => row j - (if j = point then denominator else 0)
  have balance : total indices delta = 0 := by
    dsimp [delta]
    rw [total_sub, rowMass, pointMass]
    exact Int.sub_self _
  have negative (j : I) :
      positivePart (-delta j) = if j = point then denominator - row point else 0 := by
    by_cases h : j = point
    · subst j
      simp [delta, positivePart]
      omega
    · simp [delta, positivePart, h]
      have nonneg := nonnegative j
      omega
  have parts := positive_sub_negative indices delta
  rw [balance] at parts
  simp only [negative, pointMass] at parts
  change total indices (fun j => positivePart (delta j)) = denominator - row point
  omega

/-- All points in a shared report row cannot simultaneously have smaller errors. -/
theorem point_fiber_error_lower {I : Type} (fiber : List I) (recovery : I → Int)
    (denominator error : Int) (rowBound : total fiber recovery ≤ denominator)
    (pointError : ∀ i ∈ fiber, denominator - recovery i ≤ error) :
    (Int.ofNat fiber.length - 1) * denominator ≤ Int.ofNat fiber.length * error := by
  have constSum (items : List I) (value : Int) :
      total items (fun _ => value) = Int.ofNat items.length * value := by
    induction items with
    | nil => simp [total]
    | cons item rest ih =>
      change value + total rest (fun _ => value) = Int.ofNat (rest.length + 1) * value
      rw [ih]
      change value + Int.ofNat rest.length * value = (Int.ofNat rest.length + 1) * value
      rw [Int.add_mul, Int.one_mul, Int.add_comm]
  have sum_le (items : List I) (bound : ∀ i ∈ items, denominator - recovery i ≤ error) :
      total items (fun _ => denominator - error) ≤ total items recovery := by
    induction items with
    | nil => exact Int.le_refl _
    | cons item rest ih =>
      change denominator - error + total rest (fun _ => denominator - error) ≤
        recovery item + total rest recovery
      exact Int.add_le_add (by have h := bound item (List.mem_cons_self ..); omega)
        (ih (fun i hi => bound i (List.mem_cons_of_mem _ hi)))
  have h := Int.le_trans (sum_le fiber pointError) rowBound
  rw [constSum, Int.mul_sub] at h
  rw [Int.sub_mul, Int.one_mul]
  omega

/-- Uniform sampling in the fiber attains its scaled point-variation bound. -/
theorem uniform_fiber_point_error (size share denominator : Int)
    (exactShare : denominator = size * share) :
    size * (denominator - share) = (size - 1) * denominator := by
  rw [Int.mul_sub, Int.sub_mul, Int.one_mul, ← exactShare]

/-- The largest fiber can be used as a shared bound for every smaller fiber. -/
theorem smaller_fiber_error_le (size largest denominator share smallestShare : Int)
    (positiveSmallestShare : 0 ≤ smallestShare) (ordered : size ≤ largest)
    (ownShare : size * share = denominator) (largestShare : largest * smallestShare = denominator)
    (positiveSize : 0 < size) :
    denominator - share ≤ denominator - smallestShare := by
  have scales := Int.mul_le_mul_of_nonneg_right ordered positiveSmallestShare
  rw [largestShare, ← ownShare] at scales
  have h := Int.le_of_mul_le_mul_left scales positiveSize
  omega

/-- In the largest fiber, no other recovery improves the constructed error,
    even when its kernel is represented with a different denominator. -/
theorem largest_fiber_optimal {I : Type} (fiber : List I) (recovery : I → Int)
    (candidateDen candidateError attainedDen attainedShare : Int)
    (nonempty : 0 < Int.ofNat fiber.length) (positiveDen : 0 < attainedDen)
    (rowBound : total fiber recovery ≤ candidateDen)
    (pointError : ∀ i ∈ fiber, candidateDen - recovery i ≤ candidateError)
    (share : attainedDen = Int.ofNat fiber.length * attainedShare) :
    (attainedDen - attainedShare) * candidateDen ≤ candidateError * attainedDen := by
  have lower := point_fiber_error_lower fiber recovery candidateDen candidateError rowBound pointError
  have atOptimum := uniform_fiber_point_error (Int.ofNat fiber.length) attainedShare attainedDen share
  exact matching_deficiency_bound (Int.ofNat fiber.length - 1) (Int.ofNat fiber.length)
    attainedDen (attainedDen - attainedShare) candidateDen candidateError
    nonempty atOptimum.symm lower positiveDen

#print axioms point_variation_eq_missing_mass
#print axioms point_fiber_error_lower
#print axioms uniform_fiber_point_error
#print axioms smaller_fiber_error_le
#print axioms largest_fiber_optimal

/-- At fixed prior, the weighted error in one fiber is at least its
    discarded prior mass times the candidate kernel denominator. -/
theorem weighted_fiber_error_lower {I : Type} (fiber : List I)
    (weight recovery : I → Int) (largest denominator : Int)
    (largestNonneg : 0 ≤ largest) (dominates : ∀ i ∈ fiber, weight i ≤ largest)
    (nonneg : ∀ i ∈ fiber, 0 ≤ recovery i) (rowBound : total fiber recovery ≤ denominator) :
    (total fiber weight - largest) * denominator ≤
      total fiber (fun i => weight i * (denominator - recovery i)) := by
  have sumBound (items : List I)
      (localMax : ∀ i ∈ items, weight i ≤ largest)
      (localNonneg : ∀ i ∈ items, 0 ≤ recovery i) :
      total items (fun i => weight i * recovery i) ≤
        total items (fun i => recovery i * largest) := by
    induction items with
    | nil => exact Int.le_refl _
    | cons i rest ih =>
      change weight i * recovery i + total rest (fun j => weight j * recovery j) ≤
        recovery i * largest + total rest (fun j => recovery j * largest)
      apply Int.add_le_add
      · rw [Int.mul_comm (recovery i)]
        exact Int.mul_le_mul_of_nonneg_right
          (localMax i (List.mem_cons_self ..)) (localNonneg i (List.mem_cons_self ..))
      · exact ih (fun j hj => localMax j (List.mem_cons_of_mem _ hj))
          (fun j hj => localNonneg j (List.mem_cons_of_mem _ hj))
  have captured := sumBound fiber dominates nonneg
  rw [total_scale] at captured
  have cap := Int.mul_le_mul_of_nonneg_right rowBound largestNonneg
  rw [Int.mul_comm denominator] at cap
  simp only [Int.mul_sub, total_sub, total_scale, Int.sub_mul]
  omega

/-- Selecting the prior maximizer loses exactly the prior mass of the other points. -/
theorem weighted_fiber_error_attains {I : Type} [DecidableEq I] (fiber : List I)
    (weight : I → Int) (chosen : I)
    (once : total fiber (fun i => if i = chosen then (1 : Int) else 0) = 1) :
    total fiber (fun i => weight i * (1 - (if i = chosen then 1 else 0))) =
      total fiber weight - weight chosen := by
  have captured : (fun i => weight i * (if i = chosen then (1 : Int) else 0)) =
      (fun i => (if i = chosen then (1 : Int) else 0) * weight chosen) := by
    funext i
    by_cases equal : i = chosen
    · subst i
      simp
    · simp [equal]
  simp only [Int.mul_sub, Int.mul_one, total_sub, captured, total_scale, once, Int.one_mul]

/-- Summing the fiber bounds compares the deterministic rule against any
    candidate denominator in unnormalized prior units. -/
theorem weighted_point_recovery_optimal {I J : Type} (reports : List J)
    (fiber : J → List I) (weight : I → Int) (recovery : J → I → Int)
    (largest : J → Int) (denominator : Int)
    (nonnegLargest : ∀ j, 0 ≤ largest j)
    (dominates : ∀ j i, i ∈ fiber j → weight i ≤ largest j)
    (nonneg : ∀ j i, i ∈ fiber j → 0 ≤ recovery j i)
    (rowBound : ∀ j, total (fiber j) (recovery j) ≤ denominator) :
    total reports (fun j => total (fiber j) weight - largest j) * denominator ≤
      total reports (fun j => total (fiber j)
        (fun i => weight i * (denominator - recovery j i))) := by
  rw [← total_scale]
  exact total_mono reports _ _ (fun j =>
    weighted_fiber_error_lower (fiber j) weight (recovery j) (largest j) denominator
      (nonnegLargest j) (dominates j) (nonneg j) (rowBound j))

#print axioms weighted_fiber_error_lower
#print axioms weighted_fiber_error_attains
#print axioms weighted_point_recovery_optimal

/-- Positive mass cannot increase when signed entries are pooled into fibers. -/
theorem fiber_positive_mass_gap {I : Type} (fiber : List I) (delta : I → Int) :
    positivePart (total fiber delta) ≤ positiveMass fiber delta := by
  apply Int.max_le.mpr
  exact ⟨total_mono fiber _ _ (fun i => Int.le_max_left _ _),
    by
      rw [← total_zero fiber]
      exact total_mono fiber _ _ (fun i => Int.le_max_right _ _)⟩

/-- A strict positive entry in a balanced fiber gives strict cancellation there. -/
theorem balanced_fiber_cancels {I : Type} (fiber : List I) (delta : I → Int)
    (balance : total fiber delta = 0) (point : I) (present : point ∈ fiber)
    (positive : 0 < delta point) :
    positivePart (total fiber delta) < positiveMass fiber delta := by
  have includes (items : List I) (member : point ∈ items) :
      positivePart (delta point) ≤ positiveMass items delta := by
    induction items with
    | nil => simp at member
    | cons i rest ih =>
      change positivePart (delta point) ≤ positivePart (delta i) + positiveMass rest delta
      have zero : 0 ≤ positiveMass rest delta := by
        unfold positiveMass
        rw [← total_zero rest]
        exact total_mono rest _ _ (fun j => Int.le_max_right _ _)
      rcases List.mem_cons.mp member with same | later
      · subst i
        omega
      · have first : 0 ≤ positivePart (delta i) := Int.le_max_right _ _
        have bound := ih later
        omega
  have bound := includes fiber present
  have pointBound : delta point ≤ positivePart (delta point) := Int.le_max_left _ _
  rw [balance]
  change max (0 : Int) 0 < _
  omega

/-- A strict local contraction is incompatible with stochastic recovery. -/
theorem recovery_excludes_fiber_loss {I J : Type} (reports : List J)
    (fiber : J → List I) (delta : I → Int) (report : J) (present : report ∈ reports)
    (contractionBack : total reports (fun j => positiveMass (fiber j) delta) ≤
      total reports (fun j => positivePart (total (fiber j) delta))) :
    positiveMass (fiber report) delta = positivePart (total (fiber report) delta) := by
  have ordered (j : J) := fiber_positive_mass_gap (fiber j) delta
  have equality (items : List J) (member : report ∈ items)
      (back : total items (fun j => positiveMass (fiber j) delta) ≤
        total items (fun j => positivePart (total (fiber j) delta))) :
      positiveMass (fiber report) delta = positivePart (total (fiber report) delta) := by
    induction items with
    | nil => simp at member
    | cons j rest ih =>
      change positiveMass (fiber j) delta + total rest (fun k => positiveMass (fiber k) delta) ≤
        positivePart (total (fiber j) delta) +
          total rest (fun k => positivePart (total (fiber k) delta)) at back
      have head := ordered j
      have tail := total_mono rest _ _ ordered
      rcases List.mem_cons.mp member with same | later
      · subst j
        omega
      · exact ih later (by omega)
  exact equality reports present contractionBack

/-- The proportionality equation is exactly the replay equation after clearing denominators. -/
theorem conditional_row_replays (baselineCell baselineMass cell fiberMass scale multiplier : Int)
    (scaleEq : scale = baselineMass * multiplier)
    (proportional : cell * baselineMass = baselineCell * fiberMass) :
    (baselineCell * multiplier) * fiberMass = cell * scale := by
  rw [scaleEq, ← Int.mul_assoc, proportional]
  simp only [Int.mul_left_comm, Int.mul_comm]

/-- Recovery in both signed directions forces proportional columns on a shared fiber. -/
theorem recovery_forces_conditional_proportionality {I J : Type} (reports : List J)
    (fiber : J → List I) (p q : I → Int) (report : J) (present : report ∈ reports)
    (point : I) (member : point ∈ fiber report)
    (back : ∀ sign : Int,
      let delta := fun i => (p i * total (fiber report) q - q i * total (fiber report) p) * sign
      total reports (fun j => positiveMass (fiber j) delta) ≤
        total reports (fun j => positivePart (total (fiber j) delta))) :
    p point * total (fiber report) q = q point * total (fiber report) p := by
  have nonpos (sign : Int) :
      (p point * total (fiber report) q - q point * total (fiber report) p) * sign ≤ 0 := by
    let delta := fun i =>
      (p i * total (fiber report) q - q i * total (fiber report) p) * sign
    have balance : total (fiber report) delta = 0 := by
      dsimp [delta]
      rw [total_scale, total_sub, total_scale, total_scale, Int.mul_comm (total (fiber report) q),
        Int.sub_self, Int.zero_mul]
    have equal := recovery_excludes_fiber_loss reports fiber delta report present (back sign)
    by_cases positive : 0 < delta point
    · have strict := balanced_fiber_cancels (fiber report) delta balance point member positive
      omega
    · exact Int.le_of_not_gt positive
  have first := nonpos 1
  have second := nonpos (-1)
  simp only [Int.mul_one, Int.mul_neg] at first second
  omega

/-- An exact recovery of a signed vector supplies the reverse contraction inequality. -/
theorem exact_recovery_contracts_back {I J : Type} (observations : List I) (reports : List J)
    (fiber : J → List I) (delta : I → Int) (kernel : J → I → Int) (denominator : Int)
    (positive : 0 < denominator) (nonnegative : ∀ j i, 0 ≤ kernel j i)
    (row : ∀ j, total observations (kernel j) = denominator)
    (partition : positiveMass observations delta =
      total reports (fun j => positiveMass (fiber j) delta))
    (recovered : ∀ i, simulate reports (fun j => total (fiber j) delta) kernel i =
      delta i * denominator) :
    total reports (fun j => positiveMass (fiber j) delta) ≤
      total reports (fun j => positivePart (total (fiber j) delta)) := by
  have scalePositive (x : Int) :
      positivePart (x * denominator) = positivePart x * denominator := by
    unfold positivePart
    by_cases h : 0 ≤ x
    · rw [Int.max_eq_left h, Int.max_eq_left (Int.mul_nonneg h (Int.le_of_lt positive))]
    · have neg : x ≤ 0 := by omega
      rw [Int.max_eq_right neg,
        Int.max_eq_right (Int.mul_nonpos_of_nonpos_of_nonneg neg (Int.le_of_lt positive)),
        Int.zero_mul]
  have h := simulation_contracts_positive_mass reports observations
    (fun j => total (fiber j) delta) kernel denominator nonnegative row
  unfold positiveMass at h
  simp only [recovered, scalePositive, total_scale] at h
  change positiveMass observations delta * denominator ≤ _
    at h
  rw [partition] at h
  exact Int.le_of_mul_le_mul_right h positive

#print axioms fiber_positive_mass_gap
#print axioms balanced_fiber_cancels
#print axioms recovery_excludes_fiber_loss
#print axioms conditional_row_replays
#print axioms recovery_forces_conditional_proportionality
#print axioms exact_recovery_contracts_back

/-- A shared stochastic recovery of two parameter rows forces each fiber's proportionality. -/
theorem shared_recovery_forces_proportionality {I J : Type} (observations : List I)
    (reports : List J) (fiber : J → List I) (p q : I → Int) (kernel : J → I → Int)
    (denominator : Int) (positive : 0 < denominator) (nonnegative : ∀ j i, 0 ≤ kernel j i)
    (row : ∀ j, total observations (kernel j) = denominator)
    (partition : ∀ delta : I → Int, positiveMass observations delta =
      total reports (fun j => positiveMass (fiber j) delta))
    (recoveredP : ∀ i, simulate reports (fun j => total (fiber j) p) kernel i = p i * denominator)
    (recoveredQ : ∀ i, simulate reports (fun j => total (fiber j) q) kernel i = q i * denominator)
    (report : J) (present : report ∈ reports) (point : I) (member : point ∈ fiber report) :
    p point * total (fiber report) q = q point * total (fiber report) p := by
  apply recovery_forces_conditional_proportionality reports fiber p q report present point member
  intro sign
  let a := total (fiber report) q
  let b := total (fiber report) p
  let delta := fun i => (p i * a - q i * b) * sign
  apply exact_recovery_contracts_back observations reports fiber delta kernel denominator positive
    nonnegative row (partition delta)
  intro i
  have pool (j : J) : total (fiber j) delta =
      (total (fiber j) p * a - total (fiber j) q * b) * sign := by
    unfold delta
    rw [total_scale, total_sub, total_scale, total_scale]
  unfold simulate at recoveredP recoveredQ ⊢
  simp only [pool, Int.sub_mul, total_sub]
  have swap (r : I → Int) (c : Int) :
      total reports (fun j => total (fiber j) r * c * sign * kernel j i) =
        total reports (fun j => total (fiber j) r * kernel j i) * (c * sign) := by
    rw [← total_scale]
    simp only [Int.mul_left_comm, Int.mul_comm]
  rw [swap, swap, recoveredP, recoveredQ]
  unfold delta
  rw [Int.sub_mul, Int.sub_mul]
  simp only [Int.mul_left_comm, Int.mul_comm]

#print axioms shared_recovery_forces_proportionality

private theorem positiveMass_scale {I : Type} (indices : List I) (f : I → Int)
    (scale : Int) (nonnegative : 0 ≤ scale) :
    positiveMass indices (fun i => f i * scale) = positiveMass indices f * scale := by
  have point (i : I) : positivePart (f i * scale) = positivePart (f i) * scale := by
    unfold positivePart
    by_cases h : 0 ≤ f i
    · rw [Int.max_eq_left (Int.mul_nonneg h nonnegative), Int.max_eq_left h]
    · have neg : f i ≤ 0 := by omega
      rw [Int.max_eq_right (Int.mul_nonpos_of_nonpos_of_nonneg neg nonnegative),
        Int.max_eq_right neg, Int.zero_mul]
  unfold positiveMass
  simp only [point, total_scale]

/-- A signed combination of two parameter rows has a recovery residual
    bounded by the sum of their scaled residual allowances. -/
theorem signed_recovery_error_bound {I : Type} (observations : List I)
    (pError qError : I → Int) (a b epsilon : Int)
    (aNonneg : 0 ≤ a) (bNonneg : 0 ≤ b)
    (pBound : positiveMass observations pError ≤ epsilon)
    (qBound : positiveMass observations qError ≤ epsilon) (qBalance : total observations qError = 0) :
    positiveMass observations (fun i => pError i * a - qError i * b) ≤ (a + b) * epsilon := by
  have qNeg : positiveMass observations (fun i => -qError i) =
      positiveMass observations qError := by
    have h := positive_sub_negative observations qError
    rw [qBalance] at h
    change total observations (fun i => positivePart (qError i)) -
      total observations (fun i => positivePart (-qError i)) = 0 at h
    change total observations (fun i => positivePart (-qError i)) =
      total observations (fun i => positivePart (qError i))
    omega
  have h := positiveMass_add_scaled_le observations
    (fun i => pError i * a) (fun i => -qError i) b bNonneg
  simp only [positiveMass_scale observations pError a aNonneg, qNeg, Int.neg_mul] at h
  rw [Int.add_mul]
  have hp := Int.mul_le_mul_of_nonneg_right pBound aNonneg
  have hq := Int.mul_le_mul_of_nonneg_right qBound bNonneg
  simpa only [Int.sub_eq_add_neg, Int.mul_comm a, Int.mul_comm b] using
    Int.le_trans h (Int.add_le_add hp hq)

/-- Contraction with a bounded signed recovery residual bounds the loss from reporting. -/
theorem recovery_gap_le_residual {I J : Type} (observations : List I) (reports : List J)
    (fine residual : I → Int) (coarse : J → Int) (kernel : J → I → Int)
    (denominator allowance : Int) (positive : 0 ≤ denominator)
    (nonnegative : ∀ j i, 0 ≤ kernel j i)
    (row : ∀ j, total observations (kernel j) = denominator)
    (decomp : ∀ i, fine i * denominator = simulate reports coarse kernel i + residual i)
    (err : positiveMass observations residual ≤ allowance) :
    (positiveMass observations fine - positiveMass reports coarse) * denominator ≤ allowance := by
  have contraction := simulation_contracts_positive_mass reports observations coarse kernel
    denominator nonnegative row
  have split := positiveMass_add_scaled_le observations (simulate reports coarse kernel)
    residual 1 (by decide)
  simp only [Int.mul_one, ← decomp, positiveMass_scale observations fine denominator positive]
    at split
  rw [Int.sub_mul]
  omega

/-- A two-row signed cancellation witness lower-bounds every uniform recovery allowance. -/
theorem report_pair_gap_lower {I J : Type} (observations : List I) (reports : List J)
    (p q : I → Int) (pReport qReport : J → Int) (kernel : J → I → Int)
    (denominator a b epsilon : Int)
    (dNonneg : 0 ≤ denominator) (aNonneg : 0 ≤ a) (bNonneg : 0 ≤ b)
    (nonnegative : ∀ j i, 0 ≤ kernel j i)
    (row : ∀ j, total observations (kernel j) = denominator)
    (pError : positiveMass observations
      (fun i => p i * denominator - simulate reports pReport kernel i) ≤ epsilon)
    (qError : positiveMass observations
      (fun i => q i * denominator - simulate reports qReport kernel i) ≤ epsilon)
    (qBalance : total observations (fun i => q i * denominator -
      simulate reports qReport kernel i) = 0) :
    (positiveMass observations (fun i => p i * a - q i * b) -
      positiveMass reports (fun j => pReport j * a - qReport j * b)) * denominator ≤
        (a + b) * epsilon := by
  apply recovery_gap_le_residual observations reports _ (fun i =>
    (p i * denominator - simulate reports pReport kernel i) * a -
    (q i * denominator - simulate reports qReport kernel i) * b)
    _ kernel denominator _ dNonneg nonnegative row
  · intro i
    have linear : simulate reports (fun j => pReport j * a - qReport j * b) kernel i =
        simulate reports pReport kernel i * a - simulate reports qReport kernel i * b := by
      unfold simulate
      simp only [Int.sub_mul, total_sub]
      rw [← total_scale, ← total_scale]
      simp only [Int.mul_left_comm, Int.mul_comm]
    rw [linear]
    change (p i * a - q i * b) * denominator =
      simulate reports pReport kernel i * a - simulate reports qReport kernel i * b +
        ((p i * denominator - simulate reports pReport kernel i) * a -
          (q i * denominator - simulate reports qReport kernel i) * b)
    simp only [Int.sub_mul]
    have hp : p i * a * denominator = p i * denominator * a := by
      rw [Int.mul_assoc, Int.mul_comm a, ← Int.mul_assoc]
    have hq : q i * b * denominator = q i * denominator * b := by
      rw [Int.mul_assoc, Int.mul_comm b, ← Int.mul_assoc]
    rw [hp, hq]
    omega
  · exact signed_recovery_error_bound observations _ _ a b epsilon aNonneg bNonneg
      pError qError qBalance

#print axioms signed_recovery_error_bound
#print axioms recovery_gap_le_residual
#print axioms report_pair_gap_lower

/-- A positive reference fiber mass converts a cross-product residual into
    the residual of conditional recovery at a common kernel scale. -/
theorem conditional_residual_scaled
    (target reference reported referenceMass multiple : Int) :
    target * (referenceMass * multiple) - reported * (reference * multiple) =
      (target * referenceMass - reported * reference) * multiple := by
  rw [Int.sub_mul, Int.mul_assoc, Int.mul_assoc]

/-- Positive-mass decomposition over a supplied partition bounds whole-row error
    by the sum of the conditional reconstruction allowances. -/
theorem conditional_fiber_upper {I J : Type} (observations : List I) (reports : List J)
    (fiber : J → List I) (target recovered : I → Int)
    (denominator : Int) (allowance : J → Int)
    (partition : positiveMass observations (fun i => target i * denominator - recovered i) =
      total reports (fun j => positiveMass (fiber j)
        (fun i => target i * denominator - recovered i)))
    (localBound : ∀ j, positiveMass (fiber j)
      (fun i => target i * denominator - recovered i) ≤ allowance j) :
    positiveMass observations (fun i => target i * denominator - recovered i) ≤
      total reports allowance := by
  rw [partition]
  exact total_mono reports _ _ localBound

/-- Replay in either residual direction gives the same variation at equal mass. -/
theorem balanced_reverse_error {I : Type} (observations : List I) (target recovered : I → Int)
    (denominator : Int)
    (mass : total observations recovered = total observations target * denominator) :
    positiveMass observations (fun i => recovered i - target i * denominator) =
      positiveMass observations (fun i => target i * denominator - recovered i) := by
  let delta := fun i => recovered i - target i * denominator
  have balance : total observations delta = 0 := by
    dsimp [delta]
    rw [total_sub, total_scale, mass]
    exact Int.sub_self _
  have h := positive_sub_negative observations delta
  rw [balance] at h
  have flip (i : I) : -delta i = target i * denominator - recovered i := by
    unfold delta
    omega
  simp only [flip] at h
  change positiveMass observations delta =
    positiveMass observations (fun i => target i * denominator - recovered i)
  change total observations (fun i => positivePart (delta i)) =
    total observations (fun i => positivePart (target i * denominator - recovered i))
  omega

/-- A bound on every row bounds its finite worst case and vice versa. -/
theorem uniform_error_iff_fold_max {T : Type} (parameters : List T) (error : T → Int)
    (bound : Int) (nonnegativeBound : 0 ≤ bound) :
    (parameters.map error).foldr max 0 ≤ bound ↔ ∀ t ∈ parameters, error t ≤ bound := by
  induction parameters with
  | nil => simp [nonnegativeBound]
  | cons t rest ih =>
    change max (error t) ((rest.map error).foldr max 0) ≤ bound ↔ _
    constructor
    · intro h x member
      have limits := Int.max_le.mp h
      rcases List.mem_cons.mp member with same | later
      · simpa only [same] using limits.1
      · exact ih.mp limits.2 x later
    · intro h
      exact Int.max_le.mpr ⟨h t (List.mem_cons_self ..), ih.mpr
        (fun x member => h x (List.mem_cons_of_mem _ member))⟩

#print axioms conditional_residual_scaled
#print axioms conditional_fiber_upper
#print axioms balanced_reverse_error
#print axioms uniform_error_iff_fold_max

/-- A reported coordinate of constant sign has affine positive mass on the segment. -/
theorem positive_part_segment_linear (x y a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (sameSign : (0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0)) :
    positivePart (x * a + y * b) = positivePart x * a + positivePart y * b := by
  rcases sameSign with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have h := Int.add_nonneg (Int.mul_nonneg hx ha) (Int.mul_nonneg hy hb)
    simp only [positivePart, Int.max_eq_left h, Int.max_eq_left hx, Int.max_eq_left hy]
  · have h := Int.add_nonpos (Int.mul_nonpos_of_nonpos_of_nonneg hx ha)
      (Int.mul_nonpos_of_nonpos_of_nonneg hy hb)
    simp only [positivePart, Int.max_eq_right h, Int.max_eq_right hx, Int.max_eq_right hy,
      Int.zero_mul, Int.add_zero]

/-- Between reported sign changes the gap is at most the interpolated endpoint gap. -/
theorem report_gap_segment_bound {I J : Type} (observations : List I) (reports : List J)
    (fineLeft fineRight : I → Int) (coarseLeft coarseRight : J → Int) (a b : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (sameSign : ∀ j, (0 ≤ coarseLeft j ∧ 0 ≤ coarseRight j) ∨
      (coarseLeft j ≤ 0 ∧ coarseRight j ≤ 0)) :
    positiveMass observations (fun i => fineLeft i * a + fineRight i * b) -
      positiveMass reports (fun j => coarseLeft j * a + coarseRight j * b) ≤
      (positiveMass observations fineLeft - positiveMass reports coarseLeft) * a +
      (positiveMass observations fineRight - positiveMass reports coarseRight) * b := by
  have hf := positiveMass_add_scaled_le observations (fun i => fineLeft i * a) fineRight b hb
  rw [positiveMass_scale observations fineLeft a ha] at hf
  have coarseEq : positiveMass reports (fun j => coarseLeft j * a + coarseRight j * b) =
      positiveMass reports coarseLeft * a + positiveMass reports coarseRight * b := by
    unfold positiveMass
    have step (j : J) := positive_part_segment_linear (coarseLeft j) (coarseRight j) a b ha hb
      (sameSign j)
    simp only [step, total_add, total_scale]
  rw [coarseEq, Int.sub_mul, Int.sub_mul]
  omega

/-- A common endpoint bound remains valid throughout a normalized segment. -/
theorem report_gap_endpoint_max (gap left right a b scale bound : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (normal : a + b = scale)
    (leftBound : left ≤ bound) (rightBound : right ≤ bound)
    (interpolated : gap ≤ left * a + right * b) :
    gap ≤ bound * scale := by
  rw [← normal, Int.mul_add]
  exact Int.le_trans interpolated (Int.add_le_add
    (Int.mul_le_mul_of_nonneg_right leftBound ha)
    (Int.mul_le_mul_of_nonneg_right rightBound hb))

#print axioms positive_part_segment_linear
#print axioms report_gap_segment_bound
#print axioms report_gap_endpoint_max

/-- Negating a signed row and its pooled row preserves their positive-mass gap. -/
theorem report_gap_sign_invariant {I J : Type} (observations : List I) (reports : List J)
    (fine : I → Int) (coarse : J → Int)
    (mass : total observations fine = total reports coarse) :
    positiveMass observations (fun i => -fine i) - positiveMass reports (fun j => -coarse j) =
      positiveMass observations fine - positiveMass reports coarse := by
  have f := positive_sub_negative observations fine
  have c := positive_sub_negative reports coarse
  change positiveMass observations fine - positiveMass observations (fun i => -fine i) =
    total observations fine at f
  change positiveMass reports coarse - positiveMass reports (fun j => -coarse j) =
    total reports coarse at c
  omega

#print axioms report_gap_sign_invariant

/-- Positive coefficient bounds can be summed across a testing decomposition. -/
theorem binary_testing_mixture_bound {I : Type} (terms : List I) (gain weight : I → Int)
    (bound scale : Int) (nonnegBound : 0 ≤ bound)
    (budget : total terms weight ≤ scale)
    (termBound : ∀ i, gain i ≤ weight i * bound) :
    total terms gain ≤ scale * bound := by
  have h := total_mono terms gain (fun i => weight i * bound) termBound
  rw [total_scale] at h
  exact Int.le_trans h (Int.mul_le_mul_of_nonneg_right budget nonnegBound)

/-- In a binary payoff envelope the total increase of the first coordinate
    plus the total decrease of the second is bounded by the two payoff ranges. -/
theorem binary_payoff_increment_budget (steps : List (Int × Int))
    (firstStart firstEnd secondStart secondEnd firstWeight secondWeight : Int)
    (firstSteps : total steps Prod.fst = firstEnd - firstStart)
    (secondSteps : total steps Prod.snd = secondStart - secondEnd)
    (firstLow : 0 ≤ firstStart) (firstHigh : firstEnd ≤ firstWeight)
    (secondLow : 0 ≤ secondEnd) (secondHigh : secondStart ≤ secondWeight) :
    total steps (fun step => step.1 + step.2) ≤ firstWeight + secondWeight := by
  rw [total_add, firstSteps, secondSteps]
  omega

/-- For a payoff chain whose increments have a nonnegative prefix and a
    nonpositive suffix at an observation, adding their positive parts
    equals adding exactly the prefix increments. -/
theorem binary_envelope_prefix (front back : List Int)
    (prefixNonneg : ∀ x ∈ front, 0 ≤ x)
    (suffixNonpos : ∀ x ∈ back, x ≤ 0) :
    positiveMass (front ++ back) id = total front id := by
  have prefixSum (xs : List Int) (h : ∀ x ∈ xs, 0 ≤ x) :
      positiveMass xs id = total xs id := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change positivePart x + positiveMass xs id = x + total xs id
      rw [ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
      unfold positivePart
      rw [Int.max_eq_left (h x (List.mem_cons_self ..))]
  have suffixSum (xs : List Int) (h : ∀ x ∈ xs, x ≤ 0) :
      positiveMass xs id = 0 := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change positivePart x + positiveMass xs id = 0
      rw [ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
      unfold positivePart
      rw [Int.max_eq_right (h x (List.mem_cons_self ..)), Int.add_zero]
  unfold positiveMass total at *
  rw [List.map_append, List.sum_append, prefixSum front prefixNonneg,
    suffixSum back suffixNonpos, Int.add_zero]

private theorem total_swap {I K : Type} (observations : List I) (terms : List K)
    (value : I → K → Int) :
    total observations (fun i => total terms (value i)) =
      total terms (fun k => total observations (fun i => value i k)) := by
  induction observations with
  | nil =>
    change 0 = total terms (fun _ => 0)
    exact (total_zero terms).symm
  | cons i rest ih =>
    change total terms (value i) + total rest (fun j => total terms (value j)) =
      total terms (fun k => value i k + total rest (fun j => value j k))
    rw [total_add, ih]

/-- A supplied binary envelope decomposition transfers the testing bound
    to the entire payoff comparison when the base payoff cancels. -/
theorem binary_envelope_gap_le {I J K : Type}
    (fine : List I) (reports : List J) (terms : List K)
    (fineBase : I → Int) (reportBase : J → Int)
    (fineHinge : I → K → Int) (reportHinge : J → K → Int)
    (weight : K → Int) (bound scale : Int)
    (baseMass : total fine fineBase = total reports reportBase)
    (nonnegBound : 0 ≤ bound) (budget : total terms weight ≤ scale)
    (termBound : ∀ k, total fine (fun i => fineHinge i k) -
      total reports (fun j => reportHinge j k) ≤ weight k * bound) :
    total fine (fun i => fineBase i + total terms (fineHinge i)) -
      total reports (fun j => reportBase j + total terms (reportHinge j)) ≤ scale * bound := by
  rw [total_add, total_add, baseMass, Int.add_sub_add_left,
    total_swap fine terms fineHinge, total_swap reports terms reportHinge, ← total_sub]
  exact binary_testing_mixture_bound terms _ weight bound scale nonnegBound budget termBound

#print axioms binary_testing_mixture_bound
#print axioms binary_payoff_increment_budget
#print axioms binary_envelope_prefix
#print axioms binary_envelope_gap_le

/-- A score supported on one parameter has just that term in its sum. -/
private theorem classification_indicator_sum {T : Type} [DecidableEq T]
    (parameters : List T) (value : T → Int) (chosen : T)
    (unique : parameters.Nodup) :
    total parameters (fun t => value t * (if t = chosen then 1 else 0)) =
      if chosen ∈ parameters then value chosen else 0 := by
  induction parameters with
  | nil => simp [total]
  | cons t rest ih =>
    obtain ⟨absent, tailUnique⟩ := List.nodup_cons.mp unique
    change value t * (if t = chosen then 1 else 0) +
      total rest (fun u => value u * (if u = chosen then 1 else 0)) = _
    rw [ih tailUnique]
    by_cases same : t = chosen
    · subst t
      simp [absent]
    · simp [same, Ne.symm same]

/-- Each report classifier can be replayed on the fine observations. -/
theorem classification_pooling_le {T I J : Type}
    (reports : List J) (fiber : J → List I) (fine : T → I → Int)
    (weight : T → Int) (reportChoice : J → T) (fineCap : I → Int)
    (dominates : ∀ t i, weight t * fine t i ≤ fineCap i) :
    total reports (fun j => weight (reportChoice j) * total (fiber j) (fine (reportChoice j))) ≤
      total reports (fun j => total (fiber j) fineCap) := by
  apply total_mono
  intro j
  rw [Int.mul_comm, ← total_scale]
  exact total_mono (fiber j) _ _ (fun i => by
    rw [Int.mul_comm]
    exact dominates (reportChoice j) i)

/-- A fine classification rule and a cap on reported classification
    lower-bound every recovery kernel through weighted correct-label events. -/
theorem classification_gap_le_recovery {T I J : Type} [DecidableEq T]
    (parameters : List T) (reports : List J) (observations : List I)
    (report : T → J → Int) (fine : T → I → Int) (predict : I → T)
    (weight : T → Int) (reportCap : J → Int)
    (kernel : J → I → Int) (denominator epsilon : Int)
    (unique : parameters.Nodup) (covers : ∀ i, predict i ∈ parameters)
    (rowMass : ∀ j, total observations (kernel j) = denominator)
    (nonnegKernel : ∀ j i, 0 ≤ kernel j i)
    (mass : ∀ t, total reports (report t) = total observations (fine t))
    (nonnegWeight : ∀ t, 0 ≤ weight t)
    (dominates : ∀ t j, weight t * report t j ≤ reportCap j)
    (error : ∀ t, positiveMass observations (fun i =>
      simulate reports (report t) kernel i - fine t i * denominator) ≤ epsilon) :
    (total observations (fun i => weight (predict i) * fine (predict i) i) -
        total reports reportCap) * denominator ≤ total parameters weight * epsilon := by
  let event (t : T) (i : I) : Int := if t = predict i then 1 else 0
  have range (t : T) (i : I) : 0 ≤ event t i ∧ event t i ≤ 1 := by
    unfold event
    split <;> decide
  have cap (j : J) (i : I) :
      eventScore parameters report weight event j i ≤ reportCap j := by
    unfold eventScore event
    rw [classification_indicator_sum _ _ _ unique, ite_eq_left (covers i)]
    exact dominates (predict i) j
  have bound := deficiency_event_lower parameters reports observations report fine weight
    event reportCap kernel denominator epsilon rowMass nonnegKernel mass nonnegWeight range cap error
  have score : total parameters (fun t => total observations (fun i => fine t i * event t i) *
      weight t) = total observations (fun i => weight (predict i) * fine (predict i) i) := by
    simp only [← total_scale]
    rw [total_swap]
    congr 1
    funext i
    unfold event
    simp only [Int.mul_right_comm (fine _ _), Int.mul_comm (fine _ _) (weight _)]
    rw [classification_indicator_sum _ _ _ unique, ite_eq_left (covers i)]
  rw [score] at bound
  exact bound

/-- The three pair supports of a triangle, pooled into one report, give
    normalized classification gap at most one quarter for any sorted weights. -/
theorem triangle_classification_gap_bound (a b c : Int)
    (ordered : c ≤ b ∧ b ≤ a) (nonneg : 0 ≤ c) :
    2 * (max a b + max b c + max c a - 2 * a) ≤ a + b + c := by
  rw [Int.max_eq_left ordered.2, Int.max_eq_left ordered.1,
    Int.max_eq_right (Int.le_trans ordered.1 ordered.2)]
  omega

/-- In the one-report triangle, each recovered mass is charged to the
    parameter whose target excludes its coordinate. -/
theorem triangle_recovery_error_lower (left middle right rowMass epsilon : Int)
    (mass : left + middle + right = rowMass)
    (leftError : left ≤ epsilon) (middleError : middle ≤ epsilon)
    (rightError : right ≤ epsilon) :
    rowMass ≤ 3 * epsilon := by
  omega

/-- With denominator three, the uniform kernel against a row supported on
    two points of mass one has error two in scaled row-mass units. -/
theorem triangle_uniform_recovery_attains :
    positiveMass [0, 1, 1] (fun mass => 2 - mass * 3) = 2 := by
  decide

#print axioms classification_pooling_le
#print axioms classification_gap_le_recovery
#print axioms triangle_classification_gap_bound
#print axioms triangle_recovery_error_lower
#print axioms triangle_uniform_recovery_attains

/-- An absent target coordinate exposes the full recovered mass. -/
theorem erasure_omission_le_positive_part (recovery target : Int) (present : Bool) :
    (1 - (if present then 1 else 0)) * recovery ≤
      positivePart (recovery - (if present then target else 0)) := by
  cases present
  · simpa only [positivePart, Bool.false_eq_true, ite_false, Int.sub_zero, Int.one_mul] using
      Int.le_max_left recovery 0
  · simpa only [positivePart, ite_true, Int.sub_self, Int.zero_mul] using
      Int.le_max_right (recovery - target) 0

/-- Counting the weighted incidences by rows and by columns gives the same total. -/
theorem balanced_support_incidence {T I : Type}
    (parameters : List T) (observations : List I) (support : T → I → Int)
    (weight : T → Int) (size inclusion : Int)
    (rowSize : ∀ t, total observations (support t) = size)
    (columnWeight : ∀ i, total parameters (fun t => weight t * support t i) = inclusion) :
    total parameters weight * size = Int.ofNat observations.length * inclusion := by
  have constant (items : List I) :
      total items (fun _ => inclusion) = Int.ofNat items.length * inclusion := by
    induction items with
    | nil => simp [total]
    | cons _ rest ih =>
      change inclusion + total rest (fun _ => inclusion) =
        Int.ofNat (rest.length + 1) * inclusion
      have cast : Int.ofNat (rest.length + 1) = Int.ofNat rest.length + 1 := rfl
      rw [ih, cast, Int.add_mul, Int.one_mul, Int.add_comm]
  have byRows : total parameters (fun t => total observations (fun i => weight t * support t i)) =
      total parameters weight * size := by
    have row (t : T) : total observations (fun i => weight t * support t i) = weight t * size := by
      simp only [Int.mul_comm (weight t), total_scale, rowSize]
    simp only [row, total_scale]
  rw [← byRows, total_swap]
  simpa only [columnWeight] using constant observations

/-- When every coordinate has the same weighted omission, every one-report
    recovery has at least that weighted error. -/
theorem balanced_erasure_weighted_lower {T I : Type}
    (parameters : List T) (observations : List I) (omitted : T → I → Int)
    (weight : T → Int) (recovery : I → Int) (omissionWeight : Int)
    (delta : T → I → Int)
    (nonnegative : ∀ t, 0 ≤ weight t)
    (balanced : ∀ i, total parameters (fun t => weight t * omitted t i) = omissionWeight)
    (event : ∀ t i, omitted t i * recovery i ≤ positivePart (delta t i)) :
    total observations recovery * omissionWeight ≤
      total parameters (fun t => weight t * positiveMass observations (delta t)) := by
  have each (t : T) : total observations (fun i => weight t * omitted t i * recovery i) ≤
      weight t * positiveMass observations (delta t) := by
    have h := total_mono observations _ _ (fun i => Int.mul_le_mul_of_nonneg_left
      (event t i) (nonnegative t))
    rw [show (fun i => weight t * (omitted t i * recovery i)) =
      (fun i => weight t * omitted t i * recovery i) from funext (fun i => (Int.mul_assoc ..).symm)] at h
    simpa only [Int.mul_comm (weight t), total_scale, positiveMass] using h
  have h := total_mono parameters _ _ each
  rw [total_swap] at h
  have column (i : I) : total parameters (fun t => weight t * omitted t i * recovery i) =
      recovery i * omissionWeight := by
    rw [total_scale, balanced, Int.mul_comm]
  simp only [column, total_scale] at h
  exact h

/-- For uniform reconstruction, precisely the absent coordinates contribute
    a positive residual. Here n is the alphabet size and k is the support size. -/
theorem balanced_erasure_uniform_coordinate (n k : Int) (present : Bool)
    (positive : 0 ≤ k) (fits : k ≤ n) :
    positivePart (k - (if present then n else 0)) =
      (if present then 0 else 1) * k := by
  cases present
  · simp [positivePart, Int.max_eq_left positive]
  · have residual : k - n ≤ 0 := by omega
    simp [positivePart, Int.max_eq_right residual]

/-- Uniform reconstruction attains the normalized error (n - k) / n,
    with positive residual measured in units of 1 / (k * n). -/
theorem balanced_erasure_uniform_attains {I : Type} (observations : List I)
    (present : I → Bool) (k : Int)
    (positive : 0 ≤ k) (fits : k ≤ Int.ofNat observations.length)
    (omissions : total observations (fun i => if present i then 0 else 1) =
      Int.ofNat observations.length - k) :
    positiveMass observations (fun i => k - (if present i then Int.ofNat observations.length else 0)) =
      (Int.ofNat observations.length - k) * k := by
  unfold positiveMass
  simp only [balanced_erasure_uniform_coordinate _ k _ positive fits, total_scale, omissions]

/-- The normalized weighted error of any candidate is at least (n - k) / n.
    The candidate and target masses use the same positive scale. -/
theorem balanced_erasure_optimal_lower {T I : Type}
    (parameters : List T) (observations : List I) (present : T → I → Bool)
    (weight : T → Int) (recovery : I → Int) (size inclusion : Int)
    (targetMass : Int)
    (nonnegative : ∀ t, 0 ≤ weight t)
    (rowSize : ∀ t, total observations (fun i => if present t i then 1 else 0) = size)
    (columnWeight : ∀ i, total parameters
      (fun t => weight t * (if present t i then 1 else 0)) = inclusion) :
    (Int.ofNat observations.length - size) * total parameters weight * total observations recovery ≤
      Int.ofNat observations.length *
        total parameters (fun t => weight t * positiveMass observations
          (fun i => recovery i - (if present t i then targetMass else 0))) := by
  let support (t : T) (i : I) : Int := if present t i then 1 else 0
  let delta (t : T) (i : I) : Int := recovery i - (if present t i then targetMass else 0)
  have omitted (i : I) : total parameters (fun t => weight t * (1 - support t i)) =
      total parameters weight - inclusion := by
    simp only [support, Int.mul_sub, Int.mul_one, total_sub, columnWeight]
  have lower := balanced_erasure_weighted_lower parameters observations
    (fun t i => 1 - support t i) weight recovery (total parameters weight - inclusion)
    delta nonnegative omitted (fun t i =>
      erasure_omission_le_positive_part (recovery i) targetMass (present t i))
  have scaled := Int.mul_le_mul_of_nonneg_left lower (Int.natCast_nonneg observations.length)
  have incidence := balanced_support_incidence parameters observations support weight size inclusion
    rowSize columnWeight
  change Int.ofNat observations.length *
      (total observations recovery * (total parameters weight - inclusion)) ≤ _ at scaled
  have units : Int.ofNat observations.length * (total parameters weight - inclusion) =
      (Int.ofNat observations.length - size) * total parameters weight := by
    rw [Int.mul_sub, ← incidence, Int.sub_mul, Int.mul_comm size]
  rw [Int.mul_left_comm, units, Int.mul_comm (total observations recovery)] at scaled
  exact scaled

#print axioms erasure_omission_le_positive_part
#print axioms balanced_support_incidence
#print axioms balanced_erasure_weighted_lower
#print axioms balanced_erasure_uniform_coordinate
#print axioms balanced_erasure_uniform_attains
#print axioms balanced_erasure_optimal_lower

/-- Weighted overlap at a coordinate is the minimum of recovered mass and target mass. -/
theorem erasure_residual_from_overlap (recovered cap : Int) (present : Bool)
    (nonnegative : 0 ≤ recovered) :
    positivePart (recovered - (if present then cap else 0)) =
      recovered - (if present then min recovered cap else 0) := by
  cases present
  · simp [positivePart, Int.max_eq_left nonnegative]
  · unfold positivePart
    simp only [ite_true]
    omega

/-- Refilling capped masses proportionally to headroom preserves the cap
    and cannot decrease the capped overlap. -/
theorem erasure_refill_coordinate (base cap removed room : Int)
    (baseNonnegative : 0 ≤ base) (fits : base ≤ cap)
    (removedNonnegative : 0 ≤ removed) (enoughRoom : removed ≤ room) :
    let refill := base * room + (cap - base) * removed
    0 ≤ refill ∧ base * room ≤ refill ∧ refill ≤ cap * room := by
  dsimp
  have roomNonnegative := Int.le_trans removedNonnegative enoughRoom
  have headroom : 0 ≤ cap - base := by omega
  have addNonnegative := Int.mul_nonneg headroom removedNonnegative
  have bounded := Int.mul_le_mul_of_nonneg_left enoughRoom headroom
  have cancel : base * room + (cap - base) * room = cap * room := by
    rw [← Int.add_mul, show base + (cap - base) = cap by omega]
  exact ⟨Int.add_nonneg (Int.mul_nonneg baseNonnegative roomNonnegative) addNonnegative,
    by omega, by omega⟩

/-- The refill restores the original mass after rescaling by total headroom. -/
theorem erasure_refill_total {I : Type} (observations : List I)
    (base headroom : I → Int) (mass removed room : Int)
    (baseTotal : total observations base = mass - removed)
    (headroomTotal : total observations headroom = room) :
    total observations (fun i => base i * room + headroom i * removed) = mass * room := by
  rw [total_add, total_scale, total_scale, baseTotal, headroomTotal,
    Int.mul_comm room removed, Int.sub_mul]
  omega

/-- A capped recovered row has exactly its omitted mass as variation. -/
theorem capped_erasure_error {I : Type} (observations : List I)
    (recovered : I → Int) (present : I → Bool) (cap : Int)
    (nonnegative : ∀ i, 0 ≤ recovered i) (fits : ∀ i, recovered i ≤ cap) :
    positiveMass observations (fun i => recovered i - (if present i then cap else 0)) =
      total observations recovered -
        total observations (fun i => if present i then recovered i else 0) := by
  unfold positiveMass
  rw [← total_sub]
  congr 1
  funext i
  rw [erasure_residual_from_overlap _ _ _ (nonnegative i), Int.min_eq_left (fits i)]

/-- Comparison in refill numerator units holds for every support at once. -/
theorem erasure_refill_support_overlap {I : Type} (observations : List I)
    (recovered : I → Int) (present : I → Bool) (cap removed room : Int)
    (nonnegative : ∀ i, 0 ≤ recovered i) (capNonnegative : 0 ≤ cap)
    (removedNonnegative : 0 ≤ removed) (enoughRoom : removed ≤ room) :
    total observations (fun i => if present i then min (recovered i) cap else 0) * room ≤
      total observations (fun i => if present i then
        min (recovered i) cap * room + (cap - min (recovered i) cap) * removed else 0) := by
  rw [← total_scale]
  apply total_mono
  intro i
  cases present i
  · simp only [Bool.false_eq_true, ite_false, Int.zero_mul, Int.le_refl]
  · simp only [ite_true]
    exact (erasure_refill_coordinate _ cap removed room
      (Int.le_min.mpr ⟨nonnegative i, capNonnegative⟩) (Int.min_le_right ..)
      removedNonnegative enoughRoom).2.1

#print axioms erasure_residual_from_overlap
#print axioms erasure_refill_coordinate
#print axioms erasure_refill_total
#print axioms capped_erasure_error
#print axioms erasure_refill_support_overlap

/-- Prior-weighted overlap is a coordinate sum with inclusion weights. -/
theorem prior_support_overlap_total {T I : Type}
    (parameters : List T) (observations : List I) (present : T → I → Bool)
    (weight : T → Int) (recovered : I → Int) :
    total parameters (fun t => weight t * total observations
      (fun i => if present t i then recovered i else 0)) =
      total observations (fun i => total parameters
        (fun t => if present t i then weight t else 0) * recovered i) := by
  have expand (t : T) : weight t * total observations
      (fun i => if present t i then recovered i else 0) =
        total observations (fun i => (if present t i then weight t else 0) * recovered i) := by
    rw [Int.mul_comm, ← total_scale]
    congr 1
    funext i
    cases present t i <;> simp [Int.mul_comm]
  simp only [expand, total_swap, total_scale]

/-- Any capped allocation with the selected set's mass has score bounded
    by that set when its scores lie above a threshold and the others below. -/
theorem top_support_overlap_bound {I : Type} (chosen rest : List I)
    (score allocation : I → Int) (capacity threshold : Int)
    (nonnegative : ∀ i, 0 ≤ allocation i) (fits : ∀ i, allocation i ≤ capacity)
    (chosenHigh : ∀ i ∈ chosen, threshold ≤ score i)
    (restLow : ∀ i ∈ rest, score i ≤ threshold)
    (mass : total chosen (fun i => capacity - allocation i) = total rest allocation) :
    total chosen (fun i => score i * allocation i) +
        total rest (fun i => score i * allocation i) ≤ total chosen score * capacity := by
  have restrictedMono (items : List I) (f g : I → Int) (bound : ∀ i ∈ items, f i ≤ g i) :
      total items f ≤ total items g := by
    induction items with
    | nil => exact Int.le_refl _
    | cons i tail ih =>
      exact Int.add_le_add (bound i (List.mem_cons_self ..))
        (ih (fun j hj => bound j (List.mem_cons_of_mem _ hj)))
  have chosenBound := restrictedMono chosen
    (fun i => (capacity - allocation i) * threshold)
    (fun i => (capacity - allocation i) * score i) (fun i hi =>
      Int.mul_le_mul_of_nonneg_left (chosenHigh i hi)
        (by have bound := fits i; omega))
  have restBound := restrictedMono rest
    (fun i => score i * allocation i) (fun i => allocation i * threshold) (fun i hi => by
      rw [Int.mul_comm (allocation i) threshold]
      exact Int.mul_le_mul_of_nonneg_right (restLow i hi)
        (nonnegative i))
  rw [total_scale, mass] at chosenBound
  rw [total_scale] at restBound
  simp only [Int.sub_mul, total_sub, Int.mul_comm capacity, total_scale] at chosenBound
  have comm : (fun i => allocation i * score i) = (fun i => score i * allocation i) :=
    funext (fun i => Int.mul_comm _ _)
  rw [comm] at chosenBound
  omega

/-- Filling the selected coordinates to capacity attains their total score. -/
theorem top_support_overlap_attains {I : Type} (chosen rest : List I)
    (score allocation : I → Int) (capacity : Int)
    (fills : ∀ i ∈ chosen, allocation i = capacity)
    (empty : ∀ i ∈ rest, allocation i = 0) :
    total (chosen ++ rest) (fun i => score i * allocation i) =
      total chosen score * capacity := by
  have chosenEq : total chosen (fun i => score i * allocation i) =
      total chosen (fun i => score i * capacity) := by
    unfold total
    rw [List.map_congr_left (fun i hi => by rw [fills i hi])]
  have restEq : total rest (fun i => score i * allocation i) = 0 := by
    unfold total
    rw [List.map_congr_left (g := fun _ => 0) (fun i hi => by rw [empty i hi, Int.mul_zero])]
    exact total_zero rest
  have appendEq (f : I → Int) : total (chosen ++ rest) f = total chosen f + total rest f := by
    simp only [total, List.map_append, List.sum_append]
  rw [appendEq, chosenEq, restEq, total_scale, Int.add_zero]

#print axioms prior_support_overlap_total
#print axioms top_support_overlap_bound
#print axioms top_support_overlap_attains

/-- With no target breakpoint in the interior, overlap increases by the
    layer fill exactly for rows that reach the layer's upper endpoint. -/
theorem erasure_layer_overlap (amount target start stop : Int)
    (ordered : start ≤ stop)
    (breakpoints : target ≤ start ∨ stop ≤ target) :
    min (min amount stop) target - min (min amount start) target =
      if stop ≤ target then min amount stop - min amount start else 0 := by
  by_cases extended : stop ≤ target
  · rw [ite_eq_left extended, Int.min_eq_left (Int.le_trans (Int.min_le_right ..) extended),
      Int.min_eq_left (Int.le_trans (Int.min_le_right ..) (Int.le_trans ordered extended))]
  · have lower : target ≤ start := breakpoints.resolve_right extended
    rw [ite_eq_right extended]
    simp only [Int.min_assoc, Int.min_eq_right lower,
      Int.min_eq_right (Int.le_trans lower ordered), Int.sub_self]

/-- Total weighted overlap gain on a layer is its fill times the active prior. -/
theorem erasure_layer_weighted_overlap {T : Type} (parameters : List T)
    (weight target : T → Int) (amount start stop : Int) (ordered : start ≤ stop)
    (breakpoints : ∀ t, target t ≤ start ∨ stop ≤ target t) :
    total parameters (fun t => weight t *
      (min (min amount stop) (target t) - min (min amount start) (target t))) =
      total parameters (fun t => if stop ≤ target t then weight t else 0) *
        (min amount stop - min amount start) := by
  rw [← total_scale]
  congr 1
  funext t
  rw [erasure_layer_overlap _ _ _ _ ordered (breakpoints t)]
  split <;> simp

/-- The last filled layer gives a threshold certificate for variable-width
    layers. Equal-slope layers may share the remaining budget arbitrarily. -/
theorem erasure_marginal_allocation_optimal {I : Type} (layers : List I)
    (slope cap optimal candidate : I → Int) (threshold : Int)
    (nonnegative : ∀ i, 0 ≤ candidate i) (fits : ∀ i, candidate i ≤ cap i)
    (fill : ∀ i, threshold < slope i → optimal i = cap i)
    (empty : ∀ i, slope i < threshold → optimal i = 0)
    (mass : total layers candidate = total layers optimal) :
    total layers (fun i => candidate i * slope i) ≤
      total layers (fun i => optimal i * slope i) := by
  have h := total_mono layers
    (fun i => candidate i * (slope i - threshold))
    (fun i => optimal i * (slope i - threshold)) (fun i => by
      rcases Int.lt_trichotomy (slope i) threshold with low | same | high
      · rw [empty i low, Int.zero_mul]
        exact Int.mul_nonpos_of_nonneg_of_nonpos (nonnegative i) (by omega)
      · simp only [same, Int.sub_self, Int.mul_zero, Int.le_refl]
      · rw [fill i high]
        exact Int.mul_le_mul_of_nonneg_right (fits i) (by omega))
  simp only [Int.mul_sub, total_sub, total_scale, mass] at h
  omega

#print axioms erasure_layer_overlap
#print axioms erasure_layer_weighted_overlap
#print axioms erasure_marginal_allocation_optimal

/-- For a target breakpoint, its covered layers can receive at most both
    the total coordinate allocation and the target mass. -/
theorem erasure_layer_repacking {I : Type} (covered uncovered : List I)
    (allocation width : I → Int) (target : Int)
    (nonnegative : ∀ i, 0 ≤ allocation i)
    (bounded : ∀ i, allocation i ≤ width i)
    (breakpoint : total covered width = target) :
    total covered allocation ≤ min
      (total covered allocation + total uncovered allocation) target := by
  apply Int.le_min.mpr
  constructor
  · have rest := total_mono uncovered (fun _ => 0) allocation nonnegative
    rw [total_zero] at rest
    omega
  · rw [← breakpoint]
    exact total_mono covered allocation width bounded

/-- If clipping occurs above every target, refilling above the clipped
    amount cannot reduce any overlap. -/
theorem erasure_refill_at_coordinate_max (original cap target refilled : Int)
    (maximal : target ≤ cap) (refill : min original cap ≤ refilled) :
    min original target ≤ min refilled target := by
  apply Int.le_min.mpr
  exact ⟨Int.le_trans (Int.le_min.mpr ⟨Int.min_le_left ..,
    Int.le_trans (Int.min_le_right ..) maximal⟩) refill, Int.min_le_right ..⟩

/-- The one-report variation error is recovered mass minus coordinate overlap. -/
theorem erasure_error_from_overlap {I : Type} (observations : List I)
    (recovered target : I → Int) (nonnegative : ∀ i, 0 ≤ recovered i) :
    positiveMass observations (fun i => recovered i - target i) =
      total observations recovered - total observations (fun i => min (recovered i) (target i)) := by
  unfold positiveMass
  rw [← total_sub]
  congr 1
  funext i
  exact erasure_residual_from_overlap (recovered i) (target i)  true (nonnegative i)

#print axioms erasure_layer_repacking
#print axioms erasure_refill_at_coordinate_max
#print axioms erasure_error_from_overlap

/-- Cap and mass prices bound the overlap score for any feasible fill. -/
theorem erasure_dual_overlap_bound {I : Type} (layers : List I)
    (width fill capPrice score : I → Int) (massPrice mass : Int)
    (nonnegative : ∀ i, 0 ≤ fill i) (fits : ∀ i, fill i ≤ width i)
    (capNonnegative : ∀ i, 0 ≤ capPrice i)
    (column : ∀ i, score i ≤ capPrice i + massPrice)
    (budget : total layers fill = mass) :
    total layers (fun i => score i * fill i) ≤
      total layers (fun i => capPrice i * width i) + massPrice * mass := by
  have h := total_mono layers (fun i => score i * fill i)
    (fun i => (capPrice i + massPrice) * fill i) (fun i =>
      Int.mul_le_mul_of_nonneg_right (column i) (nonnegative i))
  simp only [Int.add_mul, total_add, Int.mul_comm massPrice, total_scale, budget] at h
  rw [Int.mul_comm mass massPrice] at h
  have cap := total_mono layers (fun i => capPrice i * fill i)
    (fun i => capPrice i * width i) (fun i => Int.mul_le_mul_of_nonneg_left
      (fits i) (capNonnegative i))
  omega

/-- Summing the dual cap bound gives the raw prior's lower bound.
    Padding a row cannot lower its weighted error. -/
theorem erasure_row_prices_certify {T I : Type} (parameters : List T) (layers : List I)
    (weights : T → Int) (covered : T → I → Bool) (width fill capPrice : I → Int)
    (massPrice mass padding paddedError : Int)
    (nonnegative : ∀ i, 0 ≤ fill i) (fits : ∀ i, fill i ≤ width i)
    (capNonnegative : ∀ i, 0 ≤ capPrice i)
    (column : ∀ i, total parameters (fun t => if covered t i then weights t else 0) ≤
      capPrice i + massPrice)
    (budget : total layers fill = mass)
    (paddingNonnegative : 0 ≤ padding) (errorNonnegative : 0 ≤ paddedError) :
    mass * total parameters weights - total layers (fun i => capPrice i * width i) -
      massPrice * mass ≤
      total parameters (fun t => weights t *
        (mass - total layers (fun i => if covered t i then fill i else 0))) +
        padding * paddedError := by
  have cap := erasure_dual_overlap_bound layers width fill capPrice
    (fun i => total parameters (fun t => if covered t i then weights t else 0))
    massPrice mass nonnegative fits capNonnegative column budget
  have overlap := prior_support_overlap_total parameters layers covered weights fill
  have expand : total parameters (fun t => weights t *
      (mass - total layers (fun i => if covered t i then fill i else 0))) =
      total parameters weights * mass -
        total layers (fun i => total parameters (fun t => if covered t i then weights t else 0) *
          fill i) := by
    simp only [Int.mul_sub, total_sub, total_scale, overlap]
  rw [expand, Int.mul_comm mass (total parameters weights)]
  have padded := Int.mul_nonneg paddingNonnegative errorNonnegative
  omega

#print axioms erasure_dual_overlap_bound
#print axioms erasure_row_prices_certify

/-- Dividing a fiber by its report mass multiplies its prior weight by that mass. -/
theorem fiber_conditional_error_scale {I : Type} (fiber : List I)
    (residual : I → Int) (reportMass weight : Int) (nonnegative : 0 ≤ reportMass) :
    positiveMass fiber (fun i => residual i * reportMass) * weight =
      positiveMass fiber residual * (reportMass * weight) := by
  rw [positiveMass_scale fiber residual reportMass nonnegative, Int.mul_assoc]

/-- A fixed prior commutes with the sum of fiber residual masses. -/
theorem prior_fiber_error_decomposes {T J I : Type} (parameters : List T)
    (reports : List J) (fiber : J → List I) (residual : T → I → Int)
    (weight : T → Int) :
    total parameters (fun t => total reports (fun j => positiveMass (fiber j) (residual t)) *
      weight t) =
      total reports (fun j => total parameters (fun t => positiveMass (fiber j) (residual t) *
        weight t)) := by
  simp only [← total_scale]
  exact total_swap parameters reports _

/-- Combining independently minimizing fiber rows attains the sum of their minima. -/
theorem prior_fiber_optima_add {J : Type} (reports : List J)
    (minimum combined candidate : J → Int)
    (localMinimum : ∀ j, minimum j ≤ candidate j)
    (attains : ∀ j, combined j = minimum j) :
    total reports combined = total reports minimum ∧
      total reports combined ≤ total reports candidate := by
  have eq : combined = minimum := funext attains
  rw [eq]
  exact ⟨rfl, total_mono reports minimum candidate localMinimum⟩

#print axioms fiber_conditional_error_scale
#print axioms prior_fiber_error_decomposes
#print axioms prior_fiber_optima_add

/-- Nonnegative overlap caps give a dual bound on one coordinate. -/
theorem fiber_overlap_prices_bound (recovered target firstPrice secondPrice weight : Int)
    (nonnegative : 0 ≤ recovered) (targetNonnegative : 0 ≤ target)
    (firstNonnegative : 0 ≤ firstPrice) (secondNonnegative : 0 ≤ secondPrice)
    (covers : weight ≤ firstPrice + secondPrice) :
    min recovered target * weight ≤ recovered * firstPrice + target * secondPrice := by
  have split := Int.mul_le_mul_of_nonneg_left covers
    (Int.le_min.mpr ⟨nonnegative, targetNonnegative⟩)
  rw [Int.mul_add] at split
  exact Int.le_trans split (Int.add_le_add
    (Int.mul_le_mul_of_nonneg_right (Int.min_le_left ..) firstNonnegative)
    (Int.mul_le_mul_of_nonneg_right (Int.min_le_right ..) secondNonnegative))

/-- A fiber's weighted reconstruction cost is bounded by its shared price. -/
theorem fiber_normalization_price_bound {I : Type} (fiber : List I)
    (recovery coefficient : I → Int) (price scale : Int)
    (nonnegative : ∀ i, 0 ≤ recovery i)
    (bound : ∀ i, coefficient i ≤ price) (stochastic : total fiber recovery = scale) :
    total fiber (fun i => recovery i * coefficient i) ≤ scale * price := by
  have h := total_mono fiber _ (fun i => recovery i * price)
    (fun i => Int.mul_le_mul_of_nonneg_left (bound i) (nonnegative i))
  rwa [total_scale, stochastic] at h

/-- Any feasible recorded overlap bounds the actual residual from above. -/
theorem fiber_overlap_allowance {I : Type} (observations : List I)
    (recovered target overlap : I → Int) (mass allowance : Int)
    (nonnegative : ∀ i, 0 ≤ recovered i) (rowMass : total observations recovered = mass)
    (recoveryCap : ∀ i, overlap i ≤ recovered i)
    (targetCap : ∀ i, overlap i ≤ target i)
    (budget : mass ≤ total observations overlap + allowance) :
    positiveMass observations (fun i => recovered i - target i) ≤ allowance := by
  rw [erasure_error_from_overlap observations recovered target nonnegative, rowMass]
  have h := total_mono observations overlap (fun i => min (recovered i) (target i))
    (fun i => Int.le_min.mpr ⟨recoveryCap i, targetCap i⟩)
  omega

#print axioms fiber_overlap_prices_bound
#print axioms fiber_normalization_price_bound
#print axioms fiber_overlap_allowance

/-- Increasing the normalization cap by the positive column violation
    yields a feasible cap and leaves an already feasible column unchanged. -/
theorem cross_fiber_repaired_column (score cap : Int) :
    score ≤ cap + positivePart (score - cap) := by
  unfold positivePart
  omega

/-- The repair for a column is the smallest nonnegative increment that covers it. -/
theorem cross_fiber_column_repair_minimal (score cap increment : Int)
    (nonnegative : 0 ≤ increment) (feasible : score ≤ cap + increment) :
    positivePart (score - cap) ≤ increment := by
  unfold positivePart
  omega

/-- For all recovery columns, a report cap controls the weighted overlap
    contribution of the recovered masses under an unrestricted kernel. -/
theorem cross_fiber_recovery_price_bound {T J I : Type}
    (parameters : List T) (reports : List J) (observations : List I)
    (reportMass : T → J → Int) (recoveryPrice : T → I → Int)
    (kernel : J → I → Int) (cap : J → Int) (denominator : Int)
    (nonnegative : ∀ j i, 0 ≤ kernel j i)
    (normalized : ∀ j, total observations (kernel j) = denominator)
    (columns : ∀ j i, total parameters (fun t => reportMass t j * recoveryPrice t i) ≤ cap j) :
    total parameters (fun t => total observations (fun i =>
      simulate reports (reportMass t) kernel i * recoveryPrice t i)) ≤
      total reports cap * denominator := by
  have exchange := weighted_simulation_sum parameters reports observations reportMass
    (fun _ => 1) recoveryPrice kernel
  simp only [Int.mul_one, eventScore, Int.one_mul] at exchange
  rw [exchange, ← total_scale]
  apply total_mono
  intro j
  have h := fiber_normalization_price_bound observations (kernel j)
    (fun i => total parameters (fun t => reportMass t j * recoveryPrice t i))
    (cap j) denominator (nonnegative j) (columns j) (normalized j)
  simpa only [Int.mul_comm] using h

#print axioms cross_fiber_repaired_column
#print axioms cross_fiber_column_repair_minimal
#print axioms cross_fiber_recovery_price_bound

/-- Zero-extension from a master preserves its contribution to an equality or cost row. -/
theorem priced_zero_extension_row {J : Type} (present omitted : List J)
    (coefficient primal : J → Int) (zero : ∀ j ∈ omitted, primal j = 0) :
    total (present ++ omitted) (fun j => coefficient j * primal j) =
      total present (fun j => coefficient j * primal j) := by
  have noContribution (items : List J) (vanishes : ∀ j ∈ items, primal j = 0) :
      total items (fun j => coefficient j * primal j) = 0 := by
    induction items with
    | nil => rfl
    | cons j rest ih =>
      change coefficient j * primal j + total rest (fun k => coefficient k * primal k) = 0
      rw [vanishes j (List.mem_cons_self ..), Int.mul_zero,
        ih (fun k hk => vanishes k (List.mem_cons_of_mem _ hk)), Int.add_zero]
  have rest := noContribution omitted zero
  unfold total at rest ⊢
  rw [List.map_append, List.sum_append, rest, Int.add_zero]

/-- A positive recovery score cannot come from a column already certified by the master. -/
theorem priced_violated_column_is_missing {J : Type} (present : J → Prop)
    (score : J → Int) (feasible : ∀ j, present j → score j ≤ 0)
    (j : J) (violated : 0 < score j) :
    ¬ present j := by
  intro admitted
  exact Int.not_lt_of_ge (feasible j admitted) violated

/-- Pricing the omitted recovery columns completes the dual inequalities. -/
theorem priced_full_dual_feasible {J : Type} (present : J → Prop)
    (score cost : J → Int) (scale : Int)
    (master : ∀ j, present j → score j ≤ cost j * scale)
    (omittedCost : ∀ j, ¬ present j → cost j = 0)
    (pricing : ∀ j, ¬ present j → score j ≤ 0) :
    ∀ j, score j ≤ cost j * scale := by
  intro j
  refine Decidable.byContradiction fun bad => ?_
  have absent : ¬ present j := fun included => bad (master j included)
  apply bad
  rw [omittedCost j absent, Int.zero_mul]
  exact pricing j absent

/-- An unchanged master objective is optimal after pricing when the dual
    matches it and the full candidate residuals satisfy their equalities. -/
theorem priced_master_optimal {I J : Type} (rows : List I) (columns : List J)
    (present : J → Prop) (matrix : I → J → Int) (rhs dual : I → Int)
    (cost candidate : J → Int) (value primalScale dualScale candidateScale : Int)
    (dualPositive : 0 < dualScale) (primalNonnegative : 0 ≤ primalScale)
    (nonnegative : ∀ j, 0 ≤ candidate j)
    (candidateRows : ∀ i, total columns (fun j => matrix i j * candidate j) =
      rhs i * candidateScale)
    (master : ∀ j, present j → total rows (fun i => matrix i j * dual i) ≤ cost j * dualScale)
    (omittedCost : ∀ j, ¬ present j → cost j = 0)
    (pricing : ∀ j, ¬ present j → total rows (fun i => matrix i j * dual i) ≤ 0)
    (matched : total rows (fun i => rhs i * dual i) * primalScale = value * dualScale) :
    value * candidateScale ≤ total columns (fun j => cost j * candidate j) * primalScale := by
  have feasible := priced_full_dual_feasible present _ cost dualScale master omittedCost pricing
  have lower := standard_weak_duality_scaled rows columns matrix rhs dual cost candidate
    candidateScale dualScale nonnegative candidateRows feasible
  exact standard_zero_gap_optimal_scaled _ _ _ _ _ _ dualPositive primalNonnegative matched lower

#print axioms priced_zero_extension_row
#print axioms priced_violated_column_is_missing
#print axioms priced_full_dual_feasible
#print axioms priced_master_optimal

/-- Clipping the recovery cap price keeps the payoff in its prior budget
    and charges at most the target-cap price for its complement. -/
theorem recovery_payoff_clipping (a b weight : Int)
    (aNonnegative : 0 ≤ a) (bNonnegative : 0 ≤ b) (weightNonnegative : 0 ≤ weight)
    (covers : weight ≤ a + b) :
    let payoff := min a weight
    0 ≤ payoff ∧ payoff ≤ weight ∧ payoff ≤ a ∧ weight - payoff ≤ b := by
  dsimp
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Clipping recovery cap prices preserves every nonnegative report score bound. -/
theorem recovery_clipped_score_le {T : Type} (parameters : List T)
    (reported recoveryPrice weight : T → Int) (nonnegative : ∀ t, 0 ≤ reported t) :
    total parameters (fun t => reported t * min (recoveryPrice t) (weight t)) ≤
      total parameters (fun t => reported t * recoveryPrice t) := by
  apply total_mono
  intro t
  exact Int.mul_le_mul_of_nonneg_left (Int.min_le_left ..) (nonnegative t)

/-- The identity decision rule loses at most the total target-cap charge. -/
theorem recovery_payoff_identity_lower {T I : Type} (parameters : List T) (outputs : List I)
    (target recoveryPrice targetPrice : T → I → Int) (weight : T → Int) (mass : Int)
    (nonnegative : ∀ t i, 0 ≤ target t i)
    (rowMass : ∀ t, total outputs (target t) = mass)
    (complement : ∀ t i, 0 < target t i →
      weight t - min (recoveryPrice t i) (weight t) ≤ targetPrice t i) :
    total parameters weight * mass - total parameters (fun t =>
      total outputs (fun i => target t i * targetPrice t i)) ≤
      total parameters (fun t => total outputs (fun i => target t i *
        min (recoveryPrice t i) (weight t))) := by
  have h := total_mono parameters
    (fun t => total outputs (fun i => target t i *
      (weight t - min (recoveryPrice t i) (weight t))))
    (fun t => total outputs (fun i => target t i * targetPrice t i))
    (fun t => total_mono outputs _ _ (fun i => by
      by_cases positive : 0 < target t i
      · exact Int.mul_le_mul_of_nonneg_left (complement t i positive) (nonnegative t i)
      · have zero : target t i = 0 := by have h := nonnegative t i; omega
        simp only [zero, Int.zero_mul, Int.le_refl]))
  simp only [Int.mul_sub, total_sub, total_scale, rowMass, Int.mul_comm mass] at h
  omega

#print axioms recovery_payoff_clipping
#print axioms recovery_clipped_score_le
#print axioms recovery_payoff_identity_lower

/-- Bounded decision payoffs are controlled by the weighted sum of row errors. -/
theorem recovery_decision_gap_le_weighted_error {T I : Type}
    (parameters : List T) (observations : List I)
    (delta payoff : T → I → Int) (weight : T → Int)
    (balanced : ∀ t, total observations (delta t) = 0)
    (range : ∀ t i, 0 ≤ payoff t i ∧ payoff t i ≤ weight t) :
    total parameters (fun t => -(total observations (fun i => delta t i * payoff t i))) ≤
      total parameters (fun t => positiveMass observations (delta t) * weight t) := by
  apply total_mono
  intro t
  have h := (bounded_loss observations (delta t) (payoff t) (weight t)
    (balanced t) (range t)).1
  change -(positiveMass observations (delta t) * weight t) ≤
    total observations (fun i => delta t i * payoff t i) at h
  omega

/-- Equality of the weighted mean with its upper bound forces every
    positively weighted row in the list to attain that bound. -/
theorem recovery_prior_support_attains {T : Type} (parameters : List T)
    (error weight : T → Int) (worst : Int)
    (weightNonnegative : ∀ t, 0 ≤ weight t) (bounded : ∀ t, error t ≤ worst)
    (matched : total parameters (fun t => error t * weight t) = total parameters weight * worst)
    (t : T) (present : t ∈ parameters) (positive : 0 < weight t) :
    error t = worst := by
  let slack := fun u => (worst - error u) * weight u
  have nonnegative (u : T) : 0 ≤ slack u :=
    Int.mul_nonneg (by have h := bounded u; omega) (weightNonnegative u)
  have sumZero : total parameters slack = 0 := by
    simp only [slack, Int.sub_mul, total_sub, Int.mul_comm worst, total_scale, matched, Int.sub_self]
  have included (items : List T) (member : t ∈ items) : slack t ≤ total items slack := by
    induction items with
    | nil => simp at member
    | cons u rest ih =>
      change slack t ≤ slack u + total rest slack
      rcases List.mem_cons.mp member with same | later
      · subst u
        have h := total_mono rest (fun _ => 0) slack nonnegative
        rw [total_zero] at h
        omega
      · have h := ih later
        have h' := nonnegative u
        omega
  have h := included parameters present
  rw [sumZero] at h
  change (worst - error t) * weight t ≤ 0 at h
  have upper := Int.le_of_mul_le_mul_right (show (worst - error t) * weight t ≤ 0 * weight t by
    rwa [Int.zero_mul]) positive
  have lower := bounded t
  omega

/-- A gap matching the candidate's worst error also matches its weighted
    error and lower-bounds that of every other candidate. -/
theorem recovery_prior_optimal_of_gap (gap weighted worst candidate : Int)
    (lower : gap ≤ weighted) (upper : weighted ≤ worst) (matched : gap = worst)
    (candidateLower : gap ≤ candidate) :
    weighted = worst ∧ weighted ≤ candidate := by
  exact ⟨by omega, by omega⟩

#print axioms recovery_decision_gap_le_weighted_error
#print axioms recovery_prior_support_attains
#print axioms recovery_prior_optimal_of_gap

private theorem total_nonnegative_zero_at {I : Type} (rows : List I) (f : I → Int)
    (nonnegative : ∀ i, 0 ≤ f i) (zero : total rows f = 0)
    (i : I) (present : i ∈ rows) : f i = 0 := by
  induction rows with
  | nil => simp at present
  | cons j tail ih =>
    have bound := total_mono tail (fun _ => 0) f nonnegative
    rw [total_zero] at bound
    change f j + total tail f = 0 at zero
    have head := nonnegative j
    rcases List.mem_cons.mp present with rfl | inTail
    · omega
    · exact ih (by omega) inTail

/-- At a report, stochastic normalization expresses the decision-score loss
    as a sum of the individual output slacks. -/
theorem recovery_report_slack_identity {I : Type} (outputs : List I)
    (mass score : I → Int) (best scale : Int) (normalized : total outputs mass = scale) :
    total outputs (fun i => mass i * (best - score i)) =
      scale * best - total outputs (fun i => mass i * score i) := by
  simp only [Int.mul_sub, total_sub, total_scale, normalized]

/-- Zero decision slack excludes any recovery output whose induced action
    has a strictly smaller score at that report. -/
theorem recovery_optimal_output_score {I : Type} (outputs : List I)
    (mass score : I → Int) (best : Int)
    (nonnegative : ∀ i, 0 ≤ mass i) (bounded : ∀ i, score i ≤ best)
    (tight : total outputs (fun i => mass i * (best - score i)) = 0)
    (i : I) (present : i ∈ outputs) (used : 0 < mass i) : score i = best := by
  have zero := total_nonnegative_zero_at outputs (fun i => mass i * (best - score i))
    (fun i => Int.mul_nonneg (nonnegative i) (by have h := bounded i; omega)) tight i present
  rcases Int.mul_eq_zero.mp zero with h | h
  · omega
  · omega

/-- A coordinate attains the bounded-payoff estimate exactly when the
    payoff saturates at the endpoint selected by the signed residual. -/
theorem recovery_residual_payoff_tight (d payoff weight : Int)
    (_range : 0 ≤ payoff ∧ payoff ≤ weight) :
    positivePart d * weight = d * payoff ↔
      (0 < d → payoff = weight) ∧ (d < 0 → payoff = 0) := by
  by_cases pos : 0 < d
  · rw [positivePart, Int.max_eq_left (by omega)]
    constructor
    · intro h
      have z : d * (weight - payoff) = 0 := by rw [Int.mul_sub, h, Int.sub_self]
      rcases Int.mul_eq_zero.mp z with zero | zero
      · omega
      · exact ⟨fun _ => by omega, fun _ => by omega⟩
    · intro h
      rw [h.1 pos]
  · rw [positivePart, Int.max_eq_right (by omega), Int.zero_mul]
    constructor
    · intro h
      refine ⟨fun hp => by omega, fun hn => ?_⟩
      rcases Int.mul_eq_zero.mp h.symm with zero | zero
      · omega
      · exact zero
    · intro h
      by_cases neg : d < 0
      · rw [h.2 neg, Int.mul_zero]
      · have eq : d = 0 := by omega
        rw [eq, Int.zero_mul]

/-- The global variation slack splits into nonnegative coordinate slacks. -/
theorem recovery_variation_tight_at {T I : Type} (parameters : List T) (outputs : List I)
    (delta payoff : T → I → Int) (weight : T → Int)
    (range : ∀ t i, 0 ≤ payoff t i ∧ payoff t i ≤ weight t)
    (tight : total parameters (fun t => total outputs
      (fun i => positivePart (delta t i) * weight t - delta t i * payoff t i)) = 0)
    (t : T) (row : t ∈ parameters) (i : I) (column : i ∈ outputs) :
    (0 < delta t i → payoff t i = weight t) ∧ (delta t i < 0 → payoff t i = 0) := by
  let slack := fun t i => positivePart (delta t i) * weight t - delta t i * payoff t i
  have nonnegative (t : T) (i : I) : 0 ≤ slack t i := by
    unfold slack positivePart
    by_cases h : 0 ≤ delta t i
    · rw [Int.max_eq_left h, ← Int.mul_sub]
      exact Int.mul_nonneg h (by have b := (range t i).2; omega)
    · rw [Int.max_eq_right (by omega), Int.zero_mul, Int.zero_sub, Int.neg_nonneg]
      exact Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (range t i).1
  have rowZero := total_nonnegative_zero_at parameters (fun t => total outputs (slack t))
    (fun t => by simpa only [total_zero] using total_mono outputs (fun _ => 0) (slack t) (nonnegative t))
    tight t row
  have entryZero := total_nonnegative_zero_at outputs (slack t) (nonnegative t) rowZero i column
  exact (recovery_residual_payoff_tight _ _ _ (range t i)).mp (by dsimp [slack] at entryZero; omega)

/-- Equality between the extreme scores forces both intermediate slacks to vanish. -/
theorem recovery_optimality_squeeze (gap payoffLoss weighted bound : Int)
    (decision : gap ≤ payoffLoss) (variation : payoffLoss ≤ weighted)
    (uniform : weighted ≤ bound) (matched : gap = bound) :
    gap = payoffLoss ∧ payoffLoss = weighted := ⟨by omega, by omega⟩

#print axioms recovery_report_slack_identity
#print axioms recovery_optimal_output_score
#print axioms recovery_residual_payoff_tight
#print axioms recovery_variation_tight_at
#print axioms recovery_optimality_squeeze

/-- A residual interpolates with the same weights as its recovered mass. -/
theorem recovery_segment_residual (target left right a b : Int) :
    target * (a + b) - (left * a + right * b) =
      (target - left) * a + (target - right) * b := by
  simp only [Int.mul_add, Int.sub_mul]
  omega

/-- A positive-part crossing from negative to positive adds the slope
    of the underlying affine residual at its zero. -/
theorem recovery_segment_crossing_up (slope left right : Int)
    (rising : 0 ≤ slope) (before : left ≤ 0) (after : 0 ≤ right) :
    positivePart (slope * left) = 0 ∧ positivePart (slope * right) = slope * right := by
  exact ⟨Int.max_eq_right (Int.mul_nonpos_of_nonneg_of_nonpos rising before),
    Int.max_eq_left (Int.mul_nonneg rising after)⟩

/-- A positive-part crossing from positive to negative removes a
    negative slope at the same type of breakpoint. -/
theorem recovery_segment_crossing_down (slope left right : Int)
    (falling : slope ≤ 0) (before : left ≤ 0) (after : 0 ≤ right) :
    positivePart (slope * left) = slope * left ∧ positivePart (slope * right) = 0 := by
  exact ⟨Int.max_eq_left (Int.mul_nonneg_of_nonpos_of_nonpos falling before),
    Int.max_eq_right (Int.mul_nonpos_of_nonpos_of_nonneg falling after)⟩

/-- On a piece with fixed residual signs, the row error is the
    interpolation of its endpoint errors. -/
theorem recovery_segment_piece_affine {I : Type} (outputs : List I) (left right : I → Int)
    (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (sameSign : ∀ i, (0 ≤ left i ∧ 0 ≤ right i) ∨ (left i ≤ 0 ∧ right i ≤ 0)) :
    positiveMass outputs (fun i => left i * a + right i * b) =
      positiveMass outputs left * a + positiveMass outputs right * b := by
  unfold positiveMass
  simp only [fun i => positive_part_segment_linear (left i) (right i) a b ha hb (sameSign i),
    total_add, total_scale]

/-- A bound from both endpoints yields a bound at every intermediate mixture. -/
theorem recovery_segment_row_convex {I : Type} (outputs : List I) (left right : I → Int)
    (a b bound : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (leftBound : positiveMass outputs left ≤ bound) (rightBound : positiveMass outputs right ≤ bound) :
    positiveMass outputs (fun i => left i * a + right i * b) ≤ bound * (a + b) := by
  have h := positiveMass_add_scaled_le outputs (fun i => left i * a) right b hb
  rw [positiveMass_scale outputs left a ha] at h
  rw [Int.mul_add]
  exact Int.le_trans h (Int.add_le_add
    (Int.mul_le_mul_of_nonneg_right leftBound ha)
    (Int.mul_le_mul_of_nonneg_right rightBound hb))

/-- Above and below endpoint values on an affine piece reduce to a
    single inequality in the interpolation parameter, in scaled units. -/
theorem recovery_segment_piece_bound (left right cap point scale : Int) :
    left * (scale - point) + right * point ≤ cap * scale ↔
      (right - left) * point ≤ (cap - left) * scale := by
  simp only [Int.mul_sub, Int.sub_mul]
  constructor <;> intro h <;> omega

#print axioms recovery_segment_residual
#print axioms recovery_segment_crossing_up
#print axioms recovery_segment_crossing_down
#print axioms recovery_segment_piece_affine
#print axioms recovery_segment_row_convex
#print axioms recovery_segment_piece_bound

/-- A row residual after perturbing both experiments is the sum of the
    simulated report change, the original residual, and the target change. -/
theorem recovery_perturbation_row_bound {I J : Type} (reports : List I) (outputs : List J)
    (p p' : I → Int) (q q' : J → Int) (kernel : I → J → Int) (scale : Int)
    (nonnegative : 0 ≤ scale) (kernelNonnegative : ∀ i j, 0 ≤ kernel i j)
    (normalized : ∀ i, total outputs (kernel i) = scale) :
    positiveMass outputs (fun j => simulate reports p' kernel j - q' j * scale) ≤
      positiveMass outputs (fun j => simulate reports p kernel j - q j * scale) +
        (positiveMass reports (fun i => p' i - p i) +
          positiveMass outputs (fun j => q j - q' j)) * scale := by
  let reportChange := fun j => simulate reports (fun i => p' i - p i) kernel j
  let residual := fun j => simulate reports p kernel j - q j * scale
  let fineChange := fun j => q j - q' j
  have split (j : J) :
      simulate reports p' kernel j - q' j * scale =
        (reportChange j + residual j) + fineChange j * scale := by
    unfold reportChange residual fineChange simulate
    simp only [Int.sub_mul, total_sub]
    omega
  simp only [split]
  have first := positiveMass_add_scaled_le outputs (fun j => reportChange j + residual j)
    fineChange scale nonnegative
  have second := positiveMass_add_scaled_le outputs reportChange residual 1 (by decide)
  simp only [Int.mul_one] at second
  have third := simulation_contracts_positive_mass reports outputs
    (fun i => p' i - p i) kernel scale kernelNonnegative normalized
  change positiveMass outputs reportChange ≤ _ at third
  rw [Int.add_mul]
  change _ ≤ positiveMass outputs residual + (_ + positiveMass outputs fineChange * scale)
  omega

/-- A pointwise perturbation bound transfers to prior-weighted error. -/
theorem recovery_perturbation_weighted {T : Type} (parameters : List T)
    (old new change weight : T → Int) (nonnegative : ∀ t, 0 ≤ weight t)
    (row : ∀ t, old t ≤ new t + change t) :
    total parameters (fun t => old t * weight t) ≤
      total parameters (fun t => new t * weight t) +
        total parameters (fun t => change t * weight t) := by
  have h := total_mono parameters (fun t => old t * weight t)
    (fun t => (new t + change t) * weight t)
    (fun t => Int.mul_le_mul_of_nonneg_right (row t) (nonnegative t))
  simpa only [Int.add_mul, total_add] using h

/-- The same payoff problem changes its Bayes gap by at most the sum of
    its two score changes. -/
theorem recovery_perturbation_decision_gap (oldFine newFine oldReport newReport fineChange reportChange : Int)
    (fine : oldFine ≤ newFine + fineChange)
    (report : newReport ≤ oldReport + reportChange) :
    oldFine - oldReport - (fineChange + reportChange) ≤ newFine - newReport := by omega

/-- A single bound for the two-sided changes transports both sides of a
    matching decision and recovery certificate. -/
theorem recovery_perturbation_bracket (value oldGap newGap weightedChange newError maxChange : Int)
    (gap : oldGap - weightedChange ≤ newGap)
    (lower : newGap ≤ value) (upper : value ≤ newError)
    (error : newError ≤ oldGap + maxChange) :
    oldGap - weightedChange ≤ value ∧ value ≤ oldGap + maxChange := ⟨by omega, by omega⟩

#print axioms recovery_perturbation_row_bound
#print axioms recovery_perturbation_weighted
#print axioms recovery_perturbation_decision_gap
#print axioms recovery_perturbation_bracket

/-- A balanced residual measures only the oscillation of a payoff. -/
theorem recovery_payoff_oscillation {I : Type} (outcomes : List I) (delta payoff : I → Int)
    (floor ceiling : Int) (balanced : total outcomes delta = 0)
    (range : ∀ i, floor ≤ payoff i ∧ payoff i ≤ ceiling) :
    -(positiveMass outcomes delta * (ceiling - floor)) ≤
      total outcomes (fun i => delta i * payoff i) ∧
      total outcomes (fun i => delta i * payoff i) ≤
        positiveMass outcomes delta * (ceiling - floor) := by
  let shifted := fun i => payoff i - floor
  have limits (i : I) : 0 ≤ shifted i ∧ shifted i ≤ ceiling - floor := by
    have h := range i
    dsimp [shifted]
    exact ⟨by omega, by omega⟩
  have score : total outcomes (fun i => delta i * shifted i) =
      total outcomes (fun i => delta i * payoff i) := by
    simp [shifted, Int.mul_sub, total_sub, total_scale, balanced]
  have bound := bounded_loss outcomes delta shifted (ceiling - floor) balanced limits
  dsimp at bound
  rw [score] at bound
  exact bound

/-- The signed score change of an action upper-bounds the change of
    the optimal score when that action is optimal on the new law. -/
theorem recovery_report_optimum_change {A : Type} (old new : A → Int)
    (oldBest newBest deltaBest : Int) (chosen : A)
    (oldBound : old chosen ≤ oldBest) (newEq : new chosen = newBest)
    (deltaBound : new chosen - old chosen ≤ deltaBest) :
    newBest - oldBest ≤ deltaBest := by omega

/-- Evaluate an old fine optimizer and bound the improvement of every
    report optimizer to transport the signed decision gap. -/
theorem recovery_directional_gap_bound (oldFine newFine oldReport newReport fineChange reportChange : Int)
    (fine : oldFine + fineChange ≤ newFine)
    (report : newReport - oldReport ≤ reportChange) :
    oldFine - oldReport + fineChange - reportChange ≤ newFine - newReport := by omega

#print axioms recovery_payoff_oscillation
#print axioms recovery_report_optimum_change
#print axioms recovery_directional_gap_bound

end BoundedLoss
