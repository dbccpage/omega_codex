import Gln.Reciprocity.FontaineMazur.DeRham.MovingFamily.FiltrationSteps
import Gln.Reciprocity.FontaineMazur.Ground.Product.LatticesInProducts

noncomputable section

open Finset MetricLattice

namespace FontaineMazurTheory.DeRham.Moving

variable {Λ : DepthSpace} {E W B : Bundle Λ} {δ : Λ}

theorem lengthMod_sup_add_inf_le (hδ : 0 ≤ δ) (U' U C : B.Sub) :
    lengthMod δ (U' ⊔ C) (U ⊔ C) + lengthMod δ (U' ⊓ C) (U ⊓ C) ≤
      lengthMod δ U' U + contact δ U' C + contact δ U C := by
  have h₁ := relVal_inf_add_relVal_sup_le (U'.red δ) (U.red δ) (C.red δ) (C.red δ)
  have h₂ := (relVal_mono le_rfl (Bundle.Sub.red_sup_red_le δ U C)).trans
    (relVal_triangle ((U' ⊔ C).red δ) (U'.red δ ⊔ C.red δ) _)
  have h₃ := (relVal_mono (Bundle.Sub.le_red_inf_red δ U' C) le_rfl).trans
    (relVal_triangle _ (U.red δ ⊓ C.red δ) ((U ⊓ C).red δ))
  rw [relVal_eq_zero_iff.2 (le_refl (C.red δ))] at h₁
  rw [relVal_red_sup hδ] at h₂
  rw [relVal_red_inf hδ] at h₃
  simp only [lengthMod]; linarith

variable (E W) in
structure Chain where
  length : ℕ
  condition : ℕ → E.Sub
  frame : ℕ → Embedding W W

namespace Chain

variable (C : Chain E W) (t : Tensor E W B)

def before (k : ℕ) : E.Sub := (range k).inf C.condition

def rank : ℝ := E.dim - val (C.before C.length)

def rest (U : B.Sub) (k : ℕ) : B.Sub := U ⊓ t.left (C.before k)

def lead (U : B.Sub) (k : ℕ) : B.Sub := C.rest t U k ⊔ t.left (C.condition k)

def conditionStepSubspace (Y : W.Sub) (k : ℕ) : B.Sub :=
  t.left (C.condition k) ⊔ t.left (C.before k) ⊓ t.right ((C.frame k).sub Y)

def leadingTermDistance (U : B.Sub) (Y : W.Sub) : ℝ := ∑ k ∈ range C.length, dist (C.lead t U k) (C.conditionStepSubspace t Y k)

def collision (δ : Λ) (U : B.Sub) : ℝ :=
  ∑ k ∈ range C.length, contact δ (C.rest t U k) (t.left (C.condition k))

structure HeightLE (H : ℝ) : Prop where
  finDeg : ∀ k < C.length, (t.left (C.condition k)).FinDeg
  le : -H ≤ ∑ k ∈ range C.length, (t.left (C.condition k)).deg

@[simp] theorem before_zero : C.before 0 = ⊤ := rfl

theorem before_succ (k : ℕ) : C.before (k + 1) = C.before k ⊓ C.condition k := by
  rw [before, range_add_one, inf_insert, inf_comm]; rfl

@[simp] theorem rest_zero (U : B.Sub) : C.rest t U 0 = U := by simp [rest]

theorem rest_succ (U : B.Sub) (k : ℕ) : C.rest t U (k + 1) = C.rest t U k ⊓ t.left (C.condition k) := by
  simp [rest, before_succ, inf_assoc]

theorem sum_relVal : ∑ k ∈ range C.length, relVal (C.before k) (C.condition k) = C.rank := by
  simp only [relVal, ← before_succ]
  exact sum_range_sub' (fun k => val (C.before k)) _

theorem leadingTermDistance_eq (U : B.Sub) (Y : W.Sub) : C.leadingTermDistance t U Y =
    2 * ∑ k ∈ range C.length, relVal (C.lead t U k) (C.conditionStepSubspace t Y k) + C.rank * val Y -
      relVal U (t.left (C.before C.length)) := by
  have e : relVal U (t.left (C.before C.length)) = val (C.rest t U 0) - val (C.rest t U C.length) := by
    rw [rest_zero]; rfl
  rw [e, ← sum_range_sub' fun k => val (C.rest t U k), ← sum_relVal, sum_mul, mul_sum, ← sum_add_distrib,
    ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  have h₁ := val_sub_val (C.lead t U k) (C.conditionStepSubspace t Y k)
  have h₂ : val (C.lead t U k) + _ = _ := val_sup_add_val_inf (C.rest t U k) (t.left (C.condition k))
  have h₃ : val (C.conditionStepSubspace t Y k) = _ := t.val_subquotientTensor ..
  rw [Embedding.val_sub] at h₃
  rw [t.val_left] at h₂
  rw [dist_eq_relVal_add_relVal, rest_succ]
  linarith

theorem sum_relVal_lead_le (U Z : B.Sub) (Y : W.Sub) (m N : ℕ)
    (h : ∀ i < N, Z ≤ t.left (C.condition (m + i)) ⊔ t.right ((C.frame (m + i)).sub Y)) :
    ∑ i ∈ range N, relVal (C.lead t U (m + i)) (C.conditionStepSubspace t Y (m + i)) ≤ relVal (C.rest t U m) Z := by
  let f i := relVal (C.rest t U (m + i)) (C.rest t Z (m + i))
  have zero : f 0 = relVal (C.rest t U m) Z := relVal_inf_eq_of_le inf_le_right _
  refine (sum_le_sum (g := fun i => f i - f (i + 1)) fun i hi => ?_).trans ?_
  · have le : C.lead t Z (m + i) ≤ C.conditionStepSubspace t Y (m + i) := by
      refine sup_le ?_ le_sup_left
      rw [conditionStepSubspace, t.left_sup_inf]
      exact le_inf (inf_le_of_right_le (t.left_mono le_sup_right)) (inf_le_of_left_le (h i (mem_range.1 hi)))
    have := relVal_inf_add_relVal_sup_le (C.rest t U (m + i)) (C.rest t Z (m + i))
      (t.left (C.condition (m + i))) (t.left (C.condition (m + i)))
    rw [relVal_eq_zero_iff.2 (le_refl (t.left _)), ← rest_succ, ← rest_succ] at this
    refine (relVal_mono le_rfl le).trans ?_
    simp only [f, lead, ← add_assoc]; linarith
  · rw [sum_range_sub', zero]; exact sub_le_self _ (relVal_nonneg ..)

theorem lengthMod_conditionStepSubspace (hδ : 0 ≤ δ) (Y' Y : W.Sub) (k : ℕ) :
    lengthMod δ (C.conditionStepSubspace t Y' k) (C.conditionStepSubspace t Y k) = relVal (C.before k) (C.condition k) * lengthMod δ Y' Y := by
  have e Y : C.conditionStepSubspace t Y k =
      t.left (C.condition k) ⊔ t.left (C.before k ⊔ C.condition k) ⊓ t.right ((C.frame k).sub Y) := by
    rw [conditionStepSubspace, t.left_sup_inf, t.left_sup_inf, sup_comm (C.before k), sup_left_idem]
  rw [e, e, t.lengthMod_left_sup_left_inf_right hδ le_sup_right, relVal_eq_val_sup_sub, Embedding.lengthMod_sub]

theorem lengthMod_le (hδ : 0 ≤ δ) (U' U : B.Sub) (Y' Y : W.Sub) :
    C.rank * lengthMod δ Y' Y ≤ lengthMod δ U' U + (C.collision t δ U' + C.collision t δ U +
      size δ * (C.leadingTermDistance t U' Y' + C.leadingTermDistance t U Y)) := by
  let f k := lengthMod δ (C.rest t U' k) (C.rest t U k)
  have : ∑ k ∈ range C.length, (f k - f (k + 1)) ≤ lengthMod δ U' U := by
    rw [sum_range_sub']; simpa [f] using lengthMod_nonneg ..
  grw [← this]
  simp only [← sum_relVal, sum_mul, collision, leadingTermDistance, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun k _ => ?_
  have h₁ := lengthMod_sup_add_inf_le hδ (C.rest t U' k) (C.rest t U k) (t.left (C.condition k))
  have h₂ := (abs_le.1 (abs_lengthMod_sub_le hδ (C.lead t U' k) (C.lead t U k) (C.conditionStepSubspace t Y' k) (C.conditionStepSubspace t Y k))).1
  rw [C.lengthMod_conditionStepSubspace t hδ] at h₂
  simp only [f, rest_succ, lead] at h₂ ⊢
  linarith

theorem collision_sum {ι : Type*} {s : Finset ι} {d : ι → Λ} (h : Depth.Apart s d) (U : B.Sub) :
    C.collision t (∑ i ∈ s, d i) U = ∑ i ∈ s, C.collision t (d i) U := by
  simp only [collision, contact_sum h]; exact sum_comm

section Automorphism

variable {T : Embedding B B} {τ : Embedding W W} (left : ∀ A, T.sub (t.left A) = t.left A)

include left

theorem rest_sub (U : B.Sub) (k : ℕ) : C.rest t (T.sub U) k = T.sub (C.rest t U k) := by simp [rest, left]

theorem collision_sub (δ : Λ) (U : B.Sub) : C.collision t δ (T.sub U) = C.collision t δ U :=
  sum_congr rfl fun k _ => by rw [← T.contact_sub (C.rest t U k), left, C.rest_sub t left]

theorem leadingTermDistance_sub (right : ∀ Y, T.sub (t.right Y) = t.right (τ.sub Y))
    (comm : ∀ k Y, τ.sub ((C.frame k).sub Y) = (C.frame k).sub (τ.sub Y)) (U : B.Sub) (Y : W.Sub) :
    C.leadingTermDistance t (T.sub U) (τ.sub Y) = C.leadingTermDistance t U Y :=
  sum_congr rfl fun k _ => by
    rw [← T.dist_sub (C.lead t U k)]
    simp only [lead, conditionStepSubspace, map_sup, map_inf, left, right, comm, C.rest_sub t left]

end Automorphism

namespace HeightLE

variable {C t} {H H' : ℝ} (h : C.HeightLE t H) {U : B.Sub}

include h

theorem mono (le : H ≤ H') : C.HeightLE t H' := ⟨h.finDeg, by linarith [h.le]⟩

theorem finDeg_rest (fin : U.FinDeg) {k : ℕ} (hk : k ≤ C.length) : (C.rest t U k).FinDeg := by
  induction k with
  | zero => simpa
  | succ k ih => rw [rest_succ]; exact (ih (by omega)).inf (h.finDeg k hk)

theorem finDeg_lead (fin : U.FinDeg) {k : ℕ} (hk : k ∈ range C.length) : (C.lead t U k).FinDeg :=
  (h.finDeg_rest fin (mem_range.1 hk).le).sup (h.finDeg k (mem_range.1 hk))

variable [B.IsNeutral]

theorem liouville (hU : U.DegGE (-H')) (hδ : 0 ≤ δ) :
    C.collision t δ U - ∑ k ∈ range C.length, (C.lead t U k).deg ≤ H + H' := by
  have h₁ := sum_le_sum (s := range C.length) fun k hk =>
    FontaineMazurTheory.liouville (h.finDeg_rest hU.finDeg (mem_range.1 hk).le) (h.finDeg k (mem_range.1 hk)) hδ
  have h₂ := sum_range_sub (fun k => (C.rest t U k).deg) C.length
  have h₃ := Bundle.IsNeutral.deg_nonpos (h.finDeg_rest hU.finDeg le_rfl)
  simp only [sum_add_distrib, sum_sub_distrib, rest_succ, rest_zero] at h₁ h₂
  simp only [collision, lead]
  linarith [h.le, hU.le]

theorem collision_le (hU : U.DegGE (-H')) (hδ : 0 ≤ δ) : C.collision t δ U ≤ H + H' := by
  have := sum_nonpos fun k hk => Bundle.IsNeutral.deg_nonpos (h.finDeg_lead hU.finDeg (k := k) hk)
  linarith [h.liouville hU hδ]

theorem fall_le [E.IsNeutral] [W.IsNeutral] (hU : U.DegGE (-H')) (hδ : 0 < δ) {x : RealFiltration W.Sub}
    (hx : x.IsBounded 1) (Y : W.Sub) : C.rank * fall δ x Y ≤ (H + H') / size δ + 4 * C.leadingTermDistance t U Y := by
  have s := size_pos hδ
  have : ∑ k ∈ range C.length, -(C.lead t U k).deg ≤ H + H' := by simpa [collision] using h.liouville hU le_rfl
  grw [← this]
  rw [← sum_relVal, sum_mul, leadingTermDistance, mul_sum, sum_div, ← sum_add_distrib]
  refine sum_le_sum fun k hk => ?_
  rw [← fall_sub hδ (C.frame k)]
  exact relVal_mul_fall_le_of_finDeg t hδ (IsDimensionScalingReading.isBounded_filt _ hx) _ _ _ (h.finDeg_lead hU.finDeg hk)

end HeightLE

end Chain

end FontaineMazurTheory.DeRham.Moving
