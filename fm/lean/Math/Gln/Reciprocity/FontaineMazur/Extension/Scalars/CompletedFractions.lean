import Mathlib
import Gln.ForMathlib.ValuedLattice.Basic

noncomputable section

open MetricLattice UniformSpace

namespace FontaineMazurTheory.Scalars

variable {M L L₁ L₂ : Type} [AddCommMonoid M] [Lattice M] [MetricLattice M]
  [Lattice L] [MetricLattice L] [Lattice L₁] [MetricLattice L₁] [Lattice L₂] [MetricLattice L₂]

structure IsShift (f : L₁ → L₂) : Prop where
  inf : ∀ a b, f (a ⊓ b) = f a ⊓ f b
  val_sub : ∀ a b, val (f a) - val (f b) = val a - val b

namespace IsShift

variable {f : L₁ → L₂} (h : IsShift f) (a b : L₁)
include h

theorem mono : Monotone f := .of_map_inf h.inf

theorem sup : f (a ⊔ b) = f a ⊔ f b := .symm <| eq_of_le_of_val_le (h.mono.le_map_sup a b) <| by
  have := val_sup_add_val_inf (f a) (f b)
  rw [← h.inf] at this
  linarith [h.val_sub (a ⊔ b) a, h.val_sub (a ⊓ b) b, val_sup_add_val_inf a b]

theorem dist_eq : dist (f a) (f b) = dist a b := by
  rw [MetricLattice.dist_eq, ← h.sup, ← h.inf, h.val_sub, MetricLattice.dist_eq]

theorem isometry : Isometry f := .of_dist_eq h.dist_eq

theorem le_iff {a b : L₁} : f a ≤ f b ↔ a ≤ b := by
  rw [← inf_eq_left, ← h.inf, h.isometry.injective.eq_iff, inf_eq_left]

end IsShift

variable [AddAction M L] [AddAction M L₁] [AddAction M L₂]

variable (M L) in
class IsTwist : Prop where
  vadd_inf : ∀ (a : M) (Y Z : L), a +ᵥ (Y ⊓ Z) = (a +ᵥ Y) ⊓ (a +ᵥ Z)
  inf_vadd : ∀ (a b : M) (Y : L), (a ⊓ b) +ᵥ Y = (a +ᵥ Y) ⊓ (b +ᵥ Y)
  val_vadd : ∀ (a : M) (Y : L), val (a +ᵥ Y) = val a + val Y

variable [IsTwist M L] [IsTwist M L₁] [IsTwist M L₂]

namespace IsTwist

theorem right (a : M) : IsShift fun Y : L => a +ᵥ Y := ⟨vadd_inf a, by simp [val_vadd]⟩

theorem left (Y : L) : IsShift fun a : M => a +ᵥ Y := ⟨(inf_vadd · · Y), by simp [val_vadd]⟩

theorem vadd_sup (a : M) (Y Z : L) : a +ᵥ (Y ⊔ Z) = (a +ᵥ Y) ⊔ (a +ᵥ Z) := (right a).sup Y Z

theorem dist_vadd (a : M) (Y Z : L) : dist (a +ᵥ Y) (a +ᵥ Z) = dist Y Z := (right a).dist_eq Y Z

theorem val_add [IsTwist M M] (a b : M) : val (a + b) = val a + val b := val_vadd a b

theorem val_zero [IsTwist M M] : val (0 : M) = 0 := by simpa using val_add (0 : M) 0

end IsTwist

variable (M L) in
structure Pair where
  den : M
  num : L

instance : PseudoMetricSpace (Pair M L) where
  dist p q := dist (q.den +ᵥ p.num) (p.den +ᵥ q.num)
  dist_self _ := dist_self _
  dist_comm _ _ := dist_comm _ _
  dist_triangle p q r := by
    rw [← IsTwist.dist_vadd q.den, ← IsTwist.dist_vadd r.den (q.den +ᵥ p.num),
      ← IsTwist.dist_vadd p.den (r.den +ᵥ q.num), vadd_comm q.den r.den, vadd_comm q.den p.den,
      vadd_comm p.den r.den]
    exact dist_triangle ..

variable (M L) in
def Frac : Type := Completion (Pair M L)

namespace Frac

instance metricSpace : MetricSpace (Frac M L) := inferInstanceAs (MetricSpace (Completion (Pair M L)))

instance instCompleteSpace : CompleteSpace (Frac M L) := inferInstanceAs (CompleteSpace (Completion (Pair M L)))

def mk (a : M) (Y : L) : Frac M L := ((⟨a, Y⟩ : Pair M L) : Completion (Pair M L))

instance instNonempty [h : Nonempty L] : Nonempty (Frac M L) := h.map (mk 0)

theorem dist_mk_mk (a b : M) (Y Z : L) : dist (mk a Y) (mk b Z) = dist (b +ᵥ Y) (a +ᵥ Z) :=
  Completion.dist_eq (α := Pair M L) _ _

@[simp] theorem dist_mk (a : M) (Y Z : L) : dist (mk a Y) (mk a Z) = dist Y Z := by
  rw [dist_mk_mk, IsTwist.dist_vadd]

theorem mk_eq_mk {a b : M} {Y Z : L} : mk a Y = mk b Z ↔ b +ᵥ Y = a +ᵥ Z := by
  rw [← dist_eq_zero, dist_mk_mk, dist_eq_zero]

theorem mk_vadd (b a : M) (Y : L) : mk (b + a) (b +ᵥ Y) = mk a Y := by
  rw [mk_eq_mk, add_comm, add_vadd]

theorem mk_vadd' (b a : M) (Y : L) : mk (a + b) (b +ᵥ Y) = mk a Y := by rw [add_comm, mk_vadd]

theorem denseRange_mk : DenseRange fun p : Pair M L => mk p.den p.num := Completion.denseRange_coe

theorem induction₁ {p : Frac M L → Prop} (h : ∀ a Y, p (mk a Y))
    (closed : IsClosed {x | p x} := by
      first | exact isClosed_eq (by fun_prop) (by fun_prop) | exact isClosed_le (by fun_prop) (by fun_prop)) :
    ∀ x, p x := isClosed_property denseRange_mk closed fun _ => h _ _

theorem induction₂ {p : Frac M L₁ → Frac M L₂ → Prop} (h : ∀ a Y Z, p (mk a Y) (mk a Z))
    (closed : IsClosed {x : Frac M L₁ × Frac M L₂ | p x.1 x.2} := by
      first | exact isClosed_eq (by fun_prop) (by fun_prop) | exact isClosed_le (by fun_prop) (by fun_prop)) :
    ∀ x y, p x y := fun x y =>
  isClosed_property (denseRange_mk.prodMap denseRange_mk) closed (fun ⟨⟨a, Y⟩, b, Z⟩ => by
    have := h (b + a) (b +ᵥ Y) (a +ᵥ Z)
    rwa [mk_vadd, mk_vadd'] at this) (x, y)

theorem induction₃ {p : Frac M L → Frac M L₁ → Frac M L₂ → Prop} (h : ∀ a X Y Z, p (mk a X) (mk a Y) (mk a Z))
    (closed : IsClosed {x : Frac M L × Frac M L₁ × Frac M L₂ | p x.1 x.2.1 x.2.2} := by
      first | exact isClosed_eq (by fun_prop) (by fun_prop) | exact isClosed_le (by fun_prop) (by fun_prop)) :
    ∀ x y z, p x y z := fun x y z =>
  isClosed_property (denseRange_mk.prodMap (denseRange_mk.prodMap denseRange_mk)) closed
    (fun ⟨⟨c, X⟩, ⟨a, Y⟩, b, Z⟩ => by
      have := h (c + (b + a)) ((b + a) +ᵥ X) (c +ᵥ b +ᵥ Y) (c +ᵥ a +ᵥ Z)
      simp only [mk_vadd, mk_vadd'] at this
      exact this) (x, y, z)

section Extend

variable {β : Type} [MetricSpace β] [Nonempty β]

def extend (g : M → L₁ → L₂ → β) (x : Frac M L₁) (y : Frac M L₂) : β :=
  @Classical.epsilon C(Frac M L₁ × Frac M L₂, β) ⟨.const _ Classical.ofNonempty⟩
    (fun F => ∀ a Y Z, F (mk a Y, mk a Z) = g a Y Z) (x, y)

theorem continuous_extend (g : M → L₁ → L₂ → β) : Continuous fun p : _ × _ => extend g p.1 p.2 :=
  ContinuousMap.continuous _

theorem extend_mk [CompleteSpace β] {g : M → L₁ → L₂ → β}
    (inv : ∀ b a Y Z, g (b + a) (b +ᵥ Y) (b +ᵥ Z) = g a Y Z)
    (lip : ∀ a Y Y' Z Z', dist (g a Y Z) (g a Y' Z') ≤ dist Y Y' + dist Z Z') :
    ∀ a Y Z, extend g (mk a Y) (mk a Z) = g a Y Z := by
  let u (p : M × L₁ × L₂) := (mk p.1 p.2.1, mk p.1 p.2.2)
  have dense : DenseRange u := fun p =>
    induction₂ (p := fun x y => (x, y) ∈ closure (Set.range u))
      (fun a Y Z => subset_closure ⟨(a, Y, Z), rfl⟩) isClosed_closure p.1 p.2
  obtain ⟨F, hF, eq⟩ := dense.exists_lipschitzWith_extension (b := fun p => g p.1 p.2.1 p.2.2) (C := 2) <| by
    rintro ⟨a, Y, Z⟩ ⟨b, Y', Z'⟩
    dsimp only [u]
    rw [← inv b a, ← inv a b, add_comm a, Prod.dist_eq, dist_mk_mk, dist_mk_mk, NNReal.coe_two, two_mul]
    exact (lip ..).trans (add_le_add (le_max_left ..) (le_max_right ..))
  exact Classical.epsilon_spec (p := fun F : C(Frac M L₁ × Frac M L₂, β) => ∀ a Y Z, F (mk a Y, mk a Z) = g a Y Z)
    ⟨⟨F, hF.continuous⟩, fun a Y Z => eq (a, Y, Z)⟩

end Extend

def weigh (w : L → ℝ) (c : ℝ) (x : Frac M L) : ℝ := extend (fun (a : M) Y _ => w Y - val a * c) x x

@[fun_prop] theorem continuous_weigh (w : L → ℝ) (c : ℝ) : Continuous (weigh (M := M) w c) :=
  (continuous_extend _).comp₂ continuous_id continuous_id

theorem weigh_mk [IsTwist M M] {w : L → ℝ} {c : ℝ} (inv : ∀ (a : M) Y, w (a +ᵥ Y) = w Y + val a * c)
    (lip : ∀ Y Z, |w Y - w Z| ≤ dist Y Z) (a : M) (Y : L) : weigh w c (mk a Y) = w Y - val a * c :=
  extend_mk (fun _ _ _ _ => by rw [inv, IsTwist.val_add]; ring)
    (fun _ Y Y' _ _ => by rw [dist_sub_right]; exact le_add_of_le_of_nonneg (lip Y Y') dist_nonneg) a Y Y

variable [Nonempty L]

def lift₂ (op : L → L → L) (x y : Frac M L) : Frac M L := extend (fun (a : M) Y Z => mk a (op Y Z)) x y

@[fun_prop] theorem continuous_lift₂ (op : L → L → L) :
    Continuous fun p : Frac M L × Frac M L => lift₂ op p.1 p.2 := continuous_extend _

theorem lift₂_mk {op : L → L → L} (inv : ∀ (a : M) Y Z, a +ᵥ op Y Z = op (a +ᵥ Y) (a +ᵥ Z))
    (lip : ∀ Y Y' Z Z', dist (op Y Z) (op Y' Z') ≤ dist Y Y' + dist Z Z') :
    ∀ (a : M) Y Z, lift₂ op (mk a Y) (mk a Z) = mk a (op Y Z) :=
  extend_mk (fun _ _ _ _ => by rw [← inv, mk_vadd]) (by simpa using lip)

def map₂ (op : L₁ → L₂ → L) (x : Frac M L₁) (y : Frac M L₂) : Frac M L :=
  extend (fun (a : M) Y Z => mk (a + a) (op Y Z)) x y

theorem map₂_mk {op : L₁ → L₂ → L} (left : ∀ (a : M) Y Z, op (a +ᵥ Y) Z = a +ᵥ op Y Z)
    (right : ∀ (a : M) Y Z, op Y (a +ᵥ Z) = a +ᵥ op Y Z) (hl : ∀ Z, IsShift (op · Z)) (hr : ∀ Y, IsShift (op Y))
    (a b : M) (Y Z) : map₂ op (mk a Y) (mk b Z) = mk (a + b) (op Y Z) := by
  rw [← mk_vadd b a Y, ← mk_vadd' a b Z, map₂, extend_mk]
  · simp only [left, right, mk_eq_mk, vadd_vadd]; congr 1; abel
  · intros; simp only [left, right, mk_eq_mk, vadd_vadd]; congr 1; abel
  · intro _ Y Y' Z Z'
    rw [dist_mk, ← (hl Z).dist_eq Y Y', ← (hr Y').dist_eq Z Z']
    exact dist_triangle ..

variable (M L) in
theorem exists_lattice : ∃ _ : Lattice (Frac M L), ContinuousSup (Frac M L) ∧ ContinuousInf (Frac M L) ∧
    ∀ (a : M) (Y Z : L), mk a Y ⊔ mk a Z = mk a (Y ⊔ Z) ∧ mk a Y ⊓ mk a Z = mk a (Y ⊓ Z) := by
  let _ : Max (Frac M L) := ⟨lift₂ (· ⊔ ·)⟩
  let _ : Min (Frac M L) := ⟨lift₂ (· ⊓ ·)⟩
  have c₁ : ContinuousSup (Frac M L) := ⟨continuous_lift₂ _⟩
  have c₂ : ContinuousInf (Frac M L) := ⟨continuous_lift₂ _⟩
  have s : ∀ (a : M) (Y Z : L), mk a Y ⊔ mk a Z = mk a (Y ⊔ Z) := lift₂_mk IsTwist.vadd_sup dist_sup_sup_le_add
  have i : ∀ (a : M) (Y Z : L), mk a Y ⊓ mk a Z = mk a (Y ⊓ Z) := lift₂_mk IsTwist.vadd_inf dist_inf_inf_le_add
  refine ⟨Lattice.mk' ?_ ?_ ?_ ?_ ?_ ?_, c₁, c₂, fun a Y Z => ⟨s a Y Z, i a Y Z⟩⟩
  · exact induction₂ fun _ _ _ => by rw [s, s, sup_comm]
  · exact induction₃ fun _ _ _ _ => by simp only [s, sup_assoc]
  · exact induction₂ fun _ _ _ => by rw [i, i, inf_comm]
  · exact induction₃ fun _ _ _ _ => by simp only [i, inf_assoc]
  · exact induction₂ fun _ _ _ => by rw [i, s, sup_inf_self]
  · exact induction₂ fun _ _ _ => by rw [s, i, inf_sup_self]

instance : Lattice (Frac M L) := (exists_lattice M L).choose

instance : ContinuousSup (Frac M L) := (exists_lattice M L).choose_spec.1

instance : ContinuousInf (Frac M L) := (exists_lattice M L).choose_spec.2.1

@[simp] theorem mk_sup (a : M) (Y Z : L) : mk a Y ⊔ mk a Z = mk a (Y ⊔ Z) :=
  ((exists_lattice M L).choose_spec.2.2 a Y Z).1

@[simp] theorem mk_inf (a : M) (Y Z : L) : mk a Y ⊓ mk a Z = mk a (Y ⊓ Z) :=
  ((exists_lattice M L).choose_spec.2.2 a Y Z).2

variable [IsTwist M M]

omit [Nonempty L] in
theorem weigh_val (a : M) (Y : L) : weigh val 1 (mk a Y) = val Y - val a := by
  rw [weigh_mk (by simp [IsTwist.val_vadd, add_comm]) abs_val_sub_val_le, mul_one]

theorem dist_eq_weigh : ∀ x y : Frac M L, dist x y = weigh val 1 (x ⊔ y) - weigh val 1 (x ⊓ y) :=
  induction₂ fun _ Y Z => by simpa [weigh_val] using MetricLattice.dist_eq Y Z

instance : MetricLattice (Frac M L) where
  toMetricSpace := metricSpace
  val := weigh val 1
  val_sup_add_val_inf := induction₂ fun _ Y Z => by
    simp only [mk_sup, mk_inf, weigh_val]; linarith [val_sup_add_val_inf Y Z]
  dist_eq := dist_eq_weigh

@[simp] theorem val_mk (a : M) (Y : L) : val (mk a Y) = val Y - val a := weigh_val a Y

theorem isShift_mk (a : M) : IsShift (mk a : L → _) := ⟨by simp, by simp⟩

@[simp] theorem mk_le_mk {a : M} {Y Z : L} : mk a Y ≤ mk a Z ↔ Y ≤ Z := (isShift_mk a).le_iff

@[simp] theorem relVal_mk (a : M) (Y Z : L) : relVal (mk a Y) (mk a Z) = relVal Y Z := by simp [relVal]

def twist (δ : Frac M M) (x : Frac M L) : Frac M L := map₂ (fun (b : M) (Y : L) => b +ᵥ Y) δ x

@[fun_prop] theorem continuous_twist : Continuous fun p : Frac M M × Frac M L => twist p.1 p.2 :=
  continuous_extend _

@[simp] theorem twist_mk (a b c : M) (Y : L) : twist (mk a c) (mk b Y) = mk (a + b) (c +ᵥ Y) :=
  map₂_mk add_vadd (fun _ _ _ => vadd_comm ..) IsTwist.left IsTwist.right ..

theorem twist_inf : ∀ (δ : Frac M M) (x y : Frac M L), twist δ (x ⊓ y) = twist δ x ⊓ twist δ y :=
  induction₃ fun _ _ _ _ => by simp [IsTwist.vadd_inf]

theorem inf_twist : ∀ (δ η : Frac M M) (x : Frac M L), twist (δ ⊓ η) x = twist δ x ⊓ twist η x :=
  induction₃ fun _ _ _ _ => by simp [IsTwist.inf_vadd]

theorem val_twist : ∀ (δ : Frac M M) (x : Frac M L), val (twist δ x) = val δ + val x :=
  induction₂ fun _ _ _ => by simp only [twist_mk, val_mk, IsTwist.val_vadd, IsTwist.val_add]; ring

theorem isShift_twist (δ : Frac M M) : IsShift (twist δ : Frac M L → _) := ⟨twist_inf δ, by simp [val_twist]⟩

theorem isShift_twist_left (x : Frac M L) : IsShift (twist · x) := ⟨(inf_twist · · x), by simp [val_twist]⟩

theorem twist_mono {δ η : Frac M M} {x y : Frac M L} (h : δ ≤ η) (k : x ≤ y) : twist δ x ≤ twist η y :=
  ((isShift_twist δ).mono k).trans ((isShift_twist_left y).mono h)

instance instZero : Zero (Frac M M) := ⟨mk 0 0⟩

instance instAdd : Add (Frac M M) := ⟨twist⟩

instance instNeg : Neg (Frac M M) := ⟨fun δ => extend (fun (a b _ : M) => mk b a) δ δ⟩

instance : ContinuousAdd (Frac M M) := ⟨continuous_twist⟩

instance : ContinuousNeg (Frac M M) := ⟨(continuous_extend _).comp₂ continuous_id continuous_id⟩

theorem zero_eq : (0 : Frac M M) = mk 0 0 := rfl

@[simp] theorem mk_add_mk (a b c d : M) : mk a c + mk b d = mk (a + b) (c + d) := twist_mk a b c d

theorem neg_mk (a b : M) : -mk a b = mk b a :=
  extend_mk (g := fun (a b _ : M) => mk b a) (fun c a b _ => mk_vadd c b a)
    (fun a b b' _ _ => by
      rw [dist_mk_mk, (IsTwist.left a).dist_eq, dist_comm]; exact le_add_of_nonneg_right dist_nonneg) a b b

@[simp] theorem zero_twist : ∀ x : Frac M L, twist 0 x = x := induction₁ fun _ _ => by simp [zero_eq]

theorem add_twist : ∀ (δ η : Frac M M) (x : Frac M L), twist (δ + η) x = twist δ (twist η x) :=
  induction₃ fun _ _ _ _ => by simp [add_assoc, add_vadd]

instance addCommGroup : AddCommGroup (Frac M M) where
  __ := AddGroup.ofLeftAxioms (G := Frac M M) add_twist zero_twist <|
    induction₁ fun _ _ => by simp [neg_mk, zero_eq, mk_eq_mk, add_comm]
  add_comm := induction₂ (p := fun δ η : Frac M M => δ + η = η + δ) fun _ _ _ => by simp [add_comm]

instance : IsOrderedAddMonoid (Frac M M) where
  add_le_add_left _ _ h _ := twist_mono h le_rfl

instance : NormedAddCommGroup (Frac M M) where
  toMetricSpace := metricSpace
  toAddCommGroup := addCommGroup
  norm δ := dist 0 δ
  dist_eq δ η := by
    have : dist (-δ + δ) (-δ + η) = dist δ η := (isShift_twist (-δ)).dist_eq δ η
    rw [← this, neg_add_cancel]

variable (M) in
def valHom : Frac M M →+ ℝ := .mk' val val_twist

variable (M) in
def of : M →+ Frac M M where
  toFun := mk 0
  map_zero' := rfl
  map_add' _ _ := by simp

theorem of_apply (a : M) : of M a = mk 0 a := rfl

theorem mk_eq_sub (a b : M) : mk a b = of M b - of M a := by simp [of_apply, sub_eq_add_neg, neg_mk]

theorem norm_eq_valHom (δ : Frac M M) : ‖δ‖ = valHom M |δ| := by
  rw [← dist_zero_right, MetricLattice.dist_eq]
  exact (map_sub (valHom M) _ _).symm.trans (by rw [sup_sub_inf_eq_abs_sub, zero_sub, abs_neg])

end Frac

end FontaineMazurTheory.Scalars
