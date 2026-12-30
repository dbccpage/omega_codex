import Gln.Reciprocity.FontaineMazur.Local.ScalarPlaces.Basic
import Gln.Reciprocity.FontaineMazur.LinearSystem.Lattices.MetricCompletion

noncomputable section

open MetricLattice FontaineMazurTheory.Completed

namespace FontaineMazurTheory.Local.NewPlaces.Completing

open Ideals

local syntax "on_dense_set" (colGt ident)* : tactic

local macro_rules
  | `(tactic| on_dense_set) => `(tactic| skip)
  | `(tactic| on_dense_set $x $xs*) => `(tactic| (
    refine Completed.ind $x ?_ fun _ => ?_
    · (with_reducible first | refine isClosed_eq ?_ ?_ | refine isClosed_le ?_ ?_) <;> fun_prop
    on_dense_set $xs*))

section

variable {L X : Type} [Lattice L] [MetricLattice L] [Nonempty L] [MetricSpace X] [CompleteSpace X]

theorem exists_extend (f : L → X) :
    ∃ g : Completed L → X, Continuous g ∧ ((∀ a b, dist (f a) (f b) ≤ dist a b) → ∀ a, g (of a) = f a) := by
  by_cases h : ∀ a b, dist (f a) (f b) ≤ dist a b
  · obtain ⟨g, lip, eq⟩ := (denseRange_of (L := L)).exists_lipschitzWith_extension (b := f) (C := 1) (by simpa using h)
    exact ⟨g, lip.continuous, fun _ => eq⟩
  · exact ⟨fun _ => f Classical.ofNonempty, continuous_const, (absurd · h)⟩

def extend (f : L → X) : Completed L → X := (exists_extend f).choose

@[fun_prop] theorem continuous_extend (f : L → X) : Continuous (extend f) := (exists_extend f).choose_spec.1

theorem extend_of {f : L → X} (h : ∀ a b, dist (f a) (f b) ≤ dist a b) (a : L) : extend f (of a) = f a :=
  (exists_extend f).choose_spec.2 h a

theorem exists_hom (f : LatticeHom L L) (h : ∀ a, val (f a) = val a) :
    ∃ g : LatticeHom (Completed L) (Completed L), Continuous g ∧ ∀ a, g (of a) = of (f a) := by
  have eq := extend_of (f := fun a => of (f a)) fun a b => by
    rw [dist_of]; simp only [MetricLattice.dist_eq, ← map_sup, ← map_inf, h, le_rfl]
  refine ⟨⟨⟨extend fun a => of (f a), fun Y Z => ?_⟩, fun Y Z => ?_⟩, continuous_extend _, eq⟩
  · on_dense_set Y Z; simp only [← map_sup, eq]
  · dsimp only; on_dense_set Y Z; simp only [← map_inf, eq]

end

variable {Λ : DepthSpace} {G : Ground Λ} {I : Ideals G} {S B : G.Sub}

theorem relVal_add_right (h : B.FinDeg) (Y Z : I.Lat) :
    relVal (I.add (G.tensor.right B) (I.rename IndexRelabelling.even Y)) (I.add (G.tensor.right B) (I.rename IndexRelabelling.even Z)) =
      (1 - val B) * relVal Y Z := by
  have f := G.tensor.finDeg_right h
  have value (X) : val (I.add (G.tensor.right B) (I.rename IndexRelabelling.even X)) = (1 - val B) * val X := by
    rw [I.val_add f, val_rename, ← I.mul_top, loss_mul_right h, top_loss h]; ring
  have sup (X X') : I.add (G.tensor.right B) X ⊔ I.add (G.tensor.right B) X' = I.add (G.tensor.right B) (X ⊔ X') :=
    eq_of_forall_ge_iff fun _ => by simp only [sup_le_iff, I.add_le_iff f]; tauto
  rw [relVal_eq_val_sup_sub, sup, ← map_sup, value, value, relVal_eq_val_sup_sub]; ring

def loss (Y : Completed I.Lat) (S : G.Sub) : ℝ := extend (I.loss · S) Y

def add (S : G.Sub) : Completed I.Lat → Completed I.Lat := extend fun Y => of (I.add S Y)

def rename (f : ℕ ↪ ℕ) : LatticeHom (Completed I.Lat) (Completed I.Lat) := (exists_hom (I.rename f) (val_rename f)).choose

variable (I) in
theorem exists_mul : ∃ g : Completed I.Lat × Completed I.Lat → Completed I.Lat, LipschitzWith 2 g ∧
    ∀ Y Z, g (of Y, of Z) = of (I.mul Y Z) :=
  exists_lipschitz_extension₂ isometry_of denseRange_of fun _ _ _ _ => (dist_of ..).trans_le (dist_mul_le ..)

def mul (Y Z : Completed I.Lat) : Completed I.Lat := (exists_mul I).choose (Y, Z)

theorem loss_of (h : S.FinDeg) (Y : I.Lat) : loss (of Y) S = I.loss Y S := extend_of (abs_loss_sub_le h) Y

theorem add_of (h : S.FinDeg) (Y : I.Lat) : add S (of Y) = of (I.add S Y) := extend_of (fun Y Z => by
  rw [dist_of, dist_eq_relVal_add_relVal, dist_eq_relVal_add_relVal]
  exact add_le_add (relVal_add_le h Y Z) (relVal_add_le h Z Y)) Y

theorem rename_of (f) (Y : I.Lat) : rename f (of Y) = of (I.rename f Y) := (exists_hom _ (val_rename f)).choose_spec.2 Y

theorem mul_of (Y Z : I.Lat) : mul (of Y) (of Z) = of (I.mul Y Z) := (exists_mul I).choose_spec.2 Y Z

@[fun_prop] theorem continuous_loss (S : G.Sub) : Continuous fun Y : Completed I.Lat => loss Y S := continuous_extend _

@[fun_prop] theorem continuous_add (S : G.Sub) : Continuous (add (I := I) S) := continuous_extend _

@[local fun_prop] theorem continuous_rename (f) : Continuous (rename (I := I) f) := (exists_hom _ (val_rename f)).choose_spec.1

@[fun_prop] theorem continuous_mul {α : Type*} [TopologicalSpace α] {Y Z : α → Completed I.Lat} (hY : Continuous Y)
    (hZ : Continuous Z) : Continuous fun a => mul (Y a) (Z a) := (exists_mul I).choose_spec.1.continuous.comp (hY.prodMk hZ)

attribute [irreducible] loss add rename mul

theorem val_add (h : S.FinDeg) (Y : Completed I.Lat) : val (add S Y) = val Y + loss Y S := by
  on_dense_set Y; simp only [add_of h, loss_of h, val_of, I.val_add h]

theorem add_le_iff (h : S.FinDeg) {Y Z : Completed I.Lat} : add S Y ≤ Z ↔ Y ≤ Z ∧ loss Z S = 0 := by
  have le : Y ≤ add S Y := by on_dense_set Y; rw [add_of h, of_le_of]; exact le_add h _
  have sup : add S (Y ⊔ Z) = add S Y ⊔ Z := by on_dense_set Y Z; simp only [← map_sup, add_of h, Ideals.add_sup h]
  have key (k : Y ≤ Z) : add S Y ≤ Z ↔ loss Z S = 0 := by
    rw [← relVal_eq_zero_iff, relVal_eq_val_sup_sub, ← sup, sup_of_le_right k, val_add h, add_sub_cancel_left]
  exact ⟨fun k => ⟨le.trans k, (key (le.trans k)).1 k⟩, fun k => (key k.1).2 k.2⟩

variable (I) in
def ideals : Ideals G where
  Lat := Completed I.Lat
  orderTop := { top := of ⊤, le_top Y := ind Y isClosed_Iic fun _ => of_le_of.2 le_top }
  val_top := (val_of _).trans I.val_top
  loss := loss
  add := add
  val_add := val_add
  add_le_iff h := add_le_iff h
  loss_bot Y := by on_dense_set Y; simp [loss_of]
  loss_top Y := by on_dense_set Y; simp [loss_of]
  loss_mono hS hT le Y := by on_dense_set Y; rw [loss_of hS, loss_of hT]; exact I.loss_mono hS hT le _
  liouville hS hT Y := by
    on_dense_set Y; rw [loss_of hS, loss_of hT, loss_of (hS.sup hT), loss_of (hS.inf hT)]; exact I.liouville hS hT _
  exists_span hS hT span := let ⟨Y, h⟩ := I.exists_span hS hT span; ⟨of Y, by rwa [loss_of hS, loss_of hT, val_of]⟩
  rename := rename
  rename_refl Y := by on_dense_set Y; simp only [rename_of, I.rename_refl]
  rename_rename f g Y := by on_dense_set Y; simp only [rename_of, I.rename_rename]
  loss_rename h f Y := by on_dense_set Y; rw [rename_of, loss_of h, loss_of ((G.rename f).finDeg_sub h), I.loss_rename h]
  mul := mul
  sup_mul X Y Z := by on_dense_set X Y Z; simp only [← map_sup, mul_of, I.sup_mul]
  mul_top Y := by on_dense_set Y; exact (mul_of _ ⊤).trans (by rw [rename_of, I.mul_top])
  mul_natural f g Y Z := by on_dense_set Y Z; simp only [rename_of, mul_of, I.mul_natural]
  mul_comm Y Z := by on_dense_set Y Z; simp only [rename_of, mul_of, I.mul_comm]
  mul_assoc a b c X Y Z := by on_dense_set X Y Z; simp only [rename_of, mul_of, I.mul_assoc a b c]
  loss_mul_inf hS hT Y Z := by
    on_dense_set Y Z
    rw [mul_of, loss_of hS, loss_of hT, loss_of ((G.tensor.finDeg_left hS).inf (G.tensor.finDeg_right hT)), I.loss_mul_inf hS hT]
  loss_mul_sup hS hT Y Z := by
    have l := G.tensor.finDeg_left hS
    have r := G.tensor.finDeg_right hT
    on_dense_set Y Z
    rw [mul_of, loss_of l, loss_of r, loss_of (l.inf r), loss_of (l.sup r), I.loss_mul_sup hS hT]
  exists_perm P := by
    obtain ⟨p, one, comp, ren, prod, len⟩ := I.exists_perm P
    choose q cont eq using fun g => exists_hom (p g) fun Y => by simpa using len .top g Y
    refine ⟨q, fun Y => ?_, fun g k Y => ?_, fun f g Y => ?_, fun g Y Z => ?_, fun h g Y => ?_⟩
    · on_dense_set Y; simp only [eq, one]
    · on_dense_set Y; simp only [eq, comp]
    · on_dense_set Y; simp only [eq, rename_of, ren]
    · on_dense_set Y Z; simp only [eq, mul_of, prod]
    · on_dense_set Y; rw [eq, loss_of h, loss_of ((P.perm g).finDeg_sub h), len h]
  exists_source Y ε pos := by
    obtain ⟨Y₀, near⟩ := Metric.denseRange_iff.1 denseRange_of Y _ (half_pos pos)
    obtain ⟨B, M, hB, hM, span, inside, len⟩ := I.exists_source Y₀ _ (half_pos pos)
    have unit := sub_pos.2 hB.val_lt
    have key : loss (add (G.tensor.right B) (rename IndexRelabelling.even Y)) M ≤ (ε / 2 + dist Y (of Y₀)) * (1 - val B) := by
      on_dense_set Y
      rename_i Z
      rw [rename_of, add_of (G.tensor.finDeg_right hB.1.1), loss_of hM, dist_of, dist_eq_relVal_add_relVal]
      refine (loss_le_add hM (I.add (G.tensor.right B) (I.rename IndexRelabelling.even Y₀)) _).trans ?_
      rw [relVal_add_right hB.1.1]
      nlinarith [relVal_nonneg Z Y₀]
    have := (abs_le.1 (abs_val_sub_val_le Y (of Y₀))).2
    rw [val_of] at this
    exact ⟨B, M, hB, hM, span, key.trans (by nlinarith), len.trans (by nlinarith)⟩

end Completing

theorem Ideals.exists_complete {Λ : DepthSpace} {G : Ground Λ} (I : Ideals G) : ∃ J : Ideals G, CompleteSpace J.Lat :=
  ⟨Completing.ideals I, inferInstanceAs (CompleteSpace (Completed I.Lat))⟩

end FontaineMazurTheory.Local.NewPlaces
