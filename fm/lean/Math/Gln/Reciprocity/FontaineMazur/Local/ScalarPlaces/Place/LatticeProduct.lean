import Gln.Reciprocity.FontaineMazur.Local.ScalarPlaces.Place.Lattices
import Gln.Reciprocity.FontaineMazur.Local.ScalarPlaces.TensorProductSlopes

noncomputable section

open MetricLattice FontaineMazurTheory.Scalars

namespace FontaineMazurTheory.Local.NewPlaces.Place

open Frac IndexRelabelling

variable {Λ : DepthSpace} {G : Ground Λ} {D : Place G} {S T : G.Sub}

theorem mk_congr {a b : Drop} {Y Z : D.Bounded} (h : a = b) (k : Y.1 = Z.1) : Frac.mk a Y = .mk b Z := by
  rw [h, Subtype.ext k]

namespace Symmetry

variable (s : D.Symmetry)

def new (x : D.New) : D.New := lift₂ (fun Y _ => s.bounded Y) x x

@[fun_prop] theorem continuous_new : Continuous s.new := (continuous_lift₂ _).comp₂ continuous_id continuous_id

theorem isShift_bounded : IsShift s.bounded :=
  ⟨fun Y Z => Subtype.ext (map_inf s.map Y.1 Z.1), by simp [val_bounded, s.val_map]⟩

@[simp] theorem new_mk (a : Drop) (Y : D.Bounded) : s.new (.mk a Y) = .mk a (s.bounded Y) :=
  lift₂_mk (fun a Y _ => Subtype.ext (s.map_scale a Y).symm) (fun _ _ _ _ => by simp [s.isShift_bounded.dist_eq]) ..

attribute [irreducible] new

@[simp] theorem val_new : ∀ x, val (s.new x) = val x := induction₁ fun _ _ => by simp [val_bounded, s.val_map]

theorem isShift_new : IsShift s.new := ⟨induction₂ fun _ _ _ => by simp only [mk_inf, new_mk, s.isShift_bounded.inf], by simp⟩

@[simp] theorem new_one : s.new D.one = D.one := (s.new_mk ..).trans (mk_congr rfl s.map_top)

@[simp] theorem new_twist : ∀ δ x, s.new (twist δ x) = twist δ (s.new x) :=
  induction₂ fun _ _ _ => by simp only [twist_mk, new_mk]; exact mk_congr rfl (s.map_scale ..)

@[simp] theorem vol_new (x : D.New) : ∀ S, vol (s.new x) (s.old.sub S) = vol x S := of_finDeg fun _ h => by
  revert x
  exact induction₁ fun _ _ => by simp [vol_eq_loss h, vol_eq_loss (s.old.finDeg_sub h), s.loss_map h]

variable {s}

theorem new_eq_self (h : ∀ Y, s.map Y = Y) : ∀ x, s.new x = x := induction₁ fun _ _ => (s.new_mk ..).trans (mk_congr rfl (h _))

theorem new_comp {t u : D.Symmetry} (h : ∀ Y, s.map (t.map Y) = u.map Y) : ∀ x, s.new (t.new x) = u.new x :=
  induction₁ fun _ _ => by simp only [new_mk]; exact mk_congr rfl (h _)

theorem new_square {t u v : D.Symmetry} (h : ∀ Y, s.map (t.map Y) = u.map (v.map Y)) : ∀ x, s.new (t.new x) = u.new (v.new x) :=
  induction₁ fun _ _ => by simp only [new_mk]; exact mk_congr rfl (h _)

end Symmetry

def mul (x y : D.New) : D.New := map₂ mulBounded x y

@[fun_prop] theorem continuous_product {α : Type*} [TopologicalSpace α] {x y : α → D.New} (hx : Continuous x) (hy : Continuous y) :
    Continuous fun a => mul (x a) (y a) := (continuous_extend _).comp₂ hx hy

@[simp] theorem mul_mk (a b : Drop) (Y Z : D.Bounded) : mul (.mk a Y) (.mk b Z) = .mk (a + b) (mulBounded Y Z) :=
  map₂_mk (fun _ _ _ => Subtype.ext (D.scale_mul ..)) (fun _ _ _ => Subtype.ext (D.mul_scale ..))
    (fun _ => ⟨fun _ _ => Subtype.ext (Ideals.inf_mul ..), by simp [val_bounded]⟩)
    (fun _ => ⟨fun _ _ => Subtype.ext (Ideals.mul_inf ..), by simp [val_bounded]⟩) ..

attribute [irreducible] mul

@[simp] theorem val_mul : ∀ x y : D.New, val (mul x y) = val x + val y := induction₂ fun _ _ _ => by simp [val_bounded]; ring

theorem inf_mul : ∀ x x' y : D.New, mul (x ⊓ x') y = mul x y ⊓ mul x' y :=
  induction₃ fun _ _ _ _ => by simp only [mk_inf, mul_mk]; exact mk_congr rfl (Ideals.inf_mul ..)

theorem mul_inf : ∀ x y y' : D.New, mul x (y ⊓ y') = mul x y ⊓ mul x y' :=
  induction₃ fun _ _ _ _ => by simp only [mk_inf, mul_mk]; exact mk_congr rfl (Ideals.mul_inf ..)

theorem isShift_mul_left (y : D.New) : IsShift (mul · y) := ⟨(inf_mul · · y), by simp⟩

theorem isShift_mul_right (x : D.New) : IsShift (mul x) := ⟨mul_inf x, by simp⟩

theorem twist_mul : ∀ (δ : Frac Drop Drop) (x y : D.New), mul (twist δ x) y = twist δ (mul x y) :=
  induction₃ fun _ _ _ _ => by simp only [twist_mk, mul_mk]; exact mk_congr (add_assoc ..) (D.scale_mul ..)

theorem mul_twist : ∀ (δ : Frac Drop Drop) (x y : D.New), mul x (twist δ y) = twist δ (mul x y) :=
  induction₃ fun _ _ _ _ => by simp only [twist_mk, mul_mk]; exact mk_congr rfl (D.mul_scale ..)

theorem mul_unit : ∀ x, mul x D.one = (D.renamed even).new x :=
  induction₁ fun _ _ => by simp only [one, mul_mk, Symmetry.new_mk]; exact mk_congr (add_zero _) (D.I.mul_top _)

@[simp] theorem one_mul_one : mul D.one D.one = D.one := by rw [mul_unit, Symmetry.new_one]

theorem new_mul {s t u : D.Symmetry} (h : ∀ Y Z, s.map (D.I.mul Y Z) = D.I.mul (t.map Y) (u.map Z)) :
    ∀ x y, s.new (mul x y) = mul (t.new x) (u.new y) :=
  induction₂ fun _ _ _ => by simp only [mul_mk, Symmetry.new_mk]; exact mk_congr rfl (h ..)

theorem exchange_mul : ∀ x y, (D.renamed Move.exchange).new (mul x y) = mul y x :=
  induction₂ fun _ _ _ => by simp only [mul_mk, Symmetry.new_mk]; exact mk_congr rfl (D.I.mul_comm ..)

theorem regroup_mul {s : D.Symmetry} (h : ∀ X Y Z, s.map (D.I.mul (D.I.mul X Y) Z) = D.I.mul X (D.I.mul Y Z)) :
    ∀ x y z, s.new (mul (mul x y) z) = mul x (mul y z) :=
  induction₃ fun _ _ _ _ => by simp only [mul_mk, Symmetry.new_mk]; exact mk_congr (add_assoc ..) (h ..)

@[simp] theorem vol_top : ∀ x : D.New, vol x ⊤ = val x := induction₁ fun _ _ => by simp [vol_eq_loss, val_bounded, add_comm]

theorem vol_mul_inf (hS : S.FinDeg) (hT : T.FinDeg) :
    ∀ x y : D.New, vol (mul x y) (G.tensor.left S ⊓ G.tensor.right T) = val T * vol x S + val S * vol y T :=
  induction₂ fun _ _ _ => by
    rw [mul_mk, vol_eq_loss hS, vol_eq_loss hT, vol_eq_loss ((G.tensor.finDeg_left hS).inf (G.tensor.finDeg_right hT)),
      mulBounded_coe, D.I.loss_mul_inf hS hT, G.tensor.val_inf, Drop.amount_add]
    ring

theorem vol_mul_sup (hS : S.FinDeg) (hT : T.FinDeg) : ∀ x y : D.New,
    vol (mul x y) (G.tensor.left S ⊔ G.tensor.right T) + vol (mul x y) (G.tensor.left S ⊓ G.tensor.right T) =
      vol (mul x y) (G.tensor.left S) + vol (mul x y) (G.tensor.right T) :=
  induction₂ fun a Y Z => by
    have l := G.tensor.finDeg_left hS
    have r := G.tensor.finDeg_right hT
    rw [mul_mk, vol_eq_loss l, vol_eq_loss r, vol_eq_loss (l.inf r), vol_eq_loss (l.sup r), mulBounded_coe]
    linear_combination (a + a).amount * val_sup_add_val_inf (G.tensor.left S) (G.tensor.right T) - D.I.loss_mul_sup hS hT Y Z

theorem vol_mul_left (x y : D.New) : ∀ S, vol (mul x y) (G.tensor.left S) = vol x S + val S * val y :=
  of_finDeg fun _ h => by simpa using vol_mul_inf h .top x y

theorem vol_mul_right (x y : D.New) : ∀ T, vol (mul x y) (G.tensor.right T) = vol y T + val T * val x :=
  of_finDeg fun _ h => by simpa [add_comm] using vol_mul_inf .top h x y

theorem slopesLE_mul {Y Z : G.Lat} {x y : D.New} {S' T' : G.Sub} {a b : ℝ} (hS : SlopesLE (fun X => Y.deg X + vol x X) S' S a)
    (hT : SlopesLE (fun X => Z.deg X + vol y X) T' T b) :
    SlopesLE (fun X => (G.tensor.lat Y Z).deg X + vol (mul x y) X)
      (G.tensor.left S' ⊓ G.tensor.right T ⊔ G.tensor.left S ⊓ G.tensor.right T') (G.tensor.left S ⊓ G.tensor.right T) (a + b) := by
  have prod {S T : G.Sub} (h : S.FinDeg) (k : T.FinDeg) := (G.tensor.finDeg_left h).inf (G.tensor.finDeg_right k)
  have fin := (prod hS.2 hT.3).sup (prod hS.3 hT.2)
  refine ⟨sup_le (inf_le_inf_right _ (G.tensor.left_mono hS.1)) (inf_le_inf_left _ (G.tensor.right_mono hT.1)), fin,
    prod hS.3 hT.3, fun {X} hX lo hi => ?_⟩
  have near {Y : G.Lat} {x : D.New} {S' S a} (h : SlopesLE (fun X => Y.deg X + vol x X) S' S a) (c : Drop) (U : D.Bounded)
      (X : G.Sub) (hX : X.FinDeg) (lo : S' ≤ X) (hi : X ≤ S) :
      D.I.deg Y U X - D.I.deg Y U S' - (a - c.amount) * (val X - val S') ≤ 2 * dist (Frac.mk c U) x := by
    unfold Ideals.deg
    linarith [h.bound hX lo hi, abs_le.1 (abs_vol_sub_le X (.mk c U) x), abs_le.1 (abs_vol_sub_le S' (.mk c U) x),
      vol_eq_loss hX c U, vol_eq_loss h.2 c U]
  set N := G.tensor.left S' ⊓ G.tensor.right T ⊔ G.tensor.left S ⊓ G.tensor.right T' with hN
  suffices ∀ x' y', (G.tensor.lat Y Z).deg X + vol (mul x' y') X - ((G.tensor.lat Y Z).deg N + vol (mul x' y') N) ≤
      (a + b) * (val X - val N) + 2 * (dist x' x + dist y' y) by simpa using this x y
  refine induction₂ fun c U V => ?_
  obtain ⟨t, ht⟩ := (U ⊓ V).2
  have := D.ray.excess_le D.descends t.nonneg (ht.trans inf_le_left) (ht.trans inf_le_right) hS.2 hS.3 hS.1 hT.2 hT.3 hT.1
    (near hS c U) (near hT c V) hX lo hi
  rw [← hN, Ideals.deg, Ideals.deg] at this
  rw [mul_mk, vol_eq_loss hX, vol_eq_loss fin, mulBounded_coe, Drop.amount_add]
  linarith

end FontaineMazurTheory.Local.NewPlaces.Place
