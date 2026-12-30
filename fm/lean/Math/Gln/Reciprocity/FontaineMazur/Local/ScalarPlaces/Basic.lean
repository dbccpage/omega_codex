import Gln.Reciprocity.FontaineMazur.Local.ScalarPlaces.Defs

noncomputable section

open MetricLattice

namespace FontaineMazurTheory.Local.NewPlaces

variable {Λ : DepthSpace} {G : Ground Λ}

namespace Ideals

variable {I : Ideals G} {S T : G.Sub} {Y Y' Z Z' : I.Lat}

theorem val_nonpos (Y : I.Lat) : val Y ≤ 0 := (val_mono le_top).trans I.val_top.le

theorem le_add (h : S.FinDeg) (Y : I.Lat) : Y ≤ I.add S Y := ((I.add_le_iff h).1 le_rfl).1

theorem loss_add_self (h : S.FinDeg) (Y : I.Lat) : I.loss (I.add S Y) S = 0 := ((I.add_le_iff h).1 le_rfl).2

theorem loss_nonneg (h : S.FinDeg) (Y : I.Lat) : 0 ≤ I.loss Y S := by simpa using I.loss_mono .bot h bot_le Y

theorem add_sup (h : S.FinDeg) (Y Z : I.Lat) : I.add S (Y ⊔ Z) = I.add S Y ⊔ Z :=
  eq_of_forall_ge_iff fun X => by simp only [sup_le_iff, I.add_le_iff h]; tauto

theorem add_comm (hS : S.FinDeg) (hT : T.FinDeg) (Y : I.Lat) : I.add S (I.add T Y) = I.add T (I.add S Y) :=
  eq_of_forall_ge_iff fun X => by simp only [I.add_le_iff hS, I.add_le_iff hT]; tauto

theorem add_mono (hS : S.FinDeg) (hT : T.FinDeg) (le : S ≤ T) (h : Y ≤ Z) : I.add S Y ≤ I.add T Z :=
  (I.add_le_iff hS).2 ⟨h.trans (le_add hT _), ((I.loss_mono hS hT le _).trans (loss_add_self hT _).le).antisymm (loss_nonneg hS _)⟩

theorem loss_eq_relVal (h : S.FinDeg) (le : Y ≤ Z) : I.loss Z S = relVal (I.add S Y) Z := by
  rw [relVal_eq_val_sup_sub, ← add_sup h, sup_of_le_right le, I.val_add h]; ring

theorem loss_le_add (h : S.FinDeg) (Y Z : I.Lat) : I.loss Z S ≤ I.loss Y S + relVal Y Z := by
  rw [loss_eq_relVal h (inf_le_left : Y ⊓ Z ≤ Y), loss_eq_relVal h (inf_le_right : Y ⊓ Z ≤ Z)]
  exact relVal_triangle ..

theorem loss_anti (h : S.FinDeg) (le : Y ≤ Z) : I.loss Z S ≤ I.loss Y S := by
  simpa [relVal_eq_zero_iff.2 le] using loss_le_add h Y Z

theorem abs_loss_sub_le (h : S.FinDeg) (Y Z : I.Lat) : |I.loss Y S - I.loss Z S| ≤ dist Y Z := by
  rw [abs_le, dist_eq_relVal_add_relVal]
  constructor <;> linarith [loss_le_add h Y Z, loss_le_add h Z Y, relVal_nonneg Y Z, relVal_nonneg Z Y]

theorem relVal_add_le (h : S.FinDeg) (Y Z : I.Lat) : relVal (I.add S Y) (I.add S Z) ≤ relVal Y Z := by
  have key {X} (le : Y ⊓ Z ≤ X) : I.add S X = X ⊔ I.add S (Y ⊓ Z) := by rw [sup_comm, ← add_sup h, sup_of_le_right le]
  rw [key inf_le_left, key inf_le_right]
  exact relVal_sup_sup_le ..

theorem loss_sub_loss (h : S.FinDeg) (le : Y ≤ Z) : I.loss Y S - I.loss Z S = val (I.add S Y ⊓ Z) - val Y := by
  rw [loss_eq_relVal h le, relVal, I.val_add h]; ring

theorem loss_sub_loss_mono (hS : S.FinDeg) (hT : T.FinDeg) (le : S ≤ T) (h : Y ≤ Z) :
    I.loss Y S - I.loss Z S ≤ I.loss Y T - I.loss Z T := by
  rw [loss_sub_loss hS h, loss_sub_loss hT h]
  linarith [val_mono (inf_le_inf_right Z (add_mono hS hT le (le_refl Y)))]

theorem loss_submodular (h : S.FinDeg) (Y Z : I.Lat) : I.loss (Y ⊔ Z) S + I.loss (Y ⊓ Z) S ≤ I.loss Y S + I.loss Z S := by
  rw [loss_eq_relVal h (inf_le_left : Y ⊓ Z ≤ Y), loss_eq_relVal h (inf_le_right : Y ⊓ Z ≤ Z),
    loss_eq_relVal h (le_refl (Y ⊓ Z)), loss_eq_relVal h (inf_le_sup : Y ⊓ Z ≤ Y ⊔ Z)]
  unfold relVal
  linarith [val_inf_supermodular (I.add S (Y ⊓ Z)) Y Z]

theorem loss_add_of_le (hS : S.FinDeg) (hT : T.FinDeg) (le : S ≤ T) (Y : I.Lat) :
    I.loss (I.add S Y) T = I.loss Y T - I.loss Y S := by
  rw [loss_eq_relVal hT (le_add hS Y), relVal_of_ge (add_mono hS hT le le_rfl), I.val_add hS, I.val_add hT]; ring

theorem top_loss (h : S.FinDeg) : I.loss ⊤ S = 0 := ((I.add_le_iff (Y := ⊤) h).1 le_top).2

@[simp] theorem val_rename (f) (Y : I.Lat) : val (I.rename f Y) = val Y := by simpa using I.loss_rename .top f Y

@[simp] theorem rename_top (f) : I.rename f ⊤ = ⊤ := eq_of_le_of_val_le le_top (by simp)

@[simp] theorem relVal_rename (f) (Y Z : I.Lat) : relVal (I.rename f Y) (I.rename f Z) = relVal Y Z := by
  simp only [relVal, ← map_inf, val_rename]

theorem isometry_rename (f) : Isometry (I.rename f) := .of_dist_eq fun _ _ => by simp [dist_eq_relVal_add_relVal]

theorem rename_add (h : S.FinDeg) (f) (Y : I.Lat) : I.rename f (I.add S Y) = I.add ((G.rename f).sub S) (I.rename f Y) := by
  have h' := (G.rename f).finDeg_sub h
  refine (eq_of_le_of_val_le ((I.add_le_iff h').2 ⟨OrderHomClass.mono _ (le_add h Y), ?_⟩) ?_).symm
  · rw [I.loss_rename h, loss_add_self h]
  · simp [I.val_add h, I.val_add h', I.loss_rename h]

@[simp] theorem val_mul (Y Z : I.Lat) : val (I.mul Y Z) = val Y + val Z := by
  have := I.loss_mul_inf .top .top Y Z
  simp at this; linarith

theorem mul_sup (Y Z Z' : I.Lat) : I.mul Y (Z ⊔ Z') = I.mul Y Z ⊔ I.mul Y Z' := by
  rw [← I.mul_comm, I.sup_mul, map_sup, I.mul_comm, I.mul_comm]

theorem top_mul (Y : I.Lat) : I.mul ⊤ Y = I.rename IndexRelabelling.odd Y := by
  rw [← I.mul_comm, I.mul_top, I.rename_rename, Move.even_trans_exchange]

theorem mul_mono (h : Y ≤ Y') (k : Z ≤ Z') : I.mul Y Z ≤ I.mul Y' Z' := by
  rw [← sup_of_le_right h, ← sup_of_le_right k, I.sup_mul, mul_sup]
  exact le_sup_of_le_left le_sup_left

theorem inf_mul (Y Y' Z : I.Lat) : I.mul (Y ⊓ Y') Z = I.mul Y Z ⊓ I.mul Y' Z := by
  refine eq_of_le_of_val_le (le_inf (mul_mono inf_le_left le_rfl) (mul_mono inf_le_right le_rfl)) ?_
  have := val_sup_add_val_inf (I.mul Y Z) (I.mul Y' Z)
  simp only [← I.sup_mul, val_mul] at this ⊢
  linarith [val_sup_add_val_inf Y Y']

theorem mul_inf (Y Z Z' : I.Lat) : I.mul Y (Z ⊓ Z') = I.mul Y Z ⊓ I.mul Y Z' := by
  rw [← I.mul_comm, inf_mul, map_inf, I.mul_comm, I.mul_comm]

theorem dist_mul_le (Y Y' Z Z' : I.Lat) : dist (I.mul Y Z) (I.mul Y' Z') ≤ dist Y Y' + dist Z Z' := by
  refine (dist_triangle _ (I.mul Y' Z) _).trans (le_of_eq ?_)
  simp only [MetricLattice.dist_eq, ← I.sup_mul, ← inf_mul, ← mul_sup, ← mul_inf, val_mul]; ring

theorem loss_mul_left (h : S.FinDeg) (Y Z : I.Lat) : I.loss (I.mul Y Z) (G.tensor.left S) = I.loss Y S - val S * val Z := by
  simpa [sub_eq_add_neg] using I.loss_mul_inf h .top Y Z

theorem loss_mul_right (h : S.FinDeg) (Y Z : I.Lat) : I.loss (I.mul Y Z) (G.tensor.right S) = I.loss Z S - val S * val Y := by
  simpa [sub_eq_neg_add] using I.loss_mul_inf .top h Y Z

theorem Ray.loss_eq (a : I.Ray) {t : ℝ} (ht : 0 ≤ t) (h : S.FinDeg) : I.loss (a t) S = t * val S := by
  have := loss_mul_left h ⊤ (a t)
  rw [top_mul, a.rename_eq ht, top_loss h, a.val_eq ht, G.left_eq] at this
  rw [← I.loss_rename h IndexRelabelling.even, a.rename_eq ht, this]; ring

end Ideals

end FontaineMazurTheory.Local.NewPlaces
