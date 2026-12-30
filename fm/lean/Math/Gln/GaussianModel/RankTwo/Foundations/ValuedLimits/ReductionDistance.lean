import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.TestAtPlace

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Motives GaussianFoundations.Sheaf Maass.Remote Lin.Sub Filter Topology MeasureTheory
open Maass.Reduction.ValuationRanks.Valuations (ord)

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ]
  (V : L.Div) (v : L.Place) (θ : ℝ) (f : Mat ι κ) (X Y Z X' Y' : L.Sub ι)

@[fun_prop] theorem continuous_testAt_excess {T : Type*} [TopologicalSpace T] {X Y : T → L.Sub ι} (x : Continuous X) (y : Continuous Y) :
    Continuous fun t => (testAt V v).exc θ (X t) (Y t) := by unfold Tests.exc; fun_prop

@[fun_prop] theorem measurable_testAt_excess {α : Type*} [MeasurableSpace α] {v : α → L.Place} {θ : α → ℝ} (hv : Measurable v) (hθ : Measurable θ) :
    Measurable fun x => (testAt V (v x)).exc (θ x) X Y := (measurable_testAt V _ _ hv hθ).sub_const _

@[simp] theorem integrable_testAt_excess (m : Measure L.Place) [IsFiniteMeasure m] : Integrable (fun v => (testAt V v).exc θ X Y) m :=
  (integrable_testAt ..).sub (integrable_const _)

variable {X Y} in
theorem testAt_excess_eq_sheafTest_sub_rk (x : Bdl X) (y : Bdl Y) : (testAt V v).exc θ X Y = sheafTest V v θ (sheaf X ⊔ sheaf Y) - rk Y := by
  rw [Tests.exc, testAt_eq_sheafTest _ _ _ _ (Bdl.prod x y), sheaf_prod x y, ← Lin.Sub.sup_eq_map]

@[simp] theorem testAt_excess_le_excess : (testAt V v).exc θ X Y ≤ exc X Y := by
  grw [Tests.exc, testAt_le_rk_map, ← Lin.Sub.sup_eq_map, exc]

@[simp] theorem excess_val_le_testAt_excess : exc (val v X) (val v Y) ≤ (testAt V v).exc θ X Y := by
  grw [Tests.exc, ← rk_val_le_testAt, Lax.map_prod, ← Lin.Sub.sup_eq_map, exc, Spec.rk_eq]

@[simp] theorem testAt_excess_nonneg : 0 ≤ (testAt V v).exc θ X Y := (exc_nonneg ..).trans (excess_val_le_testAt_excess ..)
@[simp] theorem testAt_excess_le_rk : (testAt V v).exc θ X Y ≤ rk X := (testAt_excess_le_excess ..).trans (excess_le_rk₂ ..)

variable {X Y} in
theorem testAt_excess_eq_zero_of_le (l : X ≤ Y) : (testAt V v).exc θ X Y = 0 := ((testAt_excess_le_excess ..).trans_eq (excess_eq_zero₂.2 l)).antisymm (by simp)

@[simp] theorem testAt_excess_self : (testAt V v).exc θ X X = 0 := testAt_excess_eq_zero_of_le V v θ le_rfl

@[simp] theorem testAt_excess_perm (g) : (testAt V v).exc θ (perm g X) (perm g Y) = (testAt V v).exc θ X Y := by
  simp only [Tests.exc, ← Lax.map_prod, testAt_perm, Emb.rk_eq]

variable {X Y} in
@[simp] theorem testAt_excess_eq_of_neutral (x : Neutral X) (y : Neutral Y) : (testAt V v).exc θ X Y = exc X Y := by
  rw [Tests.exc, testAt_neutral _ _ _ _ (Class.prod _ x y), ← Lin.Sub.sup_eq_map, exc]

theorem testAt_excess_swap : (testAt V v).exc θ Y X = (testAt V v).exc θ X Y + rk Y - rk X := by
  induction X using Integers.isBundle_induction with | c => apply isClosed_eq <;> fun_prop | h X x
  induction Y using Integers.isBundle_induction with | c => apply isClosed_eq <;> fun_prop | h Y y
  rw [testAt_excess_eq_sheafTest_sub_rk _ _ _ x y, testAt_excess_eq_sheafTest_sub_rk _ _ _ y x, sup_comm]; ring

theorem testAt_excess_triangle : (testAt V v).exc θ X Z ≤ (testAt V v).exc θ X Y + (testAt V v).exc θ Y Z := by
  induction X using Integers.isBundle_induction with | c => apply isClosed_le <;> fun_prop | h X x
  induction Y using Integers.isBundle_induction with | c => apply isClosed_le <;> fun_prop | h Y y
  induction Z using Integers.isBundle_induction with | c => apply isClosed_le <;> fun_prop | h Z z
  simp only [testAt_excess_eq_sheafTest_sub_rk, x, y, z]
  linarith [sheafTest_sup_sub_le V v θ (le_sup_right : sheaf Y ≤ sheaf X ⊔ sheaf Y) (sheaf Z), sheafTest_sheaf V v θ y,
    sheafTest_mono V v θ (show sheaf X ⊔ sheaf Z ≤ sheaf X ⊔ sheaf Y ⊔ sheaf Z by order)]

theorem testAt_le_add_testAt_excess : testAt V v θ f X ≤ testAt V v θ f Y + (testAt V v).exc θ X Y := by
  induction X using Integers.isBundle_induction with | c => apply isClosed_le <;> fun_prop | h X x
  induction Y using Integers.isBundle_induction with | c => apply isClosed_le <;> fun_prop | h Y y
  simp only [testAt_excess_eq_sheafTest_sub_rk, testAt_eq_sheafTest, x, y]
  linarith [sheafTest_map_sub_le V v θ f (le_sup_right : sheaf Y ≤ sheaf X ⊔ sheaf Y), sheafTest_sheaf V v θ y,
    sheafTest_mono V v θ (Lin.Sub.map_mono f (le_sup_left : sheaf X ≤ sheaf X ⊔ sheaf Y))]

theorem testAt_excess_le_add_excess : (testAt V v).exc θ X Y ≤ (testAt V v).exc θ X' Y' + (exc X X' + exc Y' Y) := by
  linarith [testAt_excess_triangle V v θ X X' Y, testAt_excess_triangle V v θ X' Y' Y, testAt_excess_le_excess V v θ X X', testAt_excess_le_excess V v θ Y' Y]

theorem monotone_testAt_excess : Monotone ((testAt V v).exc · X Y) := fun _ _ l => sub_le_sub_right (monotone_testAt V v _ _ l) _

variable {θ X Y X' Y'} in
@[gcongr] theorem testAt_excess_mono {θ'} (h : θ ≤ θ') (x : X ≤ X') (y : Y' ≤ Y) : (testAt V v).exc θ X Y ≤ (testAt V v).exc θ' X' Y' :=
  (monotone_testAt_excess V v X Y h).trans (by simpa [excess_eq_zero₂.2 x, excess_eq_zero₂.2 y] using testAt_excess_le_add_excess V v θ' X Y X' Y')

variable {θ} in
theorem testAt_excess_le_add_depth {θ'} (l : θ ≤ θ') (p : 0 < θ') : (testAt V v).exc θ' X Y ≤ (testAt V v).exc θ X Y + (1 - θ / θ') * exc X Y := by
  have := mul_loss_testAt_mono V v (.fst + .snd) (X.prod Y) l
  have := testAt_excess_nonneg V v θ X Y
  rw [one_sub_div p.ne', div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ p]
  simp only [Tests.exc, exc, ← Lin.Sub.sup_eq_map] at *; nlinarith

theorem testAt_excess_map_le : (testAt V v).exc θ (X.map f) (Y.map f) ≤ (testAt V v).exc θ X Y + (rk (X.map f) - testAt V v θ f X) := by
  induction X using Integers.isBundle_induction with | c => apply isClosed_le <;> fun_prop | h X x
  induction Y using Integers.isBundle_induction with | c => apply isClosed_le <;> fun_prop | h Y y
  rw [testAt_excess_eq_sheafTest_sub_rk _ _ _ x y, testAt_excess_eq_sheafTest_sub_rk _ _ _ (Bdl.map x) (Bdl.map y), testAt_eq_sheafTest _ _ _ _ x]
  have a := sheafTest_map_sub_le V v θ f (le_sup_right : sheaf Y ≤ sheaf X ⊔ sheaf Y)
  have b := sheafTest_sup_sub_le V v θ (map_sheaf_le f y) ((sheaf X).map f)
  rw [Lin.Sub.map_sup] at a; simp only [sup_comm _ ((sheaf X).map f)] at b
  linarith [sheafTest_sup_sub_le V v θ (map_sheaf_le f x) (sheaf (Y.map f)), sheafTest_sheaf V v θ y,
    sheafTest_sheaf V v θ (Bdl.map (f := f) x), sheafTest_sheaf V v θ (Bdl.map (f := f) y)]

theorem testAt_excess_sup_le :
    (testAt V v).exc θ (X ⊔ Y) Z ≤ (testAt V v).exc θ X Z + (testAt V v).exc θ Y Z + (exc X Y - (testAt V v).exc θ X Y) := by
  induction X using Integers.isBundle_induction with | c => apply isClosed_le <;> fun_prop | h X x
  induction Y using Integers.isBundle_induction with | c => apply isClosed_le <;> fun_prop | h Y y
  induction Z using Integers.isBundle_induction with | c => apply isClosed_le <;> fun_prop | h Z z
  have s : Bdl (X ⊔ Y) := Bdl.sup x y
  have a := sheafTest_sup_sub_le V v θ (le_sup_right : sheaf Z ≤ sheaf Y ⊔ sheaf Z) (sheaf X)
  simp only [sup_comm _ (sheaf X), ← sup_assoc] at a
  simp only [testAt_excess_eq_sheafTest_sub_rk, x, y, z, s, exc]
  linarith [sheafTest_sup_sub_le V v θ (sup_le (sheaf_mono s le_sup_left) (sheaf_mono s le_sup_right)) (sheaf Z), sheafTest_sheaf V v θ s,
    sheafTest_sheaf V v θ z]

theorem testAt_dist_eq : (testAt V v).dist θ X Y = 2 * (testAt V v).exc θ X Y + rk Y - rk X := by
  rw [Tests.dist, testAt_excess_swap V v θ X Y]; ring

theorem testAt_dist_eq_locDist : (testAt V v).dist θ X Y = Integers.locDist v (ord V v * θ) X Y := by
  rw [testAt_dist_eq, Integers.locDist_eq, Tests.exc, show testAt V v θ _ (X.prod Y) = Integers.locRk v (ord V v * θ) X Y from rfl]; ring

@[fun_prop] theorem continuous_testAt_dist {T : Type*} [TopologicalSpace T] {X Y : T → L.Sub ι} (x : Continuous X) (y : Continuous Y) :
    Continuous fun t => (testAt V v).dist θ (X t) (Y t) := by unfold Tests.dist; fun_prop

@[fun_prop] theorem measurable_testAt_dist {α : Type*} [MeasurableSpace α] {v : α → L.Place} {θ : α → ℝ} (hv : Measurable v) (hθ : Measurable θ) :
    Measurable fun x => (testAt V (v x)).dist (θ x) X Y := (measurable_testAt_excess V X Y hv hθ).add (measurable_testAt_excess V Y X hv hθ)

@[simp] theorem integrable_testAt_dist (m : Measure L.Place) [IsFiniteMeasure m] : Integrable (fun v => (testAt V v).dist θ X Y) m :=
  (integrable_testAt_excess ..).add (integrable_testAt_excess ..)

@[simp] theorem testAt_dist_nonneg : 0 ≤ (testAt V v).dist θ X Y := add_nonneg (by simp) (by simp)
@[simp] theorem testAt_dist_le : (testAt V v).dist θ X Y ≤ dist X Y := by rw [testAt_dist_eq_locDist]; apply Integers.locDist_le
@[simp] theorem testAt_dist_le_card : (testAt V v).dist θ X Y ≤ Nat.card ι := by rw [testAt_dist_eq_locDist]; apply Integers.locDist_le_card
@[simp] theorem dist_val_le_testAt : dist (val v X) (val v Y) ≤ (testAt V v).dist θ X Y := by rw [testAt_dist_eq_locDist]; apply Integers.le_locDist
@[simp] theorem testAt_dist_self : (testAt V v).dist θ X X = 0 := by simp [Tests.dist]
@[simp] theorem testAt_dist_perm (g) : (testAt V v).dist θ (perm g X) (perm g Y) = (testAt V v).dist θ X Y := by simp [Tests.dist]
@[simp] theorem testAt_excess_le_dist : (testAt V v).exc θ X Y ≤ (testAt V v).dist θ X Y := by simp [Tests.dist]
@[simp] theorem testAt_excess_swap_le_dist : (testAt V v).exc θ Y X ≤ (testAt V v).dist θ X Y := by simp [Tests.dist]

theorem abs_rk_sub_le_testAt_dist : |rk X - rk Y| ≤ (testAt V v).dist θ X Y := by
  rw [abs_le, Tests.dist]; constructor <;> linarith [testAt_excess_swap V v θ X Y, testAt_excess_nonneg V v θ X Y, testAt_excess_nonneg V v θ Y X]

variable {X Y} in
@[simp] theorem testAt_dist_neutral (x : Neutral X) (y : Neutral Y) : (testAt V v).dist θ X Y = dist X Y := by
  simp [Tests.dist, x, y, dist_eq_excess_add_excess]

theorem testAt_dist_triangle : (testAt V v).dist θ X Z ≤ (testAt V v).dist θ X Y + (testAt V v).dist θ Y Z := by
  unfold Tests.dist; linarith [testAt_excess_triangle V v θ X Y Z, testAt_excess_triangle V v θ Z Y X]

theorem testAt_dist_le_add : (testAt V v).dist θ X Y ≤ (testAt V v).dist θ X' Y' + (dist X X' + dist Y Y') := by
  simp only [testAt_dist_eq_locDist]; apply Integers.locDist_le_add

theorem abs_testAt_sub_le_testAt_dist : |testAt V v θ f X - testAt V v θ f Y| ≤ (testAt V v).dist θ X Y := by
  rw [abs_le]; constructor <;> linarith [testAt_le_add_testAt_excess V v θ f X Y, testAt_le_add_testAt_excess V v θ f Y X,
    testAt_excess_le_dist V v θ X Y, testAt_excess_swap_le_dist V v θ X Y]

theorem monotone_testAt_dist : Monotone ((testAt V v).dist · X Y) := (monotone_testAt_excess V v X Y).add (monotone_testAt_excess V v Y X)

variable {θ} in
@[gcongr] theorem testAt_dist_mono {θ'} (h : θ ≤ θ') : (testAt V v).dist θ X Y ≤ (testAt V v).dist θ' X Y := monotone_testAt_dist V v X Y h

variable {θ} in
theorem testAt_dist_le_add_depth {θ'} (l : θ ≤ θ') (p : 0 < θ') :
    (testAt V v).dist θ' X Y ≤ (testAt V v).dist θ X Y + (1 - θ / θ') * dist X Y := by
  simp only [Tests.dist, dist_eq_excess_add_excess]; linarith [testAt_excess_le_add_depth V v X Y l p, testAt_excess_le_add_depth V v Y X l p]

@[simp] theorem testAt_dist_prod (X' Y' : L.Sub κ) :
    (testAt V v).dist θ (X.prod X') (Y.prod Y') = (testAt V v).dist θ X Y + (testAt V v).dist θ X' Y' := by
  simp only [testAt_dist_eq_locDist, Integers.locDist_prod]

@[simp] theorem testAt_excess_prod (X' Y' : L.Sub κ) :
    (testAt V v).exc θ (X.prod X') (Y.prod Y') = (testAt V v).exc θ X Y + (testAt V v).exc θ X' Y' := by
  have := testAt_dist_prod V v θ X Y X' Y'
  simp only [testAt_dist_eq, rk_prod] at this; linarith

theorem testAt_dist_map_le : (testAt V v).dist θ (X.map f) (Y.map f) ≤
    (testAt V v).dist θ X Y + (rk (X.map f) - testAt V v θ f X) + (rk (Y.map f) - testAt V v θ f Y) := by
  unfold Tests.dist; linarith [testAt_excess_map_le V v θ f X Y, testAt_excess_map_le V v θ f Y X]

variable {V v θ} [Locals L] (h : 0 ≤ V) (o : 0 < ord V v) (p : 0 < θ) (X Y : L.Sub ι)
include h o p

theorem testAt_excess_eq_excess_redAt : (testAt V v).exc θ X Y = exc (redAt v (ord V v * θ) X) (redAt v (ord V v * θ) Y) := by
  rw [Tests.exc, testAt_eq_redAt h o p, Lax.map_prod, ← Lin.Sub.sup_eq_map, exc, Spec.rk_eq]

theorem testAt_dist_eq_redAt : (testAt V v).dist θ X Y = dist (redAt v (ord V v * θ) X) (redAt v (ord V v * θ) Y) := by
  simp only [Tests.dist, testAt_excess_eq_excess_redAt h o p, dist_eq_excess_add_excess]

end RankTwoForms
