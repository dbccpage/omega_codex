import Gln.GaussianModel.FormsAsCovers.RankModules.RationalSubmodules.Main

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
namespace FormsAsCovers.Labels.Koszul
open CategoryTheory Limits RamanujanBound

variable {B : Type} [Ring B] {deg fresh scal : ℝ → Set B}

def narrowSpan (fresh scal : ℝ → Set B) (a η : ℝ) : AddSubgroup B :=
  .closure {x | ∃ c ≤ a, c ≤ η ∧ ∃ z ∈ scal (a - c), ∃ n ∈ fresh c, z * n = x}

def IsNarrow (fresh scal : ℝ → Set B) : Prop := ∀ ⦃a η x⦄, 0 < η → x ∈ fresh a → x ∈ narrowSpan fresh scal a η

theorem isNarrow_of_step (one : 1 ∈ scal 0) (mul : ∀ {a b y z}, y ∈ scal a → z ∈ scal b → y * z ∈ scal (a + b)) {q : ℝ} (hq : q ∈ Set.Ico 0 1)
    (step : ∀ {a x}, 0 < a → x ∈ fresh a → x ∈ AddSubgroup.closure {x | ∃ z ∈ scal (a - q * a), ∃ n ∈ fresh (q * a), z * n = x}) :
    IsNarrow fresh scal := fun a η x pos m => by
  obtain ⟨n, l⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one hq.1 hq.2).mul_const a).eventually_le_const (by simpa using pos)).exists
  have base {a x} (l : a ≤ η) (m : x ∈ fresh a) : x ∈ narrowSpan fresh scal a η :=
    AddSubgroup.subset_closure ⟨a, le_rfl, l, 1, by simpa, x, m, one_mul x⟩
  induction n generalizing a x with
  | zero => exact base (by simpa using l) m
  | succ n ih =>
    refine (le_or_gt a η).elim (base · m) fun p => (AddSubgroup.closure_le _).2 ?_ (step (pos.trans p) m)
    rintro _ ⟨z, s, y, f, rfl⟩
    refine (AddSubgroup.closure_le ((narrowSpan ..).comap (.mulLeft z))).2 ?_ (ih _ _ f (by rwa [← mul_assoc]))
    rintro _ ⟨c, u, v, z', s', y, f, rfl⟩
    exact AddSubgroup.subset_closure ⟨c, by nlinarith [hq.2], v, _, by simpa using mul s s', y, f, mul_assoc z z' y⟩

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {σ : Stability D} {r : ℕ} {P : Perfect D r} {M : D}

variable (P M deg) in
structure Operates where
  act (a b : ℝ) : B →+ ((P.T a).obj M ⟶ (P.T b).obj M)
  mul {a b x} : x ∈ deg (b - a) → ∀ c y, act a b x ≫ act b c y = act a c (y * x)
  twist {a b c a' b'} (h : a + c = a') (k : b + c = b') (x) : (P.T c).map (act a b x) ≫ (P.add M k).hom = (P.add M h).hom ≫ act a' b' x
  unit (c) : (P.T c).map (P.unit.hom.app M) = (P.add M (zero_add c)).hom

namespace Operates
variable (O : Operates deg P M) {a b c c' : ℝ} {x y : B}

def atRow (c a b : ℝ) (x : B) : (P.T a).obj ((P.T c).obj M) ⟶ (P.T b).obj ((P.T c).obj M) :=
  (P.add M rfl).hom ≫ O.act _ _ x ≫ (P.add M rfl).inv

theorem atRow_eq {a' b'} (h : c + a = a') (k : c + b = b') : O.atRow c a b x = (P.add M h).hom ≫ O.act _ _ x ≫ (P.add M k).inv := by subst h k; rfl

theorem atRow_comm (m : x ∈ deg (b - a)) (n : y ∈ deg (c' - c)) (h : Commute x y) :
    O.atRow c a b x ≫ (P.T b).map (O.act c c' y) = (P.T a).map (O.act c c' y) ≫ O.atRow c' a b x := by
  rw [← cancel_mono (P.add M rfl).hom]
  simp only [atRow, Category.assoc, O.twist rfl rfl, reassoc_of% O.twist (a := c) (b := c') (c := a) rfl rfl y, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id]
  rw [O.mul (by simpa), O.mul (by simpa), h.eq]

variable {J : Type} [Fintype J] {β : ℝ} {steps : ℝ → ℕ} (fit : P.Fits σ β steps) (d : J → ℝ) (mem : ∀ a, d a ∈ Set.Icc 0 1) {first last : J}
  (zero : d first = 0) (one : d last = 1)

def spread (a b : ℝ) (x : B) : (P.T a).obj (⨁ fun j => (P.T (d j)).obj M) ⟶ (P.T b).obj (⨁ fun j => (P.T (d j)).obj M) :=
  ∑ j, (P.T a).map (biproduct.π _ j) ≫ O.atRow (d j) a b x ≫ (P.T b).map (biproduct.ι (fun j => (P.T (d j)).obj M) j)

@[reassoc] theorem spread_π (j : J) : O.spread d a b x ≫ (P.T b).map (biproduct.π _ j) = (P.T a).map (biproduct.π _ j) ≫ O.atRow (d j) a b x := by
  rw [spread, Preadditive.sum_comp, Fintype.sum_eq_single j fun _ n => by simp [← Functor.map_comp, n]]; simp [← Functor.map_comp]

@[reassoc] theorem ι_spread (j : J) : (P.T a).map (biproduct.ι _ j) ≫ O.spread d a b x =
    O.atRow (d j) a b x ≫ (P.T b).map (biproduct.ι (fun j => (P.T (d j)).obj M) j) := by
  rw [spread, Preadditive.comp_sum, Fintype.sum_eq_single j fun _ n => by simp [← Functor.map_comp_assoc, n.symm]]; simp [← Functor.map_comp_assoc]

variable (sub : ∀ a, fresh a ⊆ deg a) (narrow : IsNarrow fresh scal) (nat : ∀ a b, ∀ z ∈ scal (b - a), ∃ y : P.T a ⟶ P.T b, y.app M = O.act a b z)

def acting : Acting P (fit.twists d mem zero one) M where
  sec a b := O.act a b '' fresh (b - a)
  narrow := by
    rintro a b _ η ⟨x, m, rfl⟩ pos
    rw [← AddSubgroup.mem_comap]
    refine (AddSubgroup.closure_le _).2 ?_ (narrow pos m)
    rintro _ ⟨c, u, v, z, s, n, f, rfl⟩
    obtain ⟨y, e⟩ := nat (a + c) b z (by rwa [← sub_sub])
    rw [← add_sub_cancel_left a c] at f
    exact AddSubgroup.subset_closure ⟨a + c, by linarith, by linarith, _, ⟨n, f, rfl⟩, y, by rw [e, O.mul (sub _ f)]⟩
  total s := O.spread d _ _ s.2.choose
  head {a b} s := by
    have {c} (h : c = 0) x : O.atRow c a b x ≫ (P.T b).map ((eqToIso (congrArg P.T h) ≪≫ P.unit).hom.app M) =
        (P.T a).map ((eqToIso (congrArg P.T h) ≪≫ P.unit).hom.app M) ≫ O.act a b x := by
      subst h; simp [O.atRow_eq (zero_add a) (zero_add b), O.unit]
    rw [Twists.head, Functor.map_comp, Functor.map_comp, Category.assoc]
    exact (O.spread_π_assoc ..).trans (_ ≫= (this zero _).trans (_ ≫= s.2.choose_spec.2))

theorem commutes (j j' : J) (m : y ∈ deg (d j' - d j)) (h : ∀ a, ∀ x ∈ fresh a, Commute x y) :
    (O.acting fit d mem zero one sub narrow nat).Commutes
      (biproduct.π _ j ≫ O.act (d j) (d j') y ≫ biproduct.ι (fun j => (P.T (d j)).obj M) j') := fun a b s => by
  simp only [Functor.map_comp, Category.assoc]
  exact (O.spread_π_assoc ..).trans (_ ≫= ((reassoc_of% O.atRow_comm (sub _ s.2.choose_spec.1) m (h _ _ s.2.choose_spec.1)) _).trans
    (_ ≫= (O.ι_spread d j').symm))

end Operates
end FormsAsCovers.Labels.Koszul
