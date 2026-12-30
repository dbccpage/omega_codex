import Gln.GaussianModel.Ramanujan.BaseChange.KuznetsovComparison.UnimodularForms
import Gln.GaussianModel.Ramanujan.BaseChange.FundamentalLemma.Main
import Gln.GaussianModel.Ramanujan.BaseChange.QuadraticCharacter.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Compare
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Filter Topology
open scoped Classical
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {p u v : Place E} {a c : E} {t : Fin n → Eˣ} {S U : Finset (Place E)}
  {A B : (Twice n → Adele E) → ℂ} {X Y : Matrix (Fin n) (Fin n) (Adele E)}

def orbit (c : E) (t : Fin n → Eˣ) (y : Twice n → Adele E) := form (algebraMap E _ c) y fun i => algebraMap E _ (t i)

def total (a c : E) (Φ : Matrix (Fin n) (Fin n) (Adele E) → ℂ) (t : Fin n → Eˣ) : ℂ := ∫ y, Φ (orbit c t y) * adeleClassCharacter a (phase y)

theorem ev_orbit (y) : (orbit c t y).map (ev p) = form (algebraMap E _ c) (fun i => ev p (y i)) fun i => algebraMap E _ (t i) := by
  simp only [orbit, map_form, ev_algebraMap]

def IsBlindIndependentOfComponent (p : Place E) (A : (Twice n → Adele E) → ℂ) : Prop := ∀ (x : Twice n → Loc p) y, A (fun i => adeleAt p (x i) + y i) = A y

theorem IsBlindIndependentOfComponent.mul (s : IsBlindIndependentOfComponent p A) (s' : IsBlindIndependentOfComponent p B) : IsBlindIndependentOfComponent p fun y => A y * B y := fun x y => congr($(s x y) * $(s' x y))

theorem blind_orbit_map_ev_of_ne (ne : u ≠ p) (φ : _ → ℂ) : IsBlindIndependentOfComponent p fun y => φ ((orbit c t y).map (ev u)) := fun x y => by
  simp only [ev_orbit, map_add, ev_adeleAt_ne ne, zero_add]

def Matches (a c : E) (t : Fin n → Eˣ) (z : ℂ) (φ φ' : Matrix (Fin n) (Fin n) (Loc p) → ℂ) : Prop :=
  orbital (localAdditiveCharacter₂ a p) (algebraMap E _ c) φ (fun i => algebraMap E _ (t i)) = z * orbital (localAdditiveCharacter₂ a p) 0 φ' fun i => algebraMap E _ (t i)

theorem Matches.swap {z} {φ φ' : Matrix (Fin n) (Fin n) (Loc p) → ℂ} (m : Matches a c t z φ φ') (b : IsBlindIndependentOfComponent p A) :
    ∫ y, φ ((orbit c t y).map (ev p)) * A y * adeleClassCharacter a (phase y) = z * ∫ y, φ' ((orbit 0 t y).map (ev p)) * A y * adeleClassCharacter a (phase y) := by
  obtain ⟨w, e⟩ := exists_factor (v := p) (G := fun y => A y * adeleClassCharacter a (phase y - adeleAt p (ev p (phase y)))) fun x y => by
    rw [b, phase_add, ← map_phase (adeleAt p), map_add, ev_adeleAt, map_add, add_sub_add_left_eq_sub]
  have key (c φ) : ∫ y, φ ((orbit c t y).map (ev p)) * A y * adeleClassCharacter a (phase y) =
      orbital (localAdditiveCharacter₂ a p) (algebraMap E _ c) φ (fun i => algebraMap E _ (t i)) * w := by
    rw [orbital_eq, ← e]
    refine congrArg _ (funext fun y => ?_)
    rw [mul_mul_mul_comm, waveAt_apply, ← AddChar.map_add_eq_mul, ← map_phase (ev p), add_sub_cancel, ev_orbit]
  rw [key, key, m, map_zero, mul_assoc]

def away (U : Finset (Place E)) (c : E) (X : Matrix (Fin n) (Fin n) (Adele E)) : ℂ :=
  if ∀ p ∉ U, basic (algebraMap E (Loc p) c) (X.map (ev p)) ≠ 0 then 1 else 0

theorem away_ne : away U c X ≠ 0 ↔ ∀ p ∉ U, basic (algebraMap E (Loc p) c) (X.map (ev p)) ≠ 0 := by rw [away, ite_ne_right_iff, and_iff_left one_ne_zero]

theorem norm_away : ‖away U c X‖ ≤ 1 := by unfold away; split_ifs <;> simp

theorem away_congr (e : ∀ p ∉ U, basic (algebraMap E (Loc p) c) (X.map (ev p)) = basic (algebraMap E (Loc p) c) (Y.map (ev p))) :
    away U c X = away U c Y := if_congr (forall₂_congr fun p m => by rw [e p m]) rfl rfl

theorem away_insert (m : p ∉ U) : away U c X = basic (algebraMap E (Loc p) c) (X.map (ev p)) * away (insert p U) c X := by
  by_cases z : basic (algebraMap E (Loc p) c) (X.map (ev p)) = 0
  · rw [z, zero_mul]; exact by_contra fun h => away_ne.1 h p m z
  rw [basic_eq_one z, one_mul]
  refine if_congr (forall_congr' fun q => ?_) rfl rfl
  obtain rfl | ne := eq_or_ne q p
  · exact iff_of_true (fun _ => z) fun _ => z
  · simp only [Finset.mem_insert, ne, false_or]

theorem blind_away_orbit_of_mem (m : p ∈ U) : IsBlindIndependentOfComponent p fun y => away U c (orbit c t y) := fun x y =>
  away_congr fun _ h => blind_orbit_map_ev_of_ne (ne_of_mem_of_not_mem m h).symm _ x y

variable (T : Twist S) (d : ∀ p ∉ S, SelfDual (localAdditiveCharacter₂ a p))
include d

theorem swap_away (W : Finset (Place E)) (sub : insert T.u S ⊆ U) (dis : Disjoint W U) (unit : ∀ p ∉ W ∪ U, ∀ i, ‖algebraMap E (Loc p) (t i)‖ = 1)
    (b : ∀ p ∉ U, IsBlindIndependentOfComponent p A) : ∫ y, away U T.c (orbit T.c t y) * A y * adeleClassCharacter a (phase y) =
    (∏ p ∈ W, sign (algebraMap E (Loc p) T.c) (minors fun i => algebraMap E _ (t i))) * ∫ y, away U 0 (orbit 0 t y) * A y * adeleClassCharacter a (phase y) := by
  induction W using Finset.induction generalizing U A with
  | empty =>
    have this (y) : away U T.c (orbit T.c t y) = away U 0 (orbit 0 t y) := if_congr (forall₂_congr fun p m => by
      have u := unit p (by simpa)
      rw [ev_orbit, ev_orbit, basic_form (T.integral p) u, basic_form (by rw [map_zero]; simp) u]) rfl rfl
    simp only [this, Finset.prod_empty, one_mul]
  | insert p W new ih =>
    obtain ⟨m, dis⟩ := Finset.disjoint_insert_left.1 dis
    have s : p ≠ T.u ∧ p ∉ S := by simpa using mt (@sub p) m
    have e := ih (U := insert p U) (sub.trans (Finset.subset_insert ..)) (Finset.disjoint_insert_right.2 ⟨new, dis⟩)
      (by rwa [Finset.union_insert, ← Finset.insert_union]) fun q h =>
        (blind_orbit_map_ev_of_ne (c := T.c) (t := t) (ne_of_mem_of_not_mem (U.mem_insert_self p) h) (basic (algebraMap E _ T.c))).mul (b q (mt Finset.mem_insert_of_mem h))
    have e' := Matches.swap (t := t) (orbital_basic (d p s.2) (T.integral p) (T.unit p s.1) fun i => (map_ne_zero _).2 (t i).ne_zero)
      ((blind_away_orbit_of_mem (c := 0) (t := t) (U.mem_insert_self p)).mul (b p m))
    simp only [away_insert m, Finset.prod_insert new, map_zero]
    simp only [mul_left_comm (away ..)] at e
    simp only [← mul_assoc] at e e'
    rw [e, e']; ring

omit d in
theorem map_minors {M N F : Type} [CommMonoid M] [CommMonoid N] [FunLike F M N] [MonoidHomClass F M N] (f : F) (t : Fin n → M) :
    f (minors t) = minors fun i => f (t i) := by simp [minors]

variable (S) in
def glue (c : E) (φ : Matrix (Fin n) (Fin n) (Loc u) → ℂ) (χ : Matrix (Fin n) (Fin n) (Loc v) → ℂ) (X : Matrix (Fin n) (Fin n) (Adele E)) : ℂ :=
  χ (X.map (ev v)) * (φ (X.map (ev u)) * away (insert v (insert u S)) c X)

theorem swap_glue (m : v ∉ insert T.u S) {φ φ' : Matrix (Fin n) (Fin n) (Loc T.u) → ℂ} {χ χ' : Matrix (Fin n) (Fin n) (Loc v) → ℂ}
    (e : Matches a T.c t (T.char (atFin T.u (minors fun i => fin T.u (GaussianFoundations.Ideles.diag (t i))))) φ φ')
    (e' : Matches a T.c t (sign (algebraMap E (Loc v) T.c) (minors fun i => algebraMap E _ (t i))) χ χ') (b : ∀ p ∉ S, IsBlindIndependentOfComponent p A) :
    ∫ y, glue S T.c φ χ (orbit T.c t y) * A y * adeleClassCharacter a (phase y) = ∫ y, glue S 0 φ' χ' (orbit 0 t y) * A y * adeleClassCharacter a (phase y) := by
  let U := insert v (insert T.u S)
  have ⟨ne, s⟩ : v ≠ T.u ∧ v ∉ S := by simpa using m
  have mv : v ∈ U := by simp [U]
  have mu : T.u ∈ U := by simp [U]
  obtain ⟨W, dis, unit⟩ : ∃ W, Disjoint W U ∧ ∀ p ∉ W ∪ U, ∀ i, ‖algebraMap E (Loc p) (t i)‖ = 1 := by
    have fin := eventually_cofinite.1 (eventually_all.2 fun i => eventually_norm_eq_one (t i).ne_zero)
    refine ⟨fin.toFinset \ U, Finset.sdiff_disjoint, fun p => not_imp_comm.1 fun h => ?_⟩
    rw [Finset.sdiff_union_self_eq_union]; exact Finset.mem_union_left _ (fin.mem_toFinset.2 h)
  have one := T.char_eq (GaussianFoundations.Ideles.diag (minors t))
  have val (p : Place E) : ev p (GaussianFoundations.Ideles.diag (minors t)).1 = minors fun i => algebraMap E (Loc p) (t i) :=
    map_minors ((algebraMap E (Loc p)).toMonoidHom.comp (Units.coeHom E)) t
  simp only [val] at one
  rw [T.char_diag, map_minors, map_minors, finprod_eq_prod_of_mulSupport_subset (s := insert v W), Finset.prod_insert (Finset.disjoint_right.1 dis mv),
    ite_eq_right ne, Finset.prod_ite_of_false fun p h => ne_of_mem_of_not_mem h (Finset.disjoint_right.1 dis mu)] at one
  swap
  · refine Function.mulSupport_subset_iff'.2 fun p h => ite_eq_left_iff.2 fun ne => ite_eq_left (or_iff_not_imp_left.2 fun k => ⟨1, ?_⟩)
    have := unit p (by have := mt (T.split p) k; simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, not_or] at h; simp [U, h, ne, this])
    simp only [minors, norm_prod, norm_pow, this, norm_one, one_pow, Finset.prod_const_one]
  have e₁ := swap_away T d W (Finset.subset_insert ..) dis unit fun p h => (blind_orbit_map_ev_of_ne (c := T.c) (t := t) (ne_of_mem_of_not_mem mv h) χ).mul
    ((blind_orbit_map_ev_of_ne (c := T.c) (t := t) (ne_of_mem_of_not_mem mu h) φ).mul (b p fun m => h (by simp [m])))
  have e₂ := e'.swap ((blind_orbit_map_ev_of_ne (c := T.c) (t := t) ne.symm φ).mul ((blind_away_orbit_of_mem (c := 0) (t := t) mv).mul (b v s)))
  have e₃ := e.swap ((blind_orbit_map_ev_of_ne (c := 0) (t := t) ne χ').mul ((blind_away_orbit_of_mem (c := 0) (t := t) mu).mul (b _ T.notMem)))
  simp only [mul_left_comm (away ..)] at e₁
  simp only [mul_left_comm _ (χ' _)] at e₃
  simp only [glue, mul_assoc, U] at e₁ e₂ e₃ ⊢
  rw [e₁, e₂, e₃]
  exact (by ring : _ = _).trans ((congrArg (· * _) one.symm).trans (one_mul _))

end RamanujanBound.Change.Compare
