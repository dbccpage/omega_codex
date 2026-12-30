import Gln.GaussianModel.Ramanujan.BaseChange.KuznetsovComparison.ChangeOfAlgebra
import Gln.GaussianModel.Ramanujan.BaseChange.KuznetsovComparison.AdeleTruncation
import Gln.GaussianModel.Ramanujan.BaseChange.KuznetsovComparison.Unfolding

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Compare
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Filter Topology
open scoped Classical Pointwise
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {p u v : Place E} {a c : E} {S : Finset (Place E)}

theorem toPart_adeleAt (m : p ∉ S) (x) : toPart S (adeleAt p x) = 0 :=
  Prod.ext (arch_adeleAt x) (funext fun q => ev_adeleAt_ne (ne_of_mem_of_not_mem q.2 m) x)

structure Root (S : Finset (Place E)) (c : E) where
  r : Part S
  eq : r * r = toPart S (algebraMap E _ c) + r
  inv : Part S
  mul : inv * (2 * r - 1) = 1

theorem exists_root (T : Twist S) (ne : v ≠ T.u) : Nonempty (Root S T.c) := by
  obtain ⟨r, e⟩ : ∃ r : Part S, r * r = toPart S (algebraMap E _ T.c) + r := by
    obtain ⟨r, e⟩ := T.arch
    choose s f using fun p : S => T.split p p.2
    exact ⟨(r, s), Prod.ext (e.trans (congrArg (· + r) (arch_algebraMap T.c).symm)) (funext f)⟩
  have : 1 + 4 * T.c ≠ 0 := fun h => by
    have := T.unit v ne
    rw [← map_ofNat (algebraMap E (Loc v)), ← map_mul, ← map_one (algebraMap E (Loc v)), ← map_add, h] at this
    simp at this
  obtain ⟨i, h⟩ := (this.isUnit.map ((toPart S).comp (algebraMap E _))).exists_left_inv
  simp only [map_add, map_mul, map_one, map_ofNat, RingHom.comp_apply] at h
  exact ⟨r, e, i * (2 * r - 1), by linear_combination h + 4 * i * e⟩

namespace Root
variable (R : Root S c) (X : Matrix (Fin n) (Fin n) (Adele E))

def hom : Quad (algebraMap E (Adele E) c) →+* Part S := root (toPart S) R.r R.eq

def split : Matrix (Fin n) (Fin n) (Part S) := (herm _ X).map R.hom

theorem hom_pair (x y) : R.hom (pair _ x y) = toPart S x + (R.r - 1) * (toPart S x - toPart S y) := by simp [hom, root_apply, pair]; ring

theorem split_move (g) : R.split (move g X) = (g.map (R.hom.comp (starRingEnd _)))ᵀ * R.split X * g.map R.hom := by
  rw [split, herm_move, Matrix.map_mul, Matrix.map_mul]; rfl

theorem compact {F : Matrix (Fin n) (Fin n) (Part S) → ℂ} {φ : Matrix (Fin n) (Fin n) (Loc u) → ℂ} {χ : Matrix (Fin n) (Fin n) (Loc v) → ℂ}
    (mu : u ∉ S) (mv : v ∉ S) (ne : u ≠ v) (k : HasCompactSupport F) (ku : HasCompactSupport φ) (kv : HasCompactSupport χ) :
    HasCompactSupport fun X => glue S c φ χ X * F (R.split X) := by
  have K (i j) := (((k.image (f := fun Y => ofPart S (R.inv * (R.r * Y i j + (R.r - 1) * Y j i))) (by fun_prop)).add
    (ku.image (f := fun Y => adeleAt u (Y i j)) (by fun_prop))).add (kv.image (f := fun Y => adeleAt v (Y i j)) (by fun_prop))).add (isCompact_cube (r := 0))
  refine .intro (isCompact_univ_pi fun i => isCompact_univ_pi (K i)) fun X => not_imp_comm.1 fun h i _ j _ => ?_
  simp only [glue, mul_eq_zero, not_or] at h
  refine ⟨ofPart S (toPart S (X i j)) + adeleAt u (ev u (X i j)) + adeleAt v (ev v (X i j)), Set.add_mem_add (Set.add_mem_add
    ⟨_, subset_closure h.2, congrArg _ ?_⟩ ⟨_, subset_closure h.1.2.1, rfl⟩) ⟨_, subset_closure h.1.1, rfl⟩, _, ⟨?_, fun p => ?_⟩, add_sub_cancel ..⟩
  · simp only [split, herm, Matrix.map_apply, of_apply, hom_pair]
    linear_combination toPart S (X i j) * R.mul
  · simp [show (toPart S (X i j)).1 = arch (X i j) from rfl]
  obtain rfl | a := eq_or_ne p u
  · simp [ev_ofPart, mu, ne]
  obtain rfl | b := eq_or_ne p v
  · simp [ev_ofPart, mv, a]
  by_cases m : p ∈ S
  · simp [ev_ofPart, m, a, b, show (toPart S (X i j)).2 ⟨p, m⟩ = ev p (X i j) from rfl]
  · simpa [ev_ofPart, m, a, b] using (basic_ne.1 (away_ne.1 h.1.2.2 p (by simp [m, a, b]))).1 i j

end Root

def shear (s : Adele E) (y : Twice n → Adele E) (i : Twice n) : Adele E := y i + s * (y i - y i.swap)

theorem shear_shear {s s' : Adele E} (e : s + s' + 2 * s * s' = 0) (y : Twice n → Adele E) : shear s (shear s' y) = y := funext fun i => by
  simp only [shear, Sum.swap_swap]; linear_combination (y i - y i.swap) * e

theorem total_eq (T : Twist S) (R : Root S T.c) (d : ∀ p ∉ S, SelfDual (localAdditiveCharacter₂ a p)) (m : v ∉ insert T.u S) : ∃ z : ℂ, z ≠ 0 ∧
    ∀ (t) (F : Matrix (Fin n) (Fin n) (Part S) → ℂ) {φ φ' : Matrix (Fin n) (Fin n) (Loc T.u) → ℂ} {χ χ' : Matrix (Fin n) (Fin n) (Loc v) → ℂ},
    Matches a T.c t (T.char (atFin T.u (minors fun i => fin T.u (GaussianFoundations.Ideles.diag (t i))))) φ φ' →
    Matches a T.c t (sign (algebraMap E (Loc v) T.c) (minors fun i => algebraMap E _ (t i))) χ χ' →
    total a T.c (fun X => glue S T.c φ χ X * F (R.split X)) t = z * total a 0 (fun X => glue S 0 φ' χ' X * F (X.map (toPart S))) t := by
  let s := ofPart S (R.r - 1)
  let s' := ofPart S ((1 - R.r) * R.inv)
  have e : s + s' + 2 * s * s' = 0 := part_ext (S := S) (by simp [s, s', map_ofNat]; linear_combination (1 - R.r) * R.mul) fun p m => by simp [s, s', ev_ofPart, m]
  have k (s : Adele E) : Continuous (shear (n := n) s) := by unfold shear; fun_prop
  obtain ⟨z, h⟩ := exists_jacobian (e := shear (n := n) s) (Homeomorph.isHomeomorph ⟨⟨shear s, shear s', shear_shear (by linear_combination e), shear_shear e⟩, k s, k s'⟩)
    fun x y => funext fun i => by simp only [shear, Pi.add_apply]; ring
  refine ⟨z, (h 0).2, fun t F φ φ' χ χ' e e' => ?_⟩
  rw [total, total, ← swap_glue T d m e e' fun p m x y => by simp only [orbit, map_form, map_add, toPart_adeleAt m, zero_add], ← (h _).1]
  refine congrArg _ (funext fun y => congrArg₂ _ (congrArg₂ _ ?_ (congrArg F ?_)) (congrArg _ ?_))
  · have e {p} (m : p ∉ S) : (orbit T.c t (shear s y)).map (ev p) = (orbit T.c t y).map (ev p) := by simp [ev_orbit, shear, s, ev_ofPart, m]
    rw [glue, glue, e T.notMem, e (mt Finset.mem_insert_of_mem m), away_congr (Y := orbit T.c t (shear s y)) fun p h => by rw [e fun m => h (by simp [m])]]
  · rw [orbit, orbit, map_form, map_zero, map_zero, form_zero, form, R.split_move, coe_lower]
    refine congrArg₂ _ (congrArg₂ _ (congrArg _ ?_) ?_) ?_
    · refine congr($(map_upper _ _).1).trans (congrArg (fun y => (upper y).1) (funext fun p => ?_))
      simp [pairs_apply, starRingEnd_apply, R.hom_pair, shear, s]
    · rw [Root.split, herm_diagonal, diagonal_map (map_zero _)]
      exact congrArg _ (funext fun i => (root_apply ..).trans (by simp))
    · refine congr($(map_upper _ _).1).trans (congrArg (fun y => (upper y).1) (funext fun p => ?_))
      simp [pairs_apply, R.hom_pair, shear, s]
  · exact congrArg (-simple ·) (funext fun p => by simp only [shear, Sum.swap_inl, Sum.swap_inr]; ring)

end RamanujanBound.Change.Compare
