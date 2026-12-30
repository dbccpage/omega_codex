import Gln.GaussianModel.Ramanujan.Cycles.Degree.Basic
import Gln.GaussianModel.Ramanujan.Cycles.ChangeOfCovering
import Gln.GaussianModel.Ramanujan.Cycles.Jacobian.Main
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.ProjectiveSpace

noncomputable section
namespace RamanujanBound.Variety
open Function CategoryTheory Test
variable {k : Type} [Field k] {X Y W : Variety k} [X.Projective] [Y.Projective] [W.Projective] {Γ M : Type} [Group Γ] [AddCommGroup M]
  [Module ℂ M] {C : X.Covering Γ} {D : Y.Covering Γ} {E : W.Covering Γ} {ρ : Representation ℂ Γ M} {x y : X.Point}

class _root_.RamanujanBound.IsGround (k : Type) [Field k] : Prop extends IsAlgClosed k where
  finOrder {a : k} : a ≠ 0 → IsOfFinOrder a

theorem _root_.RamanujanBound.IsGround.of_finite (F k : Type) [Field F] [Finite F] [Field k] [Algebra F k] [Algebra.IsAlgebraic F k] [IsAlgClosed k] :
    IsGround k where
  finOrder {a} n := by
    let K := IntermediateField.adjoin F {a}
    have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := F) a)
    have : Finite K := Module.finite_of_finite F
    exact (K.val.toMonoidHom.comp (Units.coeHom K)).isOfFinOrder
      (isOfFinOrder_of_finite (Units.mk0 (⟨a, IntermediateField.mem_adjoin_simple_self F a⟩ : K) fun e => n (congrArg Subtype.val e)))

instance (p : ℕ) [Fact p.Prime] : IsGround (AlgebraicClosure (ZMod p)) := .of_finite (ZMod p) _

namespace Covering

variable (C ρ) in
def point (x : X.Point) : M →ₗ[ℂ] C.Test ρ :=
  let y := @Classical.epsilon _ ⟨x⟩ fun y => x ≤ y ∧ IsMax y
  C.gen ρ y ∘ₗ ρ (C.move x y)⁻¹

variable (C ρ) in
omit [X.Projective] in
theorem exists_point (x : X.Point) : ∃ y, x ≤ y ∧ IsMax y ∧ ∀ m, C.point ρ x m = C.gen ρ y (C.spread ρ x m y) :=
  have h := Classical.epsilon_spec x.exists_isMax
  ⟨_, h.1, h.2, fun _ => rfl⟩

theorem point_mem_below (x : X.Point) (m : M) : C.point ρ x m ∈ C.below ρ 1 := by
  obtain ⟨y, -, h, e⟩ := C.exists_point ρ x
  exact e m ▸ gen_mem_below (Nat.lt_one_iff.2 (Point.dim_eq_zero.2 h)) _

@[simp] theorem chern_point (g : X.G) (x : X.Point) (m : M) : chern g (C.point ρ x m) = 0 := by
  simpa using chern_mem_below (j := 0) g (C.point_mem_below (ρ := ρ) x m)

theorem point_of_isMax (h : IsMax x) : C.point ρ x = C.gen ρ x := by
  obtain ⟨y, l, -, e⟩ := C.exists_point ρ x
  obtain rfl := h.eq_of_le l
  ext m
  by_cases z : x ∈ C.Z
  · rw [e, spread_self z]
  · rw [e, gen_of_notMem z, gen_of_notMem z]

theorem Compatible.degree_point [IsAlgClosed k] {B : Type*} [AddCommGroup B] [Module ℂ B] {φ : X.Point → M →ₗ[ℂ] B} (h : C.Compatible ρ φ)
    (hx : x ∈ C.Z) (m : M) : degree φ (C.point ρ x m) = φ x m := by
  obtain ⟨y, l, c, e⟩ := C.exists_point ρ x
  rw [e, h.degree_gen (mem_Z_of_le hx l), Jacobian.euler_point c, one_smul, ← h.eq_of_le (mem_dom_spread hx m) l, spread_self hx]

variable [IsGround k]

theorem point_eq_gen (h : x ∈ C.Z) (l : x ≤ y) (c : IsMax y) (m : M) : C.point ρ x m = C.gen ρ y (C.spread ρ x m y) := by
  obtain ⟨z, l', c', e⟩ := C.exists_point ρ x
  have s : .Ici x ⊆ C.dom ρ (C.spread ρ x m) := isUpperSet_dom.Ici_subset (mem_dom_spread h m)
  rw [e, ← of_sheaf (s l), ← of_sheaf (s l')]
  have : IsAddTorsionFree (C.Test ρ) := .of_isTorsionFree ℂ _
  exact ((C.isAdditive_of ρ _).mono s).point_eq (fun u => Units.isOfFinOrder_val.1 (IsGround.finOrder u.ne_zero)) l' l c' c

theorem point_of_le (h : x ∈ C.Z) (l : x ≤ y) (m : M) : C.point ρ x (ρ (C.move x y) m) = C.point ρ y m := by
  obtain ⟨z, l', c⟩ := y.exists_isMax
  rw [point_eq_gen h (l.trans l') c, point_eq_gen (mem_Z_of_le h l) l' c]
  simp [spread, ← C.move_mul h l l']

theorem degreeOn_point (h : x ∈ C.Z) (b : IsBot x) (m : M) : C.degreeOn ρ x (C.point ρ x m) = m := by
  simp [(compatible_move h fun y _ => b y).degree_point h, C.move_self h]

theorem point_degreeOn' (h : x ∈ C.Z) (b : ∀ y ∈ C.Z, x ≤ y) {t : C.Test ρ} (ht : t ∈ C.below ρ 1) : C.point ρ x (C.degreeOn ρ x t) = t := by
  refine below_le (H := LinearMap.eqLocus (C.point ρ x ∘ₗ C.degreeOn ρ x) .id) (fun y hy d m => ?_) ht
  change C.point ρ x (degree _ _) = _
  rw [← point_of_isMax (Point.dim_eq_zero.1 (Nat.lt_one_iff.1 d)), (compatible_move h b).degree_point hy, point_of_le h (b y hy)]; rfl

theorem point_degreeOn (h : x ∈ C.Z) (b : IsBot x) {t : C.Test ρ} (ht : t ∈ C.below ρ 1) : C.point ρ x (C.degreeOn ρ x t) = t :=
  point_degreeOn' h (fun y _ => b y) ht

end Covering

def Point.number (x : X.Point) (l : List X.G) : ℤ := l.foldr fwdDiff x.sheaf.euler 0

theorem Point.number_pos {l : List X.G} (e : l.length = x.dim) (h : ∀ g ∈ l, X.Ample g) : 0 < x.number l :=
  x.over.on.coherent.fwdDiff_euler_pos l h (fun _ m => e ▸ Point.dim_anti (x.over.on.supp m))
    ⟨x, supp_quot_ring.ge (le_refl x.ideal), e.symm⟩ 0

open Covering in
theorem Covering.prod_chern_of [IsGround k] {c : X.Point → M} {V : X.Mod} (h : x ∈ C.dom ρ c) (o : V.IsCoherentSupportedIn (.Ici x)) {l : List X.G}
    (d : ∀ y ∈ X.supp V, y.dim ≤ l.length) : (l.map chern).prod (C.of ρ c V) = l.foldr fwdDiff V.euler 0 • C.point ρ x (c x) := by
  let T := Covering.trivial X Γ x.ideal
  let R : LocalSystemAddMap T _ C ρ := .ofSection T c (isUpperSet_dom.Ici_subset h)
  have o' : V.IsCoherentSupportedIn (T.dom (.trivial ℂ Γ ℂ) fun _ => 1) := o.mono fun y l => ⟨l, fun _ _ => rfl⟩
  have z : x ∈ T.Z := le_refl x.ideal
  have comm (t) : recolour R ((l.map chern).prod t) = (l.map chern).prod (recolour R t) := by
    clear d; induction l <;> simp [recolour_chern, *]
  have e := congrArg (recolour R) <| point_degreeOn' z (fun _ => id) <|
    prod_chern_mem_below l (of_mem_below o' fun y hy => by have := d y hy; omega)
  obtain ⟨y, le, m⟩ := x.exists_isMax
  rw [(compatible_move z fun _ => id).degree_prod_chern o' (b := 1) (fun _ _ => rfl) d, comm, recolour_of R o', map_zsmul, map_zsmul,
    point_eq_gen z le m, recolour_gen R (mem_Z_of_le z le)] at e
  rw [point_eq_gen h.1 le m, spread_eq h le]
  simpa [show ∀ y, R.map y 1 = c y from fun _ => one_smul ℂ _, spread] using e.symm

theorem Covering.prod_chern_gen [IsGround k] (h : x ∈ C.Z) {l : List X.G} (e : l.length = x.dim) (m : M) :
    (l.map chern).prod (C.gen ρ x m) = x.number l • C.point ρ x m := by
  rw [gen_eq_of h, prod_chern_of (mem_dom_spread h m) x.over.on fun _ m => e ▸ Point.dim_anti (x.over.on.supp m), spread_self h]; rfl

theorem Covering.Compatible.degree_prod_chern_gen {B : Type*} [AddCommGroup B] [Module ℂ B] {φ : X.Point → M →ₗ[ℂ] B} (c : C.Compatible ρ φ)
    (h : x ∈ C.Z) {l : List X.G} (e : x.dim ≤ l.length) (m : M) : degree φ ((l.map chern).prod (C.gen ρ x m)) = x.number l • φ x m := by
  rw [gen_eq_of h]
  exact c.degree_prod_chern (x.over.on_dom (mem_dom_spread h m))
    (fun y s => by rw [← c.eq_of_le (mem_dom_spread h m) (x.over.on.supp s), spread_self h]) fun _ s => (Point.dim_anti (x.over.on.supp s)).trans e

theorem number_space {σ : Type} [Finite σ] {x : (space k σ).Point} (h : IsBot x) : x.number (.replicate (Nat.card σ - 1) (1 : ℤ)) = 1 := by
  have : Nonempty σ := not_isEmpty_iff.1 fun _ => x.relevant <| by
    change (∏ _ : Unit, Ideal.span (MvPolynomial.X '' .univ) : Ideal (MvPolynomial σ k)) ≤ _
    rw [Set.eq_empty_of_isEmpty (.univ : Set σ)]; simp
  have z : x.ideal ≤ ⊥ := h (@Point.mk _ _ (space k σ) ⊥ (Ideal.isPrime_bot (α := MvPolynomial σ k)) inferInstance fun l => x.relevant (l.trans bot_le))
  have e := Mod.euler_congr ((space k σ).O.toQuot x.ideal)
    (.of_bijective ⟨LinearMap.ker_eq_bot.1 ((Submodule.ker_mkQ _).trans (le_bot_iff.1 z)), Submodule.mkQ_surjective _⟩)
  have D (a : ℤ) (j r : ℕ) : (List.replicate j (1 : ℤ)).foldr fwdDiff (fun n => Ring.choose (n + a) (r + j)) = fun n => Ring.choose (n + a) r := by
    induction j generalizing r with
    | zero => rfl
    | succ j ih =>
      rw [List.replicate_succ, List.foldr_cons, ← add_assoc, add_right_comm, ih]
      ext n
      simp [fwdDiff, add_right_comm n 1, Ring.choose_succ_succ]
  rw [Point.number, ← e, funext (space_euler (k := k) (Nat.sub_add_cancel (Nat.card_pos (α := σ))).symm)]
  simpa using congrFun (D (Nat.card σ - 1 : ℕ) (Nat.card σ - 1) 0) 0

end RamanujanBound.Variety
