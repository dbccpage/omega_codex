import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Defs

noncomputable section
namespace SteinbergForms.Abelian
open MvPowerSeries

variable {σ ι κ μ : Type} {R S S' : Type*} [CommRing R] [CommRing S] [CommRing S']

variable (σ ι R) in
structure Germ where
  toFun : ι → MvPowerSeries σ R
  const (i : ι) : constantCoeff (toFun i) = 0

namespace Germ

instance : FunLike (Germ σ ι R) ι (MvPowerSeries σ R) := ⟨toFun, fun ⟨_, _⟩ ⟨_, _⟩ h => by congr⟩

@[ext] theorem ext {x y : Germ σ ι R} (h : ∀ i, x i = y i) : x = y := DFunLike.ext _ _ h
@[simp] theorem coe_mk (f : ι → MvPowerSeries σ R) (h) : ⇑(mk f h) = f := rfl
@[simp] theorem constantCoeff_apply (x : Germ σ ι R) (i) : constantCoeff (x i) = 0 := x.const i

instance instZero : Zero (Germ σ ι R) := ⟨⟨0, by simp⟩⟩

@[simp] theorem zero_apply (i) : (0 : Germ σ ι R) i = 0 := rfl

def proj (p : ι → σ) : Germ σ ι R := ⟨fun i => X (p i), by simp⟩

@[simp] theorem proj_apply (p : ι → σ) (i) : (proj p : Germ σ ι R) i = X (p i) := rfl

protected abbrev id : Germ ι ι R := proj id

def pair (x : Germ σ ι R) (y : Germ σ κ R) : Germ σ (ι ⊕ κ) R := ⟨Sum.elim x y, by simp⟩

@[simp] theorem pair_inl (x : Germ σ ι R) (y : Germ σ κ R) (i) : pair x y (.inl i) = x i := rfl
@[simp] theorem pair_inr (x : Germ σ ι R) (y : Germ σ κ R) (i) : pair x y (.inr i) = y i := rfl

def map (j : R →+* S) (x : Germ σ ι R) : Germ σ ι S := ⟨fun i => (x i).map j, by simp⟩

@[simp] theorem map_apply (j : R →+* S) (x : Germ σ ι R) (i) : x.map j i = (x i).map j := rfl
@[simp] protected theorem map_zero (j : R →+* S) : (0 : Germ σ ι R).map j = 0 := by ext1; simp
@[simp] theorem map_proj (j : R →+* S) (p : ι → σ) : (proj p).map j = proj p := by ext1; simp
@[simp] theorem map_pair (j : R →+* S) (x : Germ σ ι R) (y : Germ σ κ R) : (pair x y).map j = pair (x.map j) (y.map j) := by
  ext1 i; cases i <;> rfl
theorem map_map (j : R →+* S) (k : S →+* S') (x : Germ σ ι R) : (x.map j).map k = x.map (k.comp j) := rfl

theorem map_injective {j : R →+* S} (h : Function.Injective j) : Function.Injective (map (σ := σ) (ι := ι) j) := fun x y e => by
  ext i d; exact h (by simpa using congr(coeff d ($e i)))

def ofMatrix [Fintype σ] (P : Matrix ι σ R) : Germ σ ι R := ⟨linear P, by simp [linear]⟩

theorem ofMatrix_apply [Fintype σ] (P : Matrix ι σ R) (i) : ofMatrix P i = ∑ k, P i k • X k := rfl

variable [Finite ι]

theorem hasSubst (x : Germ σ ι R) : HasSubst x := hasSubst_of_constantCoeff_zero x.const

def pull (x : Germ σ ι R) : MvPowerSeries ι R →ₐ[R] MvPowerSeries σ R := substAlgHom x.hasSubst

theorem pull_eq (x : Germ σ ι R) (f) : x.pull f = subst x f := substAlgHom_apply ..
@[simp] theorem pull_X (x : Germ σ ι R) (i) : x.pull (X i) = x i := substAlgHom_X ..
@[simp] theorem pull_C (x : Germ σ ι R) (r) : x.pull (C r) = C r := x.pull.commutes r
@[simp] theorem id_pull (f : MvPowerSeries ι R) : Germ.id.pull f = f := by rw [pull_eq]; exact congrFun subst_self f

@[simp] theorem constantCoeff_pull (x : Germ σ ι R) (f) : constantCoeff (x.pull f) = constantCoeff f := by
  have := constantCoeff_subst_eq_zero x.hasSubst x.const (f := f - C (constantCoeff f)) (by simp)
  simpa [← pull_eq, sub_eq_zero] using this

theorem map_pull (j : R →+* S) (x : Germ σ ι R) (f) : (x.pull f).map j = (x.map j).pull (f.map j) := by
  rw [pull_eq, pull_eq, map_subst x.hasSubst]; rfl

def comp (y : Germ ι κ R) (x : Germ σ ι R) : Germ σ κ R := ⟨fun k => x.pull (y k), by simp⟩

@[simp] theorem comp_apply (y : Germ ι κ R) (x : Germ σ ι R) (k) : y.comp x k = x.pull (y k) := rfl

theorem comp_pull [Finite κ] (y : Germ ι κ R) (x : Germ σ ι R) (f) : (y.comp x).pull f = x.pull (y.pull f) := by
  rw [pull_eq, pull_eq, pull_eq, subst_comp_subst_apply y.hasSubst x.hasSubst]; congr 1; ext1; simp [pull_eq]

theorem comp_assoc [Finite κ] (z : Germ κ μ R) (y : Germ ι κ R) (x : Germ σ ι R) : (z.comp y).comp x = z.comp (y.comp x) := by
  ext1; simp [comp_pull]

@[simp] theorem id_comp (x : Germ σ ι R) : Germ.id.comp x = x := by ext1; simp
@[simp] theorem comp_id (x : Germ ι κ R) : x.comp .id = x := by ext1; simp
@[simp] theorem zero_comp (x : Germ σ ι R) : (0 : Germ ι κ R).comp x = 0 := by ext1; simp
@[simp] theorem pair_comp (y : Germ ι κ R) (z : Germ ι μ R) (x : Germ σ ι R) : (pair y z).comp x = pair (y.comp x) (z.comp x) := by
  ext1 i; cases i <;> rfl
@[simp] theorem inl_comp [Finite κ] (x : Germ σ ι R) (y : Germ σ κ R) : (proj .inl).comp (pair x y) = x := by ext1; simp
@[simp] theorem inr_comp [Finite κ] (x : Germ σ ι R) (y : Germ σ κ R) : (proj .inr).comp (pair x y) = y := by ext1; simp
@[simp] theorem map_comp (j : R →+* S) (y : Germ ι κ R) (x : Germ σ ι R) : (y.comp x).map j = (y.map j).comp (x.map j) := by
  ext1; simp [map_pull]

@[simp] theorem zero_pull (f : MvPowerSeries ι R) : (0 : Germ σ ι R).pull f = C (constantCoeff f) := by
  have h : (0 : Germ Empty ι R).pull f = C (constantCoeff f) := by ext d; obtain rfl := Subsingleton.elim d 0; simp
  rw [← zero_comp (0 : Germ σ Empty R), comp_pull, h, pull_C]

@[simp] theorem comp_zero (y : Germ ι κ R) : y.comp (0 : Germ σ ι R) = 0 := by ext1; simp

end Germ

open SteinbergForms.Abelian.Germ

variable [Finite ι]

variable (ι R) in
structure Law where
  add : Germ (ι ⊕ ι) ι R
  neg : Germ ι ι R
  assoc : add.comp (pair (add.comp (proj .inl)) (proj .inr)) =
    add.comp (pair ((proj .inl).comp (proj .inl)) (add.comp (pair ((proj .inr).comp (proj (σ := (ι ⊕ ι) ⊕ ι) .inl)) (proj .inr))))
  comm : add.comp (pair (proj .inr) (proj .inl)) = add
  zero : add.comp (pair 0 .id) = .id
  inv : add.comp (pair neg .id) = 0

namespace Law
variable (G : Law ι R)

@[simps] def map (j : R →+* S) : Law ι S where
  add := G.add.map j
  neg := G.neg.map j
  assoc := by simpa using congrArg (Germ.map j) G.assoc
  comm := by simpa using congrArg (Germ.map j) G.comm
  zero := by simpa using congrArg (Germ.map j) G.zero
  inv := by simpa using congrArg (Germ.map j) G.inv

def sum (x y : Germ σ ι R) : Germ σ ι R := G.add.comp (pair x y)

theorem sum_comp [Finite κ] (x y : Germ κ ι R) (z : Germ σ κ R) : (G.sum x y).comp z = G.sum (x.comp z) (y.comp z) := by simp [sum, comp_assoc]

@[ext] structure Pt (G : Law ι R) (σ : Type) where
  germ : Germ σ ι R

instance : Zero (G.Pt σ) := ⟨⟨0⟩⟩
instance : Add (G.Pt σ) := ⟨fun x y => ⟨G.sum x.germ y.germ⟩⟩
instance : Neg (G.Pt σ) := ⟨fun x => ⟨G.neg.comp x.germ⟩⟩

variable {G}

@[simp] theorem Pt.germ_zero : (0 : G.Pt σ).germ = 0 := rfl
theorem Pt.germ_add (x y : G.Pt σ) : (x + y).germ = G.sum x.germ y.germ := rfl
theorem Pt.germ_neg (x : G.Pt σ) : (-x).germ = G.neg.comp x.germ := rfl

variable (G)

instance : AddCommGroup (G.Pt σ) where
  __ := AddGroup.ofLeftAxioms (G := G.Pt σ)
    (fun x y z => Pt.ext <| by simpa [comp_assoc, Pt.germ_add, sum] using congr(($G.assoc).comp (pair (pair x.germ y.germ) z.germ)))
    (fun x => Pt.ext <| by simpa [comp_assoc, Pt.germ_add, sum] using congr(($G.zero).comp x.germ))
    (fun x => Pt.ext <| by simpa [comp_assoc, Pt.germ_add, Pt.germ_neg, sum] using congr(($G.inv).comp x.germ))
  add_comm x y := Pt.ext <| by simpa [comp_assoc, Pt.germ_add, sum] using congr(($G.comm).comp (pair y.germ x.germ))

@[simps] def change [Finite κ] (z : Germ σ κ R) : G.Pt κ →+ G.Pt σ where
  toFun x := ⟨x.germ.comp z⟩
  map_zero' := Pt.ext (zero_comp z)
  map_add' _ _ := Pt.ext (G.sum_comp ..)

def mul (k : ℤ) : Germ ι ι R := (k • ⟨.id⟩ : G.Pt ι).germ

def sub : Germ (ι ⊕ ι) ι R := G.sum (proj .inl) (G.neg.comp (proj .inr))

theorem mul_comp (k : ℤ) (x : Germ σ ι R) : (G.mul k).comp x = (k • ⟨x⟩ : G.Pt σ).germ := by
  rw [mul, ← change_apply_germ, map_zsmul]; congr; ext1; simp

theorem sub_comp (x y : Germ σ ι R) : G.sub.comp (pair x y) = (⟨x⟩ - ⟨y⟩ : G.Pt σ).germ := by
  simp [sub, sum_comp, comp_assoc, sub_eq_add_neg, Pt.germ_add, Pt.germ_neg]

@[simps] def mapPt (j : R →+* S) : G.Pt σ →+ (G.map j).Pt σ where
  toFun x := ⟨x.germ.map j⟩
  map_zero' := Pt.ext (by simp)
  map_add' _ _ := Pt.ext (by simp [Pt.germ_add, sum])

@[simp] protected theorem map_mul (j : R →+* S) (k) : (G.map j).mul k = (G.mul k).map j := by
  rw [mul, mul, ← mapPt_apply_germ, map_zsmul]; congr; ext1; simp

@[simp] protected theorem map_sub (j : R →+* S) : (G.map j).sub = G.sub.map j := by simp [sub, sum]

variable [Finite κ]

def IsHom (G' : Law κ R) (ψ : Germ ι κ R) : Prop := ψ.comp G.add = G'.sum (ψ.comp (proj .inl)) (ψ.comp (proj .inr))

variable {G} {G' : Law κ R} {ψ : Germ ι κ R}

theorem IsHom.sum (h : G.IsHom G' ψ) (x y : Germ σ ι R) : ψ.comp (G.sum x y) = G'.sum (ψ.comp x) (ψ.comp y) := by
  simpa [comp_assoc, Law.sum] using congr(($h).comp (pair x y))

theorem isHom_of (h : ∀ x y : Germ (ι ⊕ ι) ι R, ψ.comp (G.sum x y) = G'.sum (ψ.comp x) (ψ.comp y)) : G.IsHom G' ψ := by
  have e : pair (proj .inl) (proj .inr) = (.id : Germ (ι ⊕ ι) _ R) := by ext1 i; cases i <;> rfl
  rw [IsHom, ← h, sum, e, comp_id]

@[simps] def IsHom.pt (h : G.IsHom G' ψ) : G.Pt σ →+ G'.Pt σ where
  toFun x := ⟨ψ.comp x.germ⟩
  map_zero' := Pt.ext (comp_zero ψ)
  map_add' _ _ := Pt.ext (h.sum ..)

theorem IsHom.map (h : G.IsHom G' ψ) (j : R →+* S) : (G.map j).IsHom (G'.map j) (ψ.map j) := by
  simpa [IsHom, Law.sum] using congrArg (Germ.map j) h

end Law
end SteinbergForms.Abelian
