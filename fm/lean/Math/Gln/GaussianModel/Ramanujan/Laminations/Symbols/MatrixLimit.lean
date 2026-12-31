import Gln.GaussianModel.Ramanujan.Field.LengthCategories
import Gln.GaussianModel.Ramanujan.LengthCategory.Ultraproduct

noncomputable section

namespace RamanujanBound.Symbols

open CategoryTheory Limits Filter Topology

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

variable {Λ Λ' ι κ μ : Type} [Ring Λ] [Ring Λ'] [Fintype ι] [Fintype κ] [Fintype μ]

section
variable {D : Type} [SmallCategory D] [Abelian D] {W : D} (ρ : Λ →+* End W)

def block (x : Matrix ι κ Λ) : (⨁ fun _ : κ => W) ⟶ ⨁ fun _ : ι => W := biproduct.matrix fun j i => (ρ (x i j)).asHom

@[reassoc (attr := simp)] theorem block_entry (x : Matrix ι κ Λ) (i j) :
    biproduct.ι (fun _ : κ => W) j ≫ block ρ x ≫ biproduct.π (fun _ : ι => W) i = (ρ (x i j)).asHom := by simp [block]

theorem block_add (x y : Matrix ι κ Λ) : block ρ (x + y) = block ρ x + block ρ y := by ext; simp

theorem block_sub (x y : Matrix ι κ Λ) : block ρ (x - y) = block ρ x - block ρ y := (AddMonoidHom.mk' _ (block_add ρ)).map_sub x y

theorem block_zero : block ρ (0 : Matrix ι κ Λ) = 0 := (AddMonoidHom.mk' _ (block_add ρ)).map_zero

theorem block_mul (x : Matrix ι κ Λ) (y : Matrix κ μ Λ) : block ρ (x * y) = block ρ y ≫ block ρ x := by
  ext i j
  simp only [Category.assoc, block_entry, Matrix.mul_apply, map_sum, map_mul]
  simp only [block, biproduct.ι_matrix_assoc, biproduct.matrix_π, biproduct.lift_desc]; rfl

theorem block_diagonal [DecidableEq ι] (a : Λ) : block ρ (.diagonal fun _ : ι => a) = biproduct.map fun _ => (ρ a).asHom := by
  ext i j
  obtain rfl | h := eq_or_ne i j
  · simp
  · simp [h, h.symm]

theorem block_one [DecidableEq ι] : block ρ (1 : Matrix ι ι Λ) = 𝟙 _ := by rw [← Matrix.diagonal_one, block_diagonal]; ext; simp

end

def RankLE (x : Matrix ι κ Λ) (r : ℝ) : Prop :=
  ∀ {D : Type} [SmallCategory D] [Abelian D] [Length D] {W : D} (ρ : Λ →+* End W), rank (block ρ x) ≤ r * len W

namespace RankLE

variable {x y : Matrix ι κ Λ} {r s : ℝ}

theorem mono (h : RankLE x r) (l : r ≤ s) : RankLE x s := fun ρ => (h ρ).trans (mul_le_mul_of_nonneg_right l (len_nonneg _))

theorem zero : RankLE (0 : Matrix ι κ Λ) 0 := fun ρ => by simp [block_zero]

theorem add (h : RankLE x r) (h' : RankLE y s) : RankLE (x + y) (r + s) := fun ρ => by
  rw [block_add, add_mul]; exact (rank_add_le ..).trans (add_le_add (h ρ) (h' ρ))

theorem mul_left (h : RankLE x r) (z : Matrix μ ι Λ) : RankLE (z * x) r := fun ρ => by rw [block_mul]; exact (rank_comp_le_left ..).trans (h ρ)

theorem mul_right (h : RankLE x r) (z : Matrix κ μ Λ) : RankLE (x * z) r := fun ρ => by rw [block_mul]; exact (rank_comp_le_right ..).trans (h ρ)

theorem map (h : RankLE x r) (f : Λ →+* Λ') : RankLE (x.map f) r := fun ρ => h (ρ.comp f)

theorem one_sub [DecidableEq ι] [DecidableEq κ] {z : Matrix κ ι Λ} (h : z * x = 1) : RankLE (1 - x * z) (Fintype.card ι - Fintype.card κ) :=
  fun ρ => by
  have e : block ρ x ≫ block ρ z = 𝟙 _ := by rw [← block_mul, h, block_one]
  have := mono_of_mono_fac e
  have l := rank_add_rank_le (f := block ρ x) (g := block ρ (1 - x * z)) (by simp [block_sub, block_mul, block_one, reassoc_of% e])
  simp only [rank_of_mono, len_biproduct, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at l
  linarith

end RankLE

variable (I : ℕ → Type) [∀ e, Fintype (I e)] [∀ e, DecidableEq (I e)]

variable (Λ) in
abbrev Mats : Type := ∀ e, Matrix (I e) (I e) Λ

variable {I} in
def Thin (x : Mats Λ I) : Prop := ∀ ε > 0, ∀ᶠ e in atTop, RankLE (x e) (ε * Fintype.card (I e))

variable (Λ) in
def thin : TwoSidedIdeal (Mats Λ I) :=
  have left {x y : Mats Λ I} (h : Thin y) : Thin (x * y) := fun ε l => (h ε l).mono fun e a => RankLE.mul_left a (x e)
  .mk' {x | Thin x} (fun _ _ => .of_forall fun _ => RankLE.mono RankLE.zero (by positivity))
    (fun h h' ε l => ((h _ (half_pos l)).and (h' _ (half_pos l))).mono fun _ a => RankLE.mono (RankLE.add a.1 a.2) (by linarith))
    (fun {x} h => neg_one_mul x ▸ left h) left fun {_ y} h ε l => (h ε l).mono fun e a => RankLE.mul_right a (y e)

variable (Λ) in
def Lim : Type := (thin Λ I).ringCon.Quotient

namespace Lim

instance instRing : Ring (Lim Λ I) := inferInstanceAs (Ring (RingCon.Quotient _))

instance instAlgebra {k : Type} [CommRing k] [Algebra k Λ] : Algebra k (Lim Λ I) := inferInstanceAs (Algebra k (RingCon.Quotient _))

def mk : Mats Λ I →+* Lim Λ I := RingCon.mk' _

def mkₐ (k : Type) [CommRing k] [Algebra k Λ] : Mats Λ I →ₐ[k] Lim Λ I := ⟨mk I, fun _ => rfl⟩

@[simp] theorem mkₐ_apply (k : Type) [CommRing k] [Algebra k Λ] (x : Mats Λ I) : mkₐ I k x = mk I x := rfl

theorem mk_surjective : Function.Surjective (mk (Λ := Λ) I) := Quot.mk_surjective

def const : Λ →+* Lim Λ I := (mk I).comp (RingHom.pi fun e => Matrix.scalar (I e))

theorem const_algebraMap {k : Type} [CommRing k] [Algebra k Λ] (c : k) : const I (algebraMap k Λ c) = algebraMap k _ c := rfl

variable {I}

theorem mk_eq_zero {x : Mats Λ I} : mk I x = 0 ↔ Thin x := (RingCon.eq _).trans (show Thin (x - 0) ↔ _ by rw [sub_zero])

def lift (f : Mats Λ I →+* Λ') (h : ∀ x, Thin x → f x = 0) : Lim Λ I →+* Λ' :=
  RingCon.lift _ f fun x y r => sub_eq_zero.1 <| (map_sub f x y).symm.trans <| h _ <| mk_eq_zero.1 <|
    (map_sub ..).trans (sub_eq_zero.2 ((RingCon.eq _).2 r))

@[simp] theorem lift_mk (f : Mats Λ I →+* Λ') (h x) : lift f h (mk I x) = f x := rfl

variable (I)

def map (f : Λ →+* Λ') : Lim Λ I →+* Lim Λ' I :=
  lift ((mk I).comp (RingHom.pi fun e => f.mapMatrix.comp (Pi.evalRingHom _ e))) fun _ h => mk_eq_zero.2 fun ε l => (h ε l).mono fun _ a => RankLE.map a f

theorem map_mk (f : Λ →+* Λ') (x : Mats Λ I) : map I f (mk I x) = mk I fun e => (x e).map f := rfl

def mapₐ {k : Type} [CommRing k] [Algebra k Λ] [Algebra k Λ'] (f : Λ →ₐ[k] Λ') : Lim Λ I →ₐ[k] Lim Λ' I :=
  ⟨map I f, fun c => congrArg (mk I) (funext fun e => (f.mapMatrix (m := I e)).commutes c)⟩

end Lim

variable {K : Type} [Field K] {p : ℕ} {F : Fld p}

variable (ι) in
@[reducible] def power (D : LenCat K) : D ⥤ D where
  obj W := ⨁ fun _ : ι => W
  map f := biproduct.map fun _ => f

instance (D : LenCat K) : (power ι D).Additive where

instance (D : LenCat K) : (power ι D).Linear K where

theorem exists_limit_action [∀ e, Nonempty (I e)] (Λ : Type) [Ring Λ] {D : LenCat K} (h : D.Over F) :
    ∃ (D' : LenCat K) (S : LenFunctor K D D' 1) (σ : ∀ W : D, (Λ →+* End W) → Lim Λ I →+* End (S.obj W)), D'.Over F ∧
      (∀ W ρ a, σ W ρ (Lim.const I a) = S.map (ρ a)) ∧ ∀ W W' ρ ρ' (f : W ⟶ W') (φ : Λ →+* Λ), (∀ a, ρ a ≫ f = f ≫ ρ' (φ a)) →
        ∀ x, σ W ρ x ≫ S.map f = S.map f ≫ σ W' ρ' (Lim.map I φ x) := by
  choose E o T using fun e => h.exists_scale (c := (Fintype.card (I e) : ℝ)⁻¹) (by positivity)
  replace T e := (T e).some
  let G e : LenFunctor K D (E e) 1 := (LenFunctor.ofRank (K := K) (c := Fintype.card (I e)) (power (I e) D) (by simp)).comp (T e) (by simp)
  let S := LenFunctor.toFamily (hyperfilter ℕ) G tendsto_const_nhds
  let τ (W : D) (ρ : Λ →+* End W) : Mats Λ I →+* End (S.obj W) :=
    .mk' ⟨⟨fun x => BddFamily.homMk fun e => (T e).map (block ρ (x e)),
      BddFamily.hom_ext fun e => (congrArg (T e).map (block_one ρ)).trans ((T e).map_id _)⟩,
      fun x y => BddFamily.hom_ext fun e => (congrArg (T e).map (block_mul ρ (x e) (y e))).trans ((T e).map_comp ..)⟩
      fun x y => BddFamily.hom_ext fun e => (congrArg (T e).map (block_add ρ (x e) (y e))).trans (T e).toFunctor.map_add
  let q (W : D) : End (S.obj W) →+* End ((NullSerreQuotient.Q _).obj (S.obj W)) := .mk' ((NullSerreQuotient.Q _).mapEnd _) fun _ _ => (NullSerreQuotient.Q _).map_add
  refine ⟨LenCat.ultra (hyperfilter ℕ) E, LenFunctor.ulim _ G tendsto_const_nhds, fun W ρ => Lim.lift ((q W).comp (τ W ρ)) fun x t => ?_,
    .ultra _ o, fun W ρ a => congrArg (NullSerreQuotient.Q _).map (BddFamily.hom_ext fun e => congrArg (T e).map (block_diagonal ρ a)),
    fun W W' ρ ρ' f φ n x => ?_⟩
  · refine Ultra.map_eq_zero_iff.2 (.mono_left (tendsto_order.2 ⟨fun a l => .of_forall fun _ => l.trans_le (rank_nonneg _), fun ε l => ?_⟩)
      Nat.hyperfilter_le_atTop)
    obtain ⟨δ, l, m⟩ := exists_pos_mul_lt l (len W)
    refine (t δ l).mono fun e r => lt_of_le_of_lt ?_ m
    change rank ((T e).map (block ρ (x e))) ≤ _
    rw [rank_map (T e).toFunctor, inv_mul_le_iff₀ (by positivity)]
    linarith [r ρ]
  · obtain ⟨x, rfl⟩ := Lim.mk_surjective I x
    have c e : block ρ (x e) ≫ (power (I e) D).map f = (power (I e) D).map f ≫ block ρ' ((x e).map φ) := by ext; simpa using n _
    exact ((NullSerreQuotient.Q _).map_comp ..).symm.trans <| .trans (congrArg (NullSerreQuotient.Q _).map <| BddFamily.hom_ext fun e =>
      ((T e).map_comp ..).symm.trans ((congrArg (T e).map (c e)).trans ((T e).map_comp ..))) ((NullSerreQuotient.Q _).map_comp ..)

attribute [irreducible] RankLE

end RamanujanBound.Symbols
