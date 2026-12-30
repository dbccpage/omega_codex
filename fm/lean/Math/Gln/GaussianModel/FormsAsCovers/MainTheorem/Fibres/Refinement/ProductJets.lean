import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.ProductAlgebra

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open Grand.Limit Filter TensorProduct FormsAsCovers.Tests.Filtration
open Series (single)

variable {P P' A A' A₂ 𝔽 : Type} [Divisors P] [Divisors P'] [Ring A] [Ring A'] [Ring A₂] [Ring 𝔽] {d d' : ℕ} {F : Tests.Filtration (convex P) d A}
  {F' : Tests.Filtration (convex P') d' A'}

theorem exists_alg (H : (convex P).Convex) (f : A →+ A₂) (one : f 1 = 1) (zero : f F.X = 0)
    (mul : ∀ ⦃D D' s t⦄, s ∈ F.sec D → t ∈ F.sec D' → f (s * t) = f s * f t) : ∃ φ : F.Alg H →+* A₂, ∀ ⦃g : Deg H⦄ ⦃s⦄, s ∈ F.sec g → φ (F.of g s) = f s := by
  choose v m e using fun (g : Deg H) (x : F.deg H g) => exists_of x.2
  have key {g : Deg H} {s} (x : F.deg H g) (k : s ∈ F.sec g) (eq : F.of g s = x) : f (v g x) = f s := by
    obtain ⟨r, a, b⟩ := exists_X (sub_mem (m g x) k) (add_eq_right.1 ((of_add (sub_mem (m g x) k) k).symm.trans (by rw [sub_add_cancel, e, eq])))
    rw [← sub_eq_zero, ← map_sub, b, Subring.smul_def, smul_eq_mul, mul F.mem a, zero, zero_mul]
  refine ⟨(DirectSum.toSemiring (A := (F.deg H ·)) (fun g => .mk' (fun x => f (v g x)) fun x y => ?_) ?_ fun {g h} x y => ?_).comp
    (DirectSum.decomposeRingEquiv (F.deg H)).toRingHom, fun g s k => ?_⟩
  · rw [key (x + y) (add_mem (m g x) (m g y)) (by rw [of_add (m g x) (m g y), e, e]; rfl), map_add]
  · exact (key _ (F.one le_rfl) of_one).trans one
  · exact (key _ (F.mul (m g x) (m h y)) (by rw [of_mul (m g x) (m h y) rfl, e, e]; rfl)).trans (mul (m g x) (m h y))
  rw [RingHom.comp_apply, show (DirectSum.decomposeRingEquiv (F.deg H)).toRingHom (F.of g s) = _ from DirectSum.decompose_of_mem _ (of_mem g s), DirectSum.toSemiring_of]
  exact key _ k rfl

variable [Algebra ℚ A] [Algebra ℚ A'] [Algebra ℚ 𝔽]

variable (F A' 𝔽) in
structure Jets where
  near : (P → ℝ) → AddSubgroup 𝔽
  mul {D D' : P → ℝ} {s t : 𝔽} : s ∈ near D → t ∈ near D' → s * t ∈ near (D + D')
  left : A →+* 𝔽
  mem {D : P → ℝ} {s : A} : s ∈ F.sec D → left s ∈ near D
  ring : Set A'
  right : A' →+ 𝔽
  map_one : right 1 = 1
  map_mul {s t : A'} : s ∈ ring → t ∈ ring → right (s * t) = right s * right t
  comm (s : A) {t : A'} : t ∈ ring → Commute (left s) (right t)

namespace Jets
variable (J : Jets A' 𝔽 F)

variable (F') in
def Matches (D : P → ℝ) (D' : P' → ℝ) : Prop := ∀ ⦃s⦄, s ∈ F'.sec D' → s ∈ J.ring ∧ J.right s ∈ J.near D

def gens : Set 𝔽 := .range J.left ∪ J.right '' J.ring

def centre : Submonoid 𝔽 := .centralizer J.gens ⊓ .centralizer J.gens.centralizer ⊓ ⟨⟨J.near 0, fun a b => by simpa using J.mul a b⟩, by simpa using J.mem (F.one le_rfl)⟩

instance : CommMonoid J.centre := { mul_comm a b := Subtype.ext (b.2.1.2 _ a.2.1.1) }

def Scalars : Type := Additive J.centreˣ

instance : AddCommGroup J.Scalars := inferInstanceAs (AddCommGroup (Additive _))

def val : AddChar J.Scalars 𝔽 := ⟨fun x : Additive J.centreˣ => x.toMul.1.1, rfl, fun _ _ => rfl⟩

theorem val_comm (l : J.Scalars) {x} (m : x ∈ J.gens) : Commute x (J.val l) := (Additive.toMul l).1.2.1.1 x m

theorem exists_scalar {u u'} (x : (Subring.center A)ˣ) (y : (Subring.center A')ˣ) (a : x.1.1 ∈ F.sec (-u) ∧ x⁻¹.1.1 ∈ F.sec u) (b : y.1.1 ∈ F'.sec (-u') ∧ y⁻¹.1.1 ∈ F'.sec u')
    (m : J.Matches F' u u') (m' : J.Matches F' (-u) (-u')) : ∃ l, J.val l * J.right y.1.1 = J.left x.1.1 := by
  have key {D} {x : Subring.center A} {y : Subring.center A'} (a : x.1 ∈ F.sec (-D)) (b : y.1 ∈ J.ring ∧ J.right y ∈ J.near D) : J.left x * J.right y ∈ J.centre := by
    refine ⟨⟨?_, fun _ c => (Commute.mul_left (c _ (.inl ⟨_, rfl⟩)) (c _ (.inr ⟨_, b.1, rfl⟩))).symm⟩, by simpa using! J.mul (J.mem a) b.2⟩
    rintro _ (⟨s, rfl⟩ | ⟨t, k, rfl⟩)
    exacts [Commute.mul_right (.map (Subring.mem_center_iff.1 x.2 s) J.left) (J.comm s b.1),
      (J.comm _ k).symm.mul_right (by rw [commute_iff_eq, ← J.map_mul k b.1, ← J.map_mul b.1 k, Subring.mem_center_iff.1 y.2])]
  have cancel (x : A) : J.left x * J.right y⁻¹.1.1 * J.right y.1.1 = J.left x := by
    rw [mul_assoc, ← J.map_mul (m b.2).1 (m' b.1).1, ← Subring.coe_mul, y.inv_mul, Subring.coe_one, J.map_one, mul_one]
  refine ⟨Additive.ofMul (Units.mkOfMulEqOne (⟨_, key a.1 (m b.2)⟩ : J.centre) ⟨_, key ((neg_neg u).symm ▸ a.2) (m' b.1)⟩ (Subtype.ext ?_)), cancel _⟩
  rw [Submonoid.coe_mul]; dsimp only
  rw [J.comm _ (m' b.1).1, ← mul_assoc, cancel, ← J.left.map_mul, ← Subring.coe_mul, x.mul_inv]; exact J.left.map_one

variable (X : Product F F') (m : ∀ q ρ i k, J.Matches F' (square (X.u q) ρ i k) (square (X.v q) ρ i k))
include m

theorem exists_hom (H : (convex P).Convex) : ∃ (e : Terms A A' J.Scalars →+ 𝔽) (φ : (X.all J.Scalars).Alg H →+* ℕ → 𝔽),
    (∀ k a b, e (single k (a ⊗ₜ b)) = J.left a * J.right b * J.val k.2) ∧ (∀ ⦃q D ρ s⦄, s ∈ X.level q D ρ → e s ∈ J.near (D + square (X.u q) (ρ + ρ) 0 0)) ∧
      ∀ ⦃g : Deg H⦄ ⦃s⦄, s ∈ (X.all J.Scalars).sec g → φ ((X.all _).of g s) = (e <| s ·) := by
  obtain ⟨e, h⟩ := Series.exists_lift fun k : ℤ × J.Scalars => (AddMonoidHom.mulRight (J.val k.2)).comp
    (lift ((LinearMap.mul ℚ 𝔽).compl₁₂ J.left.toAddMonoidHom.toRatLinearMap J.right.toRatLinearMap)).toAddMonoidHom
  replace h (k a b) : e (single k (a ⊗ₜ b)) = J.left a * J.right b * J.val k.2 := h ..
  have unit (k) : e (single (k, 0) (1 ⊗ₜ 1)) = 1 := by simp [h, J.map_one]
  have one : e 1 = 1 := (congrArg e Series.single_one.symm).trans (unit 0)
  refine ⟨e, (exists_alg (F := X.all J.Scalars) H (e.compLeft ℕ) (funext fun _ => one)
    (funext fun _ => (e.map_sub ..).trans (sub_eq_zero.2 (one.trans (unit 1).symm))) fun D D' s t a b => ?mul).imp fun _ k => ⟨h, fun q D ρ s k => ?mem, k⟩⟩
  case mem =>
    refine Product.level_le (N := .comap e (J.near _)) (fun k i a x b y => ?_) k
    rw [AddSubgroup.mem_comap, h, ← neg_add_cancel i]
    convert J.mul (J.mul (J.mem x) (m _ _ _ _ y).2) (Additive.toMul k.2).1.2.2 using 2
    exacts [by unfold square; module, rfl]
  obtain ⟨ρ, a, b⟩ := (Eventually.and a b).exists
  funext q
  refine Product.level_le (N := (e.comp (.mulRight (t q))).eqLocus (.comp (.mulRight (e (t q))) e)) (fun k i a _ c y => ?_) (a q)
  refine Product.level_le (N := (e.comp (.mulLeft (single k (a ⊗ₜ c)))).eqLocus (.comp (.mulLeft (e (single k (a ⊗ₜ c)))) e)) (fun k' i' a' _ c' y' => ?_) (b q)
  replace y := (m _ _ _ _ y).1; replace y' := (m _ _ _ _ y').1
  change e (single k _ * single k' _) = e _ * e _
  rw [Series.single_mul, Algebra.TensorProduct.tmul_mul_tmul, h, h, h, J.left.map_mul, J.map_mul y y', Prod.snd_add, J.val.map_add_eq_mul, (J.comm a' y).mul_mul_mul_comm,
    ((J.val_comm k.2 (.inl ⟨a', rfl⟩)).mul_left (J.val_comm _ (.inr ⟨c', y', rfl⟩))).mul_mul_mul_comm]

end Jets
end FormsAsCovers.Summit.Fibres.Finer
