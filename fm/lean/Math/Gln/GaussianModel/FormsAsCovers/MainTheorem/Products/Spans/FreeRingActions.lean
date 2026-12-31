import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.OrdinaryConstructions.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.TwistedMaps

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Products.Spans
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Hall.Angles.Regular FormsAsCovers.Hall.Angles FormsAsCovers.GenericFibreTheory.Rational MvPolynomial
variable {r : ℕ}

abbrev Var (r : ℕ) := {a : ℚ // 0 < a} × Fin (r + 1)
abbrev Free (r : ℕ) (a : ℚ) := weightedHomogeneousSubmodule ℤ (fun v : Var r => v.1.1) a

structure TwistingLineBundle (r : ℕ) where
  a : ℚ

instance : Category.{0} (TwistingLineBundle r) where
  Hom a b := Free r (b.a - a.a)
  id a := ⟨1, (sub_self a.a).symm ▸ isWeightedHomogeneous_one ..⟩
  comp {a b c} x y := ⟨x.1 * y.1, sub_add_sub_cancel' b.a a.a c.a ▸ IsWeightedHomogeneous.mul x.2 y.2⟩
  id_comp _ := Subtype.ext (one_mul _)
  comp_id _ := Subtype.ext (mul_one _)
  assoc _ _ _ := Subtype.ext (mul_assoc ..)

instance : Preadditive (TwistingLineBundle r) where
  homGroup a b := inferInstanceAs (AddCommGroup (Free r (b.a - a.a)))
  add_comp _ _ _ _ _ _ := Subtype.ext (add_mul ..)
  comp_add _ _ _ _ _ _ := Subtype.ext (mul_add ..)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {𝔸 : Axes 𝒜 r}

structure Choice (d : Divisible 𝔸) where
  x : Var r → Subring.center B
  mem (v : Var r) : (x v).1 ∈ 𝒜 (d.deg v.1)
  no (a : {a : ℚ // 0 < a}) : 𝔸.NoZero (.range fun i => (x (a, i)).1)

theorem Choice.eval_mem {d : Divisible 𝔸} (c : Choice d) {a} (f : Free r a) : (aeval c.x f.1).1 ∈ 𝒜 (d.deg a) := aeval_mem d.deg c.mem f.2

variable (r) in
theorem exists_monomials (a δ : ℚ) : ∃ (k : ℕ) (x : Fin k → Free r a), 0 < a → 0 < δ →
    ∀ {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {𝔸 : Axes 𝒜 r} {d : Divisible 𝔸} (c : Choice d)
    (R : Type) [Ring R] [BigLength R] ⦃X Q⦄ (q : (𝔸.twist R (d.deg a)).obj X ⟶ Q), (∀ i, X.times (aeval c.x (x i).1) _ ≫ q = 0) →
      (∀ b ∈ Set.Icc (-δ) a, ∀ j ≥ (1 : ℤ), Perp (((𝔸.twist R (d.deg b)).obj X)⟦j⟧) Q) → q = 0 := by
  by_cases h : 0 < a ∧ 0 < δ; swap; exact ⟨0, 0, fun a b => (h ⟨a, b⟩).elim⟩
  obtain ⟨p, pos⟩ := h; revert a
  refine small_induction (ε := (δ / (r + 1) : ℚ)) (by positivity) (fun a p l => ?_) fun a p ⟨k, x, h⟩ => ?_
  · replace l := (le_div_iff₀ (by positivity)).1 (Rat.cast_le.1 l)
    refine ⟨_, fun i => ⟨.X (⟨a, p⟩, i), isWeightedHomogeneous_X ℤ (fun v : Var r => v.1.1) _⟩, fun _ _ => ?_⟩
    intro G B S _ _ _ _ _ 𝒜 _ 𝔸 d c R _ _ X Q q z far
    refine eq_zero_of_sections d.deg (fun i => c.mem (⟨a, p⟩, i)) (c.no _) q (by simpa only [aeval_X] using z) fun i lt => ?_
    have : (i : ℚ) ≤ r + 1 := mod_cast lt.le
    exact far _ ⟨by nlinarith, (neg_nonpos.2 (by positivity)).trans p.le⟩
  refine ⟨k * k, fun i => ⟨(x (finProdFinEquiv.symm i).1).1 * (x (finProdFinEquiv.symm i).2).1, (two_mul a).symm ▸ IsWeightedHomogeneous.mul (x _).2 (x _).2⟩, fun _ _ => ?_⟩
  intro G B S _ _ _ _ _ 𝒜 _ 𝔸 d c R _ _ X Q q z far
  have two : d.deg a + d.deg a = d.deg (2 * a) := by rw [two_mul, map_add]
  refine zero_of_epi_comp ((𝔸.twistAdd R _ _ _ two).hom.app X) (h p pos c R (X := (𝔸.twist R (d.deg a)).obj X) _
    (fun j => h p pos c R _ (fun i => ?_) fun b m => far b ⟨m.1, by linarith [m.2]⟩) fun b ⟨_, _⟩ j l =>
      (far (a + b) ⟨by linarith, by linarith⟩ j l).of_iso (Functor.mapIso _ ((𝔸.twistAdd R _ _ _ (map_add ..).symm).app X).symm) (.refl _))
  specialize z (finProdFinEquiv (i, j))
  simp only [Equiv.symm_apply_apply, map_mul] at z
  rwa [reassoc_of% 𝔸.toTwist_twist R _ X two, ← Category.assoc, times, 𝔸.toTwist_comp (R := R) (h := c.eval_mem (x i))]

instance : HasBinaryBiproducts (Mat_ (TwistingLineBundle r)) := hasBinaryBiproducts_of_finite_biproducts _

variable (r) in
abbrev freeRingMonomialData : Ordinary.Stock where
  𝒞 := Mat_ (TwistingLineBundle r)
  O a := (Mat_.embedding _).obj ⟨a⟩
  k a δ := (exists_monomials r (1 * a) δ).choose
  sec a δ i := (Mat_.embedding (TwistingLineBundle r)).map ⟨((exists_monomials r (1 * a) δ).choose_spec.choose i).1,
    (congrArg (_ ∈ Free r ·) ((one_mul a).trans (sub_zero a).symm)).mp ((exists_monomials r (1 * a) δ).choose_spec.choose i).2⟩

namespace Choice
variable {d : Divisible 𝔸} (c : Choice d) (R : Type) [Ring R] [BigLength R]

@[reducible] def functor : TwistingLineBundle r ⥤ GenericFibreTheory.Rational.Deg 𝒜 where
  obj a := ⟨d.deg (1 * a.a)⟩
  map {a b} f := ⟨aeval c.x f.1, show _ ∈ 𝒜 (d.deg (1 * b.a) - d.deg (1 * a.a)) by rw [one_mul, one_mul, ← map_sub]; exact c.eval_mem f⟩
  map_id _ := Subtype.ext (map_one _)
  map_comp _ _ := Subtype.ext (map_mul ..)

instance : c.functor.Additive := ⟨Subtype.ext (map_add ..)⟩
instance : c.functor.mapMat_.Additive := ⟨funext₂ fun _ _ => c.functor.map_add⟩

def action : Ordinary.Action (freeRingMonomialData r) (d.setting R one_pos) where
  Φ := c.functor.mapMat_ ⋙ onMod 𝔸 R
  additive := inferInstanceAs (c.functor.mapMat_ ⋙ onMod 𝔸 R).Additive
  iso a := onModIso 𝔸 R (c.functor.obj ⟨a⟩)
  zero A _ z := onMod_zero (c.functor.mapMat_.obj A) z
  nine x _ _ _ t := onMod_nine (c.functor.mapMat_.map x) t
  span a p δ pos X Q q z far := ObjectProperty.hom_ext _ <| (exists_monomials r (1 * a) δ).choose_spec.choose_spec (by simpa) pos c R q.hom
    (fun i => by
      have e := (Category.assoc ..).symm.trans (((onModIso_comm (c.functor.map ((freeRingMonomialData r).sec a δ i ⟨⟩ ⟨⟩)) X).symm =≫ q.hom).trans ((Category.assoc ..).trans (congrArg (·.hom) (z i))))
      replace e := zero_of_epi_comp ((isFin _).ι.map ((onModIso 𝔸 R _).hom.app X)) e
      have k := 𝔸.toTwist_comp (R := R) (E := X.obj) (x := 1) (a := d.deg (1 * 0)) (b := d.deg (1 * a))
        (y := aeval c.x ((exists_monomials r (1 * a) δ).choose_spec.choose i).1) (by simpa using SetLike.one_mem_graded 𝒜)
      rw [one_mul (M := Subring.center B)] at k
      exact (k.symm =≫ _).trans ((Category.assoc ..).trans ((_ ≫= e).trans comp_zero)))
    fun b m j l => one_mul b ▸ (FinPart.perp_iff.1 (far b (by simpa using m) j l)).of_iso (FinPart.shiftIso ..) (.refl _)

end Choice
end FormsAsCovers.Summit.Products.Spans
