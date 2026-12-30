import Gln.GaussianModel.Ramanujan.Cycles.BundleProducts
import Gln.GaussianModel.Ramanujan.Variety.Smooth.VectorBundle
import Gln.GaussianModel.Ramanujan.Variety.Smooth.Bundles.Rank

noncomputable section
namespace RamanujanBound.Chern
open Function CategoryTheory Variety Variety.Test
variable {k : Type} [Field k] {X : Variety k} {E E' E'' V : X.Mod}

variable (X) in
abbrev plain : X.Covering Unit := .trivial X Unit ⊥

variable (X) in
abbrev KGroup := (plain X).Test (1 : Representation ℂ Unit ℂ)

def test (V : X.Mod) : KGroup X := (plain X).of 1 (fun _ => 1) V

@[simp] theorem dom_plain (z : ℂ) : (plain X).dom (1 : Representation ℂ Unit ℂ) (fun _ => z) = .univ := by ext; simp [Covering.dom]

theorem on_univ (V : X.Mod) [Module.Finite X.A V] : V.IsCoherentSupportedIn .univ := .of_finite (Set.subset_univ _)

theorem on_plain (h : X.Coherent V) (z : ℂ) : V.IsCoherentSupportedIn ((plain X).dom (1 : Representation ℂ Unit ℂ) fun _ => z) := ⟨h, by simp⟩

theorem coherent (h : X.Bundle E) : X.Coherent E := have := h.finite; (on_univ E).coherent

theorem flatOn (h : X.Bundle E) {S : Set X.Point} : X.FlatOn S E := fun x _ => h.flat x trivial

variable (X) in
abbrev Bundles := {E : X.Mod // X.Bundle E}

variable [X.Projective]

theorem additive : IsAdditive .univ (test (X := X)) := dom_plain (X := X) 1 ▸ (plain X).isAdditive_of 1 _

theorem times_test (h : X.Bundle E) (hV : X.Coherent V) : times E (test V) = test (V.tensor E) := times_of (coherent h) (flatOn h) (on_plain hV 1)

open scoped IsMulCommutative in
theorem exists_act : ∃ φ : MvPolynomial (Bundles X) ℂ →ₐ[ℂ] Module.End ℂ (KGroup X), ∀ E, φ (.X E) = times E.1 := by
  let S := Algebra.adjoin ℂ (.range fun E : Bundles X => (times E.1 : Module.End ℂ (KGroup X)))
  have : IsMulCommutative S := Algebra.isMulCommutative_adjoin ℂ <| by
    rintro _ ⟨E, rfl⟩ _ ⟨F, rfl⟩ -
    exact LinearMap.ext fun t => times_comm (coherent F.2) (flatOn F.2) (coherent E.2) (flatOn E.2) t
  exact ⟨S.val.comp (MvPolynomial.aeval fun E => ⟨_, Algebra.subset_adjoin ⟨E, rfl⟩⟩), by simp⟩

def act : MvPolynomial (Bundles X) ℂ →ₐ[ℂ] Module.End ℂ (KGroup X) := exists_act.choose

@[simp] theorem act_X (E : Bundles X) : act (.X E) = times E.1 := exists_act.choose_spec E

theorem act_comm (a b : MvPolynomial (Bundles X) ℂ) (t : KGroup X) : act a (act b t) = act b (act a t) := by
  simp only [← Module.End.mul_apply, ← map_mul, mul_comm]

variable (X) in
def relations : Ideal (MvPolynomial (Bundles X) ℂ) where
  carrier := {a | act a (test X.O) = 0}
  zero_mem' := by simp
  add_mem' := by simp +contextual
  smul_mem' := by simp +contextual

variable (X) in
def BundleGrothendieckRing : Type 1 := MvPolynomial (Bundles X) ℂ ⧸ relations X

instance : CommRing (BundleGrothendieckRing X) := inferInstanceAs (CommRing (_ ⧸ relations X))
instance : Algebra ℂ (BundleGrothendieckRing X) := inferInstanceAs (Algebra ℂ (_ ⧸ relations X))

def mk : MvPolynomial (Bundles X) ℂ →ₐ[ℂ] BundleGrothendieckRing X := Ideal.Quotient.mkₐ ℂ _

theorem mk_surjective : Surjective (mk (X := X)) := Ideal.Quotient.mk_surjective

theorem mk_eq_zero {a : MvPolynomial (Bundles X) ℂ} : mk a = 0 ↔ act a (test X.O) = 0 := Ideal.Quotient.eq_zero_iff_mem

def toTest : BundleGrothendieckRing X →ₗ[ℂ] KGroup X :=
  ((relations X).restrictScalars ℂ).liftQ (LinearMap.applyₗ (test X.O) ∘ₗ act.toLinearMap) fun _ h => h

@[simp] theorem toTest_mk (a : MvPolynomial (Bundles X) ℂ) : toTest (mk a) = act a (test X.O) := rfl

theorem toTest_injective : Injective (toTest (X := X)) := (injective_iff_map_eq_zero _).2 (mk_surjective.forall.2 fun _ => mk_eq_zero.2)

@[simp] theorem toTest_one : toTest (1 : BundleGrothendieckRing X) = test X.O := by rw [← map_one mk, toTest_mk, map_one]; rfl

theorem toTest_mk_mul (a : MvPolynomial (Bundles X) ℂ) (b : BundleGrothendieckRing X) : toTest (mk a * b) = act a (toTest b) := by
  obtain ⟨b, rfl⟩ := mk_surjective b
  rw [← map_mul, toTest_mk, map_mul]; rfl

open Classical in
def cls (E : X.Mod) : BundleGrothendieckRing X := if h : X.Bundle E then mk (.X ⟨E, h⟩) else 0

@[simp] theorem mk_X (E : Bundles X) : mk (.X E) = cls E.1 := by rw [cls, dite_eq_left E.2]

theorem toTest_cls_mul (h : X.Bundle E) (b : BundleGrothendieckRing X) : toTest (cls E * b) = times E (toTest b) := by
  simpa using toTest_mk_mul (.X ⟨E, h⟩) b

theorem toTest_cls (h : X.Bundle E) : toTest (cls E) = test E := by
  rw [← mul_one (cls E), toTest_cls_mul h, toTest_one, times_test h (on_univ X.O).coherent]
  exact of_tensor_eq ((on_plain (on_univ X.O).coherent 1).tensor_right (coherent h)) (TensorProduct.lid X.A E) fun _ _ _ a _ b => E.smul_mem a b

@[simp] theorem cls_O : cls X.O = 1 := toTest_injective (by rw [toTest_cls bundle_of_flat, toTest_one])

theorem cls_tensor (h : X.Bundle E) (h' : X.Bundle E') : cls (E.tensor E') = cls E * cls E' := toTest_injective <| by
  rw [mul_comm, toTest_cls_mul h', toTest_cls h, toTest_cls (h.tensor h'), times_test h' (coherent h)]

theorem cls_null (h : X.Null E) : cls E = 0 := by
  by_cases b : X.Bundle E
  · exact toTest_injective (by rw [toTest_cls b, additive.null h, map_zero])
  · exact dite_eq_right b

theorem cls_isoOn (h : X.Bundle E) (h' : X.Bundle E') (f : E ⟶ E') (i : X.IsoOn .univ f.hom) : cls E = cls E' := toTest_injective <| by
  have := h.finite
  rw [toTest_cls h, toTest_cls h', additive.of_isoOn (on_univ E) f i]

theorem cls_iso (e : E ≅ E') : cls E = cls E' := by
  by_cases h : X.Bundle E
  · exact cls_isoOn h (h.of_equiv (Mod.equiv e)) e.hom (.of_bijective (Mod.equiv e).bijective)
  · rw [cls, cls, dite_eq_right h, dite_eq_right fun b => h (b.of_equiv (Mod.equiv e).symm)]

theorem cls_exact (h' : X.Bundle E') (h : X.Bundle E) (h'' : X.Bundle E'') (f : E' ⟶ E) (g : E ⟶ E'') (i : X.InjOn .univ f.hom)
    (e : X.ExactOn .univ f.hom g.hom) (s : X.SurjOn .univ g.hom) : cls E = cls E' + cls E'' := toTest_injective <| by
  have := h.finite
  rw [map_add, toTest_cls h, toTest_cls h', toTest_cls h'', additive.of_exactOn (on_univ E) f g i e s]

abbrev line (g : X.G) : BundleGrothendieckRing X := cls (X.O.twist g)

theorem toTest_line_mul (g : X.G) (a : BundleGrothendieckRing X) : toTest (line g * a) = twist g (toTest a) := by
  rw [toTest_cls_mul bundle_of_flat, times_twisted (on_univ X.O).coherent (flatOn bundle_of_flat), times_O, mul_one]

theorem cls_twist (h : X.Bundle E) (g : X.G) : cls (E.twist g) = cls E * line g := toTest_injective <| by
  rw [mul_comm, toTest_line_mul, toTest_cls h, toTest_cls (E := E.twist g) h]
  exact (twist_of (on_plain (coherent h) 1) g).symm

@[simp] theorem line_zero : line (0 : X.G) = 1 := (cls_iso X.O.twistZero).trans cls_O

theorem line_add (g h : X.G) : line (g + h) = line g * line h := (cls_iso (X.O.twistTwist g h _ rfl)).symm.trans (cls_twist bundle_of_flat h)

variable {B : Type*} [AddCommGroup B] [Module ℂ B]

theorem test_eq_symbol {x : X.Point} (h : V.Over x) : test V = (plain X).symbol 1 x V 1 := Covering.of_eq_symbol (by simp) h

theorem test_ext {φ ψ : KGroup X →ₗ[ℂ] B} (h : ∀ V : X.Mod, Module.Finite X.A V → φ (test V) = ψ (test V)) : φ = ψ := gen_ext fun x _ z => by
  rw [← mul_one z, ← smul_eq_mul, map_smul, Covering.gen, ← test_eq_symbol x.over, map_smul, map_smul, h _ x.over.finite]

def linear (l : X.Mod → B) : KGroup X →ₗ[ℂ] B := lift fun _ V z => z • l V

theorem linear_test {l : X.Mod → B} (null : ∀ V : X.Mod, Module.Finite X.A V → X.Null V → l V = 0)
    (ext : ∀ U V W : X.Mod, Module.Finite X.A V → Mod.IsExt U V W → l V = l U + l W) (V : X.Mod) [Module.Finite X.A V] : linear l (test V) = l V := by
  refine V.devissage (P := fun V => linear l (test V) = l V) (fun N _ n => by rw [additive.null n, null N ‹_› n, map_zero]) (fun x _ g => ?_)
    fun K N Q _ _ _ f g i s e a b => by rw [additive.exact f g (on_univ N) i e s, map_add, a, b, ext K N Q ‹_› ⟨f, g, i, e, s⟩]
  rw [test_eq_symbol (x.over.twist g), linear, lift_symbol' _ _ (by simp) (x.over.twist g), one_smul]
  · exact fun c => ⟨fun _ o n => by simp [null _ o.finite n], fun f g _ o i e s => by simp [ext _ _ _ o.finite ⟨f, g, i, e, s⟩],
      fun m le _ => by simp [m.2 _ le]⟩
  · exact fun _ _ _ _ => IsLinearMap.isLinearMap_smul' _

theorem linear_test' {l : X.Mod → B} (h : IsAdditive .univ l) (V : X.Mod) [Module.Finite X.A V] : linear l (test V) = l V :=
  linear_test (fun _ _ => h.null) (fun _ V _ _ => h.ext (on_univ V)) V

def integral : BundleGrothendieckRing X →ₗ[ℂ] ℂ := linear (fun V => (V.euler 0 : ℂ)) ∘ₗ toTest

variable {Y : Variety k}

def pullPoly (f : Map Y X) : MvPolynomial (Bundles X) ℂ →ₐ[ℂ] MvPolynomial (Bundles Y) ℂ := MvPolynomial.rename fun E => ⟨f.pull E.1, E.2.pull f⟩

omit [X.Projective] in
@[simp] theorem pullPoly_X (f : Map Y X) (E : Bundles X) : pullPoly f (.X E) = .X ⟨f.pull E.1, E.2.pull f⟩ := MvPolynomial.rename_X ..

def Kills (a : MvPolynomial (Bundles X) ℂ) (x : X.Point) : Prop := ∃ V : X.Mod, Module.Finite X.A V ∧ x ∈ X.supp V ∧ act a (test V) = 0

end RamanujanBound.Chern
