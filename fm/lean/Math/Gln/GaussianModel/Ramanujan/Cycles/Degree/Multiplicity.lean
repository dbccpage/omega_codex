import Gln.GaussianModel.Ramanujan.Cycles.DimensionFiltration
import Gln.GaussianModel.Ramanujan.Variety.Points.Devissage
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.TensorProduct.Quotient

noncomputable section
namespace RamanujanBound.Variety
open Function CategoryTheory Test

namespace Point
variable {k : Type} [CommRing k] {X : Variety k} (x : X.Point) {N P Q : Type} [AddCommGroup N] [Module X.A N] [AddCommGroup P] [Module X.A P]
  [AddCommGroup Q] [Module X.A Q] {S : Set X.Point} {V W : X.Mod}

variable (N) in
def mult : ℕ := (Module.length x.Ring (x.Stalk N)).toNat

theorem length_quot (I : Ideal X.A) :
    Module.length x.Ring (x.Stalk (X.A ⧸ I)) = Module.length x.Ring (x.Ring ⧸ I.map (algebraMap X.A x.Ring)) :=
  (LocalizedModule.equivTensorProduct _ _ ≪≫ₗ (Algebra.TensorProduct.quotIdealMapEquivTensorQuot x.Ring I).symm.toLinearEquiv).length_eq

theorem length_sheaf : Module.length x.Ring (x.Stalk (X.A ⧸ x.ideal)) = 1 := by
  rw [length_quot, Localization.AtPrime.map_eq_maximalIdeal, Module.length_eq_one_iff, isSimpleModule_iff_isCoatom]
  exact (IsLocalRing.maximalIdeal.isMaximal _).out

@[simp] theorem mult_sheaf : x.mult (X.A ⧸ x.ideal) = 1 := congrArg ENat.toNat x.length_sheaf

theorem length_of_exact {f : N →ₗ[X.A] P} {g : P →ₗ[X.A] Q} (i : Injective f) (e : Exact f g) (s : Surjective g) :
    Module.length x.Ring (x.Stalk P) = Module.length x.Ring (x.Stalk N) + Module.length x.Ring (x.Stalk Q) :=
  Module.length_eq_add_of_exact _ _ (InjOn.of_injective (S := {x}) i x rfl) (SurjOn.of_surjective (S := {x}) s x rfl)
    (ExactOn.of_exact (S := {x}) e x rfl)

variable {x}

theorem length_eq_zero : Module.length x.Ring (x.Stalk N) = 0 ↔ x ∉ X.supp N := Module.length_eq_zero_iff.trans notMem_supp_iff_stalk.symm
theorem mult_of_notMem (h : x ∉ X.supp N) : x.mult N = 0 := congrArg ENat.toNat (length_eq_zero.2 h)

theorem mult_of_isoOn {f : N →ₗ[X.A] P} (h : X.IsoOn S f) (hx : x ∈ S) : x.mult N = x.mult P :=
  congrArg ENat.toNat (LinearEquiv.ofBijective _ (h x hx)).length_eq

theorem mult_congr (e : N ≃ₗ[X.A] P) : x.mult N = x.mult P := mult_of_isoOn (.of_bijective (S := {x}) (f := e.1) e.bijective) rfl

variable [IsNoetherianRing X.A]

theorem length_ne_top (c : X.Coherent V) (h : ∀ y ∈ X.supp V, ¬ y < x) : Module.length x.Ring (x.Stalk V) ≠ ⊤ := by
  obtain ⟨R, _, fg, n⟩ := c.exists_homog
  have : Module.Finite X.A R := .of_fg fg
  rw [x.length_of_exact R.subtype_injective (LinearMap.exact_subtype_mkQ R) R.mkQ_surjective,
    (length_eq_zero (N := V ⧸ R)).2 (by simp [n.supp_eq]), add_zero]
  refine (V.sub R).devissage (P := fun V => Module.length x.Ring (x.Stalk V) ≠ ⊤) (fun N _ n => ?_) (fun y hy g => ?_)
    fun K N Q _ _ _ f g i s e a b => ?_
  · rw [length_eq_zero.2 (by simp [n.supp_eq])]; simp
  · change Module.length x.Ring (x.Stalk (X.A ⧸ y.ideal)) ≠ ⊤
    obtain rfl | n := eq_or_ne y x
    · simp [length_sheaf]
    · rw [length_eq_zero.2 (by rw [supp_quot_ring]; exact fun l => h y (supp_sub R hy) (lt_of_le_of_ne l n))]; simp
  · rw [x.length_of_exact i e s]; exact WithTop.add_ne_top.2 ⟨a, b⟩

theorem mult_pos (c : X.Coherent V) (h : ∀ y ∈ X.supp V, ¬ y < x) (hx : x ∈ X.supp V) : 0 < x.mult V :=
  Nat.pos_of_ne_zero (by simp [mult, length_ne_top c h, length_eq_zero, hx])

theorem isAdditive_mult (h : ∀ y ∈ S, ¬ y < x) : IsAdditive S fun V : X.Mod => (x.mult V : ℤ) where
  null n := by simp [mult_of_notMem, n.supp_eq]
  exact f g o i e s := by
    have n := length_ne_top o.coherent fun y hy => h y (o.supp hy)
    rw [x.length_of_exact i e s] at n
    rw [mult, x.length_of_exact i e s, ENat.toNat_add (WithTop.add_ne_top.1 n).1 (WithTop.add_ne_top.1 n).2]; rfl

end Point

namespace Covering
variable {k : Type} [Field k] {X : Variety k} [X.Projective] {Γ M : Type} [Group Γ] [AddCommGroup M] [Module ℂ M] {C : X.Covering Γ}
  {ρ : Representation ℂ Γ M} {c : X.Point → M} {V : X.Mod} {j : ℕ} {x : X.Point}

theorem of_sub_sum (o : V.IsCoherentSupportedIn (C.dom ρ c)) (s : Finset X.Point) (hs : ∀ x ∈ s, x.dim = j) (d : ∀ x ∈ X.supp V, x ∉ s → x.dim < j) :
    C.of ρ c V - ∑ x ∈ s, x.mult V • C.gen ρ x (c x) ∈ C.below ρ j := by
  have top (x) (hx : x ∈ s) (y) (hy : y ∈ X.supp V) : ¬ y < x := fun l => by have := Point.dim_lt l; grind
  have A : IsAdditive (X.supp V) fun V : X.Mod => C.of ρ c V - ∑ x ∈ s, x.mult V • C.gen ρ x (c x) :=
    ((C.isAdditive_of ρ c).mono o.supp).sub <| .sum fun x hx => by simpa using (Point.isAdditive_mult (top x hx)).map (zmultiplesHom _ (C.gen ρ x (c x)))
  refine A.mem o.self (C.below ρ j).toAddSubgroup fun y hy g => ?_
  have z (x) (hx : x ∈ s) (n : x ≠ y) : x.mult (X.A ⧸ y.ideal) • C.gen ρ x (c x) = 0 := by
    rw [Point.mult_of_notMem (by rw [supp_quot_ring]; exact fun l => top x hx y hy (lt_of_le_of_ne l n.symm)), zero_smul]
  change _ - ∑ x ∈ s, x.mult (X.A ⧸ y.ideal) • _ ∈ C.below ρ j
  rw [← twist_of (y.over.on_dom (o.supp hy)), of_sheaf (o.supp hy)]
  by_cases m : y ∈ s
  · rw [Finset.sum_eq_single_of_mem y m z, Point.mult_sheaf, one_smul, ← hs y m]
    exact twist_gen_sub g y _
  · rw [Finset.sum_eq_zero fun x hx => z x hx (by grind), sub_zero]
    exact twist_mem_below g (gen_mem_below (d y hy m) _)

theorem of_sub_finsum (o : V.IsCoherentSupportedIn (C.dom ρ c)) (d : ∀ x ∈ X.supp V, x.dim ≤ j) :
    C.of ρ c V - ∑ᶠ (x : X.Point) (_ : x.dim = j), x.mult V • C.gen ρ x (c x) ∈ C.below ρ j := by
  have F := finite_top_dim o.coherent.isClosed_supp d
  rw [finsum_cond_eq_sum_of_cond_iff (t := F.toFinset) _ fun {x} n => by
    simpa using fun _ => by_contra fun h => n (by rw [Point.mult_of_notMem h, zero_smul])]
  exact of_sub_sum o _ (by simp) fun x hx n => (d x hx).lt_of_ne (by simpa [hx] using n)

theorem of_sub_gen (o : V.IsCoherentSupportedIn (C.dom ρ c)) (s : X.supp V ⊆ .Ici x) : C.of ρ c V - x.mult V • C.gen ρ x (c x) ∈ C.below ρ x.dim := by
  simpa using of_sub_sum (j := x.dim) o {x} (by simp) fun y hy n => Point.dim_lt (lt_of_le_of_ne (s hy) (Ne.symm (by simpa using n)))

end Covering
end RamanujanBound.Variety
