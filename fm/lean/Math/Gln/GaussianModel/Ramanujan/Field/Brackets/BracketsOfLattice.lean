import Gln.GaussianModel.Ramanujan.Field.Brackets.Cokernels
import Gln.GaussianModel.Ramanujan.Field.Brackets.LinearAlgebraOfObject
import Gln.GaussianModel.Ramanujan.Field.ScalarExtension
import Gln.GaussianModel.Ramanujan.Field.Spaces.Functor

noncomputable section
namespace RamanujanBound.Brackets
open CategoryTheory Limits
open GaussianFoundations.Laurent (OpField)

attribute [local instance] Abelian.hasFiniteBiproducts

variable {Λ K R : Type} [CommRing Λ] [Field K] [Algebra Λ K] [OpField R] {𝓛 : Type} [SmallCategory 𝓛] [Preadditive 𝓛] [Linear Λ 𝓛] {ν : 𝓛 → ℝ}
  {S : Set (ShortComplex 𝓛)} {D : LenCat K} {r : ℕ} {B : (Fin r → 𝓛) ⥤ D} {X : 𝓛}

theorem nonempty_slots (h : IsBracket Λ K ν S B 1) (ρ : R →+* End B) (pos : 0 < ν X ^ r) :
    Nonempty (Slots R (fun (x : End X) (c : K) => ∃ a : Λ, x = a • 𝟙 X ∧ c = algebraMap Λ K a) (fun x p => ∃ y, Pair K ν S x y (p * ν X)) r) := by
  let E (_ : Fin r) := X
  have l : len (B.obj E) = ν X ^ r := by simp [h.len_obj, E]
  obtain ⟨N, _, φ, rk⟩ := exists_lin_of_object (l ▸ pos)
  let M : (Fin r → End X) →* End (B.obj E) := ⟨⟨fun x => B.map (X := E) (Y := E) x, B.map_id E⟩, fun x y => B.map_comp (X := E) (Y := E) (Z := E) y x⟩
  have off {i j : Fin r} (n : j ≠ i) (x y : End X) : (Pi.mulSingle i x : Fin r → End X) j = (Pi.mulSingle i y : Fin r → End X) j := by simp [n]
  have at' (i : Fin r) (x : End X) : (Pi.mulSingle i x : Fin r → End X) i = x := by simp
  let a (i : Fin r) : End X →+* End (B.obj E) := .mk' (M.comp (.mulSingle (fun _ => End X) i)) fun x y =>
    h.map_add _ _ _ i ((at' i _).trans (congrArg₂ (· + ·) (at' i x) (at' i y)).symm) (fun _ n => off n ..) fun _ n => off n ..
  refine ⟨N, φ.comp ((appRingHom B E).comp ρ), φ.comp (algebraMap K _), fun i => φ.comp (a i), fun _ _ => (Algebra.commute_algebraMap_right ..).map φ,
    fun y i x => Commute.map (x := appRingHom B E (ρ y)) (y := a i x) (NatTrans.naturality (ρ y) _) φ, fun _ _ _ => (Algebra.commute_algebraMap_left ..).map φ,
    fun x y n => ((Pi.mulSingle_commute (f := fun _ => End X) n x y).map M).map φ, ?_, fun {x p} t => ?_⟩
  · rintro i _ _ ⟨c, rfl, rfl⟩
    exact congrArg φ ((h.map_smul (𝟙 E) _ i c (at' i _) fun j n => (Pi.mulSingle_eq_of_ne (M := fun _ => End X) n _).symm).trans (congrArg _ (B.map_id E)))
  have := h.rank_le (E := E) (x := x) (fun i => (t i).choose_spec.fst) (cokernel.π (biproduct.desc fun i => a i (x i))) fun i f e o => by
    obtain rfl : f = (Pi.mulSingle i (x i) : Fin r → End X) := (Function.eq_update_iff (β := fun _ => End X)).2 ⟨e, o⟩
    exact (biproduct.ι_desc_assoc (fun i => (a i (x i) : B.obj E ⟶ B.obj E)) i _).symm.trans (by rw [cokernel.condition, comp_zero])
  simp only [rank_of_epi, len_cokernel, l, ← one_sub_mul, Finset.prod_mul_distrib, Fin.prod_const, one_mul] at this
  refine (congrArg (1 - ·) (rk fun i => a i (x i))).trans_le ?_
  rwa [l, one_sub_div pos.ne', div_le_iff₀ pos]

end RamanujanBound.Brackets
