import Gln.GaussianModel.RankTwo.SecondReduction.Series.Defs
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Main
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Submodules

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField Square

variable {ι : Type} [Finite ι]

def Integers.ModOver {K : Lin} [Tensor K] [ValuedField K] (P : SubField K) : Class (Data.lin K) where
  Mem {ι} _ Y := ∃ (κ : Type) (_ : Finite κ) (R : K.Sub (κ ⊕ ι)), P R ∧ (sub R).relImage (ball 0) = Y
  top := ⟨Unit, inferInstance, ⊤, P.top, top_unique fun _ _ => mem_relImage.2 ⟨0, zero_mem _, by simp [Lin.Sub.Rel]⟩⟩
  inf := by
    rintro ι _ _ _ ⟨κ, _, R, r, rfl⟩ ⟨μ, _, S, s, rfl⟩
    refine ⟨κ ⊕ μ, inferInstance, (relOfMat (.pair 1 1)).relSymm.relComp (R.relProd S), P.relComp (P.relSymm P.relOfMat) (P.relProd r s), ?_⟩
    rw [← ball_prod]; simp only [Hom.map_relComp, Hom.map_relProd, relImage_relComp, relImage_relProd]; ext; simp
  map := by
    rintro ι _ _ _ f _ ⟨κ, _, R, r, rfl⟩
    exact ⟨κ, ‹_›, (relOfMat f).relComp R, P.relComp P.relOfMat r, by simp⟩
  comap := by
    rintro ι _ _ _ f _ ⟨κ, _, R, r, rfl⟩
    exact ⟨κ, ‹_›, (relOfMat f).relSymm.relComp R, P.relComp (P.relSymm P.relOfMat) r, by simp⟩

namespace Integers.HugePrime
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] {W : AllFields τ L}
  (Φ : HugePrime Q W)

@[irreducible] def pow : ValuedPow (hyperfilter ℕ) 1 Φ.K := (exists_valuedPow (hyperfilter ℕ) Φ.K one_pos).choose

abbrev Star : Lin := Φ.pow.K

abbrev diag : SitedFieldEmbedding Φ.K Φ.Star := Φ.pow.diag one_pos

def Exact (R : Posn → Φ.Star.Mod ι) : Prop := ∃ S A, S.Countable ∧ Φ.BoundedSeq S A ∧ ∀ u : Posn, |u.1| ≤ 1 → Φ.pow.limMod (A · u) = R u

def consts : SubField Φ.Star :=
  sInf {P | ∀ (ι : Type) [Finite ι] (C : ℕ → L.Sub ι), (∀ n, Neutral (C n)) → P (Φ.pow.lim fun n => Φ.old (C n))}

structure IsBounded (X : Φ.Star.Sub ι) : Prop where
  old : Maass.old Φ.consts X
  near {u : Posn} (θ : ℝ) : |u.1| ≤ 1 → ∀ ε > 0, ∃ R, Φ.Exact R ∧ (∀ v : Posn, |v.1| ≤ 1 → ModOver (Maass.old Φ.consts) (R v)) ∧
    len (R u) (sub X ⊔ ball θ) + len (lat X) (R u ⊔ ball θ) ≤ ε

def bounded : SubField Φ.Star := sInf {P | ∀ (ι : Type) [Finite ι] (X : Φ.Star.Sub ι), Φ.IsBounded X → P X}

theorem IsBounded.bounded {Φ : HugePrime Q W} {X : Φ.Star.Sub ι} (h : Φ.IsBounded X) : Φ.bounded X :=
  SubField.sInf_apply.2 fun _ m => m ι X h

end Integers.HugePrime
end RankTwoForms
