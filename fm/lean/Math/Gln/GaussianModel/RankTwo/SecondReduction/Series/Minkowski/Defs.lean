import Gln.GaussianModel.MaassForms.RichFields.ExactIsomorphism
import Gln.GaussianModel.MaassForms.RichFields.AmbientField
import Gln.GaussianModel.MaassForms.RichFields.Hall.BidiagonalBlock
import Gln.GaussianModel.Foundations.Slopes.SubquotientSlopes

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub

variable {L Ω : Lin} [World L] [Tensor Ω] {ι κ : Type} [Finite ι] [Finite κ] {S : Set Site}

structure Envelope (V : L.Div) (R : L.Sub (κ ⊕ ι)) (C : L.Sub κ) (U : L.Sub ι) : Prop extends GraphIso R ⊥ C ⊥ U where
  bdl : Bdl R
  pole : deg (Sum.elim (fun _ => 0) fun _ => V) R = -ht C
  ht_eq : ht R = ht U

class Minkowski (V : L.Div) : Prop where
  exists_envelope {ι κ : Type} [Finite ι] [Finite κ] {U : L.Sub ι} {C : L.Sub κ} {x : ℝ} :
    Bdl U → 0 ≤ x → SlopesGe 0 ⊥ U (-(x * ddeg V)) → Neutral C → rk C = rk U → ∃ R, Envelope (x • V) R C U

variable (L Ω) in
structure Residue extends Galois.Point L Ω where
  map_neutral {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : L.Sub ι} : Neutral X → toFun (X.map f) = (toFun X).map f

instance : CoeFun (Residue L Ω) fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → Ω.Sub ι := ⟨fun φ => @Lax.toFun _ _ φ.toLax⟩

variable (L S) in
structure Exchange where
  σ : Equiv.Perm Site
  A : L.Sub (Unit ⊕ Unit)
  new : Set Site
  countable : (S ∪ new).Countable
  disjoint : Disjoint S new
  neutral : Neutral A
  packing : IsPacking A
  on_sites : On (S ∪ new) A
  fix : ∀ s ∉ S ∪ new, σ s = s
  maps : ∀ s ∈ S, σ s ∈ new

def Exchange.Exact (e : Exchange L S) (x : Residue L Ω) (J : Ω.Sub ι) : Prop := turn (x e.A) (perm e.σ J) ≤ J

structure General (e : Exchange L S) (Q : Set Site) (ε : ℝ) (N G : L.Sub κ) : Prop where
  neutral : Neutral G
  le : G ≤ N
  countable : Q.Countable
  disjoint : Disjoint (S ∪ e.new) Q
  on_base : On S N
  on_sites : On (S ∪ Q) G
  hall {Ω : Lin} [Tensor Ω] [Complete Ω] (x : Residue L Ω) {ι : Type} [Finite ι] {X : Ω.Sub ι} {J : Ω.Sub (ι × κ)} :
    On (S ∪ e.new ∪ Q)ᶜ X → On (e.new ∪ Q)ᶜ J → e.Exact x J → ∃ X' ≤ X, (∀ U, On U X → On (S ∪ U) J → On U X') ∧
      (∀ F : SubField Ω, (∀ ⦃μ : Type⦄ [Finite μ] ⦃Y : L.Sub μ⦄, Neutral Y → F (x Y)) → F X → F J → F X') ∧
        rk G * (rk X - rk X') + exc (X'.tens (x N)) J ≤ exc (X.tens (x G)) J + ε * rk X

variable (L) in
class HasGeneral : Prop where
  exists_exchange {S R : Set Site} {α : Type} [Countable α] {ι : α → Type} [∀ a, Finite (ι a)] (J : ∀ a, L.Sub (ι a)) :
    S.Countable → R.Countable → ∃ e : Exchange L S, Disjoint R e.new ∧ ∀ a, turn e.A (perm e.σ (J a)) = J a
  exists_general {S R : Set Site} (e : Exchange L S) {κ : Type} [Finite κ] {N : L.Sub κ} {r ε : ℝ} : R.Countable → Neutral N → On S N →
    turn e.A (perm e.σ N) = N → 0 ≤ r → r ≤ rk N → 0 < ε → ∃ Q G, Disjoint R Q ∧ rk G = r ∧ General e Q ε N G

end RankTwoForms.Integers
