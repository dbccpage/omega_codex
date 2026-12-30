import Gln.GaussianModel.SteinbergForms.Crossing.Diagonal.RegularFrames
import Gln.GaussianModel.SteinbergForms.Crossing.Diagonal.Defs
import Gln.GaussianModel.SteinbergForms.Crossing.Sections.Paths

noncomputable section
namespace SteinbergForms.Crossing.Diagonal
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Finset Filter Topology Filling ValuedField Function
open SteinbergRankThree (Bop)
open Filling.Divisor (std deg hodge)
open Sections (Mapping Acting)
open Lifting (Scheme Nets)
open Lifting.Nets (window)

variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] [HasRationals K] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {G : DimGroup} {S : Bool → Set Site} {q : Bool → ℕ}
  [∀ c, NeZero (q c)] {Z : Bool → Y.Pt → Bool}
set_option linter.unusedSectionVars false

structure ScaledJetEmbedding (A : ∀ c, Acting (S c) (q c) Y (Z c)) where
  k : ℕ
  [pos : NeZero k]
  H : Bool → Filling.Divisor n
  E (c : Bool) : End Y (H c)
  sub (c : Bool) : (E c).home ∪ (E c).spare ⊆ S c
  apart : Disjoint ((E true).sites ∪ (S true)ᶜ) ((E false).sites ∪ (S false)ᶜ)

namespace ScaledJetEmbedding
attribute [instance] pos
variable {A : ∀ c, Acting (S c) (q c) Y (Z c)} (B : ScaledJetEmbedding A) (μ : Mapping G Y) (c : Bool)

abbrev factor := ((A c).scheme.scale B.k).nets
abbrev cut := (A c).cut.scale B.k
abbrev action := (B.E c).action (A c).gauge (B.sub c)

abbrev sites : Set Site := ⋃ c, (B.E c).home ∪ (B.E c).spare ∪ (S c)ᶜ

theorem disjoint : Disjoint ((B.E c).sites ∪ (S c)ᶜ) ((B.E !c).sites ∪ (S !c)ᶜ) := by cases c; exacts [B.apart.symm, B.apart]

theorem on_action (s) : (On ((B.E c).sites ∪ (S c)ᶜ)).HasMap (B.action c s) := On.mono (End.on_action ..) (Set.union_subset_union_left _ le_sup_left)

theorem exists_ring : ∃ ρ : (Nets.pi B.factor).B →+* SideOperator K, ∀ c s, ρ (Nets.pi.single B.factor c s) = B.action c s := by
  let r := Bop.val.comp (HasRationals.out (K := K)).choose
  let _ := r.toAlgebra' fun x u => by
    rw [← x.num_div_den, div_eq_mul_inv, map_mul, map_intCast]
    exact (Int.cast_commute ..).mul_left (Commute.units_inv_left (u := .map r.toMonoidHom (.mk0 x.den (by simp))) (by simpa using Nat.cast_commute x.den u))
  let f (c) := (B.action c).toRatAlgHom.comp ((A c).scheme.scaleNetsHom B.k)
  exact ⟨Nets.pi.lift f fun c d h s t => (Bool.eq_not_of_ne h.symm).symm.subst (motive := fun d => ∀ t, Commute _ (f d t))
    (fun _ => SteinbergRankThree.commute_of_indep (On.indep (B.on_action c _) (B.on_action _ _) (B.disjoint c))) t, fun _ _ => Nets.pi.lift_single ..⟩

def ρ : (Nets.pi B.factor).B →+* SideOperator K := B.exists_ring.choose

theorem ρ_single (s) : B.ρ (Nets.pi.single B.factor c s) = B.action c s := B.exists_ring.choose_spec c s

abbrev div (D : Filling.Divisor n) (d : Bool × Fin 2 → ℕ) := D + hodge n (B.k • curry d c)

def whole (D D' : Filling.Divisor n) (C : K.Sub Unit) (d : Bool × Fin 2 → ℕ) : K.Sub Unit := (B.E c).R (B.div c D d) ⊓ (C ⊓ (B.E !c).R (B.div (!c) D' d))

def null (D D' : Filling.Divisor n) (C Γ : K.Sub Unit) (T T' : Frame K G μ.P) (α α' : Cell G) (d : Bool × Fin 2 → ℕ) : K.Sub Unit := letI w := B.whole c D D' C d
  w ⊓ (B.E c).packedFrameDiagonal μ.φ.pt (B.div c D d) T α ⊔ (w ⊓ Γ ⊔ w ⊓ (B.E !c).packedFrameDiagonal μ.φ.pt (B.div (!c) D' d) T' α')

protected abbrev Holds := Holds (K := K) (Scheme.number B.cut) B.ρ

def Bears (V : ℕ) (D : Filling.Divisor n) (v : ℝ) : Prop := letI F := B.div c D fun _ => V + n; deg F ≤ deg (B.H c) ∧ Thick μ F (B.H c) v

end ScaledJetEmbedding

open MatrixGroups in
structure Turns (μ : Mapping G Y) (Z : Y.Pt → Bool) (g : G) (u : μ.Γ × SL(n, ℚ_[SteinbergRankThree.Datum.ℓ])) : Prop where
  pt : ∀ᶠ y in Y.gauss.mean.ae, μ.φ.pt (μ.T.move u y) = g⁻¹ • μ.φ.pt y
  height (k i) : Y.gauss.height (.single (u.2 • .coord k i) 1) = 0
  graded : Y.gauss.Graded fun k i => u.2 • .coord k i
  length {D a} (i s t) : a ∈ Y.forms D → letI f y := if Z y = i then lenIn s t (a y) else 0; Y.gauss.mean (fun y => f (μ.T.move u y)) = Y.gauss.mean f

end SteinbergForms.Crossing.Diagonal
