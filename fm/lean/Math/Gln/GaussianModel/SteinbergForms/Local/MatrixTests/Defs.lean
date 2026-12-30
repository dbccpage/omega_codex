import Gln.GaussianModel.SteinbergForms.Local.Tube
import Gln.GaussianModel.SteinbergForms.Theta.Defs
import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.Pencil
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Ultrapower

noncomputable section

namespace SteinbergForms.Local

open GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Half Filter Matrix Topology
open Fintype (card)

abbrev Rest {β : Type} (κ : β → Type) (b : β) := ∀ c : {c // c ≠ b}, κ c

def onFactor {σ : Scale} {A β : Type} [Zero A] {ρ : σ → Type} (κ : β → σ → Type) (b : β) (a : ∀ i, Matrix (ρ i) (κ b i) A) (i : σ) :
    Matrix (ρ i × Rest (κ · i) b) (∀ b, κ b i) A :=
  open Classical in .of fun u v => if u.2 = fun c : {c // c ≠ b} => v c.1 then a i u.1 (v b) else 0

abbrev tensor {σ : Scale} {A β J : Type} [Zero A] {κ : β → σ → Type} {ρ : β → J → σ → Type} (a : ∀ b j i, Matrix (ρ b j i) (κ b i) A) (j : β × J) :=
  onFactor κ j.1 (a j.1 j.2)

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] {I J S : Type} {κ κ' μ : σ → Type} {ρ ρ' : J → σ → Type}
  [∀ i, Fintype (κ i)] [∀ i, Fintype (κ' i)]

def ApproxAnnihilates {m n : Type} [Fintype n] (a : Matrix m n Cl) (r : ℝ) (v : n → Cl) : Prop := ∀ u, ‖(a *ᵥ v) u‖ ≤ r

def opSol [Finite J] (s : J → Bop K) (Y : J → K.Sub Unit) (θ : ℝ) : K.Mod Unit := Lin.Sub.inter fun j => (s j).val.submodulePreimage (sub (Y j) ⊔ ball θ)

def opLength [Finite J] (s : J → Bop K) (Y : J → K.Sub Unit) (θ : ℝ) : ℝ := len (ball 0) (opSol s Y θ)

open Classical in
@[irreducible] def square (a : ∀ i, Matrix (μ i) (κ i) Cl) : ∀ i, Matrix (κ i) (κ i) Cl :=
  if h : ∃ s : ∀ i, Matrix (κ i) (κ i) Cl, IsInt s ∧ ∀ i v r, 0 ≤ r → (ApproxAnnihilates (s i) r v ↔ ApproxAnnihilates (a i) r v) then h.choose else 0

variable [AdicField σ K]

structure Fits (R : Chart κ) (Y : J → K.Sub Unit) : Prop where
  one [∀ i, DecidableEq (κ i)] : ordOp K R (fun _ => 1) = 1
  off (j) : On (↑R.sites)ᶜ (Y j)

@[irreducible] def length [Finite J] (a : ∀ j i, Matrix (ρ j i) (κ i) Cl) (Y : J → K.Sub Unit) (θ : ℝ) : ℝ :=
  ⨆ R : {R : Chart κ // Fits R Y}, opLength (fun j => ordOp K R.1 (square (a j))) Y θ

def test [Finite J] (a : ∀ j i, Matrix (ρ j i) (κ i) Cl) (Y : J → K.Sub Unit) (θ : ℝ) : ℝ := length a Y θ / θ

variable (K) in
@[simps] def configIn (R : Chart κ) (a : ∀ j i, Matrix (ρ j i) (κ i) Cl) : Theta.Config K J :=
  ⟨R.sites, R.sites.countable_toSet, fun j => (ordOp K R (square (a j))).val.ker, fun _ => Class.HasMap.preimage (P := On _) (on_ordOp (K := K) R _) (Class.bot _)⟩

variable (κ) in
theorem exists_fits [h : HasChart κ] [Countable J] (Y : J → K.Sub Unit) {T : Set Site} (c : T.Countable) : ∃ R : Chart κ, Fits R Y ∧ Disjoint T R.sites := by
  classical
  obtain ⟨S, s, o⟩ := exists_on_family Y
  obtain ⟨R, d, e⟩ := exists_chart_one (K := K) h.poly h.nonempty (s.union c)
  exact ⟨R, ⟨fun {_} => ordOp_eq_one.2 (by convert e), fun j => On.mono (o j) (Set.disjoint_union_left.1 d).1.subset_compl_right⟩,
    (Set.disjoint_union_left.1 d).2⟩

variable (K) in
def config [HasChart κ] (a : ∀ j i, Matrix (ρ j i) (κ i) Cl) : Theta.Config K J :=
  configIn K (exists_fits κ (fun _ : Unit => (⊥ : K.Sub Unit)) Set.countable_empty).choose a

def Cong (θ D ε : ℝ) (a : ∀ j i, Matrix (ρ j i) (κ i) Cl) (a' : ∀ j i, Matrix (ρ' j i) (κ' i) Cl) : Prop :=
  ∃ (δ δ' : Type) (_ : Fintype δ) (_ : Fintype δ') (_ : Nonempty δ) (_ : Nonempty δ') (μ : σ → Type) (_ : ∀ i, Fintype (μ i))
    (T : ∀ i, Matrix (δ × κ i) (μ i) Cl) (T' : ∀ i, Matrix (δ' × κ' i) (μ i) Cl), IsInt T ∧ IsInt T' ∧
    ∀ᶠ i in σ.𝒰, (∀ v, ‖T i *ᵥ v‖ = ‖v‖) ∧ (∀ v, ‖T' i *ᵥ v‖ = ‖v‖) ∧
      (1 - ε) * card (δ × κ i) ≤ card (μ i) ∧ (1 - ε) * card (δ' × κ' i) ≤ card (μ i) ∧ ∀ j v, ‖v‖ ≤ 1 →
        (∀ d, ApproxAnnihilates (a j i) (small (θ + D) i) fun k => (T i *ᵥ v) (d, k)) → ∀ d, ApproxAnnihilates (a' j i) (small θ i) fun k => (T' i *ᵥ v) (d, k)

def SlowAt (a : S → ∀ i, Matrix (μ i) (κ i) Cl) (l : Filter S) (θ : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ U ∈ l, ∀ᶠ i in σ.𝒰, ∀ y ∈ U, ∀ y' ∈ U, ∃ E : Finset (μ i), E.card ≤ ε * card (κ i) ∧
    ∀ t ≤ θ, ∀ v, ‖v‖ ≤ 1 → ApproxAnnihilates (a y' i) (small t i) v → ∀ u ∉ E, ‖(a y i *ᵥ v) u‖ ≤ small (t - ε) i

variable {𝒱 : Ultrafilter I} {κ : I → σ → Type} {ρ : I → J → σ → Type} [∀ m i, Fintype (κ m i)]

variable (𝒱) in
def limTest [Finite J] (a : ∀ m j i, Matrix (ρ m j i) (κ m i) Cl) (Y : I → J → K.Sub Unit) : ℝ :=
  ⨆ θ : Set.Ioi (0 : ℝ), limUnder (𝒱 : Filter I) fun m => test (a m) (Y m) θ

def IsLimit (V : ValuedPow 𝒱 1 K) (a : ∀ m j i, Matrix (ρ m j i) (κ m i) Cl) (C : Theta.Config V.K J) : Prop :=
  ∀ ⦃α : Type⦄ [Finite α] (p : α → J) (Y : I → α → K.Sub Unit) [∀ x, HasLim (K := fun _ => K) (Y · x)],
    ((C.comap p).count fun x => V.lim (Y · x)) = 1 - limTest 𝒱 (fun m x => a m (p x)) Y

end SteinbergForms.Local
