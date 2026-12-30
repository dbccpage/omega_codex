import Gln.GaussianModel.SteinbergForms.Crossing.Gauge.Defs
import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.Defs
import Gln.GaussianModel.SteinbergForms.Lifting.Functionals.Main

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms Lifting ValuedField
open SteinbergRankThree (Bop)

variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {K : Fin 2 → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {Y : ∀ i, Fibre n (K i)}

abbrev Far {A : Nets (Fin 2) n} (P : A.Parts) (q : ℕ) [NeZero q] :=
  Nets.Functional (fun _ : Unit => P) (fun p => if p () then beta n q else 0) (Scheme.Cut.bound n q)

structure Annulus.Rich (𝒜 : Annulus Y) : Prop where
  unit {S : Set Site} {D : Divisor n} : S.Countable → D ∈ Finsupp.supported ℝ ℝ {l | ∃ k i, Wall.coord k i = l} → Divisor.deg D = 0 →
    ∃ u ∈ 𝒜.sec D, ∃ v ∈ 𝒜.sec (-D), v * u = 1 ∧ ∀ i, ↑(𝒜.res i u) ∈ (Y i).sec S D

def Annulus.Cuts (𝒜 : Annulus Y) (Z : ∀ i, (Y i).Pt → Bool) (q : ℕ) [NeZero q] : Prop := ∀ (f : Set 𝒜.B) (S : Set Site), f.Countable → S.Countable → (∀ i, (Y i).sites ⊆ S) →
  ∃ (A : Nets (Fin 2) n) (P : A.Parts) (F : Far P q) (φ : A.B →+* 𝒜.B) (G : ∀ i, Gauge.Action (Y i) (Z i) S A P), F.IsLong ∧ (∀ i s, (G i).φ s = 𝒜.res i (φ s)) ∧
    (∃ δ > 0, φ P.ϖ = 𝒜.pw δ) ∧ ∀ a, ∀ s ∈ A.sec a, φ s ∈ 𝒜.sec (.hodge n a) ∧ ∀ k ∈ f, Commute k (φ s)

def Annulus.Ranges (𝒜 : Annulus Y) (V : ∀ i, (Y i).Pt → (K i).Sub Unit) (ε : ℝ) : Prop := ∃ w ≥ 0,
  (∀ i, ∃ c ∈ (Y i).forms (.std n w), Off (Y i).sites c ∧ ((Y i).gauss.mean fun y => dist (Bop.val (c y)).range (V i y)) ≤ ε) ∧
    ∀ᶠ θ : ℕ in .atTop, ∃ a ∈ 𝒜.sec (.std n w), ∀ i, ((Y i).gauss.mean fun y => ValuedField.len ((𝒜.res i a y).lattice ⊓ ball 0) (lat (V i y) ⊔ ball θ) +
      ValuedField.len (lat (V i y)) ((𝒜.res i a y).lattice ⊓ ball 0 ⊔ ball θ)) ≤ ε * θ

def Annulus.Meets (𝒜 : Annulus Y) (A : ∀ i, (Y i).Pt → (K i).Sub Unit) (ε : ℝ) : Prop := (∀ i, HasLim (A i)) ∧ ∃ k > 0, ∀ η > 0, ∀ S : Set Site, S.Countable →
  ∃ m ∈ 𝒜.sec 0, ∃ (w : Fin k → 𝒜.sec 0) (V : ∀ _, _), 𝒜.Ranges V η ∧ ∀ i, ∃ P : FilledFibreForms.Packing (K i) (Fin k) S, (∀ j, 𝒜.res i (w j) =ᶠ[(Y i).large] fun _ => P.w j) ∧
    ((Y i).gauss.mean fun y => dist ((Bop.val (𝒜.res i m y)).preimage (V i y)) ((Bop.val P.q).preimage (A i y))) ≤ ε / k

end SteinbergForms.Filling
