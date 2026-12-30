import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.FlatStages
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.EulerCharacteristic

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U]

def Member.IsWeaklyRegularMember (m : Member c U Unit) : Prop :=
  ∀ (ι : Type) [Finite ι], ∃ χ, m.vars.Roch (m.bot.pow ι) (m.top.pow ι) χ ∧ ∀ x v, χ (m.probe x) (m.probe v) = Nat.card ι * m.χ x v

structure Stage.Cover.IsWeaklyRegularCover {W : Stage c U} (E : W.Cover) (S : Set Site) (q : Form U) : Prop extends E.Small q where
  fair (m) : (E.member m).IsWeaklyRegularMember
  on (m) : (E.member m).IsChainOnSites S
  centre (x) : W.sum (fun j => (W j).size * ((W j).form x - E.chern j x) ^ 2) ≤ q x ^ 2
  low (m) : ∃ r : Form U, ∀ x v, -(r x * r v) ≤ (E.member m).χ x v

structure Stages.IsWeaklyFlat (W : Stages c U I) (𝒰 : Ultrafilter I) : Prop where
  size : Tendsto (fun n => (W n).size) 𝒰 (𝓝 1)
  cover (q : Form U) : q.PosDef → ∀ᶠ n in 𝒰, ∃ E : (W n).Cover, E.IsWeaklyRegularCover W.sites q

omit [FiniteDimensional ℝ U] in
theorem Member.Regular.weaklyRegular_of_regular {m : Member c U Unit} (h : m.Regular) : m.IsWeaklyRegularMember := fun ι _ =>
  ⟨_, (h.regular.pow (ι := ι)).1.roch, fun x v => by rw [h.regular.pow.2, h.χ_eq]; rfl⟩

theorem Member.Regular.low {m : Member c U Unit} (h : m.Regular) : ∃ q : Form U, ∀ x v, -(q x * q v) ≤ m.χ x v :=
  (h.regular.exists_low m.probe).imp fun _ l x v => (l x v).trans (h.χ_eq x v).ge

theorem Stage.Cover.Good.weaklyRegularCover_of_good {W : Stage c U} {E : W.Cover} {S q} (h : E.Good S q) : E.IsWeaklyRegularCover S q :=
  ⟨h.1, fun m => (h.regular m).weaklyRegular_of_regular, h.on, h.centre, fun m => (h.regular m).low⟩

theorem Stages.IsFlat.isWeaklyFlat_of_isFlat {W : Stages c U I} {𝒰 B} (h : W.IsFlat 𝒰 B) : W.IsWeaklyFlat 𝒰 := ⟨h.size, fun q p => (h.cover q p).mono fun _ => .imp fun _ h => h.1.weaklyRegularCover_of_good⟩

end GaussianFoundations.Points.Construction.Flat
