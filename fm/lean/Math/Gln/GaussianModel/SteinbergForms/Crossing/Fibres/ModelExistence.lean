import Gln.GaussianModel.SteinbergForms.Crossing.Fibres.Main
import Gln.GaussianModel.SteinbergForms.Crossing.Choices

noncomputable section
namespace SteinbergForms.Crossing
open GaussianFoundations GaussianFoundations.Galois Maass Filter Set
variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large]

section
variable {E E' Fn : Lin} [Tensor E] [Complete E] [IsRich E] [Tensor E'] [Complete E'] [IsRich E'] [Tensor Fn] [Complete Fn] [IsRich Fn] {𝔰 : Scope C E} {Φ : Type} [Group Φ]
  [TopologicalSpace Φ] {𝓕 : Functions 𝔾c Φ E' Fn} {𝓜₀ : Model 𝔰} [𝓜₀.S.Smooth] {𝓜 : 𝓕.Framed} {e : 𝔾c → ℝ} {B : Descent.Basis 𝓜₀ e} (X : Canonical.Base 𝓜₀ 𝓜 B.toTower)

abbrev _root_.SteinbergForms.Canonical.Base.spread : Spread B 𝓜 := ⟨X.L, X.ext, X.u, X.late⟩

theorem _root_.SteinbergForms.Canonical.Base.exists_lifts {s : 𝔰.Sym} (one : s.1.1.1 = 1) : ∃ φ, X.spread.Lifts φ s := by
  obtain ⟨φ, rfl⟩ := X.onto s
  exact ⟨φ, rfl, X.u_base one⟩

end

theorem Setup.exists_base {φ} (s : Setup C φ) : ∃ (Fn : Lin) (_ : Tensor Fn) (_ : Complete Fn) (_ : IsRich Fn) (𝓕 : Functions 𝔾c s.𝔰.Sym s.cut.field.lin Fn) (𝓜 : 𝓕.Framed)
    (X : Canonical.Base s.𝓜 𝓜 s.B.toTower) (U : Set Site), (∀ g : s.𝔰.Sym, g.1.1.1 = 1 → X.spread.Lifts g g) ∧ U.Countable ∧
    ∀ᶠ size in atTop, ∀ a, X.spread.Bundle (s.B.y a) size (s.cut.term a) U := by
  obtain ⟨_, dense⟩ := s.modelCompatible.generating_dense s.generates
  obtain ⟨Fn, _, _, _, 𝓕, 𝓜, X, l, u⟩ := Canonical.exists_base dense s.hasSpecialPoints s.cut.toPart s.cut.le
  choose U c o using fun a i => exists_on (s.cut.term a i)
  refine ⟨Fn, _, _, ‹_›, 𝓕, 𝓜, X, _, fun g one => (X.exists_lifts one).elim fun h k => by
    obtain rfl : h = g := congr(($l).proj h).symm.trans k.1
    exact k, countable_iUnion fun a => (s.B.y a).frame.countable.union (countable_iUnion (c a)), eventually_all.2 fun a => ?_⟩
  obtain ⟨v, b⟩ := s.cut.isBundle a
  filter_upwards [eventually_ge_atTop v, eventually_ge_atTop s.B.size] with size h k
  exact ⟨(s.B.isBundle a).mono k, by simpa only [l] using b.mono h, by simpa only [u] using s.cut.ultralimitTerm a, subset_iUnion_of_subset a subset_union_left,
    fun i => On.mono (o a i) (subset_iUnion_of_subset a (subset_union_of_subset_right (subset_iUnion _ i) _))⟩

end SteinbergForms.Crossing
