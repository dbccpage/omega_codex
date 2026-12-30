import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Cover.Main
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Functions.Restriction
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.CountableParts
import Mathlib.Order.Filter.Cocardinal

noncomputable section
namespace RankTwoForms.Points.Far
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Topology RankTwoForms.Integers.Orbits
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} [Sheaves L] [Places L] (F : Far W) [F.Principal]

def germMod (c : F.I → ℤ) : Germ (F.𝒰 : Filter F.I) ℤ := ↑fun i => c i % (F.q i : ℕ)

abbrev general : Filter (F.I → ℤ) := cocountable.comap F.germMod

variable {F}

theorem exists_of_general {p : (F.I → ℤ) → Prop} (h : ∀ᶠ c in F.general, p c) :
    ∃ b : ℕ → F.I → ℤ, ∀ c, (∀ n, ∀ᶠ i in F.𝒰, ¬c i ≡ b n i [ZMOD (F.q i : ℕ)]) → p c := by
  obtain ⟨f, l⟩ := Set.countable_iff_exists_subset_range.1 (mem_cocountable.1 (eventually_comap.1 h))
  refine ⟨fun n => Function.invFun F.germMod (f n), fun c k => by_contra fun x => ?_⟩
  obtain ⟨n, e⟩ := @l (F.germMod c) fun h => x (h c rfl)
  exact F.𝒰.eventually_not.1 (k n) (Germ.coe_eq.1 ((Function.invFun_eq ⟨c, e.symm⟩).trans e).symm)

variable [Countable F.I] {J : Type}

abbrev Chart.values (P : F.Chart) (A : F.Pt → F.K.Sub Unit) (g : G) (α : Qbar) : F.K.Res.Sub Unit := ValuedField.red (A (F.dir g (P.origin α)))

structure Polys.Ground (P : F.Polys) (A : J → F.Pt → F.K.Sub Unit) (k : SubField F.K.Res) : Prop where
  system (j) : ∃ B, P.System (A j) B
  finite (j) : ∃ S : Set Site, S.Finite ∧ ∀ z, On S (A j z)
  part : IsPart k
  rich : k.Rich
  steps : (Cover.lineOf P.line).Within k
  old (j z) : Maass.old k (ValuedField.red (A j z))

def Polys.Witnessed (P : F.Polys) (A : J → F.Pt → F.K.Sub Unit) (k : SubField F.K.Res) : Prop := ∀ (c u) (N : SubField F.K.Res), k ≤ N →
  (∀ j m g, N ((Chart.mk P c u).jets (A j) m g)) → (∀ j g, ∀ α ≠ 0, N (Chart.values ⟨P, c, u⟩ (A j) g α)) →
    (Chart.cover ⟨P, c, u⟩ (Chart.agrees _) (Chart.origins ⟨P, c, u⟩)).Moves N

structure Chart.Leaves (P : F.Chart) (A : J → F.Pt → F.K.Sub Unit) (E : SubField F.K.Res) where
  field : SubField F.K.Res
  galois : IsGaloisExt E field
  part : IsPart E → IsPart field
  steps : (Cover.lineOf P.line).Within field
  jets (j m g) : field (P.jets (A j) m g)
  values (j g) : ∀ α ≠ 0, field (P.values (A j) g α)
  moves : (P.cover P.agrees P.origins).Moves field

namespace Chart.Leaves
variable {P : F.Chart} {A : J → F.Pt → F.K.Sub Unit} {E : SubField F.K.Res} (N : P.Leaves A E)

abbrev whole : Leaf (Cover.lineOf P.line) := (P.standard P.agrees P.origins).leaf N.moves

theorem within : N.whole.Within N.field := Cover.Standard.within _ _ N.moves N.steps

abbrev leaf : Leaf N.steps.line := N.within.leaf

structure Has (X : F.Pt → F.K.Sub Unit) : Prop where
  jets (m g) : N.field (P.jets X m g)
  values (g) : ∀ α ≠ 0, N.field (P.values X g α)

theorem has (j : J) : N.Has (A j) := ⟨N.jets j, N.values j⟩

namespace Has
variable {N} {X : F.Pt → F.K.Sub Unit} (x : N.Has X) {B : Bounds} {S : Set Site} (h : P.System X B) (c : S.Countable) (d : Disjoint P.low.sites S) (o : ∀ z, On S (X z))

include x in
theorem fn_mem (g z) : N.field (Cover.along (P.values X) g z) := by
  unfold Cover.along Cover.fnOf; split; exacts [Class.bot _, x.values _ _ ‹_›]

include x in
theorem jets_mem (g m θ) : N.field (Cover.jetOf (fun m θ => P.jets X m (g * slide θ)) m θ) := Class.left _ (x.jets ..)

def marked : Leaf.Marked N.leaf := N.within.marked ((isSurface h c d o).marked _ _) x.fn_mem x.jets_mem

@[simp] theorem sites_marked : (x.marked h c d o).sites = S := rfl
@[simp] theorem r_marked : (x.marked h c d o).r = rank X := rfl
theorem incl_fn (g z) : N.field.incl ((x.marked h c d o).fn g z) = Cover.along (P.values X) g z := N.field.incl_toLin (x.fn_mem g z)

theorem incl_jets (g m θ) : N.field.incl ((x.marked h c d o).jets g m θ) = Cover.jetOf (fun m θ => P.jets X m (g * slide θ)) m θ :=
  N.field.incl_toLin (x.jets_mem g m θ)

theorem nearly {g n v M} (k : N.whole.Nearly (Cover.along (P.values X) g) n v M) : N.leaf.Nearly ((x.marked h c d o).fn g) n v M :=
  N.within.nearly (by simpa only [incl_fn] using k)

end Has
end Chart.Leaves

class _root_.RankTwoForms.Integers.HasLeaves : Prop where
  out {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} [Sheaves L] [Places L] {F : Far W} [F.Principal] [Countable F.I] {P : F.Polys} {J : Type} [Countable J]
    {A : J → F.Pt → F.K.Sub Unit} {k : SubField F.K.Res} : P.Ground A k → P.Witnessed A k → ∀ᶠ c in F.general, ∀ (u) (E : SubField F.K.Res), k ≤ E →
      (∀ j m g, E ((Chart.mk P c u).jets (A j) m g)) → Nonempty (Chart.Leaves ⟨P, c, u⟩ A E)

end RankTwoForms.Points.Far
