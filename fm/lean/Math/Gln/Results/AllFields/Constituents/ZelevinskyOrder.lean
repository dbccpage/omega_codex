import Gln.Results.AllFields.NonSemisimple.Steps
import Gln.Results.AllFields.Constituents.ZelevinskyOrderRealExponents
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas

set_option autoImplicit false

namespace SectionsAndComplements.Close.Gs
open SymmetricPowerDeduction.Loc (sup parameterDim)
open Ranks
variable {x : WeilDeligneTheory.Pt}

theorem Ranks.sup_eq_cut (φ : WeilDeligneTheory.Par x) : sup φ = cut 0 φ :=
  Multiset.bind_congr fun a _ => Multiset.map_congr rfl fun j _ => Prod.ext rfl (by
    show a.2 + ((((a.1.2 + 1 : ℕ) : ℝ) - 1) / 2 - j) = a.2 + (a.1.2 : ℝ) / 2 - j
    push_cast; ring)

theorem Ranks.dimP_le {φ φ' : WeilDeligneTheory.Par x} (h : φ ≤ φ') : parameterDim φ ≤ parameterDim φ' ∧ (parameterDim φ = parameterDim φ' → φ = φ') := by
  obtain ⟨t, rfl⟩ := Multiset.le_iff_exists_add.1 h
  have e : parameterDim (φ + t) = parameterDim φ + parameterDim t := by simp only [parameterDim, Multiset.map_add, Multiset.sum_add]
  refine ⟨by omega, fun d => ?_⟩
  rw [Multiset.eq_zero_of_forall_notMem (s := t) fun a m => ?_, add_zero]
  have := Multiset.sum_eq_zero_iff.1 (show parameterDim t = 0 by omega) _ (Multiset.mem_map_of_mem _ m)
  have := ((LocalCoefficients.wlf.laws x).len_pos a.1).trans ((LocalCoefficients.wlf.laws x).len_le a.1)
  omega

theorem st_order : St_order := fun x φ φ' =>
  have pr (c d : LocalHarmonicAnalysis.BernsteinZelevinskyTheory.Sg x) : LocalHarmonicAnalysis.BernsteinZelevinskyTheory.SegmentPrecedes c d ↔ Prc c d := LocalHarmonicAnalysis.BernsteinZelevinskyTheory.segmentPrecedes_iff_exponents (a := c.1.1) (b := d.1.1) (j := c.1.2) (k := d.1.2) (s := c.2) (t := d.2)
  have inj (h : ∀ j, cut j φ = cut j φ') : φ = φ' := cut_inj (β := WeilDeligneTheory.BoundedIrreducibleWeilCharacter x.k x.P) h
  ⟨inj, fun ⟨e, le⟩ => ⟨Relation.ReflTransGen.mono (r := Stp (β := WeilDeligneTheory.BoundedIrreducibleWeilCharacter x.k x.P))
      (fun _ _ ⟨c, d, u, t, p, unl, s, h, h'⟩ => ⟨c, d, u, t, (pr c d).2 p, fun a m b k q => unl a m b k ((pr a b).1 q),
        (sup_eq_cut (x := x) u).trans (s.trans (sup_eq_cut (x := x) (LocalHarmonicAnalysis.BernsteinZelevinskyTheory.ml [c, d])).symm), h, h'⟩) _ _
      (chain (β := WeilDeligneTheory.BoundedIrreducibleWeilCharacter x.k x.P) ((sup_eq_cut φ).symm.trans (e.trans (sup_eq_cut φ'))) le),
    fun j => (dimP_le (le j)).1, fun h => inj fun j => (dimP_le (le j)).2 (h j)⟩⟩

end SectionsAndComplements.Close.Gs
