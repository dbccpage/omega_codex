import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.UnipotentDimension
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.TowerCohomology
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.Defs
section

open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge

noncomputable section
namespace EichlerShimuraIwahori
namespace CrystallineBoxMonotone
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem mono {lo hi lo' hi' : ℤ} {k : Fld} {P : Ideal Zb} {σ : Rep n (Ol p)} (h1 : lo' ≤ lo)
    (h2 : hi ≤ hi') (h : AutomorphyLifting.X.IsCrystallineWeightsIn n lo hi k P σ) : AutomorphyLifting.X.IsCrystallineWeightsIn n lo' hi' k P σ :=
  ⟨h.1, h.2.imp fun _ hM => ⟨hM.1, fun j hj x hx =>
    ⟨h1.trans (hM.2 j hj x hx).1, (hM.2 j hj x hx).2.trans h2⟩⟩⟩

theorem iso {lo hi : ℤ} {k : Fld} {P : Ideal Zb} {σ σ' : Rep n (Ol p)} (hr : IsRep (loc k P) σ')
    (hI : Iso (loc k P) (gen σ) (gen σ')) (h : AutomorphyLifting.X.IsCrystallineWeightsIn n lo hi k P σ) : AutomorphyLifting.X.IsCrystallineWeightsIn n lo hi k P σ' := by
  obtain ⟨X, hX⟩ := hI
  obtain ⟨⟨hl, hs⟩, M, ⟨-, hd⟩, hb⟩ := h
  have hl' : Loc p k P σ' := ⟨hl.1, hl.2.1, hl.2.2.1, hr⟩
  have t := fun j (hj : LocalLiftingRing.Induces j P) => PullbackIsoTwist.pull_iso (PadicHodge.trans p) (local_admissibility_laws p) hj hl.1 X hX
  exact ⟨⟨hl', fun j hj => (t j hj).1 (hs j hj)⟩, M, ⟨hl', fun j hj =>
    ⟨((t j hj).2.2 (hd j hj).1).1, ((t j hj).2.2 (hd j hj).1).2 _ (hd j hj).2⟩⟩, hb⟩

theorem tw {lo hi : ℤ} {k : Fld} {P : Ideal Zb} {σ σ' : Rep n (Ol p)} (c : ℤ) (hr : IsRep (loc k P) σ')
    (hc : ∀ g ∈ loc k P, (gen σ' g).val = eps p g ^ c • (gen σ g).val) (h : AutomorphyLifting.X.IsCrystallineWeightsIn n lo hi k P σ) :
    AutomorphyLifting.X.IsCrystallineWeightsIn n (lo - c) (hi - c) k P σ' := by
  obtain ⟨⟨hl, hs⟩, M, ⟨-, hd⟩, hb⟩ := h
  have hl' : Loc p k P σ' := ⟨hl.1, hl.2.1, hl.2.2.1, hr⟩
  have t := fun j => PullbackIsoTwist.pull_tw (j := j) (PadicHodge.trans p) (local_admissibility_laws p) c hc
  refine ⟨⟨hl', fun j hj => (t j).1 (hs j hj)⟩, fun j => (M j).map fun x => x - c,
    ⟨hl', fun j hj => ⟨(t j).2.2.1 (hd j hj).1, (t j).2.2.2 _ (hd j hj).2⟩⟩, fun j hj x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
  have e := hb j hj y hy
  constructor <;> linarith [e.1, e.2]

end CrystallineBoxMonotone
end EichlerShimuraIwahori
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge

noncomputable section
namespace EichlerShimuraIwahori
namespace WeightBoxMonotone
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem mono {lo hi lo' hi' : ℤ} {k : Fld} {P : Ideal Zb} {σ : Rep n (Ol p)} (h1 : lo' ≤ lo)
    (h2 : hi ≤ hi') (h : SemistableCompatibility.IsSemistableWeightsInRange n lo hi k P σ) : SemistableCompatibility.IsSemistableWeightsInRange n lo' hi' k P σ :=
  ⟨h.1, h.2.imp fun _ hM => ⟨hM.1, fun j hj x hx =>
    ⟨h1.trans (hM.2 j hj x hx).1, (hM.2 j hj x hx).2.trans h2⟩⟩⟩

theorem iso {lo hi : ℤ} {k : Fld} {P : Ideal Zb} {σ σ' : Rep n (Ol p)} (hr : IsRep (loc k P) σ')
    (hI : Iso (loc k P) (gen σ) (gen σ')) (h : SemistableCompatibility.IsSemistableWeightsInRange n lo hi k P σ) : SemistableCompatibility.IsSemistableWeightsInRange n lo hi k P σ' := by
  obtain ⟨X, hX⟩ := hI
  obtain ⟨⟨hl, hs⟩, M, ⟨-, hd⟩, hb⟩ := h
  have hl' : Loc p k P σ' := ⟨hl.1, hl.2.1, hl.2.2.1, hr⟩
  have t := fun j (hj : Ind j P) => PullbackIsoTwist.pull_iso (PadicHodge.trans p) (local_admissibility_laws p) hj hl.1 X hX
  exact ⟨⟨hl', fun j hj => (t j hj).2.1 (hs j hj)⟩, M, ⟨hl', fun j hj =>
    ⟨((t j hj).2.2 (hd j hj).1).1, ((t j hj).2.2 (hd j hj).1).2 _ (hd j hj).2⟩⟩, hb⟩

theorem tw {lo hi : ℤ} {k : Fld} {P : Ideal Zb} {σ σ' : Rep n (Ol p)} (c : ℤ) (hr : IsRep (loc k P) σ')
    (hc : ∀ g ∈ loc k P, (gen σ' g).val = eps p g ^ c • (gen σ g).val) (h : SemistableCompatibility.IsSemistableWeightsInRange n lo hi k P σ) :
    SemistableCompatibility.IsSemistableWeightsInRange n (lo - c) (hi - c) k P σ' := by
  obtain ⟨⟨hl, hs⟩, M, ⟨-, hd⟩, hb⟩ := h
  have hl' : Loc p k P σ' := ⟨hl.1, hl.2.1, hl.2.2.1, hr⟩
  have t := fun j => PullbackIsoTwist.pull_tw (j := j) (PadicHodge.trans p) (local_admissibility_laws p) c hc
  refine ⟨⟨hl', fun j hj => (t j).2.1 (hs j hj)⟩, fun j => (M j).map fun x => x - c,
    ⟨hl', fun j hj => ⟨(t j).2.2.1 (hd j hj).1, (t j).2.2.2 _ (hd j hj).2⟩⟩, fun j hj x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
  have e := hb j hj y hy
  constructor <;> linarith [e.1, e.2]

end WeightBoxMonotone
end EichlerShimuraIwahori
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement

namespace EichlerShimuraIwahori
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem semistableBox_mono {lo hi lo' hi' : ℤ} {k : Fld} {P : Ideal Zb} {σ : Rep n (Ol p)} :
    lo' ≤ lo → hi ≤ hi' → SemistableCompatibility.IsSemistableWeightsInRange n lo hi k P σ → SemistableCompatibility.IsSemistableWeightsInRange n lo' hi' k P σ :=
  WeightBoxMonotone.mono

theorem crystallineBox_mono {lo hi lo' hi' : ℤ} {k : Fld} {P : Ideal Zb} {σ : Rep n (Ol p)} :
    lo' ≤ lo → hi ≤ hi' → AutomorphyLifting.X.IsCrystallineWeightsIn n lo hi k P σ → AutomorphyLifting.X.IsCrystallineWeightsIn n lo' hi' k P σ :=
  CrystallineBoxMonotone.mono

theorem semistableBox_of_iso {lo hi : ℤ} {k : Fld} {P : Ideal Zb} {σ σ' : Rep n (Ol p)} :
    IsRep (loc k P) σ' → Iso (loc k P) (gen σ) (gen σ') → SemistableCompatibility.IsSemistableWeightsInRange n lo hi k P σ → SemistableCompatibility.IsSemistableWeightsInRange n lo hi k P σ' :=
  WeightBoxMonotone.iso

theorem crystallineBox_of_iso {lo hi : ℤ} {k : Fld} {P : Ideal Zb} {σ σ' : Rep n (Ol p)} :
    IsRep (loc k P) σ' → Iso (loc k P) (gen σ) (gen σ') → AutomorphyLifting.X.IsCrystallineWeightsIn n lo hi k P σ →
      AutomorphyLifting.X.IsCrystallineWeightsIn n lo hi k P σ' :=
  CrystallineBoxMonotone.iso

theorem semistableBox_cyclotomicTwist {lo hi : ℤ} {k : Fld} {P : Ideal Zb} {σ σ' : Rep n (Ol p)} (c : ℤ) :
    IsRep (loc k P) σ' → (∀ g ∈ loc k P, (gen σ' g).val = eps p g ^ c • (gen σ g).val) →
      SemistableCompatibility.IsSemistableWeightsInRange n lo hi k P σ → SemistableCompatibility.IsSemistableWeightsInRange n (lo - c) (hi - c) k P σ' :=
  WeightBoxMonotone.tw c

theorem crystallineBox_cyclotomicTwist {lo hi : ℤ} {k : Fld} {P : Ideal Zb} {σ σ' : Rep n (Ol p)} (c : ℤ) :
    IsRep (loc k P) σ' → (∀ g ∈ loc k P, (gen σ' g).val = eps p g ^ c • (gen σ g).val) →
      AutomorphyLifting.X.IsCrystallineWeightsIn n lo hi k P σ → AutomorphyLifting.X.IsCrystallineWeightsIn n (lo - c) (hi - c) k P σ' :=
  CrystallineBoxMonotone.tw c

end EichlerShimuraIwahori

end
