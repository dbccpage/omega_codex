import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.GenericDegree.Limit.GenericRank
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.GenericDegree.Limit.AbstractLeaf
import Gln.GaussianModel.RankTwo.GenericSurface.GenericLimit.Main

namespace RankTwoForms.Integers.Orbits.Sharp.Limit
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Points
open scoped Topology

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} [F.Principal] [Countable F.I] {Y : Coordinate W} {α : Type} [Fintype α]
  [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {R : S.Realises Y} {f : SitedFieldEmbedding S.const.lin F.K} (P : F.Polys) (emb : F.Embeds R f) (farey : FareyBound Y.toRules)
include emb farey

theorem sharp_piece {p : α → Equiv.Perm Site} (m : α → Member) (d : Pairwise fun a b => Disjoint (p a '' Y.sites) (p b '' Y.sites))
    (apart : ∀ a, Disjoint P.low.sites (p a '' Y.sites)) {C C' : Ω.Sub Unit} (k : S.const C) (k' : S.const C') (o : On P.low.sitesᶜ C) (o' : On P.low.sitesᶜ C')
    {φ : F.K.Map Unit Unit} (oφ : On P.low.sitesᶜ φ.graph) (e : φ.range = f (S.const.toLin C)) :
    letI A z := φ.preimage (kernel p m (F.value Y.toRules z) ⊔ f (S.const.toLin C'))
    letI X := kernel p m S.member ⊔ C'
    P.Sharp A (exc C X) (ht (S.line.emb (C ⊓ X))) ∧ Tendsto (Far.rank A) Leaf.long (𝓝 (exc C X)) := by
  constructor
  · have r : 1 - rk (C ⊓ (kernel p m S.member ⊔ C')) + (rk φ.range - 1) = exc C (kernel p m S.member ⊔ C') := by
      rw [e, f.rk_eq, S.const.toLin.rk_eq k, excess_eq_rank_sub_rank_inf₂]; ring
    have i (X) : φ.preimage (f (S.const.toLin C) ⊓ X) = φ.preimage X := by ext; simp [← e]
    simpa only [r, i] using (sharp_cut m P emb d apart farey Y.hasLimits k k' o o').preimage oφ (fun _ => inf_le_left.trans e.ge) (r ▸ exc_nonneg ..)
  obtain ⟨B, s : P.System (fun z => kernel p m (F.value Y.toRules z)) B⟩ := P.exists_system Y.toRules m d apart
  have t {C : Ω.Sub Unit} (k : S.const C) (o : On P.low.sitesᶜ C) : P.System (fun z => kernel p m (F.value Y.toRules z) ⊔ f (S.const.toLin C)) B.piece := by
    simpa only [top_inf_eq] using s.cut (Class.top _) (f.on (S.const.incl.on_iff.1 (by rwa [SubField.incl_toLin k])))
  have u := (t k' o').relImage (Class.relSymm _ oφ)
  simp only [Lin.Sub.relImage_relSymm] at u
  convert (tendsto_rank_sup m P emb d apart farey Y.hasLimits k' o').sub (tendsto_rank_sup m P emb d apart farey Y.hasLimits (Class.sup _ k' k) (Class.sup _ o' o)) using 2 with g
  · have := tendsto_nhds_unique (u.tendsto_rk g 0) (((((t (Class.sup _ k' k) (Class.sup _ o' o)).tendsto_rk g 0).sub ((t k' o').tendsto_rk g 0)).const_sub 1).congr fun _ => by
      rw [← Lin.Map.preimage, Lin.Map.rk_preimage, e, exc, PHom.map_sup _ k' k, Hom.map_sup, ← sup_assoc, sup_comm (f (S.const.toLin C))]
      simp)
    simp only [Lin.Map.preimage]; linarith
  · rw [exc, ← sup_assoc _ C', sup_comm C]; ring

theorem sharp_member (m : Member) (apart : Disjoint P.low.sites Y.sites) : P.Sharp (F.value Y.toRules · m) (1 - rk (S.member m)) (ht (S.line.emb (S.member m))) ∧
    Tendsto (Far.rank (F.value Y.toRules · m)) Leaf.long (𝓝 (1 - rk (S.member m))) := by
  have o (a : Unit) : Disjoint P.low.sites ((1 : Unit → Equiv.Perm Site) a '' Y.sites) := by simpa
  simpa [kernel, perm_one] using And.intro (sharp_cut (fun _ => m) P emb Subsingleton.pairwise o farey Y.hasLimits (Class.top _) (Class.bot _) (Class.top _) (Class.bot _))
    (tendsto_rank_sup (fun _ => m) P emb Subsingleton.pairwise o farey Y.hasLimits (Class.bot _) (Class.bot _))

end RankTwoForms.Integers.Orbits.Sharp.Limit
