import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.LeftOperators
import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.Main
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.Main
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.LatticeSaturation

noncomputable section

namespace SteinbergRankThree.Bundles

open GaussianFoundations Maass RankTwoForms Half Lam
open scoped FinsetFamily Classical

variable [Datum] [TatePeriod] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {T₀ : Framing K} {I : Finset (Curve T₀.source.sites)}
  {τ : Twist K} [τ.Sound] {Z : Stand τ T₀ I} {a : Bop K}

theorem Grove.left_pieces (D : Grove T₀ I) (d : Disjoint Z.sites D.sites) (h : a.IntOn (Z.sites ∪ D.sites)ᶜ) (𝔉 b) :
    ((D.pieces d 𝔉).obj b).map (restrictScalarsIntegral K _ (Z.row.pi.left a)) ≤ (D.pieces d 𝔉).obj b := by
  have o := h.2.mono (Set.compl_subset_compl.2 (Set.union_subset_union_right _ D.curves_subset))
  have p : a.On (D.row d).pi.allSitesᶜ := h.2.mono <| Set.compl_subset_compl.2 <| by
    rw [(D.row d).apart_all.allSites_pi, Set.iUnion_subset_iff]
    rintro (c | b) _ m
    exacts [.inr (D.sites_subset c (Framing.allSites_le _ m)), .inl (Z.image_copy_siteSet_subset_sites _ (Z.torus_subset b m))]
  exact (D.coding d).left_pieces ((D.row d).isTest D.wide 𝔉) (D.spread_eq d) (D.disjoint_auxiliary_sites_allSites d) p
    (h.2.mono (Set.compl_subset_compl.2 (D.auxiliary_sites_subset_source_sites.trans le_sup_right))) (Z.central o) (D.woods.lattices_le_comap_left ⟨h.1, p⟩ _ 𝔉) b

variable (Z) in
def Stand.ArisesFromForest (P : K.Sub Unit) (A : Pieces Z.act) : Prop := ∃ (D : Grove T₀ I) (d 𝔉 : _), D.test 𝔉 = P ∧ D.pieces d 𝔉 = A

theorem Stand.ArisesFromForest.size (f : RealForm) {P A} (h : Z.ArisesFromForest P A) :
    A.Lattices ∧ A.rank (f.state K (·.1.sign) Finset.univ.toList) = testNumber f τ I P ∧ Z.ArisesFromForest ⊥ ⊥ := by
  obtain ⟨D, d, 𝔉, rfl, rfl⟩ := h
  exact ⟨D.lattices d 𝔉, (D.rank_pieces d 𝔉 _).trans ((D.testNumber_eq f τ 𝔉).trans (D.number_eq f d 𝔉)).symm, D, d, ∅, D.woods.test_empty _, D.pieces_empty d⟩

theorem Stand.ArisesFromForest.within {P Q A B} (h : Z.ArisesFromForest P A) (k : Z.ArisesFromForest Q B) (o : a.On (Z.sites ∪ Curve.sites I)ᶜ) (l : (Bop.val a).image P ≤ Q) :
    ∃ t, ∀ d, deep t ((A.obj d).map (restrictScalarsIntegral K _ (Z.row.pi.left a))) ≤ B.obj d := by
  obtain ⟨D, d, 𝔉, rfl, rfl⟩ := h
  obtain ⟨E, e, 𝔊, rfl, rfl⟩ := k
  exact Grove.left_within d e o l

namespace Stand

variable {S U : Set Site} {P Q : K.Sub Unit} (c : S.Countable) (off : Disjoint (Curve.sites I) S) (z : Disjoint Z.sites S)
include c off z

omit [τ.Sound] in
theorem move (h : IsPair T₀ I P Q) (p : On (Curve.sites I ∪ S \ U) P) (q : On (Curve.sites I ∪ S \ U) Q) (u : U ⊆ S) :
    ∃ (E : Grove T₀ I) (𝔉 𝔊 : _), E.test 𝔉 = P ∧ E.test 𝔊 = Q ∧ Disjoint Z.sites E.sites ∧ Disjoint U E.sites := by
  obtain ⟨D, 𝔉, 𝔊, rfl, rfl⟩ := h
  obtain ⟨E, l, h⟩ := D.exists_off (S := Curve.sites I ∪ S \ U) le_sup_left (Z.countable.union (c.mono u))
  obtain ⟨⟨𝔉, p⟩, 𝔊, q⟩ := And.intro (h 𝔉 p) (h 𝔊 q)
  have := (Z.avoid.union_right (z.mono_right (Set.sdiff_subset (t := U)))).union_left ((off.symm.mono_left u).union_right Set.disjoint_sdiff_right)
  exact ⟨E, 𝔉, 𝔊, p, q, Set.disjoint_union_left.1 (Set.disjoint_left.2 fun _ m n => Set.disjoint_left.1 this m (l ⟨n, m⟩).2)⟩

theorem exists_of (h : IsPair T₀ I P P) (p : On (Curve.sites I ∪ S \ U) P) (u : U ⊆ S) :
    ∃ A : Pieces Z.act, Z.ArisesFromForest P A ∧ ∀ a : Bop K, a.IntOn U → ∀ d, (A.obj d).map (restrictScalarsIntegral K _ (Z.row.pi.left a)) ≤ A.obj d :=
  (move c off z h p p u).elim fun E k => k.elim fun 𝔉 k => k.elim fun _ k => have d := k.2.2.1
  ⟨E.pieces d 𝔉, ⟨E, d, 𝔉, k.1, rfl⟩, fun _ i => E.left_pieces d ⟨i.1, On.compl i.2 ((z.mono_right u).union_left k.2.2.2.symm)⟩ 𝔉⟩

set_option maxHeartbeats 1600000 in
theorem exists_pair (h : IsPair T₀ I P Q) (p : On (Curve.sites I ∪ S) P) (q : On (Curve.sites I ∪ S) Q) :
    ∃ A B T : Pieces Z.act, Z.ArisesFromForest P A ∧ Z.ArisesFromForest Q B ∧ Z.ArisesFromForest (P ⊓ Q) (A ⊓ B) ∧ Z.ArisesFromForest (P ⊔ Q) (A ⊔ B) ∧ Z.ArisesFromForest (I.inf Curve.space) T ∧ A ≤ T ∧ T ⊓ A.span ≤ A := by
  obtain ⟨E, 𝔉, 𝔊, rfl, rfl, d, -⟩ := move c off z h (by simpa using p) (by simpa using q) S.empty_subset
  exact ⟨E.pieces d 𝔉, E.pieces d 𝔊, E.pieces d {∅}, ⟨E, d, 𝔉, rfl, rfl⟩, ⟨E, d, 𝔊, rfl, rfl⟩, ⟨E, d, 𝔉 ⊻ 𝔊, E.wide.test_sups .., E.pieces_sups d 𝔉 𝔊⟩,
    ⟨E, d, 𝔉 ∪ 𝔊, E.woods.test_union .., E.pieces_union d 𝔉 𝔊⟩, ⟨E, d, {∅}, E.test_top, rfl⟩, E.pieces_le d 𝔉, E.saturated d 𝔉⟩

theorem model (f : RealForm) (deg : τ.HasDegree) : Nonempty ((curveTestSystem T₀ f deg).Model I S) :=
  have on {a : Bop K} (o : a.On S) : a.On (Z.sites ∪ Curve.sites I)ᶜ := On.compl o (z.union_left off)
  Tests.exists_model (α := I) (𝒯 := curveTestSystem T₀ f deg) (L := Z.row.pi) (φ := Z.act) (f.state K (·.1.sign) Finset.univ.toList) Z.ArisesFromForest Z.separate
    (fun _ o => ⟨Z.avoids (on o), Z.commute_left (on o)⟩) (fun _ _ h => h.size f) (exists_of c off z) (fun h k o => h.within k (on o)) (exists_pair c off z)

end Stand

variable (f : RealForm) (T₀) (deg : τ.HasDegree)

theorem hasModels : (curveTestSystem T₀ f deg).HasModels := fun (I : Finset (Curve T₀.source.sites)) S apart c off => by
  obtain ⟨Z, z⟩ := τ.exists_stage I (c.union (Curve.countable_sites T₀.source.countable I))
  rw [Set.disjoint_union_right] at z
  exact Stand.model (Z := ⟨Z, apart, z.2⟩) c off z.1 f deg

theorem exists_wild_values : ∃ (F : Lin) (_ : Tensor F) (_ : Complete F) (_ : IsRich F) (j : Galois.SitedFieldEmbedding K F),
    Picard.Adic j ∧ Nonempty ((curveTestSystem T₀ f deg).Values j) := (hasModels T₀ f deg).exists_values

end SteinbergRankThree.Bundles
