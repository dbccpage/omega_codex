import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Permutation.LabelledFunctions

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Half Lam MeasureTheory Function Equiv

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H P' Γ' H' : Type}
  [Leaf P] [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H]
  [Leaf P'] [TopologicalSpace H'] [MeasureSpace H'] [Group Γ'] [MulAction Γ' P'] [MulAction Γ' H']
  {f : Map P' Γ' H' P Γ H} {g : Perm Site} {L : Label K P Γ H} {L' : Label K P' Γ' H'} (h : IsCopy f g L L')

theorem IsCopy.conj_symbol {S} (s : Symbol K S) {p q : Perm Site} (d : Disjoint (p '' S) L.allSites) (e : ∀ x ∈ S, g (p x) = q x) (y) :
    h.equiv.conj (s.act L.toJets p y) = s.act L'.toJets q fun z => y (f.leaf z) := (map_sum ..).trans <| Finset.sum_congr rfl fun k _ => by
  rw [map_mul, h.conj_fine, h.conj_left (.of_on ((s.on_coeff k).perm p) (d.mono_right Set.subset_union_right)), ← mul_smul, (s.on_coeff k).congr (g := g * p) e]

namespace Twist.Setup.Matches
variable [TatePeriod] {τ : Twist K} {I I' : Type} {u : I ≃ I'} {X : τ.Setup L I} {X' : τ.Setup L' I'} (m : Matches f g u X X')
include m

theorem conj_eqn (a b) : h.equiv.conj (X.eqn a b) = X'.eqn (u a) b := by simp only [eqn, h.conj_symbol _ (X.avoid a) (m.copy a), m.y]; rfl

theorem conj_pencil (a b) : h.equiv.conj (X.pencil a b) = X'.pencil (u a) b := by simp only [pencil, h.conj_symbol _ (X.avoid a) (m.copy a), m.y]; rfl

theorem lat_solutions : h.equiv.lat X.solutions = X'.solutions := by
  simp only [solutions, OrderIso.map_iInf, SiteEquiv.lat_ker, m.conj_eqn, ← u.iInf_comp]

theorem lat_twist (N c) : h.equiv.lat (X.twist N c) = X'.twist (h.equiv.lat N) (c.mapDomain u) := by
  simp only [twist, OrderIso.map_iSup, SiteEquiv.lat_map, OrderIso.map_inf, m.lat_solutions]
  refine (u.surjective.prodMap surjective_id).list_map.iSup_congr _ fun l => iSup_congr_Prop ?_ fun _ => ?_
  · refine .trans (Eq.congr_left ?_) (Finsupp.mapDomain_injective u.injective).eq_iff
    induction l <;> simp_all [Finsupp.mapDomain_add]
  · simp only [map_list_prod, List.map_map, comp_def, m.conj_pencil]; rfl

variable [Fintype I] [Fintype I']

theorem cocycle_eq (t) : f.cocycle (X.cocycle t) = X'.cocycle t := by simp only [cocycle, map_prod, Map.cocycle_character, ← u.prod_comp, m.y]

theorem weight_eq (t) : f.weight (X.weight t) = X'.weight t := by simp only [weight, map_prod, Map.weight_character, ← u.prod_comp, m.y]

theorem lat_lat [IsFoliation P Γ H] [IsFoliation P' Γ' H'] (j ρ c) : h.equiv.lat (X.lat j ρ c) = X'.lat (f.cocycle j) (f.weight ρ) (c.mapDomain u) := by
  simp only [lat, m.lat_twist, h.lat_lat, map_mul, m.cocycle_eq, m.weight_eq]

end Twist.Setup.Matches

end SteinbergRankThree.Bundles
