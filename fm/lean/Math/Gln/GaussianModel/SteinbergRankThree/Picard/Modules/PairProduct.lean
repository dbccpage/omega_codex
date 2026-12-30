import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.FlatRoots

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} {ι κ Λ : Type} [Fintype ι]

theorem Sheaves.excess_pairs [Fintype κ] {M : Sheaves v ι Λ} {p : ι → Part Ω G P} {a} (q : M.Apart fun i => (p i).sites) (f : ∀ i, (p i).Fine v (M.frame a i))
    (e : κ ⊕ κ ≃ ι) {X : κ → Ω.Sub Unit} (eq : M.space a = ⨅ j, X j)
    (o : ∀ j, On ((M.frame a (e (.inl j))).sites ∪ (M.frame a (e (.inr j))).sites) (X j)) : exc (M.top univ a p) (M.bot univ a p) =
      ∏ j, exc (X j ⊓ ((p (e (.inl j))).space ⊓ (p (e (.inr j))).space))
        ((p (e (.inl j))).ties (M.frame a (e (.inl j))) ⊔ (p (e (.inr j))).ties (M.frame a (e (.inr j)))) := by
  let R (i) := (M.frame a (e i)).sites ∪ (p (e i)).sites
  have d {i j} (n : i ≠ j) : Disjoint (R i) (R j) := q.factors a (e.injective.ne n)
  rw [← excess_finsetInf (R := fun j => R (.inl j) ∪ R (.inr j))]
  · simp only [top, bot, inf_univ_eq_iInf, sup_univ_eq_iSup, eq, iInf_inf_eq, iSup_sup_eq]
    rw [← e.iInf_comp, ← e.iSup_comp, iInf_sum, iSup_sum]
  · intro i j n; simp [d, n]
  · exact fun j _ => ⟨Class.inf _ (On.mono (o j) (by grind)) (Class.inf _ (On.mono (f _).on_space (by grind)) (On.mono (f _).on_space (by grind))),
      Class.sup _ (On.mono (f _).on_ties Set.subset_union_left) (On.mono (f _).on_ties Set.subset_union_right)⟩

theorem IsRegular.eventually [DecidableEq ι] {𝓛 : LeafFamily v} {β} {M : ℝ → Sheaves v ι Λ} {d} {h : ℕ} {t : ℝ → ℕ → Fin h → _} (x : IsRegular 𝓛 β M d t) {u}
    (top : Tendsto u (hyperfilter ℕ) atTop) (B : ι → ThinBranchSequence 𝓛 u) (q : ∀ n, (M (u n)).Apart fun i => ((B i).b n).sites) :
    ∀ᶠ n in hyperfilter ℕ, (M (u n)).ExactOn (u n • β) (fun i => (B i).b n) (fun i => (B i).k) d (t (u n)) := by
  obtain ⟨C, N, m, x⟩ := x.exact fun i => (B i).I
  filter_upwards [top.eventually x, eventually_all.2 fun i => ((B i).thin.peaks C).and (eventually_all.2 fun j =>
    ((B i).thin.start j).choose_spec.and ((((B i).thin.long j).eventually_ge_atTop ((B i).k j + 𝓛.h)).and ((B i).thin.thin j m)))] with n x y
  exact x _ ⟨fun i => (B i).thin.root n, fun i j => ((y i).2 j).2.2, fun i j => ((y i).1.1 j).trans ((y i).2 j).1.1, fun i => ((q n).apart i).symm,
    (q n).disjoint⟩ _ fun i j => ((y i).2 j).2.1

end SteinbergRankThree.Picard.Modules
