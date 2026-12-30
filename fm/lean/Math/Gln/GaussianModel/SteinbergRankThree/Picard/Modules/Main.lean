import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.BundleProductRoots
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.RiemannRoch
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.TwoRootBound

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations Maass Hodge Hodge.Variety Filter Topology Function Flat Numbers

theorem exists_apart {ι : Type} [Fintype ι] {p : ι → (ℕ → Set Site) → Prop} (c : ∀ {i Q}, p i Q → ∀ n, (Q n).Countable)
    (h : ∀ (i) (Z : ℕ → Set Site), (∀ n, (Z n).Countable) → ∃ Q, (∀ n, Disjoint (Z n) (Q n)) ∧ p i Q) :
    ∃ Q : ι → ℕ → Set Site, (∀ i, p i (Q i)) ∧ ∀ n, Pairwise fun i j => Disjoint (Q i n) (Q j n) := by
  classical
  suffices ∃ Q : ι → ℕ → Set Site, ∀ i ∈ Finset.univ, p i (Q i) ∧ ∀ j ∈ Finset.univ, i ≠ j → ∀ n, Disjoint (Q i n) (Q j n) from
    this.imp fun Q k => ⟨fun i => (k i (by simp)).1, fun n i j e => (k i (by simp)).2 j (by simp) e n⟩
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => simp
  | insert i s m k =>
    obtain ⟨Q, k⟩ := k
    obtain ⟨R, d, x⟩ := h i (fun n => ⋃ j ∈ s, Q j n) fun n => s.countable_toSet.biUnion fun j m => c (k j m).1 n
    simp only [Set.disjoint_iUnion_left] at d
    have n (j) (l : j ∈ s) := ne_of_mem_of_not_mem l m
    exact ⟨update Q i R, by simpa +contextual [n, x, d, fun n j m => (d n j m).symm] using k⟩

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} [v.Pointed]

theorem eventually_small {y : v.variety.Cl} (prim : v.H ⬝ y = 0) (nef : ∃ c : ℝ, Nef (c • v.H + y) ∧ Nef (c • v.H - y)) : ∀ᶠ s : ℝ in 𝓝[>] 0, Small (s • y) := by
  obtain ⟨c, a, b⟩ := nef
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((tendsto_id.mul_const c).eventually_le_const (u := 2⁻¹) (by simp))] with s p l
  have h := v.tower.nef_H.smul (sub_nonneg.2 (show s * c ≤ 2⁻¹ from l))
  exact ⟨by simp [prim], by convert h.add (a.smul (le_of_lt p)) using 1; module, by convert h.add (b.smul (le_of_lt p)) using 1; module⟩

variable [IsAddTorsionFree Ω.M] {ι Λ : Type} [Fintype ι] (W : Windows v ι Λ) (𝓛 : LeafFamily v)

theorem Windows.exists_grids {y : ι → v.variety.Cl} (small : ∀ i, Small (y i)) :
    ∃ good, Ample good ∧ ∀ β, IsCell S β → ∀ D, Nonempty (Grids W 𝓛 depth y β (good β) D) := by
  refine (exists_ample v).imp fun good ⟨ample, full⟩ => ⟨ample, fun β cell D => ?_⟩
  let L (i) := (small i).add.nonempty_approx.some
  let L' (i) := (small i).sub.nonempty_approx.some
  obtain ⟨u, dual, vol, le⟩ := ((eventually_all.2 fun i => units_dual (small i).prim (L i) (L' i)).and
    (((Surface.Var.eventually_hasVolumes_pow L L').and (eventually_ge_atTop fun n : ℕ => (n : ℝ) + 1)).filter_mono (units_le v))).exists
  have one (n) : 1 ≤ u n := le_trans (by simp) (le n)
  let 𝓕 : Family v.variety :=
    { v.variety.powers with 𝒰 := hyperfilter ℕ, unit := u, unit_pos n := one_pos.trans_le (one n), one_le := .of_forall one
                            large := tendsto_atTop_mono le v.variety.powers.large }
  replace dual (i) := dual i 𝓕 rfl rfl
  replace vol := vol 𝓕 rfl
  let T (i a n) := (W.sheaves D (u n)).frame a i
  obtain ⟨Q, k, apart⟩ := exists_apart (p := fun i Q => (∀ n, Disjoint (W.sheaves D (u n)).sites (Q n)) ∧
    ∃ r, Grove 𝓕 ((L i).bundle u) ((L' i).bundle u) (y i ⬝ y i) 𝓛 β (T i '' D) Q r) (fun ⟨_, _, g⟩ => (g.hung 0 0).countable) fun i Z z => by
      obtain ⟨Q, r, d, g⟩ := (dual i).exists_grove 𝓛 cell (D.countable_toSet.image (T i)) (fun n => (W.sheaves D (u n)).countable.union (z n))
        (Set.forall_mem_image.2 fun _ _ _ => Sheaves.mem ..)
        (Set.forall_mem_image.2 fun a m n => (le_mul_of_one_le_right (𝓕.unit_pos n).le (W.one_le a i)).trans (W.width_eq i (one n) m).ge)
        (Set.forall_mem_image.2 fun _ _ _ => (Sheaves.sites_le ..).trans Set.subset_union_left)
      exact ⟨Q, fun n => (d n).mono_left Set.subset_union_right, fun n => (d n).mono_left Set.subset_union_left, r, g⟩
  choose off r g using k
  have sub (i a b n) := (((g i).hung a b).lies n).subset
  refine ⟨u, r, Q, one, 𝓕.large, fun n => ⟨fun i => ((g i).hung 0 0).countable n, (off · n), apart n⟩, (g · |>.hung), (g · |>.size),
    fun i _ _ _ _ deep m => (g i).flat deep fun k _ => ⟨_, m k, rfl⟩, fun i a m => (g i).counts ⟨a, m, rfl⟩, fun i x m a b c ρ lim z l => ?_,
    fun {i j} p a b a' b' d => full (𝓕 := 𝓕) p rfl (dual i).inverse (vol i j a b a' b') ((g i).grown ..) ((g j).grown ..)
      ⟨fun n => (d.left n).mono_right (sub ..), fun n => (d.right n).mono_right (sub ..), fun n => (d.roots n).mono (sub ..) (sub ..)⟩⟩
  obtain ⟨_, _, _, _, root, e, -⟩ := (g i).grown (a + 1) (b + 1)
  have inv := (dual i).inverse
  refine le_of_eq_of_le (by ring) (root.le_single (T := T i x) cell (W.one_le x i) (fun _ => Sheaves.mem ..)
    (.of_forall fun n => (W.width_eq i (one n) m).trans (mul_comm ..)) (e ▸ fun n => (off i n).symm.mono (sub ..) (Sheaves.sites_le ..)) (e ▸ lim) inv
    (by rw [pow_succ, pow_succ, mul_mul_mul_comm]) ((inv.mild.pow a).mul (inv.symm.mild.pow b)) z
    (Surface.Var.HasVolumes.le_hull_left (ξ := mixed (y i) a b) (by simpa [mixed] using vol i i a b 0 0) (sq_nonneg _) (l.trans_eq ?_)))
  simp [mixed, square, (small i).prim, dot_comm (y i) v.H]; ring

variable [DecidableEq ι]

theorem Windows.exists_limits (leafy : W.HasExactLeafNets 𝓛) (rules : HasRules v.frames) {y : ι → v.variety.Cl} (prim : ∀ i, v.H ⬝ y i = 0)
    (nef : ∀ i, ∃ c : ℝ, Nef (c • v.H + y i) ∧ Nef (c • v.H - y i)) :
    ∃ (𝒱 : Ultrafilter (Profile G)) (R : Profile G → (ι → ℤˣ) → Λ → ℝ) (R₀ : (ι → ℤˣ) → Λ → ℝ), 𝒱 ≤ thin G ∧
      (∀ σ, ∀ a ∈ W.good, Tendsto (R · σ a) 𝒱 (𝓝 (R₀ σ a))) ∧ (∀ᶠ β in 𝒱, ∀ σ, ∃ 𝒰, IsLimit W 𝓛 β 𝒰 (R β σ)) ∧ W.HasNumbers y R₀ := by
  obtain ⟨s, small, p⟩ := ((eventually_all.2 fun i => eventually_small (prim i) (nef i)).and self_mem_nhdsWithin).exists
  obtain ⟨good, ample, g⟩ := W.exists_grids 𝓛 small
  exact (Grids.nonempty_parameterData leafy rules (ne_of_gt p) small (by simp [depth]) ample fun β c D => (g β c D).some).some.exists_limits

end SteinbergRankThree.Picard.Modules
