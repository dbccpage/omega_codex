import Gln.GaussianModel.RankTwo.Lift.NearModule.Limit.Defs
import Gln.GaussianModel.RankTwo.Lift.NearModule.Ruzsa.Defs
import Gln.GaussianModel.RankTwo.Points.Values.ExistenceUniqueness

noncomputable section
namespace RankTwoForms.Lift.Near.Dense
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology TopologicalSpace Descent Points

theorem exists_dense_below {I Y α : Type*} [Countable I] [TopologicalSpace Y] [SecondCountableTopology Y] (F : I → Y → α) (f : Y → ℝ) (𝒟 : Set α) :
    ∃ 𝒟' ⊆ 𝒟, 𝒟'.Countable ∧ ∀ i y, F i y ∈ 𝒟 → ∃ᶠ x in 𝓝 y, F i x ∈ 𝒟' ∧ f x ≤ f y := by
  have low (P : Set Y) : ∃ D ⊆ P, D.Countable ∧ ∀ y ∈ P, ∃ x ∈ D, f x ≤ f y := by
    obtain ⟨s, c, d, b, -⟩ := exists_countable_dense_bot_top (f '' P)
    choose g m e using fun r : f '' P => r.2
    refine ⟨g '' s, Set.image_subset_iff.2 fun r _ => m r, c.image g, fun y h => ?_⟩
    suffices ∃ r ∈ s, r.1 ≤ f y from let ⟨r, m, l⟩ := this; ⟨_, ⟨r, m, rfl⟩, (e r).trans_le l⟩
    obtain k | k := isBot_or_exists_lt (⟨f y, y, h, rfl⟩ : f '' P)
    · exact ⟨_, b _ k, le_rfl⟩
    · exact (d.exists_mem_open (isOpen_Iio.preimage continuous_subtype_val) k).imp fun _ => And.imp_right le_of_lt
  choose D sub c h using low
  refine ⟨⋃ i, ⋃ O ∈ countableBasis Y, F i '' D (O ∩ F i ⁻¹' 𝒟), ?_,
    Set.countable_iUnion fun _ => (countable_countableBasis Y).biUnion fun _ _ => (c _).image _, fun i y m => ?_⟩
  · simpa using fun i O _ => (sub (O ∩ F i ⁻¹' 𝒟)).trans Set.inter_subset_right
  · refine (isBasis_countableBasis Y).nhds_hasBasis.frequently_iff.2 fun O ⟨o, k⟩ => ?_
    obtain ⟨x, d, l⟩ := h (O ∩ F i ⁻¹' 𝒟) y ⟨k, m⟩
    exact ⟨x, (sub _ d).1, Set.mem_iUnion_of_mem i (Set.mem_biUnion o ⟨x, d, rfl⟩), l⟩

scoped instance : SecondCountableTopology Member := secondCountableTopology_induced ..

variable {Ω : Lin} [Tensor Ω] [Complete Ω] (S : GenericSurface Ω)

omit [Complete Ω] in
theorem exists_zone (X : Sys Ω) (k) : ∃ N A, On (zone k) N ∧ On (zone k) A ∧ sys N A = X := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  obtain ⟨g, -, o⟩ := exists_perm_into (U := zone k) Set.countable_empty (by simpa using infinite_zone k) (N.prod A)
  replace o : On (zone k) ((perm g N).prod (perm g A)) := by simpa using o
  exact ⟨perm g N, perm g A, by convert (On _).comap (f := .inl) o; ext; simp, by convert (On _).comap (f := .inr) o; ext; simp, by simp⟩

@[fun_prop] theorem continuous_act {Y : Type*} [TopologicalSpace Y] {u : Y → Member} (c : Continuous u) (A : Ω.Sub Unit) :
    Continuous fun y => S.act (u y) A := (S.act.continuous A).comp c

def Serves (𝒟 : Set (SubspacePairCondition Ω)) (U : Set Lattices.Lat) (e : Leg) (a : ℝ) (p : ℝ × ℝ) (ε ρ ρ' : ℝ) : Prop := ∃ A A', On (zone 1) A ∧ On (zone 3) A' ∧
  sys ⊤ A = S.prod (blocksOf p a 0) ∧ sys ⊤ A' = S.prod (blocksOf p 0 a) ∧ ∃ q ∈ 𝒟, q.U = U ∧
    q.ρ * (1 - rk q.A) ≤ ρ * (1 - rk A) ∧ q.ρ' * (1 - rk q.A') ≤ ρ' * (1 - rk A') ∧
    q.Gives (turned S e (A ⊔ A')) (e * a ^ 2) (e * a ^ 2 * (MeasureTheory.volume.real U - ε))

theorem exists_demands (𝒟 : Set (SubspacePairCondition Ω)) {U} (m : MeasurableSet U) : ∃ 𝒟' ⊆ 𝒟, 𝒟'.Countable ∧ ∀ {e a p ε ρ ρ' ℰ} (σ σ'), 𝒟' ⊆ ℰ →
    0 < a → 0 < p.1 ∧ 0 < p.2 → 0 < ε → σ < ρ → σ' < ρ' →
      (∀ q : SubspacePairCondition Ω, q.Asks S U e 1 a p (ε / 2) → q.ρ = σ → q.ρ' = σ' → q ∈ 𝒟) → Serves S ℰ U e a p ε ρ ρ' := by
  have ker (k n) : ∃ K, On (zone k) K ∧ ∀ u, sys ⊤ (S.act u K) = S.sys u ^ n ∧ sys ⊤ (S.act u (S.mirror K)) = S.sys u ^ n := by
    obtain ⟨N, K, -, o, h⟩ := exists_zone (S.prod (.replicate n 1)) k
    obtain rfl := (Height.exactly_sys.1 (h ▸ S.exactly_prod _ 0)).1
    exact ⟨K, o, fun u => ⟨by simpa using congr((S.act u).sysMap $h), by simpa using congr((S.act u).sysMap (S.mirror.sysMap $h))⟩⟩
  choose K o eq using ker
  let F (n) (y : Member × Member × ℝ × ℝ × ℝ × Set.Ioi (0 : ℝ)) : SubspacePairCondition Ω := ⟨U, S.act y.1 (S.mirror (K 1 n)), S.act y.2.1 (S.mirror (K 3 n)),
    y.2.2.1, y.2.2.2.1, y.2.2.2.2.2, y.2.2.2.2.1, m, by simp [o], by simp [o], y.2.2.2.2.2.2⟩
  obtain ⟨𝒟', sub, c, dense⟩ := exists_dense_below F (·.2.2.2.2.2) 𝒟
  refine ⟨𝒟', sub, c, fun {e a p ε ρ ρ' ℰ} σ σ' sub a0 ⟨d0, r0⟩ ε0 lt lt' h => ?_⟩
  let n := ⌊a / p.1⌋₊
  let u := skew p.1 p.2
  have rank (k) : 1 - rk (K k n) = (1 / 2) ^ n := by simpa [excess_of_ge₂] using congr(Sys.rank $((eq k n 1).1))
  have both : 1 - rk (turned S e (S.act u (K 1 n) ⊔ S.act u.mirror (K 3 n))) = (1 / 2) ^ n * (1 / 2) ^ n := by
    have := sys_mul_of_disjoint (disjoint_zone 1 3) (N := ⊤) (N' := ⊤) (by sites) ((S.act u).on (o 1 n)) (by sites) ((S.act u.mirror).on (o 3 n))
    rw [(turned S e).rk_eq]
    simpa [excess_of_ge₂, rank] using congr(Sys.rank $this.symm)
  have near := dense n (u.mirror * .ofLegs e 1, u * .ofLegs e 1, σ, σ', (MeasureTheory.volume.real U - ε / 2) * (e * a ^ 2), ⟨e * a ^ 2, Set.mem_Ioi.2 (by positivity)⟩) <|
    h _ ⟨rfl, ?_, ?_, by simp [F], le_rfl⟩ rfl rfl
  · obtain ⟨y, ⟨m, l⟩, r, r', g⟩ := (near.and_eventually (q := fun y => (F n y).ρ < ρ ∧ (F n y).ρ' < ρ' ∧
      (1 / 2) ^ n * (1 / 2) ^ n * (e * a ^ 2 * (MeasureTheory.volume.real U - ε)) +
        e * a ^ 2 * dist ((F n y).A ⊔ (F n y).A') (turned S e (S.act u (K 1 n) ⊔ S.act u.mirror (K 3 n))) < (1 / 2) ^ n * (1 / 2) ^ n * (F n y).m) <| by
      dsimp only [F]
      refine .and ?_ (.and ?_ ?_) <;> refine (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds ?_
      exacts [lt, lt', by simp [S.mirror_act, Action.mul_apply]; linarith [show 0 < e * a ^ 2 * ε by positivity]]).exists
    refine ⟨S.act u (K 1 n), S.act u.mirror (K 3 n), by simp [o], by simp [o], by simp [eq, blocksOf, blocks, u, n], by simp [eq, blocksOf, blocks, u, n],
      _, sub m, rfl, by simpa [F, rank] using r.le, by simpa [F, rank] using r'.le, l, ?_⟩
    rw [both]
    exact g.le.trans (by simp [SubspacePairCondition.rank, F, rank])
  all_goals simp [F, eq, blocksAt, u, n]

end RankTwoForms.Lift.Near.Dense
