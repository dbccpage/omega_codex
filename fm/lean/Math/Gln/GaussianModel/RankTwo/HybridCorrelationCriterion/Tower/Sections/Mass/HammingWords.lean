import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Balls.HammingSubspaces
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Sections.Mass.StaircaseHull

namespace RankTwoForms.Hybrid.RescaledLength
open GaussianFoundations GaussianFoundations.Galois Maass Finset Filter Topology SubsystemClass Stair
variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {ι α : Type} [DecidableEq ι] {r r' : ℕ}

theorem inf_sup_le {S : Set Site} {W Y : Ω.Sub Unit} {X : α → Ω.Sub Unit} {s : Finset α} (w : On S W) (x : ∀ a, On Sᶜ (X a)) (h : ∀ a ∈ s, W ⊓ X a ≤ Y) :
    W ⊓ s.sup X ≤ Y := by
  have := finsetSup_inf_pow (s := s) fun a _ => (On.indep_compl w (x a)).symm
  simp only [Lin.Sub.pow_unit, inf_comm _ W] at this
  exact this ▸ Finset.sup_le h

theorem words_le_stair [DecidableEq α] {X : α → SubsystemClass Ω} (L : Layout X) (l : ∀ a, L.C a ≤ L.N a) {b : ι → Finset α} (d : Pairwise fun i j => Disjoint (b i) (b j)) (s r) :
    L.words (Finset.biUnion s b) r ≤ stair (fun j => L.words (b j)) s r := by
  induction s using Finset.induction generalizing r with
  | empty => cases r <;> simp [Layout.words, atLeast]
  | insert j s n h =>
    have e : Disjoint (b j) (s.biUnion b) := (disjoint_biUnion_right ..).2 fun i m => d (ne_of_mem_of_not_mem m n).symm
    obtain ⟨S, x, y⟩ := L.exists_sites e
    have o {S t} (x : ∀ a ∈ t, L.T a ⊆ S) (r) : On S (L.words t r) := Class.inf _ (L.on_all x).2.1 ((L.on_all x).1 r)
    rw [biUnion_insert, L.words_union l e]
    refine Finset.sup_le fun p m => (inf_le_inf_left _ (h _)).trans (inf_sup_le (o x _)
      (fun _ => Class.finsetInf _ fun i m => o (fun a p => y a (mem_biUnion.2 ⟨i, m, p⟩)) _) fun t q => ?_)
    refine le_trans ?_ (le_stair (fun _ => L.words_anti _) (t := Function.update t j p.1) ?_)
    · rw [inf_insert, Function.update_self]
      exact inf_le_inf_left _ (inf_mono_fun fun i m => by rw [Function.update_of_ne (ne_of_mem_of_not_mem m n)])
    · rw [sum_insert n, Function.update_self, sum_update_of_notMem n, show ∑ i ∈ s, t i = _ from (mem_piAntidiag.1 q).1, HasAntidiagonal.mem_antidiagonal.1 m]

variable [Fintype ι]

theorem exists_flags {X : ι → SubsystemClass Ω} (x : ∀ j, (X j).Over k ⊤) (P : ι → Sys Ω) {m : ι → ℕ} {f : ι → ℕ → ℕ} (mono : ∀ j, Monotone (f j)) (z : ∀ j, f j 0 = 0)
    (h : ∀ c ≤ m, ∑ j, c j = r → ∃ t : ι → ℕ, r' ≤ ∑ j, t j ∧ ∀ j, f j (t j) ≤ c j) :
    ∃ (F : ι → ℕ → Ω.Sub Unit) (A : ι → _) (S : ι → Set Site), (∀ j, Antitone (F j)) ∧ (Pairwise fun i j => Disjoint (S i) (S j)) ∧ (∀ j t, On (S j) (F j t)) ∧
      (∀ j, On (S j) (A j)) ∧ (∀ j t, subsystemClassMk (F j t) (F j 0) (A j) = (X j).hamming (m j) (f j t) * full (P j)) ∧
      among (∑ j, .replicate (m j) (X j)) r * full (∏ j, P j) ≤ subsystemClassMk (stair F univ r') (univ.inf (F · 0)) (univ.sup A) := by
  let Y (a : ι × Option ℕ) := a.2.elim (full (P a.1)) fun _ => X a.1
  obtain ⟨L⟩ : Nonempty (Layout Y) := inferInstance
  let b j : Finset (ι × Option ℕ) := (range (m j)).map (.trans .some (.sectR j _))
  let p (s : Finset ι) : Finset (ι × Option ℕ) := s.map (.sectL ι none)
  have d : Pairwise fun i j => Disjoint (b i) (b j) := fun i j e => by simp [b, disjoint_left]; grind
  have w0 (s) : L.words s 0 = s.inf L.N := by simp [Layout.words]
  have eb (j) : (b j).val.map Y = .replicate (m j) (X j) := by simp [b, Y, Function.comp_def]
  have ep (s) : full (∏ j ∈ s, P j) = L.among (p s) 0 := by
    rw [Layout.among, w0, ← full_sys, ← whole_subsystemClassMk (L.words (p s) 0), ← Layout.among, ← L.among_eq, whole_among]; simp [p, Y]
  have o {S t} (x : ∀ a ∈ t, L.T a ⊆ S) (r) : On S (L.words t r) := Class.inf _ (L.on_all x).2.1 ((L.on_all x).1 r)
  have sub (j) : ∀ a ∈ b j ∪ p {j}, L.T a ⊆ ⋃ i, L.T (j, i) := fun a m => Set.subset_iUnion_of_subset a.2 (by simp [b, p] at m; grind)
  let F j t := L.words (b j) (f j t) ⊓ L.words (p {j}) 0
  have anti (j) : Antitone (F j) := fun _ _ l => inf_le_inf_right _ (L.words_anti _ (mono j l))
  have F0 (j) : F j 0 = (b j ∪ p {j}).inf L.N := by simp only [F, z, w0, inf_union]
  refine ⟨F, fun j => (b j ∪ p {j}).sup L.A, fun j => ⋃ i, L.T (j, i), anti, fun i j e => ?_,
    fun j t => Class.inf _ (o (forall_mem_union.1 (sub j)).1 _) (o (forall_mem_union.1 (sub j)).2 _), fun j => (L.on_all (sub j)).2.2, fun j t => ?_, ?_⟩
  · simpa using fun _ _ => L.disjoint (by simp [e])
  · rw [← among_replicate, ← eb, L.among_eq, ← prod_singleton P, ep, L.among_mul (by simp [b, p]), F0]
  have e : Disjoint (univ.biUnion b) (p univ) := by simp [b, p, disjoint_right]
  have u : univ.biUnion b ∪ p univ = univ.biUnion fun j => b j ∪ p {j} := by rw [biUnion_union]; congr 1; ext; simp [p, eq_comm]
  have v : ∑ j, .replicate (m j) (X j) = (univ.biUnion b).val.map Y := by
    simpa only [← eb, ← Multiset.bind_singleton] using! (sum_biUnion (f := fun a => ({Y a} : Multiset _)) (d.set_pairwise (univ : Finset ι))).symm
  rw [v, L.among_eq, ep, L.among_mul e, u, inf_biUnion, sup_biUnion]
  simp only [F0]
  obtain ⟨S, s, s'⟩ := L.exists_sites e.symm
  have l : ∀ a, L.C a ≤ L.N a
    | (j, some i) => (over_subsystemClassMk.1 ((show _ = X j from L.eq (j, some i)) ▸ x j)).2.1
    | (j, none) => by obtain ⟨g, a, b, -⟩ := subsystem_eq_iff.1 (L.eq (j, none)).symm; rw [← a, ← b]
  refine subsystemClassMk_le ((inf_comm ..).trans_le ((inf_le_inf_left _ (words_le_stair L l d _ _)).trans (inf_sup_le (o s _)
    (fun _ => Class.finsetInf _ fun i m => o (fun a p => s' a (mem_biUnion.2 ⟨i, m, p⟩)) _) fun c q => ?_)))
  by_cases le : c ≤ m
  · obtain ⟨t, x, y⟩ := h c le (mem_piAntidiag.1 q).1
    refine le_trans (Finset.le_inf fun j m => (inf_comm ..).trans_le (inf_le_inf ((inf_le m).trans (L.words_anti _ (y j))) ?_)) (le_stair anti x)
    rw [w0, w0]; exact inf_mono (map_subset_map.2 (subset_univ _))
  obtain ⟨j, le⟩ := not_forall.1 le
  refine inf_le_right.trans ((inf_le (mem_univ j)).trans ?_)
  simp [Layout.words, atLeast, powersetCard_eq_empty.2 (show #(b j) < c j by simpa [b] using le)]

variable (k) in
def Dim (κ : ℕ → ℝ) (Y : ℕ → SubsystemClass Ω) (p : ℝ) : Prop :=
  ∀ᶠ W in atTop, Tendsto (fun i => (Y i).sub.raw k (W * κ i) / (κ i * (Y i).whole.rank)) (hyperfilter ℕ) (𝓝 p)

theorem exists_preHull_le [Complete Ω] {X : ι → SubsystemClass Ω} {P : ℕ → ι → Sys Ω} {m : ℕ → ι → ℕ} {f : ℕ → ι → ℕ → ℕ} {r : ℕ → ℕ} {κ p : ι → ℕ → ℝ} {Λ : ℝ}
    (x : ∀ j, (X j).Over k ⊤) (y : ∀ i j, (P i j).Over k ⊤) (mono : ∀ i j, Monotone (f i j)) (z : ∀ i j, f i j 0 = 0)
    (h : ∀ i, ∀ c ≤ m i, ∑ j, c j = r i → ∃ t : ι → ℕ, r' ≤ ∑ j, t j ∧ ∀ j, f i j (t j) ≤ c j) (κ0 : ∀ j i, 0 < κ j i) (l : 0 ≤ Λ)
    (dim : ∀ j, ∀ t ≤ r', Dim k (κ j) (fun i => (X j).hamming (m i j) (f i j t) * full (P i j)) (p j t)) :
    ∃ g : ℕ → ℝ, Tendsto g (hyperfilter ℕ) (𝓝 (∏ j, p j 0 - low (fun j t => p j 0 - p j (t + 1)) univ r')) ∧ ∀ i,
      letI Y := among (∑ j, .replicate (m i j) (X j)) (r i) * full (∏ j, P i j); Y.sub.raw k (Λ * ∏ j, κ j i) ≤ (∏ j, κ j i) * Y.whole.rank * g i := by
  choose F A S anti d o o' e le using fun i => exists_flags x (P i) (mono i) (z i) (h i)
  have v (i j t) := over_subsystemClassMk.1 (e i j t ▸ ((x j).hamming _ _).mul (over_full.2 (y i j)))
  obtain ⟨g, t, h⟩ := exists_rawHull_le (l := hyperfilter ℕ) (s := univ) (r := r') (p := p) anti d o o' (v · · · |>.1) (v · · 0 |>.2.2.2.2) κ0 l <|
    eventually_all.2 fun j => (Set.finite_Iic r').eventually_all.2 fun t m => by simpa only [Dim, ← e, sub_subsystemClassMk, whole_subsystemClassMk, Sys.raw_sys_eq_unnormalisedHull, Sys.rank_sys] using dim j t m
  refine ⟨g, t, fun i => ?_⟩
  obtain ⟨C, C', N, B, c, a, b⟩ := le i
  have q := excess_staircase (anti i) (d i) (o i) (o' i) univ 0
  rw [stair_zero, low_zero, sub_zero] at q
  have h := h i
  rw [prod_mul_distrib, ← q, ← Sys.rank_sys, ← Sys.raw_sys_eq_unnormalisedHull, ← sub_subsystemClassMk _ (univ.inf (F i · 0)), ← whole_subsystemClassMk (stair (F i) univ r'), ← b] at h
  simp only [← a, sub_subsystemClassMk, whole_subsystemClassMk, Sys.raw_sys_eq_unnormalisedHull] at h ⊢
  exact (unnormalisedHull_mono (mul_nonneg l (prod_nonneg fun j _ => (κ0 j i).le)) le_rfl c le_rfl).trans h

end RankTwoForms.Hybrid.RescaledLength
