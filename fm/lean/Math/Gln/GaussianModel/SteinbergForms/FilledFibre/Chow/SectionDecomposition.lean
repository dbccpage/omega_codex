import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.FrameLowerBound
import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.ConfinedSectionBound
import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.DepthRatio

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Set MeasureTheory Stokes Stokes.Make
open SteinbergRankThree (Bop AdicField)
open SteinbergForms.Leaf (Pt Setting Rim Roots)
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G]
  [MeasureSpace G] {L : Setting K (m + 1) Γ G} {b : Stage.Back L} {A : Leaf.Annulus} {c : Rim} {μ ε : ℝ}
  {Q : Problem K (m + 1) G} {R : Room L} {Y : Set (Pt (m + 1))}

theorem holds_mono {ν : ℝ} (h : A.Holds μ c) (l : ν ≤ μ) : A.Holds ν c := ⟨h.1.trans (by simpa), fun x k => (h.2 x k).trans' (Leaf.negPower_anti (by linarith))⟩

theorem holds_shrink {γ : NNRat} {ν : ℝ} (h : A.Holds μ c) (l : ν + γ ≤ μ) : (shrink A γ).Holds ν c := by
  classical exact ⟨h.1.trans (by simp [shrink]; linarith), Finset.forall_mem_image.2 fun x k => (h.2 x k).trans' (by simp; linarith)⟩

theorem Solution.smul {t : AffinoidFractionData b R A Y} {ψ S} {x : Bop K} (h : Solution t Q ψ S) (d : x.Deep 0) (o : x.On (Q.free ∪ R.far)ᶜ) : Solution t Q ψ (MulOpposite.op x • S) :=
  ⟨h.toRipe.smul d le_rfl (by simp), h.off.smul (o.mono subset_union_left), by rw [map_smul, h.cut], by rw [map_smul, h.new]⟩

theorem generic_single (c : Rim) (β : ℝ) : ∀ᶠ y in generic c, baseWeightValuation y (.single c β) + -(β * c.depth) = 0 := (generic_mem c c.centre).mono fun y e => by simp [Rim.size, e]

set_option maxHeartbeats 600000 in
theorem Uniform.exists_large_part_colength_le {𝒟 𝒬} {δ : ℝ} (h : Uniform L.toG L.toSL 𝒟 𝒬) (dom : ∀ z : Pt (m + 1), z.base ∈ A.set 0 → z ∈ 𝒟) (s : Stock L b.home) (pμ : 0 < μ)
    (holds : A.Holds μ c) (e : 0 < ε) (d0 : 0 < δ) : ∃ U ∈ generic c, ∃ N ≥ 1, N = Real.exp (16 / (min δ 1 * (exists_thickening m ε).choose)) ∧
      ∃ w₀ > 0, ∃ M > 0, ∀ {τ κ w} (Φ), 0 < τ → 0 ≤ κ → w₀ * τ ≤ w →
      ∃ F : ℕ → ℝ, ∀ {Q : Problem K (m + 1) G} {α}, Q.Member 𝒬 𝒟 Φ τ α κ →
      ∀ n : ℕ, ∀ Θ > 0, ∀ β, w ≤ β → M * Θ ≤ β → ∀ A' : Leaf.Annulus, (∀ γ > 0, ∃ ν > 0, A.set γ ⊆ A'.set ν) →
        HoldsForStageData b A' Q fun {R _} t => ∀ S, Solution t Q (level w (.single c β) (-(β * c.depth))) S →
        ∃ k : Bop K, k.IsProj ∧ k.On (Q.free ∪ R.far)ᶜ ∧ (1 - k).rank ≤ R.cut.rank * s.unit * (w ^ (2 * m) * β) * (Q.new.rank - α + ε) ∧ ∀ j ≤ n, ∀ θ ∈ Ioc 0 Θ,
          JetColengthLeCost t Q (level w (.single c β) (-(β * c.depth))) (MulOpposite.op k • S) {z ∈ region A (coords m) j | z.base ∈ U} j N θ (((N + 1) * κ + δ) * θ + F j) := by
  classical
  obtain ⟨γ, g0, lγ⟩ := exists_margin (show 0 < μ / 4 by positivity)
  obtain ⟨β', a', miss, pos, slope⟩ := exists_slope (A := shrink A γ) (c := c) (μ := γ + γ) (by positivity) (holds_shrink holds (by linarith))
  have hold : (shrink A (γ + γ)).Holds γ c := holds_shrink holds (by push_cast; linarith)
  have sets : (shrink A (γ + γ)).set (-γ) = A.set γ := by simp
  obtain ⟨n0, n1, n2⟩ := (exists_thickening m ε).choose_spec.imp_right (· e)
  generalize (exists_thickening m ε).choose = η at n0 n1 n2
  have b₀ := (s.bounded {c}).subset (inter_subset_left (t := 𝒟))
  obtain ⟨N, N0, eN, w₀, w0, C₀, bound⟩ := h.exists_bound (fun z i => dom z (set_anti A g0.le (sets.le i))) (neg_lt_zero.2 g0) b {c} g0 b₀ ⟨n0, n1.le⟩
    (β := min δ 1) ⟨by positivity, inf_le_right⟩
  refine ⟨{y ∈ (shrink A (γ + γ)).set 0 | baseWeightValuation y β' + a' = 0}, ?_, N, N0, eN, w₀, w0, (N + 1) / γ * (β' c + 1) / η, by positivity, fun {τ κ w} Φ s0 k0 lw => ?_⟩ <;> clear eN
  · filter_upwards [generic_holds hold, generic_mem c c.centre, (shrink A γ).holes.eventually_all.2 fun x _ => generic_mem c x.1] with y i j k
    have := slope y (by rw [set_shrink] at i ⊢; exact set_anti A (by simp [g0.le]) i)
    exact ⟨set_anti _ g0.le i, this.1.antisymm (this.2.2 (by simp [j, Rim.size]) k)⟩
  have pw : 0 < w := lw.trans_lt' (mul_pos w0 s0); have u0 := s.pos
  choose F bound using fun j : ℕ => bound Φ (Φ (s.reach {c} ∩ 𝒟) C₀) s0 k0 lw {z ∈ region A (coords m) j | z.base ∈ (shrink A (γ + γ)).set 0}
    ⟨(interior_region j).bounded.subset (sep_subset ..), _, by positivity, fun z i => ⟨i.2, i.1.1.2⟩⟩ j
  refine ⟨F, fun {Q α} member n Θ t0 β lβ big A' wide => ?_⟩
  have fills : Q.Member 𝒬 𝒟 Φ τ (max α 0) κ := ⟨member.1, member.2, fun Y a b C Θ => let ⟨U, u, r, p, h⟩ := member.3 Y a b C Θ
    ⟨U, u, r, p, fun g z i => let ⟨P, a, b, c, d, e⟩ := h g z i; ⟨P, a, b, c, max_le d P.rank_nonneg, e⟩⟩⟩
  have siegel := fills.siegel (L := L) C₀ inter_subset_right b₀ b.isOpen (region_subset_window b)
  obtain ⟨ν, ν0, wide⟩ := wide γ g0
  have b0 := pw.trans_le lβ; have pd := girth_pos (show 0 < (1 + η) * (1 + η) by positivity) pw b0; have pv := volume_pos (m := m) pd c
  obtain ⟨k, k1, ek⟩ : ∃ k > 0, k = (N + 1) / γ * Θ := ⟨_, by positivity, rfl⟩
  replace big : k * (β' c + 1) ≤ η * β := by grw [← big, ek]; exact le_of_eq (by field_simp)
  replace ek : k * γ = (N + 1) * Θ := by rw [ek]; field_simp
  have suits : Suits (shrink A (γ + γ)) {c} γ (shrink A (γ + γ)) {c} (.single c β + k • β') := ⟨.inl ⟨rfl, rfl⟩, by simp, by simpa using ⟨hold, by positivity⟩, fun x i =>
    or_iff_not_imp_left.2 fun n => .inl fun y j => miss x (by simpa using n) (fun z => by simp [z, show x ≠ c by simpa using n] at i) y (by
      rw [set_shrink] at j ⊢; exact set_anti A (by simp [g0.le]) j)⟩
  choose V int bound using fun j => bound j member Θ t0 (b₁ := .single c β) (u := -(β * c.depth) + k * a') (u₁ := -(β * c.depth)) suits
    (fun x l y i => miss x (fun z => l.not_ge (z ▸ (suits.holds c (by simp)).2)) (fun z => l.not_ge (by simpa [z] using Finsupp.single_nonneg.2 b0.le x)) y (by simpa using sets.le i))
    (fun x l => (l.not_ge (Finsupp.single_nonneg.2 b0.le x)).elim) (by simpa using le_add_of_le_of_nonneg lβ (by positivity)) (fun z i => by
      obtain ⟨x, y, -⟩ := slope z.base (by simpa using sets.le i)
      simp only [level, map_add, map_smul, smul_eq_mul]
      exact ⟨by nlinarith, fun n => by nlinarith [y (by simpa [add_assoc] using n)]⟩) ν0 (sets.le.trans wide)
  obtain ⟨U, u, r, r0, siegel⟩ := siegel ((N + 1) * Θ)
  obtain ⟨X, ⟨unit, stock⟩, fine, bound, loss, share, zero⟩ := ((s.out (V := {c}) (by simp)).and_eventually ((eventually_fine u r0).and <| lists_le <|
    ((finite_Iic n).eventually_all.2 fun j _ => bound j).and <|
    ((Setting.tendsto_loss (girth ((1 + η) * (1 + η)) w β)).eventually_le_const one_pos).and <| (Setting.eventually_share (half_pos (inv_pos.2 (mul_pos u0 pv)))).and <|
    on_pieces (p := fun z => level w (.single c β) (-(β * c.depth)) z = 0 ∧ z ∈ A.zone μ (coords m) 1) <|
      (generic_level (generic_single c β)).and (generic_zone holds))).exists
  obtain ⟨U, u, r, r0, siegel⟩ := siegel (ε := s.unit * (w ^ (2 * m) * β) * (ε / 2)) X (fun j => ⟨subset_inter (stock j).1 fun _ i => ((fine j).1 i).2, fun z i =>
    ⟨⟨(stock j).2 i, dom z (set_anti A pμ.le (zero j z i).2.1)⟩, (fine j).2 i⟩⟩) pd loss (fun j => by
      grw [show X.rim j = c from Finset.mem_singleton.1 (X.node j).1.2, unit, (share j).2]; field_simp; simp) (by positivity)
  have piece (j) : Interior A' (coords m) (X.piece j) :=
    ⟨ν, ν0, (X.affinoid j).bounded, 1, one_pos, fun z i => ⟨wide (set_anti A (by linarith) (zero j z i).2.1), (zero j z i).2.2⟩⟩
  refine ⟨1, one_pos, ((finite_Iic n).eventually_all.2 fun j _ => (int j).eventually).mono fun _ sub Y l hY R _ _ dZ => ?_⟩
  filter_upwards [(finite_Iic n).eventually_all.2 fun j i => bound j i Y ((sub j i).trans l) R dZ, eventually_leaves u, of_radius (Ioo_mem_nhdsGT r0),
    eventually_all.2 fun j => eventually_region (piece j) ((N + 1) * Θ)] with t bound supp rad reg S sol
  obtain ⟨p, proj, off, rank, confined⟩ := siegel (s := 0) (R.isSwap.left.union R.isSwap.right) dZ R.isSwap.disjoint (R.sites.trans R.subset) R.proj
    (R.on_cut.mono (sdiff_subset_sdiff_right R.sites)) sol.cut sol.new sol.off fun j =>
      ⟨(sol.isSection.near _ (reg j).1 (X.affinoid j)).mono le_rfl fun _ _ => Leaf.negPower_anti (by linarith [(reg j).2, t.plan.depth_pos]),
        (sol.le.onto (reg j).1).weaken fun z i => by rw [(zero j z i).1]⟩
  refine ⟨p, proj, off, rank.trans ?_, fun j i θ hθ x home mem Λ inst => le_of_eq_of_le ?_ ((bound j i (sol.smul proj.deep off) supp.1 rad.2.le pd ?_
    (fun t i z j => ?_) θ hθ x home ⟨mem.1, mem.2.1⟩ Λ inst).trans
    (mul_le_mul_of_nonneg_left (by have := hθ.1; grw [min_le_left]) (mul_pos R.pos t.fractionData.rank_pos).le))⟩
  · have one := one_le_pow₀ (n := 2 * m + 1) (show 1 ≤ (1 + η) * (1 + η) by nlinarith)
    have : (Q.new.rank - max α 0) * ((1 + η) * (1 + η)) ^ (2 * m + 1) + ε / 2 ≤ Q.new.rank - α + ε := by nlinarith [le_max_left α 0, le_max_right α 0, Q.new.rank_le_one]
    have := R.pos
    grw [← ‹_ ≤ Q.new.rank - α + ε›, unit, Finset.sum_singleton, volume_girth]; exact le_of_eq (by ring)
  · congr 2; simp only [level, map_add, map_smul, smul_eq_mul]; linear_combination -k * mem.2.2
  · rintro (x | x) i; exacts [by simp only [girth, Sum.elim]; gcongr; nlinarith, by simp [girth, show x = c by simpa [Leaf.sides] using i]; nlinarith]
  obtain ⟨g, j', -, core⟩ := X.exists_mem_core pd (by linarith [i.1]) 1 j
  have := (zero j' _ core.1).1; have o := (X.affinoid j').bounded.log_ne core.1
  rw [level_eq o, weight_smul, ← level_eq (by simpa using o)] at this
  exact this ▸ confined t i z j

end SteinbergForms.Filling.Chow
