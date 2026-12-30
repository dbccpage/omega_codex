import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.DiagonalSchwarz.ProductReadings

noncomputable section
namespace SteinbergForms.Filling.Cells
open GaussianFoundations Maass RankTwoForms ValuedField Filter Set Topology MeasureTheory MulOpposite SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergForms.Leaf.Potential (lg)
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop
open SteinbergRankThree.Half (Cl)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Local (p_pos p_rpow_pos p_rpow_le)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G]

omit [SteinbergRankThree.Datum] [MeasureSpace G] in
theorem exists_chain [IsTopologicalGroup G] (N : ℕ) {O : Set G} (h : O ∈ 𝓝 1) : ∃ U : Set G, IsOpen U ∧ 1 ∈ U ∧ U * (U⁻¹ * U) ^ N ⊆ O := by
  induction N generalizing O with
  | zero => exact (mem_nhds_iff.1 h).imp fun _ k => ⟨k.2.1, k.2.2, by simpa using k.1⟩
  | succ N I =>
    obtain ⟨V, a, b, l⟩ := exists_open_nhds_one_mul_subset h
    obtain ⟨⟨U, u, i, x⟩, W, w, j, y⟩ := And.intro (I (a.mem_nhds b)) (exists_open_nhds_one_mul_subset (a.mem_nhds b))
    refine ⟨_, u.inter (w.inter w.inv), by simp [i, j], ?_⟩
    rw [pow_succ, ← mul_assoc]
    exact (mul_subset_mul (.trans (by gcongr <;> simp) x) (.trans (mul_subset_mul (fun _ m => by simpa using m.2.2) fun _ m => m.2.1) y)).trans l

omit [SteinbergRankThree.Datum] [TopologicalSpace G] [MeasureSpace G] in
theorem smul_subset_of_meets {a k g : G} {U V : Set G} (x : a ∈ k • V) (y : a ∈ g • U) : g • U ⊆ k • (V * (U⁻¹ * U)) := by
  rw [mem_smul_set_iff_inv_smul_mem] at x y
  exact smul_set_subset_iff.2 fun u m => ⟨_, mul_mem_mul x (mul_mem_mul (inv_mem_inv.2 y) m), by simp [mul_assoc]⟩

omit [SteinbergRankThree.Datum] in
theorem Support.smul_step {ε} (A : Support G ε) {g k : G} (m : k ∈ g • A.core) : k • A.step ⊆ g • A.supp := smul_set_subset_iff.2 fun _ u =>
  ⟨_, A.subset (mul_mem_mul (mul_mem_mul A.one_mem_step A.one_mem_step) (mul_mem_mul (mem_smul_set_iff_inv_smul_mem.1 m) u)), by simp [mul_assoc]⟩

omit [SteinbergRankThree.Datum] in
theorem Support.smul_mid {ε} (A : Support G ε) {g k : G} (m : k⁻¹ * g ∈ A.step) : k • (A.core * A.step) ⊆ g • A.supp := smul_set_subset_iff.2 fun _ u =>
  ⟨_, A.subset (mul_mem_mul (mul_mem_mul A.one_mem_step (A.inv_step.le (inv_mem_inv.2 m))) u), by simp [mul_assoc]⟩

omit [SteinbergRankThree.Datum] in
theorem exists_translates (F : Finset Γ) {E : Set Γ} (f : E.Finite) :
    ∃ H : Set Γ, H.Finite ∧ 1 ∈ H ∧ ↑F ⊆ H ∧ ∀ η ∈ E, ∀ γ ∈ F, η ∈ H ∧ γ * η ∈ H ∧ ∀ ξ ∈ F, γ * η * ξ⁻¹ ∈ H :=
  have g := F.finite_toSet
  ⟨_, (g.union (f.union ((g.mul f).union ((g.mul f).mul g.inv)))).insert 1, .inl rfl, fun _ m => .inr (.inl m), fun _ a _ b =>
    ⟨by simp [a], by simp [mul_mem_mul (s := F) b a], fun _ c => by simp [mul_mem_mul (mul_mem_mul (s := F) b a) (inv_mem_inv.2 (Finset.mem_coe.2 c))]⟩⟩

theorem finite_meets (L : Setting K (m + 1) Γ G) {B : Set (Pt (m + 1))} (h : Leaf.Bounded B) :
    {η | (L.window ∩ L.toG η • L.window).Nonempty ∧ (B ∩ L.toSL η • B).Nonempty}.Finite := by
  obtain ⟨_, C, c, k⟩ := And.intro L.topGroup (h.exists_isCompact h)
  refine (L.proper (L.isCompact_window.mul L.isCompact_window.inv) c).subset ?_
  rintro η ⟨⟨_, a, u, b, rfl⟩, _, x, z, y, rfl⟩
  exact ⟨⟨_, subset_closure a, _, inv_mem_inv.2 (subset_closure b), by simp⟩, k _ z y x⟩

theorem diagonal (two : 2 ≤ m) (L : Setting K (m + 1) Γ G) (v : Leaf.Vertex m) (A₀ : Leaf.Annulus) {V₀ : Finset Rim} (ne : V₀.Nonempty) {W}
    {Y : Set (Pt (m + 1))} (b : Clear W Y) (F : Finset Γ) {D : Divisor (m + 1)} (poles : HasPoles W D) (nef : 0 ≤ Divisor.deg D) {μ slack l s δ : ℝ}
    (pμ : 0 < μ) (pk : 0 < slack) (hl : l ∈ Ioo 0 1) (ps : 0 < s) (pδ : 0 < δ) :
    ∃ B ⊇ Y, Clear W B ∧ ∃ d₀ > 0, ∀ P : CellParameters G, P.radius ≤ d₀ → s ∈ Icc (2 * P.loss) P.depth → ∃ U ∈ 𝓝 (1 : G), ∀ᶠ S in thin,
      ∀ A V β (d : Side → ℝ), Filling.Suits A₀ V₀ μ A V β → (∀ k, 0 < d k) → (∀ k ∈ sides V, Sum.elim (Divisor.deg D) β k + slack ≤ l * d k) →
        ∀ (E : Discs S), ∀ r ∈ Ioc 0 E.outer, ∃ ρ > 0, ∀ᶠ X in L.long v V,
          (∀ j, X.leaves j ⊆ (X.point j).1 • U ∧ ∀ z ∈ X.piece j, z ∈ above A Y ∧ apart (X.point j).2 z ≤ ρ) →
            ∀ {L' T Z g y e π} (Φ : Twin L L' P E T B A y (v.bound D β) μ s) (R : X.Jets d T e π), Stage.Swap T Z g → Φ.Listed g F r R →
              Φ.Vanishes g F r Y U (5 * P.loss + δ) := by
  obtain ⟨_, _⟩ := And.intro L.topGroup L.borel
  obtain ⟨t, ⟨pt, t₁⟩, -, t₂⟩ := (Eventually.and (Ioo_mem_nhdsGT one_pos) (Ioo_mem_nhdsGT (half_pos pδ))).exists
  have pc := half_pos (half_pos (mul_pos (sub_pos.2 hl.2) pt))
  obtain ⟨N, many⟩ := exists_nat_ge (s / ((1 - l) * t / 2 / 2))
  choose! next big clear gain using fun Y => exists_gains (Y := Y) two L v A₀ ne poles nef pμ pk hl ps pt
  obtain ⟨Y₀, y₀, c₀, -, w₀⟩ := b.exists_within
  obtain ⟨Z, z₀, zs⟩ : ∃ Z : ℕ → Set _, Z 0 = Y₀ ∧ ∀ i, Z (i + 1) = next (Z i) := ⟨Nat.rec Y₀ fun _ => next, rfl, fun _ => rfl⟩
  subst z₀
  have cl (i) : Clear W (Z i) := i.rec c₀ fun i h => zs i ▸ clear _ h
  have mono : Monotone Z := monotone_nat_of_le_succ fun i => zs i ▸ big _ (cl i)
  replace y₀ : Y ⊆ Z N := subset_trans y₀ (mono N.zero_le)
  obtain ⟨H, fin, one, sub, closed⟩ := exists_translates F (finite_meets L (cl N).1)
  obtain ⟨B, top, c, fx, w⟩ := ((cl N).smul (fin.image L.toSL)).exists_within
  obtain ⟨d₀, pd, w⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (w₀.and w)
  replace top : Y ⊆ B := fun z m => top ⟨_, ⟨1, one, rfl⟩, z, y₀ m, by simp⟩
  refine ⟨B, top, c, d₀, pd, fun P small ⟨s₁, s₂⟩ => ?_⟩
  obtain ⟨⟨w₀, w⟩, _, U, u, u₁, chain⟩ := And.intro (w ⟨P.radius_pos, small⟩) (And.intro P.loss_pos (exists_chain N P.leaves.step_mem))
  obtain ⟨ε, pε, eε⟩ : ∃ ε > 0, (5 * N + 6) * ε = P.loss := ⟨P.loss / (5 * N + 6), by positivity, by field_simp⟩
  obtain ⟨d₁, near, p₁⟩ := ((fin.eventually_all.2 fun γ _ => smul_near (L.toSL γ) P.radius_pos).and self_mem_nhdsWithin).exists
  refine ⟨U, u.mem_nhds u₁, ?_⟩
  filter_upwards [(finite_Iio N).eventually_all.2 fun i _ => gain _ (cl i), eventually_tubes c.1 (fin.image L.toSL) s pε P.radius_pos,
    eventually_tubes c.1 finite_empty 0 one_pos p₁] with S gain tubes thin A V β d su pos thick E r pr
  obtain ⟨ρ, r₁, r₂, pρ⟩ := ((fin.eventually_all.2 fun γ _ => smul_near (L.toSL γ) tubes.wide.1).and ((base_near b.1.tame pr.1).and self_mem_nhdsWithin)).exists
  obtain ⟨ht, bound⟩ := eventually_bound (L := L) (v := v) (V := V) D β
  refine ⟨ρ, pρ, ?_⟩
  filter_upwards [(finite_Iio N).eventually_all.2 fun i l => gain i l A V β d su pos thick, bound, (tendsto_loss d).eventually_le_const pc]
    with X gain bound loss fine L' T Q g y e π Φ R sw list x x' i win ⟨γ, j, x₁, x₂⟩ r' pr' t' le
  have pΨ (z) (m : z ∈ above A B) : 0 < v.bound D β z := let ⟨_, p, l⟩ := c.zone; let ⟨_, q, k⟩ := Grids.above_bound (A := A) (v := v) (β := β) poles p; q.trans_le (k z (l A m))
  have h : Scene (Φ.pair sw) S B (Z N) H A y (v.bound D β) r μ s ε P.radius :=
    ⟨_, _, _, _, _, Φ.centre, Φ.left, Φ.weighted sw, Φ.deep_coef, Φ.nonneg, c.1, fx, pΨ,
      fun z m => by have := Φ.deep z m; rw [← pw_neg_lg_of_pos (pΨ z m), ← pw_add, negPower_le_negPower] at this; linarith,
      ⟨pr.1, pr.2.trans E.outer_le⟩, fin, one, tubes, w, fun γ g z m t w i => near γ g z w (thin.small z m t w i),
      fun k γ z a w b c d => (Φ.le k γ z a w b c).2 (d.trans pr.2)⟩
  have f : Scene.IsFine (Φ.pair sw) S B H A y (v.bound D β) r X d e := ⟨pos, list.1, fun j z m => above_mono top ((fine j).2 z m).1, fun j z m => by
    obtain ⟨i, l⟩ := (fine j).2 z m
    refine ⟨?_, fun η g => ⟨by rw [Grids.bound_smul v (b.1.tame.log_ne i.1), bound j z m, bound j _ (X.point_mem j).2], r₁ η g _ _ l⟩⟩
    obtain rfl | ⟨c, rfl⟩ := Φ.centre.cases; exacts [r₂ z i.1 _ (apart_rev l), by simpa using pr.1.le]⟩
  have grow : Monotone fun i : ℕ => U * (U⁻¹ * U) ^ i := fun _ _ l => mul_subset_mul_left (Set.pow_subset_pow_right ⟨1, by simpa, 1, u₁, mul_one 1⟩ l)
  have z : 0 ≤ N * ε := by positivity
  refine Twin.lowAt h (τ := s - P.loss + 2 * ε + N * (5 * ε)) (Y := Z 0) (sub j) x₁ x₂ (y₀ i) u u₁ (by simpa using (grow N.zero_le).trans chain) pr' (by linarith) (by linarith)
    (by linarith) (fun z m => (le z m).imp_left (⟨w₀.mem i m.1, ·⟩)) fun k m => ?_
  refine ((h.iterate (Y := Z) (Z := fun i => k • (U * (U⁻¹ * U) ^ i)) (τ := s - P.loss + 2 * ε) (s' := s - 5 * P.loss) R f (sub j)
    (fun _ => (u.mul_right.smul k).measurableSet) ((P.leaves.isOpen_step.mul_left (s := P.leaves.core)).smul (L.toG γ * k)).measurableSet
    (fun _ _ l => smul_set_mono (grow l)) ((smul_set_mono chain).trans ((P.leaves.smul_step m).trans win)) (by simpa using ⟨1, u₁⟩) (fun _ l => mono l) ps.le (by linarith)
    (by linarith) (by linarith) ⟨pt, t₁.le⟩ ⟨mul_nonneg (Finset.sum_nonneg fun k _ => (pos k).le) (by positivity), loss⟩ (by nlinarith [hl.1])
    ((div_le_iff₀ pc).1 many) (fun i l => zs i ▸ gain i l) fun i l η c ⟨a, a₁, a₂⟩ b => ?_).filter_mono (Pair.shadow_mono (by simp))).mp
      ((Pair.eventually_pos _).mono fun _ p k => k.mono p tubes.thick_pos .rfl)
  obtain ⟨g₁, g₂, g₃⟩ := closed η ⟨⟨a, win (P.leaves.smul_step m (smul_set_mono ((grow l.le).trans chain) a₁)), smul_set_mono (X.leaves_subset c) a₂⟩,
    b.mono (inter_subset_inter_right _ (smul_set_mono fun z m => y₀ ((fine c).2 z m).1.1))⟩ γ j
  have this : L.toG η • (X.point c).1 • U ⊆ k • (U * (U⁻¹ * U) ^ (i + 1)) := by
    rw [pow_succ, ← mul_assoc, smul_smul]; exact smul_subset_of_meets a₁ (smul_smul (L.toG η) _ U ▸ smul_set_mono (fine c).1 a₂)
  refine ⟨g₁, (smul_set_mono (fine c).1).trans this, (list.low h f (by linarith) s₂ (by linarith) (y₀ ((fine c).2 _ (X.point_mem c).2).1.1) g₂
    fun γ m => ⟨sub m, g₃ γ m⟩).of_le (P.leaves.smul_mid ?_) (by rw [map_mul, mul_smul])⟩
  simpa [mem_smul_set_iff_inv_smul_mem, mul_assoc] using smul_set_mono ((grow l).trans chain) (this (smul_mem_smul_set (smul_mem_smul_set u₁)))

end SteinbergForms.Filling.Cells
