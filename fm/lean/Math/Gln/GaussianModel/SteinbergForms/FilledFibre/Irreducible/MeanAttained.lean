import Gln.GaussianModel.SteinbergForms.FilledFibre.GenericPoints.MeanBound
import Gln.GaussianModel.SteinbergForms.FilledFibre.Irreducible.Level
import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.OneStage

noncomputable section
namespace SteinbergForms.Filling.Irreducible
open GaussianFoundations Maass RankTwoForms Filter Topology Set MeasureTheory
open SteinbergRankThree (AdicField)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Pt Setting Rim Roots)
open SteinbergForms.Leaf.Potential (fine around)
open Cells (apart)
open Typical (Tiling nodeTiling)
open Stokes (gauss)
open Stokes.Make (lists)
open Chow (HasFlatMinorants analyticOn weak)
open scoped MatrixGroups Pointwise SteinbergForms.Filling.Typical NNReal
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G]
  [MeasureSpace G] {L : Setting K (m + 1) Γ G} {B D Y : Set (Pt (m + 1))} {U : Set G} {r ε H : ℝ} {𝒱 : Set (Set (Pt (m + 1)))}

variable (L Y U r ε) in
def Even (F : G × Pt (m + 1) → ℝ) : Prop := ∀ x y γ, x.2 ∈ Y → y.2 ∈ Y → (L.toG γ * x.1)⁻¹ * y.1 ∈ U → apart y.2 (L.toSL γ • x.2) ≤ r → |F y - F x| ≤ ε

theorem eventually_moved (b : Leaf.Bounded Y) : ∀ᶠ r in 𝓝[>] 0, ∀ᶠ δ in 𝓝[>] 0, ∀ z ∈ Y, ∀ w ∈ Y, ∀ (γ : SL(m + 1, ℚ_[ℓ])) x,
    apart z (γ • w) ≤ r → apart x w ≤ δ → apart z (γ • x) ≤ r := by
  filter_upwards [Cells.tame_thick b.tame, self_mem_nhdsWithin] with r t p
  obtain ⟨C, c, h⟩ := b.exists_isCompact (Cells.bounded_of_tame t)
  filter_upwards [Stage.Making.moves_near c p] with δ k z a w b γ x u v using Cells.apart_trans u (k γ (h γ w b ⟨z, a, u⟩) _ _ ((Cells.apart_comm ..).trans_le v))

theorem smul_mem_tube {v R} {X : Leaf.Grid (m := m) v R} {u : X.Node} {s t z} (h : z ∈ u.tube s t) (γ : SL(m + 1, ℚ_[ℓ])) : γ • z ∈ u.tube s t :=
  ⟨by simpa using h.1, fun i => (u.dist_smul h.1 ..).trans_le (h.2 i)⟩

theorem exists_schwarz (c : Rim) (b : Leaf.Bounded B) (bY : Leaf.Bounded Y) (DY : D ⊆ Y) (f : 𝒱 ∈ fine B) {ρ δ : ℝ} (ρ0 : 0 < ρ) (δ0 : 0 < δ) (ε0 : 0 < ε) (H0 : 0 < H) :
    ∃ s > (0 : ℝ), ∃ T ∈ ((gauss m).over c).generic, ∃ n, ∀ Φ : Pt (m + 1) → ℝ, (∀ V ∈ 𝒱, V ⊆ D ∧ Leaf.Potential.NearPsh V Φ ε) → (∀ z ∈ D, Φ z ≤ H) →
      ∀ X : Leaf.Grid (gauss m) {c}, n ≤ X.count → ∀ p (S : Finset _), ρ * Fintype.card (Leaf.Colour m → Fin X.count) ≤ S.card → ∀ a ≥ 0,
        (∀ u ∈ S, ∃ w ∈ Y ∩ Leaf.Grid.Node.tube (X := X) (⟨c, by simp⟩, p, u) s s, ∀ z ∈ D, ∀ γ : SL(m + 1, ℚ_[ℓ]), apart z (γ • w) ≤ δ → Φ z ≤ a) →
          ∀ x ∈ B ∩ T, Φ x ≤ a + 3 * ε := by
  obtain ⟨s, s0, orbit⟩ := ((tendsto_ratCast_atTop_iff.2 tendsto_id).eventually ((eventually_gt_atTop 0).and (Leaf.Grid.Node.eventually_orbit (gauss m) {c} bY δ0))).exists
  obtain ⟨T, gen, n, dense⟩ := eventually_dense' (V := {c}) (gauss m) c b f s0 ρ0 (div_pos ε0 H0)
  refine ⟨_, s0, T, gen, n, fun Φ psh top X l p S many a a0 low x i => ?_⟩
  obtain ⟨V, v, -, i, h⟩ := dense X (by simp) l p S many x i
  obtain ⟨sub, ψ, psh, e⟩ := psh V v
  have := h ψ (a + ε) (a + ε + H) psh (by linarith) (fun z i => by linarith [neg_le_of_abs_le (e z i), top z (sub i)]) fun u m z ⟨i, t⟩ => by
    obtain ⟨w, k, l⟩ := low u m
    obtain ⟨γ, o⟩ := orbit _ z ⟨DY (sub i), t⟩ w k
    linarith [neg_le_of_abs_le (e z i), l z (sub i) γ o]
  rw [add_sub_cancel_left, div_mul_cancel₀ _ H0.ne'] at this; linarith [le_of_abs_le (e x i)]

omit [SteinbergRankThree.Datum] in
theorem markov {J : Type} [Fintype J] {p f : J → ℝ} {a : ℝ} (p0 : ∀ j, 0 ≤ p j) (p1 : ∑ j, p j = 1) (f0 : ∀ j, 0 ≤ f j) (l : a ≤ H) :
    a - ∑ j, p j * f j ≤ (∑ j with f j ≤ a, p j) * H := by
  conv_lhs => rw [← one_mul a, ← p1, Finset.sum_mul, ← Finset.sum_sub_distrib]
  rw [Finset.sum_filter, Finset.sum_mul]; exact Finset.sum_le_sum fun j _ => by split <;> nlinarith [p0 j, f0 j]

theorem generic_dist (c : Rim) (x) : ∀ᶠ y in Chow.generic c, ‖y - x‖₊ = c.size x := mem_iInf_of_mem x (mem_principal_self _)

theorem size_of_lt {c : Rim} {x y} (h : c.size y < ‖y - x‖₊) : c.size x = ‖y - x‖₊ := by
  obtain ⟨a, b⟩ := max_lt_iff.1 h
  rw [Rim.size, Stokes.Make.nn_comm, Leaf.nn_eq_of_lt (a := y - x) (b := c.centre - x) (by simpa), max_eq_left b.le]

variable [MeasurableSpace SL(m + 1, ℚ_[ℓ])] [BorelSpace SL(m + 1, ℚ_[ℓ])] [BorelSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G]
  [(volume : Measure G).IsHaarMeasure] (μ : Measure SL(m + 1, ℚ_[ℓ])) [μ.IsHaarMeasure] (T : Tiling (L.toG.prod L.toSL).range)

variable (Y U r) in
def Samples (A : Tiling (L.toG.prod L.toSL).range) (p : A.J → G × Pt (m + 1)) (z : Pt (m + 1)) : Prop :=
  ∀ k, ∀ x ∈ A.cell k, x.2 • z ∈ Y ∧ (p k).2 ∈ Y ∧ (p k).1⁻¹ * x.1 ∈ U ∧ apart (p k).2 (x.2 • z) ≤ r

theorem exists_compare (b : Leaf.Bounded Y) (u : U ∈ 𝓝 1) (p : 0 < r) : ∃ N ∈ 𝓝 1, ∃ δ > 0, ∀ A p w B q z, Samples Y N δ A p w → Samples Y N δ B q z →
    (∀ k, B.cell k ⊆ T.hull) → ∀ γ : SL(m + 1, ℚ_[ℓ]), apart z (γ • w) ≤ δ → ∀ F, Even L Y U r ε F →
      |Tiling.mean (Γ := (L.toG.prod L.toSL).range) B (volume.prod μ) (F ∘ q) - Tiling.mean (Γ := (L.toG.prod L.toSL).range) A (volume.prod μ) (F ∘ p)| ≤ ε := by
  obtain ⟨N, n, div⟩ := exists_nhds_split_inv u
  obtain ⟨s, h, s0, sr⟩ := ((eventually_moved b).and (Ioo_mem_nhdsGT p)).exists
  obtain ⟨δ, h, move, δ0, δs⟩ := (h.and ((Stage.Making.moves_near (T.compact.image continuous_snd) s0).and (Ioo_mem_nhdsGT s0))).exists
  refine ⟨N, n, δ, δ0, fun A p w B q z a b sub γ d F even => ?_⟩
  have key (j k x) (i : x ∈ A.cell j) : ∀ g ∈ (L.toG.prod L.toSL).range, g * x * (1, γ⁻¹) ∈ B.cell k → |F (q k) - F (p j)| ≤ ε := by
    rintro _ ⟨g, rfl⟩ l
    obtain ⟨⟨a₁, a₂, a₃, a₄⟩, -, b₂, b₃, b₄⟩ := And.intro (a j x i) (b k _ l)
    refine even _ _ g a₂ b₂ (by simpa [div_eq_mul_inv, mul_assoc] using div _ a₃ _ b₃) ((h _ b₂ _ a₁ _ _ (Cells.apart_trans (b₄.trans δs.le) ?_) a₄).trans sr.le)
    simpa [mul_smul] using move _ ⟨_, sub k l, rfl⟩ _ _ d
  rw [← B.mean_right _ (1, γ⁻¹), abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add', ← Tiling.mean_add, ← Tiling.mean_add]
  exact ⟨Tiling.mean_le _ _ _ fun k j x i g m l => sub_le_iff_le_add'.1 (le_of_abs_le (key j k _ l g⁻¹ (inv_mem m) (by rwa [inv_mul_cancel_left]))),
    Tiling.mean_le _ _ _ fun j k x i g m l => sub_le_iff_le_add'.1 (abs_sub_le_iff.1 (key j k x i g m l)).2⟩

theorem exists_sheets (b : Leaf.Bounded Y) (DY : D ⊆ Y) (hull : ∀ x ∈ T.hull, ∀ z ∈ D, x.2 • z ∈ Y) (u : U ∈ 𝓝 1) (p : 0 < r) :
    ∃ (A : Tiling (L.toG.prod L.toSL).range) (c : A.J → _), (∀ k, c k ∈ T.hull) ∧ ∃ δ > 0,
      let Φ (F : G × Pt (m + 1) → ℝ) (z) := A.mean (volume.prod μ) fun k => F ((c k).1, (c k).2 • z)
      (∀ F, Even L Y U r ε F → ∀ w ∈ D, ∀ z ∈ D, ∀ γ : SL(m + 1, ℚ_[ℓ]), apart z (γ • w) ≤ δ → |Φ F z - Φ F w| ≤ ε) ∧
        ∀ R, ∀ᶠ X in lists L R, (∀ j, X.piece j ⊆ Y) → ∀ F, Even L Y U r ε F → ∀ j, ∀ w ∈ X.piece j, ∀ z ∈ D, ∀ γ : SL(m + 1, ℚ_[ℓ]), apart z (γ • w) ≤ δ →
          |Φ F z - (nodeTiling X j).mean (volume.prod μ) fun k => F (X.point k)| ≤ ε := by
  obtain ⟨N, n, s, s0, compare⟩ := exists_compare (ε := ε) μ T b u p
  obtain ⟨A, c, sub, near⟩ := T.exists_fine (R := fun x y => x.1⁻¹ * y.1 ∈ N ∧ ∀ z ∈ D, apart (x.2 • z) (y.2 • z) ≤ s) fun x => by
    have := (continuous_snd.tendsto x).eventually <| eventually_prod_principal_iff.1 <|
      Leaf.Potential.tight_smul (b.subset DY) x.2 (preimage_mem_comap (Metric.closedBall_mem_nhds _ s0))
    filter_upwards [this.prod_mk this, nhds_prod_eq.ge ((by fun_prop : Continuous fun p : (G × SL(m + 1, ℚ_[ℓ])) × G × SL(m + 1, ℚ_[ℓ]) => p.1.1⁻¹ * p.2.1).tendsto' (x, x) 1
      (inv_mul_cancel _) n)] with p h k
    exact ⟨k, fun z m => Cells.apart_trans ((Cells.apart_comm ..).trans_le (mem_closedBall_zero_iff.1 (h.1 z m))) (mem_closedBall_zero_iff.1 (h.2 z m))⟩
  have samples (z) (m : z ∈ D) : Samples Y N s A (fun k => ((c k).1, (c k).2 • z)) z :=
    fun k x i => have h := ((near k).2 x i).2; ⟨hull x (sub k i) z m, hull _ (near k).1 z m, h.1, h.2 z m⟩
  obtain ⟨δ, h, δ0, δs⟩ := ((eventually_moved b).and (Ioo_mem_nhdsGT s0)).exists
  obtain ⟨η, h, η0, ηs⟩ := (h.and (Ioo_mem_nhdsGT s0)).exists
  refine ⟨A, c, (near · |>.1), δ, δ0, fun F e w a z b γ d => compare _ _ _ _ _ _ (samples w a) (samples z b) sub γ (d.trans δs.le) F e, fun R => ?_⟩
  filter_upwards [Stokes.Make.eventually_fine n η0] with X fine mem F e j w a z b γ d
  exact compare (nodeTiling X j) (X.point ·) (X.point j).2 _ _ _ (fun k x i => ⟨mem _ i.2, mem _ (X.point_mem _).2, mem_smul_set_iff_inv_smul_mem.1 ((fine _).1 i.1).2,
    le_trans ((fine _).2 i.2) ηs.le⟩) (samples z b) sub γ ((h z (DY b) w (mem j a) γ _ d ((fine j).2 a)).trans δs.le) F e

include μ in
set_option maxHeartbeats 600000 in
theorem eventually_fibres {O} (stock : Stokes.Make.Stock L O) {A : Leaf.Annulus} {ν c} (holds : A.Holds ν c) (bY : Leaf.Bounded Y) (near : D ∈ around B) (DY : D ⊆ Y)
    (hull : ∀ x ∈ T.hull, ∀ z ∈ D, x.2 • z ∈ Y) (gen : ∀ c, A.Holds ν c → ∀ᶠ z in ((gauss m).over c).generic, ∃ γ : SL(m + 1, ℚ_[ℓ]), γ • z ∈ B)
    (charts : 𝒱 ∈ fine Y) (u : U ∈ 𝓝 1) (r0 : 0 < r) (ε0 : 0 < ε) (H0 : 0 < H) : ∀ᶠ X in lists L {c}, (∀ j, X.piece j ⊆ Y) → ∀ F, Even L Y U r ε F →
      (∀ x, x.2 ∈ Y → F x ∈ Icc 0 H) → (∀ V ∈ 𝒱, V ⊆ Y → ∀ g, ∃ ψ, HasFlatMinorants (analyticOn V) (weak (analyticOn V)) ψ ∧ ∀ z : V, |F (g, z) - ψ z| ≤ ε) →
      ∀ᶠ y in Chow.generic c, ∀ᶠ r in 𝓝[>] 0, ∀ c' : Rim, c'.size y ≤ r → ∀ᶠ X' in lists L {c'}, (∀ j, X'.piece j ⊆ Y) →
        ∑ j, X.share (X.leaves j) * F (X.point j) ≤ ∑ j, X'.share (X'.leaves j) * F (X'.point j) + 11 * ε := by
  classical
  have BD := Leaf.Potential.subset_of_around near
  have b := bY.subset (BD.trans DY)
  obtain ⟨S, pt, hS, δ, δ0, inv, nodes⟩ := exists_sheets (ε := ε) μ T bY DY hull u r0
  obtain ⟨t, -, ht, -, cov⟩ := Leaf.Potential.exists_cover b ((Leaf.Potential.fine_subset near).and (Limit.fine_smul (p := (· ∈ 𝒱)) b (T.compact.image continuous_snd)
    (Leaf.Potential.fine_mono (smul_subset_iff.2 (forall_mem_image.2 fun x m z i => hull x m z (BD i))) charts)))
  choose s s0 P hP n schwarz using fun c => exists_schwarz c b bY DY (Chow.fine_around cov) (lt_min one_pos (div_pos ε0 H0)) δ0 ε0 H0
  have count (R) (n : ℕ) : ∀ᶠ X in lists L R, n < X.count := Stokes.Make.lists_le <| (Setting.tendsto_depth.eventually_le_const (Nat.one_div_pos_of_nat (n := n))).mono fun X h => by
    have := X.count_pos
    grw [← Nat.le_add_left 1, Nat.cast_one, one_div_le_one_div (by positivity) (by positivity)] at h; exact_mod_cast h
  have good (R : Finset Rim) (h : ∀ c ∈ R, A.Holds ν c) : ∀ᶠ X in lists L R, ∀ j, ∀ z ∈ X.piece j, ∃ γ : SL(m + 1, ℚ_[ℓ]), γ • z ∈ B ∩ P (X.rim j) :=
    Stokes.Make.lists_le <| (Setting.eventually_class fun c m => (gen c (h c m)).and (hP c)).mono fun X h j z m =>
      have k := X.mem_class m
      (h _ z k).1.imp fun γ b => ⟨b, (h _ _ ⟨by simpa using k.1, fun i => ((X.node j).dist_smul k.1 γ i).trans_lt (k.2 i)⟩).2⟩
  have share {c} (X : L.Listing (gauss m) {c}) : (∀ j, 0 ≤ X.share (X.leaves j)) ∧ ∑ j, X.share (X.leaves j) = 1 :=
    ⟨fun _ => by have := X.covolume_pos; unfold Setting.Listing.share; positivity, by simpa using X.sum_share 1⟩
  filter_upwards [nodes {c}, good {c} (by simpa)] with X node typical mem F even bd psh
  obtain ⟨Φ, eΦ⟩ : ∃ Φ : Pt (m + 1) → ℝ, ∀ z, (S.mean (volume.prod μ) fun k => F ((pt k).1, (pt k).2 • z)) = Φ z := ⟨_, fun _ => rfl⟩
  have psh (W) : (∃ V' ∈ around W, ∃ V ∈ t, V' ⊆ V) → W ⊆ D ∧ Leaf.Potential.NearPsh W Φ ε := by
    rintro ⟨_, a, V, m, l⟩; replace a := mem_of_superset a l
    have WV := Leaf.Potential.subset_of_around a
    obtain ⟨-, VD, chart⟩ := ht V m
    choose ψ h e using fun k => psh _ (chart _ ⟨_, hS k, rfl⟩) (smul_set_subset_iff.2 fun z i => hull _ (hS k) z (VD i)) (pt k).1
    refine ⟨WV.trans VD, fun z => if m : z ∈ V then S.mean (volume.prod μ) (ψ · ⟨_, smul_mem_smul_set m⟩) else 0, HasFlatMinorants.psh (by
      simpa [Tiling.mean] using HasFlatMinorants.sum .univ fun k _ => ((h k).smul (pt k).2 fun _ => smul_mem_smul_set).const_mul (S.weight_nonneg (volume.prod μ) k)) a, fun z i => ?_⟩
    simp only [dite_eq_left (WV i), ← eΦ, abs_sub_le_iff, sub_le_iff_le_add', ← Tiling.mean_add] at e ⊢
    exact ⟨S.mean_mono _ fun k => (e k ⟨_, smul_mem_smul_set (WV i)⟩).1, S.mean_mono _ fun k => (e k ⟨_, smul_mem_smul_set (WV i)⟩).2⟩
  replace schwarz (c) := schwarz c Φ psh fun z i => (eΦ z).ge.trans ((S.mean_mono _ fun k => (bd _ (hull _ (hS k) z i)).2).trans (S.mean_const ..).le)
  have top : ∑ j, X.share (X.leaves j) * F (X.point j) ≤ H :=
    (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (bd _ (mem j (X.point_mem j).2)).2 ((share X).1 j)).trans (by rw [← Finset.sum_mul, (share X).2, one_mul])
  have total := Typical.sum_nodes μ X (F <| X.point ·)
  generalize ∑ j, X.share (X.leaves j) * F (X.point j) = M at top total ⊢
  by_contra bad
  have fibre (c') (h : ¬∀ᶠ X in lists L {c'}, (∀ j, X.piece j ⊆ Y) → M ≤ ∑ j, X.share (X.leaves j) * F (X.point j) + 11 * ε) :
      10 * ε ≤ M ∧ ∀ z ∈ B ∩ P c', Φ z ≤ M - 9 * ε + 3 * ε := by
    obtain ⟨X, h, node, count⟩ := ((not_eventually.1 h).and_eventually ((nodes _).and (count _ (n c')))).exists
    push Not at h; obtain ⟨mem, lt⟩ := h
    have pos (j) := (bd _ (mem j (X.point_mem j).2)).1
    have := Finset.sum_nonneg (s := .univ) fun j _ => mul_nonneg ((share X).1 j) (pos j)
    have k := markov (a := M - 10 * ε) (H := H) (share X).1 (share X).2 (fun j => ((nodeTiling X j).mean_const (volume.prod μ) 0).ge.trans (Tiling.mean_mono _ _ (pos ·.1))) (by linarith)
    rw [Typical.sum_nodes μ X (F <| X.point ·)] at k
    obtain ⟨p, many⟩ := Limit.exists_pattern X {j | ((nodeTiling X j).mean (volume.prod μ) fun k => F (X.point k)) ≤ M - 10 * ε}
    refine ⟨by linarith, schwarz c' X.toGrid count.le p _ ((mul_le_mul_of_nonneg_right (inf_le_of_right_le ((div_le_iff₀ H0).2 (le_trans (by linarith) k))) (by simp)).trans many) _
      (by linarith) fun u m => ?_⟩
    obtain ⟨j, m, e⟩ := (Finset.mem_filter.1 m).2
    obtain ⟨w, a, b⟩ := Typical.exists_mem_tube X j (s0 c').le
    exact ⟨w, ⟨mem j a, e ▸ b⟩, fun z i γ d => by linarith [le_of_abs_le (node mem F even j w a z i γ d), eΦ z, (Finset.mem_filter.1 m).2]⟩
  have small : Leaf.pw (s c + c.depth) < Leaf.pw c.depth := by simpa using s0 c
  have : Std.Symm fun x y : Roots ℂ_[ℓ] => Leaf.pw c.depth ≤ ‖x - y‖₊ := ⟨fun _ _ h => h.trans (Stokes.Make.nn_comm ..).le⟩
  obtain ⟨y, h, far⟩ := exists_seq_of_forall_finset_exists' (fun y => ‖y - c.centre‖₊ ≤ Leaf.pw c.depth ∧ ∃ c' : Rim, c'.size y ≤ Leaf.pw (s c + c.depth) ∧ A.Holds ν c' ∧
      10 * ε ≤ M ∧ ∀ z ∈ B ∩ P c', Φ z ≤ M - 9 * ε + 3 * ε) (fun x y => Leaf.pw c.depth ≤ ‖x - y‖₊) fun f _ => by
    obtain ⟨y, h, a, b, d, e⟩ := ((not_eventually.1 bad).and_eventually <| (generic_dist c c.centre).and <| (generic_dist c A.centre).and <|
      (A.holes.eventually_all.2 fun h _ => generic_dist c h.1).and (f.eventually_all.2 fun x _ => generic_dist c x)).exists
    obtain ⟨r, h, -, l⟩ := ((not_eventually.1 h).and_eventually (Ioo_mem_nhdsGT (Leaf.negPower_pos (s c + c.depth)))).exists
    obtain ⟨c', o, h⟩ := not_forall₂.1 h
    have same {x} (e : ‖y - x‖₊ = c.size x) : c'.size x = c.size x := (size_of_lt (e ▸ lt_sup_of_lt_right (o.trans_lt (l.trans small)))).trans e
    exact ⟨y, ⟨by simp [a, Rim.size], c', o.trans l.le, ⟨(same b).trans_le holds.1, fun h m => (holds.2 h m).trans (same (d h m)).ge⟩, fibre c' h⟩,
      fun x m => by rw [Stokes.Make.nn_comm, e x m]; exact le_sup_right⟩
  choose inside c' size holds' big low using h
  obtain ⟨e, inj⟩ := exists_injective_nat (Leaf.Colour m × Fin (n c + 1))
  have close (i) := max_lt_iff.1 ((size i).trans_lt small)
  obtain ⟨Z, -, long, good⟩ := ((stock.out (V := .image (c' ∘ e) .univ) (by
    simp only [Finset.coe_image]; rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩ o -
    exact lt_of_not_ge fun l => (far (ne_of_apply_ne c' o)).not_gt (by
      simpa using Leaf.nn_sub_lt (Leaf.nn_add_lt (close (e i)).1 (l.trans_lt (close (e i)).2)) (close (e j)).1))).and_eventually
    ((count _ (n c)).and (good _ (Finset.forall_mem_image.2 fun _ _ => holds' _)))).exists
  have one : Function.Injective (Prod.map (id : Leaf.Colour m → _) (Fin.castLE long)) := Function.injective_id.prodMap (Fin.castLE_injective _)
  let W : Leaf.Grid (gauss m) {c} := ⟨n c + 1, by simp, fun k a => Z.root k (a.1, a.2.castLE long), fun _ a => y (e a), fun _ _ => Z.root_le .., fun k _ _ o => Z.root_far k (one.ne o),
    by simp [inside], by simp only [Finset.mem_singleton, forall_eq, true_and]; exact fun _ _ l => inj (far.eq l.not_ge)⟩
  obtain ⟨p⟩ : Nonempty (Leaf.patterns m) := (Finset.univ_nonempty.image _).to_subtype
  have key := schwarz c W (Nat.le_succ _) p .univ (mul_le_of_le_one_left (Nat.cast_nonneg _) inf_le_left) (M - 5 * ε) (by linarith [big 0]) fun u _ => by
    let a := (Leaf.Grids.last p, u (Leaf.Grids.last p))
    let o : Z.Node := (⟨c' (e a), Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩, p, fun i => (u i).castLE long)
    obtain ⟨j, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((Z.sum_volume o).trans_ne Z.covolume_pos.ne')
    replace h : Z.node j = o := (mem_of_indicator_ne_zero h :)
    obtain ⟨w, i, t⟩ := Typical.exists_mem_tube Z j (s0 c).le
    obtain ⟨γ, k⟩ := good j w i
    replace t := smul_mem_tube t γ; rw [Setting.Listing.rim, h] at k; rw [h] at t; generalize γ • w = w at k t
    refine ⟨w, ⟨DY (BD k.1), t.1, fun i => ?_⟩, fun z i γ d => by linarith [le_of_abs_le (inv F even w (BD k.1) z i γ d), eΦ z, eΦ w, low _ w k]⟩
    have d := t.2 i
    simp only [Leaf.Grid.Node.dist, Leaf.Grid.Node.side, o] at d ⊢
    cases E : p.1 i <;> rw [E] at d; swap; · exact d
    obtain rfl := Leaf.Grids.eq_last.1 E
    obtain ⟨l₁, l₂⟩ := max_le_iff.1 (size (e a))
    have l := Leaf.nn_sub_le ((le_sup_left.trans (o.size_base_eq_powNeg_depth (o.tube_subset (s0 c) (s0 c) t)).le).trans l₂) l₁
    rw [sub_sub_sub_cancel_right, Leaf.pw_add] at l
    exact div_le_of_le_mul₀ zero_le zero_le (l.trans (mul_le_mul_right le_sup_right _))
  have le (j) : ((nodeTiling X j).mean (volume.prod μ) fun k => F (X.point k)) ≤ M - ε := by
    obtain ⟨γ, k⟩ := typical j _ (X.point_mem j).2
    rw [show X.rim j = c from Finset.mem_singleton.1 (X.node j).1.2] at k
    linarith [key _ k, neg_le_of_abs_le (node mem F even j _ (X.point_mem j).2 _ (BD k.1) γ (by simpa [apart] using δ0.le)), eΦ (γ • (X.point j).2)]
  have := total.ge.trans (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le j) ((share X).1 j))
  rw [← Finset.sum_mul, (share X).2] at this; linarith

end SteinbergForms.Filling.Irreducible
