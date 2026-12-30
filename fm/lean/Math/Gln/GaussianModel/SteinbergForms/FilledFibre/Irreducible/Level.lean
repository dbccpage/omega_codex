import Gln.GaussianModel.SteinbergForms.FilledFibre.Irreducible.FractionLengths
import Gln.GaussianModel.SteinbergForms.FilledFibre.Irreducible.Schwarz

noncomputable section
namespace SteinbergForms.Filling.Limit
open GaussianFoundations hiding deg
open Maass RankTwoForms ValuedField Filter Topology MeasureTheory Set
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Setting Pt)
open SteinbergForms.Leaf.Potential (fine around)
open Cells (apart)
open Chow (HasFlatMinorants analyticOn)
open scoped Pointwise NNReal MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {C : Common L} {P : Outline} {W : Finset (Wall (m + 1))}

theorem _root_.SteinbergForms.Filling.Cells.HasMass.exists_centre {ι : Type} [Fintype ι] {Y : Set (Pt (m + 1))} {ρ : ι → _} {μ} (h : Cells.HasMass Y ρ μ) (e : Y.Nonempty) {r : ℝ}
    (p : 0 < r) (l : r ≤ 1) : ∃ z ∈ Y, ∀ i, ρ i z ≤ r := by
  obtain ⟨⟨Z, a, d⟩, z, o⟩ := And.intro (h r p) e
  obtain ⟨k, _, ⟨ν, _, β, c, C, h⟩, -⟩ := d.exists
  by_contra n
  have := h.rest ∅ (one_mem _) le_rfl z o fun b J _ => mul_nonpos_of_nonpos_of_nonneg (nonpos_of_mul_nonpos_left
    ((h.le (r := fun _ => r) (one_mem _) p (fun _ => ⟨le_rfl, l⟩) le_rfl (fun z m => (n ⟨z, m.1, fun i => le_sup_left.trans ((a i z m.1).ge.trans (max_le (m.2 i) le_rfl))⟩).elim) b J).trans
      (mul_zero _).le) (Finset.prod_pos fun _ _ => by positivity)) (Finset.prod_nonneg fun _ _ => by positivity)
  norm_num at this

theorem exists_zone {D : Set SL(m + 1, ℚ_[ℓ])} (c : IsCompact D) (n : ℕ) : ∀ᶠ k in atTop, ∀ (P : Outline) (W : Finset (Wall (m + 1))), ∀ γ ∈ D, ∀ z ∈ P.zone W n, γ • z ∈ P.zone W k := by
  obtain ⟨B, b⟩ := c.bddAbove_image (f := fun γ => ‖fun i j => γ.1 i j‖₊) (by fun_prop)
  obtain ⟨R, l, h⟩ := exists_entry_le (n := m + 1) (sub_lt_self (1 : ℝ) (Nat.one_div_pos_of_nat (n := n))) B
  filter_upwards [eventually_ge_atTop n, tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const (sub_pos.2 l)] with k o e P W γ x z y
  refine ⟨⟨by simpa using y.1.1, fun w k => le_trans (by gcongr) (((P.area.steady ..).2 γ z (P.area.zone_mono zero_le_one le_rfl y.1)).2 w k)⟩,
    (h _ _ y.2 fun i => pi_nnnorm_le_iff.1 (pi_nnnorm_le_iff.1 (b ⟨γ, x, rfl⟩) i)).1.trans (by linarith)⟩

theorem zone_le {n k : ℕ} (l : n ≤ k) : P.zone W n ⊆ P.zone W k := fun _ h => ⟨P.area.zone_mono le_rfl (by gcongr) h.1, h.2.trans (by gcongr)⟩

open Leaf.Potential in
theorem zone_around (n) {q} (o : 1 ≤ q) : ∀ᶠ z in around {z ∈ P.zone W n | z.base ∈ P.disc q}, z ∈ P.zone W (n + 1) ∧ z.base ∈ P.disc (q - 1) := by
  have b := (P.inner W n).1.subset (V := {z ∈ P.zone W n | z.base ∈ P.disc q}) fun _ => And.left
  have e : Slow _ fun z : Pt (m + 1) => ‖z.entry‖₊ := .of_max fun q => slow_vertical b ((Leaf.Runge.vertical_apart (.torsion _ 0) q).congr fun z _ => by
    rw [show (Leaf.Shtuka.torsion _ 0 : Pt (m + 1)).entry = 0 from funext₂ fun _ _ => zero_smul ℚ_[ℓ] _, sub_zero])
  filter_upwards [around_base b (fun _ => And.right) (ν := 2 + (q - 1 : ℕ)) (by simp; omega),
    (e.map NNReal.continuous_coe).lt (fun _ m => m.1.2) (b := 1 - 1 / ((n + 1 : ℕ) + 1)) (by gcongr; simp),
    (fence W).eventually_all.2 fun w k => (slow_wall b w.1 w.2).gt (fun _ m => m.1.1.2 w k) (a := 1 / ((n + 1 : ℕ) + 1)) (by gcongr; simp)] with z d e w
  exact ⟨⟨⟨P.mem_set.2 (d.1.trans (Leaf.negPower_anti (by linarith [(q - 1).cast_nonneg (α := ℝ)]))), (w · · |>.le)⟩, e.le⟩, d⟩

open Classical in
theorem exists_pattern {v c} (X : L.Listing v {c}) (S : Finset X.J) : ∃ p, (∑ j ∈ S, X.share (X.leaves j)) * Fintype.card (Leaf.Colour m → Fin X.count) ≤
    Finset.card {u | ∃ j ∈ S, X.node j = (⟨c, by simp⟩, p, u)} := by
  have : Nonempty (Leaf.patterns m) := (Finset.univ_nonempty.image _).to_subtype
  refine (Finset.exists_le_of_sum_le Finset.univ_nonempty ?_).imp fun _ => And.right
  have := X.covolume_pos; have := X.count_pos; have : 0 < (Leaf.patterns m).card := (Finset.univ_nonempty.image _).card_pos
  simp only [← Finset.sum_boole]
  rw [← Fintype.sum_prod_type', Finset.sum_const, ← S.sum_fiberwise (X.node · |>.2), Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  have e (j) : (X.node j).2 = u ↔ X.node j = (⟨c, by simp⟩, u) := ⟨fun h => Prod.ext (Subtype.ext (Finset.mem_singleton.1 (X.node j).1.2)) h, congrArg Prod.snd⟩
  split_ifs with h; swap; · rw [Finset.filter_false_of_mem fun j m k => h ⟨j, m, (e j).1 k⟩]; simp
  have l := X.sum_volume (⟨c, by simp⟩, u)
  simp only [indicator_apply, mem_ofPred_eq, ← e, ← Finset.sum_filter] at l
  simp only [Setting.Listing.share, ← Finset.sum_div]
  grw [(Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ S.subset_univ) (by simp)).trans l.le]
  apply le_of_eq; simp; field_simp

open Chow Local.Lengths in
variable (P W) in
def NearPsh (n q : ℕ) (𝒱 : Set (Set (Pt (m + 1)))) (H ε : ℝ) (f : G × Pt (m + 1) → ℝ) : Prop := ∀ V ∈ 𝒱, Leaf.Affinoid V →
  (∀ z ∈ V, z ∈ P.zone W n ∧ z.base ∈ P.disc (q - 1)) → ∀ g, ∃ ψ : V → ℝ,
    HasFlatMinorants (analyticOn V) (weak (analyticOn V)) ψ ∧ ∀ z, ψ z ≤ H ∧ (z.1.base ∈ P.disc q → |f (g, z) - ψ z| ≤ ε)

open Leaf.Potential in
theorem eventually_irreducible (v : Norm m) {D : Set SL(m + 1, ℚ_[ℓ])} (c : IsCompact D) {n k : ℕ} (zone : ∀ γ ∈ D, ∀ z ∈ P.zone W (n + 1), γ • z ∈ P.zone W k)
    {𝒱} (charts : 𝒱 ∈ fine (P.zone ∅ k)) {ρ ε δ : ℝ} (ρ0 : 0 < ρ) (ε0 : 0 < ε) (δ0 : 0 < δ) : Level.Eventually C P fun N =>
      (∀ j, (N.list v).piece j ⊆ {z ∈ P.zone W n | z.base ∈ P.disc N.depth}) → ∀ H f, Limit.NearPsh P W k N.depth 𝒱 H ε f →
      ∀ (S : Finset G) (p : G → ℝ) (β : G → G → G) (γ : G → G → SL(m + 1, ℚ_[ℓ])), (∀ h ∈ S, 0 ≤ p h) → ∑ h ∈ S, p h = 1 → (∀ g h, γ g h ∈ D) →
      ∀ (Λ : Finset _) a, ρ ≤ ∑ j ∈ Λ, N.share v j → (∀ j ∈ Λ, ∀ z ∈ P.zone W (n + 1), z.base ∈ P.disc N.depth →
        ∀ u : SL(m + 1, ℚ_[ℓ]), apart z (u • ((N.list v).point j).2) ≤ δ → ∀ g, ∑ h ∈ S, p h * f (β g h, γ g h • z) ≤ a) →
      ∀ j g, ∑ h ∈ S, p h * f (β g h, γ g h • ((N.list v).point j).2) ≤ a + ε * (2 + |H - a|) := by
  classical
  have big := (P.inner W (n + 1)).1
  have b := (P.inner W n).1
  obtain ⟨r, tame, r0, rδ⟩ := ((Cells.tame_thick big.tame).and (Ioo_mem_nhdsGT δ0)).exists
  obtain ⟨F, cF, hF⟩ := b.exists_isCompact (Cells.bounded_of_tame tame)
  obtain ⟨r', move, r1⟩ := ((Stage.Making.moves_near cF δ0).and self_mem_nhdsWithin).exists
  filter_upwards [eventually_ge_atTop 1] with q q1
  replace b := b.subset (V := {z ∈ P.zone W n | z.base ∈ P.disc q}) fun _ => And.left
  obtain ⟨t, -, ht, -, cov⟩ := exists_cover b ((fine_subset (zone_around n q1)).and (fine_smul b c (p := (· ∈ 𝒱))
    (fine_mono (smul_subset_iff.2 fun γ m z h => P.zone_anti W.empty_subset (zone γ m z (zone_le n.le_succ h.1))) charts)))
  obtain ⟨s, s0, orbit⟩ := ((tendsto_ratCast_atTop_iff.2 tendsto_id).eventually
    ((eventually_gt_atTop 0).and (Leaf.Grid.Node.eventually_orbit (P.vertex v) {P.frameCircle q} big r0))).exists
  obtain ⟨T, gen, N, dense⟩ := Irreducible.eventually_dense (V := {P.frameCircle q}) (P.vertex v) (P.frameCircle q) b (Chow.fine_around cov) s0 ρ0 ε0
  filter_upwards [eventually_long ((Setting.eventually_class (p := fun _ z => z ∈ T ∧ z.base ∈ P.disc q) fun _ m => Finset.mem_singleton.1 m ▸ Eventually.and gen
      (mem_of_superset (mem_iInf_of_mem 1 (mem_iInf_of_mem (by simp) (mem_principal_self _))) fun z h => P.mem_set.2 <| by
        simpa [Leaf.Vertex.coord, div_le_one, ← P.depth_circle_eq_add] using! (h.2.1 none).2)).and
    (Setting.tendsto_depth.eventually_le_const (Nat.one_div_pos_of_nat (n := N)))),
    (tendsto_eval_pi (fun v => lists L (P.vertex v) {P.frameCircle q}) v).eventually (mem_inf_of_left (mem_inf_of_right (mem_lift' (prod_mem_prod univ_mem (Iic_mem_nhds r1)))))]
    with X ⟨cls, count⟩ small
  refine .of_forall fun Q _ _ => ?_
  dsimp only [Level.share]
  replace small (j w) (k : w ∈ (X v).piece j) : apart w ((X v).point j).2 ≤ r' := (dist_eq_norm ..).ge.trans (small j (_, w) ⟨((X v).point_mem j).1, k⟩).2
  intro sub H f psh S p β γ p0 p1 hγ Λ a share low j g
  obtain ⟨π, many⟩ := exists_pattern (X v) Λ
  obtain ⟨U, ⟨V', near, V, mV, l⟩, -, xU, dense⟩ := dense (X v).toGrid (by simp) (by
      have := (X v).count_pos
      grw [← Nat.le_add_left 1, Nat.cast_one, one_div_le_one_div (by positivity) (by positivity)] at count; exact Nat.le_of_succ_le (mod_cast count))
    (fun z ⟨u, _, h⟩ => (cls u z h).1) π _ (le_trans (by gcongr) many) _ ⟨sub j ((X v).point_mem j).2, (cls _ _ ((X v).mem_class ((X v).point_mem j).2)).1⟩
  replace near := mem_of_superset near l
  have UV := subset_of_around near
  obtain ⟨aff, inV, chart⟩ := ht V mV
  choose ψ hψ le using fun h => psh _ (chart _ (hγ g h)) (aff.smul _) (forall_mem_image.2 fun z m => ⟨zone _ (hγ g h) z (inV m).1, by simpa using (inV m).2⟩) (β g h)
  have mean {x y : G → ℝ} {c} (l : ∀ h, x h ≤ y h + c) : ∑ h ∈ S, p h * x h ≤ ∑ h ∈ S, p h * y h + c :=
    (Finset.sum_le_sum fun h m => mul_le_mul_of_nonneg_left (l h) (p0 h m)).trans (by simp [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, p1])
  have err (h z) (m : z ∈ V) (d : z.base ∈ P.disc q) := abs_le.1 ((le h ⟨_, smul_mem_smul_set m⟩).2 (by simpa))
  have := dense (fun z => if m : z ∈ V then ∑ h ∈ S, p h * ψ h ⟨_, smul_mem_smul_set m⟩ else 0) (a + ε) (a + ε + |H - a|)
    (HasFlatMinorants.psh (by simpa using HasFlatMinorants.sum S fun h m => ((hψ h).smul (γ g h) fun _ => smul_mem_smul_set).const_mul (p0 h m)) near) (by simp)
    (fun z m => by simpa [UV m] using mean (y := 0) (c := a + ε + |H - a|) fun h => (le h ⟨_, smul_mem_smul_set (UV m)⟩).1.trans (by simp; linarith [le_abs_self (H - a)]))
    fun u m z ⟨i, tube⟩ => by
      obtain ⟨j, m, e⟩ := (Finset.mem_filter.1 m).2
      have d := (cls _ z (Leaf.Grid.Node.tube_subset _ s0 s0 tube)).2
      obtain ⟨w, k, centre⟩ := ((X v).hasMass j).exists_centre ⟨_, ((X v).point_mem j).2⟩ (r := Leaf.pw s) (Leaf.negPower_pos _) (Leaf.negPower_le_one.2 s0.le)
      obtain ⟨u, o⟩ := orbit _ z ⟨(inV (UV i)).1, tube⟩ w ⟨zone_le n.le_succ (sub j k).1, e ▸ ⟨b.log_ne (sub j k), fun i =>
        ((div_le_iff₀ (Leaf.negPower_pos _)).1 (NNReal.coe_le_coe.1 (centre i))).trans (mul_le_of_le_of_le_one (by cases ((X v).node j).2.1.1 i <;> rfl) (by simp))⟩⟩
      grw [dite_eq_left (UV i), ← low j m z (inV (UV i)).1 d u (Cells.apart_trans (o.trans rδ.le) (move u (hF u w (sub j k).1 ⟨z, (inV (UV i)).1, o⟩) _ _ (small j w k))) g]
      exact mean fun h => by linarith [(err h z (UV i) d).1]
  rw [dite_eq_left (UV xU)] at this
  exact (mean fun h => sub_le_iff_le_add'.1 (err h _ (UV xU) (sub j ((X v).point_mem j).2).2).2).trans (by linarith)

end SteinbergForms.Filling.Limit
