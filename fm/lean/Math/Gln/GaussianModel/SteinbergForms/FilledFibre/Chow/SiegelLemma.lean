import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.SupremumOverLeaves
import Gln.GaussianModel.SteinbergForms.Leaf.Lists.Basic

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Set SteinbergForms.Leaf.Potential MeasureTheory MulOpposite
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Bop (IsProj Deep)
open SteinbergForms.Leaf (Pt Setting Rim pw)
open Cells (Low apart)
open Stokes (gauss)
open scoped MatrixGroups Pointwise NNReal
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] {n m : ℕ} {Γ G ι : Type} [Group Γ] [Group G] [TopologicalSpace G] {Z : Set Site}

theorem slow_tight {B : Set (Pt n)} {ρ : Pt n → ℝ} (h : Slow B ρ) {ε} (p : 0 < ε) : ∀ᶠ r in 𝓝[>] 0, ∀ z ∈ B, ∀ y, apart z y ≤ r → ρ y ≤ ρ z + ε := by
  have l : tight n ⊓ 𝓟 {x | x.1 ∈ B} ≤ close B := le_close (mem_inf_of_right fun _ => id) fun s g m a b l =>
    mem_inf_of_left ((tight_near m l.pos).mono fun x e => ⟨fun o => (Leaf.Rigid.lt_iff e).1 (o.trans_lt l), fun o => (Leaf.Rigid.lt_iff e).2 (o.trans_lt l)⟩)
  have : ∀ᶠ x in close B, ρ x.2 < ρ x.1 + ε := mem_iff_ultrafilter.2 fun 𝒲 w => let ⟨_, a, b⟩ := h 𝒲 w; b.eventually_lt (a.add_const ε) (by linarith)
  exact (exists_radius (eventually_inf_principal.1 (this.filter_mono l))).mono fun r h z m y d => (h y z (Cells.apart_comm z y ▸ d) m).le

theorem slow_node {B : Set (Pt (m + 1))} (b : Leaf.Bounded B) {V} (X : Leaf.Grid (gauss m) V) (k a) : Slow B (X.dist k a) := by
  obtain k | c := k
  · obtain ⟨Ω, o, A⟩ := around_bounded b
    exact (slow_form b k _).congr (mem_of_superset o fun z i => by simp only [mem_ofPred_eq, Leaf.Grid.dist, Stokes.metric_gauss (A.bounded.log_ne i), div_one]; rfl)
  · exact (slow_dist b _).div ((slow_dist b _).map (continuous_id.max continuous_const)) ⟨_, Leaf.negPower_pos _, fun _ _ => le_sup_right⟩

omit [SteinbergRankThree.Datum] in
theorem eventually_cover [IsTopologicalGroup G] {C : Set G} (c : IsCompact C) {s : Set ι} (f : s.Finite) {O : ι → Set G} (o : ∀ i, IsOpen (O i)) :
    ∀ᶠ U in (𝓝 (1 : G)).smallSets, ∀ t ⊆ s, (∀ g ∈ C, ∃ i ∈ t, g ∈ O i) → ∀ g ∈ C, ∃ i ∈ t, ∀ u ∈ U, g * u ∈ O i := by
  refine f.finite_subsets.eventually_all.2 fun t _ => eventually_imp_distrib_left.2 fun h => (eventually_prod_principal_iff (p := fun x : Set G × G => ∃ i ∈ t, ∀ u ∈ x.1, x.2 * u ∈ O i)).1 <|
    prod_mono_right _ principal_le_nhdsSet (c.mem_prod_nhdsSet_of_forall fun g m => ?_)
  obtain ⟨i, j, m⟩ := h g m
  obtain ⟨A, a, B, b, l⟩ := mem_nhds_prod_iff.1 (continuous_mul.tendsto' (g, 1) g (mul_one g) ((o i).mem_nhds m))
  exact ((eventually_smallSets_subset.2 b).prod_mk a).mono fun x k => ⟨i, j, fun u m => l (mk_mem_prod k.2 (k.1 m))⟩

theorem exists_killer [Fintype ι] (c : Z.Countable) {a : ι → Bop K} (o : ∀ j, (a j).On Zᶜ) : ∃ k : Bop K, IsProj k ∧ k.On Zᶜ ∧ (1 - k).rank ≤ ∑ j, (a j).rank ∧ ∀ j, a j * k = 0 := by
  obtain ⟨k, o, n, i, e⟩ := Bop.exists_proj_off c (X := Lin.Sub.inter fun j => (a j).val.ker) (Class.inter _ fun j => Class.HasMap.preimage (P := On _) (o j) (Class.bot _))
  have p : IsProj k := ⟨by simpa, i⟩
  refine ⟨k, p, o, ?_, fun j => Bop.rank_eq_zero.1 (by rw [Bop.rank, Bop.range_mul, Lin.Map.rk_image, e]; exact excess_eq_zero₂.2 (Lin.Sub.inter_le _ j))⟩
  have := excess_inter_le_sum (fun _ => ⊤) fun j => (a j).val.ker
  rw [top_unique (Lin.Sub.le_inter_iff.2 fun _ => le_rfl)] at this
  rw [Bop.rank_one_sub i, Bop.rank, e]; simp only [← Lin.Map.rk_image] at this; simpa [excess_eq_rank_sub_rank_inf₂, Bop.rank] using this

omit [Group G] [TopologicalSpace G] in
theorem Problem.exists_off (Q : Problem K n G) (c : Z.Countable) (d : Disjoint Q.sites Z) {P : Bop K} (p : IsProj P) (e : Q.new * P = P) (o : P.On Q.freeᶜ) :
    ∃ P' : Bop K, IsProj P' ∧ P'.On Q.freeᶜ ∧ P'.On Zᶜ ∧ Q.new * P' = P' ∧ ((1 - P') * Q.new).rank = Q.new.rank - P.rank ∧
      ∀ {N} (θ), Lies Q.sites N → cost N θ (Q.old ⊔ P'.lattice) = cost N θ (Q.old ⊔ P.lattice) := by
  obtain ⟨T, t, k⟩ := P.exists_on
  obtain ⟨g, C, far⟩ := exists_copies Unit Q.countable c t d
  have fix (s) (m : s ∈ Q.sites) : (g ())⁻¹ s = s := Equiv.Perm.inv_eq_iff_eq.2 (C.fix () s m).symm
  have new := Q.on_new.fixed fun s m => fix s m.1
  refine ⟨(g ())⁻¹ • P, p.perm _, (o.perm _).mono (image_subset_iff.2 fun x n m => n (by rwa [← (g ())⁻¹.injective (fix _ (Q.subset m))])),
    (k.perm _).mono (image_subset_iff.2 fun s m r => (far ()).notMem_of_mem_left m ⟨_, r, by simp⟩), by rw [← new, ← smul_mul', e], ?_, fun θ l => ?_⟩
  · have ker : (1 - P).val.ker = P.val.range := by
      have l : P.val.range ≤ (1 - P).val.ker := excess_eq_zero₂.1 (by rw [← Lin.Map.rk_image, ← Bop.range_mul]; simp [sub_mul, p.idem])
      have := Bop.rank_one_sub p.idem
      rw [Bop.rank, Lin.Map.range, Lin.Map.rk_image, excess_eq_rank_sub_rank_inf₂, Bop.rank] at this
      exact le_antisymm (excess_eq_zero₂.1 (by rw [excess_eq_rank_sub_rank_inf₂, inf_eq_right.2 l]; simpa [sub_eq_zero] using this)) l
    conv_lhs => rw [← Bop.rank_perm (g ()), ← new, smul_mul', smul_sub, smul_inv_smul, smul_inv_smul, smul_one]
    rw [Bop.rank, Bop.range_mul, Lin.Map.rk_image, ker, excess_eq_rank_sub_rank_inf₂, inf_eq_right.2 (by rw [← e, Bop.range_mul]; exact Lin.Map.image_mono _ le_top)]; rfl
  · rw [cost, cost, ← len_move (g ())⁻¹ (Q.old ⊔ P.lattice), Hom.map_sup, move_twist, Lies.fixed l fix, Problem.old, ← Bop.lattice_perm, ← Bop.lattice_perm, smul_sub, smul_one, new]

variable [AdicField σ K] [MeasureSpace G] (L : Setting K (m + 1) Γ G) (Q : Problem K (m + 1) G) (O : Set G) (Y : Set (Pt (m + 1))) (C κ F Θ : ℝ)

variable (Z) in
def Confined (S : L.Fun) (U : Set G) (r : ℝ) (z : Pt (m + 1)) (t : ℝ) : Prop := ∀ g, ∃ γ, L.toG γ * g ∈ O ∧ L.toSL γ • z ∈ Y ∧ ∃ P : Bop K, IsProj P ∧ P.On Zᶜ ∧
  (∀ θ ∈ Ioc 0 Θ, ∀ N ∈ Q.inst C θ (L.toG γ * g) (L.toSL γ • z), cost N θ (Q.old ⊔ P.lattice) ≤ κ * θ + F) ∧
    Low (L.left (1 - P) S) ((L.toG γ * g) • U) {y | apart (L.toSL γ • z) y ≤ r} t

variable {L Q O Y κ}

variable (Q) in
structure Problem.Member (𝒬 : Set (Problem K (m + 1) G)) (𝒟 : Set (Pt (m + 1))) (Φ : Set (Pt (m + 1)) → ℝ → ℝ) (τ α κ : ℝ) : Prop where
  mem : Q ∈ 𝒬
  scale : Q.scale = τ
  fills : ∀ Y ⊆ 𝒟, Local.Tame Y → ∀ C Θ, ∃ V ∈ 𝓝 (1 : G), ∃ r > 0, ∀ g, ∀ z ∈ Y, ∃ Z : Bop K, IsProj Z ∧ Q.new * Z = Z ∧ Z.On Q.freeᶜ ∧ α ≤ Z.rank ∧
    ∀ u ∈ V, ∀ y ∈ Y, apart z y ≤ r → ∀ θ ∈ Ioc 0 Θ, ∀ N ∈ Q.inst C θ (g * u) y, cost N θ (Q.old ⊔ Z.lattice) ≤ κ * θ + Φ Y C

theorem Problem.Fills.member {𝒬 𝒟 α} (h : Q.Fills 𝒟 α κ) (q : Q ∈ 𝒬) : ∃ Φ, Q.Member 𝒬 𝒟 Φ Q.scale α κ := by
  choose! Φ h using h; exact ⟨Φ, q, rfl, h⟩

theorem exists_sites [Countable ι] {a : ι → Bop K} (h : ∀ j, (a j).On Z) : ∃ W ⊆ Z, W.Countable ∧ ∀ j, (a j).On W := by
  choose W l c o using fun j => (h j).exists_countable
  exact ⟨_, iUnion_subset l, countable_iUnion c, fun j => (o j).mono (subset_iUnion W j)⟩

omit [SteinbergRankThree.Datum] in
theorem exists_spare (c : Z.Countable) : ∃ W : Set Site, W.Countable ∧ W.Infinite ∧ Disjoint Z W :=
  let ⟨v, i, n⟩ := Site.exists_new ℕ c; ⟨_, countable_range v, infinite_range_of_injective i, disjoint_right.2 (forall_mem_range.2 n)⟩

set_option maxHeartbeats 600000 in
theorem Problem.Member.siegel {𝒬 𝒟 Φ τ α} (h : Q.Member 𝒬 𝒟 Φ τ α κ) (sub : Y ⊆ 𝒟) (b : Leaf.Bounded Y) (op : IsOpen O) (win : O ⊆ L.window) :
    ∀ Θ, ∃ U ∈ 𝓝 (1 : G), ∃ r > 0, ∀ {V d ε} (X : L.Listing (gauss m) V),
      (∀ j, X.leaves j ⊆ O ∩ (X.point j).1 • U ∧ ∀ z ∈ X.piece j, z ∈ Y ∧ apart (X.point j).2 z ≤ r) → (∀ k, 0 < d k) → X.loss d ≤ 1 →
      (∀ j, X.unit * X.share (X.leaves j) * (X.rim j).volume m d < 1) → 0 < ε → ∃ U ∈ 𝓝 (1 : G), ∃ r > 0,
      ∀ {T H e S s}, (T ∪ H).Countable → Disjoint Q.sites (T ∪ H) → Disjoint T H → L.sites ⊆ T → IsProj e → e.On (T \ L.sites) → L.left e S = S → L.left Q.new S = S →
      S.On (Q.free ∪ H)ᶜ → (∀ j, S.Near (X.piece j) (fun _ => pw (s + Θ)) ∧ Low S univ (X.piece j) s) → ∃ k : Bop K, IsProj k ∧ k.On (Q.free ∪ H)ᶜ ∧
        (1 - k).rank ≤ e.rank * ((Q.new.rank - α) * (X.unit * ∑ c ∈ V, c.volume m d) + ε) ∧
        ∀ t ∈ Icc 2 Θ, ∀ z ∈ X.tubes d t, Confined (T ∪ H) L Q O Y C κ (Φ Y C) Θ (MulOpposite.op k • S) U r z (s + (t - 2)) := by
  have := L.topGroup; have := L.borel; have := L.haar; have := L.t2; have := L.locallyCompact; have := L.second
  intro Θ
  obtain ⟨U, u, r, r0, h⟩ := h.fills Y sub b.tame C Θ
  refine ⟨_, interior_mem_nhds.2 u, r, r0, fun {V d ε} X fine pos loss small e0 => ?_⟩
  choose P₀ p₀ e₀ o₀ big cheap using fun j => h (X.point j).1 _ ((fine j).2 _ (X.point_mem j).2).1
  let w (j) (x : ℝ) := X.unit * (x / ((Leaf.patterns m).card * X.covolume * X.count ^ (2 * m + 1))) * (X.rim j).volume m d
  have (j : X.J) : ∃ A, IsOpen A ∧ X.leaves j ⊆ A ∧ A ⊆ O ∩ (X.point j).1 • interior U ∧ w j (volume.real A) < 1 ∧
      (Q.new.rank - α) * w j (volume.real A) < (Q.new.rank - α) * w j (volume.real (X.leaves j)) + ε / Fintype.card X.J := by
    have : Nonempty X.J := ⟨j⟩
    have fin : volume (X.leaves j) ≠ ⊤ := measure_ne_top_of_subset (fun _ m => subset_closure (win ((fine j).1 m).1)) L.isCompact_window.measure_ne_top
    have t := ((by fun_prop : Continuous (w j)).tendsto _).comp (ENNReal.tendsto_toReal fin)
    obtain ⟨x, l, k⟩ := exists_Ico_subset_of_mem_nhds ((t.eventually_lt_const (small j)).and ((t.const_mul (Q.new.rank - α)).eventually_lt_const
      (lt_add_of_pos_right _ (by positivity : 0 < ε / Fintype.card X.J)))) ⟨_, fin.lt_top⟩
    obtain ⟨A, a, o, l⟩ := exists_isOpen_lt_of_lt _ _ l
    exact ⟨_, o.inter (op.inter (isOpen_interior.smul _)), subset_inter a (fine j).1, inter_subset_right,
      k ⟨measure_mono (subset_inter a (fine j).1), (measure_mono inter_subset_left).trans_lt l⟩⟩
  choose A oA lA sA one near using this
  obtain ⟨U', u', cover⟩ := (eventually_cover L.isCompact_window ((finite_moves L b b).prod (finite_univ (α := X.J)))
    fun x => (oA x.2).preimage (continuous_const_mul (L.toG x.1))).exists_mem_of_smallSets
  have gap : (0 : ℝ) < pw (-1) - 1 := by simpa [Cells.power_coe] using Local.Lengths.ell_gt
  obtain ⟨r', close, r1⟩ := ((eventually_all.2 fun j => (exists_radius (tight_mem (X.affinoid j))).and <| eventually_all.2 fun i =>
    slow_tight ((slow_node b X.toGrid ((X.node j).side i) (i, (X.node j).2.2 i)).map (NNReal.continuous_coe.comp
      (NNReal.continuous_rpow_const (div_nonneg (pos ((X.node j).side i)).le X.count.cast_nonneg)))) (mul_pos gap (Leaf.negPower_pos Θ))).and self_mem_nhdsWithin).exists
  refine ⟨U', u', r', r1, fun {T H e S s} cZ dZ dH lT pe oe eS nS oS hS => ?_⟩
  have sQ := Q.subset; have cT := cZ.mono subset_union_left
  have (j : X.J) : ∃ (W : Set Site) (π : Bop K), W.Countable ∧ Disjoint (Q.sites ∪ H) W ∧ π.On W ∧ π.rank = e.rank * w j (volume.real (A j)) ∧ Nonempty (X.Jet d j Θ (A j) W e π) := by
    have w0 : 0 ≤ w j (volume.real (A j)) := by
      have := X.unit_pos j; have := X.covolume_pos; have := pos (.inl 0); have := pos (.inl 1); have := pos (.inr (X.rim j)); simp only [w, Rim.volume]; positivity
    obtain ⟨π, off, p, rank⟩ := Bop.exists_proj_rank (K := K) (Q.countable.union cZ) (mul_nonneg e.rank_nonneg w0) ((mul_le_of_le_one_left w0 e.rank_le_one).trans (one j).le)
    obtain ⟨W, l, c, o⟩ := off.exists_countable
    obtain ⟨N, n, i, fresh⟩ := exists_spare (Q.countable.union (cZ.union c))
    exact ⟨T ∪ W ∪ N, π, (cT.union c).union n, by sites, o.mono (by sites), rank, X.nonempty_jet pos j Θ (oA j).measurableSet (fun _ m => win (sA j m).1) (cT.union c) (by sites)
      subset_union_left (i.mono (by sites)) pe p (oe.mono (by sites)) (o.mono subset_union_right) (by simp only [rank, w, Setting.Listing.share]; ring) (one j)⟩
  choose W π cW dW oπ rπ R using this
  replace R (j) := (R j).some
  choose P proj oP oP' _ rP same using fun j => Q.exists_off (cZ.union (cW j)) (by have := dW j; sites) (p₀ j) (e₀ j) (o₀ j)
  have oQ (j) := Bop.On.one.sub (oP' j); have oN (j) : Q.new.On (W j)ᶜ := Q.on_new.mono (by have := dW j; sites)
  have oW (j) : (1 - P j).On (W j)ᶜ := (oQ j).mono (by simp)
  obtain ⟨k, pk, ok, rank, kill⟩ := exists_killer (Z := Q.free ∪ H) ((Q.countable.union cZ).mono (by sites)) fun j =>
    (Bop.On.one.sub (((oP j).inter (oP' j)).mono (by sites))).mul ((R j).on_read (by have := dW j; sites) oS)
  refine ⟨k, pk, ok, rank.trans ((Finset.sum_le_sum fun j _ => le_trans ?_ (mul_le_mul_of_nonneg_left (near j).le e.rank_nonneg)).trans ?_), fun t i z m g => ?_⟩
  · have := (π j).rank_nonneg
    grw [← nS, (R j).read_left _ (oN j), ← (R j).mul_read, ← mul_assoc, ← mul_assoc, Bop.rank_mul_le_left, ((oW j).mul (oN j)).rank_mul (oπ j) disjoint_compl_left, rP,
      mul_left_comm, ← rπ, ← big]
  · rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ e.rank_nonneg
    rw [Finset.sum_add_distrib, ← X.sum_share, Finset.mul_sum, Finset.mul_sum]
    refine add_le_add (Finset.sum_congr rfl fun j _ => by simp only [w, Setting.Listing.share]; ring).le ?_
    grw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_left_comm, div_self_le_one, mul_one]
  obtain ⟨δ, j, a, c⟩ := X.exists_mem_core pos (by linarith [i.1]) g m
  obtain ⟨⟨γ, j⟩, ⟨-, core⟩, inside⟩ := cover {x ∈ _ | L.toSL x.1 • L.toSL δ • z ∈ X.core d x.2 t} (sep_subset ..) (fun g' o => by
    obtain ⟨γ, j', a', c'⟩ := X.exists_mem_core pos (by linarith [i.1]) ((L.toG δ)⁻¹ * g') m
    obtain ⟨γ, rfl⟩ := mul_right_surjective δ γ
    simp only [map_mul, mul_smul, mul_assoc, mul_inv_cancel_left] at a' c'
    exact ⟨(γ, j'), ⟨⟨⟨g', o, _, ((fine j).2 _ c.1).1, win ((fine j').1 a').1, ((fine j').2 _ c'.1).1⟩, trivial⟩, c'⟩, lA j' a'⟩) _ (subset_closure (win ((fine j).1 a).1))
  obtain ⟨o, x, hx, (eq : _ * x = _)⟩ := sA j (inside 1 (mem_of_mem_nhds u'))
  rw [mul_one] at o eq
  refine ⟨γ * δ, ?_⟩
  simp only [map_mul, mul_smul (L.toSL γ), mul_assoc]
  have pt := (fine j).2 _ core.1
  have oL : (1 - P j).On L.sitesᶜ := (oQ j).mono (by sites)
  have nP : ‖1 - P j‖₊ ≤ 1 := Bop.deep_zero_iff.1 (proj j).compl.deep; have nk : ‖k‖₊ ≤ 1 := Bop.deep_zero_iff.1 pk.deep
  have l0 := X.loss_nonneg pos
  refine ⟨o, pt.1, P j, proj j, (oP' j).mono (by simp only [compl_subset_compl, subset_union_left]), fun θ l N m =>
    (same j θ (Q.lies m)).trans_le (cheap j x (interior_subset hx) _ pt.1 pt.2 θ l N (eq ▸ m)),
    Low.of_le ((R j).taylor (s := s) (t := t - 1 - X.loss d) ⟨by linarith [i.1], by linarith [i.2]⟩ ?_
      ((((hS j).1.smul k).left oL).mono le_rfl fun _ _ => by grw [nP, nk]; simp; linarith [i.2])
      ((((hS j).2.smul k).left oL).mono (subset_univ _) (fun _ => And.left) fun _ _ => by grw [nP, nk]; simp) ?_) (smul_set_subset_iff.2 fun u m => by simpa [mul_assoc] using inside u m)
      (fun y l => ⟨((close j).1 _ _ l).2 core.1, fun a => NNReal.coe_le_coe.1 (((close j).2 a _ pt.1 y l).trans ?_)⟩)⟩
  · rw [← Module.End.mul_apply, ← Setting.left_mul (R j).scale.2 oL, (oe.commute (oQ j) (by sites)).eq, Setting.left_mul oL (R j).scale.2, Module.End.mul_apply, map_smul, eS]
  · rw [(R j).read_left _ (oW j), map_smul, op_smul_eq_mul, ← mul_assoc, kill]; simp
  · rw [add_sub_cancel, sub_eq_add_neg t, Leaf.pw_add, NNReal.coe_mul]
    exact (add_le_add (NNReal.coe_le_coe.2 (core.2 a)) (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 (Leaf.negPower_anti i.2)) gap.le)).trans_eq (by ring)

end SteinbergForms.Filling.Chow
