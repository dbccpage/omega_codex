import Gln.GaussianModel.SteinbergForms.Deformation.Chow.SchwarzLemma

noncomputable section
namespace SteinbergForms.Deform
open Filter Topology GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree.Half SteinbergRankThree.Lam MeasureTheory Length Set Function
open SteinbergRankThree (AdicField ordOp Bop on_ordOp generic)
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {α : Type} [Fintype α] [DecidableEq α] {B : Bounds} {r x : Width}
  {y z : Hs₂} {θ β : ℝ} {Z : Set LeafGroup} (X : Deformation α K 6 B r) (A : Lam.Framing K) {Y : α → K.Sub Unit} (a : α)

theorem isProj_cell (h : MeasurableSet Z) (β) : IsProj A.source.sites (cell A.label Z β) :=
  ⟨(on_cell ..).mono (union_subset A.source.label_subset A.source.chart_subset), norm_cell .., cell_mul_cell _ h _⟩

theorem excess_preimage_unit (f : K.Map Unit Unit) (T B : K.Sub Unit) : exc T (f.preimage B) = exc (f.image T) B := by
  have := f.rk_image (T ⊓ f.preimage B)
  rw [show f.image (T ⊓ f.preimage B) = f.image T ⊓ B by ext; simp; grind, excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 (show f.ker ≤ _ from f.preimage_mono bot_le)] at this
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith [f.rk_image T, excess_eq_rank_sub_rank_inf₂ T f.ker]

theorem exists_preimages {ι : Type} {S : Set Site} (T : K.Sub Unit) (s : Finset ι) {e : ι → Bop K} (F : ι → Bop K) {B : ι → K.Sub Unit}
    (h : ∀ j ∈ s, IsProj S (e j) ∧ On Sᶜ (B j)) : ∃ U ≤ T, exc T U ≤ ∑ j ∈ s, (e j).rank * (1 - rk (B j)) ∧
      ∀ c : Bop K, c.val.range ≤ U → ∀ j ∈ s, (e j * F j * c).val.range ≤ B j := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨T, by simp⟩
  | cons j s _ k =>
    rw [Finset.forall_mem_cons] at h
    obtain ⟨U, l, x, k⟩ := k h.2
    refine ⟨(e j * F j).val.preimage (B j) ⊓ U, inf_le_of_right_le l, ?_, fun c o => (Finset.forall_mem_cons ..).2
      ⟨(Bop.range_mul ..).trans_le (Lin.Map.image_le_iff.2 (o.trans inf_le_left)), k c (o.trans inf_le_right)⟩⟩
    grw [Finset.sum_cons, excess_inf_le₂, x, excess_preimage_unit, add_le_add_iff_right]
    refine (excess_mono₃ (c := (e j).val.range) ((Lin.Map.image_mono _ le_top).trans ((Bop.range_mul ..).trans_le (Lin.Map.image_mono _ le_top))) le_rfl).trans_eq ?_
    rw [excess_eq_rank_sub_rank_inf₂, (On.indep_compl ((e j).span_lattice ▸ Lies.span h.1.1.lies.lattice) h.1.2).rk_inf, Bop.rank]; ring

variable (off : ∀ b, On A.source.sitesᶜ (Y b))
include off

theorem isLength_probed : ∃ δ > 1, ∀ g h Z, MeasurableSet Z → ∀ β ∈ Ioo 0 (1 / 2), ∀ s : A.label.Fun, (∀ z ∈ region Hs₂ 6, ‖s z‖ ≤ 1) → ∀ z ∈ region Hs₂ 4,
    IsLength K (around 5 δ z) fun θ z => (X.fibre g h z).probed Y a (cell A.label Z β) θ (s z).lattice := by
  obtain ⟨δ', d, k⟩ := exists_around_subset B.δ_pos
  obtain ⟨δ, d, l⟩ := exists_between d
  refine ⟨δ, d, fun g h Z hZ β b s n z m => ?_⟩
  obtain ⟨R, 𝕜, F, ρ, i₁, i₂, i₃, i₄, i₅⟩ := inner_around (R := 5) z (one_pos.trans d) l
  have sub {e : Bop K} (h : ‖e‖ ≤ 1) : ‖1 - e‖ ≤ 1 := (sub_eq_add_neg 1 e ▸ IsUltrametricDist.norm_add_le_max ..).trans (by simp [h])
  convert isLength_mixed (Z := fun b => lat (Y b)) (fun _ => inf_le_right) (X.analytic g h z (region_mono (by simp) m))
    ⟨R, 𝕜, F, ρ, i₁, i₂, i₃, i₄, fun y p q => k _ _ (i₅ y p q)⟩ (fun z m => n z m.1) b a (Bop.norm_le_one_iff.1 (sub (A.label.norm_cut Z)))
    (Lies.compl (Bop.On.one.sub (A.label.on_cut Z)).lattice A.label.disjoint.symm)
    (fun b => lies_lat.2 (On.mono (off b) (compl_subset_compl.2 A.source.chart_subset))) using 3
  unfold Fibre.probed; congr 2
  set E := ordOp K A.label.chart (trunc A.label.toJets β)
  have n : ‖E‖ ≤ 1 := (isInt_trunc ..).norm_le _
  have EE : E * E = E := by rw [← SteinbergRankThree.ordOp_mul _]; simp [E]
  change (1 - E * _).lattice = _ ⊔ (1 - E).lattice
  refine (Bop.lattice_le_sup₂_iff.2 ⟨1, _, by simp, A.label.norm_cut Z, by noncomm_ring⟩).antisymm
    (sup_le (Bop.lattice_le_iff.2 ⟨_, sub (A.label.norm_cut Z), ?_⟩) (Bop.lattice_le_iff.2 ⟨_, sub n, ?_⟩))
  · simp [sub_mul, mul_sub, mul_assoc, ← A.label.cut_inter hZ hZ]
  · rw [(A.label.off_cut Z _).eq]; simp [sub_mul, mul_sub, mul_assoc, EE, E]

theorem probed_le_step (p : r.Pos) (w : A.w = (Lam.peakDeg m : ℝ) • x) (q : 0 ≤ x) (b : β ∈ Ioo 0 1) (h : MeasurableSet Z) {γ : Γ} (l : Z ⊆ A.label.window)
    (l' : γ • Z ⊆ A.label.window) {k k' : LocalGL₂} (hy : y ∈ region Hs₂ 1) (v : ∀ j, Lam.IsVertex (y j)) (hz : z ∈ region Hs₂ 0) (e : γ • k' • z = k • y) (g) {c : Bop K}
    (n' : ‖A.label.app (view x k') A.source.sec z * c‖ ≤ 1) (n : ‖A.label.app (view x k) A.source.sec y * c‖ ≤ 1) (t : 0 ≤ θ) :
    (X.fibre g k' z).probed Y a (cell A.label Z β) θ (A.label.app (view x k') A.source.sec z * c).lattice ≤
      (X.fibre (Γ.toG γ * g) k y).probed Y a (cell A.label (γ • Z) β) θ (A.label.app (view x k) A.source.sec y * c).lattice +
        (B.C * poles r y * (cell A.label Z β).rank + (poles x y + 3 * β) * (X.share a * c.rank)) := by
  obtain ⟨u, o, i, f⟩ := exists_transport A.label q ⟨b.1, b.2.le⟩ h l hy hz e (s := A.source.sec) (by simpa only [← w] using A.source.sec_mem)
  replace f := congrArg (· * c) f
  simp only [mul_assoc] at f
  have h' := h.const_smul γ
  have rank : (cell A.label Z β).rank = (cell A.label (γ • Z) β).rank := by simp [rank_cell _ h l b.1 b.2, rank_cell _ h' l' b.1 b.2, Measure.real]
  have pos : 0 ≤ poles x y + 3 * β := by linarith [poles_nonneg q y, b.1]
  have := (X.fibre g k' z).share_nonneg (K := K) a
  have le := X.share_le p a g k' (region_mono (by simp) hz)
  have one := (X.fibre g k' z).probed_le a A.source.countable off (isProj_cell A h β) (isProj_cell A h' β) rank
    (o.mono (union_subset A.source.label_subset A.source.chart_subset)) pos i t n' (by grw [← f, norm_mul_le, n, norm_cell, one_mul])
  have two := (X.fibre g k' z).probed_anti (Y := Y) a (le_refl θ) ((lattice_le_split (cell A.label (γ • Z) β) n).trans (sup_le_sup_left le_sup_right _))
  have three := (X.le_of_vertex hy v hz e p t g).probed (Y := Y) a (mul_nonneg (by positivity) (poles_nonneg (fun j => (p j).le) y)) (isProj_cell A h' β) t
    (Bop.norm_le_one_iff.1 n)
  rw [← f] at one; rw [rank]
  linarith [mul_le_mul_of_nonneg_left (mul_le_mul le (Bop.rank_mul_le_right (A.label.app (view x k') A.source.sec z) c) (Bop.rank_nonneg _) (this.trans le)) pos]

theorem le_probed_near {p q : Fibre σ α} {ε η t : ℝ} (le : p.ThetaConfigurationLe K q θ ε) (e : 0 ≤ ε) (d : 0 ≤ θ) {O} (h : MeasurableSet Z) (o : MeasurableSet O) (l : Z ⊆ O)
    {s : A.label.Fun} (b : A.label.Bdd 1 0 s) (n : ‖s z‖ ≤ 1) (n' : ‖s y‖ ≤ 1) (hy : y ∈ region Hs₂ 0) (pos : 0 < t) (near : ‖coord z - coord y‖ ≤ (ℓ : ℝ) ^ (-t))
    (one : η ≤ 1) (deep : θ ≤ t * (η - β)) {B} (i : On A.source.sitesᶜ B) (k : (cell A.label O η * s y).val.range ≤ B) :
    (cell A.label Z β).rank * (θ * p.corank (update Y a B) - ε) ≤ q.probed Y a (cell A.label Z β) θ (s z).lattice := by
  obtain ⟨u, int, f⟩ := exists_shift (β := β) b hy pos near one
  have x : (cell A.label Z β * s z).lattice ≤ lat B ⊔ ball θ := by
    refine (Bop.lattice_le_sup_ball (b := A.label.cut Z * ordOp K A.label.chart u * (cell A.label O η * s y)) (t := t * (η - β)) ?_).trans (sup_le_sup ?_ (by gcongr))
    · refine le_of_eq_of_le (congrArg _ ?_) (((norm_mul_le (A.label.cut Z) _).trans (mul_le_of_le_one_left (norm_nonneg _) (A.label.norm_cut Z))).trans f)
      simp only [cell, mul_sub, mul_assoc, (A.label.off_cut _ _).left_comm]
      rw [← mul_assoc _ (A.label.cut O), ← A.label.cut_inter h o, inter_eq_left.2 l]
    · grw [Bop.lattice_mul, lattice_le_lat (by grw [norm_mul_le, n', norm_cell, one_mul]) k]
      exact (((A.label.on_cut Z).mono A.source.label_subset).mul ((on_ordOp ..).mono A.source.chart_subset)).act_le (lies_lat.2 i)
        (by grw [norm_mul_le, int.norm_le, A.label.norm_cut, one_mul])
  have one := p.probed_anti (Y := Y) a (le_refl θ) ((lattice_le_split _ n).trans ((sup_le_sup_right x _).trans_eq (sup_assoc ..)))
  have two := p.mul_corank_le (Y := fun b => lat (update Y a B b)) (fun _ => inf_le_right) d
  rw [p.probed_lat a (isProj_cell A h β) off i d, Fibre.probed_one] at one
  simp only [span_lat] at two
  linarith [le.probed (Y := Y) a e (isProj_cell A h β) d (Bop.norm_le_one_iff.1 n), mul_le_mul_of_nonneg_left two (cell A.label Z β).rank_nonneg]

variable (Y) in
def Bounded (x : Width) (S : K.Sub Unit) (V : Set LeafGroup) (β κ ν : ℝ) : Prop := ∀ (δ : D'ˣ) (g : G) (Z), MeasurableSet Z → Z ⊆ A.label.window → Z ⊆ G.toGc g • V →
  ∀ z ∈ region Hs₂ 0, ∀ c : Bop K, c.val.range ≤ S → ‖A.label.app (view x (unitMat δ)) A.source.sec z * c‖ ≤ 1 → ∀ θ ≥ 0, ((cell A.label Z β).rank * κ - ν * c.rank) * θ ≤
    (X.fibre g (unitMat δ) z).probed Y a (cell A.label Z β) θ (A.label.app (view x (unitMat δ)) A.source.sec z * c).lattice

omit off in
theorem eventually_small (s : A.label.Fun) (c : Bop K) : ∀ᶠ t in atTop, A.label.Bdd 1 0 (s · * (c * Bop.power K t)) ∧ ∀ z ∈ region Hs₂ 6, ‖s z * (c * Bop.power K t)‖ ≤ 1 := by
  obtain ⟨u, b⟩ := (MulOpposite.op c • s).exists_bdd 6
  filter_upwards [eventually_ge_atTop u, eventually_ge_atTop (u + Fintype.card (Var Hs₂) * ((6 : ℕ) + 1))] with t p q
  have := b.mul_right (Bop.norm_power t).le
  simp only [Jets.smul_apply, MulOpposite.unop_op, mul_assoc] at this
  exact ⟨this.mono (by simp) (by linarith), fun z m => (this.norm_le m).trans (Real.rpow_le_one_of_one_le_of_nonpos Bop.one_lt.le (by linarith))⟩

variable (Y) in
structure Grids (x : Width) (S : K.Sub Unit) (V : Set LeafGroup) (t : Hs₂ → Var Hs₂ → Cl) (η κ ε : ℝ) where
  n : ℕ
  δ : Fin n → D'ˣ
  O : Fin n → Set LeafGroup
  leaf : G
  isOpen (j) : IsOpen (O j)
  subset (j) : O j ⊆ A.label.window
  near (j g) : G.toGc g ∈ O j → ∃ u ∈ B.near ε, X.fibre g = X.fibre (leaf * u)
  one_mem : 1 ∈ V
  covers (k g) : ∃ (j : _) (γ : Γ), k⁻¹ * γ * δ j ∈ Lam.vertexGroup ∧ ∀ v ∈ V, γ⁻¹ • g * v ∈ O j
  grid (j) : ∃ τ, ‖τ‖ < 1 ∧ ∀ y ∈ region Hs₂ 0, t y = τ → ∃ M, On A.source.sitesᶜ M ∧ κ ≤ (X.fibre leaf (unitMat (δ j)) y).corank (update Y a M) ∧
    ∀ c : Bop K, c.val.range ≤ S → (cell A.label (O j) η * A.label.app (view x (unitMat (δ j))) A.source.sec y * c).val.range ≤ M

variable {X A a} in
theorem Grids.bounded {S V t} {W η η' κ ε s : ℝ} (Γs : Grids X A Y a (W • r) S V t η κ ε) (cov : IsCover t) {d : Width}
    (grow : ∀ᶠ z in nearVertex Hs₂, ∀ s ≥ 0, ‖t z‖ ≤ (ℓ : ℝ) ^ s → poles d z ≤ s) (d1 : 1 ≤ d) (le : W • r ≤ s • d) (p : r.Pos) (W0 : 0 < W) (s0 : 0 < s)
    (w : A.w = (Lam.peakDeg m : ℝ) • W • r) (b : β ∈ Ioo 0 (1 / 2)) (e : 0 < ε) (η0 : 0 < η') (η1 : η ≤ 1) (sum : η' + β ≤ η) (slow : ∀ j, η' ≤ ε / B.C * r j) :
    Bounded X A Y a (W • r) S V β (κ - 2 * ε - (s + 3 * β) / η' * (B.C / W)) ((s + 3 * β) / η' * X.share a) := by
  intro δ g Z h l sub z hz c range n θ θ0
  obtain ⟨Z, rfl⟩ := MulAction.surjective (G.toGc g) Z
  beta_reduce at *
  replace h : MeasurableSet Z := by simpa using h.const_smul (G.toGc g)⁻¹
  rw [smul_set_subset_smul_set_iff] at sub
  let F (δ : D'ˣ) := A.label.app (view (W • r) (unitMat δ)) A.source.sec
  obtain ⟨v, v0, ⟨-, n₀⟩, small⟩ := ((eventually_ge_atTop 0).and ((eventually_small A (F δ) c).and (eventually_all.2 fun j => eventually_small A (F (Γs.δ j)) c))).exists
  let u (δ : D'ˣ) (g : G) (θ z) := (X.fibre g (unitMat δ) z).probed Y a (cell A.label (G.toGc g • Z) β) θ (F δ z * (c * Bop.power K v)).lattice
  set E := (cell A.label (G.toGc g • Z) β).rank
  have b1 : β ∈ Ioo 0 1 := ⟨b.1, by linarith [b.2]⟩
  have β0 := b.1
  have C1 := B.one_le
  have E0 : 0 ≤ E := Bop.rank_nonneg _
  have c0 := c.rank_nonneg
  have six {R z} (m : z ∈ region Hs₂ R) (l : R ≤ 6 := by simp) := region_mono l m
  have μ := X.share_le p a g (unitMat δ) (region_mono (by simp) hz)
  have μ0 := (Fibre.share_nonneg _ a).trans μ
  have rank {g : LeafGroup} (k : g • Z ⊆ A.label.window) : (cell A.label (g • Z) β).rank = E := by
    simp [E, rank_cell _ (h.const_smul _) l b1.1 b1.2, rank_cell _ (h.const_smul _) k b1.1 b1.2, Measure.real]
  let ι := {i : Fin Γs.n × G // ∀ v ∈ V, G.toGc i.2 * v ∈ Γs.O i.1}
  have inO (i : ι) : G.toGc i.1.2 • Z ⊆ Γs.O i.1.1 := smul_set_subset_iff.2 fun v m => i.2 v (sub m)
  have step (δ g) (n : ∀ z ∈ region Hs₂ 6, ‖F δ z * (c * Bop.power K v)‖ ≤ 1)
      (l : G.toGc g • Z ⊆ A.label.window) {y} (hy : y ∈ region Hs₂ 1) (vx : ∀ j, Lam.IsVertex (y j)) : ∃ i : ι, ∃ z ∈ region Hs₂ 0, ∀ θ ≥ 0,
      u (Γs.δ i.1.1) i.1.2 θ z ≤ u δ g θ y + (s * poles d y + 3 * β) * (E * (B.C / W) + X.share a * c.rank) := by
    obtain ⟨k, -, m⟩ := (Lam.Lists.exists_finset_units 1).choose_spec y hy vx
    obtain ⟨j, γ, q, o⟩ := Γs.covers (δ * k⁻¹) (G.toGc g)
    let i : ι := ⟨(j, Γ.toG γ⁻¹ * g), by simpa [Lam.smul_G] using o⟩
    have z := (Lam.Lists.mem_vertexGroup m).1 (inv_mem q)
    have back : γ • G.toGc (Γ.toG γ⁻¹ * g) • Z = G.toGc g • Z := (mul_smul (Γ.toGc γ) _ Z).symm.trans (by simp)
    refine ⟨i, _, z, fun θ θ0 => ?_⟩
    have := probed_le_step (γ := γ) (k := unitMat δ) (k' := unitMat (Γs.δ j)) X A a off p w (fun j => (mul_pos W0 (p j)).le) b1 (h.const_smul _) ((inO i).trans (Γs.subset _))
      (back.trans_subset l) hy vx z (by simp [Lam.smul_eq_unitMat, mul_smul]) (Γ.toG γ⁻¹ * g) ((small j).2 _ (six z)) (n y (six hy)) θ0
    rw [back, rank ((inO i).trans (Γs.subset _)), show Γ.toG γ * (Γ.toG γ⁻¹ * g) = g by simp] at this
    have k : poles (W • r) y ≤ s * poles d y := by
      simp only [poles, Finset.mul_sum, ← mul_assoc]; exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (le j) (logb_pole_nonneg _)
    have q : poles r y = poles (W • r) y / W := by simp [poles]; field_simp
    have o := poles_nonneg (x := W • r) (fun j => (mul_pos W0 (p j)).le) y
    refine this.trans (add_le_add le_rfl ?_)
    grw [← k, Bop.rank_mul_le_left, q]; linear_combination (by positivity : 0 ≤ 3 * β * (E * (B.C / W)))
  have con (p : Fibre σ α) (e M) : (∀ θ ≥ 0, 0 ≤ p.probed Y a e θ M) ∧ ConcaveOn ℝ (Ici 0) (p.probed Y a e · M) := ⟨fun _ _ => p.cost_colength_nonneg₂ .., p.cost_concaveOn_colength ..⟩
  obtain ⟨δ₀, d0, len⟩ := isLength_probed X A a off
  obtain ⟨i, z', hz', last⟩ := step δ g n₀ l (region_mono (by simp) hz) fun j => Hs.isVertex_of_mem (mem_region_pi.1 hz j)
  have main {θ} := cov.sharp (K := K) (θ := θ) (u := fun i : ι => u (Γs.δ i.1.1) i.1.2) (A := (s + 3 * β) * (E * (B.C / W) + X.share a * c.rank)) (κ := E * (κ - 2 * ε))
    grow d0 (by positivity) η0 (fun i => len _ _ _ (h.const_smul _) β b (MulOpposite.op (c * Bop.power K v) • F _) (small _).2) (fun _ _ => con ..)
    (fun i y hy vx => by
      by_cases m : y ∈ region Hs₂ 0
      · exact ⟨i, y, m, fun _ _ => le_add_of_nonneg_right (mul_nonneg (by positivity) (poles_nonneg (zero_le_one.trans d1) y))⟩
      obtain ⟨j, m⟩ := not_forall.1 (mt mem_region_pi.2 m)
      have : 1 ≤ poles d y := (one_le_mul_of_one_le_of_one_le (d1 j) (one_le_logb_pole (vx j) m)).trans <|
        Finset.single_le_sum (fun j _ => mul_nonneg (zero_le_one.trans (d1 j)) (logb_pole_nonneg (y j))) (Finset.mem_univ j)
      obtain ⟨i', z, m, k⟩ := step _ _ (small i.1.1).2 ((inO i).trans (Γs.subset _)) hy vx
      exact ⟨i', z, m, fun θ t => (k θ t).trans (by rw [mul_right_comm (s + _)]; gcongr; nlinarith)⟩)
    (fun i => by
      obtain ⟨τ, lt, k⟩ := Γs.grid i.1.1
      refine ⟨τ, lt, B.C, fun θ θ0 z hz near => ?_⟩
      have pos : 0 < B.C + θ / η' := by positivity
      have lt := (norm_sub_rev ..).trans_lt (near.trans_lt (Real.rpow_lt_one_of_one_lt_of_neg Bop.one_lt (by linarith)))
      obtain ⟨y, eq, dist⟩ := cov.hensel hz lt
      have hy := mem_vertex hz (dist.trans_lt lt)
      replace near : ‖coord z - coord y‖ ≤ _ := near.trans' (by rwa [norm_sub_rev, norm_sub_rev (t z)])
      obtain ⟨M, o, cor, mem⟩ := k y hy eq
      obtain ⟨x, m, f⟩ := Γs.near _ _ (mul_one (G.toGc i.1.2) ▸ i.2 1 Γs.one_mem)
      have le := (X.slow Γs.leaf (unitMat (Γs.δ i.1.1)) y (six hy) z (six hz) θ θ0 (ε / B.C) (by positivity) fun j => Fin.lastCases (by simp; positivity) fun k =>
        ((norm_le_pi_norm (coord z - coord y) ⟨j, k⟩).trans near).trans (Real.rpow_le_rpow_of_exponent_le Bop.one_lt.le (by grw [← slow j]))).2.trans
        (X.continuous Γs.leaf _ ε e m z (six hz) θ θ0).2
      rw [← f, mul_div_cancel₀ _ (by positivity)] at le
      refine le_trans ?_ (le_probed_near (β := β) A a off le (by positivity) θ0 (h.const_smul _) (Γs.isOpen _).measurableSet (inO i)
        (s := MulOpposite.op (c * Bop.power K v) • F (Γs.δ i.1.1)) (small _).1 ((small _).2 _ (six hz)) ((small _).2 _ (six hy)) hy pos (by rwa [neg_add']) η1
        (by grw [← le_sub_iff_add_le.2 sum, add_mul, div_mul_cancel₀ _ η0.ne']; exact le_add_of_nonneg_left (by positivity)) o
        (by simpa [mul_assoc] using mem (c * Bop.power K v) (((Bop.range_mul ..).trans_le (Lin.Map.image_mono _ le_top)).trans range)))
      grw [rank ((inO i).trans (Γs.subset _)), ← cor]; linarith) i hz'
  refine mul_le_of_concave (b := (s * poles d z + 3 * β) * (E * (B.C / W) + X.share a * c.rank) + v * X.share a) (con ..).2 ((con ..).1 0 le_rfl)
    ((eventually_ge_atTop 0).mono fun θ θ0 => ?_).frequently θ0
  have pr := isProj_cell A (h.const_smul (G.toGc g)) β
  have comm (x : Bop K) := ((Bop.on_power (K := K) ∅ v).central x).eq
  have eq : (Bop.power K v)⁻¹.1 * (cell A.label (G.toGc g • Z) β * (F δ z * (c * Bop.power K v))) = cell A.label (G.toGc g • Z) β * (F δ z * c) := by
    rw [Units.inv_mul_eq_iff_eq_mul, comm]; simp only [mul_assoc]
  have inv := (Bop.on_power (K := K) A.source.sites v).of_mul_eq_one (Bop.power K v).mul_inv
  have one := (X.fibre g (unitMat δ) z).probed_le a A.source.countable off pr pr rfl inv v0 (by
    have := (Bop.on_power ∅ v).norm_mul inv (by simp)
    rw [Units.mul_inv, norm_one, Bop.norm_power, Real.rpow_neg (by positivity)] at this
    simp [eq_inv_of_mul_eq_one_right this.symm]) θ0 (n₀ z (six hz)) (by grw [eq, norm_mul_le, pr.norm_le, one_mul]; exact n)
  have two := (X.fibre g (unitMat δ) z).probed_anti (Y := Y) a (le_refl θ) ((lattice_le_split (cell A.label (G.toGc g • Z) β) n).trans (sup_le_sup_left le_sup_right _))
  grw [eq, (mul_le_of_le_one_right (Fibre.share_nonneg _ a) (Bop.rank_le_one _)).trans μ] at one
  linear_combination main θ0 + last θ θ0 + one + two

end SteinbergForms.Deform
