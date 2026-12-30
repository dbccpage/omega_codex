import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.AnalyticProblems
import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.Jets
import Gln.GaussianModel.SteinbergForms.Local.LeafRanks

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Half Filter Topology Set Matrix Local Local.Lengths
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Shtuka)
open Local.Kummer (IsChart)
open scoped MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {n : ℕ} {Γ G H Δ A S α β : Type} [Group Γ] [Group G] [Group H]
  [TopologicalSpace H] [Group Δ] {toH : Δ →* H} {mat : Δ →* GL (Fin n) ℚ_[ℓ]} [Finite α] {C C' D D' η ε : ℝ} {L : K.Mod Unit}

theorem margins_of_slow [Fintype β] {κ ρ : σ → Type} [∀ i, Fintype (κ i)] [∀ i, Fintype (ρ i)] {𝒜 : Subalgebra Cl (S → Cl)} {a : PolyMat σ β ρ κ}
    {u : β → S → Cl} {W} (h : a.IsInt) (s : a.SlowOn W D) (m : ∀ b, u b ∈ 𝒜) (l : ∀ b y, ‖u b y‖ ≤ 1) (w : ∀ y, (u · y) ∈ W) (d : D' ≤ D) :
    Margins 𝒜 (weak 𝒜) D' fun y => a.eval (u · y) := by
  refine ⟨fun y => h.eval (l · y), fun i x v => ?_, fun ε p => ?_⟩
  · convert (MvPolynomial.aeval (fun b => (⟨u b, m b⟩ : 𝒜)) (a i x v)).2 with y; exact (aeval_val (fun b => (⟨u b, m b⟩ : 𝒜)) (a i x v) y).symm
  obtain ⟨r, q, b, -, c, -, s⟩ := s ε p
  refine ⟨_, eventually_all.2 fun b => eventually_weak (m b) q, ?_⟩
  filter_upwards [s, mul_small_le (σ := σ) c (neg_lt_zero.2 p)] with i ⟨E, e, s⟩ k
  refine ⟨E, e, fun y near v t n dies x o => ?_⟩
  obtain ⟨f, g⟩ := s _ (w y.2) (u · y.1) (u · y.2) ((pi_norm_le_iff_of_nonneg q.le).2 near) (by simpa using q.le)
  rw [← add_sub_cancel (b.eval (Sum.elim (u · y.1) (u · y.2)) i * a.eval (u · y.2) i) (a.eval (u · y.1) i), add_mulVec, ← mulVec_mulVec]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_) <;> refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (small_gt ..).le fun z _ => ?_
  · rw [← neg_add_eq_sub, ← Lengths.small_mul]; exact norm_mul_le_of_le ((f ..).trans (by simpa [small] using k)) (dies z)
  · exact (norm_mul_le_of_le (g x o z) ((norm_le_pi_norm v z).trans n)).trans (by rw [Lengths.small_mul]; exact small_le_small (by linarith) i)

theorem bounded_of_tame [NeZero n] {V : Set (Shtuka Cl n)} : Local.Tame V → SteinbergForms.Leaf.Bounded V
  | ⟨⟨r, l, a⟩, c, p, b⟩ => ⟨r, l, c, p, fun z m => ⟨a z m, b z m⟩⟩

theorem tame_of_bounded [NeZero n] {V : Set (Shtuka Cl n)} : SteinbergForms.Leaf.Bounded V → Local.Tame V
  | ⟨r, l, c, p, h⟩ => ⟨⟨r, l, fun z m => (h z m).1⟩, c, p, fun z m => (h z m).2⟩

theorem polyAlg_le [NeZero n] {V : Set (Shtuka Cl n)} (t : Local.Tame V) : polyAlg n ≤ SteinbergForms.Leaf.analytic V := Algebra.adjoin_le <| by
  rintro _ (⟨a, rfl⟩ | ⟨p, rfl⟩)
  · convert prod_mem (t := .univ) fun j _ => prod_mem (t := .univ) fun i _ => show _ ∈ SteinbergForms.Leaf.analytic V from SteinbergForms.Leaf.analytic_entry i j (a j i)
    simp [Shtuka.mono, Finset.prod_fn]; rfl
  · obtain ⟨𝕜, -⟩ := (Coef.eventually_mem 0).exists
    exact ⟨(𝕜, 0), (bounded_of_tame t).analytic_log _ _ _⟩

theorem chart_analytic [NeZero n] {a U F ω} {V : Set (Shtuka Cl n)} (h : IsChart a U F ω) (t : Local.Tame V) (l : V ⊆ U) : F ⊆ SteinbergForms.Leaf.analytic V := by
  induction h with
  | base => exact fun f m => polyAlg_le t (mem_polyAlg.2 m.1)
  | @cut U F ω f c _ m z _ ih =>
    obtain ⟨g, m, e⟩ := m
    replace ih := ih fun _ m => (l m).1
    obtain ⟨s, k⟩ := (Subring.closure_le (t := (SteinbergForms.Leaf.analytic V).toSubring)).2 ih m
    exact insert_subset ((SteinbergForms.Leaf.analytic V).smul_mem ⟨s, (k.congr fun _ m => (e (l m).1).symm).inv (nnnorm_pos.2 z) fun _ m => (l m).2⟩ c) ih

variable (K A α) in
structure Marked where
  degree : ℝ
  degree_pos : 0 < degree
  cond : Option α → A × ℝ
  scale : ℝ
  scale_pos : 0 < scale
  le_scale (j) : (cond j).2 ≤ scale
  u : ℕ → Site
  injective : u.Injective
  marks : Marks K α (range u)
  used : Set Site
  countable : used.Countable
  on_used (j) : (marks.proj j).On used

namespace Marked
variable (p : Marked K A α) (𝒮 : Sections σ A toH mat) {g : H} {U : Tubes n}

abbrev lowered (η : ℝ) (j : Option α) : A × ℝ := ((p.cond j).1, (p.cond j).2 - η)

def insts (g : H) (U : Tubes n) (C D η : ℝ) : Set (K.Mod Unit) := {L | ∃ (S : Type) (M : 𝒮.Reader (A × ℝ) S g p.degree) (y : S) (R : Chart _),
  Full K R ∧ ↑R.sites ⊆ range p.u ∧ M.Good y id U C D ∧ L = marked R (fun j => M.mat y (p.lowered η j)) p.marks.factor}

variable {p 𝒮} in
theorem instances_mono (h : L ∈ p.insts 𝒮 g U C D η) (a : C ≤ C') (b : D' ≤ D) : L ∈ p.insts 𝒮 g U C' D' η :=
  let ⟨S, M, y, R, f, s, k, e⟩ := h; ⟨S, M, y, R, f, s, k.mono a b, e⟩

variable {p 𝒮} in
theorem ball_le (h : L ∈ p.insts 𝒮 g U C D η) : ball 0 ≤ L :=
  let ⟨_, _, _, _, _, _, _, e⟩ := h; e ▸ ball_le_marked fun j => (p.marks.factor_spec j).1

theorem compare (e : 0 < ε) : ∃ V ∈ 𝓝 (1 : H), ∀ {g g' U U' C D η η' θ L L' Λ}, L ∈ p.insts 𝒮 g U C D η → L' ∈ p.insts 𝒮 g' U' C D η' →
    Sections.Covers toH mat V C D g U g' U' → 1 ≤ C → 0 ≤ η → 0 < θ → 2 * θ ≤ D → 2 * θ ≤ (η' - η) * D → Λ ≤ ball 0 → Lies (range p.u)ᶜ Λ →
      cost L' θ Λ ≤ cost L θ Λ + (ε * θ + 6 * p.scale * C) * rk (span Λ) := by
  obtain ⟨h, q, N⟩ := 𝒮.cong (ε / 2) (by positivity)
  refine ⟨_, N fun j => (p.cond j).1, fun {g g' U U' C D η η' θ L L' Λ} m m' ⟨δ, ⟨u, v, eq⟩, s⟩ c a t d b l o => ?_⟩
  have := p.scale_pos
  obtain big | big := le_total θ (6 * p.scale * C)
  · refine (cost_latticeLength_le_mul_rank (ball_le m') l t.le).trans (le_add_of_nonneg_of_le (len_nonneg ..) ?_)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_of_le (by positivity) big) (rk_nonneg _)
  subst eq
  obtain ⟨S, M, y, R, f, r, k, rfl⟩ := m
  obtain ⟨S', M', y', R', f', r', k', rfl⟩ := m'
  have w : p.degree ≤ (1 + h) * p.degree := le_mul_of_one_le_left p.degree_pos.le (by linarith)
  have lt : η < η' := by nlinarith
  rw [← mul_div_cancel₀ ε two_ne_zero]
  refine cost_latticeLength_le_of_congruent (v _ δ p.degree_pos w w c (fun j => k.reads (p.lowered η j)) (fun j => k'.reads (p.lowered η' j)) (fun r ⟨i, j⟩ => ?_) t (by linarith)
    fun j => .inr (by dsimp only [id]; refine ⟨?_, ?_, ?_⟩ <;> linarith [p.le_scale j])) (fun j => (k.reads _).int) (fun j => (k'.reads _).int) f f' r r'
    p.marks.factor_spec l o t.le (by positivity)
  exact ⟨k'.periodic r j, k'.bdd.imp fun _ => .imp_right fun h x m => h x (k'.anti (by linarith) m), (k'.anti (by linarith)).trans (s _ ⟨by linarith, by linarith⟩)⟩

def sites : Set Site := p.used ∪ p.marks.S ∪ range p.u

theorem on_factor (j) : (p.marks.factor j).On p.sites := by
  have a := p.on_used
  have b (i) : (p.marks.w i).On p.sites := (p.marks.on_copies i).2.mono fun _ m => .inl (.inr m)
  cases j; exacts [(b 0).add (b 1), .mul (.sub .one ((a _).mono fun _ m => .inl (.inl m))) (b 0)]

variable [NeZero n] (ι : G →* H) (h : H) (b : GL (Fin n) ℚ_[ℓ]) (r : ℝ)

def problem (η₀ : ℝ) : Problem K n G where
  sites := p.sites
  free := range p.u
  countable := (p.countable.union p.marks.countable).union (countable_range _)
  subset := subset_union_right
  scale := p.scale
  scale_pos := p.scale_pos
  inst C θ g z := {L | ∃ D η, 2 * θ ≤ D ∧ 4 * θ ≤ (η - η₀) * D ∧ L ∈ p.insts 𝒮 (ι g * h) (tube (z.translate b) r) (C / 7) D η}
  mono l _ := fun ⟨D, η, a, b, m⟩ => ⟨D, η, a, b, instances_mono m (by gcongr) le_rfl⟩
  ball_le := fun ⟨_, _, _, _, m⟩ => ball_le m
  lies := fun ⟨_, _, _, _, _, _, _, _, _, s, _, e⟩ => e ▸ lies_sol (fun j => ((on_ordOp ..).mono (s.trans subset_union_right)).mul (p.on_factor j)) _
  new := p.marks.new
  isProj := p.marks.copies.orth.proj 1
  on_new := ((p.marks.on_copies 1).1.mul (p.marks.on_copies 1).2).mono (subset_sdiff.2 ⟨fun _ m => .inl (.inr m), p.marks.disjoint.symm⟩)

variable (K) in
def problems : Set (Problem K n G) := {P | ∃ (α : Type) (_ : Finite α) (p : Marked K A α), ∃ η₀ > 0, P = p.problem 𝒮 ι h b r η₀}

variable (K) {r} in
theorem uniform {toG : Γ →* G} {toSL : Γ →* SL(n, ℚ_[ℓ])} (rat : ∀ γ, ∃ δ, toH δ = ι (toG γ) ∧ (mat δ).1 = toSL γ) (pos : 0 < r) :
    Uniform toG toSL univ (problems K 𝒮 ι h b r) := by
  refine ⟨b, fun j c q V _ t big => ?_⟩
  obtain ⟨U, a, F, ω, ch, su, le⟩ : ∃ U a F ω, IsChart a U F ω ∧ Suits U F (fun _ : Unit => b) ∧ V ⊆ U := by
    obtain ⟨⟨a, l⟩, d, o, off⟩ := And.intro t.exists_box t.off
    obtain ⟨U, ω, ch, X, -⟩ := exists_charts a fun _ : Unit => b
    obtain ⟨s, u, X⟩ := X j (min c d) (by positivity)
    obtain ⟨F, x, y⟩ := ch j s u
    exact ⟨_, _, _, _, x, y, fun z m => X z (l m) (min_le_of_right_le (off z m)) fun _ => min_le_of_left_le (big z m)⟩
  obtain ⟨C₀, read⟩ := (𝒮.readableOn_chart su () pos).exists
  refine ⟨7 * C₀, fun γ => ?_⟩
  have := ((t.smul (b := (toSL γ).1) (by simp)).translate b.det_ne_zero).tube_smul (b := (toSL γ)⁻¹.1) (by rw [(toSL γ)⁻¹.2]; simp) pos
  filter_upwards [(tendsto_id.atTop_div_const (r := 7) (by simp)).eventually (this.and (eventually_ge_atTop (max C₀ 1)))] with C ⟨sh, hC⟩
  rintro _ ⟨α, _, p, η₀, e, rfl⟩ g z Θ θ o L ⟨D, η, d, l, m⟩
  rw [max_le_iff, id] at hC
  obtain ⟨M, slow, good⟩ := read (ι g * h) p.degree (max (2 * D) Θ)
  obtain ⟨R, f, s⟩ := exists_full K (fun i => Fin (𝒮.dim (ι g * h) p.degree M.level i)) p.injective
  have mem (y : V) : marked R (fun j => M.mat y (p.lowered ((η + η₀) / 2) j)) p.marks.factor ∈ p.insts 𝒮 _ (tube (y.1.translate b) r) C₀ (2 * D) _ :=
    ⟨_, M, y, R, f, s, (good y (le y.2)).mono le_rfl le_sup_left, rfl⟩
  refine ⟨_, ⟨_, _, _, _, inferInstance, R, _, _, _, f, s.trans subset_union_right, fun j => ⟨(p.marks.factor_spec j).1, p.on_factor j⟩, fun j => ?_, fun _ => rfl⟩,
    fun y => ⟨2 * D, (η + η₀) / 2, by linarith, by linarith, instances_mono (mem y) (by linarith) le_rfl⟩, fun J i _ Λ n k => ?_⟩
  · obtain ⟨-, s, a, x, y, e⟩ := slow (p.lowered ((η + η₀) / 2) j)
    simp only [e]
    exact margins_of_slow x y (fun v => mem_analyticOn (chart_analytic ch t le v.1.2)) (fun v y => ch.saturated.le _ _ (le y.2)) (fun y => ⟨y, le y.2, rfl⟩) le_sup_right
  have := p.scale_pos; have : 0 < C := by linarith
  obtain ⟨W, w, cmp⟩ := p.compare 𝒮 (ε := p.scale * (C / 7) / θ) (by positivity)
  obtain ⟨δ, x, y⟩ := rat γ
  have rank : rk (span Λ) ≤ J.rank := by rw [Bop.rank, ← Bop.span_lattice]; gcongr
  refine (cmp (instances_mono (mem z) hC.1 (by linarith)) m ?_ hC.2 (by nlinarith) o d (by linarith) (n.trans (Bop.deep_iff.1 i.deep)) k).trans ?_
  · refine ⟨δ, ⟨1, mem_of_mem_nhds w, by simp [x, mul_assoc]⟩, fun s i x m => ⟨act (toSL γ)⁻¹.1 x, ?_, ?_⟩⟩
    · have := sh ((toSL γ • z.1).translate b) ⟨_, ⟨z, z.2, rfl⟩, rfl⟩ s i.1 x m
      rwa [(toSL γ)⁻¹.2, norm_one, mul_one, ← Shtuka.translate_smul, ← Shtuka.sl_smul, inv_smul_smul] at this
    · rw [y]; exact act_act_inv (toSL γ).toGL x
  · grw [rank]; apply le_of_eq; simp only [problem]; field_simp; ring

end Marked
end SteinbergForms.Filling.Chow
