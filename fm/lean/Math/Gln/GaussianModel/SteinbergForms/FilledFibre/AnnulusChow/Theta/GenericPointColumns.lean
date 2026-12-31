import Gln.GaussianModel.SteinbergForms.FilledFibre.AnnulusChow.Defs
import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.PatternStep
import Gln.GaussianModel.SteinbergForms.FilledFibre.Discs.MatrixCounts

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Set Theta
open Local (Sections tube)
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (IsProj Deep)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Pt)
variable [SteinbergRankThree.Datum] {σ : Scale} {k K₀ K : Lin} [Tensor k] [Tensor K₀] [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {G H Δ A I J : Type} [Group G]
  [TopologicalSpace G] [Group H] [TopologicalSpace H] [Group Δ] {toH : Δ →* H} {mat : Δ →* GL (Fin (m + 1)) ℚ_[ℓ]} {𝒮 : Sections σ A toH mat} {ι : G →* H}
  {𝒰 : Ultrafilter I} (V : ValuedPow 𝒰 1 K) [IsScaled V] {θ η η₀ κ β ε N r t : ℝ}

theorem rank_lim_le {a : I → Bop K} (l : Limited 𝒰 a) (d : ∀ i, Deep 0 (a i)) (h : ∀ i, (a i).rank ≤ r) : (limitBoundedOperator V a).rank ≤ r :=
  le_of_tendsto (Bop.tendsto_len _) <| (eventually_gt_atTop 0).mono fun θ p => (div_le_iff₀' p).2 <|
    le_of_tendsto' (tendsto_len_limitBoundedOperator V θ l) fun i => ((d i).len_le p.le).trans (by grw [sub_zero, Bop.count_le_rank, h i])

theorem isProj_lim {a : I → Bop K} (l : Limited 𝒰 a) (h : ∀ i, IsProj (a i)) : IsProj (limitBoundedOperator V a) :=
  ⟨norm_limitBoundedOperator_le V (.of_forall (h · |>.deep)), by rw [← limitBoundedOperator_mul V l l]; simp only [(h _).idem]⟩

theorem eventually_rank_mul_len {s : Bop K} {T} (o : s.On T) (p : 0 < ε) :
    ∀ᶠ θ in atTop, ∀ y : Bop K, y.On Tᶜ → Deep 0 y → s.rank * y.len θ ≤ (s * y).len θ + 2 * ε * θ := by
  obtain ⟨t, t0, big⟩ := ((eventually_ge_atTop 0).and (((continuous_rk.tendsto _).comp (tendsto_lead_red s.lattice)).eventually_const_le
    (u := s.rank - ε) (by simpa [Bop.rank]))).exists
  filter_upwards [eventually_ge_atTop 0, (tendsto_id.const_mul_atTop p).eventually_ge_atTop t] with θ θ0 (l : t ≤ ε * θ) y oy d
  have a := Discs.count_mul_len_le (o.mul (Bop.on_power T (-t))) oy (θ - t)
  rw [((Bop.on_power ∅ (-t)).central y).right_comm, Limit.len_mul_power, Limit.count_mul_power, zero_sub, neg_neg, sub_neg_eq_add, sub_add_cancel] at a
  have one (a : Bop K) (t) := (a.count_le_rank t).trans a.rank_le_one
  have b := (y.len_sub_len_mem (sub_le_self θ t0)).2; have c := d.len_le θ0
  grw [sub_sub_cancel, one] at b; grw [sub_zero, one] at c
  linarith [mul_le_mul_of_nonneg_left b (s.count_nonneg t), mul_le_of_le_one_left t0 (one s t), mul_le_mul_of_nonneg_left c p.le,
    mul_le_mul_of_nonneg_right (show _ ≤ s.count t from big) (y.len_nonneg θ)]

namespace Problem
variable (Q : Problem K (m + 1) G)

def SmallColumnsAt (C N θ M : ℝ) (x : G × Pt (m + 1)) (a : Bop K) : Prop :=
  ∀ L ∈ Q.inst C ((N + 1) * θ) x.1 x.2, cost L θ (Q.old ⊔ a.lattice) + cost L (N * θ) Q.old ≤ M

def Pinned (N κ β ε : ℝ) (x : I → G × Pt (m + 1)) (π : Bop V.K) : Prop := ∃ C, ∀ F, ∀ᶠ θ in atTop, ∀ a : I → Bop K, Limited 𝒰 a →
  (∀ i, Q.Column univ (a i)) → (∀ᶠ i in 𝒰, Q.SmallColumnsAt C N θ (((N + 1) * κ + β) * θ + F) (x i) (a i)) → ((1 - π) * limitBoundedOperator V a).len θ ≤ ε * θ

variable {Q} in
theorem Column.off {S a} (h : Q.Column S a) : a.On Q.freeᶜ := h.on.mono fun _ => And.right

end Problem

variable {V} in
theorem Marked.pinned [Finite J] (p : Marked K A J) {h : H} {b} {x} {y : I → G × Pt (m + 1)}
    (conv : 𝒮.Converges V (fun i => ι (y i).1 * h) (fun i => tube ((y i).2.translate (b : GL (Fin (m + 1)) ℚ_[ℓ])) r) x) (lt : η₀ < η) (k0 : 0 < N)
    {X : V.K.Sub Unit} (oX : On (range p.u ∪ p.marks.S)ᶜ X) (pos : 0 < (p.config x η).mass)
    (small : β + (N + 1) * (κ - (1 - (p.config x η).countIn (p.mark V) ⊥) / 2) +
      ((p.config x η).countIn (p.mark V) ⊤ - (p.config x η).countIn (p.mark V) X) < (p.config x η).mass * ε) :
    ∃ π : Bop V.K, IsProj π ∧ π.On p.marks.Sᶜ ∧ π.val.range ≤ X ∧ (p.problem 𝒮 ι h b r η₀).Pinned V N κ β ε y π := by
  have c := (countable_range p.u).union p.marks.countable
  obtain ⟨δ, z, small⟩ := exists_pos_mul_lt (sub_pos.2 small) ((N + 11) / 2)
  obtain ⟨Z, _, o, -, -, e⟩ := V.exists_lim_between_off (A := fun _ => ⊥) (B := fun _ => ⊤) c oX (fun _ => Class.bot _) (fun _ => Class.top _) (by simp) (by simp) (by simp)
  obtain ⟨π, lπ, proj⟩ := exists_projs (𝒱 := 𝒰) c Z o
  obtain ⟨C, s, int, on, inst, mass, count⟩ := p.exists_ops conv
  have ls : Limited 𝒰 (s · (p.lowered η none)) := ⟨⟨_, countable_range _, fun _ => on ..⟩, 1, .of_forall fun _ => int ..⟩
  have r₁ : (p.config x η).mass ≤ (limitBoundedOperator V (s · (p.lowered η none))).rank := le_of_forall_pos_le_add fun ε z => sub_le_iff_le_add.1 <|
    ge_of_tendsto (Bop.tendsto_len _) <| by
      filter_upwards [(mass η).ge ε z, eventually_gt_atTop 0] with θ h t using (le_div_iff₀ t).2 (ge_of_tendsto (tendsto_len_limitBoundedOperator V θ ls) h)
  have P := isProj_lim V lπ (proj · |>.1); have oP := on_limitBoundedOperator V (.of_forall (proj · |>.2.1))
  refine ⟨_, P, oP.mono (by simp), fun v i => ?_, 7 * C, fun F => ?_⟩
  · have := lπ.tame.sites
    have l := V.lim_mono (X := fun i => (π i).val.graph) (Y := fun i => (Z i).comap .snd) (.of_forall fun i => by
      rw [← Lin.Sub.map_le_iff, ← (proj i).2.2]; simp [Lin.Map.range, Lin.Map.image, Lin.Sub.relImage])
    rw [(lπ.tends V).lim, V.lim_comap_snd, e] at l
    obtain ⟨v, -, rfl⟩ := Lin.Map.mem_image.1 i
    simpa using @l (Sum.elim v ((limitBoundedOperator V π).val v)) (show (limitBoundedOperator V π).val.graph.Rel v _ by simp)
  have bot := (count η (fun _ => ⊥) fun _ => Class.bot _).ge δ z
  filter_upwards [bot, (tendsto_id.const_mul_atTop k0).eventually bot, (count η (fun _ => ⊤) fun _ => Class.top _).ge δ z, eventually_gt_atTop 0,
    (tendsto_id.const_mul_atTop z).eventually_ge_atTop F, eventually_rank_mul_len (on_limitBoundedOperator V (.of_forall (on · (p.lowered η none)))) z] with θ b₁ b₂ top t big mul a la col cheap
  obtain ⟨D, d₁, d₂⟩ := ((eventually_ge_atTop (2 * ((N + 1) * θ))).and ((tendsto_id.const_mul_atTop (sub_pos.2 lt)).eventually_ge_atTop (4 * ((N + 1) * θ)))).exists
  refine le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right r₁ (Bop.len_nonneg ..)).trans <| (mul _ ((Bop.On.one.sub (oP.mono (by simp))).mul
    (on_limitBoundedOperator V (.of_forall (col · |>.off)))) (P.compl.deep.mul (t := 0) (norm_limitBoundedOperator_le V (.of_forall (col · |>.deep))))).trans <| le_sub_iff_add_le.1 ?_) pos
  rw [← limitBoundedOperator_one V, ← limitBoundedOperator_sub V, ← limitBoundedOperator_mul V, ← limitBoundedOperator_mul V]
  refine le_of_tendsto (tendsto_len_limitBoundedOperator V θ) ?_
  filter_upwards [b₁, b₂, top, (count η Z fun i => On.mono (o i) (by simp)).le δ z θ t, inst D η, cheap] with n b₁ b₂ top mark inst cheap
  replace cheap := cheap _ ⟨D, η, d₁, d₂, Marked.instances_mono inst (by linarith) le_rfl⟩
  have i (j) := int n (p.lowered η j); have o (j) := on n (p.lowered η j)
  have key := p.marks.len_le_jets i o (proj n).1 ((proj n).2.1.mono (by simp)) (p.marks.w 1 * a n) θ
  have u := p.marks.cost_latticeLength_sup_eq_half_add_len_jets i o (N := (p.marks.w 1 * a n).lattice) (by
    rw [Marks.w, ← p.marks.copies.mul_w, mul_assoc]; exact Bop.lattice_mul_le _ (Bop.deep_zero_iff.1 ((p.marks.copies.deep_w 1).mul (col n).deep))) θ
  have new : p.marks.new * a n = a n := (col n).new
  rw [← Bop.lattice_mul, ← mul_assoc, ← Marks.new, new] at u
  simp only [Problem.old, Marked.problem, u, p.marks.cost_latticeLength_compl_eq_half i o] at cheap
  simp only [id, V.lim_bot, V.lim_top, e, (proj n).2.2] at b₁ b₂ top mark big key
  have v := (p.marks.on_copies 1).1
  rw [← Bop.len, ← new, Marks.new, ← mul_assoc, mul_assoc (p.marks.v 1), ((((o none).commute v p.marks.disjoint).mul_left
    ((Commute.one_left _).sub_left ((proj n).2.1.commute v (by simp [Set.disjoint_left]))))).left_comm]
  grw [Bop.len_mul_le_right (by simpa using p.marks.copies.deep_v 1)]
  linarith [mul_lt_mul_of_pos_right small t]

variable [IsTopologicalGroup H] {c : Generic (m := m) (H := H) (A := A) k K₀ K} [Complete k] [IsRich k] [Complete K₀] {p : Pattern k A} {d : ℕ} {b : ℝ}
  (reg : (p.map c.far).Regular c.family d b) (pb : 0 < b) (t0 : 0 < t) (cts : ContinuousAt (fun t => rk ((p.map c.far).step c.family t)) t)

variable (𝒮 ι c p t) in
abbrev Generic.step (x : I → G × Pt (m + 1)) : V.K.Sub Unit := (p.map ((V.diag one_pos).comp c.const)).step (c.value 𝒮 ι V x) t

include reg pb t0 cts

variable {V} in
theorem Generic.Good.rk_step_le {x} (good : c.Good 𝒮 ι V x) : rk (c.step 𝒮 ι V t p x) ≤ rk ((p.map c.far).step c.family t) := by
  refine ge_of_tendsto (x := 𝓝[>] t) cts.continuousWithinAt (eventually_nhdsWithin_of_forall fun u l => ?_)
  obtain ⟨g, g0, rfl⟩ : ∃ g > 0, u = t + 2 * g := ⟨(u - t) / 2, half_pos (sub_pos.2 l), by ring⟩
  obtain ⟨ν, n0, n1⟩ := exists_between (mul_pos pb g0)
  have r : (p.map ((V.diag one_pos).comp c.const)).Regular (c.value 𝒮 ι V x) d b := HaveSameType.regular (l := ()) good reg
  have x := r.excess_step_le_reading (t := t + g) t0.le n0 (by linarith) ⊥; have y := reg.reading_le_excess_step (s := t + g) (t := t + 2 * g) (by positivity) n0 (by linarith) ⊥
  rw [(same_config good p (by positivity) ν).2, excess_bot₂] at x; rw [excess_bot₂] at y; exact x.trans y

set_option maxHeartbeats 400000 in
theorem Generic.IsDense.exists_pinned (h : c.IsDense 𝒮 ι) (cont : Continuous ι) (e : 0 < ε) : ∃ β > 0, ∀ Z : Set Site, Z.Countable → (∀ a, On Zᶜ (p.mark a)) →
    ∀ N > 0, ∃ Q ∈ Marked.problems K 𝒮 ι c.adele c.matrix (Real.exp c.ratio), ∃ κ ≥ 0, ∃ v : Fin 2 → Bop K, Disjoint Q.sites Z ∧ Q.Spreads v ∧
      Q.Fills univ ((rk ((p.map c.far).step c.family t) - ε) / 2) κ ∧ ∀ {I} {𝒰 : Ultrafilter I} (V : ValuedPow 𝒰 1 K) [IsScaled V] {x}, c.Good 𝒮 ι V x →
        𝒮.Converges V (fun i => ι (x i).1 * c.adele) (fun i => tube ((x i).2.translate c.matrix) (Real.exp c.ratio)) (c.value 𝒮 ι V x) → ∃ π : Bop V.K, IsProj π ∧
          π.rank ≤ rk ((p.map c.far).step c.family t) / 2 ∧ (∀ j, (limitBoundedOperator V (fun _ => v j) * π).val.range ≤ c.step 𝒮 ι V t p x) ∧ Q.Pinned V N κ β ε x π := by
  have upper := fun {I} {𝒰 : Ultrafilter I} (V : ValuedPow 𝒰 1 K) [IsScaled V] {x} (g : c.Good 𝒮 ι V x) => g.rk_step_le reg pb t0 cts
  obtain ⟨s, lt, s0, close⟩ := ((lt_mem_nhds t0).and (cts.tendsto.eventually_const_lt (sub_lt_self _ e))).exists_lt
  obtain ⟨g, g0, eg⟩ : ∃ g > 0, t = s + 5 * g := ⟨(t - s) / 5, by linarith, by ring⟩
  have D0 := p.degree_pos
  obtain ⟨ν, n0, n1⟩ := exists_between (mul_pos pb g0)
  obtain ⟨μ, μ0, mass⟩ := exists_between (show 0 < (b * ν / (p.degree + (s + 3 * g))) ^ d by positivity)
  refine ⟨μ * ε / 10, by positivity, fun Z cZ oZ N N0 => ?_⟩
  obtain ⟨τ, τ0, eτ⟩ := exists_pos_mul_lt (lt_min (show 0 < μ * ε / 10 by positivity) (half_pos μ0)) (N + 1)
  rw [lt_min_iff] at eτ
  have w0 : 0 < p.degree + (s + 3 * g) := by positivity
  obtain ⟨M, M0, le, ord⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop ν).and (eventually_all.2 fun a => eventually_ge_atTop (p.order a - (s + 3 * g))))).exists
  obtain ⟨P, e₁, e₂, -, e₄, dZ⟩ := exists_marked (K := K) cZ (fun a => c.const.on (oZ a)) w0 M0 (·.elim (p.probe, ν) fun a => (p.site a, p.order a - (s + 3 * g)))
    (Option.forall.2 ⟨le, ord⟩)
  obtain ⟨η, η0, near⟩ := (eventually_lower h.continuous w0 P.cond τ0).exists_gt
  have mark {I} {𝒰 : Ultrafilter I} (V : ValuedPow 𝒰 1 K) : P.mark V = (p.map ((V.diag one_pos).comp c.const)).mark := by unfold Marked.mark; rw [e₄]; rfl
  have config {I} {𝒰 : Ultrafilter I} (V : ValuedPow 𝒰 1 K) (x : Family V.K A) : P.config x 0 = (p.map ((V.diag one_pos).comp c.const)).config x (s + 3 * g) ν := by
    simp only [Marked.config, e₁]; unfold Marked.lowered; simp only [sub_zero, e₂]; rfl
  have off {I} {𝒰 : Ultrafilter I} (V : ValuedPow 𝒰 1 K) (x t) : On (range P.u ∪ P.marks.S)ᶜ (c.step 𝒮 ι V t p x) :=
    Pattern.on_step _ (mark V ▸ fun a => (V.diag one_pos).on (on_range (P.marks.on_proj a))) _
  have ov (j) := (P.marks.on_copies j).1.mul (P.marks.on_copies 1).2
  have dv (i j) := (P.marks.copies.deep_v i).mul (θ := 0) (P.marks.copies.deep_w j)
  have mul (a i j b) : P.marks.v a * P.marks.w i * (P.marks.v j * P.marks.w b) = if i = j then P.marks.v a * P.marks.w b else 0 := by
    rw [mul_assoc, ← mul_assoc (P.marks.w i), P.marks.copies.w_mul_v]; split; exacts [by rw [P.marks.copies.mul_w], by simp]
  refine ⟨_, ⟨_, inferInstance, P, _, half_pos η0, rfl⟩, _, ?pos, (P.marks.v · * P.marks.w 1), dZ,
    ⟨fun j => ⟨dv j 1, (ov j).mono fun _ m => .inl (.inr m), mul j 1 1 1⟩, (P.marks.v 1 * P.marks.w ·), dv 1, (mul 1 · · 1)⟩,
    P.fills cont (κ := 1 - ((p.map c.far).config c.family (s + 3 * g) ν).countIn (p.map c.far).mark ⊥) (fun u z m U n => ?_) (Real.exp_pos _) (half_pos η0)
      (lt_add_of_pos_right _ τ0), fun V _ x good conv => ?_⟩
  case pos => exact div_nonneg (add_nonneg (sub_nonneg.2 (Config.count_le_one ..)) τ0.le) zero_le_two
  · obtain ⟨Y, y, tame⟩ := Local.exists_tame m
    obtain ⟨𝒱, V, y, free, sub, good⟩ := h.dense u z m _ (inter_mem y (Local.tendsto_translate c.matrix.1 n))
    have : Local.Unbounded 𝒱 := ⟨_, tendsto_natCast_atTop_atTop.mono_left free⟩
    have r : (p.map ((V.diag one_pos).comp c.const)).Regular (c.value 𝒮 ι V fun i => (u, y i)) d b := HaveSameType.regular (l := ()) good reg
    refine ⟨ℕ, 𝒱, V, fun i => (y i).translate c.matrix, c.value 𝒮 ι V fun i => (u, y i), range_subset_iff.2 fun i => (sub (mem_range_self i)).2,
      𝒮.converges_limit V _ ((tame.mono fun _ m => (sub m).1).range_translate _) (Real.exp_pos _), _, off V (fun i => (u, y i)) (s + 2 * g), ?_, ?_⟩
    · have x := reg.excess_step_le_reading (t := s + g) s0.le n0 (by linarith) ⊥; have y := r.reading_le_excess_step (s := s + g) (t := s + 2 * g) (by positivity) n0 (by linarith) ⊥
      rw [(same_config good p (by positivity) ν).2, excess_bot₂] at y; rw [excess_bot₂] at x; exact close.trans_le (x.trans y)
    · have := r.fills_step (t := s + 3 * g) (s := s + 2 * g) n0 (by linarith)
      rw [config, mark, ← (same_config good p (by positivity) ν).1, sub_add, sub_le_sub_iff_left, le_sub_iff_add_le]; exact Eq.ge this
  have r : (p.map ((V.diag one_pos).comp c.const)).Regular (c.value 𝒮 ι V x) d b := HaveSameType.regular (l := ()) good reg
  have weight : |(1 - (P.config (c.value 𝒮 ι V x) η).mass) - (1 - (P.config (c.value 𝒮 ι V x) 0).mass)| ≤ τ := by
    have this (C : Config V.K (Option (Fin p.n))) : 1 - C.mass = C.count (·.elim ⊥ fun _ => ⊤) := by
      rw [Config.mass, sub_sub_cancel, C.rk_ker]; exact C.count_comap (Y := (·.elim ⊥ fun _ => ⊤)) (fun _ : Unit => none) (by simp [Option.forall])
    simp only [this, Marked.config, e₁]; unfold Marked.lowered; simp only [sub_zero]; exact near (HaveSameType.sameCounts good () w0) _
  replace near (X) : |(P.config (c.value 𝒮 ι V x) η).countIn (P.mark V) X - (P.config (c.value 𝒮 ι V x) 0).countIn (P.mark V) X| ≤ τ := by
    simp only [Marked.config, e₁]; unfold Marked.lowered; simp only [sub_zero]; exact near (HaveSameType.sameCounts good () w0) _
  have top := Config.span_le.1 (r.span_le_step (s := s + 3 * g) (t := t) (by positivity) n0 (by nlinarith))
  have bot := (same_config good p (t := s + 3 * g) (by positivity) ν).1
  replace mass := mass.le.trans (r.mass (t := s + 3 * g) (by positivity) n0 (by rw [Pattern.map_degree]; nlinarith))
  rw [← config, ← mark] at top bot; rw [← config] at mass
  change (P.config (c.value 𝒮 ι V x) 0).countIn (P.mark V) ⊥ = _ at bot
  change (P.config (c.value 𝒮 ι V x) 0).countIn (P.mark V) (c.step 𝒮 ι V t p x) = (P.config (c.value 𝒮 ι V x) 0).countIn (P.mark V) ⊤ at top
  have := mul_pos N0 τ0
  replace mass : μ / 2 < (P.config (c.value 𝒮 ι V x) η).mass := by linarith [le_of_abs_le weight, show μ ≤ (P.config (c.value 𝒮 ι V x) 0).mass from mass]
  rw [← bot]
  obtain ⟨π, proj, o, sub, pin⟩ := P.pinned (ε := ε) (β := μ * ε / 10) (κ := (1 - (P.config (c.value 𝒮 ι V x) 0).countIn (P.mark V) ⊥ + τ) / 2) conv (half_lt_self η0) N0
    (off V x t) (by linarith) (by
      linarith [le_of_abs_le (near ⊥), le_of_abs_le (near ⊤), neg_le_of_abs_le (near (c.step 𝒮 ι V t p x)), mul_le_mul_of_nonneg_left (le_of_abs_le (near ⊥)) N0.le,
        mul_lt_mul_of_pos_right mass e])
  have oj (j) := on_limitBoundedOperator V (.of_forall fun _ => ov j)
  have new := P.marks.copies.orth.proj 1
  refine ⟨π * limitBoundedOperator V fun _ => P.marks.new, proj.mul (isProj_lim V (.const _) fun _ => new) (o.commute (oj 1) disjoint_compl_left), ?_, fun j => ?_,
    pin.imp fun _ h F => (h F).mono fun θ h a l col k => ?_⟩
  · refine (o.rank_mul (oj 1) disjoint_compl_left).trans_le (mul_le_mul ((rk_mono sub).trans (upper V good))
      (rank_lim_le V (.const _) (fun _ => new.deep) fun _ => ?_) (Bop.rank_nonneg _) (rk_nonneg _))
    grw [Bop.rank_mul_le_left, ← P.marks.copies.v_mul, Bop.rank_mul_le_right, P.marks.rank]
  · rw [← (o.commute (oj j) disjoint_compl_left).left_comm, Bop.range_mul]; exact (Lin.Map.image_mono _ le_top).trans sub
  · rw [one_sub_mul, mul_assoc, ← limitBoundedOperator_mul V (.const _) l, show (fun i => P.marks.new * a i) = a from funext (col · |>.new), ← one_sub_mul]; exact h a l col k

end SteinbergForms.Filling.Chow
