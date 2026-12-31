import Gln.GaussianModel.SteinbergForms.FilledFibre.FibreMap.LimitsInMeasure
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Flags.RemezMeans
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.SectionValuations

noncomputable section

namespace SteinbergForms.Filling.Map
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Cover.Points (deep)
open Cover.Flags (share)
open Divisor (std deg)
open scoped MatrixGroups

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {G ι κ : Type} [Group G] {ε δ θ t s : ℝ} {a b : Y.Pt → Bop K} {D : Divisor n}

def loss (t : ℝ) (c : Bop K) : ℝ := c.rank - c.count t

theorem loss_nonneg (t) (c : Bop K) : 0 ≤ loss t c := sub_nonneg.2 (c.count_le_rank t)

theorem loss_anti (c : Bop K) (l : s ≤ t) : loss t c ≤ loss s c := sub_le_sub_left (c.count_mono l) _

@[fun_prop] theorem bdd_loss {P : Type} (t) (a : P → Bop K) : Bdd fun y => loss t (a y) :=
  .of_mem fun _ => ⟨loss_nonneg .., (sub_le_self _ (Bop.count_nonneg ..)).trans (Bop.rank_le_one _)⟩

theorem exists_sum (h : a ∈ Y.ring) (k : b ∈ Y.ring) : ∃ c ∈ Y.ring, ∀ t y, loss t (a y) + loss t (b y) ≤ 2 * loss t (c y) := by
  obtain ⟨S, c, o⟩ := Y.exists_sites (a := ![a, b]) (Fin.forall_fin_two.2 ⟨h, k⟩)
  obtain ⟨P⟩ := FilledFibreForms.nonempty_packing (K := K) (ι := Fin 2) c
  obtain ⟨e, off, l, i, r⟩ := Bop.exists_proj_off c (X := (Bop.val P.q).range) (Class.HasMap.image P.on_q (Class.top _))
  have p : Bop.IsProj e := ⟨by simpa, i⟩
  replace r : e.rank = 1 / 2 := by have := P.rank_q; simp [Bop.rank, ← r] at this ⊢; linarith
  have r' := Bop.rank_one_sub i
  have p' : Bop.IsProj (1 - e) := ⟨Bop.Deep.sub (by simp [Bop.Deep]) p.1, IsIdempotentElem.one_sub i⟩
  have off' : (1 - e).On Sᶜ := .sub .one off
  refine ⟨(fun _ => e) * a + (fun _ => 1 - e) * b, add_mem (Y.ring.mul_mem ⟨0, Y.const_mem _⟩ h) (Y.ring.mul_mem ⟨0, Y.const_mem _⟩ k), fun t y => ?_⟩
  have u : (a y).On S := o 0 y
  have v : (b y).On S := o 1 y
  have count := Bop.count_add_le t (e * a y) ((1 - e) * b y)
  rw [p.count_mul off u disjoint_compl_left, p'.count_mul off' v disjoint_compl_left] at count
  have rank : (e * a y).rank + ((1 - e) * b y).rank ≤ (e * a y + (1 - e) * b y).rank := by
    have z : e * (1 - e) = 0 := by simp [mul_sub, i]
    have x : e * (e * a y + (1 - e) * b y) = e * a y := by simp [mul_add, ← mul_assoc, z, i]
    have w : (e * a y + (1 - e) * b y) * (1 - e) = (1 - e) * b y := by
      rw [add_mul, mul_assoc, mul_assoc, (u.commute off' disjoint_compl_right).eq, (v.commute off' disjoint_compl_right).eq]
      simp [← mul_assoc, z, p'.2]
    refine le_of_le_of_eq ?_ ((Bop.val e).rk_exact (Bop.val (e * a y + (1 - e) * b y)).range)
    rw [← Bop.range_mul, x, add_comm]
    refine add_le_add (rk_mono (le_inf ?_ ?_)) le_rfl
    · nth_rw 1 [← w, Bop.range_mul]; exact Lin.Map.image_mono _ le_top
    · rw [Lin.Map.ker, ← Lin.Map.image_le_iff, ← Bop.range_mul, ← mul_assoc, z]; simp
  rw [off.rank_mul u disjoint_compl_left, off'.rank_mul v disjoint_compl_left] at rank
  simp only [loss, Pi.add_apply, Pi.mul_apply, r, r'] at rank count ⊢; linarith

omit [SteinbergRankThree.Datum] in
theorem range_mul_unit {u v : Bop K} (h : u * v = 1) (c) : (Bop.val (c * u)).range = (Bop.val c).range := by
  have l (a b : Bop K) : (Bop.val (a * b)).range ≤ (Bop.val a).range := by rw [Bop.range_mul]; exact Lin.Map.image_mono _ le_top
  exact (l ..).antisymm (by simpa only [mul_assoc, h, mul_one] using l (c * u) v)

theorem exists_packed [Fintype ι] [Fintype κ] {f : Y.Pt → K.Map κ ι} (h : Y.IsMatrix D f) : ∃ r : ℝ, ∃ b ∈ Y.ring, ∀ y,
    rk (f y).range = r * (b y).rank ∧ ∀ t, len ((f y).act (ball 0)) (ball t) = r * (b y).len t := by
  obtain ⟨a, m, e⟩ := h
  obtain ⟨S, c, o⟩ := Y.exists_sites fun p : ι × κ => ⟨D, m p.1 p.2⟩
  obtain ⟨r, u, w, -, -, h⟩ := FilledFibreForms.exists_pack K κ ι c
  refine ⟨r, ∑ i, (fun _ => u i) * ∑ j, a i j * fun _ => w j,
    sum_mem fun i _ => Y.ring.mul_mem ⟨0, Y.const_mem _⟩ (sum_mem fun j _ => Y.ring.mul_mem ⟨D, m i j⟩ ⟨0, Y.const_mem _⟩), fun y => ?_⟩
  obtain ⟨l, k⟩ := h (V := (⊤ : K.Sub Unit)) (f := a.map (· y)) (Class.top _) fun i j => o (i, j) y
  refine ⟨by rw [← e, ← FilledFibreForms.rk_columns_top, k]; simp [Bop.rank], fun t => ?_⟩
  have := l t
  rw [FilledFibreForms.columns, lat_top, ball_right, ← ball_left, act_left] at this
  rw [← ball_left, len_left _ _ ((Bop.act_toMap_within _).trans (by within))] at this
  simpa [e, Bop.len, Bop.lattice] using this

variable [n.AtLeastTwo] (T : Y.Toric G)

def Keeps (ε : ℝ) (a : Y.Pt → Bop K) (b : SL(n, ℚ_[ℓ])) : Prop := ∃ t, ∀ g, ∀ r ≥ 0, ((deep T r).mean fun y => loss t (a (T.move (g, b) y))) ≤ ε

variable {T}

omit [n.AtLeastTwo] in
theorem tendsto_near {b : ℕ → SL(n, ℚ_[ℓ])} (h : ∀ L, b L ∈ Cover.Flags.near n (L + 1)) : Tendsto b atTop (𝓝 1) := by
  refine Matrix.SpecialLinearGroup.isClosedEmbedding_val.tendsto_nhds_iff.2 (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun L => h L 0 i j) ?_))
  simp only [zpow_neg, zpow_natCast]
  exact ((tendsto_pow_atTop_atTop_of_one_lt Bop.one_lt).comp (tendsto_add_atTop_nat 1)).inv_tendsto_atTop

theorem exists_std (h : a ∈ Y.ring) : ∃ w > (0 : ℝ), ∃ u ∈ Y.forms (std n fun _ => w), Y.Integral (std n fun _ => w) (a * u) ∧ Y.gauss.rank (a * u) = Y.gauss.rank a := by
  obtain ⟨D, D0, m⟩ := Y.exists_divisor (a := fun _ : Unit => a) fun _ => h
  obtain ⟨u, v, i, -⟩ := Y.exists_unit (D := std n (deg D) - D) (by simp) Set.countable_empty
  obtain ⟨w, w0, l⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun k => eventually_ge_atTop (deg D k))).exists
  have le : std n (deg D) ≤ std n fun _ => w := by simp only [Divisor.std_apply]; gcongr; exact l _
  obtain ⟨t, int⟩ := (Y.gauss.eventually_integral (Y.forms_mono le (Y.mul_mem' (m ()) i.1.1))).exists
  have e : a * (pw t * u) = pw t * (a * u) := by rw [← mul_assoc, ← power_comm₂, mul_assoc]
  refine ⟨w, w0, pw t * u, Y.forms_mono ((sub_le_self _ D0).trans le) (Y.mul_mem' (Y.const_mem _) i.1.1), ?_⟩
  rw [e, Y.gauss.rank_power_mul₂]
  exact ⟨Fibre.integral_iff.1 int, Y.gauss.mean.congr_ae (f := fun y => ((a * u) y).rank) (g := fun y => (a y).rank)
    ((i.3.filter_mono Y.gauss.ae_le).mono fun y h => congrArg rk (range_mul_unit h (a y)))⟩

theorem exists_keeps (E : T.Ergodic) (h : a ∈ Y.ring) (e : 0 < ε) (L : ℕ) : ∃ b ∈ Cover.Flags.near n (L + 1), Keeps T ε a b⁻¹ := by
  obtain ⟨w, w0, u, mu, int, rank⟩ := exists_std h
  obtain ⟨D, m⟩ := h
  obtain ⟨C, bound⟩ := Y.bounded mu
  obtain ⟨θ, lt, θ0⟩ := (((Y.gauss.tendsto_length int.1 0).eventually_const_lt (sub_lt_self _ (half_pos e))).and (eventually_gt_atTop 0)).exists
  replace lt := lt.trans_le ((div_le_iff₀' (a := share Y.gauss θ (a * u)) θ0).2 (by simpa only [sub_zero] using Cover.Flags.length_le Y.gauss (a * u) θ0.le))
  obtain ⟨κ, R⟩ := Cover.Flags.exists_rate (half_pos e)
  obtain ⟨Θ, big⟩ := ((tendsto_id.const_mul_atTop R.2).eventually_ge_atTop (4 * θ + 2 * ((L + 1 : ℕ) + 2 * (n - 1)) * (w * (T.size 0 + T.size 1)))).exists
  obtain ⟨b, near, le⟩ := R.remez (L := L + 1) (Θ := Θ) E int w0 θ0 (by simp) big
  refine ⟨b, near, Θ + C + 1, fun g r r0 => ?_⟩
  obtain ⟨ρ, ρ0, z, eq⟩ : ∃ ρ : Fin 2 → Fin n → ℝ, 0 ≤ ρ ∧ (∀ k, ρ k 0 = 0) ∧ T.vertex 1 ρ = deep T r :=
    ⟨fun k i => if i = 0 then 0 else r k, fun k i => ite_nonneg le_rfl (r0 k), by simp, rfl⟩
  have one : b ∈ Cover.Flags.near n 1 := fun k i j => (near k i j).trans (zpow_le_zpow_right₀ Bop.one_lt.le (by omega))
  have s : share (T.vertex b ρ) Θ (a * u) ≤ share (T.vertex b ρ) (Θ + C) a := by
    unfold share
    refine Weight.mono_ae _ ?_
    filter_upwards [(T.vertex b ρ).ae_le bound, eventually_all.2 fun k => Cover.Flags.ord_coord T one ρ0 (z k)] with y h o
    exact Bop.Deep.count_mul_right (s := -C) (b := u y) (by simpa [Divisor.std_apply, o, Bop.Deep] using h) _ (by simp)
  have lo := Cover.Flags.le_length (T.vertex b ρ) a (lt_add_one (Θ + C)).le
  have hi := Cover.Flags.length_le (deep T r) (a ∘ T.move (g, b⁻¹)) (lt_add_one (Θ + C)).le
  rw [← T.length_move (g, b⁻¹) _ _ _ _ m, inv_mul_cancel, eq] at lo
  have := ((deep T r).rank_eq Y.gauss (T.move_mem (g, b⁻¹) m)).trans (T.rank_move m _)
  replace le := le ρ ρ0 z
  simp only [loss, Weight.map_sub]
  simp only [share, Frames.List.rank, Function.comp_apply] at *
  linarith

theorem frequently_keeps (E : T.Ergodic) (h : a ∈ Y.ring) (e : 0 < ε) : ∃ᶠ b in 𝓝 1, Keeps T ε a b := by
  choose b near k using exists_keeps E h e
  simpa only [inv_one] using (tendsto_near near).inv.frequently (.of_forall k)

theorem Keeps.mono {g} (h : Keeps T δ b g) (l : ∀ t y, loss t (a y) ≤ 2 * loss t (b y)) (e : 2 * δ ≤ ε) : Keeps T ε a g := h.imp fun t h k r p => by
  grw [← e, ← h k r p, ← Weight.const_mul]
  exact Weight.mono _ fun y => l ..

variable (T) in
def flags : Filter SL(n, ℚ_[ℓ]) := ⨅ p : Y.ring × Set.Ioi (0 : ℝ), 𝓝 1 ⊓ 𝓟 {b | Keeps T p.2 p.1 b}

theorem flags_le : flags T ≤ 𝓝 1 := iInf_le_of_le (0, ⟨1, by simp⟩) inf_le_left

theorem eventually_keeps (h : a ∈ Y.ring) (e : 0 < ε) : ∀ᶠ b in flags T, Keeps T ε a b := by
  have (p : Y.ring × Set.Ioi (0 : ℝ)) : ∀ᶠ b in flags T, Keeps T p.2 p.1 b := mem_iInf_of_mem p (mem_inf_of_right (mem_principal_self _))
  simpa only using this (⟨a, h⟩, ⟨ε, e⟩)

theorem neBot_flags (E : T.Ergodic) : (flags T).NeBot := by
  refine iInf_neBot_of_directed (fun p q => ?_) fun p => frequently_iff_neBot.1 (frequently_keeps E p.1.2 p.2.2)
  obtain ⟨c, m, l⟩ := exists_sum p.1.2 q.1.2
  refine ⟨(⟨c, m⟩, ⟨min p.2.1 q.2.1 / 2, half_pos (lt_min p.2.2.out q.2.2.out)⟩), ?_, ?_⟩ <;> refine inf_le_inf_left _ (principal_mono.2 fun b h => ?_)
  · exact Keeps.mono h (fun t y => (le_add_of_nonneg_right (loss_nonneg ..)).trans (l t y)) (by dsimp; linarith [min_le_left p.2.1 q.2.1])
  · exact Keeps.mono h (fun t y => (le_add_of_nonneg_left (loss_nonneg ..)).trans (l t y)) (by dsimp; linarith [min_le_right p.2.1 q.2.1])

end SteinbergForms.Filling.Map
