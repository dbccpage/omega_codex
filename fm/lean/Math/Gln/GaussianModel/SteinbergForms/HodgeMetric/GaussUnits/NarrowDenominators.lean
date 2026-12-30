import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.LeastRank
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Monomials.Basic

noncomputable section

namespace SteinbergForms.Tame

open GaussianFoundations GaussianFoundations.Laurent Maass RankTwoForms Filter Topology Filling Cover Cover.Frac
open ValuedField hiding Lies
open SteinbergRankThree (Bop)
open Filling.Divisor (volume)

variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} (𝒰 : Ultrafilter ℕ) {c f d : ℕ → Y.ring} {D E : Filling.Divisor n}
  {J : Type} [Fintype J] {U : Set Site} {a : Y.Pt → Bop K} {η δ p : ℝ}

def Narrow (D : Filling.Divisor n) (f : ℕ → Y.ring) : Prop := ∀ η > 0, ∀ᶠ i in 𝒰, (f i).1 ∈ Y.forms (D + wt n η)

def Unital (c : ℕ → Y.ring) : Prop := ∀ η > 0, ∀ᶠ i in 𝒰, NearUnit Y η η (c i).1

variable {𝒰}

theorem Narrow.mul (h : Narrow 𝒰 D f) (k : Narrow 𝒰 0 c) : Narrow 𝒰 D (f * c) := fun η p => by
  filter_upwards [h _ (half_pos p), k _ (half_pos p)] with i h k using Y.mul_mem' h k (by simp [add_assoc, ← _root_.map_add])

theorem Narrow.smul (h : Narrow 𝒰 D f) (g : Laurent.Sym) : Narrow 𝒰 D (g • f) := fun η p => (h η p).mono fun _ => Y.perm_mem g

theorem Unital.narrow (h : Unital 𝒰 c) : Narrow 𝒰 0 c := fun η p => (h η p).mono fun _ h => by simpa using h.1.mem

theorem Unital.mul (h : Unital 𝒰 c) (k : Unital 𝒰 d) : Unital 𝒰 (c * d) := fun η p => by
  filter_upwards [h _ (half_pos p), k _ (half_pos p)] with i h k using (h.mul k).mono

theorem Unital.smul (h : Unital 𝒰 c) (g : Laurent.Sym) : Unital 𝒰 (g • c) := fun η p => (h η p).mono fun _ h => h.perm g

theorem vanishes_mono (h : Y.gauss.Vanishes (D + wt n δ) (p - δ) a) (l : δ ≤ η) {ε} (k : δ ≤ ε) : Y.gauss.Vanishes (D + wt n η) (p - ε) a :=
  h.change (Y.forms_mono (add_le_add le_rfl (wt_mono l)) h.mem) (by simp; linarith)

theorem eventually_normal (p : 0 < η) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ a ∈ Y.forms (wt n δ), 1 - δ ≤ Y.gauss.rank a → ∃ d ∈ Y.forms (wt n η), NearUnit Y η η (a * d) := by
  have pos := (ample_wt (n := n) (half_pos p)).volume_pos
  have c : Continuous fun δ => volume (wt n δ + wt n (η / 2)) := Divisor.continuous_volume ..
  have h : ∀ᶠ δ in 𝓝 0, volume (wt n δ + wt n (η / 2)) * (1 - η) < (1 - δ) * (volume (wt n (η / 2)) * (1 - δ) - δ) :=
    (c.mul_const _).continuousAt.eventually_lt (by fun_prop) (by simpa [pos])
  filter_upwards [nhdsWithin_le_nhds h, Ioo_mem_nhdsGT (half_pos p), Ioo_mem_nhdsGT one_pos] with δ h ⟨q, l⟩ ⟨_, one⟩ a m r
  obtain ⟨d, k, i, s⟩ := Levels.exists_normal Y.gauss m (wt n (η / 2)) q q
  refine ⟨d, Y.forms_mono (wt_mono (by linarith)) k,
    ((Y.gauss.vanishes_iff_ae (Y.forms_mono (wt_mono (by linarith)) (Y.mul_mem' m k (_root_.map_add ..).symm))).2 (by simpa using i)).integral, ?_⟩
  have big := (_root_.map_add (wt n) .. ▸ ample_wt (add_pos q (half_pos p))).volume_pos
  grw [← Flags.length_anti _ _ _ q.le, ← Flags.le_length _ _ one.le]
  refine le_of_mul_le_mul_left (le_trans (le_of_lt h) ?_) big
  rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (le_trans (by gcongr) s) (by linarith)

omit [NeZero n] in
theorem gens_le_share (v : Y.Vertex) (h : Y.Acts E (D + E) a) (l : δ < p) :
    gens ((Y.act E (D + E) a).act (Levels.level v E 0)) (Levels.level v (D + E) δ) ≤ rk (Y.frame (D + E)) * Flags.share v p a := by
  have b : (Y.act E (D + E) a).act (Levels.level v E 0) ≲ v.lattice (D + E) := by rw [act_twist]; within [v.act_within h]
  refine Levels.gens_le_share v b l ?_
  rw [v.len_eq_jet _ (inf_le_left.trans_within b), add_sub_cancel_right, ← v.len_jets _ _ _ h.mem h.off]
  refine len_mono (le_inf ((act_mono _ inf_le_left).trans ?_) ((act_mono _ inf_le_right).trans ?_)) le_rfl (by within)
  · rw [v.act_jet h]; refine act_mono _ ?_; grw [act_twist, v.jet_le]; simp
  · grw [act_twist, v.jet_le, lat_le_ball]; simp [-map_add]

variable [Unbounded (𝒰 : Filter ℕ)]

omit [SteinbergRankThree.Datum] in
theorem diagonal {α : Type} [Nonempty α] {P : ℝ → ℕ → α → Prop} (h : ∀ η > 0, ∀ᶠ i in 𝒰, ∃ a, P η i a) (mono : ∀ {δ η i a}, δ ≤ η → P δ i a → P η i a) :
    ∃ a : ℕ → α, ∀ η > 0, ∀ᶠ i in 𝒰, P η i (a i) := by
  obtain ⟨κ, k, t⟩ := ((slow_of_eventually (.of_forall fun j : ℕ => h (1 / (j + 1)) (by positivity))).and slow_tendsto).exists
  exact (skolem.1 k).imp fun a k η p => k.mp (((tendsto_one_div_add_atTop_nhds_zero_nat.comp t).eventually_le_const p).mono fun _ => mono)

theorem Narrow.exists_unital (h : Narrow 𝒰 0 f) (u : IsUnit (of 𝒰 f)) : ∃ d, Narrow 𝒰 0 d ∧ Unital 𝒰 (f * d) := by
  refine (diagonal (𝒰 := 𝒰) (P := fun η i (d : Y.ring) => d.1 ∈ Y.forms (wt n η) ∧ NearUnit Y η η (f i * d).1) (fun η p => ?_)
    fun l h => ⟨Y.forms_mono (wt_mono l) h.1, h.2.mono⟩).imp fun d h => by simpa only [Narrow, Unital, zero_add, eventually_and, forall_and] using! h
  obtain ⟨δ, k, q⟩ := ((eventually_normal (Y := Y) p).and eventually_mem_nhdsWithin).exists
  filter_upwards [h δ q, (tendsto_rank 𝒰 f).eventually_const_le ((sub_lt_self 1 q).trans_le (Frac.isUnit_iff_norm.1 u))] with i m r
  exact have ⟨d, k⟩ := k _ (by simpa using m) r; ⟨⟨d, _, k.1⟩, k⟩

theorem Unital.mem (h : Unital 𝒰 c) : of 𝒰 c ∈ S Y 𝒰 0 := mem_of_near fun ε p =>
  ⟨wt n ε, by simp, 1, S_mono (exact_le one_exact) (by simpa using wt_mono (n := n) p.le), _,
    exact_le (of_mem_exact ((h.narrow ε p).mono fun _ m => ⟨_, m, .rfl⟩)), by simp [p.le]⟩

theorem Unital.isGauss (h : Unital 𝒰 c) : IsGauss (of 𝒰 c) := by
  refine .of_meanGaussValuationCount (fun t l => (Frac.Deep.count_eq (t := 0) (.of_lattice ((h 1 one_pos).mono fun _ h => by simpa using h.1.vanishes.ae)) (.of_forall fun _ => l)).le)
    fun t p => le_of_forall_sub_le fun ε e => ge_of_tendsto (tendsto_count 𝒰 _ _ c) ?_
  obtain ⟨s, q, l⟩ := exists_between (lt_min p one_pos)
  rw [lt_min_iff] at l
  refine (h _ (mul_pos q e)).mono fun i h => le_of_mul_le_mul_left ?_ q
  have := h.le.trans <| Y.gauss.mean.mono_ae (g := fun y => s * ((c i).1 y).count t + (1 - s)) <| (ae_deep h.1.vanishes).mono fun y d => by
    have a := (Bop.len_sub_len_mem ((c i).1 y) l.2.le).2
    grw [d.len_le q.le, Bop.count_mono _ l.1.le, (Flags.count_mem 1 _).2] at a
    exacts [(FilledFibreForms.lenIn_eq (Bop.deep_iff.1 d) 1).trans_le (by unfold Bop.len at a; linarith), by linarith [l.2]]
  simp at this; unfold Flags.share; linarith

theorem exists_unital {x : J → Frac Y 𝒰} {D : J → Filling.Divisor n} (m : ∀ j, x j ∈ S Y 𝒰 (D j)) (u : U.Countable) (o : Lies Uᶜ x) :
    ∃ c, ∃ f : J → _, Unital 𝒰 c ∧ Lies Uᶜ (c, f) ∧ ∀ j, Narrow 𝒰 (D j) (f j) ∧ x j * of 𝒰 c = of 𝒰 (f j) := by
  choose z hz unit mem using fun k : ℕ => exists_common (s := .univ) (fun j _ => m j) (ample_wt (Nat.one_div_pos_of_nat (n := k)))
  choose c hc ec using hz
  choose f hf ef using fun k j => mem k j (Finset.mem_univ j)
  obtain rfl := funext ec
  obtain ⟨κ, t, r, e, k⟩ := (slow_tendsto.and <| (le_norm_diag (r := 1) fun k => (sub_le_self _ (by positivity)).trans (Frac.isUnit_iff_norm.1 (unit k))).and <|
    (diag_of c).and (eventually_all.2 fun j => (diag_of (f · j)).and (diag_const_mul (x j) (of 𝒰 <| c ·)))).exists
  have narrow {D} {f : ℕ → ℕ → Y.ring} (h : ∀ k i : ℕ, (f k i).1 ∈ Y.forms (D + wt n (1 / (k + 1)))) : Narrow 𝒰 D fun i => f (κ i) i := fun η p =>
    ((tendsto_one_div_add_atTop_nhds_zero_nat.comp t).eventually_le_const p).mono fun i l => Y.forms_mono (add_le_add le_rfl (wt_mono l)) (h ..)
  obtain ⟨d, hd, unit⟩ := (narrow (D := 0) (f := c) (by simpa only [zero_add])).exists_unital (Frac.isUnit_iff_norm.2 (e ▸ r))
  obtain ⟨g, fix, o⟩ := o.exists_copy u (Nominal.lies ((fun i => c (κ i) i) * d, fun j => (fun i => f (κ i) j i) * d))
  refine ⟨_, _, unit.smul g, o, fun j => ⟨((narrow (f := (f · j)) (hf · j)).mul hd).smul g, ?_⟩⟩
  nth_rw 1 [← fix]
  simp only [Pi.smul_apply, ← smul_of, ← smul_mul', map_mul, ← (k j).1, ef, (k j).2, e, mul_assoc]

theorem exists_vanishes {f : J → ℕ → Y.ring} {D : J → Filling.Divisor n} {p : J → ℝ} (h : ∀ j, Narrow 𝒰 (D j) (f j)) (o : Lies Y.sitesᶜ f)
    (z : ∀ j, Y.gauss.height (D j) = 0) (k : ∀ j, Above (p j) (of 𝒰 (f j))) : ∃ d : ℕ → Y.ring, ∀ η > 0, ∀ᶠ i in 𝒰,
      NearUnit Y η η (d i).1 ∧ Off Y.sites (d i).1 ∧ ∀ j, Y.gauss.Vanishes (D j + wt n η) (p j - η) (f j i * d i).1 := by
  refine diagonal (P := fun η i (d : Y.ring) => NearUnit Y η η d.1 ∧ Off Y.sites d.1 ∧ ∀ j, Y.gauss.Vanishes (D j + wt n η) (p j - η) (f j i * d).1)
    (fun η q => ?_) fun l h => ⟨h.1.mono, h.2.1, fun j => vanishes_mono (h.2.2 j) l l⟩
  obtain ⟨η, rfl⟩ : ∃ δ, δ + δ = η := ⟨_, add_halves η⟩
  replace q : 0 < η := by linarith
  have pos := Y.rk_frame_pos (ample_wt q)
  have lim := tendsto_finsetSum .univ fun j _ => (tendsto_count 𝒰 (fun _ => Y.gauss) (fun _ => p j - η) (f j)).const_mul (rk (Y.frame (D j + wt n η + wt n η)))
  filter_upwards [eventually_all.2 (h · η q), lim.eventually_le_const ((Finset.sum_nonpos fun j _ =>
    mul_nonpos_of_nonneg_of_nonpos (rk_nonneg _) (k j _ (by linarith))).trans_lt (mul_pos pos q))] with i m small
  have acts (j) : Y.Acts (wt n η) (D j + wt n η + wt n η) (f j i).1 := .of_mem (m j) (on_of_lies ((o.apply j).apply i))
  set M := Finset.univ.inf fun j => (Y.act (wt n η) (D j + wt n η + wt n η) (f j i).1).submodulePreimage (twist (p j - (η + η)) (Y.gauss.lattice _))
  obtain ⟨d, hd, od, -, l, kills⟩ := Y.gauss.exists_form (inf_le_left (b := M))
  refine ⟨⟨d, _, hd.mem⟩, NearUnit.mono (η := η) ⟨hd, le_of_mul_le_mul_left ?_ pos⟩, od, fun j =>
    (kills (acts j) (act_le_iff.2 (inf_le_right.trans (Finset.inf_le (Finset.mem_univ j))))).mono le_rfl (by simp [add_assoc])⟩
  have g : gens (Λ Y η) (Λ Y η ⊓ M) ≤ rk (Y.frame (wt n η)) * η := by
    refine (Flags.gens_le_sum .univ _ (lat_within_ball ..) _).trans (add_le_of_le_of_nonpos ((Finset.sum_le_sum fun j _ => ?_).trans small) (gens_of_le le_rfl).le)
    simpa [Levels.level, z, Y.gauss_lattice, gens_act_eq] using gens_le_share Y.gauss (acts j) (show p j - (η + η) < p j - η by linarith)
  have a := len_eq_of_le_left (inf_le_left (a := Λ Y η) (b := M)) (twist 1 (Λ Y η))
  rw [len_twist_self _ zero_le_one, span_lat] at a
  replace l := l 1
  simp only [Y.gauss_lattice, Frames.List.depth, height_wt, neg_zero, sub_zero] at l
  linarith [len_sup_twist_le (Λ Y η) (Λ Y η ⊓ M) zero_le_one]

end SteinbergForms.Tame
