import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.IdealSections
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.PositionSeparation

noncomputable section

namespace SteinbergForms.Cover.Points

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Lin.Sub Filling Filling.FilledFibreForms
open SteinbergRankThree (Bop)
open Filling.Divisor (deg std)

variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {Ω K : Lin} [Tensor Ω] [Tensor K] [ValuedField K] {Y : Filling.Fibre n K} {G : Type} [Group G] (T : Y.Toric G)
  (k : SubField K) (φ : Y.Pt → SitedFieldEmbedding Ω K) (R : Set (Y.Pt → Bop K)) (V : Set Y.Vertex) (W : Filter (Fin 2 → ℝ))

def Spanning : Prop := ∃ S : Set Site, S.Countable ∧ (∀ a ∈ Absolute.integers k, a.On Sᶜ → (fun _ => a) ∈ R) ∧
  ∀ X : Ω.Sub Unit, On Sᶜ X → ∀ ε > 0, ∀ᶠ w in W, 0 ≤ w ∧ Spans R V (ε • w) ε (φ · X)

def IsPeak (v : Y.Vertex) (U U' : Set Y.Pt) (θ ε : ℝ) (D : Filling.Divisor n) (B : K.Mod (Fin (Y.dim D))) : Prop := B ≤ above v D 0 ∧
  ∀ {E a}, IsForm Y.toFrames E a → 0 ≤ deg E → (∀ᶠ y in v.mean.ae, (a y).lattice ≤ ball 0) → ∀ t ∈ Set.Icc 0 θ, len B (productValuationModule v D E a t) ∈
    Set.Icc (rk (Y.frame D) * (v.mean (U.indicator fun y => lenIn 0 t (a y)) - ε)) (rk (Y.frame (D + E)) * (v.mean (U'ᶜ.indicator fun y => lenIn 0 t (a y)) + ε))

variable {k φ R V W} {ε θ : ℝ}

theorem Spanning.peak (h : Spanning k φ R V W) {f} (l : IsLaw k f) : ∃ I : SitedFieldEmbedding Ω K → K.Mod Unit, (f = fun y t => rk (lead t (I y))) ∧
    ∀ ε > 0, ∀ᶠ w in W, ∃ B, Peak R V w (fun y => I (φ y)) B ε := by
  obtain ⟨S, c, m, s⟩ := h
  obtain ⟨S', I, -, d, i, e⟩ := l _ (c.union Y.countable)
  refine ⟨I, e, ?_⟩
  clear e
  obtain ⟨d, d'⟩ := Set.disjoint_union_left.1 d
  induction i with intro ε p
  | term a o x =>
    obtain ⟨δ, ⟨u, v, v'⟩, q⟩ := (((((by fun_prop : Continuous fun δ : ℝ => (1 - δ) ^ (2 * (n - 1))).tendsto 0).eventually_const_le (u := 1 - ε) (by simpa)).and
      ((eventually_le_nhds p).and (eventually_le_nhds one_pos))).filter_mono (nhdsWithin_le_nhds (s := .Ioi 0))).and self_mem_nhdsWithin |>.exists
    filter_upwards [s _ (On.mono x d.subset_compl_left) δ q] with w ⟨z, g, r, f, e⟩
    refine ⟨_, .act (.base (b := (1 - δ) • w) r (.of_mem f.1 f.2 (by simp [sub_smul])) (fun k => mul_le_of_le_one_left (z k) (sub_le_self _ (le_of_lt q))) ?_
      fun y m => (e y m).trans v) (m _ a (o.mono d.subset_compl_left)) (o.mono d'.subset_compl_left) a.1⟩
    refine (mul_le_mul_of_nonneg_right u (rk_nonneg _)).trans_eq ?_
    rw [Y.rk_frame, Y.rk_frame, map_smul, Filling.Divisor.volume_smul (sub_nonneg.2 v'), mul_left_comm]
  | sup _ _ i j => filter_upwards [i _ (half_pos p), j _ (half_pos p)] with w ⟨_, a⟩ ⟨_, b⟩ using ⟨_, add_halves ε ▸ a.sup b⟩
  | inf _ _ i j => filter_upwards [i _ (half_pos p), j _ (half_pos p)] with w ⟨_, a⟩ ⟨_, b⟩ using ⟨_, add_halves ε ▸ a.inf b⟩

omit [SteinbergRankThree.Datum] in
theorem len_act_mem {I : K.Mod Unit} {a : Bop K} {t} (i : I ≤ ball 0) (l : a.lattice ≤ ball 0) (m : t ∈ Set.Icc 0 θ) :
    len ((Bop.val a).act I ⊓ ball 0) (ball t) ∈ Set.Icc (lenIn 0 t a - θ * (1 - rk (lead 0 I))) (min (lenIn 0 t a) (θ * rk (lead θ I))) := by
  have j := (act_mono _ i).trans l
  rw [inf_eq_left.2 j, lenIn_eq l]
  refine ⟨sub_le_iff_le_add.2 ((len_le_gens l j m.1).trans (add_le_add_right (mul_le_mul m.2 (by simpa using! gens_act_le le_rfl (Bop.val a) I)
    (gens_nonneg ..) (m.1.trans m.2)) _)), le_min (len_mono_left (act_mono _ i) _ (within_ball l _)) ?_⟩
  refine (len_mono_right _ (by simpa using SteinbergRankThree.Divisible.act_le l t) ((within_ball i t).act _)).trans ((len_act_le ..).trans ((len_ball_le_lead i m.1).trans ?_))
  exact mul_le_mul m.2 (monotone_rk_lead _ m.2) (rk_nonneg _) (m.1.trans m.2)

theorem Separates.peaks {l m : Filter (SitedFieldEmbedding Ω K)} (h : Separates k (1 / 2) l m) : ∃ U ∈ l, ∃ U' ∈ m, ∀ {R V W}, Spanning k φ R V W → ∀ θ > 0, ∀ ε > 0,
    ∀ᶠ w in W, ∃ I B δ, Peak R V w I B δ ∧ ∀ v ∈ V, IsPeak v (φ ⁻¹' U) (φ ⁻¹' U') θ ε (std n w) (B (above v _ 0)) := by
  obtain ⟨U, u, U', u', h⟩ := h
  refine ⟨U, u, U', u', fun s θ p ε _ => ?_⟩
  obtain ⟨η, q, rfl⟩ : ∃ η > 0, 3 * θ * η = ε := ⟨ε / (3 * θ), by positivity, by field_simp⟩
  obtain ⟨Θ, ⟨f, l, a, b⟩, big⟩ := ((h η q).and (eventually_ge_atTop (2 * θ))).exists
  obtain ⟨I, rfl, e⟩ := s.peak l
  filter_upwards [e η q] with w ⟨_, P⟩
  replace P := P.cut (-(1 / 2 * Θ))
  refine ⟨_, _, _, P, fun v m => ⟨P.le_above v, fun {E g} f d i t o => ?_⟩⟩
  have L := i.mono fun y i => len_act_mem (P.le_ball y) i o
  simp only [lead_inf_ball _ le_rfl, lead_inf_ball _ p.le, lead_twist, sub_neg_eq_add, zero_add] at L
  have := mul_le_mul_of_nonneg_right o.2 q.le
  have z := mul_pos p q
  refine Set.Icc_subset_Icc (mul_le_mul_of_nonneg_left ?_ (rk_nonneg _)) (mul_le_mul_of_nonneg_left ?_ (rk_nonneg _)) (P.length m f d i o.1)
  · refine le_trans ?_ (sub_le_sub_right (v.mean.mono_ae (f := fun y => (φ ⁻¹' U).indicator (fun y => lenIn 0 t (g y)) y - θ * η) (L.mono fun y h => ?_)) _)
    · simp; linarith
    by_cases m : y ∈ φ ⁻¹' U
    · rw [Set.indicator_of_mem m]; nlinarith [h.1, a _ m]
    exact le_trans (by simp [m, z.le]) (len_nonneg ..)
  refine le_trans (add_le_add_left (v.mean.mono_ae (g := fun y => (φ ⁻¹' U')ᶜ.indicator (fun y => lenIn 0 t (g y)) y + θ * η) (L.mono fun y h => ?_)) _) (by simp; linarith)
  by_cases m : y ∈ (φ ⁻¹' U')ᶜ
  · rw [Set.indicator_of_mem m]; linarith [h.2.trans (min_le_left ..)]
  rw [Set.indicator_of_notMem m, zero_add]
  exact h.2.trans (min_le_of_right_le (mul_le_mul_of_nonneg_left ((monotone_rk_lead _ (by linarith)).trans (b _ (not_not.1 m))) p.le))

end SteinbergForms.Cover.Points
