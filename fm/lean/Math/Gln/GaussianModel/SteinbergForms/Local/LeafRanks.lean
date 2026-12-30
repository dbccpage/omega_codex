import Gln.GaussianModel.SteinbergForms.Local.FiniteAtlas
import Gln.GaussianModel.SteinbergForms.Local.UniformLocalConstancy
import Gln.GaussianModel.SteinbergForms.Local.TubeConfigurations
import Gln.GaussianModel.SteinbergForms.Local.RationalLines.TestModels
import Gln.GaussianModel.SteinbergForms.Local.RationalLines.ZeroEstimate

noncomputable section
namespace SteinbergForms.Local
open GaussianFoundations Maass RankTwoForms SteinbergRankThree SteinbergRankThree.Half Filter Topology Set Theta
open Kummer (near box IsChart)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf hiding Tame
open SteinbergForms.Leaf.Roots
variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {z : Shtuka Cl n}

theorem exists_tame (m : z ∈ offGraphs n) : ∃ Y ∈ near z, Tame Y := by
  obtain ⟨R, l, R1⟩ := exists_between (show ‖z.entry‖ < 1 by simp [pi_norm_lt_iff, norm_lt_one])
  obtain ⟨e, p, N⟩ := Shtuka.norm_base_sub_le Cl n R1
  have t : Tendsto Shtuka.entry (near z) (𝓝 z.entry) := tendsto_comap
  have b := t.norm.eventually_le_const l
  have q := norm_pos_iff.2 m
  refine ⟨_, b.and (((tendsto_log_zero ℂ_[ℓ]).comp (squeeze_zero_norm' (b.mono fun y o => N y z o l.le)
    ((tendsto_iff_norm_sub_tendsto_zero.1 t).rpow_const_nhds_zero p))).eventually_lt_const q), ⟨R, R1, fun _ h => h.1⟩, _, q, fun y h => (norm_eq_of_near ?_).ge⟩
  simpa using h.2

omit [NeZero n] in
theorem mem_of_near {Y} (h : Y ∈ near z) : z ∈ Y := let ⟨_, m, l⟩ := h; l (mem_of_mem_nhds m :)

theorem tame_line {Y} (t : Off Y up) (o : Fin n) (B b) : Tame (linePt o B b '' Y) := by
  have := (t.tame o (Matrix.GeneralLinearGroup.det_ne_zero b)).smul (Matrix.GeneralLinearGroup.det_ne_zero B)
  rwa [image_image] at this

theorem linePt_mem {o : Fin n} {B b y} : linePt o B b y ∈ offGraphs n ↔ log y ≠ 0 := by
  simp [offGraphs, linePt, Shtuka.base_smul, Shtuka.base_translate, Matrix.GeneralLinearGroup.det_ne_zero]

omit [NeZero n] in
theorem tendsto_translate (b : Matrix (Fin n) (Fin n) ℚ_[ℓ]) : Tendsto (·.translate b) (near z) (near (z.translate b)) := by
  refine tendsto_comap_iff.2 ?_
  simp only [Function.comp_def, fun y : Shtuka Cl n => funext₂ (y.entry_translate b)]
  exact ((by fun_prop : Continuous fun (x : Fin n → Fin n → Roots Cl) i j => ∑ k, b k j • x i k).tendsto _).comp tendsto_comap

theorem eventually_shift_near (m : z ∈ offGraphs n) {r} (p : 0 < r) : ∀ᶠ C in atTop, ∀ D, ∀ᶠ y in near z, Shift C D (tube z r) (tube y r) := by
  obtain ⟨Y, i, t⟩ := exists_tame m
  filter_upwards [t.shift p] with C H D
  obtain ⟨δ, d, H⟩ := H D
  filter_upwards [i, preimage_mem_comap (Metric.closedBall_mem_nhds _ d)] with y j o using H z (mem_of_near i) y j (mem_closedBall_iff_norm'.1 o)

namespace Sections
variable {σ : Scale} {H Δ A ι : Type} [Group H] [TopologicalSpace H] [Group Δ] {toH : Δ →* H} {mat : Δ →* GL (Fin n) ℚ_[ℓ]} (𝒮 : Sections σ A toH mat)

theorem readableOn_chart {U G} {b : ι → GL (Fin n) ℚ_[ℓ]} (h : Suits U G b) (l) {r} (p : 0 < r) :
    ∀ᶠ C in atTop, 𝒮.ReadableOn U (gens G) (fun z => tube (z.translate (b l)) r) C :=
  let ⟨_, c, o⟩ := ((h.cut l p).and (eventually_ge_atTop 1)).exists
  (eventually_ge_atTop _).mono fun _ => (𝒮.readableOn c h.moving.saturated
    ⟨fun _ _ => antitone_tube _ p, c.bdd, fun D => by simpa only [forall_mem_image, id] using (h.moving.translate (b l)).tame.periodic p D⟩ o).mono

theorem readable_tame {Y : Set (Shtuka Cl n)} (h : Tame Y) {r} (p : 0 < r) : ∀ᶠ C in atTop, ∀ z ∈ Y, 𝒮.Readable (tube z r) C := by
  obtain ⟨𝒜, f, s, l⟩ := h.exists_atlas fun _ : Unit => 1
  choose! a G ω _ s using s
  filter_upwards [f.eventually_all.2 fun U m => 𝒮.readableOn_chart (s U m) () p] with C R z m
  obtain ⟨U, i, j⟩ := l m
  simpa using (R U i).readable j

theorem readable_near (m : z ∈ offGraphs n) (b : GL (Fin n) ℚ_[ℓ]) {r} (p : 0 < r) : ∀ᶠ C in atTop, ∀ᶠ y in near z, 𝒮.Readable (tube (y.translate b) r) C :=
  let ⟨_, i, t⟩ := exists_tame m; (𝒮.readable_tame (t.translate b.det_ne_zero) p).mono fun _ h => mem_of_superset i fun y m => h _ ⟨y, m, rfl⟩

variable {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] (T : Test K ι A) (g : ι → H) (b : ι → GL (Fin n) ℚ_[ℓ]) {r : ι → ℝ} {s ρ : ℝ} {o : Fin n} {B : GL (Fin n) ℚ_[ℓ]}

variable (r z) in
def leafRank : ℝ := 𝒮.rank T T.mark g fun l => tube (z.translate (b l)) (r l)

variable (r B) in
def graphRank (α : Fin n → ℚ_[ℓ]) : ℝ := 𝒮.farRank T T.mark g (B * b ·) (fun l => r l / ‖(B * b l).1.det‖) α

variable [Finite ι] (pos : ∀ l, 0 < r l)
include pos

theorem isRank (a) {τ} (e : ∀ z ∈ offGraphs n, 𝒮.leafRank z T g b r = τ z) : Kummer.IsRank K a (offGraphs n) τ := by
  obtain ⟨U, ω, ch, -, E⟩ := exists_charts a b
  refine ⟨U, ω, fun j k l => ?_, fun z m => E z ⟨m.1, fun i j => (m.2 i j).le⟩⟩
  obtain ⟨G, c, s⟩ := ch j k l
  have O : U j k l ⊆ offGraphs n := fun z m => s.moving.tame.log_ne ⟨z, m, rfl⟩
  obtain ⟨C, R, p⟩ := ((eventually_all.2 fun l => 𝒮.readableOn_chart s l (pos l)).and (eventually_ge_atTop 0)).exists
  obtain ⟨M, η, sl, up, lo⟩ := exists_models T T.mark g R p
  choose D le sl using sl
  refine ⟨O, G, c, fun m => ⟨Fin T.m, _, _, ((M m).mats · (η m)), T.mark, m + 1, m.cast_add_one_pos, fun j => ?_,
    fun j z i => (Model.slowAt (sl m) i (fun f => (c.tendsto f.2 i).mono_left inf_le_left) _ j).mono (le m)⟩,
    fun ε p => (up ε p).mono fun m H z i => ?_, fun z i δ d ε p => lo z i δ d _ (e z (O i) ▸ sub_lt_self _ p)⟩
  · obtain ⟨-, t, a, i, -, e⟩ := sl m (T.factor j) (T.site j, T.order j - η m)
    simp only [Model.mats, tensor, e]
    exact (Kummer.PolyOn.of_polyMat i fun v => v.1.2).onFactor (κ := fun b i => Fin (𝒮.dim (g (T.label b)) (T.degree b) (M m b).level i)) (b := T.factor j)
  · rw [Kummer.Stage.test, one_mul, ← e z (O i)]; exact H z i

theorem line_rank {Y : Set (Roots Cl)} (t : Off Y up) :
    ((∀ᶠ u in 𝓝[≠] 0, 𝒮.graphRank T g b r (B * stretch o u) (B.1 · o) ≤ s) → ∀ y ∈ Y, 𝒮.leafRank (linePt o B 1 y) T g b r ≤ s) ∧
    ((∃ᶠ u in 𝓝[≠] 0, s < 𝒮.graphRank T g b r (B * stretch o u) (B.1 · o)) → ∀ y : ℕ → Roots Cl, (∀ j, y j ∈ Y) → ∀ δ > 0, (Pairwise fun i j => δ ≤ ‖y i - y j‖) →
      ∃ j, s < 𝒮.leafRank (linePt o B 1 (y j)) T g b r) := by
  choose k ki kp W L using fun l => exists_levels o B (b l) (pos l)
  obtain ⟨Q, Q1, bd⟩ := t.bdd
  simp only [norm_up] at bd
  obtain ⟨R, QR, c, ρ⟩ := exists_radii Q1
  obtain ⟨C, on, al, rd⟩ := ((eventually_all.2 fun l => 𝒮.exists_onLine (L l) ρ).and ((eventually_all.2 fun l => (L l).leaf t).and
    (eventually_all.2 fun l => 𝒮.readable_tame (tame_line t o B (b l)) (pos l)))).exists
  choose M on using fun j => on (T.label j) (g (T.label j)) (T.degree j)
  obtain ⟨F, f⟩ := 𝒮.exists_atGraphs T g o (fun l u => B * stretch o u * b l * k l) fun l => (L l).pos
  obtain ⟨i, I⟩ := (isLine K (M := fun k D j => M j k D) L ρ on f).exists
  have P {u : ℚ_[ℓ]} (z : u ≠ 0) (l) := div_pos (L l).pos (norm_pos_iff.2 z)
  have sm {e : ℝ} (p : 0 < e) : ∀ᶠ u : ℚ_[ℓ] in 𝓝[≠] 0, ‖u‖ ≤ e := nhdsWithin_le_nhds (tendsto_norm_zero.eventually_le_const p)
  have far : ∀ᶠ u in 𝓝[≠] 0, u ≠ 0 ∧ ∃ U C, 𝒮.graphRank T g b r (B * stretch o u) (B.1 · o) = 𝒮.rank T T.mark g U ∧ 0 ≤ C ∧ (∀ l, 𝒮.Readable (U l) C) ∧ ∀ D, (F u).Good () U C D := by
    filter_upwards [self_mem_nhdsWithin, eventually_all.2 fun l => sm (L l).pos] with u (z : u ≠ 0) big
    obtain ⟨C, f, l, p⟩ := ((f u z).and ((eventually_all.2 fun l => eventually_ge_atTop (max 2 (r l / ‖(B * b l).1.det‖ / ‖u‖))).and (eventually_ge_atTop 0))).exists
    refine ⟨z, _, C, .trans ?_ (𝒮.farRank_eq T T.mark g (B := (B * stretch o u * b ·)) (α := (B.1 · o)) (fun l => (one_le_div (norm_pos_iff.2 z)).2 (big l))
      (Adapted.ne (B := B) (o := o) ⟨⟨1, one_mem _, (mul_one B).symm⟩, 1, by simp⟩) fun l => ⟨⟨_, ki l, rfl⟩, ?_⟩), p, fun j => (𝒮.readable_far _ o (P z j)).mono (l j), f⟩
    · simp [graphRank, det_stretch o z, div_div, mul_right_comm]
    have kp := (keeps_stretch o u).mul (kp l)
    refine ⟨_, inv_ne_zero (Keeps.ne (b := stretch o u * (b l * k l)) kp), fun i => ?_⟩
    rw [mul_assoc (B * _), mul_assoc B, Units.val_mul B, Units.val_mul, kp.mul_apply, mul_comm (B.1 i o)]
    exact (inv_mul_cancel_left₀ (Keeps.ne (b := stretch o u * (b l * k l)) kp) _).symm
  have cl {η : ℝ} (m : η ∈ Ioo 0 (1 / 2)) : clamp (η / 2) = η / 2 ∧ clamp (-(η / 2)) = -(η / 2) := by unfold clamp; clear * - m; grind
  simp only [leafRank, translate_linePt, one_mul]
  refine ⟨fun h y m => le_of_forall_pos_le_add fun ε p => ?_, fun h y m δ d sep => ?_⟩
  · have q : 0 < ε / 3 := by positivity
    obtain ⟨e, e0, lo⟩ := le_test (T := T) (Y := T.mark) (g := g) (fun l => rd l _ ⟨y, m, rfl⟩) (sub_lt_self _ q)
    obtain ⟨η, a, -, ηe⟩ := (Eventually.and (Ioo_mem_nhdsGT one_half_pos) (Ioo_mem_nhdsGT e0)).exists
    obtain ⟨D, lo⟩ := lo C
    obtain ⟨j, up, al⟩ := (((I η ⟨by linarith [a.1], a.2.le⟩).upper (Y := T.mark) (r := s + ε / 3) ρ.lt (half_pos a.1) (by
      filter_upwards [h, far] with u h ⟨_, U, C, E, p, R, G⟩
      obtain ⟨V, v, N⟩ := 𝒮.test_le_rank K T q
      refine le_of_tendsto (tendsto_test _ _) ((N C).mono fun θ N => ?_)
      exact (N _ (by rw [(cl a).1]; constructor <;> linarith [a.1, a.2]) _ le_rfl R (G _) (fun l => (Shift.refl (R l).anti p).covers v) _).trans (by linarith))
      ((bd y m).trans_lt QR) (lt_max_of_lt_right (b := D) one_pos) (lt_add_of_pos_right _ q)).and (eventually_all.2 (al · D))).exists
    obtain ⟨E, up, l⟩ := (up.and (eventually_ge_atTop D)).exists
    linarith [(lo η ⟨by linarith [a.1], ηe.le⟩ _ (le_max_left D 1) (M := (M · j E)) (fun b => ((on b).good j E y ((bd y m).trans QR.le)).mono le_rfl l)
      fun l => (al l y m).2).trans up]
  obtain ⟨e, inn⟩ := (eventually_smul_le Cl (unity : Roots Cl).norm_lt_one (half_pos inv_p_pos)).exists
  obtain ⟨u, h, ⟨z, U, C', E, p, rf, G⟩, deep, ue⟩ := (h.and_eventually (far.and ((sm (pow_pos inv_p_pos i)).and (sm (norm_pos_iff.2 (pow_ne_zero e p_ne)))))).exists
  obtain ⟨v, sv, h⟩ := exists_between (E ▸ h)
  obtain ⟨w, sw, wv⟩ := exists_between sv
  obtain ⟨e', e0, lo⟩ := le_test rf h
  obtain ⟨η, a, -, ηe⟩ := (Eventually.and (Ioo_mem_nhdsGT one_half_pos) (Ioo_mem_nhdsGT e0)).exists
  obtain ⟨D, lo⟩ := lo C'
  obtain ⟨θ, θ0, X⟩ := (I (η / 2) (by constructor <;> linarith [a.1, a.2])).lower (Y := T.mark) ρ.lt (half_pos a.1) z deep (by
      grw [← div_mul_cancel₀ u (pow_ne_zero e p_ne), mul_smul, smul_le (by rw [norm_div]; exact div_le_one_of_le₀ ue (norm_nonneg _)), inn _ le_rfl, ← ρ.le]
      exact half_lt_self inv_p_pos)
    ((lo _ (by rw [(cl a).2]; constructor <;> linarith [a.1]) _ (le_max_left D 1) (G D) fun l => .refl (rf l).anti p).trans (test_le_count _ _ (by positivity)))
    QR (fun j => bd _ (m j)) d sep wv
  obtain ⟨V, v, N⟩ := 𝒮.test_le_rank K T (half_pos (sub_pos.2 sw))
  obtain ⟨Θ, N, le⟩ := ((N C).and (eventually_ge_atTop θ)).exists
  obtain ⟨k, X, al⟩ := (X.and (eventually_all.2 (al · (8 * Θ / (η / 2))))).exists
  obtain ⟨D, ⟨j, X⟩, l⟩ := (X.and (eventually_ge_atTop (8 * Θ / (η / 2)))).exists
  refine ⟨j, ?_⟩
  linarith [(X.trans (test_mono _ _ θ0 le)).trans (N _ ⟨half_pos a.1, by linarith [a.2]⟩ _ le_rfl (M := (M · k D)) (fun l => rd l _ ⟨_, m j, rfl⟩)
    (fun b => ((on b).good k D _ ((bd _ (m j)).trans QR.le)).mono le_rfl l) (fun l => (al l _ (m j)).1.covers v) T.mark)]

end Sections
end SteinbergForms.Local
