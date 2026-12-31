import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.Product.GradedPieces
import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.Product.KempfShadow

namespace SteinbergRankThree.Descent.Product
open GaussianFoundations GaussianFoundations.Flag Filter Topology

variable {L : Lin} [World L] {R : Set Site} {x x' p : GaussianFoundations.Flag (L.Sub Unit)} {Y : L.Sub Unit} {τ δ η ε G G' : ℝ}

structure State (R : Set Site) (x : GaussianFoundations.Flag (L.Sub Unit)) (G : ℝ) : Prop where
  simple : x.Simple
  on : x.In (On R ·)
  nonneg : 0 ≤ G
  le {w : GaussianFoundations.Flag (L.Sub Unit)} : w.Simple → total x ≤ total w + G * d2 w x

namespace Next
variable (h : Next R τ δ x p)
include h

theorem near {w : GaussianFoundations.Flag (L.Sub Unit)} (s : w.Simple) : 2 * τ * (total p - total w) + d2 x p ^ 2 + d2 w p ^ 2 ≤ d2 x w ^ 2 + 2 * δ * d2 w p := by
  have := h.le s h.simple fun t => ⟨t, rfl⟩
  rw [pair_self, pair_comm p] at this; simp only [d2_sq]; linarith

theorem d2_le (s : State R x G) : d2 x p ≤ τ * G + δ := by
  have a := h.near s.simple
  have b := mul_le_mul_of_nonneg_left (s.le h.simple) (h.best 0).pos.le
  rw [d2_self] at a; rw [d2_comm] at b
  by_contra! l
  nlinarith [mul_pos (sub_pos.2 l) ((add_pos_of_nonneg_of_pos (mul_nonneg (h.best 0).pos.le s.nonneg) h.pos).trans l)]

theorem norm_le : ‖p‖ ^ 2 + 2 * τ * total p ≤ (‖x‖ + δ) ^ 2 := by
  have := h.le (.const 0) h.simple fun t => ⟨t, rfl⟩
  simp [d2_comm 0, show total (0 : GaussianFoundations.Flag (L.Sub Unit)) = 0 by simp [total]] at this
  linarith [pair_le x p, sq_nonneg (‖x‖ + δ - ‖p‖)]

theorem refine (s : State R x G) : ∀ᶠ M : ℕ in atTop, ∃ a F, Next R τ δ ((2 * M : ℝ) • p) a ∧ Refines δ a ((2 * M : ℝ) • p) ∧ State R p F ∧
    d2 (x + a) ((1 + 2 * M : ℝ) • p) ^ 2 + (τ * F) ^ 2 ≤ (τ * G + 6 * δ) ^ 2 := by
  filter_upwards [h.eventually s.simple.isFinite, eventually_gt_atTop 0] with M e M0
  have m : (0 : ℝ) < 2 * M := by positivity
  have τ0 := (h.best 0).pos
  have d := h.pos
  have f := h.simple.smul (2 * M)
  obtain ⟨a, k⟩ := exists_next τ0 d (h.on.smul (isLat_class _) _) f.isFinite
  replace e := e a k
  refine ⟨a, (d2 ((2 * M : ℝ) • p) a + δ) / τ, k, fun j => ?_, ⟨h.simple, h.on, div_nonneg (add_nonneg (by simp) d.le) τ0.le, fun {w} z => ?_⟩, ?_⟩
  · obtain ⟨n, lo, hi⟩ : ∃ n : ℤ, 2 * M * n - M ≤ j ∧ j + 1 ≤ 2 * M * (n + 1) - M :=
      ⟨(j + M) / (2 * M), by linarith [Int.mul_ediv_self_le (x := j + M) (k := 2 * M) (by omega)],
        by linarith [Int.lt_mul_ediv_self_add (x := j + M) (k := 2 * M) (by omega)]⟩
    refine ⟨2 * M * (n * δ), ?_, fun t l => ?_⟩ <;> rw [Flag.smul_apply _ m]
    · rw [mul_div_cancel_left₀ _ m.ne', ← e]; gcongr
    · refine (h.gap n ((lt_div_iff₀' m).2 l)).trans ?_
      norm_cast; rw [← e]; gcongr
  · have := k.le z h.simple fun t => ⟨_, (h.grid t).trans (e _).symm⟩
    rw [← sub_le_iff_le_add', div_mul_eq_mul_div, le_div_iff₀ τ0]
    linarith [neg_le_of_abs_le (abs_pair_cross_le ((2 * M : ℝ) • p) a w p)]
  have u := h.le k.simple f fun t => ⟨_, Flag.smul_apply _ m t⟩
  have v := k.near f
  rw [d2_comm] at u; rw [d2_self] at v; rw [mul_div_cancel₀ _ τ0.ne']
  have q : d2 (x + a) ((1 + 2 * M : ℝ) • p) ^ 2 + d2 ((2 * M : ℝ) • p) a ^ 2 ≤ d2 x p ^ 2 + 4 * δ * d2 ((2 * M : ℝ) • p) a := by
    have n : (0 : ℝ) ≤ 1 + 2 * M := by positivity
    have c := le_pair_add_left x a p
    simp only [d2_sq, Flag.norm_add_sq, Flag.norm_smul _ n, Flag.norm_smul _ m.le, pair_smul_right _ _ n, pair_smul_right _ _ m.le,
      pair_smul_left _ _ m.le, pair_self, pair_comm a p] at u v c ⊢
    linear_combination 2 * u + v + 2 * (1 + 2 * (M : ℝ)) * c
  generalize d2 ((2 * M : ℝ) • p) a = g at q ⊢
  generalize d2 (x + a) _ = E at q ⊢
  have z := d2_nonneg x p
  have l : g - 2 * δ ≤ d2 x p + 2 * δ := le_of_sq_le_sq (by linarith [sq_nonneg E, mul_nonneg z d.le]) (by positivity)
  exact (show _ ≤ (d2 x p + 5 * δ) ^ 2 by linear_combination q + 6 * δ * l + 4 * δ * z).trans (by gcongr ?_ ^ 2; linarith [h.d2_le s])

end Next

theorem State.step (s : State R x G) (s' : State Rᶜ x' G') (y : Bdl Y) (η0 : 0 < η) (τ0 : 0 < τ) (e : 0 < ε) :
    ∃ p p' F F', State R p F ∧ State Rᶜ p' F' ∧ energy Y p p' + η * (F ^ 2 + F' ^ 2) + 2 * τ * (total p + total p') ≤
      energy Y x x' + η * (G ^ 2 + G' ^ 2) + 2 * τ * ht Y + 2 * τ ^ 2 / η + ε := by
  let f δ := (‖x‖ + δ) ^ 2 + (‖x'‖ + δ) ^ 2 + η * ((G + 6 * δ / τ) ^ 2 + (G' + 6 * δ / τ) ^ 2) + 4 * δ * rk Y
  obtain ⟨δ, d, l⟩ := (((by fun_prop : Continuous f).tendsto 0).eventually_lt_const (lt_add_of_pos_right _ e)).exists_gt
  obtain ⟨p, h⟩ := exists_next τ0 d s.on s.simple.isFinite
  obtain ⟨p', h'⟩ := exists_next τ0 d s'.on s'.simple.isFinite
  obtain ⟨M, ⟨a, F, k, r, t, q⟩, a', F', k', r', t', q'⟩ := ((h.refine s).and (h'.refine s')).exists
  refine ⟨p, p', F, F', t, t', ?_⟩
  have n : (0 : ℝ) ≤ 1 + 2 * M := by positivity
  have c {E F G : ℝ} (q : E ^ 2 + (τ * F) ^ 2 ≤ (τ * G + 6 * δ) ^ 2) : 2 * E + η * F ^ 2 ≤ η * (G + 6 * δ / τ) ^ 2 + τ ^ 2 / η := by
    field_simp; linear_combination η ^ 2 * q + sq_nonneg (η * E - τ ^ 2)
  have u := (le_meanOn_add (x + x') (a + a') Y).trans (meanOn_le_add _ ((1 + 2 * M : ℝ) • (p + p')) Y)
  rw [(factors_on disjoint_compl_right).add_add_add_comm s.on s'.on k.on k'.on, ← pair_ind (_ • _), pair_smul_left _ _ n, pair_ind,
    Flag.smul_add _ _ n] at u
  grw [d2_add_add_le] at u
  simp only [f, energy] at l ⊢
  have v := k.tensor k' r r' y
  rw [← Flag.smul_add _ _ (by positivity), ← pair_ind (_ • _), pair_smul_left _ _ (by positivity), pair_ind] at v
  linear_combination l.le + c q + c q' + 2 * u + 2 * v + h.norm_le + h'.norm_le

theorem mem_closure_state (o : x.In (On R ·)) : Sq.mk x ∈ closure {p | ∃ G, State R p.1 G} := by
  rw [← closure_closure]
  refine Metric.mem_closure_iff.2 fun ε e => ?_
  obtain ⟨z, f, l, -, -, m⟩ := x.exists_isFinite (half_pos e)
  refine ⟨⟨z⟩, Metric.mem_closure_iff.2 fun ε e => ?_, by rw [Sq.dist_eq, d2_comm]; linarith⟩
  obtain ⟨w, s, l, -⟩ := z.exists_simple (half_pos e)
  obtain ⟨τ, τ0, c⟩ := exists_pos_mul_lt (a := ε ^ 2 / 4) (by positivity) (total w)
  obtain ⟨p, h⟩ := exists_next τ0 (half_pos e) (m _ (isLat_class _) o) f
  have := d2_nonneg z p
  refine ⟨⟨p⟩, ⟨(d2 z p + ε / 2) / τ, h.simple, h.on, by positivity, fun {w} s => ?_⟩, lt_of_pow_lt_pow_left₀ 2 e.le ?_⟩
  · rw [← sub_le_iff_le_add', div_mul_eq_mul_div, le_div_iff₀ τ0]
    linarith [h.le s h.simple fun t => ⟨t, rfl⟩, neg_le_of_abs_le (abs_pair_cross_le z p w p)]
  · rw [d2_comm] at l; rw [Sq.dist_eq]
    linarith [h.near s, pow_le_pow_left₀ (d2_nonneg ..) l 2, mul_nonneg τ0.le (total_nonneg p), sq_nonneg (d2 w p - ε / 2)]

theorem exists_low (o : x.In (On R ·)) (o' : x'.In (On Rᶜ ·)) (y : Bdl Y) (e : 0 < ε) :
    ∃ p p' F F', State R p F ∧ State Rᶜ p' F' ∧ energy Y p p' ≤ energy Y x x' + ε ∧ total p + total p' ≤ ht Y + ε := by
  obtain ⟨⟨z, z'⟩, l, ⟨G, s⟩, G', s'⟩ := mem_closure_iff.1 (closure_prod_eq.ge (Set.mk_mem_prod (mem_closure_state o) (mem_closure_state o'))) _
    (isOpen_lt (continuous_energy Y) (continuous_const (y := energy Y x x' + ε))) (lt_add_of_pos_right (energy Y x x') e)
  obtain ⟨η, η0, l⟩ := exists_pos_mul_lt (sub_pos.2 l.out) (G ^ 2 + G' ^ 2)
  let T := {c | ∃ p p' F F', State R p F ∧ State Rᶜ p' F' ∧ energy Y p p' + η * (F ^ 2 + F' ^ 2) = c}
  have inf {p p' F F'} (s : State R p F) (s' : State Rᶜ p' F') : sInf T ≤ energy Y p p' + η * (F ^ 2 + F' ^ 2) :=
    csInf_le ⟨0, fun c ⟨_, _, _, _, _, _, e⟩ => e ▸ add_nonneg (energy_nonneg ..) (by positivity)⟩ ⟨_, _, _, _, s, s', rfl⟩
  have small (c : ℝ) {d} (p : 0 < d) : ∀ᶠ τ in 𝓝 0, τ * c < d := ((continuous_mul_const c).tendsto' 0 0 (by simp)).eventually_lt_const p
  obtain ⟨τ, τ0, a, b⟩ := ((small (η⁻¹ + 1) e).and (small (2 * (ht Y + ε)) (d := energy Y x x' + ε - sInf T) (by linarith [inf s s']))).exists_gt
  obtain ⟨_, ⟨v, v', _, _, s, s', rfl⟩, m⟩ := Real.lt_sInf_add_pos (s := T) ⟨_, _, _, _, _, s, s', rfl⟩ (pow_pos τ0 2)
  obtain ⟨p, p', F, F', t, t', k⟩ := s.step s' y η0 τ0 (pow_pos τ0 2)
  have k : energy Y p p' + η * (F ^ 2 + F' ^ 2) + 2 * τ * (total p + total p') ≤ sInf T + 2 * τ * (ht Y + ε) := by
    linear_combination k + m.le + 2 * τ * a.le
  have := total_nonneg p; have := total_nonneg p'
  exact ⟨p, p', F, F', t, t', by linarith [show 0 ≤ η * (F ^ 2 + F' ^ 2) + 2 * τ * (total p + total p') by positivity],
    le_of_mul_le_mul_left (by linarith [inf t t']) τ0⟩

theorem IsEnergyMinimisingPair.height_le (h : IsEnergyMinimisingPair (On R ·) (On Rᶜ ·) Y x x') (y : Bdl Y) : x.height + x'.height ≤ .ofReal (ht Y) := by
  obtain ⟨ε, -, e, t⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose p p' F F' s s' l m using fun n => exists_low h.left h.right y (e n)
  have k n := (h.le (s n).on (s' n).on).trans (l n)
  have c {x} {p : ℕ → GaussianFoundations.Flag (L.Sub Unit)} (l : ∀ n, d2 x (p n) ^ 2 ≤ ε n) : Tendsto p atTop (𝓝 x) :=
    (Converges.of_le (by simpa using t.sqrt) (.of_forall fun n => Real.le_sqrt_of_sq_le (d2_comm x _ ▸ l n))).tendsto
  have u := (lowerSemicontinuous_height (L := L) (ι := Unit))
  simpa using ((u.comp continuous_fst).add (u.comp continuous_snd)).isClosed_epigraph.mem_of_tendsto
    (((c (x := x) (p := p) fun n => by linarith [k n, sq_nonneg (d2 x' (p' n))]).prodMk_nhds
      (c (x := x') (p := p') fun n => by linarith [k n, sq_nonneg (d2 x (p n))])).prodMk_nhds
    (ENNReal.tendsto_ofReal (t.const_add (ht Y)))) (.of_forall fun n => by
      have a := (s n).simple.height_ne_top; have b := (s' n).simple.height_ne_top
      simpa [total, ENNReal.ofReal_add, a, b] using ENNReal.ofReal_le_ofReal (m n))

end SteinbergRankThree.Descent.Product
