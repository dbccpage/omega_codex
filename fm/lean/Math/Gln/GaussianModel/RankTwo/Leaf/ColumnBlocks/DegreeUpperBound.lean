import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.TubeLattices
import Gln.GaussianModel.RankTwo.Leaf.Columns.OuterExponent

noncomputable section
namespace RankTwoForms.Leaf.Near
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Congruence Rows Column Setting Filter Topology MeasureTheory Finset
open Lattices hiding move Lat

variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Line τ F} {𝓛 : Leaf 𝒜} {T : Setting K 𝓛} {A E : G × Pt → K.Sub Unit}
  {L M M' Λ : K.Mod Unit} {U : Set Lattices.Lat} {t : ℚ} {n x D D' H δ ε μ : ℝ}

theorem mixed_compl (m : T.Mixed U μ) : T.Mixed Uᶜ μ := by
  have : T.ind Uᶜ = fun g => 1 - T.ind U g := by ext; simp [ind, Set.indicator_compl]
  exact ⟨m.measurable.compl, by simpa [this, measureReal_compl m.measurable, abs_sub_comm] using m.le⟩

variable (T) in
def Exponent (A : G × Pt → K.Sub Unit) (U : Set Lattices.Lat) (H ε : ℝ) (M : K.Mod Unit) : Prop :=
  M ≤ ball 0 ∧ gap (part T T.ρ U) A (ball 0) (M ⊔ ball H) + gap (part T T.ρ Uᶜ) A M (ball H) ≤ ε

theorem Exponent.mean_le (e : Exponent T A U H ε M) (h : T.Rebased A x n) (H₀ : 0 ≤ H) :
    (mean T.𝒰 fun g => |tubeLen (T.S.point T.ρ) A (ball 0) (M ⊔ ball H) g - H * x * (1 - T.ind U g)|) ≤ ε := by
  have m := e.1
  let f z := len (ball 0) (M ⊔ ball H ⊔ sub (A z)) - H * x * (1 - T.ind U z.1)
  have b₁ := bdd_len A (ball 0) (M ⊔ ball H); have b₂ := bdd_len A M (ball H)
  have b : Bdd f := b₁.sub ((Bdd.const _).mul ((Bdd.const 1).sub (((Bdd.const 1).indicator U).comp _)))
  have r := (h.target T.ρ Uᶜ).abs
  have k := (level T T.ρ).restrict_mono (s := quadric T ⁻¹' U) (fun z (i : _ ∈ U) => by simp [f, ind, i, len_nonneg, abs_of_nonneg]) b.abs b₁
  have k' := (level T T.ρ).restrict_mono (s := quadric T ⁻¹' Uᶜ) (g := fun z => len M (ball H ⊔ sub (A z)) + H * |exc ⊤ (A z) - x|) (fun z (i : _ ∉ U) => by
    have := spans_add_vanishes m (A z) H₀
    simp only [twist_ball, add_zero, span_ball] at this
    simp only [f, ind, Set.indicator_of_notMem i, abs_le]
    constructor <;> nlinarith [len_nonneg M (ball H ⊔ sub (A z)), le_abs_self (exc ⊤ (A z) - x), neg_abs_le (exc ⊤ (A z) - x)]) b.abs
  rw [Weight.map_add, Weight.const_mul, r, mul_zero, add_zero] at k'
  refine le_trans ?_ ((add_le_add k k').trans e.2)
  refine le_of_le_of_eq ?_ congr($((level T T.ρ).restrict_add_compl (quadric T ⁻¹' U)) fun z => |f z|).symm
  have l g := (ultrafilterLimitMean (T.S.point T.ρ)).abs_le (b.comp (g, ·))
  have d : Bdd fun g => ultrafilterLimitMean (T.S.point T.ρ) fun q => |f (g, q)| := by fun_prop
  simpa [f, tubeLen] using (mean T.𝒰).mono l (.of_le (fun _ => abs_nonneg _) l d) d

theorem exists_lap_le {f : G → ℝ} (l : T.Outer t δ) (m : T.Mixed U μ) (a : Tame f) (H₀ : 0 ≤ H) (e : (mean T.𝒰 fun g => |f g - H * (1 - T.ind U g)|) ≤ ε) :
    ∃ β, Tame β ∧ (∀ g, 0 ≤ β g) ∧ mean T.𝒰 β ≤ 4 * ε + 2 * H * μ ∧ ∀ g, neighbour T.V.p g ∈ U → H * (1 - volume.real U) - β g ≤ -T.Δ t 1 f g := by
  have r := l.level.pos; have i := T.tame_ind m.measurable
  have k := mean_lap_sub (p := T.V.p) (𝒰 := T.𝒰) r a 1 (H * (1 - volume.real U))
  have ⟨r₁, r₂⟩ := l.inv
  have b := a.lap r T.V.p 1
  unfold Δ
  generalize (t - T.S.critical + (1 : ℕ) : ℝ) = R at *
  have v := (mean_abs_avg_le (T.V.p ^ 2) _).trans e
  have c := (mean T.𝒰).mono (f := fun g => |avg (T.V.p ^ 2) f g - H * (1 - volume.real U)|)
    (g := fun g => |avg (T.V.p ^ 2) (fun g => f g - H * (1 - T.ind U g)) g| + H * |avg (T.V.p ^ 2) (T.ind U) g - volume.real U|)
    (fun g => by rw [← abs_of_nonneg H₀, ← abs_mul, abs_of_nonneg H₀]; exact (abs_sub ..).trans_eq' (by simp; ring_nf)) (Tame.bdd (by fun_prop)) (Tame.bdd (by fun_prop))
  grw [Weight.map_add, Weight.const_mul, v, m.le] at c
  have c₀ := c.trans' (Weight.nonneg _ (fun _ => abs_nonneg _) (Tame.bdd (by fun_prop)))
  have e₀ := e.trans' (Weight.nonneg _ (fun _ => abs_nonneg _) (Tame.bdd (by fun_prop)))
  refine ⟨fun g => |lap T.V.p 1 R f g - R⁻¹ * (f g - H * (1 - volume.real U))| + R⁻¹ * |f g - H * (1 - T.ind U g)|, by fun_prop, fun _ => by positivity, ?_, fun g u => ?_⟩
  · grw [Weight.map_add, Weight.const_mul, k, c, e]; nlinarith [l.le]
  · simp only [ind, Set.indicator_of_mem u, Pi.one_apply, sub_self, mul_zero, sub_zero]
    nlinarith [le_abs_self (f g), le_abs_self (lap T.V.p 1 R f g - R⁻¹ * (f g - H * (1 - volume.real U))),
      mul_nonneg H₀ (sub_nonneg.2 (measureReal_le_one (μ := volume) (s := U)))]

theorem mean_sub_avg_le (h : T.System A x n) (l : T.Outer t δ) (n₀ : 0 ≤ n) (w : L ≋ ball 0) (w' : M ≋ ball 0) :
    (mean T.𝒰 fun g => |tubeExp (T.S.point T.ρ) A L M g - avg T.V.p (tubeExp (T.S.point T.ρ) A L M) g|) ≤ 8 * x * n * δ ^ 2 := by
  obtain ⟨s, s₁, s₂⟩ := exists_rat_btwn (sub_lt_self T.S.critical (pow_pos l.pos 2))
  have k := h.lipschitz (t := s) (t' := T.ρ) (by linarith [l.sq_le, l.le]) (mod_cast (s₂.trans T.inside).le) w w'
  have a := h.tame_exp s L M; have b := h.tame_exp T.ρ L M
  have := add_le_add k ((mean_abs_avg_le T.V.p _).trans k)
  rw [← Weight.map_add] at this
  refine (Weight.mono _ (fun g => ?_) (Tame.bdd (by fun_prop)) (Tame.bdd (by fun_prop))).trans (this.trans ?_)
  · rw [avg_sub, h.periodic s₂ w w']; grind
  · have : T.ρ - T.S.critical ≤ _ := l.κ_le
    nlinarith [mul_nonneg h.pos.le n₀]

theorem ceiling (h : T.Rebased A x n) (l : T.Outer t δ) (m : T.Mixed U δ) {H'} (H₀ : 0 ≤ H) (H₀' : 0 ≤ H') (n₀ : 0 ≤ n)
    (e : Exponent T A U H (ε * x) M) (e' : Exponent T A Uᶜ H' (ε * x) M') (le : ball 0 ≤ L) (w : L ≲ ball 0) :
    (part T T.ρ U fun z => (len L (ball 0 ⊔ sub (A z)) - H * (1 - volume.real U) * δ * x)⁺) ≤ gap (part T t U) A L (ball 0) +
      (n - (H + H') * volume.real U * (1 - volume.real U) + 8 * ε + (24 * n + 2 * (H + H')) * δ) * δ * x := by
  obtain ⟨C, Λ, β, s, -, u, eq⟩ := h.exists_up
  have x₀ := s.pos; have δ₀ := l.pos
  have u₀ := u (ball 0) (by within); have u₁ := u L (by within)
  have key {V H M} (m : T.Mixed V δ) (H₀ : 0 ≤ H) (e : Exponent T A V H (ε * x) M) : ∃ N, N ≋ ball 0 ∧ ∃ φ, Tame φ ∧ (∀ g, 0 ≤ φ g) ∧
      mean T.𝒰 φ ≤ 4 * (ε * x + 2 * (x * n) * δ) + 2 * (H * x) * δ ∧
      ∀ g, neighbour T.V.p g ∈ V → H * x * (1 - volume.real V) - φ g ≤ -T.Δ t 1 (tubeExp (T.S.point t) C N (β.up (ball 0))) g := by
    have i := sup_le e.1 (ball_le_ball H₀)
    have v := u (M ⊔ ball H) (by within)
    have a t := s.tame_exp t _ _ (v.trans u₀.symm)
    have k := add_le_add (e.mean_le h H₀) (s.lipschitz (t := t) (t' := T.ρ) (by linarith [l.eq, l.le, T.inside]) (mod_cast l.level.lt.le) v u₀)
    rw [← eq _ _ _ (by within), l.eq, ← Weight.map_add] at k
    simp only [← exp_of_le (β.up_mono i)] at k
    have := a t; have := a T.ρ; have := T.tame_ind m.measurable
    exact ⟨_, v, exists_lap_le l m (a t) (by positivity) (k.trans' (Weight.mono _ (fun g => by grind) (Tame.bdd (by fun_prop)) (Tame.bdd (by fun_prop))))⟩
  obtain ⟨N, v, φ, a, φ₀, b, c⟩ := key m H₀ e
  obtain ⟨N', v', ψ, a', ψ₀, b', c'⟩ := key (mixed_compl m) H₀' e'
  have ex P : tubeExp P C (β.up (ball 0)) (β.up L) = tubeLen P A L (ball 0) := funext fun g => by rw [exp_of_le (β.up_mono le), eq _ _ _ w]
  have f t := ex _ ▸ s.tame_exp t _ _ (u₀.trans u₁.symm)
  have k := ex _ ▸ mean_sub_avg_le s l n₀ u₀ u₁
  have f₁ := f t; have f₀ := f T.ρ
  set r := fun g => max ((avg T.V.p (tubeLen (T.S.point T.ρ) A L (ball 0)) g - avg T.V.p (tubeLen (T.S.point t) A L (ball 0)) g) / δ - H * x * (1 - volume.real U)) 0 with hr
  have tr : Tame r := by rw [hr]; fun_prop
  have green := s.green_zero (U := U) l.level ![N, N', β.up (ball 0)] ![N, N', β.up L] u₀ (fun i => by fin_cases i; exacts [⟨v, v⟩, ⟨v', v'⟩, ⟨u₀, u₁⟩])
    (fun g => r g + (H * x * (1 - volume.real U) - φ g)) (fun g => H' * x * (1 - volume.real Uᶜ) - ψ g) (by fun_prop) (by fun_prop) fun g => by
      have z X : T.rise t C X X = fun _ => 0 := by ext; simp [rise, tubeExp]
      by_cases i : neighbour T.V.p g ∈ U
      swap; exact ⟨1, by simp [i], fun _ => by simpa [z] using c' g i⟩
      obtain q | q : r g = _ ∨ r g = 0 := max_choice ..
      swap; exact ⟨0, fun _ => by simpa [z, q] using c g i, by simp [i]⟩
      refine ⟨2, fun _ => ?_, by simp [i]⟩
      have p : T.rise t C (β.up L) (β.up (ball 0)) = fun g => (tubeLen (T.S.point T.ρ) A L (ball 0) g - tubeLen (T.S.point t) A L (ball 0) g) / δ := by
        ext; simp only [rise, exp_swap (β.up L), ex, l.eq]; ring
      have z : tubeExp (T.S.point t) C (β.up (ball 0)) (β.up (ball 0)) = fun _ => 0 := by ext; simp [tubeExp]
      simp [p, z, q, φ₀ g, -Basis.up_ball]
  simp only [Weight.map_add, Weight.map_sub, Weight.const, T.mass_above m.measurable, T.mass_above m.measurable.compl, measureReal_compl m.measurable,
    probReal_univ] at green
  have lim g := ultrafilterLimitMean_eq ((continuous_posPart.tendsto _).comp ((tendsto_len (T.S.point T.ρ) A L (ball 0) g).sub_const (H * (1 - volume.real U) * δ * x)))
  simp only [Function.comp_def] at lim
  simp only [part_apply, lim, gap_part]
  refine (Weight.mono _ (g := fun g => δ * r g + avg T.V.p (tubeLen (T.S.point t) A L (ball 0)) g +
    |tubeLen (T.S.point T.ρ) A L (ball 0) g - avg T.V.p (tubeLen (T.S.point T.ρ) A L (ball 0)) g|) (fun g => ?_) (f₀.bdd.sub (.const _)).posPart (Tame.bdd (by fun_prop))).trans ?_
  · have p := avg_mono (fun g => (tubeLen_mem (T.S.point t) A g w).1) T.V.p g
    have q : _ ≤ r g := le_max_left ..
    have := mul_nonneg δ₀.le (show _ ≤ r g from le_max_right ..)
    rw [sub_le_iff_le_add, div_le_iff₀ δ₀] at q
    rw [avg_const] at p
    exact sup_le (by grw [← le_abs_self]; linarith) (by positivity)
  · simp only [Weight.map_add, Weight.const_mul, T.above_avg m.measurable _ f₁]
    grw [T.above_abs_le U _, k]
    have : T.above U r ≤ (n - (H + H') * volume.real U * (1 - volume.real U) + 8 * ε + (16 * n + 2 * (H + H')) * δ) * x := by
      linarith [T.above_le U φ₀ a.bdd, T.above_le Uᶜ ψ₀ a'.bdd]
    grw [this]; linarith

end RankTwoForms.Leaf.Near
