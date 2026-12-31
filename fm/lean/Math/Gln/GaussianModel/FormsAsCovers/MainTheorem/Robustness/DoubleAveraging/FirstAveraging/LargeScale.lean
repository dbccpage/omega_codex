import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.FirstAveraging.WeakRankBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.WeakRank.Main

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Second

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open FormsAsCovers.Blur.ModuleRanks.Layer (lin lin_apply unshared HasConsts moveConsts berth relationSites spare)
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Gauge consts move moveHom)
open Grand.Variety (ev od)
open scoped ENNReal NNReal

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Blur.ModuleRanks.Setup L n} {ν : ℝ} {τ : ℚ} {𝓢 : Graded (ℚ × ℚ) c.square.R}
  {Φ Φ' : ℚ × ℚ → ℚ × ℚ → c.square.R → c.R} {Λ : Type} [Ring Λ] {k : ℕ} {a T : ℚ} {G : Gauge Λ}
  {M : Presentation c.R Λ k}

set_option maxHeartbeats 800000

theorem thick_bot {R V : Type} [Sections R] [AddCommGroup V] [Module Λ V] {act top bot bot' 𝓡} {Y : Space R} {𝒢 m} (h : (SubquotientModule₂.mk V act top bot).Thick 𝓡 G Y 𝒢 m) (le : bot ≤ bot')
    (o : (SubquotientModule₂.mk V act top bot').Over 𝓡) : (SubquotientModule₂.mk V act top bot').Thick 𝓡 G Y 𝒢 m :=
  ⟨o, fun _ _ _ _ t k => le_trans (G.anti_right (sup_le_sup_left (Submodule.pi_mono fun _ _ => le t) _)) (h.le t k)⟩

theorem thick_more {K Ω : Type} [OpField K] [Fintype Ω] {d} [NeZero d] {X : Polarised K Unit d} {M : Presentation X.Lim Λ k} {μ : ScaledLengthModel X} {A C D : Set (Row _ k Ω)} {Y 𝒢 m}
    (h : ((Formal.mk 0 A C).presentationModule M μ.π).Thick μ.𝓡 G Y 𝒢 m) (sub : C ⊆ D) (mem : ∀ x ∈ A ∪ D, x.In μ.𝓡) : ((Formal.mk 0 A D).presentationModule M μ.π).Thick μ.𝓡 G Y 𝒢 m :=
  thick_bot h (fun _ => spans_mono sub) (Formal.over (P := ⟨0, A, D⟩) μ mem)

theorem isFirst_of {P : Formal c.R k} {β w m₀} {𝓓 𝓔 : Finset ℚ} {e u : ℚ} {η r m ε ε' S : ℝ}
    (slow : IsSlow c G w m₀ η M) (pa : 0 ≤ a) (pr : 0 ≤ r) (pε : 0 ≤ ε) (pS : 0 ≤ S) (ne : 𝓓.Nonempty)
    (tiny : ε' ∈ Icc (13 * Finset.card 𝓓 * ε) 1) (cap : ∀ t ∈ 𝓓, (interior c M a).len M G (t - e) ≤ S) (me : e ∈ Icc 0 u) (mem : e ∈ 𝓔) (fits : P.Fits (sections _) 0)
    (src : ∀ x ∈ P.gen, x.src = none) (len : ∃ x ∈ Icc 0 u, ∀ t ∈ 𝓓, r * ((interior c M a).len M G (t + x) - 6 * ε * S) ≤ P.len M G t)
    (below : ∀ ρ, IsWeak M G 𝓓 u ρ → ∀ μ, (∀ g ∈ β, ρ (((interior c M a).along (c.act g)).twist e) ≤ μ) → ρ P ≤ r * ((1 + ε) * μ + 𝓓.card * (11 * ε * S)))
    (thick : ∀ᶠ μ in scaledLengthModels c.M.X, (P.presentationModule M μ.π).Thick μ.𝓡 G c.Y {0} (μ.ν * (r * m)).toNNReal) : IsFirst c M G β 𝓓 𝓔 a u r m ε' S P := by
  have short (g t m) := ((len_twist ..).trans (len_translate slow.fin (slow.fitting pa le_rfl) g _)).trans_le (cap t m)
  replace below (ρ) (weak : IsWeak M G 𝓓 u ρ) (μ) (h : ∀ g ∈ β, ρ (((interior c M a).along (c.act g)).twist e) ≤ μ) : ρ P ≤ r * (μ + ε' * S) := by
    linear_combination below ρ weak (min μ (2 * (𝓓.card * S))) (fun g m => le_min (h g m) ((weak.le (((slow.fitting pa (sub_nonneg.2 me.2)).along (c.act_mem g).2).twist me.1)).trans
      (mul_le_mul_of_nonneg_left ((𝓓.sum_le_card_nsmul _ _ (short g)).trans_eq (nsmul_eq_mul ..)) two_pos.le))) + r * min_le_left μ (2 * (𝓓.card * S)) +
        r * ε * min_le_right μ (2 * (𝓓.card * S)) + r * S * tiny.1
  have one : (1 : ℝ) ≤ 𝓓.card := Nat.one_le_cast.2 ne.card_pos
  exact {
    fits, src, thick, below := ⟨e, mem, below⟩
    lower := len.imp fun x => .imp_right fun h t m => by linear_combination h t m + r * S * tiny.1 + 13 * r * ε * S * one + 7 * r * S * pε
    upper t m := by linear_combination below _ (.of_len slow.fin m) S (fun g _ => short g t m) + r * S * tiny.2 }

variable (c) in
theorem exists_eventually_firstAveraging_largeScale : ∀ᶠ A : ℕ in atTop, ∀ ε > (0 : ℝ), ∃ k₀ : ℚ, ∀ k₁ ≥ (0 : ℚ), ∃ e > (0 : ℝ), ∃ w ∈ Ioc (0 : ℚ) 1, ∀ β ∈ 𝓝 (1 : c.𝔾), ∀ᶠ κ : c.Cell in c.small, ∀ᶠ b : ℚ in atTop,
    ∀ v ≥ 2 * κ.C, A * v ≤ b / 2 → ∀ 𝓓 : Finset ℚ, 𝓓.Nonempty → (∀ t ∈ 𝓓, t ∈ Icc (k₀ * b) (k₁ * b)) → ∀ S > (0 : ℝ), ∀ T ∈ Icc (5 * b) (6 * b), ∀ᶠ φ : c.Direct in c.directs,
    φ.𝓢.all.Countable → φ.ν * (φ.τ : ℝ) ^ (2 * frank n - 2) < 1 → ∀ m k, ∀ᶠ η in 𝓝 0, ∀ a ∈ Icc 0 v, ∀ {Λ : Type} [Ring Λ] {G} {M : Presentation c.R Λ (k + 1)},
    IsSlow c G (b / 2) m η M → IsCapped c G M a (A * v) (w * b) ((k₁ + 7) * b) e S → ∀ 𝓣 : Finset ℚ, ∀ δ > 0, ∀ᶠ l in atTop, ∀ᶠ F in atTop,
    ∀ᶠ 𝓢 in c.square.graded.large, ∀ Φ, IsDirect c.Q c.mem false φ.ν φ.τ 𝓢 Φ → letI C i := blurRows (onX c) Φ M a (c.Θ a) T (finiteEquations (eqns φ (κ.𝓒.coset l i)) F)
      ∃ D ≥ C, (Rows (⋃ i, Row.single i '' D i) ∧ ∀ t ∈ 𝓣, (Formal.pi 0 D C).len M G t ≤ δ) ∧ ∀ {𝓔}, 2 * ((T - v) / 5) + a + v ∈ 𝓔 → ∀ u ≥ 7 * b, ∀ ε' ∈ Icc (13 * 𝓓.card * ε) 1,
        IsFirst c M G β 𝓓 𝓔 a u (κ.ρ * φ.ν / c.square.vol) (c.square.vol / κ.ρ / c.M.X.tower.v * S) ε' S (.diag (seed (k + 1) (onX c) Φ a (c.Θ a) T) D) := by
  filter_upwards [graded_sum c, eventually_ge_atTop 1] with A ⟨β₀, open₀, h⟩ one ε pε
  obtain ⟨k₀, big, h⟩ := h ε pε
  refine ⟨k₀ + 8, fun k₁ pk => (h k₁ pk).imp fun e => .imp_right fun h => ?_⟩
  obtain ⟨x, ⟨px, lx⟩, w, pw, down⟩ := Robustness.lower c k₁ pε
  refine ⟨min w 2⁻¹, ⟨by positivity, inf_le_right.trans (by norm_num)⟩, fun β near => ?_⟩
  filter_upwards [h β near, down] with κ h down
  filter_upwards [h, down] with b h down v large narrow 𝓓 ne room S pS T mT
  have pv : 0 ≤ v := by linarith only [large, κ.C_pos]
  have lv := (le_mul_of_one_le_left pv (mod_cast one)).trans narrow
  have pb : 0 ≤ b := by linarith only [pv, lv]
  have range (t m) : t ∈ Icc (k₀ * b) (k₁ * b) := ⟨by linarith only [(room t m).1, pb], (room t m).2⟩
  filter_upwards [𝓓.eventually_all.2 fun t m => down t ⟨(le_mul_of_one_le_left pb big).trans (range t m).1, (range t m).2⟩ T mT, Blur.ModuleRanks.Setup.directs_top (3 * k₁ * b), Blur.ModuleRanks.Setup.directs_top (7 * b),
    Blur.ModuleRanks.Setup.directs_ring (eventually_countable_forall.2 fun l => eventually_all.2 fun i => directs_spanning (κ.𝓒.coset l i))] with φ down top top' spans count small m k
  have pr := div_pos (mul_pos κ.ρ_pos φ.is.comes.pos) c.square.vol_pos
  replace h := h 𝓓 ne range φ.ν φ.is.comes.pos _ top S pS m k T mT
  filter_upwards [h 0 ⟨le_rfl, pv.trans lv⟩, h v ⟨pv, lv⟩] with η mixed up a ma Λ _ G M slow cap 𝓣 δ pδ
  have low : min w 2⁻¹ * b ≤ b / 2 := by grw [min_le_right]; linarith only
  filter_upwards [mixed ma narrow slow low cap 1 (mem_of_mem_nhds open₀), up ma narrow slow low cap 1 (mem_of_mem_nhds open₀), 𝓓.eventually_all.2 fun t m => down t m count slow.fin (slow.fitting ma.1 le_rfl) pS
    fun s m => cap.len s ⟨(mul_le_mul_of_nonneg_right inf_le_left pb).trans m.1, m.2⟩] with l mixed up down
  filter_upwards [mixed, up, eventually_weakRank_le (ν := φ.ν) (τ := φ.τ) (T := T) κ (fun i => spans l i φ rfl) slow.fin ma.1 large (by linarith only [mT.1, lv, pb])
    (by linarith only [mT.2, top', pb]) (𝓓 ∪ 𝓣) (lt_min (mul_pos pr (mul_pos pε pS)) pδ)] with F mixed up glued
  have pτ : 0 ≤ φ.τ := by linarith only [top', pb]
  filter_upwards [mixed, up, glued, eventually_hasRows M ma.1, Graded.eventually_subset (Graded.le_iff.1 φ.is.le) count,
    eventually_sees (T := T) φ.is count pτ small M ma.1 (by linarith only [mT.2, ma.2, lv, top', pb])] with 𝓢 mixed up glued has le sees Φ is
  replace mixed := (mixed Φ is).1; replace up := (up Φ is).2; obtain ⟨D, sub, fits, len, rank⟩ := glued Φ is
  have same (T E) : Formal.blur (onX c) Φ (translate c M 1) a (c.act 1 (c.Θ a)) T E = blur c Φ M a T E := by simp only [blur, Formal.blur, c.act_one]
  simp only [sub_zero, same] at mixed; simp only [same, mul_one] at up
  have less := min_le_left (κ.ρ * φ.ν / c.square.vol * (ε * S)) δ
  refine ⟨D, sub, ⟨fits.rel, fun t m => (len t (Finset.mem_union_right _ m)).1.trans inf_le_right⟩, fun mem u lu ε' tiny => isFirst_of slow ma.1 pr.le pε.le pS.le ne tiny
    (fun t m => cap.len _ (by constructor <;> linarith only [(room t m).1, (room t m).2, mT.1, mT.2, ma.1, ma.2, lv, low, le_mul_of_one_le_left pb big]))
    (by constructor <;> linarith only [mT.1, mT.2, ma.1, ma.2, lv, lu]) mem fits (by rintro _ rfl; rfl)
    ⟨T + x * b, by constructor <;> nlinarith only [mT.1, mT.2, px, lx, pb, lu], fun t m => ?_⟩ (fun ρ weak μ bound => ?_) ?_⟩
  · obtain ⟨μ, down, e⟩ := ((down t m).and (eventually_all.2 fun i => eventually_len (t := t) (E' := eqns φ (κ.𝓒.coset l i)) (sees Φ is) slow.fin (has.seed is T)
      (has.rows is T (finite_subfamily (eqns φ (κ.𝓒.coset l i)) F) fun p m => ⟨le m.1.1.1.2, m.2⟩) (fun _ m => m.1.1) (by nlinarith only [(range t m).2, top, pk, pb])
        fun p m => ⟨m.1.2, m.1.1.1⟩)).exists
    replace down := down.trans (le_trans (Finset.sum_le_sum fun i _ => e i) (len t (Finset.mem_union_left _ m)).2)
    rw [← add_assoc]; linear_combination down + mixed t m + 2 * less
  · have := 𝓓.sum_le_card_nsmul _ _ fun t m => add_le_add (mixed t m) less
    rw [nsmul_eq_mul] at this
    linear_combination rank 𝓓 Finset.subset_union_left u (by linarith only [lu, lv, pb]) ρ weak + up u lu ρ weak μ bound + 2 * this
  have p := slow.fitting ma.1 le_rfl
  filter_upwards [sees Φ is, (rows_union.2 ⟨fits.gen, fits.rel⟩).eventually, (rows_union.2 ⟨p.gen, p.rel⟩).eventually, scaledLengthModels_top φ.τ, scaledLengthModels_top (T - -a)] with μ ⟨_, sees⟩ mem mem' high high'
  replace sub := iUnion_mono fun i => image_mono (f := Row.single i) (sub i)
  refine thick_more (sees.thick slow.fin (fun x m => mem x (m.imp_right (sub ·))) (by linarith only [top', lv, large, κ.C_pos]) high ?_) sub mem
  have := μ.pos; have pρ := κ.ρ_pos; have pV := c.square.vol_pos; have pv := c.M.X.tower.v_pos; have pν := φ.is.comes.pos
  rw [← image_mdl_eq_inside, Formal.mdl_length_eq slow.fin p.finite.countable μ mem' high', ← ENNReal.ofReal, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  grw [cap.len T (by constructor <;> nlinarith only [mT.1, mT.2, low, pb, pk])]; exact (congrArg _ (by field_simp)).le

end FormsAsCovers.Summit.Robustness.Second
