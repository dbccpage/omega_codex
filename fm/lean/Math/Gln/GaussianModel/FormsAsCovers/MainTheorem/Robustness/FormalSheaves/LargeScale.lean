import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.InteriorLengthFormula
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.FlowInvariance

noncomputable section

namespace FormsAsCovers.Summit.Robustness

open GaussianFoundations GaussianFoundations.Laurent Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open FormsAsCovers.Blur.ModuleRanks.Layer (lin lin_apply lin_left lin_right unshared HasConsts moveConsts)
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Gauge consts move moveHom)
open Grand.Variety (ev od)
open scoped ENNReal NNReal
open FormsAsCovers.Blur.ModuleRanks.Layer (mult)
open GaussianFoundations.Galois Grand

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Setup L n} {ν : ℝ} {τ : ℚ} {𝓢 : Graded (ℚ × ℚ) c.square.R}
  {Φ Φ' : ℚ × ℚ → ℚ × ℚ → c.square.R → c.R}
  {Λ : Type} [Ring Λ] {k : ℕ} {a b T v : ℚ} {G : Gauge Λ} {M : Presentation c.R Λ k}

set_option maxHeartbeats 600000

theorem IsSlow.mono {w m η η'} (h : IsSlow c G w m η M) (l : w ≤ b) (le : η ≤ η') : IsSlow c G b m η' M := ⟨h.1, fun r => Icc_subset_Icc_right l (h.2 r), fun r =>
  have ⟨w, p, l, σ, m, u, e⟩ := h.3 r; ⟨w, p, l.trans le, σ, m, u, fun i => (e i).imp fun _ => .imp_right (·.trans le)⟩⟩

theorem IsSlow.fin {w m η} (h : IsSlow c G w m η M) : G (⊤ : Submodule Λ M.W) ⊥ ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top h.1

theorem IsSlow.fitting {w m η u} (h : IsSlow c G w m η M) (pa : 0 ≤ a) (pu : 0 ≤ u) : (interior c M a).Fits (sections _) u := fits_image M pa (c.Θ_mem pa) (h.2 · |>.1) pu

variable (c M G) in
structure IsCapped (a K lo hi : ℚ) (e S : ℝ) : Prop where
  len : ∀ t ∈ Icc lo hi, (interior c M a).len M G t ≤ S
  edge : ∀ t ∈ Icc lo hi, ((interior c M a).cut K (c.Θ K)).len M G t ≤ e * S

theorem sum_le_of_each {N : ℕ} (ne : N ≠ 0) {f : Fin N → ℝ} {x} (h : ∀ i, N * f i ≤ x) : ∑ i, f i ≤ x :=
  le_of_mul_le_mul_left (a := (N : ℝ)) (by simpa [Finset.mul_sum] using Finset.sum_le_sum (s := .univ) fun i _ => h i) (by positivity)

theorem Grades.sum (h : Grades c) : ∃ A : ℕ, 1 ≤ A ∧ ∀ ε > (0 : ℝ), ∃ k₀ ≥ (1 : ℚ), ∀ k₁ ≥ (0 : ℚ), ∃ e > (0 : ℝ), ∀ β ∈ 𝓝 (1 : c.𝔾), ∀ᶠ κ : c.Cell in c.small, ∀ᶠ b : ℚ in atTop,
    ∀ 𝓓 : Finset ℚ, 𝓓.Nonempty → (∀ t ∈ 𝓓, t ∈ Icc (k₀ * b) (k₁ * b)) → ∀ ν > 0, ∀ τ ≥ 3 * k₁ * b, ∀ S > (0 : ℝ), ∀ m k, ∀ T ∈ Icc (5 * b) (6 * b), ∀ z ∈ Icc 0 (b / 2), ∀ᶠ η in 𝓝 0,
    ∀ {a v}, a ∈ Icc 0 v → A * v ≤ b / 2 → ∀ {Λ : Type} [Ring Λ] {G} {M : Presentation c.R Λ (k + 1)} {lo}, IsSlow c G (b / 2) m η M → lo ≤ b / 2 →
    IsCapped c G M a (A * v) lo ((k₁ + 7) * b) e S → ∀ᶠ l in atTop, ∀ᶠ F in atTop, ∀ᶠ 𝓢 in c.square.graded.large, ∀ Φ, IsDirect c.Q c.mem false ν τ 𝓢 Φ →
      let E i := finiteEquations (mult c.square (c.square.rels (κ.𝓒.coset l i))) F; let r := κ.ρ * ν / c.square.vol
      (∀ t ∈ 𝓓, ∑ i, (blur c Φ M a (T - z) (insert ((v, v), c.square.theta (v, v)) (E i))).len M G (t - z) ≤ r * (3 * ε * S)) ∧ ∀ u ≥ 7 * b, ∀ σ, IsBracket M G 𝓓 u σ → ∀ j μ,
        (∀ g ∈ β, rank M G 𝓓 (σ j) (((interior c M a).along (c.act g)).twist (2 * ((T - z) / 5) + a + z)) ≤ μ) →
          ∑ i, rank M G 𝓓 (σ j) ((blur c Φ M a (T - z) (E i)).twist z) ≤ r * ((1 + ε) * μ + 𝓓.card * (3 * ε * S)) := by
  obtain ⟨A, h⟩ := h
  refine ⟨A + 1, by simp, fun ε pε => ?_⟩
  obtain ⟨k₀, h⟩ := h ε pε
  refine ⟨2 * |k₀| + 1, by simp, fun k₁ pk => ?_⟩
  obtain ⟨C, pC, h⟩ := h (2 * k₁)
  refine ⟨ε / C, by positivity, fun β near => (h β near).mono fun κ h => ?_⟩
  filter_upwards [(tendsto_id.atTop_div_const two_pos).eventually (eventually_forall_ge_atTop.2 h)] with b h 𝓓 ne range ν pν τ top S pS m k T ⟨lo, hi⟩ z ⟨pz, lz⟩
  have pb : 0 ≤ b := by linarith only [pz, lz]
  obtain ⟨η, pη, h⟩ := h ((T - z) / 5) (by dsimp only [id]; linarith only [lo, lz, pb]) (𝓓.image (· - z)) (ne.image _) (Finset.forall_mem_image.2 fun t m =>
    ⟨by nlinarith only [(range t m).1, le_abs_self k₀, abs_nonneg k₀, lo, hi, pz, lz], by nlinarith only [(range t m).2, pk, lo, pz, lz]⟩) ν m k τ
    (by nlinarith only [top, pk, hi, pz, pb]) (ε * S) (by positivity)
  refine (eventually_le_nhds pη).mono fun η' le a v ma narrow Λ _ G M w slow low cap => ?_
  refine (h (K := (A + 1 : ℕ) * v) ma ⟨by push_cast; linarith only [ma.1, ma.2], by linarith only [narrow, lo, lz, pb]⟩ G M (slow.mono (by linarith only [lo, lz, pb]) le)).mono fun l h =>
    (eventually_all.2 h).mono fun F h => (eventually_all.2 h).mono fun 𝓢 h Φ direct => ?_
  replace h (i) := h i Φ direct
  rw [mul_div_cancel₀ _ (by simp : (5 : ℚ) ≠ 0)] at h
  have some : κ.𝓒.index l ≠ 0 := let ⟨_, _, e, _⟩ := κ.𝓒.cosets (bot_le (a := l)); by simp [e, κ.𝓒.index_bot]
  have pr := (div_pos (mul_pos κ.ρ_pos pν) c.square.vol_pos).le
  have err : ε * (interior c M a).len M G ((T - z) / 5) + C * ((interior c M a).cut ((A + 1 : ℕ) * v) (c.Θ ((A + 1 : ℕ) * v : ℚ))).len M G (3 * ((T - z) / 5)) + ε * S ≤ 3 * ε * S := by
    have := mul_nonneg pk pb
    grw [cap.len _ (by constructor <;> linarith only [lo, hi, pz, lz, low, this]), cap.edge _ (by constructor <;> linarith only [lo, hi, pz, lz, low, this]), ← mul_assoc,
      mul_div_cancel₀ _ pC.ne']
    exact le_of_eq (by ring)
  refine ⟨fun t m => sum_le_of_each some fun i => ((h i).mixed _ (Finset.mem_image_of_mem _ m)).trans (mul_le_mul_of_nonneg_left err pr),
    fun u le σ bracket j μ bound => sum_le_of_each some fun i => ?_⟩
  have := (h i).rank le_rfl (by linarith only [le, hi, pz, lz]) (bracket.twist pz) j μ fun g m => by
    simpa only [mass_twist, rank, Formal.twist, add_assoc] using bound g m
  rw [mass_twist, Finset.card_image_of_injective _ sub_left_injective] at this
  exact this.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left err (Nat.cast_nonneg _))) pr)

variable (c M G) in
structure IsBlur (β : Set c.𝔾) (𝓓 : Finset ℚ) (a b : ℚ) (r ε S : ℝ) (P : Formal c.R k) : Prop where
  fits : ∀ u ≥ 0, P.Fits (sections _) u
  len : ∃ e ∈ Icc 0 (7 * b), ∀ t ∈ 𝓓, r * ((interior c M a).len M G (t + e) - 5 * ε * S) ≤ P.len M G t
  below : ∃ e ∈ Icc 0 (7 * b), ∀ u ≥ 7 * b, ∀ σ, IsBracket M G 𝓓 u σ → ∀ j μ, (∀ g ∈ β, rank M G 𝓓 (σ j) (((interior c M a).along (c.act g)).twist e) ≤ μ) →
    rank M G 𝓓 (σ j) P ≤ r * ((1 + ε) * μ + 𝓓.card * (11 * ε * S))

theorem exists_countable_direct {p : c.Direct → Prop} (h : ∀ᶠ φ : c.Direct in c.directs, p φ) : 
    ∃ φ, p φ ∧ φ.𝓢.all.Countable ∧ 0 ≤ φ.τ ∧ φ.ν * φ.τ ^ (2 * frank n - 2) < 1 ∧ ∃ ν : ℚ, ν = φ.ν := by
  obtain ⟨⟨τ, Z⟩, ⟨-, m⟩, h⟩ := ((atTop_basis.comap _).inf (c.square.graded.large.basis_sets.comap _)).eventually_iff.1 h
  obtain ⟨F, sub, count, all⟩ := Graded.eventually_large.1 m
  obtain ⟨_, pos, small⟩ := exists_pos_mul_lt one_pos (((max τ 0 : ℚ) : ℝ) ^ (2 * frank n - 2))
  obtain ⟨ν, pos, lt⟩ := exists_rat_btwn pos
  replace small := (mul_comm ..).trans_lt ((mul_le_mul_of_nonneg_left lt.le (by positivity)).trans_lt small)
  obtain ⟨Φ, is⟩ := exists_direct (Q := c.Q) (mem := c.mem) true pos (le_max_right τ 0) small sub count
  exact ⟨⟨is.mono (Graded.closure_mono subset_union_left)⟩, h ⟨le_max_left τ 0, all _ Graded.subset_closure⟩, Graded.countable_closure count, le_max_right τ 0, small, ν, rfl⟩

theorem Sees.low {x θ τ' B} {μ : ScaledLengthModel c.M.X} {κ} (s : Sees x 𝓢 Φ Φ' M a θ T τ B μ κ) (h : IsDirect c.Q c.mem true ν τ 𝓢 Φ) (pos : 0 ≤ τ') (le : τ' ≤ τ) :
    Sees x 𝓢 Φ Φ' M a θ T τ' (ν * τ' ^ (2 * frank n - 2)) μ κ := ⟨s.1, s.2, s.3, s.4, fun {t} l => ⟨(s.one (l.trans le)).1, by
  have := h.comes.pos
  rw [h.rank (a := (t, T)) (l.trans le)]; gcongr; exact max_le (Rat.cast_le.2 l) (Rat.cast_nonneg.2 pos)⟩, fun l => s.eqn (l.trans le), fun l => s.rel (l.trans le),
    s.off, s.unit.imp fun _ h t l => h t (l.trans le)⟩

theorem len_quot_anti {R : Type} [Ring R] (N : SubquotientModule₂ (ℚ × ℚ) R Λ) (A B : ℚ × ℚ → Submodule Λ N.V) (D) (le : A D ≤ B D) : (N.quot B).len G D ≤ (N.quot A).len G D := G.anti_right (sup_le_sup_left le _)

theorem len_cut_anti {R : Type} [Ring R] (N : SubquotientModule₂ (ℚ × ℚ) R Λ) {E E'} (le : E ⊆ E') (D) : (N.cut E').len G D ≤ (N.cut E).len G D :=
  len_quot_anti N (N.ideal E N.top) (N.ideal E' N.top) D (SubquotientModule₂.ideal_mono le le_rfl)

theorem eventually_len {K R₂ : Type} [OpField K] [OpField R₂] {d : ℕ} [NeZero d] [NeZero k] {X : Polarised K Unit d} {M : Presentation X.Lim Λ k} {x : X.Lim → R₂}
    {𝓢 Φ Φ' θ B E E' t} (h : ∀ᶠ μ in scaledLengthModels X, ∃ κ, Sees x 𝓢 Φ Φ' M a θ T τ B μ κ) (fin : G (⊤ : Submodule Λ M.W) ⊥ ≠ ∞) (g : Rows {seed k x Φ' a θ T})
    (r : Rows (blurRows x Φ' M a θ T E)) (le : E ⊆ E') (l : t ≤ τ) (sub : ∀ p ∈ E', p ∈ 𝓢.all ∧ Lies (range Layer.spare)ᶜ p.2) :
    ∀ᶠ μ in scaledLengthModels X, ((((inside M a θ μ.π).box Φ).cut E').len G (t, T)).toReal / μ.ν ≤ (Formal.blur x Φ' M a θ T E).len M G t := by
  filter_upwards [h, g.len fin r 0 t] with μ ⟨_, h⟩ e
  rw [Formal.blur, e, sub_zero]
  exact div_le_div_of_nonneg_right (ENNReal.toReal_mono (gauge_ne_top fin _ _)
    ((len_cut_anti _ le _).trans (h.len (E := E) l fun p m => sub p (le m)))) μ.pos.le

theorem Grades.blurs (h : Grades c) : ∃ A : ℕ, 1 ≤ A ∧ ∀ ε > (0 : ℝ), ∃ k₀ : ℚ, ∀ k₁ ≥ (0 : ℚ), ∃ e > (0 : ℝ), ∃ w > (0 : ℚ), ∀ β ∈ 𝓝 (1 : c.𝔾), ∀ᶠ κ : c.Cell in c.small, ∀ᶠ b : ℚ in atTop,
    ∀ v ≥ 2 * κ.C, A * v ≤ b / 2 → ∀ 𝓓 : Finset ℚ, 𝓓.Nonempty → (∀ t ∈ 𝓓, t ∈ Icc (k₀ * b) (k₁ * b)) → ∀ S > (0 : ℝ), ∀ T ∈ Icc (5 * b) (6 * b), ∀ᶠ φ : c.Direct in c.directs,
    φ.𝓢.all.Countable → φ.ν * (φ.τ : ℝ) ^ (2 * frank n - 2) < 1 → ∀ m k, ∀ᶠ η in 𝓝 0, ∀ a ∈ Icc 0 v, ∀ {Λ : Type} [Ring Λ] {G} {M : Presentation c.R Λ (k + 1)},
    IsSlow c G (b / 2) m η M → IsCapped c G M a (A * v) (w * b) ((k₁ + 7) * b) e S → ∀ᶠ l in atTop, ∀ᶠ F in atTop,
    ∀ᶠ 𝓢 in c.square.graded.large, ∀ Φ, IsDirect c.Q c.mem false φ.ν φ.τ 𝓢 Φ →
      IsBlur c G M β 𝓓 a b (κ.ρ * φ.ν / c.square.vol) ε S (firstBlur c Φ M a T fun i => finiteEquations (eqns φ (κ.𝓒.coset l i)) F) ∧
        ∀ᶠ μ in scaledLengthModels c.M.X, ∃ κ, Sees (onX c) φ.𝓢 φ.Φ Φ M a (c.Θ a) T φ.τ (φ.ν * φ.τ ^ (2 * frank n - 2)) μ κ := by
  obtain ⟨A, one, h⟩ := h.sum
  refine ⟨A, one, fun ε pε => (h ε pε).imp fun k₀ ⟨big, h⟩ k₁ pk => (h k₁ pk).imp fun e => .imp_right fun h => ?_⟩
  obtain ⟨x, ⟨px, lx⟩, w, pw, down⟩ := lower c k₁ pε
  refine ⟨min w 2⁻¹, by positivity, fun β near => ?_⟩
  filter_upwards [h β near, down] with κ h down
  filter_upwards [h, down] with b h down v large narrow 𝓓 ne range S pS T mT
  have pv : 0 ≤ v := by linarith only [large, κ.C_pos]
  have lv := (le_mul_of_one_le_left pv (mod_cast one)).trans narrow
  have pb : 0 ≤ b := by linarith only [pv, lv]
  filter_upwards [𝓓.eventually_all.2 fun t m => down t ⟨(le_mul_of_one_le_left pb big).trans (range t m).1, (range t m).2⟩ T mT, Setup.directs_top (3 * k₁ * b), Setup.directs_top (7 * b),
    Setup.directs_ring (eventually_countable_forall.2 fun l => eventually_all.2 fun i => directs_spanning (κ.𝓒.coset l i))] with φ down top top' spans count small m k
  have pr := div_pos (mul_pos κ.ρ_pos φ.is.comes.pos) c.square.vol_pos
  replace h := h 𝓓 ne range φ.ν φ.is.comes.pos _ top S pS m k T mT
  filter_upwards [h 0 ⟨le_rfl, pv.trans lv⟩, h v ⟨pv, lv⟩] with η mixed up a ma Λ _ G M slow cap
  have low : min w 2⁻¹ * b ≤ b / 2 := by grw [min_le_right]; linarith only
  filter_upwards [mixed ma narrow slow low cap, up ma narrow slow low cap, 𝓓.eventually_all.2 fun t m => down t m count slow.fin (slow.fitting ma.1 le_rfl) pS
    fun s m => cap.len s ⟨(mul_le_mul_of_nonneg_right inf_le_left pb).trans m.1, m.2⟩] with l mixed up down
  filter_upwards [mixed, up, eventually_glued (ν := φ.ν) (τ := φ.τ) (T := T) κ (fun i => spans l i φ rfl) slow.fin ma.1 large (by linarith only [mT.1, lv, pb])
    (by linarith only [mT.2, top', pb]) 𝓓 (mul_pos pr (mul_pos pε pS))] with F mixed up glued
  have pτ : 0 ≤ φ.τ := by linarith only [top', pb]
  filter_upwards [mixed, up, glued, eventually_hasRows M ma.1, Graded.eventually_subset (Graded.le_iff.1 φ.is.le) count,
    eventually_sees (T := T) φ.is count pτ small M ma.1 (by linarith only [mT.2, ma.2, lv, top', pb])] with 𝓢 mixed up glued has le sees Φ is
  replace mixed := (mixed Φ is).1; replace up := (up Φ is).2; obtain ⟨fits, len, rank⟩ := glued Φ is
  simp only [sub_zero] at mixed
  refine ⟨⟨fits, ⟨T + x * b, by constructor <;> nlinarith only [mT.1, mT.2, px, lx, pb], fun t m => ?_⟩,
    2 * ((T - v) / 5) + a + v, by constructor <;> linarith only [mT.1, mT.2, ma.1, ma.2, lv], fun u le σ bracket j μ bound => ?_⟩, sees Φ is⟩
  · obtain ⟨μ, down, e⟩ := ((down t m).and (eventually_all.2 fun i => eventually_len (t := t) (E' := eqns φ (κ.𝓒.coset l i)) (sees Φ is) slow.fin (has.seed is T)
      (has.rows is T (finite_subfamily (eqns φ (κ.𝓒.coset l i)) F) fun p m => ⟨le m.1.1.1.2, m.2⟩) (fun _ m => m.1.1) (by nlinarith only [(range t m).2, top, pk, pb])
        fun p m => ⟨m.1.2, m.1.1.1⟩)).exists
    replace down := down.trans (le_trans (Finset.sum_le_sum fun i _ => e i) (len t m))
    rw [← add_assoc]; linear_combination down + mixed t m
  have := 𝓓.sum_le_card_nsmul _ _ fun t m => add_le_add (mixed t m) (le_refl (κ.ρ * φ.ν / c.square.vol * (ε * S)))
  rw [nsmul_eq_mul] at this
  linear_combination rank u (by linarith only [le, lv, pb]) σ bracket j + up u le σ bracket j μ bound + 2 * this

end FormsAsCovers.Summit.Robustness
