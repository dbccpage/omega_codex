import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.CommonDegree

noncomputable section

namespace FormsAsCovers.Summit.Robustness

open GaussianFoundations GaussianFoundations.Laurent Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open FormsAsCovers.Blur.ModuleRanks.Layer (lin lin_apply lin_left lin_right unshared HasConsts moveConsts)
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Gauge consts move moveHom)
open Grand.Variety (ev od)
open scoped ENNReal NNReal
open GaussianFoundations.Galois Grand

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Setup L n} {ν : ℝ} {τ : ℚ} {𝓢 : Graded (ℚ × ℚ) c.square.R}
  {Φ Φ' : ℚ × ℚ → ℚ × ℚ → c.square.R → c.R}
  {Λ : Type} [Ring Λ] {k : ℕ} {a b T : ℚ} {G : Gauge Λ} {𝓓 : Finset ℚ}

set_option maxHeartbeats 600000

theorem IsSlim.flow {K : Type} [OpField K] {d : ℕ} [NeZero d] {X : Polarised K Unit d} {σ σ' : Symmetry X.geometry.toSpace d} (f : Flows σ) (e : σ'.c = σ.c⁻¹) (inv : σ'.hom = σ.inv)
    {M : Presentation X.Lim Λ k} {μ m B I P} (h : IsSlim (σ.pull M) G (f.comapScaledLengthModel μ) T (τ * σ.c) m B I P) : IsSlim M G μ (T / σ.c) τ m B (I.flow σ) (P.flow σ) := by
  have pos := σ.pos
  obtain ⟨C, core, le⟩ := h.core
  refine ⟨?_, fun A stable t l => ?_, Row.flow σ '' C, ⟨by simp [core.e], forall_mem_image.2 core.src, image_mono core.le, image_union (Row.flow σ) P.gen C ▸ forall_mem_image.2 fun x m =>
    (core.const x m).imp (by simp +contextual) fun k o i => σ.const.2 (k o i)⟩, fun A stable t l => by
      change (Formal.flow σ ⟨P.e, P.gen, C⟩).rest M G A μ.π t ≤ _
      simpa only [← rest_flow, mul_div_cancel_right₀ _ pos.ne'] using le A (fun _ => stable _) _ (mul_le_mul_of_nonneg_right l pos.le)⟩
  · have := σ'.thick h.thick μ.is.le (image_subset_iff.2 fun p m => show σ.hom (σ'.hom p.2) ∈ μ.𝓡.sec (p.1 / σ'.c * σ.c⁻¹) by
      rwa [inv, σ.right, e, div_mul_cancel₀ _ (by positivity)])
    simp only [Symmetry.turn, e, inv, div_inv_eq_mul] at this
    rw [mdl_flow_eq_along]
    exact this.weaken (by simp) (by rw [mul_comm, ← Real.toNNReal_mul (by positivity)]; exact (congrArg _ (by field_simp)).le)
  simpa only [← rest_flow, mul_div_cancel_right₀ _ pos.ne'] using h.rest A (fun _ => stable _) _ (mul_le_mul_of_nonneg_right l pos.le)

theorem cut_flow {R : Type} [Sections R] {Y : Space R} {d} (σ : Symmetry Y d) (P : Formal R k) (θ) : (P.cut (a * σ.c) θ).flow σ = (P.flow σ).cut a (σ.hom θ) := by
  simp only [Formal.flow, Formal.cut, image_union, image_image, Row.flow, map_mul, add_div, mul_div_cancel_right₀ _ σ.pos.ne']

theorem move_flow {R : Type} [Sections R] {Y : Space R} {d} (σ : Symmetry Y d) (P : Formal R k) {φ} (h : ∀ x, σ.hom (φ x) = φ (σ.hom x)) :
    ((P.along φ).twist a).flow σ = ((P.flow σ).along φ).twist (a / σ.c) := by
  simp only [Formal.flow, Formal.twist, image_image, Row.flow, Row.along, h, add_div]

theorem fits_cut {R : Type} [Sections R] {P : Formal R k} {w θ} (p : P.Fits (sections R) w) (pos : 0 ≤ a) (m : θ ∈ (sections R).sec a) : (P.cut a θ).Fits (sections R) w :=
  p.change le_rfl (rows_union.2 ⟨p.rel, p.gen.image (fun _ => add_nonneg pos) fun _ h ω i => Graded.mul_mem _ m (h ω i)⟩)

theorem letters_flow {R : Type} [Sections R] {Y : Space R} {d} (σ : Symmetry Y d) {F} (sub : F ⊆ (sections R).letters) :
    (fun l => ⟨l.src / σ.c, l.tgt / σ.c, σ.hom l.val⟩) '' F ⊆ (sections R).letters := image_subset_iff.2 fun l m =>
  show _ ∈ (sections R).sec (l.tgt / σ.c - l.src / σ.c) from sub_div l.tgt l.src σ.c ▸ σ.mem_rat.2 (sub m)

abbrev Joint.pull {R : Type} [Sections R] {Y : Space R} {d} (J : Joint R Λ k) (σ : Symmetry Y d) : Joint R Λ k :=
  ⟨J.W, J.const.comp σ.onConsts.toRingHom, (σ.c * J.deg ·), fun j r i => σ.inv (J.q j r i), fun j => (σ.pull (J.side j)).mem, J.rel⟩

section

variable {K : Type} [OpField K] {d : ℕ} [NeZero d] {X : Polarised K Unit d} {σ : Symmetry X.geometry.toSpace d} (f : Flows σ)
include f

theorem Flows.links {J : Joint X.Lim Λ k} {F F' δ} (h : J.Links G F' (ν * σ.c ^ d) (δ / σ.c ^ d)) (sub : ∀ p ∈ F, ⟨Letter.src p / σ.c, p.tgt / σ.c, σ.hom p.val⟩ ∈ F') :
    (J.pull σ).Links G F ν δ := by
  obtain ⟨μ, n, r, z, scale, rows, off, h⟩ := h
  have pos := σ.pos
  have e : μ.ν * (σ.c⁻¹ : ℚ) ^ d * δ = μ.ν * (δ / σ.c ^ d) := by rw [Rat.cast_inv, inv_pow]; ring
  refine ⟨f.comapScaledLengthModel μ, n, (r <| · / σ.c), fun t i => σ.onConsts.symm (z (t / σ.c) i), by dsimp only; rw [← mul_assoc, scale, Rat.cast_inv, inv_pow]; field_simp,
    fun j r i => show σ.hom (σ.inv _) ∈ μ.𝓡.sec (σ.c * J.deg r * σ.c⁻¹) by rw [σ.right, mul_comm _ σ.c⁻¹, inv_mul_cancel_left₀ pos.ne']; exact rows j r i,
    fun t i => ⟨σ.inv.lies_iff.2 (off _ i).1, by dsimp only [Symmetry.model]; rw [← map_mul, map_one, (off _ i).2]⟩, fun p m => ?_⟩
  obtain ⟨mem, l, l', x, y, z⟩ := h _ (sub p m)
  refine ⟨show σ.hom p.val ∈ μ.𝓡.sec ((p.tgt - p.src) / σ.c) by rwa [sub_div], (le_div_iff₀ (inv_pos.2 pos)).2 l, (le_div_iff₀ (inv_pos.2 pos)).2 l', ?_⟩
  have const (x) : (J.pull σ).const (σ.onConsts.symm x) = J.const x := congrArg J.const (σ.onConsts.apply_symm_apply x)
  rw [e, show coeffs ((J.pull σ).side true) = _ from coeffs_pull σ (J.side true)]
  dsimp only at const
  constructor <;> simp only [Layer.rel, Layer.lin, Symmetry.model, const, Variety.map_ev, Variety.map_oddEmbedding, σ.right, sub_div, mul_div_cancel_left₀ _ pos.ne', map_one] at x y z ⊢ <;> assumption

theorem Flows.taut {M : Presentation X.Lim Λ k} {w ρ} (fin : G (⊤ : Submodule Λ M.W) ⊥ ≠ ∞) (h : IsTaut M G 𝓓 w ρ) :
    IsTaut (σ.pull M) G (𝓓.image (· * σ.c)) (w * σ.c) fun P => σ.c ^ d * ρ (P.flow σ) := fun P P' g p p' => by
  have pos : (0 : ℝ) < σ.c ^ d := pow_pos (Rat.cast_pos.2 σ.pos) d
  obtain ⟨g', e⟩ := g.flow σ
  have q : g.coker.Fits (sections _) (w * σ.c) := p'.change le_rfl (rows_union.2 ⟨p'.rel, p'.gen.mono g.gen⟩)
  rw [f.mass fin p, f.mass fin p', f.mass fin q, ← e, ← mul_sub, abs_mul, abs_of_pos pos]; linear_combination σ.c ^ d * h g' (p.flow σ) (p'.flow σ)

end

structure IsFlow (σ : Symmetry c.Y (2 * frank n - 2)) : Prop where
  flows : Flows σ
  back : ∃ σ' : Symmetry c.Y (2 * frank n - 2), σ'.c = σ.c⁻¹ ∧ σ'.hom = σ.inv
  theta (t : ℚ) : σ.hom (c.Θ (t * σ.c : ℚ)) = c.Θ t
  act (g x) : σ.hom (c.act g x) = c.act g (σ.hom x)
  fam : (range c.Q.pair.fam).MapsTo σ.inv (range c.Q.pair.fam)

variable (c) in
theorem exists_isFlow {s : ℚ} (pos : 0 < s) : ∃ σ, IsFlow (c := c) σ ∧ σ.c = s := ⟨c.flow ⟨s, pos⟩, ⟨⟨_, _, (c.M.root_above ⟨_, inv_pos.2 pos⟩).2, rfl⟩,
  ⟨c.flow ⟨_, inv_pos.2 pos⟩, rfl, rfl⟩, Setup.hom_Θ _, Setup.flow_act _, Setup.mapsTo_fam (c.M.root_emb _)⟩, rfl⟩

variable {M : Presentation c.R Λ k}

namespace IsFlow

variable {σ : Symmetry c.Y (2 * frank n - 2)} (f : IsFlow σ)
include f

theorem interior_eq : (interior c (σ.pull M) (a * σ.c)).flow σ = interior c M a := (image_flow ..).trans (congrArg _ (f.theta a))

theorem slow {w m η} (h : IsSlow c G w m (min η (η / σ.c)) M) : IsSlow c G (σ.c * w) m η (σ.pull M) :=
  ⟨h.1, fun r => ⟨mul_nonneg σ.pos.le (h.2 r).1, mul_le_mul_of_nonneg_left (h.2 r).2 σ.pos.le⟩,
    h.3.pull σ f.fam (fun t => by rw [← f.theta, σ.left, Rat.cast_mul, mul_comm (t : ℝ)]) inf_le_left ((le_div_iff₀' (Rat.cast_pos.2 σ.pos)).1 inf_le_right)⟩

variable {w : ℚ} {m : ℝ≥0} {η : ℝ} (s : IsSlow c G w m η (σ.pull M)) (pa : 0 ≤ a)
include s pa

theorem len (t) : (interior c (σ.pull M) (a * σ.c)).len (σ.pull M) G t = σ.c ^ (2 * frank n - 2) * (interior c M a).len M G (t / σ.c) := by
  rw [f.flows.len (M := M) s.fin (s.fitting (mul_nonneg pa σ.pos.le) (zero_mul σ.c).ge), f.interior_eq]

theorem capped {K lo hi e} (h : IsCapped c G M a K (lo / σ.c) (hi / σ.c) e 1) (pK : 0 ≤ K) : IsCapped c G (σ.pull M) (a * σ.c) (K * σ.c) lo hi e (σ.c ^ (2 * frank n - 2)) := by
  have pos := σ.pos
  have mem {t} (m : t ∈ Icc lo hi) : t / σ.c ∈ Icc (lo / σ.c) (hi / σ.c) := ⟨by grw [m.1], by grw [m.2]⟩
  refine ⟨fun t m => by grw [f.len s pa, h.1 _ (mem m), mul_one], fun t m => ?_⟩
  rw [f.flows.len (M := M) s.fin (fits_cut (s.fitting (mul_nonneg pa pos.le) (zero_mul σ.c).ge) (mul_nonneg pK pos.le) (c.Θ_mem (mul_nonneg pK pos.le))), cut_flow, f.interior_eq, f.theta]
  grw [h.2 _ (mem m), mul_one, mul_comm e]

theorem blur {β r ε P} (h : IsBlur c G (σ.pull M) β (𝓓.image (· * σ.c)) (a * σ.c) (b * σ.c) r ε (σ.c ^ (2 * frank n - 2)) P) : IsBlur c G M β 𝓓 a b r ε 1 (P.flow σ) := by
  have pos := σ.pos
  have pS : (0 : ℝ) < σ.c ^ (2 * frank n - 2) := by positivity
  have mem {e} (m : e ∈ Icc 0 (7 * (b * σ.c))) : e / σ.c ∈ Icc 0 (7 * b) := ⟨div_nonneg m.1 pos.le, (div_le_iff₀ pos).2 (m.2.trans (mul_assoc ..).ge)⟩
  obtain ⟨fits, ⟨x, mx, len⟩, y, my, below⟩ := h
  have p := fits _ (zero_mul σ.c).ge
  refine ⟨fun u p => (fits _ (mul_nonneg p pos.le)).flow σ, ⟨_, mem mx, fun t m => le_of_mul_le_mul_left ?_ pS⟩, _, mem my, fun u le ρ bracket j μ bound => le_of_mul_le_mul_left ?_ pS⟩
  · have := len _ (Finset.mem_image_of_mem _ m)
    rw [f.len s pa, f.flows.len (M := M) s.fin p, add_div, mul_div_cancel_right₀ _ pos.ne'] at this
    linear_combination this
  have := below (u * σ.c) (by grw [le, mul_assoc]) _ (f.flows.bracket (M := M) s.fin bracket) j (σ.c ^ (2 * frank n - 2) * μ) fun g m => by
    rw [rank, f.flows.mass (M := M) (w := y / σ.c) s.fin (((s.fitting (mul_nonneg pa pos.le) (by simp [pos.ne'])).along (c.act_mem g).2).twist my.1), move_flow σ _ (f.act g),
      f.interior_eq, ← mul_add]
    exact mul_le_mul_of_nonneg_left (bound g m) pS.le
  rw [rank, f.flows.mass (M := M) s.fin p, Finset.card_image_of_injective _ (mul_left_injective₀ pos.ne')] at this
  rw [rank]; linear_combination this

end IsFlow

theorem len_translate {P : Formal c.R k} {w} (fin : G (⊤ : Submodule Λ M.W) ⊥ ≠ ∞) (p : P.Fits (sections _) w) (g t) : (P.along (c.act g)).len M G t = P.len M G t :=
  len_act (c.act g) (c.act_mem g).2 (fun μ => by
    have e (s : c.R) : (fun _ : ℕ => g) • s = c.act g s := termwise_const ..
    simpa only [e] using μ.is.smul (𝓡' := μ.𝓡.comap (.id _) (c.act g).toRingHom) (fun _ : ℕ => g) fun a s m => (e s).symm ▸ m) (fun _ => (c.translation g).const.2) fin p t

theorem IsBlur.test {β r ζ P w m η K x u ε σ} (h : IsBlur c G M β 𝓓 a b r ζ 1 P) (s : IsSlow c G w m η M) (pa : 0 ≤ a) (inner : IsInner c M G K w τ x (interior c M a))
    (range : ∀ t ∈ 𝓓, w + 7 * b ≤ t ∧ t + 7 * b ≤ τ) (flat : |K| * (7 * b) + w ≤ ζ) (mζ : ζ ∈ Icc 0 1) (tiny : (21 * 𝓓.card + ε) * ζ ≤ ε) (pr : 0 ≤ r) (le : 7 * b ≤ u)
    (bracket : IsBracket M G 𝓓 u σ) (calm : HasSmallDefect c σ β u ε (interior c M a)) (i) : σ i P ≤ r * (σ i (interior c M a) + 2 * ε) := by
  obtain ⟨-, ⟨x, mx, len⟩, y, my, below⟩ := h
  have pb := mx.1.trans mx.2
  have p := s.fitting pa (pb.trans le)
  generalize interior c M a = I at *
  have mem {t} (m : t ∈ 𝓓) {z} (k : z ∈ Icc 0 (7 * b)) : t ∈ Icc w τ ∧ t + z ∈ Icc w τ ∧ t - z ∈ Icc w τ := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith only [(range t m).1, (range t m).2, k.1, k.2]
  have near {t t'} (m : t ∈ Icc w τ) (m' : t' ∈ Icc w τ) (l : |t - t'| ≤ 7 * b) : I.len M G t ≤ I.len M G t' + ζ := by
    have := mul_le_mul (le_abs_self K) (show |(t - t' : ℝ)| ≤ 7 * b from mod_cast l) (abs_nonneg _) (abs_nonneg _)
    linarith only [(inner.even t m).2 t' m', this, flat]
  replace below := below u le σ bracket i (I.mass M G 𝓓 + 𝓓.card * ζ + (σ i I + ε)) fun g m => add_le_add ((Finset.sum_le_sum fun t m =>
    ((len_twist ..).trans (len_translate s.fin p g _)).trans_le (near (mem m my).2.2 (mem m my).1 (by simpa [abs_of_nonneg my.1] using my.2))).trans_eq
      (by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul])) (calm.move i g m y ⟨my.1, my.2.trans le⟩)
  replace len : ∑ t ∈ 𝓓, r * (I.len M G t - 6 * ζ) ≤ P.mass M G 𝓓 := Finset.sum_le_sum fun t m => by
    linear_combination len t m + r * near (mem m mx).1 (mem m mx).2.1 (by simpa [abs_of_nonneg mx.1] using mx.2)
  have one : I.mass M G 𝓓 ≤ 𝓓.card := (𝓓.sum_le_card_nsmul _ _ fun t m => (inner.even t (mem m mx).1).1).trans_eq (nsmul_one _)
  have top := bracket.rank_le s.fin p i
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at len
  simp only [rank, Formal.mass] at below top one len
  have pζ := mζ.1
  linear_combination below + len + r * tiny + r * ζ * top + 2 * r * ζ * one + r * ζ * 𝓓.card * mζ.2

theorem Grades.thickens (h : Grades c) (thick : c.IsThick) : InteriorSmoothing c := by
  obtain ⟨A, big, h⟩ := h.scaled thick
  refine ⟨A, 2, fun 𝓓 τ u ε β K ne range pu pε near => ?_⟩
  have pτ : 0 < τ := ne.elim fun t m => (range t m).1.trans (range t m).2
  obtain ⟨ζ, pζ, one, tiny⟩ : ∃ ζ > (0 : ℝ), ζ ≤ 1 ∧ (21 * 𝓓.card + ε) * ζ ≤ ε :=
    ((eventually_le_nhds one_pos).and (((continuous_const_mul _).tendsto 0).eventually_le_const (by simpa))).exists_gt
  obtain ⟨k₀, h⟩ := h ζ pζ
  obtain ⟨b, pb, room, narrow, flat⟩ : ∃ b > (0 : ℚ), (∀ t ∈ 𝓓, k₀ * b ≤ t ∧ 8 * b ≤ t ∧ t + 7 * b ≤ τ) ∧ 7 * b ≤ u ∧ |K| * (7 * b) + b ≤ ζ := Eventually.exists_gt <| by
    clear h
    have := Rat.continuous_coe_real
    refine .and (𝓓.eventually_all.2 fun t m => have ⟨_, _⟩ := range t m; .and ?_ (.and ?_ ?_)) (.and ?_ ?_) <;> exact (Continuous.tendsto (by fun_prop) _).eventually_le_const (by simpa)
  have top : 7 * b ≤ τ := ne.elim fun t m => by linarith only [(range t m).1, (room t m).2.2]
  obtain ⟨e, pe, w₀, pw₀, h⟩ := h (τ / b - 7) (sub_nonneg.2 ((le_div_iff₀ pb).2 top))
  obtain ⟨C, m, pm, h⟩ := h β near
  obtain ⟨w, pw, w₁, w₂, w₃⟩ : ∃ w > (0 : ℚ), w ≤ b / 2 ∧ w ≤ w₀ * b ∧ w ≤ e :=
    ((eventually_le_nhds (half_pos pb)).and ((eventually_le_nhds (mul_pos pw₀ pb)).and ((Rat.continuous_coe_real.tendsto 0).eventually_le_const (by simpa)))).exists_gt
  refine ⟨w, pw, ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (((continuous_const_mul (A : ℚ)).tendsto 0).eventually_le_const (u := b / 2) (by simpa))] with v (pv : 0 < v) (lv : A * v ≤ b / 2)
  obtain ⟨s, ps, large, h⟩ := ((eventually_gt_atTop 0).and (((tendsto_id.const_mul_atTop pv).eventually_ge_atTop C).and ((tendsto_id.const_mul_atTop pb).eventually h))).exists
  obtain ⟨σ, f, rfl⟩ := exists_isFlow c ps
  dsimp only [id] at large h
  have full : (τ / b - 7 + 7) * (b * σ.c) = τ * σ.c := by rw [sub_add_cancel, ← mul_assoc, div_mul_cancel₀ _ pb.ne']
  replace h := h _ large (by linear_combination σ.c * lv) (𝓓.image (· * σ.c)) (ne.image _) (Finset.forall_mem_image.2 fun t m =>
    ⟨by linear_combination σ.c * (room t m).1, by linear_combination σ.c * (room t m).2.2 - full⟩) (σ.c ^ (2 * frank n - 2)) (by positivity) (τ * σ.c)
    (Finset.forall_mem_image.2 fun t m => ⟨mul_pos (range t m).1 ps, by grw [(range t m).2]⟩)
  refine ⟨(m * max (σ.c ^ (2 * frank n - 2) / c.M.X.tower.v) ((τ * σ.c : ℚ) ^ (2 * frank n - 2))).toNNReal, {0}, by simpa using pu.le, fun δ pδ => ?_⟩
  have some := ne.card_pos
  obtain ⟨F, sub, fin, low, 𝓤, window, ν, pν, r, pr, h⟩ := h (δ * σ.c ^ (2 * frank n - 2) / (72 * 𝓓.card)) (by positivity)
  replace top : 7 * b ≤ τ - v := ne.elim fun t m => by linarith only [(room t m).2.1, (room t m).2.2, (le_mul_of_one_le_left pv.le (mod_cast big)).trans lv, pb]
  have down {t} (l : t ≤ 7 * (b * σ.c)) : t / σ.c ≤ τ - v := (div_le_iff₀ ps).2 (by linear_combination l + σ.c * top)
  have less := sub_le_self τ pv.le
  refine ⟨(fun l => ⟨l.src / σ.c, l.tgt / σ.c, σ.hom l.val⟩) '' F, letters_flow σ sub, fin.image _,
    forall_mem_image.2 fun l m => ⟨⟨div_pos (low l m).1.1 ps, (down (low l m).1.2).trans less⟩, div_pos (low l m).2.1 ps, down (low l m).2.2⟩, 𝓤.image (· / σ.c),
    Finset.forall_mem_image.2 fun T m => ⟨(le_div_iff₀ ps).2 (by nlinarith only [(window m).1, w₁, pb, ps]), (down (by nlinarith only [(window m).2, pb, ps])).trans less⟩,
    r * (δ * σ.c ^ (2 * frank n - 2) / (72 * 𝓓.card)) / σ.c ^ (2 * frank n - 2), by positivity, ν * σ.c ^ (2 * frank n - 2), by positivity, r, pr, fun m₀ k => ?_⟩
  obtain ⟨η, pη, h⟩ := h m₀ k
  refine ⟨min η (η / σ.c), by positivity, fun a ma Λ _ G J good => ?_⟩
  have slow (j) := f.slow (good j).1
  obtain ⟨T, mT, P, blur, link, h⟩ := h (a * σ.c) ⟨mul_nonneg ma.1 ps.le, by grw [ma.2]⟩ G (J.pull σ) (fun j => (slow j).mono (by linear_combination σ.c * w₁) le_rfl) fun j => by
    rw [← mul_assoc (A : ℚ), full, ← mul_assoc w₀]
    refine f.capped (slow j) ma.1 ?_ (by positivity)
    simp only [mul_div_cancel_right₀ _ ps.ne']
    exact ⟨fun t m => ((good j).2.even t ⟨w₂.trans m.1, m.2⟩).1, fun t m => ((good j).2.edge t ⟨w₂.trans m.1, m.2⟩).trans (w₃.trans (mul_one e).ge)⟩
  replace blur (j) := f.blur (slow j) ma.1 (blur j)
  refine ⟨_, Finset.mem_image_of_mem _ mT, fun j => (P j).flow σ, fun j => ⟨(blur j).fits u pu.le, fun _ => (blur j).test (good j).1 ma.1 (good j).2
    (fun t m => ⟨by linarith only [(room t m).2.1, w₁, pb], (room t m).2.2⟩) (by grw [w₁, half_le_self pb.le, flat]) ⟨pζ.le, one⟩ tiny pr.le narrow⟩,
    fun links ρ taut => ?_, (f.flows.tendsto.eventually h).mono fun μ h j => ?_⟩
  · have pS : (0 : ℝ) < σ.c ^ (2 * frank n - 2) := by positivity
    rw [Rat.cast_mul, Rat.cast_pow] at links
    have := link (f.flows.links (J := J) links <| by
      rintro p (m | ⟨p, m, rfl⟩); exact .inl ⟨p, m, rfl⟩
      dsimp only; rw [f.theta, add_div, mul_div_cancel_right₀ _ ps.ne']; exact .inr ⟨_, ⟨p, m, rfl⟩, rfl⟩) (u * σ.c) (mul_pos pu ps).le
      (fun P => σ.c ^ (2 * frank n - 2) * ρ (P.flow σ)) (f.flows.taut (M := J.side true) (good true).1.fin taut :)
    rw [← mul_sub, abs_mul, abs_of_pos pS, Finset.card_image_of_injective _ (mul_left_injective₀ ps.ne')] at this
    exact le_of_mul_le_mul_left (this.trans_eq (by field_simp; norm_num)) pS
  obtain ⟨σ', x, y⟩ := f.back
  have s := IsSlim.flow (M := J.side j) f.flows x y (h j)
  have := μ.pos
  rw [show Formal.flow σ (interior c ((J.pull σ).side j) (a * σ.c)) = _ from f.interior_eq (M := J.side j)] at s
  refine ⟨s.core.imp fun _ => .imp_right fun h A stable t l => (h A stable t l).trans (mul_le_mul' ((ENNReal.coe_le_coe.2 ?_).trans (ENNReal.coe_mul ..).le) le_rfl),
    s.thick.weaken le_rfl ?_, fun A stable t l => (s.rest A stable t l).trans (mul_le_mul' ((ENNReal.coe_le_coe.2 ?_).trans (ENNReal.coe_mul ..).le) le_rfl)⟩ <;>
    rw [← Real.toNNReal_mul (by positivity)] <;> simp only [mul_assoc, mul_div_assoc] <;> gcongr
  all_goals first | exact le_sup_left | exact le_sup_right

end FormsAsCovers.Summit.Robustness
