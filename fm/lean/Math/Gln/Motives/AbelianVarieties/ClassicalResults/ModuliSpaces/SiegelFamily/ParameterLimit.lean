import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open ShtukaTheory.Abelian Matrix Complex Filter Topology MvPolynomial
open AppellHumbert₂ (E Period lat Theta Principal)
open scoped Real

namespace ParameterAccumulation
variable {g n d : ℕ}

theorem same_trans {ι : Type} {P Q R : ι → ℂ} (h : Same P Q) (h' : Same Q R) : Same P R := by
  obtain ⟨h0, c, hc⟩ := h
  obtain ⟨-, c', hc'⟩ := h'
  exact ⟨h0, c * c', by rw [hc, hc', smul_smul]⟩

theorem same_symm {ι : Type} {P Q : ι → ℂ} (h : Same P Q) : Same Q P := by
  obtain ⟨h0, c, hc⟩ := h
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact h0 hc
  refine ⟨?_, c⁻¹, by rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩
  rintro rfl; simp at hc; exact h0 hc

theorem tendsto_two {α β γ : Type} [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ] (f : α → β → γ)
    {x : ℕ → α} {y : ℕ → β} {a : α} {b : β} (hf : ContinuousAt (fun p : α × β => f p.1 p.2) (a, b))
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) : Tendsto (fun k => f (x k) (y k)) atTop (𝓝 (f a b)) :=
  hf.tendsto.comp (hx.prodMk_nhds hy)

theorem continuous_entry (i j : Fin g) : Continuous fun p : sym g × (HomologyBasisIndex g → ℝ) => p.1.1 i j :=
  (continuous_apply_apply i j).comp (continuous_subtype_val.comp continuous_fst)

theorem continuous_pos : Continuous fun p : sym g × (HomologyBasisIndex g → ℝ) => pos p.1 p.2 := by
  refine continuous_pi fun i => ?_
  simp only [pos]
  exact (continuous_finsetSum _ fun j _ => (continuous_entry i j).mul (by fun_prop)).add (by fun_prop)

theorem tendsto_Pt (hS : StSeries) (hd : 0 < d) {μ : ℕ → Par g n d} {m : Par g n d} {a : ℕ → HomologyBasisIndex g → ℝ} {b : HomologyBasisIndex g → ℝ}
    (hm : m.1 ∈ siegel g) (hμ : Tendsto μ atTop (𝓝 m)) (ha : Tendsto a atTop (𝓝 b)) :
    Tendsto (fun k => Pt (μ k) (a k)) atTop (𝓝 (Pt m b)) := by
  have h1 : Tendsto (fun k => (μ k).1) atTop (𝓝 m.1) := (continuous_fst.tendsto _).comp hμ
  have h2 : Tendsto (fun k => (μ k).2.1) atTop (𝓝 m.2.1) := (continuous_snd.fst.tendsto _).comp hμ
  have h3 : Tendsto (fun k => (μ k).2.2) atTop (𝓝 m.2.2) := (continuous_snd.snd.tendsto _).comp hμ
  have h4 : Tendsto (fun k => pos (μ k).1 (a k)) atTop (𝓝 (pos m.1 b)) :=
    tendsto_two pos continuous_pos.continuousAt h1 ha
  refine tendsto_pi_nhds.2 fun i => ?_
  simp only [Pt, ProjectiveMapComplex]
  refine tendsto_finsetSum _ fun c _ => Tendsto.mul ?_ ?_
  · exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h3 i) c
  · have := (((hS g).2.2 d c hd).1 (m.1, pos m.1 b + m.2.1) hm).continuousAt
    exact tendsto_two (classicalThetaSeries d c) this h1 (h4.add h2)

theorem continuous_aeval' {m : ℕ} (f : MvPolynomial (Fin m) ℚ) : Continuous fun x : Fin m → ℂ => aeval x f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp only [aeval_C]; exact continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, aeval_X]; exact hp.mul (continuous_apply i)

theorem continuous_spec {m : ℕ} (G : MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin m) ℚ)) :
    Continuous fun p : (Fin m → ℂ) × (Fin (n + 1) → ℂ) => eval p.2 (spec p.1 G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp only [spec, map_C, eval_C]; exact (continuous_aeval' a).comp continuous_fst
  | add p q hp hq => simp only [spec, map_add]; exact hp.add hq
  | mul_X p i hp => simp only [spec, map_mul, map_X, eval_X]; exact hp.mul ((continuous_apply i).comp continuous_snd)

theorem eval_smul_homog {e : ℕ} {G : MvPolynomial (Fin (n + 1)) ℂ} (hG : G.IsHomogeneous e) (c : ℂ) (P : Fin (n + 1) → ℂ) :
    eval (c • P) G = c ^ e * eval P G := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have h : ∑ i ∈ s.support, s i = e := by
    have := hG (mem_support_iff.1 hs)
    rw [← this, Finsupp.weight_apply]
    simp [Finsupp.sum]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h]
  ring

theorem Pt_scale (m : Par g n d) (c : ℂ) (a : HomologyBasisIndex g → ℝ) : Pt (m.1, m.2.1, c • m.2.2) a = c • Pt m a := by
  funext i
  simp [Pt, ProjectiveMapComplex, Finset.mul_sum, mul_assoc]

theorem realises_scale {F : Frame g n d} {m : Par g n d} {T} (h : F.Realises m T) {c : ℂ} (hc : c ≠ 0) :
    F.Realises (m.1, m.2.1, c • m.2.2) T := by
  obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := h
  refine ⟨⟨h1, ?_⟩, h3, h4, fun a => ?_⟩
  · exact h2.units_smul fun _ => Units.mk0 c hc
  · rw [Pt_scale]
    exact same_trans ⟨smul_ne_zero hc (h5 a).1, c, rfl⟩ (h5 a)

theorem chg_zero (Ω : Period g) (T) : chg Ω T 0 = 0 := by simp [chg]

theorem exists_cube {F : Frame g n d} {m : Par g n d} {T} (h : F.Realises m T) (w : E g) :
    ∃ a : HomologyBasisIndex g → ℝ, ‖a‖ ≤ 1 ∧ Same (F.θ w) (Pt m a) := by
  obtain ⟨-, hT, -, h5⟩ := h
  obtain ⟨U, hU⟩ := hT.exists_right_inv
  set x : HomologyBasisIndex g → ℝ := intMat ℝ U *ᵥ F.Ω.symm w with hx
  have hTU : intMat ℝ T * intMat ℝ U = 1 := by
    have := congrArg (Int.castRingHom ℝ).mapMatrix hU
    rw [map_mul, map_one] at this
    exact this
  have hw : chg F.Ω T x = w := by
    rw [chg, hx, mulVec_mulVec, hTU, one_mulVec, LinearEquiv.apply_symm_apply]
  refine ⟨fun i => Int.fract (x i), ?_, same_trans ?_ (same_symm (h5 _))⟩
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  · have hsplit : w = chg F.Ω T (fun i => Int.fract (x i)) + lat F.Ω (T *ᵥ fun i => ⌊x i⌋) := by
      rw [← hw, chg, chg, lat, ← map_add]
      congr 1
      funext i
      simp only [mulVec, dotProduct, intMat, Matrix.map_apply, Pi.add_apply, Int.cast_sum, Int.cast_mul,
        ← Finset.sum_add_distrib, ← mul_add, Int.fract_add_floor]
    refine ⟨F.ne w, F.χ (T *ᵥ fun i => ⌊x i⌋) * AppellHumbert₂.fac ((d : ℂ) • 1) (lat F.Ω (T *ᵥ fun i => ⌊x i⌋))
      (chg F.Ω T (fun i => Int.fract (x i))), ?_⟩
    funext i
    have := (F.theta i).shift (T *ᵥ fun i => ⌊x i⌋) (chg F.Ω T (fun i => Int.fract (x i)))
    rw [← hsplit] at this
    exact this

theorem tendsto_floor {q : ℕ} (hq : 1 < q) (x : ℝ) :
    Tendsto (fun j : ℕ => (⌊x * ((q ^ j : ℕ) : ℝ)⌋ : ℝ) / ((q ^ j : ℕ) : ℝ)) atTop (𝓝 x) := by
  have h0 : Tendsto (fun j : ℕ => ((q ^ j : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt hq))
  have h1 : Tendsto (fun j : ℕ => x - ((q ^ j : ℕ) : ℝ)⁻¹) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).sub h0
  have hp (j : ℕ) : (0 : ℝ) < ((q ^ j : ℕ) : ℝ) := by
    have : 0 < q ^ j := pow_pos (by omega) j
    exact_mod_cast this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun j => ?_) (fun j => ?_)
  · have := Int.sub_one_lt_floor (x * ((q ^ j : ℕ) : ℝ))
    show _ ≤ _ / _
    rw [le_div_iff₀ (hp j), sub_mul, inv_mul_cancel₀ (hp j).ne']
    exact this.le
  · show _ / _ ≤ _
    rw [div_le_iff₀ (hp j)]
    exact Int.floor_le _

theorem eq_zero_of_tors (F : Frame g n d) {q : ℕ} (hq : 1 < q) (l : Fin (n + 1) → ℂ)
    (h : ∀ j a, ∑ i, l i * F.tors (q ^ j) a i = 0) : ∀ i, l i = 0 := by
  refine Fintype.linearIndependent_iff.1 F.indep l ?_
  funext w
  obtain ⟨x, rfl⟩ := F.Ω.surjective w
  have hΩ : Continuous F.Ω := F.Ω.toLinearMap.continuous_of_finiteDimensional
  have hc : Continuous fun x : HomologyBasisIndex g → ℝ => ∑ i, l i * F.θ (F.Ω x) i :=
    continuous_finsetSum _ fun i _ => continuous_const.mul ((F.theta i).diff.continuous.comp hΩ)
  have ht : Tendsto (fun j : ℕ => fun i => (⌊x i * ((q ^ j : ℕ) : ℝ)⌋ : ℝ) / ((q ^ j : ℕ) : ℝ)) atTop (𝓝 x) :=
    tendsto_pi_nhds.2 fun i => tendsto_floor hq _
  have h2 := (hc.tendsto x).comp ht
  have h3 : ∑ i, l i * F.θ (F.Ω x) i = 0 :=
    tendsto_nhds_unique h2 (tendsto_const_nhds.congr fun j => (h j fun i => ⌊x i * ((q ^ j : ℕ) : ℝ)⌋).symm)
  simpa using h3

theorem smul_of_tendsto {ι : Type} {P : ℕ → ι → ℂ} {c : ℕ → ℂ} {Q R : ι → ℂ} (hR : R ≠ 0) (h1 : Tendsto P atTop (𝓝 R))
    (h2 : Tendsto (fun k => c k • P k) atTop (𝓝 Q)) : ∃ e : ℂ, Q = e • R := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hR
  have hi : R i ≠ 0 := hi
  have h3 := tendsto_pi_nhds.1 h1 i
  have h4 : Tendsto c atTop (𝓝 (Q i / R i)) := by
    refine ((tendsto_pi_nhds.1 h2 i).div h3 hi).congr' ?_
    filter_upwards [h3.eventually_ne hi] with k hk
    simp [hk]
  exact ⟨_, tendsto_nhds_unique h2 (h4.smul h1)⟩

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Family ℓ g}

theorem realises_limit (hS : StSeries) (hH : StHom) (hT : StTorsion) (M : Model X d) {z : ℕ → Pts X} {y : Pts X}
    (hz : Tendsto z atTop (𝓝 y)) {μ : ℕ → Par g X.n d} {m : Par g X.n d} (hμ : Tendsto μ atTop (𝓝 m))
    (hr : ∀ k, ∃ T, (M.fr (z k)).Realises (μ k) T) (hm : m.1 ∈ siegel g) (hne : ∀ a, Pt m a ≠ 0) :
    ∃ T, (M.fr y).Realises m T := by
  have hd : 0 < d := lt_of_lt_of_le two_pos M.two
  choose T hr using hr
  have hz1 : Tendsto (fun k => (z k).1) atTop (𝓝 y.1) := (continuous_subtype_val.tendsto _).comp hz
  have key (G) (a : HomologyBasisIndex g → ℝ) (h : ∀ k, eval (Pt (μ k) a) (spec (z k).1 G) = 0) : eval (Pt m a) (spec y.1 G) = 0 := by
    have := ((continuous_spec G).tendsto (y.1, Pt m a)).comp
      (hz1.prodMk_nhds (tendsto_Pt hS hd hm hμ (tendsto_const_nhds (x := a))))
    exact tendsto_nhds_unique this (tendsto_const_nhds.congr fun k => (h k).symm)
  refine hH g X.n d _ m hd ⟨hm, ?_⟩ (fun a => ?_) ?_
  · refine Fintype.linearIndependent_iff.2 fun l hl => ?_
    have hP (a) : ∑ i, l i * Pt m a i = 0 := by
      simp only [Pt, ProjectiveMapComplex, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun c _ => ?_
      have := congrFun hl c
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      simp only [← mul_assoc, ← Finset.sum_mul, this, zero_mul]
    refine eq_zero_of_tors (M.fr y) (Fact.out : ℓ.Prime).one_lt l fun j a => ?_
    obtain ⟨b, -, c, hc⟩ := hT ℓ g d X M z y j a hz
    have hcube (k) : ∃ x : HomologyBasisIndex g → ℝ, ‖x‖ ≤ 1 ∧ Same ((M.fr (z k)).tors (ℓ ^ j) (b k)) (Pt (μ k) x) :=
      exists_cube (hr k) _
    choose x hx hs using hcube
    choose c' hc' using fun k => (hs k).2
    obtain ⟨x', -, ψ, hψ, hx'⟩ := (isCompact_closedBall (0 : HomologyBasisIndex g → ℝ) 1).tendsto_subseq
      (x := x) fun k => by simpa using hx k
    have h1 := tendsto_Pt hS hd hm (hμ.comp hψ.tendsto_atTop) hx'
    obtain ⟨e, he⟩ := smul_of_tendsto (c := fun k => c (ψ k) * c' (ψ k)) (hne x') h1
      ((hc.comp hψ.tendsto_atTop).congr fun k => by simp only [Function.comp, hc', smul_smul])
    rw [he]
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ e, ← Finset.mul_sum, hP, mul_zero]
  · refine M.eqns.points y _ (hne a) fun j => key _ a fun k => ?_
    have hv : spec (z k).1 (M.eqns.eqs j) ∈ (M.fr (z k)).van M.eqns.D := by
      rw [M.eqns.span]; exact Submodule.subset_span ⟨j, rfl⟩
    obtain ⟨-, c, hc⟩ := (hr k).2.2.2 a
    have h0 := (mem_vanishingIdeal_iff.1 hv.2) _ ⟨chg (M.fr (z k)).Ω (T k) a, rfl⟩
    rw [hc, eval_smul_homog hv.1]
    exact mul_eq_zero_of_right _ h0
  · refine (M.eqns.origin y _ (hne 0)).1 fun j => key _ 0 fun k => ?_
    have := (hr k).2.2.2 0
    rw [chg_zero] at this
    exact (M.eqns.origin (z k) _ this.1).2 this j

def wt (d : ℕ) (τ : sym g) (a : HomologyBasisIndex g → ℝ) : ℝ :=
  Real.exp (-(π * d * ∑ i, ∑ j, a (.inl i) * (τ.1 i j).im * a (.inl j)))

theorem continuous_wt : Continuous fun p : sym g × (HomologyBasisIndex g → ℝ) => wt d p.1 p.2 := by
  simp only [wt]
  refine Real.continuous_exp.comp (continuous_const.mul ?_).neg
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (Continuous.mul (by fun_prop) (Complex.continuous_im.comp (continuous_entry i j))).mul (by fun_prop)

theorem exists_subseq (hS : StSeries) (hB : StBasis) (hP : StPeriod) (hR : StRealise) (hSh : StShort) (hM : StMahler)
    (hd : 0 < d) (F : ℕ → Frame g n d) (C : ℝ) (hC : ∀ k v w, (F k).nrm v ≤ C * (F k).nrm w) :
    ∃ (φ : ℕ → ℕ) (μ : ℕ → Par g n d) (m : Par g n d), StrictMono φ ∧ Tendsto μ atTop (𝓝 m) ∧
      (∀ k, ∃ T, (F (φ k)).Realises (μ k) T) ∧ m.1 ∈ siegel g ∧ ∀ a, Pt m a ≠ 0 := by
  obtain ⟨ε, hε, hs⟩ := hSh g n d C hd
  obtain ⟨φ, T, A, B, hφ, hA, hBs, hAB⟩ := hM g (fun k => (F k).Ω) ε hε (fun k => (F k).principal)
    fun k => hs (F k) (hC k)
  obtain ⟨⟨per, hper⟩, -⟩ := hP g
  choose ν b hν hb hu hn using fun k => hR g n d (F (φ k)) (T k) hd (hA k).1 ((hA k).2.2 ▸ (hA k).2.1)
  have hτ (k) : (ν k).1 = per (A k) := (hper _ (hA k).2.1).2.2.2 _ ((hA k).2.2 ▸ (hν k).2.2.1)
  have hτ' : Tendsto (fun k => (ν k).1) atTop (𝓝 (per B)) := by
    simp only [hτ]
    exact (hper B hBs).2.2.1.tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hAB, Eventually.of_forall fun k => (hA k).2.1⟩)
  have hγ (k) : (ν k).2.2 ≠ 0 := fun h => (hν k).1.2.ne_zero 0 (by rw [h]; rfl)
  set c : ℕ → ℂ := fun k => ((‖(ν k).2.2‖ : ℝ) : ℂ)⁻¹ with hcdef
  have hc0 (k) : c k ≠ 0 := inv_ne_zero (by exact_mod_cast norm_ne_zero_iff.2 (hγ k))
  have hc1 (k) : ‖c k • (ν k).2.2‖ = 1 := by
    rw [norm_smul, hcdef]
    simp [hγ k]
  obtain ⟨⟨b', γ⟩, ⟨-, hγ1⟩, ψ, hψ, hlim⟩ := ((isCompact_closedBall (0 : HomologyBasisIndex g → ℝ) 1).prod
    (isCompact_sphere (0 : Fin (n + 1) → (Fin g → Fin d) → ℂ) 1)).tendsto_subseq
    (x := fun k => (b k, c k • (ν k).2.2)) fun k => ⟨by simpa using hb k, by simpa using hc1 k⟩
  have h1 : Tendsto (fun k => (ν (ψ k)).1) atTop (𝓝 (per B)) := hτ'.comp hψ.tendsto_atTop
  have h2 : Tendsto (fun k => b (ψ k)) atTop (𝓝 b') := (continuous_fst.tendsto _).comp hlim
  have h3 : Tendsto (fun k => c (ψ k) • (ν (ψ k)).2.2) atTop (𝓝 γ) := (continuous_snd.tendsto _).comp hlim
  have h4 : Tendsto (fun k => (ν (ψ k)).2.1) atTop (𝓝 (pos (per B) b')) := by
    simp only [hu]
    exact tendsto_two pos continuous_pos.continuousAt h1 h2
  have hsie := (hper B hBs).1
  have hμ : Tendsto (fun k => (((ν (ψ k)).1, (ν (ψ k)).2.1, c (ψ k) • (ν (ψ k)).2.2) : Par g n d)) atTop
      (𝓝 (per B, pos (per B) b', γ)) := h1.prodMk_nhds (h4.prodMk_nhds h3)
  refine ⟨φ ∘ ψ, _, _, hφ.comp hψ, hμ, fun k => ⟨T (ψ k), realises_scale (hν (ψ k)) (hc0 _)⟩, hsie, fun a0 h0 => ?_⟩
  have hl (a : HomologyBasisIndex g → ℝ) : Tendsto (fun k => ‖c (ψ k)‖ * (F (φ (ψ k))).nrm (chg (F (φ (ψ k))).Ω (T (ψ k)) a)) atTop
      (𝓝 (‖Pt ((per B, pos (per B) b', γ) : Par g n d) a‖ * wt d (per B) (a + b'))) := by
    have e1 := (tendsto_Pt hS hd (m := (per B, pos (per B) b', γ)) hsie hμ (tendsto_const_nhds (x := a))).norm
    have e2 := tendsto_two (wt d) continuous_wt.continuousAt h1 ((tendsto_const_nhds (x := a)).add h2)
    refine (e1.mul e2).congr fun k => ?_
    rw [Pt_scale, norm_smul, hn, mul_assoc, wt]
  have hall (a : HomologyBasisIndex g → ℝ) : Pt ((per B, pos (per B) b', γ) : Par g n d) a = 0 := by
    have := le_of_tendsto_of_tendsto' (hl a) ((hl a0).const_mul C) fun k => by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hC _ _ _) (norm_nonneg _)
    rw [h0, norm_zero, zero_mul, mul_zero] at this
    have hw : 0 < wt d (per B) (a + b') := Real.exp_pos _
    exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_left this hw)
  have hγ0 : γ = 0 := by
    funext i c
    refine Fintype.linearIndependent_iff.1 (hB g d (per B) (pos (per B) b') hd hsie).1 (γ i) ?_ c
    funext w
    obtain ⟨a, rfl⟩ := (((hS g).2.2 d c hd).2 _ hsie).1.2 w
    simpa [Pt, ProjectiveMapComplex] using congrFun (hall a) i
  simp [hγ0] at hγ1

end ParameterAccumulation
open ParameterAccumulation

theorem limit : AppellHumbertInputs → StSeries → StBasis → StPeriod → StRealise → StHom → StTransport → StShort → StMahler → StTorsion →
    LocallyUniformMetricComparison → StLimit := by
  intro _ hS hB hP hR hH hTr hSh hM hT hO ℓ _ g d X M z y m T hz hm
  have hd : 0 < d := lt_of_lt_of_le two_pos M.two
  obtain ⟨C, hC⟩ := hO ℓ g d X M z y hz
  obtain ⟨φ₀, hφ₀, hC⟩ := extraction_of_eventually_atTop hC
  obtain ⟨φ, μ, m', hφ, hμ, hr, hs, hne⟩ := exists_subseq hS hB hP hR hSh hM hd (fun k => M.fr (z (φ₀ k))) C hC
  obtain ⟨T', hm'⟩ := realises_limit hS hH hT M (hz.comp (hφ₀.comp hφ).tendsto_atTop) hμ hr hs hne
  obtain ⟨Ψ, s, hΨ, hΨm, hev⟩ := hTr g X.n d _ m m' T T' M.two M.card hm hm'
  obtain ⟨ψ, hψ, hev⟩ := extraction_of_eventually_atTop (hμ.eventually hev)
  refine ⟨φ₀ ∘ φ ∘ ψ, fun k => Ψ (μ (ψ k)), hφ₀.comp (hφ.comp hψ), ?_, fun k => ?_⟩
  · rw [← hΨm]
    exact hΨ.tendsto.comp (hμ.comp hψ.tendsto_atTop)
  · obtain ⟨U, hU⟩ := hr (ψ k)
    refine hH g X.n d _ _ hd (hev k).1 (fun a => ⟨_, same_trans ((hev k).2 a) (hU.2.2.2 _)⟩) ?_
    have := same_trans ((hev k).2 0) (hU.2.2.2 _)
    rwa [mulVec_zero, chg_zero] at this

end AbelianMotives.ClassicalResults₂.SiegelFamily
