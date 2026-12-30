import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DiagonalPresentation.SmallImage
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Graded.DirectImages

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Slow
open GaussianFoundations GaussianFoundations.Laurent Filter Topology Grand FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.Diagonal FormsAsCovers.Blur.Image Square
open QuaternionForms hiding red ulim
open Grand.Variety (ev od late)
open GaussianFoundations.TestsBoundedBy (even odd)
open scoped ENNReal NNReal
open FormsAsCovers.Blur.True (HodgeModel HodgeSquare thetas ground IsScalar Tower termwise_const)
open scoped FormsAsCovers.Blur.True

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)}
  {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A₀ : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A₀} {Q : HodgeSquare M}
  [NeZero (2 * frank n - 2)] {γ : ℕ → V} {mem : ∀ i, (γ i).1 ∈ thetas n}
local notation "𝕊" => Q.square mem
set_option maxHeartbeats 800000
open Gens (all)

variable {U U' A A' : Set (Label n)} {θ θ' η ρ ε b s k : ℝ}

theorem IsThin.map {S : Square L n} (h : IsThin S U A θ η ρ ε (s * b)) (φ : S.R →+* S.R) (ps : 0 < s) (pk : 0 ≤ k) (poly : ∀ f ∈ S.poly, φ f ∈ S.poly)
    (mem : ∀ D, ∀ f ∈ S.sec D, φ f ∈ S.sec (s • D)) (onto : ∀ D, ∀ f ∈ S.eqns A θ (s • D), f ∈ φ '' S.eqns A' θ' D) (into : ∀ f, S.Nearly A' θ' 0 f → S.Nearly A θ 0 (φ f))
    (near : ∀ f, S.Nearly U' θ' η f → S.Nearly U θ η (φ f)) (len : ∀ 𝔞 ⊆ all S.sec, ∀ 𝔟 ⊆ all S.sec, ∀ D,
      S.space₂.excess 𝔞 𝔟 D = .ofReal k * S.space₂.excess (Prod.map (s • ·) φ '' 𝔞) (Prod.map (s • ·) φ '' 𝔟) (s • D)) : IsThin S U' A' θ' η (k * s ^ S.d * ρ) ε b := by
  have eq {E f} (m : f ∈ S.sec E) (D) : S.space₂.excess {(E, f)} (deep S A' θ') D = .ofReal k * S.space₂.excess {(s • E, φ f)} (deep S A θ) (s • D) := by
    rw [len {(E, f)} (Set.singleton_subset_iff.2 m) (deep S A' θ') fun _ => And.left, Set.image_singleton]; congr 2
    refine Set.Subset.antisymm (by rintro _ ⟨p, m, rfl⟩; exact ⟨mem _ _ m.1, into _ m.2⟩) fun p m => ?_
    obtain ⟨f, m, e⟩ := onto (s⁻¹ • p.1) p.2 (by rwa [smul_inv_smul₀ ps.ne'])
    exact ⟨(_, f), m, Prod.ext (smul_inv_smul₀ ps.ne' _) e⟩
  have le {D : ℝ × ℝ} (l : (b, b) ≤ D) : (s * b, s * b) ≤ s • D := smul_le_smul_of_nonneg_left l ps.le
  have val (x : ℝ) (D : ℝ × ℝ) : ENNReal.ofReal k * .ofReal (x * ρ * ((s • D).1 + (s • D).2) ^ S.d) = .ofReal (x * (k * s ^ S.d * ρ) * (D.1 + D.2) ^ S.d) := by
    rw [← ENNReal.ofReal_mul pk, Prod.smul_fst, Prod.smul_snd, ← smul_add, smul_eq_mul, mul_pow]; ring_nf
  refine ⟨fun l => ?_, fun l d => ?_, fun l m x => ?_⟩ <;> rw [← val]
  · rw [eq S.one_mem, smul_zero, map_one]; exact mul_le_mul_right (h.upper (le l)) _
  · obtain ⟨τ, m, e⟩ := d.2
    rw [eq d.1, smul_add]; exact mul_le_mul_right (h.lower (le l) ⟨mem _ _ d.1, _, poly _ m, map_mul_eq_one φ e⟩) _
  · rw [eq m]; exact mul_le_mul_right (h.near (le l) (mem _ _ m) (near _ x)) _

theorem IsThin.turn (h : IsThin 𝕊 U A θ η ρ ε b) (g : 𝔾) (m : g.1 ∈ Label n) : IsThin 𝕊 ((⟨g, m⟩ * ·) ⁻¹' U) ((⟨g, m⟩ * ·) ⁻¹' A) θ η ρ ε b := by
  have act (g : 𝔾) (m : g.1 ∈ Label n) {A A' θ ε} {f : (𝕊).R} (h : (𝕊).Nearly A θ ε f) (sub : ∀ x ∈ A', (⟨g, m⟩ : Label n)⁻¹ * x ∈ A) : (𝕊).Nearly A' θ ε (Layer.turn Q mem (g, 1) f) := by
    rw [Layer.turn_eq]; exact h.act (g := ⟨g, m⟩) (g' := 1) (Q.lifts_hom (g, 1)) (by simpa only [mul_one])
  rw [← one_mul b] at h
  simpa only [one_pow, one_mul] using h.map (U' := (⟨g, m⟩ * ·) ⁻¹' U) (A' := (⟨g, m⟩ * ·) ⁻¹' A) (θ' := θ) (Layer.turn Q mem (g, 1)).toRingHom one_pos zero_le_one
    (fun f p => Set.mem_of_eq_of_mem (Layer.turn_eq ..) ((Q.lifts_hom (g, 1)).poly p)) (fun D f p => by rw [one_smul]; exact Layer.turn_mem _ p)
    (fun D f p => ⟨Layer.turn Q mem (g⁻¹, 1) f, ⟨Layer.turn_mem _ (one_smul ℝ D ▸ p.1), act g⁻¹ (inv_mem m) p.2 fun x k => by exact k⟩, by
      change (Layer.turn Q mem (g, 1) * Layer.turn Q mem (g⁻¹, 1)) f = f
      rw [← map_mul, Prod.mk_mul_mk, mul_inv_cancel, mul_one, Prod.mk_one_one, map_one]; rfl⟩)
    (fun f p => act g m p (by simp)) (fun f p => act g m p (by simp)) fun 𝔞 a 𝔟 b D => by
      simp only [one_smul, ENNReal.ofReal_one, one_mul]; exact ((Layer.turn_respects (g, 1)).excess a b D).symm

variable (Q mem) in
def flow (c : {c : ℚ // 0 < c}) : (𝕊).R →+* (𝕊).R := (UltraPower.map late (Q.flow c)).toRingHom

section
variable (c : {c : ℚ // 0 < c}) {f : (Q.square mem).R}

theorem flow_flow {c'} (e : c * c' = 1) (f) : flow Q mem c (flow Q mem c' f) = f := by
  obtain ⟨f, rfl⟩ := UltraPower.mk_surjective late (show UltraPower Q.F late from f)
  obtain rfl := eq_inv_of_mul_eq_one_left e
  exact (congrArg _ (UltraPower.map_mk ..)).trans ((UltraPower.map_mk ..).trans (congrArg _ (funext fun _ => DFunLike.congr_fun (Q.flow_inv c') _)))

theorem flow_mem {D} (m : f ∈ (𝕊).sec D) : flow Q mem c f ∈ (𝕊).sec ((c.1 : ℝ)⁻¹ • D) := by
  refine ⟨Set.mem_of_eq_of_mem (termwise_const (Q.flow c) f).symm (Tower.termwise_mem (fun _ => (Q.flow_above c).2) ?_), (Q.lifts_flow c).poly m.2⟩
  rw [← map_rat_smul, ← Rat.cast_smul_eq_qsmul ℝ, smul_inv_smul₀ (Rat.cast_ne_zero.2 c.2.ne')]; exact m.1

theorem flow_near (h : (𝕊).Nearly A θ ε f) : (𝕊).Nearly A ((c.1 : ℝ)⁻¹ * θ) ε (flow Q mem c f) := by
  have := h.flow (Q.lifts_flow c); rwa [Real.exp_neg, Real.exp_log (Rat.cast_pos.2 c.2)] at this

theorem flow_le {𝔞 𝔟 : Gens (𝕊).R} (a : 𝔞 ⊆ all (𝕊).sec) (D) :
    (𝕊).space₂.excess (Prod.map ((c.1 : ℝ)⁻¹ • ·) (flow Q mem c) '' 𝔞) (Prod.map ((c.1 : ℝ)⁻¹ • ·) (flow Q mem c) '' 𝔟) ((c.1 : ℝ)⁻¹ • D) ≤
      .ofReal ((c.1 : ℝ)⁻¹ ^ ((𝕊).d * 2)) * (𝕊).space₂.excess 𝔞 𝔟 D := by
  have key {Λ W ι : Type} [Ring Λ] [AddCommGroup W] [Module Λ W] (G : Gauge Λ) {A B : Set ι} {X Y : ι → Submodule Λ W} {k : ℝ} (fin : G (⨆ i ∈ A, Y i) ⊥ ≠ ∞)
      (h : ∀ (s : Finset A) (t : Finset B), G (⨆ i : s, X i) (⨆ i : t, X i) ≤ .ofReal k * G (⨆ i : s, Y i) (⨆ i : t, Y i)) :
      G (⨆ i ∈ A, X i) (⨆ i ∈ B, X i) ≤ .ofReal k * G (⨆ i ∈ A, Y i) (⨆ i ∈ B, Y i) := by
    have e (A : Set ι) (X : ι → Submodule Λ W) : ⨆ i ∈ A, X i = ⨆ s : Finset A, ⨆ i : s, X i := by
      rw [iSup_subtype', iSup_eq_iSup_finset]; exact iSup_congr fun _ => iSup_subtype'
    have d (A : Set ι) (X : ι → Submodule Λ W) : Directed (· ≤ ·) fun s : Finset A => ⨆ i : s, X i :=
      Monotone.directed_le fun (s t : Finset A) (l : s ⊆ t) => iSup_le fun i : s => le_iSup (fun i : t => X i) ⟨i, l i.2⟩
    rw [e A X, G.iSup_left (d A X), e B Y, G.iSup_right (d B Y) (i := ∅) (ne_top_of_le_ne_top fin (G.anti_right bot_le)), ENNReal.mul_iInf (by simp)]
    exact iSup_le fun s => le_iInf fun t => (G.anti_right ((le_iSup _ t).trans (e B X).ge)).trans ((h s t).trans (mul_le_mul_right (G.mono_left ((le_iSup _ s).trans (e A Y).ge)) _))
  simp only [Space₂.excess, Space₂.ideal, iSup_image]
  refine key _ ((𝕊).space₂.len_ne_top ((𝕊).space₂.isSub_Γ.ideal_le a)) fun s t => ?_
  have := Tower.Rk_termwise (X := Q.tower) (fun _ => (Q.flow_above c).2) (fun i : s => i.1.1.2) (fun i : t => i.1.1.2)
    (fun i => HodgeSquare.deg ((c.1 : ℝ)⁻¹ • D - (c.1 : ℝ)⁻¹ • i.1.1.1)) fun i => HodgeSquare.deg ((c.1 : ℝ)⁻¹ • D - (c.1 : ℝ)⁻¹ • i.1.1.1)
  have e (E : ℝ × ℝ) : c.1 • HodgeSquare.deg ((c.1 : ℝ)⁻¹ • D - (c.1 : ℝ)⁻¹ • E) = HodgeSquare.deg (D - E) := by
    rw [← map_rat_smul, ← Rat.cast_smul_eq_qsmul ℝ, ← smul_sub, smul_inv_smul₀ (Rat.cast_ne_zero.2 c.2.ne')]
  simp only [e, div_mul_cancel_left₀ Q.tower.v_pos.ne', ← inv_pow, show True.termwise (fun _ => Q.flow c) = _ from OpHom.ext (termwise_const _)] at this
  exact this

theorem IsThin.flow (h : IsThin 𝕊 U A θ η ρ ε (c.1 * b)) : IsThin 𝕊 U A ((c.1 : ℝ)⁻¹ * θ) η ((c.1 : ℝ)⁻¹ ^ (𝕊).d * ρ) ε b := by
  have p := Rat.cast_pos (K := ℝ) |>.2 c.2
  have e : ((c⁻¹.1 : ℚ) : ℝ)⁻¹ = c.1 := by simp
  have near {A ε} (f) (h : (𝕊).Nearly A ((c.1 : ℝ)⁻¹ * θ) ε f) := flow_near c⁻¹ h
  simp only [e, mul_inv_cancel_left₀ p.ne'] at near
  convert h.map (k := (c.1 : ℝ)⁻¹ ^ ((𝕊).d * 2)) (Slow.flow Q mem c⁻¹) p (by positivity) (fun _ => (Q.lifts_flow c⁻¹).poly) (fun _ _ m => e ▸ flow_mem c⁻¹ m)
    (fun D f m => ⟨_, ⟨inv_smul_smul₀ p.ne' D ▸ flow_mem c m.1, flow_near c m.2⟩, flow_flow _ (inv_mul_cancel c) f⟩) near near fun 𝔞 a 𝔟 _ D => le_antisymm ?_ ?_ using 2
  · simp only [inv_pow, pow_mul]; field_simp
  · simpa only [Set.image_image, Prod.map, inv_smul_smul₀ p.ne', flow_flow c (mul_inv_cancel c), Prod.mk.eta, Set.image_id'] using
      flow_le c (𝔞 := Prod.map ((c.1 : ℝ) • ·) (Slow.flow Q mem c⁻¹) '' 𝔞) (𝔟 := Prod.map ((c.1 : ℝ) • ·) (Slow.flow Q mem c⁻¹) '' 𝔟)
        (Set.image_subset_iff.2 fun _ m => e ▸ flow_mem c⁻¹ (a m)) ((c.1 : ℝ) • D)
  have := mul_le_mul_right (flow_le c⁻¹ (𝔟 := 𝔟) a D) (.ofReal ((c.1 : ℝ)⁻¹ ^ ((𝕊).d * 2)))
  rwa [e, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow, inv_mul_cancel₀ p.ne', one_pow, ENNReal.ofReal_one, one_mul] at this

end

theorem thin (c : Setup L n) (thick : c.IsThick) (p : ε ∈ Set.Ioo 0 1) : ∃ η > 0, ∀ U ∈ 𝓝 1, ∀ b > (0 : ℝ), ∃ A, ∃ θ ∈ Set.Ioc 0 b, ∃ ρ ∈ Set.Ioc 0 b,
    ∃ e > (0 : ℚ), e ≤ b ∧ (e : ℝ) ^ (2 * frank n - 2) * e ≤ b * ρ ∧ IsThin (c.Q.square c.mem) U A θ η ρ ε e := by
  obtain ⟨κ, mκ, lengths⟩ := exists_thin (isPure c.Q c.mem) (c.Q.hasSwaps c.mem) p
  obtain ⟨K, generic, least, β, m, layers⟩ := true_layers c.Q c.mem c.monomials
  obtain ⟨β', m', sharp⟩ := exists_isSharp generic least (isPure c.Q c.mem) c.monomials mκ
  obtain ⟨_, 𝓒, sub, ⟨W, w, wide⟩, dense, same, -, near, shrinks, C, small⟩ := c.cells _ (inter_mem m m')
  rw [Set.subset_inter_iff] at sub
  obtain ⟨ρ, h⟩ := sharp _ sub.2
  obtain ⟨t, pt, μ, pμ, thick⟩ := thick W w
  obtain ⟨η, pη, piece⟩ := exists_piece (A := 𝓒.set ⊥) ((𝓒.compact ⊥).mul (𝓒.isCompact.inter_right isClosed_univ)) ⟨1, wide ⟨mem_of_mem_nhds w, Subgroup.one_mem _⟩⟩ small.separated
    (fun B l => sharp B (l.trans sub.2)) h (h.pos mκ.1 ⟨t, pt, μ, pμ, thick.mono fun _ l => l.trans (length_mono wide le_rfl le_rfl)⟩) (layers _ sub.1).1 p.1
  refine ⟨η, pη, fun U nhds b pb => ?_⟩
  have close (x : 𝓒.set ⊥) : x.1 ∈ (c.𝔾.subgroupOf (Label n)).topologicalClosure := by
    obtain ⟨g, -, y, m, e⟩ := 𝓒.mem_box.1 x.2
    choose h dense using dense g
    refine e ▸ Subgroup.mul_mem _ (mem_closure_of_tendsto (b := atTop) (f := fun l => 𝓒.label (c.incl (h l))) ?_ (.of_forall fun l =>
      Subgroup.mem_subgroupOf.2 (same (h l) ▸ (c.ι _).2)))
      (closure_subtype.2 (closure_mono (s := (c.𝔾 : Set (GL (Fin n) 𝔸))) (fun g m => by exact ⟨⟨g, True.special_le (c.le m), True.absDet_special g (c.le m)⟩, m, rfl⟩) (near ⟨y, m.1, rfl⟩)))
    simpa using (shrinks.of_smallSets (.of_forall fun l => Set.mem_image_of_mem 𝓒.label (dense l))).const_mul (𝓒.label g)
  have pick (x : 𝓒.set ⊥) : ∃ g ∈ c.𝔾.subgroupOf (Label n), (g⁻¹ * ·) ⁻¹' U ∈ 𝓝 x.1 := ((mem_closure_iff_frequently.1 (close x)).and_eventually
    (((continuous_inv.mul_const x.1).tendsto' x.1 1 (inv_mul_cancel _)).eventually (eventually_mem_nhds_iff.2 nhds))).exists.imp fun g k => ⟨k.1, (continuous_const_mul _).continuousAt k.2⟩
  choose g mg pick using pick
  obtain ⟨x, B, r, pr, sharp, piece⟩ := piece _ pick
  obtain ⟨b₀, -, thin⟩ := lengths sharp pr piece
  replace thin := thin.turn ⟨(g x).1, mg x⟩ (g x).2
  simp only [Subtype.coe_eta, Set.preimage_preimage, inv_mul_cancel_left, Set.preimage_id'] at thin
  have up := tendsto_ratCast_atTop_iff (R := ℝ) |>.2 tendsto_id
  obtain ⟨B, lt⟩ := exists_rat_gt (max b₀ 0); rw [max_lt_iff, Rat.cast_pos] at lt
  have small : Tendsto _ _ (𝓝 ((0 : ℝ) ^ (2 * frank n - 2) * r)) := (up.inv_tendsto_atTop.pow (2 * frank n - 2)).mul_const r
  rw [zero_pow (NeZero.ne _), zero_mul] at small
  obtain ⟨s, ps, a, a', d, e⟩ := ((eventually_gt_atTop (0 : ℚ)).and <| ((up.const_div_atTop B).eventually_le_const pb).and <|
    ((up.const_div_atTop (B ^ (2 * frank n - 2) * B / r)).eventually_le_const pb).and <| (up.inv_tendsto_atTop.eventually_le_const pb).and <|
      small.eventually_le_const pb).exists
  have eq : (s * (B / s : ℚ) : ℝ) = B := by push_cast; field_simp
  have le {D : ℝ × ℝ} (l : ((s * (B / s : ℚ) : ℝ), (s * (B / s : ℚ) : ℝ)) ≤ D) : (b₀, b₀) ≤ D := le_trans (by rw [eq]; exact ⟨lt.1.le, lt.1.le⟩) l
  refine ⟨_, (s : ℝ)⁻¹ * 1, ⟨by positivity, by rwa [mul_one]⟩, (s : ℝ)⁻¹ ^ (2 * frank n - 2) * r, ⟨by positivity, e⟩, B / s, div_pos lt.2 ps, by rwa [Rat.cast_div], ?_,
    IsThin.flow ⟨s, ps⟩ ⟨(thin.upper <| le ·), (thin.lower <| le ·), (thin.near <| le ·)⟩⟩
  grw [← a']; simp only [id, Rat.cast_div, div_pow, inv_pow]; exact le_of_eq (by field_simp)

end FormsAsCovers.Summit.Robustness.Slow
