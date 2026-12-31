import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.CoverTower.Subcurve
import Gln.GaussianModel.FormsAsCovers.Cover.RankOneComparison.EquationAgreement

noncomputable section
namespace FormsAsCovers.Cover.Link
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Grand FormsAsCovers.Graph FormsAsCovers.Graph.Base FormsAsCovers.Powers FormsAsCovers.Powers.Bands Filter Topology MeasureTheory Real
open FormsAsCovers.Powers.Cover (ConstantUltralimit constantModelUltralimit to_stay)
open Maass.Legs (Restricts)

variable {L L' : Lin} [World L] [Arith L] [World L'] [Sheaves L'] [Places L'] {Z Y : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z} {R : Realisation N L'}
  {M : Integers.Cover (thetaCode L) Y} {S : Realisation M L'} {ε : ℝ} {e : Eqn R.curve} {f : Z →ₜ* Y}

local notation "𝔽" => CoverField.of N

theorem eventually_slices {θ} (h : IsEquation e θ ε) {z : ℝ → Z} (act : ∀ t {κ : Type} [Finite κ] {X : L.Sub κ}, N.field X → N.act (z t) X = frob L t X) :
    ∀ᶠ p : Copy L' L in R.ext.copies, ∀ X, Completes X (e.copy 1 1 p) → ∃ (a : Auto _) (A : ℕ → L.Sub (Unit ⊕ Unit)) (B : _), matrixClass a = InvertibleMatrixClass.emb (𝔽).sight X ∧
      (∀ i, intClosure L (A i)) ∧ (constantModelUltralimit L).To A B ∧ dist B a.1.graph ≤ 5 * ε ∧ ∀ i : ℕ, frob L i (A i) = p (onGraph e (z i) 1) := by
  have tr {ι : Type} [Finite ι] {X : L'.Sub ι} (x : R.curve.Alg X) : ∀ᶠ p : Copy L' L in R.ext.copies,
      ∀ i : ℕ, p (R.curve.tr (z i) X) = (𝔽).incl ((𝔽).flow i (back N p X)) := eventually_countable_forall.2 fun i => by
    filter_upwards [incl_back R x, R.eventually_tr x (z i)] with p a c
    rw [CoverField.incl_flow, ← act i (X := (𝔽).incl (back N p X)) (N.field.incl_mem _), a.2, c]
  filter_upwards [(h.isFor.1.nearIso 1 1).2, eventually_countable_forall.2 fun i : ℕ =>
      copy_ratio (R := R) (R.curve.tr (z i) (e.K₁.pow _)) (R.curve.tr 1 (e.K₂.pow _)) e.Φ e.Ψ, tr (Class.pow (κ := Fin e.n) _ e.mem₁.1),
    incl_back R (Class.pow (κ := Fin e.n) _ e.mem₂.1), tr (R.curve.alg_of_const e.const.1), tr (R.curve.alg_of_const e.const.2)] with p iso eq k₁ k₂ c₁ c₂ X comp
  obtain ⟨a, rfl, d⟩ := comp.near iso
  simp only [R.curve.tr_const e.const.1, R.curve.tr_const e.const.2] at c₁ c₂
  refine ⟨_, fun i => (𝔽).incl (ratio (back N p (e.K₁.pow _) ⊔ (𝔽).flow (-i) (back N p (e.K₂.pow _))) (back N p e.Φ) (back N p e.Ψ)), (𝔽).sight (e.copy 1 1 p),
    (InvertibleMatrixClass.emb_matrixClass ..).symm, fun _ => (𝔽).closure_incl _, ?_, by rwa [Auto.graph_hom, (𝔽).sight.dist_eq], fun i => ?_⟩
  · simp only [Eqn.copy, map_ratio, Hom.map_sup, R.curve.tr_one, CoverField.sight_leg₁, CoverField.sight_leg₂]
    have k := (constantModelUltralimit L).to_natural₂ (μ := Fin e.n) (fun X Y => X ⊔ Y) (fun σ => σ.map_sup) (to_stay ((𝔽).incl (back N p (e.K₁.pow (Fin e.n)))))
      ((𝔽).to_frozen (back N p (e.K₂.pow _)))
    have r := (constantModelUltralimit L).to_natural₂ (μ := Unit ⊕ Fin e.n) (fun K Φ => (K.comap (.fst - .snd : Mat (Fin e.n ⊕ Fin e.n) _)).relComp Φ.relSymm) (by intros; simp) k
      (to_stay ((𝔽).incl (back N p e.Φ)))
    have := (constantModelUltralimit L).to_relComp (to_stay ((𝔽).incl (back N p e.Ψ))) r
    simpa only [ratio] using this
  rw [← CoverField.incl_flow, map_ratio, map_ratio, Hom.map_sup, Hom.map_sup, CoverField.flow_flow, add_neg_cancel, CoverField.flow_zero, ← k₁, k₂.2, ← c₁ i, ← c₂ i,
    ← R.curve.tr_one (e.K₂.pow _), ← eq]; rfl

variable (r : Restricts N M f) (ext : S.ext = R.ext) (const : S.curve.C = R.curve.C) (lie : Z.Lie) (lie₀ : Y.Lie)
include r ext const lie lie₀

theorem eventually_node_near (e : 0 < ε) : ∀ᶠ p : Nat.Primes in cofinite, ∀ (g : Y → ℝ) a, (∀ y, Y.pos y = log p → |g y| ≤ a) →
    ∫ v, |node S.curve p g v - node R.curve p (g ∘ f) v| ≤ a * log p * ε := by
  filter_upwards [eventually_isCyclic S lie₀, ((tendsto_ord R lie).add (tendsto_ord S lie₀)).eventually_le_const (u := ε) (by simpa)] with p cyclic near g a le
  rw [show primes S = primes R by simp only [primes, ext]] at near
  have i : Integrable (Places.order ((primes R).div p)) := Places.integrable_order _
  have j := (i.sub (Crossings.integrable_ord R.curve p)).abs; have k := (i.sub (Crossings.integrable_ord S.curve p)).abs; have lp := log_prime_pos p
  have a0 := (abs_nonneg _).trans (le _ (Y.pos_real _))
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) ((j.add k).const_mul (a * log p)) ?_).trans (by rw [integral_const_mul, integral_add' j k]; gcongr; exact near)
  filter_upwards [cyclic, R.curve.isLocal, S.curve.isLocal] with v cyclic x y
  suffices |node S.curve p g v - node R.curve p (g ∘ f) v| ≤ a * log p * |S.curve.ord p v - R.curve.ord p v| from
    this.trans (mul_le_mul_of_nonneg_left (by simp only [Pi.add_apply, Pi.sub_apply]; clear * -; grind) (by positivity))
  obtain z | z := (show 0 ≤ S.curve.ord p v from div_nonneg measureReal_nonneg lp.le).eq_or_lt'
  · grw [abs_sub, abs_node_le le, abs_node_le (P := g ∘ f) fun y e => le _ ((r.pos_eq y).trans e), z, zero_sub, abs_neg, ← le_abs_self]; linarith
  obtain ⟨w, rfl, pos⟩ := cyclic z
  have one (y) (m : y ∈ S.curve.stab w.place) (e : Y.pos y = log p) : g y = g w.period := by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (w.stab_eq ▸ m)
    obtain rfl : k = 1 := by simpa [pos, lp.ne'] using e
    rw [zpow_one]
  rw [node_eq y one, node_eq (P := g ∘ f) x fun u m e => one _ (map_stab r ext const m) ((r.pos_eq u).trans e), ← mul_sub, ← mul_sub, ← mul_assoc]
  grw [abs_mul, abs_mul, le _ pos, abs_of_pos lp]

theorem eventually_nodes_near {g : Y → ℝ} (b : IsBump g) (b' : IsBump (g ∘ f)) (d : 0 < ε) :
    ∀ᶠ u in comap Z.pos atTop, ∫ v, |nodes S.curve (seen 1 (f u) g) v - nodes R.curve (seen 1 u (g ∘ f)) v| ≤ Z.exp u * ε := by
  obtain ⟨⟨s, l⟩, K, bound⟩ := And.intro b.exists_le (b.1.bounded_above_of_compact_support b.2)
  have K0 := (norm_nonneg _).trans (bound 1)
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt d (K * (log 4 * exp (2 * s + 1)))
  filter_upwards [(tendsto_atTop_add_const_right _ (-s) tendsto_comap).eventually (eventually_primesIn (eventually_node_near r ext const lie lie₀ η0) (2 * s + 1))] with u near
  have sum := sum_primesIn_le (2 * s + 1) (Z.pos u + -s)
  have zero (p) (n : p ∉ primesIn (2 * s + 1) (Z.pos u + -s)) (y) (e : Y.pos y = log p) : seen 1 (f u) g y = 0 := mul_eq_zero_of_right _ <| by_contra fun k => n <| by
    have := abs_le.1 (l _ k)
    simp only [inv_one, mul_one, Y.pos_mul, Y.pos_inv, r.pos_eq, e] at this
    exact mem_primesIn.2 ⟨by linarith, by linarith⟩
  generalize primesIn (2 * s + 1) (Z.pos u + -s) = T at near sum zero
  have eq : seen 1 u (g ∘ f) = seen 1 (f u) g ∘ f := by ext; simp [seen, Flow.exp, r.pos_eq]
  have j p := (((b.seen 1 (f u)).integral_node S.curve p).1.sub ((b'.seen 1 u).integral_node R.curve p).1).abs
  have ez := Z.exp_pos u
  rw [eq] at j ⊢
  simp only [nodes_eq zero, nodes_eq (P := seen 1 (f u) g ∘ f) fun p n y e => zero p n _ ((r.pos_eq y).trans e), ← Finset.sum_sub_distrib]
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (integrable_finsetSum T fun p _ => j p) (.of_forall fun _ => Finset.abs_sum_le_sum_abs ..)).trans ?_
  rw [integral_finsetSum T fun p _ => j p]
  calc _ ≤ ∑ p ∈ T, Z.exp u * η * K * (log p / p) := Finset.sum_le_sum fun p t => (near p t _ (Z.exp u / p * K) fun y e => by
        have := prime_pos p
        rw [seen, show Y.exp y = p from (congrArg exp e).trans (Crossings.exp_log p), show Y.exp (f u) = Z.exp u from congrArg exp (r.pos_eq u), abs_mul,
          abs_of_pos (by positivity)]
        gcongr; exact bound _).trans_eq (by ring)
    _ ≤ _ := by grw [← Finset.mul_sum, sum, ← small]; linarith

variable {θ : Y → ℝ}

theorem eventually_disc_le {e₀ : Eqn S.curve} (h : IsEquation e (θ ∘ f) ε) (h₀ : IsEquation e₀ θ ε) (c : Continuous θ) (i : Integrable θ) :
    ∀ᶠ p in R.ext.copies, ∀ X X₀, Completes X (e.copy 1 1 p) → Completes X₀ (e₀.copy 1 1 p) → ∀ U,
      disc (InvertibleMatrixClass.emb (CoverField.of M).sight X₀) U ≤ disc (InvertibleMatrixClass.emb (𝔽).sight X) U + 22 * ε := by
  let q : Motives.Onto Z Y := ⟨f, r.surjective, r.pos_eq⟩
  choose z pos _ act using exists_central N
  have far : Tendsto (fun i : ℕ => z i) atTop (comap Z.pos atTop) := tendsto_comap_iff.2 (by simpa only [Function.comp_def, pos] using tendsto_natCast_atTop_atTop)
  have down : Tendsto f (comap Z.pos atTop) (comap Y.pos atTop) := tendsto_comap_iff.2 (by simpa only [Function.comp_def, r.pos_eq] using tendsto_comap)
  obtain ⟨g, b, small⟩ : ∃ g, IsBump g ∧ ∫ y, |g y - θ y| ≤ ε := let ⟨_, k⟩ := (eventually_cut c i h.pos).exists; ⟨_, k⟩
  have b' : IsBump (g ∘ f) := ⟨b.1.comp f.2, .intro (q.isProperMap.isCompact_preimage b.2) fun _ => image_eq_zero_of_notMem_tsupport (f := g)⟩
  have small' : ∫ y, |(g ∘ f) y - (θ ∘ f) y| ≤ ε := (q.mass_comp (b.1.sub c).abs.measurable).trans_le small
  have near : ∀ᶠ u in comap Z.pos atTop, HasDiv 0 ((onGraph e u 1).relSymm.relComp (onGraph e₀ (f u) 1)) (Z.exp u * (12 * ε)) := by
    filter_upwards [h.first _ b' 1, down.eventually (h₀.first _ b 1), eventually_nodes_near r ext const lie lie₀ b b' h.pos] with u x y l
    refine ((x.relSymm.relComp y).change (integrable_zero ..)).mono ?_
    have := Z.exp_pos u
    simp only [Pi.zero_apply, Pi.add_apply, Pi.neg_apply, zero_sub, abs_neg, neg_add_eq_sub]
    grw [l, small', show Y.exp (f u) = Z.exp u from congrArg exp (r.pos_eq u), small]; linarith [mul_pos this h.pos]
  filter_upwards [eventually_slices h act, ext ▸ eventually_slices h₀ (z := (f <| z ·)) fun t _ _ _ m => (r.act_eq _ m).trans (act t (r.le m)),
    eventually_countable_forall.2 fun i : ℕ => (R.ext.eventually_dom (onGraph e (z i) 1)).and (R.ext.eventually_dom (onGraph e₀ (f (z i)) 1))] with p x y dom X X₀ k k₀ U
  obtain ⟨⟨a, A, B, e, m, t, d, eq⟩, a', A', B', e', m', t', d', eq'⟩ := And.intro (y _ k₀) (x _ k)
  rw [← e, ← e']
  have size := (constantModelUltralimit L).hasSize_of_eventually ((constantModelUltralimit L).to_natural₂ (μ := Unit ⊕ Unit) (fun X Y => X.relSymm.relComp Y) (by intros; simp) t' t) (s := 12 * ε) (δ := 0) <|
    Nat.hyperfilter_le_atTop <| (far.eventually near).mono fun i k => by
      have s := Class.relSymm _ (m' i)
      refine (hasSize_of_scale (exp_pos i) fun _ z => tiltHt_frob (Class.relComp _ s (m i)) z ..).1 ?_
      have u := Class.relSymm _ (dom i).1
      have q := p.ht_le (Class.relComp _ u (dom i).2) k.1
      rw [p.emb.map_relComp u (dom i).2, p.emb.map_relSymm (dom i).1] at q
      rw [(frob L i).map_relComp s (m i), (frob L i).map_relSymm (m' i), eq, eq']
      exact .of_height_le₂ q.1 ((q.2.trans k.ht_le).trans_eq (by rw [Flow.exp, pos, mul_one]))
  have := (InvertibleMatrixClass.size_matrixClass.2 (size.move (Y := (a'⁻¹ * a).1.graph) (ε := 5 * ε + 5 * ε) <| by
    rw [Auto.graph_mul, Auto.graph_inv]; exact (dist_relComp ..).trans (add_le_add ((dist_comap_le ..).trans d') d))).disc_one_le
  have l := disc_comp a' (a'⁻¹ * a) U 1
  rw [mul_inv_cancel_left, mul_one] at l
  linarith

theorem agree_covers {e : ℕ → Eqn R.curve} {e₀ : ℕ → Eqn S.curve} (h : ∀ i, IsEquation (e i) (θ ∘ f) (1 / (i + 1))) (h₀ : ∀ i, IsEquation (e₀ i) θ (1 / (i + 1)))
    (c : Continuous θ) (int : Integrable θ (both Y)) {j : SitedFieldEmbedding (CoverField.of M).Sq (𝔽).Sq}
    (same : ∀ A : Lin.Sub _ (Unit ⊕ Unit), (𝔽).sight (j A) = (CoverField.of M).sight A ∧ (𝔽).swap (j A) = j ((CoverField.of M).swap A)) :
    ∀ᶠ p in R.ext.copies, ∀ H ∈ (𝔽).sqSizes, ∀ U, H.matrixSizes.Agree (hyperfilter ℕ) (fun i => (e i).matrix p) U →
      H.matrixSizes.Agree (hyperfilter ℕ) (fun i => InvertibleMatrixClass.emb j ((e₀ i).matrix p)) U := by
  have adj : Z.adj (θ ∘ f) = Y.adj θ ∘ f := by ext; simp [Flow.adj, Flow.exp, r.pos_eq]
  filter_upwards [eventually_countable_forall.2 fun i => (eventually_disc_le r ext const lie lie₀ (h i) (h₀ i) c (integrable_of_both int).1).and <|
    (eventually_disc_le r ext const lie lie₀ (adj ▸ (h i).swap) (h₀ i).swap (Rules.continuous_adj c) (integrable_of_both int).2.2).and <|
      (e i).swap_copy.and ((e₀ i).swap_copy.filter_mono (congrArg (·.copies) ext).ge)] with p x
  have key (H : Maass.Height (𝔽).sqConsts ⊤)
      (w : ∀ (i : ℕ) U, disc (Powers.Cover.seen H (InvertibleMatrixClass.emb j ((e₀ i).matrix p))) U ≤ disc (Powers.Cover.seen H ((e i).matrix p)) U + 22 * (1 / (i + 1)))
      (U) : H.matrixSizes.Agree (hyperfilter ℕ) (fun i => (e i).matrix p) U → H.matrixSizes.Agree (hyperfilter ℕ) (fun i => InvertibleMatrixClass.emb j ((e₀ i).matrix p)) U := by
    rw [H.agree_matrixSizes (by simp) (by simp), H.agree_matrixSizes (by simp) (by simp)]
    simp only [Powers.Cover.map_eq_seen]
    exact fun t => squeeze_zero (fun _ => disc_nonneg ..) (w · _)
      (by simpa using t.add ((tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop).const_mul 22))
  have eq {Ω Ω' Ω'' : Lin} [Tensor Ω] [Tensor Ω'] [Tensor Ω''] (σ : SitedFieldEmbedding Ω' (ConstantUltralimit L)) (σ' : SitedFieldEmbedding Ω Ω') (τ : SitedFieldEmbedding Ω'' (ConstantUltralimit L)) (τ' : SitedFieldEmbedding Ω Ω'')
      (e : ∀ A : Ω.Sub (Unit ⊕ Unit), σ (σ' A) = τ (τ' A)) (X) : InvertibleMatrixClass.emb σ (InvertibleMatrixClass.emb σ' X) = InvertibleMatrixClass.emb τ (InvertibleMatrixClass.emb τ' X) := by
    obtain ⟨a, rfl⟩ := X.exists_rep
    simp only [InvertibleMatrixClass.emb_matrixClass]; congr 1; rw [← Auto.graph_inj]; simp only [Auto.graph_hom]; exact e _
  refine (𝔽).forall_sqSizes.2 ⟨key _ fun i => ?_, key _ fun i => ?_⟩
  · have := (x i).1 _ _ ((e i).completes p) ((e₀ i).completes p)
    rw [← (show InvertibleMatrixClass.emb (𝔽).sight (InvertibleMatrixClass.emb j ((e₀ i).matrix p)) = _ from by
      obtain ⟨a, k⟩ := ((e₀ i).matrix p).exists_rep
      rw [← k, InvertibleMatrixClass.emb_matrixClass j, InvertibleMatrixClass.emb_matrixClass (CoverField.of M).sight]; exact InvertibleMatrixClass.emb_eq _ (by simp only [Auto.graph_hom]; exact (same _).1) :
        _ = InvertibleMatrixClass.emb (CoverField.of M).sight ((e₀ i).matrix p))] at this
    exact this
  have := (x i).2.1 _ _ ((x i).2.2.1 ▸ ((e i).completes p).emb (𝔽).swap) ((x i).2.2.2 ▸ ((e₀ i).completes p).emb (CoverField.of M).swap)
  rw [← eq ((𝔽).sight.comp (𝔽).swap) j _ _ fun A => by rw [SitedFieldEmbedding.comp_apply, (same A).2, (same _).1], ← InvertibleMatrixClass.emb_comp (𝔽).sight] at this
  exact this

end FormsAsCovers.Cover.Link
