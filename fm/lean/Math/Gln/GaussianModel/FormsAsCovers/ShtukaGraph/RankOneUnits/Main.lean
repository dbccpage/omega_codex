import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.OrdinaryPrimeProduct
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Bands.Main

namespace FormsAsCovers.Graph.Base
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Grand MeasureTheory Filter Topology Real Powers Powers.Bands
open scoped Classical
noncomputable section

variable {L L' : Lin} [World L] [Arith L] [World L'] [Sheaves L'] [Places L'] {Z : GaussianFoundations.Flow} {N : Cover (thetaCode L) Z} {R : Realisation N L'} {n : ℕ} [HasField n]
  {θ θ' : Z → ℝ} {f : ℝ → ℝ} {ε s t : ℝ} {e : Eqn R.curve} {H : FarHeight (matrices L) n} {φ : Exponent n}

local notation "𝔽" => CoverField.of N

structure IsEquation (e : Eqn R.curve) (θ : Z → ℝ) (ε : ℝ) : Prop where
  pos : 0 < ε
  isFor : e.IsFor θ ε
  first : CutsFar e θ ε
  second : CutsFar e.swap (Z.adj θ) ε

theorem IsEquation.swap (h : IsEquation e θ ε) : IsEquation e.swap (Z.adj θ) ε :=
  have k : Z.adj (Z.adj θ) = θ := by simp
  ⟨h.pos, ⟨h.isFor.2, k.symm ▸ h.isFor.1⟩, h.second, k.symm ▸ h.first⟩

theorem exists_equation (lie : Z.Lie) (rich : (consts R.curve).Rich) (h : Matched R.curve.square θ θ') (p : 0 < ε) : ∃ e : Eqn R.curve,
    IsEquation e (θ - θ') ε ∧ e.degree ≤ Rules.mass θ + 3 ∧ e.swap.degree ≤ Rules.comass θ + 3 :=
  (exists_eqn (eventually_isCyclic R lie) h.1.null h.2.1.null rich h.2.2.1 h.2.2.2 p).imp fun _ k => ⟨⟨p, k.1, k.2.1.1, k.2.1.2⟩, k.2.2⟩

variable (N n) in
structure IsBand (θ : Z → ℝ) (f : ℝ → ℝ) : Prop where
  le : legField L n ≤ N.field
  continuous : Continuous θ
  integrable : Integrable θ ∧ Integrable (Z.adj θ)
  eq (u) : θ u = if Fixes N n u then f (-Z.pos u) else 0

variable (H) in
structure IsFarPoint (s t : ℝ) (σ : SitedFieldEmbedding (𝔽).Sq H.world) : Prop where
  first {ι : Type} [Finite ι] (X : (𝔽).lin.Sub ι) : H.limit.To (fun _ => frob L s ((𝔽).incl X)) (σ ((𝔽).leg₁ X))
  second {ι : Type} [Finite ι] (X : (𝔽).lin.Sub ι) : H.limit.To (fun k => frob L (log (H.side k ^ n) + t) ((𝔽).incl X)) (σ ((𝔽).leg₂ X))

theorem copy_ratio {ι : Type} [Finite ι] (X Y : L'.Sub ι) (Φ Ψ) : ∀ᶠ p : Copy L' L in R.ext.copies, p (ratio (X ⊔ Y) Φ Ψ) = ratio (p X ⊔ p Y) (p Φ) (p Ψ) := by
  filter_upwards [R.ext.eventually_dom X, R.ext.eventually_dom Y, R.ext.eventually_dom Φ, R.ext.eventually_dom Ψ] with p x y a b
  have k := Class.sup _ x y; have s : p.dom Φ.relSymm := Class.comap _ a
  rw [ratio, p.emb.map_relComp b (Class.relComp _ (Class.comap _ k) s), p.emb.map_relComp (Class.comap _ k) s, p.emb.map_relSymm a,
    p.emb.map_comap _ k, p.emb.map_sup x y]; rfl

theorem to_ratio {ι : Type} [Finite ι] {X Y : ℕ → L.Sub ι} {Φ Ψ : ℕ → L.Sub (ι ⊕ Unit)} {X' Y' : H.world.Sub ι} {Φ' Ψ' : H.world.Sub (ι ⊕ Unit)}
    (x : H.limit.To X X') (y : H.limit.To Y Y')
    (a : H.limit.To Φ Φ') (b : H.limit.To Ψ Ψ') : H.limit.To (fun k => ratio (X k ⊔ Y k) (Φ k) (Ψ k)) (ratio (X' ⊔ Y') Φ' Ψ') := by
  have k := H.limit.to_natural₂ (μ := ι) (fun X Y => X ⊔ Y) (fun σ => σ.map_sup) x y
  have r := H.limit.to_natural₂ (μ := Unit ⊕ ι) (fun K Φ => (K.comap (.fst - .snd : Mat (ι ⊕ ι) ι)).relComp Φ.relSymm) (by intros; simp) k a
  have := H.limit.to_relComp b r
  simpa only [ratio] using this

theorem to_onGraph (e : Eqn R.curve) {z : ℝ → Z} (h : ∀ t {κ : Type} [Finite κ] {X : L.Sub κ}, N.field X → N.act (z t) X = frob L t X) :
    ∀ᶠ p : Copy L' L in R.ext.copies, ∀ σ, IsFarPoint H s t σ →
      H.limit.To (fun k => p (onGraph e.swap (z (log (H.side k ^ n) + t)) (z s))) (σ (e.copy 1 1 p)) := by
  have tr {ι : Type} [Finite ι] {X : L'.Sub ι} (x : R.curve.Alg X) t : ∀ᶠ p : Copy L' L in R.ext.copies, p (R.curve.tr (z t) X) = frob L t ((𝔽).incl (back N p X)) := by
    filter_upwards [incl_back R x, R.eventually_tr x (z t)] with p a c
    rw [← h t (X := (𝔽).incl (back N p X)) (N.field.incl_mem _), a.2, c]
  filter_upwards [eventually_countable_forall.2 fun k => copy_ratio (R := R) (R.curve.tr (z (log (H.side k ^ n) + t)) (e.K₂.pow _)) (R.curve.tr (z s) (e.K₁.pow _)) e.Φ e.Ψ,
    eventually_countable_forall.2 fun k => tr (Class.pow (κ := Fin e.n) _ e.mem₂.1) (log (H.side k ^ n) + t), tr (Class.pow (κ := Fin e.n) _ e.mem₁.1) s,
    tr (R.curve.alg_of_const e.const.1) s, tr (R.curve.alg_of_const e.const.2) s] with p r k₂ k₁ a b σ far
  rw [R.curve.tr_const e.const.1] at a; rw [R.curve.tr_const e.const.2] at b
  rw [show (fun k => p (onGraph e.swap (z (log (H.side k ^ n) + t)) (z s))) = _ from funext r]
  simp only [k₁, k₂, a, b, Eqn.copy, R.curve.tr_one]
  rw [map_ratio, Hom.map_sup, sup_comm (σ _)]
  exact to_ratio (far.second _) (far.first _) (far.first _) (far.first _)

def cut (r σ : ℝ) : ℝ := max 0 (min 1 (r + 1 - |σ|))

theorem eventually_cut (c : Continuous θ) (i : Integrable θ) (p : 0 < ε) :
    ∀ᶠ r in atTop, IsBump (fun y => θ y * cut r (Z.pos y)) ∧ ∫ y, |θ y * cut r (Z.pos y) - θ y| ≤ ε := by
  have k r : Continuous fun y => θ y * cut r (Z.pos y) := by unfold cut; fun_prop
  have t := tendsto_integral_filter_of_dominated_convergence (l := atTop) (F := fun r y => |θ y * cut r (Z.pos y) - θ y|) (f := 0) _
    (.of_forall fun r => ((k r).sub c).abs.aestronglyMeasurable) (.of_forall fun r => .of_forall fun y => by
      rw [norm_eq_abs, abs_abs, ← mul_sub_one, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (by unfold cut; grind)) i.abs
    (.of_forall fun y => tendsto_const_nhds.congr' ((eventually_ge_atTop |Z.pos y|).mono fun r l => by simp [show cut r (Z.pos y) = 1 by unfold cut; grind]))
  exact (t.eventually_le_const (u := ε) (by simpa)).mono fun r l => ⟨⟨k r, .intro (Z.isCompact_setOf_pos_mem_Icc (-r - 1) (r + 1)) fun y m =>
    mul_eq_zero_of_right _ (by unfold cut; simp at m; grind)⟩, l⟩

variable [NeZero n] [IsGauss (Fld n)]

theorem IsBand.adj (b : IsBand N n θ f) : IsBand N n (Z.adj θ) fun σ => exp σ * f (-σ) := by
  obtain ⟨S, -, -, -, k⟩ := exists_fixing b.le
  exact ⟨b.le, Rules.continuous_adj b.continuous, by simpa using b.integrable.symm, fun u => by simp [Flow.adj, b.eq, ← k, Flow.exp, exp_neg]⟩

variable [RankOne n]

theorem IsEquation.size (h : IsEquation e θ ε) (lie : Z.Lie) (b : IsBand N n θ f) (prof : HasProfile φ fun σ => exp s * f (σ + t - s))
    (H : FarHeight (matrices L) n) : ∀ᶠ p in R.ext.copies, ∀ σ X, IsFarPoint H s t σ → Completes X (e.copy 1 1 p) →
      (InvertibleMatrixClass.emb σ X / H.rho 0 φ).Size (8 * (exp t * ε)) (5 * ε) := by
  have ε0 := h.pos
  obtain ⟨S, -, -, all, fix⟩ := exists_fixing b.le
  choose z pos _ act using exists_central N
  have mem t : z t ∈ S := (fix _).2 fun _ _ _ m => by rw [pos, act t (b.le m)]
  obtain ⟨r₀, tails⟩ := prof.tails (ε := exp t * ε) (by positivity)
  obtain ⟨r, ⟨bump, small⟩, big⟩ := ((eventually_cut b.adj.continuous b.integrable.2 ε0).and (eventually_ge_atTop (r₀ + |t - s|))).exists
  have far : Tendsto (fun k => z (log (H.side k ^ n) + t)) H.𝒰 (comap Z.pos atTop) := tendsto_comap_iff.2 <| by
    simpa only [Function.comp_def, pos] using tendsto_atTop_add_const_right _ t (tendsto_log_atTop.comp ((tendsto_pow_atTop (NeZero.ne n)).comp H.tendsto_side))
  obtain ⟨w, k⟩ := ((far.eventually (h.second.eventually_size R lie (P := Splits n) (by simpa only [fix] using likely_fixes b.le R) all bump
    (g := fun σ => exp (-σ) * f σ * cut r σ) (fun y => by simp [b.adj.eq, fix]) (mem s) ε0)).mono fun _ k => k (mem _)).choice
  have side k := pow_pos (H.side_pos k) n
  obtain ⟨x, o, near, lim⟩ := prof.exists_scalar H (w := w) (ε := exp t * ε) <| k.mono fun k h T => by
    refine le_trans ?_ ((tails (log (H.side k ^ n)) {p ∈ T | r₀ ≤ |log (H.side k ^ n) - log (p : ℕ)|} (by simp)).trans_eq (by rw [exp_log (side k)]))
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun p _ => ?_
    have := log_prime_pos p
    have value : w k p = if Splits n p then exp s * f (log (H.side k ^ n) - log p + t - s) * cut r (log (H.side k ^ n) - log p + t - s) else 0 := by
      have := prime_pos p
      rw [h.1, Flow.exp, pos, pos, add_sub_right_comm]; split_ifs; swap; rfl
      simp only [exp_neg, exp_sub, exp_add, exp_log this]; field_simp
    rw [value]
    split_ifs with _ l
    · rw [← mul_sub_one, abs_mul]; gcongr; exact mul_le_of_le_one_right (abs_nonneg _) (by unfold cut; grind only [abs, max_def, min_def])
    · rw [show cut r (log (H.side k ^ n) - log p + t - s) = 1 by clear * - l big; unfold cut; grind]; simp
    · simp only [sub_self, abs_zero, zero_mul]; positivity
    · simp
  filter_upwards [to_onGraph (H := H) (s := s) (t := t) e act, (h.isFor.1.nearIso 1 1).2, eventually_countable_forall.2 fun k =>
    (R.ext.eventually_fix (primeProd (matrices L) (w k)).1.graph).and ((R.ext.eventually_dom (R.ext (primeProd (matrices L) (w k)).1.graph)).and
      (R.ext.eventually_dom (onGraph e.swap (z (log (H.side k ^ n) + t)) (z s))))] with p lim' iso dom σ X point comp
  obtain ⟨a, rfl, d⟩ := comp.near iso
  have size := H.limit.hasSize_of_eventually (H.limit.to_relComp (H.limit.to_inv lim) (lim' σ point)) (s := 6 * (exp t * ε)) (δ := 0) <| k.mono fun k h => by
    obtain ⟨bdl, l⟩ := hasSize_zero.1 h.2
    obtain ⟨fix, u, v⟩ := dom k
    have u' : p.dom (R.ext (primeProd (matrices L) (w k)).1.graph).relSymm := Class.comap _ u
    have q := p.ht_le (Class.relComp _ u' v) bdl
    rw [p.emb.map_relComp u' v, p.emb.map_relSymm u] at q
    rw [Auto.graph_inv, ← fix]
    refine .of_height_le₂ q.1 ((q.2.trans l).trans ?_)
    have := side k
    grw [Flow.exp, pos, exp_add, exp_log (side k), small, ← H.le_unit]; linarith
  have k := InvertibleMatrixClass.size_matrixClass.2
    (size.move (Y := (x⁻¹ * Auto.hom σ.toHom a).1.graph) (ε := 5 * ε) (by grw [Auto.graph_mul, dist_relComp, dist_self, zero_add, Auto.graph_hom, σ.dist_eq, d]))
  rw [mtx_inv_mul_eq_div o, ← InvertibleMatrixClass.emb_matrixClass] at k
  exact (k.trans near).mono (by linarith) (by linarith)

variable {e : ℕ → Eqn R.curve} {ε : ℕ → ℝ}

theorem tendsto_disc (h : ∀ i, IsEquation (e i) θ (ε i)) (zero : Tendsto ε atTop (𝓝 0)) (lie : Z.Lie) (b : IsBand N n θ f)
    (prof : HasProfile φ fun σ => exp s * f (σ + t - s)) (H : FarHeight (matrices L) n) : ∀ᶠ p in R.ext.copies, ∀ σ (X : ℕ → _), IsFarPoint H s t σ →
      (∀ i, Completes (X i) ((e i).copy 1 1 p)) → Tendsto (fun i => disc (InvertibleMatrixClass.emb σ (X i)) (H.rho 0 φ)) atTop (𝓝 0) :=
  (eventually_countable_forall.2 fun i => (h i).size lie b prof H).mono fun _ k σ _ x c => squeeze_zero (fun _ => disc_nonneg ..)
    (fun i => (k i σ _ x (c i)).disc_le) (by simpa using ((zero.const_mul (exp t)).const_mul 8).add (zero.const_mul 5))

def OnLegs (s t : ℝ) (γ : SitedFieldEmbedding (𝔽).Sq (Sht (matrices L) n)) : Prop := ∀ ⦃ι : Type⦄ [Finite ι] (X : (𝔽).lin.Sub ι),
  γ ((𝔽).leg₁ X) = Sht.leg₁ L n (frob L s ((𝔽).incl X)) ∧ γ ((𝔽).leg₂ X) = Sht.leg₂ L n (frob L t ((𝔽).incl X))

theorem agrees (h : ∀ i, IsEquation (e i) θ (ε i)) (zero : Tendsto ε atTop (𝓝 0)) (lie : Z.Lie) (b : IsBand N n θ f) (le : N.field ≤ legField L n)
    {S : Sight n (Sht (matrices L) n)} (far : S.IsFar) (prof : HasProfile φ fun σ => exp s * f (σ + t - s)) :
    ∀ᶠ p in R.ext.copies, ∀ γ, OnLegs s t γ → S.Agrees atTop (fun i => InvertibleMatrixClass.emb γ ((e i).matrix p)) φ := by
  have m {ι : Type} [Finite ι] (X : (𝔽).lin.Sub ι) t : legField L n (frob L t ((𝔽).incl X)) := legField_frob (le (N.field.incl_mem X)) t
  have add {ι : Type} [Finite ι] (X : (𝔽).lin.Sub ι) s t : frob L (s + t) ((𝔽).incl X) = _ := (closedFlow L).add s t ((𝔽).closure_incl X)
  have point (H : FarHeight (matrices L) n) {s t γ} (o : OnLegs (N := N) s t γ) : IsFarPoint H s t (H.emb.comp γ) :=
    ⟨fun X => by rw [SitedFieldEmbedding.comp_apply, (o X).1, H.emb_leg₁ (m X s)]; exact H.to_diag _,
      fun X => by simpa only [SitedFieldEmbedding.comp_apply, (o X).2, add, H.density_eq] using H.to_values (Sht.hasValues_leg₂ n (m X t))⟩
  induction far generalizing s t φ with
  | second H =>
    refine (tendsto_disc h zero lie b prof H).mono fun p k γ o => ?_
    have := k _ _ (point H o) fun i => (e i).completes p
    simp only [InvertibleMatrixClass.emb_comp] at this; exact this
  | first H μ =>
    filter_upwards [tendsto_disc (s := t) (t := s) (φ := φ.exponentFieldMirror) (fun i => (h i).swap) zero lie b.adj (by
      convert prof.hasProfile_fmirror using 2; simp only [← mul_assoc, ← exp_add]; congr 2 <;> ring) H, eventually_countable_forall.2 fun i => (e i).swap_copy] with p k swap γ o
    have := k _ _ (point H (γ := (μ.emb.comp γ).comp (𝔽).swap) fun _ _ X => by
      simp only [SitedFieldEmbedding.comp_apply, CoverField.swap_leg₁, CoverField.swap_leg₂, o X]; exact ⟨μ.map_leg₂ (m X _), μ.map_leg₁ (m X _)⟩)
      fun i => swap i ▸ ((e i).completes p).emb (𝔽).swap
    have two (X : InvertibleMatrixClass (𝔽).Sq) : InvertibleMatrixClass.emb (𝔽).swap (InvertibleMatrixClass.emb (𝔽).swap X) = X := by
      obtain ⟨a, rfl⟩ := X.exists_rep
      rw [InvertibleMatrixClass.emb_matrixClass]; exact InvertibleMatrixClass.emb_eq _ (by rw [Auto.graph_hom]; exact (𝔽).swap_swap _)
    simp only [InvertibleMatrixClass.emb_comp, two] at this
    exact Sight.agrees_comp.2 this
  | flow _ ξ ih =>
    refine (ih (s := ξ + s) (t := ξ + t) (φ := exp ξ • φ) (by convert prof.smul (exp ξ) using 2; rw [exp_add, mul_assoc]; congr 3; ring)).mono fun p k γ o => ?_
    have := k ((Sht.flow _ n ξ).comp γ) fun _ _ X => by simp only [SitedFieldEmbedding.comp_apply, o X, Sht.flow_leg₁ (m X _), Sht.flow_leg₂ (m X _), add, and_self]
    simp only [InvertibleMatrixClass.emb_comp] at this
    exact Sight.agrees_comp.2 this
  | act _ g ih =>
    refine (ih (s := s) (t := log (𝔸.absDet g.1) + t) (φ := g.1 • φ) (by convert prof.act g.2 using 4; ring)).mono fun p k γ o => ?_
    have := k ((Sht.act _ g.1).comp γ) fun _ _ X => by simp only [SitedFieldEmbedding.comp_apply, o X, Sht.act_leg₁ (m X _), Sht.act_leg₂ (m X _) g.2, add, and_self]
    simp only [InvertibleMatrixClass.emb_comp] at this
    exact Sight.agrees_comp.2 this

omit [IsGauss (Fld n)] [RankOne n] in
theorem exists_onLegs (le : N.field ≤ legField L n) : ∃ γ : SitedFieldEmbedding (𝔽).Sq (Sht (matrices L) n), OnLegs 0 0 γ := by
  have m ⦃ι : Type⦄ [Finite ι] (X : (𝔽).lin.Sub ι) : legField L n ((𝔽).incl X) := le (N.field.incl_mem X)
  obtain ⟨H, -⟩ := exists_small (matrices L) n
  have free : (𝔽).IsFree ((Sht.leg₁ L n).after (𝔽).incl m) ((Sht.leg₂ L n).after (𝔽).incl m) :=
    .of_tendsto ((tendsto_log_atTop.comp ((tendsto_pow_atTop (NeZero.ne n)).comp H.tendsto_side)).mono_right atTop_le_cocompact) fun ι _ X Y => by
      show Tendsto _ _ (𝓝 (rk (Sht.leg₁ L n ((𝔽).incl X) ⊓ Sht.leg₂ L n ((𝔽).incl Y))))
      rw [← H.toGenericPoint.emb.rk_eq, Hom.map_inf, (Sht.hasValues_leg₁ n (m X)).emb_eq, (Sht.hasValues_leg₂ n (m Y)).emb_eq, ← Maass.ultralimit_inf]
      simpa only [H.density_eq, Function.comp_apply] using Maass.tendsto_rk_ultralimit H.𝒰 fun k => (𝔽).incl X ⊓ frob L (log (Far.density (H.pt k).g)) ((𝔽).incl Y)
  exact ⟨free.lift, fun _ _ X => by rw [(closedFlow L).zero ((𝔽).closure_incl X)]; exact ⟨free.lift_leg₁ X, free.lift_leg₂ X⟩⟩

theorem exists_true_unit (lie : Z.Lie) (rich : (consts R.curve).Rich) (le : N.field ≤ legField L n) (h : Matched R.curve.square θ θ') (b : IsBand N n (θ - θ') f)
    (prof : HasProfile φ f) : ∃ (γ : SitedFieldEmbedding (𝔽).Sq (Sht (matrices L) n)) (e : ℕ → Eqn R.curve), OnLegs 0 0 γ ∧
      (∀ i, (e i).IsFor (θ - θ') (1 / (i + 1)) ∧ (e i).degree ≤ Rules.mass θ + 3 ∧ (e i).swap.degree ≤ Rules.comass θ + 3) ∧
      ∀ S : Sight n (Sht (matrices L) n), S.IsFar → ∀ᶠ p in R.ext.copies, S.Agrees atTop (fun i => InvertibleMatrixClass.emb γ ((e i).matrix p)) φ := by
  obtain ⟨γ, o⟩ := exists_onLegs le
  choose e k d using fun i : ℕ => exists_equation lie rich h (Nat.one_div_pos_of_nat (n := i))
  exact ⟨γ, e, o, fun i => ⟨(k i).isFor, d i⟩, fun S far =>
    (agrees (s := 0) (t := 0) k tendsto_one_div_add_atTop_nhds_zero_nat lie b le far (by simpa using prof)).mono fun _ h => h γ o⟩

end
end FormsAsCovers.Graph.Base
