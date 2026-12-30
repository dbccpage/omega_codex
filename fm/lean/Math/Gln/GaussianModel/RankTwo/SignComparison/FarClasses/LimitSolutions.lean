import Gln.GaussianModel.RankTwo.SignComparison.FarClasses.FarSign
import Gln.GaussianModel.RankTwo.SignComparison.FarClasses.MixedMinimisers
import Gln.GaussianModel.RankTwo.SignComparison.Twist.Defs
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Modules.EventualLattices

noncomputable section
namespace RankTwoForms.Same.Side
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Planes Points Descent Congruence Heights.Complete ValuedField Filter Topology Real Surf
open scoped RealInnerProductSpace

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] [Tensor Ω] [GaussianFoundations.Complete Ω] {S : GenericSurface Ω} {W : AllFields τ L} {Y : Coordinate W}
  {R : S.Realises Y} {Θ : Integers.Theta L} {ℋ : Huge L S}

theorem SharpLimit.solved {H φ v y θ} {F : FarLegs R Θ H} {𝒦 : Kinds φ} {M : Descent.DegreeOneModuleWithFarModel F.toCoeff v} (𝓛 : SharpLimit ℋ 𝒦 θ y M) (pos : ∀ k, 0 < θ k)
    {E : Coeff S} {α} (K : Knife E α) (j : E.Hom M.K) {Γ : ℕ → ℋ.K.Sub Unit} {B : ℕ → ℋ.Q.P → ℋ.K.Sub Unit} {m : ℝ} (oΓ : ∀ k, On K.sites (Γ k))
    (lim : (𝓛.valued.lim fun i => Γ (𝓛.k i)) = j.emb K.Γ) (oB : ∀ k z, On K.sites (B k z))
    {w} (turn : Tendsto w atTop (𝓝 𝓛.t)) (values : ∀ k, letI s := Leg.exp (𝒦.logLeg k (w k)); (ℋ.Q.leg s).Values ℋ.surface.g (fnOver S (legEmb S ℋ.f s) K.A) (B k))
    (late : ∀ n : ℕ, ∀ᶠ k in atTop, (y k).1.Valid ∧ AllCopies (Bounded ℋ.surface.g K.sites (Γ k) (B k) ((𝒦.kind k).k + θ k) (2 ^ n * 𝒦.r k ^ 2)
      (θ k * (ℋ.frames.dim (𝒦.kind k) (θ k) * rk K.Γ + ((2 ^ n + 1) * K.η - K.σ * m) * 𝒦.r k ^ 2))) (y k)) : K.Solved j M.M M.Y.unit⁻¹ m := by
  obtain ⟨u, i, new⟩ := Site.exists_new ℕ K.countable
  have c := K.countable.union (Set.countable_range u); have p := K.pos.2; have u0 := M.Y.pos
  obtain ⟨g, d⟩ := Site.exists_disjoint c M.Y.countable
  have corank {J} (l : J ≤ perm g (j.emb K.Γ)) : exc (perm g (j.emb K.Γ)) J = M.Y.unit * (M.Y.unit⁻¹ * rk K.Γ) - rk J := by
    rw [excess_of_ge₂ l, mul_inv_cancel_left₀ u0.ne']; simp
  obtain ⟨J, l, t, big⟩ := price_exists_takes_of_forall_two_pow (M := M.M) (Γ := perm g (j.emb K.Γ)) (A := perm g K.A) (d := M.Y.unit * (K.σ * m - 3 * K.η)) u0 p fun n => by
    obtain ⟨J, l, δ, t, h⟩ := 𝓛.exists_takes (h := M.Y.unit⁻¹ * rk K.Γ + (2 ^ n + 2) * K.η - K.σ * m) 𝓛.tendsto_k pos c Set.subset_union_left
      (Set.infinite_of_injective_forall_mem i fun n => ⟨.inr ⟨n, rfl⟩, new n⟩) d oΓ K.on_A oB turn values (by positivity) (late n)
      ((𝓛.dim _ p).mono fun i l => by
        linarith [mul_le_mul_of_nonneg_right l (rk_nonneg K.Γ), mul_le_mul_of_nonneg_right (rk_le_one K.Γ) (mul_nonneg p.le (sq_nonneg (𝒦.r (𝓛.k i))))])
      (lt_add_of_pos_right _ p)
    rw [lim] at l h
    exact ⟨J, l, δ, t, by linarith [corank l]⟩
  refine ⟨g, d.mono_right (Set.image_mono Set.subset_union_left), J, ?_⟩
  rw [𝓛.source, top_inf_eq]
  exact ⟨l, M.M.mono_err t (by linarith), by linarith [corank l, mul_pos u0 p]⟩

variable [Large L] {𝔈 : Algebraic R Θ} {φ : Lattices.Lat → ℝ} {ν : 𝔈.coeff.surf.Prim} {m : ℝ}

theorem compares_zero : Compares ℋ 𝔈 φ 0 0 := ⟨id, tendsto_id, fun _ l => eventually_mem_nhdsWithin.mono fun _ p _ _ _ _ _ _ =>
  ⟨fun _ => .univ, by simp, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by simpa using mul_nonpos_of_nonneg_of_nonpos (le_of_lt p) l.le⟩⟩

theorem compares {e : LogLeg → SitedFieldEmbedding 𝔈.coeff.k ℋ.K} {C : ℝ} (cuttingBlockFilter : HasKnives ν)
    (old : ∀ X : 𝔈.coeff.k.Sub Unit, ∀ ε > 0, ∃ θ > 0, ∀ᶠ t in Arithmetic.remote, ∀ ξ, ‖ξ - t‖ ≤ θ → excMod θ (e ξ X) (ℋ.old (𝔈.value X t 1)) ≤ ε)
    (twists : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ 𝒦 : Kinds fun Λ => -c * φ Λ, (∀ k, 1 - c ^ 2 ≤ 𝒦.n k) → ∀ᶠ k in atTop, ∀ t : LegTurn, t.2 = 0 → ∀ a, ∀ w > (0 : ℝ), letI s := Leg.exp (𝒦.logLeg k t)
      ∀ (K : Knife 𝔈.coeff (fun _ => a, w • ν)) B, (∀ z, On K.sites (B z)) → (ℋ.Q.leg s).Values ℋ.surface.g (fnOver S (legEmb S ℋ.f s) K.A) B →
        ∃ d ≥ K.σ * 𝒦.r k ^ 2 * ((1 - a) ^ 2 - ‖w • ν‖ ^ 2 + 2 * c * (w * m) - C * c ^ 2),
          Twist.Solves ℋ.frames (𝒦.kind k) K.sites (e (𝒦.logLeg k t) K.Γ) B K.η d) : Compares ℋ 𝔈 φ ν m := by
  obtain ⟨a, -, w, w0, K, C', cuttingBlockFilter⟩ := cuttingBlockFilter
  refine ⟨id, tendsto_id, fun x lt => ?_⟩
  have square : Tendsto (fun c : ℝ => 2 * c ^ 2) (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨(Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun c (_ : 0 < c) => Set.mem_Ioi.2 (by positivity)⟩
  filter_upwards [twists, square.eventually cuttingBlockFilter, Ioo_mem_nhdsGT one_pos, nhdsWithin_le_nhds
    (ContinuousAt.eventually_lt (f := fun _ => x) (g := fun c => m - C / (2 * w) * c - C' * 2 * c) (by fun_prop) (by fun_prop) (by simpa))]
    with c twists cuttingBlockFilter ⟨c0, c1⟩ (small : _ < _) 𝒦 θ slow mem _ _
  choose B _ values on using fun n k t =>
    (ℋ.generic.twist (.act S (.ofLegs 1 (.exp (𝒦.logLeg k t))))).exists_values_on (fnOver_mem S _ (K n).A) ((fnEmb S _).on (K n).on_A)
  obtain ⟨k₀, twists⟩ := eventually_atTop.1 (twists 𝒦 fun k => le_trans (by nlinarith [sq_nonneg c]) (slow.le_n k))
  have each (k) (big : k ≥ k₀) (p : ℕ × ℕ) (t : LegTurn) (z : t.2 = 0) : ∀ᶠ y in ℋ.frames.complete (𝒦.kind k), letI K := K p.1
      Bounded ℋ.surface.g K.sites (e (𝒦.logLeg k t) K.Γ) (B p.1 k t) ((𝒦.kind k).k + θ k) (2 ^ p.2 * 𝒦.r k ^ 2) (θ k * (ℋ.frames.dim (𝒦.kind k) (θ k) * rk K.Γ +
        ((2 ^ p.2 + 1) * K.η - K.σ * ((1 - a) ^ 2 - ‖w • ν‖ ^ 2 + 2 * w * (c * m - C / (2 * w) * c ^ 2))) * 𝒦.r k ^ 2)) y := by
    obtain ⟨d, l, h⟩ := twists k big t z a w w0 (K p.1) _ (on _ k t) (values _ k t)
    have := one_pos.trans_le (𝒦.one_le k); have := (mem k).1; have := (K p.1).pos.2
    filter_upwards [h.hull (Λ := 2 ^ p.2 * 𝒦.r k ^ 2) (ε := (K p.1).η * 𝒦.r k ^ 2) (mem k).1 (by positivity) (by positivity), ℋ.frames.eventually_holds _ one_pos]
      with y h ⟨v, i⟩
    refine ⟨v, i.le, fun o => (h o).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (mem k).1.le) v.unit_pos.le)⟩
    rw [Emb.rk_eq, show 2 * w * (c * m - C / (2 * w) * c ^ 2) = 2 * c * (w * m) - C * c ^ 2 by field_simp]; linarith
  let net (k) := (MeasureTheory.SimpleFunc.nearestPt (TopologicalSpace.denseSeq (Fin datum.d → ℝ)) k).map (·, (0 : Cls))
  refine ⟨_, fun k => eventually_imp_distrib_left.2 fun l : k ≥ k₀ => ((Set.finite_Iic (k, k)).prod (net k).finite_range).eventually_all.2 fun p m =>
    ℋ.frames.eventually_move ℋ.Q (each k l p.1 p.2 (m.2.elim fun _ e => congr($e.2).symm)), fun y late H v F M j vol 𝓛 main far β b => ?_⟩
  have turn : Tendsto (net · 𝓛.t.1) atTop (𝓝 𝓛.t) := (MeasureTheory.SimpleFunc.tendsto_nearestPt (TopologicalSpace.denseRange_denseSeq _ _)).prodMk_nhds <|
    tendsto_const_nhds_iff.2 (tendsto_nhds_unique (tendsto_nhds_of_eventually_eq main) 𝓛.tendsto_t.snd_nhds)
  have μ0 := inv_pos.2 M.Y.pos
  have upper := Descent.DegreeOneModuleWithFarModel.Bounds.le_dot (v := M.Y.unit⁻¹) (α := β)
    (W := { M with flat := ⟨_, _, 𝓛.flat, μ0, μ0.le, by rw [sq, mul_self_div_self]⟩ }) b
  obtain ⟨deg, nef, X, model, le⟩ := b
  have lower : v ≤ M.Y.unit⁻¹ := by rw [← one_div, le_div_iff₀' M.Y.pos]; exact 𝓛.unit_le
  have := cuttingBlockFilter M.K (M.far.comp j) M.Y M.M X _ _ (c * m - C / (2 * w) * c ^ 2) 𝓛.multiplies 𝓛.flat
    (abs_le.2 ⟨by linarith, by nlinarith only [upper, deg, dot_self β, nef.fst_nonneg 0, nef.fst_nonneg 1, sq_nonneg (β.1 0 - β.1 1), sq_nonneg c, sq_nonneg ‖β.2‖]⟩)
    model le (M.far.ground.change.nef nef) deg fun n => 𝓛.solved (mem · |>.1) _ _ (Γ := fun k => e (𝒦.logLeg k (net k 𝓛.t.1)) (K n).Γ) (fun _ => SitedFieldEmbedding.on _ (K n).on_Γ) ?_
      (on n · _) turn (values n · _) fun i => ((eventually_ge_atTop (max n i)).and (eventually_ge_atTop k₀)).mono fun k l =>
        by exact late k l.2 ((n, i), net k 𝓛.t.1) ⟨max_le_iff.1 l.1, _, rfl⟩
  · rw [Coeff.Hom.prim_comp, show (M.far.cl β).2 = M.far.prim β.2 from rfl, LinearIsometry.inner_map_map] at this
    linarith only [this, mul_le_mul_of_nonneg_left small.le c0.le]
  have : HasLim fun i => e (𝒦.logLeg (𝓛.k i) (net (𝓛.k i) 𝓛.t.1)) (K n).Γ := .of_on (K n).countable fun _ => SitedFieldEmbedding.on _ (K n).on_Γ
  have : HasLim fun i => 𝔈.value (K n).Γ (F.σ i) 1 := (𝔈.isFunction_fn _).sites.elim fun _ h => .of_on h.1 fun _ => h.2 ..
  refine lim_eq 𝓛.1 (far (K n).Γ) (fun _ => by simp only [Emb.rk_eq]) fun ε p => (old (K n).Γ ε p).imp fun θ ⟨p, h⟩ => ⟨p, ?_⟩
  filter_upwards [(Arithmetic.tendsto_remote.2 F.tendsto).eventually h, (𝓛.tendsto_r.log one_ne_zero).abs.eventually_le_const (u := θ) (by simpa),
    ((turn.comp 𝓛.tendsto_k).sub 𝓛.tendsto_t).norm.eventually_le_const (u := θ) (by simpa)] with i h l t
  exact h _ (max_le (by rwa [log_div (pow_pos (one_pos.trans_le (𝒦.one_le _)) 2).ne' (exp_ne_zero _), log_exp] at l) t)

end RankTwoForms.Same.Side
