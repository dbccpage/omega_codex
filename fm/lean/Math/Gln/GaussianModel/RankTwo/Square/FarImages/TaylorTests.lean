import Gln.GaussianModel.RankTwo.Square.FarImages.SectionsTaylorTests
import Gln.GaussianModel.RankTwo.Square.FunctionField.Basic

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Lin.Sub Filter Topology Set Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings]
  {F : Q.Factor} {P P' P'' : SubField L} {χ : Posn → ℝ} {δ δ' ε : ℝ} {ξ : Posn} {ℓ θ θ' h : ℝ} {N : ℕ} {U V X Y : L.Sub ι} {A B C : Posn → L.Sub ι} {S : Set Site}

theorem IsFn.exists_reads_at (a : Q.IsFn P A) (b : Q.IsFn P B) (k : Θ.field ≤ P) (d : 0 < δ) (p : 0 < θ) (ξ) :
    ∃ (F : Q.Factor) (χ ℓ h U V : _), P U ∧ P V ∧ F.Reads δ χ ξ ℓ θ h U A ∧ F.Reads δ χ ξ ℓ θ h V B := by
  obtain ⟨F, r⟩ := (a.exists_reads b k d).exists
  obtain ⟨ℓ, r⟩ := (r θ p).exists
  obtain ⟨h, r⟩ := r.exists
  exact ⟨F, (r ξ).imp fun _ r => ⟨ℓ, h, r⟩⟩

theorem IsFn.tendsto_taylor (a : Q.IsFn P A) (b : Q.IsFn P B) (p : 0 < θ) (ξ) (k : Θ.field ≤ P := by field_le) :
    Tendsto (fun x => Q.reductionRankModulo x θ (A (ξ + x.1.frob)) (B (ξ + x.1.frob))) (Q.hugeFor P) (𝓝 (Q.taylor θ ξ A B)) := by
  obtain ⟨c, t⟩ : ∃ c, Tendsto (fun x => Q.reductionRankModulo x θ (A (ξ + x.1.frob)) (B (ξ + x.1.frob))) (Q.hugeFor P) (𝓝 c) := by
    refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε e => ?_⟩)
    obtain ⟨F, χ, ℓ, h, U, V, u, v, r, s⟩ := a.exists_reads_at (δ := ε / 9) (θ := θ / exp ξ.1) b k (by positivity) (by positivity) ξ
    refine ⟨Metric.closedBall _ _, div_mul_cancel₀ θ (exp_ne_zero ξ.1) ▸ r.eventually s k u v, fun x m y n => ?_⟩
    exact (dist_triangle_right ..).trans_lt ((add_le_add m n).trans_lt (by linarith))
  rwa [taylor, (t.mono_left Q.huge_le).limUnder_eq]

theorem IsFn.tendsto_huge (a : Q.IsFn P A) (b : Q.IsFn P' B) (p : 0 < θ) (ξ) :
    Tendsto (fun x => Q.reductionRankModulo x θ (A (ξ + x.1.frob)) (B (ξ + x.1.frob))) Q.huge (𝓝 (Q.taylor θ ξ A B)) := a.toTop.tendsto_taylor b.toTop p ξ

theorem IsFn.tendsto_rk_huge (a : Q.IsFn P A) (ξ) : Tendsto (fun x : PrimePlace L => rk (A (ξ + x.1.frob))) Q.huge (𝓝 (grk A)) :=
  a.tendsto_rk.comp (Q.tendsto_leg ξ)

theorem IsFn.tendsto_taylor_prod (a : Q.IsFn P A) (b : Q.IsFn P B) (p : 0 < θ) (ξ) (k : Θ.field ≤ P := by field_le) :
    Tendsto (fun z : PrimePlace L × ℝ × Posn => Q.reductionRankModulo z.1 z.2.1 (A (z.2.2 + z.1.1.frob)) (B (z.2.2 + z.1.1.frob))) (Q.hugeFor P ×ˢ 𝓝 (θ, ξ))
      (𝓝 (Q.taylor θ ξ A B)) := by
  refine Metric.tendsto_nhds.2 fun ε e => ?_
  have e : 0 < ε / 4 := by positivity
  have near {A : Posn → L.Sub ι} (a : Q.IsFn P A) :
      ∀ᶠ z : PrimePlace L × ℝ × Posn in Q.hugeFor P ×ˢ 𝓝 (θ, ξ), dist (A (z.2.2 + z.1.1.frob)) (A (ξ + z.1.1.frob)) ≤ ε / 4 := by
    obtain ⟨δ, d, h⟩ := a.uniform e
    filter_upwards [((Q.tendsto_leg ξ).eventually h).prod_mk ((continuous_snd.tendsto (θ, ξ)).eventually (Metric.closedBall_mem_nhds _ d))] with z h
    exact h.1 _ (by rw [add_sub_add_right_eq_sub, ← dist_eq_norm]; exact h.2)
  have small {f : ℝ × Posn → ℝ} (c : ContinuousAt f (θ, ξ)) (z : f (θ, ξ) = 0) := (c.eventually_le_const (z ▸ e)).prod_inr (Q.hugeFor P)
  have n := p.ne'
  filter_upwards [near a, near b, (Metric.tendsto_nhds.1 (a.tendsto_taylor b p ξ) _ e).prod_inl _, ((continuous_fst.tendsto (θ, ξ)).eventually_const_lt p).prod_inr _,
    small (f := fun y => |y.1 - θ| / y.1 * Nat.card ι) (by fun_prop (disch := assumption)) (by simp),
    small (f := fun y => |θ - y.1| / θ * Nat.card ι) (by fun_prop) (by simp)] with ⟨x, τ, σ⟩ h₁ h₂ h₃ (q : 0 < τ) h₄ h₅
  have h₆ := Q.reductionRankModulo_le_add_depth (x := x) (A (ξ + x.1.frob)) (B (ξ + x.1.frob)) p.le q
  have h₇ := Q.reductionRankModulo_le_add_depth (x := x) (A (ξ + x.1.frob)) (B (ξ + x.1.frob)) q.le p
  have h₈ := abs_le.1 (Q.abs_reductionRankModulo_sub_le x τ (A (σ + x.1.frob)) (B (σ + x.1.frob)) (A (ξ + x.1.frob)) (B (ξ + x.1.frob)))
  grw [excess_le_rk₂, rk_le_card] at h₆ h₇
  rw [Real.dist_eq, abs_lt] at h₃ ⊢; dsimp only at *; constructor <;> linarith

theorem IsFn.continuousAt_taylor (a : Q.IsFn P A) (b : Q.IsFn P' B) (p : 0 < θ) (ξ) : ContinuousAt (fun y : ℝ × Posn => Q.taylor y.1 y.2 A B) (θ, ξ) := by
  refine (closed_nhds_basis _).tendsto_right_iff.2 fun s ⟨m, c⟩ => ?_
  filter_upwards [(tendsto_prod_swap.eventually ((a.toTop.tendsto_taylor_prod b.toTop p ξ).eventually_mem m)).curry,
    (continuous_fst.tendsto (θ, ξ)).eventually_const_lt p] with y h q
  exact c.mem_of_tendsto (a.tendsto_huge b q y.2) h

theorem IsFn.continuous_taylor (a : Q.IsFn P A) (b : Q.IsFn P' B) (p : 0 < θ) : Continuous (Q.taylor θ · A B) :=
  continuous_iff_continuousAt.2 fun ξ => (a.continuousAt_taylor b p ξ).comp (f := Prod.mk θ) (by fun_prop)

theorem Factor.Reads.taylor (r : F.Reads δ χ ξ ℓ θ h U A) (s : F.Reads δ χ ξ ℓ θ h V B) (a : Q.IsFn P A) (b : Q.IsFn P' B) :
    dist (Q.taylor (θ * exp ξ.1) ξ A B) (F.jetsOver χ (strip ξ ℓ θ) U V) ≤ 4 * δ :=
  have ⟨_, _, t, _⟩ := r.scales
  le_of_tendsto ((a.tendsto_huge b (mul_pos t.thick (exp_pos ξ.1)) ξ).dist tendsto_const_nhds) (r.eventually (P := ⊤) s le_top trivial trivial)

theorem Factor.Follows.taylor (u : F.Follows δ U A) (v : F.Follows δ' V B) (a : Q.IsFn P A) (b : Q.IsFn P' B) (oa : ∀ t, On F.sitesᶜ (A t))
    (ob : ∀ t, On F.sitesᶜ (B t)) (e : 0 < ε) : ∀ᶠ ℓ in 𝓝[>] 0, ∀ ξ θ, 0 < θ → ℓ * θ < F.width →
    Q.taylor (θ * exp ξ.1) ξ A B - F.jets (strip ξ ℓ θ) U V ∈
      Icc (F.jets (strip ξ ℓ θ) V ⊥ - grk B - (δ + δ' + ε)) (grk A - F.jets (strip ξ ℓ θ) U ⊥ + (δ + δ' + ε)) := by
  obtain ⟨η, ⟨e, half⟩, l : _ ≤ _⟩ := (Eventually.and (Ioc_mem_nhdsGT one_half_pos) (nhdsWithin_le_nhds
    (((continuous_const_mul (5 * Nat.card ι + 1 : ℝ)).tendsto' 0 0 (by simp)).eventually_le_const e))).exists
  filter_upwards [(u.traces oa).curry, (v.traces ob).curry, eventually_short e] with ℓ u v m ξ θ p w
  obtain ⟨h, u, v, k, w⟩ := (u.and <| v.and <| .and (Ioc_mem_nhdsGT (mul_pos e p)) <| nhdsWithin_le_nhds <|
    (Continuous.tendsto' (f := fun h => ℓ * (θ + h)) (by fun_prop) 0 _ (by simp)).eventually_le_const w).exists
  have s : F.Scales η 0 ℓ θ h ⌈θ / (η * h)⌉₊ := ⟨.zero, half, m.1, m.2, k.1, k.2, (div_le_iff₀' (mul_pos e k.1)).1 (Nat.le_ceil _), by simpa⟩
  have r := s.eventually (P := ⊤) le_top trivial trivial (u 0 .zero) (v 0 .zero) ξ
  simp only [K_zero, pow_top, inf_top_eq, jetsOver_zero] at r
  have t := (a.tendsto_huge b (mul_pos p (exp_pos ξ.1)) ξ).sub_const (F.jets (strip ξ ℓ θ) U V)
  exact ⟨le_of_tendsto_of_tendsto (((b.tendsto_rk_huge ξ).const_sub _).sub_const _) t (r.mono fun _ h => le_trans (by dsimp only; gcongr) h.1),
    le_of_tendsto_of_tendsto t (((a.tendsto_rk_huge ξ).sub_const _).add_const _) (r.mono fun _ h => h.2.trans (by dsimp only; gcongr))⟩

omit [Sheaves L] [Places L] [Q.Crossings] in
private theorem genericRank_const : grk (fun _ => X) = rk X := tendsto_const_nhds.limUnder_eq

theorem Factor.Follows.jets_le_taylor (u : F.Follows δ U A) (a : Q.IsFn P A) (o : ∀ t, On F.sitesᶜ (A t)) (e : 0 < ε) :
    ∀ᶠ ℓ in 𝓝[>] 0, ∀ ξ θ X, 0 < θ → ℓ * θ < F.width → On F.sitesᶜ X → F.jets (strip ξ ℓ θ) U X ≤ δ + ε + Q.taylor (θ * exp ξ.1) ξ A fun _ => X := by
  obtain ⟨η, ⟨e, half⟩, l : _ ≤ _⟩ := (Eventually.and (Ioc_mem_nhdsGT one_half_pos) (nhdsWithin_le_nhds
    (((continuous_const_mul (5 * Nat.card ι + 1 : ℝ)).tendsto' 0 0 (by simp)).eventually_le_const e))).exists
  filter_upwards [(u.traces o).curry, eventually_short e] with ℓ u m ξ θ X p w x
  have j := F.jets_off_bot (profile_strip (ξ := ξ) (ℓ := ℓ) p.le) (mass_strip m.1.le ▸ mul_pos m.1 p) (mass_strip m.1.le ▸ w.le) x
  obtain ⟨h, u, k, w⟩ := (u.and <| .and (Ioc_mem_nhdsGT (mul_pos e p)) <| nhdsWithin_le_nhds <|
    (Continuous.tendsto' (f := fun h => ℓ * (θ + h)) (by fun_prop) 0 _ (by simp)).eventually_le_const w).exists
  have s : F.Scales η 0 ℓ θ h ⌈θ / (η * h)⌉₊ := ⟨.zero, half, m.1, m.2, k.1, k.2, (div_le_iff₀' (mul_pos e k.1)).1 (Nat.le_ceil _), by simpa⟩
  have r := s.eventually (P := ⊤) (δ' := 0) (V := X) (B := fun _ => X) le_top trivial trivial (u 0 .zero) ⟨fun _ => x, by simp, by simp⟩ ξ
  simp only [K_zero, pow_top, inf_top_eq, jetsOver_zero, j] at r
  exact ge_of_tendsto ((a.tendsto_huge (.const (P := ⊤) trivial) (mul_pos p (exp_pos ξ.1)) ξ).const_add _) (r.mono fun _ h => by linarith [h.1])

theorem IsFn.taylor_deep (a : Q.IsFn P A) (b : Q.IsFn P' B) (ξ) : Tendsto (Q.taylor · ξ A B) atTop (𝓝 (genericExcess A B)) := by
  refine tendsto_order.2 ⟨fun r l => ?_, fun r l => (eventually_gt_atTop 0).mono fun θ p => l.trans_le' <|
    le_of_tendsto_of_tendsto' (a.tendsto_huge b p ξ) ((a.tendsto_excess₂ b).comp (Q.tendsto_leg ξ)) fun _ => reductionRankModulo_le_excess ..⟩
  obtain ⟨δ, ⟨d, one⟩, l : _ < _⟩ := (Eventually.and (Ioo_mem_nhdsGT one_pos) (nhdsWithin_le_nhds
    (((continuous_const_mul (Nat.card ι + 8 : ℝ)).tendsto' 0 0 (by simp)).eventually_lt_const (sub_pos.2 l)))).exists
  obtain ⟨F, ⟨U, -, ru, u⟩, ⟨V, -, rv, v⟩, oa, ob⟩ :=
    (((a.toTop.hasSections le_top).out _ d).and <| ((b.toTop.hasSections le_top).out _ d).and <| (Q.wide_off a.sites).and (Q.wide_off b.sites)).exists
  have w := F.width_pos; have one := sub_pos.2 one
  have t : Tendsto (fun θ => (1 - δ) * F.width * exp ξ.1 / θ) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_id.const_div_atTop _, (eventually_gt_atTop 0).mono fun θ p => mem_Ioi.2 (by positivity)⟩
  filter_upwards [t.eventually (u.taylor v a b oa ob d), eventually_gt_atTop 0] with θ h p
  have e : (1 - δ) * F.width * exp ξ.1 / θ * (θ / exp ξ.1) = (1 - δ) * F.width := by field_simp
  have h := (h ξ (θ / exp ξ.1) (by positivity) (by nlinarith)).1
  have q := profile_strip (ξ := ξ) (ℓ := (1 - δ) * F.width * exp ξ.1 / θ) (h := θ / exp ξ.1) (by positivity)
  rw [← mass_strip (ξ := ξ) (by positivity)] at e; rw [div_mul_cancel₀ _ (exp_ne_zero ξ.1), F.jets_eq_sub U V] at h
  generalize strip ξ _ _ = ψ at *
  have h₁ : rk (F.K ψ) = δ := mul_left_cancel₀ w.ne' (by rw [F.rk_K q (by nlinarith), e]; ring)
  have h₂ : exc (U ⊔ V) ((F.K ψ).pow ι) ≤ F.jets ψ (U ⊔ V) ⊥ := by
    rw [Factor.jets, bot_sup_eq, e, le_div_iff₀' (by positivity)]; exact mul_le_mul_of_nonneg_right (by nlinarith) (by simp)
  have h₃ := rk_le_rk_add_excess (U ⊔ V) ((F.K ψ).pow ι); rw [rk_pow, h₁] at h₃
  have h₄ : genericExcess A B ≤ rk U - rk (U ⊓ V) + 4 * δ := le_of_tendsto (a.tendsto_excess₂ b) <| by
    filter_upwards [ru, (u.inf oa v ob).eventually_rk_le (fun t => Class.inf _ (oa t) (ob t)) d] with t _ _; rw [excess_eq_rank_sub_rank_inf₂]; linarith
  linarith [le_of_tendsto b.tendsto_rk rv, rk_sup_add_inf U V]

theorem IsFn.taylor_emb (a : Q.IsFn P A) (b : Q.IsFn P B) (ma : ∀ t, P (A t)) (mb : ∀ t, P (B t)) (σ : PartialFieldEmb P L) (k : Θ.field ≤ P)
    (fix : ∀ X : L.Sub Unit, Θ.field X → σ X = X) (p : 0 < θ) (ξ) : Q.taylor θ ξ (fun t => σ (A t)) (fun t => σ (B t)) = Q.taylor θ ξ A B := by
  refine Tendsto.limUnder_eq (Metric.tendsto_nhds.2 fun ε e => ?_)
  obtain ⟨F, χ, ℓ, h, U, V, u, v, r, s⟩ := a.exists_reads_at (δ := ε / 9) (θ := θ / exp ξ.1) b k (by positivity) (by positivity) ξ
  have m φ : P ((F.K φ).pow ι) := P.pow (k (F.K_mem φ))
  have f φ : σ ((F.K φ).pow ι) = (F.K φ).pow ι := (σ.map_pow (k (F.K_mem φ))).trans (congrArg _ (fix _ (F.K_mem φ)))
  have j {U V : L.Sub ι} (u : P U) (v : P V) ψ : F.jetsOver χ ψ (σ U) (σ V) = F.jetsOver χ ψ U V := by
    rw [Factor.jetsOver, ← f, ← σ.map_sup v (m _), σ.exc_apply_apply u (P.sup v (m _))]; rfl
  have t {U} {A : Posn → L.Sub ι} (u : P U) (a : ∀ t, P (A t)) (r : F.Reads (ε / 9) χ ξ ℓ (θ / exp ξ.1) h U A) :
      F.Reads (ε / 9) χ ξ ℓ (θ / exp ξ.1) h (σ U) fun t => σ (A t) :=
    ⟨⟨fun t => σ.on (a t) (r.off t), f χ ▸ σ.mono u (m _) r.le, by simpa only [j u (a _)] using r.near⟩, r.scales,
      by simpa only [σ.map_bot (ι := ι) ▸ j u P.bot, σ.rk_eq (a _)] using r.fills⟩
  have := r.taylor s a b
  filter_upwards [(t u ma r).eventually (P := ⊤) (t v mb s) le_top trivial trivial] with x h
  rw [div_mul_cancel₀ _ (exp_ne_zero ξ.1)] at h this; rw [j u v] at h
  exact (dist_triangle_right ..).trans_lt ((add_le_add h this).trans_lt (by linarith))

variable (Q) in
theorem taylor_const (p : 0 < θ) (X Y : L.Sub ι) : Q.taylor θ ξ (fun _ => X) (fun _ => Y) = exc X Y :=
  (Q.tendsto_reductionRankModulo (P := ⊤) trivial trivial p).limUnder_eq

variable (Q) in
@[simp] theorem taylor_perm (g) (A B : Posn → L.Sub ι) : Q.taylor θ ξ (fun t => perm g (A t)) (fun t => perm g (B t)) = Q.taylor θ ξ A B := by
  simp [taylor]

variable (Q) in
theorem taylor_add_const (s) (A B : Posn → L.Sub ι) : Q.taylor θ ξ (fun t => A (t + s)) (fun t => B (t + s)) = Q.taylor θ (ξ + s) A B := by
  simp only [taylor, add_right_comm]

variable (Q) in
theorem taylor_of_le (l : ∀ t, A t ≤ B t) : Q.taylor θ ξ A B = 0 := by simp only [taylor, Q.reductionRankModulo_of_le _ _ (l _)]; exact tendsto_const_nhds.limUnder_eq

namespace IsFn
variable (a : Q.IsFn P A) (b : Q.IsFn P' B) (p : 0 < θ)
include a b p

theorem taylor_nonneg : 0 ≤ Q.taylor θ ξ A B := ge_of_tendsto' (a.tendsto_huge b p ξ) (by simp)

theorem taylor_le_genericExcess : Q.taylor θ ξ A B ≤ genericExcess A B :=
  le_of_tendsto_of_tendsto' (a.tendsto_huge b p ξ) ((a.tendsto_excess₂ b).comp (Q.tendsto_leg ξ)) fun _ => reductionRankModulo_le_excess ..

theorem taylor_le (h : ∀ᶠ t in cocompact Posn, exc (A t) (B t) ≤ ε) : Q.taylor θ ξ A B ≤ ε := (a.taylor_le_genericExcess b p).trans (le_of_tendsto (a.tendsto_excess₂ b) h)

theorem taylor_le_card : Q.taylor θ ξ A B ≤ Nat.card ι := le_of_tendsto' (a.tendsto_huge b p ξ) fun _ => reductionRankModulo_le_card ..

theorem taylor_mono_depth (l : θ ≤ θ') : Q.taylor θ ξ A B ≤ Q.taylor θ' ξ A B :=
  le_of_tendsto_of_tendsto' (a.tendsto_huge b p ξ) (a.tendsto_huge b (p.trans_le l) ξ) fun _ => Q.reductionRankModulo_mono_depth _ _ l

theorem taylor_le_add_depth (q : 0 < θ') : Q.taylor θ' ξ A B ≤ Q.taylor θ ξ A B + |θ' - θ| / θ' * genericExcess A B :=
  le_of_tendsto_of_tendsto' (a.tendsto_huge b q ξ) ((a.tendsto_huge b p ξ).add (((a.tendsto_excess₂ b).comp (Q.tendsto_leg ξ)).const_mul _))
    fun _ => Q.reductionRankModulo_le_add_depth _ _ p.le q

theorem taylor_swap : Q.taylor θ ξ B A = Q.taylor θ ξ A B + grk B - grk A :=
  tendsto_nhds_unique_of_eventuallyEq (b.tendsto_huge a p ξ) (((a.tendsto_huge b p ξ).add (b.tendsto_rk_huge ξ)).sub (a.tendsto_rk_huge ξ))
    (Q.eventually_unit.mono fun _ u => Q.reductionRankModulo_swap _ _ u p)

theorem taylor_triangle (c : Q.IsFn P'' C) : Q.taylor θ ξ A C ≤ Q.taylor θ ξ A B + Q.taylor θ ξ B C :=
  le_of_tendsto_of_tendsto' (a.tendsto_huge c p ξ) ((a.tendsto_huge b p ξ).add (b.tendsto_huge c p ξ)) fun _ => reductionRankModulo_triangle ..

theorem taylor_mono {A' B' : Posn → L.Sub ι} (a' : Q.IsFn ⊤ A') (b' : Q.IsFn ⊤ B') (l : ∀ t, A t ≤ A' t) (k : ∀ t, B' t ≤ B t) :
    Q.taylor θ ξ A B ≤ Q.taylor θ ξ A' B' :=
  le_of_tendsto_of_tendsto' (a.tendsto_huge b p ξ) (a'.tendsto_huge b' p ξ) fun _ => Q.reductionRankModulo_mono _ _ (l _) (k _)

theorem taylor_prod {A' B' : Posn → L.Sub κ} (a' : Q.IsFn ⊤ A') (b' : Q.IsFn ⊤ B') :
    Q.taylor θ ξ (fun t => (A t).prod (A' t)) (fun t => (B t).prod (B' t)) = Q.taylor θ ξ A B + Q.taylor θ ξ A' B' :=
  Tendsto.limUnder_eq (by simpa using (a.tendsto_huge b p ξ).add (a'.tendsto_huge b' p ξ))

theorem taylor_sup_pow {K : Posn → L.Sub Unit} (k : Q.IsFn P'' K) (oa : ∀ t, On Sᶜ (A t)) (ob : ∀ t, On Sᶜ (B t)) (o : ∀ t, On S (K t)) :
    Q.taylor θ ξ (fun t => A t ⊔ (K t).pow ι) (fun t => B t ⊔ (K t).pow ι) = (1 - grk K) * Q.taylor θ ξ A B :=
  Tendsto.limUnder_eq (by simpa only [Q.reductionRankModulo_sup_pow _ _ (oa _) (ob _) (o _)] using ((k.tendsto_rk_huge ξ).const_sub 1).mul (a.tendsto_huge b p ξ))

theorem taylor_inf_pow {K : Posn → L.Sub Unit} (k : Q.IsFn P'' K) (oa : ∀ t, On Sᶜ (A t)) (ob : ∀ t, On Sᶜ (B t)) (o : ∀ t, On S (K t)) :
    Q.taylor θ ξ (fun t => A t ⊓ (K t).pow ι) (fun t => B t ⊓ (K t).pow ι) = grk K * Q.taylor θ ξ A B :=
  Tendsto.limUnder_eq (by simpa only [Q.reductionRankModulo_inf_pow _ _ (oa _) (ob _) (o _)] using (k.tendsto_rk_huge ξ).mul (a.tendsto_huge b p ξ))

omit b

theorem taylor_sup_le (X Y) : Q.taylor θ ξ (fun _ => X ⊔ Y) A ≤ Q.taylor θ ξ (fun _ => X) A + Q.taylor θ ξ (fun _ => Y) A :=
  have t (X : L.Sub ι) := (IsFn.const (P := ⊤) (X := X) trivial).tendsto_huge a p ξ
  (le_of_tendsto_of_tendsto' (t _) (((t X).add (t Y)).add (Q.tendsto_loss (P := ⊤) trivial trivial p)) fun _ => reductionRankModulo_sup_le ..).trans_eq (add_zero _)

theorem taylor_inf_le (X Y) : (Q.taylor θ ξ A fun _ => X ⊓ Y) ≤ (Q.taylor θ ξ A fun _ => X) + Q.taylor θ ξ A fun _ => Y :=
  have t (X : L.Sub ι) := a.tendsto_huge (.const (P := ⊤) (X := X) trivial) p ξ
  (le_of_tendsto_of_tendsto' (t _) (((t X).add (t Y)).add (Q.tendsto_loss (P := ⊤) trivial trivial p)) fun _ => reductionRankModulo_inf_le ..).trans_eq (add_zero _)

theorem taylor_map_le (f : Mat ι κ) (X : L.Sub ι) : (Q.taylor θ ξ (fun _ => X.map f) fun t => (A t).map f) ≤ Q.taylor θ ξ (fun _ => X) A :=
  (le_of_tendsto_of_tendsto' ((IsFn.const (P := ⊤) trivial).tendsto_huge (a.toTop.map f) p ξ)
    (((IsFn.const (P := ⊤) trivial).tendsto_huge a p ξ).add (Q.tendsto_loss (P := ⊤) trivial trivial p)) fun _ => reductionRankModulo_map_le ..).trans_eq (add_zero _)

omit p
variable (q : 0 < h)
include q

theorem drift_nonneg (t) : 0 ≤ Q.drift h A t :=
  have c := IsFn.const (Q := Q) (P := ⊤) (X := A t) trivial
  add_nonneg (a.taylor_nonneg c (by positivity)) (c.taylor_nonneg a (by positivity))

theorem drift_mono {h'} (l : h ≤ h') (t) : Q.drift h A t ≤ Q.drift h' A t :=
  have c := IsFn.const (Q := Q) (P := ⊤) (X := A t) trivial
  add_le_add (a.taylor_mono_depth c (by positivity) (by gcongr)) (c.taylor_mono_depth a (by positivity) (by gcongr))

theorem drift_eq (t) : Q.drift h A t = 2 * (Q.taylor (h * exp t.1) t A fun _ => A t) + rk (A t) - grk A := by
  rw [drift, a.taylor_swap (.const (P := ⊤) trivial) (by positivity), genericRank_const]; ring

end IsFn
end RankTwoForms.Square
