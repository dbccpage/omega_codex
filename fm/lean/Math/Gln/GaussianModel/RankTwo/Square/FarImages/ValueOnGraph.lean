import Gln.GaussianModel.RankTwo.Square.FarImages.TaylorTests
import Gln.GaussianModel.MaassForms.RichFields.AmbientField
import Gln.GaussianModel.MaassForms.RichFields.CauchyCriterion
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
import Gln.GaussianModel.MaassForms.RichFields.Point

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Lin.Sub Filter Topology Set Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings]
  {P P' P'' : SubField L} {δ ε : ℝ} {ξ : Posn} {θ h : ℝ} {X : L.Sub ι} {A B C : Posn → L.Sub ι} {S : Set Site}

variable (Q) in
def taylorDist (θ : ℝ) (ξ : Posn) (A B : Posn → L.Sub ι) : ℝ := Q.taylor θ ξ A B + Q.taylor θ ξ B A

theorem taylorDist_comm (A B : Posn → L.Sub ι) : Q.taylorDist θ ξ A B = Q.taylorDist θ ξ B A := add_comm ..

theorem taylorDist_const (p : 0 < θ) (X Y : L.Sub ι) : Q.taylorDist θ ξ (fun _ => X) (fun _ => Y) = dist X Y := by
  simp only [taylorDist, Q.taylor_const p, dist_eq_excess_add_excess]

omit [Q.Crossings] in
private theorem fn (X : L.Sub ι) : Q.IsFn ⊤ fun _ => X := .const trivial

omit [Sheaves L] [Places L] [Q.Crossings] in
private theorem genericRank_const : grk (fun _ => X) = rk X := tendsto_const_nhds.limUnder_eq

theorem IsFn.taylorDist_triangle (a : Q.IsFn P A) (b : Q.IsFn P' B) (c : Q.IsFn P'' C) (p : 0 < θ) :
    Q.taylorDist θ ξ A C ≤ Q.taylorDist θ ξ A B + Q.taylorDist θ ξ B C := by
  unfold taylorDist; linarith [a.taylor_triangle (ξ := ξ) b p c, c.taylor_triangle (ξ := ξ) b p a]

theorem IsFn.dist_le_taylorDist (a : Q.IsFn P A) (p : 0 < θ) (ξ X Y) : dist X Y ≤ Q.taylorDist θ ξ A (fun _ => X) + Q.taylorDist θ ξ A fun _ => Y := by
  grw [← Q.taylorDist_const (ξ := ξ) p, (fn X).taylorDist_triangle a (fn Y) p, taylorDist_comm]

theorem IsFn.taylorDist_le_add (a : Q.IsFn P A) (p : 0 < θ) (ξ X Y) : Q.taylorDist θ ξ A (fun _ => Y) ≤ Q.taylorDist θ ξ A (fun _ => X) + dist X Y := by
  grw [a.taylorDist_triangle (fn X) (fn Y) p, taylorDist_const p]

theorem IsFn.taylorDist_sup_pow (a : Q.IsFn P A) (p : 0 < θ) (ξ S) {K : L.Sub Unit} (oa : ∀ t, On Sᶜ (A t)) (x : On Sᶜ X) (o : On S K) :
    Q.taylorDist θ ξ (fun t => A t ⊔ K.pow ι) (fun _ => X ⊔ K.pow ι) = (1 - rk K) * Q.taylorDist θ ξ A fun _ => X := by
  rw [taylorDist, a.taylor_sup_pow (fn X) p (fn K) oa (fun _ => x) fun _ => o, (fn X).taylor_sup_pow a p (fn K) (fun _ => x) oa fun _ => o,
    genericRank_const, taylorDist, mul_add]

variable (Q) in
theorem loss_pow {x : PrimePlace L} {K : L.Sub Unit} (u : 0 < Q.unit x) (p : 0 < θ) (i : Indep X K) : Q.loss x θ X (K.pow ι) = 0 := by
  refine (sub_nonpos.2 (le_trans ?_ (Q.excess_val_le_reductionRankModulo _ _ u p))).antisymm (loss_nonneg ..)
  rw [Lax.map_pow, exc_pow_eq_rk_mul_one_sub i, exc_pow_eq_rk_mul_one_sub (X := val x.2 X) (Q := val x.2 K) ((point x.2).indep i)]; simp

variable [HasCopies L]

theorem IsFn.exists_near_quotient (a : Q.IsFn P A) (k : Θ.field ≤ P) (c : S.Countable) (oa : ∀ t, On S (A t)) (d : 0 < δ) (ξ) :
    ∃ θ > 0, ∃ K J, Θ.field K ∧ On Sᶜ K ∧ rk K < 1 ∧ P J ∧
    Q.taylorDist θ ξ (fun t => A t ⊔ K.pow ι) (fun _ => J ⊔ K.pow ι) ≤ 6 * δ * (1 - rk K) := by
  obtain ⟨F, ⟨U, u, ru, f⟩, o, s⟩ := (((a.hasSections k).out _ d).and <| (Q.wide_off a.sites).and (q := fun F : Q.Factor => Disjoint S F.sites)
    ⟨0, S, c, fun _ _ h => h⟩).exists
  have w := F.width_pos
  have small {f : ℝ → ℝ} {c} (z : f 0 < c) (k : Continuous f) : ∀ᶠ ℓ in 𝓝[>] 0, f ℓ ≤ c := nhdsWithin_le_nhds ((k.tendsto 0).eventually_le_const z)
  obtain ⟨h, f, p : 0 < h, w₁, w₂⟩ := ((f.traces o).diag_of_prod.and <| eventually_mem_nhdsWithin.and <|
    (small (f := fun h => 2 * (h * (h / 2))) (by simpa) (by fun_prop) (c := F.width)).and
    (small (f := fun h => 2 * Nat.card ι * (h * (h / 2)) / F.width) (c := δ) (by simpa) (by fun_prop))).exists
  have m := mass_strip (ξ := ξ) (h := h / 2) p.le
  have q := profile_strip (ξ := ξ) (ℓ := h) (half_pos p).le
  obtain ⟨χ, x, w₃, r⟩ := m ▸ F.exists_layer U q (by rw [m]; positivity) (m ▸ w₁)
  obtain ⟨C, mC, oC, compl⟩ := (rich Θ.constants_le).exists_isCompl_off (Maass.exchangeable_of_constants_le Θ.constants_le (F.K χ)) c (On.compl (F.on_K _) s)
  have l := F.K_add_le_left x q
  have ρ := F.width_mul_excess_kernel_add x q (by rw [m]; nlinarith)
  obtain ⟨K, hK⟩ : ∃ K, K = F.K (χ + strip ξ h (h / 2)) ⊔ C := ⟨_, rfl⟩
  have i : K ⊓ F.K χ = F.K (χ + strip ξ h (h / 2)) := by rw [hK, sup_inf_assoc_of_le _ l, compl.symm.inf_eq_bot, sup_bot_eq]
  replace ρ : F.width * (1 - rk K) = h * (h / 2) := by
    rw [← m, ← ρ, ← i, excess_of_ge₂ inf_le_right, inf_comm, ← excess_eq_rank_sub_rank_inf₂, exc, hK, sup_left_comm, compl.sup_eq_top]; simp
  have θ : 0 < (h - h / 2) * exp ξ.1 := mul_pos (by linarith) (exp_pos ξ.1)
  have b := a.toTop.sup (fn (K.pow ι))
  have oK : On Sᶜ K := hK ▸ Class.sup _ (On.compl (F.on_K _) s) oC
  refine ⟨_, θ, K, U ⊓ (F.K χ).pow ι, hK ▸ Class.sup _ (F.K_mem _) mC, oK, by nlinarith, P.inf u (P.pow (k (F.K_mem _))), ?_⟩
  have h₁ : (F.width * Q.taylor ((h - h / 2) * exp ξ.1) ξ (fun _ => U ⊓ (F.K χ).pow ι) fun t => A t ⊔ K.pow ι) ≤ δ * (h * h) := by
    refine le_of_tendsto (((fn _).tendsto_huge b θ ξ).const_mul _) ?_
    filter_upwards [Q.eventually_unit, (Q.tendsto_leg ξ).eventually (f χ x).near] with y u n
    have v := F.reductionRankModulo_strips (ξ := ξ + y.1.frob) (t := ξ) (ℓ := h) (n := -1) u (by simp) x (half_pos p).le (half_le_self p.le)
    rw [min_eq_right (by simp [(log_prime_pos _).le])] at v
    rw [Factor.jetsOver, mass_strip p.le, div_le_iff₀ (by positivity)] at n
    grw [Q.reductionRankModulo_triangle _ _ _ (A (ξ + y.1.frob) ⊔ (F.K (χ + strip (ξ + y.1.frob) h h)).pow ι), reductionRankModulo_sup_le, Q.loss_pow u θ (F.indep_K (o _) _),
      Q.reductionRankModulo_le_excess _ _ (U ⊓ _), Q.reductionRankModulo_of_le (X := A _) _ _ le_sup_left,
      Q.reductionRankModulo_mono _ _ le_rfl (le_sup_of_le_right (a := A (ξ + y.1.frob)) (pow_mono (κ := ι) (le_sup_left.trans hK.ge))), reductionRankModulo_pow, v]
    simpa using n
  have h₂ : grk (fun t => A t ⊔ K.pow ι) = Nat.card ι * rk K + grk A * (1 - rk K) := tendsto_nhds_unique b.tendsto_rk <| by
    simpa only [rk_sup_pow (On.indep_compl (oa _) oK)] using (a.tendsto_rk.mul_const _).const_add _
  have h₃ : exc (U ⊓ (F.K χ).pow ι) ((F.K (χ + strip ξ h (h / 2))).pow ι) = rk (U ⊓ (F.K χ).pow ι ⊔ K.pow ι) - Nat.card ι * rk K := by
    rw [← rk_pow, ← exc, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← i, pow_inf]; congr 2; order
  rw [Factor.jetsOver, bot_sup_eq, h₃, m, le_div_iff₀ (by positivity)] at r
  grw [taylorDist, (fn _).taylor_swap b θ, b.taylor_sup_le θ, Q.taylor_of_le (A := fun _ => K.pow ι) fun _ => le_sup_right, genericRank_const, h₂]
  apply le_of_mul_le_mul_left _ w
  linear_combination 2 * h₁ + r + (grk A - 6 * δ) * ρ + h * (h / 2) * (w₂ + le_of_tendsto a.tendsto_rk ru)

theorem IsFn.exists_near_const (a : Q.IsFn P A) (k : Θ.field ≤ P) (d : 0 < δ) (ξ) : ∃ θ > 0, ∃ X, P X ∧ Q.taylorDist θ ξ A (fun _ => X) ≤ 18 * δ := by
  obtain ⟨S, cS, oa⟩ := a.sites
  obtain ⟨θ, p, K, U, m, oK, r, u, h⟩ := a.exists_near_quotient k cS oa d ξ
  have l : K.pow ι ≤ U ⊔ K.pow ι := le_sup_right
  have j := P.sup u (P.pow (k m)); generalize U ⊔ K.pow ι = J at h l j
  obtain ⟨T, cT, s, oK, oJ⟩ : ∃ T : Set Site, T.Countable ∧ Disjoint S T ∧ On T K ∧ On (S ∪ T) J := by
    obtain ⟨T, c, o⟩ := exists_on K
    obtain ⟨T', c', o'⟩ := exists_on J
    exact ⟨(T ∪ T') \ S, (c.union c').mono sdiff_le, disjoint_sdiff_right, On.inter (On.inl o) oK, On.mono o' (by grind)⟩
  obtain ⟨g, fix, fresh⟩ := exists_copy cS cT (cS.union cT) s
  obtain ⟨c, i, new⟩ := (rich Θ.constants_le).exists_cancel (Maass.exchangeable_of_constants_le Θ.constants_le K) (Class.top _)
    (lt_top_iff_ne_top.2 fun e => by simp [e] at r) cT oK (Class.top _) (cS.union (cT.image g))
  have oK' := On.image oK g; have oJ' := On.copy oJ fix
  have ρ := sub_pos.2 r; have s' := c.disjoint
  have b (K : L.Sub Unit) := a.toTop.sup (fn (K.pow ι))
  have h' : Q.taylorDist θ ξ (fun t => A t ⊔ (perm g K).pow ι) (fun _ => perm g J) ≤ 6 * δ * (1 - rk K) := by
    rw [taylorDist, ← Q.taylor_perm g, ← Q.taylor_perm g fun _ => J] at h; simpa [taylorDist, On.fixed (oa _) fix, -taylor_perm] using h
  have h₁ := ((b K).sup (fn ((perm g K).pow ι))).dist_le_taylorDist p ξ (perm g J ⊔ K.pow ι) (J ⊔ (perm g K).pow ι)
  rw [(b K).taylorDist_sup_pow p ξ (g '' T) (fun t => by sites [oa t]) (by sites) oK'] at h₁
  simp only [sup_right_comm (A _) (K.pow ι)] at h₁
  grw [(b _).taylorDist_sup_pow p ξ T (fun t => by sites [oa t]) (by sites) oK, Emb.rk_eq, h, h'] at h₁
  have h₂ := c.dist_down_off (X := J ⊔ (perm g K).pow ι) (Y := perm g J) (by sites) (by sites)
  rw [c.down_sup_off (by sites) (by sites) (by simp), pow_top, inf_top_eq, inf_top_eq, sup_eq_left.2 (le_sup_of_le_left l), dist_comm,
    dist_comm (J ⊔ _), show rk (⊤ : L.Sub Unit) = 1 by simp, eq_div_iff ρ.ne'] at h₂
  have h₃ := (b (perm g K)).taylorDist_le_add p ξ (perm g J) (c.down J ⊔ (perm g K).pow ι)
  rw [a.taylorDist_sup_pow p ξ (g '' T) (fun t => by sites [oa t]) (by sites [c.on_down oJ]) oK', Emb.rk_eq] at h₃
  refine ⟨θ, p, c.down J, (i.mono k).down (k m) j, le_of_mul_le_mul_left ?_ (mul_pos ρ ρ)⟩
  linear_combination h₁ + h₂ + (1 - rk K) * (h₃ + h')

theorem IsFn.exists_value (a : Q.IsFn P A) (k : Θ.field ≤ P) (ξ) : ∃ X, P X ∧ Tendsto (fun θ => Q.taylorDist θ ξ A fun _ => X) (𝓝[>] 0) (𝓝 0) := by
  choose θ p X m h using fun n : ℕ => a.exists_near_const k (Nat.one_div_pos_of_nat (n := n)) ξ
  have z := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 18; rw [mul_zero] at z
  have mono n {τ} (k : τ ∈ Ioc 0 (θ n)) : Q.taylorDist τ ξ A (fun _ => X n) ≤ _ :=
    (add_le_add (a.taylor_mono_depth (fn _) k.1 k.2) ((fn _).taylor_mono_depth a k.1 k.2)).trans (h n)
  obtain ⟨Y, t, d⟩ := Maass.exists_tendsto_of_dist_le_add (X := X) z fun i j => have q := lt_min (p i) (p j)
    (a.dist_le_taylorDist q ξ ..).trans (add_le_add (mono i ⟨q, by simp⟩) (mono j ⟨q, by simp⟩))
  refine ⟨Y, (P.closed ι).mem_of_tendsto t (.of_forall m), tendsto_order.2 ⟨fun ε e => eventually_nhdsWithin_of_forall fun τ q =>
    e.trans_le (add_nonneg (a.taylor_nonneg (fn Y) q) ((fn Y).taylor_nonneg a q)), fun ε e => ?_⟩⟩
  obtain ⟨n, l⟩ := (z.eventually_lt_const (half_pos e)).exists
  filter_upwards [Ioc_mem_nhdsGT (p n)] with τ k
  linarith [a.taylorDist_le_add k.1 ξ (X n) Y, mono n k, d n]

namespace IsFn
variable (a : Q.IsFn P A)
include a

theorem value_eq (t : Tendsto (fun θ => Q.taylorDist θ ξ A fun _ => X) (𝓝[>] 0) (𝓝 0)) :
    Q.value A ξ = X ∧ rk X = grk A ∧ Tendsto (fun θ => Q.taylor θ ξ A fun _ => X) (𝓝[>] 0) (𝓝 0) := by
  have ev {p : ℝ → Prop} (h : ∀ θ > 0, p θ) : ∀ᶠ θ in 𝓝[>] 0, p θ := eventually_nhdsWithin_of_forall h
  have two {X} (t : Tendsto (fun θ => Q.taylor θ ξ A fun _ => X) (𝓝[>] 0) (𝓝 0)) :
      Tendsto (fun θ => Q.taylorDist θ ξ A fun _ => X) (𝓝[>] 0) (𝓝 (0 + 0 + (rk X - grk A))) :=
    ((t.add t).add_const _).congr' (ev fun θ p => by simp only [taylorDist, a.taylor_swap (fn X) p, genericRank_const]; ring)
  have u := squeeze_zero' (ev fun _ => a.taylor_nonneg (fn X)) (ev fun _ p => le_add_of_nonneg_right ((fn X).taylor_nonneg a p)) t
  have r : rk X = grk A := by linarith [tendsto_nhds_unique t (two u)]
  obtain ⟨e : rk (Q.value A ξ) = _, v⟩ := Classical.epsilon_spec (p := fun X => rk X = grk A ∧ Tendsto (fun θ => Q.taylor θ ξ A fun _ => X) _ _) ⟨X, r, u⟩
  exact ⟨by simpa [e] using ge_of_tendsto ((two (X := Q.value A ξ) v).add t) (ev fun _ p => a.dist_le_taylorDist p ..), r, u⟩

theorem value_mem (ξ) (k : Θ.field ≤ P := by field_le) : P (Q.value A ξ) := have ⟨_, m, t⟩ := a.exists_value k ξ; (a.value_eq t).1 ▸ m

theorem tendsto_taylorDist (ξ) : Tendsto (fun θ => Q.taylorDist θ ξ A fun _ => Q.value A ξ) (𝓝[>] 0) (𝓝 0) :=
  have ⟨_, _, t⟩ := a.toTop.exists_value le_top ξ; (a.value_eq t).1 ▸ t

theorem rk_value (ξ) : rk (Q.value A ξ) = grk A := (a.value_eq (a.tendsto_taylorDist ξ)).2.1

theorem taylor_shallow (b : Q.IsFn P' B) (ξ) : Tendsto (Q.taylor · ξ A B) (𝓝[>] 0) (𝓝 (exc (Q.value A ξ) (Q.value B ξ))) := by
  refine tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero' (by simp) (eventually_nhdsWithin_of_forall fun θ p => ?_)
    (add_zero (0 : ℝ) ▸ (a.tendsto_taylorDist ξ).add (b.tendsto_taylorDist ξ))
  generalize Q.value A ξ = X, Q.value B ξ = Y
  rw [← Q.taylor_const (ξ := ξ) p, Real.dist_eq, abs_le, taylorDist, taylorDist]
  constructor <;> linarith [a.taylor_triangle (ξ := ξ) (fn X) p b, (fn X).taylor_triangle (ξ := ξ) (fn Y) p b, (fn X).taylor_triangle (ξ := ξ) a p (fn Y),
    a.taylor_triangle (ξ := ξ) b p (fn Y), a.taylor_nonneg (ξ := ξ) (fn X) p, (fn X).taylor_nonneg (ξ := ξ) a p, b.taylor_nonneg (ξ := ξ) (fn Y) p,
    (fn Y).taylor_nonneg (ξ := ξ) b p]

theorem exc_value_le_taylor (b : Q.IsFn P' B) (p : 0 < θ) (ξ) : exc (Q.value A ξ) (Q.value B ξ) ≤ Q.taylor θ ξ A B :=
  le_of_tendsto (a.taylor_shallow b ξ) (mem_of_superset (Ioc_mem_nhdsGT p) fun _ m => a.taylor_mono_depth b m.1 m.2)

theorem dist_value_le (b : Q.IsFn P' B) (h : ∀ᶠ t in cocompact Posn, dist (A t) (B t) ≤ ε) (ξ) : dist (Q.value A ξ) (Q.value B ξ) ≤ ε := by
  grw [dist_eq_excess_add_excess, a.exc_value_le_taylor b one_pos, b.exc_value_le_taylor a one_pos, a.taylor_le_genericExcess b one_pos, b.taylor_le_genericExcess a one_pos]
  exact le_of_tendsto (a.tendsto_dist b) h

omit a in
@[simp] theorem _root_.RankTwoForms.Square.value_const (X : L.Sub ι) (ξ) : Q.value (fun _ => X) ξ = X :=
  ((fn X).value_eq (by simpa [taylorDist, Q.taylor_of_le] using tendsto_const_nhds)).1

theorem dist_value_le_drift (p : 0 < h) (t) : dist (Q.value A t) (A t) ≤ Q.drift h A t := by
  have p := mul_pos p (exp_pos t.1)
  simpa [dist_eq_excess_add_excess, drift] using add_le_add (a.exc_value_le_taylor (fn (A t)) p t) ((fn (A t)).exc_value_le_taylor a p t)

theorem value_mono (b : Q.IsFn P' B) (l : ∀ᶠ t in cocompact Posn, A t ≤ B t) (ξ) : Q.value A ξ ≤ Q.value B ξ :=
  excess_eq_zero₂.1 (((a.exc_value_le_taylor b one_pos ξ).trans (a.taylor_le b one_pos (l.mono fun _ h => (excess_eq_zero₂.2 h).le))).antisymm (by simp))

theorem map_value_le (f : Mat ι κ) (ξ) : (Q.value A ξ).map f ≤ Q.value (fun t => (A t).map f) ξ := by
  refine excess_eq_zero₂.1 (le_antisymm ?_ (by simp))
  simpa using le_of_tendsto_of_tendsto ((fn _).taylor_shallow (a.toTop.map f) ξ) ((fn _).taylor_shallow a ξ)
    (eventually_nhdsWithin_of_forall fun _ p => a.taylor_map_le p f (Q.value A ξ))

theorem value_perm (g ξ) : Q.value (fun t => perm g (A t)) ξ = perm g (Q.value A ξ) :=
  ((a.toTop.perm g).value_eq (by simpa only [taylorDist, taylor_perm] using a.tendsto_taylorDist ξ)).1

theorem value_add_const (s ξ) : Q.value (fun t => A (t + s)) ξ = Q.value A (ξ + s) :=
  ((a.add_const s).value_eq (by simpa only [taylorDist, ← taylor_add_const] using a.tendsto_taylorDist (ξ + s))).1

theorem value_prod {B : Posn → L.Sub κ} (b : Q.IsFn P' B) (ξ) : Q.value (fun t => (A t).prod (B t)) ξ = (Q.value A ξ).prod (Q.value B ξ) := by
  refine ((a.toTop.prod b.toTop).value_eq (.congr' ?_ (add_zero (0 : ℝ) ▸ (a.tendsto_taylorDist ξ).add (b.tendsto_taylorDist ξ)))).1
  filter_upwards [self_mem_nhdsWithin] with θ p
  simp only [taylorDist, a.taylor_prod (fn _) p b.toTop (fn _), (fn _).taylor_prod a p (fn _) b.toTop]; ring

theorem on_value (o : ∀ t, On S (A t)) (ξ) : On S (Q.value A ξ) :=
  have ⟨T, c, k⟩ := a.sites
  ⟨S ∩ T, inter_subset_left, c.mono inter_subset_right, fun g f => by simp only [← a.value_perm, On.fixed (On.inter (o _) (k _)) f]⟩

theorem uniformContinuous_value : UniformContinuous (Q.value A) := Metric.uniformContinuous_iff_le.2 fun ε e =>
  (a.uniform e).imp fun δ => .imp_right fun h s t d => by
    simpa [a.value_add_const] using (a.add_const s).dist_value_le (a.add_const t) (((tendsto_add_cocompact t).eventually h).mono fun u h => h _ (by simpa [← dist_eq_norm])) 0

end IsFn
end RankTwoForms.Square
