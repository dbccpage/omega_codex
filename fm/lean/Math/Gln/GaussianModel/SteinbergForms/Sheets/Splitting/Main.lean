import Gln.GaussianModel.SteinbergForms.Sheets.Splitting.SameReduction
import Gln.GaussianModel.SteinbergForms.Sheets.Splitting.Galois

noncomputable section

namespace SteinbergForms.Sheets.Split
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms ValuedField Filter Topology SteinbergRankThree Lin.Sub
open Maass.Legs (CoverPoint ConstantOrbits)

variable [SteinbergRankThree.Datum] {L K : Lin} [World L] [GaussianFoundations.Integers.Large L] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover Θ Z} {ι : Type} [Finite ι]
  {σ : Scale} [Tensor K] [ValuedField K] [AdicField σ K] {𝒦 : Ultrafilter ℕ} {P P' : Power K 𝒦} {ε : ℝ} {e₀ : Maass.PPoint Θ.cover.field K}
  (s : Sheet Θ.cover e₀ (Flow.line.real (Real.log ℓ)) 𝒦) (e : Maass.PPoint N.field K) (φ : Z) {X : L.Sub ι}

structure Unramified : Prop extends Steady s where
  base {ι : Type} [Finite ι] {X : L.Sub ι} : Θ.field X → e X = e₀ X
  first : HasFrobenius N e φ
  pos : Z.pos φ = Real.log ℓ

variable {s} in
def Lift.Reduces {F : Fibre P} (l : Lift N s F) : Prop := ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, N.field X → red (l.leg X) = red (l.j (P.diag (e X)))

namespace Unramified
variable {s e φ} (h : Unramified s e φ) (F : Fibre P)
include h

theorem exists_lift : ∃ l : Lift N s F, l.Reduces e := by
  obtain ⟨V, x, k⟩ := GaloisValuations.extend (s.leg F) N.galExt.isGaloisExt (GaussianFoundations.Integers.rich Θ.constants_le)
  have sc : IsScalingEmbedding V.emb 1 := ⟨one_pos, fun f X p => by rw [V.test_eq f X p, mul_one]⟩
  let r (x : Maass.PPoint N.field V.Ω) := ((red (K := V.Ω)).toPPoint ⊤).comp x fun _ _ _ _ => trivial
  obtain ⟨g, z, c⟩ := exists_conj (r x.toPPoint) (r ((e.push P.diag).push V.emb)) fun m => by simp [r, k m, h.base m, ← sc.res_red, h.red_eq F m]
  exact ⟨⟨_, V.emb, sc, x.comp (N.act g) fun _ _ _ => N.act.mem g, fun m => (congrArg (x ·) ((N.act.fixed_apply.1 (N.le_fixed m)).2 g z)).trans (k m)⟩,
    fun _ _ _ m => (c m).symm⟩

theorem exists_near : ∃ T : Set Site, T.Countable ∧ ∀ B : L.Sub Unit, N.field B → On Tᶜ B → ∀ ε > 0, ∃ D : (ℕ → ℕ) → P.V.K.Sub Unit, (∀ n, F.field (D n)) ∧
    ∀ {P' : Power K 𝒦} {F' : Fibre P'} {τ}, F.IsTransport F' τ → ∀ l : Lift N s F', l.Reduces e → ∀ᶠ n in slowly 𝒦, dist (l.j (τ (D n))) (l.leg B) < ε := by
  obtain ⟨Δ, ne⟩ := h.divisor
  obtain ⟨T, w⟩ := Δ.exists_within 𝒦
  refine ⟨T, w.countable, fun B m o η p => ?_⟩
  obtain ⟨ε, small, (p : 0 < ε)⟩ := ((((Continuous.tendsto' (f := fun ε : ℝ => 2 * ε + 2 * ε ^ 2) (by fun_prop) 0 0 (by simp)).eventually_lt_const p).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
  have q : 0 < ε ^ 2 / 36 := by positivity
  obtain ⟨U, sub, u, o⟩ := On.exists_countable o
  obtain ⟨A, mA, oA, near, tame⟩ := ((Theory.out L).facts N.galExt (GaussianFoundations.Integers.rich Θ.constants_le)).tame m o q
  obtain ⟨Y, mY, oY, rY, le⟩ := tame _ q
  obtain ⟨δ, d, le⟩ := Metric.eventually_nhds_iff.1 le
  replace le (g) (z : Z.pos g = 0) (l : dist g 1 < δ) : A ≤ N.act g Y := by
    simpa [mA] using (N.act g).mono (N.act.mem _ mA) mY (le (y := ⟨g⁻¹, by simpa⟩) (show dist g⁻¹ 1 < δ by rwa [← dist_inv_inv, inv_inv, inv_one]))
  have AY : A ≤ Y := by simpa [mY] using le 1 (by simp) (by simpa)
  obtain ⟨Q, Q', mQ, mQ', oQ, oQ', lt, far, crt⟩ := exists_apart N h.first.flat.reduce h.first.length h.first.unramified (w.countable.union u) d q
  obtain ⟨C, n, r⟩ := ConstantOrbits.const _ h.first.length h.first.unramified mQ
  have mC := N.act.constants_le n
  have oC := on_const _ mQ n r oQ
  have rC : rk Q = rk C := by simpa [e.rk_eq mQ, e.rk_eq mC] using congrArg rk r
  obtain ⟨D, mem, key⟩ := Δ.exists_near (N := N) s h.flat F (ne _ F) w u (Set.subset_compl_iff_disjoint_left.1 sub) (A := A) (Y := Y) (Q := Q) (Q' := Q') (φ := (φ ^ ·))
    (by simpa using ⟨⟨mA, On.mono oA sub⟩, ⟨mY, On.mono oY sub⟩, ⟨mQ, On.mono oQ (by simp)⟩, mQ', On.mono oQ' (by simp)⟩) n oC (rC ▸ lt)
    (fun _ => by simp [h.pos]; positivity) (fun j g z => by
      rw [PHom.map_sup _ mY (N.act.mem _ mQ)]
      obtain l | l := lt_or_ge (dist g 1) δ
      · exact inf_le_of_left_le (le_sup_of_le_left (le g z l))
      refine inf_le_of_right_le (le_sup_of_le_right ?_)
      simpa [mQ] using (N.act (φ ^ j)).mono mQ' (N.act.mem _ mQ) (far (φ ^ j * g * (φ ^ j)⁻¹) (by simp [z]) (by
        rw [← dist_mul_right _ _ (φ ^ j)]; simpa using l.trans_eq (dist_mul_left (φ ^ j) g 1).symm))) p
  refine ⟨D, mem, fun {P' F' τ} t l eq => ?_⟩
  obtain ⟨i, eq⟩ : ∃ i : SitedFieldEmbedding K.Res l.Ω.Res, ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, N.field X → red (l.leg X) = i (red (e X)) :=
    ⟨l.scales.res.comp (P'.V.isScalingEmbedding₂ one_pos).res, fun m => by simp [eq m, IsScalingEmbedding.res_red]⟩
  have fr := h.first.of_red (x := l.leg.toPPoint) i eq
  have on {S} {X : L.Sub Unit} (m : N.field X) (o : On S X) : On S (l.leg X) := l.leg.toPPoint.on m o
  refine (key t l (l.leg Y) (on mY oY) (fun θ p => ?_) fun j => ?_).mono fun k lt => ?_
  · refine squeeze_zero (fun _ => excMod_nonneg _ _) (fun j => le_trans ?_ (excMod_le_distMod _ _))
      (fr.tendsto_distMod (h.pos ▸ h.contracts) mQ n (by rw [eq mQ, eq mC]; exact congrArg (i ·) r) p)
    rw [l.leg.map_sup mY (N.act.mem _ mQ)]
    simpa only [pow_unit, Nat.card_unique, Nat.cast_one, one_mul] using
      excMod_sup_pow (On.indep_compl (On.inr (on mY oY)) (on (N.act.mem (φ ^ j) mQ) (N.act.on _ mQ oQ))) (l.leg C) p
  · have per : h.first.flat.reduce _ = _ := pow_mem h.first.period j _ _ mQ'
    have o' {X : L.Sub Unit} (m : N.field X) (o : On (T ∪ U)ᶜ X) : Indep (h.first.flat.reduce X) (h.first.flat.reduce A) :=
      (On.indep_compl (h.first.flat.reduce.on mA (On.inr oA)) (h.first.flat.reduce.on m o)).symm
    have one : h.first.flat.reduce (A ⊓ N.act (φ ^ j) Q') = h.first.flat.reduce A ⊓ h.first.flat.reduce _ :=
      h.first.flat.reduce.toPPoint.map_inf_of_indep mA (N.act.mem _ mQ') (On.indep_compl (On.inr oA) (N.act.on _ mQ' oQ'))
    rw [eq (Class.inf _ mA (N.act.mem _ mQ')), eq mC, i.excess_hom_eq, l.leg.rk_eq mY, ← rC]
    show _ ≤ exc (h.first.flat.reduce _) (h.first.flat.reduce _)
    rw [one, per, ← r, excess_eq_rank_sub_rank_inf₂, inf_assoc, (o' mQ' oQ').symm.rk_inf, ((o' mQ' oQ').inf_left (o' mQ oQ)).symm.rk_inf, ← mul_sub, ← excess_eq_rank_sub_rank_inf₂,
      h.first.flat.reduce.rk_eq mA]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left crt (rk_nonneg A))
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by nlinarith [rk_le_one A]) (sub_nonneg.2 lt.le)
  · linarith [dist_triangle (l.j (τ (D k))) (l.leg Y) (l.leg B), l.leg.dist_eq mY m, dist_triangle B A Y, dist_comm B Y, dist_of_le AY]

theorem exists_leg : ∃ x : PartialFieldEmb N.field P.V.K, ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, N.field X →
    F.field (x X) ∧ red (x X) = red (P.diag (e X)) ∧ (Θ.field X → x X = s.leg F X) := by
  obtain ⟨⟨l, r⟩, T, t, near⟩ := And.intro (h.exists_lift F) (h.exists_near F)
  have := slowly_neBot P.free
  have le : N.field ≤ into l.leg (F.field.image l.j) := le_of_unit N.act.constants_le
    (fun _ _ C n => ⟨N.act.constants_le n, _, diag_mem F _, (l.const n).symm⟩) t fun B m o => ⟨m, ((F.field.image l.j).closed _).closure_subset <|
      Metric.mem_closure_iff.2 fun ε p => by
        obtain ⟨D, mem, k⟩ := near B m o ε p
        obtain ⟨n, k⟩ := (k F.isTransport_refl l r).exists
        exact ⟨_, ⟨_, mem n, rfl⟩, (dist_comm ..).trans_lt k⟩⟩
  have range ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄ (m : N.field X) : l.j.range (l.leg X) := (le m).2.imp fun _ k => ⟨trivial, k.2⟩
  refine ⟨l.j.invOn.comp l.leg range, fun ι _ X m => ?_⟩
  obtain ⟨Y, f, (k : l.j Y = _)⟩ := (le m).2
  rw [PartialFieldEmb.comp_apply, ← k, SitedFieldEmbedding.invOn_apply]
  exact ⟨f, l.scales.res.eq_iff.1 (by simpa only [l.scales.res_red, k] using r m), fun m => l.j.eq_iff.1 (k.trans (l.base m))⟩

def leg : PartialFieldEmb N.field P.V.K := (h.exists_leg F).choose

theorem mem (m : N.field X) : F.field (h.leg F X) := ((h.exists_leg F).choose_spec m).1

theorem red_leg (m : N.field X) : red (h.leg F X) = red (P.diag (e X)) := ((h.exists_leg F).choose_spec m).2.1

theorem leg_base (m : Θ.field X) : h.leg F X = s.leg F X := ((h.exists_leg F).choose_spec (N.le m)).2.2 m

attribute [irreducible] leg

variable {F} in
theorem transport {F' : Fibre P'} {τ} (t : F.IsTransport F' τ) (m : N.field X) : τ (h.leg F X) = h.leg F' X := by
  obtain ⟨T, c, near⟩ := h.exists_near F
  have := slowly_neBot P.free
  refine (le_of_unit (G := agree (τ.comp (h.leg F) fun _ _ _ => h.mem F) (h.leg F')) N.act.constants_le (fun _ _ C n => ?_) c
    (fun B m o => ⟨⟨m, m⟩, eq_of_forall_dist_le fun ε p => ?_⟩) m).2
  · have m := Θ.constants_le n
    exact ⟨⟨N.le m, N.le m⟩, show τ (h.leg F C) = _ by rw [h.leg_base F m, h.leg_base F' m, s.transport t m]⟩
  obtain ⟨D, f, k⟩ := near B m o _ (half_pos p)
  obtain ⟨n, (a : dist (D n) (h.leg F B) < _), (b : dist (τ (D n)) (h.leg F' B) < _)⟩ :=
    ((k F.isTransport_refl ⟨_, .id _, .id, h.leg F, h.leg_base F⟩ fun _ _ _ => h.red_leg F).and (k t ⟨_, .id _, .id, h.leg F', h.leg_base F'⟩ fun _ _ _ => h.red_leg F')).exists
  rw [← τ.dist_eq (f n) (h.mem F m)] at a
  exact (dist_triangle_left (τ (h.leg F B)) _ (τ (D n))).trans (by linarith)

theorem eq_one (P : Power K 𝒦) {g : Z} (z : Z.pos g = 0) (k : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, N.field X → red (P.diag (e (N.act g X))) = red (P.diag (e X))) : g = 1 :=
  h.first.unramified g (fun _ _ _ m => (P.V.isScalingEmbedding₂ one_pos).res.eq_iff.1 (by simpa only [Flat.reduce_apply, IsScalingEmbedding.res_red] using k m)) z

variable {F} in
theorem smul {F' : Fibre P} {c : ℚ_[ℓ]} (k : F'.pt = c • F.pt) (m : N.field X) : h.leg F' X = h.leg F (N.act (φ ^ c.valuation) X) := by
  obtain ⟨g, z, eq⟩ := exists_conj (h.leg F').toPPoint ((h.leg F).comp (N.act (φ ^ c.valuation)) fun _ _ _ => N.act.mem _).toPPoint fun m => by
    simp only [PartialFieldEmb.toPPoint_apply, PartialFieldEmb.comp_apply]
    rw [h.leg_base _ m, h.leg_base _ (N.apply_mem _ m), s.smul k m, N.apply_eq Θ.cover.toAbove (u' := Flow.line.real (Real.log ℓ) ^ c.valuation) (by simp [h.pos]) m]
  simp only [PartialFieldEmb.toPPoint_apply, PartialFieldEmb.comp_apply] at eq
  rw [eq m, h.eq_one P z fun m => ?_, N.act.one_apply m]
  rw [← h.red_leg F' (N.act.mem _ m), ← eq m, h.red_leg F (N.act.mem _ m), ← (P.V.isScalingEmbedding₂ one_pos).res_red, ← (P.V.isScalingEmbedding₂ one_pos).res_red]
  exact congrArg _ (zpow_mem h.first.period _ _ _ m)

theorem near (m : N.field X) (p : 0 < ε) : ∃ c > 0, ∀ᶠ M in atTop, ∀ (P : Power K 𝒦) (F : Fibre P), F.OnCircle M → distMod (c * M) (h.leg F X) (P.diag (e X)) ≤ ε := by
  by_contra! no
  choose M big P F on far using fun n : ℕ => frequently_atTop.1 (no (1 / (n + 1)) (by positivity)) (n + 1)
  have pos (n : ℕ) : 0 < M n := n.cast_add_one_pos.trans_le (big n)
  have θ (n : ℕ) : 0 < 1 / (n + 1) * M n := by have := pos n; positivity
  obtain ⟨V, -⟩ := exists_valuedProd (hyperfilter ℕ) (fun n => (P n).V.K) (.of_forall θ)
  let r (x : ∀ n, Maass.PPoint N.field (P n).V.K) := (V.point.toPPoint ⊤).comp (limit _ x) fun _ _ _ _ => trivial
  obtain ⟨g, z, eq⟩ := exists_conj (r fun n => e.push (P n).diag) (r fun n => (h.leg (F n)).toPPoint) fun {ι} _ X m => eq_of_forall_dist_le fun ε p => by
    obtain ⟨c, q, l⟩ := s.near m ε p
    refine (V.dist_le_iff (X := fun n => h.leg (F n) X) (Y := fun n => (P n).diag (e X))).2 fun t u η v => Nat.hyperfilter_le_atTop ?_
    filter_upwards [(tendsto_atTop_mono big (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).eventually l,
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul t).eventually_le_const (u := c) (by simpa)] with n l small
    rw [Tests.dist, Tests.exc, Tests.exc, ← Tests.exc, ← Tests.exc, ← Tests.dist, Tests.dist_of _ _ (mul_pos u (θ n)), h.leg_base _ m, h.base m]
    exact (distMod_mono _ _ (by grw [← mul_assoc, small]; exact (pos n).le) (mul_pos u (θ n))).trans ((l _ _ (on n)).trans (by linarith))
  have zero {ι : Type} [Finite ι] {X : L.Sub ι} (m : N.field X) :
      Tendsto (fun n : ℕ => distMod (1 / (n + 1) * M n) (h.leg (F n) X) ((P n).diag (e (N.act g X)))) (hyperfilter ℕ) (𝓝 0) := by
    have := V.tendsto_distMod_lim (.of_forall θ) (fun n => h.leg (F n) X) (fun n => (P n).diag (e (N.act g X))) one_pos
    rw [show (V.lim fun n => h.leg (F n) X) = V.lim fun n => (P n).diag (e (N.act g X)) from eq m] at this
    simpa only [one_mul, distMod_self] using this
  obtain rfl : g = 1 := h.first.unramified g (fun _ _ X m => .symm <| dist_le_zero.1 <| ge_of_tendsto' (zero m) fun n => by
    have := dist_red_le_distMod (h.leg (F n) X) ((P n).diag (e (N.act g X))) (θ n)
    rwa [h.red_leg _ m, ← ((P n).V.isScalingEmbedding₂ one_pos).res_red, ← ((P n).V.isScalingEmbedding₂ one_pos).res_red, Emb.dist_eq] at this) z
  exact p.not_ge (ge_of_tendsto' (zero m) fun n => by rw [N.act.one_apply m]; exact (far n).le)

theorem excess_leg_eq (F' : Fibre P') (m : N.field X) (Y) : exc (h.leg F X) (P.diag Y) = exc (h.leg F' X) (P'.diag Y) := by
  obtain ⟨τ, t⟩ := F.exists_transport F'
  rw [← τ.exc_apply_apply (h.mem F m) (diag_mem F Y), h.transport t m, t.diag]

theorem excess_act_pow_le (m : N.field X) (Y) (j : ℕ) : exc (e (N.act (φ ^ j) X)) Y ≤ exc (h.leg F X) (P.diag Y) := by
  refine le_of_tendsto (tendsto_excMod_atTop _ _) ((eventually_gt_atTop 0).mono fun θ q => le_of_forall_pos_le_add fun ε p => ?_)
  obtain ⟨c, u, l⟩ := h.near (N.act.mem (φ ^ j) m) p
  obtain ⟨M, l, big⟩ := (tendsto_natCast_atTop_atTop.eventually (l.and ((tendsto_id.const_mul_atTop u).eventually_ge_atTop θ))).exists
  obtain ⟨G, on⟩ := exists_onCircle K P.free M
  generalize Power.plain K P.free = P' at G
  obtain ⟨G', k⟩ := G.exists_multiple (c := (ℓ : ℚ_[ℓ]) ^ j) (pow_ne_zero _ (mod_cast (Fact.out : Nat.Prime ℓ).ne_zero))
    (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) Padic.norm_p_lt_one.le)
  have eq : h.leg G' X = h.leg G (N.act (φ ^ j) X) := by simpa using h.smul k m
  rw [h.excess_leg_eq F G' m, eq, ← mul_one θ, ← (P'.V.isScalingEmbedding₂ one_pos).excMod_eq _ _ q, add_comm]
  exact (excMod_triangle _ _ _).trans (add_le_add ((excMod_le_distMod _ _).trans ((distMod_comm ..).trans_le ((distMod_mono _ _ big).trans (l _ G on)))) (reducedExcess_le_excess _ _))

theorem type (m : N.field X) (Y) : Tendsto (fun j : ℕ => rk (Y ⊓ e (N.act (φ ^ j) X))) atTop (𝓝 (rk (P.diag Y ⊓ h.leg F X))) := by
  refine tendsto_iff_ultrafilter .. |>.2 fun 𝒥 free => ?_
  have : Unbounded (𝒥 : Filter ℕ) := .of_le_atTop free
  let y := limit 𝒥 fun j => e.comp (N.act (φ ^ j)).toPPoint fun _ _ _ => N.act.mem _
  have lim {ι : Type} [Finite ι] (X : L.Sub ι) (Y) : Tendsto (fun j : ℕ => rk (Y ⊓ e (N.act (φ ^ j) X))) 𝒥 (𝓝 (rk (udiag 𝒥 K Y ⊓ y X))) :=
    (tendsto_rk_ultralimit ..).trans (by rw [ultralimit_inf]; rfl)
  have same {ι : Type} [Finite ι] {X : L.Sub ι} (m : N.field X) (Y) :
      exc (y X) (udiag 𝒥 K Y) = exc (h.leg F X) (P.diag Y) ↔ rk (udiag 𝒥 K Y ⊓ y X) = rk (P.diag Y ⊓ h.leg F X) := by
    simp only [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, y.rk_eq m, (h.leg F).rk_eq m, sub_right_inj, inf_comm]
  rw [← (same m Y).1 (excess_eq_of_forall_le (h.leg F) y P.diag.toSpec (udiag 𝒥 K).toSpec (fun {ι} _ X Y m => (same (N.le m) Y).2 ?_) Y
    (fun X m => le_of_tendsto' (tendsto_exc_ultralimit ..) (h.excess_act_pow_le F m Y)) m)]
  · exact lim X Y
  rw [h.leg_base F m]
  refine tendsto_nhds_unique (lim X Y) (((s.type F Y m).mono_left free).congr fun j => ?_)
  rw [h.base (N.apply_mem _ m), N.apply_eq Θ.cover.toAbove (u' := Flow.line.real (Real.log ℓ) ^ j) (by simp [h.pos]) m]

theorem order (m : N.field X) (Y) (p : 0 < ε) : ∃ C > 0, ∀ᶠ M in atTop, ∀ (P : Power K 𝒦) (F : Fibre P), F.OnCircle M →
    exc (h.leg F X) (P.diag Y) ≤ excMod (C * M) (h.leg F X) (P.diag Y) + ε := by
  by_contra! no
  choose M big P F on far using fun n : ℕ => frequently_atTop.1 (no ((n + 1) * (n + 1)) (by positivity)) (n + 1)
  have pos (n : ℕ) : 0 < M n := n.cast_add_one_pos.trans_le (big n)
  have θ (n : ℕ) : 0 < (n + 1) * M n := by have := pos n; positivity
  have top := tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨V, -⟩ := exists_valuedProd (hyperfilter ℕ) (fun n => (P n).V.K) (.of_forall θ)
  let j := V.point.comp (Galois.Point.ulim _ fun n => (P n).diag.toPoint)
  let y := (V.point.toPPoint ⊤).comp (limit _ fun n => (h.leg (F n)).toPPoint) fun _ _ _ _ => trivial
  have ej {ι : Type} [Finite ι] (Y : K.Sub ι) : j Y = V.lim fun n => (P n).diag Y := congrArg (V.point ·) (Galois.Point.ultralimit_apply ..)
  have le {ι : Type} [Finite ι] (Y) (X : L.Sub ι) (m : N.field X) : exc (y X) (j Y) ≤ exc (h.leg (F 0) X) ((P 0).diag Y) :=
    ej Y ▸ V.excess_lim_le₂ (X := fun n => h.leg (F n) X) (.of_forall fun n => (h.excess_leg_eq _ _ m Y).le)
  have eq : exc (y X) (j Y) = _ := excess_eq_of_forall_le (h.leg (F 0)) y (P 0).diag.toSpec j.toSpec (fun {ι} _ X Y m => (le Y X (N.le m)).antisymm <| by
    refine ej Y ▸ (V.le_excess_lim_iff (X := fun n => h.leg (F n) X)).2 fun ε p => ⟨1, one_pos, Nat.hyperfilter_le_atTop ?_⟩
    obtain ⟨C, q, l⟩ := s.order Y m ε p
    filter_upwards [(tendsto_atTop_mono big top).eventually l, top.eventually_ge_atTop C] with n l large
    grw [h.excess_leg_eq _ (F n) (N.le m), h.leg_base _ m, l _ _ (on n), excMod_mono _ _ (mul_le_mul_of_nonneg_right large (pos n).le) (mul_pos q (pos n)),
      ← Tests.excess_of_ultrapower _ _ (θ n)]
    simp [Tests.exc]) Y (le Y) m
  suffices exc (y X) (j Y) ≤ exc (h.leg (F 0) X) ((P 0).diag Y) - ε from (sub_lt_self _ p).not_ge (eq.ge.trans this)
  refine ej Y ▸ (V.excess_lim_le_iff (X := fun n => h.leg (F n) X)).2 fun t u η v => Nat.hyperfilter_le_atTop ?_
  filter_upwards [top.eventually_ge_atTop t] with n l
  refine (Tests.excess_of_ultrapower _ _ (mul_pos u (θ n))).trans_le ((excMod_mono _ _ (mul_le_mul_of_nonneg_right l (θ n).le) (mul_pos u (θ n))).trans ?_)
  rw [← mul_assoc]; linarith [far n, h.excess_leg_eq (F 0) (F n) m Y]

def sheet : Sheet N e φ 𝒦 := 
  ⟨h.leg, fun F _ _ _ => h.mem F, h.transport, fun F _ _ _ Y m => h.type F m Y, h.smul, fun m _ => h.near m, fun Y m _ => h.order m Y⟩

end Unramified
end SteinbergForms.Sheets.Split
