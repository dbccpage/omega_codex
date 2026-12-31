import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.CoversAtLevel
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.BaseChange

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt Rounding ground)
open scoped ENNReal
local notation "I" => ℕ × ℕ × ℕ

variable {P V : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} [AddCommGroup V] [Module Y.Cᵐᵒᵖ V]
  {ρ : Y.Fn →+* Module.End Y.Cᵐᵒᵖ V} {A B : Submodule Y.Cᵐᵒᵖ V} {θ ε : ℝ}

theorem LimitAmbientSpace.keeps (W : LimitAmbientSpace ρ) {f : I → Y.Fn} (h : ∀ ε > 0, ∀ᶠ q in tripleUltrafilter, ∃ y, ‖y‖ ≤ ε ∧ Rk (A.map (ρ (ev (f q)))) (B ⊔ (ρ (ev y)).range) ≤ .ofReal ε) :
    W.sub A ≤ (W.sub B).comap (W.act (mk₃ f)) := by
  obtain ⟨δ, k⟩ := Tiny.exists (fun _ => ⟨1, Laurent.rank_le_one _, by simp [Module.End.one_eq_id]⟩) h
  choose y small le using k
  have null : mk₃ y = 0 := norm_le_zero_iff.1 (le_of_tendsto_of_tendsto' (tendsto_mk₃ y) δ.2.2 small)
  refine Submodule.map_le_iff_le_comap.1 (W.p.closed _ (bot_unique (le_of_forall_gt_imp_ge_of_dense fun x z => ?_)))
  simpa [null] using W.Rk_map (((ENNReal.tendsto_ofReal δ.2.2).eventually_le_const (u := x) (by simpa using z)).mono fun q => (le q).trans)

structure Numbers where
  (K T η m m' s : ℝ)
  ω : ℝ → ℝ
  K0 : 0 ≤ K
  mem : T ∈ Set.Ioc 0 1
  η0 : 0 < η
  m0 : 0 < m
  m'0 : 0 < m'
  lim : Tendsto ω (𝓝[>] 0) (𝓝 0)

abbrev Numbers.range (c : Numbers) (d : ℕ) : ℝ := (d + 2) * (c.K + 8)

variable (g : Degrees X H) (c : Numbers) (δ : ℝ) (𝒵 : Set (P → ℝ)) {M : Bool → Y.Mod H} (R : ∀ a, Submodule Y.Cᵐᵒᵖ ((total M).obj a))

structure Follows (θ ε : ℝ) (a b : Deg H) (f : X.F) : Prop where
  respects : Respects g.p R (2 * θ) ε (a + g.h) (b + g.h) (ev (ev (ev f)))
  ratio : ∃ e σ q, IsRatio (Y := X.self) g.u θ (b - a) e (X.self.embed f) σ q

structure Links {Y' : X.Over} {V : Type} [AddCommGroup V] [Module Y'.Cᵐᵒᵖ V] (n : ℕ) (ρ : Y'.Fn →+* Module.End Y'.Cᵐᵒᵖ V) (Γ Rel : Deg H → Submodule Y'.Cᵐᵒᵖ V)
    (Ker : Bool → Deg H → Submodule Y'.Cᵐᵒᵖ V) : Prop where
  le (a : Deg H) : Rel a ≤ Γ a
  onto (j : Bool) {a : Deg H} : InConvexDegreeRange (c.T / 4) g.u (c.K + 2) g.p a → Rk (Γ a) (Rel a ⊔ Ker j a) ≤ Rk ⊤ (R (a + g.h) ⊔ ((proj M j).app _).hom.ker) + 2 * .ofReal c.η
  len (a : Deg H) : Rk (Rel a) (Ker true a ⊓ Ker false a) ≤ Rk (R (a + g.h)) ⊥
  moves {θ ε a b f} : Cvx (a - c.T • g.u) → θ ∈ Set.Ioc 0 c.T → 0 ≤ ε → Follows g R θ ε a b f → ∃ y, ‖y‖ ≤ θ ∧
    Rk ((Rel a).map (ρ (ev^[n] (Transport.ground Y' f)))) (Rel b ⊔ (ρ (ev^[n] y)).range) ≤ .ofReal (c.m / X.vol g.u * X.vol a * (1 + d / c.T) * θ + ε)

structure Level (Y' : X.Over) (n : ℕ) (K : ℝ) (ω : ℝ → ℝ) where
  V : Type
  [group : AddCommGroup V]
  [module : Module Y'.Cᵐᵒᵖ V]
  ρ : Y'.Fn →+* Module.End Y'.Cᵐᵒᵖ V
  (Γ Rel : Deg H → Submodule Y'.Cᵐᵒᵖ V)
  Ker : Bool → Deg H → Submodule Y'.Cᵐᵒᵖ V
  N : Bool → Y'.Mod H
  free : IsImage ρ (c.m / X.vol g.u) Γ True
  deep (j : Bool) : IsDeep g.p K ω 𝒵 (N j) c.s
  dim (j : Bool) (a : Deg H) : dim (N j) a = dim (M j) a
  bounded (j : Bool) (a : Deg H) : elen ((M j).obj a) ≠ ∞
  side (j : Bool) : Side g c.K c.T δ c.η (c.m' / X.vol g.u) ρ Γ (Ker j) (N j)
  links : Links g c R n ρ Γ Rel Ker

attribute [instance] Level.group

instance {Y' : X.Over} {n K ω} (S : Level g c δ 𝒵 R Y' n K ω) : Module (no_index Y'.Cᵐᵒᵖ) S.V := S.module

structure Presented (Y' : X.Over) extends Level g c δ 𝒵 R Y'.flat 0 (26 * c.range d) c.ω where
  keeps {a b} {f : I → X.F} : Cvx (a - c.T • g.u) → (∀ ε > 0, ∀ᶠ θ in 𝓝[>] 0, ∀ᶠ q in tripleUltrafilter, Follows g R θ ε a b (f q)) → Rel a ≤ (Rel b).comap (ρ (mk₃ (Transport.ground Y' <| f ·)))
  closed : Saturated (⊥ : Submodule Y'.flat.Cᵐᵒᵖ V)
  wide {a b : Deg H} {s} : Cvx a → Cvx b → s ∈ Y'.wideSec ↑(b - a) → Γ a ≤ (Γ b).comap (ρ s) ∧ ∀ j, (side j).Z a ≤ ((side j).Z b).comap (ρ s)

variable {g c δ 𝒵 R}

theorem Part.IsFree.shrink {Γ : Part H ρ} {r T} {a e u : Deg H} (h : Γ.IsFree r) (cu : Cvx u) (x : Cvx (a - T • u)) (k : Cvx (θ • u - e)) (m : θ ∈ Set.Ioc 0 T) (one : T ≤ 1) :
    Model.dim Γ.mod a - (1 - θ) * Model.dim Γ.mod (a - e) ≤ r * X.vol a * (1 + d / T) * θ := by
  have T0 := m.1.trans_le m.2
  have z := div_pos m.1 T0
  have l := sub_nonneg.2 ((div_le_one T0).2 m.2)
  have c : Cvx a := (x.add (cu.smul T0.le)).congr
  have low := Γ.dim_le (a := (1 - θ / T) • a) (b := a - e) (show Cvx _ from ((x.smul z.le).add k).congr (by match_scalars <;> field_simp <;> ring))
  rw [h.dim (c.smul l), Submodule.coe_smul, X.vol_smul c l, mul_left_comm, ← h.dim c] at low
  have pos := dim_nonneg (M := Γ.mod) (a := a)
  replace low := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (one_add_mul_sub_le_pow (by linarith) d) pos).trans low) (sub_nonneg.2 (m.2.trans one))
  have := mul_nonneg (mul_nonneg (mul_nonneg m.1.le z.le) d.cast_nonneg) pos
  rw [← h.dim c]; linear_combination low + this

theorem groundFn_embed (Y : X.Over) (f) : Diagonal.PartialClassEmbedding.groundFn Y (X.self.embed f) = Transport.ground Y f :=
  (UltraPower.map_mk ..).trans (congrArg _ (funext fun _ => UltraPower.map_mk ..))

theorem ratio_ground (Y : X.Over) {u D e : Deg H} {f σ q} (r : IsRatio (Y := X.self) u θ D e (X.self.embed f) σ q) :
    IsRatio u θ D e (Transport.ground Y f) (Diagonal.PartialClassEmbedding.ground Y σ) (Diagonal.PartialClassEmbedding.ground Y q) :=
  ⟨r.convex, r.narrow, Diagonal.PartialClassEmbedding.ground_mem Y r.den, Diagonal.PartialClassEmbedding.ground_mem Y r.num, by rw [Diagonal.PartialClassEmbedding.fn_ground]; exact r.rank.trans (norm_hom (Diagonal.PartialClassEmbedding.groundFn Y).toRingHom _).ge, by
    rw [Diagonal.PartialClassEmbedding.fn_ground, Diagonal.PartialClassEmbedding.fn_ground, ← groundFn_embed, ← map_mul, ← map_sub]
    exact (norm_hom (Diagonal.PartialClassEmbedding.groundFn Y).toRingHom _).trans_le r.near⟩

theorem ratio_even {u D e : Deg H} {f σ q} (r : IsRatio u θ D e (Transport.ground Y f) σ q) : IsRatio u θ D e (Transport.ground Y (ev f)) (Y.toEven σ) (Y.toEven q) :=
  ⟨r.convex, r.narrow, toEven_mem r.den, toEven_mem r.num, by rw [fn_toEven]; exact r.rank.trans (norm_hom ev _).ge,
    by rw [fn_toEven, fn_toEven, map_ev, ← map_mul, ← map_sub]; exact (norm_hom ev _).trans_le r.near⟩

theorem exists_next_map {N N' : Y.Mod H} (big : X.IsBig H) (thick : AreUniformlyThick tripleUltrafilter.1 fun _ => N) (L : Flat fun _ => N) (L' : Flat fun _ => N') (f : N ⟶ N') (h : Deg H) :
    ∃ g : (Over.spread L.mod).twist h ⟶ (Over.spread L'.mod).twist h, ∀ a, (next L (a + h)).Tracks (next L' (a + h)) (fun _ => (f.app _).hom) (g.app a).hom := by
  obtain ⟨g, e⟩ := exists_flat_hom big thick L L' f
  refine ⟨homOf (M := (Over.spread L.mod).twist h) (N := (Over.spread L'.mod).twist h) (fun a => ((reindexSites Y.flat).map (g.app (a + h))).hom) fun a b s m v => ?_, fun _ => e _⟩
  rw [mul_twist, mul_twist]
  exact (congrArg (g.app _) (unspread_mul L.mod (mem_shift m h) v)).trans ((map_mul_apply g _).trans (unspread_mul L'.mod (mem_shift m h) _).symm)

theorem Links.links_limitAmbientSpace {Y' : X.Over} {V : Type} [AddCommGroup V] [Module Y'.Cᵐᵒᵖ V] {ρ : Y'.Fn →+* Module.End Y'.Cᵐᵒᵖ V} {n : ℕ}
    {Γ Rel : Deg H → Submodule Y'.Cᵐᵒᵖ V} {Ker : Bool → Deg H → Submodule Y'.Cᵐᵒᵖ V} (h : Links g c R (n + 1) ρ Γ Rel Ker) (W : LimitAmbientSpace ρ) :
    Links (Y' := Y'.flat) g c R n W.act (W.sub <| Γ ·) (W.sub <| Rel ·) fun j a => W.sub (Ker j a) := by
  refine ⟨fun a => W.p.mono fun _ => h.le a, fun j _ w => (W.p.Rk_sup _).trans ((W.Rk_le ..).trans (h.onto j w)),
    fun a => (Rk.anti_right (le_inf (W.p.mono fun _ => inf_le_left) (W.p.mono fun _ => inf_le_right))).trans ((W.Rk_le ..).trans (h.len a)), fun {θ ε a b f} x m z k => ?_⟩
  obtain ⟨y, small, le⟩ := h.moves x m z k
  have eq (n : ℕ) (y : Y'.Fn) : ev^[n] (mk₃ fun _ => y) = mk₃ fun _ => ev^[n] y :=
    (Function.Semiconj.iterate_right (f := fun y : Y'.Fn => mk₃ fun _ => y) (ga := ev) (gb := ev) (fun _ => (move_mk₃ ..).symm) n y).symm
  refine ⟨mk₃ fun _ => y, le_of_tendsto' (tendsto_mk₃ _) fun _ => small, ?_⟩
  rw [eq, show ev^[n] (Transport.ground Y'.flat f) = _ from eq n (Transport.ground Y' f)]
  exact W.Rk_map (.of_forall fun _ => by simpa only [Function.iterate_succ_apply'] using le)

theorem Level.presented {Y' : X.Over} {ω} (S : Level g c δ 𝒵 R Y' 1 (676 * (26 * c.range d)) ω) (e : slower ω c.s = c.ω) : Nonempty (Presented g c δ 𝒵 R Y') := by
  obtain ⟨W⟩ := nonempty_backports S.ρ
  have L := fun j => ((S.deep j).nonempty_flat g.big).some
  have := c.K0
  refine ⟨⟨W.U, W.act, _, _, _, _, S.free.isImage_limitAmbientSpace g.big W, fun j => e ▸ (S.deep j).next (g.ap _) g.big (by positivity) (L j), fun j a => (dim_next ..).trans (S.dim j a), S.bounded,
    fun j => (S.side j).toLimitAmbientSpace W (L j), S.links.links_limitAmbientSpace W⟩, fun {a b f} x h => W.keeps fun ε z => ?_, W.closed,
    fun x y m => ⟨(S.free.sub_le_comap_act g.big W).2 x y m, fun j => ((S.side j).image.sub_le_comap_act g.big W).2 x y m⟩⟩
  obtain ⟨θ, k, mθ, tiny, lt⟩ := ((h _ (half_pos z)).and (inter_mem (Ioc_mem_nhdsGT c.mem.1) (inter_mem
    (((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul (c.m / X.vol g.u * X.vol a * (1 + d / c.T))).eventually_le_const (u := ε / 2) (by simpa)) (Ioc_mem_nhdsGT z)))).exists
  exact k.mono fun q k => (S.links.moves x mθ (half_pos z).le k).imp fun _ h =>
    ⟨h.1.trans lt.2, h.2.trans (ENNReal.ofReal_le_ofReal ((add_le_add tiny le_rfl).trans (add_halves ε).le))⟩

theorem links_first {V : Type} [AddCommGroup V] [Module Y.flat.Cᵐᵒᵖ V] {ρ : Y.flat.Fn →+* Module.End Y.flat.Cᵐᵒᵖ V} {Γ : Part H ρ} (free : Γ.IsFree (c.m / X.vol g.u))
    (thick : AreUniformlyThick tripleUltrafilter.1 fun _ => total M) {L : Flat fun _ => total M} {L₁ : ∀ j, Flat fun _ => M j} (φ : Γ.mod ⟶ (Over.spread L.mod).twist g.h)
    (π : ∀ j, (Over.spread L.mod).twist g.h ⟶ (Over.spread (L₁ j).mod).twist g.h)
    (tracks : ∀ j a, (next L (a + g.h)).Tracks (next (L₁ j) (a + g.h)) (fun _ => ((proj M j).app _).hom) ((π j).app a).hom)
    (onto : ∀ a, InConvexDegreeRange (c.T / 4) g.u (c.K + 2) g.p a → Rk ⊤ (φ.app a).hom.range ≤ .ofReal c.η) :
    Links g c R 2 ρ Γ.row (fun a => Part.pull φ ((next L (a + g.h)).lim fun _ => R _)) fun j a => Rk.closure ((Part.ker (φ ≫ π j)).row a) := by
  refine ⟨fun _ => Submodule.map_subtype_le .., fun j a w => ?_, fun a => ?_, fun {θ ε a b f} x mθ ε0 h => ?_⟩
  · refine (Rk.anti_right (sup_le_sup_left (Rk.le_closure _) _)).trans ((Part.Rk_pull_sup φ _ ((π j).app a).hom.ker).trans (add_le_add ?_ (by grw [onto a w])))
    rw [← (next L _).lim_top (isWhole_next ..).onto]
    refine (Rk.triangle ..).trans ((add_le_add (((next L _).Rk_sup (B := fun _ => ((proj M j).app _).hom.ker) _).trans ((next L _).los (.of_forall fun _ => le_rfl))) ?_).trans (add_zero _).le)
    refine (Rk.sup_sup ..).trans ?_
    rw [Rk.self, zero_add]
    exact (Rk.mono_left ((tracks j a).le (B := fun _ => ⊥) fun _ => le_rfl)).trans ((Rk.comap_le _ _ ⊥).trans (((next (L₁ j) _).Rk_bot _).symm.trans (Rk.self _)).le)
  · have sub (j) : Part.pull (a := a) φ ⊥ ≤ Rk.closure ((Part.ker (φ ≫ π j)).row a) := le_trans (Submodule.map_mono (LinearMap.ker_le_ker_comp ..)) (Rk.le_closure _)
    exact (Rk.anti_right (le_inf (sub _) (sub _))).trans ((Part.Rk_pull ..).trans (((next L _).Rk_bot _).ge.trans ((next L _).los (.of_forall fun _ => le_rfl))))
  obtain ⟨e, σ, q, r⟩ := h.ratio
  replace r := ratio_ground Y.flat r
  have le := (Part.moves_pull φ free.plain ε0 (h.respects.next L g.big thick (g.ap Y) (lt_two_mul_self mθ.1))
    { ratio_even (ratio_even r) with narrow := show Cvx _ from ((Cvx.of r.narrow).add (g.le.smul mθ.1.le)).congr }).trans
    (ENNReal.ofReal_le_ofReal (add_le_add (free.shrink g.cu x r.narrow mθ c.mem.2) le_rfl))
  rw [fn_toEven, fn_toEven, fn_toEven, fn_toEven, map_ev, map_ev, ← map_mul, ← map_mul, ← map_sub, ← map_sub] at le
  exact ⟨_, r.near, le⟩

variable (X) in
set_option maxHeartbeats 800000 in
theorem exists_presented {K : ℝ} (K0 : 0 ≤ K) : ∀ᶠ K' in atTop, ∀ {ω T η} (s), Tendsto ω (𝓝[>] 0) (𝓝 0) → T ∈ Set.Ioc 0 1 → 0 < η →
    ∃ c : Numbers, c.K = K ∧ c.T = T ∧ c.η = η ∧ c.s = s ∧ ∀ {Y : X.Over} {H} (g : Degrees X H) {δ 𝒵} {M : Bool → Y.Mod H} (R : ∀ a, Submodule Y.Cᵐᵒᵖ ((total M).obj a)), 0 < δ →
      (∀ j, IsDeep g.p K' ω 𝒵 (M j) s) → Nonempty (Presented g c δ 𝒵 R Y.flat.flat) := by
  obtain ⟨K₁, first, z₁⟩ := ((exists_first X (K + 2)).and (eventually_gt_atTop 0)).exists
  obtain ⟨K₂, second, far⟩ := ((exists_side X K0).and (eventually_ge_atTop (676 * (676 * (26 * ((d + 2) * (K + 8))))))).exists
  filter_upwards [eventually_ge_atTop (26 * K₁), eventually_ge_atTop (676 * K₂)] with K' l₁ l₂ ω T η s lim mem η0
  obtain ⟨η₁, small, second⟩ := second (tendsto_slower lim s) mem η0 s
  obtain ⟨m, m0, first⟩ := first (ω := (2 * ω ·)) (by simpa using lim.const_mul 2) (div_pos mem.1 four_pos) small.1 (2 * s)
  obtain ⟨m', m'0, second⟩ := second m m0
  let c : Numbers := ⟨K, T, η, m, m', s, _, K0, mem, η0, m0, m'0, tendsto_slower (tendsto_slower (tendsto_slower lim s) s) s⟩
  refine ⟨c, rfl, rfl, rfl, rfl, fun {Y H} g δ 𝒵 M R δ0 deep => ?_⟩
  have fin := fun j => (deep j).finite
  have rest {Y₁ : X.Over} {V : Type} [AddCommGroup V] [Module Y₁.Cᵐᵒᵖ V] {ρ : Y₁.Fn →+* Module.End Y₁.Cᵐᵒᵖ V} {Γ : Part H ρ} (free : Γ.IsFree (m / X.vol g.u)) {N : Bool → Y₁.Mod H}
      (deep : ∀ j, IsDeep g.p K₂ (slower ω s) 𝒵 (N j) s) (eq : ∀ j a, dim (N j) a = dim (M j) a) (φ : ∀ j, Γ.mod ⟶ (N j).twist g.h) {Rel}
      (links : Links g c R 2 ρ Γ.row Rel fun j a => Rk.closure ((Part.ker (φ j)).row a))
      (onto : ∀ j a, InConvexDegreeRange (T / 4) g.u (K + 2) g.p a → Rk ⊤ ((φ j).app a).hom.range ≤ .ofReal η₁) : Nonempty (Presented g c δ 𝒵 R Y₁.flat) :=
    have L := fun j => ((deep j).nonempty_flat g.big).some
    let ⟨W⟩ := nonempty_backports ρ
    Level.presented (ω := slower (slower ω s) s) ⟨W.U, W.act, _, _, _, _, free.image.isImage_limitAmbientSpace g.big W,
      fun j => ((deep j).mono (g.ap _) far).next (g.ap _) g.big (by positivity) (L j), fun j a => (dim_next ..).trans (eq j a), fin,
      fun j => (second g (φ j) W (L j) δ0 (deep j) free (onto j)).some, links.links_limitAmbientSpace W⟩ rfl
  have pos := div_pos m0 (vol_pos g.big g.ample)
  have sum := IsDeep.total (fun j => (deep j).mono (g.ap Y) l₁) (g.ap Y) z₁
  obtain ⟨L⟩ := sum.nonempty_flat g.big
  obtain ⟨φ, onto⟩ := first L pos g.big (g.au Y) g.le sum g.near (div_mul_cancel₀ _ (vol_pos g.big g.ample).ne')
  have L₁ := fun j => ((deep j).nonempty_flat g.big).some
  choose π tracks using fun j => exists_next_map g.big sum.thick L (L₁ j) (proj M j) g.h
  exact rest (isFree_free pos) (fun j => ((deep j).mono (g.ap Y) l₂).next (g.ap Y) g.big (far.trans_lt' (by positivity)) (L₁ j)) (fun _ => dim_next _) (φ ≫ π ·)
    (links_first (c := c) (isFree_free pos) sum.thick φ π tracks fun a w => (onto a w).trans (ENNReal.ofReal_le_ofReal small.2))
    fun j a w => (congrArg (Rk ⊤) (LinearMap.range_comp (φ.app a).hom ((π j).app a).hom)).trans_le
      ((Rk.top_map_le ..).trans ((add_le_add ((tracks j a).coker (r := 0) (isWhole_next ..).onto (isWhole_next ..).onto
        (.of_forall fun _ => (Rk.eq_zero fun v _ => Function.surjective_eval (β := fun j => (M j).obj _) j v).le)) (onto a w)).trans (zero_add _).le))

end FormsAsCovers.Summit.Robustness.Covers
