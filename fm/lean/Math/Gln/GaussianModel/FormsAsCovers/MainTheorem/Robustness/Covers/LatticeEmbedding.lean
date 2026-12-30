import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.SiteRenumbering
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.ThickSublattice
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.LimitModuloNegligible
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.AmpleDegreeAxes

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open scoped ENNReal
local notation "I" => ℕ × ℕ × ℕ

variable {P V : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M N : Y.Mod H} {a b h : Deg H} [AddCommGroup V] [Module Y.Cᵐᵒᵖ V]
  {ρ : Y.Fn →+* Module.End Y.Cᵐᵒᵖ V} {r : ℝ}

variable (ρ M) in
structure Into where
  val (a : Deg H) : M.obj a →ₗ[Y.Cᵐᵒᵖ] V
  comm ⦃a b : Deg H⦄ ⦃s : Y.Ring⦄ : s ∈ Y.all.sec ↑(b - a) → ∀ v, val b (mul M a b s v) = ρ (Y.fn s) (val a v)

def Into.IsInjective (e : Into M ρ) : Prop := ∀ ⦃a : Deg H⦄, IsConvex a.1 → Function.Injective (e.val a)

abbrev Part.into (N : Part H ρ) : Into N.mod ρ := ⟨fun a => (N.row a).subtype, fun _ _ _ => N.val_mul⟩

theorem mul_twist (M : Y.Mod H) (s) : mul (M.twist h) a b s = mul M (a + h) (b + h) s := by rw [Over.mul.eq_def M, add_sub_add_right_eq_sub]

def Into.comp (e : Into N ρ) (f : M ⟶ N.twist h) : Into M ρ := ⟨fun a => e.val (a + h) ∘ₗ (f.app a).hom, fun a b s m v => by
  rw [LinearMap.comp_apply, map_mul_apply f, mul_twist]; exact e.comm (mem_shift m h) _⟩

def homOf (f : ∀ a, M.obj a →ₗ[Y.Cᵐᵒᵖ] N.obj a) (h : ∀ ⦃a b : Deg H⦄ ⦃s⦄, s ∈ Y.all.sec ↑(b - a) → ∀ v, f b (mul M a b s v) = mul N a b s (f a v)) : M ⟶ N :=
  GrMod.homMk (fun a => ModuleCat.ofHom (f a)) fun a b x m => by
    obtain ⟨s, k, rfl⟩ := exists_of m
    exact ModuleCat.hom_ext (LinearMap.ext (h k))

theorem Into.of_iso (e : Into M ρ) (f : M ⟶ N) (big : X.IsBig H) (iso : ∀ a : Deg H, IsConvex a.1 → IsIso (f.app a)) :
    ∃ e' : Into N ρ, ∀ a : Deg H, IsConvex a.1 → e'.val a ∘ₗ (f.app a).hom = e.val a := by
  choose c cv le using fun a : Deg H => show ∃ c : Deg H, IsConvex (a + c).1 ∧ IsConvex c.1 ∧ 0 ≤ c.1 from
    let ⟨K, z, l⟩ := ((eventually_ge_atTop 0).and ((Transport.IsAmple.polar (A := Y.all.rich H)).eventually a)).exists
    ⟨K • Tests.Space.polar H, add_comm _ a ▸ l.1, Divisors.smul_mem z H.2, smul_nonneg z big.nonneg⟩
  choose u k using fun a (c : IsConvex (a : Deg H).1) => show ∃ u : N.obj a →ₗ[Y.Cᵐᵒᵖ] V, ∀ v, u (f.app a v) = e.val a v from
    have := iso a c; ⟨e.val a ∘ₗ (inv (f.app a)).hom, by simp⟩
  have comm {a b : Deg H} {s} (x y) (m : s ∈ Y.all.sec ↑(b - a)) : ∀ v, u b y (mul N a b s v) = ρ (Y.fn s) (u a x v) :=
    have := iso a x; (ConcreteCategory.bijective_of_isIso (f.app a)).2.forall.2 fun v => by rw [k, ← e.comm m, ← k b y]; exact congrArg _ congr($(f.comm ..) v).symm
  have one (a : Deg H) {c : Deg H} (z : 0 ≤ c.1) : 1 ∈ Y.all.sec ↑(a + c - a) := Y.all.one (by rwa [add_sub_cancel_left])
  refine ⟨⟨fun a => u _ (cv a) ∘ₗ (mul N a _ 1).hom, fun a b s m v => ?_⟩, fun a x => LinearMap.ext fun v => (comm x (cv a) (one a (le a).2) _).trans (by simp [k])⟩
  have top : IsConvex (b + c b + c a).1 := Divisors.add_mem (cv b) (le a).1
  have n : s ∈ Y.all.sec ↑(b + c b + c a - (a + c a)) := Y.sec_le (fun p => by have := (le b).2 p; simp at this ⊢; linarith) m
  have x := comm (cv b) top (one _ (le a).2) (mul N b _ 1 (mul N a b s v))
  have y := comm (cv a) top n (mul N a _ 1 v)
  rw [mul_mul (one b (le b).2) (one _ (le a).2), mul_mul m (by rw [add_assoc, mul_one]; exact one b (add_nonneg (le b).2 (le a).2))] at x
  rw [mul_mul (one a (le a).2) n] at y
  simp only [mul_one, one_mul, map_one] at x y; exact x.symm.trans y

abbrev reindexSites (Y : X.Over) := ModuleCat.restrictScalars.{0} (MulSemiringAction.toRingHom 𝔖 Y.C regroup⁻¹).op

theorem mul_next (L : Flat fun _ => M) {s} (m : s ∈ Y.flat.all.sec ↑(b - a)) (v) :
    unspread L.mod b (mul (Over.spread L.mod) a b s v) = Free.act L a b (ev (Y.flat.fn s)) (unspread L.mod a v) := by
  rw [unspread_mul _ m, ← fn_toEven]; exact Subtype.ext ((L.mul_apply (toEven_mem m) _).trans (Free.act_val L (fn_mem_wideSec (toEven_mem m)) _).symm)

theorem ev_mem_wide {D s} (m : s ∈ Y.flat.all.sec D) : ev (Y.flat.fn s) ∈ Y.wideSec D := fn_toEven (Y := Y.flat) ▸ fn_mem_wideSec (toEven_mem m)

theorem exists_next_hom (big : X.IsBig H) (thick : AreUniformlyThick tripleUltrafilter.1 fun _ => M) (L : Flat fun _ => M) (L' : Flat fun _ => N) (f : M ⟶ N.twist h) :
    ∃ g : Over.spread L.mod ⟶ (Over.spread L'.mod).twist h, ∀ a, (next L a).Tracks (next L' (a + h)) (fun _ => (f.app a).hom) (g.app a).hom := by
  choose g e using fun a => Power.exists_factor (K := Y.C) (V := M.obj a) (L.lim a) ((L'.lim (a + h)).comp ((f.app a).hom.toAddMonoidHom.compLeft I)) L.lim_surjective
    (fun v z => L'.lim_eq_zero.2 (squeeze (L.lim_eq_zero.1 z) fun q => by simpa [Submodule.map_span] using! Rk.map_le (f.app a).hom (_ ∙ v q) ⊥))
    (fun _ _ => (L.lim_smul ..).symm) fun c v => (L'.lim_smul c _).symm.trans (congrArg (L'.lim _) (funext fun _ => ((f.app a).hom.map_smul ..).symm))
  replace e (a v) : g a (L.lim a v) = L'.lim (a + h) fun q => f.app a (v q) := e a v
  have up {a b : Deg H} {s} (m : s ∈ Y.wideSec ↑(b - a)) : s ∈ Y.wideSec ↑(b + h - (a + h)) := by rwa [add_sub_add_right_eq_sub]
  refine ⟨homOf (N := (Over.spread L'.mod).twist h) (fun a => ((reindexSites Y.flat).map (ModuleCat.ofHom (g a))).hom) fun a b s m v => ?_, e⟩
  rw [mul_twist]
  refine (congrArg (g b) (mul_next L m v)).trans (.trans ?_ (mul_next L' (mem_shift m h) _).symm)
  refine comm_of_seq big thick L (W := fun a => L'.mod.obj (a + h)) (fun a b => Free.act L' (a + h) (b + h)) g saturated_bot
    (fun x y => Free.act_act L' (up x) (up y)) (fun m k v => ?_) (ev_mem_wide m) _
  rw [e, e, Free.act_lim L' (fun q => mem_shift (m q) h) (up k)]
  exact congrArg _ (funext fun q => by rw [map_mul_apply f, mul_twist])

variable (ρ) in
structure LimitAmbientSpace where
  U : Type
  [group : AddCommGroup U]
  [module : Module Y.flat.Cᵐᵒᵖ U]
  act : Y.flat.Fn →+* Module.End Y.flat.Cᵐᵒᵖ U
  p : Limit Y.C Y.flat.C U fun _ => V
  closed : Saturated (⊥ : Submodule Y.flat.Cᵐᵒᵖ U)
  eq (a : I → Y.Fn) : p.Tracks p (fun q => ρ (ev (a q))) (act (mk₃ a))
  into {H : (convex P).Convex} {M : Y.Mod H} (L : Flat fun _ => M) (e : Into M ρ) : X.IsBig H → AreUniformlyThick tripleUltrafilter.1 (fun _ => M) →
    ∃ e' : Into (Over.spread L.mod) act, (∀ a, (next L a).Tracks p (fun _ => e.val a) (e'.val a)) ∧ (e.IsInjective → e'.IsInjective) ∧
      ∀ {a b : Deg H} {s}, s ∈ Y.wideSec ↑(b - a) → (e'.val a).range ≤ (e'.val b).range.comap (act s)

attribute [instance] LimitAmbientSpace.group LimitAmbientSpace.module

abbrev LimitAmbientSpace.sub (W : LimitAmbientSpace ρ) (A : Submodule Y.Cᵐᵒᵖ V) := W.p.lim fun _ => A

theorem LimitAmbientSpace.Rk_le (W : LimitAmbientSpace ρ) (A B) : Rk (W.sub A) (W.sub B) ≤ Rk A B := W.p.los (.of_forall fun _ => le_rfl)

theorem nearly_move (J) {ε D s} : Y.IsNearly ε D s → Y.IsNearly ε D (move J s) := fun ⟨τ, x, b, y, l, k⟩ => by
  obtain ⟨g, e⟩ := QuaternionForms.exists_move_eq J s
  have eq (s) : Y.fn (g • s) = g • Y.fn s := (UltraPower.smul_mk ..).symm
  exact ⟨_, Y.hasSwaps.copy g x, _, Y.hasSwaps.copy g y, by simpa only [eq, Laurent.rank_smul], by rwa [e, eq, eq, ← smul_mul', ← smul_sub, Laurent.rank_smul]⟩

theorem nearby_move (J D) : Tendsto (QuaternionForms.move J) (Y.nearby D) (Y.nearby D) := ((hasBasis_nearby D).tendsto_iff (hasBasis_nearby D)).2 fun ε z => ⟨ε, z, fun _ => nearly_move J⟩

theorem move_wide (J) {D s} : s ∈ Y.wideSec D → move J s ∈ Y.wideSec D :=
  Or.imp (fun e => e ▸ map_zero (moveHom J)) fun ⟨V, c, l, _, e, t⟩ => ⟨V, c, l, _, e ▸ (move_mk₃ ..).symm, (nearby_move J V).comp t⟩

theorem Wide.exists_val (W : Wide ρ) (big : X.IsBig H) (thick : AreUniformlyThick tripleUltrafilter.1 fun _ => M) (L : Flat fun _ => M) (e : Into M ρ) : ∃ f : ∀ a, L.mod.obj a →ₗ[Y.flat.Cᵐᵒᵖ] W.U,
    (∀ a v, f a (L.lim a v) = W.π (.mk _ fun q => e.val a (v q))) ∧ (∀ {a b : Deg H} {s}, s ∈ Y.wideSec ↑(b - a) → ∀ v, f b (Free.act L a b s v) = W.act s (f a v)) ∧
      ∀ a, Function.Injective (e.val a) → Function.Injective (f a) := by
  choose g k using fun a => Power.exists_factor (K := Y.C) (V := M.obj a) (L.lim a) ((Power.mk Y.C).comp ((e.val a).toAddMonoidHom.compLeft I)) L.lim_surjective
    (fun v z => Power.mk_eq_zero.2 (squeeze (L.lim_eq_zero.1 z) fun q => by simpa [Submodule.map_span] using! Rk.map_le (e.val a) (_ ∙ v q) ⊥))
    (fun _ _ => (L.lim_smul ..).symm) fun c v => (Power.smul_mk c _).trans (congrArg (Power.mk _) (funext fun _ => ((e.val a).map_smul ..).symm))
  replace k (a v) : g a (L.lim a v) = .mk _ fun q => e.val a (v q) := k a v
  refine ⟨fun a => W.π ∘ₗ g a, fun a v => congrArg W.π (k a v), fun m v => ?_, fun a c => LinearMap.ker_eq_bot.1 (bot_unique (saturated_bot ?_))⟩
  · refine comm_of_seq big thick L (W := fun _ => W.U) (fun _ _ => W.act) (W.π ∘ₗ g ·) W.closed (by simp) (fun {a b s} m _ v => ?_) m v
    simp only [LinearMap.comp_apply, k, e.comm (m _)]; exact W.eq ..
  obtain ⟨Z, null, share⟩ := W.ker
  refine Rk.zero_trans (bot_unique ((Rk.comap_le (g a) _ Z).trans null.le)) (Rk.eq_zero (L.lim_surjective.forall.2 fun v m => L.lim_eq_zero.2 ?_))
  obtain ⟨y, z, t⟩ := share _ (k a v ▸ Submodule.mem_comap.1 m)
  refine squeeze (by simpa [z] using t.add (ENNReal.Tendsto.mul_const (b := Rk (e.val a).range ⊥) (ENNReal.tendsto_ofReal (tendsto_mk₃ y))
    (.inr (ne_top_of_le_ne_top (L.finite 0 a) (le_self_add.trans (Rk.range_add_ker _).le))))) fun q => ?_
  rw [← Rk.map_add_ker (e.val a), LinearMap.ker_eq_bot.2 c, inf_bot_eq, Rk.self, add_zero, Submodule.map_span, Set.image_singleton,
    ← Rk.add_of_le (inf_le_left (b := (ρ (y q)).range)) bot_le, Rk.self_inf, ← ofReal_norm]
  refine add_le_add le_rfl ((Rk.mono_left (inf_le_inf_right _ (by simp))).trans (Bridge.share_le Y.C Rk ρ ((UltraPower.mk_surjective late).forall.2 ?_) _))
  rintro c _ ⟨v, rfl⟩
  exact ⟨_, (e.comm (b := a) (s := Y.const c) (const_mem_sub c a) v).trans (by rw [fn_const])⟩

set_option maxHeartbeats 800000 in
variable (ρ) in
theorem nonempty_backports : Nonempty (LimitAmbientSpace ρ) := by
  obtain ⟨W⟩ := nonempty_wide ρ
  let F := reindexSites Y.flat
  let v : (I → V) →+ W.U := W.π.toAddMonoidHom.comp (Power.mk Y.C)
  refine ⟨F.obj (.of _ W.U), RingHom.comp (.mk' ⟨⟨fun g => (F.map (ModuleCat.ofHom g)).hom, rfl⟩, fun _ _ => rfl⟩ fun _ _ => rfl) (W.act.comp ev),
    ⟨MulSemiringAction.toRingHom 𝔖 _ regroup, v, fun c x => ?_⟩, by exact closed_sited (V := W.U) regroup⁻¹ W.closed, fun a x => ?_, fun L e big thick => ?_⟩
  · change op (regroup⁻¹ • regroup • mk₃ c) • W.π (.mk _ x) = W.π (.mk _ _)
    rw [inv_smul_smul, ← map_smul, Power.smul_mk]
  · exact (congrArg (W.act · (v x)) (move_mk₃ _ a)).trans (W.eq ..)
  obtain ⟨f, val, comm, inj⟩ := W.exists_val big thick L e
  exact ⟨⟨fun a => (F.map (ModuleCat.ofHom (f a))).hom, fun a b s m v => (congrArg (f b) (mul_next L m v)).trans (comm (ev_mem_wide m) _)⟩, val, fun h a c => inj a (h c),
    fun m _ ⟨v, e⟩ => ⟨_, e ▸ comm (move_wide _ m) v⟩⟩

variable (ρ r) in
def IsImage (A : Deg H → Submodule Y.Cᵐᵒᵖ V) (injective : Prop := False) : Prop := ∃ E : Y.Sheaf H, (∀ a : Deg H, IsConvex a.1 → E.size a = r * X.vol a) ∧
  (∃ (U : Type) (_ : AddCommGroup U) (_ : Module Y.Cᵐᵒᵖ U) (σ : Y.Fn →+* Module.End Y.Cᵐᵒᵖ U) (e : Into E.M σ), e.IsInjective) ∧
  ∃ e : Into E.M ρ, (injective → e.IsInjective) ∧ ∀ a : Deg H, IsConvex a.1 → A a = Rk.closure (e.val a).range

theorem IsImage.sub_le_comap_act {A : Deg H → _} {o} (h : IsImage ρ r A o) (big : X.IsBig H) (W : LimitAmbientSpace ρ) : IsImage W.act r (W.sub <| A ·) o ∧
    ∀ {a b : Deg H} {s}, IsConvex a.1 → IsConvex b.1 → s ∈ Y.wideSec ↑(b - a) → W.sub (A a) ≤ (W.sub (A b)).comap (W.act s) := by
  obtain ⟨E, size, ⟨U, _, _, σ, i, inj⟩, e, one, eq⟩ := h
  obtain ⟨N, f, t⟩ := E.exists_tidy
  obtain ⟨L⟩ := nonempty_flat big (fun a => (ENNReal.exists_nat_gt ((t.steady (h := Tests.Space.polar H) H.2).plain.isOver a).finite).imp fun _ l _ => l.le) t.thick
  obtain ⟨⟨W'⟩, ⟨i', x⟩, e', y⟩ := And.intro (nonempty_backports σ) (And.intro (i.of_iso f big t.iso) (e.of_iso f big t.iso))
  obtain ⟨⟨j, -, inj', -⟩, k, tracks, one', wide⟩ := And.intro (W'.into L i' big t.thick) (W.into L e' big t.thick)
  have onto (a c) : Function.Surjective (f.app a).hom := have := t.iso a c; (ConcreteCategory.bijective_of_isIso (f.app a)).2
  have range (a : Deg H) (c : IsConvex a.1) : W.sub (A a) = Rk.closure (k.val a).range := by
    rw [eq a c, ← y a c, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 (onto a c))]; exact W.p.lim_closure.trans ((tracks a).range (isWhole_next L a).onto)
  exact ⟨⟨(t.flat L big).spread, fun a c => ((t.isLike L big).size c).trans (size a c),
    ⟨_, _, _, _, j, inj' fun a c => .of_comp_right (by rw [← LinearMap.coe_comp, x a c]; exact inj c) (onto a c)⟩, k,
    fun h => one' fun a c => .of_comp_right (by rw [← LinearMap.coe_comp, y a c]; exact one h c) (onto a c), range⟩,
    fun x y m => by rw [range _ x, range _ y, ← Rk.closure_comap]; exact Rk.closure_mono (wide m)⟩

theorem IsImage.isImage_limitAmbientSpace {A : Deg H → _} {o} (h : IsImage ρ r A o) (big : X.IsBig H) (W : LimitAmbientSpace ρ) : IsImage W.act r (W.sub <| A ·) o := (h.sub_le_comap_act big W).1

end FormsAsCovers.Summit.Robustness.Covers
