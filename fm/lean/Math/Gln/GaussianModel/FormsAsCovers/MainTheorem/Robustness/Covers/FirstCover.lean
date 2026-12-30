import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.RelationInLimit

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt Rounding ground)
open scoped ENNReal
local notation "I" => ℕ × ℕ × ℕ

variable {P V : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {N : Y.Mod H} {a b e h p u : Deg H} {K T θ δ η r : ℝ} {ω : ℝ → ℝ}
  [AddCommGroup V] [Module Y.Cᵐᵒᵖ V] {ρ : Y.Fn →+* Module.End Y.Cᵐᵒᵖ V} {A B : Submodule Y.Cᵐᵒᵖ V}

structure InConvexDegreeRange (T : ℝ) (u : Deg H) (K : ℝ) (p a : Deg H) : Prop where
  low : Cvx (a - T • u)
  high : Cvx (K • p - a)

theorem cvx (am : IsAmple (Y.all.rich H) u) : Cvx u := am.nef

theorem ample_of (am : IsAmple (Y.all.rich H) u) (z : 0 < T) (c : Cvx (a - T • u)) (Y' : X.Over) : IsAmple (Y'.all.rich H) a := by
  simpa using! (am.smul z).add (g := a - T • u) c

theorem InConvexDegreeRange.mono {T' K'} (w : InConvexDegreeRange T u K p a) (x : Cvx u) (y : Cvx p) (l : T' ≤ T) (k : K ≤ K') : InConvexDegreeRange T' u K' p a :=
  ⟨(w.low.add (x.smul (sub_nonneg.2 l))).congr, (w.high.add (y.smul (sub_nonneg.2 k))).congr⟩

theorem isExactAt_twist {𝔸 : Axes (Y.all.deg H) d} (k : IsExactAt 𝔸 N (a + h)) : IsExactAt 𝔸 (N.twist h) a :=
  (congrArg (fun g => Function.Exact (koszul 𝔸 N g) (koszul 𝔸 N g)) (funext fun T => add_right_comm a h (T.card • 𝔸.h))).mp k

variable (X) in
set_option maxHeartbeats 400000 in
theorem exists_first (K : ℝ) : ∀ᶠ K' in atTop, ∀ {ω T η}, Tendsto ω (𝓝[>] 0) (𝓝 0) → 0 < T → 0 < η → ∀ s, ∃ m > 0, ∀ {Y : X.Over} {H} {p u h : Deg H} {𝒵 r} {N : Y.Mod H}
    (L : Flat fun _ => N) (pos : 0 < r), X.IsBig H → IsAmple (Y.all.rich H) u → Cvx (p - u) → IsDeep p K' ω 𝒵 N s → In 1 p h → r * X.vol u = m →
    ∃ φ : Free.module Y pos H ⟶ (Over.spread L.mod).twist h, ∀ a, InConvexDegreeRange T u K p a → Rk ⊤ (φ.app a).hom.range ≤ .ofReal η := by
  filter_upwards [eventually_ge_atTop (676 * ((d + 1) * |K| + 2)), eventually_ge_atTop (2 * (d + 2) : ℝ)] with K' far near ω T η lim T0 η0 s
  have z : 0 < η / (d + 1) / 3 := by positivity
  obtain ⟨θ, small, mem, -, lt⟩ := (((tendsto_deepModuleThinness lim d (d + 2) s).eventually_le_const z).and (inter_mem (Ioc_mem_nhdsGT one_pos) (Ioo_mem_nhdsGT T0))).exists
  have θ0 := mem.1
  obtain ⟨m, m0, large⟩ := ((eventually_gt_atTop 0).and (((tendsto_const_nhds (x := (cost d (d + 2) * s) * (cost d (d + 2) * s))).div_atTop
    (tendsto_id.const_mul_atTop (pow_pos θ0 d))).eventually_le_const z)).exists
  refine ⟨m, m0, fun {Y H p u h 𝒵 r N} L pos big au c deep x eq => ?_⟩
  have cu : Cvx u := au.nef
  have am : IsAmple (Y.all.rich H) p := ample_of au one_pos c.congr Y
  have cp : Cvx p := am.nef
  have k : Cvx (θ • p - θ • u) := (c.smul θ0.le).congr
  have v := (In.of (cu.smul θ0.le) k).mono cp mem.2
  have d0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have D := deep.mono am near
  have x₁ := x.mono cp (K' := d + 2) (by linarith)
  have x₂ := (x.add v).mono cp (K' := d + 2) (by linarith)
  obtain ⟨ker, diff⟩ := D.thin am (by simp) x₁ x₂ mem (cu.smul θ0.le) k
  obtain ⟨φ, le⟩ := Free.exists_large_hom L big (D.steady am (by simp) lim (x.mono cp (by linarith))) (cu.smul θ0.le) (vol_pos big (au.smul θ0)) pos ker
  refine ⟨φ, fun a w => ?_⟩
  have one : Rk ⊤ (φ.app (θ • u)).hom.range ≤ .ofReal (η / (d + 1)) := by
    have fin := Rk_row_ne_top (((L.isPlain fun _ => deep.plain.isOver).spread.isOver (θ • u + h)).finite)
    have sum := congrArg ENNReal.toReal (Rk.add_of_le (le_top (a := (φ.app (θ • u)).hom.range)) bot_le)
    rw [ENNReal.toReal_add (fin _ _) (fin _ _)] at sum
    replace sum := sum.trans (dim_spread.trans (tendsto_nhds_unique (L.tendsto_dim (θ • u + h)) tendsto_const_nhds))
    have top := div_le_div_of_nonneg_right (mul_le_mul (D.dim_le am (by simp) x₁) (D.dim_le am (by simp) x₂) dim_nonneg (dim_nonneg.trans (D.dim_le am (by simp) x₁)))
      (mul_pos (pow_pos θ0 d) m0).le
    rw [show r * X.vol ↑(θ • u) = θ ^ d * m by rw [Submodule.coe_smul, X.vol_smul cu θ0.le, ← eq]; ring, mul_one_sub, ← mul_div_assoc] at le
    rw [show dim N (θ • u + h) = dim N (h + θ • u) by rw [add_comm]] at sum
    exact (ENNReal.le_ofReal_iff_toReal_le (fin _ _) (by positivity)).2 (by dsimp only [id] at large; linarith [(abs_le.1 diff).2])
  have ae : IsAmple (Y.flat.all.rich H) (a - θ • u) := ample_of au (sub_pos.2 lt) w.low.congr _
  have i : In |K| p (a - θ • u) := (In.of (cvx ae) (w.high.add (cu.smul θ0.le)).congr).mono cp (le_abs_self K)
  have K0 := abs_nonneg K
  have key := Free.coker_succ_le (𝔸 := ae.axes) φ (g := θ • u - d • (a - θ • u)) (isExactAt_twist ((deep.mono am far).exactAt_next am (by positivity) L
    (((v.add (i.smul d0).neg).add x).mono cp (by linarith)).congr ((((v.add i).add x).mono cp (by nlinarith)).congr (by rw [ae.axes_h]; module))))
  rw [show θ • u - d • (a - θ • u) + (d + 1) • ae.axes.h = a by rw [ae.axes_h]; module, show θ • u - d • (a - θ • u) + d • ae.axes.h = θ • u from sub_add_cancel ..] at key
  grw [key, one, ← Nat.cast_succ (R := ℝ≥0∞), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), Nat.cast_succ, mul_div_cancel₀ _ (by positivity)]

variable (Y) (pos : 0 < r)

abbrev ambientAction : Y.flat.Fn →+* Module.End Y.flat.Cᵐᵒᵖ (Free.FreeAmbientModule Y pos) := Module.toModuleEnd _ _

variable (H) in
abbrev free : Part H (ambientAction Y pos) := ⟨fun a => Free.rows Y pos a, fun a _ => ne_top_of_le_ne_top ((Rk.top_bot_subtype _).symm.trans_ne
  ((Free.isPlain (Y := Y) (pos := pos)).isOver a).finite) (Rk.anti_right bot_le), fun a b _ m _ k => sub_add_cancel b.1 a.1 ▸ Free.smul_mem_rows m k⟩

variable {Y} in
theorem isImage_free {U : Type} [AddCommGroup U] [Module Y.flat.Cᵐᵒᵖ U] {σ : Y.flat.Fn →+* Module.End Y.flat.Cᵐᵒᵖ U} (e : Into (Free.module Y pos H) σ) {exact : Prop}
    (i : exact → e.IsInjective) : IsImage σ r (fun a => Rk.closure (e.val a).range) exact :=
  ⟨Free.sheaf Y pos H, fun _ => Free.dim_module, ⟨_, _, _, _, (free Y H pos).into, fun _ _ => Subtype.val_injective⟩, e, i, fun _ _ => rfl⟩

variable {Y}

variable (r) in
structure Part.IsFree (Γ : Part H ρ) : Prop where
  plain : IsPlain Γ.mod
  closed (a : Deg H) : Rk.Closed (Γ.row a)
  dim {a : Deg H} : Cvx a → dim Γ.mod a = r * X.vol a
  image : IsImage ρ r Γ.row True

theorem isFree_free : (free Y H pos).IsFree r := ⟨Free.isPlain, fun _ => Rk.closed_closure _, Free.dim_module, by
  convert isImage_free pos (free Y H pos).into (exact := True) fun _ _ _ => Subtype.val_injective with a
  exact ((congrArg Rk.closure (Submodule.range_subtype _)).trans (Rk.closed_closure _).closure_eq).symm⟩

theorem LimitAmbientSpace.Rk_map (W : LimitAmbientSpace ρ) {f y : I → Y.Fn} {x} (h : ∀ᶠ q in tripleUltrafilter, Rk (A.map (ρ (ev (f q)))) (B ⊔ (ρ (ev (y q))).range) ≤ x) :
    Rk ((W.sub A).map (W.act (mk₃ f))) (W.sub B ⊔ (W.act (mk₃ y)).range) ≤ x := by
  rw [← Rk.closure_left, ← (W.eq f).map, ← Rk.closure_right]
  refine (Rk.anti_right (sup_le (le_sup_left.trans (Rk.le_closure _)) ?_)).trans ((W.p.Rk_sup _).trans (W.p.los h))
  simp only [← Submodule.map_top]; rw [(W.eq y).map]; exact Rk.closure_mono (le_sup_of_le_right (Submodule.map_mono le_top))

namespace Part
variable {Γ : Part H ρ} (φ : Γ.mod ⟶ N.twist h)

abbrev pull (S : Submodule Y.Cᵐᵒᵖ (N.obj (a + h))) : Submodule Y.Cᵐᵒᵖ V := (S.comap (φ.app a).hom).map (Γ.into.val a)

theorem Rk_pull (S S' : Submodule Y.Cᵐᵒᵖ (N.obj (a + h))) : Rk (pull φ S) (pull φ S') ≤ Rk S S' := (Rk.map_le ..).trans (Rk.comap_le ..)

theorem Rk_pull_sup (S S' : Submodule Y.Cᵐᵒᵖ (N.obj (a + h))) : Rk (Γ.row a) (pull φ S ⊔ pull φ S') ≤ Rk ⊤ (S ⊔ S') + 2 * Rk ⊤ (φ.app a).hom.range := by
  rw [← Submodule.map_sup, ← (Γ.row a).map_subtype_top]
  refine (Rk.map_le (Γ.into.val a) ..).trans ((Rk.anti_right (Submodule.comap_map_eq_self (f := (φ.app a).hom) (le_sup_of_le_left (LinearMap.ker_le_comap _))).le).trans ?_)
  rw [← Rk.map_left, Submodule.map_sup, Submodule.map_comap_eq, Submodule.map_comap_eq, two_mul]
  exact (Rk.mono_left le_top).trans ((Rk.triangle _ (S ⊔ S') _).trans (add_le_add le_rfl ((Rk.sup_sup ..).trans
    (add_le_add ((Rk.inf_self ..).trans_le (Rk.mono_left le_top)) ((Rk.inf_self ..).trans_le (Rk.mono_left le_top))))))

theorem moves_pull {R : ∀ a, Submodule Y.Cᵐᵒᵖ (N.obj a)} {f σ q} (plain : IsPlain Γ.mod) (z : 0 ≤ δ) (k : Respects p R θ δ (a + h) (b + h) f)
    (r : IsRatio p θ (b - a) e (Transport.ground Y f) σ q) : Rk ((pull φ (R (a + h))).map (ρ (Transport.ground Y f)))
      (pull φ (R (b + h)) ⊔ (ρ (Transport.ground Y f * Y.fn σ - Y.fn q)).range) ≤ .ofReal (dim Γ.mod a - (1 - θ) * dim Γ.mod (a - e) + δ) := by
  have mσ : σ ∈ Y.all.sec ↑(a - (a - e)) := by rw [sub_sub_cancel]; exact r.den
  have mq : q ∈ Y.all.sec ↑(b - (a - e)) := by rw [← sub_add]; exact r.num
  replace k := k (add_sub_add_right_eq_sub b a h ▸ r)
  rw [add_sub_right_comm] at k
  have rank := (Γ.kernels (a - e) e).le (plain.isOver _) r.convex r.den
  rw [sub_add_cancel] at rank
  have small : dim Γ.mod a - reach Γ.mod (a - e) a σ ≤ dim Γ.mod a - (1 - θ) * dim Γ.mod (a - e) := by nlinarith [r.rank, dim_nonneg (M := Γ.mod) (a := a - e)]
  rw [← coker_eq (Γ.finite a)] at small
  let S := ((R (a + h)).comap (φ.app a).hom).comap (mul Γ.mod (a - e) a σ).hom
  rw [ENNReal.ofReal_add (ENNReal.toReal_nonneg.trans small) z]
  refine (Rk.triangle _ (((S.map (mul Γ.mod (a - e) a σ).hom).map (Γ.into.val a)).map (ρ (Transport.ground Y f))) _).trans (add_le_add ?_ (le_trans ?_ k))
  · grw [Rk.map_le, Rk.map_le, Submodule.map_comap_eq, Rk.inf_self, ← small, ENNReal.ofReal_toReal (Rk_row_ne_top (Γ.finite a) _ _)]; exact Rk.mono_left le_top
  refine le_trans (Rk.mono_left (X' := (S.map (mul Γ.mod (a - e) b q).hom).map (Γ.into.val b) ⊔ (ρ (Transport.ground Y f * Y.fn σ - Y.fn q)).range) ?_) ((Rk.sup_sup ..).trans ?_)
  · rintro _ ⟨_, ⟨_, ⟨v, m, rfl⟩, rfl⟩, rfl⟩
    exact Submodule.mem_sup.2 ⟨_, ⟨_, ⟨v, m, rfl⟩, rfl⟩, _, ⟨Γ.into.val _ v, rfl⟩, (congrArg (· + _) (Γ.into.comm mq v)).trans (.trans (by simp) (congrArg _ (Γ.into.comm mσ v).symm))⟩
  grw [Rk.self, add_zero, Rk.map_le, ← Rk.map_left]
  refine Rk.mono_left ?_
  rintro _ ⟨_, ⟨v, m, rfl⟩, rfl⟩
  have e {c} (s) : φ.app c (mul Γ.mod _ c s v) = mul N (a - e + h) (c + h) s (φ.app _ v) := by rw [map_mul_apply φ, mul_twist]
  exact ⟨φ.app _ v, (congrArg (· ∈ R (a + h)) (e σ)).mp m, (e q).symm⟩

abbrev ker : Part H ρ := ⟨fun a => pull (a := a) φ ⊥, fun a Z => ne_top_of_le_ne_top (Γ.ne_top a Z) (Rk.mono_left (Submodule.map_subtype_le ..)), by
  rintro a b s m _ ⟨v, i : φ.app a v = 0, rfl⟩
  exact ⟨_, (map_mul_apply φ v).trans (by rw [i, map_zero]), Γ.into.comm m v⟩⟩

end Part

end FormsAsCovers.Summit.Robustness.Covers
