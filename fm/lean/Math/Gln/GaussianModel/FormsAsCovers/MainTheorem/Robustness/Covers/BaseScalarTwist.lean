import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.NarrowUnitConjugation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.ApproximateSectionLimits
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.FineSheafDeepModule

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt Rounding ground)
open Summit.Transport (Rating Twist)
open Diagonal.PartialClassEmbedding (groundFn)
open scoped ENNReal
local notation "I" => ℕ × ℕ × ℕ

variable {P α β : Type} [Divisors P] [Fintype α] [Fintype β] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M N : Y.Mod H} {a b p : Deg H} {K s w θ θ' δ : ℝ}
  {ω : ℝ → ℝ} {𝒵 : Set (P → ℝ)}

theorem IsDeep.multiple (h : IsDeep p (26 * K) ω 𝒵 M s) (am : IsAmple (Y.all.rich H) p) (z : 0 < K) (m : IsMultiple w M N) (i : w ∈ Set.Icc 0 1) (o : IsPlain N) :
    IsDeep p K (w * ω ·) 𝒵 N (w * s) where
  plain := o
  thick := areThick_multiple h.thick m i.2 h.finite (o.isOver · |>.finite)
  firm a ε q := (h.firm a ε q).mono fun _ k => (m.kernels i.1 k).mono (mul_le_of_le_one_left q.le i.2)
  exact _ k := ⟨k.axes, rfl, Transport.Same.left, fun _ x y => have := o.space; Transport.Frame.isExactAt_of_defect x y fun a near => by
    have e := h.exact
    rw [show (26 * K) • p = (2 : ℝ) • (13 : ℝ) • K • p by module] at e
    replace e := ENNReal.ofReal_eq_zero.1 ((Transport.Frame.gap_eq k.axes h.finite a).1.symm.trans (e.defect ((am.smul z).smul (by simp)) h.finite near))
    refine (Transport.Frame.gap_eq k.axes (o.isOver · |>.finite) a).1.trans (ENNReal.ofReal_eq_zero.2 ?_)
    simp only [Transport.Frame.gap, m.dim, m _ _ _] at e ⊢; nlinarith [i.1]⟩
  size := by simpa only [m.dim, ← Finset.mul_sum] using mul_le_mul_of_nonneg_left h.size i.1
  kernels n l θ k := m.kernels i.1 (h.kernels n l θ k)
  kills v k n a b x y e := by rw [m.reach, (h.mono am (K := K) (by linarith)).kills v k n a b x y e, mul_zero]

theorem IsDeep.twisted (h : IsDeep p (676 * K) ω 𝒵 M s) (am : IsAmple (Y.all.rich H) p) (big : X.IsBig H) (z : 0 < K) (L : Flat fun _ => M) {S : Rating X} {Z} (T : S.Twisted (Y := Y) Z) :
    IsDeep p K (slower ω s) 𝒵 (T.mod L) s where
  plain := ⟨inferInstance, fun a => T.isOver L (h.plain.isOver a)⟩
  thick := T.areThick L big h.thick
  firm a ε q := by
    obtain ⟨δ, k, pos : 0 < δ⟩ := ((h.firm a ε q).and self_mem_nhdsWithin).exists
    filter_upwards [Ioo_mem_nhdsGT pos] with x m using T.kernels L big (h.plain.isOver a) (sub_pos.2 m.2) (Cvx.polar.smul m.1.le) (by rwa [← add_smul, add_sub_cancel])
  exact := (T.inherits L big h.thick (by norm_num) Transport.flatIsExact fun near le => T.mapRank_le L near le big h.thick).exact (am.smul z) (fun a _ => h.plain.isOver a)
    (by rw [smul_smul]; exact h.exact)
  size := (Finset.sum_congr rfl fun _ _ => T.dim_mod L _).trans_le h.size
  kernels n l θ m := by
    rw [slower]; split
    · obtain ⟨δ, q, k⟩ := (eventually_narrow am m.1).exists
      exact T.kernels L big (h.plain.isOver _) q ((cvx am).smul m.1.le) ((h.kernels n l (2 * θ) ⟨by linarith [m.1], by linarith⟩).anti (h.finite _) (show Cvx _ from k.congr))
    exact fun _ _ _ => le_add_of_nonneg_of_le reach_nonneg ((T.dim_mod L _).trans_le
      ((Finset.single_le_sum (f := fun n => dim M (n • p)) (fun _ _ => dim_nonneg) (Finset.mem_range_succ_iff.2 l)).trans h.size))
  kills v m n a b x y e := by
    have pos : 0 ≤ (b - a).1 := by rwa [Submodule.coe_sub, ← e, add_sub_cancel_left]
    rw [T.reach_mod L (T.base.all.one pos), map_one, ← map_one Y.seq]
    exact (tendsto_nhds_unique (L.tendsto_reach (s := 1) fun _ => Y.all.one pos) (tendsto_const_nhds (x := reach M a b 1))).trans
      ((h.mono am (K := K) (by linarith)).kills v m n a b x y e)

theorem Rk_block {C : Type} [OpField C] {V : α → Type} {W : β → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module Cᵐᵒᵖ (V i)] [∀ j, AddCommGroup (W j)] [∀ j, Module Cᵐᵒᵖ (W j)] (γ : 𝔖)
    (u : ∀ j i, V i →ₗ[Cᵐᵒᵖ] W j) : Rk (LinearMap.pi fun j => ∑ i, siteMap γ (u j i) ∘ₗ .proj (φ := (Sited γ <| V ·)) i).range ⊥ = Rk (LinearMap.pi fun j => ∑ i, u j i ∘ₗ .proj i).range ⊥ :=
  .symm <| Free.Rk_transport (M := ∀ j, Sited γ (W j)) (N := ∀ j, W j) (MulSemiringAction.toRingEquiv 𝔖 C γ) (.refl _) (fun _ _ => rfl)
    (fun _ => exists_congr fun v => Eq.congr_left (funext fun j => (LinearMap.sum_apply (M := ∀ i, V i) (M₂ := W j) ..).trans
      (LinearMap.sum_apply .univ (fun i => siteMap γ (u j i) ∘ₗ .proj (φ := (Sited γ <| V ·)) i) v).symm)) fun _ => .rfl

def onColumns {C : Type} [OpField C] (γ : 𝔖) (n : ℕ) : (Fin n → C) ≃ₗ[Cᵐᵒᵖ] Sited γ (Fin n → C) :=
  { DistribMulAction.toAddEquiv (Fin n → C) γ with map_smul' := fun c v => funext fun j => smul_mul' γ (v j) c.unop }

section
variable (L : Flat fun _ => M) (T : Twist Y) (J : Site ↪ Site) (γ : 𝔖)

theorem wideRank_move {a : α → Deg H} {b : β → Deg H} {z : β → α → Y.flat.Fn} (m : ∀ j i, z j i ∈ Y.wideSec ↑(b j - a i)) :
    Transport.wideRank L a b (fun j i => QuaternionForms.move J (z j i)) = Transport.wideRank L a b z := by
  obtain ⟨⟨g, moved⟩, x, all⟩ := And.intro (Transport.exists_copy J (Set.countable_range z.uncurry)) (Set.countable_iff_exists_subset_range.1 (Set.countable_range z.uncurry))
  obtain ⟨_, ⟨u, rfl⟩, -, conj⟩ := Serves.out (K := Y.flat.C) g ∅ x Set.countable_empty nofun
  have mem (a : Deg H) : ∀ c, emb Y.flat.C Y.flat.Fn c ∈ Y.wideSec ↑(a - a) := (UltraPower.mk_surjective late).forall.2 fun c => fn_const Y.flat c ▸ fn_mem_wideSec (const_mem_sub c a)
  have eq (j i) : emb Y.flat.C _ u.1 * z j i = QuaternionForms.move J (z j i) * emb Y.flat.C _ u.1 := by
    obtain ⟨n, e⟩ := all ⟨(j, i), rfl⟩
    rw [moved (z j i) ⟨(j, i), rfl⟩]; simpa only [e] using! conj n
  refine le_antisymm ?_ ?_
  · convert Transport.wideRank_mul L m (fun _ => mem _ u.1) fun _ => mem _ u⁻¹.1 using 4
    rw [eq, mul_assoc, ← map_mul, u.mul_inv, map_one, mul_one]
  convert Transport.wideRank_mul L (fun j i => move_wide J (m j i)) (fun _ => mem _ u⁻¹.1) fun _ => mem _ u.1 using 4
  rw [mul_assoc, ← eq, ← mul_assoc, ← map_mul, u.inv_mul, map_one, one_mul]

def onTwist : T.base.Fn →+* Y.flat.Fn := (moveHom J).comp (Transport.ultraMap (Transport.ultraMap T.ψ T.rank) (norm_hom _))

theorem onTwist_fn (s) : onTwist T J (T.base.fn s) = QuaternionForms.move J (T.ring s) := congrArg (QuaternionForms.move J) (Transport.ultraMap_mk ..)

variable (H) in
abbrev twistMap : T.base.all.Map Y.wide H H := ⟨.id _, (onTwist T J).comp T.base.fn, fun m => Set.mem_of_eq_of_mem (onTwist_fn T J _) (move_wide J (T.ring_mem m))⟩

def twisted : T.base.Mod H := ((twistMap H T J).res L.wide).map (ModuleCat.restrictScalars.{0} (MulSemiringAction.toRingHom 𝔖 Y.flat.C γ).op)

theorem mul_twisted {s} (m : s ∈ T.base.all.sec ↑(b - a)) : (mul (twisted L T J γ) a b s).hom = siteMap γ (Free.act L a b (onTwist T J (T.base.fn s))) :=
  congrArg (fun f : L.mod.obj a ⟶ L.mod.obj b => siteMap γ f.hom) ((twistMap H T J).res_act L.wide m)

theorem isMultiple_twisted : IsMultiple 1 (T.mod L) (twisted L T J γ) := fun α β _ _ a b x => by
  choose s m e using fun j i => exists_part (F := T.base.all) (a i) (b j) (x j i)
  have eq (N : T.base.Mod H) : blockRank N a b x = Transport.mapRank fun j i => mul N (a i) (b j) (s j i) := congrArg Transport.mapRank (funext₂ fun j i => e j i N)
  rw [one_mul, eq, eq, T.mapRank_eq L m, ← wideRank_move L J fun j i => T.ring_mem (m j i), Transport.wideRank_eq L fun j i => move_wide J (T.ring_mem (m j i))]
  simp only [Transport.mapRank, mul_twisted L T J γ (m _ _), onTwist_fn]
  exact congrArg _ (Rk_block γ fun j i => Free.act L (a i) (b j) _)

theorem isPlain_twisted (h : IsPlain M) (eq : ∀ c : Y.flat.C, γ • ev c = ev (QuaternionForms.move J (QuaternionForms.move T.J c))) : IsPlain (twisted L T J γ) := by
  let ι a := (onColumns γ _).symm.toLinearMap ∘ₗ siteMap γ (Mx.img (L.limit.act a a 1)).subtype
  let π a := siteMap γ (Mx.lin (L.limit.act a a 1)).rangeRestrict ∘ₗ (onColumns γ _).toLinearMap
  have back (a) (v : Sited γ (Mx.img (L.limit.act a a 1))) : π a (ι a v) = v := Subtype.ext ((congrArg (L.limit.act a a 1).mulVec (smul_inv_smul γ v.1)).trans ((L.limit.of_module.shows a).fix v))
  have lat (a) := IsLat.of_split (ι a) (π a) (back a)
  refine ⟨lat, fun a => ⟨L.n a, ι a, Rk.eq_zero (LinearMap.ker_eq_bot.2 (Function.LeftInverse.injective (back a))).le, fun c v => ?_⟩⟩
  have m := const_mem_sub (Y := T.base) c a
  have e := Free.act_val L ((twistMap H T J).mem m) v
  conv_rhs at e => rw [RingHom.comp_apply, onTwist_fn, T.ring_const, ← Transport.hom_move, L.act_const fun _ => h.isOver a, Matrix.smul_mulVec, ← eq]
  refine (congrArg (ι a) congr($(mul_twisted L T J γ m) v)).trans ((congrArg (γ⁻¹ • ·) (e.trans (congrArg _ ((L.limit.of_module.shows a).fix v)))).trans (funext fun j => ?_))
  exact (smul_mul' ..).trans (congrArg (· * _) (inv_smul_smul ..))

theorem Conj.wide {T : Twist Y} {D f z} (h : Conj T D f z) :
    (mk₃ fun q => Transport.ground Y (QuaternionForms.move J (z q.2.2))) * QuaternionForms.move J (mk₃ (D ·.2.2)) = QuaternionForms.move J (mk₃ (D ·.2.2)) * onTwist T J (Transport.ground T.base f) := by
  replace h := congrArg (fun x => moveHom J (Y.flat.embed x)) h
  simp only [map_mul] at h
  simp only [Transport.hom_move, ← move_mk₃]
  exact h.trans (congrArg (_ * QuaternionForms.move J ·) ((Transport.ultraMap_mk ..).trans (congrArg _ (funext fun _ => Transport.ultraMap_mk ..))).symm)

end

theorem eventually_conj (T : Twist X.self) {D : ℕ → X.self.Fn} (Θ : Transport.wideUnits X.self) (eq : Θ.1.1 = mk₃ (D ·.2.2)) {E V} (mem : V ∈ X.self.nearby E) :
    ∀ᶠ f in comap X.self.embed (X.self.nearby E), ∀ z, Conj T D f z → ∀ᶠ q in tripleUltrafilter, X.self.embed (z (q : I).2.2) ∈ V := by
  obtain ⟨ε, pos, sub⟩ := (hasBasis_nearby E).mem_iff.1 mem
  have p := half_pos pos
  filter_upwards [tendsto_comap ((hasBasis_nearby E).mem_of_mem p)] with f near z h
  obtain ⟨σ, x, s, y, rank, near⟩ := nearly_ground T.base near
  have wide {E s} (m : s ∈ T.base.all.sec E) : Θ.1.1 * onTwist T (.refl _) (T.base.fn s) ∈ X.self.wideSec E := by
    simpa only [zero_add, onTwist_fn, Transport.move_id] using! mul_mem_wideSec Θ.2.1 (T.ring_mem m)
  let H : (convex P).Convex := ⟨X.first, X.isConvex_first⟩
  obtain ⟨τ, den, all⟩ := exists_dens X.isBig_first (s := ![_, _]) (D := ![_, _]) (Fin.forall_fin_two.2 ⟨wide x, wide y⟩)
  obtain ⟨⟨_, f₁, e₁⟩, _, f₂, e₂⟩ := Fin.forall_fin_two.1 all
  obtain ⟨⟨σ', eσ, mσ⟩, s', es, ms⟩ := And.intro (exists_seq_eq_mem_sec (H := H) X.isBig_first p f₁) (exists_seq_eq_mem_sec (H := H) X.isBig_first p f₂)
  replace h := h.wide (.refl _)
  simp only [Transport.move_id, ← eq, Matrix.cons_val_zero, Matrix.cons_val_one] at h e₁ e₂
  have r₁ : 1 - ε < ‖X.self.seq σ'‖ := by
    have := (rank_mul_le_right (Θ.1⁻¹).1 _).trans (rank_mul_le_left (X.self.seq σ') ↑den.unit.unit⁻¹)
    conv_lhs at this => rw [eσ, ← e₁, mul_assoc, den.unit.mul_val_inv, mul_one, Units.inv_mul_cancel_left, norm_hom]
    linarith
  have r₂ : ‖(mk₃ fun q => Transport.ground X.self (z q.2.2)) * X.self.seq σ' - X.self.seq s'‖ < ε := by
    rw [eσ, es, ← e₁, ← e₂, ← mul_assoc, ← sub_mul, ← mul_assoc, h, mul_assoc, ← mul_sub, ← map_mul, ← map_sub]
    exact ((rank_mul_le_left ..).trans ((rank_mul_le_right ..).trans ((norm_hom _ _).trans_le near))).trans_lt (half_lt_self pos)
  rw [seq_apply, seq_apply, ← map_mul, ← map_sub] at r₂
  filter_upwards [(tendsto_mk₃ (X.self.fn <| σ' ·)).eventually_const_le r₁, (tendsto_mk₃ _).eventually_le_const r₂] with q r₁ r₂
  exact sub ⟨_, X.self.sec_le (le_of_eq (by simp [H]; module)) (mσ q), _, X.self.sec_le (le_of_eq (by simp [H]; module)) (ms q), r₁, r₂⟩

variable {M : Bool → Y.Mod H}

def rowLimitOnSites (L : Flat fun _ => N) (γ : 𝔖) (a) : Limit Y.C Y.flat.C (Sited γ (L.mod.obj a)) fun _ => N.obj a :=
  ⟨MulSemiringAction.toRingHom 𝔖 _ γ⁻¹, L.lim a, fun c v => (congrArg (op · • L.lim a v) (smul_inv_smul γ (mk₃ c))).trans (L.lim_smul c v).symm⟩

theorem isWhole_rowLimitOnSites (L : Flat fun _ => N) (γ a) : (rowLimitOnSites L γ a).IsWhole := ⟨MulAction.surjective γ⁻¹, L.lim_surjective, L.lim_eq_zero.1⟩

def ultraPair (L : ∀ j, Flat fun _ => M j) (γ : 𝔖) (fin : ∀ a, elen ((total M).obj a) ≠ ∞) : Ultra (fun _ => total M) fun a => ∀ j, Sited γ ((L j).mod.obj a) where
  l a := ⟨MulSemiringAction.toRingHom 𝔖 _ γ⁻¹, .mk' (fun v j => (rowLimitOnSites (L j) γ a).vec (v · j)) fun _ _ => funext fun j => map_add (rowLimitOnSites (L j) γ a).vec _ _,
    fun c _ => funext fun j => (rowLimitOnSites (L j) γ a).smul c _⟩
  whole a := ⟨MulAction.surjective γ⁻¹, fun x => by choose v e using fun j => (L j).lim_surjective (x j); exact ⟨fun q j => v j q, funext e⟩, fun {v} z =>
    squeeze (by simpa using tendsto_finsetSum .univ fun j _ => (L j).lim_eq_zero.1 (congrFun z j)) fun q => (Rk.mono (X' := .pi .univ fun j => Y.Cᵐᵒᵖ ∙ v q j)
      ((Submodule.span_singleton_le_iff_mem ..).2 fun _ _ => Submodule.mem_span_singleton_self _) Submodule.pi_univ_bot.le).trans ((Rk.pi ..).trans (Fintype.sum_bool _)).le⟩
  finite _ := fin
  act a b s := .piMap fun j => siteMap γ (Free.act (L j) a b s)
  comp m n := LinearMap.ext fun v => funext fun j => Free.act_act (L j) m n (v j)
  tracks m k v := funext fun j => (Free.act_lim (L j) m k _).trans (congrArg _ (funext fun q => (act_total (M := M) _ (v q) j).symm))

set_option maxHeartbeats 1600000 in
theorem HomogeneouslyGeneratedBase.exists_twisted {𝓐} (U : HomogeneouslyGeneratedBase X 𝓐) (big : X.IsBig H) (am : IsAmple (Y.all.rich H) p) (z : 0 < K) (deep : ∀ j, IsDeep p (676 * (26 * K)) ω 𝒵 (M j) s) {Q Z J J' 𝓣 𝓑 ε R}
    (h : Alike p Q Z (fun e => nearIn (.range U.ι) (e • Z.1)) ((onEven J').trans J) 𝓣 𝓑 ε M R) : ∃ (Y' : X.Over) (M' : Bool → Y'.Mod H) (R' : _),
    (∀ j, IsDeep p K (slower ω s) 𝒵 (M' j) s ∧ ∀ a, dim (M' j) a = dim (M j) a) ∧ Alike p Q Z (fun e => nearIn 𝓐 (e • Z.1)) J' 𝓣 𝓑 ε M' R' ∧
    ∀ ⦃f θ θ' δ a b⦄, U.Has f 0 → Respects p R θ δ a b (QuaternionForms.move J (ev f)) → θ' < θ → Respects p R' θ' δ a b f := by
  obtain ⟨T₀, _, T, D, slight, letters, base⟩ := U.exists_twist Y
  obtain ⟨γ, perm⟩ := exists_perm (.refl _) (TestsBoundedBy.even.trans J)
  obtain ⟨Θ₀, eq₀⟩ := Transport.exists_wideUnit (slight.comp tendsto_pad₃)
  rw [Transport.tendsto_slight] at slight
  obtain ⟨Θ, eq⟩ := Transport.exists_wideUnit (a := fun q => QuaternionForms.move J (groundFn Y (D q.2.2))) ((Transport.tendsto_slight.2 ⟨(nearby_move J 0).comp ((nearby_ground Y 0).comp slight.1),
    slight.2.congr fun _ => (norm_hom (pullFn Y J) _).symm⟩).comp tendsto_pad₃)
  rw [← move_mk₃] at eq
  have L := fun j => ((deep j).nonempty_flat big).some
  have sum := IsDeep.total (fun j => (deep j).mono am (K := 26 * K) (by linarith)) am z
  let W := ultraPair L γ sum.finite
  let M' j := twisted (L j) T.toTwist J γ
  let R' a : Submodule T.base.Cᵐᵒᵖ ((total M').obj a) := ((W.l a).lim fun _ => R a).comap (W.act a a Θ.1.1)
  have unit (Θ : Transport.wideUnits Y) (a : Deg H) : Θ.1.1 ∈ Y.wideSec ↑(a - a) := by rw [sub_self]; exact Θ.2.1
  have key {f z θ θ' δ a b} (c : Conj T.toTwist (groundFn Y <| D ·) f z) (h : ∀ᶠ q in tripleUltrafilter, Respects p R θ δ a b (QuaternionForms.move J (z (q : I).2.2))) (lt : θ' < θ) :
      Respects p R' θ' δ a b f := fun e σ s r => by
    have x : σ ∈ T.base.all.sec ↑(a - (a - e)) := by rw [sub_sub_cancel]; exact r.den
    have y : s ∈ T.base.all.sec ↑(b - (a - e)) := by rw [← sub_add]; exact r.num
    have comp {a b : Deg H} {s} (m : s ∈ T.base.all.sec ↑(b - a)) : W.act a b (Θ.1.1 * onTwist T.toTwist J (T.base.fn s)) = W.act b b Θ.1.1 ∘ₗ (mul (total M') a b s).hom :=
      (W.comp ((twistMap H T.toTwist J).mem m) (unit Θ b)).symm.trans (congrArg _ (LinearMap.ext fun v => funext fun j =>
        ((act_total (M := M') _ v j).trans congr($(mul_twisted (L j) T.toTwist J γ m) (v j))).symm))
    have le := W.respects big sum.thick am h lt (Cvx.of r.convex).congr (Cvx.of r.narrow).congr (σ := Θ.1.1 * onTwist T.toTwist J (T.base.fn σ))
      (β := Θ.1.1 * onTwist T.toTwist J (T.base.fn s)) (Y.wide.mul_mem_sub ((twistMap H T.toTwist J).mem x) (unit Θ a)) (Y.wide.mul_mem_sub ((twistMap H T.toTwist J).mem y) (unit Θ b))
      (r.rank.trans (le_trans (by rw [Units.inv_mul_cancel_left, norm_hom (onTwist ..)]) (rank_mul_le_right (Θ.1⁻¹).1 _))) (by
        rw [← mul_assoc, eq, c.wide J, mul_assoc, ← mul_sub, ← map_mul, ← map_sub]; exact (rank_mul_le_right ..).trans ((norm_hom _ _).trans_le r.near))
    rw [comp x, comp y, Submodule.map_comp, Rk.map_left] at le; exact le
  refine ⟨T.base, M', R', fun j => ⟨?_, fun a => ((isMultiple_twisted ..).dim a).trans ((one_mul _).trans (T.dim_mod ..))⟩, ⟨fun t x b y j => le_trans ?_ (h.graph t x b y j),
    fun t x b y b' y' l δ pos => ?_⟩, fun f _ _ _ _ _ has h => key (letters f has) (.of_forall fun _ => h)⟩
  · simpa only [one_mul] using ((deep j).twisted am big (by positivity) (L j) T).multiple am z (isMultiple_twisted (L j) _ J γ) (by simp)
      (isPlain_twisted _ _ _ _ (deep j).plain fun c => by rw [T.even, Transport.move_trans, ← perm, Transport.move_id])
  · generalize t • Q + b • Z = a
    have tracks : (W.l a).Tracks (rowLimitOnSites (L j) γ a) (fun _ => .proj (φ := fun j => (M j).obj a) j) (.proj j) := fun _ => rfl
    have cancel (j) (Θ : Transport.wideUnits Y) (v) : Free.act (L j) a a Θ⁻¹.1.1 (Free.act (L j) a a Θ.1.1 v) = v :=
      (Free.act_act (L j) (unit Θ a) (unit Θ⁻¹ a) _).trans ((congrArg (Free.act (L j) a a · v) Θ.1.inv_mul).trans (Free.act_one ..))
    have back (Θ : Transport.wideUnits Y) (v) : W.act a a Θ⁻¹.1.1 (W.act a a Θ.1.1 v) = v := funext fun j => cancel j Θ (v j)
    refine add_le_add ?_ ?_
    · have le := (rowLimitOnSites (L j) γ a).los (.of_forall fun _ => le_refl (Rk ⊤ ((R a).map (.proj (φ := fun j => (M j).obj a) j))))
      rw [Limit.lim_top _ (isWhole_rowLimitOnSites ..).onto, tracks.map, Rk.closure_right] at le
      refine (Rk.anti_right ?_).trans ((Rk.comap_le (siteMap γ (Free.act (L j) a a Θ.1.1)) ..).trans le)
      rintro v ⟨u, m, e⟩
      exact ⟨W.act a a Θ⁻¹.1.1 u, (congrArg (· ∈ (W.l a).lim fun _ => R a) (back Θ⁻¹ u)).mpr m, (congrArg (Free.act (L j) a a _) e).trans (cancel j Θ v)⟩
    refine (Rk.map_eq (Function.LeftInverse.injective (back Θ)) ..).ge.trans ((Rk.mono (le_trans ?_ (tracks.inf_ker (W.whole a) (isWhole_rowLimitOnSites ..) fun _ => R a)) bot_le).trans
      (((W.l a).Rk_bot _).ge.trans ((W.l a).los (.of_forall fun _ => le_rfl))))
    rintro _ ⟨v, ⟨m, k⟩, rfl⟩; exact ⟨m, (congrArg (Free.act (L j) a a _) k).trans (map_zero _)⟩
  obtain ⟨θ, pos, h⟩ := h.base t x b y b' y' l δ pos
  obtain ⟨V, mem, sub⟩ := mem_comap.1 (eventually_inf_principal.1 h)
  refine ⟨_, half_pos pos, eventually_inf_principal.2 ((eventually_conj T₀ Θ₀ eq₀ mem).mono fun f near m => ?_)⟩
  obtain ⟨z, c₀, c⟩ := base J' f m
  exact key c ((near _ c₀).mono fun _ k => by rw [Transport.move_trans]; exact sub k ⟨_, rfl⟩) (half_lt_self pos)

theorem HomogeneouslyGeneratedBase.exists_alike {𝓐} (U : HomogeneouslyGeneratedBase X 𝓐) (big : X.IsBig H) (am : IsAmple (Y.all.rich H) p) (z : 0 < K) (deep : ∀ j, IsDeep p (676 * (26 * K)) ω 𝒵 (M j) s) {Q Z 𝓣 𝓑 ε R}
    {J L J' L' : Site ↪ Site} (old : Disjoint (Set.range J) (.range L)) (new : Disjoint (Set.range J') (.range L')) (h : Alike p Q Z (fun e => nearIn (.range U.ι) (e • Z.1)) J 𝓣 𝓑 ε M R) :
    ∃ (Y' : X.Over) (M' : Bool → Y'.Mod H) (R' : _),
    (∀ j, IsDeep p K (slower ω s) 𝒵 (M' j) s ∧ ∀ a, dim (M' j) a = dim (M j) a) ∧ Alike p Q Z (fun e => nearIn 𝓐 (e • Z.1)) J' 𝓣 𝓑 ε M' R' ∧
    ∀ ⦃f θ θ' δ a b⦄, U.Has f 0 → Respects p R θ δ a b (QuaternionForms.move L f) → θ' < θ → Respects p R' θ' δ a b (QuaternionForms.move L' f) := by
  let A : Site ↪ Site := ⟨_, (onEven J').injective.extend_of_disjoint TestsBoundedBy.even.injective TestsBoundedBy.odd.injective disjoint_halves⟩
  let B : Site ↪ Site := ⟨_, (L'.trans TestsBoundedBy.even).injective.extend_of_disjoint L.injective (A.trans J).injective (old.symm.mono_right (Set.range_comp_subset_range A J))⟩
  have base : (onEven J').trans B = TestsBoundedBy.even.trans J := Function.Embedding.ext fun s => (Function.extend_apply' _ _ _ fun ⟨t, e⟩ => by
    obtain ⟨s, rfl⟩ | no := em (∃ t, TestsBoundedBy.even t = s)
    exacts [new.ne_of_mem ⟨s, rfl⟩ ⟨t, rfl⟩ (TestsBoundedBy.even.injective (e.trans (onEven_even J' s)).symm), no ⟨_, e.trans (Function.extend_apply' _ _ _ no)⟩]).trans
      (congrArg J ((onEven J').injective.extend_apply ..))
  have letters : (L'.trans TestsBoundedBy.even).trans B = L := Function.Embedding.ext ((L'.trans TestsBoundedBy.even).injective.extend_apply _ _)
  obtain ⟨Y', M', R', a, b, c⟩ := U.exists_twisted (J := B) (J' := J') big am z deep ⟨h.graph, fun t x b y b' y' l δ pos => (h.base t x b y b' y' l δ pos).imp fun _ => .imp_right fun h => by
    simpa only [base, Transport.move_trans] using (nearIn_move _ TestsBoundedBy.even (Set.forall_mem_range.2 fun f => ⟨_, Transport.hom_move U.ι _ f⟩)).eventually h⟩
  exact ⟨Y', M', R', a, b, fun f _ _ _ _ _ has k => c (U.copy L' has) (by rwa [← letters, ← Transport.move_trans, ← Transport.move_trans] at k)⟩

end FormsAsCovers.Summit.Robustness.Covers
