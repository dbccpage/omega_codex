import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.LineProduct.ConstantShift
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.DirectImage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.EvenSites
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.SmallImage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.NarrowDenominator

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Link

open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology RamanujanBound Set Tests.Filtration
open Summit.Model Summit.Model.Over

noncomputable section

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} (M : Y.Mod H)

section

variable {a b c : Deg H} {f g : Y.Fn} {s : Y.Ring}

def tame (a : Deg H) : Submodule Y.Cᵐᵒᵖ (M.obj a) := ⨅ (b) (s ∈ Y.all.sec ↑(b - a)) (_ : Y.fn s = 0), (Over.mul M a b s).hom.ker

def apply (a b : Deg H) (f : Y.Fn) : M.obj a →ₗ[Y.Cᵐᵒᵖ] M.obj b := (Over.mul M a b (Classical.epsilon fun s => s ∈ Y.all.sec ↑(b - a) ∧ Y.fn s = f)).hom

variable {M} {v : M.obj a}

theorem mem_tame : v ∈ tame M a ↔ ∀ b, ∀ s ∈ Y.all.sec ↑(b - a), Y.fn s = 0 → Over.mul M a b s v = 0 := by simp only [tame, Submodule.mem_iInf, LinearMap.mem_ker]

theorem apply_fn (m : s ∈ Y.all.sec ↑(b - a)) (t : v ∈ tame M a) : apply M a b (Y.fn s) v = Over.mul M a b s v := by
  obtain ⟨k, e⟩ := Classical.epsilon_spec (p := fun t => t ∈ Y.all.sec ↑(b - a) ∧ Y.fn t = Y.fn s) ⟨s, m, rfl⟩
  have := LinearMap.congr_fun (mul_add_hom (M := M) (sub_mem k m) m) v
  rwa [sub_add_cancel, LinearMap.add_apply, mem_tame.1 t b _ (sub_mem k m) (by rw [map_sub, e, sub_self]), zero_add] at this

theorem apply_mem : f ∈ Y.secs ↑(b - a) → v ∈ tame M a → apply M a b f v ∈ tame M b := by
  rintro ⟨s, m, rfl⟩ t
  exact mem_of_eq_of_mem (apply_fn m t) (mem_tame.2 fun c u k z => (mul_mul m k v).trans (mem_tame.1 t c _ (Y.all.mul_mem_sub m k) (by rw [map_mul, z, zero_mul])))

theorem apply_apply (p : f ∈ Y.secs ↑(b - a)) (q : g ∈ Y.secs ↑(c - b)) (t : v ∈ tame M a) : apply M b c g (apply M a b f v) = apply M a c (g * f) v := by
  have := apply_mem p t
  obtain ⟨⟨s, m, rfl⟩, u, k, rfl⟩ := p, q
  change apply M b c (Y.fn u) (apply M a b (Y.fn s) v) = apply M a c (Y.fn u * Y.fn s) v
  rw [apply_fn k (by exact this), apply_fn m t, ← map_mul, apply_fn (Y.all.mul_mem_sub m k) t, mul_mul m k]

theorem apply_add : f ∈ Y.secs ↑(b - a) → g ∈ Y.secs ↑(b - a) → v ∈ tame M a → apply M a b (f + g) v = apply M a b f v + apply M a b g v := by
  rintro ⟨s, m, rfl⟩ ⟨u, k, rfl⟩ t
  change apply M a b (Y.fn s + Y.fn u) v = apply M a b (Y.fn s) v + apply M a b (Y.fn u) v
  rw [apply_fn k t, apply_fn m t, ← map_add, apply_fn (add_mem m k) t]; exact LinearMap.congr_fun (mul_add_hom m k) v

theorem apply_one (t : v ∈ tame M a) : apply M a a 1 v = v := by
  rw [← map_one Y.fn, apply_fn (Y.all.one_mem_sub a) t, Over.mul, sub_self, of_one, M.act_one]; rfl

theorem tame_eq_top (big : X.IsBig H) (space : ∀ b, IsLat Y.C (M.obj b))
    (h : ∀ ε > 0, ∃ δ > 0, ∃ θ > (0 : ℝ), ∀ s ∈ Y.all.sec (θ • H.1), 1 - δ ≤ ‖Y.fn s‖ → Over.loss M (a - θ • (convex P).polar H) a s ≤ ε) : tame M a = ⊤ := by
  refine eq_top_iff.2 fun v _ => mem_tame.2 fun b s m z => ?_
  suffices Rk (Over.mul M a b s).hom.range ⊥ = 0 from QuaternionForms.saturated_bot this ⟨v, rfl⟩
  refine nonpos_iff_eq_zero.1 (ENNReal.le_of_forall_pos_le_add fun ε p _ => ?_)
  obtain ⟨δ, x, θ, y, h⟩ := h ε p
  obtain ⟨τ, k, l, e⟩ : ∃ τ ∈ Y.all.sec (θ • H.1), 1 - δ ≤ ‖Y.fn τ‖ ∧ s * τ = 0 := by
    obtain ⟨U, c, m⟩ : ∃ U, IsConvex U ∧ s ∈ Y.all.sec U := by
      obtain rfl | ⟨U, Q, q, -, m⟩ := m; exacts [⟨_, H.2, zero_mem _⟩, ⟨U, q.1, (Tests.Tower.mem_sec q).2 m⟩]
    obtain ⟨η, p, h⟩ := exists_annihilator (Y := Y) c (big.smul y).1 (big.smul y).3 x
    exact h s m (by simpa [z] using p.le)
  have : Rk (Over.mul M a b s).hom.range ⊥ ≤ Rk ⊤ (Over.mul M (a - θ • (convex P).polar H) a τ).hom.range := by
    grw [← Submodule.map_top, ← Rk.map_le (Over.mul M a b s).hom]
    exact Rk.anti_right (Submodule.map_le_iff_le_comap.2 (range_le_ker (by rwa [sub_sub_cancel]) m e))
  grw [this, zero_add, ← ENNReal.toReal_le_toReal (Rk_ne_top (space a).fg_top _) (by simp)]
  exact (le_add_of_nonneg_left ENNReal.toReal_nonneg).trans (h τ k l)

end

variable (Y H) in
structure PolarisedCircleProduct (H' : (convex (P × ℝ)).Convex) extends ShiftRepresentation Y where
  L : ℕ+
  polar : (H'.1 ⟨·, 0⟩) = H.1

namespace PolarisedCircleProduct

variable {H' : (convex (P × ℝ)).Convex} (T : PolarisedCircleProduct Y H H') {a b c : Deg H'} {s : Y.line.Ring} {r : ℝ}

def mid : Deg H' →ₗ[ℝ] Deg H :=
  IsPull.deg (pull := fun u p => u (p, 0)) ⟨fun _ => .inl ⟨_, fun _ => rfl⟩, Line.isConvex_middle⟩ (mem_of_eq_of_mem T.polar ((convex P).polar H).2)

@[simp] theorem coe_mid (a) : (T.mid a).1 = (a.1 ⟨·, 0⟩) := rfl

@[simp] theorem mid_polar : T.mid ((convex _).polar H') = (convex P).polar H := Subtype.ext T.polar

theorem mem (m : s ∈ Y.line.all.sec ↑(b - a)) : T.fn (Y.line.fn s) ∈ Y.secs ↑(T.mid b - T.mid a) := T.fn_mem m

def share (a : Deg H') (_ : ℕ) : UltraPower Y.K late := UltraPower.diag late (od (T.cut (arc T.L (slopes a))))

theorem fn_share : Y.fn (Y.const (T.share a)) = Y.embed (T.proj T.L (slopes a)) :=
  congrArg (UltraPower.mk late) (funext fun _ => (emb_mk _).trans (congrArg _ (funext fun _ => map_oddEmbedding ..)))

theorem proj_mem (a : Deg H') (b : Deg H) : Y.embed (T.proj T.L (slopes a)) ∈ Y.secs ↑(b - b) := ⟨_, const_mem_sub _ b, T.fn_share⟩

abbrev clip (a : Deg H') := apply M (T.mid a) (T.mid a) (Y.embed (T.proj T.L (slopes a)))

def row (a : Deg H') : Submodule Y.Cᵐᵒᵖ (M.obj (T.mid a)) := tame M _ ⊓ (T.clip M a).eqLocus .id

variable {M} in
theorem apply_row (m : s ∈ Y.line.all.sec ↑(b - a)) : ∀ v ∈ T.row M a, apply M _ _ (T.fn (Y.line.fn s)) v ∈ T.row M b := fun v ⟨t, (e : T.clip M a v = v)⟩ =>
  ⟨apply_mem (T.mem m) t, show T.clip M b _ = apply M _ _ _ v by
    have k := Over.mul_mem_sections_add (T.mem m) (T.proj_mem a (T.mid a))
    rw [sub_self, ZeroMemClass.coe_zero, add_zero] at k
    rw [← e, apply_apply (T.proj_mem ..) (T.mem m) t, apply_apply k (T.proj_mem ..) t, ← mul_assoc, ← T.fn_moves T.L m (hasSlopes _), map_sub, add_sub_cancel]⟩

abbrev long : Y.line.Mod H' := .mk' (fun a => ModuleCat.of Y.Cᵐᵒᵖ (T.row M a)) (fun _ _ _ m => ModuleCat.ofHom (LinearMap.restrict _ (T.apply_row (value_mem m))))
  (fun a b x y p q => ModuleCat.hom_ext <| LinearMap.ext fun v => Subtype.ext <| .trans (congrArg (apply M _ _ · v.1) (by simp only [map_add]))
    (apply_add (T.mem (value_mem p)) (T.mem (value_mem q)) v.2.1))
  (fun a _ => ModuleCat.hom_ext <| LinearMap.ext fun v => Subtype.ext <| .trans (congrArg (apply M _ _ · v.1) (by simp only [map_one])) (apply_one v.2.1))
  fun a b c x y p q _ => ModuleCat.hom_ext <| LinearMap.ext fun v => Subtype.ext <| .trans (congrArg (apply M _ _ · v.1) (by simp only [map_mul]))
    (apply_apply (T.mem (value_mem p)) (T.mem (value_mem q)) v.2.1).symm

def incl (a : Deg H') : (T.long M).obj a →ₗ[Y.Cᵐᵒᵖ] M.obj (T.mid a) := (T.row M a).subtype

variable {M}

theorem incl_injective : Function.Injective (T.incl M a) := Subtype.val_injective

theorem incl_mul (m : s ∈ Y.line.all.sec ↑(b - a)) {t} (k : t ∈ Y.all.sec ↑(T.mid b - T.mid a)) (e : Y.fn t = T.fn (Y.line.fn s)) (v) :
    T.incl M b (Over.mul (T.long M) a b s v) = Over.mul M _ _ t (T.incl M a v) := by
  rw [← apply_fn k (by exact v.2.1), e, Over.mul, GrMod.mk'_act (of_mem ..)]
  exact congrArg (fun s => apply M _ _ (T.fn (Y.line.fn s)) v.1) (value_of m)

theorem range_incl (t : tame M (T.mid a) = ⊤) : (T.incl M a).range = (Over.mul M (T.mid a) (T.mid a) (Y.const (T.share a))).hom.range := by
  have e v : T.clip M a v = Over.mul M _ _ (Y.const (T.share a)) v := by rw [← apply_fn (const_mem_sub ..) (t.ge trivial), fn_share]
  refine (Submodule.range_subtype _).trans (le_antisymm (fun v m => ⟨v, (e v).symm.trans m.2⟩) ?_)
  rintro _ ⟨v, rfl⟩
  refine ⟨t.ge trivial, show T.clip M a _ = _ from ?_⟩
  rw [LinearMap.id_apply, ← e, apply_apply (T.proj_mem ..) (T.proj_mem ..) (t.ge trivial), ← map_mul, T.proj_mul _ le_rfl]

theorem dim_long (o : IsOver M (T.mid a)) (t : tame M (T.mid a) = ⊤) : dim (T.long M) a = width T.L (slopes a) * dim M (T.mid a) := by
  rw [← T.norm_proj, ← norm_map Y.embed, ← fn_share, Over.fn_const, norm_map, ← o.reach_const, Model.reach, ← T.range_incl t, ← Submodule.map_top, ← Submodule.map_bot (T.incl M a),
    Rk.map_eq T.incl_injective]
  rfl

theorem finite_long (f : elen (M.obj (T.mid a)) ≠ ⊤) : elen ((T.long M).obj a) ≠ ⊤ :=
  ne_top_of_le_ne_top f ((Rk.map_eq (X := ⊤) (Y := ⊥) T.incl_injective).symm.trans_le (by rw [Submodule.map_bot]; exact Rk.mono_left le_top))

theorem ker_le (f : elen (M.obj (T.mid a)) ≠ ⊤) (m : s ∈ Y.line.all.sec ↑(b - a)) {t} (k : t ∈ Y.all.sec ↑(T.mid b - T.mid a)) (e : Y.fn t = T.fn (Y.line.fn s)) :
    dim (T.long M) a - reach (T.long M) a b s ≤ dim M (T.mid a) - reach M (T.mid a) (T.mid b) t := by
  rw [← ker_eq f, ← ker_eq (T.finite_long f), ← Rk.map_eq (T.incl_injective (M := M)), Submodule.map_bot]
  exact ENNReal.toReal_mono (Rk_row_ne_top f _ _) (Rk.mono_left (Submodule.map_le_iff_le_comap.2 fun v (z : _ = _) => (T.incl_mul m k e v).symm.trans (congrArg _ z)))

theorem kernels_long (f : elen (M.obj (T.mid a)) ≠ ⊤) (c : IsConvex b.1) (h : Kernels M (T.mid a) (T.mid b) r) : Kernels (T.long M) a b r := fun s m u => by
  obtain ⟨t, k, e : Y.fn t = _⟩ := T.fn_mem m
  obtain ⟨z, x, c, l, y⟩ := exists_completion (Line.isConvex_middle c) k
  rw [e, T.norm_fn, isUnit_iff_rank.1 (u.map Y.line.fn), sub_self, norm_le_zero_iff] at l
  have n : t + z * Y.const c ∈ Y.all.sec (T.mid b) := add_mem k (by simpa using Y.all.mul x (Y.const_mem_sec c))
  have := T.ker_le f (mem_step m a) (t := t + z * Y.const c) (by rwa [map_add, add_sub_cancel_left]) (by rw [map_add, map_mul, Over.fn_const, l, e]; simp)
  rw [map_add] at this; linarith [h _ n y]

theorem tame_of_thick (big : X.IsBig H) (plain : IsPlain M) {I : Type} {l : Filter I} [l.NeBot] (h : AreUniformlyThick l fun _ => M) (a) : tame M a = ⊤ :=
  tame_eq_top big plain.space fun ε p => let ⟨δ, z, k⟩ := h a ε p; ⟨δ, z, δ, z, eventually_const.1 k δ ⟨z, le_rfl⟩⟩

theorem loss_long (o : IsOver M (T.mid a) ∧ IsOver M (T.mid b)) (x : tame M (T.mid a) = ⊤ ∧ tame M (T.mid b) = ⊤) (m : s ∈ Y.line.all.sec ↑(b - a)) {t}
    (k : t ∈ Y.all.sec ↑(T.mid b - T.mid a)) (e : Y.fn t = T.fn (Y.line.fn s)) :
    Over.loss (T.long M) a b s ≤ 2 * Over.loss M (T.mid a) (T.mid b) t + |(slopes (b - a)).1 + (slopes (b - a)).2| / T.L * dim M (T.mid b) := by
  have := T.ker_le o.1.finite m k e
  have w := mul_le_mul_of_nonneg_right (width_le (L := T.L) (v := slopes b) (w := slopes a)) (dim_nonneg (M := M) (a := T.mid b))
  rw [loss_eq (T.finite_long o.1.finite) (T.finite_long o.2.finite), loss_eq o.1.finite o.2.finite, T.dim_long o.2 x.2, map_sub, Prod.fst_sub, Prod.snd_sub, sub_add_sub_comm]
  rw [T.dim_long o.1 x.1] at this ⊢
  have p := reach_le_left (b := T.mid b) (s := t) o.1.finite
  have q := reach_le_right (a := T.mid a) (s := t) o.2.finite
  obtain ⟨u, v⟩ := width_mem (L := T.L) (w := slopes a)
  nlinarith

theorem thick_long (big : X.IsBig H) (plain : IsPlain M) {I : Type} {l : Filter I} [l.NeBot] (h : AreUniformlyThick l fun _ => M) : AreUniformlyThick l fun _ => T.long M := fun a ε p => by
  obtain ⟨δ, z, k⟩ := h (T.mid a) (ε / 4) (by positivity)
  obtain ⟨η, y, lt⟩ := exists_pos_mul_lt (half_pos p) (|(slopes ((convex _).polar H')).1 + (slopes ((convex _).polar H')).2| / T.L * dim M (T.mid a))
  refine ⟨min δ η, lt_min z y, k.mono fun _ k θ ⟨pos, le⟩ s m big' => ?_⟩
  obtain ⟨t, n, e : Y.fn t = _⟩ := T.fn_mem m
  have tame := tame_of_thick big plain h
  have := dim_nonneg (M := M) (a := T.mid a)
  grw [T.loss_long ⟨plain.2 _, plain.2 _⟩ ⟨tame _, tame _⟩ (by rwa [sub_sub_cancel]) (by rwa [← map_sub, sub_sub_cancel]) e, sub_sub_cancel, map_sub, map_smul, mid_polar,
    k θ ⟨pos, le.trans inf_le_left⟩ t (T.polar ▸ n) (by rw [e, T.norm_fn]; linarith [min_le_left δ η]), map_smul, Prod.smul_fst, Prod.smul_snd, ← smul_add, smul_eq_mul, abs_mul,
    abs_of_pos pos, le, min_le_right]
  linear_combination lt

theorem kills_long {D : P × ℝ → ℝ} (p : 0 ≤ D) (h : Kills M (D ⟨·, 0⟩)) : Kills (T.long M) D := fun a b l => ModuleCat.hom_ext <| LinearMap.ext fun v => T.incl_injective <| by
  have z : 0 ≤ (b - a).1 := sub_nonneg.2 ((le_add_of_nonneg_right p).trans l)
  rw [T.incl_mul (Y.line.all.one z) (Y.all.one fun _ => z _) (by simp only [map_one]), h _ _ fun _ => l _]; rfl

end PolarisedCircleProduct

end

end FormsAsCovers.Summit.Robustness.Link
