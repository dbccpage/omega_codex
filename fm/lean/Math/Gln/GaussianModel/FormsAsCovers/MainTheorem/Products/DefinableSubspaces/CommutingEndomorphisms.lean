import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.DefinableSubspaces.CorrespondenceSequence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.DefinableSubspaces.Defs

noncomputable section

namespace FormsAsCovers.Summit.Products.Bridges

open CategoryTheory QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Products.Lat Products.Lat.Stage
open Summit.Model (dim)
open Summit.Model.Over (Kernels)
open Roofs (Cv)

variable {P ι κ : Type} [Divisors P] {d n₀ R : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {s : ℚ≥0} {η B : ℝ} {E D : Stage F}

def IsInner {Y Y' : X.Over} {M : Y.Mod H} {M' : Y'.Mod H} {w} (c : Rough.Copy w M M') (f : M' ⟶ M') : Prop :=
  ∀ ⦃a b t u'⦄ (u : Shifted M t), a + t = b → c.Takes a b (u.app a b) u' → ∀ v, f.app b (u' v) = u' (f.app a v)

structure IsLight {Y Y' : X.Over} (M : Y.Mod H) (M' : Y'.Mod H) (w B : ℝ) : Prop where
  size {a : Deg H} : Cv a → dim M' a ≤ w * (dim M a + B * X.vol a)
  kernels {b v : Deg H} {r δ : ℝ} : Cv b → Cv v → 0 < δ → Kernels M b (v + δ • (convex P).polar H) r → Kernels M' b v (w * r)

namespace Site

variable {Y : X.Over} {M : Y.Sheaf H} {a : κ → Deg H} {S : Site n₀ M.M a}

theorem isInner {f : Bool → ∀ b, S.E.M.obj b →ₗ[S.Y'.Cᵐᵒᵖ] S.E.M.obj b}
    (h) (k : ∀ {t} (g : M.M ⟶ M.M.twist t) c b v, f c (b + t) ((S.C.hom g).app b v) = (S.C.hom g).app b (f c b v)) : IsInner S.copy (S.both f h) := by
  rintro a _ t u' u rfl ⟨p, q, left, right⟩ v
  have one := congr($left ((S.both f h).app a v)).trans (congrArg u' (S.corner_apply p _))
  have two := congr($right v).trans (S.corner_apply q _)
  refine (congrArg ((S.both f h).app _) two).symm.trans (.trans ?_ one)
  refine Prod.ext (funext fun c => ?_) rfl
  have := k u.toHom c a (v.1 c)
  rwa [S.C.app _ p] at this

theorem isLight {ρ} (like : S.E.IsLike M) (free : S.F.IsFree ρ) (l : ρ ≤ 2 * B) : IsLight M.M S.mod 2 B := by
  refine ⟨fun {a} c => ?_, fun {b v _ _} p q z k => (S.kernels (t := 0) (like.kernels p q z k) fun s m u => ?_).mono (add_zero _).le⟩
  · rw [S.dim_mod, show dim S.E.M a = dim M.M a from like.size c, show dim S.F.M a = _ from free.size c]
    nlinarith [Model.dim_nonneg.trans_eq (vol_eq (X := X) c).symm]
  · rw [← sub_le_iff_le_add', ← Model.ker_eq (S.F.finite b), LinearMap.ker_eq_bot.2 (free.injective ((add_sub_cancel_left b v).symm ▸ m) u)]
    exact (relLength_eq_zero_of_le le_rfl).le

theorem isSheaf {M : Y.Mod H} (S : Site n₀ M a) : Rough.IsSheaf S.mod := ⟨S.isPlain, S.isRegular, fun ε p =>
  have k (M : S.Y'.Sheaf H) := M.eventually_kernels (a := Tests.Space.polar H) (v := Tests.Space.polar H) (ε := ε / 3) H.2 H.2 (by positivity)
  (eventually_mem_nhdsWithin.and (((k _).and (k _)).mono fun _ k => (S.kernels k.1 k.2).mono (by linarith))).exists⟩

end Site

theorem isTame (full : F.IsFull) {Y : ι → X.Over} {M : ∀ n, (Y n).Mod H} {w : ι → ℝ} (pos : ∀ n, 0 < w n) (S : ∀ n, Rough.IsSheaf (M n))
    (h : ∀ᶠ n in F.𝒰, IsLight (E.M n) (M n) (w n) (B * E.unit n / X.vol (F.deg 1 n))) : F.IsTame (fun n => w n * E.unit n) M := by
  obtain ⟨C, size⟩ := E.isTame.bounded
  obtain ⟨m, κ, p, tame⟩ := E.isTame.tame
  refine ⟨(S · |>.plain), (S · |>.regular), (S · |>.thick), ⟨C + B, (h.and size).mono fun n h => (h.1.size (cv_frame_deg F 1 n)).trans ?_⟩,
    ⟨(|m| + |C|) * 2 ^ κ, κ, p, ?_⟩, tendsto_order.2 ⟨fun _ l => .of_forall fun n => l.trans_le (div_nonneg Model.dim_nonneg (mul_pos (pos n) (E.pos n)).le), fun ε p => ?_⟩⟩
  · rw [div_mul_cancel₀ _ (vol_pos F n).ne']; nlinarith [h.2, pos n]
  · filter_upwards [h, size, tame] with n h size tame θ ⟨z, _⟩
    obtain ⟨δ, q, c⟩ := (isAmpleDegree_deg F (g := 1) (fun _ => one_pos) n).mono z .zero (add_zero _)
    have := E.pos n
    refine (h.kernels (r := (|m| + |C|) * (2 * θ) ^ κ * E.unit n) (cv_frame_deg ..) ((cv_frame_deg F 1 n).smul θ) q ?_).mono (le_of_eq (by rw [Real.mul_rpow two_pos.le z.le]; ring))
    obtain l | l := le_total (2 * θ) 1
    · exact ((tame _ ⟨by positivity, l⟩).anti (Rk_finite ⊤ ⊥) c.is).mono (by gcongr; linarith [le_abs_self m, abs_nonneg C])
    · exact fun _ _ _ => le_add_of_nonneg_of_le Model.reach_nonneg (size.trans (by grw [← Real.one_le_rpow l p.le]; gcongr; linarith [le_abs_self C, abs_nonneg m]))
  · obtain ⟨δ, q, l⟩ := exists_pos_mul_lt p |B|
    filter_upwards [h, E.isTame.linear.eventually_lt_const (sub_pos.2 l), full.slow δ q] with n h one two
    have unit := E.pos n
    have vol := vol_pos F n
    have := pos n
    rw [div_lt_iff₀ (by positivity)] at one ⊢
    rw [mul_left_comm]
    refine (h.size (cv_frame_deg ..)).trans_lt (mul_lt_mul_of_pos_left ((add_le_add_right (mul_le_mul (b := |B| * E.unit n / X.vol (F.deg 1 n)) (by gcongr; exact le_abs_self B)
      two (vol_nonneg ..) (by positivity)) _).trans_lt ?_) this)
    rw [mul_comm δ, ← mul_assoc, div_mul_cancel₀ _ vol.ne']; linarith

structure TwoSummandSplitting (c : Lat.Copy E D) (R : ℕ) where
  port (b : Bool) (n : ι) : D.M n ⟶ D.M n
  const (l : ℕ) (n : ι) : D.M n ⟶ D.M n
  inner_summand (b : Bool) (n : ι) : IsInner (c.level n) (port b n)
  inner_const (l : ℕ) : ∀ᶠ n in F.𝒰, IsInner (c.level n) (const l n)
  idem (b : Bool) (n : ι) (a : Deg H) (v) : (port b n).app a ((port b n).app a v) = (port b n).app a v
  add {n : ι} {a : Deg H} : IsConvex a.1 → ∀ v, (port true n).app a v + (port false n).app a v = c.lim n a a .id v
  separate : ∀ᶠ n in F.𝒰, ∃ (z : ℕ → ℤ) (m : ℤ), m ≠ 0 ∧ ∀ a v, ∑ l ∈ .range (R + 1), z l • (const l n).app a v = m • (port false n).app a v
  thin : c.IsThin

structure TwoSummandSplitting.IsGraph {c : Lat.Copy E D} (p : TwoSummandSplitting c R) (w : ℚ≥0) (G : D.Sub) (n : ι) (r : Deg H) (δ : ℝ) : Prop where
  fills (b) : xs ((p.port b n).app r).hom.range (((G n).1 r).map ((p.port b n).app r).hom) ≤ δ
  graph (b) : xs ((G n).1 r ⊓ ((p.port b n).app r).hom.ker) ⊥ ≤ δ
  sum : letI e := F.deg (Dir.fast.by ((R + 1 : ℕ) * (2 * w))) n
    ∃ U : Submodule (D.Y n).Cᵐᵒᵖ ((D.M n).obj (r + e)), xs U ⊥ ≤ xs ((G n).1 r) ⊥ + δ ∧ ∀ l : Fin (R + 1), ∀ v ∈ (G n).1 r,
      (times e (Lat.unit _ ((R + l.1) • (w : ℚ) • F.fast.vertex n 1))).app r (r + e) ((p.const l n).app r v) ∈ U

structure NearlyCommutingRoof (c : Lat.Copy E D) (R : ℕ) (w : ℚ≥0) (V : Finset (Node F s)) (T : Finset Point) (Δ : Finset (EndomorphismTwistData E s)) (δ : ℝ) extends TwoSummandSplitting c R where
  G : V → D.Sub
  image (x : V) : ∃ (β e : Point) (u : D.Endo e), β.Pos ∧ e .slow = 0 ∧ β + e = x.1.g ∧ u.push ⊤ = G x ∧ β .fast = w
  inside {x : V} {n : ι} {a : Deg H} {v} : IsConvex a.1 → v ∈ (G x n).1 a → c.lim n a a .id v = v ∧ (const 0 n).app a v = v
  graph : ∀ᶠ n in F.𝒰, ∀ x : V, ∀ t ∈ T, ∀ r, x.1.a n + F.deg t n = r → toTwoSummandSplitting.IsGraph w (G x) n r (δ * D.unit n)
  leak : ∀ᶠ n in F.𝒰, ∀ r ∈ Δ, ∀ p q, xs (((c.hom (r.u n)).map (G ⟨r.src, p⟩ n)).1 (r.tgt.a n)) ((G ⟨r.tgt, q⟩ n).1 _) ≤ δ * D.unit n

set_option maxHeartbeats 1000000 in
theorem exists_roofed (roofs : HasRoofs X F.n₀) (full : F.IsFull) (E : Stage F) (s0 : 0 < s) (V : Finset (Node F s)) {T : Finset Point} {Δ : Finset (EndomorphismTwistData E s)}
    (flat : ∀ t ∈ T, ∀ i, i ≠ .one → i ≠ .two → t i = 0) (mem : ∀ r ∈ Δ, r.src ∈ V ∧ r.tgt ∈ V ∧ r.t ∈ T) (pos : 0 < η) :
    ∃ R, ∀ᶠ w in 𝓝 0, 0 < w → ∃ (D : Stage F) (c : Lat.Copy E D), Nonempty (NearlyCommutingRoof c R w V T Δ η) := by
  refine (exists_sites roofs full E s0 V flat mem (mul_pos pos two_pos)).imp fun R h => h.mono fun w h w0 => ?_
  obtain ⟨β, e, C, ⟨e0, slow, fast, le⟩, lim, h⟩ := h w0
  obtain ⟨f, top, h⟩ := F.exists_diagonal h
  have _ n (a : V → Deg H) : Nonempty (Site F.n₀ (E.M n) a) := inferInstanceAs (Nonempty (Site F.n₀ (sheaf E n).M a))
  obtain ⟨S, h⟩ := Filter.skolem.1 h
  simp only [mul_assoc η] at h
  obtain ⟨good, obeys⟩ := eventually_and.1 h
  have light : ∀ᶠ n in F.𝒰, IsLight (E.M n) (S n).mod 2 (C / 2 * E.unit n / X.vol (F.deg 1 n)) :=
    good.mono fun n h => let ⟨_, l, free⟩ := h.free; Site.isLight (M := sheaf E n) h.like free (l.trans_eq (by ring))
  let D : Stage F := ⟨_, _, _, fun n => mul_pos two_pos (E.pos n), isTame full (fun _ => two_pos) (S · |>.isSheaf) light⟩
  let c : Lat.Copy E D := .ofLevels (S · |>.copy) (fun n => (mul_div_cancel_right₀ 2 (E.pos n).ne').symm) (S · |>.keeps)
  have inner {n f} (h : IsInner (S n).copy f) : IsInner (c.level n) f := fun _ _ _ _ u e t => h u e ⟨t.1, t.2, t.3, t.4⟩
  refine ⟨D, c, ⟨fun b n => (S n).port b, fun l n => (S n).const l, fun b n => inner (Site.isInner (M := sheaf E n) _ fun g b' a v => ?_),
    fun l => good.mono fun n h => inner (Site.isInner (M := sheaf E n) _ fun g b a v =>
      congr($(Module.End.commute_pow_left_of_commute (f := (((S n).C.hom g).app a).hom) congr($(h.comm g b a).hom).symm l) v)),
    fun b n a v => Prod.ext (funext fun b' => by cases b <;> cases b' <;> rfl) rfl,
    fun {n a} p v => .trans (Prod.ext (funext (Bool.rec (zero_add (v.1 false)) (add_zero (v.1 true)))) (add_zero 0)) ((S n).corner_apply p v).symm,
    good.mono fun n h => ?_, light.mono fun n h _ _ _ _ p q z k => (h.kernels p q z k).mono (mul_left_comm ..).le⟩,
    fun x n => (S n).roof x, fun x => ?_, fun {_ n _ _} p ⟨_, _, e⟩ => by subst e; exact ⟨(S n).corner_apply p _, rfl⟩,
    obeys.mono fun n h x t m r e => ?_, obeys.mono fun _ h => h.leak⟩
  · split; exacts [rfl, (map_zero (((S n).C.hom g).app a).hom).symm]
  · obtain ⟨z, m, p, k⟩ := h.separate
    refine ⟨z, m, p, fun a (v : (S n).mod.obj a) => Prod.ext (Prod.fst_sum.trans (funext fun b => (Finset.sum_apply ..).trans ?_))
      (Prod.snd_sum.trans ((Finset.sum_eq_zero fun l _ => smul_zero (z l)).trans (smul_zero m).symm))⟩
    refine ((LinearMap.sum_apply ..).symm.trans congr($(k b a) (v.1 b))).trans ?_
    cases b; exacts [rfl, (zero_zsmul _).trans (smul_zero m).symm]
  · obtain ⟨g, eq⟩ := exists_add_of_le (le _ x.2)
    exact ⟨e, g, ⟨fun n => x.1.a n - F.deg (β (f n)) n, (x.1.near.add (near_of_tendsto (x := β ∘ f) fun i => (lim i).comp top).neg).congr
      fun n => by simp [eq, F.deg_add]; abel, fun n => (S n).gen x⟩, e0, by simpa [eq, slow] using x.1.slow, eq.symm, rfl, fast⟩
  · have k := h.graph x t m r e
    exact ⟨k.fills, k.graph, _, k.sum, fun l v m => Finset.le_sup (α := GradedSubmodules (S n).mod) (Finset.mem_univ l) _
      ((Shifted.map_apply _ rfl _).ge ⟨_, (still_map ((S n).const l) ((S n).roof x) r).ge ⟨v, m, rfl⟩, rfl⟩)⟩

end FormsAsCovers.Summit.Products.Bridges
