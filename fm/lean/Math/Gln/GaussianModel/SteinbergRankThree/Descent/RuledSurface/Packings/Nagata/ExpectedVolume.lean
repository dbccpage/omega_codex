import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Packings.Nagata.VolumeIncrement
import Gln.GaussianModel.SteinbergRankThree.Surface.Extension

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Hodge Hodge.Variety Hodge.Fixed
variable {Ω : Lin} [Tensor Ω] {X Y Y' Z R : Sys Ω} {N A A' C : Ω.Sub Unit} {r w w' c δ ε θ : ℝ} {G : HaarGroup} {E : Profile G}

namespace Nagata

theorem smul_smul' (p : 0 ≤ r) (q : 0 ≤ w) (E : Profile G) : r • w • E = (r * w) • E := by ext; simp [p, q, mul_nonneg p q, mul_assoc]

theorem tsupport_smul_le (c : ℝ) {ψ : Profile G} (l : E ≤ ψ) : tsupport (c • E) ⊆ tsupport ψ :=
  closure_mono (Function.support_subset_iff'.2 fun u z => by simp [((Divisor.le_def.1 l u).trans (not_not.1 z).le).antisymm (E.nonneg u)])

theorem inf_congr (l : C ≤ N) (e : N ⊓ A = N ⊓ A') : C ⊓ A = C ⊓ A' := by rw [← inf_eq_left.2 l, inf_assoc, e, inf_assoc]

theorem excess_congr_of_le (l : C ≤ N) (e : N ⊓ A = N ⊓ A') : exc C A = exc C A' := by
  simp only [exc]; linarith [rk_sup_add_inf C A, rk_sup_add_inf C A', congrArg rk (inf_congr l e)]

theorem cls_congr [Complete Ω] {V : Hodge.Variety Ω} (e : N ⊓ A = N ⊓ A') (x : V.Finite (sys N A)) (y : V.Finite (sys N A')) :
    V.cls (sys N A) = V.cls (sys N A') :=
  (cls_le_of_incl (Sys.incl_sys le_rfl (by simp [e]) (by simp)) x y).antisymm (cls_le_of_incl (Sys.incl_sys le_rfl (by simp [e]) (by simp)) y x)

theorem exists_of_incl {k : SubField Ω} (h : Sys.Incl k 0 X R) (x : k X.source) : ∃ (Q : Sys Ω) (N A A' : _), Q.Over k k ∧ sys N A = Q * X ∧
    (sys N A').IsSub k R ∧ (sys N A').rank = R.rank ∧ N ⊓ A = N ⊓ A' := by
  obtain ⟨Q, N, A, N', A', q, z, e, rfl, l, d, g⟩ := h
  have o : (sys Q ⊥).Over k k := by simpa [q] using (rk_nonneg Q).lt_of_ne' (by simpa)
  refine ⟨_, N, A, A', o, e.trans (mul_comm ..), Sys.isSub_sys ?_ l _, ?_, by simpa using d⟩
  · simpa [← e] using Sys.source_mem_mul x o.source
  · simp only [Sys.rank_sys]; rw [sup_comm] at g; linarith [Hulls.exc_sup_eq_sub_of_le l A', exc_nonneg N' (A' ⊔ N)]

end Nagata

namespace Surface.Var.Fresh
open Nagata
variable [Complete Ω] [IsRich Ω] {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} [v.Pointed] {z : P} (o : v.Fresh z) {ξ e p : v.variety.Cl}

structure Flag (E : Profile G) (δ : ℝ) (Z X : Sys Ω) : Prop where
  fixed : o.Fixed X
  rank : Z.rank = X.rank
  van : o.Van E δ Z X

def Pads (E : Profile G) (p e : v.variety.Cl) : Prop := ∀ m > (0 : ℝ), ∃ᶠ q : _ × _ in 𝓝 (p, e), ∃ Y Y', o.Flag (m • E) 0 Y' Y ∧
  v.variety.cls Y = m • q.1 ∧ v.variety.cls Y' = m • (q.1 - q.2)

def Reaches (E : Profile G) (ξ e : v.variety.Cl) (w : ℝ) : Prop := ∀ θ ∈ Set.Ico (0 : ℝ) 1, ∀ δ > 0, ∀ U, IsOpen U → (ξ, e) ∈ U →
  ∃ q ∈ U, ∃ m > (0 : ℝ), ∃ X Z Y Y', o.Flag ((θ * m) • E) δ Z X ∧ o.Flag ((θ * m) • E) δ Y' Y ∧ Y.IsSub o.old.const X ∧ Y.rank = X.rank ∧
    v.variety.cls X = m • q.1 ∧ v.variety.cls Y - v.variety.cls Y' = m • q.2 ∧ (w * m) ^ 2 ≤ v.variety.cls Z ⬝ v.variety.cls Z

variable {o}

theorem Fixed.exists_section (r : o.Fixed R) : ∃ g : Sys Ω, g.IsSub o.old.const R ∧ g.rank = R.rank ∧ v.variety.cls g = 0 := by
  obtain ⟨Q, N, A, A', q, e, s, rk, k⟩ := exists_of_incl (one_mul R ▸ Variety.incl_mul 1 r) (Sys.Over.one (F := ⊤)).source
  have c : (sys N A).Over v.const v.const := by simpa [e] using q.mono o.le.const o.le.const
  exact ⟨_, s, rk, (cls_congr k (.const c) (Fixed.new (r.of_isSub s (rk ▸ r.over.pos)))).symm.trans (cls_const c)⟩

namespace Flag
variable (h : o.Flag E δ Z X)
include h

theorem finite : v.variety.Finite Z := h.van.finite h.fixed h.rank

omit [v.Pointed] in
theorem mul_left (y : o.Fixed Y) : o.Flag E δ (Y * Z) (Y * X) :=
  ⟨y.mul h.fixed, by simp [h.rank], by simpa only [mul_comm Y] using h.van.mul_right h.fixed.old y.old⟩

omit [v.Pointed] in
theorem mono (l : δ ≤ ε) : o.Flag E ε Z X := { h with van := h.van.mono le_rfl l }

theorem incl (i : Sys.Incl o.old.const 0 X R) (r : o.Fixed R) : ∃ Y Y', o.Flag E δ Y' Y ∧ Y.IsSub o.old.const R ∧ Y.rank = R.rank ∧
    v.variety.cls Y = v.variety.cls X ∧ v.variety.cls Y' = v.variety.cls Z := by
  obtain ⟨Q, N, A, A', q, e, s, rk, k⟩ := exists_of_incl i h.fixed.old.source
  have c : Q.Over v.const v.const := q.mono o.le.const o.le.const
  have f := e ▸ h.mul_left (.const q)
  have y : o.Fixed (sys N A') := r.of_isSub s (rk ▸ r.over.pos)
  obtain ⟨C, N₁, A₁, B, z, x, hc, l, b, d, dies⟩ := f.van
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 x.symm
  have k' : perm g N ⊓ perm g A = perm g N ⊓ perm g A' := by simpa using congrArg (perm g ·) k
  have f' : o.Flag E δ (sys C (perm g A')) (sys N A') :=
    ⟨y, by simpa only [← z, Sys.rank_sys, excess_congr_of_le l k', excess_congr_of_le le_rfl k] using f.rank, C, _, _, B, rfl, sys_perm .., hc, l, b,
      by simpa only [Sys.rank_sys, excess_congr_of_le b k', excess_congr_of_le le_rfl k] using d, dies⟩
  refine ⟨_, _, f', s, rk, ?_, ?_⟩
  · rw [← cls_congr k f.fixed.new y.new, e, cls_mul (.const c) h.fixed.new, cls_const c, zero_add]
  · rw [← cls_congr (inf_congr l k') (z ▸ f.finite) f'.finite, z, cls_mul (.const c) h.finite, cls_const c, zero_add]

end Flag

omit [v.Pointed] in
variable (o) in
theorem exists_flag_pow (p : 0 ≤ θ) (l : θ < 1) : ∃ δ > 0, ∀ {E Z X ε} {m : ℝ}, 0 ≤ m → o.Flag (m • E) δ Z X → 0 < ε →
    ∀ᶠ n : ℕ in atTop, o.Flag ((θ * (n * m)) • E) ε (Z ^ n) (X ^ n) :=
  (o.exists_van_pow p l).imp fun δ h => ⟨h.1, fun m f e => (h.2 _ _ _ f.fixed.old f.van _ e).mono fun n k =>
    ⟨f.fixed.pow n, by simp [f.rank], by rwa [smul_smul' (by positivity) m, mul_assoc] at k⟩⟩

theorem Pads.reaches_zero (h : o.Pads E p e) {ξ} (n : Nef ξ) (big : 0 < ξ ⬝ ξ) (t : Timelike (o.incl.towerHom.cl ξ - p)) :
    o.Reaches E (o.incl.towerHom.cl ξ) e 0 := by
  intro θ ⟨t0, t1⟩ δ d0 U op mem
  have near : ∀ᶠ q : _ × _ × _ in 𝓝 (ξ, p, e), 0 < q.1 ⬝ q.1 ∧ Timelike (o.incl.towerHom.cl q.1 - q.2.1) ∧ (o.incl.towerHom.cl q.1, q.2.2) ∈ U :=
    .and (ContinuousAt.eventually_lt (by fun_prop) (Continuous.continuousAt (by fun_prop)) big) <|
      .and (Tendsto.eventually (Continuous.tendsto' (by fun_prop) _ _ rfl) t.eventually) (ContinuousAt.eventually_mem (by fun_prop) (op.mem_nhds mem))
  obtain ⟨_, ⟨X, s, s0, rfl⟩, near⟩ := ((mem_closure_iff_frequently.1 n).and_eventually near.curry_nhds).exists
  have pos := near.self_of_nhds.1
  have x : o.Fixed X := by_contra fun x => by simp [cls_of_not x] at pos
  replace s0 : 0 < s := s0.lt_of_ne (by rintro rfl; simp at pos)
  obtain ⟨⟨p, a⟩, ⟨Y, Y', f, y, y'⟩, -, t, mem⟩ := ((h _ (inv_pos.2 s0)).and_eventually near).exists
  simp only [map_smul, x.cl] at t mem y y'
  have le : v.variety.cls Y ≤ v.variety.cls X := by rw [y, inv_smul_le_iff_of_pos s0]; exact sub_nonneg.1 t.nonneg
  obtain ⟨γ, g0, pow⟩ := o.exists_flag_pow t0 t1
  obtain ⟨⟨k, c⟩, ⟨R, r, cr⟩, ⟨k0, f'⟩, mem⟩ := ((frequently_exists_isRoof_pow f.fixed x
    (fun W => by simpa [← x.cl, ← f.fixed.cl, dot_comm (o.var.variety.cls W)] using (o.incl.towerHom.nef (nef_cls W)).dot_le le)
    (by simpa [s0] using pos)).and_eventually (((eventually_gt_atTop 0).and (pow (inv_pos.2 s0).le (f.mono g0.le) d0)).prod_mk
      (ContinuousAt.eventually_mem (f := fun c => (s • o.incl.towerHom.cl c, a)) (by fun_prop) (op.mem_nhds (x.cl ▸ mem))))).exists
  obtain ⟨W, W', w, sub, rk, c₁, c₂⟩ := f'.incl r.left r.finite
  refine ⟨_, mem, k * s⁻¹, by positivity, R, W', W, W', ⟨r.finite, w.rank.trans rk, w.van.trans (isSub_new sub) d0.le⟩, w, sub, rk, ?_, ?_,
    by simpa using cls_dot_nonneg ..⟩
  · simp [← Fixed.cl r.finite, cr, smul_smul, s0.ne']
  · rw [c₁, c₂, cls_pow f.fixed.new, cls_pow f.finite, y, y']; module

theorem Reaches.step (h : o.Reaches E ξ e w) (pads : o.Pads E p e) (w0 : 0 ≤ w) (w1 : 0 ≤ w') (r0 : 0 < r) (hi : ξ ⬝ ξ < r ^ 2)
    (cost : (p + ξ) ⬝ (p + ξ) - (p - e + ξ) ⬝ (p - e + ξ) < c) (lt : w' * (r + w) < r * w + (ξ ⬝ ξ - c)) : o.Reaches E ξ e w' := by
  intro θ ⟨t0, t1⟩ δ d0 U op mem
  replace t0 : ∃ t, 0 ≤ t ∧ t * t = θ := ⟨_, Real.sqrt_nonneg θ, Real.mul_self_sqrt t0⟩
  obtain ⟨θ, t0, rfl⟩ := t0
  replace t1 : θ < 1 := by nlinarith only [t0, t1]
  have near : ∀ᶠ q : (_ × _) × _ × _ in 𝓝 ((ξ, e), p, e), q.1 ∈ U ∧ q.1.1 ⬝ q.1.1 < r ^ 2 ∧ w' * (r + w) < r * w + (q.1.1 ⬝ q.1.1 - c) ∧
      (q.2.1 + q.1.1) ⬝ (q.2.1 + q.1.1) - (q.2.1 - q.2.2 + q.1.1) ⬝ (q.2.1 - q.2.2 + q.1.1) < c :=
    IsOpen.mem_nhds (.and (op.preimage continuous_fst) <| .and (isOpen_lt (by fun_prop) (by fun_prop)) <|
      .and (isOpen_lt (by fun_prop) (by fun_prop)) (isOpen_lt (by fun_prop) (by fun_prop))) ⟨mem, hi, lt, cost⟩
  obtain ⟨O, near, oo, mo⟩ := _root_.eventually_nhds_iff.1 near.curry_nhds
  obtain ⟨γ, g0, pow⟩ := o.exists_flag_pow t0 t1
  obtain ⟨⟨x, a⟩, mo, m, m0, X, Z, Y, Y', fz, fy, sub, rk, cx, cy, lo⟩ := h θ ⟨t0, t1⟩ γ g0 O oo mo
  obtain ⟨⟨q, b⟩, ⟨Q, Q', fq, cq, cq'⟩, mem, hi, lt, cost⟩ := ((pads m m0).and_eventually (near _ mo)).exists
  dsimp only at cx cy cq cq' mem hi lt cost
  obtain ⟨g, sg, rg, cg⟩ := fq.fixed.exists_section
  have fg : o.Fixed g := fq.fixed.of_isSub sg (rg ▸ fq.fixed.over.pos)
  replace pow {Z X ε} (f : o.Flag ((θ * m) • E) γ Z X) (e : 0 < ε) :
      ∀ᶠ n : ℕ in atTop, o.Flag ((θ * θ * ((n + 1) * m)) • E) ε (Z ^ (n + 1)) (X ^ (n + 1)) :=
    ((tendsto_add_atTop_nat 1).eventually (pow (by positivity) f e)).mono fun n f => by convert f using 2; push_cast; ring
  have fd : o.Flag ((θ * m) • E) γ (Q' * X) (Q * X) := by
    simp only [mul_comm _ X]
    exact .mul_left { fq with van := fq.van.mono (Divisor.le_def.2 fun u => by
      simpa [m0.le, mul_nonneg t0 m0.le] using mul_le_mul_of_nonneg_right (mul_le_of_le_one_left m0.le t1.le) (E.nonneg u)) g0.le } fz.fixed
  have cgx : v.variety.cls (g * X) = m • x := by rw [cls_mul fg.new fz.fixed.new, cg, cx, zero_add]
  have sq (y : v.variety.Cl) : m • y ⬝ m • y = m ^ 2 * (y ⬝ y) := by simp only [smul_dot, dot_smul]; ring
  obtain ⟨⟨n, y⟩, ⟨B, W, fb, cb, van, rw, vol⟩, fy', mem⟩ := ((exists_step (w := w * m) (w' := w' * m) (r := m * r) (c := m ^ 2 * c) fd.fixed
    (sg.mul_right fz.fixed.old.source) (by simp [rg]) fd.rank (fz.mul_left fg).rank fd.finite (fz.mul_left fg).finite
    (fun ε e => ((pow fd e).and (pow (fz.mul_left fg) e)).mono fun _ h => ⟨h.1.van, h.2.van⟩) (by positivity) (by positivity) (by positivity)
    (by rwa [cls_mul fg.new fz.finite, cg, zero_add]) (by rw [cgx, sq, mul_pow]; gcongr)
    (by rw [cls_mul fq.fixed.new fz.fixed.new, cls_mul fq.finite fz.fixed.new, cq, cq', cx, ← smul_add, ← smul_add, sq, sq, ← mul_sub]; gcongr)
    (by rw [cgx, sq, lt_div_iff₀ (by positivity)]; linarith only [mul_lt_mul_of_pos_left lt (pow_pos m0 2)]) d0).and_eventually
      ((pow (fy.mul_left fg) d0).prod_mk (ContinuousAt.eventually_mem (f := fun y => (m⁻¹ • y + x, a)) (by fun_prop)
        (op.mem_nhds (by simpa using mem))))).exists
  refine ⟨_, mem, (n + 1) * m, by positivity, _, W, _, _, ⟨fb.mul ((fg.mul fz.fixed).pow _), rw, van⟩, fy'.mul_left fb,
    ((sub.mul_left fg.old.source).pow (fg.mul fz.fixed).over.source _).mul_left fb.old.source, by simp [rk], ?_, ?_, le_trans (le_of_eq (by ring)) vol⟩
  · rw [cls_mul fb.new ((fg.new.mul fz.fixed.new).pow _), cls_pow (fg.new.mul fz.fixed.new), cgx, cb]; simp [smul_smul, m0.ne']
  · rw [cls_mul fb.new fy'.fixed.new, cls_mul fb.new fy'.finite, cls_pow (fg.new.mul fy.fixed.new), cls_pow (fg.new.mul fy.finite),
      cls_mul fg.new fy.fixed.new, cls_mul fg.new fy.finite, mul_smul, ← cy]
    push_cast; module

theorem Reaches.of_lt (h : o.Reaches E ξ e 0) (pads : o.Pads E p e) (pe : p ⬝ e = 0) (xe : ξ ⬝ e = 0) (w0 : 0 ≤ w) (lt : w ^ 2 < ξ ⬝ ξ + e ⬝ e) :
    o.Reaches E ξ e w := by
  obtain ⟨r, r0, hi⟩ := ((eventually_gt_atTop (0 : ℝ)).and ((tendsto_pow_atTop two_ne_zero).eventually_gt_atTop (ξ ⬝ ξ))).exists
  obtain ⟨d, d0, gap⟩ := exists_pos_mul_lt (sub_pos.2 lt) (r + w + 1)
  have key (n : ℕ) : o.Reaches E ξ e (min (n * d) w) := by
    induction n with
    | zero => simpa [w0]
    | succ n ih =>
      have a : 0 ≤ min (n * d) w := by positivity
      have b := min_le_right (n * d) w
      refine ih.step (c := d - e ⬝ e) pads a (by positivity) r0 hi ?_ ?_
      · simp only [add_dot, dot_add, sub_dot, dot_sub, dot_comm e p, dot_comm e ξ]; linarith
      · grw [show min ((n + 1 : ℕ) * d) w ≤ min (n * d) w + d by rw [← min_add_add_right]; gcongr <;> push_cast <;> linarith]
        nlinarith
  obtain ⟨n, l⟩ := exists_nat_ge (w / d)
  simpa only [min_eq_right ((div_le_iff₀ d0).1 l)] using key n

theorem nef_sub {ψ : Profile G} {ξ} (s : tsupport ψ ⊆ interior S.nhd) (pads : ∀ E : Profile G, E.Inside ψ → o.Pads E p e) (n : Nef ξ)
    (t : Timelike (o.incl.towerHom.cl ξ - p)) (big : ψ.area < ξ ⬝ ξ) (he : v.H ⬝ e = 0) (pe : p ⬝ e = 0) (xe : o.incl.towerHom.cl ξ ⬝ e = 0)
    (ee : e ⬝ e = -ψ.area) : Nef (o.incl.towerHom.cl ξ - e) := by
  have pos := ψ.area_nonneg.trans_lt big
  have n' := o.incl.towerHom.nef n
  have b0 := S.bound_pos; have := ψ.peak_nonneg
  refine cost_nef_sub_of_selfIntersection_le (u := S.bound * ψ.peak + 1) v.tower.nef_H v.tower.timelike_H n' (by positivity) he xe
    (v.tower.timelike_H.of_pos (by simpa [dot_comm e (o.incl.towerHom.cl ξ), xe, ee]) (by simpa [he] using v.tower.nef_H.dot_nonneg n')) (by simpa)
    fun ε e0 => (nhds_basis_opens _).frequently_iff.2 fun U ⟨mem, op⟩ => ?_
  obtain ⟨d, d0, area⟩ := ψ.exists_lower_area (half_pos e0)
  obtain ⟨θ, gain, t0, t1⟩ : ∃ θ : ℝ, ψ.area - ε < θ ^ 3 * (ψ.lower d).area ∧ θ ∈ Set.Ioo 0 1 :=
    ((eventually_nhdsWithin_of_eventually_nhds (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by linarith))).and (Ioo_mem_nhdsLT one_pos)).exists
  obtain ⟨δ, δ0, cost⟩ := o.cost_exists_self_inter_add_area_le t1
  have P := pads _ (ψ.inside_lower d0)
  obtain ⟨q, mem, m, m0, X, Z, Y, Y', fz, fy, sub, rk, cx, cy, lo⟩ := (P.reaches_zero n pos t).of_lt P pe xe (Real.sqrt_nonneg (ξ ⬝ ξ - ψ.area - ε))
    (by simp [Real.sq_sqrt', ee, ← sub_eq_add_neg, big, e0]) θ ⟨t0.le, t1⟩ δ δ0 U op mem
  obtain ⟨a, b, na, nb, za, ab, bx, diff, vol⟩ := cost _ X Y Y' Z ((tsupport_smul_le (θ * m) (ψ.lower_le_self d)).trans s)
    fz.fixed sub (fy.rank.trans rk) fz.rank fz.van fy.van
  obtain ⟨a, rfl⟩ : ∃ c, m • c = a := ⟨_, smul_inv_smul₀ m0.ne' a⟩
  obtain ⟨b, rfl⟩ : ∃ c, m • c = b := ⟨_, smul_inv_smul₀ m0.ne' b⟩
  have sq (y : v.variety.Cl) : m • y ⬝ m • y = (y ⬝ y) * m ^ 2 := by simp only [smul_dot, dot_smul]; ring
  rw [cx] at bx; rw [cy, ← smul_sub] at diff; rw [smul_le_smul_iff_of_pos_left m0] at ab bx diff
  refine ⟨q, mem, a, b, inv_smul_smul₀ m0.ne' a ▸ na.smul (by positivity), inv_smul_smul₀ m0.ne' b ▸ nb.smul (by positivity), ab, bx, diff, ?_, ?_⟩
  · have := lo.trans ((nef_cls Z).dot_self_mono na za)
    rw [sq, mul_pow, mul_le_mul_iff_left₀ (by positivity), Real.sq_sqrt'] at this
    simpa [ee, ← sub_eq_add_neg] using le_of_max_le_left this
  · have := vol (m * (S.bound * ψ.peak + 1)) (by
      grw [Divisor.peak_smul, max_eq_left (by positivity), ψ.lower_le_self d, t1.le]; linarith)
    rw [mul_smul, ← smul_add, ← smul_add, sq, sq, Divisor.area_smul, max_eq_left (by positivity)] at this
    refine le_of_mul_le_mul_right ?_ (pow_pos m0 2)
    rw [ee]; linarith [mul_le_mul_of_nonneg_right gain.le (sq_nonneg m)]

end Surface.Var.Fresh
end SteinbergRankThree
