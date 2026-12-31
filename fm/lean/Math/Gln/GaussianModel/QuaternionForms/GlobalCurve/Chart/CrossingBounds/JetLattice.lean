import Gln.GaussianModel.QuaternionForms.GlobalCurve.Chart.Defs

noncomputable section
namespace QuaternionForms.Global.Charts.Bounds
open GaussianFoundations.Laurent Set Function Filter MeasureTheory MulOpposite Polys
open GaussianFoundations (Flow)
variable {L : Type} [CField L] {Z : Flow} {α : Translations L Z} {κ : Measure Z} {T : Kernels α} {B C P : Profile Z} {w : ℕ} {g : 𝔖}
  {γ : Type*} [MulAction 𝔖 γ] {z : γ} {e : Const L} {j : ℕ → Entire L} {u v ι : Poly (Entire L)} {a : Entire L} {ε δ : ℝ}
  {J J' : Submodule (Entire L)ᵐᵒᵖ (Poly (Entire L))} {X Y : Submodule Lᵐᵒᵖ (Poly L)}

theorem exists_coimage {d : L} (i : e * e = e) (r : ‖e‖ = ‖d‖) : ∃ s t : Entire L, (s * t : L) = e ∧ (e * s : L) = s ∧ (t * e : L) = t ∧
    d * t * s = d ∧ ∀ x, d * x = 0 → s * x = 0 := by
  obtain ⟨y, q⟩ := OpField.regular d
  obtain ⟨p, f, fix, ⟨x, l⟩, pf, fp, n⟩ := exists_projection (1 - y * d)
  have ff : f * f = f := Const.ext (by rw [Const.coe_mul]; nth_rw 1 [← fp]; rw [mul_assoc, pf, fp])
  obtain ⟨a, b, ab, ba, ea, af, fb, be⟩ := exists_equivalent (f := 1 - f) i (IsIdempotentElem.one_sub ff) <| by
    rw [rank_one_sub ff, n, rank_one_sub (by rw [mul_assoc, ← mul_assoc d, q]), rank_quasi_mul q, r]; ring
  simp only [Const.ext_iff, Const.coe_mul, Const.coe_sub, Const.coe_one] at ab ba ea af fb be
  have dp : d * p = 0 := by simp [l, ← mul_assoc, mul_sub, q]
  have pb : (p * b : L) = 0 := by rw [← fb]; simp [← mul_assoc, mul_sub, pf]
  refine ⟨(entire L).ofConst a * (1 - p), (entire L).ofConst b, by simpa [mul_assoc, sub_mul, pb], by simp [← mul_assoc, ea], be, ?_, fun x h => ?_⟩
  · trans d * ((b * a) * (1 - p))
    · simp [mul_assoc]
    · simp [ba, mul_sub, sub_mul, fp, dp]
  · have := congrArg (· * x) fix
    simp [mul_assoc, sub_mul, h] at this ⊢; simp [this]

theorem exists_kernel (d : L) : ∃ p : Entire L, ‖(1 - p : L)‖ ≤ ‖d‖ ∧ d * p = 0 := by
  obtain ⟨e, i, r⟩ := exists_idempotent (Const L) (norm_nonneg d) (rank_le_one d)
  obtain ⟨s, t, -, -, k, h, -⟩ := exists_coimage i r
  exact ⟨1 - t * s, by simpa [k, r] using rank_mul_le_mid (t : L) e s, by simp [mul_sub, ← mul_assoc, h]⟩

def dot (j : ℕ → Entire L) : Poly (Entire L) →ₗ[(Entire L)ᵐᵒᵖ] Entire L := ⟨pairing (.id L) (.id L) j, fun a _ => pairing_mul _ _ a.unop⟩

theorem dot_eq (m : v ∈ width _ w) : dot j v = ∑ n ∈ .range w, j n * v n := pairing_eq _ _ m
theorem coe_dot (m : v ∈ width _ w) : (dot j v : L) = ∑ n ∈ .range w, (j n * v n : L) := dot_eq m ▸ map_sum (entire L).incl ..
theorem copy_dot : g • dot j v = dot (g • j) (g • v) := copy_pairing ..

structure IsJet (X : Submodule Lᵐᵒᵖ (Poly L)) (w : ℕ) (e : Const L) (j : ℕ → Entire L) (ι : Poly (Entire L)) : Prop where
  kills : Kills X w (j ·)
  mem : ι ∈ width _ w
  one : dot j ι = (entire L).ofConst e
  left (x) : (entire L).ofConst e * dot j x = dot j x
  sub {v : Poly (Entire L)} : v ∈ width _ w → v - op (dot j v) • ι ∈ entPart X

theorem copy_mul {B : Type} [NRing B] (a : B) (v : Poly B) : g • op a • v = op (g • a) • g • v := by ext; simp

theorem IsJet.copy (h : IsJet X w e j ι) (k : ∀ v, g • v ∈ Y ↔ v ∈ X) : IsJet Y w (g • e) (g • j) (g • ι) where
  kills := kills_copy h.kills fun v m => (k _).1 (by simpa)
  mem := copy_mem_width.2 h.mem
  one := by simp [← copy_dot, h.one]
  left v := by simpa [copy_dot] using congrArg (g • ·) (h.left (g⁻¹ • v))
  sub m := by simpa [← ofEnt_copy, smul_sub, copy_mul, copy_dot] using (k _).2 (h.sub ((copy_mem_width (g := g⁻¹)).2 m))

theorem copy_mem_K (f : g • T.frame = T.frame) (v) : g • v ∈ T.K P ↔ v ∈ T.K P :=
  ⟨fun m => by simpa using T.smul_mem (inv_smul_eq_iff.2 f.symm) m, T.smul_mem f⟩

theorem exists_jet (i : e * e = e) (r : ‖e‖ = B.mass) (o : 0 < w) (p : T.frame ⫫ z) (q : e ⫫ z) : ∃ j ι, IsJet (T.K B) w e j ι ∧ j ⫫ z ∧ ι ⫫ z := by
  suffices ∃ j ι, IsJet (T.K B) w e j ι by
    obtain ⟨j, ι, h⟩ := this
    obtain ⟨g, f, d⟩ := (p.prod q).exists_copy (j, ι)
    simp only [Prod.smul_mk, Prod.mk.injEq, prod_apart] at f d
    exact ⟨_, _, f.2 ▸ h.copy (copy_mem_K f.1), d⟩
  have one : B.mass ≤ 1 := r.ge.trans (GaussianFoundations.Laurent.rank_le_one e)
  obtain ⟨f, k⟩ := exists_ker T one
  obtain ⟨c, h⟩ := exists_entire_row fun n : Fin w => f (.single n 1)
  let ι : Poly (Entire L) := ∑ n : Fin w, op ((entire L).ofConst (c n)) • .single n 1
  have mem : ι ∈ width _ w := sum_mem fun n _ => Submodule.smul_mem _ _ (single_mem n.2 _)
  have : ∑ n : Fin w, f (.single n 1) * c n = f (ofEnt ι) := by
    rw [show ofEnt ι = _ from map_sum (AddMonoidHom.mk' (ofEnt (L := L)) ofEnt_add) _ _]
    simp only [map_sum, AddMonoidHom.mk'_apply, ofEnt_mul, ofEnt_single, map_smul]; rfl
  replace h n : ∃ x : Entire L, n < w → f (.single n 1) = f (ofEnt ι) * x :=
    if l : n < w then let ⟨x, m, h⟩ := h ⟨n, l⟩; ⟨.mk x m, fun _ => this ▸ h⟩ else ⟨0, by simp [l]⟩
  choose x h using h
  have val {v} (m : v ∈ width L w) : f v = f (ofEnt ι) * ∑ n ∈ .range w, x n * v n := by
    rw [map_eq_sum f m, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n l => by rw [h n (by simpa using l), mul_assoc]
  have im : (width L w).map f = img (f (ofEnt ι)) := le_antisymm (fun _ ⟨v, m, e⟩ => e ▸ mem_img.2 ⟨_, val m⟩) (img_le.2 ⟨_, ofEnt_mem_width.2 mem, rfl⟩)
  have rank := T.corank B w
  rw [← k, ← Rk.map_bot, im, Rk_img, min_eq_right (one.trans (Nat.one_le_cast.2 o)), ENNReal.ofReal_eq_ofReal_iff (by simp) (by simp)] at rank
  obtain ⟨s, t, st, es, -, dts, ker⟩ := exists_coimage i (r.trans rank.symm)
  have dot {v w} (m : v ∈ width _ w) : (dot (s * x ·) v : L) = s * ∑ n ∈ .range w, x n * ofEnt v n := by simp [coe_dot m, Finset.mul_sum, mul_assoc]
  refine ⟨(s * x ·), op t • ι, fun v m l => ?_, Submodule.smul_mem _ _ mem, CSubring.Ty.ext ?_, fun v => CSubring.Ty.ext ?_, fun {v} m => k.le ?_⟩
  · simpa [Finset.mul_sum, mul_assoc] using ker _ ((val l).symm.trans (k.ge m))
  · have := ker (_ - 1) (by rw [mul_sub, ← val (ofEnt_mem_width.2 mem), mul_one, sub_self])
    rw [mul_sub, sub_eq_zero, ← dot mem] at this
    simpa [this]
  · obtain ⟨_, m⟩ := (eventually_width v).exists
    simp [dot m, ← mul_assoc, es]
  · rw [LinearMap.mem_ker, show ofEnt (v - _) = ofEnt v - ofEnt _ from map_sub (AddMonoidHom.mk' (ofEnt (L := L)) ofEnt_add) _ _]
    simp [-ofEnt_apply, ofEnt_mul, dot m, ← mul_assoc, dts, ← val (ofEnt_mem_width.2 m)]

theorem exists_jet' (i : e * e = e) (r : ‖e‖ = B.mass) (o : 0 < w) (p : T.swap • T.frame ⫫ z) (q : e ⫫ z) :
    ∃ j ι, IsJet (T.K' B) w e j ι ∧ j ⫫ z ∧ ι ⫫ z := by
  obtain ⟨j, ι, h, a, b⟩ := exists_jet (T := T) (B := B) (e := T.swap • e) (by rw [← smul_mul', i]) (by simpa) o (by simpa using p.smul T.swap) (q.smul _)
  exact ⟨T.swap • j, T.swap • ι, by simpa using h.copy (g := T.swap) (Y := T.K' B) (by simp [T.mem_K']), by simpa using a.smul T.swap, by simpa using b.smul T.swap⟩

theorem ofEnt_left : ofEnt (a • v) = (a : L) • ofEnt v := by ext; simp
theorem mul_mem_width {B : Type} [Ring B] {v} (m : v ∈ width B w) (a : B) : a • v ∈ width B w := by simp_all [mem_width]
theorem copy_left : g • a • v = (g • a) • g • v := by ext; simp

theorem mul_mem_lat (p : a ⫫ T.swap • T.frame) (m : v ∈ T.lat P w) : a • v ∈ T.lat P w := by
  simp only [mem_lat, T.mem_K', ← ofEnt_copy, copy_left] at m ⊢
  exact ⟨ofEnt_left (L := L) ▸ T.mul_mem (by simpa using (CSubring.Ty.coe_apart p).smul T.swap) m.1, mul_mem_width m.2 a⟩

theorem copy_mem_lat (f : g • T.swap • T.frame = T.swap • T.frame) (m : v ∈ T.lat P w) : g • v ∈ T.lat P w := by
  simp only [mem_lat, T.mem_K', ofEnt_copy, copy_mem_width] at m ⊢
  exact ⟨by simpa [mul_smul] using T.smul_mem (g := T.swap * g * T.swap) (by simp [mul_smul, f]) m.1, m.2⟩

theorem lat_le : T.lat P w ≤ width _ w := fun _ m => (mem_lat.1 m).2

theorem mul_mem_sections {d} (p : e ⫫ T.frame) (h : ∀ v ∈ J, (entire L).ofConst e • v ∈ J) (m : d ∈ T.sections J) : e • d ∈ T.sections J := by
  refine (show T.sections J ≤ (T.sections J).comap (DistribSMul.toLinearMap _ _ e) from Submodule.span_le.2 fun d ⟨m, v, φ, l, t, k⟩ => ?_) m
  refine Submodule.subset_span ⟨m, _, φ, fun i => h _ (l i), fun i n => ⟨mul_mem (T.tame.coe_const_mem e) (t i n).1, mul_apart (NHom.apart _ p) (t i n).2⟩, fun n => ?_⟩
  exact (congrArg T.Vanishes (by ext; simp [mul_sub, Finset.mul_sum, mul_assoc])).mp ((k n).mul (Const.coe_apart p))

end QuaternionForms.Global.Charts.Bounds
