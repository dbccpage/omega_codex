import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.LocalIntersectionNumbers

namespace FormsAsCovers.Graph
open Grand.Limit Filter Topology Set
noncomputable section
variable {d : ℕ} {P : Type} [Meets d P] {z u v D H : P → ℝ} {x : Cycle P} {s t : ℝ}

def cut (z : P → ℝ) (t : ℝ) (u : P → ℝ) (p : P) : ℝ := max (u p - t * z p) 0

theorem IsDivisor.cut (a : IsDivisor u) (hz : IsConvex z) (t) : IsDivisor (cut z t u) := (a.sub (hz.isDivisor.const_mul t)).max .zero

omit [Meets d P] in
theorem cut_anti (z0 : 0 ≤ z) (l : s ≤ t) (p) : cut z t u p ≤ cut z s u p := by unfold cut; gcongr; exact z0 p

theorem convex_cut (hz : IsConvex z) (dom : Dominates H u) (l : 0 ≤ t) : IsConvex fun p => cut z t u p + H p + t * z p :=
  (dom.1.max (dom.convex.add (hz.const_mul l))).congr fun p => by unfold cut; grind

namespace IsVertical
variable (h : IsVertical z D)
include h

theorem mem : D ∈ under D := ⟨h.divisor, 1, fun p => by simp [abs_of_nonneg (h.nonneg p)]⟩

theorem kills (m : u ∈ under D) (x) : deg (cl u * (cl z * x)) = 0 :=
  let ⟨a, _, le⟩ := m
  eq_zero_of_nef (deg ∘ₗ .mulLeft ℝ (cl u)) (fun x n => by simpa [← mul_assoc, h.eq] using (n.cons h.convex).abs_le a h.divisor le) x

theorem of_under (m : u ∈ under D) (pos : 0 ≤ u) : IsVertical z u := ⟨h.convex, h.fibre_nonneg, m.1, pos, fun x => by rw [mul_assoc, h.kills m]⟩

theorem abs_cut_le (l : 0 ≤ t) (p) : |cut z t D p| ≤ D p := by
  have a : 0 ≤ t * z p := mul_nonneg l (h.fibre_nonneg p)
  have b : 0 ≤ D p := h.nonneg p
  unfold cut; grind

theorem cut_mem (l : 0 ≤ t) : cut z t D ∈ under D := ⟨h.divisor.cut h.convex t, 1, by simpa using h.abs_cut_le l⟩

theorem bound (n : Nef x) : ∃ C, ∀ t ≥ 0, ∀ ε ≥ 0, ∀ u, IsDivisor u → (∀ p, |u p| ≤ ε * D p) → |deg (cl (cut z t D) * (cl u * x))| ≤ ε * C := by
  obtain ⟨H, dom⟩ := h.divisor
  obtain ⟨M, -, le⟩ := h.divisor.exists_le
  obtain ⟨C, b⟩ := exists_bound (cl D * x)
  refine ⟨M * C + 2 * deg (cl D * (cl H * x)), fun t l ε e u a k => ?_⟩
  have i := (n.cons (convex_cut h.convex dom l)).abs_le a h.divisor k
  have j := (n.cons dom.convex).abs_le a h.divisor k
  have b := mul_le_mul_of_nonneg_left (le_of_abs_le (b (h.cut_mem l).1 fun p => (h.abs_cut_le l p).trans (le_of_abs_le (le p)))) e
  simp only [cl_add, cl_mul, add_mul, mul_add, map_add, smul_mul_assoc, mul_smul_comm, map_smul, h.kills h.mem, h.kills ⟨a, _, k⟩, smul_zero,
    mul_left_comm (cl (cut z t D)), abs_le] at i j b ⊢
  constructor <;> linarith [i.1, i.2, j.1, j.2]

theorem continuous (n : Nef x) (c : IsConvex H) : ∃ C, ∀ ε > 0, ε ≤ 1 → ∀ K, IsConvex K → (∀ p, |H p - K p| ≤ ε ^ 2 * weak p) → ∀ t ≥ 0,
    |deg (cl (cut z t D) * (cl (fun p => H p - K p) * x))| ≤ ε * C := by
  obtain ⟨A, a⟩ := h.bound n
  obtain ⟨B, -, b⟩ := exists_bound_two n
  obtain ⟨G, dom⟩ := h.divisor
  obtain ⟨M, zM, le⟩ := (c.isDivisor.abs.add dom.convex.isDivisor.abs).le_weak
  refine ⟨A + 2 * (B * (2 * M + 2)), fun ε e one K k near t l => ?_⟩
  have pos (p) : 0 ≤ ε * D p := mul_nonneg e.le (h.nonneg p)
  have div := c.isDivisor.sub k.isDivisor
  have clipped := (h.divisor.const_mul ε).clip div
  have i := a t l ε e.le _ clipped fun p => abs_clip_le (pos p)
  obtain ⟨w, ew⟩ : ∃ w, w = fun p => clip (ε⁻¹ * |H p - K p|) (cut z t D p) := ⟨_, rfl⟩
  have hw : IsDivisor w := ew ▸ (div.abs.const_mul _).clip (h.cut_mem l).1
  have small (p) : |w p| ≤ ε * weak p := ew ▸ (abs_clip_le (by positivity)).trans ((inv_mul_le_iff₀ e).2 ((near p).trans_eq (by ring)))
  have apart := cl_mul_cl ((h.cut_mem l).1.sub hw) (div.sub clipped) fun p => (le_total (ε * D p) |H p - K p|).imp
    (fun k => ew ▸ sub_eq_zero.2 (clamp_eq_self_of_abs_le ((h.abs_cut_le l p).trans ((le_inv_mul_iff₀ e).2 k))).symm) fun k => sub_eq_zero.2 (clamp_eq_self_of_abs_le k).symm
  have near' (p) : |H p - K p| ≤ weak p := (near p).trans (mul_le_of_le_one_left (weak_pos p).le (pow_le_one₀ e.le one))
  have sub := (dom.shrink ((abs_of_pos e).trans_le one)).2
  have base := (c.add k).add dom.convex
  have size (p : P) : (2 * M + 2) * weak p = 2 * (M * weak p) + 2 * weak p := by ring
  have j₁ := b (b := 2 * M + 2) e (by positivity) hw (((c.add c).add sub).max base) small fun p => by
    have h₁ := near' p; have h₂ := le p; have h₃ := pos p; rw [size]; clear * - h₁ h₂ h₃; grind
  have j₂ := b (b := 2 * M + 2) e (by positivity) hw (((k.add k).add sub).max base) small fun p => by
    have h₁ := near' p; have h₂ := le p; have h₃ := pos p; rw [size]; clear * - h₁ h₂ h₃; grind
  have parts : cl (fun p => max (H p + H p + (G p - ε * D p)) (H p + K p + G p)) - cl (fun p => max (K p + K p + (G p - ε * D p)) (H p + K p + G p)) =
      cl (fun p => H p - K p) - cl fun p => clip (ε * D p) (H p - K p) := by
    rw [← cl_sub, ← cl_sub]; exact cl_congr fun p => by have := pos p; clear * - this; unfold clip; grind
  rw [cl_sub, cl_sub] at apart
  refine le_trans (le_of_eq ?_) (((abs_add_le _ _).trans (add_le_add i ((abs_sub _ _).trans (add_le_add j₁ j₂)))).trans_eq (by ring))
  rw [← map_sub, ← map_add]; congr 2
  linear_combination x * apart - cl w * x * parts

end IsVertical

def IsPart (z u : P → ℝ) (Λ : Cycle P →ₗ[ℝ] ℝ) : Prop := ∀ x, Tendsto (fun t => deg (cl (cut z t u) * x)) atTop (𝓝 (Λ x))

theorem ext_nef {Λ Λ' : Cycle P →ₗ[ℝ] ℝ} (h : ∀ x, Nef x → Λ x = Λ' x) : Λ = Λ' := by ext x; induction x using cycle_induction <;> simp_all

theorem exists_parts (hz : IsConvex z) (z0 : 0 ≤ z) : ∃ B : (P → ℝ) →ₗ[ℝ] Cycle P →ₗ[ℝ] ℝ, ∀ u, IsDivisor u → 0 ≤ u → IsPart z u (B u) := by
  have ex (u) (a : IsDivisor u) : ∃ Λ, IsPart z u Λ := by
    have this (x : Cycle P) : ∃ r, Tendsto (fun t => deg (cl (cut z t u) * x)) atTop (𝓝 r) := by
      induction x using cycle_induction with
      | nef x n => exact ⟨_, tendsto_atTop_ciInf (fun s t l => n.mono (a.cut hz _) (a.cut hz _) (cut_anti z0 l))
          ⟨0, forall_mem_range.2 fun t => n.nonneg (a.cut hz _) fun _ => le_max_right ..⟩⟩
      | add x y a b => exact ⟨_, by simpa only [mul_add, map_add] using a.choose_spec.add b.choose_spec⟩
      | smul c x a => exact ⟨_, by simpa only [mul_smul_comm, map_smul] using a.choose_spec.const_smul c⟩
    choose r h using this
    exact ⟨linearMapOfTendsto r (fun t => deg ∘ₗ .mulLeft ℝ (cl (cut z t u))) (tendsto_pi_nhds.2 h), h⟩
  choose! F h using ex
  replace h {u} := h u
  have add {u v w : P → ℝ} (a : IsDivisor u) (b : IsDivisor v) (e : ∀ p, max (u p) 0 + max (v p) 0 = w p) : F w = F u + F v := ext_nef fun x n => by
    have c := ((a.max .zero).add (b.max .zero)).congr e
    have sum := (h a x).add (h b x)
    simp only [← map_add deg, ← add_mul, ← cl_add] at sum
    refine le_antisymm (le_of_tendsto_of_tendsto ((h c x).comp (tendsto_id.const_mul_atTop two_pos)) sum ?_) (le_of_tendsto_of_tendsto sum (h c x) ?_) <;>
      filter_upwards [eventually_ge_atTop 0] with t l <;> refine n.mono ?_ ?_ fun p => ?_
    any_goals first | exact c.cut hz _ | exact (a.cut hz _).add (b.cut hz _)
    all_goals have : 0 ≤ t * z p := mul_nonneg l (z0 p); simp only [cut, ← e, id, mul_assoc]; clear * - this; grind
  have smul {u c} (a : IsDivisor u) (pos : 0 < c) : F (fun p => c * u p) = c • F u := LinearMap.ext fun x =>
    tendsto_nhds_unique ((h (a.const_mul c) x).comp (tendsto_id.const_mul_atTop pos)) <| ((h a x).const_smul c).congr fun t => by
      rw [← map_smul, ← smul_mul_assoc, ← cl_mul]
      exact congrArg (deg <| · * x) (cl_congr fun p => by simp [cut, mul_max_of_nonneg _ _ pos.le, mul_sub, mul_assoc])
  have zero {u} (a : IsDivisor u) (l : ∀ p, u p ≤ 0) : F u = 0 := by
    have := add (w := fun _ => 0) a .zero (by simpa); simpa using this
  obtain ⟨B, e⟩ := LinearMap.exists_extend (p := under (majorant : P → ℝ)) (V' := Cycle P →ₗ[ℝ] ℝ) (K := ℝ)
    { toFun u := F u.1 - F fun p => -u.1 p
      map_add' := fun ⟨u, a, _⟩ ⟨v, b, _⟩ => by
        have e := (add (a.add b) ((a.neg.max .zero).add (b.neg.max .zero)) fun _ => rfl).symm.trans
          (add (a.add b).neg ((a.max .zero).add (b.max .zero)) fun p => by clear * -; grind)
        rw [add a b fun _ => rfl, add a.neg b.neg fun _ => rfl] at e
        change F (fun p => u p + v p) - F (fun p => -(u p + v p)) = _
        linear_combination (norm := module) e
      map_smul' := fun c ⟨u, a, _⟩ => by
        change F (fun p => c * u p) - F (fun p => -(c * u p)) = c • (F u - F fun p => -u p)
        obtain l | rfl | l := lt_trichotomy c 0
        · have i := smul a (neg_pos.2 l); have j := smul a.neg (neg_pos.2 l)
          simp only [neg_mul, mul_neg, neg_neg] at i j
          rw [i, j]; module
        · simp
        · simp only [← mul_neg, smul a l, smul a.neg l, smul_sub] }
  refine ⟨B, fun u a pos => ?_⟩
  have : B u = F u - F fun p => -u p := LinearMap.congr_fun e ⟨u, a, a.exists_le.imp fun _ => And.right⟩
  rw [this, zero a.neg fun p => neg_nonpos.2 (pos p), sub_zero]; exact h a

namespace IsPart
variable {Λ Λ' : Cycle P →ₗ[ℝ] ℝ} (a : IsPart z u Λ) (h : IsVertical z u)
include a h

theorem nonneg (n : Nef x) : 0 ≤ Λ x := ge_of_tendsto' (a x) fun t => n.nonneg (h.divisor.cut h.convex t) fun _ => le_max_right ..

theorem eq_zero (null : ∀ᶠ p in almost P, z p = 0 → u p = 0) (x) : Λ x = 0 := by
  refine eq_zero_of_poly Λ (fun x m => ?_) (fun x H n c => (h.continuous n c).imp fun C k ε e one K c near =>
    le_of_tendsto (a _).abs ((eventually_ge_atTop 0).mono (k ε e one K c near))) x
  refine tendsto_nhds_unique ((a x).comp tendsto_natCast_atTop_atTop) (tendsto_deg (fun k => h.divisor.cut h.convex k) (fun _ _ => le_max_right ..)
    (fun _ _ l => cut_anti h.fibre_nonneg (Nat.cast_le.2 l)) (null.mono fun p k => ?_) m)
  obtain e | l := (show 0 ≤ z p from h.fibre_nonneg p).eq_or_lt'
  · simp [cut, e, k e]
  · exact tendsto_nhds_of_eventually_eq (((tendsto_natCast_atTop_atTop.atTop_mul_const l).eventually_ge_atTop (u p)).mono fun k l =>
      max_eq_right (sub_nonpos.2 l))

theorem cut_eq (b : IsVertical z v) (l : 0 ≤ t) (n : Nef x) : Λ (cl (cut z t v) * x) = Λ (cl v * x) := by
  obtain ⟨C, k⟩ := h.bound n
  rw [eq_comm, ← sub_eq_zero, ← map_sub, ← sub_mul, ← cl_sub]
  refine abs_nonpos_iff.1 (le_zero_of_small (C := C) fun ε e _ => le_of_tendsto (a _).abs ?_)
  filter_upwards [eventually_ge_atTop 0, (tendsto_id.const_mul_atTop e).eventually_ge_atTop t] with s pos big
  have div := b.divisor.sub (b.cut_mem l).1
  have clipped := (h.divisor.const_mul ε).clip div
  have apart := cl_mul_cl (h.cut_mem pos).1 (div.sub clipped) fun p => (le_total (u p) (s * z p)).imp (by simp [cut]) fun k => by
    have z0 : 0 ≤ z p := h.fibre_nonneg p
    refine sub_eq_zero.2 (clamp_eq_self_of_abs_le (le_trans (b := t * z p) ?_ (by grw [big, ← k, mul_assoc, id]))).symm
    have i := mul_nonneg l z0; have j : 0 ≤ v p := b.nonneg p; clear * - i j; unfold cut; grind
  rw [cl_sub, mul_sub, sub_eq_zero] at apart
  rw [← mul_assoc, apart, mul_assoc]
  exact k s pos ε e.le _ clipped fun p => abs_clip_le (mul_nonneg e.le (h.nonneg p))

theorem le (b : IsPart z v Λ') (k : IsVertical z v) (n : Nef x) : Λ (cl v * x) ≤ Λ' (cl u * x) := by
  obtain ⟨H, dom⟩ := k.divisor
  refine le_of_add_le_add_right (ge_of_tendsto ((a (cl H * x)).const_add _) ((eventually_ge_atTop 0).mono fun s hs => ?_))
  rw [← b.cut_eq k h hs n]
  refine ge_of_tendsto ((b _).add_const _) ((eventually_ge_atTop 0).mono fun t ht => ?_)
  rw [← a.cut_eq h k ht n, mul_left_comm]
  refine le_of_tendsto ((a _).add (a _)) ((eventually_ge_atTop s).mono fun r l => ?_)
  simpa [cl_add, cl_mul, add_mul, mul_add, h.kills (h.cut_mem hs), h.kills (h.cut_mem (hs.trans l))] using
    (n.cons (convex_cut h.convex dom ht)).mono (h.divisor.cut h.convex r) (h.cut_mem hs).1 (cut_anti h.fibre_nonneg l)

end IsPart

def sharp (z : P → ℝ) : Filter P := almost P ⊓ 𝓟 {p | z p = 0}

theorem eventually_sharp {Q : P → Prop} : (∀ᶠ p in sharp z, Q p) ↔ ∀ᶠ p in almost P, z p = 0 → Q p := eventually_inf_principal

theorem IsVertical.exists_local (h : IsVertical z D) : ∃ T : Local (sharp z) D, ∀ u ∈ under D, 0 ≤ u →
    (∀ H : Fin d → P → ℝ, (∀ i, IsPoly (H i)) → T.B u (∏ i, cl (H i)) ≤ 0) → ∀ᶠ p in sharp z, u p = 0 := by
  obtain ⟨B, part⟩ := exists_parts h.convex h.fibre_nonneg
  replace part {u} (k : IsVertical z u) := part u k.divisor k.nonneg
  have split {u} (m : u ∈ under D) : ∃ a b, IsVertical z a ∧ IsVertical z b ∧ a - b = u ∧ ∀ p, (u p ≤ 0 → a p = 0) ∧ (0 ≤ u p → b p = 0) :=
    ⟨_, _, h.of_under (under_of_le m (m.1.max .zero) (by grind)) fun _ => le_max_right ..,
      h.of_under (under_of_le m (m.1.neg.max .zero) (by grind)) fun _ => le_max_right .., by ext; simp, by simp⟩
  refine ⟨⟨B, fun {u x} m pos n => ?_, fun {u x} m pos n => ?_, fun {u v} m m' x => ?_, fun {u v} m div k x => ?_⟩, fun u m pos k => ?_⟩
  · obtain ⟨a, b, i, j, rfl, e⟩ := split m
    simpa [(part j).eq_zero j (eventually_sharp.1 (pos.mono fun p => (e p).2))] using (part i).nonneg i n
  · have i := h.of_under m pos
    exact le_of_tendsto (part i x) ((eventually_ge_atTop 0).mono fun t l => n.mono (i.cut_mem l).1 m.1 fun p => le_of_abs_le (i.abs_cut_le l p))
  · have key {a b} (i : IsVertical z a) (j : IsVertical z b) : B a (cl b * x) = B b (cl a * x) :=
      LinearMap.congr_fun (ext_nef (Λ := B a ∘ₗ .mulLeft ℝ (cl b)) (Λ' := B b ∘ₗ .mulLeft ℝ (cl a)) fun x n =>
        ((part i).le i (part j) j n).antisymm ((part j).le j (part i) i n)) x
    obtain ⟨⟨a, b, i, j, rfl, -⟩, a', b', i', j', rfl, -⟩ := split m, split m'
    simp only [map_sub, sub_mul, LinearMap.sub_apply, key i i', key i j', key j i', key j j']; ring
  · have key {a} (i : IsVertical z a) (e : ∀ p, u p = 0 → a p = 0) : B a (cl v * x) = 0 :=
      tendsto_nhds_unique (part i _) <| tendsto_nhds_of_eventually_eq <| (eventually_ge_atTop 0).mono fun t l => by
        simp [← mul_assoc, cl_mul_cl (i.cut_mem l).1 div fun p => (k p).imp_left fun k => by simpa [e p k] using i.abs_cut_le l p]
    obtain ⟨a, b, i, j, q, e⟩ := split m
    simp [← q, key i fun p k => (e p).1 k.le, key j fun p k => (e p).2 k.ge]
  · refine eventually_sharp.2 ((almost_nonpos (u := fun p => if z p = 0 then u p else 0) fun H q ε e => ?_).mono fun p l e =>
      le_antisymm (by simpa [e] using l) (pos p))
    obtain ⟨t, l⟩ := ((part (h.of_under m pos) _).eventually_lt_const ((k H q).trans_lt e)).exists
    exact ⟨_, m.1.cut h.convex t, fun _ => le_max_right .., fun p => by split <;> simp [cut, *], l.le⟩

end
end FormsAsCovers.Graph
