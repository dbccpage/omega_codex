import Gln.GaussianModel.QuaternionForms.Length.Rank.Operator

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Function MulOpposite Submodule
open scoped ENNReal

variable {A C K M N ι : Type} [NRing A] [HasRank A] [Bezout A] [Ring C] [OpField K] [AddCommGroup M] [AddCommGroup N] [Module Aᵐᵒᵖ M] [Module Aᵐᵒᵖ N]
  {X Y : Submodule Aᵐᵒᵖ M} {I : RIdeal A} {x : M} {a b d t e : A}

namespace Bezout

theorem exists_dvd (p : a ∈ I) (q : b ∈ I) : ∃ d ∈ I, d ∣ a ∧ d ∣ b :=
  (exists_row a b).imp fun d h => by simp only [← mem_img, ← img_le, ← h, le_sup_left, le_sup_right]; simp [p, q]

theorem exists_of_mem_push {H : Type*} [FunLike H A C] [RingHomClass H A C] {φ : H} {y} (m : y ∈ I.push φ) : ∃ a ∈ I, φ a ∣ y := by
  induction m using span_induction with
  | mem _ m => exact m.imp fun _ h => ⟨h.1, h.2.dvd⟩
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ p q =>
    obtain ⟨⟨a, m, p⟩, b, n, q⟩ := And.intro p q
    exact (exists_dvd m n).imp fun _ ⟨m, h, k⟩ => ⟨m, ((map_dvd φ h).trans p).add ((map_dvd φ k).trans q)⟩
  | smul _ _ _ p => exact p.imp fun _ h => ⟨h.1, h.2.mul_right _⟩

theorem row_le (x y : A) (h : a ∣ b * t) : rkOf (b * x + a * y) + rkOf t ≤ 1 + rkOf a := by
  obtain ⟨e, -, r, p⟩ := exists_support a
  obtain ⟨z, h⟩ := h
  have s := rank_sylvester (incl ((1 - e) * b)) (incl t)
  rw [← map_mul, mul_assoc, h, ← mul_assoc, one_sub_mul e a, p, sub_self, zero_mul, map_zero, norm_zero] at s
  rw [← r, show b * x + a * y = (1 - e) * b * x + e * (b * x + a * y) by simp [mul_add, sub_mul, ← mul_assoc, ← add_assoc, p]]
  have := norm_add_le (incl ((1 - e) * b * x)) (incl (e * (b * x + a * y)))
  simp only [← map_add, ← rkOf_eq] at this s
  linarith [rkOf_mul_le_left ((1 - e) * b) x, rkOf_mul_le_left e (b * x + a * y)]

theorem exists_le_row (a b : A) : ∃ d ∈ img b ⊔ img a, ∃ t, a ∣ b * t ∧ 1 + rkOf a ≤ rkOf d + rkOf t := by
  obtain ⟨d, m, ⟨b', hb⟩, ha⟩ := exists_dvd (mem_sup_left (self_mem_img b)) (mem_sup_right (self_mem_img a))
  obtain ⟨e, i, r, -, h⟩ := exists_image (incl a)
  obtain ⟨q, -, s, z⟩ := exists_kernel ((1 - incl e) * incl b)
  rw [mul_assoc, one_sub_mul, sub_eq_zero] at z
  obtain ⟨y, k⟩ := h.trans ⟨_, z⟩
  obtain ⟨n, u, p, f⟩ := exists_fraction y
  refine ⟨d, m, q * u, ⟨n, incl_injective (by simp [← f, ← mul_assoc, k])⟩, ?_⟩
  obtain ⟨w, h⟩ := (map_dvd incl ha).trans h
  have := rank_mul_le_left ((1 - incl e) * incl d) (incl b')
  rw [rank_one_sub_mul (IsIdempotentElem.map i incl) h.symm, mul_assoc, ← map_mul, ← hb] at this
  simp only [rkOf_eq (A := A), map_mul, rank_mul_unit p] at r s ⊢
  linarith

open Gauge.Build in
theorem good : Good fun a : Aᵐᵒᵖ => .ofReal (1 - rkOf a.unop) := by
  refine ⟨by simp, fun I b => ?_⟩
  let f := (opLinearEquiv Aᵐᵒᵖ (M := A)).toLinearMap
  obtain ⟨I, rfl⟩ := map_surjective_of_surjective (f := f) op_surjective I
  obtain ⟨b, rfl⟩ : ∃ c, f c = b := op_surjective b
  rw [← Set.image_singleton, ← map_span, ← Submodule.map_sup, show (1 : Aᵐᵒᵖ) = f 1 from rfl]
  simp only [step_map, comap_map_eq_of_injective (f := f) op_injective]
  refine le_antisymm (ENNReal.le_iInf₂_add_iInf₂ fun d m t n => ?_) (le_iInf₂ fun a m => ?_)
  · obtain ⟨x, m⟩ := mem_img_sup.1 m
    obtain ⟨a, m, ⟨y, p⟩, q⟩ := exists_dvd m n
    have := row_le (b := b) (t := t.unop) x y q
    simp [← p] at this
    grw [step_le (a := op a) (by simpa), ← ENNReal.ofReal_add_le]
    exact ENNReal.ofReal_le_ofReal (by rw [unop_op]; linarith)
  · replace m : a.unop ∈ I := by simpa using m
    obtain ⟨d, p, t, q, l⟩ := exists_le_row a.unop b
    grw [step_le (a := op d) (by simpa using! sup_le_sup_left (img_le.2 m) _ p), step_le (a := op t) (RIdeal.mem_of_dvd m q),
      ← ENNReal.ofReal_add (by simp) (by simp)]
    exact ENNReal.ofReal_le_ofReal (by simp only [unop_op]; linarith)

end Bezout
open Bezout

theorem Rk_span (x : M) (Y) : Rk (Aᵐᵒᵖ ∙ x) Y = ⨅ (a : A) (_ : op a • x ∈ Y), .ofReal (1 - rkOf a) := by
  rw [Rk, Gauge.ofFun_def, dite_eq_left good, Gauge.Build.Good.gauge_span, ← op_surjective.iInf_comp]; rfl

theorem Bezout.Rk_span_le (m : op a • x ∈ Y) : Rk (Aᵐᵒᵖ ∙ x) Y ≤ .ofReal (1 - rkOf a) := (Rk_span x Y).trans_le (iInf₂_le a m)
theorem Rk_span_le (x : M) (Y) : Rk (Aᵐᵒᵖ ∙ x) Y ≤ 1 := (Bezout.Rk_span_le (a := 0) (by simp)).trans (by simp)

@[simp] theorem Rk_top_img (a : A) : Rk ⊤ (img a) = .ofReal (1 - rkOf a) := by
  rw [← img_one]
  refine (Bezout.Rk_span_le (by simp)).antisymm ((le_iInf₂ fun b m => ?_).trans (Rk_span ..).ge)
  gcongr; exact rkOf_le_of_dvd (by simpa [mem_img] using m)

@[simp] theorem Rk_top : Rk (⊤ : RIdeal A) ⊥ = 1 := by simpa using Rk_top_img (0 : A)

@[simp] theorem Rk_img (a : A) : Rk (img a) ⊥ = .ofReal (rkOf a) := by
  rw [← ENNReal.add_right_inj (a := Rk ⊤ (img a)) (by simp), Rk.add_of_le le_top bot_le]
  simp [← ENNReal.ofReal_add]

@[simp] theorem Rk_real_img (a : A) : Rk.real (img a) ⊥ = rkOf a := by simp [Gauge.real]
@[simp] theorem Rk_real_top_img (a : A) : Rk.real ⊤ (img a) = 1 - rkOf a := by simp [Gauge.real]

@[simp] theorem Rk_top_pi [Fintype ι] : Rk (⊤ : Submodule Aᵐᵒᵖ (ι → A)) ⊥ = Fintype.card ι := by
  simpa using Rk.pi (fun _ : ι => (⊤ : RIdeal A)) fun _ => ⊥

theorem Rk_ne_top (g : X.FG) (Y) : Rk X Y ≠ ∞ := by
  induction X, g using fg_induction generalizing Y with
  | singleton x => exact ne_top_of_le_ne_top (by simp) (QuaternionForms.Rk_span_le x Y)
  | sup _ _ _ _ p q => simp [Rk.sup_left, p, q]

instance Rk.isFinite [Module.Finite Aᵐᵒᵖ M] : (Rk : Gauge Aᵐᵒᵖ).IsFinite M := ⟨Rk_ne_top Module.Finite.fg_top _⟩

theorem Saturated.mem_of_smul_mem (s : Saturated Y) (r : rkOf a = 1) (m : op a • x ∈ Y) : x ∈ Y :=
  s (by simpa [r] using Bezout.Rk_span_le m) (mem_span_singleton_self x)

omit [Bezout A] in
theorem Saturated.of_injective (s : Saturated (⊥ : Submodule Aᵐᵒᵖ M)) (f : N →ₗ[Aᵐᵒᵖ] M) (i : Injective f) : Saturated (⊥ : Submodule Aᵐᵒᵖ N) :=
  LinearMap.ker_eq_bot.2 i ▸ s.comap f

theorem saturated_bot_pi : Saturated (⊥ : Submodule Aᵐᵒᵖ (ι → A)) := by
  have s : Saturated (⊥ : RIdeal A) := fun I h a m => rkOf_eq_zero.1 <| (rkOf_nonneg a).antisymm' <| by
    simpa [h] using Rk.mono_left (Y := ⊥) (img_le.2 m)
  rw [← LinearMap.iInf_ker_proj]; exact .iInf fun _ => s.comap _

theorem saturated_bot [IsLat A M] : Saturated (⊥ : Submodule Aᵐᵒᵖ M) := by
  obtain ⟨n, -, g, -, i, -⟩ := Module.Finite.exists_comp_eq_id_of_projective Aᵐᵒᵖ M
  exact saturated_bot_pi.of_injective ((opLinearEquiv Aᵐᵒᵖ (M := A)).symm.toLinearMap.compLeft _ ∘ₗ g) (unop_injective.comp_left.comp i)

theorem saturated_of_isLat [IsLat A (M ⧸ Y)] : Saturated Y := by simpa using saturated_bot.comap Y.mkQ

theorem saturated_of_isCompl [IsLat A M] (c : IsCompl X Y) : Saturated X := by
  simpa using (saturated_bot.of_injective _ Y.subtype_injective).comap (Y.projectionOnto X c.symm)

theorem Bezout.img_eq_ker (i : e * e = e) : img e = (DistribSMul.toLinearMap Aᵐᵒᵖ A (1 - e)).ker := by
  ext x; simp [mem_img_idem i, sub_mul, sub_eq_zero, eq_comm (a := x)]

theorem saturated_img (i : e * e = e) : Saturated (img e) := img_eq_ker i ▸ saturated_bot.comap _

theorem Bezout.exists_of_isClosed {J : RIdeal K} (c : IsClosed (J : Set K)) : ∃ z ∈ J, ∀ y ∈ J, z ∣ y := by
  have h z (m : z ∈ J) y (n : y ∈ J) : ∃ x w, z + w ∈ J ∧ ‖z + w‖ = ‖z‖ + ‖w‖ ∧ ‖y - z * x‖ ^ 2 ≤ ‖w‖ := by
    obtain ⟨x, q⟩ := OpField.regular z
    have q' : z * (x * z) = z := by rwa [← mul_assoc]
    obtain ⟨θ, r⟩ := exists_rank_mul (y - z * (x * y)) (1 - x * z)
    refine ⟨x * y, _, add_mem m (RIdeal.mul_mem (RIdeal.mul_mem (sub_mem n (RIdeal.mul_mem m _)) _) _),
      rank_add_of_blocks q ?_ q' ?_, le_of_le_of_eq ?_ r.symm⟩
    · simp [← mul_assoc, mul_sub, q]
    · simp [mul_assoc, one_sub_mul, q']
    rw [sq]; gcongr
    grw [← mul_assoc, ← one_sub_mul, rank_mul_le_left, rank_one_sub (by rw [← mul_assoc, q]), rank_one_sub (by rw [mul_assoc, q']), rank_mul_quasi q,
      rank_quasi_mul q]
  obtain ⟨r, u⟩ := Real.exists_isLUB (s := norm '' (J : Set K)) ⟨_, 0, J.zero_mem, rfl⟩ ⟨1, Set.forall_mem_image.2 fun _ _ => rank_le_one _⟩
  obtain ⟨z, m, rfl⟩ := exists_of_corrections (r := r) c J.zero_mem (c := 1 / 4) (by simp) fun z m => by
    obtain e | l := (u.1 ⟨z, m, rfl⟩).eq_or_lt
    · exact ⟨0, by simpa [e]⟩
    obtain ⟨_, ⟨y, n, rfl⟩, k, -⟩ := u.exists_between (b := (r + ‖z‖) / 2) (by linarith)
    obtain ⟨x, w, p, q, t⟩ := h z m y n
    have : (r - ‖z‖) / 2 ≤ ‖y - z * x‖ := by linarith [norm_sub_norm_le y (z * x), rank_mul_le_left z x]
    exact ⟨w, p, q, by nlinarith⟩
  refine ⟨z, m, fun y n => ?_⟩
  obtain ⟨x, w, p, q, t⟩ := h z m y n
  exact ⟨x, by simpa [sub_eq_zero] using show ‖y - z * x‖ ^ 2 ≤ 0 by linarith [u.1 ⟨_, p, rfl⟩]⟩

theorem saturated_iff_img : Saturated I ↔ ∃ e, e * e = e ∧ I = img e := by
  refine ⟨fun s => ?_, fun ⟨e, i, h⟩ => h ▸ saturated_img i⟩
  obtain ⟨z, m, h⟩ := exists_of_isClosed (I.push incl).isClosed_topologicalClosure
  obtain ⟨e, i, r, p, -⟩ := exists_image z
  refine ⟨e, i, s.eq_of_le (fun a m => ?_) bot_le ?_ (by simp)⟩
  · obtain ⟨y, k⟩ := h _ (subset_closure (RIdeal.mem_push incl m))
    exact (mem_img_idem i).2 (incl_injective (by simp [k, ← mul_assoc, p]))
  rw [Rk_img, r]
  refine closure_minimal (t := {z | .ofReal ‖z‖ ≤ Rk I ⊥}) (fun y m => ?_) (isClosed_le (ENNReal.continuous_ofReal.comp continuous_norm) continuous_const) m
  obtain ⟨a, m, d⟩ := exists_of_mem_push m
  refine le_trans ?_ (Rk.mono_left (img_le.2 m))
  rw [Rk_img, rkOf_eq]; gcongr; exact rkOf_le_of_dvd d

end QuaternionForms
