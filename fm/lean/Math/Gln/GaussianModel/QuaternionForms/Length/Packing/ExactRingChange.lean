import Gln.GaussianModel.QuaternionForms.Length.Rank.Lattice

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Function MulOpposite Matrix Submodule Bezout

variable {A C ι κ : Type} [NRing A] [HasRank A] [Bezout A] [Ring C] [Fintype ι] [Fintype κ] {H : Type*} [FunLike H A C] [RingHomClass H A C]
  {X Y : Submodule Aᵐᵒᵖ (ι → A)} {I J : RIdeal A}

theorem Mx.gauge_top_img {G : Gauge Aᵐᵒᵖ} {G' : Gauge Cᵐᵒᵖ} {φ : H} (h : ∀ a, G' ⊤ (img (φ a)) = G ⊤ (img a)) (a : Matrix ι κ A) :
    G' ⊤ (Mx.img (a.map φ)) = G ⊤ (Mx.img a) := by
  classical
  obtain ⟨S, x, s, e⟩ := exists_spread₁ (fg_img a)
  rw [← push_img, e, push_spread, gauge_top_spread s, gauge_top_spread (involution_map s φ), RIdeal.push_img, h]

theorem Mx.exists_of_mem_push {φ : H} {y} (m : y ∈ push φ X) : ∃ a : Matrix ι ι A, Mx.img a ≤ X ∧ y ∈ push φ (Mx.img a) := by
  obtain ⟨Z, d, g, rfl⟩ := exists_directed X
  obtain ⟨_, c⟩ := push_gc (ι := ι) φ
  obtain ⟨s, m⟩ := (mem_iSup_of_directed _ (c.monotone_l.comp d).directed_le).1 (c.l_iSup.le m)
  obtain ⟨a, h⟩ := exists_eq_img (g s)
  exact ⟨a, h ▸ ⟨le_iSup Z s, m⟩⟩

variable {φ : H} (flat : ∀ a, rkOf a = 1 → IsLeftRegular (φ a)) {G : Gauge Aᵐᵒᵖ} {G' : Gauge Cᵐᵒᵖ}
include flat

theorem Bezout.exists_kernel_flat (a : A) : ∃ q, a * q = 0 ∧ ∀ x, φ a * x = 0 → φ q * x = x := by
  obtain ⟨q, i, r, z⟩ := exists_kernel (incl a)
  obtain ⟨b, h⟩ := exists_mul_of_rank (a := incl (1 - q)) (b := incl a) (by rw [← rkOf_eq, rkOf_one_sub i]; simp [r, mul_sub, z])
  obtain ⟨p, j, s, k⟩ := exists_support a
  obtain ⟨_, ⟨u, rfl⟩, w⟩ := exists_unit_of_le (x := incl q) j (by simp [← rkOf_eq, r, s])
  replace z : a * q = 0 := incl_injective (by simpa)
  replace w : q * u * a = 0 := incl_injective (by simpa [← map_mul, mul_assoc, k] using congrArg (· * incl a) w)
  have e : q * (u * a + q) = q := by simp [mul_add, ← mul_assoc, w, i]
  have f : ↑u⁻¹ * (1 - q) * (u * a + q) = a := by simp [mul_assoc, sub_mul, e]
  have t : IsUnit (incl (u * a + q)) := .of_mul_eq_one_right (b * incl (↑u⁻¹ * (1 - q)) + incl q) <| by
    rw [← map_mul, mul_one_sub, z, sub_zero] at h
    rw [add_mul, mul_assoc, ← map_mul, ← map_mul, e, f, ← h]; simp
  refine ⟨q, z, fun x h => flat _ ((rkOf_eq _).trans (isUnit_iff_rank.1 t)) ?_⟩
  beta_reduce; rw [← mul_assoc, ← map_mul]; simp [add_mul, mul_assoc, z, i, h]

theorem push_colon (I : RIdeal A) (a : A) : (I.colon a).push φ = (I.push φ).colon (φ a) := by
  refine le_antisymm ((RIdeal.push_le φ).2 fun x m => by simpa using RIdeal.mem_push φ (RIdeal.mem_colon.1 m)) fun x m => ?_
  obtain ⟨b, m, y, e⟩ := exists_of_mem_push (RIdeal.mem_colon.1 m)
  obtain ⟨d, n, ⟨a, rfl⟩, b, rfl⟩ := exists_dvd (mem_sup_left (self_mem_img a)) (mem_sup_right m)
  obtain ⟨s, n⟩ := mem_img_sup.1 n
  obtain ⟨q, z, h⟩ := exists_kernel_flat flat d
  have k {c} (m : d * c ∈ I) : s * c ∈ I.colon (d * a) := by simpa [sub_mul, mul_assoc] using sub_mem m (RIdeal.mul_mem n c)
  have f : x = φ (1 - s * a) * x + φ (s * b) * y + φ (s * q) * (φ a * x - φ b * y) := by
    rw [map_mul _ s q, mul_assoc _ (φ q), h _ (by simpa [mul_sub, mul_assoc, sub_eq_zero] using e)]
    simp only [map_mul, map_sub, map_one]; noncomm_ring
  rw [f]; refine add_mem (add_mem ?_ ?_) ?_ <;> refine RIdeal.mul_mem (RIdeal.mem_push φ ?_) _
  exacts [by simpa [mul_sub, sub_mul, mul_assoc] using RIdeal.mul_mem n a, k m, k (by simp [z])]

theorem push_inf (I J : RIdeal A) : (I ⊓ J).push φ = I.push φ ⊓ J.push φ := by
  refine ((RIdeal.gc φ).monotone_l.map_inf_le I J).antisymm fun y ⟨p, q⟩ => ?_
  obtain ⟨a, m, x, rfl⟩ := exists_of_mem_push p
  obtain ⟨b, n, y, rfl⟩ := exists_of_mem_push ((push_colon flat J a).ge q)
  simpa [mul_assoc] using RIdeal.mul_mem (RIdeal.mem_push (I := I ⊓ J) φ ⟨RIdeal.mul_mem m b, n⟩) y

theorem gauge_push (h : ∀ a, G' ⊤ (img (φ a)) = G ⊤ (img a)) (f : I.FG) (g : J.FG) : G' (I.push φ) (J.push φ) = G I J := by
  obtain ⟨a, rfl⟩ := exists_eq_img f
  obtain ⟨b, e⟩ := exists_eq_img (I := J.colon a) (fg_comap (DistribSMul.toLinearMap Aᵐᵒᵖ A a) g)
  rw [RIdeal.push_img, G.img_left, G'.img_left, ← push_colon flat, e, RIdeal.push_img, h]

namespace Mx

theorem push_inf (X Y : Submodule Aᵐᵒᵖ (ι → A)) : push φ (X ⊓ Y) = push φ X ⊓ push φ Y := by
  classical
  refine ((push_gc φ).choose_spec.monotone_l.map_inf_le X Y).antisymm fun y ⟨p, q⟩ => ?_
  obtain ⟨⟨a, l, p⟩, b, k, q⟩ := And.intro (exists_of_mem_push p) (exists_of_mem_push q)
  obtain ⟨S, c, d, s, e, f⟩ := exists_spread₂ (fg_img a) (fg_img b)
  rw [e] at l p; rw [f] at k q
  refine push_mono φ (le_inf ((spread_mono inf_le_left).trans l) ((spread_mono inf_le_right).trans k)) ?_
  simp only [push_spread, mem_spread (involution_map s φ), QuaternionForms.push_inf flat] at p q ⊢
  exact fun i => ⟨p i, q i⟩

theorem push_comap (a : Matrix ι κ A) : push φ (X.comap (lin a)) = (push φ X).comap (lin (a.map φ)) := by
  classical
  refine le_antisymm (map_le_iff_le_comap.1 (push_map φ a ▸ push_mono φ (map_comap_le ..))) fun x m => ?_
  obtain ⟨b, l, m⟩ := exists_of_mem_push (mem_comap.1 m)
  obtain ⟨y, e⟩ := (push_img φ b).le m
  refine push_mono φ (X := (Mx.img (fromRows (1 : Matrix κ κ A) a) ⊓ Mx.img (fromBlocks (1 : Matrix κ κ A) 0 0 b)).map (lin (fromCols 1 0))) ?_ ?_
  · rintro _ ⟨_, ⟨⟨u, rfl⟩, w, h⟩, rfl⟩
    exact l ⟨w ∘ .inr, by simpa [fromBlocks_mulVec] using congrArg (· ∘ Sum.inr) h⟩
  rw [push_map, push_inf flat, push_img, push_img]
  exact ⟨_, ⟨⟨x, rfl⟩, Sum.elim x y, by simp_all [fromBlocks_map, fromRows_map, fromBlocks_mulVec]⟩, by simp [fromCols_map, fromRows_map]⟩

theorem gauge_push (h : ∀ a, G' ⊤ (img (φ a)) = G ⊤ (img a)) (f : X.FG) (g : Y.FG) : G' (push φ X) (push φ Y) = G X Y := by
  obtain ⟨a, rfl⟩ := exists_eq_img f
  obtain ⟨b, e⟩ := exists_eq_img (fg_comap (lin a) g)
  rw [push_img, Mx.img, Mx.img, G.range_left, G'.range_left, ← push_comap flat, e, push_img, gauge_top_img h]

end Mx
end QuaternionForms
