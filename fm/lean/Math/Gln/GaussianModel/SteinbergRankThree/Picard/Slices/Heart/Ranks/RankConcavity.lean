import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Ranks.Basic
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.StabilityConditions.CutAdditivity

noncomputable section

namespace SteinbergRankThree.Picard.Slices
open CategoryTheory Limits Pretriangulated Triangles Real Set

namespace Angles

variable {C : Type*} [Triangles C] (σ : Angles C) (E : C) {θ η t : ℝ}

private theorem le_div_of_sin {x w : ℝ} (m : η ∈ Ioc 0 1) (p : 0 ≤ x) (h : η ∈ Icc 0 (π / 2) → 2 * sin η * x ≤ w) : x ≤ w / η := by
  have u : η ≤ π / 2 := m.2.trans one_le_pi_div_two
  have l : 1 / 2 ≤ 2 / π := by rw [le_div_iff₀ pi_pos]; linarith [pi_le_four]
  have s : η ≤ 2 * sin η := by nlinarith [mul_le_sin m.1.le u, m.1]
  rw [le_div_iff₀ m.1]
  nlinarith [h ⟨m.1.le, u⟩]

theorem h_le_above_div (m : η ∈ Ioc 0 1) (l : θ + η ≤ t) : σ.h t E ≤ σ.above θ E / η :=
  le_div_of_sin m (σ.h_nonneg t E) (σ.h_le_above E · l)

theorem h_le_below_div (m : η ∈ Ioc 0 1) (l : t + π + η ≤ θ) : σ.h t E ≤ σ.below θ E / η :=
  le_div_of_sin m (σ.h_nonneg t E) (σ.h_le_below E · l)

theorem abs_χ_sub_le_above_div (m : η ∈ Ioc 0 1) (l : θ + η ≤ t) : |σ.χ t E - σ.lin t E| ≤ σ.above θ E / η :=
  le_div_of_sin m (abs_nonneg _) (σ.abs_χ_sub_le_above E · l)

theorem abs_χ_le_below_div (m : η ∈ Ioc 0 1) (l : t + η ≤ θ) : |σ.χ t E| ≤ σ.below θ E / η :=
  le_div_of_sin m (abs_nonneg _) (σ.abs_χ_le_below E · l)

end Angles

variable {T : Type} [Category.{0} T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
  {B X Y : T} {t : Triangle T}

theorem Rank.le_add_comp (ρ : Rank T) (m : t ∈ distTriang T) (f : X ⟶ t.obj₂) : ρ.rk f ≤ ρ.rk (f ≫ t.mor₂) + ρ.rk (𝟙 t.obj₁) := by
  have a := ρ.frobenius f (𝟙 _) t.mor₂
  have b := ρ.comp_le_left (𝟙 _) t.mor₁
  simp only [Category.comp_id, Category.id_comp] at a b
  linarith [ρ.exact m]

theorem Rank.le_comp_add (ρ : Rank T) (m : t ∈ distTriang T) (f : t.obj₂ ⟶ Y) : ρ.rk f ≤ ρ.rk (t.mor₁ ≫ f) + ρ.rk (𝟙 t.obj₃) := by
  have a := ρ.frobenius t.mor₁ (𝟙 _) f
  have b := ρ.comp_le_right t.mor₂ (𝟙 _)
  simp only [Category.comp_id, Category.id_comp] at a b
  linarith [ρ.exact m]

theorem cone_zero : cone (0 : X ⟶ Y) = cls (Y ⊞ X⟦(1 : ℤ)⟧) := by
  obtain ⟨_, _, m⟩ := (distinguished_cocone_triangle (0 : X ⟶ Y)).choose_spec
  obtain ⟨e, -⟩ := exists_iso_binaryBiproduct_of_distTriang _ (rot_of_distTriang _ m) (neg_eq_zero.2 (Functor.map_zero ..))
  exact cls_eq.2 ⟨e⟩

variable [IsTriangulated T]

theorem tri_biprod (X Y : T) : Tri (cls X) (cls (X ⊞ Y)) (cls Y) := tri_of_mem (binaryBiproductTriangle_distinguished X Y)

theorem tri_biprod_left (B : T) {Q : Cls T} (h : Tri (cls X) (cls Y) Q) : Tri (cls (X ⊞ B)) (cls (B ⊞ Y)) Q := by
  obtain ⟨t, m, a, b, rfl⟩ := h
  obtain ⟨f, _, _, n⟩ := exists_triangle m a b rfl
  have e : cone (biprod.desc (biprod.inl (X := B)) (f ≫ biprod.inr)) = cone ((f ≫ biprod.inr (X := B)) ≫ biprod.snd) :=
    cone_desc (binaryBiproductTriangle_distinguished B Y) (f ≫ biprod.inr)
  rw [Category.assoc, biprod.inr_snd, Category.comp_id] at e
  rw [cls_eq.2 ⟨biprod.braiding X B⟩, ← show _ = cls t.obj₃ from e.trans (cone_eq n)]
  exact tri_cone _

namespace Angles.HasCuts

variable {σ : Angles (Cls T)} (H : σ.HasCuts) {a b c β η : ℝ}
include H

theorem exists_cut_triangle (X : T) (θ : ℝ) {ε : ℝ} (p : 0 < ε) : ∃ (A Q : T) (i : A ⟶ X) (p : X ⟶ Q) (w : Q ⟶ A⟦(1 : ℤ)⟧),
    (Triangle.mk i p w ∈ distTriang T) ∧ σ.IsCut θ ε (cls A) (cls X) (cls Q) := by
  obtain ⟨⟨A⟩, ⟨Q⟩, C⟩ := H.exists_isCut (cls X) θ p
  obtain ⟨_, m, a, b, c⟩ := C.tri
  obtain ⟨i, p, w, n⟩ := exists_triangle m a b c
  exact ⟨A, Q, i, p, w, n, C⟩

theorem χ_biprod (θ : ℝ) (X Y : T) : σ.χ θ (cls (X ⊞ Y)) = σ.χ θ (cls X) + σ.χ θ (cls Y) := by
  refine (σ.χ_le (tri_biprod X Y) θ).antisymm (le_of_forall_pos_le_add fun ε p => ?_)
  obtain ⟨A, Q, -, -, -, -, C⟩ := H.exists_cut_triangle X θ (ε := ε / 8) (by positivity)
  obtain ⟨A', Q', -, -, -, -, D⟩ := H.exists_cut_triangle Y θ (ε := ε / 8) (by positivity)
  obtain ⟨R, S, U⟩ := Triangles.assoc (tri_biprod_left A' C.tri) (tri_biprod_left X D.tri)
  have V := tri_biprod A A'
  have a := σ.abs_χ_sub_le_above_div (cls (A ⊞ A')) (θ := θ) (t := θ + π) ⟨one_pos, le_rfl⟩ (by linarith [two_le_pi])
  have b := σ.abs_χ_le_below_div R (θ := θ) (t := θ - π) ⟨one_pos, le_rfl⟩ (by linarith [two_le_pi])
  linarith [σ.lin_le S θ, σ.lin_add V θ, σ.above_le V θ, σ.below_le U θ, C.above_le, D.above_le, C.below_le, D.below_le, σ.χ_le C.tri θ,
    σ.χ_le D.tri θ, le_of_abs_le (C.left le_rfl), le_of_abs_le (D.left le_rfl), le_of_abs_le (C.right le_rfl), le_of_abs_le (D.right le_rfl)]

def rank (s : ℝ) : Rank T where
  rk {X Y} f := σ.χ s (cls Y) + σ.χ (s + π) (cls X) - σ.χ s (cone f)
  nonneg f := sub_nonneg.2 (σ.χ_shift .. ▸ σ.χ_le (tri_cone f).next s)
  exact {t} m := by
    rw [cone_eq m, show cone t.mor₂ = shift (cls t.obj₁) from cone_eq (rot_of_distTriang _ m),
      show cone (𝟙 t.obj₂) = zero from cone_eq (contractible_distinguished _), σ.χ_zero, σ.χ_shift]
    ring
  rk_zero {X Y} := by rw [cone_zero, H.χ_biprod, ← σ.χ_shift]; exact sub_self _
  rk_desc m g := by rw [cone_desc m, H.χ_biprod, cone_eq m]; ring

theorem rank_id (s : ℝ) (X : T) : (H.rank s).rk (𝟙 X) = σ.h s (cls X) := by
  simp only [rank]
  rw [show cone (𝟙 X) = zero from cone_eq (contractible_distinguished _), σ.χ_zero, sub_zero, h]

theorem rank_id_le (s : ℝ) (f : X ⟶ Y) : (H.rank s).rk (𝟙 X) ≤ (H.rank s).rk f + σ.h (s - π) (cone f) := by
  obtain ⟨K, _, _, m⟩ := distinguished_cocone_triangle₁ f
  rw [show cone f = shift (cls K) from cone_eq (rot_of_distTriang _ m), h_shift, sub_add_cancel, ← H.rank_id]
  simpa using (H.rank s).le_add_comp m (𝟙 X)

theorem rank_concave (f : X ⟶ Y) {d e : ℝ} (l : a ≤ b) (u : b ≤ c) (v : c ≤ a + π) (x : ∀ s, a + π ≤ s → |σ.χ s (cls X) - σ.lin s (cls X)| ≤ d)
    (y : ∀ s ≤ c, |σ.χ s (cls Y)| ≤ e) :
    sin (c - b) * (H.rank a).rk f + sin (b - a) * (H.rank c).rk f ≤ sin (c - a) * (H.rank b).rk f + 3 * (d + e) := by
  have k (w s) (l : a ≤ s) (u : s ≤ c) : |sin w * ((H.rank s).rk f + σ.lin s (cls X) + σ.χ s (cone f))| ≤ d + e := by
    refine (abs_mul ..).trans_le ((mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one w)).trans ?_)
    convert (abs_add_le _ _).trans (add_le_add (x (s + π) (by linarith)) (y s u)) using 2
    simp only [rank, lin_add_pi]
    ring
  linarith [(abs_le.1 (k (c - b) a le_rfl (l.trans u))).2, (abs_le.1 (k (b - a) c (l.trans u) le_rfl)).2, (abs_le.1 (k (c - a) b l u)).1,
    σ.convex (cone f) l u v, σ.lin_three (cls X) a b c]

theorem rank_low (f : X ⟶ Y) (l : a ≤ b) (u : b ≤ c) (v : c ≤ a + π) (m : η ∈ Ioc 0 1) (w : β + η ≤ a + π) :
    sin (b - a) * (H.rank c).rk f ≤ sin (c - a) * (H.rank b).rk f + 3 * (σ.above β (cls X) / η) := by
  refine le_of_forall_pos_le_add fun ε p => ?_
  obtain ⟨A, Q, _, q, _, n, C⟩ := H.exists_cut_triangle Y c (ε := ε / 5) (by positivity)
  have k := H.rank_concave (f ≫ q) l u v (fun s h => σ.abs_χ_sub_le_above_div _ m (w.trans h)) fun _ => C.right
  have r : (H.rank c).rk f ≤ (H.rank c).rk (f ≫ q) + 2 * ε / 5 := ((H.rank c).le_add_comp n f).trans <| add_le_add le_rfl <| by
    refine (H.rank_id c A).trans_le ?_
    rw [h]
    linarith [le_of_abs_le (C.left le_rfl), le_of_abs_le (C.left (le_add_of_nonneg_right pi_nonneg)), σ.lin_add_pi c (cls A)]
  have s₁ : 0 ≤ sin (b - a) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have s₂ : 0 ≤ sin (c - a) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have s₃ : 0 ≤ sin (c - b) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  linarith [mul_le_mul_of_nonneg_left r s₁, mul_le_mul_of_nonneg_left ((H.rank b).comp_le_left f q) s₂, mul_nonneg s₃ ((H.rank a).nonneg (f ≫ q)),
    mul_le_of_le_one_left p.le (sin_le_one (b - a))]

theorem rank_high (f : X ⟶ Y) (l : a ≤ b) (u : b ≤ c) (v : c ≤ a + π) (m : η ∈ Ioc 0 1) (w : c + η ≤ β) :
    sin (c - b) * (H.rank a).rk f ≤ sin (c - a) * (H.rank b).rk f + 3 * (σ.below β (cls Y) / η) := by
  refine le_of_forall_pos_le_add fun ε p => ?_
  obtain ⟨A, Q, i, _, _, n, C⟩ := H.exists_cut_triangle X (a + π) (ε := ε / 5) (by positivity)
  have k := H.rank_concave (i ≫ f) l u v (fun _ => C.left) fun s h => σ.abs_χ_le_below_div _ m (θ := β) (by linarith)
  have r : (H.rank a).rk f ≤ (H.rank a).rk (i ≫ f) + 2 * ε / 5 := ((H.rank a).le_comp_add n f).trans <| add_le_add le_rfl <| by
    refine (H.rank_id a Q).trans_le ?_
    rw [h]
    linarith [le_of_abs_le (C.right le_rfl), le_of_abs_le (C.right (le_add_of_nonneg_right pi_nonneg))]
  have s₁ : 0 ≤ sin (b - a) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have s₂ : 0 ≤ sin (c - a) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have s₃ : 0 ≤ sin (c - b) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  linarith [mul_le_mul_of_nonneg_left r s₃, mul_le_mul_of_nonneg_left ((H.rank b).comp_le_right i f) s₂, mul_nonneg s₁ ((H.rank c).nonneg (i ≫ f)),
    mul_le_of_le_one_left p.le (sin_le_one (c - b))]

end Angles.HasCuts

end SteinbergRankThree.Picard.Slices
