import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.SectionAlgebra
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.TwistBounds

noncomputable section
namespace GaussianFoundations.Points.Construction.FlatSheaf.Untwisted
open Lin.Sub Filter Topology
open Zeros (Spectrum)
variable {Z : Flow} {S : Spectrum Z} {k : Type} [Field k] {ι κ : Type} [Finite ι] [Finite κ] {U : Type} [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U]
  {K : Lin} [Ranked K] [Module k K.M] [Linear k K] {W : FlatSheaf k U K} {x v : U} {E Y Y' : K.Sub ι} {A a a' b m s : ℝ} {N : Submodule ℝ S.N} [IsProbeSpace N]
  (G : W.Untwisted x N A)

theorem layer_bound {X : G.lin.Sub ι} (y : W.Fin v Y) (h : ∀ E, W.Fin v E → E ≤ Y → s * rk E - W.ht v E ≤ m) (p : 0 ≤ a') (l : a' ≤ a) (u : a ≤ A)
    (f : G.sheaf.Fin (v, 0) X) (i : (G.T a').pow ι ≤ X) (j : X ≤ G.layer a' a Y) :
    A * (s * (rk X - rk ((G.T a').pow ι)) - G.sheaf.ht (v, 0) X) ≤ (a - a') * m := by
  refine le_of_forall_pos_le_add fun δ q => ?_
  obtain ⟨ε, e, d⟩ := exists_pos_mul_lt q (a - a')
  obtain ⟨b, n, c⟩ := W.price_exists_height_le_add_mul_dist y e
  have := G.descend (Y := Y) (s := s) (b := b + |s|) (m := m + ε) (by positivity) (fun E g => ?_) p l u f i (j.trans (G.layer_le l))
  · rw [excess_eq_zero₂.2 j] at this; linarith
  have r := c _ (Class.sup _ g y)
  rw [dist_comm, dist_of_le le_sup_right, ← exc] at r
  linear_combination r + h _ (Class.inf _ g y) inf_le_right + W.ht_sup_add_inf g y + mul_le_mul_of_nonneg_right (le_abs_self s) (exc_nonneg E Y) - s * excess_eq_rank_sub_rank_inf₂ E Y

theorem peel (f : W.Fin x Y) (y : W.Fin v Y) (g : G.sheaf.Fin (v, 0) (G.Ψ a Y)) (h : ∀ E, W.Fin v E → E ≤ Y → s * rk E - W.ht v E ≤ m)
    (p : 0 ≤ a') (l : a' ≤ a) (u : a ≤ A) :
    A * (G.sheaf.ht (v, 0) (G.Ψ a' Y) - G.sheaf.ht (v, 0) (G.Ψ a Y)) + s * (W.h0 x ⊥ Y a - W.h0 x ⊥ Y a') ≤ (a - a') * m := by
  have := G.layer_bound y h p l u (Class.sup _ g (Class.pow _ (G.fin_T _ a'))) le_sup_right G.Ψ_sup_le
  rw [G.rk_Ψ_sup l] at this
  rw [← G.rk_Ψ f u, ← G.rk_Ψ f (l.trans u)]
  linarith [mul_le_mul_of_nonneg_left (G.ht_Ψ_sup_le g l) G.pos.le]

theorem h1_le (y : W.IsBundleQuotientAlong v Y' Y) (g' : G.sheaf.Fin (v, 0) (G.Ψ a Y')) (g : G.sheaf.Fin (v, 0) (G.Ψ a Y))
    (z : W.h1 v Y' Y s = 0) (t : b ≤ s) (p : 0 ≤ a') (l : a' ≤ a) (u : a ≤ A) :
    (a - a') * W.h1 v Y' Y b ≤ A * G.sheaf.h1 (v, 0) (G.Ψ a Y') (G.Ψ a Y) b +
      (s - b) * ((a - a') * (rk Y - rk Y') - A * exc (G.Ψ a Y) (G.layer a' a Y')) := by
  have q := G.subquotient_layer (a := a) (a' := a') y
  have i : G.sheaf.IsBundleQuotientAlong (v, 0) (G.layer a' a Y') (G.Ψ a Y ⊔ G.layer a' a Y') := ⟨q.1, Class.sup _ g q.1, le_sup_right⟩
  have j : G.sheaf.IsBundleQuotientAlong (v, 0) (G.Ψ a Y ⊔ G.layer a' a Y') (G.layer a' a Y) := ⟨i.2, q.2, sup_le (le_sup_left.trans G.Ψ_sup_le) q.3⟩
  have h₁ := G.sheaf.h1_sup_le ⟨g', g, G.Ψ_mono y.3⟩ q.1 b
  rw [sup_eq_right.2 (le_sup_left.trans G.Ψ_sup_le)] at h₁
  have h₂ : G.sheaf.h1 (v, 0) (G.layer a' a Y') (G.layer a' a Y) s = 0 := by simpa [z, G.pos.ne'] using G.h1_layer p l u y s
  have : G.sheaf.h1 (v, 0) (G.layer a' a Y') (G.layer a' a Y) b ≤
      G.sheaf.h1 (v, 0) (G.Ψ a Y') (G.Ψ a Y) b + (s - b) * (rk (G.layer a' a Y) - rk (G.Ψ a Y ⊔ G.layer a' a Y')) := by
    linarith [G.sheaf.h1_subadd i j b, G.sheaf.h1_quot_le i j s, G.sheaf.h0_sub_h1 j s, G.sheaf.h0_sub_h1 j b, G.sheaf.h0_mono j t]
  rw [← G.h1_layer p l u y, exc]
  linear_combination mul_le_mul_of_nonneg_left this G.pos.le + (s - b) * (G.rk_layer p l u Y - G.rk_layer p l u Y')

include G in
theorem neutral_step (f : W.Fin x Y) (n : W.Neutral v Y) (g : W.Fin x E) (e : W.ev x E = step ⊥ (W.ev x Y) (-s)) (p : 0 ≤ s) (u : s < A) : W.Neutral v E := by
  have q : GaussianFoundations.IsSubbundlePair ⊥ (W.ev x Y) := GaussianFoundations.isSubbundlePair_bot (W.bundle_eval_of_fin f)
  have le : E ≤ Y := ((W.ev x).le_iff g f).1 (e ▸ step_le q _)
  have z : W.h1 x ⊥ E s = 0 := by rw [FlatSheaf.h1, PHom.map_bot, e]; exact (slopesGe_step q _).h1_eq (subquotient_left_step q _) (by simp)
  refine W.neutral_iff_le.2 (W.fin_of_approx fun ε pos => ?_)
  by_contra! c
  have t : Tendsto (fun a : ℝ => -a) (𝓝[>] s) (𝓝[≤] (-s)) := tendsto_neg_nhdsGT.mono_right (nhdsWithin_mono _ Set.Iio_subset_Iic_self)
  obtain ⟨a, r, l, u⟩ := ((((continuous_rk.tendsto _).comp ((tendsto_step q (-s)).comp t)).eventually_lt_const (lt_add_of_pos_right _ pos)).and
    (Ioc_mem_nhdsGT u)).exists
  simp only [Function.comp, ← e, (W.ev x).rk_eq g] at r
  have d : W.h0 x ⊥ Y a - W.h0 x ⊥ Y s < (a - s) * (rk E + ε) := by
    have := h0_add_le q a s
    simp only [FlatSheaf.h0, PHom.map_bot, rk_bot] at this ⊢
    linarith [mul_lt_mul_of_pos_left r (sub_pos.2 l)]
  have o : G.sheaf.Neutral (v, 0) (G.Ψ a Y ⊔ (G.T s).pow ι) := Class.sup _ (G.neutral_Ψ n a) (Class.pow _ (G.neutral_T ..))
  have i : G.layer s a E ≤ G.Ψ a Y ⊔ (G.T s).pow ι := G.Ψ_sup_eq p l.le u g z ▸ sup_le_sup_right (G.Ψ_mono le) _
  have := G.descend (Y := E) (s := 1) (m := rk E - ε) zero_le_two (fun X h => ?_) p l.le u o.1 le_sup_right (sup_le G.Ψ_le_T (pow_mono (G.T_mono l.le)))
  · rw [G.sheaf.ht_of_neutral o, excess_of_ge₂ i] at this
    refine d.not_ge ?_
    linear_combination this - 2 * G.rk_layer p l.le u E + A * G.rk_Ψ_sup (Y := Y) l.le + G.rk_Ψ f u - G.rk_Ψ f (l.le.trans u)
  · have := dist_eq_two_mul_excess X E
    rcases le_total (dist X E) ε with w | w
    · linarith [c X h w, dist_nonneg (x := X) (y := E)]
    · linarith [W.ht_nonneg h]

theorem le_ht_Ψ (f : W.Fin x Y) (y : W.Fin v Y) (g : G.sheaf.Fin (v, 0) (G.Ψ a Y)) (z : W.h1 x ⊥ Y a' = 0) (p : 0 ≤ a') (l : a' ≤ a) (u : a ≤ A) :
    A * G.sheaf.ht (v, 0) (G.Ψ a' Y) + (a - a') * W.ht v Y ≤ A * G.sheaf.ht (v, 0) (G.Ψ a Y) := by
  have := mul_le_mul_of_nonneg_left (G.ht_Ψ_sup_le g l) G.pos.le
  rw [G.Ψ_sup_eq p l u f z] at this; linarith [G.ht_layer p l u y]

structure Onto (v : U) (a' a : ℝ) (Y : K.Sub ι) : Prop where
  nonneg : 0 ≤ a'
  le : a' ≤ a
  le' : a ≤ A
  fin : W.Fin v Y
  fin_Ψ : G.sheaf.Fin (v, 0) (G.Ψ a Y)
  sup_eq : G.Ψ a Y ⊔ (G.T a').pow ι = G.layer a' a Y
  ht_eq : A * G.sheaf.ht (v, 0) (G.Ψ a Y) = A * G.sheaf.ht (v, 0) (G.Ψ a' Y) + (a - a') * W.ht v Y

variable {G} in
theorem Onto.onto_scalarMap (h : G.Onto v a' a Y) (f : Matrix κ ι k) (e : W.ht v Y ≤ W.ht v (Y ⊓ scalarKer f) + W.ht v (Y.scalarMap₂ f))
    (g : G.sheaf.Fin (v, 0) (G.Ψ a (Y.scalarMap₂ f))) : G.Onto v a' a (Y.scalarMap₂ f) := by
  obtain ⟨p, l, u, y, c, s, t⟩ := h
  obtain ⟨i, j⟩ := G.layer_exact p l u f Y
  have o : (G.T a').pow ι ≤ ((G.T a').pow κ).scalarComap f := pow_le_scalarComap ..
  have m : (G.Ψ a Y).scalarMap₂ f ≤ G.Ψ a (Y.scalarMap₂ f) := G.scalarMap_Psi_le f
  rw [← s, scalarMap_sup, sup_assoc, sup_eq_right.2 (scalarMap_le_iff_le_scalarComap.2 o)] at j
  rw [← s, sup_comm, sup_inf_assoc_of_le _ o, sup_comm] at i
  have s' : G.Ψ a (Y.scalarMap₂ f) ⊔ (G.T a').pow κ = G.layer a' a (Y.scalarMap₂ f) := G.Ψ_sup_le.antisymm (j ▸ sup_le_sup_right m _)
  have y' : W.Fin v (Y.scalarMap₂ f) := by in_class
  have h₀ := mul_le_mul_of_nonneg_left (G.ht_Ψ_sup_le g l) G.pos.le
  rw [s'] at h₀
  refine ⟨p, l, u, y', g, s', le_antisymm ?_ (by linarith [G.ht_layer p l u y'])⟩
  have T := G.fin_T (v, 0) a'
  have h₁ := G.sheaf.ht_kfibre f c (G.fin_Ψ_of_le g l)
  have h₂ := G.sheaf.ht_sup_add_inf (x := (v, 0)) (X := G.Ψ a Y ⊓ ((G.T a').pow κ).scalarComap f) (Y := (G.T a').pow ι) (by in_class) (by in_class)
  rw [← i, inf_assoc, inf_eq_right.2 o, G.Ψ_inf_T l, ht_T] at h₂
  have e₁ : G.Ψ a Y ⊓ (G.Ψ a' (Y.scalarMap₂ f)).scalarComap f = G.Ψ a Y ⊓ ((G.T a').pow κ).scalarComap f := by
    rw [← G.Ψ_inf_T l, scalarComap_inf, ← inf_assoc, inf_eq_left.2 (scalarMap_le_iff_le_scalarComap.1 m)]
  have e₂ : (G.Ψ a Y).scalarMap₂ f ⊔ G.Ψ a' (Y.scalarMap₂ f) = G.Ψ a (Y.scalarMap₂ f) := by
    rw [← G.Ψ_inf_T l, inf_comm, ← sup_inf_assoc_of_le _ m, j, ← s', inf_eq_right.2 le_sup_left]
  rw [e₁, e₂] at h₁
  linarith [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) G.pos.le, mul_le_mul_of_nonneg_left e (sub_nonneg.2 l), G.ht_layer p l u y',
    G.ht_layer p l u (show W.Fin v (Y ⊓ scalarKer f) by in_class)]

end GaussianFoundations.Points.Construction.FlatSheaf.Untwisted
