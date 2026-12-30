import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Basic
import Gln.GaussianModel.RationalPoints.Scalars.Matrix

noncomputable section
namespace GaussianFoundations.Points.Construction.FlatSheaf
open Lin.Sub Filter Topology
open Zeros (Spectrum)
variable {Z : Flow} {S : Spectrum Z} {k : Type} [Field k] {ι κ : Type} [Finite ι] [Finite κ] {U : Type} [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U]
  {K : Lin} [Ranked K] [Module k K.M] [Linear k K] {W : FlatSheaf k U K} {x v : U} {X Y Y' : K.Sub ι} {A a a' m : ℝ} {N : Submodule ℝ S.N} [IsProbeSpace N]

theorem Safe.mono {m'} (h : W.Safe x A a m Y) (l : a - m ≤ a' - m') (l' : a' + m' ≤ a + m) : W.Safe x A a' m' Y :=
  ⟨h.fin, by linarith [h.le], l'.trans h.le', W.h1_eq_zero (W.isBundleQuotientAlong_bot h.fin) h.h1 l, W.h0_eq_zero (W.isBundleQuotientAlong_top h.fin) h.h0 (by linarith)⟩

theorem safe_of_neutral (n : W.Neutral x Y) (l : m ≤ a) (l' : a + m ≤ A) : W.Safe x A a m Y :=
  ⟨n.1, l, l', W.h1_of_nonneg (W.isBundleQuotientAlong_bot n.1) n (by linarith), W.h0_of_nonpos (W.isBundleQuotientAlong_top n.1) n (by linarith)⟩

namespace Values
variable (G : W.Values N)

@[simp] theorem Ψ_top : G.Ψ a (⊤ : K.Sub ι) = (G.T a).pow ι := by simp [Ψ]
@[simp] theorem Ψ_bot : G.Ψ a (⊥ : K.Sub ι) = ⊥ := by simp [Ψ]
@[gcongr] theorem Ψ_mono (l : X ≤ Y) : G.Ψ a X ≤ G.Ψ a Y := inf_le_inf_right _ (G.Γ.mono l)
theorem Ψ_le_T : G.Ψ a Y ≤ (G.T a).pow ι := inf_le_right
theorem Ψ_prod (Y : K.Sub ι) (X : K.Sub κ) : G.Ψ a (Y.prod X) = (G.Ψ a Y).prod (G.Ψ a X) := by ext; simp [Ψ, and_and_and_comm]
theorem Ψ_pi (Y : κ → K.Sub ι) : G.Ψ a (pi Y) = pi fun j => G.Ψ a (Y j) := by ext; simp [Ψ, forall_and]
theorem Ψ_right (Y : K.Sub ι) : G.Ψ a (Y.right κ) = (G.Ψ a Y).right κ := G.Ψ_pi _
theorem Ψ_left (Y : K.Sub ι) : G.Ψ a (Y.left κ) = (G.Ψ a Y).left κ := by ext; simp [Ψ, forall_and, forall_comm (α := ι)]
theorem Ψ_reindex (e : ι ≃ κ) (Y : K.Sub ι) : G.Ψ a (Y.reindex e) = (G.Ψ a Y).reindex e := by ext; simp [Ψ, ← e.forall_congr_right]

theorem scalarMap_Psi_le (f : Matrix κ ι k) : (G.Ψ a Y).scalarMap₂ f ≤ G.Ψ a (Y.scalarMap₂ f) := by
  rw [scalarMap_le_iff_le_scalarComap, Ψ, Ψ, scalarComap_inf]; exact inf_le_inf (scalarMap_le_iff_le_scalarComap.1 (G.Γ.scalarMap_map_le ..)) (pow_le_scalarComap ..)

@[simp] theorem layer_bot : G.layer a' a (⊥ : K.Sub ι) = (G.T a').pow ι := by simp [layer]
@[gcongr] theorem layer_mono (l : X ≤ Y) : G.layer a' a X ≤ G.layer a' a Y := sup_le_sup_right (inf_le_inf_right _ (G.Λ.mono l)) _
theorem T_le_layer : (G.T a').pow ι ≤ G.layer a' a Y := le_sup_right

theorem fin_twist {X : G.lin.Sub ι} {φ} (h : G.sheaf.Fin (v, 0) X) (h' : G.sheaf.Fin (0, φ) X) : G.sheaf.Fin (v, φ) X := by simpa using G.sheaf.fin_add h h'

end Values

namespace Untwisted
variable (G : W.Untwisted x N A)

theorem subquotient_Phi (φ) (h : W.IsBundleQuotientAlong v Y' Y) : G.sheaf.IsBundleQuotientAlong (v, φ) (G.Φ Y') (G.Φ Y) := ⟨G.fin_Φ φ h.1, G.fin_Φ φ h.2, G.Φ.mono h.3⟩

theorem h1_Φ (φ) (h : W.IsBundleQuotientAlong v Y' Y) : G.sheaf.h1 (v, φ) (G.Φ Y') (G.Φ Y) = W.h1 v Y' Y := funext fun t => by
  simpa using (G.subquotient_Phi φ h).h1_eq_of_h0 (c := 1) (c' := 1) h (by simp [G.h0_Φ φ h.1 h.2 h.3]) (by simp) t

theorem ht_Φ (φ) (h : W.Fin v Y) : G.sheaf.ht (v, φ) (G.Φ Y) = W.ht v Y := by
  have h := W.isBundleQuotientAlong_bot h
  simpa using (G.subquotient_Phi φ h).ht_eq_of_h0 (c := 1) (c' := 1) h (fun _ => by rw [G.h0_Φ φ h.1 h.2 h.3]) (by simp)

theorem neutral_Φ (φ) (h : W.Neutral v Y) : G.sheaf.Neutral (v, φ) (G.Φ Y) :=
  G.sheaf.neutral_iff.2 ⟨G.fin_Φ φ h.1, (G.ht_Φ φ h.1).trans (W.ht_of_neutral h)⟩

theorem slopes_Φ (φ) (h : W.IsBundleQuotientAlong v Y' Y) : G.sheaf.slopes (v, φ) (G.Φ Y') (G.Φ Y) = W.slopes v Y' Y :=
  slopes_eq (m := slopes (W.ev v Y') (W.ev v Y)) (G.subquotient_Phi φ h).ev (integrable_slopes h.ev) fun t => (congrFun (G.h0_Φ φ h.1 h.2 h.3) t).trans (h0_eq_integral h.ev t)

theorem Ψ_inf (X Y : K.Sub ι) : G.Ψ a (X ⊓ Y) = G.Ψ a X ⊓ G.Ψ a Y := by
  unfold Values.Ψ; rw [G.Γ_inf]; exact inf_inf_distrib_right ..

theorem Ψ_kcomap (f : Matrix ι κ k) (Y : K.Sub ι) : G.Ψ a (Y.scalarComap f) = (G.Ψ a Y).scalarComap f ⊓ (G.T a).pow κ := by
  unfold Values.Ψ; rw [G.Sections_scalarComap, scalarComap_inf, inf_assoc, inf_eq_right.2 (pow_le_scalarComap f (G.T a))]

theorem Ψ_inf_kcomap (f : Matrix ι κ k) (X : K.Sub κ) (Y : K.Sub ι) : G.Ψ a (X ⊓ Y.scalarComap f) = G.Ψ a X ⊓ (G.Ψ a Y).scalarComap f := by
  rw [Ψ_inf, Ψ_kcomap, ← inf_assoc, inf_right_comm, inf_eq_left.2 (G.Ψ_le_T (a := a) (Y := X))]

theorem Ψ_inf_T (l : a' ≤ a) : G.Ψ a Y ⊓ (G.T a').pow ι = G.Ψ a' Y := by rw [Values.Ψ, inf_assoc, inf_eq_right.2 (pow_mono (κ := ι) (G.T_mono l))]; rfl
theorem Ψ_le_Ψ (l : a' ≤ a) : G.Ψ a' Y ≤ G.Ψ a Y := G.Ψ_inf_T (Y := Y) l ▸ inf_le_left
theorem Ψ_le_Φ : G.Ψ a Y ≤ G.Φ Y := inf_le_of_left_le (G.Γ_le_Φ Y)

theorem rk_T (l : a ≤ A) : A * rk (G.T a) = max a 0 := by simpa [W.h0_neutral] using G.rk_Ψ (Y := (⊤ : K.Sub Unit)) (Class.top _) l

@[simp] theorem T_top : G.T A = ⊤ := eq_of_le_of_rk_le le_top (le_of_mul_le_mul_left (by simp [G.rk_T]) G.pos)
theorem T_of_nonpos (l : a ≤ 0) : G.T a = ⊥ := by simpa [l, G.pos.ne'] using G.rk_T (l.trans G.pos.le)
@[simp] theorem Ψ_of_nonpos (l : a ≤ 0) : G.Ψ a Y = ⊥ := by simp [Values.Ψ, G.T_of_nonpos l]
theorem Ψ_width : G.Ψ A Y = G.Γ Y := by simp [Values.Ψ]

theorem Γ_eq_Φ (n : W.Neutral x Y) : G.Γ Y = G.Φ Y := by
  simpa [Ψ_width] using G.Ψ_eq n.1 le_rfl (W.h0_of_nonpos (W.isBundleQuotientAlong_top n.1) n (sub_self A).le)

theorem rk_Ψ_eq (h : W.Fin x Y) (l : a ≤ A) (z : W.h1 x ⊥ Y a = 0) : A * rk (G.Ψ a Y) = a * rk Y - W.ht x Y := by
  have := W.h0_sub_h1 (W.isBundleQuotientAlong_bot h) a
  rw [G.rk_Ψ h l]; simp at this; linarith

theorem neutral_Ψ (n : W.Neutral v Y) (a) : G.sheaf.Neutral (v, 0) (G.Ψ a Y) := Class.inf _ (G.neutral_Γ n) (Class.pow _ (G.neutral_T ..))
theorem fin_Ψ_of_Γ {p} (h : G.sheaf.Fin p (G.Γ Y)) (a) : G.sheaf.Fin p (G.Ψ a Y) := Class.inf _ h (Class.pow _ (G.fin_T ..))
theorem fin_Ψ_of_le {p} (h : G.sheaf.Fin p (G.Ψ a Y)) (l : a' ≤ a) : G.sheaf.Fin p (G.Ψ a' Y) := G.Ψ_inf_T (Y := Y) l ▸ Class.inf _ h (Class.pow _ (G.fin_T ..))
theorem fin_Ψ_twist (φ) (h : G.sheaf.Fin (v, 0) (G.Ψ a Y)) : G.sheaf.Fin (v, φ) (G.Ψ a Y) := G.fin_twist h (G.fin_Ψ_of_Γ (G.fin_Γ φ Y) a)

theorem fin_Ψ (φ) (h : W.Fin x Y) (h' : W.Fin v Y) (l : a ≤ A) (z : W.h0 x Y ⊤ (a - A) = 0) : G.sheaf.Fin (v, φ) (G.Ψ a Y) :=
  G.Ψ_eq h l z ▸ Class.inf _ (G.fin_Φ φ h') (Class.pow _ (G.fin_T ..))

theorem layer_le (l : a' ≤ a) : G.layer a' a Y ≤ (G.T a).pow ι := sup_le inf_le_right (pow_mono (G.T_mono l))
theorem Ψ_sup_le : G.Ψ a Y ⊔ (G.T a').pow ι ≤ G.layer a' a Y := sup_le_sup_right (inf_le_inf_right _ (G.Γ_le_Λ Y)) _

theorem rk_Ψ_sup (l : a' ≤ a) : rk (G.Ψ a Y ⊔ (G.T a').pow ι) - rk ((G.T a').pow ι) = rk (G.Ψ a Y) - rk (G.Ψ a' Y) := by
  linarith [G.Ψ_inf_T (Y := Y) l ▸ rk_sup_add_inf (G.Ψ a Y) ((G.T a').pow ι)]

theorem fin_layer (h : W.Fin v Y) : G.sheaf.Fin (v, 0) (G.layer a' a Y) :=
  Class.sup _ (Class.inf _ (G.fin_Λ h) (Class.pow _ (G.fin_T ..))) (Class.pow _ (G.fin_T ..))

theorem subquotient_layer (h : W.IsBundleQuotientAlong v Y' Y) : G.sheaf.IsBundleQuotientAlong (v, 0) (G.layer a' a Y') (G.layer a' a Y) := ⟨G.fin_layer h.1, G.fin_layer h.2, G.layer_mono h.3⟩

@[simp] theorem ht_T : G.sheaf.ht (v, 0) ((G.T a).pow ι) = 0 := G.sheaf.ht_of_neutral (Class.pow _ (G.neutral_T ..))

theorem ht_Ψ_sup_le (h : G.sheaf.Fin (v, 0) (G.Ψ a Y)) (l : a' ≤ a) :
    G.sheaf.ht (v, 0) (G.Ψ a Y ⊔ (G.T a').pow ι) + G.sheaf.ht (v, 0) (G.Ψ a' Y) ≤ G.sheaf.ht (v, 0) (G.Ψ a Y) := by
  simpa [G.Ψ_inf_T l] using G.sheaf.ht_sup_add_inf h (Class.pow _ (G.fin_T _ a'))

variable (p : 0 ≤ a') (l : a' ≤ a) (u : a ≤ A)
include p l u

theorem rk_layer (Y : K.Sub ι) : A * (rk (G.layer a' a Y) - rk ((G.T a').pow ι)) = (a - a') * rk Y := by
  have := rk_sup_add_inf (G.Λ Y ⊓ (G.T a).pow ι) ((G.T a').pow ι)
  rw [inf_assoc, inf_eq_right.2 (pow_mono (κ := ι) (G.T_mono l))] at this
  rw [Values.layer]; linear_combination A * this + G.rk_Λ Y (p.trans l) u - G.rk_Λ Y p (l.trans u)

theorem h1_layer (h : W.IsBundleQuotientAlong v Y' Y) (t : ℝ) : A * G.sheaf.h1 (v, 0) (G.layer a' a Y') (G.layer a' a Y) t = (a - a') * W.h1 v Y' Y t :=
  (G.subquotient_layer h).h1_eq_of_h0 h (G.h0_layer h.1 h.2 h.3 p l u) (by linarith [G.rk_layer p l u Y, G.rk_layer p l u Y']) t

theorem ht_layer (h : W.Fin v Y) : A * G.sheaf.ht (v, 0) (G.layer a' a Y) = (a - a') * W.ht v Y := by
  have h := W.isBundleQuotientAlong_bot h
  simpa using (G.subquotient_layer h).ht_eq_of_h0 h (G.h0_layer h.1 h.2 h.3 p l u) (by simpa using G.rk_layer p l u Y)

theorem neutral_layer (h : W.Neutral v Y) : G.sheaf.Neutral (v, 0) (G.layer a' a Y) :=
  G.sheaf.neutral_iff.2 ⟨G.fin_layer h.1, by simpa [W.ht_of_neutral h, G.pos.ne'] using G.ht_layer p l u h.1⟩

theorem Ψ_sup_eq (h : W.Fin x Y) (z : W.h1 x ⊥ Y a' = 0) : G.Ψ a Y ⊔ (G.T a').pow ι = G.layer a' a Y :=
  eq_of_le_of_rk_le G.Ψ_sup_le <| le_of_mul_le_mul_left (by
    linear_combination G.rk_layer p l u Y - A * G.rk_Ψ_sup (Y := Y) l - G.rk_Ψ_eq h u (W.h1_eq_zero (W.isBundleQuotientAlong_bot h) z l) + G.rk_Ψ_eq h (l.trans u) z) G.pos

theorem layer_exact (f : Matrix κ ι k) (Y : K.Sub ι) : G.layer a' a (Y ⊓ scalarKer f) = G.layer a' a Y ⊓ ((G.T a').pow κ).scalarComap f ∧
    (G.layer a' a Y).scalarMap₂ f ⊔ (G.T a').pow κ = G.layer a' a (Y.scalarMap₂ f) := by
  have m (Y : K.Sub ι) : (G.Λ Y ⊓ (G.T a).pow ι).scalarMap₂ f = G.Λ (Y.scalarMap₂ f) ⊓ (G.T a).pow κ := by
    refine eq_of_le_of_rk_le (le_inf (by grw [inf_le_left]; simp) (scalarMap_le_iff_le_scalarComap.2 (inf_le_of_right_le (pow_le_scalarComap ..)))) (le_of_mul_le_mul_left ?_ G.pos)
    have r := rk_kexact f (G.Λ Y ⊓ (G.T a).pow ι)
    rw [inf_right_comm, show G.Λ Y ⊓ scalarKer f = G.Λ (Y ⊓ scalarKer f) by simp] at r
    have q := p.trans l
    linear_combination G.rk_Λ (Y.scalarMap₂ f) q u + G.rk_Λ (Y ⊓ scalarKer f) q u - G.rk_Λ Y q u - A * r + a * rk_kexact f Y
  have j (Y : K.Sub ι) : (G.layer a' a Y).scalarMap₂ f ⊔ (G.T a').pow κ = G.layer a' a (Y.scalarMap₂ f) := by
    rw [Values.layer, scalarMap_sup, m, sup_assoc, sup_eq_right.2 (scalarMap_le_iff_le_scalarComap.2 (pow_le_scalarComap f (G.T a')))]; rfl
  refine ⟨eq_of_le_of_rk_le (le_inf (G.layer_mono inf_le_left) (scalarMap_le_iff_le_scalarComap.1 ?_)) (le_of_mul_le_mul_left ?_ G.pos), j Y⟩
  · exact le_sup_left.trans ((j _).trans_le ((G.layer_mono (scalarMap_le_iff_le_scalarComap.2 inf_le_right)).trans G.layer_bot.le))
  · have r := rk_kfibre f (G.layer a' a Y) ((G.T a').pow κ)
    rw [j] at r
    linear_combination A * r - (G.rk_layer p l u (Y ⊓ scalarKer f) + G.rk_layer p l u (Y.scalarMap₂ f) - G.rk_layer p l u Y + (a - a') * rk_kexact f Y)

end Untwisted
end GaussianFoundations.Points.Construction.FlatSheaf
