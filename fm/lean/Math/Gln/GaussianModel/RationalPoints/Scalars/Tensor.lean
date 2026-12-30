import Gln.GaussianModel.RationalPoints.Scalars.Maps
import Gln.GaussianModel.Foundations.Sites.Main

noncomputable section
namespace GaussianFoundations
open Lin.Sub Points
open scoped Kronecker
variable {k : Type} [Field k] {ι κ μ ν : Type} [Finite ι] [Finite κ] [Finite μ] [Finite ν] {L : Lin} [Module k L.M] [Linear k L]
  {X : L.Sub ι} {Y Y' : L.Sub κ} {Q Q' : L.Sub Unit} {Φ : L.Sub (ι ⊕ Unit)}

theorem packAlong_act (f : Matrix μ κ k) {x y} (m : Sum.elim x y ∈ packAlong κ Φ) : Sum.elim (act (kroneckerOneRight ι f) x) (act f y) ∈ packAlong μ Φ := by
  refine mem_packAlong.2 fun a => ?_
  convert act_mem f (mem_packAlong.1 m) a using 1
  ext (i | i) <;> simp

theorem IsPacking.pack_kcomap (h : IsPacking Φ) (f : Matrix μ κ k) (X : L.Sub (μ × ι)) :
    pack (packAlong κ Φ) (X.scalarComap (kroneckerOneRight ι f)) = (pack (packAlong μ Φ) X).scalarComap f :=
  (h.along κ).pack_eq fun _ _ m => ((h.along μ).mem_pack_iff (packAlong_act f m)).symm

theorem IsPacking.unpack_scalarMap (h : IsPacking Φ) (f : Matrix μ κ k) (Y : L.Sub κ) :
    unpack (packAlong μ Φ) (Y.scalarMap₂ f) = (unpack (packAlong κ Φ) Y).scalarMap₂ (kroneckerOneRight ι f) :=
  eq_of_forall_ge_iff fun X => by rw [(h.along μ).gc, scalarMap_le_iff_le_scalarComap, scalarMap_le_iff_le_scalarComap, (h.along κ).gc, h.pack_kcomap]

variable [Tensor L] [Siteless k L]

theorem scalarMap_inf_pow (h : Indep X Q) (f : Matrix κ ι k) : (X ⊓ Q.pow ι).scalarMap₂ f = X.scalarMap₂ f ⊓ Q.pow κ := by
  refine eq_of_le_of_rk_le (scalarMap_le_iff_le_scalarComap.2 (inf_le_inf (le_scalarComap_scalarMap f X) (pow_le_scalarComap f Q))) ?_
  have e := rk_kexact f (X ⊓ Q.pow ι)
  rw [inf_right_comm, rk_inf_pow (by indep), rk_inf_pow h, ← rk_kexact f X] at e
  rw [rk_inf_pow (by indep)]; linarith

theorem scalarMap_tensor (h : Indep X Y) (f : Matrix μ ι k) : (X.scalarMap₂ f).tens Y = (X.tens Y).scalarMap₂ (kroneckerOneRight κ f) := by
  refine (eq_of_le_of_rk_le (le_inf ((scalarMap₂_mono _ inf_le_left).trans (by simp)) (scalarMap_le_iff_le_scalarComap.2 (inf_le_right.trans (right_le_scalarComap f Y)))) ?_).symm
  have e := rk_kexact (kroneckerOneRight κ f) (X.tens Y)
  rw [show X.tens Y ⊓ scalarKer (kroneckerOneRight κ f) = (X ⊓ scalarKer f).tens Y by ext; simp [funext_iff]; aesop, rk_tens (by indep), rk_tens h, ← rk_kexact f X] at e
  change rk ((X.scalarMap₂ f).tens Y) ≤ rk ((X.tens Y).scalarMap₂ _)
  rw [rk_tens (by indep)]; linarith

theorem tens_scalarMap (h : Indep X Y) (f : Matrix μ κ k) : X.tens (Y.scalarMap₂ f) = (X.tens Y).scalarMap₂ (kroneckerOneLeft ι f) := by
  refine (eq_of_le_of_rk_le (le_inf (scalarMap_le_iff_le_scalarComap.2 (inf_le_left.trans (left_le_scalarComap f X))) ((scalarMap₂_mono _ inf_le_right).trans (by simp))) ?_).symm
  have e := rk_kexact (kroneckerOneLeft ι f) (X.tens Y)
  rw [show X.tens Y ⊓ scalarKer (kroneckerOneLeft ι f) = X.tens (Y ⊓ scalarKer f) by ext; simp [funext_iff]; grind, rk_tens (by indep), rk_tens h, ← rk_kexact f Y] at e
  change rk (X.tens (Y.scalarMap₂ f)) ≤ rk ((X.tens Y).scalarMap₂ _)
  rw [rk_tens (by indep)]; linarith

theorem scalarMap_tensor_scalarMap (h : Indep X Y) (f : Matrix μ ι k) (g : Matrix ν κ k) : (X.scalarMap₂ f).tens (Y.scalarMap₂ g) = (X.tens Y).scalarMap₂ (f ⊗ₖ g) := by
  rw [scalarMap_tensor (by indep), tens_scalarMap h, kronecker_eq, scalarMap_scalarComp]

omit [Tensor L] [Siteless k L] in
theorem Lin.Sub.scalarComap_sup_of_le {f : Matrix κ ι k} (h : Y ≤ scalarMap₂ f ⊤) (Y' : L.Sub κ) : (Y ⊔ Y').scalarComap f = Y.scalarComap f ⊔ Y'.scalarComap f := by
  refine le_antisymm (fun x m => ?_) ((scalarMap_galoisConnection f).monotone_u.le_map_sup ..)
  obtain ⟨a, ha, b, hb, e⟩ := mem_sup.1 (mem_scalarComap.1 m)
  obtain ⟨a, -, rfl⟩ := mem_scalarMap.1 (h ha)
  exact mem_sup.2 ⟨a, ha, x - a, by simpa [← e], by simp⟩

omit [Tensor L] [Siteless k L] in
private theorem kcomap_sup_aux {f : Matrix κ ι k} {A : L.Sub ι} {B : L.Sub κ} (e : (Y ⊔ B) ⊓ (scalarMap₂ f ⊤ ⊔ B) = Y ⊓ scalarMap₂ f ⊤ ⊔ B)
    (e' : A.scalarMap₂ f = scalarMap₂ f ⊤ ⊓ B) : (Y ⊔ B).scalarComap f = Y.scalarComap f ⊔ A := by
  have : scalarMap₂ f ⊤ ⊓ (Y ⊔ B) = (Y.scalarComap f ⊔ A).scalarMap₂ f := by
    rw [scalarMap_sup, scalarMap_scalarComap, e', inf_comm _ B, ← sup_inf_assoc_of_le _ inf_le_left, inf_comm _ Y, ← e]; order
  rw [← scalarMap_scalarComap] at this
  replace this := congrArg (scalarComap f) this
  rwa [scalarComap_scalarMap, scalarComap_scalarMap, sup_eq_left.2 (scalarComap_mono f bot_le), sup_eq_left.2 (le_sup_of_le_left (scalarComap_mono f bot_le))] at this

theorem kcomap_sup_pow (h : Indep X Q) (f : Matrix ι κ k) : (X ⊔ Q.pow ι).scalarComap f = X.scalarComap f ⊔ Q.pow κ :=
  kcomap_sup_aux (inf_sup_pow h (by indep)).symm (by rw [← scalarMap_inf_pow (by simp), top_inf_eq])

theorem kcomap_left_sup_right (h : Indep X Y) (f : Matrix ι μ k) : (X.left κ ⊔ Y.right ι).scalarComap (kroneckerOneRight κ f) = (X.scalarComap f).left κ ⊔ Y.right μ := by
  have t : scalarMap₂ (kroneckerOneRight κ f) ⊤ = (scalarMap₂ f ⊤ : L.Sub ι).left κ := by simp only [← scalarMap_left_kroneckerOneRight, left_top]
  rw [← scalarComap_kroneckerOneRight]
  refine kcomap_sup_aux ?_ ?_ <;> rw [t]
  · have := layer_tens_inf (Y := ⊤) (X' := scalarMap₂ f ⊤) (by simp) h (by simp) (by indep) le_top
    simpa [sup_comm, left_inf] using this.symm
  · rw [← tens, scalarMap_tensor (by simp)]; simp

theorem kcomap_left_sup_right' (h : Indep X Y) (f : Matrix κ μ k) : (X.left κ ⊔ Y.right ι).scalarComap (kroneckerOneLeft ι f) = X.left μ ⊔ (Y.scalarComap f).right ι := by
  have e {κ : Type} [Finite κ] (Y : L.Sub κ) x : x ∈ X.left κ ⊔ Y.right ι ↔ (fun p : κ × ι => x p.swap) ∈ Y.left ι ⊔ X.right κ := by
    simp only [mem_sup, mem_left, mem_right]
    constructor <;> exact fun ⟨a, ha, b, hb, e⟩ => ⟨fun p => b p.swap, hb, fun p => a p.swap, ha, funext fun p => (add_comm ..).trans (congrFun e p.swap)⟩
  ext x
  rw [mem_scalarComap, e, e, ← kcomap_left_sup_right h.symm]; simp

theorem kcomap_kronecker_sup (h : Indep X Y) (f : Matrix ι μ k) (g : Matrix κ ν k) :
    (X.left κ ⊔ Y.right ι).scalarComap (f ⊗ₖ g) = (X.scalarComap f).left ν ⊔ (Y.scalarComap g).right μ := by
  rw [kronecker_eq, scalarComap_kcomp, kcomap_left_sup_right h, kcomap_left_sup_right' (by indep)]

theorem pow_sup_scalarMap_pow_sup (h : Indep X Q) (f : Matrix κ ι k) : Q'.pow κ ⊔ (Q'.pow ι ⊔ X ⊓ Q.pow ι).scalarMap₂ f = Q'.pow κ ⊔ X.scalarMap₂ f ⊓ Q.pow κ := by
  rw [scalarMap_sup, scalarMap_inf_pow h, ← sup_assoc, sup_eq_left.2 (scalarMap_le_iff_le_scalarComap.2 (pow_le_scalarComap f Q'))]

theorem layer_pow_kcomap (h : Indep X Q') (l : Q' ≤ Q) (f : Matrix ι κ k) :
    (Q'.pow ι ⊔ X ⊓ Q.pow ι).scalarComap f ⊓ Q.pow κ = Q'.pow κ ⊔ X.scalarComap f ⊓ Q.pow κ := by
  rw [← sup_inf_assoc_of_le _ (by gcongr), ← sup_inf_assoc_of_le _ (by gcongr), ← scalarComap_inf_pow, sup_comm, kcomap_sup_pow h, sup_comm]

theorem right_sup_scalarMap_tensor (h : Indep X Y) (f : Matrix μ ι k) : Y'.right μ ⊔ (Y'.right ι ⊔ X.tens Y).scalarMap₂ (kroneckerOneRight κ f) = Y'.right μ ⊔ (X.scalarMap₂ f).tens Y := by
  rw [scalarMap_sup, scalarMap_tensor h, ← sup_assoc, sup_eq_left.2 (scalarMap_le_iff_le_scalarComap.2 (right_le_scalarComap f Y'))]

theorem layer_tens_kcomap (h : Indep X Y') (l : Y' ≤ Y) (f : Matrix ι μ k) :
    (Y'.right ι ⊔ X.tens Y).scalarComap (kroneckerOneRight κ f) ⊓ Y.right μ = Y'.right μ ⊔ (X.scalarComap f).tens Y := by
  rw [tens, tens, ← sup_inf_assoc_of_le _ (by gcongr), ← sup_inf_assoc_of_le _ (by gcongr), scalarComap_inf, inf_assoc,
    inf_eq_right.2 (right_le_scalarComap f Y), sup_comm, kcomap_left_sup_right h, sup_comm]

theorem IsPacking.pack_scalarMap (h : IsPacking Φ) (f : Matrix μ κ k) {X : L.Sub (κ × ι)} (i : Indep X Φ) :
    pack (packAlong μ Φ) (X.scalarMap₂ (kroneckerOneRight ι f)) = (pack (packAlong κ Φ) X).scalarMap₂ f := by
  rw [← (h.along μ).pack_unpack ((pack _ X).scalarMap₂ f), h.unpack_scalarMap, (h.along κ).unpack_pack, scalarMap_inf_pow i.base, (h.along μ).pack_inf_base]

end GaussianFoundations
