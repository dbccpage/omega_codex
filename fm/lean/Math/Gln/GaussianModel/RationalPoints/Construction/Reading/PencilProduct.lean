import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.LimitFiltrationRules

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub MeasureTheory Topology
open Filter hiding mem_bot mem_top mem_map mem_comap mem_sup map comap pi ker
open Zeros (Spectrum)
variable {Z : Flow} {S : Spectrum Z} {k : Type} [Field k] {ι κ U : Type} [Finite ι] [Finite κ] [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U]
  {K : Lin} [Ranked K] [Module k K.M] [Linear k K]
  {W : FlatSheaf k U K} {x v : U} {A : K.Sub ι} {B : K.Sub (Fin 2)} {c : k} {a T : ℝ}

def contract (ι : Type) [Finite ι] (c : k) : Matrix ι (ι × Fin 2) k := scalarMatrixOf k fun z i => z (i, 1) - c • z (i, 0)

def expand (ι : Type) [Finite ι] (c : k) : Matrix (ι × Fin 2) ι k := scalarMatrixOf k fun z p => ![1, c] p.2 • z p.1

structure Acts (c : k) (A : K.Sub ι) (B : K.Sub (Fin 2)) : Prop where
  rk_eq : rk B = 1
  inj {z} : z ∈ B → z 1 = c • z 0 → z = 0
  rk_tens : rk (A.tens B) = rk A

omit [Ranked K] in
theorem scalarMap_expand_le (A : K.Sub ι) : A.scalarMap₂ (expand ι c) ≤ A.left _ := scalarMap_le_iff_le_scalarComap.2 fun _ m => by
  rw [mem_scalarComap, expand, act_scalarMatrix_of_formula]; exact mem_left.2 fun _ => A.smul_mem _ m

omit [Ranked K] in
theorem scalarMap_contract_le (A : K.Sub ι) : (A.left _).scalarMap₂ (contract ι c) ≤ A := scalarMap_le_iff_le_scalarComap.2 fun _ m => by
  rw [mem_scalarComap, contract, act_scalarMatrix_of_formula]; exact fun_sub_mem (mem_left.1 m 1) (A.smul_mem c (mem_left.1 m 0))

theorem rk_scalarMap_sup {f : Matrix κ ι k} {Y : K.Sub κ} (h : Y.scalarComap f = ⊥) (A : K.Sub ι) : rk (A.scalarMap₂ f ⊔ Y) = rk A + rk Y := by
  simpa [h] using FlatSheaf.rk_kfibre f A Y

namespace Acts
variable (h : Acts c A B)
include h

theorem right_inf_ker : B.right ι ⊓ scalarKer (contract ι c) = ⊥ := le_bot_iff.1 fun z m => funext fun p => by
  simp [contract, funext_iff, sub_eq_zero] at m; exact congrFun (h.inj (m.1 p.1) (m.2 p.1)) p.2

theorem kcomap_expand : (B.right ι).scalarComap (expand ι c) = ⊥ := le_bot_iff.1 fun z m => funext fun i => by
  simpa [expand] using congrFun (mem_bot.1 (h.right_inf_ker.le (mem_inf.2 ⟨mem_scalarComap.1 m, by simp [expand, contract, funext_iff]⟩))) (i, 0)

theorem rk_sup : rk (A.left _ ⊔ B.right ι) = rk A + rk (B.right ι) := by
  have := rk_sup_add_inf (A.left _) (B.right ι)
  rw [← tens, h.rk_tens, rk_left, Nat.card_fin] at this; push_cast at this; linarith

theorem sup_eq : A.scalarMap₂ (expand ι c) ⊔ B.right ι = A.left _ ⊔ B.right ι :=
  eq_of_le_of_rk_le (sup_le_sup_right (scalarMap_expand_le A) _) (by rw [h.rk_sup, rk_scalarMap_sup h.kcomap_expand])

omit h in
theorem _root_.GaussianFoundations.Points.Construction.FlatSheaf.height_le_scalarMap_sup {f : Matrix κ ι k} {Y : K.Sub κ} (h : Y.scalarComap f = ⊥) (a : W.Fin x A) (y : W.Fin x Y) :
    W.ht x A ≤ W.ht x (A.scalarMap₂ f ⊔ Y) := by
  refine le_of_eq_of_le (congrArg _ (le_antisymm (scalarMap_le_iff_le_scalarComap.1 le_sup_left) fun z m => ?_)) (W.ht_kcomap_le f (by in_class))
  obtain ⟨_, ⟨w, m, rfl⟩, n⟩ := mem_sup_iff_sub.1 (mem_scalarComap.1 m)
  rwa [sub_eq_zero.1 (mem_bot.1 (h.le (show z - w ∈ _ by rwa [mem_scalarComap, act_sub])))]

theorem h0_sup (f : W.Fin x A) (n : W.Neutral x B) (t) : W.h0 x (B.right ι) (A.left _ ⊔ B.right ι) t = W.h0 x ⊥ A t := by
  have := W.fin_of_neutral n
  refine (W.h0_eq_of_bijective (W.isBundleQuotientAlong_bot f) ⟨by in_class, by in_class, le_sup_right⟩ h.sup_eq (by simp [h.kcomap_expand]) ?_ t).1.symm
  simpa [W.ht_of_neutral (Class.right _ n), h.sup_eq] using W.height_le_scalarMap_sup h.kcomap_expand f (by in_class)

theorem h0_tens (f : W.Fin x A) (n : W.Neutral x B) (t) : W.h0 x ⊥ (A.tens B) t = W.h0 x ⊥ A t := by
  have b := W.fin_of_neutral n
  have i : A.tens B ⊓ scalarKer (contract ι c) = ⊥ := by rw [tens, inf_assoc, h.right_inf_ker, inf_bot_eq]
  refine (W.h0_eq_of_bijective (W.isBundleQuotientAlong_bot (by in_class)) (W.isBundleQuotientAlong_bot f) ?_ i ?_ t).1
  · rw [sup_bot_eq]
    exact eq_of_le_of_rk_le ((scalarMap₂_mono _ inf_le_left).trans (scalarMap_contract_le A)) (by simpa [i, h.rk_tens] using (rk_kexact (contract ι c) (A.tens B)).ge)
  · have u := W.height_le_scalarMap_sup h.kcomap_expand f (Class.right _ b)
    have v := W.ht_sup_add_inf (Class.left _ f) (Class.right _ b)
    simp [W.ht_left f, W.ht_of_neutral (Class.right _ n), h.sup_eq, tens] at u v ⊢; linarith

variable {N : Submodule ℝ S.N} [IsProbeSpace N] (G : W.Untwisted x N T) (f : W.Fin x A) (n : W.Neutral x B) (l : a ≤ T)

theorem kcomap_Φ : (G.Φ (B.right ι)).scalarComap (expand ι c) = ⊥ := by rw [← Hom.map_kcomap, h.kcomap_expand]; simp

include f n l

theorem Ψ_sup : (G.Ψ a A).scalarMap₂ (expand ι c) ⊔ G.Ψ a (B.right ι) = G.Ψ a (A.left _ ⊔ B.right ι) := by
  have b := W.fin_of_neutral n
  refine eq_of_le_of_rk_le (sup_le ((G.scalarMap_Psi_le _).trans (G.Ψ_mono (le_sup_of_le_left (scalarMap_expand_le A)))) (G.Ψ_mono le_sup_right))
    (le_of_mul_le_mul_left ?_ G.pos)
  rw [rk_scalarMap_sup (le_bot_iff.1 ((scalarComap_mono _ G.Ψ_le_Φ).trans (h.kcomap_Φ G).le)), mul_add, G.rk_Ψ f l, G.rk_Ψ (by in_class) l,
    G.rk_Ψ (by in_class) l, ← h.h0_sup f n, add_comm]
  exact W.h0_subadd (W.isBundleQuotientAlong_bot (by in_class)) ⟨by in_class, by in_class, le_sup_right⟩ a

theorem rk_Ψ : T * (rk (G.Ψ a (A.left _ ⊔ B.right ι)) - rk (G.Ψ a (B.right ι))) = W.h0 x ⊥ A a := by
  rw [← h.Ψ_sup G f n l, rk_scalarMap_sup (le_bot_iff.1 ((scalarComap_mono _ G.Ψ_le_Φ).trans (h.kcomap_Φ G).le)), add_sub_cancel_right, G.rk_Ψ f l]

variable (m : W.Neutral v A) (g : W.Fin v B)

omit h f l in
include g in
theorem _root_.GaussianFoundations.Points.Construction.fin_Ψ_right (φ) : G.sheaf.Fin (v, φ) (G.Ψ a (B.right ι)) :=
  G.fin_Ψ_of_Γ (G.Γ_eq_Φ (Class.right (κ := ι) _ n) ▸ G.fin_Φ φ (Class.right _ g)) a

include m g

theorem fin_Ψ (φ) : G.sheaf.Fin (v, φ) (G.Ψ a (A.left _ ⊔ B.right ι)) :=
  h.Ψ_sup G f n l ▸ Class.sup _ (Class.kmap _ (G.fin_Ψ_twist φ (G.neutral_Ψ m a).1)) (fin_Ψ_right G n g φ)

theorem twist_le (φ) : G.sheaf.ht (v, φ) (G.Ψ a (B.right ι)) - G.sheaf.ht (v, φ) (G.Ψ a (A.left _ ⊔ B.right ι)) ≤
    G.sheaf.ht (v, 0) (G.Ψ a (B.right ι)) - G.sheaf.ht (v, 0) (G.Ψ a (A.left _ ⊔ B.right ι)) := by
  let Δ := G.sheaf.form (G.Ψ a A) + G.sheaf.form (G.Ψ a (B.right ι)) - G.sheaf.form (G.Ψ a (A.left _ ⊔ B.right ι))
  have p φ := G.fin_Ψ_twist φ (G.neutral_Ψ m a).1
  have q := fin_Ψ_right (ι := ι) (a := a) G n g
  have r := h.fin_Ψ G f n l m g
  have e φ : Δ (v, φ) = G.sheaf.ht (v, φ) (G.Ψ a A) + G.sheaf.ht (v, φ) (G.Ψ a (B.right ι)) - G.sheaf.ht (v, φ) (G.Ψ a (A.left _ ⊔ B.right ι)) := by
    rw [← G.sheaf.form_eq (p φ), ← G.sheaf.form_eq (q φ), ← G.sheaf.form_eq (r φ)]; rfl
  have b φ : 0 ≤ Δ (v, φ) ∧ Δ (v, φ) ≤ W.ht v (B.right ι) := by
    have s := G.fin_Φ φ (Class.right (κ := ι) _ g)
    have u := G.sheaf.ht_sup_add_inf (r φ) s
    have i : G.Ψ a (A.left _ ⊔ B.right ι) ⊓ G.Φ (B.right ι) = G.Ψ a (B.right ι) := by
      rw [← G.Γ_eq_Φ (Class.right _ n), FlatSheaf.Values.Ψ, inf_right_comm, ← G.Γ_inf, inf_eq_right.2 (le_sup_right (b := B.right ι))]; rfl
    rw [i, G.ht_Φ φ (Class.right _ g)] at u
    rw [e]; rw [← h.Ψ_sup G f n l] at u ⊢; rw [sup_assoc, sup_eq_right.2 (G.Ψ_le_Φ (Y := B.right ι))] at u
    constructor <;> linarith [G.sheaf.height_le_scalarMap_sup (h.kcomap_Φ G) (p φ) s, G.sheaf.ht_sup_le (Class.kmap (f := expand ι c) _ (p φ)) (q φ),
      G.sheaf.flatHeight_scalarMap_le (expand ι c) (p φ)]
  have s (t : ℝ) : Δ (v, t • φ) = Δ (v, 0) + 2 * (t * Δ.bil (v, 0) (0, φ)) + t ^ 2 * Δ (0, φ) := by
    rw [show (v, t • φ) = (v, 0) + t • (0, φ) by simp, Form.apply_add, Form.apply_smul, map_smul]; rfl
  have le : Δ (v, φ) ≤ Δ (v, 0) := by
    by_contra! z
    have b t := s t ▸ b (t • φ)
    obtain ⟨t, o, big⟩ := ((eventually_ge_atTop 1).and ((tendsto_id.atTop_mul_const (sub_pos.2 z)).eventually_gt_atTop (W.ht v (B.right ι)))).exists
    have u := s 1
    rw [one_smul] at u; rw [u, id] at big
    nlinarith [mul_le_mul_of_nonneg_left (b t).2 (by linarith : 0 ≤ t + 1), mul_nonneg (sub_nonneg.2 o) (b (-t)).1, (b 0).1, (b 0).2,
      mul_lt_mul_of_pos_left big (by linarith : 0 < t), mul_nonneg (sub_nonneg.2 o) ((b 0).1.trans (b 0).2)]
  rw [e, e, G.sheaf.ht_of_neutral (G.neutral_Ψ m a)] at le; linarith [G.sheaf.ht_nonneg (p φ)]

theorem ht_Ψ_tens : G.sheaf.Fin (v, 0) (G.Ψ a (A.tens B)) ∧
    G.sheaf.ht (v, 0) (G.Ψ a (A.tens B)) ≤ G.sheaf.ht (v, 0) (G.Ψ a (B.right ι)) - G.sheaf.ht (v, 0) (G.Ψ a (A.left _ ⊔ B.right ι)) := by
  have p := G.neutral_Ψ (Class.left (κ := Fin 2) _ m) a
  have q := fin_Ψ_right (ι := ι) (a := a) G n g 0
  have e : G.Ψ a (A.left _) ⊔ G.Ψ a (B.right ι) = G.Ψ a (A.left _ ⊔ B.right ι) := le_antisymm (sup_le (G.Ψ_mono le_sup_left) (G.Ψ_mono le_sup_right)) <| by
    grw [← h.Ψ_sup G f n l, scalarMap_expand_le, G.Ψ_left]
  rw [tens, G.Ψ_inf, ← e]
  exact ⟨Class.inf _ p.1 q, by linarith [G.sheaf.ht_sup_add_inf p.1 q, G.sheaf.ht_of_neutral p]⟩

end Acts
end GaussianFoundations.Points.Construction
