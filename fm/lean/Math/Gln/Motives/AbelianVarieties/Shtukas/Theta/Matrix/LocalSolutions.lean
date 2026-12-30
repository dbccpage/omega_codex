import Gln.Motives.AbelianVarieties.Model.Matrix.ActionOnReductions
import Gln.Motives.AbelianVarieties.Shtukas.Model.ReductionsAnyDepth
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Theta.Mx
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter
open GaussianFoundations (Lin Sheaves Places On rk exc rk_mono)
open GaussianFoundations.Motives (Loc redAt)
open GaussianFoundations.Lin.Sub (mem_inf mem_pow mem_finsetInf)
open GaussianFoundations.Lin.Map (mem_preimage mem_image)

variable {L : Lin} [GaussianFoundations.World L] [Sheaves L] [Places L] {Zn : ModelOverPrimes.Zones L} {S : ModelOverPrimes.Sites Zn.D} (M : ModelOverPrimes.Mx Zn) (ω : ModelOverPrimes.Site S)
  {X : Space} {κ : Type} [Fintype κ] {Δ : ℝ}

def Cond.act (Δ : ℝ) (C : Cond X) : (Loc ω.v (Δ * ω.ord)).Map X.ι C.Y.ι := Mx.act M ω Δ fun D => C.mat D * scal X (unif ω.pri C.fee) D

def Cond.cut (C : Cond X) (U : (Loc ω.v (Δ * ω.ord)).Sub Unit) : (Loc ω.v (Δ * ω.ord)).Sub X.ι :=
  (C.act M ω Δ).preimage (amb M ω Δ C.Y ⊓ U.pow _)

def solutions (C : κ → Cond X) (U : κ → (Loc ω.v (Δ * ω.ord)).Sub Unit) : (Loc ω.v (Δ * ω.ord)).Sub X.ι :=
  amb M ω Δ X ⊓ Finset.univ.inf fun c => (C c).cut M ω (U c)

def sol (C : κ → Cond X) (U : κ → (Loc ω.v (Δ * ω.ord)).Sub Unit) : ℝ := rk (solutions M ω C U)

namespace Loc
variable (C : κ → Cond X) (U V : κ → (Loc ω.v (Δ * ω.ord)).Sub Unit)

theorem mem_solutions (p : 0 < Δ) {x} : x ∈ solutions M ω C U ↔ x ∈ amb M ω Δ X ∧ ∀ c i, (fun _ => (C c).act M ω Δ x i) ∈ U c := by
  simp only [solutions, Cond.cut, mem_inf, mem_finsetInf, mem_preimage, mem_pow, Finset.mem_univ, true_implies]
  exact and_congr_right fun _ => forall_congr' fun c => and_iff_right (act_mem_ambient M ω p _ x)

theorem cond_act_eq_act_mat {C : Cond X} (h : C.fee = 0) : C.act M ω Δ = act M ω Δ C.mat := by
  simp only [Cond.act, h, unif_zero, scal, Pi.one_apply, one_smul, Matrix.mul_one]

theorem rk_amb_inf_pow_eq_dim_mul_rk (Y : Space) {U : (Loc ω.v (Δ * ω.ord)).Sub Unit} (u : On M.sitesᶜ U) : rk (amb M ω Δ Y ⊓ U.pow _) = Y.dim M.ultra * rk U := by
  rw [GaussianFoundations.Motives.rk_redAt_inf_pow u (by simpa using on_sites_object M Y), rank_object_eq_dim, mul_comm]

theorem sol_le_dim : sol M ω C U ≤ X.dim M.ultra := (rk_mono inf_le_left).trans_eq (rank_amb_eq_dim M ω X)

theorem sol_top (p : 0 < Δ) : sol (Δ := Δ) M ω C (fun _ => ⊤) = X.dim M.ultra :=
  (sol_le_dim ..).antisymm ((rank_amb_eq_dim M ω X).ge.trans (rk_mono fun _ m => (mem_solutions M ω C _ p).2 ⟨m, fun _ _ => trivial⟩))

theorem sol_option (p : 0 < Δ) (C : Option κ → Cond X) (U : Option κ → (Loc ω.v (Δ * ω.ord)).Sub Unit) (h : U none = ⊤) :
    sol M ω C U = sol M ω (C ∘ some) (U ∘ some) := by
  refine congrArg rk (Lin.Sub.ext fun x => ?_)
  simp only [mem_solutions M ω _ _ p, Option.forall, h, Lin.Sub.mem_top, implies_true, true_and]
  rfl

theorem excess_cut_le_dim_mul (C : Cond X) {U V : (Loc ω.v (Δ * ω.ord)).Sub Unit} (u : On M.sitesᶜ U) (v : On M.sitesᶜ V) :
    exc (C.cut M ω U) (C.cut M ω V) ≤ C.Y.dim M.ultra * (rk U - rk (U ⊓ V)) := by
  refine (Lin.Map.excess_preimage_le₄ ..).trans ?_
  rw [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, mul_sub, ← rk_amb_inf_pow_eq_dim_mul_rk M ω _ u, ← rk_amb_inf_pow_eq_dim_mul_rk M ω _ ((On _).inf u v)]
  refine sub_le_sub_left (rk_mono fun x => ?_) _
  simp +contextual only [mem_inf, mem_pow, implies_true, and_self]

theorem sol_lip (u : ∀ c, On M.sitesᶜ (U c)) (v : ∀ c, On M.sitesᶜ (V c)) :
    sol M ω C U ≤ sol M ω C V + ∑ c, (C c).Y.dim M.ultra * (rk (U c) - rk (U c ⊓ V c)) := by
  refine (GaussianFoundations.rk_le_rk_add_excess _ _).trans (add_le_add le_rfl ((GaussianFoundations.excess_inf_inf ..).trans ?_))
  rw [GaussianFoundations.excess_self₃, zero_add]
  induction (Finset.univ : Finset κ) using Finset.cons_induction with
  | empty => simp
  | cons a s h ih =>
    rw [Finset.inf_cons, Finset.inf_cons, Finset.sum_cons]
    exact (GaussianFoundations.excess_inf_inf ..).trans (add_le_add (excess_cut_le_dim_mul M ω _ (u a) (v a)) ih)

theorem solutions_mono (p : 0 < Δ) {U V : κ → (Loc ω.v (Δ * ω.ord)).Sub Unit} (h : ∀ c, U c ≤ V c) :
    solutions M ω C U ≤ solutions M ω C V := fun x m => by
  rw [mem_solutions M ω C _ p] at m ⊢
  exact ⟨m.1, fun c i => h c (m.2 c i)⟩

theorem sol_add_le (p : 0 < Δ) : sol M ω C U + sol M ω C V ≤ sol M ω C (fun c => U c ⊓ V c) + sol M ω C fun c => U c ⊔ V c := by
  refine (GaussianFoundations.rk_sup_add_inf _ _).ge.trans ((add_comm ..).trans_le (add_le_add (rk_mono fun x m => ?_) (rk_mono ?_)))
  · simp only [mem_inf, mem_solutions M ω C _ p] at m ⊢
    exact ⟨m.1.1, fun c i => ⟨m.1.2 c i, m.2.2 c i⟩⟩
  · exact sup_le (solutions_mono M ω C p fun _ => le_sup_left) (solutions_mono M ω C p fun _ => le_sup_right)

theorem sol_le_of_id (p : 0 < Δ) {c} (h : C c = .id X) (u : On M.sitesᶜ (U c)) : sol M ω C U ≤ X.dim M.ultra * rk (U c) := by
  rw [← rk_amb_inf_pow_eq_dim_mul_rk M ω X u]
  refine rk_mono fun x m => ?_
  have k : x ∈ (C c).cut M ω (U c) := mem_finsetInf.1 m.2 c (Finset.mem_univ c)
  rw [h, Cond.cut, mem_preimage, cond_act_eq_act_mat M ω rfl] at k
  exact act_one M ω p m.1 ▸ k

theorem sol_transfer (p : 0 < Δ) {X' X₀ : Space} {κ' : Type} [Fintype κ'] {C : κ → Cond X} {C' : κ' → Cond X'}
    {P : κ → L.Sub Unit} {P' : κ' → L.Sub Unit} (o : ∀ c, On M.sitesᶜ (P c)) {t : ℝ} (Θ : Mat X' X) (N : ∀ c c', Mat (C' c').Y (C c).Y)
    (l : Mat X X₀) (r : Mat X₀ X')
    (hC : ∀ c, (C c).Small ω.pri) (hC' : ∀ c', (C' c').fee = 0 ∧ (C' c').Small ω.pri) (hΘ : Small ω.pri 0 Θ)
    (hN : ∀ c c', Small ω.pri (C c).fee (N c c')) (hP : ∀ c c', P' c' ≤ P c ∨ N c c' = 0)
    (err : ∀ c, Small ω.pri ((C c).fee - Δ) fun D => (C c).mat D * Θ D - ∑ c', N c c' D * (C' c').mat D)
    (ht : 0 ≤ t) (hl : Small ω.pri t l) (hr : Small ω.pri 0 r) (inv : ∀ᶠ D in atTop, l D * Θ D * r D = 1) :
    sol (Δ := Δ) M ω C' (fun c => redAt _ _ (P' c)) ≤
      sol (Δ := Δ) M ω C (fun c => redAt _ _ (P c)) + X'.dim M.ultra - (1 - t / Δ) * X₀.dim M.ultra := by
  unfold sol
  set T := solutions (Δ := Δ) M ω C' fun c => redAt _ _ (P' c)
  have s' (c') : Small ω.pri 0 (C' c').mat := (hC' c').2.mono (hC' c').1.le
  have into : (act M ω Δ Θ).image T ≤ solutions M ω C fun c => redAt _ _ (P c) := by
    refine Lin.Map.image_le_iff.2 fun x m => mem_preimage.2 ((mem_solutions M ω C _ p).2 ⟨act_mem_ambient M ω p _ _, fun c => mem_pow.1 ?_⟩)
    have e := (err c).unif (C c).fee
    rw [sub_sub_cancel_left] at e
    rw [Cond.act, ← Lin.Map.comp_apply, ← act_mul M ω p (hC c).unif_self hΘ,
      act_congr M ω p (A' := fun D => ∑ c', N c c' D * scal (C' c').Y (unif ω.pri (C c).fee) D * (C' c').mat D) ((hC c).unif_self.mul_zero hΘ)
        (e.congr (.of_forall fun D => by simp [scal, smul_sub, Finset.smul_sum])),
      act_sum M ω p _ (A := fun c' D => N c c' D * scal (C' c').Y (unif ω.pri (C c).fee) D * (C' c').mat D)
        fun c' => (hN c c').unif_self.mul_zero (s' c'), Lin.Map.sum_apply]
    refine sum_mem fun c' _ => ?_
    rcases hP c c' with h | h
    · rw [act_mul M ω p (hN c c').unif_self (s' c'), Lin.Map.comp_apply, ← cond_act_eq_act_mat M ω (hC' c').1]
      exact act_mem_pow M ω p (o c) _ (mem_pow.2 fun i => (redAt _ _).mono h (((mem_solutions M ω C' _ p).1 m).2 c' i))
    · simp only [h, Pi.zero_apply, Matrix.zero_mul]
      rw [show act M ω Δ (fun _ => 0 : Mat X' (C c).Y) = 0 from act_zero M ω p]
      exact zero_mem _
  have rank : (1 - t / Δ) * X₀.dim M.ultra ≤ rk ((act M ω Δ Θ).image (amb M ω Δ X')) := by
    rcases le_total Δ t with h | h
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ((one_le_div p).2 h)) (X₀.dim_nonneg _)).trans (GaussianFoundations.rk_nonneg _)
    rw [← rk_unif M ω p ht h, act_congr M ω p (A' := fun D => l D * scal X (unif ω.pri t) D * (Θ D * r D))
      ((small_unif ..).mono (by linarith)) (.of_eq_zero (inv.mono fun D e => by simp [scal, ← Matrix.mul_assoc, e])),
      act_mul M ω p hl.unif_self (hΘ.mul_zero hr), act_mul M ω p hΘ hr, Lin.Map.image_comp, Lin.Map.image_comp]
    exact (Lin.Map.rk_image_le ..).trans (rk_mono (Lin.Map.image_mono _
      (Lin.Map.image_le_iff.2 fun x _ => mem_preimage.2 (act_mem_ambient M ω p _ _))))
  have a := (act M ω Δ Θ).rk_exact T
  have b := (act M ω Δ Θ).rk_exact (amb M ω Δ X')
  have c : rk (T ⊓ (act M ω Δ Θ).ker) ≤ rk (amb M ω Δ X' ⊓ (act M ω Δ Θ).ker) := rk_mono (inf_le_inf_right _ inf_le_left)
  have d := rk_mono into
  rw [rank_amb_eq_dim] at b
  linarith

theorem on_expr {K : Type} {f : K → L.Sub Unit} {T : Set GaussianFoundations.Site} (o : ∀ x, On T (f x)) (P : Formula K) :
    On T (ω.expr Δ (Model.rename f P)) := by
  induction P with
  | var a => exact GaussianFoundations.Motives.on_redAt (o a)
  | inf _ _ a b => exact (On T).inf a b
  | sup _ _ a b => exact (On T).sup a b

theorem expr_top {K : Type} [CompleteLattice K] [GaussianFoundations.RankLattice K] [CompleteSpace K] {f : K → L.Sub Unit} (h : f ⊤ = ⊤) : ω.expr Δ (Model.rename f (.var ⊤)) = ⊤ :=
  (congrArg (redAt ω.v (Δ * ω.ord) ·) h).trans (GaussianFoundations.Lax.map_top _)

end Loc

open Loc in
def solver {K : Type} [CompleteLattice K] [GaussianFoundations.RankLattice K] [CompleteSpace K] {f : GaussianFoundations.Flag.Map K (L.Sub Unit)} (g : GaussianFoundations.Flag.Map.IsSpec f) (o : ∀ x, On M.sitesᶜ (f x)) (ω : ModelOverPrimes.Site S) (p : 0 < Δ)
    {sh : Formula K → ℝ} {v : AlgebraicPrime} (hs : ∀ P, sh P = ω.share Δ (Model.rename f P)) (hv : v = ω.pri) : MatrixConditionReduction K sh M.ultra v Δ where
  sol C P := sol M ω C fun c => ω.expr Δ (Model.rename f (P c))
  le_atTop := M.le_atTop
  pos := p
  nonneg _ _ := GaussianFoundations.rk_nonneg _
  le_dim C _ := sol_le_dim M ω C _
  top C := by simp only [expr_top ω f.top, sol_top M ω C p]
  lip C P Q := by
    simp -failIfUnchanged only [hs, ω.share_of_pos p]
    exact sol_lip M ω C _ _ (fun _ => on_expr ω o _) fun _ => on_expr ω o _
  add_le C P Q := sol_add_le M ω C _ _ p
  le_of_id P c h := by
    rw [hs, ω.share_of_pos p]
    exact sol_le_of_id M ω _ (fun c => ω.expr Δ (Model.rename f (P c))) p h (on_expr ω o _)
  option C P h := sol_option M ω p C _ (by rw [h, expr_top ω f.top])
  transfer Θ N l r a b c d e := by
    subst hv
    exact sol_transfer M ω p (fun _ => o _) Θ N l r a b c d fun c c' => (e c c').imp_left (f.mono ·)

end ShtukaTheory.Theta.Mx
