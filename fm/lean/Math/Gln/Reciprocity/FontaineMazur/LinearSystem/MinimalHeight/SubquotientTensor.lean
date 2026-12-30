import Gln.Reciprocity.FontaineMazur.LinearSystem.Basic

noncomputable section

open MetricLattice ValuedModule Matrix
open scoped Kronecker

namespace FontaineMazurTheory.System.Minimal

variable {Λ : DepthSpace} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] {M : System Λ}
  {T' T : M.Sub ι} {A Z : M.Sub κ} {B : M.Sub μ} {t : Matrix μ κ ℚ}

omit [Fintype ι] [Fintype κ] in
@[simp] theorem prodTwist_zero_zero : prodTwist (0 : ι → Λ) (0 : κ → Λ) = 0 := funext fun _ => add_zero _

theorem between_bot_left : M.between ⊥ T Z = M.left κ T ⊓ M.right ι Z := by simp [between]

section

variable [DecidableEq ι]

theorem mem_hom_right (h : t ∈ A.hom B) : (1 : Matrix ι ι ℚ) ⊗ₖ t ∈ (M.right ι A).hom (M.right ι B) := by
  have : A.mapSup t B = B := le_antisymm (Sub.mapSup_le_iff.2 ⟨h, le_rfl⟩) (Sub.right_le_mapSup ..)
  rw [← this]
  simp only [right, Hom.app_mapSup, onSnd_mapSup]
  exact Sub.mem_hom_mapSup _ _ _

theorem mem_hom_between (h : t ∈ A.hom B) :
    (1 : Matrix ι ι ℚ) ⊗ₖ t ∈ (M.between T' T A).hom (M.between T' T B) := by
  refine Sub.mem_hom.2 fun x hx => ?_
  obtain ⟨y, hy, z, hz, rfl⟩ := Sub.mem_sup.1 hx
  rw [Sub.mem_inf] at hz
  exact Sub.mem_sup.2 ⟨_, Sub.mem_hom.1 (one_kronecker_mem_hom _ t) y hy, _,
    Sub.mem_inf.2 ⟨Sub.mem_hom.1 (one_kronecker_mem_hom _ t) z hz.1, Sub.mem_hom.1 (mem_hom_right h) z hz.2⟩,
    (map_add ..).symm⟩

theorem between_operations (hT' : M.FinDeg T') (hT : M.FinDeg T) (le : T' ≤ T) (hA : M.Independent A)
    (hB : M.Independent B) (hP : M.Independent (A.mapSup t B)) (hQ : M.Independent (A.infComap t B)) :
    (M.between T' T A).mapSup (1 ⊗ₖ t) (M.between T' T B) = M.between T' T (A.mapSup t B) ∧
      (M.between T' T A).infComap (1 ⊗ₖ t) (M.between T' T B) = M.between T' T (A.infComap t B) := by
  have leP (U : M.Sub ι) : (M.between U T A).mapSup (1 ⊗ₖ t) (M.between U T B) ≤ M.between U T (A.mapSup t B) :=
    Sub.mapSup_le_iff.2 ⟨mem_hom_between (Sub.mem_hom_mapSup _ _ _),
      sup_le_sup_left (inf_le_inf_left _ (right_mono (Sub.right_le_mapSup ..))) _⟩
  have leQ : M.between T' T (A.infComap t B) ≤ (M.between T' T A).infComap (1 ⊗ₖ t) (M.between T' T B) :=
    Sub.le_infComap_iff.2 ⟨sup_le_sup_left (inf_le_inf_left _ (right_mono (Sub.infComap_le_left ..))) _,
      mem_hom_between (Sub.mem_hom_infComap _ _ _)⟩
  have vals {U : M.Sub ι} (hU : M.FinDeg U) (le : U ≤ T) :
      val ((M.between U T A).mapSup (1 ⊗ₖ t) (M.between U T B)) +
        val ((M.between U T A).infComap (1 ⊗ₖ t) (M.between U T B)) =
        val (M.between U T (A.mapSup t B)) + val (M.between U T (A.infComap t B)) := by
    rw [val_mapSup_add_val_infComap, hA.val_between hU hT le, hB.val_between hU hT le, hP.val_between hU hT le,
      hQ.val_between hU hT le]
    linear_combination (val U - val T) * val_mapSup_add_val_infComap A t B
  have geQ : (M.between ⊥ T A).infComap (1 ⊗ₖ t) (M.between ⊥ T B) ≤ M.between ⊥ T (A.infComap t B) := by
    simp only [between_bot_left, right, Hom.app_infComap, onSnd_infComap]
    exact le_inf ((Sub.infComap_le_left ..).trans inf_le_left) (Sub.infComap_mono inf_le_right inf_le_right)
  have sub := eq_of_le_of_val_le (leP ⊥) (by linarith [vals .bot bot_le, val_mono geQ])
  simp only [between_bot_left] at sub
  have eqP := (leP T').antisymm <| sup_le (le_sup_left.trans (Sub.right_le_mapSup _ _ (M.between T' T B)))
    (sub.ge.trans (Sub.mapSup_mono le_sup_right le_sup_right))
  exact ⟨eqP, (eq_of_le_of_val_le leQ (by linarith [vals hT' le, congrArg val eqP])).symm⟩

end

theorem degOn_add_le (dims : M.DimsMultiply) {γ γ'} (h : RespectsTwists t γ γ') (δ) (hT' : M.FinDeg T')
    (hT : M.FinDeg T) (le : T' ≤ T) (hA : M.FinDeg A) (hB : M.FinDeg B) :
    M.degOn δ γ T' T A + M.degOn δ γ' T' T B ≤
      M.degOn δ γ T' T (A.infComap t B) + M.degOn δ γ' T' T (A.mapSup t B) := by
  classical
  have resp : RespectsTwists ((1 : Matrix ι ι ℚ) ⊗ₖ t) (prodTwist δ γ) (prodTwist δ γ') := by
    rintro ⟨i, m⟩ ⟨j, k⟩ ne
    obtain ⟨rfl, ne'⟩ : i = j ∧ t m k ≠ 0 := by simpa [one_apply] using ne
    exact add_le_add le_rfl (h _ _ ne')
  have := M.deg_add_le resp (hT'.between hT hA) (hT'.between hT hB)
  obtain ⟨eqP, eqQ⟩ := between_operations (t := t) hT' hT le (dims A) (dims B) (dims _) (dims _)
  rw [eqP, eqQ] at this
  unfold degOn
  linear_combination this + (M.deg δ T - M.deg δ T') * val_mapSup_add_val_infComap A t B

theorem degOn_act (m δ γ) (hT' : M.FinDeg T') (hT : M.FinDeg T) (hZ : M.FinDeg Z) :
    M.degOn δ γ T' T ((M.act m).app Z) = M.degOn δ γ T' T Z := by
  have : M.between T' T ((M.act m).app Z) = (M.act m.second).app (M.between T' T Z) := by
    simp only [between, Hom.app_sup, Hom.app_inf, second_left, second_right]
  rw [degOn, this, M.deg_act _ _ (hT'.between hT hZ), val_hom_app, degOn]

theorem deg_zero_left (hT : M.FinDeg T) : M.deg 0 (M.left κ T) = Fintype.card κ * M.deg 0 T := by
  simpa using deg_left 0 (0 : κ → Λ) hT

theorem deg_zero_right (hT : M.FinDeg T) : M.deg 0 (M.right κ T) = Fintype.card κ * M.deg 0 T := by
  simpa using deg_right (0 : κ → Λ) 0 hT

theorem degOn_zero_zero (hT' : M.FinDeg T') : M.degOn 0 0 T' T Z =
    M.deg 0 (M.between T' T Z) - Fintype.card κ * M.deg 0 T' - val Z * (M.deg 0 T - M.deg 0 T') := by
  rw [degOn, prodTwist_zero_zero, deg_zero_left hT']

theorem degOn_zero_bot : M.degOn 0 0 ⊥ T Z = M.deg 0 (M.left κ T ⊓ M.right ι Z) - val Z * M.deg 0 T := by
  simp [degOn, between_bot_left]

theorem degOn_bot_le (hT' : M.FinDeg T') (hT : M.FinDeg T) (le : T' ≤ T) (hZ : M.FinDeg Z) :
    M.degOn 0 0 ⊥ T Z ≤ M.degOn 0 0 ⊥ T' Z + M.degOn 0 0 T' T Z := by
  have := deg_supermodular 0 hT'.left (hT.left.inf hZ.right)
  rw [← inf_assoc, inf_of_le_left (left_mono le), deg_zero_left hT'] at this
  rw [degOn_zero_bot, degOn_zero_bot, degOn_zero_zero hT', between]
  linarith

variable (e : (Σ _ : μ, κ) ≃ ν)

variable (ι) in
def blocks : (Σ _ : μ, ι × κ) ≃ ι × ν where
  toFun p := (p.2.1, e ⟨p.1, p.2.2⟩)
  invFun p := ⟨(e.symm p.2).1, p.1, (e.symm p.2).2⟩
  left_inv p := congrArg (fun q : Σ _ : μ, κ => (⟨q.1, p.2.1, q.2⟩ : Σ _ : μ, ι × κ)) (e.symm_apply_apply ⟨p.1, p.2.2⟩)
  right_inv p := Prod.ext rfl (e.apply_symm_apply p.2)

theorem left_eq_pi (T : M.Sub ι) : M.left ν T = Sub.pi (blocks ι e) fun _ => M.left κ T := by
  ext x
  simp only [left, Sub.mem_pi, mem_onFst]
  exact e.surjective.forall.trans Sigma.forall

theorem right_pi (Z : M.Sub κ) : M.right ι (Sub.pi e fun _ => Z) = Sub.pi (blocks ι e) fun _ => M.right ι Z := by
  have : M.odd (Sub.pi e fun _ => Z) = Sub.pi e fun _ => M.odd Z := (M.act _).isLax.map_pi ..
  ext x
  simp only [right, this, Sub.mem_pi, mem_onSnd]
  exact forall_comm

theorem val_pi_const (Z : M.Sub κ) : val (Sub.pi e fun _ => Z) = Fintype.card μ * val Z := by
  simp [RankModule.val_eq_dim, RankModule.dim_pi]

theorem dist_pi_const (A Z : M.Sub κ) :
    dist (Sub.pi e fun _ => A) (Sub.pi e fun _ => Z) = Fintype.card μ * dist A Z := by
  rw [MetricLattice.dist_eq, MetricLattice.dist_eq, Sub.pi_sup_pi, Sub.pi_inf_pi, val_pi_const, val_pi_const, mul_sub]

theorem deg_pi_const (hZ : M.FinDeg Z) : M.deg 0 (Sub.pi e fun _ => Z) = Fintype.card μ * M.deg 0 Z :=
  (deg_pi e 0 fun _ => hZ).trans (show ∑ _ : μ, M.deg 0 Z = _ by simp)

include e in
theorem card_blocks : (Fintype.card ν : ℝ) = Fintype.card μ * Fintype.card κ := by
  simp [← Fintype.card_congr e]

theorem degOn_pi_const (hT' : M.FinDeg T') (hT : M.FinDeg T) (hZ : M.FinDeg Z) :
    M.degOn 0 0 T' T (Sub.pi e fun _ => Z) = Fintype.card μ * M.degOn 0 0 T' T Z := by
  have : M.between T' T (Sub.pi e fun _ => Z) = Sub.pi (blocks ι e) fun _ => M.between T' T Z := by
    rw [between, left_eq_pi e, left_eq_pi e, right_pi, Sub.pi_inf_pi, Sub.pi_sup_pi]; rfl
  rw [degOn_zero_zero hT', degOn_zero_zero hT', this, deg_pi_const _ (hT'.between hT hZ), val_pi_const, card_blocks e]
  ring

theorem degOn_copies (dims : M.DimsMultiply) (hT' : M.FinDeg T') (hT : M.FinDeg T) (le : T' ≤ T)
    (hZ : M.FinDeg Z) : 2 * Fintype.card κ * M.degOn 0 0 T' T Z ≤
      M.degOn 0 0 T' T (M.left κ Z ⊓ M.right κ Z) + M.degOn 0 0 T' T (M.left κ Z ⊔ M.right κ Z) := by
  classical
  have := degOn_add_le (t := (1 : Matrix (κ × κ) (κ × κ) ℚ)) (γ := 0) (γ' := 0) dims (fun _ _ _ => le_rfl) 0
    hT' hT le hZ.left hZ.right
  have l : M.degOn 0 0 T' T (M.left κ Z) = _ := degOn_pi_const _ hT' hT (hZ.act _)
  have r : M.degOn 0 0 T' T (M.right κ Z) = _ := degOn_pi_const _ hT' hT (hZ.act _)
  rw [degOn_act _ _ _ hT' hT hZ] at l r
  rw [Sub.infComap_one, Sub.mapSup_one] at this
  linarith

end FontaineMazurTheory.System.Minimal
