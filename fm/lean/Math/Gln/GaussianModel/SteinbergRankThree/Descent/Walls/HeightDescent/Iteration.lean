import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.Height

noncomputable section
namespace SteinbergRankThree.Descent.Steps
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms RankTwoForms.Surf RankTwoForms.Hybrid RankTwoForms.Hybrid.Multi
variable {F : RankTwoForms.Ground} {A₀ A : Multi} {n j : ℕ} {base : A₀.Hom A} {β J : Type} {η Λ θ ε : ℝ} {D : F.S.Prim} {high : ∀ j, F.Hom (A.ground j)} {lam : F.S.SystemClass₂}
  (T : RankTwoForms.Hybrid.Tower base (fun j : Fin n => (high j).cl lam) β η Λ) (nef : Nef (1 / 2, D)) (l : Nef lam ∧ ‖lam‖ ≤ 2)
include nef l

theorem curve_mem (near : ‖lam - (1, D)‖ ≤ 1 / 16) (two : 1 < n) : (T.curve base fun j => (high j).cl lam) ∈ curves _ T.u n := by
  refine T.mem_curves base (j := n - 1) ⟨by omega, by omega⟩ fun i => .cl ⟨l, by simp, fun _ => ?_, by omega⟩ _
  have a i : 15 / 16 ≤ lam.1 i := by
    have : |lam.1 i - 1| ≤ 1 / 16 := (norm_le_pi_norm _ i).trans ((norm_fst_le _).trans near)
    grind
  have b : ‖lam.2 - D‖ ≤ 1 / 16 := (norm_snd_le _).trans near
  have d := nef.norm_snd_le
  norm_num at d
  rw [dot_self]; nlinarith [a 0, a 1, norm_le_insert' lam.2 D, norm_nonneg lam.2]

variable [NeZero n]

theorem at_le [Fintype J] {L : Ideals _ T.u n J} {X : Sheaf n _ J} {W R} (r : ∀ j, L.sys j ∈ Set.range T.labels.sys) (x : X.Fits L (base.upow T.𝒰) W R)
    (m : j ∈ Set.Ioo 0 n) (near : ‖lam - (1, D)‖ ≤ ε) : letI Y := X.twisted L (base.upow T.𝒰); (1 - 16 * ε) * (T.at j (1, D) Y - T.height) ≤ T.at j lam Y - T.height := by
  have pos : T.height ≤ T.at j _ _ := T.height_le r x (T.mem_curves base m fun i => ((allowed_self nef (3 / 4)).row l i).cl (high i).change) fun i z => by simp [row, z, m.1]
  generalize X.twisted L (base.upow T.𝒰) = Y at *
  let f := ((A.diag T.𝒰).ground j).comp (high j)
  have eq α β : T.at j α Y - T.at j β Y = T.w ⟨j, m.2⟩ * dot (f.cl (α - β)) ((A.upow T.𝒰).fibre T.u Y ⟨j, m.2⟩) := by
    simp only [T.curve_apply, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    rw [Fintype.sum_eq_single ⟨j, m.2⟩ fun i ne => by simp only [row, Fin.val_ne_of_ne ne, ite_false, sub_self]]
    simp only [row, lt_irrefl, ite_true, ite_false, map_sub, dot_sub_left, mul_sub]
    rw [Ground.Hom.cl_comp, Ground.Hom.cl_comp]; simp [dot]
  have q := nef_fibre (A := _) T.pos Y ⟨j, m.2⟩
  generalize (A.upow T.𝒰).fibre T.u Y ⟨j, m.2⟩ = ξ at *
  have a := (abs_le.1 ((abs_dot_le (f.cl (lam - (1, D))) ξ).trans (mul_le_mul_of_nonneg_left (mul_le_mul (le_of_eq_of_le (by simp [Prod.norm_def, -map_sub]) near) q.norm_le
    (norm_nonneg _) ((norm_nonneg _).trans near)) zero_le_four))).1
  have b := eq (1, D) ((fun _ => 3 / 4), D)
  simp only [Prod.mk_sub_mk, sub_self, dot, IsChange.cl_fst, IsChange.cl_snd, map_zero, inner_zero_left, Pi.sub_apply, Pi.one_apply] at b
  linear_combination mul_le_mul_of_nonneg_left a (T.nonneg ⟨j, m.2⟩) - eq lam (1, D) - 16 * ε * b + 16 * mul_le_mul_of_nonneg_left pos ((norm_nonneg _).trans near)

theorem narrows (h : ∀ j ∈ Set.Ioo 0 n, ∀ 𝓛, Lowers T.u 𝓛 (base.upow T.𝒰) (base.upow T.𝒰) (T.at j (1, D)) (T.at j (1, 0)))
    (one : 1 ≤ θ) (near : ‖lam - (1, D)‖ ≤ (1 - θ⁻¹) / 16) (two : 1 < n) : T.Narrows (θ ^ (n - 1)) := by
  have pos := one_pos.trans_le one
  have step j (m : j ∈ Set.Ioo 0 n) := ((h j m (.range T.labels.sys)).comp fun _ _ l => sub_le_sub_right l T.height).mono
    (κ := fun X => θ * (T.at (j + 1) (1, 0) X - T.height)) fun r x => by
      have e : row lam (1, 0) (j + 1) = row lam lam j := funext fun i => by grind [row]
      have := at_le T nef l r x m near
      rwa [mul_div_cancel₀ _ (by simp), sub_sub_cancel, inv_mul_le_iff₀ pos, Hybrid.Tower.at, Hybrid.Tower.at, ← e] at this
  have all j (p : 1 ≤ j) : j < n → Lowers T.u (.range T.labels.sys) (base.upow T.𝒰) (base.upow T.𝒰) (fun X => θ ^ j * (T.at (j + 1) (1, 0) X - T.height))
      fun X => T.at 1 (1, 0) X - T.height := by
    induction j, p using Nat.le_induction with
    | base => exact fun l => by simpa only [pow_one] using step 1 ⟨one_pos, l⟩
    | succ j _ k => exact fun l => by simpa only [pow_succ, mul_assoc] using ((step _ ⟨j.succ_pos, l⟩).comp (monotone_mul_left_of_nonneg (pow_pos pos j).le)).trans T.top (k (by omega))
  have a (i : Fin n) : row lam (1, 0) n i = lam := by simp [row]
  have b i : (high i).cl (row lam (1, 0) 1 i) = if i = 0 then (high i).cl lam else (1, 0) := by split_ifs <;> simp [row, *, Prod.ext_iff]
  exact T.narrows_of_lowers (by simpa only [Nat.sub_add_cancel two.le, Hybrid.Tower.at, a, b] using all (n - 1) (by omega) (by omega))

end SteinbergRankThree.Descent.Steps
