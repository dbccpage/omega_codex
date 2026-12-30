import Gln.GaussianModel.Varieties.CycleClasses.Solutions
import Gln.GaussianModel.Varieties.Germ.Basic
import Gln.GaussianModel.Varieties.CycleClasses.Norm

namespace GaussianVarieties.Class
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety Finset

theorem euler_le {R σ M : Type} [Ring R] [Norm R] [Neumann R] [Fintype σ] [LinearOrder σ] [AddCommGroup M] [Module R M] (P : Jets.Axial σ R M) [∀ g, FinDim R (P.deg g)]
    (g) (n : ℕ) : ∑ T : Finset σ, (-1) ^ (#T + n) * rdim R (P.deg (g + #T)) ≤ P.defect g := by
  let L (n) (T : Finset σ) := if Even (#T + n) then P.deg (g + #T) else ⊥
  have (n : ℕ) (T : Finset σ) : FinDim R (L n T) := iteInduction (motive := fun A : Submodule R M => FinDim R A) (fun _ => inferInstance) fun _ => inferInstance
  let B (n) := Submodule.pi .univ (L n)
  have d : (B n).map (Jets.kos P.axis) ≤ B (n + 1) ⊓ (Jets.kos P.axis).ker := Submodule.map_le_iff_le_comap.2 fun c m => ⟨fun T _ => by
    refine Jets.kos_apply P.axis c T ▸ Submodule.sum_mem _ fun j o => Submodule.smul_of_tower_mem _ _ ?_
    have := m (T.erase j) trivial
    simp only [L, ← card_erase_add_one o, show Even (#(T.erase j) + 1 + (n + 1)) ↔ Even (#(T.erase j) + n) by grind] at this ⊢
    split_ifs at this ⊢
    exacts [by simpa only [Nat.cast_succ, add_assoc] using P.axis_mem j this, by simp_all], Jets.kos_kos P.comm c⟩
  have all : P.chains g ≤ B n ⊔ B (n + 1) := fun c m => Submodule.mem_sup.2
    ⟨fun T => if Even (#T + n) then c T else 0, fun T t => by by_cases h : Even (#T + n) <;> simp [L, h]; exact m T t,
      fun T => if Even (#T + n) then 0 else c T, fun T t => by by_cases h : Even (#T + n) <;> simp [L, ← add_assoc, Nat.even_add_one, h]; exact m T t,
      funext fun T => by simp [ite_add_ite]⟩
  have a := (realModuleDim_mono ((Submodule.map_mono (f := Jets.kos P.axis) all).trans (Submodule.map_sup ..).le)).trans
    ((le_add_of_nonneg_right (realModuleDim_nonneg ..)).trans (realModuleDim_sup_add_inf ..).le)
  have b := realModuleDim_mono d
  have c := realModuleDim_inf_ker_add_map (Jets.kos P.axis) (B (n + 1))
  refine le_trans (le_of_eq ?_) (show rdim R (P.chains g) - 2 * rdim R (B (n + 1)) ≤ rdim R (P.chains g) - 2 * rdim R ((P.chains g).map (Jets.kos P.axis)) by linarith)
  rw [Jets.Axial.chains, rdim_pi_univ_eq_sum, rdim_pi_univ_eq_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun T _ => ?_
  obtain h | h := (#T + n).even_or_odd
  · rw [h.neg_one_pow, show L (n + 1) T = ⊥ from ite_eq_right (by grind)]; simp
  · rw [h.neg_one_pow, show L (n + 1) T = _ from ite_eq_left (by grind)]; ring

theorem euler_le_defect {k R σ : Type} [Field k] [Ring R] [Algebra k R] [Norm R] [Neumann R] [Fintype σ] [LinearOrder σ] {X : Variety k} (M : X.Rep R) [Spaced M]
    (x : X.System σ) (g) (n : ℕ) : ∑ T : Finset σ, (-1) ^ (#T + n) * dim M (g + #T • x.deg) ≤ defect M x.form g := by
  have (j : ℤ) : FinDim R ((axial M x g).deg j) := inferInstanceAs (FinDim R (level ..))
  convert euler_le (axial M x g) 0 n with T
  exacts [by rw [zero_add, ← natCast_zsmul]; exact (realModuleDim_congr (levelPart ..)).symm, by simp [defect_axial]]

theorem eq_zero_of_koszul (σ : Type) [Fintype σ] {f : ℕ → ℝ} {b : ℕ} (step : ∀ n ≥ b, ∑ T : Finset σ, (-1) ^ #T * f (n + #T) = 0) (z : ∀ᶠ n in atTop, f n = 0) : f b = 0 :=
  Nat.strong_decreasing_induction (P := fun n => b ≤ n → f n = 0) ((eventually_atTop.1 z).imp fun _ h n l _ => h n l.le) (fun n ih l => by
    simpa using (Fintype.sum_eq_single ∅ fun T o => by rw [ih _ (by simpa [nonempty_iff_ne_empty]) (by omega), mul_zero]).symm.trans (step n l)) b le_rfl

theorem sum_twist {k R σ : Type} [Field k] [Ring R] [Algebra k R] [Norm R] [Neumann R] [Fintype σ] {X : Variety k} [X.Projective] (x : X.System σ) (g) (y : ClassSpace X R) :
    ∑ T : Finset σ, (-1 : ℝ) ^ #T • ClassSpace.twist (g + #T • x.deg) y = 0 := by
  have pow (g : X.G) (n : ℕ) (y : ClassSpace X R) : (ClassSpace.twist g ^ n) y = ClassSpace.twist (n • g) y := by induction n <;> simp [pow_succ', succ_nsmul', *]
  have := ClassSpace.one_sub_twist_system (R := R) x
  rw [sub_eq_neg_add, (Commute.one_right _).add_pow, ← neg_one_smul ℝ] at this
  rw [← powerset_univ, sum_powerset_apply_card fun n : ℕ => (-1 : ℝ) ^ n • ClassSpace.twist (g + n • x.deg) y]
  simp only [one_pow, mul_one, ← nsmul_eq_mul', smul_pow] at this
  simpa [-nsmul_eq_mul, pow, add_comm] using congr($this (ClassSpace.twist g y))

variable {S : Blocks} {F R α : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [Fintype α] (γ : Germs F R) {W : Problem S F α} {a : S.ι → ℝ}

theorem degree_add {X : Variety Qbar} (e : Embedded X S) (u : S.ι → ℕ) (n : ℕ) :
    e.degree (fun k => ⌈a k * u k⌉) + n • (e.axes u).deg = e.degree fun k => ⌈(a k + n) * u k⌉ := by
  rw [show (fun k => ⌈(a k + n) * u k⌉) = (fun k => ⌈a k * u k⌉) + n • fun k => (u k : ℤ) from
    funext fun k => by rw [add_mul, ← Nat.cast_mul, Int.ceil_add_natCast]; simp, map_add, map_nsmul]; rfl

theorem degree_add_sum {X : Variety Qbar} (e : Embedded X S) (u : S.ι → ℕ) (T : Finset _) :
    e.degree (fun k => ⌈a k * u k⌉) + ∑ j ∈ T, ((e.axes u).form j).deg = e.degree fun k => ⌈(a k + #T) * u k⌉ := (congrArg _ (sum_const _)).trans (degree_add e u #T)

theorem _root_.GaussianVarieties.Germs.euler_eq_zero (h : γ.defect W a = 0) : ∑ T : Finset (Fin (S.width + 1)), (-1) ^ #T * γ.dim W (a · + #T) = 0 := by
  have (n : ℕ) : ∑ T : Finset (Fin (S.width + 1)), (-1) ^ (#T + n) * γ.dim W (a · + #T) ≤ γ.defect W a :=
    le_of_tendsto_of_tendsto' (tendsto_finsetSum _ fun T _ => (γ.tendsto_dim_part W _).const_mul _) (γ.tendsto_defect_part W a) fun s =>
      le_of_tendsto_of_tendsto' (tendsto_finsetSum _ fun T _ => (γ.tendsto_dim_lift (W.part_finite s) _).const_mul _)
        (γ.tendsto_lift (Problem.tame_homology a) (W.part_finite s)) fun i => by
      have f : ((W.part s).map (γ.lift · i)).Finite := (W.part_finite s).image _
      obtain ⟨ι, r⟩ := realises_rep (S.var Qbar) (S.units (γ.n i)) f
      simp only [Germs.scaled, ← mul_div_assoc, ← sum_div]
      refine div_le_div_of_nonneg_right (le_of_eq_of_le (sum_congr rfl fun T _ => congrArg _ ?_) ((euler_le_defect _ _ _ n).trans_eq (defect_rep (X := S.var Qbar) _ f _)))
        (γ.vol_pos S i).le
      rw [degree_add, r.dim]; rfl
  have p := this 0; have q := this 1
  simp [h, pow_succ] at p q; linarith

end GaussianVarieties.Class
