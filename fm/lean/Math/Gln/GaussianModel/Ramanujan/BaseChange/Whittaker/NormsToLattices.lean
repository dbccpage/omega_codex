import Gln.GaussianModel.Ramanujan.BaseChange.Whittaker.Pieri
import Gln.GaussianModel.Ramanujan.BaseChange.Whittaker.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Whittaker
open NumberField GaussianFoundations.Ideles RamanujanBound.Cusp RamanujanBound.Lat
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {v : Place E} {ψ : AddChar (Loc v) ℂ} {W : GL (Fin n) (Loc v) → ℂ}
local notation "𝒪" => v.adicCompletionIntegers E

theorem norm_unit (u : 𝒪ˣ) : ‖(u.map (algebraMap 𝒪 (Loc v)).toMonoidHom).1‖ = 1 :=
  (mem_integers.1 u.1.2).antisymm (not_lt.1 fun l => (isUnit_iff_norm v).2 l u.isUnit)

theorem norm_unif : ‖(unifUnit 𝒪 (Loc v)).1‖ = (pnorm v : ℝ)⁻¹ := by
  obtain ⟨ϖ, h⟩ := exists_uniformiser v
  obtain ⟨u, e⟩ := exists_det 𝒪 (Statement.heckeMatrix (n := 1) ϖ 1)
  rw [heckeMatrix_smul v h, show Statement.heckeMatrix ϖ 1 = torus fun i : Fin 1 => if i.1 < 1 then ϖ else 1 from rfl, det_torus] at e
  have := congr(‖$(e).1‖)
  rw [Units.val_mul, norm_mul, norm_unit] at this
  refine .trans (b := ‖ϖ.1‖) (by simpa using this.symm) ?_
  rw [FinitePlace.norm_def, h]
  simp [WithZeroMulInt.toNNReal, WithZero.exp, pnorm]

theorem mem_ball_iff {t : Loc v} {a} : t ∈ ball 𝒪 _ a ↔ ‖t‖ ≤ (pnorm v : ℝ)⁻¹ ^ a := by
  rw [mem_ball, ← inv_mul_le_one₀ (zpow_pos (inv_pos.2 (pnorm_pos v)) _), ← norm_unif, ← zpow_neg, ← norm_zpow, ← norm_mul, ← mem_integers, Units.val_zpow_eq_zpow_val]
  exact ⟨fun ⟨c, e⟩ => e ▸ c.2, fun m => ⟨⟨_, m⟩, rfl⟩⟩

theorem norm_det (g : GL (Fin n) (Loc v)) : ‖g.1.det‖ = (pnorm v : ℝ) ^ (g • std 𝒪 (Loc v) n).level := by
  obtain ⟨u, e⟩ := exists_det 𝒪 g
  rw [← Matrix.GeneralLinearGroup.val_det_apply, e, Units.val_mul, norm_mul, norm_unit]; simp [norm_unif]

theorem sqrt_modulus {a b : ℕ} (g : GL (Fin a) (Loc v)) (g' : GL (Fin b) (Loc v)) :
    (√(‖g.1.det‖ ^ b / ‖g'.1.det‖ ^ a) : ℝ) = root 𝒪 ^ (b * (g • std 𝒪 (Loc v) a).level - a * (g' • std 𝒪 (Loc v) b).level) := by
  rw [root, residues_eq, ← Complex.ofReal_zpow, norm_det, norm_det, ← zpow_natCast, ← zpow_natCast, ← zpow_mul', ← zpow_mul', ← zpow_sub₀ (pnorm_pos v).ne']
  refine congrArg _ ((Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).2 ?_)
  rw [← mul_zpow, Real.mul_self_sqrt (by positivity)]

theorem dual (s : SelfDual ψ) : Dual 𝒪 ψ := fun a => by
  rw [← pow_mem (O := 𝒪) (K := Loc v), mem_ball_iff, zpow_zero, ← s]
  simp only [ball, Submodule.mem_span_singleton, forall_exists_index, forall_apply_eq_imp_iff, ← mem_integers]
  exact Subtype.forall

theorem isWhittakerEquivariant_rep (w : IsWhittaker ψ W) : IsWhittakerEquivariant₂ ψ fun A : LatAt n v => W A.rep := fun y A => by
  rw [← w.left, ← w.spherical.rep (_ * _), mul_smul, rep_smul]

end RamanujanBound.Change.Whittaker
