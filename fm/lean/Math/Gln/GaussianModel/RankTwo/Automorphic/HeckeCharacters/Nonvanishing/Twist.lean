import Gln.GaussianModel.RankTwo.Automorphic.Adelic.Group
import Gln.GaussianModel.RankTwo.Automorphic.Defs
import Gln.GaussianModel.Foundations.Hecke.Characters
import Gln.GaussianModel.Foundations.Ideles.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Automorphic.Opposite
open NumberField GaussianFoundations.Ideles RankTwoForms.Statement
open Matrix.GeneralLinearGroup (det upperRightHom map_det)
variable {F R : Type} [Field F] [NumberField F] [CommRing R]

theorem det_diagonalGL (a d : Rˣ) : det (diagonalGL a d) = a * d := Units.ext (by simp)

theorem det_upper (x : R) : det (upperRightHom x) = 1 := Units.ext (by simp)

theorem norm_det_sub_one {v : Place F} {𝔫} {k : GAt v} (h : k ∈ localLevel v 𝔫) : ‖(det k).1 - 1‖ ≤ absAt v 𝔫 := by
  have a := (mem_localLevel.1 h).1
  have b i j := norm_entry_sub_one.1 ((a i j).trans (absAt_le_one ..))
  rw [show (det k).1 - 1 = k.1 0 0 * (k.1 - 1) 1 1 + (k.1 - 1) 0 0 + -k.1 0 1 * (k.1 - 1) 1 0 by simp [Matrix.det_fin_two]; ring]
  grw [IsUltrametricDist.norm_add_le_max, IsUltrametricDist.norm_add_le_max, norm_mul, norm_mul, norm_neg, b, b, a, a, a]; simp

theorem det_mem_level {N : ℕ} (n : N ≠ 0) {k : GA F} (h : k ∈ congruence (.span {(N : 𝓞 F)})) : det k ∈ level F N := by
  obtain ⟨a, b⟩ := mem_congruence.1 h
  refine mem_level.2 ⟨by simpa [a] using congr($(map_det arch k).1).symm, fun v => ?_⟩
  rw [show ev v (det k).1 = _ from congr($(map_det (ev v) k).1).symm]
  have le {g : GAt v} {𝔫} (h : g ∈ localLevel v 𝔫) : ‖(det g).1‖ ≤ 1 := by
    grw [← sub_add_cancel (det g).1 1, IsUltrametricDist.norm_add_le_max, norm_det_sub_one h, absAt_le_one]; simp
  refine ⟨(le (b v)).antisymm ?_, (norm_det_sub_one (b v)).trans_eq (by rw [absAt_span (mod_cast n)]; simp)⟩
  have := le (inv_mem (b v))
  rwa [map_inv, Units.val_inv_eq_inv_val, norm_inv, inv_le_one₀ (Units.norm_pos _)] at this

theorem exists_twist (f : Eigenform F) (ψ : Hecke F) : ∃ g : Eigenform F, ∀ v, g.α v = ψ.χ v.asIdeal * f.α v ∧ g.β v = ψ.χ v.asIdeal * f.β v := by
  obtain ⟨χ, triv, same, N, n, ker⟩ : ∃ χ : Idele F →ₜ* Circle, (∀ a, χ (diag a) = 1) ∧
      (∀ v ϖ, IsCoprime v.asIdeal ψ.𝔪 → Valued.v ϖ.val = WithZero.exp (-1 : ℤ) → χ (atFin v ϖ) = ψ.χ v.asIdeal) ∧ ∃ N ≠ 0, ∀ u ∈ level F N, χ u = 1 :=
    have ⟨χ, s, _⟩ := (GaussianFoundations.HeckeCharacters₂.sameCharacters F).2.1 ψ
    have ⟨N, n, k⟩ := exists_U_le_ker χ
    have e (x : Idele F) : GaussianFoundations.HeckeCharacters₂.pull χ x = χ (QuotientGroup.mk' _ x) := rfl
    ⟨GaussianFoundations.HeckeCharacters₂.pull χ, GaussianFoundations.HeckeCharacters₂.pull_diag χ, fun v ϖ c o => by rw [e, ← s v ϖ c o, IdeleClassGroup.ofAdicCompletion, MonoidHom.comp_apply], N, n,
      fun u m => k _ ⟨u, m, rfl⟩⟩
  have mono {𝔪 𝔫 : Ideal (𝓞 F)} (l : 𝔪 ≤ 𝔫) {x} (h : InCompletion 𝔪 x) : InCompletion 𝔫 x := ⟨h.1, fun v => (h.2 v).imp fun _ => .imp_left (l ·)⟩
  let 𝔫 := f.level ⊓ ψ.𝔪 ⊓ .span {(N : 𝓞 F)}
  have deep : 𝔫 ≤ f.level := inf_le_left.trans inf_le_left
  have out {v : Place F} (h : ¬v.asIdeal ∣ 𝔫) : ¬v.asIdeal ∣ f.level ∧ IsCoprime v.asIdeal ψ.𝔪 :=
    ⟨fun d => h (d.trans (Ideal.dvd_iff_le.2 deep)), GaussianFoundations.HeckeCharacters₂.coprime_iff.2 fun d => h (d.trans (Ideal.dvd_iff_le.2 (inf_le_left.trans inf_le_right)))⟩
  exact ⟨{
    φ g := χ (det g) * f.φ g
    ne_zero e := f.ne_zero (funext fun g => by simpa using congrFun e g)
    continuous := (continuous_subtype_val.comp ((map_continuous χ).comp Matrix.GeneralLinearGroup.continuous_det)).mul f.continuous
    bounded := by simpa using f.bounded
    left γ g := by simp only [f.left, map_mul, show det (.map (algebraMap F _) γ) = diag (det γ) from map_det .., triv, one_mul]
    ω := χ * χ * f.ω
    central z g := by simp only [f.central, map_mul, det_diagonalGL, ContinuousMonoidHom.mul_apply, Circle.coe_mul]; ring
    level := 𝔫
    level_ne_bot := Ideal.inf_ne_bot_of_ne_bot (Ideal.inf_ne_bot_of_ne_bot f.level_ne_bot ψ.ne_bot) (by simpa)
    right g k h := by
      rw [f.right g k fun i j => (h i j).imp (mono deep) (mono deep), map_mul, map_mul,
        ker (det k) (det_mem_level n ((mem_congruence_iff (by simpa)).2 fun i j => (h i j).imp (mono inf_le_right) (mono inf_le_right))), mul_one]
    cuspidal μ _ g := by simp only [map_mul, det_upper, MeasureTheory.integral_const_mul, f.cuspidal, mul_zero]
    α v := ψ.χ v.asIdeal * f.α v
    β v := ψ.χ v.asIdeal * f.β v
    hecke v ϖ h e g := by
      simp only [map_mul, det_upper, det_diagonalGL, mul_one, one_mul, Circle.coe_mul, same v ϖ (out h).2 e]
      rw [← mul_finsum, ← mul_add, f.hecke v ϖ (out h).1 e]; ring
    det v ϖ h e := by
      simp only [ContinuousMonoidHom.mul_apply, Circle.coe_mul, same v ϖ (out h).2 e, ← f.det v ϖ (out h).1 e]; ring }, fun _ => ⟨rfl, rfl⟩⟩

end Automorphic.Opposite
