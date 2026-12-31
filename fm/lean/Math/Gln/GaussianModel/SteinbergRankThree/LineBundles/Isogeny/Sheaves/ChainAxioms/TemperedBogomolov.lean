import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.Bogomolov
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.ChainAxioms.Instability
namespace SteinbergRankThree.Isogeny.Sheaf.Chain
open GaussianFoundations Lin.Sub
open scoped UpperHalfPlane
variable {K : Lin} [Ranked K] [Scalars K] [Complete K] {ν ι : Type} [Fintype ν] [Fintype ι] [Nonempty ι] {τ : Bool → ℍ} {V : ι → Twist τ ν}
  {C : Chain K V} {Z Z' : Cls ν}

theorem tempered_of_pos (z : Z.Pos) (n : C.spread Z ≠ ⊤) : C.Tempered := fun W w => by
  classical
  obtain ⟨c, p, h⟩ : ∃ c ≥ (0 : ℝ), (c • Z - W).Nonneg := by
    obtain ⟨b, k⟩ : ∃ b : ℝ, (b • 1 - W).Nonneg := ⟨_, Cls.nonneg_sub w.isSymm⟩
    refine ((Filter.eventually_ge_atTop 0).and (Filter.eventually_all.2 fun f => ?_)).exists
    obtain ⟨δ, p, h⟩ := exists_sub_smul_one (z f)
    filter_upwards [Filter.eventually_ge_atTop 0, Filter.eventually_ge_atTop (b / δ)] with c q l
    convert ((h.smul q).add (k f)).add (Matrix.PosSemidef.one.smul (sub_nonneg.2 ((div_le_iff₀ p).1 l))) using 1
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply]; module
  refine (C.σ_sq_le_of_near w z.nonneg (b := fun t => C.σ ((c + 1) • Z) ^ 2 - 2 * (fun X Y => (chains K V).M.form X Y -
    (chains K V).M.bracket X Y + C.g.bracket X Y) (W + t • Z) (c • Z - W + (1 - t) • Z)) ?_ fun t m => ?_).1
  · simp only [Law.form, Law.bracket, Law.mean, Cls.deg]; fun_prop
  have := C.bogomolov (Z := W + t • Z) (add_comm _ W ▸ (z.smul m.1).add w) (h.add (z.nonneg.smul (sub_nonneg.2 m.2.le)))
  rw [show W + t • Z + (c • Z - W + (1 - t) • Z) = (c + 1) • Z by module] at this
  exact (this (C.σ_smul z.nonneg n (by positivity)).1).imp_right fun h => by dsimp only; linarith

theorem Tempered.bogomolov (h : C.Tempered) (z : Z.Nonneg) (z' : Z'.Nonneg) :
    (chains K V).M.form Z Z' - (chains K V).M.bracket Z Z' + C.g.bracket Z Z' ≤ (C.σ (Z + Z') ^ 2 - C.σ Z ^ 2) / 2 := by
  classical
  have o := Cls.nonneg_one (ι := ν)
  have := (C.σ_sq_le_of_near z o (b := fun t => (C.σ (Z + Z') + t * C.σ 1) ^ 2 - 2 * ((chains K V).M.form (Z + t • 1) Z' -
    (chains K V).M.bracket (Z + t • 1) Z' + C.g.bracket (Z + t • 1) Z')) ?_ fun t m => ?_).2
  · simp only [zero_smul, zero_mul, add_zero] at this; linarith
  · simp only [Law.form, Law.bracket, Law.mean, Cls.deg]; fun_prop
  have p : (Z + t • 1).Pos := add_comm _ Z ▸ (Cls.pos_one.smul m.1).add z
  have l : C.σ (Z + t • 1 + Z') ≤ C.σ (Z + Z') + t * C.σ 1 := by
    grw [add_right_comm, C.σ_add (z.add z') (o.smul m.1.le) (h _ (z.add z')) (h _ (o.smul m.1.le)), (C.σ_smul o (h _ o) m.1.le).2]
  exact ⟨h _ p.nonneg, by linarith [(C.bogomolov p z' (h _ (p.add z').nonneg)).2, pow_le_pow_left₀ (C.σ_nonneg _) l 2]⟩
