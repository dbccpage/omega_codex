import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.ChainAxioms.Mixing
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.ChainAxioms.Refinement
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.ChainAxioms.TemperedBogomolov
namespace SteinbergRankThree.Isogeny.Sheaf
open GaussianFoundations Lin.Sub
open scoped UpperHalfPlane
variable {K : Lin} [Ranked K] [Scalars K] [Complete K] {ν ι : Type} [Fintype ν] [Fintype ι] [Nonempty ι] {τ : Bool → ℍ} {V : ι → Twist τ ν}

theorem lawful_chains : (chains K V).Lawful where
  M_symm i f := Matrix.IsSymm.map ((V i).2 f) _
  g_symm C i f := ((isSymm_cls (V := V) (U := C.1.top i) f).sub (isSymm_cls (V := V) (U := C.1.bot i) f)).smul (C.1.size i)⁻¹
  σ_nonneg C _ _ := C.1.σ_nonneg _
  σ_add C _ _ z z' := C.1.σ_add z z' (C.2 _ z) (C.2 _ z')
  σ_smul C _ _ z p := (C.1.σ_smul z (C.2 _ z) p).2
  σ_sq C _ _ := C.1.σ_sq _
  le_σ C _ z := C.1.form_le_σ_sq z (C.2 _ z)
  σ_mono {_ C _} h z := (Chain.spread_ne_top_and_sigma_le_sigma z (C.2 _ z) (Chain.slopeSqIntegral_mono h z)).2
  g_mono Z h := Chain.form_mono h Z
  refine C _ _ z p :=
    let ⟨C', l, ⟨n, a⟩, b, c⟩ := C.1.exists_refine z (C.2 _ z.nonneg) p
    ⟨⟨C', Chain.tempered_of_pos z n⟩, l, a, b, fun Z z => c Z z (C.2 Z z)⟩
  bogomolov C _ _ := C.2.bogomolov
  gap_sq C f s := C.1.gap_sq_le (Cls.nonneg_line f s) (C.2 _ (Cls.nonneg_line f s))
  tail C _ _ _ := C.1.tail_le _
  mix_le _ h := Chain.mixing_le h _ _

theorem Chain.σ_le (C : Chain K V) {Z : Cls ν} (z : Z.Pos) {b : ℝ} (p : 0 ≤ b) (h : ∀ i, ∀ S ∈ between V (C.bot i) (C.top i),
    (cls V S - cls V (C.bot i)).deg Z ≤ b * (rk S - rk (C.bot i)) ∧ (cls V S - cls V (C.top i)).deg Z ≤ b * (rk (C.top i) - rk S)) :
    C.Tempered ∧ C.σ Z ≤ b := by
  refine (C.spread_ne_top_and_sigma_sq_le z.nonneg (sq_nonneg b) ?_).imp (tempered_of_pos z) (le_of_sq_le_sq · p)
  rw [mul_comm, ← C.sum_size, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (sq_nonneg b) (C.size_nonneg i)]
  refine Finset.sum_le_sum fun i _ => energy_le_sq (C.alg_bot i) (C.alg_top i) (C.bot_le_top i) z.nonneg p fun S s => ?_
  have := h i S s; simp only [deg_of_sub] at this ⊢; constructor <;> linarith
