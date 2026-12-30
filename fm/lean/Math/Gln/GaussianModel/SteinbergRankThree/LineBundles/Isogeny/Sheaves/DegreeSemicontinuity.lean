import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.GenericLineSections
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.LineSections
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.Twists
namespace SteinbergRankThree.Isogeny.Sheaf
open GaussianFoundations Lin.Sub Filter Topology
open scoped UpperHalfPlane
variable {K : Lin} [Ranked K] [Scalars K] [Complete K] {ν ι : Type} [Fintype ν] [Fintype ι] {τ : Bool → ℍ}
  {V : ι → Twist τ ν} {U : Subsheaf K ν ι} {f : Bool} {s : ν → ℤ} {δ : ℝ}

variable (V U f s) in
theorem exists_dim_le : ∃ C, ∀ᶠ x in generic (Point ν), ∀ᶠ n : ℤ in atTop, dim (sections V U f s x n 0) ≤ n * rk U + C :=
  (exists_dim_sections V U f s 0 (differentiable_const 0)).imp fun C h => by
    filter_upwards [h, dim_sections_le V U] with x e l
    filter_upwards [eventually_ge_atTop 2] with n k
    simpa [e, add_comm] using l f s 0 n 0 0 k

theorem DegreeGe.le_degree (h : DegreeGe V U f s δ) : δ ≤ degree V U f s := by
  obtain ⟨C, c⟩ := exists_dim_le V U f s
  refine le_csSup ⟨C, fun δ h => ?_⟩ h
  obtain ⟨x, a, b⟩ := (c.and h).exists
  obtain ⟨n, a⟩ := a.exists
  linarith [b n 0]

theorem DegreeGe.of_large (h : ∀ᶠ x in generic (Point ν), ∀ᶠ n : ℤ in atTop, ∃ c, n * rk U + δ ≤ dim (sections V U f s x n c)) : DegreeGe V U f s δ := by
  filter_upwards [h, dim_sections_le V U] with x h l n c
  obtain ⟨n', ⟨c', h⟩, k⟩ := (h.and (eventually_ge_atTop (n + 2))).exists
  linarith [l f s n n' c c' k]

omit [Complete K] in
theorem DegreeGe.of_approx (h : ∀ n : ℤ, ∀ ε > 0, ∀ᶠ x in generic (Point ν), ∀ c, n * rk U + δ ≤ dim (sections V U f s x n c) + ε) : DegreeGe V U f s δ :=
  eventually_countable_forall.2 fun n => (eventually_countable_forall.2 fun k : ℕ => h n (1 / (k + 1)) (by positivity)).mono fun x h c =>
    ge_of_tendsto' (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (dim (sections V U f s x n c))) (h · c)

omit [Complete K] in
theorem Algebraic.degreeGe (h : Algebraic V U) (f s) : DegreeGe V U f s (degree V U f s) := .of_approx fun n ε p => by
  obtain ⟨δ, k, l⟩ := exists_lt_of_lt_csSup (h f s) (sub_lt_self (degree V U f s) p)
  filter_upwards [k] with x k c; linarith [k n c]

theorem Algebraic.large (h : Algebraic V U) (f s) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ x in generic (Point ν), ∀ᶠ n : ℤ in atTop, dim (sections V U f s x n 0) ≤ n * rk U + (degree V U f s + ε) := by
  obtain ⟨m, k⟩ := h.dim_le f s p
  exact k.mono fun x k => eventually_atTop.2 ⟨m, fun n l => by linarith [k n l 0]⟩

variable (V U f s) in
theorem dim_near (n : ℤ) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ S in 𝓝 U, ∀ᶠ x in generic (Point ν), ∀ c, dim (sections V S f s x n c) - n * rk S ≤ dim (sections V U f s x n c) - n * rk U + ε := by
  obtain ⟨m, h⟩ := dim_through_le V U f s n (half_pos p)
  have : ∀ᶠ S in 𝓝 U, m * exc S U + n * (rk U - rk S) < ε / 2 := ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa)
  filter_upwards [this] with S l
  filter_upwards [generic_curry h, generic_ray (eventually_excess_at_eq S U), sections_inf V S ⊤] with x h e t c
  have a : IsSpace (sections V S f s x n c) := isSpace_sections
  obtain ⟨y, h, k⟩ := (h.and (eventually_all.2 fun j => (tendsto_generic (differentiable_apply j) (Function.surjective_eval j)).eventually
    ((e f s).and ((le_sections_iff a).1 le_rfl).2))).exists
  have b := a.dim_through y fun j => U.at (x + ray f s (y j))
  have d := (a.inf_through y fun j => U.at (x + ray f s (y j))).dim_mono (isSpace_sections.inf_through ..)
    (inf_le_inf_right _ (by simpa using t f s n c : _ ≤ sections V ⊤ f s x n c))
  have v : values (sections V S f s x n c) y ≤ pi fun j => S.at (x + ray f s (y j)) := fun w m => by
    obtain ⟨φ, u, rfl⟩ := a.mem_values.1 m; exact Lin.Sub.mem_pi.2 fun j => (k j).2 u
  have : exc (values (sections V S f s x n c) y) (pi fun j => U.at (x + ray f s (y j))) ≤ m * exc S U := by
    grw [v, excess_pi₂]; simp [fun j => (k j).1]
  linarith [h c]

variable (V f s δ) in
theorem isClosed_degreeGe : IsClosed {S : Subsheaf K ν ι | DegreeGe V S f s δ} := isClosed_iff_frequently.2 fun U h => .of_approx fun n ε p => by
  obtain ⟨S, a, b⟩ := (h.and_eventually (dim_near V U f s n p)).exists
  filter_upwards [a, b] with x a b c; linarith [a n c, b c]

theorem Algebraic.degree_near (h : Algebraic V U) (f s) {ε : ℝ} (p : 0 < ε) : ∀ᶠ S in 𝓝 U, Algebraic V S → degree V S f s ≤ degree V U f s + ε := by
  obtain ⟨n, k⟩ := h.dim_le f s (half_pos p)
  filter_upwards [dim_near V U f s n (half_pos p)] with S a b
  obtain ⟨x, k, a, b⟩ := (k.and (a.and (b.degreeGe f s))).exists
  linarith [k n le_rfl 0, a 0, b n 0]
