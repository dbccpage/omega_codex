import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.SectionCounts.TwistDiagonalisation
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.SectionCounts.Koszul
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.SectionCounts.InformationSets
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.SectionCounts.DiagonalTwists
noncomputable section
namespace SteinbergRankThree.Isogeny.Layers.Counts
open Matrix Filter Topology
open scoped UpperHalfPlane ComplexOrder
variable {S ι : Type} [Ring S] [Algebra ℂ S] [HasDim S] [Fintype ι] [DecidableEq ι] {τ : Bool → ℍ} {A : ℕ → Twist ι} {T : Twist ι}

theorem Tends.volume_pos {g} (h : Tends g A T) : 0 < volume T := volume_eq h.posDef ▸ mul_pos (det_re_pos h.schur) (det_re_pos h.posDef)

theorem volume_affine (h : volume T ≠ 0) (f : Bool) (u v : ι → ℂ) : letI L : Twist ι := Pi.single f (vecMulVec u v)
    volume (T + L + L) + volume T = 2 * volume (T + L) := by
  have k {X : Matrix ι ι ℂ} (n : X.det.re ≠ 0) u v :
      (X + vecMulVec u v + vecMulVec u v).det.re + X.det.re = 2 * (X + vecMulVec u v).det.re := by
    rw [add_assoc, ← add_vecMulVec]
    simp only [vecMulVec_eq Unit, det_add_replicateCol_mul_replicateRow (ne_zero_of_map (f := Complex.reLm) n).isUnit]
    simp [Matrix.mul_add]
    ring
  cases f
  · simpa [volume, mul_add, mul_vecMulVec, sub_add_eq_add_sub] using k h (T true *ᵥ u) v
  · simpa [volume, add_mul, vecMulVec_mul, sub_add_eq_add_sub] using k h u (v ᵥ* T false)

theorem Tends.atLeast_of_isDiag (h : Tends false A T) (k : ∀ f b, (A b f).IsDiag) : AtLeast S τ A (volume T) := by
  choose d e using fun b f i => Subring.mem_bot.1 (h.mem b f i i)
  obtain rfl : A = fun b f => diagonal fun i => (d b f i : ℂ) := by simp only [e]; exact funext₂ fun b f => (k f b).diagonal_diag.symm
  have l f i : ∃ t, Tendsto (fun b : ℕ => (d b f i / b : ℝ)) atTop (𝓝 t) :=
    ⟨(T f i i).re, by simpa [Function.comp_def] using (Complex.continuous_re.tendsto _).comp (h.entry f i i)⟩
  choose t l using l
  obtain rfl : T = fun f => diagonal fun i => (t f i : ℂ) := funext₃ fun f i j => tendsto_nhds_unique (h.entry f i j) (by
    obtain rfl | n := eq_or_ne i j
    exacts [by simpa using (l f i).ofReal, by simp [n]])
  have p i : 0 < t false i := by simpa using h.posDef.diag_pos (i := i)
  have q i : (t false i)⁻¹ < t true i := by
    have k := h.schur.diag_pos (i := i)
    rw [Counts.schur, Matrix.sub_apply, inv_eq_right_inv (B := diagonal fun i => Complex.ofReal (t false i)⁻¹) (by simp [(p _).ne'])] at k
    simpa [-Complex.ofReal_inv] using k
  convert atLeast_diagonal (S := S) (τ := τ) l (Bool.forall_bool.2 ⟨p, fun i => (inv_pos.2 (p i)).trans (q i)⟩)
  simp only [fun i => max_eq_left (sub_pos.2 ((inv_lt_iff_one_lt_mul₀ (p i)).1 (q i))).le]
  rw [volume, diagonal_mul_diagonal, ← diagonal_one, diagonal_sub, det_diagonal]
  norm_cast

theorem Tends.atLeast_step {f K L} (h : Tends false A T) (k : IsMove (τ f) false K L)
    (p : AtLeast S τ (fun b => A b + Pi.single f (K b)) (volume (T + Pi.single f L))) : AtLeast S τ A (volume T) := fun r l => by
  obtain ⟨u, v, e⟩ := k.rank
  have e := e ▸ volume_affine h.volume_pos.ne' f u v
  have ε : 0 < (volume T - r) / 3 := by linarith
  filter_upwards [p _ (sub_lt_self _ ε),
    ((h.add (f := f) k).add (f := f) k).atMost_real (S := S) (τ := τ) _ (lt_add_of_pos_right _ ε)] with b p q W c
  obtain ⟨a, a', g, g', s, s', z⟩ := k.pencil b
  suffices W.density (A b + Pi.single f (K b)) (c + Pi.single f a) + W.density (A b + Pi.single f (K b)) (c + Pi.single f a') ≤
      W.density (A b + Pi.single f (K b) + Pi.single f (K b)) (c + Pi.single f a + Pi.single f a') + W.density (A b) c by
    linarith [p W (c + Pi.single f a), p W (c + Pi.single f a'), q W (c + Pi.single f a + Pi.single f a')]
  simp only [Sharp.density, ← add_div]
  rw [← realDim_products s s' z]
  have := W.sharp.size_pos
  gcongr
  refine sup_le (Submodule.map_le_iff_le_comap.2 fun _ => Sheaf.smul_mem_sections s') (Submodule.map_le_iff_le_comap.2 fun _ m => ?_)
  exact add_right_comm c _ _ ▸ Sheaf.smul_mem_sections s m

theorem Tends.atLeast (h : Tends false A T) : AtLeast S τ A (volume T) := by
  obtain ⟨K, m, p⟩ := h.exists_diag (τ true) true
  obtain ⟨K', m', q⟩ := h.exists_diag (τ false) false
  let P (A : ℕ → Twist ι) (T : Twist ι) := AtLeast S τ A (volume T)
  exact h.descent (P := P) (f := true) m atLeast_step fun _ h => h.descent (P := P) (f := false) m' atLeast_step fun _ h =>
    h.atLeast_of_isDiag (by simp [p, q])
