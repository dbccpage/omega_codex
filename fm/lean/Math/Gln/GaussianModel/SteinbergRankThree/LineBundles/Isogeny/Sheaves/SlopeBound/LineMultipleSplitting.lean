import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.SlopeBound.MultiplicationDivision
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.ThetaFunctions.DirectImage
noncomputable section
namespace SteinbergRankThree.Isogeny.Sheaf.Bound
open GaussianFoundations Lin.Sub Filter
open scoped UpperHalfPlane
variable {K : Lin} [Ranked K] [Scalars K] {ν ι α : Type} [Fintype ν] [Fintype ι] {τ : Bool → ℍ}
  {V : ι → Twist τ ν} {A B : Subsheaf K ν ι} {f : Bool} {s : ν → ℤ} {x : Point ν} {n : ℤ} {c t : ℂ} {φ : ℂ → ι → K.M} {k : ℕ}

theorem dim_le_sum {P : FunctionSpace K ℂ ι} {R : α → FunctionSpace K ℂ ι} {T : α → (ℂ → ι → K.M) →ₗ[ℂ] ℂ → ι → K.M} (t : ∀ q, IsLocal (T q)) (r : ∀ q, IsSpace (R q))
    (F : Finset α) (h : IsSpace P) (l : ∀ q, P.map (T q) ≤ R q) (z : ∀ φ ∈ P, (∀ q ∈ F, T q φ = 0) → φ = 0) : dim P ≤ ∑ q ∈ F, dim (R q) := by
  induction F using Finset.cons_induction generalizing P with
  | empty =>
    refine ciSup_le fun F => (rk_eq_zero.2 (le_bot_iff.1 fun w m => ?_)).le
    obtain ⟨φ, k, rfl⟩ := h.mem_values.1 m
    rw [z φ k (by simp)]; exact zero_mem _
  | cons a F m ih =>
    rw [← h.dim_map (t a), Finset.sum_cons, add_comm]
    exact add_le_add ((h.map (t a)).dim_mono (r a) (l a)) (ih (h.inf_comap (t a) .bot) (fun q => (Submodule.map_mono inf_le_left).trans (l q))
      fun φ m e => z φ m.1 (Finset.forall_mem_cons .. |>.2 ⟨m.2, e⟩))

omit [Fintype ν] in
theorem ray_mul (k : ℕ) (t : ℂ) : ray f (k • s) t = ray f s (k * t) := by unfold ray; congr; ext; simp; ring

omit [Fintype ν] in
theorem ray_plus (t u : ℂ) : x + ray f s t + ray f s u = x + ray f s (t + u) := by
  simp only [ray, add_assoc, ← Pi.single_add, mul_add]; rfl

open Classical in
variable (V A x) in
def Periodic : Prop := ∀ f s p, A.at (x + ray f s (period (τ f) p)) =
  mapC (.diagonal fun i => multiplier (τ f) ((V i).deg f s) ((V i).par f s x) p 0) (A.at x)

variable (V f s x n c) in
def piece (q : Fin k × Fin k) : (ℂ → ι → K.M) →ₗ[ℂ] ℂ → ι → K.M where
  toFun φ y i := splitPiece (τ f) ((V i).deg f s + n) ((V i).par f s x + c) (φ · i) q y
  map_add' _ _ := by ext; simp [splitPiece, fibreMean, Finset.sum_add_distrib]
  map_smul' r _ := by ext; simp [splitPiece, fibreMean, Finset.smul_sum, smul_comm r]

omit [Ranked K] [Fintype ι] in
theorem isLocal_piece (q : Fin k × Fin k) : IsLocal (piece (K := K) V f s x n c q) := by
  have h (a b u : Fin k × Fin k → ℂ) (i : ι) : ∃ r : ℂ × ι →₀ ℂ, ∀ φ : ℂ → ι → K.M, ∑ p, a p • b p • φ (u p) i = r.sum fun p c => c • φ p.1 p.2 :=
    ⟨∑ p, .single (u p, i) (a p * b p), fun φ => by rw [← Finsupp.linearCombination_apply]; simp [mul_smul, -Finsupp.single_mul]⟩
  exact fun _ i => h _ _ _ i

theorem piece_mem_at (p : 0 < k) (h : Periodic V A (x + ray f s t)) (q : Fin k × Fin k)
    (m : ∀ p : Fin k × Fin k, φ ((t + smallPeriod (τ f) p) / k) ∈ A.at (x + ray f (k • s) ((t + smallPeriod (τ f) p) / k))) :
    piece V f s x n c q φ t ∈ A.at (x + ray f s t) := by
  classical
  have z : (k : ℂ) ≠ 0 := mod_cast p.ne'
  simp only [ray_mul, mul_div_cancel₀ _ z, ← ray_plus, smallPeriod, h f s, mem_mapC] at m
  choose v hv e using m
  have a i : (V i).par f s (x + ray f s t) = (V i).par f s x + (V i).deg f s * t := by
    simp [Twist.par, Twist.deg, lineTwist, ray, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]; ring
  convert sum_mem (t := .univ) fun p _ => SMulMemClass.smul_mem (((k : ℂ) ^ 2 * multiplier (τ f) n (c - smallPeriod (τ f) q / k) (p.1.1, p.2.1) t)⁻¹ *
    expUnit (τ f) (-smallPeriod (τ f) q) ((t + smallPeriod (τ f) p) / k)) (hv p)
  ext i
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [smallPeriod, ← e, matAct_apply, Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, smul_smul,
    Pi.smul_apply, a, ← multiplier_shift, zero_add, add_sub_assoc, multiplier_add]
  congr 1
  have := multiplier_ne_zero (τ := τ f) (d := (V i).deg f s) (c := (V i).par f s x) (p.1.1, p.2.1) t
  field_simp

variable [Complete K] [Fintype α]

theorem dim_le_split (p : 0 < k) (b : ∀ᶠ t in generic ℂ, Periodic V B (x + ray f s t)) {y : α → ℂ} (a : ∀ j, Periodic V A (x + ray f s (y j))) (n c) :
    dim (sectionsInSubAtPoints V A B f (k • s) x (k ^ 2 * n) (k * c) fun j : α × Fin k × Fin k => (y j.1 + smallPeriod (τ f) j.2) / k) ≤
      ∑ q : Fin k × Fin k, dim (sectionsInSubAtPoints V A B f s x n (c - smallPeriod (τ f) q / k) y) := by
  have z : (k : ℂ) ≠ 0 := mod_cast p.ne'
  refine dim_le_sum (T := piece V f s x n c) isLocal_piece (fun _ => isSpace_held_sections) _ isSpace_held_sections (fun q => le_inf ?_ ?_) fun φ _ e => ?_
  · obtain ⟨h₁, h₂⟩ := (le_sections_iff isSpace_sections).1 (le_refl (sections V B f (k • s) x (k ^ 2 * n) (k * c)))
    refine (Submodule.map_mono inf_le_left).trans ((le_sections_iff (isSpace_sections.map (isLocal_piece q))).2 ⟨?_, ?_⟩)
    · refine Submodule.map_le_iff_le_comap.2 (h₁.trans (Submodule.span_le.2 ?_))
      rintro _ ⟨g, v, h, rfl⟩
      refine Submodule.subset_span ⟨fun i => splitPiece (τ f) ((V i).deg f s + n) ((V i).par f s x + c) (g i) q, v, fun i =>
        Sec.cast (Sec.splitPiece (Sec.cast (h i) ?_ ?_) q) rfl (add_sub_assoc ..), ?_⟩
      · simp only [Twist.deg, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]; ring
      · simp [Twist.par, lineTwist, mul_assoc, ← Finset.mul_sum, mul_add (k : ℂ)]
      · ext; simp [piece, splitPiece, fibreMean, Finset.sum_smul, mul_smul]
    · filter_upwards [b, eventually_all.2 fun r : Fin k × Fin k => (tendsto_generic (φ := fun t => (t + smallPeriod (τ f) r) / k) (by fun_prop)
        fun t => ⟨t * k - smallPeriod (τ f) r, by simp [p.ne']⟩).eventually h₂] with t b h
      rintro _ ⟨φ, m, rfl⟩
      exact piece_mem_at p b q fun r => h r m
  · refine le_iInf fun j => ?_
    rintro _ ⟨φ, m, rfl⟩
    exact piece_mem_at p (a j) q fun r => (mem_held_iff.1 m).2 (j, r)
  · ext t i
    rw [← congrFun (join_split (τ := τ f) (d := (V i).deg f s + n) (c := (V i).par f s x + c) p (φ · i)) t]
    exact Finset.sum_eq_zero fun q m => smul_eq_zero_of_right _ (congrFun₂ (e q m) _ i)
