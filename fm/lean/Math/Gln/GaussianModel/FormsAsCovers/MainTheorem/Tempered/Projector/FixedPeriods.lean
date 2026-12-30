import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.Projector.CasimirPolynomials
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.Projector.LeftDerivation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.MatrixCoefficients.BoundedTranslations

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Leaf

open Infinity Infinity.Newton Infinity.Tail Matrix Asymptotics
open Finset hiding mk
open Capelli hiding Mat word Q
open Datum (Bd)
open scoped ContDiff

variable {n k N : ℕ} {ι κ : Type} {H σ : ℝ} {μ : Bool → Fin (k + 2) → ℂ} {x : Point n}

def tied (f : Forms n →ₗ[ℂ] Weights n) : Subalgebra ℂ (FormOperator n × Module.End ℂ (Weights n)) where
  carrier := {A | ∀ U, f (A.1 U) = A.2 (f U)}
  mul_mem' a b U := (a _).trans (congrArg _ (b U))
  add_mem' a b U := (f.map_add ..).trans congr($(a U) + $(b U))
  algebraMap_mem' := f.map_smul

theorem wirtinger_apply_empty (U : Forms n) (m : x ∈ dom n) (e v) : wirtingerDeriv e U x v ∅ = wirtingerDeriv e (U · ∅) x v := by simp [wirtingerDeriv, fderiv_apply (U.smooth.diff m)]

variable (a : Datum k H) (t : Fin (k + 1) → ℂ)

def spot (g : Mat (k + 2)) : Point (k + 2) := mk g a.x.2.1 (Fin.cons (yAt a.x) t ᵥ* rows a ᵥ* g)

theorem coord_eq (v : Fin (k + 2) → ℂ) (j) : v ᵥ* rows a ⬝ᵥ cols a j = v j := by simp [vecMul_eq_sum, sum_dotProduct, rows_cols]

theorem spot_mem {g : Mat (k + 2)} (h : g.det ≠ 0) : spot a t g ∈ dom _ := ⟨a.nat.mem.1, h⟩

theorem beta_spot {g : Mat (k + 2)} (h : g.det ≠ 0) : beta (spot a t g) = Fin.cons (yAt a.x) t ᵥ* rows a := by
  rw [beta, spot, mk_a, gm_mk, vecMul_vecMul, mul_nonsing_inv _ h.isUnit, vecMul_one]

theorem y_spot {g : Mat (k + 2)} (h : g.det ≠ 0) : yAt (spot a t g) = yAt a.x := by rw [← beta_p, beta_spot a t h]; exact coord_eq a _ 0

def slice : Forms (k + 2) →ₗ[ℂ] Weights (k + 2) where
  toFun U := ⟨fun g => U (spot a t (of g)) ∅, fun g h => contDiffAt_pi.1 ((U.smooth _ (spot_mem a t h)).comp (f := fun g => spot a t (of g)) g
    (by simp only [spot, mk, of_apply]; unfold vecMul dotProduct; simp only [of_apply]; fun_prop)) ∅, fun g h => congrFun (U.2.2 (spot a t (of g)) fun m => m.2 h) ∅⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem slice_apply (U g) : slice a t U g = U (spot a t (of g)) ∅ := rfl

theorem wirtinger_slice_eq (U e) {g} (h : (of g).det ≠ 0) (v) :
    wirtingerDeriv e (slice a t U) g v = wirtingerDeriv e U (spot a t (of g)) (mk (of v) 0 (beta (spot a t (of g)) ᵥ* of v)) ∅ := by
  rw [wirtinger_apply_empty _ (spot_mem a t h), beta_spot a t h]
  refine wirtinger_eq_of_eq_on_line ((slice a t U).diff h) (differentiableAt_pi.1 (U.smooth.diff (spot_mem a t h)) ∅) (fun c => congrArg (U · ∅) ?_) e
  change spot a t (of g + c • of v) = _
  apply point_ext₂ <;> simp [spot, vecMul_add, vecMul_smul, -vecMul_vecMul, -of_add_of, -smul_of]

theorem tied_left (e i j) : ((weyl e).T i j + (weyl e).β i * (weyl e).dσ j, leftDer e i j) ∈ tied (slice a t) := fun U => Weights.ext fun g h => by
  simp only [leftDer_apply h, wirtinger_slice_eq a t U e h, slice_apply, weyl_T, weyl_β, weyl_dσ, LinearMap.add_apply, Forms.add_apply, Module.End.mul_apply, Newton.mul_apply,
    wd_apply (spot_mem a t h), Coef.bar_apply, ← wirtinger_smul_right, ← wirtinger_add_right, ← beta_apply]
  refine congrArg (wirtingerDeriv _ U _ · ∅) ?_
  ext <;> simp [frameAt, Capelli.unit, mk, leftField, vecMul, dotProduct, ite_and] <;> simp [spot, mk, eq_comm]

theorem tied_right (e i j) : (rightD e i j, rightF e i j) ∈ tied (slice a t) :=
  traceless_pair (S := tied (slice a t)) (L := fun i j => (weyl e).R j i) (L' := fun i j => rightEnd e j i) (fun i j U => Weights.ext fun g h => by
  refine .trans (b := wirtingerDeriv e (slice a t U) g fun b c => (if i = c then 1 else 0) * g b j) ?_ (rightEnd_apply h ..).symm
  simp only [wirtinger_slice_eq a t U e h, slice_apply, R_apply _ _ _ _ (spot_mem a t h), Pi.add_apply, ExteriorFockSpace.wedge_apply, notMem_empty, ite_false, add_zero]
  refine congrArg (wirtingerDeriv _ U _ · ∅) ?_
  rw [rightField, ← beta_gm (spot_mem a t h)]; generalize beta _ = β
  ext <;> simp [spot, mk, vecMul, dotProduct, gm]) i j

variable (μ) in
def cuspidal : Submodule ℂ (Forms (k + 2)) where
  carrier := {U | ∀ B ∈ ops _, ∀ H (a : Datum k H) t e, HasParameters (rightF e) (μ e) (slice a t (B U))}
  zero_mem' := by simp [HasParameters]
  add_mem' p q B b H a t e c := by simp only [map_add, smul_add, p B b H a t e c, q B b H a t e c]
  smul_mem' z _ p B b H a t e c := by rw [map_smul, map_smul, smul_comm, p B b H a t e c, smul_comm]

theorem cuspidal_of {U : Forms (k + 2)} (h : ∀ e, HasParameters (rightD e) (μ e) U) (L) : rightDerivWord L U ∈ cuspidal μ := fun B b H a t => by
  rw [← rightDerivWord_comm (rightD_comm (ops_le_special b))]
  induction L with
  | nil => exact fun e c => (capAt_pair (tied_right a t e) c _).symm.trans <| .trans (congrArg _ <|
    (LinearMap.congr_fun (mem_centralizer_singleton.1 (capAt_mem _ (fun _ _ => mem_centralizer_singleton.2 (rightD_comm (ops_le_special b) e _ _).symm) c)).eq U).symm.trans
      ((congrArg B (h e c)).trans (B.map_smul ..))) (map_smul ..)
  | cons q L p => exact hasCharacter_iff.1 ((congrArg _ (tied_right a t q.1 q.2.1 q.2.2 _)).mpr (hasCharacter_right (hasCharacter_iff.2 p) (rightF_mem _ _ _)))

variable (ι σ μ) in
def sources : Submodule ℂ (ι → Forms (k + 2)) where
  carrier := {U | U ∈ tame (harish σ ·.1) ι ∧ (∃ r, ∀ i, U i ∈ within _ r) ∧ 
    ∀ i, U i ∈ cuspidal μ}
  zero_mem' := ⟨zero_mem _, ⟨0, fun _ => zero_mem _⟩, fun _ => zero_mem _⟩
  add_mem' := fun ⟨a, ⟨r, b⟩, c⟩ ⟨a', ⟨s, b'⟩, c'⟩ => ⟨add_mem a a', ⟨r ⊔ s, fun i => add_mem (within_mono le_sup_left (b i)) (within_mono le_sup_right (b' i))⟩,
    fun i => add_mem (c i) (c' i)⟩
  smul_mem' z _ := fun ⟨a, ⟨r, b⟩, c⟩ => ⟨Submodule.smul_mem _ z a, ⟨r, fun i => Submodule.smul_mem _ z (b i)⟩,
    fun i => Submodule.smul_mem _ z (c i)⟩

theorem sources_op {B U} (b : B ∈ ops (k + 2)) (h : U ∈ sources ι σ μ) : (fun i => B (U i)) ∈ sources ι σ μ :=
  ⟨tame_op h.1 b, (diff_spreads (ops_le b) h.2.1.choose).imp fun _ s i => by simpa using s 1 le_rfl _ (by simpa using h.2.1.choose_spec i), 
    fun i A a => h.2.2 i (A * B) (mul_mem a b)⟩

theorem loses_op {B j} (b : B ∈ ops (k + 2)) : Loses (sources ι σ μ) j fun _ => B := loses_of (fun _ => rightD_comm (ops_le_special b)) fun _ => sources_op b

theorem solid_sources : Solid (sources (κ × Datum k H) σ μ) := fun U ⟨a, ⟨r, b⟩, c⟩ f bd => by
  obtain ⟨C, bd⟩ := isBigO_top.1 bd
  refine ⟨fun B m M => ?_, ⟨r, fun i => Submodule.smul_mem _ _ (b i)⟩, fun i => Submodule.smul_mem _ _ (c i)⟩
  obtain ⟨D, a⟩ := a B m M
  exact ⟨C * D, fun i x p q => by simpa [mul_assoc] using norm_mul_le_of_le (bd i.2) (a i x p q)⟩

theorem isCoef_slice (o : 0 ≤ σ) {U} (h : U ∈ smooth (sources ι σ μ) N) (j : κ → ι) (a : κ → Datum k H) (t : κ → _) :
    IsCoef σ μ N fun i => slice (a i) (t i) (U (j i)) := by
  refine ⟨fun i => (smooth_le h).2.2 (j i) 1 (one_mem _) H (a i) (t i),
    fun L l => (bdd_iff_below (u := fun i => rights L (slice (a i) (t i) (U (j i)))) (harish_moderate (n := k + 2) o).choose_spec).2 fun D d M => ?_⟩
  obtain ⟨B, b, e⟩ : ∃ B ∈ ops _, ∀ i, (B, D) ∈ tied (slice (a i) (t i)) := by
    induction d using Algebra.adjoin_induction with
    | mem _ m => obtain ⟨e, i, j, rfl⟩ := m; have w := within_ops (n := k + 2) e; exact ⟨_, add_mem (w.T i j) (mul_mem (w.β i) (w.dσ j)), fun _ => tied_left _ _ e i j⟩
    | algebraMap c => exact ⟨_, algebraMap_mem _ c, fun _ => (tied _).algebraMap_mem c⟩
    | add _ _ _ _ p q => obtain ⟨⟨_, x, p⟩, _, y, q⟩ := And.intro p q; exact ⟨_, add_mem x y, fun i => (add_mem (p i) (q i) :)⟩
    | mul _ _ _ _ p q => obtain ⟨⟨_, x, p⟩, _, y, q⟩ := And.intro p q; exact ⟨_, mul_mem x y, fun i => (mul_mem (p i) (q i) :)⟩
  have r (i) : (rightDerivWord L, rights L) ∈ tied (slice (a i) (t i)) := L.rec (tied _).one_mem fun q _ p => (mul_mem (tied_right _ _ q.1 q.2.1 q.2.2) p :)
  obtain ⟨C, le⟩ := (h L l).1 B b (H + 2 * M)
  refine ⟨|C|, abs_nonneg _, fun i g m => ?_⟩
  have := (congrArg (· g) (mul_mem (e i) (r i) (U (j i)))).symm
  refine (congrArg _ this).trans_le ((le (j i) _ (spot_mem (a i) (t i) m.1) ?_).trans (mul_le_mul_of_nonneg_right (le_abs_self _) ((harish_moderate o).choose_spec.nonneg g)))
  have := (a i).nat.size
  rw [size, y_spot _ _ m.1]
  change ‖(a i).x.2.1‖ + ‖(a i).x.2.1‖⁻¹ + ‖(of g).det‖ + ‖(of g).det‖⁻¹ + _ ≤ _
  rw [size] at this; linarith [m.2.1, m.2.2, show 0 ≤ ‖detAt (a i).x‖ + ‖detAt (a i).x‖⁻¹ by positivity]

def view : Forms (k + 2) →ₗ[ℂ] Weights (k + 2) :=
  Capelli.translate ⟨(cols a)ᵀ, rows a, mul_eq_one_comm.1 (Matrix.ext (rows_cols a)), Matrix.ext (rows_cols a)⟩ ⟨_, _, lat_mul a, mul_eq_one_comm.1 (lat_mul a)⟩ ∘ₗ slice a t

theorem view_apply (U h) : view a t U h = U (spot a t ((cols a)ᵀ * of h * lat a)) ∅ := rfl

theorem rgt_rightF_mem_tied (i j) : (rgt a i j, rightF false i j) ∈ tied (view a t) := fun U => by
  have this (i j U) : slice a t (rightD false i j U) = rightF false i j (slice a t U) := tied_right a t false i j U
  simp only [view, LinearMap.comp_apply]; rw [← Module.End.mul_apply (rightF ..), rightF_translate]
  simp [rgt, between, this]

theorem tied_lat : (latOp, leftFunDerivation false 0 0) ∈ tied (view a t) := fun U => by
  simp only [view, LinearMap.comp_apply]; rw [← Module.End.mul_apply (leftFunDerivation ..), leftF_mul_translate, Module.End.mul_apply]
  refine congrArg _ (Weights.ext fun g h => ?_)
  change _ = between (cols a) (rows a)ᵀ (leftFunDerivation false) 0 0 _ g
  rw [leftFunDerivation, traceless, between_less (cols_rows a), slice_apply, latOp_apply _ (spot_mem a t h)]
  have : ∑ i, ∑ j, (a.x.2.1 i * tau a.x j) • leftField i j g + (-((k + 2 : ℕ) : ℂ)⁻¹) • ∑ i, leftField i i g =
      of.symm (vecMulVec a.x.2.1 (tau a.x ᵥ* of g) + (-((k + 2 : ℕ) : ℂ)⁻¹) • of g) := by
    ext; simp [leftField, vecMulVec_apply, vecMul, dotProduct, mul_sum, mul_assoc]
  refine .trans (b := wirtingerDeriv false (slice a t U) g _) ?_ ((congrArg _ this.symm).trans (by
    simp only [wirtinger_add_right, wirtinger_sum_right, wirtinger_smul_right]; simp [less, between, leftDer_apply h, ← sub_eq_add_neg]; rfl))
  rw [wirtinger_slice_eq a t U _ h, Equiv.apply_symm_apply, latField, ← beta_gm (spot_mem a t h), ← tauCovector_eq_tau, ← tauCovector_eq_tau]; generalize beta _ = β
  refine congrArg (wirtingerDeriv _ U _ · ∅) ?_
  apply point_ext₂ <;> simp [spot, vecMul_add, vecMul_neg, vecMul_smul, vecMul_vecMulVec, -smul_of, -neg_smul]

theorem bd_le {M : Datum k H → Mat (k + 2)} (h : ∀ j, Bd (M · j)) : ∀ᶠ C in Filter.atTop, ∀ i j a, ‖M a i j‖ ≤ C :=
  Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => let ⟨C, h⟩ := isBigO_top.1 (h i j)
    (Filter.eventually_ge_atTop C).mono fun _ l a => (h a).trans (by simpa)

theorem isCoef_view (o : 0 ≤ σ) {U} (h : U ∈ smooth (sources ι σ μ) N) (j : κ → ι) (a : κ → Datum k H) (t : κ → _) :
    IsCoef σ μ N fun i => view (a i) (t i) (U (j i)) :=
  let ⟨C, p, q, r, s⟩ := ((bd_le (k := k) (H := H) bd_cols).and ((bd_le (k := k) (H := H) bd_rows).and ((bd_le (k := k) (H := H) bd_lat).and (bd_le (k := k) (H := H) bd_lat')))).exists
  (isCoef_slice o h j a t).sandwich o (C := C) fun i b c => ⟨⟨p c b (a i), q b c (a i)⟩, r b c (a i), s b c (a i)⟩

end FormsAsCovers.Summit.Tempered.Leaf
