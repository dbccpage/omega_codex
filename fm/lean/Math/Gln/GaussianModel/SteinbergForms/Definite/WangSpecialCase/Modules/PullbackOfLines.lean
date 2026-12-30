import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Modules.Defs
import Gln.GaussianModel.SteinbergForms.Minors.Nets.CoxRing

noncomputable section
namespace SteinbergForms.Definite.Wang.Slide
open Minors SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Picard SteinbergForms.Lam Set
open SteinbergRankThree.Bundles (IsUnitFn)
open Matrix.GeneralLinearGroup (scalar)
open scoped NNReal

variable [Datum] (t : Slide)

@[simps] instance instOne : One Slide := ⟨1, 1, id, by simp, 1, one_mem _, fun _ => ⟨1, by rw [map_one, one_smul]; rfl⟩⟩

def pt (z : Hs₂) : Hs₂ := unitMat t.d⁻¹ • z
def conj : Γ ≃* Γ := MulAut.conjNormal t.d⁻¹

theorem val_conj (γ) : (t.conj γ).1 = t.d⁻¹ * γ * t.d := by rw [conj, MulAut.conjNormal_apply, inv_inv]
theorem toGd_move_eq_inv_mul (g) : LeafGroup.toTranslationGroup (t.move g) = (toTranslationGroup t.d)⁻¹ * (LeafGroup.toTranslationGroup g * t.h) := eq_inv_mul_of_mul_eq (t.eq g)

theorem continuous_move : Continuous t.move := LeafGroup.isOpenEmbedding_groupInclusion.isEmbedding.continuous_iff.2 (by simp only [Function.comp_def, toGd_move_eq_inv_mul]; fun_prop)

theorem move_smul (γ : Γ) (g) : t.move (γ • g) = t.conj γ • t.move g :=
  LeafGroup.isOpenEmbedding_groupInclusion.injective (by simp [SteinbergForms.Lam.smul_G, toGd_move_eq_inv_mul, val_conj, mul_assoc])

theorem pt_smul (γ : Γ) (z) : t.pt (γ • z) = t.conj γ • t.pt z := by simp [pt, SteinbergForms.Lam.smul_eq_unitMat, val_conj, mul_smul]

theorem exists_deep (i) : ∃ s, (∀ k, s ∈ SteinbergForms.Hs.stab k) ∧ (∀ z, t.pt z i = s • z i) ∧ ∀ γ, Γ.toSL (t.conj γ) i = s * Γ.toSL γ i * s⁻¹ := by
  obtain ⟨s, mem, h⟩ := t.near
  obtain ⟨c, h⟩ := h i
  obtain ⟨c, rfl⟩ : IsUnit c := Ne.isUnit fun z => (unitMat t.d i).ne_zero (by rw [h, z, zero_smul])
  replace h : unitMat t.d i = scalar (Fin n) c * (s i).toGL := Units.ext (h.trans (Algebra.smul_def ..))
  have comm (x : GL (Fin n) ℚ_[ℓ]) : Commute (scalar (Fin n) c) x := Units.ext (Algebra.commutes c.1 x.1)
  have fix (z : SteinbergForms.Hs m) : scalar (Fin n) c • z = z := coord_injective <| funext fun i => by
    simp [SteinbergForms.Hs.coord_eq, SteinbergForms.Hs.vec_smul, SteinbergForms.Hs.factor, SteinbergForms.Hs.form_apply, Matrix.diagonal_apply, Algebra.smul_def, apply_ite]
  refine ⟨(s i)⁻¹, fun k => inv_mem (SteinbergForms.Hs.normStabiliser_le_stab k (mem i trivial)), fun z => ?_, fun γ => Matrix.SpecialLinearGroup.toGL_injective ?_⟩
  · rw [pt, Pi.smul_apply', map_inv, Pi.inv_apply, h, inv_smul_eq_iff, mul_smul, fix, ← SteinbergForms.Hs.sl_smul, smul_inv_smul]
  simp only [map_mul, map_inv, Γ.toGL_toSL, val_conj, Pi.mul_apply, Pi.inv_apply, h, mul_inv_rev, inv_inv, mul_assoc]
  rw [← (comm _).left_comm, inv_mul_cancel_left]

variable {ι : Type} (τ : ι → Slide)

def moves (g : ι → LeafGroup) (a : ι) : LeafGroup := (τ a).move (g a)
def pts (z : ι → Hs₂) (a : ι) : Hs₂ := (τ a).pt (z a)
def conjs (γ : ι → Γ) (a : ι) : Γ := (τ a).conj (γ a)

@[simp] theorem moves_one : moves (1 : ι → Slide) = id := rfl
@[simp] theorem pts_one (z : ι → Hs₂) : pts 1 z = z := funext fun _ => by simp [pts, pt]
theorem moves_smul (γ g) : moves τ (γ • g) = conjs τ γ • moves τ g := funext fun _ => move_smul ..
theorem pts_smul (γ z) : pts τ (γ • z) = conjs τ γ • pts τ z := funext fun _ => pt_smul ..
theorem continuous_moves : Continuous (moves τ) := continuous_pi fun a => (τ a).continuous_move.comp (continuous_apply a)

theorem conjs_mem {γ S} (h : γ ∈ fixes S) : conjs τ γ ∈ fixes S := mem_faceStabiliser.2 fun j k p => by
  obtain ⟨s, mem, -, e⟩ := (τ j.1).exists_deep j.2
  rw [mats_apply, conjs, e]; exact mul_mem (mul_mem (mem k) (mem_faceStabiliser.1 h j k p)) (inv_mem (mem k))

theorem above_pts {z p} (h : Above z p) : Above (pts τ z) p := fun j => by
  obtain ⟨s, mem, e, -⟩ := (τ j.1).exists_deep j.2
  rw [pts, e]; exact (h j).smul fun k _ => mem k

theorem pts_mem_star {o : Minors.Germ ι} {z} (h : z ∈ o.star) : pts τ z ∈ o.star := fun a i => by
  obtain ⟨s, mem, e, -⟩ := (τ a).exists_deep i
  rw [pts, e, SteinbergForms.Hs.mem_star, SteinbergForms.Hs.tentFunction_smul_of_mem_stabilizer (mem _)]; exact SteinbergForms.Hs.mem_star.1 (h a i)

variable [Fintype ι] (μ ν : Minors.Lines ι)

theorem isFn_pts : IsFn ⊥ (pts τ) := isFn_pi fun a => isFn_pair_smul (isFn_apply (A := fun _ => Hs₂) a) _

def rel (g : ι → LeafGroup) (z : ι → Hs₂) : ℝ≥0 := μ.1.ω g z / (Minors.canonicalPowerProduct₂ ι (Minors.degree μ)).1.ω g z

theorem rel_smul (γ : ι → Γ) (g z) : rel μ (γ • g) (γ • z) = rel μ g z := by
  rw [rel, ← μ.1.keeps γ, ← (Minors.canonicalPowerProduct₂ ι _).1.keeps γ, Minors.canons_degree, inv_smul_smul, inv_smul_smul]
  exact mul_div_mul_left _ _ (by simp)

theorem exists_unit : ∃ f, IsUnitFn f ∧
    ∀ g z, (Minors.canonicalPowerProduct₂ ι (Minors.degree μ)).1.ω g z * rel μ (moves τ g) (pts τ z) = ‖f z‖₊ * μ.1.ω (moves τ g) (pts τ z) := by
  let U : Submonoid ((ι → Hs₂) → ℝ≥0) := ⟨⟨{ρ | ∃ f, IsUnitFn f ∧ ∀ z, ρ z = ‖f z‖₊ * ρ (pts τ z)}, fun ⟨_, a, h⟩ ⟨_, b, k⟩ =>
    ⟨_, a.mul b, fun z => by rw [Pi.mul_apply, h, k, nnnorm_mul, mul_mul_mul_comm]; rfl⟩⟩, _, .one, by simp⟩
  have one (a j) : (fun z => SteinbergForms.Lam.canon (z a j)) ∈ U := by
    obtain ⟨s, -, e, -⟩ := (τ a).exists_deep j
    refine ⟨fun z => ((z a j).factor s.toGL)⁻¹ ^ (m + 1), .pow (.inv ⟨(SteinbergForms.Hs.isFn_factor _).comp (isFn_half (a, j)),
      SteinbergForms.Hs.isFn_factor_inv (isFn_half (a, j)) _, by simp⟩) _, fun z => ?_⟩
    simp only [pts, e]; rw [SteinbergForms.Hs.sl_smul, SteinbergForms.Lam.canon_smul]; simp
  obtain ⟨f, u, e⟩ : _ ∈ U := prod_mem (t := .univ) fun a _ => prod_mem (t := .univ) fun j _ => pow_mem (one a j) (Minors.degree μ a j)
  refine ⟨f, u, fun g z => ?_⟩
  have e := e z
  simp only [Finset.prod_apply, Pi.pow_apply] at e
  rw [Minors.canons_ω, e, ← Minors.canons_ω _ (moves τ g), mul_assoc, rel, mul_div_cancel₀ _ (Minors.canons_pos ..).ne']

@[simps] def line : Minors.PiLine ι where
  __ := μ.1
  ω g z := (Minors.canonicalPowerProduct₂ ι (Minors.degree μ)).1.ω g z * rel μ (moves τ g) (pts τ z)
  keeps γ g z := by rw [moves_smul, pts_smul, rel_smul, ← mul_assoc, ← Minors.canons_degree, Line.keeps]
  step R := by
    obtain ⟨f, -, e⟩ := exists_unit τ μ
    obtain ⟨R', h⟩ := (isFn_pts τ).exists_mapsTo R
    simp only [e]
    exact ((μ.1.step R').comp (continuous_moves τ) (continuous_moves τ).measurable).map fun w (z : region _ R) => ‖f z‖₊ * w ⟨_, h z.2⟩
  nef g := by
    obtain ⟨f, u, e⟩ := exists_unit τ μ
    simp only [e]
    exact u.1.nef.semiample.mul ((μ.1.nef _).comp (isFn_pts τ))

theorem line_add : line τ (μ + ν) = line τ μ + line τ ν := by
  ext : 3; · rfl
  simp only [line_ω, rel, map_add, AddSubmonoid.coe_add, Line.add_ω]; ring

theorem line_canons (k) : line τ (Minors.canonicalPowerProduct₂ ι k) = Minors.canonicalPowerProduct₂ ι k := by
  ext : 3; · rfl
  simp only [line_ω, rel, Minors.degree_canons, div_self (Minors.canons_pos ..).ne', mul_one]

theorem line_one : line 1 μ = μ := by
  ext : 3; · rfl
  simp only [line_ω, rel, moves_one, pts_one, id, mul_div_cancel₀ _ (Minors.canons_pos ..).ne']

variable {μ ν}

theorem line_below (h : μ.1.Below ν.1) : (line τ μ).Below (line τ ν) := ⟨h.1, h.2.imp fun C l g z => by
  simp only [line_ω, rel, Minors.degree_congr h.1]; grw [l]; exact le_of_eq (by ring)⟩

theorem line_pos (h : Minors.Positive μ) (g z) : 0 < (line τ μ).ω g z := mul_pos (Minors.canons_pos ..) (div_pos (h ..) (Minors.canons_pos ..))

end SteinbergForms.Definite.Wang.Slide
