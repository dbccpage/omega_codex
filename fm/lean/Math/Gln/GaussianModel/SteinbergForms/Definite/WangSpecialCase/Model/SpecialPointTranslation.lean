import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Defs
import Gln.GaussianModel.SteinbergForms.Model.GenericLimit
import Gln.GaussianModel.SteinbergForms.Deformation.Sections.TrivialDeformation

noncomputable section

namespace SteinbergForms.Definite.Wang.Coordinates

open NumberField GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half CM SteinbergForms.Deform SteinbergForms.Model Filter Topology
open SteinbergRankThree (AdicField)
open scoped MatrixGroups

variable [Datum] {k : (Full D)ˣ}

theorem turn_one : IsTurn 1 := ⟨one_mem _, ⟨1, by simp, fun _ _ => ⟨1, by simp⟩⟩, by simp⟩

theorem turn_inv (t : IsTurn k) : IsTurn k⁻¹ := by
  obtain ⟨a, e, pow⟩ := t.norm
  exact ⟨inv_mem t.unit, ⟨a⁻¹, by
    have z : a ≠ 0 := fun z => (unitReducedNorm k).ne_zero (by simp [e, z])
    exact left_inv_eq_right_inv (a := reducedNorm₂ k.1) (by rw [← map_mul]; simp) (by rw [e, ← map_mul, mul_inv_cancel₀ z, map_one]),
    fun v l => let ⟨b, e⟩ := pow v l; ⟨b⁻¹, by rw [inv_pow, e, map_inv₀]⟩⟩,
    fun w x => Commute.units_inv_right (u := Units.map (realSplit D ∅ w).mat.toMonoidHom k) (t.real w x)⟩

theorem turn_plain (t : IsTurn k) : Plain k :=
  ⟨t.unit, fun w => (Algebra.IsCentral.mem_center_iff ℂ).1 (Subalgebra.mem_center_iff.2 (t.real w))⟩

theorem turn_modulus (t : IsTurn k) : modulus k = 1 := by
  obtain ⟨δ, g, rfl⟩ := mem_Gt.1 (mem_tilde_iff_nrd.2 (t.norm.imp fun _ => And.left)); simp

theorem turn_mem (t : IsTurn k) : Full.toAddr k ∈ ExtendedGroup := mem_tilde_iff_nrd.2 (t.norm.imp fun _ e => by simp [Full.toAddr, e.1])

open Classical in
def address (k : (Full D)ˣ) : Gd := if h : Full.toAddr k ∈ ExtendedGroup then Gd.mk ⟨_, h⟩ else 1

theorem address_eq (u : ExtendedGroup) (e : u.1 = Full.toAddr k) : address k = Gd.mk u := by simp [address, ← e]
@[simp] theorem address_one : address 1 = 1 := by rw [address_eq 1 (by simp), map_one]

theorem conj_toGc (k g) : LeafGroup.conj (Full.toAddr k) (Full.toGc g) = Full.toGc (G.conj k g) :=
  congrArg G.toGc (Subtype.ext (show Full.toAddr k * Full.toAddr g.1 * (Full.toAddr k)⁻¹ = Full.toAddr (k * g.1 * k⁻¹) by simp))

theorem conj_incl (p : Plain k) (r) : LeafGroup.conj (Full.toAddr k) (realFactor.incl r) = realFactor.incl r := by
  obtain ⟨g, rfl⟩ := ArchimedeanGroup.ofD_surjective r
  rw [incl_ofD, Full.toGc_toG, conj_toGc]
  exact congrArg _ (Subtype.ext (p.commute g).mul_inv_cancel)

theorem proj_conj (p : Plain k) (g) : realFactor.proj (LeafGroup.conj (Full.toAddr k) g) = realFactor.proj g := by
  obtain ⟨g, rfl⟩ := Full.isOpenQuotientMap_toGc.surjective g
  rw [conj_toGc, ← Full.toGc_toG, ← Full.toGc_toG, proj_toG, proj_toG]
  refine congrArg _ (funext fun w => Subtype.ext ?_)
  obtain ⟨c, e : (realSplit D ∅ w).mat k.1 = _⟩ := p.2 w
  show (realSplit D ∅ w).mat (k.1 * g.1.1 * k⁻¹.1) = (realSplit D ∅ w).mat g.1.1
  rw [map_mul, map_mul, e, Algebra.commutes, ← e, ← map_mul, ← map_mul, k.mul_inv_cancel_right]

theorem extend_conj (p : Plain k) (α g) : realFactor.extend α (LeafGroup.conj (Full.toAddr k) g) = LeafGroup.conj (Full.toAddr k) (realFactor.extend α g) := by
  simp only [RealFactor.extend_apply, proj_conj p, map_mul (LeafGroup.conj _), conj_incl p]

variable (k) in
structure Shift where
  δ : D'ˣ
  start : G
  eq : start.1 = unitAddr δ * Full.toAddr k
  c : Fin 2 → ℚ_[ℓ]ˣ
  s : LocalSL
  bounded (j) : IsBounded 0 (s j).toGL
  mat (j) : unitMat δ j = .scalar (Fin n) (c j) * (s j).toGL

theorem exists_special (a : GL (Fin n) ℚ_[ℓ]) {b} (e : b ^ n = a.1.det) : ∃ (c : ℚ_[ℓ]ˣ) (s : SL(n, ℚ_[ℓ])), a = .scalar (Fin n) c * s.toGL := by
  have z : b ≠ 0 := ne_zero_pow n_ne_zero (e ▸ a.det_ne_zero)
  refine ⟨.mk0 b z, ⟨b⁻¹ • a.1, by simp [← e, z]⟩, Units.ext (.trans ?_ (Matrix.smul_eq_diagonal_mul ..))⟩
  exact (smul_inv_smul₀ z _).symm

theorem scalar_commute (c : ℚ_[ℓ]ˣ) (a : GL (Fin n) ℚ_[ℓ]) : Commute (.scalar (Fin n) c) a := Units.ext (Matrix.scalar_commute c.1 (.all _) a.1)

theorem nonempty_shift (t : IsTurn k) : Nonempty (Shift k) := by
  obtain ⟨a, e, pow⟩ := t.norm
  have z : a ≠ 0 := fun z => (unitReducedNorm k).ne_zero (by simp [e, z])
  obtain ⟨d, norm⟩ : ∃ d : D'ˣ, baseReducedNorm d.1 = a⁻¹ :=
    let ⟨d, e⟩ := baseReducedNorm_surjective (B := D') a⁻¹; ⟨.mk0 d fun h => inv_ne_zero z (by simp [← e, h]), e⟩
  have root (i : Fin 2) : ∃ b, b ^ n = (unitMat d i).1.det := by
    obtain ⟨b, e⟩ := pow (lam i) (not_not.1 fun h => notMem_excludedPlaces h (lam_mem i))
    obtain ⟨x, f⟩ : ∃ b, b ^ n = embL i a :=
      ⟨(atL i).equiv b, (map_pow ..).symm.trans ((congrArg _ e).trans (SteinbergRankThree.completionEquiv_algebraMap ..))⟩
    fin_cases i
    exacts [⟨x, by simpa [norm] using f⟩, ⟨x⁻¹, by simpa [norm] using f⟩]
  choose c s mat using fun i => exists_special _ (root i).choose_spec
  have o : ∀ᶠ g : LocalSL in 𝓝 1, ∀ e i j, ‖(g e).1 i j‖ ≤ 1 := eventually_all.2 fun e => eventually_all.2 fun i => eventually_all.2 fun j =>
    mem_of_superset (((IsUltrametricDist.isOpen_closedBall (0 : ℚ_[ℓ]) one_ne_zero).preimage (f := fun g : LocalSL => (g e).1 i j)
      ((continuous_subtype_val.comp (continuous_apply e)).matrix_elem i j)).mem_nhds (by by_cases c : i = j <;> simp [c])) fun _ => mem_closedBall_zero_iff.1
  obtain ⟨γ, u, v⟩ := Γ.denseRange_toSL.mem_nhds ((continuous_mul_const s).tendsto' s⁻¹ 1 (inv_mul_cancel s) (o.and (continuous_inv.tendsto' 1 1 inv_one o)))
  refine ⟨γ * d, Γ.toG γ * ⟨unitAddr d * Full.toAddr k, mem_G.2 ?_⟩, by rw [map_mul, mul_assoc]; rfl, c, Γ.toSL γ * s,
    fun e i j => (pow_zero (ℓ : ℝ)).symm ▸ ⟨u e i j, v e i j⟩, fun j => ?_⟩
  · simpa [Full.toAddr, e, norm] using congr(algebraMap F Scal $(inv_mul_cancel₀ z))
  rw [map_mul, Pi.mul_apply, Pi.mul_apply, map_mul, Γ.toGL_toSL, mat, (scalar_commute ..).left_comm]

namespace Shift

variable (𝔡 : Shift k) {z : Hs₂}

def move : G ≃ₜ G := .trans ⟨(G.conj (unitAddr 𝔡.δ)).toEquiv, G.continuous_conj continuous_const continuous_id,
  (G.continuous_conj (h := fun _ => (unitAddr 𝔡.δ)⁻¹) continuous_const continuous_id).congr fun _ => by simp⟩ (.mulRight 𝔡.start)

theorem val_move (y) : (𝔡.move y).1 = unitAddr 𝔡.δ * (y.1 * Full.toAddr k) := by
  show unitAddr 𝔡.δ * y.1 * (unitAddr 𝔡.δ)⁻¹ * 𝔡.start.1 = _
  rw [𝔡.eq]; group

theorem move_mul (y u) : 𝔡.move (y * u) = 𝔡.move y * G.conj (Full.toAddr k⁻¹) u := Subtype.ext <| by
  rw [Subgroup.coe_mul, val_move, val_move, G.val_conj]; simp [mul_assoc]

theorem place (y z) : Lam.place (G.toGc (𝔡.move y)) (unitMat 𝔡.δ • z) = (address k)⁻¹ • Lam.place (G.toGc y) z := by
  have e := address_eq (k := k) ((toGt 𝔡.δ * G.toGt y)⁻¹ * G.toGt (𝔡.move y)) (inv_mul_eq_of_eq_mul ((𝔡.val_move y).trans (mul_assoc ..).symm))
  rw [Lam.place, Lam.place, smul_smul]
  exact (Lam.smul_point_eq_iff.2 ⟨𝔡.δ, by simp [e, mul_assoc], rfl⟩).symm

theorem tendsto : Tendsto 𝔡.move Length.typical Length.typical := fun _ ⟨_, o, d, h⟩ => by
  let e := 𝔡.move.prodCongr ((Homeomorph.mulLeft 𝔡.s).trans (.mulRight 𝔡.s⁻¹))
  refine ⟨_, o.preimage e.continuous, d.preimage e.isOpenMap, fun γ g m => h (MulAut.conjNormal 𝔡.δ γ) _ (Set.mem_of_eq_of_mem (Prod.ext (Subtype.ext ?_)
    (funext fun j => Matrix.SpecialLinearGroup.toGL_injective ?_)) (Set.mem_preimage.1 m))⟩
  · show unitAddr (𝔡.δ * γ.1 * 𝔡.δ⁻¹) * (𝔡.move g).1 = (𝔡.move (Γ.toG γ * g)).1
    rw [val_move, val_move, show (Γ.toG γ * g).1 = unitAddr γ.1 * g.1 from rfl, map_mul, map_mul, map_inv]; group
  show (Γ.toSL _ j).toGL = (𝔡.s j * Γ.toSL γ j * (𝔡.s j)⁻¹).toGL
  rw [Γ.toGL_toSL, MulAut.conjNormal_apply]
  simp only [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, Γ.toGL_toSL, 𝔡.mat]
  exact .trans (by group) (scalar_commute (𝔡.c j) _).mul_inv_cancel

theorem smul_eq (z : Hs₂) : unitMat 𝔡.δ • z = (fun j => (𝔡.s j).toGL : LocalGL₂) • z := funext fun j => by
  rw [Pi.smul_apply', 𝔡.mat, mul_smul]; exact SteinbergForms.Deform.scalar_smul ..

theorem mem (h : z ∈ region Hs₂ 0) : unitMat 𝔡.δ • z ∈ region Hs₂ 0 := 𝔡.smul_eq z ▸ mem_region_pi.2 fun j => (𝔡.bounded j).mem (mem_region_pi.1 h j)

variable {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {α : Type} [Fintype α] {B : Bounds} {r : Width}

theorem computes (X : Deformation (Option α) K 6 B r) (h : z ∈ region Hs₂ 0) {g} {c : Theta.Config K α} (e : (X.fibre g (unitMat 𝔡.δ⁻¹)⁻¹ z).Computes c) :
    (X.fibre g 1 (unitMat 𝔡.δ • z)).Computes c := by
  let a (j) : LocalGL₂ := Pi.mulSingle j (𝔡.s j).toGL
  have prod : (fun j => (𝔡.s j).toGL) = 1 * a 0 * a 1 := funext (Fin.forall_fin_two.2 (by simp [a]))
  have m : a 1 • z ∈ region Hs₂ 0 := mem_region_pi.2 (Fin.forall_fin_two.2
    ⟨by simpa [a] using mem_region_pi.1 h 0, by simpa only [a, Pi.smul_apply', Pi.mulSingle_eq_same] using (𝔡.bounded 1).mem (mem_region_pi.1 h 1)⟩)
  rw [map_inv, inv_inv, show unitMat 𝔡.δ = (fun j => .scalar (Fin n) (𝔡.c j)) * fun j => (𝔡.s j).toGL from funext 𝔡.mat, X.scalar, prod] at e
  rw [smul_eq, prod, one_mul, mul_smul]
  exact (e.near (X.vertex 1 g _ (𝔡.bounded 1) z (region_mono (by simp) h) (mem_region_pi.1 h _))).near
    (X.vertex 0 g 1 (𝔡.bounded 0) _ (region_mono (by simp) m) (mem_region_pi.1 m _))

end Shift

end SteinbergForms.Definite.Wang.Coordinates
