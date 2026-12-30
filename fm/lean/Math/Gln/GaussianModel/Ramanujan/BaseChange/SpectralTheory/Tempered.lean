import Gln.GaussianModel.Ramanujan.BaseChange.SpectralTheory.CuspidalPart
import Gln.GaussianModel.Ramanujan.Automorphic.Spectrum.CommonEigenvector

noncomputable section
namespace RamanujanBound.Change.Spectral
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Cusp.Bounded Automorphic.Tate Filter Topology
open _root_.MeasureTheory.Measure (haar)
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace BoundedContinuousFunction Pointwise
variable {n d : ℕ} {E : Type} [Field E] [NumberField E] {v : Place E} {w : L2 n E} {h : Hecke n}

theorem exists_form {φ : GA n E →ᵇ ℂ} (r : Rep w φ) (o : w ∈ cusp n E ⊓ spherical n v) (ne : w ≠ 0) (e : ∀ h, ∃ c : ℂ, flatOp v h 0 w = c • w) :
    ∃ (ψ : GA n E → ℂ) (α : _), IsCuspForm ψ ∧ HasSatake v ψ α ∧ ∀ h, flatOp v h 0 w = value α h • w := by
  obtain ⟨g, z⟩ : ∃ g, φ g ≠ 0 := by contrapose! ne; exact (r.congr ne).ext rep_zero
  have u := r.unramified φ.continuous o.2
  have left := r.left φ.continuous
  obtain ⟨ψ, p⟩ : ∃ ψ : GA n E →ᵇ ℂ, ∀ x, ψ x = φ (flat x * (ray (-detPos g))⁻¹) := ⟨φ.compContinuous ⟨_, continuous_flat.mul_const _⟩, fun _ => rfl⟩
  replace z : ψ g ≠ 0 := by rwa [p, flat_apply, mul_inv_cancel_right]
  have move (x k) : ψ (x * matrixAt v k) = φ (flat x * (ray (-detPos g))⁻¹ * flatAt v k) := by rw [p, flat.map_mul, (commute_ray ..).inv_left.right_comm]; rfl
  choose c e using e
  have eigen (h x) : hecke v h 0 ψ x = c h * ψ x := by
    simp only [hecke, move, p x]
    exact congrFun ((r.flatOp u).unique (e h ▸ r.smul (c h)) (continuous_atOne φ.continuous _) (by fun_prop)) _
  obtain ⟨α, s⟩ := Spectrum.exists_satake (v := v) (φ := ψ) (fun e => z congr($e g)) (fun k o x => by rw [move, flatAt_eq o, u k o, p]) fun j =>
    ⟨_, DFunLike.ext _ _ fun x => (congrFun (Spectrum.coe_hecke j) x).trans <| ((inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.2
      (Real.sqrt_pos.2 (pnorm_pos v)).ne'))).1 ((hecke_gen x).symm.trans (eigen (gen n j) x))).trans (mul_assoc ..).symm⟩
  have inv (γ x) : ψ (global γ * x) = ψ x := by rw [p, p, flat.map_mul, flat_eq (detPos_global γ), mul_assoc, left]
  refine ⟨ψ, α, ⟨fun e => z congr($e g), ψ.continuous, ⟨_, ψ.norm_coe_le_norm⟩, inv, (isCuspidal_iff ψ.continuous inv).2 fun j a b x => ?_⟩, s, fun h => ?_⟩
  · simpa only [p, map_mul, flat_eq (detPos_unipotent _), mul_assoc] using (isCuspidal_iff φ.continuous left).1 (r.isCuspidal o.1 φ.continuous left) j a b _
  · rw [e, mul_right_cancel₀ z ((eigen h g).symm.trans congr($(hecke_satake (h := h) s) g))]

theorem excess_flatOp (e : HasDegree d h) {m} {c : ℂ} (p : flatOp v h m w = c • w) : excess (flatOp v (adjoint h * h) d) w = max (‖c‖ ^ 2 - 1) 0 • w :=
  star_mul_flatOp (v := v) (m := m) e ▸ excess_normal (by rw [flatOp, (unitary_comp _).star_op e]; exact op_comm) p

theorem flatOp_nonneg (e : HasDegree d h) : 0 ≤ flatOp v (adjoint h * h) d := star_mul_flatOp (v := v) (m := 0) e ▸ star_mul_self_nonneg _

theorem excess_cusp [NeZero n] (ram : RamanujanAt n v) (s : Small d h) (o : w ∈ cusp n E ⊓ spherical n v) : excess (flatOp v (adjoint h * h) d) w = 0 := by
  set Q := excess (flatOp v (adjoint h * h) d)
  have sym (x y) : ⟪Q x, y⟫_ℂ = ⟪x, Q y⟫_ℂ := isSelfAdjoint_excess.isSymmetric x y
  by_contra ne
  obtain ⟨V, _, ⟨y, m, ne⟩, r, keep⟩ := exists_finite (y := Q (Q w)) (eventually_away v) (isClosed_cusp.inter isClosed_fixed)
    (stable_cusp.inf (stable_spherical fun _ => id)) inf_le_left fun z => ne (inner_self_eq_zero.1 ((sym ..).trans (z w o)))
  have comm (h') : Commute Q (flatOp v h' 0) := op_comm.cfc_real _
  have c : Commute Q (cusp n E).starProjection := flatOp_cusp.cfc_real _
  obtain ⟨_, ⟨⟨a, b⟩, x, rfl⟩, ne, e⟩ := Spectrum.exists_common (· ∈ Set.range fun h : Hecke n => flatOp v h 0) (V ⊓ (cusp n E ⊓ spherical n v) ⊓ Q.range)
    ((Submodule.ne_bot_iff _).2 ⟨Q y, ⟨⟨keep _ (central_flatOp fun _ => id).excess c y m.1, mem_of_commute c m.2.1,
      spherical_map (fun k o => commute_excess (by simpa)) m.2.2⟩, y, rfl⟩, fun z => ne (by rw [sym, z, inner_zero_right])⟩)
    (by rintro _ ⟨h, rfl⟩ _ ⟨⟨a, b⟩, x, rfl⟩
        exact ⟨⟨keep _ (central_flatOp fun _ => id) flatOp_cusp _ a, mem_of_commute flatOp_cusp b.1, op_mem⟩, _, congr($(comm h) x)⟩)
    (by rintro x - _ _ ⟨h, rfl⟩ ⟨h', rfl⟩; exact congr($(op_comm.eq) x))
  obtain ⟨φ, r⟩ := r _ a
  obtain ⟨ψ, α, form, satake, e⟩ := exists_form r b ne fun h => e _ ⟨h, rfl⟩
  have : Q (Q x) = 0 := (excess_flatOp s.1 (e h)).trans (by
    rw [max_eq_right (sub_nonpos.2 (pow_le_one₀ (norm_nonneg _) (s.2 α (ram ψ α form satake)))), zero_smul])
  exact ne (inner_self_eq_zero.1 ((sym x (Q x)).trans (by rw [this, inner_zero_right])))

end RamanujanBound.Change.Spectral
