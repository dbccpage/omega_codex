import Gln.GaussianModel.RationalPoints.Isotropic.Powers.TwoMovingSites
import Gln.GaussianModel.RationalPoints.Isotropic.Powers.BellProperty
import Gln.GaussianModel.RationalPoints.TestFunctions.IdealsAndIdempotents

noncomputable section
namespace GaussianFoundations.Points.Isotropic
open Lin.Sub Filter Topology Galois Construction Construction.Flat MeasureTheory Equiv
open Function (Bijective Injective injective_of_subsingleton curry uncurry)
variable {Z : Flow} {k : Type} [Field k] [Ground k] {ι α β E : Type} [Finite ι] [Fintype α] [Fintype β] [AddCommGroup E] [Module ℝ E] {L L' : Lin} [World L]
  [World L'] [Sheaves L] [Places L] [Module k L.M] [Scalars k L] {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] [c.Equipped k]
  [ShiftRightModule c.spectrum E] [FiniteDimensional ℝ E] {I : Type} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {W : Stages c (Fin 2 → E) I} {u : E}
  (Λ : CopyLimit 𝒰 L L') [Uncountable k] {e : c.spectrum.N} {D ρ : ℝ}

theorem Source.hasIsotropic (S : Source k 𝒰 W u) (bell : S.limit.Spreads S.y e u ρ) (unit : Probe.mul u e = u) (self : star e = e) {d : ℕ}
    (mean : ∫ m, (m () ()).re ∂S.g.law = D) (p : 0 < D) (p' : 0 < d) (r : ρ = D / d) {n : Type} (val : E →ₗ[ℝ] Matrix n n ℂ) (inj : Injective val) :
    HasIsotropic k c d fun z => val (Probe.mul (Probe.rot z u) e) := by
  obtain ⟨L', _, ⟨Λ : CopyLimit 𝒰 L L'⟩⟩ := EquivariantLimit.exists_equivariantLimit 𝒰 (fun _ => L) (c := fun _ => 1) fun _ => one_pos
  obtain ⟨_, _, _⟩ := Λ.exists_scalars k
  obtain ⟨T⟩ := S.nonempty_setting
  obtain ⟨g, h⟩ := exists_joins Λ S T
  have A := someAt S T (injective_of_subsingleton fun _ : Unit => (true, 0))
  refine ⟨I, 𝒰, ‹_›, L', _, _, ‹_›, Λ, ‹_›, A.point Λ (), ⟨T.toSlots, g, h.copy, D, h.spread Λ bell unit mean p p' r⟩,
    A.point_line Λ _ ▸ Eval.rational _ Λ A.P.gives (A.finite_line _ _), A.taut Λ (fun _ => rfl) _, A.point_line Λ _ ▸ A.on_lines Λ 1 0 (), h.neutral, h.strict,
    A.point_line Λ _ ▸ h.inv A 1 0 (), fun {B B' q w w'} dB t x y => ?_⟩
  obtain ⟨A', β₁, β₂, int, all⟩ := Joins.pairing (B := Bool.rec B B') (w := Bool.rec w w') (win := Bool.rec x y) rfl h dB
  obtain ⟨back, b⟩ := val.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 inj)
  let first : E →ₗ[ℝ] Fin 2 → Bool → E := .single ℝ (fun _ => Bool → E) 0 ∘ₗ .single ℝ (fun _ => E) false
  let f (β : Form (Fin 2 → Bool → E)) := Complex.ofRealAm.toLinearMap ∘ₗ β.bil.flip (pair 0 u) ∘ₗ first ∘ₗ back
  have key β x : f β (val (Probe.mul x e)) = β.bil (pair x 0) (pair 0 u) := by
    have : first (Probe.mul x e) = Probe.mul (pair x 0) e ∧ Probe.mul (pair 0 u) e = pair 0 u := by
      constructor <;> ext i (_ | _) <;> fin_cases i <;> simp [first, pair, unit]
    simp [f, show ∀ x, back (val x) = x from LinearMap.congr_fun b, this.1, Form.bil_mul, self, this.2]
  refine ⟨(2 : ℂ) • (f β₁ + Complex.I • f β₂), .trans (by simp [key, mul_comm, mul_add]) int, fun z => ?_⟩
  rw [show (A.point Λ ()).copy q = A'.point Λ true from Point.ext (by simpa only [Point.hom_apply, At.point_line] using A.copy_lines Λ A' (b := true) t 1 0),
    show A.point Λ () = A'.point Λ false from Point.ext (by simpa [At.point_line] using A.copy_lines Λ A' (h := 1) (a := ()) (b := false) ⟨rfl, fun _ _ => rfl⟩ 1 0)]
  exact (all z).trans (by simp [key, mul_comm Complex.I, mul_add])

theorem theorem12_4_of_sources (h : ∀ {π} {e : c.spectrum.N}, e.Minimal π → ∃ (I : Type) (𝒰 : Ultrafilter I) (_ : Unbounded (𝒰 : Filter I))
    (W : Stages c (Fin 2 → e.ideal) I) (S : Source k 𝒰 W ⟨e, e.self_mem_ideal⟩) (D : ℝ), 0 < D ∧ ∫ m, (m () ()).re ∂S.g.law = 2 * D ∧
      S.limit.Spreads S.y e ⟨e, e.self_mem_ideal⟩ (D / ‖e‖ ^ 2)) : Theorem12_4 k c := by
  intro whole χ t n
  obtain ⟨q, hq⟩ := whole χ t
  obtain ⟨π, rfl, rfl⟩ : ∃ π : c.spectrum.Zero, π.char = χ ∧ π.t = t := ⟨⟨(χ, t), n⟩, rfl, rfl⟩
  obtain ⟨e, m⟩ := Zeros.Spectrum.N.exists_minimal π
  obtain ⟨r, pos, tr, -, en⟩ := m.energy
  obtain ⟨I, 𝒰, _, W, S, D, p, mean, bell⟩ := h m
  obtain ⟨y, real, ey⟩ := e.real {π}
  classical
  refine ⟨π.rep, π.t, π.irreducible, .inl ⟨π.char_rep, rfl⟩, e.val π, (if π.bar = π then 1 else 2) * r * q, ⟨congr(($m.mul_self).val π), congr(($m.star_eq).val π)⟩,
    m.ne_zero, ?_, ?_, ?_⟩
  · rw [← ey π (by simp)]
    have := Submodule.apply_mem_span_image_of_mem_span (LinearMap.proj (R := ℝ) π) real
    rwa [← Set.range_comp] at this
  · have : π.bar = π ↔ star π.char = π.char ∧ -π.t = π.t := Subtype.ext_iff.trans Prod.ext_iff
    simp [tr, π.char_rep, this, hq, mul_right_comm _ (r : ℝ), mul_comm (r : ℝ), CharZero.neg_eq_self_iff]
  refine S.hasIsotropic bell (Subtype.ext m.mul_self) m.star_eq mean (by positivity) (Nat.mul_pos (Nat.mul_pos (by split <;> simp) pos) (Nat.pos_of_ne_zero (by simpa [hq] using n)))
    ((mul_div_mul_left _ _ two_ne_zero).symm.trans (by rw [en]; push_cast; rw [← hq]; congr)) ⟨⟨(·.1.val π), fun _ _ => rfl⟩, fun _ _ => rfl⟩ <|
      (injective_iff_map_eq_zero _).2 ?_
  rintro ⟨_, x, rfl⟩ (z : (e * x).val π = 0)
  refine Subtype.ext (Zeros.Spectrum.N.ext (funext fun σ => show (e * x).val σ = 0 from ?_))
  obtain rfl | a := eq_or_ne σ π; exact z
  obtain rfl | b := eq_or_ne σ π.bar
  · open scoped Matrix.Norms.Frobenius in rwa [← norm_eq_zero, (e * x).norm_val_bar, norm_eq_zero]
  simp [m.support σ a b]

end GaussianFoundations.Points.Isotropic
