import Gln.GaussianModel.RationalPoints.Construction.Transport.FlatSheafStages
import Gln.GaussianModel.RationalPoints.Construction.Plane.Limit.PlaneInequality

noncomputable section
namespace GaussianFoundations.Points.Construction.Transport
open Filter Finset SlopeInstability Plane Topology Matrix
variable {k : Type} [Field k] [Ground k] [Uncountable k] [CharZero k] {L : Lin} [World L] [Module k L.M] [Scalars k L]
  [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.Equipped k] [c.spectrum.Growth] {e : c.spectrum.N}

abbrev Tolerance := {θ : ℝ // 0 < θ ∧ θ ∈ Set.range Rat.cast}

instance : Countable Tolerance := ((Set.countable_range Rat.cast).mono fun _ h => h.2).to_subtype

theorem exists_tolerance {a : ℕ → ℝ} (h : Tendsto a atTop (𝓝 0)) :
    ∃ θ : ℕ → Tolerance, Tendsto (fun n => (θ n).1) atTop (𝓝 0) ∧ Tendsto (fun n => a n / θ n) atTop (𝓝 0) := by
  choose q l u using fun n : ℕ => exists_rat_btwn (lt_add_of_pos_right √|a n| (Nat.one_div_pos_of_nat (n := n)))
  have pos n := (Real.sqrt_nonneg _).trans_lt (l n)
  have s : Tendsto (fun n => √|a n|) atTop (𝓝 0) := by simpa using h.abs.sqrt
  refine ⟨fun n => ⟨q n, pos n, _, rfl⟩, squeeze_zero (fun n => (pos n).le) (fun n => (u n).le)
    (by simpa using s.add tendsto_one_div_add_atTop_nhds_zero_nat), squeeze_zero_norm (fun n => ?_) s⟩
  rw [norm_div, Real.norm_of_nonneg (pos n).le, div_le_iff₀ (pos n)]
  exact (Real.mul_self_sqrt (abs_nonneg _)).ge.trans (by grw [← l n])

namespace Setting
variable (X : Setting k e) (w : ℝ) (x : (Fin 2 → ℤ) → X.S.I → e.ideal)

structure General (p : X.S.I → M k) : Prop where
  mono (ω : Torus k) : (∀ j, ω j ∈ tors k) → ∀ t, ∀ s ∈ (tors k : Set (M k)) ∪ poles k, Monotone fun j => (X.chain j).1.fibre (place X.A p (along ω t s))
  existsSectionBounds (t) (θ : Tolerance) : ∃ δ : ℕ → ℝ, 0 ≤ δ ∧ ∑ j ∈ range X.chain.n, δ j ≤ 1000 * X.loss t (θ * w) ∧ ∀ j < X.chain.n, ∀ twist (d : ℤ),
    (∀ ω, (onLine ω t twist).deg = d) → (X.fibres p j (j + 1) twist).HasSectionUpperBound t (X.chain.rank j) (d + X.slope j t) (δ j)
  atMost (t) (θ : Tolerance) : (X.fibres p 0 X.chain.n 1).AtMost t fun a => ∑ j ∈ range X.chain.n, X.chain.rank j * max (a + X.slope j t) 0 + 1000 * X.loss t (θ * w)
  graded (t) (θ ε : Tolerance) : Graded (fun j ω => (X.chain j).1.fibre (place X.A p ω)) X.chain.n t X.chain.rank (X.slope · t) (1000 * X.loss t (θ * w) + ε)
    (On X.sites ⊓ X.S.vars.SubsheafClass)
  many (t : Fin 2 → ℤ) (a) (θ ε : Tolerance) : t 0 ^ 2 + t 1 ^ 2 ≤ 2 → ∃ δ K : ℕ → ℝ, 0 ≤ δ ∧ ∑ j ∈ range X.chain.n, δ j ≤ 1000 * X.loss t (θ * w) + ε ∧
    ∑ j ∈ range X.chain.n, K j ≤ X.disc (X.dir t) (.inl (x a)) + 1000 * (w⁻¹ * (X.instability (X.dir t) + X.size) + X.instability (.inl (x a)) / w⁻¹) + ε ∧
    ∀ j < X.chain.n, (X.piece p j).Many t (X.chain.rank j) (δ j) (adding X.S X.sites (x a) ((X.chern j).1 (x a))) (K j)
  surface (θ ε : Tolerance) : ∃ δ : ℕ → ℝ, 0 ≤ δ ∧ ∑ j ∈ range X.chain.n, δ j ≤ X.disc (X.dir ![1, -1]) (X.dir ![0, 1]) / w +
      10000 * ∑ t ∈ cuts, (X.loss t (θ * w) + (X.instability (X.dir t) + X.size) / w) + ε ∧
    ∀ j < X.chain.n, (X.piece p j).Surface ![1, -1] ![0, 1] (X.chain.rank j) (δ j) w (On X.sites ⊓ X.S.vars.SubsheafClass)

variable {w} in
theorem eventually_general (pos : 0 < w) : ∀ᶠ p in general _, X.General w x p := by
  have u (θ : Tolerance) := mul_pos θ.2.1 pos
  refine .mp ?_ <| .mp ?_ <| .mp ?_ <| .mp ?_ <| .mp ?_ <| .mono ?_ fun p => General.mk (X := X) (w := w) (x := x) (p := p)
  iterate 5 rotate_left
  · refine (general_place X.A (P := fun q => ∀ t, ∀ s ∈ (tors k : Set (M k)) ∪ poles k, Monotone fun j => (X.chain j).1.fibre (move (X.A *ᵥ t) s q)) ?_).mono
      fun p h => by simpa only [place_along] using h
    refine eventually_countable_forall.2 fun t => (eventually_countable_ball (countable_tors.union countable_poles)).2 fun s _ => ?_
    simp only [Monotone, eventually_countable_forall]
    exact fun i j l => (Morphism.general (by fun_prop) (move_surjective _ s)).eventually (Fam.le_iff.1 (X.chain.monotone l))
  all_goals simp only [eventually_countable_forall]
  · exact fun θ ε => let ⟨δ, a, b, h⟩ := X.exists_surface (u θ) pos ε.2.1; h.mono fun _ h => ⟨δ, a, b, h⟩
  · exact fun t i θ ε s => let ⟨δ, K, a, b, d, h⟩ := X.exists_many t s (x i) (u θ) (inv_pos.2 pos) ε.2.1; h.mono fun _ h => ⟨δ, K, a, b, d, h⟩
  · exact fun t θ ε => X.graded t (u θ) ε.2.1
  · exact fun t θ => X.atMost t (u θ)
  · exact fun t θ => let ⟨δ, a, b, h⟩ := X.exists_fibres_few t (u θ); h.mono fun _ h => ⟨δ, a, b, h⟩

end Setting

variable (e) in
def whole (a : Fin 2 → ℤ) : Fin 2 → e.ideal := realVectorEmbedding e (a ·)

omit [c.spectrum.Growth] in
theorem whole_single (j) : realVectorEmbedding e (Pi.single j 1) = whole e (Pi.single j 1) := congrArg _ (funext fun i => by simp [Pi.single_apply])

namespace PackedEnsembleMember
variable {unit : ℕ+} {sites : Set Site} (s : PackedEnsembleMember k e unit sites) (t : Fin 2 → ℤ) (x : Fin 2 → e.ideal)

def General : Prop := s.setting.General (unit ^ 2) (fun a => ShiftEquivariantMap.ofMatrix e.ideal s.L (whole e a)) s.point

theorem lifts_dir : s.Lifts unit (.inr t) (s.setting.dir t) := .vector (by ext i; simp [mulVec, dotProduct, s.A_eq, mul_add, mul_assoc])

theorem lifts_one_inl_ofMatrix : s.Lifts 1 (.inl x) (.inl (ShiftEquivariantMap.ofMatrix e.ideal s.L x)) := by simpa only [one_smul] using View.Lifts.probe (p := s.toView) (q := 1) x

theorem instability_lifts {q v v'} (h : s.Lifts q v v') : s.setting.instability v' = (q ^ 2) ^ 2 * s.instability v := by
  rw [Setting.instability, show (dirs e _).ev v' = q ^ 2 • ((dirs e _).ev v ∘ₗ Plane.pull s.L) from LinearMap.ext h.ev]
  exact DegreeData.instability_smul _ _ _ (sq_nonneg q)

theorem slope_eq (j) : s.setting.slope j t = unit ^ 2 * ((s.chern j).2.1 t + s.centre.2.1 t) :=
  ((s.lifts_dir t).ev (s.ω.V.chern s.chain j + s.ω.centre)).trans (by rw [map_add]; rfl)

theorem loss_eq (θ : ℝ) : s.setting.loss t (θ * unit ^ 2) = unit ^ 2 * (((unit ^ 2 : ℝ)⁻¹ + θ) * s.setting.size + θ⁻¹ * s.instability (.inr t)) := by
  rw [Setting.loss, s.instability_lifts (s.lifts_dir t)]; field_simp

end PackedEnsembleMember
end GaussianFoundations.Points.Construction.Transport
