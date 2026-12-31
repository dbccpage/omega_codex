import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.MatrixLowerBound
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.CoveringDimension
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.Shtukas
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Orders

noncomputable section
namespace FormsAsCovers.Blur.Diagonal
open Grand GaussianFoundations GaussianFoundations.Laurent Filter Topology Image Square
open Grand.Variety (late)
open FormsAsCovers.Blur.True (HodgeModel HodgeSquare thetas ground)
open scoped NNReal FormsAsCovers.Blur.True

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝔎 H ℒ R : Type} [Group 𝔎] [Group H] [Preorder ℒ] [OrderBot ℒ] [Sections R] {C c : ℝ}

structure Cells.Blurs (𝓒 : Cells n 𝔎 ℒ) (S : Square L n) (H : Type) [Group H] [MulSemiringAction H R] (y x : R →ₒ S.R) (ρ c k w b : ℝ) : Prop where
  algebra : IsAlgebra S.sec
  upper : ∀ P ∈ Blur.sec R b, ∀ {ι : Type} [Finite ι] {v : ι → ℝ} {Q : ι → R}, (∀ i, Q i ∈ Blur.sec R (v i)) → ∀ {μ₁ μ₂ : ℝ≥0},
    S.cokernelLength true (fun _ : Unit => (0, b)) (fun _ => x P) ((k + 1) * b) (2 * b) ≤ μ₁ →
    𝓒.Moves y x b P (fun q => S.cokernelLength false (fun i : Option ι => (i.elim b v, 0)) (fun i => y (i.elim q Q)) (5 * b) (k * b) ≤ μ₂) → ∀ ε > 0, ∀ᶠ l in atTop,
      𝓒.index l * (S.space₂.even algebra).colen (S.space₂.odd (fun i : Option ι => i.elim (0, b) (v ·, 0)) fun i => i.elim (x P) (y <| Q ·))
        (S.rels (𝓒.set l)) ((k + 1) * b, 5 * b) ≤ .ofReal (ρ * ((1 + c) * μ₂ + c * μ₁) + ε)
  lower : ∀ P ∈ Blur.sec R b, ∀ {ℓ μ : ℝ≥0}, (∀ t > 0, S.cokernelLength true (fun _ : Unit => (0, b)) (fun _ => x P) t (5 * b) ≤ μ) →
    S.IsRegularAt H x b P ((w * k + 1) * b) (((1 + w) * k + 5) * b) ℓ μ → ∀ ε > 0, ∀ᶠ l in atTop, .ofReal (ρ * (ℓ - 2 * c * μ) - ε) ≤
      𝓒.index l * (S.space₂.even algebra).colen (S.space₂.odd (fun _ : Unit => (0, b)) fun _ => x P) (S.rels (𝓒.set l)) ((k + 1) * b, 5 * b)

variable [IsDirectedOrder ℒ]

theorem Square.blurs [MulSemiringAction H R] {S : Square L n} {K} (generic : S.IsGeneric K) (least : S.IsLeast K) (pure : S.IsPure) (h : S.HasMonomials) (dim : S.d ≠ 0)
    (one : 1 ≤ C) (pc : 0 < c) : ∀ᶠ k : ℕ in atTop, ∃ w > (0 : ℝ), w * k < 1 ∧ ∃ β ∈ 𝓝 (1 : Label n), ∀ 𝓒 : Cells n 𝔎 ℒ, 𝓒.set ⊥ ⊆ β → 𝓒.E.Nonempty →
      S.IsThick (𝓒.set ⊥) → S.HasThinLayers K (𝓒.set ⊥) → (∃ C₀, 𝓒.IsSmall S C₀) → ∀ {a : 𝓒.Action S H} {Y : Geometry R} {y x}, a.IsProduct C Y y x →
        ∃ ρ > 0, ∀ᶠ b : ℕ in atTop, 𝓒.Blurs S H y x ρ c k w b := by
  filter_upwards [eventually_gt_atTop 0, eventually_cell generic least pure h (one_pos.trans_le one) pc] with k pk ⟨w, pw, κ, pκ, loss, gain, β, nhds, cell⟩
  refine ⟨w, pw, gain.room, β, nhds, fun 𝓒 sub ne thick thin ⟨_, small⟩ _ _ _ _ h => ?_⟩
  obtain ⟨⟨ρ, pρ, sharp⟩, trade⟩ := cell _ sub thick
  exact ⟨ρ, pρ, ((tendsto_natCast_atTop_atTop.eventually (h.upper pure small sharp pρ pκ thin (hasColours 𝓒.isCompact ne) (Nat.cast_pos.2 pk) loss pc.le (by positivity))).and
    (h.lower pure small sharp dim pρ one pk pw pκ pc gain trade)).mono fun _ k => ⟨h.image.algebra, k.1, k.2⟩⟩

variable {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)} {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V}
  {A : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A} [NeZero (2 * frank n - 2)] (Q : HodgeSquare M) {γ : ℕ → V} (mem : ∀ i, (γ i).1 ∈ thetas n)

set_option maxHeartbeats 800000 in
theorem blurs (ι : H →* 𝔾) (one : 1 ≤ C) (pc : 0 < c) (monomials : (Q.square mem).HasMonomials) : letI := HodgeSquare.single M ι; M.X.geometry.Uniform H C →
    ∀ᶠ k : ℕ in atTop, ∃ w > (0 : ℝ), w * k < 1 ∧ ∃ β ∈ 𝓝 (1 : Label n), ∀ (𝓒 : Cells n 𝔎 ℒ) (incl : H →* 𝔎), (∀ g l, ∃ h, g⁻¹ * incl h ∈ 𝓒.cell l) →
      (∀ h, (𝓒.label (incl h)).1 = ι h) → 𝓒.set ⊥ ⊆ β → 𝓒.E.Nonempty → (Q.square mem).IsThick (𝓒.set ⊥) →
      (∃ C₀, 𝓒.IsSmall (Q.square mem) C₀) → ∃ ρ > 0, ∀ᶠ b : ℕ in atTop,
        𝓒.Blurs (R := M.X.Lim) (Q.square mem) H (UltraPower.map late Q.y) (UltraPower.map late Q.x) ρ c k w b := fun hom => by
  let _ := HodgeSquare.single M ι
  obtain ⟨K, generic, least, β', nhds', thin⟩ := true_layers Q mem monomials
  refine (Square.blurs (𝔎 := 𝔎) (H := H) (ℒ := ℒ) (R := M.X.Lim) generic least (isPure Q mem) monomials (NeZero.ne _) one pc).mono fun k ⟨w, pw, l, β, nhds, h⟩ =>
    ⟨w, pw, l, _, inter_mem nhds nhds', fun 𝓒 incl dense same sub ne thick small => ?_⟩
  exact h 𝓒 (fun _ m => (sub m).1) ne thick (thin _ fun _ m => (sub m).2).1 small (Q.isProduct mem ι incl dense same (one_pos.trans_le one) hom)

end FormsAsCovers.Blur.Diagonal
