import Gln.GaussianModel.SteinbergForms.Frames.NarrowSystems.UpperBound
import Gln.GaussianModel.SteinbergForms.Frames.JetSystems.RationalJets

namespace SteinbergForms.Variety.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Cell

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {v : S.Var}
  {Ψ : Cell G} {ε : ℝ} {w : Width}

omit [IsRich Ω] in
variable (v) in
theorem over_narrow {T} (m : T ∈ v.frames) (e : S.IsCell Ψ) : (v.pad T Ψ).Over v.const v.field := by
  have p : Width.Pos (1 ⊓ T.width / (S.bound • Ψ.peak)) := fun i => lt_min one_pos (T.width_pos.div ((peak_pos.2 e.2).smul S.bound_pos) i)
  refine Sys.over_sys.2 ⟨v.const_space m, v.field_K m Ψ, (mul_pos T.unit_pos (e.scale p).pos).trans_le ?_⟩
  rw [← S.exc_K ⟨v.subset m, (e.scale p).1, fun i => ?_⟩ v.pt]
  · exact excess_mono₃ le_rfl (T.K_anti _ ((scale_le_scale inf_le_left _).trans (one_scale _).le))
  · rw [peak_scale p, ← mul_smul_comm]
    exact (le_div_iff₀ ((peak_pos.2 e.2).smul S.bound_pos i)).1 (min_le_right ..)

theorem Corrects.thin_between (k : v.Corrects) (u : S.nhd ∈ 𝓝ˢ Ψ.supp) (z : Ψ ≠ 0) (p : 0 < ε) (l : ε ≤ 20⁻¹) (pw : w.Pos)
    (onto : ∀ T ∈ v.frames, T.width = w → (1 - ε / 2) * (T.unit * Ψ.area) ≤ exc T.space (T.K v.pt Ψ)) :
    (∀ᶠ φ in G.thin, ∀ B, v.Has (ε ^ 2) ((2 : ℝ) • w) φ (sys ⊤ B) → v.NoFiner φ B →
      ∀ T ∈ v.frames, T.width = w → Into v.const (24 * ε) (v.pad T Ψ) (sys ⊤ (v.shade Ψ 0 B))) ∧
    ∀ T ∈ v.frames, ∀ᶠ φ in G.thin, ∀ B, v.Has (ε ^ 2) ((2 : ℝ) • w) φ (sys ⊤ B) → v.NoFiner φ B → v.Absorbs (ε ^ 2) T (sys ⊤ B) →
      ∃ X : Sys Ω, X.Over v.const v.field ∧ Into v.const (42 * ε) (sys ⊤ (v.shade Ψ 0 B)) X ∧ Bounds v.const (1 + 22 * ε) (v.pad T Ψ) X := by
  have e : S.IsCell Ψ := ⟨subset_of_mem_nhdsSet u, z⟩
  obtain ⟨δ, d, most⟩ := Ψ.exists_lower_area (mul_pos (half_pos p) e.pos)
  obtain ⟨η, q, i⟩ := (Ψ.inside_lower d).exists_between
  have e' := e.mono (lower_le_self Ψ η) (area_pos.1 ((area_mono i.le).trans_lt' (by nlinarith [e.pos])))
  replace onto (T : Frame Ω G P) (m : T ∈ v.frames) (x : T.width = w) : (1 - ε) * (T.unit * Ψ.area) ≤ exc T.space (T.K v.pt (Ψ.lower δ)) := by
    have := T.unit_pos
    linear_combination onto T m x + excess_triangle₄ T.space (T.K v.pt (Ψ.lower δ)) (T.K v.pt Ψ) + T.exc_le v.pt (lower_le_self Ψ δ) + T.unit * most
  have zero {B : Ω.Sub Unit} (b : v.field B) : v.acts Ψ (v.shade Ψ 0 B) B = 0 :=
    le_antisymm (by linarith [v.shade_max e b 0 ⊥, v.acts_bot e b]) (v.acts_nonneg ..)
  have into : ∀ᶠ φ in G.thin, ∀ {X : Sys Ω}, v.Has (ε ^ 2) ((2 : ℝ) • w) φ X → ∀ T ∈ v.frames, T.width = w → Into v.const ε (v.pad T φ) X :=
    (thin_fits_all (v := v) pw).mono fun φ f {X} h T m x => Has.into_of_lt h k m (f T m x) (fun i => (congrFun x i).trans_lt (lt_two_mul_self (pw i))) (by nlinarith)
  refine ⟨?_, fun T m => ?_⟩
  · filter_upwards [into, thin_fits_all (v := v) pw, v.thin_noFiner u z p,
      Cell.tendsto_star_thin.eventually (S.thin_isCell.and (Ψ.inside_lower d).margin_left)] with φ into f few s B h n T m x
    exact v.into_thick e m (f T m x) h.ne_zero s.1.1 s.2 (lower_le_self ..) p (by linarith) h.over (into h T m x) (zero (Sys.over_sys.1 h.over).2.1)
      (few B n) (onto T m x)
  obtain ⟨T₁, m₁, x⟩ := v.exists_frame pw
  filter_upwards [into, v.thin_noFiner u z p, thin_bounds m m₁ e' i (Ψ.inside_lower q) p l (onto T₁ m₁ x)] with φ into few bounds B h n a
  have b := (Sys.over_sys.1 h.over).2.1
  refine bounds h.over a (into h T₁ m₁ x) (le_antisymm (le_of_mul_le_mul_left ?_ e'.pos) (v.acts_nonneg ..)) (few B n)
  simpa [zero b] using v.area_mul_acts_mono e b (lower_le_self Ψ η) (v.shade Ψ 0 B)

end SteinbergForms.Variety.Var
