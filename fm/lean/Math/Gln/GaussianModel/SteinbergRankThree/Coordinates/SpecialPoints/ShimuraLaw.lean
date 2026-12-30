import Gln.GaussianModel.SteinbergRankThree.Coordinates.SpecialPoints.CountComparison
import Gln.GaussianModel.SteinbergRankThree.Coordinates.SpecialPoints.Defs
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Values.FieldDescent

noncomputable section

namespace SteinbergRankThree.Coordinates.Cube
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass

variable [Datum] {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] [IsUltrametricDist F] {𝔉 : Type} [Field 𝔉] [NumberField 𝔉]
  {v : Ideles.Place 𝔉} {Q : Line.Embedding v F} {z : Fin 3 → F} {σ : Scale} {m : σ → ℤ} {K L : Lin} [Tensor K] [Complete K] [IsRich K] [Tensor L]
  [Complete L] [IsRich L] {𝒜 : Adic σ F K} {C : Curve K (Line.Shift v) (Away v)} {𝒰 : Set (Maass.Frame L (Line.Shift v) (Away v))}

variable (h : Standard Q z) (line : Line.IsLine Q 𝒜 m C) (full : C.IsFull) (ample : Line.Ample 𝒰) {ι : (Away v)ˣ → Addrˣ}
  (near : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, ∃ e g Ψ, Aligned Q z e g Ψ ∧ (∀ i j, ‖(g - 1) i j‖ ≤ θ) ∧ ∀ t u, Ψ (t • u) = Ψ u * ι t)
include h line full ample near

omit [IsRich L] in
theorem Standard.exists_counts : ∀ w > 0, ∀ ε > 0, ∀ R : Set Site, R.Countable → ∃ (S : Set Site) (X : (Addr → ℝ) → L.Sub Unit),
    S.Countable ∧ Disjoint S R ∧ (∀ A, IsThickness A → On S (X A) ∧ X A ≤ X 0) ∧
      ∀ (x : {x : SitedFieldEmbedding L K × ℝ × (Away v)ˣ // Line.Carries C 𝒰 x.1 (Real.exp x.2.1) x.2.2}) (M : Set (Mark F K)), IsProblem M →
        (∀ μ ∈ M, μ.shift = 0 ∧ On Sᶜ μ.sub) → |w ^ 3 * rk (x.1.1 (X 0) ⊓ ⨅ μ ∈ M, x.1.1 (X μ.thick) ⊔ μ.sub) / rk (X 0) -
          count 𝒜 z w ((fun μ => ⟨0, fun u => Real.exp x.1.2.1 * μ.thick (u * ι x.1.2.2⁻¹), μ.sub⟩) '' M)| ≤ ε := fun w p ε q R c => by
  have e : m =ᶠ[σ.𝒰] fun i => (m i).toNat := (line.level.tendsto.eventually_ge_atTop 0).mono fun _ l => (Int.toNat_of_nonneg l).symm
  have line : Line.IsLine Q 𝒜 (fun i => (m i).toNat) C := ⟨⟨line.level.tendsto.congr' e, line.level.poly⟩, fun {_ j} _ _ _ P R l =>
    line.frame (j := j) P R (by filter_upwards [l, e] with i l e; omega)⟩
  obtain ⟨θ, k, l⟩ := ((h.eventually_count line full p q).and (Ioo_mem_nhdsGT one_pos)).exists
  obtain ⟨e, g, Ψ, a, near, mul⟩ := near θ l
  obtain ⟨U, u, d, s⟩ := exists_apart (p := fun U => U ∈ 𝒰 ∧ U.width = w) (by simpa only [and_assoc] using ample w p) c
  refine ⟨_, fun A => ker U (A ∘ Ψ), countable_support U, s, fun A _ => ⟨on_ker .., (ker_le ..).trans (ker_zero U).ge⟩, ?_⟩
  rintro ⟨⟨j, s, t⟩, c⟩ M b o
  choose T mem width sites eq using fun i => c _ (u i).1
  have := b.finite.fintype
  have map (A : Addr → ℝ) : j (ker U (A ∘ Ψ)) = ker T ((fun u => Real.exp s * A (u * ι t⁻¹)) ∘ Ψ) := by
    simp only [map_ker_pull j (Real.exp_pos s) eq, Function.comp_def, mul]
  have zero : j (ker U ((0 : Addr → ℝ) ∘ Ψ)) = cell T 0 := (map 0).trans (by simpa [Pi.zero_def, Function.comp_def] using ker_zero T)
  dsimp only
  rw [← j.rk_eq (X := ker U _), zero, iInf_subtype', Set.image_eq_range]; simp only [map]
  exact k e g Ψ a near T (fun i => ⟨mem i, (width i).trans (u i).2⟩) (by simpa only [Apart, sites] using d) M _ _
    (fun μ => ((b.thick _ μ.2).comp_mul _).const_mul (Real.exp_nonneg s)) fun μ => by simpa only [support, sites] using (o _ μ.2).2

theorem Standard.exists_value (p : Pattern L) :
    ∃ X : L.Sub Unit, ∀ j s t, Line.Carries C 𝒰 j (Real.exp s) t → j X = (((p.map j).pull (ι t⁻¹) 0).scale 0 s).valueOver 𝒜 z 0 :=
  (p.exists_descent _ (fun _ => 𝒜) (fun _ => h.indep) _ _ (h.exists_counts line full ample near)).imp fun _ k j s t c => k ⟨(j, s, t), c⟩

end SteinbergRankThree.Coordinates.Cube
