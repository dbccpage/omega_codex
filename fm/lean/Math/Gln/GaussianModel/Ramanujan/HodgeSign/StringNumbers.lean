import Gln.GaussianModel.Ramanujan.HodgeSign.StringOfEigenvector
import Gln.GaussianModel.Ramanujan.Averaging.Main
import Gln.GaussianModel.Ramanujan.Laminations.Product.Main

namespace RamanujanBound.Sign

open Function Variety Covering Test Colours Filter Topology

variable {k : Type} [Field k] [IsGround k] {Γ Γ' Ω Ω' : Type} [Group Γ] [Group Γ'] [MeasurableSpace Ω] [MeasurableSpace Ω'] [MulAction Γ Ω]
  [MulAction Γ' Ω'] {𝒞 : Colours Ω} {𝒟 : Colours Ω'} [𝒞.Invariant Γ] [𝒟.Invariant Γ']

variable (Γ Γ' 𝒞 𝒟) in
theorem exists_external : ∃ β : External (𝒞.rep Γ) (𝒟.rep Γ') ((𝒞.prod 𝒟).rep (Γ × Γ')),
    ∀ f f' g g', (𝒞.prod 𝒟).mean (β.map f g * β.map f' g') = 𝒞.mean (f * f') * 𝒟.mean (g * g') := by
  let l := comapCoeff _ (fst_mem_prod (𝒞 := 𝒞) (𝒟 := 𝒟))
  let r := comapCoeff _ (snd_mem_prod (𝒞 := 𝒞) (𝒟 := 𝒟))
  have mean f g : (𝒞.prod 𝒟).mean (l f * r g) = 𝒞.mean f * 𝒟.mean g := by
    obtain ⟨f, rfl⟩ := 𝒞.toCoeff_surjective f
    obtain ⟨g, rfl⟩ := 𝒟.toCoeff_surjective g
    simp only [l, r, comapCoeff_toCoeff, ← map_mul]
    exact tendsto_nhds_unique (tendsto_mean _) (((tendsto_mean f).mul (tendsto_mean g)).congr fun n => (MeasureTheory.integral_prod_mul _ _).symm)
  refine ⟨⟨(LinearMap.mul ℂ _).compl₁₂ l.toLinearMap r.toLinearMap, fun γ γ' f g => ?_⟩, fun f f' g g' => ?_⟩
  · obtain ⟨f, rfl⟩ := 𝒞.toCoeff_surjective f
    obtain ⟨g, rfl⟩ := 𝒟.toCoeff_surjective g
    rfl
  · rw [← mean, map_mul l, map_mul r, mul_mul_mul_comm]; rfl

variable (k) in
def IsNumber (l : ℝ) : Prop :=
  ∃ (X : Variety k) (_ : IsDomain X.A) (Γ : Type) (_ : Group Γ) (C : X.Covering Γ) (Ω : Type) (_ : MeasurableSpace Ω) (𝒞 : Colours Ω)
    (_ : MulAction Γ Ω) (_ : 𝒞.Invariant Γ) (_ : C.IsLamination 𝒞) (g g' : 𝒞.Coeff), 𝒞.mean (g * g') ≠ 0 ∧ Nonempty (Datum C (𝒞.rep Γ) l g)

theorem IsNumber.add {l l' : ℝ} : IsNumber k l → IsNumber k l' → IsNumber k (l + l') := by
  rintro ⟨X, _, Γ, _, C, Ω, _, 𝒞, _, _, _, f, f', ne, ⟨S⟩⟩ ⟨X', _, Γ', _, C', Ω', _, 𝒟, _, _, _, g, g', ne', ⟨S'⟩⟩
  obtain ⟨β, mean⟩ := exists_external Γ Γ' 𝒞 𝒟
  exact ⟨X.prod X', inferInstance, _, _, C.prod C', _, _, 𝒞.prod 𝒟, inferInstance, inferInstance, inferInstance, β.map f g, β.map f' g',
    by simp [mean, ne, ne'], Complex.ofReal_add l l' ▸ ⟨S.prod β S'⟩⟩

variable {p : ℕ} [CharP k p] [Fact p.Prime]

theorem exists_number_below {X : Variety k} [X.Projective] [X.Integral] [IsDomain X.A] (C : X.Covering Γ) [C.Smooth] (𝒞 : Colours Ω) [𝒞.Invariant Γ]
    [C.IsLamination 𝒞] {ι : Type} [Fintype ι] {z : ι → X.Point} (hz : ∀ i, z i ∈ C.Z) (smooth : ∀ i, (X.cut (z i).ideal).SmoothAlong ⊥) {j a : ℕ}
    (dim : ∀ i, (z i).dim = j + a) (total : X.dim = j + a + j) (ha : a ≠ 0) {h : X.G} (ample : X.Ample h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (μ l : ℝ) f, Eigen C (𝒞.rep Γ) z h a μ f → μ ≠ 0 → l * (μ - (-1) ^ j * c) = μ → (∃ i g, 𝒞.mean (f i * g) ≠ 0) → IsNumber k l := by
  obtain ⟨c, pos, H⟩ := exists_datum (ρ := 𝒞.rep Γ) hz smooth dim total ha ample
  refine ⟨c, pos, fun μ l f e ne hl ⟨i, g, mean⟩ => ?_⟩
  obtain ⟨W, _, _, D, π, _, s, onto, hs, S⟩ := H μ l f e (by exact_mod_cast hl) i
  have : W.Integral := .of_point (onto X.generic).choose
  exact ⟨W, inferInstance, Γ, _, D, Ω, _, 𝒞, _, inferInstance, .of_hom 𝒞 π onto, _, g, by simp [hs, ne, mean], S⟩

theorem exists_number {X : Variety k} [X.Projective] [X.Integral] [IsDomain X.A] (C : X.Covering Γ) [C.Smooth] (𝒞 : Colours Ω) [𝒞.Invariant Γ]
    [C.IsLamination 𝒞] {ι : Type} [Fintype ι] {z : ι → X.Point} (hz : ∀ i, z i ∈ C.Z) (smooth : ∀ i, (X.cut (z i).ideal).SmoothAlong ⊥) {j a : ℕ}
    (dim : ∀ i, (z i).dim = j + a) (total : X.dim = j + a + j) {h : X.G} (ample : X.Ample h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (μ l : ℝ) f, Eigen C (𝒞.rep Γ) z h a μ f → μ ≠ 0 → l * (μ - (-1) ^ j * c) = μ → (∃ i g, 𝒞.mean (f i * g) ≠ 0) → IsNumber k l := by
  obtain ha | rfl := ne_or_eq a 0
  · exact exists_number_below C 𝒞 hz smooth dim total ha ample
  obtain ⟨Q⟩ : Nonempty (Cylinder X Unit) := inferInstance
  have := IsLamination.comap C 𝒞 Q.π fun x => ⟨_, Q.pt_slice x⟩
  obtain ⟨c, pos, H⟩ := exists_number_below (C.comap Q.π) 𝒞 (fun i => Q.level_mem (hz i) ∅) (fun i => Q.smooth_level (smooth i)) (j := j)
    (by simp [Q.level_dim, dim]) (by simp [Q.dim, total]; ring) one_ne_zero (by simpa using Q.ample ample one_ne_zero)
  exact ⟨c, pos, fun μ l f e => H μ l f (e.line hz smooth dim total Q)⟩

variable [Countable k]
include p

theorem not_isNumber {q : ℚ} (h : 2 ≤ q) : ¬ IsNumber k q := by
  rintro ⟨X, _, Γ, _, C, Ω, _, 𝒞, _, _, _, f, f', ne, ⟨S⟩⟩
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.2 (show 0 ≤ q / 2 - 1 by linarith))
  have : (q / 2 - 1).den * q = 2 * (a + (q / 2 - 1).den) := by
    have := Rat.den_mul_eq_num (q / 2 - 1)
    rw [ha] at this; push_cast at this; linarith
  exact ne (S.negligible (C.averages p 𝒞) (a := a) (q / 2 - 1).den_ne_zero (by exact_mod_cast this) f')

theorem IsNumber.nonpos {l x : ℝ} (h : IsNumber k l) (tune : ∀ᶠ y in 𝓝 x, IsNumber k y) : l ≤ 0 := not_lt.1 fun pos => by
  obtain ⟨ε, hε, tune⟩ := Metric.eventually_nhds_iff.1 tune
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 - x) / l)
  obtain ⟨q, a, b⟩ := exists_rat_btwn (lt_add_of_pos_right (x + n * l) hε)
  have (m : ℕ) : IsNumber k (q - n * l + m * l) := by
    induction m with
    | zero => exact tune (abs_lt.2 (by constructor <;> push_cast <;> linarith))
    | succ m ih => convert ih.add h using 1; push_cast; ring
  exact not_isNumber (k := k) (q := q) (by rify; linarith [(div_lt_iff₀ pos).1 hn]) (by simpa using this n)

end RamanujanBound.Sign
