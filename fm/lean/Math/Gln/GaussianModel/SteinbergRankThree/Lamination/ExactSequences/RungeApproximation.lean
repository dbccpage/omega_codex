import Gln.GaussianModel.SteinbergRankThree.Lamination.ExactSequences.Twists
import Gln.GaussianModel.SteinbergRankThree.Lamination.PoincareSeries.Lemmas

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter Topology MeasureTheory Set
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H : Type} [Leaf P] [TopologicalSpace H]
  [MeasureSpace H] {ω : P → ℝ≥0} {ρ : σ → H → P → ℝ≥0} {μ : H → P → ℝ≥0}

theorem Cuts.runge [OpensMeasurableSpace H] (L : Cuts K P H) (a : Ample ω) (R) : ∃ d : P → ℝ≥0, (∀ z, d z ≤ 1) ∧
    (∀ η > 0, ∀ᶠ R' in atTop, ∀ z ∉ region P R', d z ≤ η) ∧ ∀ ε > 0, ∀ ρ, IsWeight ρ → (IsNef fun i g z => ρ i g z / ω z ^ expo ε i) →
      ∀ s, L.Le s ρ → ∃ φ, (L.Le φ fun i g z => ρ i g z * d z ^ expo ε i) ∧ L.Le (s - φ) fun i g z => ρ i g z * lowerOnPatch univ R 1 g z ^ expo ε i := by
  obtain ⟨c, p, h⟩ := a.runge
  obtain ⟨R', B, r, h⟩ := h R _ (inv_pos.2 ell_pos)
  have le (z : P) : (1 ⊓ B / height z) ^ c ≤ 1 := NNReal.rpow_le_one inf_le_left p.le
  refine ⟨_, le, fun η q => ?_, fun ε e ρ w n s l => ?_⟩
  · filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt one_lt_ell).eventually_ge_atTop (B / η ^ c⁻¹)] with S l z m
    rw [mem_region_iff_height, not_le] at m
    exact (NNReal.le_rpow_inv_iff p).1 (inf_le_of_right_le ((div_le_comm₀ (height_pos z) (by positivity)).2 (l.trans m.le)))
  have w₁ : IsWeight fun (_ : σ) (_ : H) (z : P) => (1 ⊓ B / height z) ^ c := .of_bounded fun _ => ⟨1, fun z _ => le z⟩
  obtain ⟨x, b, e⟩ := l.split (B := fun (_ : Fin 2) _ f => f) (τ := ![_, _]) w
    (Fin.forall_fin_two.2 ⟨w.mul (w₁.power (.expo ε)), w.mul ((isWeight_dip_univ_one R).power (.expo ε))⟩) (fun _ => .id) <| by
    filter_upwards [n.eventually] with 𝕜 n S t δ d
    obtain ⟨𝓡, nf, n⟩ := n (S ⊔ R') _ L.bounded
    refine ⟨S ⊔ R', fun g m => ?_⟩
    filter_upwards [n, (tendsto_exponent_atTop e).eventually (h 𝕜 _ 𝓡 (region_mono le_sup_right) nf)] with i n h f hf
    obtain ⟨τ, k, u⟩ := n g (subset_closure m)
    replace u z (m : z ∈ region P (S ⊔ R')) : ρ i g z = τ z * ω z ^ expo ε i := (div_eq_iff (pow_pos (a.1 z) _).ne').1 (u m)
    obtain ⟨y, hy, near⟩ := h τ k f (Sec_mono (region_mono le_sup_right) (fun z m => (u z (region_mono le_sup_right m)).le) hf)
    have b z (m : z ∈ region P S) : ‖y z‖₊ ≤ ρ i g z * ((1 ⊓ B / height z) ^ c) ^ expo ε i := by
      simpa only [u z (region_mono le_sup_left m), mul_pow, mul_assoc] using hy.2 z (region_mono le_sup_left m)
    refine ⟨![y, f - y], Fin.forall_fin_two.2 ⟨⟨hy.1, fun z m => le_mul_of_one_le_of_le (one_le_size.2 d.le) (b z m)⟩,
      near.1, fun z m => le_mul_of_one_le_of_le (one_le_size.2 d.le) ?_⟩, by simp⟩
    by_cases k : z ∈ region P R
    · simpa [lowerOnPatch, k, u z (region_mono le_sup_left m), mul_comm] using near.2 z k
    · simpa [lowerOnPatch, k, sub_eq_add_neg] using (IsUltrametricDist.nnnorm_add_le_max (f z) (-y z)).trans (max_le (hf.2 z (region_mono le_sup_left m))
        (by simpa using (b z m).trans (mul_le_of_le_one_right' (pow_le_one' (le z) _))))
  exact ⟨x 0, b 0, by simpa [← e] using b 1⟩

variable [Group Γ] [MulAction Γ P] [MulAction Γ H] [IsLamination P Γ H] {p : Polarisation P Γ} {j : Cocycle σ P Γ}

namespace Label

variable (L : Label K P Γ H)

variable (p) in
theorem exists_near : ∃ (C : Colouring p L.window) (R : ℕ), (∀ c z, (ℓ : ℝ≥0)⁻¹ * p.ω z < ‖C.θ c z‖₊ → z ∈ region P R) ∧
    ∀ ε > 0, ∀ c (j : Cocycle σ P Γ) ρ μ, IsWeight ρ → j.Keeps ρ → IsShade σ Γ p.ω μ →
      (IsNef fun i g z => ρ i g z * μ g z ^ expo ε i / p.ω z ^ expo ε i) → ∀ s, (L.Le s fun i g z => ρ i g z * μ g z ^ expo ε i) →
        ∃ x ∈ L.sections j, L.Le (s - x) fun i g z => ρ i g z * lowerOnPatch (C.Z c) R μ g z ^ expo ε i := by
  classical
  lamination_instances P Γ H
  obtain ⟨R, h⟩ := exists_colouring p L.isOpen_window L.nonempty L.bounded
  obtain ⟨d, le, small, ru⟩ := L.runge p.ample R
  obtain ⟨R', far, r⟩ := ((small _ (inv_pos.2 ell_pos)).and (eventually_ge_atTop R)).exists
  obtain ⟨C, pk, ap⟩ := h R'
  refine ⟨C, R, pk, fun ε e c j ρ μ w k sh n s l => ?_⟩
  have m := C.measurable c
  have w' := w.mul (sh.isMetric.1.power (.expo ε))
  obtain ⟨φ, a, b⟩ := ru ε e _ w' n s l
  have a' : L.Le (L.only (C.Z c) φ) fun i g z => if g ∈ C.Z c then ρ i g z * μ g z ^ expo ε i * d z ^ expo ε i else 0 :=
    a.only m fun _ => .of_forall fun i g m => by simp [m.1]
  have le' (i : σ) g z y : ρ i g z * μ g z ^ expo ε i * d y ^ expo ε i ≤ ρ i g z * μ g z ^ expo ε i := mul_le_of_le_one_right' (pow_le_one' (le y) _)
  have dec := (sh.keeps k _).decays_of_ratio w' (.ite m (w'.mul ((IsWeight.of_bounded fun _ => ⟨1, fun z _ => le z⟩).power (.expo ε))) (.const 0)) fun t => by
    obtain ⟨n, l⟩ := exists_nat_gt (-t / ε)
    obtain ⟨S, h⟩ := (small _ (pow_pos (inv_pos.2 ell_pos) n)).exists
    refine ⟨S, fun _ => ?_⟩
    filter_upwards [eventually_exponent_nat_mul n ε, inv_pow_exponent_le_size (neg_lt.1 ((div_lt_iff₀ e).1 l))] with i u v g z m
    split_ifs; swap; · simp
    rw [mul_comm]; gcongr; refine le_trans ?_ v; rw [u, pow_mul]; gcongr; exact h z m.2
  refine ⟨_, L.series_mem (L.only (C.Z c) φ), ?_⟩
  have eq : L.only (C.Z c) φ + L.only (C.Z c)ᶜ φ = φ := by
    rw [← LinearMap.add_apply, ← Cuts.only_union m m.compl disjoint_compl_right, union_compl_self, a.only_univ]
  rw [show s - L.series j (L.only (C.Z c) φ) = s - φ + L.only (C.Z c)ᶜ φ - (L.series j (L.only (C.Z c) φ) - L.only (C.Z c) φ) by
    rw [eq_sub_of_add_eq' eq]; abel]
  refine ((b.trans fun i g z => ?_).add (a.only m.compl fun _ => .of_forall fun i g m z _ => ?_)).sub (L.le_series_sub a' dec fun γ n _ => ?_)
  · dsimp only; rw [mul_assoc, ← mul_pow]; gcongr
    exact (sh.mul_dip_one_le_dip ..).trans (sh.dip_univ_le_dip ..)
  · simpa [lowerOnPatch, show g ∉ C.Z c from m.1] using le' i g z z
  · filter_upwards [sh.keeps k (expo ε) γ] with i k g _ _ z _
    unfold Cocycle.translate; dsimp only; split_ifs with u; swap; · simp
    rw [← mul_assoc, k, lowerOnPatch]; split_ifs with v; swap; · exact le' ..
    rw [mul_assoc, ← mul_pow]; gcongr
    exact mul_le_of_le_one_of_le (sh.le g z) (far _ fun m => n (inv_eq_one.1 (ap c _ g v.1 u z (region_mono r v.2) m)))

theorem section_le_translates_of_le_peak (C : Colouring p L.window) {c R ε s} (pk : ∀ z, (ℓ : ℝ≥0)⁻¹ * p.ω z < ‖C.θ c z‖₊ → z ∈ region P R) (k : j.Keeps ρ)
    (sh : IsShade σ Γ p.ω μ) (n : IsNef fun i g z => ρ i g z * μ g z ^ expo ε i) (m : s ∈ L.sections j)
    (l : L.Le s fun i g z => ρ i g z * lowerOnPatch (C.Z c) R (fun g z => μ g z ⊔ C.net.shade c g z) g z ^ expo ε i) :
    L.Le s fun i g z => ρ i g z * μ g z ^ expo ε i := by
  lamination_instances P Γ H
  have t := C.net.isShade (σ := σ) p.ample.isMetric c
  have sh' := sh.sup t
  obtain ⟨S, co⟩ := IsLamination.cocompact (P := P) (Γ := Γ) L.isOpen_window L.nonempty
  refine L.le_of_fundamental_nef m n (sh.keeps k _) (((sh'.isMetric_dip_of_isShade (C.measurable c) R).div sh.isMetric).power (.expo ε)) (l.trans fun i g z => ?_)
    (F := {q ∈ L.window ×ˢ region P (R ⊔ S) | lowerOnPatch (C.Z c) R (fun g z => μ g z ⊔ C.net.shade c g z) q.1 q.2 ≤ μ q.1 q.2}) (sep_subset _ _)
    (fun g z => ?_) (.of_forall fun i q m => pow_le_one' (div_le_one_of_le₀ m.2 zero_le) _)
  · have := (inv_pos.2 ell_pos).trans_le (sh.ge g z)
    apply le_of_eq; simp only [Pi.mul_apply, div_pow]; field_simp
  by_cases u : C.net.shade c g z ≤ (ℓ : ℝ≥0)⁻¹
  · obtain ⟨γ, a, b⟩ := co g z
    exact ⟨γ, ⟨a, region_mono le_sup_right b⟩, (sh'.loweredWeight_le ..).trans (sup_le le_rfl (((t.smul ..).trans_le u).trans (sh.ge ..)))⟩
  · simp only [Net.shade_le, le_refl, true_and, not_forall, not_le, Colouring.lt_iff, mem_smul_set_iff_inv_smul_mem] at u
    obtain ⟨γ, a, b⟩ := u
    exact ⟨γ⁻¹, ⟨C.subset c a, region_mono le_sup_left (pk _ b)⟩, by simpa [lowerOnPatch, a, pk _ b] using sh.ge _ _⟩

end Label

end SteinbergRankThree.Lam
