import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.FrameInclusion.LocalOperators
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Module.Additivity

noncomputable section

namespace SteinbergRankThree.Lam
open GaussianFoundations Maass RankTwoForms Half Filter Topology MeasureTheory Function Cuts
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H]
  [Group Γ] [MulAction Γ P] [MulAction Γ H]

structure Label.Damps (L : Label K P Γ H) (j : Cocycle σ P Γ) (ρ : σ → H → P → ℝ≥0) (τ : σ → P → ℝ≥0) (A B E : σ → (P → Cl) → P → Cl) : Prop where
  weight : IsWeight ρ
  keeps : j.Keeps ρ
  decays : j.Decays fun i (_ : H) => τ i
  le (i g z) : τ i z ≤ ρ i g z
  opers : IsOper A ∧ IsOper B ∧ IsOper E
  le_A : ∃ C, ∀ s t, (L.Le s fun i g z => size t i * ρ i g z) → L.Le (L.app A s) fun i _ z => size (t + C) i * τ i z
  le_B : ∃ R C, ∀ s t, L.only .univ s = s → L.Bdd R t s → L.Le (L.app B s) fun i _ z => size (t + C) i * τ i z
  inverse (s) : L.app E (L.app A (L.app B s)) = L.app E s
  idem (s) : L.app E (L.app E s) = L.app E s

namespace Label.Damps
variable [IsLamination P Γ H] {L : Label K P Γ H} {j : Cocycle σ P Γ} {ρ τ A B E} (h : L.Damps j ρ τ A B E) {Y : Set H} {u : Bop K}
include h

theorem decays_left (b : L.Between Y Y u) {s t} (l : L.Le s fun i _ z => size t i * τ i z) : L.Decays j (L.left u s) := by
  lamination_instances P Γ H
  exact decays_of_le (b.le l) (h.decays.mono (.mul (by ordinary) h.decays.1) t (by simp))

theorem eventually_dim_le (g : H) : ∀ᶠ Y in (𝓝 g).smallSets, MeasurableSet Y → ∀ u v, L.Between Y Y u → L.Between Y Y v →
    (∀ s, L.left u (L.left v s) = L.only Y s) → ∀ Φ : L.End, (∀ s ∈ L.sections j, Φ s = L.series j (L.left u (L.app A s))) →
      dim (LinearMap.range (L.only Y * L.app E)) ≤ dim (((L.sections j).map Φ).map (L.only Y * L.app E)) := by
  lamination_instances P Γ H
  obtain ⟨a, b, e⟩ := h.opers
  obtain ⟨C, le_A⟩ := h.le_A
  obtain ⟨R, D, le_B⟩ := h.le_B
  obtain ⟨R₂, c₂, bdd_E⟩ := L.exists_bdd_app e R
  obtain ⟨R₁, c₁, bdd_A⟩ := L.exists_bdd_app a R₂
  filter_upwards [L.eventually_bdd_series h.decays g R₁ (-1 - D - c₁ - c₂), L.eventually_bdd_series h.decays g R₂ (-1 - D - C - c₂)]
    with Y near₁ near₂ m u v x y inv Φ eq
  have all (s) : L.only .univ (L.only Y s) = L.only Y s := by rw [only_only .univ m, Set.univ_inter]
  have dec (s) : L.Decays j (L.left v (L.app B s)) := by
    obtain ⟨t, l⟩ := (L.only Y s).exists_bdd R
    rw [← y.left_only, only_app _ b]; exact h.decays_left y (le_B _ t (all s) l)
  let Ψ : L.End :=
    { toFun s := L.series j (L.left v (L.app B s))
      map_add' s s' := by simpa using (dec s).series_add (dec s')
      map_smul' c s := by simpa using (dec s).series_smul c }
  refine (dim_map_eq (f := (L.only Y * L.app E) ∘ₗ Φ ∘ₗ Ψ) ?_).ge.trans
    (dim_mono (Submodule.map_le_iff_le_comap.2 fun s _ => ⟨_, ⟨Ψ s, series_mem _, rfl⟩, rfl⟩))
  intro s ⟨s', r⟩ zero
  have fix : L.only Y (L.app E s) = s := by
    rw [← r, Module.End.mul_apply, ← only_app _ e, h.idem, only_only m m, Set.inter_self]
  replace all : L.only .univ s = s := fix ▸ all _
  replace zero : L.app E (L.only Y (L.series j (L.left u (L.app A (L.series j (L.left v (L.app B s))))))) = 0 := by
    rwa [← only_app _ e, ← eq _ (series_mem _)]
  have step {t} (l : L.Bdd R t s) : L.Bdd R (t - 1) s := by
    have l₁ := y.le (le_B s t all l)
    have l₂ := x.le (le_A _ (t + D) (le_series (j := j) (l₁.trans fun i g z => mul_le_mul_right (h.le i g z) _) (.mul (by ordinary) h.weight)
      fun γ => (h.keeps γ).mono fun i k g z => by rw [mul_left_comm, k]))
    have b₁ := (bdd_E _ _ (bdd_A _ _ (near₁ m _ _ (y.only_left _) l₁))).mul_left (u := 0) x.off (by simpa using x.norm_le)
    have b₂ := bdd_E _ _ (near₂ m _ _ (x.only_left _) l₂)
    simp only [← x.off.left_apply] at b₁
    rw [map_sub, map_sub, map_sub, y.app_left a, y.app_left e, inv, h.inverse, fix, ← only_app _ a, ← only_app _ e, x.left_only] at b₁
    rw [map_sub, zero, x.app_left e] at b₂
    convert ((b₁.mono le_rfl (by linarith)).add (b₂.mono (u := t - 1) le_rfl (by linarith))).neg using 1
    funext z; simp
  obtain ⟨t, l⟩ := s.exists_bdd R
  have small (n : ℕ) : L.Bdd R (t - n) s := by
    induction n with
    | zero => simpa
    | succ n k => simpa [sub_sub] using step k
  have : L.app B s = 0 := eq_zero_of_le h.decays.1 fun c => (le_B s _ all (small ⌈t + D - c⌉₊)).trans fun i _ z =>
    mul_le_mul_left (size_mono (by linarith [Nat.le_ceil (t + D - c)])) _
  rw [← fix, ← h.inverse, this]; simp

end Label.Damps
end SteinbergRankThree.Lam
