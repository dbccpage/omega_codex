import Gln.GaussianModel.MaassForms.HardSubspace.Charges.Defs
import Gln.GaussianModel.MaassForms.HardSubspace.Charges.SeparatingSubspaces.FirstConditioning
import Gln.GaussianModel.MaassForms.HardSubspace.Charges.SeparatingSubspaces.RankPreservation
import Gln.GaussianModel.MaassForms.HardSubspace.Scales.Defs

noncomputable section
namespace Maass.HardSubspace₂.Charges
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Split Filter Topology
variable {L L' : Lin} [World L] [World L'] {c : ℝ} {j₀ : ℕ}

instance : Countable Request :=
  Function.Surjective.countable (f := fun x : Σ (l J : ℕ) (k : Fin J → ℕ), ∀ j, Bits (k j) × Bits (2 ^ l) → Bits (k j) × Bits (2 ^ l) →₀ ℤ =>
    ⟨x.1, x.2.1, x.2.2.1, fun j => ⟨x.2.2.2 j⟩⟩) fun r => ⟨⟨_, _, _, fun j => (r.g j).row⟩, rfl⟩

variable (L c j₀) in
def MeetsAll : Prop := ∀ r : Request, j₀ ≤ r.level → ∃ X : L.Sub _, Neutral X ∧ r.IsSeparatingSubspace c X

theorem meetsAll_limit {𝒰} {L : ℕ → Lin} [∀ n, World (L n)] {a} (Λ : ModelUltralimit 𝒰 L a L')
    (h : ∀ r : Request, j₀ ≤ r.level → ∀ᶠ n : ℕ in 𝒰, ∃ X : (L n).Sub _, Neutral X ∧ r.IsSeparatingSubspace c X) : MeetsAll L' c j₀ := fun r l => by
  have this n : ∃ X : (L n).Sub _, Neutral X ∧ ((∃ X : (L n).Sub _, Neutral X ∧ r.IsSeparatingSubspace c X) → r.IsSeparatingSubspace c X) :=
    (em _).elim (fun ⟨X, a, b⟩ => ⟨X, a, fun _ => b⟩) fun k : ¬∃ X : (L n).Sub _, Neutral X ∧ r.IsSeparatingSubspace c X => ⟨⊤, Neutral.top, (k · |>.elim)⟩
  choose X n met using this
  choose S s o using fun n => Sited.exists_fixed (X n)
  obtain ⟨Y, t⟩ := exists_to Λ.toEquivariantLimit (Set.countable_iUnion s) (fun n => ⟨_, Set.subset_iUnion S n, s n, o n⟩) n
  have lim {κ : Type} [Finite κ] (g) : Tendsto (fun n => moved (κ := κ) (X n) g) 𝒰 (𝓝 (moved Y g)) :=
    (((t.right κ).map g).tendsto_excess₂ (t.right κ)).div_const _
  exact ⟨Y, neutral_of_to t n, ge_of_tendsto (lim _) ((h r l).mono fun n h => (met n h).1),
    fun j => le_of_tendsto ((lim _).const_mul c) ((h r l).mono fun n h => (met n h).2 j)⟩

theorem MeetsAll.separating (h : MeetsAll L c j₀) (p : 0 < c) : Separating (Neutral : Class L) := by
  refine ⟨min c (1 / 2), by positivity, fun J ε e => ?_⟩
  have t := tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℕ))
  refine t.frequently (Eventually.frequently ?_)
  filter_upwards [eventually_ge_atTop j₀, ((Real.tendsto_sqrt_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).const_div_atTop (J : ℝ)).eventually_le_const e]
    with i l (small : J / √(2 ^ i) ≤ ε) k g
  obtain ⟨X, n, far, near⟩ := h ⟨i, J, k, g⟩ l
  refine ⟨X, n, min_le_of_left_le far, fun j => ?_⟩
  have pos : 0 ≤ moved X (g j) := div_nonneg (exc_nonneg ..) (by positivity)
  have one : moved X (g j) ≤ 1 := div_le_one_of_le₀ (by
    rw [← Nat.cast_mul, ← Nat.card_prod]; exact (excess_le_rk₂ ..).trans (rk_le_card _)) (by positivity)
  push_cast
  obtain le | le := le_total (k j / 2 ^ i : ℝ) 1
  · refine ((mul_le_mul_of_nonneg_right (min_le_left ..) pos).trans (near j)).trans ?_
    rw [add_div, ← Real.sqrt_div (by positivity), Real.sqrt_eq_rpow (_ / _)]
    exact add_le_add small (Real.rpow_le_rpow_of_exponent_ge' (by positivity) le (by positivity) (min_le_right ..))
  · nlinarith [Real.one_le_rpow le (z := min c (1 / 2)) (by positivity), min_le_right c (1 / 2)]

theorem MeetsAll.exists_gaussian {K : Type} [Field K] [NumberField K] (h : MeetsAll L c j₀) (𝓦 : Wide .factorial K L) (one : 𝓦.unit = 1)
    (swaps : (Neutral : Class L).HasSwaps) {C} (Q : ∀ T : Finset Site, Cube L T C) :
    ∃ (L' : Lin) (_ : World L') (𝓦 : Wide .factorial K L') (B : GaussianFoundations.Statement.BitPermutationGraphs L'), 𝓦.unit = 1 ∧ MeetsAll L' c j₀ ∧
      (∀ ξ, TestsBoundedBy.HasKurtosisBound (∫ x, x ^ 4 ∂ProbabilityTheory.gaussianReal 0 1) (B.q ξ)) ∧ (Neutral : Class L').HasSwaps ∧ HasReadings L' := by
  have s : Site := Classical.arbitrary _
  obtain ⟨L₁, _, swaps₁, ⟨B⟩, ⟨T⟩⟩ := exists_transfer_bits (𝓦.large one s) Q
  obtain ⟨A⟩ := First.nonempty_carry T ⟨fun n => blocks (n, s), fun _ => by simp⟩ fun S f o => On.mono o (Set.image_subset_iff.2 fun n m =>
    show (blocks.symm (blocks (n, s))).1 ∈ S by simpa)
  obtain ⟨M, L', _, w, φ, A', B, k⟩ := First.exists_gaussian swaps₁ B
  have ex (a : Consts L) := T.exists_to (lies_copyAt (Finset.mem_singleton_self s) a.1) (size_copyAt (size_zero.2 a.2) s)
  obtain ⟨ρ, t⟩ := exists_link_hom T.toLink ((copyAt s).comp (Subring.subtype _)) fun a => (ex a).imp fun _ => And.left
  let π := (φ.onEnd Unit).comp ρ
  have this a : (On ({s} : Finset Site)).HasMap (π a) ∧ Size (π a) 0 := by
    obtain ⟨f, u, o, z⟩ := ex a
    cases T.eq u (t a) (.of_forall fun _ => rfl)
    exact ⟨let ⟨S, l, k, e⟩ := o; ⟨S, l, k, fun g h => by simpa [π] using (φ.map_perm g _).symm.trans congr(φ $(e g h))⟩, by simpa [π] using size_ext φ z⟩
  have tame a : First.Tame (π a) := ⟨_, _, this a⟩
  let ψ : Consts L →+* End L' := .mk' ⟨⟨fun a => A'.op (π a), by rw [map_one, A'.one]⟩, fun a b => by simp only [map_mul, A'.mul (tame a) (tame b)]⟩
    fun a b => (congrArg A'.op (map_add π a b)).trans (A'.add (tame a) (tame b))
  refine ⟨L', w, A'.wide ((First.Carry.ofExt φ).wide (A.wide 𝓦)), B, one, fun r l => ?_, k⟩
  obtain ⟨X, n, met⟩ := h r l
  obtain ⟨Y, n, e⟩ := exists_moved_eq swaps (ψ.codRestrict _ fun a => size_zero.1 (map_zero A'.div ▸ A'.size (tame a) (this a).2)) n
  exact ⟨Y, n, by simpa only [Request.IsSeparatingSubspace, e] using met⟩

open GaussianFoundations.Motives.Fields GaussianFoundations.Motives.Fields.NumberFieldEmbedding Module in
theorem hasSeparatingModel_of_cubes [h : HasScales] (cubes : ∀ {𝒰} {L : ℕ → Lin} [∀ m, World (L m)] {c} {L' : Lin} [World L'], ModelUltralimit 𝒰 L c L' →
    (∀ m, (Neutral : Class (L m)).HasSwaps) → ∀ {C : ℝ}, (∀ m : ℕ, NearCube (Neutral : Class (L m)) m C (1 / (m + 1))) →
      ∃ C', ∀ (s : Type) [Fintype s] [DecidableEq s], Nonempty (Cube L' s C')) : HasSeparatingModel := by
  classical
  obtain ⟨c, p, C, j₀, h⟩ := h
  have : Nonempty Request := ⟨0, 0, 0, 0⟩
  obtain ⟨R, all⟩ := Set.countable_iff_exists_subset_range (α := Request) (s := .univ) |>.1 Set.countable_univ
  have (K : Type) [Field K] [NumberField K] : ExistsAdmissibleModel K fun L _ => MeetsAll L c j₀ ∧ ∃ C, ∀ T : Finset Site, Nonempty (Cube L T C) := by
    choose L _ W unit swaps near met using fun m : ℕ => h K ((Finset.range m).image R) m (1 / (m + 1)) (by positivity)
    obtain ⟨L', w, ⟨Λ⟩⟩ := HasLimits.out _ L (fun _ => 1) (Ultrafilter.of_le atTop) fun _ => one_pos
    obtain ⟨C, Q⟩ := cubes Λ swaps fun m => (near m).some
    refine ⟨L', w, .lim Λ W ⟨1, one_pos, by simp [unit]⟩, tendsto_nhds_unique (Wide.tendsto_unit_lim ..) (by simp [unit]), Λ.hasSwaps_neutral swaps,
      meetsAll_limit Λ fun r l => ?_, C, fun _ => Q _⟩
    obtain ⟨k, e⟩ := @all r trivial
    exact Λ.le_atTop ((eventually_gt_atTop k).mono fun m g => met m r (Finset.mem_image.2 ⟨k, by simpa, e⟩) l)
  have this n := let ⟨_, _, W, one, swaps, h, _, Q⟩ := this (layer n); h.exists_gaussian W one swaps fun T => (Q T).some
  choose L _ W B unit met kurt swaps read using this
  obtain ⟨L', _, ⟨Λ⟩⟩ := HasLimits.out _ L (fun n => finrank ℚ (layer n)) (Ultrafilter.of_le atTop) fun _ => mod_cast finrank_pos
  obtain ⟨𝔸, -⟩ := AllFields.exists_of_layers Λ W (by simp [unit])
  exact ⟨L', _, 𝔸, Λ.hasSwaps_neutral swaps, ChargedBitReadingsExist.limit Λ.toEquivariantLimit read,
    (meetsAll_limit Λ fun r l => .of_forall (met · r l)).separating p, limit_bits Λ B kurt⟩

end Maass.HardSubspace₂.Charges
