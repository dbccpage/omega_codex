import Gln.Motives.AbelianVarieties.Model.Average.Basic
import Gln.Motives.AbelianVarieties.Shtukas.Model.ReductionsAnyDepth
import Gln.Motives.AbelianVarieties.Model.Average.SmallHeightComplementary
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.ModelOverPrimes
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory
open GaussianFoundations (Lin Sheaves Places PrimeDivisors On Bdl)
open GaussianFoundations.Flag (extendedHeight)
open GaussianFoundations.Motives (Aut Loc redAt)
open GaussianFoundations.Integers (PrimePlace placesOver)
open FiniteCoverTheory.DivisibilityMarkings.Host (IsEmb IsProd)
open scoped ENNReal
variable {L : Lin} [GaussianFoundations.World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {m m' : PrimePlace L → GaussianFoundations.Flag (L.Sub Unit)}
  {b c : PrimePlace L → ℝ} {φ ψ : GaussianFoundations.Flag.Map (L.Sub Unit) (L.Sub Unit)}

omit [Sheaves L] [Places L] in
def Gentle (k T : L.Sub Unit) (a τ : ℝ) : Prop := ∀ R, Bdl R → k ≤ R → R ≤ T → GaussianFoundations.ht k - GaussianFoundations.ht R ≤ a * (GaussianFoundations.rk R - GaussianFoundations.rk k) + τ

theorem exists_le_sup_av_eht_le (p : IsProd φ ψ) {k T N : L.Sub Unit} {a τ ε : ℝ} (hk : Bdl k) (hT : Bdl T) (le : k ≤ T) (g : Gentle k T a τ)
    (pos : 0 < ε) (nT : N ≤ φ T) (h : Marks D m) (cap : ∀ ω, Capped (m ω))
    (reg : ∀ ω s t, s < t → ∃ u ∈ Set.Ioo s t, Bdl ((m ω) u))
    (obeys : ∀ Δ > 0, ∀ᵐ ω ∂allPlaces D, redTo D ω Δ N ≤ redTo D ω Δ (φ k ⊔ ψ ((m ω) (-Δ)))) :
    ∃ N' ≤ N, N' ≤ φ k ⊔ ψ ((av D m) (-(a + 2 * ε))) ∧ extendedHeight N' + .ofReal (ε * GaussianFoundations.exc N N') ≤ extendedHeight N + .ofReal τ := by
  have τ0 : 0 ≤ τ := by simpa using g k hk le_rfl le
  by_cases n : Bdl N
  swap
  · exact ⟨⊥, bot_le, bot_le, by rw [not_not.1 (mt GaussianFoundations.Flag.eheight_ne_top.1 n)]; simp⟩
  classical
  obtain ⟨σ, u, w, d, eφ, eψ⟩ := p
  obtain ⟨T₀, z⟩ := h.supp
  obtain ⟨r₀⟩ : Nonempty Nat.Primes := ⟨⟨2, Nat.prime_two⟩⟩
  have A := h.avg (insert r₀ T₀)
  have e := av_eq_average₂ h (T := insert r₀ T₀) fun ω x => z ω fun y => x (Finset.mem_insert_of_mem y)
  have one {U r} (x : 0 < unitLoads U r) : unitLoads U r = 1 := by by_cases y : r ∈ U <;> simp_all [unitLoads]
  have q : 0 < (unitLoads (insert r₀ T₀)).degree :=
    Finset.sum_pos' (fun r _ => A.nonneg r) ⟨r₀, by simp [unitLoads], by simp [unitLoads]⟩
  generalize insert r₀ T₀ = U at A e q
  obtain ⟨B, top⟩ : ∃ B : ℝ, ∀ ω, (m ω) (-B) = ⊤ := by
    choose! l l' i using Set.forall_mem_range (p := fun y : GaussianFoundations.Flag (L.Sub Unit) => Capped y).2 cap
    obtain ⟨B, j⟩ := (h.finite.image l).bddBelow
    refine ⟨-B, fun ω => top_le_iff.1 ?_⟩
    rw [neg_neg, ← (GaussianFoundations.Flag.lawSupportedIn_Icc_iff.1 (inCap_iff_val.1 (i _ ⟨ω, rfl⟩))).1]
    exact GaussianFoundations.Flag.step_le _ (j ⟨_, ⟨ω, rfl⟩, rfl⟩)
  obtain ⟨A₁, c₁, o₁⟩ := GaussianFoundations.exists_on k
  obtain ⟨A₂, c₂, o₂⟩ := GaussianFoundations.exists_on T
  obtain ⟨g₁, e₁⟩ := GaussianFoundations.Site.exists_extend (c₁.union c₂) u.injective.injOn
  have ek := GaussianFoundations.TestsBoundedBy.move_eq o₁ fun s x => e₁ s (.inl x)
  have eT := GaussianFoundations.TestsBoundedBy.move_eq o₂ fun s x => e₁ s (.inr x)
  choose f c i using fun y : L.SubspaceFlag => GaussianFoundations.Flag.exists_sites y
  obtain ⟨g₂, e₂⟩ := GaussianFoundations.Site.exists_extend (A.marks.countable.biUnion fun y _ => c y) w.injective.injOn
  have o (ω) : GaussianFoundations.Flag.In (α := L.Sub Unit) (m ω) (On (⋃ y ∈ Set.range fun ω => (m ω), f y) ·) :=
    fun t => On.mono (i _ t) (Set.subset_biUnion_of_mem (u := f) ⟨ω, rfl⟩)
  have em (ω t) := GaussianFoundations.TestsBoundedBy.move_eq (o ω t) e₂
  have eY (t) := GaussianFoundations.TestsBoundedBy.move_eq (GaussianFoundations.Motives.on_average A o t) e₂
  obtain ⟨R, rfl⟩ := MulAction.surjective σ N
  rw [Aut.bundle_smul_iff₂] at n
  have bk : Bdl (GaussianFoundations.perm g₁ k) := by simpa using hk
  have A' := A.map (·.map (.ofEmb (GaussianFoundations.perm g₂)))
  have key := Upper.upper (a := a) (τ := τ) (B := B) (S := .range w) (K := GaussianFoundations.perm g₁ k) (T := GaussianFoundations.perm g₁ T) A' q
    (fun ω t => by have := FiniteCoverTheory.DivisibilityMarkings.Host.on_range w ((m ω) t); rw [em] at this; exact this) (fun ω => by simp [top])
    (ek ▸ On.mono (FiniteCoverTheory.DivisibilityMarkings.Host.on_range u k) d.subset_compl_right) (eT ▸ On.mono (FiniteCoverTheory.DivisibilityMarkings.Host.on_range u T) d.subset_compl_right)
    bk (by simpa using hT) n ((GaussianFoundations.perm g₁).mono le) (by rwa [eφ, eT, Aut.smul_le_smul] at nT) (fun X x l l' => by
      obtain ⟨X, rfl⟩ : ∃ Y, GaussianFoundations.perm g₁ Y = X := ⟨GaussianFoundations.perm g₁⁻¹ X, by simp⟩
      rw [GaussianFoundations.subbundle_perm_iff] at x
      simpa [GaussianFoundations.ht_perm _ x, GaussianFoundations.ht_perm _ hk] using g X x (by simpa using l) (by simpa using l'))
    (GaussianFoundations.Motives.ae_loads.2 fun r x => by
      filter_upwards [GaussianFoundations.Motives.ae_liesOver D r, ae_all_iff.2 fun s : ℚ => Filter.eventually_imp_distrib_left.2 fun y : s < 0 =>
        (ae_allPlaces D).1 (obeys (-s) (by simpa using y)) r] with v l j s y
      have y' : 0 < -(s : ℝ) * D.ord r v := mul_pos (by simpa using y) l.pos
      have := (l.regular.reductionLE_iff_redAt_le y').2 (j s y)
      rw [eφ, eψ, neg_neg, em, ek, ← Aut.smul_sup, Aut.reductionLE_smul_iff] at this
      rw [show GaussianFoundations.Motives.markOrder D (unitLoads U) 1 (r, v) = D.ord r v by simp [GaussianFoundations.Motives.markOrder, one x]]
      exact this.le l.regular y')
    (-(a + 2 * ε))
  have bC := Bdl.inf n (Bdl.sup bk (GaussianFoundations.Motives.isBundle_average A' (-(a + 2 * ε))))
  have eC : φ k ⊔ ψ ((av D m) (-(a + 2 * ε))) = σ • (GaussianFoundations.perm g₁ k ⊔
      GaussianFoundations.Motives.average D (unitLoads U) 1 (fun ω => (m ω).map (.ofEmb (GaussianFoundations.perm g₂))) (-(a + 2 * ε))) := by
    rw [eφ, eψ, e, eY, ek, Aut.smul_sup, GaussianFoundations.Motives.average_perm A]; rfl
  rw [eC]
  generalize GaussianFoundations.perm g₁ k ⊔ _ = C at key bC ⊢
  refine ⟨σ • (R ⊓ C), (Aut.smul_le_smul σ).2 inf_le_left, (Aut.smul_le_smul σ).2 inf_le_right, ?_⟩
  have r := GaussianFoundations.rk_mono (inf_le_left : R ⊓ C ≤ R)
  rw [Aut.excess_smul₄, GaussianFoundations.excess_of_ge₂ inf_le_left, GaussianFoundations.Flag.eht_smul, GaussianFoundations.Flag.eht_smul, GaussianFoundations.Flag.eht_eq_ofReal_of_finiteHeight n,
    GaussianFoundations.Flag.eht_eq_ofReal_of_finiteHeight bC, ← ENNReal.ofReal_add (GaussianFoundations.ht_nonneg bC) (by nlinarith), ← ENNReal.ofReal_add (GaussianFoundations.ht_nonneg n) τ0]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

end ShtukaTheory.ModelOverPrimes
