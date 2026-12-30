import Gln.Reciprocity.FontaineMazur.DeRham.TatePeriod.PeriodBarycentre
import Gln.Reciprocity.FontaineMazur.DeRham.TatePeriod.Truncation

open Filter Real

namespace FontaineMazurTheory.DeRham.Tate

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {P : PrimeDepths Λ} {ℓ C : ℕ} [Fact ℓ.Prime]
  {loss : ∀ k : ℕ, ((ZMod k)ˣ → RealFiltration G.Sub) → ℝ}

section

variable {K : Type} [Fintype K] [Group K] {bad : Finset ℕ} {law : ℕ → K → ℝ} {V : PlaceDepths P bad law} {C' : ℕ} {γ : ℝ}

theorem hasFibres_of_const_le {W : Bundle Λ} (h : Fibres.HasFibres V W C γ) (le : C ≤ C') (two : 2 ≤ γ) :
    Fibres.HasFibres V W C' γ := by
  have pow {M : ℝ} (hM : γ ≤ M) : M ^ C ≤ M ^ C' := pow_le_pow_right₀ (by linarith) le
  have depth {M δ : ℝ} (hM : γ ≤ M) (hδ : 0 ≤ δ) : δ * (C * (γ + log M)) ≤ δ * (C' * (γ + log M)) := by
    have : 0 ≤ log M := log_nonneg (by linarith)
    gcongr
  refine ⟨fun hb hM z _ hx _ hp good _ hj _ hδ d => h.far hb hM z ((pow hM).trans hx) hp good hj hδ ((depth hM hδ).trans d),
    fun hb hM z mean x => ?_⟩
  obtain ⟨κ, y, s, ht, sum, agree⟩ := h.near hb hM z mean x
  exact ⟨κ, y, s, ht.mono (by grw [pow hM]), sum.trans (by grw [pow hM]),
    fun hp good out _ hj _ hδ d => agree hp good out hj hδ ((depth hM hδ).trans d)⟩

theorem LosesNothing.of_const_le {L : (K → RealFiltration G.Sub) → ℝ} (h : LosesNothing V L C γ) (le : C ≤ C') :
    LosesNothing V L C' γ := fun ρ y J A M b x δ hC hγ hJ sub bounded ht hb far low up agree => by
  have one : 1 ≤ M := le_trans (by simp) hJ
  have pow := pow_le_pow_right₀ one le
  have hx : 0 ≤ x := one_le_exp_iff.1 ((one_le_pow₀ one).trans far)
  have hδ : 0 ≤ δ := le_trans (by positivity) low
  exact h ρ ((Nat.cast_le.2 le).trans hC) hγ hJ sub bounded ht hb (pow.trans far) low up fun p hp good a c =>
    (agree p hp good a (c.trans (by gcongr))).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) pow)

end

theorem eventually_hasTate (h : ∀ k : ℕ, 0 < k → ∃ (K : Type) (_ : Fintype K) (_ : Group K) (bad : Finset ℕ) (law : ℕ → K → ℝ)
      (V : PlaceDepths P bad law) (χ : K →* (ZMod k)ˣ) (L : (K → RealFiltration G.Sub) → ℝ),
      IsCyclotomic V χ ℓ C L ∧ loss k = fun y => L (y ∘ χ))
    (ι : Type) [Fintype ι] (w : ℕ) : ∀ᶠ C₀ in atTop, HasTate P ℓ loss ι w C₀ := by
  refine eventually_hasTate_of_combs w ι (C := 3 * C + 21) (le_add_of_nonneg_left (by positivity)) ?_
  filter_upwards [eventually_gt_atTop 0, tendsto_exp_atTop.eventually_ge_atTop (2 ^ 18 + 24 * C),
    eventually_mul_le_exp (3 * C + 21)] with l pos large fast Ω _ _ k J u A fits w β
  obtain ⟨K, _, _, bad, law, V, χ, L, cyclotomic, eq⟩ := h k fits.bounds.pos
  rw [eq]
  exact cyclotomic.isComb fits (by linarith) pos large fast w β

end FontaineMazurTheory.DeRham.Tate
