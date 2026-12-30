import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Period.RealDigits
import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Period.LeadingDigits
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Positive.Setting.Digits
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter Topology
variable {W : HeightedPlaceSystem} {I : Index} {m : Motive}

def choice (I : Index) (X : Colours W) (K : ℝ) (F : X.RealForm m.V m.tr) (p : ℕ) (cover : X.IsCover K) (prime : p.Prime)
    (notMem : p ∉ X.S) : Setting W I m where
  X := X
  K := K
  F := F
  cover := cover
  p := p
  prime := prime
  notMem := F.ramified ▸ notMem
  a := ⌈12 * K⌉₊
  large := Nat.le_ceil _
  j₀ := I.digits p ⌈12 * K⌉₊
  size_pow := Index.hasSize_digits (Nat.one_lt_cast.2 prime.one_lt) (Nat.cast_nonneg _)
  x₀ i := 2 * ⌊Real.exp √(I.U i)⌋₊ + 1
  odd _ := odd_two_mul_add_one _
  admissible := by
    have h := I.admissible_exp_sqrt
    refine ⟨(h.negligible.const_mul 3).of_le (.of_forall fun i => ?_), fun k => (h.large k).mono fun i e => e.trans ?_⟩
    · rw [Nat.abs_cast]
      push_cast
      linarith [Nat.floor_le (Real.exp_pos √(I.U i)).le, Real.one_le_exp (Real.sqrt_nonneg (I.U i))]
    · push_cast
      linarith [Nat.lt_floor_add_one (Real.exp √(I.U i)), Nat.cast_nonneg (α := ℝ) ⌊Real.exp √(I.U i)⌋₊]
  M i := 2 ^ I.digits 2 3 i
  M_pos _ := by positivity
  size_M := by simpa using Index.hasSize_digits (I := I) one_lt_two zero_le_three

variable (S : Setting W I m) [StateTheory] [HeightAverageLaws] [ElementFunctorNoiseTheory] [Chebotarev] [W.HasShtukas] [Shtuka.HasCross W]
  [S.HasAverages]

theorem basic (graph : ∀ {δ s s' τ}, S.flags.Near δ s → S.flags.Near δ s' → τ ≤ 3 * S.top → let φ := W.generic I;
    S.flags.Graph φ τ (φ.N (S.P s τ) ⊔ φ.N (S.Lo δ τ) ⊔ (φ.N (S.P s' τ) ⊔ φ.N (S.ResidueFlag τ)))) : S.flags.Basic S.p := by
  have cast {τ : ℕ} (h : τ ≤ 4 * S.top) : (τ : ℝ) ≤ 100 * S.top := by exact_mod_cast (by omega : τ ≤ 100 * S.top)
  have t0 : 2 * S.a + 100 ≤ S.top := S.flags.le_top
  exact {
    state_β := fun _ φ => S.state_β φ _
    state_T := fun j φ => (S.state_β φ _).smul (by positivity)
    state := fun hs _ φ => ⟨state_P S hs φ _, S.state_rescaledSpreadFlag hs φ _, S.state_Z hs φ _, S.state_Lo hs φ _, S.state_residueFlag φ _⟩
    times_β := S.basic_times_β
    cancel_β := S.basic_cancel_β
    times_P := fun {s τ b c} φ hs le h => ((state_P S hs φ _).mor_iff (state_P S hs φ _)).1
      (mor_P S hs φ h b.cast_nonneg τ.cast_nonneg (by simp) (by simpa using cast le))
    le_real := fun φ hs le => le_real S hs φ (by simpa using cast le)
    real_le := fun φ hs _ => real_le S hs φ _
    dim_real := fun φ => S.dim_real φ
    dims := fun {s τ} φ hs (le : τ ≤ 4 * S.top) => ⟨by
      dsimp only
      rw [(state_P S hs φ τ).dim_N, (W.generic_finer φ).rk_id (state_P S hs _ τ), P,
        (averages_rid_beta S τ).rk (.of_over hs .one .one), S.rk_β _ τ.cast_nonneg (cast le)]
      ring, S.dim_N_rescaledSpreadFlag hs φ τ.cast_nonneg (cast le),
      S.dim_Z hs φ (by positivity) (by exact_mod_cast (by omega : τ + S.a ≤ 100 * S.top))⟩
    Map_secondCoordinate_le := fun φ hs _ => AddSubgroup.map_le_iff_le_comap.2 <|
      ((state_P S hs φ _).mor_iff (S.state_rescaledSpreadFlag hs φ _)).1 ((W.generic_finer φ).mor (HasAverages.adic _ hs))
    le_Z := S.basic_le_Z
    height := fun hs _ => (light_P S hs _).heightLE
    lipschitz := fun _ => (averages_rid_beta S _).lipschitz
    graph := graph
    fill := S.basic_fill
    same := S.basic_same
    fixed := S.basic_fixed }

end ShtukaTheory.Positive.Setting.Digits
