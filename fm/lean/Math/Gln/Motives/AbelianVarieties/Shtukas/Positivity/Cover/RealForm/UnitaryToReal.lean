import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.RealForm.WeilMatrices
import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.RealForm.Places
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Positive.Realise
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Set Filter ShtukaTheory.ModelOverPrimes
open AbelianMotives (Z kappa logPrime QGroup)
open AbelianMotives.Cloth (IsRed CurveSquareRulesPrice Realised Almost)
open GaussianFoundations (Lin Sheaves Places Flow)
open GaussianFoundations.Flag (extendedHeight)
open GaussianFoundations.Motives (Onto IsPart)
open GaussianFoundations.Crossings (IsFrob)
open GaussianFoundations.Integers (PrimePlace)
open FiniteCoverTheory.DivisibilityMarkings.Host (IsEmb IsProd)
open ShtukaTheory.Scaling (Indep)
open ShtukaTheory.Positive.Cover Matrix
variable {L : Lin} [GaussianFoundations.World L] [Sheaves L] [Places L] {Zn : Zones L} {S : Sites Zn.D} {𝒲 : HeightedPlaceSystem} {𝒵 : Flow}
  {c : GaussianFoundations.Curve L 𝒵} {γ : 𝒵 →ₜ* GalQ}

variable (c γ) in
structure Form (m : Motive) {G : QGroup} (π₀ : Onto 𝒵 (Z.flow G)) where
  n : Type
  [fintype : Fintype n]
  [decEq : DecidableEq n]
  H : OpenSubgroup G
  π : G → Matrix n n ℂ
  map_mul : ∀ γ ∈ H, ∀ γ' ∈ H, π (γ * γ') = π γ * π γ'
  unitary (γ : G) : (π γ)ᴴ * π γ = 1
  lipschitz : ∃ C : ℝ, ∀ γ γ' i j, ‖π γ i j - π γ' i j‖ ≤ C * dist γ γ'
  frob : Almost c fun q u => ∀ F, GaussianFoundations.Motives.IsFrobenius q.val F → (γ u)⁻¹ * F ∈ GaussianFoundations.Motives.inertia q.val →
    ((π₀ u).g ∈ H ↔ F ∈ m.V.G) ∧ (F ∈ m.V.G → Matches m q (π (π₀ u).g) F)

attribute [instance] Form.fintype Form.decEq

theorem Form.exists_real {m : Motive} {I : 𝒲.In S} {X : Colours 𝒲} {π₀ : Onto 𝒵 (Z.flow X.G)} (F : Form c γ m π₀) (t : Tied Zn c γ)
    (h : Carries X I c π₀) (e : m.V.S = X.S) :
    ∃ R : X.RealForm m.V m.tr, m.V.G = ⊤ → F.H = ⊤ → Function.Injective F.π → R.Full := by
  obtain ⟨r, inj, star, trace, bound⟩ := Realise.exists_real F.n
  have frob := almost t h (P := fun q γ σ => (γ ∈ F.H ↔ σ ∈ m.V.G) ∧ (σ ∈ m.V.G → Matches m q (F.π γ) σ)) F.frob
  refine ⟨{
    d := _, H := F.H, π := fun γ => r (F.π γ), ramified := e
    sees := ⟨F.H.isOpen, frob.mono fun _ k => k.mono fun _ => And.left⟩
    map_mul := fun a ha b hb => by rw [F.map_mul a ha b hb, _root_.map_mul]
    orthogonal := fun γ => by rw [← star, ← _root_.map_mul, F.unitary, map_one]
    lipschitz := F.lipschitz.imp fun C l a b k k' => ?_
    frob := ?_ }, fun top all i => ⟨top, congrArg OpenSubgroup.toSubgroup all, inj.comp i, fun {p} hp n ε pos => ?_⟩⟩
  · obtain ⟨i, j, le⟩ := bound k k'
    exact le_trans (by simpa using le (F.π a - F.π b)) (l a b i j)
  · filter_upwards [frob, eventually_notMem m, eventually_ne_atTop 0] with q k hS n
    filter_upwards [k, 𝒲.ae_above q] with ω k e s
    subst e
    have hp := (𝒲.char_spec ω).resolve_left n
    have f : (𝒲.pri ω).IsFrob (𝒲.frob ω) := (AlgebraicPrime.isFrob_frob (by rwa [AlgebraicPrime.base_p (.inr hp)])).conj _
    obtain ⟨P, w⟩ := exists_isWeil m hp hS (𝒲.underlyingPrime_p_eq_char ω ▸ f.isFrobenius) s
    exact (w.charpoly_eq (k.2 s) fun j => by rw [← map_pow, trace]).imp_right fun e => ⟨_, e, by simp [w.kills]⟩
  · have mem (σ) : σ ∈ m.V.G := by simp [top]
    have one : char m 1 = Fintype.card F.n := by
      obtain ⟨q, k⟩ := (Weights.Field.tendsto_primeVal.eventually frob).exists
      have := 𝒲.isProbability_above (.inr q.2)
      obtain ⟨ω, k⟩ := k.exists
      obtain ⟨u, a, b⟩ := k.2 (mem _) 0
      obtain rfl : (Fintype.card F.n : ℤ) = u := Int.cast_injective (α := ℂ) (by simpa using b)
      simpa using a
    have base := AlgebraicPrime.base_p (.inr hp)
    have f := (AlgebraicPrime.isFrob_frob (v := .base p) (by rwa [base])).isFrobenius
    rw [base] at f
    obtain ⟨P, w⟩ := exists_isWeil m hp (e ▸ n) f (mem _)
    obtain ⟨j, le, u, a, b⟩ := w.dirichlet_exists_char_pow_eq_int one (half_pos pos)
    refine ⟨j, le, u, by push_cast; rw [mul_div_assoc]; linarith, fun ω e => ?_⟩
    rw [← m.V.map_pow (mem _)]
    exact tr_of_char (mem _) (by rw [Preworld.frob, conj_pow, char_conj m (mem _), e, b])

end ShtukaTheory.Positive.Realise
