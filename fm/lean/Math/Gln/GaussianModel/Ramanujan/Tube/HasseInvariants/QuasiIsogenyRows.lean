import Gln.GaussianModel.Ramanujan.Tube.HasseInvariants.Invariants
import Gln.GaussianModel.Ramanujan.Tube.Display.Basic

noncomputable section
namespace RamanujanBound.Tube.Hasse
open Matrix Setup RamanujanBound.Witt
variable {𝔖 : Setup} {S : Type} [CommRing S] [Algebra 𝔖.k S] (x : 𝔖.Display S) {w : 𝔖.N → 𝔖.W₀ S} {l : ℕ}

def back : Mat 𝔖.m (𝔖.W₀ S) := (x.U⁻¹).1.map (𝔖.step₁ S).φ * wt (𝔖.ι₀ S) 𝔖.first * (x.V⁻¹).1

theorem back_slope : back x * Setup.slope x.U.1 x.V.1 = ϖ (𝔖.ι₀ S) • wt (𝔖.ι₀ S) 𝔖.first := by
  simp only [back, Setup.slope, mul_assoc, Units.inv_mul_cancel_left]
  rw [← mul_assoc (wt (𝔖.ι₀ S) 𝔖.first), wt_mul_compl, smul_one_mul, mul_smul_comm, ← mul_assoc, ← Matrix.map_mul, Units.inv_mul]; simp

theorem det_slope (U : GL 𝔖.N (𝔖.W₁ S)) (V : GL 𝔖.N (𝔖.W₀ S)) : Associated (ϖ (𝔖.ι₀ S) ^ (𝔖.m + 1)) (Setup.slope U.1 V.1).det := by
  have e := congr($(wt_mul_compl (ι := 𝔖.ι₀ S) (T := 𝔖.first)).det)
  rw [det_mul, det_smul, det_one, mul_one, Fintype.card_fin] at e
  convert associated_mul_unit_right _ _ ((isUnits_det_units V).mul ((isUnits_det_units U).map (𝔖.step₁ S).φ)) using 1
  simp only [Setup.slope, det_mul, ← e, AlgHom.map_det, AlgHom.mapMatrix_apply]; ring

def divided (w : 𝔖.N → 𝔖.W₀ S) (i : 𝔖.N) : 𝔖.W₀ S := if i = 0 then (𝔖.step₁ S).φ ((𝔖.step₀ S).δ (w 0)) else σ (w i)

def next (w : 𝔖.N → 𝔖.W₀ S) : 𝔖.N → 𝔖.W₀ S := divided w ᵥ* back x

theorem next_slope (z : res (w 0) = 0) : next x w ᵥ* Setup.slope x.U.1 x.V.1 = ϖ (𝔖.ι₀ S) • (σ ∘ w) := by
  rw [next, vecMul_vecMul, back_slope, vecMul_smul]; congr 1; ext1 i
  by_cases e : i = 0 <;> simp [wt, vecMul_diagonal, divided, e]
  rw [← φ_φ, ← (𝔖.step₀ S).ϖ_mul_δ z, map_mul, map_ϖ, mul_comm]

def iteratedFirstCoordinate (l : ℕ) (w : 𝔖.N → 𝔖.W₀ S) : S :=
  after ((ρ₁ 𝔖 S).comp (ρ₀ 𝔖 S)) ((bar x.V⁻¹)ᵀ * off * (bar x.U⁻¹)ᵀ.map (ρ₁ 𝔖 S)) l (res ∘ w)

@[simp] theorem later_varpi_smul_eq_zero : iteratedFirstCoordinate x l (ϖ (𝔖.ι₀ S) • w) = 0 := by rw [iteratedFirstCoordinate, show res ∘ (ϖ (𝔖.ι₀ S) • w) = 0 by ext; simp, after_null]

theorem iteratedFirstCoordinate_next (z : res (w 0) = 0) : iteratedFirstCoordinate x l (next x w) = iteratedFirstCoordinate x (l + 1) w + res (divided w 0) ^ 𝔖.F.q ^ l * most x l := by
  have d : (wt (𝔖.ι₀ S) 𝔖.first).map res = off := by simp [wt, off, apply_ite res]
  have b : ((back x).map res)ᵀ = (bar x.V⁻¹)ᵀ * off * (bar x.U⁻¹)ᵀ.map (ρ₁ 𝔖 S) := by
    simp only [back, Matrix.map_mul, d, transpose_mul, off_transpose, mul_assoc]; rfl
  have e : res ∘ divided w = (ρ₁ 𝔖 S).comp (ρ₀ 𝔖 S) ∘ res ∘ w + res (divided w 0) • Pi.single 0 1 := by
    ext i; by_cases e : i = 0 <;> simp [divided, e, z, ← φ_φ]
  rw [iteratedFirstCoordinate, next, ← mulVec_transpose, comp_mulVec, transpose_map (M := back x), b, e, mulVec_add, mulVec_smul, after_add, after_smul, ← ρ_iterate, ← ρ_comm]; rfl

theorem val_id_injective : Function.Injective (𝔖.val (.id 𝔖.k 𝔖.k)) :=
  fun _ _ e => eq_of_val fun s => Subsingleton.elim (.id ..) s ▸ e

theorem most_eq_zero (x : 𝔖.Display 𝔖.k) (b : ℕ) : most x b = 0 := by
  induction b using Nat.strong_induction_on with | _ b ih => ?_
  by_contra ne
  obtain ⟨n, G, e⟩ := x.regular
  replace e := e (.id ..)
  have eq : ϖ (𝔖.ι₀ 𝔖.k) • G.map σ = G * Setup.slope x.U.1 x.V.1 := Matrix.map_injective val_id_injective <| by
    beta_reduce; rw [Matrix.map_mul, e, smul_mul_assoc, ← x.eq]
    ext i j; have := congr($e i j); simp only [map_apply] at this; simp [val_σ, this, mul_left_comm]
  have det : G.det ≠ 0 := fun z => by
    obtain ⟨u, i, d⟩ := x.det_g (.id ..)
    simpa [z, e, d, ϖL_ne_zero, i.ne_zero] using AlgHom.map_det (𝔖.val (.id ..)) G
  let D (e : ℕ) (w : 𝔖.N → 𝔖.W₀ 𝔖.k) := ∃ z, G.det • w = ϖ (𝔖.ι₀ 𝔖.k) ^ e • z ᵥ* G
  obtain ⟨c, u, d⟩ := exists_eq_pow_mul det
  have step {e w} (z : res (w 0) = 0) : D e w → D e (next x w) := fun ⟨v, h⟩ => by
    refine ⟨(u * σ u⁻¹.1) • (σ ∘ v), sub_eq_zero.1 (eq_zero_of_vecMul_eq_zero ((det_slope x.U x.V).ne_zero_iff.1 (isRegular_ϖ.pow _).ne_zero) ?_)⟩
    simp only [sub_vecMul, smul_vecMul, next_slope x z, vecMul_vecMul, ← eq, vecMul_smul]
    ext1 i
    have k := congr(σ (u⁻¹.1 * $h i))
    have m : σ ((v ᵥ* G) i) = ((σ ∘ v) ᵥ* G.map σ) i := σ.toRingHom.map_vecMul ..
    have o := congr(σ $(u.inv_mul))
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul, d, map_mul, map_pow, map_one, map_ϖ, m, Function.comp_apply] at k o ⊢
    linear_combination u * ϖ _ * (k - ϖ _ ^ c * σ (w i) * o)
  have down {e} (l) (le : l ≤ b) {w} (h : D e w) (n : iteratedFirstCoordinate x l w ≠ 0) : ∃ w, D e w ∧ res (w 0) ≠ 0 := by
    induction l generalizing w with
    | zero => exact ⟨w, h, n⟩
    | succ l k =>
      by_cases z : res (w 0) = 0
      exacts [k (by omega) (step z h) (by simpa [iteratedFirstCoordinate_next x z, ih l le]), ⟨w, h, z⟩]
  have all (e : ℕ) : ∃ w, D e w ∧ res (w 0) ≠ 0 := by
    induction e with
    | zero => exact ⟨1, ⟨1 ᵥ* G.adjugate, by simp [adjugate_mul, vecMul_smul]⟩, by simp⟩
    | succ e k =>
      obtain ⟨w, ⟨z, h⟩, n⟩ := k
      exact down b le_rfl (step (w := ϖ (𝔖.ι₀ 𝔖.k) • w) (by simp) ⟨z, by rw [smul_comm, h, smul_smul, pow_succ']⟩) (by simp [iteratedFirstCoordinate_next, divided, n, ne])
  obtain ⟨w, ⟨z, h⟩, n⟩ := all (c + 1)
  have : u.1 * w 0 = ϖ _ * (z ᵥ* G) 0 := (isRegular_ϖ.pow c).left (by simpa only [Pi.smul_apply, smul_eq_mul, d, pow_succ, mul_assoc] using congr($h 0))
  simpa [n, (u.isUnit.map res).ne_zero] using congr(res $this)

end RamanujanBound.Tube.Hasse
