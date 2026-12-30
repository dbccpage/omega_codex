import Gln.Results.Clauses.AbelianVarieties.Statements.Statement
import Gln.Results.Clauses.AbelianVarieties.InfinitePlaces.CentralCharacter

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms.Central
open Matrix NumberField IsDedekindDomain Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem dia_eq {A : Type} [CommRing A] (t : Aˣ) : (RamanujanSelberg.blockScalarDiagonal n t : GL (Fin n) A) = GeneralLinearGroup.scalar (Fin n) t := eq_scalar t _ rfl

def IsCentral (φ : RamanujanSelberg.G K n → ℂ) (ω : (RamanujanSelberg.Ad K)ˣ →* ℂ) : Prop := ∀ z g, φ (GeneralLinearGroup.scalar (Fin n) z * g) = ω z * φ g

theorem exists_omega {φ : RamanujanSelberg.G K n → ℂ} (h : RamanujanSelberg.IsCuspForm φ) : ∃ ω : (RamanujanSelberg.Ad K)ˣ →* ℂ, Continuous ω ∧ IsCentral φ ω := by
  obtain ⟨g₀, hg⟩ := Function.ne_iff.1 h.ne
  exact exists_central h.cont hg fun z => (h.cen z).imp fun c hc g => by rw [← dia_eq]; exact hc g

theorem omega_principal {φ : RamanujanSelberg.G K n → ℂ} (h : RamanujanSelberg.IsCuspForm φ) {ω : (RamanujanSelberg.Ad K)ˣ →* ℂ} (hω : IsCentral φ ω) (x : Kˣ) :
    ω (Units.map (algebraMap K (AdeleRing (𝓞 K) K)).toMonoidHom x) = 1 := by
  obtain ⟨g₀, hg⟩ := Function.ne_iff.1 h.ne
  have h₁ := h.inv (GeneralLinearGroup.scalar (Fin n) x) g₀
  rw [GeneralLinearGroup.map_scalar] at h₁
  exact mul_right_cancel₀ hg (((hω _ g₀).symm.trans h₁).trans (one_mul _).symm)

theorem jFin_scalar (v : RamanujanSelberg.Pl K) (z : (RamanujanSelberg.Ad K)ˣ) (h₁ : z.val.1 = 1) (h₂ : ∀ w, w ≠ v → z.val.2 w = 1) (ϖ : (v.adicCompletion K)ˣ) (hϖ : ϖ.val = z.val.2 v) :
    RamanujanSelberg.finitePlaceEmbedding v (GeneralLinearGroup.scalar (Fin n) ϖ) = GeneralLinearGroup.scalar (Fin n) z :=
  eq_scalar_of_map (B := RamanujanSelberg.Ad K) (fun x => (0, RestrictedProduct.single (fun w : RamanujanSelberg.Pl K => w.adicCompletionIntegers K) v x))
    (Prod.ext rfl (RestrictedProduct.single_zero ..)) ϖ z
    (finite_val v z.val _ h₁ h₂ rfl ((RestrictedProduct.single_eq_same ..).trans (by rw [hϖ])) fun _ hw => RestrictedProduct.single_eq_of_ne _ _ hw) _ rfl

theorem omega_finite {φ : RamanujanSelberg.G K n → ℂ} (h : RamanujanSelberg.IsCuspForm φ) {ω : (RamanujanSelberg.Ad K)ˣ →* ℂ} (hω : IsCentral φ ω) {v : RamanujanSelberg.Pl K} {a : Multiset ℂ} (ha : RamanujanSelberg.Sat v φ a)
    (z : (RamanujanSelberg.Ad K)ˣ) (h₁ : z.val.1 = 1) (h₂ : ∀ w, w ≠ v → z.val.2 w = 1) (h₃ : Valued.v (z.val.2 v) = WithZero.exp (-1 : ℤ)) : ω z = a.prod := by
  obtain ⟨g₀, hg⟩ := Function.ne_iff.1 h.ne
  have h0 : z.val.2 v ≠ 0 := fun h0 => by rw [h0, map_zero] at h₃; exact WithZero.exp_ne_zero h₃.symm
  have h₄ := ha.2.2 (Units.mk0 _ h0) h₃ n le_rfl g₀
  have h₅ : RamanujanSelberg.hecke v (GeneralLinearGroup.scalar (Fin n) (Units.mk0 _ h0)) φ g₀ = φ (g₀ * RamanujanSelberg.finitePlaceEmbedding v (GeneralLinearGroup.scalar (Fin n) (Units.mk0 _ h0))) :=
    finsum_orbit_central (RamanujanSelberg.KO v n) _ (GeneralLinearGroup.scalar_commute _) (fun x => φ (g₀ * RamanujanSelberg.finitePlaceEmbedding v x)) fun k hk =>
      (congrArg φ ((congrArg (g₀ * ·) (map_mul (RamanujanSelberg.finitePlaceEmbedding v) _ k)).trans (mul_assoc _ _ _).symm)).trans (ha.2.1 k hk _)
  rw [dia_eq, h₅, jFin_scalar v z h₁ h₂ _ rfl, ← GeneralLinearGroup.scalar_commute, hω _ g₀, Nat.sub_self, mul_zero, pow_zero, one_mul, esymm_card ha.1] at h₄
  exact mul_right_cancel₀ hg h₄

theorem jInf_scalar {𝕜 : Type} [RCLike 𝕜] (w : InfinitePlace K) (e : w.Completion ≃+* 𝕜) (u : 𝕜ˣ) :
    RamanujanSelberg.infinitePlaceEmbedding w e (GeneralLinearGroup.scalar (Fin n) u) = GeneralLinearGroup.scalar (Fin n) (loc w e u) :=
  eq_scalar_of_map (B := RamanujanSelberg.Ad K) (fun x => (Pi.single (M := fun w : InfinitePlace K => w.Completion) w (e.symm x), 0))
    (Prod.ext ((congrArg (Pi.single (M := fun w : InfinitePlace K => w.Completion) w) (map_zero e.symm)).trans (Pi.single_zero w)) rfl) u (loc w e u)
    (loc_val w e u _ (Pi.single_eq_same (M := fun w : InfinitePlace K => w.Completion) w _)
      (fun _ hw => Pi.single_eq_of_ne (M := fun w : InfinitePlace K => w.Completion) hw _) rfl) _ rfl

theorem infAt_trace {𝕜 H : Type} [RCLike 𝕜] [Group H] (j : GL (Fin n) 𝕜 →* H) {φ : H → ℂ} {l : Multiset ℂ} (h : RamanujanSelberg.InfAt j φ l) {g : H} (hg : φ g ≠ 0)
    {χ : 𝕜ˣ → ℂ} (hχ : ∀ u, φ (g * j (GeneralLinearGroup.scalar (Fin n) u)) = χ u * φ g) : LocalTrace χ l.sum :=
  local_trace j (fun X (t : ℝ) => (Matrix.isUnit_exp ((t : 𝕜) • X)).unit) (fun X => tangent_exp X _ fun _ => IsUnit.unit_spec _) (RamanujanSelberg.elementaryLieDerivative j) (fun _ _ => rfl)
    h.2.1 hg h.1 (fun u => h.2.2 u g) hχ

theorem omega_infinite {φ : RamanujanSelberg.G K n → ℂ} (h : RamanujanSelberg.IsCuspForm φ) {ω : (RamanujanSelberg.Ad K)ˣ →* ℂ} (hω : IsCentral φ ω) {𝕜 : Type} [RCLike 𝕜] (w : InfinitePlace K)
    (e : w.Completion ≃+* 𝕜) {l : Multiset ℂ} (hl : RamanujanSelberg.InfAt (RamanujanSelberg.infinitePlaceEmbedding w e) φ l) : LocalTrace (fun u => ω (loc w e u)) l.sum := by
  obtain ⟨g₀, hg⟩ := Function.ne_iff.1 h.ne
  exact infAt_trace _ hl hg fun u => by rw [jInf_scalar, ← GeneralLinearGroup.scalar_commute, hω _ g₀]

theorem hecke_character (π : WeightForm K) : ∃ ω : (AdeleRing (𝓞 K) K)ˣ →* ℂ,
    HeckeCharacter ω (fun v => (π.α v).prod) fun τ => (π.f.n : ℂ) / 2 - (((π.l τ).count (-1 / 2) : ℕ) : ℂ) := by
  obtain ⟨ω, hc, hω⟩ := exists_omega π.f.cusp
  exact ⟨ω, hecke_character_of π.f.n (fun v => (π.α v).prod) π.l ω hc (omega_principal π.f.cusp hω) (π.sat.mono fun _ hv => omega_finite π.f.cusp hω hv)
    (fun τ => (π.inf τ).2) (fun τ e => ⟨((π.inf τ).1.1 e).1, omega_infinite π.f.cusp hω _ e ((π.inf τ).1.1 e)⟩)
    fun τ e he he' => ⟨((π.inf τ).1.2 e he he').1, omega_infinite π.f.cusp hω _ e ((π.inf τ).1.2 e he he')⟩⟩

end MainClauses.AbelianCuspForms.Central
