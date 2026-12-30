import Gln.Results.AllFields.MackeyObstruction.Steps
import Gln.Results.AllFields.MackeyObstruction.GroupExtensions

set_option autoImplicit false

open Matrix groupCohomology
open Matrix.GeneralLinearGroup (det)

noncomputable section
namespace SectionsAndComplements.Close.Gu
open MainClauses.ArithmeticGeometry.DescentOverNumberFields
namespace Grp
section
variable {G : Type} [Group G] {c c' : G → G → ℂˣ} {x y : Multiplier G}

theorem class_exists (co : ∀ x y z, c x y * c (x * y) z = c y z * c x (y * z)) : ∃ x, HasClass c x :=
  ⟨_, ⟨fun p => .ofMul (c p.1 p.2), (mem_cocycles₂_iff _).2 fun g h j => (mul_comm _ _).trans (co g h j)⟩, fun _ _ => rfl, rfl⟩

theorem class_eq : HasClass c x → HasClass c' y → (x = y ↔ ∃ b : G → ℂˣ, ∀ g h, c' g h * (b g * b h) = c g h * b (g * h)) := by
  rintro ⟨z, hz, rfl⟩ ⟨z', hz', rfl⟩
  refine (H2π_eq_iff _ _).trans (exists_congr fun b : G → ℂˣ => funext_iff.trans (Prod.forall.trans (forall₂_congr fun g h => ?_)))
  rw [Pi.sub_apply, hz, hz']
  change b h / b (g * h) * b g = c g h / c' g h ↔ _
  rw [div_mul_eq_mul_div, div_eq_div_iff_mul_eq_mul, mul_comm, mul_comm (b h)]

theorem class_mul : HasClass c x → HasClass c' y → HasClass (fun g h => c g h * c' g h) (x + y) := by
  rintro ⟨z, hz, rfl⟩ ⟨z', hz', rfl⟩
  exact ⟨z + z', fun g h => congrArg₂ (· + ·) (hz g h) (hz' g h), map_add _ _ _⟩
end

variable (F K : Type) [Field F] [Field K] [Algebra F K]
abbrev incl : Gal(AlgebraicClosure K/K) →* Gal(AlgebraicClosure K/F) := AlgEquiv.restrictScalarsHom F
variable [IsGalois F K]
abbrev proj : Gal(AlgebraicClosure K/F) →* Gal(K/F) := AlgEquiv.restrictNormalHom K
theorem exact : Exact (incl F K) (proj F K) := galois

variable {F K} {r : Galois K ℂ 1} {x : Multiplier Gal(K/F)}

theorem splits (inv : Inv F r) {s : Gal(K/F) → _} {n : Gal(K/F) → Gal(K/F) → _} (hs : ∀ g, proj F K (s g) = g) (hn : ∀ g h, s g * s h = incl F K (n g h) * s (g * h)) :
    ∃ β, Splits (incl F K) (proj F K) (det.comp r) β fun g h => GeneralLinearGroup.det (r (n g h)) :=
  (exact F K).splits (χ := det.comp r) (fun γ n n' e => congrArg GeneralLinearGroup.det (inv γ n n' (AlgEquiv.ext_iff.1 e))) hs hn

theorem transgression_exists (inv : Inv F r) : ∃ x, IsTransgression (F := F) r x := by
  obtain ⟨s, n, hs, hn⟩ := (exact F K).sect
  obtain ⟨β, h⟩ := splits inv hs hn
  exact (class_exists ((exact F K).cocycle h)).imp fun x hx => ⟨s, n, fun g => (restrict_iff _ _).1 (hs g), fun g h => AlgEquiv.ext_iff.1 (hn g h), hx⟩

theorem class_iff (inv : Inv F r) (t : IsTransgression r x) {c y} (hc : HasClass c y) : x = y ↔ ∃ β, Splits (incl F K) (proj F K) (det.comp r) β c := by
  obtain ⟨s, n, hs, hn, hx⟩ := t
  obtain ⟨β, h⟩ := splits inv (fun g => (restrict_iff _ _).2 (hs g)) fun g h => AlgEquiv.ext (hn g h)
  exact (class_eq hx hc).trans ⟨fun ⟨b, hb⟩ => ⟨_, (exact F K).move h hb⟩, fun ⟨_, h'⟩ => (exact F K).compare h h'⟩
end Grp
open Grp

theorem st_group : St_group := fun F K _ _ _ _ _ _ r inv => by
  refine ⟨existsUnique_of_exists_of_unique (transgression_exists inv) fun x y tx ty => ?_, fun x tx => ⟨fun r' t x' inv' tx' ht => ?_, fun res ⟨j, hj, hr⟩ m => ?_⟩⟩
  · obtain ⟨_, _, -, -, hy⟩ := id ty
    exact (class_iff inv tx hy).2 ((class_iff inv ty hy).1 rfl)
  · obtain ⟨s, n, hs, hn, hx⟩ := tx
    obtain ⟨β, h⟩ := splits inv' (fun g => (restrict_iff _ _).2 (hs g)) fun g h => AlgEquiv.ext (hn g h)
    obtain ⟨y, hy⟩ := class_exists ((exact F K).cocycle h)
    obtain rfl := (class_iff inv' tx' hy).2 ⟨β, h⟩
    exact ⟨s, n, hs, hn, by simpa only [ht, map_mul] using class_mul hx hy⟩
  let θ := (AlgEquiv.ofRingEquiv (f := j) hj : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure K).symm.autCongr
  have hθ (n) : θ (incl F K n) = res n := AlgEquiv.ext fun z => j.symm_apply_eq.2 (hr n z).symm
  have onto := (exact F K).onto.comp θ.symm.surjective
  refine ⟨fun ρ hρ => ?_, fun P ⟨c, hc, hP⟩ cr => ?_⟩
  · obtain ⟨s, n, hs, hn, hx⟩ := tx
    have e (a γ) : ρ (θ (incl F K a * γ)) = sc m (det (r a)) * ρ (θ γ) := Units.ext (by rw [sc_mul, map_mul, map_mul, hθ, Units.val_mul, hρ, smul_one_mul])
    refine ⟨fun g => ρ (θ (s g)), ⟨_, hx, fun g h => ?_⟩, and_congr_right' (forall_congr' fun W => imp_congr_left (stable ρ _ onto (fun γ => ?_) W))⟩
    · rw [← sc_mul, ← e, ← map_mul, ← map_mul]
      exact congrArg (fun γ => (ρ (θ γ)).val) (AlgEquiv.ext (hn g h))
    · obtain ⟨a, ha⟩ := (exact F K).over ((restrict_iff _ _).2 (hs (proj F K (θ.symm γ)))).symm
      exact ⟨_, (congrArg ρ ((θ.apply_symm_apply γ).symm.trans (congrArg θ ha))).trans (e _ _)⟩
  · obtain ⟨β, h⟩ := (class_iff inv tx hc).1 rfl
    have := krullTopology_t2 (K := F) (L := AlgebraicClosure F)
    have := IsAlgClosure.isGalois K (AlgebraicClosure K)
    obtain ⟨ρ, cρ, hρ, e⟩ := (exact F K).lift θ (funext hθ ▸ continuous_conj res j.symm fun g z => j.injective (by rw [hr, j.apply_symm_apply, j.apply_symm_apply]))
      (continuous_det cr) h hP
    exact ⟨ρ, cρ, fun g => hθ g ▸ hρ g, and_congr_right' (forall_congr' fun W => imp_congr_left (stable ρ P onto e W))⟩

end SectionsAndComplements.Close.Gu
