import Gln.Results.Clauses.AbelianVarieties.WeilPairing.Points
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.LevelPairingUnique
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.LevelPairingKernel

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry MonObj Matrix NeronModelInfra GoodReductionJacobian

namespace WeilPairingPoints
variable {k : Type} [Field k] {A : AbelianVariety k}

theorem mem_kernel_iff [IsAlgClosed k] {ℓ n : ℕ} [Fact ℓ.Prime] {S : Coord ℓ n A.Pt} {ζ : ℕ → k} {𝓜 : A.X.left.Modules} {Ψ : Matrix (Fin n) (Fin n) ℚ_[ℓ]} (hℓ : (ℓ : k) ≠ 0)
    (hζ : IsRootSystem ℓ ζ) (h𝓜 : Scheme.Modules.IsInvertible 𝓜) (h : IsForm A S 𝓜 ζ Ψ) (m : ℕ) (b : Fin n → ℚ_[ℓ]) (hb : ∀ i, ‖b i‖ ≤ 1) :
    Nonempty ((Scheme.Modules.pullback (RiemannForm.translation A.X.hom (law A.X) (homAsPoint (S.p (.ofAdd (((ℓ : ℚ_[ℓ]) ^ m)⁻¹ • b)))))).obj 𝓜 ≅ 𝓜) ↔
      ∀ i, ‖(Ψ *ᵥ (((ℓ : ℚ_[ℓ]) ^ m)⁻¹ • b)) i‖ ≤ 1 := by
  obtain ⟨hA, hc, -, hd⟩ := to_bundle.1 k A
  obtain ⟨g, hg, -⟩ := dimension k A
  have hn : ((ℓ ^ m : ℕ) : k) ≠ 0 := by rw [Nat.cast_pow]; exact pow_ne_zero _ hℓ
  have hQ := (nsmul_pt hc _ _).2 (p_torsion S hb m)
  have pos : 0 < ‖(ℓ : ℚ_[ℓ]) ^ m‖ := norm_pos_iff.2 (ell_pow_ne m)
  refine (RiemannForm.forall_isLevelPairingValue_one_iff_nonempty_pullback_translation_iso k A.X.hom (law A.X) hc hA 𝓜 h𝓜 g (hd g hg) (ℓ ^ m) hn (pt hc _) hQ).symm.trans
    ⟨fun H i => ?_, fun H P hP => ?_⟩
  · obtain ⟨c, h₁⟩ := exists_nat _ (norm_dot (norm_single i) (norm_mulVec h.1 hb)) m
    have hP := (nsmul_pt hc _ _).2 (p_torsion S (norm_single i) m)
    have e : ζ m ^ c = ζ m ^ 0 := ((RiemannForm.existsUnique_isLevelPairingValue k A.X.hom (law A.X) hc hA 𝓜 h𝓜 (ℓ ^ m) hn _ _ hP hQ).unique
      (h.2 m c _ b (norm_single i) hb h₁) (H _ hP)).trans (pow_zero _).symm
    rw [pow_eq_iff (hζ m).1, Nat.cast_zero, sub_zero] at e
    have h₂ := norm_add_le h₁ e
    rw [sub_add_cancel, single_one_dotProduct] at h₂
    rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, inv_mul_le_one₀ pos]
    exact h₂
  · obtain ⟨y, rfl⟩ := pt_surjective hc P
    obtain ⟨a, ha, rfl⟩ := exists_of_torsion S ((nsmul_pt hc _ _).1 hP)
    have h₁ := norm_dot ha H
    rw [mulVec_smul, dotProduct_smul, smul_eq_mul, norm_mul, norm_inv, inv_mul_le_one₀ pos] at h₁
    have := h.2 m 0 a b ha hb (by rwa [Nat.cast_zero, sub_zero])
    rw [pow_zero] at this
    exact this
end WeilPairingPoints
open WeilPairingPoints

theorem form_size (h₁ : St_theta_kernel) (h₂ : St_rank_points) (h₃ : St_kernel_size) : St_form_size := by
  intro k _ _ p _ _ A ℓ n _ S ζ 𝓜 Ψ hp hζ h𝓜 h
  have hℓ : (ℓ : k) ≠ 0 := fun h0 => hp ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).1 ((CharP.cast_eq_zero_iff k p ℓ).1 h0)).symm
  obtain ⟨-, G, κ, hκ, hfin, hrank, hK⟩ := h₁ k A 𝓜 h𝓜
  obtain ⟨hf, e, he⟩ := h₂ k p A G κ hκ hfin
  have := isCommMonObj_of_isProper_of_geometricallyIntegral A.X
  have hset : ∀ y : A.Pt, ((∃ t, t ≫ κ = y.left) ∧ ∃ m : ℕ, y ^ ℓ ^ m = 1) ↔ ∃ x, S.p (.ofAdd x) = y ∧ ∀ i, ‖(Ψ *ᵥ x) i‖ ≤ 1 := fun y => by
    constructor
    · rintro ⟨hy, m, hm⟩
      obtain ⟨b, hb, rfl⟩ := exists_of_torsion S hm
      exact ⟨_, rfl, (mem_kernel_iff hℓ hζ h𝓜.1 h m b hb).1 ((hK _).1 hy)⟩
    · rintro ⟨x, rfl, hx⟩
      obtain ⟨m, hm⟩ := (S.range _).1 ⟨.ofAdd x, rfl⟩
      refine ⟨(hK _).2 ?_, m, hm⟩
      have hb := (S.ker _).1 ((p_pow S x m).symm.trans hm)
      have := mem_kernel_iff hℓ hζ h𝓜.1 h m _ hb
      rw [inv_smul_smul₀ (ell_pow_ne m)] at this
      exact this.2 hx
  have E := Equiv.subtypeEquivRight hset
  have hf' : Finite {y : A.Pt // (∃ t, t ≫ κ = y.left) ∧ ∃ m : ℕ, y ^ ℓ ^ m = 1} :=
    Finite.of_injective (fun y => (⟨y.1, y.2.1⟩ : {x : A.Pt // ∃ t, t ≫ κ = x.left})) fun _ _ h =>
      Subtype.ext (congrArg (fun z : {x : A.Pt // ∃ t, t ≫ κ = x.left} => z.1) h)
  obtain ⟨k₁, k₂⟩ := h₃ ℓ n A.Pt S Ψ h.1
  have hdet := k₁.1 (Finite.of_equiv _ E)
  refine ⟨hdet, ?_⟩
  rw [← k₂ hdet, ← Nat.cast_pow, ← hrank, he, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, norm_prime Fact.out hp, one_pow, _root_.mul_one,
    card_primary (ℓ := ℓ) (fun a b => mul_comm a b) (fun x : A.Pt => ∃ t, t ≫ κ = x.left) (hκ.2 _).1 (hκ.2 _).2]
  exact congrArg (fun N : ℕ => ‖(N : ℚ_[ℓ])‖) (Nat.card_congr E)

end MainClauses.AbelianCuspForms
