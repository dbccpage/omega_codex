import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Statements

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.VersalFamily
open CategoryTheory AlgebraicGeometry MonObj Matrix
open ShtukaTheory.Abelian (HomologyBasisIndex Qbar GalQ intMat)
open MainClauses.AbelianCuspForms (Coord AbelianScheme IsForm IsRootSystem law homAsPoint)

namespace HPairing
variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type} [Field k]

theorem toZModPow_eq (m : ℕ) (z : ℤ_[ℓ]) : PadicInt.toZModPow m z = (z.appr m : ℕ) := rfl

theorem pow_eq_iff {n : ℕ} {z : k} (hn : n ≠ 0) (h : IsPrimitiveRoot z n) (a b : ℕ) :
    z ^ a = z ^ b ↔ (a : ZMod n) = b := by
  rw [ZMod.natCast_eq_natCast_iff, h.eq_orderOf]
  exact (h.isOfFinOrder hn).pow_eq_pow_iff_modEq

theorem exists_exponent {ξ ζ : ℕ → k} (hξ : IsRootSystem ℓ ξ) (hζ : IsRootSystem ℓ ζ) :
    ∃ c : ℤ_[ℓ], ∀ m, ξ m = ζ m ^ c.appr m := by
  have hl : ∀ m, ℓ ^ m ≠ 0 := fun m => pow_ne_zero m (Fact.out : ℓ.Prime).ne_zero
  have : ∀ m, ∃ i : ℕ, ζ m ^ i = ξ m := fun m => by
    have : NeZero (ℓ ^ m) := ⟨hl m⟩
    obtain ⟨i, -, hi⟩ := (hζ m).1.eq_pow_of_pow_eq_one (hξ m).1.pow_eq_one
    exact ⟨i, hi⟩
  choose f hf using this
  have hd : ∀ m, (ℓ : ℤ) ^ m ∣ (f (m + 1) : ℤ) - f m := fun m => by
    have : ζ m ^ f m = ζ m ^ f (m + 1) := by rw [hf, ← (hξ m).2, ← hf, ← (hζ m).2, pow_right_comm]
    rw [pow_eq_iff (hl m) (hζ m).1, ZMod.natCast_eq_natCast_iff] at this
    exact_mod_cast this.dvd
  refine ⟨PadicInt.ofIntSeq _ (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (fun m => (f m : ℤ)) ℓ hd), fun m => ?_⟩
  rw [← hf, pow_eq_iff (hl m) (hζ m).1, ← toZModPow_eq,
    PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub (fun m => (f m : ℤ)) ℓ hd m, Int.cast_natCast]

theorem map_roots {k' : Type} [Field k'] {ζ : ℕ → k} (hζ : IsRootSystem ℓ ζ) (e : k →+* k') : IsRootSystem ℓ (e ∘ ζ) :=
  fun m => ⟨(hζ m).1.map_of_injective e.injective, by simp only [Function.comp_apply, ← map_pow, (hζ m).2]⟩

theorem exp_roots : IsRootSystem ℓ fun m => Complex.exp (2 * Real.pi * Complex.I / ℓ ^ m) := fun m => by
  have hl : (ℓ : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero
  refine ⟨by simpa only [Nat.cast_pow] using Complex.isPrimitiveRoot_exp _ (pow_ne_zero m (Fact.out : ℓ.Prime).ne_zero), ?_⟩
  simp only [← Complex.exp_nat_mul]
  congr 1
  field_simp
  ring

theorem exponent_gal {ζ : ℕ → Qbar} (hζ : IsRootSystem ℓ ζ) (e : Qbar →+* k) (σ : GalQ) (c c' : ℤ_[ℓ])
    (h : ∀ m, e (ζ m) ^ c.appr m = e (σ (ζ m)) ^ c'.appr m) :
    c = (cyclotomicCharacter Qbar ℓ σ.toRingEquiv : ℤ_[ℓ]) * c' := by
  have hl : ∀ m, ℓ ^ m ≠ 0 := fun m => pow_ne_zero m (Fact.out : ℓ.Prime).ne_zero
  refine PadicInt.ext_of_toZModPow.1 fun m => ?_
  have : NeZero (ℓ ^ m) := ⟨hl m⟩
  have hs : σ (ζ m) = _ := cyclotomicCharacter.spec ℓ σ.toRingEquiv (ζ m) (hζ m).1.pow_eq_one
  have h := h m
  rw [hs, map_pow, ← pow_mul] at h
  have h' := (pow_eq_iff (hl m) (map_roots hζ e m).1 _ _).1 h
  rw [Nat.cast_mul, ZMod.natCast_zmod_val] at h'
  rw [map_mul]
  exact h'

theorem pt_injective {R : Type} [CommRing R] {𝒳 : AbelianScheme R} {φ : R →+* k} (F : Fibre 𝒳 φ) : Function.Injective F.pt :=
  fun x y h => Over.OverMorphism.ext (F.isBase.isPullback.hom_ext h ((Over.w x).trans (Over.w y).symm))

end HPairing

theorem pairing (ℓ : ℕ) [Fact ℓ.Prime] (hSch : AbelianSchemeFibreProperties) (hOn : LOn) (hLift : HomomorphismMatrix ℓ) (hSp : LSpecial ℓ) (hMove : LFormMove ℓ)
    (hCh : LFormChange ℓ) (hB : LBettiCoord ℓ) : HPairing ℓ := by
  intro d W
  have hl : (ℓ : Qbar) ≠ 0 := by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero
  have hl' : (ℓ : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero
  choose c hc using fun e : Qbar →+* ℂ => HPairing.exists_exponent (HPairing.exp_roots (ℓ := ℓ)) (HPairing.map_roots W.roots e)
  refine ⟨fun e => c e * (W.ε * d), fun e σ => ?_, ?_⟩
  · beta_reduce
    rw [← _root_.mul_assoc _ (c _), ← HPairing.exponent_gal W.roots e σ (c e) (c (e.comp σ)) fun m => (hc e m).symm.trans (hc (e.comp σ) m)]
  intro g x e ψ _ hx hψ
  obtain ⟨φ, rfl⟩ := (((hOn g d (W.U g)).2 Qbar).1 x).1 hx
  let D := W.D g
  have hψ' : ∀ a b, (inner ℂ ((D.unif (e.comp φ)).period a) ((D.unif (e.comp φ)).period b)).im = a ⬝ᵥ intMat ℝ ψ *ᵥ b := by
    rw [← D.period_spec]
    exact hψ
  change (D.betti ((W.U g).co φ) e)ᵀ * J (Fin g) ℤ_[ℓ] * D.betti ((W.U g).co φ) e = (c e * (W.ε * d)) • intMat ℤ_[ℓ] ψ
  obtain ⟨hcomm, -, hF⟩ := hSch g _ _ (W.U g).𝒜
  obtain ⟨hdim, hample, -⟩ := (hF ℂ (e.comp φ)).2 (D.fc (e.comp φ))
  obtain ⟨S, hS⟩ := hSp g _ Qbar Qbar ℂ (toAbelianScheme (W.U g).𝒜) φ e φ (e.comp φ) (D.fq φ) (D.fc (e.comp φ)) (D.tate φ) hcomm hdim
    hl.isUnit rfl rfl
  have fS := hMove g _ Qbar Qbar ℂ (toAbelianScheme (W.U g).𝒜) (W.U g).𝒜.pol φ (algebraMap Qbar Qbar) e φ (e.comp φ) (D.fq φ)
    (D.fc (e.comp φ)) (D.tate φ) S W.ζ _ hcomm (W.U g).𝒜.pol_isInvertible (fun _ _ h => h) hl rfl rfl hS (D.form φ)
  obtain ⟨T, hT, fT⟩ := hB g _ (D.unif (e.comp φ))
  have fT := ((hCh g ℂ _ T _ _ hl' hample.1 HPairing.exp_roots).2 _ (fT _ d W.ε ψ (D.normal _) hψ')).2.2 _ (c e)
    (HPairing.map_roots W.roots e) (hc e)
  obtain ⟨F, hF⟩ := (hLift g _ T).2.2.2.2.2 g _ S (MonoidHom.id _)
  have fT' := ((hCh g ℂ _ S _ _ hl' hample.1 (HPairing.map_roots W.roots e)).2 _ fS).2.1 T F fun a => (hF a).symm
  have hb : D.betti ((W.U g).co φ) e = F := (hLift g _ S).2.2.2.2.1 g _ _ fun a j => by
    rw [hF, MonoidHom.id_apply, hT]
    apply HPairing.pt_injective
    obtain ⟨y, -, h₁, h₂⟩ := hS ((D.betti ((W.U g).co φ) e).map (↑) *ᵥ fun i => a i / ℓ ^ j)
    have h₀ : sp (algebraMap Qbar Qbar) = 𝟙 _ := Spec.map_id _
    rw [h₀, Category.id_comp] at h₁
    rw [h₂, ← h₁]
    exact D.betti_spec φ e a j
  rw [hb, mul_smul]
  exact (hCh g ℂ _ T _ _ hl' hample.1 (HPairing.map_roots W.roots e)).1.unique fT' fT

end AbelianMotives.ClassicalResults₂.VersalFamily
