import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RegularElements.SchurNondegeneratePairing
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RegularElements.GelfandFormula
section

open PadicHodge PadicHodge.G PadicHodge.W Matrix EichlerShimuraIwahori.ExtendedKroneckerPower
set_option linter.unusedSectionVars false

noncomputable section
namespace EichlerShimuraIwahori.KroneckerLeftMultiplication
variable {p : ℕ} [Fact p.Prime]

section
variable {J : Type} [Fintype J] [DecidableEq J]

def leftAct (R : Matrix J J ℂ_[p]) (g : Γ p) : Matrix J J ℂ_[p] →+ Matrix J J ℂ_[p] :=
  AddMonoidHom.mk' (fun Y => R * Y.map (σC g)) fun Y Z => by
    have : (Y + Z).map (σC g) = Y.map (σC g) + Z.map (σC g) := by ext; simp
    rw [this, Matrix.mul_add]

theorem lm_apply (R : Matrix J J ℂ_[p]) (g : Γ p) (Y : Matrix J J ℂ_[p]) : leftAct R g Y = R * Y.map (σC g) := rfl

theorem lm_smul (R : Matrix J J ℂ_[p]) (g : Γ p) (c : ℂ_[p]) (Y : Matrix J J ℂ_[p]) :
    leftAct R g (c • Y) = σC g c • leftAct R g Y := by
  have : (c • Y).map (σC g) = σC g c • Y.map (σC g) := by ext; simp
  rw [lm_apply, lm_apply, this, Matrix.mul_smul]

def colMat (B : Matrix J J ℂ_[p]) (lm' : J × J) : Matrix J J ℂ_[p] :=
  Matrix.of fun i j => if j = lm'.2 then B i lm'.1 else 0

theorem leftAct_colMat {R B : Matrix J J ℂ_[p]} {g : Γ p} {f : J → ℂ_[p]} (hf : ∀ u, f u ≠ 0)
    (h : R * B.map (σC g) * diagonal f = B) (lm' : J × J) :
    leftAct R g (colMat B lm') = (f lm'.1)⁻¹ • colMat B lm' := by
  ext i j
  have h1 := congrFun (congrFun h i) lm'.1
  rw [Matrix.mul_diagonal] at h1
  simp only [lm_apply, colMat, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hj : j = lm'.2
  · simp only [hj, if_true]
    rw [← h1]
    field_simp [hf lm'.1]
    simp [Matrix.mul_apply]
  · simp [hj]

theorem sum_smul_colMat (B : (Matrix J J ℂ_[p])ˣ) (φ : J → ℂ_[p]) :
    ∑ lm' : J × J, (B⁻¹.val lm'.1 lm'.2 * φ lm'.1) • colMat B.val lm' = B.val * diagonal φ * B⁻¹.val := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.sum_apply, Matrix.smul_apply, colMat, Matrix.of_apply, smul_eq_mul,
    Fintype.sum_prod_type, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

end

end EichlerShimuraIwahori.KroneckerLeftMultiplication

end
end
section

open PadicHodge PadicHodge.G PadicHodge.W Matrix EichlerShimuraIwahori.ExtendedKroneckerPower EichlerShimuraIwahori.LinearInKroneckerPower EichlerShimuraIwahori.SeparabilityPolynomial₂ EichlerShimuraIwahori.KroneckerLeftMultiplication

set_option linter.unusedSimpArgs false

noncomputable section
namespace EichlerShimuraIwahori.LocalRegularElements
variable {p : ℕ} [Fact p.Prime]

theorem fix_tw {n : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n} (hρ : IsRepL H ρ) (δ : Γ p) :
    ∃ V : Subgroup (Γ p), IsOpen (V : Set (Γ p)) ∧
      ∀ g ∈ V, ∀ u ∈ H, ((ρ u).val.map (cI δ)).map (σC g) = (ρ u).val.map (cI δ) := by
  obtain ⟨V, v1, v2⟩ := fix_fld hρ
  refine ⟨V.comap (MulAut.conj δ).toMonoidHom,
    v1.preimage ((continuous_const.mul continuous_id).mul continuous_const), fun g hg u hu => ?_⟩
  ext i j
  have h1 : (δ * g * δ⁻¹) ((ρ u).val i j) = (ρ u).val i j := congrFun (congrFun (v2 _ hg u hu) i) j
  have h2 : g (δ⁻¹ ((ρ u).val i j)) = δ⁻¹ ((ρ u).val i j) := by
    have := congrArg (δ⁻¹ : Γ p) h1
    simpa [AlgEquiv.mul_apply] using this
  exact (σC_coe g _).trans (congrArg _ h2)

theorem kroneckerPow_extOne_diagonal {n d : ℕ} (a : Fin n → ℤ) (x : ℂ_[p]) (hx : x ≠ 0) :
    kroneckerPower d (extOne (diagonal fun l => x ^ a l)) = diagonal fun u => x ^ ∑ t, (u t).elim 0 a := by
  rw [ext_diag, kroneckerPower_diagonal]
  congr 1
  funext u
  rw [← prod_zpow_eq_zpow_sum₁₁ _ x hx]
  refine Finset.prod_congr rfl fun t _ => ?_
  cases u t <;> simp [ext_nn, extOne_some_some, extOne_none_some, extOne_some_none]


theorem exists_mem_open_charpoly_separable {n : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n} {δ : Γ p} {a : Fin n → ℤ} (hρ : IsRepL H ρ)
    (hB : HasWeightEigenbasis₂ ρ δ a) (ha : Function.Injective a) (U0 : Subgroup (Γ p)) (hU0 : IsOpen (U0 : Set (Γ p))) :
    ∃ g ∈ U0 ⊓ H, (ρ g).val.charpoly.Separable := by
  by_contra hns
  push Not at hns
  obtain ⟨U, A, hU, hA⟩ := hB
  obtain ⟨V, v1, v2⟩ := fix_tw hρ δ
  let G := U0 ⊓ H ⊓ U ⊓ V
  have oG : IsOpen (G : Set (Γ p)) := by
    simp only [G, Subgroup.coe_inf]; exact ((hU0.inter hρ.1).inter hU).inter v1
  obtain ⟨d, Λ, hΛ⟩ := lin_poly (R := ℂ_[p]) (sepPol n)
  let Rg : Γ p → Matrix (Fin d → Option (Fin n)) (Fin d → Option (Fin n)) ℂ_[p] :=
    fun g => kroneckerPower d (extOne ((ρ g).val.map (cI δ)))
  let B : (Matrix (Fin d → Option (Fin n)) (Fin d → Option (Fin n)) ℂ_[p])ˣ :=
    ⟨kroneckerPower d (extOne A.val), kroneckerPower d (extOne A⁻¹.val), by rw [← kroneckerPower_mul, ext_mul, A.mul_inv, ext_one, kroneckerPower_one],
      by rw [← kroneckerPower_mul, ext_mul, A.inv_mul, ext_one, kroneckerPower_one]⟩
  let w : (Fin d → Option (Fin n)) → ℤ := fun u => ∑ t, (u t).elim 0 a
  have hBg : ∀ g ∈ G, Rg g * B.val.map (σC g) * diagonal (fun u => eC g ^ w u) = B.val := fun g hg => by
    have := congrArg (fun Y => kroneckerPower d (extOne Y)) (hA g hg.1.2)
    rw [← ext_mul, ← ext_mul, kroneckerPower_mul, kroneckerPower_mul, ← ext_map (σC g) A.val, ← kroneckerPower_map (σC g) d (extOne A.val),
      kroneckerPow_extOne_diagonal a _ (cyclotomicCharacter_padicComplex_ne_zero g)] at this
    exact this
  have hmul : ∀ g ∈ G, ∀ h ∈ G, leftAct (Rg g) g (Rg h) = Rg (g * h) := fun g hg h hh => by
    simp only [Rg]
    rw [lm_apply, kroneckerPower_map, ext_map, v2 g hg.2 h hh.1.1.2, ← kroneckerPower_mul, ext_mul, ← Matrix.map_mul,
      ← Units.val_mul, ← hρ.2.1 g hg.1.1.2 h hh.1.1.2]
  let L : Submodule ℂ_[p] (Matrix (Fin d → Option (Fin n)) (Fin d → Option (Fin n)) ℂ_[p]) :=
    Submodule.span ℂ_[p] (Set.range fun h : G => Rg h)
  have hW : ∀ g ∈ G, ∀ Y ∈ L, leftAct (Rg g) g Y ∈ L := by
    intro g hg Y hY
    induction hY using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨h, hh⟩, rfl⟩ := hx
      rw [hmul g hg h hh]
      exact Submodule.subset_span ⟨⟨g * h, G.mul_mem hg hh⟩, rfl⟩
    | zero => rw [map_zero]; exact L.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact L.add_mem hx hy
    | smul c x _ hx => rw [lm_smul]; exact L.smul_mem _ hx
  have r1 : ρ 1 = 1 := by
    have e1 := hρ.2.1 1 H.one_mem 1 H.one_mem
    rw [mul_one] at e1
    simpa using e1
  have one_mem : (1 : Matrix (Fin d → Option (Fin n)) (Fin d → Option (Fin n)) ℂ_[p]) ∈ L := by
    have : Rg 1 = 1 := by
      simp only [Rg, r1, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), ext_one, kroneckerPower_one]
    rw [← this]
    exact Submodule.subset_span ⟨⟨1, G.one_mem⟩, rfl⟩
  have hy : ∀ g ∈ G, ∀ lm' : (Fin d → Option (Fin n)) × (Fin d → Option (Fin n)),
      leftAct (Rg g) g (colMat B.val lm') = eC g ^ (-w lm'.1) • colMat B.val lm' := fun g hg lm' => by
    rw [leftAct_colMat (fun u => zpow_ne_zero _ (cyclotomicCharacter_padicComplex_ne_zero g)) (hBg g hg) lm', _root_.zpow_neg]
  have hc : ∑ lm' : (Fin d → Option (Fin n)) × (Fin d → Option (Fin n)),
      B⁻¹.val lm'.1 lm'.2 • colMat B.val lm' ∈ L := by
    have := sum_smul_colMat B (fun _ => 1)
    simp only [mul_one, Matrix.diagonal_one, B.mul_inv] at this
    rw [this]; exact one_mem
  have key := SemilinearQuotientAction.kl_proj (S := fun g => leftAct (Rg g) g) (G := G) (fun g _ c Y => lm_smul _ _ c Y) hW hy oG
    (fun lm' => B⁻¹.val lm'.1 lm'.2) hc (fun k => (p : ℂ_[p]) ^ (-k))
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  set μ := A.val * diagonal (fun l => (p : ℂ_[p]) ^ a l) * A⁻¹.val with hμ
  have hμL : kroneckerPower d (extOne μ) ∈ L := by
    simp only [neg_neg] at key
    rw [sum_smul_colMat B (fun u => (p : ℂ_[p]) ^ w u)] at key
    rw [hμ, ← ext_mul, ← ext_mul, kroneckerPower_mul, kroneckerPower_mul, kroneckerPow_extOne_diagonal a _ p0]
    exact key
  have van : ∀ Y ∈ L, ∑ u, ∑ v, Λ u v * Y u v = 0 := by
    intro Y hY
    induction hY using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨h, hh⟩, rfl⟩ := hx
      rw [← hΛ]
      have h1 := hns h ⟨hh.1.1.1, hh.1.1.2⟩
      rw [← sepPol_iff, not_not] at h1
      calc _ = cI δ (MvPolynomial.eval₂ (Int.castRingHom (Qp p)) (fun q => (ρ h).val q.1 q.2) (sepPol n)) := by
            rw [MvPolynomial.eval₂_comp_left, RingHom.ext_int ((cI δ).comp (Int.castRingHom (Qp p)))
              (Int.castRingHom ℂ_[p])]
            rfl
        _ = 0 := by rw [h1, map_zero]
    | zero => simp
    | add x y _ _ hx hy => simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
    | smul c x _ hx =>
      simp only [Matrix.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, hx, mul_zero]
  have hsep : μ.charpoly.Separable := by
    rw [hμ, Matrix.coe_units_inv, charpoly_units_conj, charpoly_diagonal]
    exact Polynomial.separable_prod_X_sub_C_iff.2
      ((natCast_zpow_injective (K := ℂ_[p]) (Fact.out : p.Prime).two_le).comp ha)
  exact (sepPol_iff μ).2 hsep ((hΛ μ).trans (van _ hμL))

end EichlerShimuraIwahori.LocalRegularElements

end
end
section

noncomputable section
namespace EichlerShimuraIwahori

theorem subrepHasEigenbasis_holds (p : ℕ) [Fact p.Prime] : RegularElementStatements.SubrepHasEigenbasis p :=
  fun _ _ _ _ _ _ _ _ hτ _ hB hM he => SubrepresentationEigenbasis.eigenbasis_of_injective_intertwiner hτ hB hM he

theorem regLoc (p : ℕ) [Fact p.Prime] : RegularElementStatements.RegLoc p :=
  fun _ _ _ _ _ hρ hB ha U hU => LocalRegularElements.exists_mem_open_charpoly_separable hρ hB ha U hU

end EichlerShimuraIwahori
end

end
