import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.ColumnOrder
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.GenericElementForTuples
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.PeriodSupport
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
open BlockCopiesTriangular TupleWedgeEquivariance TupleExponentialTriangular
namespace TuplePeriodStructure
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n₀ m : ℕ} {o : Fin (n₀ * m) ≃ Fin n₀ × Fin m}
  {lam : Sg E → Fin m → ℕ} {δ : Dat lam (inc (le_refl E))} {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))} {f : ℕ} [NeZero f]
  {ε : ZMod f → AinfWithCoefficients p (OE E)} {α : ZMod f → Fin m → OE E} {ν : ZMod f → Matrix (Fin m) (Fin m) (OE E)}
  {cs : Sg E → ∀ i : ℕ, i ≤ m → SemistableCompatibility.FinSubsetsOfCard m i}

def DiagonalActionComponent (o : Fin (n₀ * m) ≃ Fin n₀ × Fin m) (χ' : Fin n₀ → Γ p → (OE E)ˣ) (η : Γ p → (OE E)ˣ) {i : ℕ} (h : Γ p)
    (s : Sub (n₀ * m) i) : BmaxPlusWithCoefficients p (OE E) :=
  BreuilKisin.aB (p := p) (OE E) ((η h)⁻¹ : (OE E)ˣ) * ∏ l ∈ s.1, BreuilKisin.aB (p := p) (OE E) (χ' (o l).1 h)

theorem frobenius_t_pow_pow (i : ℕ) : BreuilKisin.fB (p := p) (OE E) ((tB p (OE E) ^ δ.c) ^ i) =
    (p : BmaxPlusWithCoefficients p (OE E)) ^ (δ.c * i) * (tB p (OE E) ^ δ.c) ^ i := by
  rw [map_pow, map_pow, show BreuilKisin.fB (p := p) (OE E) (tB p (OE E)) = (p : BmaxPlusWithCoefficients p (OE E)) * tB p (OE E) from
    (PadicHodge.max _ (PadicHodge.integers_isCoefficientRing E)).t_phi, mul_pow, mul_pow, pow_mul]

theorem galois_t_pow_pow (i : ℕ) (h : Γ p) : BreuilKisin.gB (p := p) (OE E) h ((tB p (OE E) ^ δ.c) ^ i) =
    PadicHodge.W.zB p (OE E) (chi h) ^ (δ.c * i) * (tB p (OE E) ^ δ.c) ^ i := by
  rw [map_pow, map_pow, show BreuilKisin.gB (p := p) (OE E) h (tB p (OE E)) = PadicHodge.W.zB p (OE E) (chi h) * tB p (OE E) from
    PadicHodge.W.σ_t h, mul_pow, mul_pow, pow_mul]

theorem t_pow_pow_mem_nonZeroDivisors (i : ℕ) : (tB p (OE E) ^ δ.c) ^ i ∈ nonZeroDivisors (BmaxPlusWithCoefficients p (OE E)) :=
  pow_mem (pow_mem t_mem_nonZeroDivisors₂ _) _

theorem z_phi (hG : SemistableCompatibility.GenericSemistableDatum lam δ N f ε α ν cs) (i : ℕ) (g : ℕ) (x : Sub (n₀ * m) i → BmaxPlusWithCoefficients p (OE E))
    (hx : ∀ s, BreuilKisin.fB (p := p) (OE E) (x s) = (p : BmaxPlusWithCoefficients p (OE E)) ^ g * x s) (s : Sub (n₀ * m) i) :
    (∏ l ∈ s.1, UnipotentCompoundMatrix.dA ε α (o l).2) * BreuilKisin.fB (p := p) (OE E) ((cmp i (bT o δ.Q) *ᵥ x) s) =
      (p : BmaxPlusWithCoefficients p (OE E)) ^ (g + δ.c * i) * (cmp i (bT o δ.Q) *ᵥ x) s :=
  VectorEquivarianceCancel.frob_z _ _ _ (t_pow_pow_mem_nonZeroDivisors i) (compound_Q_mul_compound_P i) (compound_P_mul_compound_Q i) _ (compound_map_frobenius hG i) _ (frobenius_t_pow_pow i) g x hx s

theorem z_str (hO : SemistableCompatibility.OrdMono o) (hG : SemistableCompatibility.GenericSemistableDatum lam δ N f ε α ν cs) {H : Subgroup (Γ p)}
    {ρ₀ : Γ p → GL (Fin m) (OE E)} (hN : SemistableCompatibility.GalN δ N H ρ₀) (χ' : Fin n₀ → Γ p → (OE E)ˣ)
    (ρ : Γ p → GL (Fin (n₀ * m)) (OE E))
    (hρ : ∀ h ∈ H, (ρ h).val = Matrix.diagonal (fun l => (χ' (o l).1 h : OE E)) * bT o (ρ₀ h).val)
    (i : ℕ) (hi : i ≤ n₀ * m) (η : Γ p → (OE E)ˣ) (g : ℕ) (x : Sub (n₀ * m) i → BmaxPlusWithCoefficients p (OE E))
    (hx : ∀ h ∈ H, (twistedExteriorPower₂ i (fun h => (ρ h).val) η h).map (BreuilKisin.aB (p := p) (OE E)) *ᵥ
      (fun s => BreuilKisin.gB (p := p) (OE E) h (x s)) = (PadicHodge.W.zB p (OE E) (chi h) ^ g) • x)
    (hvan : ∀ s, s ≠ SemistableCompatibility.initialSegmentSubset (n₀ * m) i hi → (∀ h ∈ H, DiagonalActionComponent o χ' η h s *
      BreuilKisin.gB (p := p) (OE E) h ((cmp i (bT o δ.Q) *ᵥ x) s) =
        PadicHodge.W.zB p (OE E) (chi h) ^ (g + δ.c * i) * (cmp i (bT o δ.Q) *ᵥ x) s) → (cmp i (bT o δ.Q) *ᵥ x) s = 0) :
    (∀ s, s ≠ SemistableCompatibility.initialSegmentSubset (n₀ * m) i hi → (cmp i (bT o δ.Q) *ᵥ x) s = 0) ∧
    ∀ h ∈ H, DiagonalActionComponent o χ' η h (SemistableCompatibility.initialSegmentSubset (n₀ * m) i hi) *
      BreuilKisin.gB (p := p) (OE E) h ((cmp i (bT o δ.Q) *ᵥ x) (SemistableCompatibility.initialSegmentSubset (n₀ * m) i hi)) =
        PadicHodge.W.zB p (OE E) (chi h) ^ (g + δ.c * i) * (cmp i (bT o δ.Q) *ᵥ x) (SemistableCompatibility.initialSegmentSubset (n₀ * m) i hi) := by
  refine TriangularInduction.tri_ind (H : Set (Γ p)) (fun h => BreuilKisin.gB (p := p) (OE E) h)
    (fun h => BreuilKisin.aB (p := p) (OE E) ((η h)⁻¹ : (OE E)ˣ) •
      (Matrix.diagonal (fun s : Sub (n₀ * m) i => ∏ l ∈ s.1, BreuilKisin.aB (p := p) (OE E) (χ' (o l).1 h)) *
        cmp i (bT o (SemistableCompatibility.rexp N h))))
    (fun h => cmp i (bT o (SemistableCompatibility.rexp N h))) (fun h s => DiagonalActionComponent o χ' η h s) (fun h => PadicHodge.W.zB p (OE E) (chi h) ^ (g + δ.c * i))
    TriangularCompoundMatrix.idx (SemistableCompatibility.initialSegmentSubset (n₀ * m) i hi) _ (idx_initialSegmentSubset_le hi) ?_ ?_ ?_ ?_ hvan
  · intro h _ s v
    simp only [Matrix.smul_apply, Matrix.diagonal_mul, smul_eq_mul, DiagonalActionComponent]
    ring
  · intro h _ s; exact compound_exp_diag_eq_one hO hG hN h i s
  · intro h _ s v hne hvs; exact idx_lt_of_compound_exp_ne_zero hO hG h i s v hne hvs
  · intro h hh
    exact VectorEquivarianceCancel.gal_z _ _ _ (t_pow_pow_mem_nonZeroDivisors i) (compound_Q_mul_compound_P i) (compound_P_mul_compound_Q i) h _ _ (wedge_galois_equivariant hN χ' ρ hρ i η h hh) _ (galois_t_pow_pow i h) g x
      (hx h hh)

end
end TuplePeriodStructure
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
namespace PeriodDataCongruence
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem one_ext {R : Type} (A B : Matrix (Fin 1) (Fin 1) R) (h : A 0 0 = B 0 0) : A = B := by
  ext i j; fin_cases i; fin_cases j; exact h

theorem matrix_fin_one_mul_apply₃ {R : Type} [CommRing R] (A B : Matrix (Fin 1) (Fin 1) R) : (A * B) 0 0 = A 0 0 * B 0 0 := by
  simp [Matrix.mul_apply]

theorem ch1_val (ψ : Γ p → (Qp p)ˣ) (g : Γ p) : (SemistableCompatibility.ch1 ψ g).val 0 0 = (ψ g : Qp p) := by
  simp [dgL]

theorem dbs_rank_one_iff_exists_period (ρ : LRep p 1) (δ : Γ p) (w : ℤ) : PhiModuleTheory.T.DBs ρ δ ![w] ↔ ∃ (U : Subgroup (Γ p)) (m : (BdRPlus p)ˣ),
    IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, G.fD p (δ⁻¹ ((ρ g).val 0 0)) * σDp g (m : BdRPlus p) *
      G.fD p ((epsL g ^ w : (Qp p)ˣ) : Qp p) = m := by
  constructor
  · rintro ⟨U, M, hU, hM⟩
    refine ⟨U, ⟨M.val 0 0, M⁻¹.val 0 0, ?_, ?_⟩, hU, fun g hg => ?_⟩
    · have := congrFun (congrFun M.mul_inv 0) 0; rwa [matrix_fin_one_mul_apply₃] at this
    · have := congrFun (congrFun M.inv_mul 0) 0; rwa [matrix_fin_one_mul_apply₃] at this
    · have := congrFun (congrFun (hM g hg) 0) 0
      simpa [Matrix.mul_apply, Matrix.diagonal_apply] using this
  · rintro ⟨U, m, hU, hm⟩
    refine ⟨U, ⟨Matrix.scalar _ (m : BdRPlus p), Matrix.scalar _ ((m⁻¹ : (BdRPlus p)ˣ) : BdRPlus p), ?_, ?_⟩, hU,
      fun g hg => one_ext _ _ ?_⟩
    · apply one_ext; simp
    · apply one_ext; simp
    · have := hm g hg
      simpa [Matrix.mul_apply, Matrix.diagonal_apply] using this

theorem deRhamBasis_character_mul (ψ ψ' : Γ p → (Qp p)ˣ) (δ : Γ p) (w w' : ℤ) (h : PhiModuleTheory.T.DBs (SemistableCompatibility.ch1 ψ) δ ![w])
    (h' : PhiModuleTheory.T.DBs (SemistableCompatibility.ch1 ψ') δ ![w']) : PhiModuleTheory.T.DBs (SemistableCompatibility.ch1 (ψ * ψ')) δ ![w + w'] := by
  rw [dbs_rank_one_iff_exists_period] at h h' ⊢
  obtain ⟨U, m, hU, hm⟩ := h
  obtain ⟨U', m', hU', hm'⟩ := h'
  refine ⟨U ⊓ U', m * m', hU.inter hU', fun g hg => ?_⟩
  have e1 := hm g hg.1
  have e2 := hm' g hg.2
  rw [ch1_val] at e1 e2 ⊢
  simp only [Pi.mul_apply, Units.val_mul, map_mul, zpow_add] at e1 e2 ⊢
  conv_rhs => rw [← e1, ← e2]
  ring

theorem deRhamBasis_character_inv (ψ : Γ p → (Qp p)ˣ) (δ : Γ p) (w : ℤ) (h : PhiModuleTheory.T.DBs (SemistableCompatibility.ch1 ψ) δ ![w]) :
    PhiModuleTheory.T.DBs (SemistableCompatibility.ch1 ψ⁻¹) δ ![-w] := by
  rw [dbs_rank_one_iff_exists_period] at h ⊢
  obtain ⟨U, m, hU, hm⟩ := h
  refine ⟨U, m⁻¹, hU, fun g hg => ?_⟩
  have e1 := hm g hg
  rw [ch1_val] at e1 ⊢
  have ha : G.fD p (δ⁻¹ ((ψ⁻¹ g : (Qp p)ˣ) : Qp p)) * G.fD p (δ⁻¹ ((ψ g : (Qp p)ˣ) : Qp p)) = 1 := by
    rw [← map_mul, ← map_mul, Pi.inv_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, map_one]
  have he : G.fD p ((epsL g ^ (-w) : (Qp p)ˣ) : Qp p) * G.fD p ((epsL g ^ w : (Qp p)ˣ) : Qp p) = 1 := by
    rw [← map_mul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, map_one]
  have hs : σDp g ((m⁻¹ : (BdRPlus p)ˣ) : BdRPlus p) * σDp g (m : BdRPlus p) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  have hm1 : ((m⁻¹ : (BdRPlus p)ˣ) : BdRPlus p) * (m : BdRPlus p) = 1 := Units.inv_mul m
  apply (Units.mul_left_inj m).1
  rw [hm1]
  conv_lhs => rw [← e1]
  linear_combination (σDp g ((m⁻¹ : (BdRPlus p)ˣ) : BdRPlus p) * σDp g (m : BdRPlus p)) *
    (G.fD p ((epsL g ^ (-w) : (Qp p)ˣ) : Qp p) * G.fD p ((epsL g ^ w : (Qp p)ˣ) : Qp p)) * ha +
    (σDp g ((m⁻¹ : (BdRPlus p)ˣ) : BdRPlus p) * σDp g (m : BdRPlus p)) * he + hs

theorem crys_mul (H : Subgroup (Γ p)) (ψ ψ' : Γ p → (Qp p)ˣ) (h : Crys H (SemistableCompatibility.ch1 ψ)) (h' : Crys H (SemistableCompatibility.ch1 ψ')) :
    Crys H (SemistableCompatibility.ch1 (ψ * ψ')) :=
  ((PadicHodge.local_admissibility_laws p).tens 1 1 H (SemistableCompatibility.ch1 ψ) (SemistableCompatibility.ch1 ψ') (SemistableCompatibility.ch1 (ψ * ψ')) (fun g _ => one_ext _ _ (by
    simp only [ch1_val, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Pi.mul_apply,
      Units.val_mul]
    rw [show finProdFinEquiv.symm (0 : Fin (1 * 1)) = ((0 : Fin 1), (0 : Fin 1)) from Subsingleton.elim _ _]
    simp only [ch1_val]))).1 h h'

theorem crys_inv (H : Subgroup (Γ p)) (ψ : Γ p → (Qp p)ˣ) (h : Crys H (SemistableCompatibility.ch1 ψ)) : Crys H (SemistableCompatibility.ch1 ψ⁻¹) :=
  ((PadicHodge.local_admissibility_laws p).dual 1 H (SemistableCompatibility.ch1 ψ) (SemistableCompatibility.ch1 ψ⁻¹) (fun g _ => one_ext _ _ (by simp [SemistableCompatibility.ch1, dgL]))).1 h

theorem frobeniusMatrix_character_mul (hF : EichlerShimuraIwahori.Laws p) (H : Subgroup (Γ p)) (f : ℕ) (ψ ψ' : Γ p → (Qp p)ˣ) (c c' : Qp p)
    (h : EichlerShimuraIwahori.HasFrobeniusMatrix H (SemistableCompatibility.ch1 ψ) f (Matrix.scalar (Fin 1) c)) (h' : EichlerShimuraIwahori.HasFrobeniusMatrix H (SemistableCompatibility.ch1 ψ') f (Matrix.scalar (Fin 1) c')) :
    EichlerShimuraIwahori.HasFrobeniusMatrix H (SemistableCompatibility.ch1 (ψ * ψ')) f (Matrix.scalar (Fin 1) (c * c')) := by
  have := hF.tw 1 H (SemistableCompatibility.ch1 ψ') (SemistableCompatibility.ch1 (ψ * ψ')) (SemistableCompatibility.ch1 ψ) f _ c (fun g _ => one_ext _ _ (by
    simp only [ch1_val, Matrix.smul_apply, smul_eq_mul, Pi.mul_apply, Units.val_mul])) h' h
  rwa [show c • Matrix.scalar (Fin 1) c' = Matrix.scalar (Fin 1) (c * c') by
    apply one_ext; simp] at this

theorem frobeniusMatrix_character_one (H : Subgroup (Γ p)) (f : ℕ) : EichlerShimuraIwahori.HasFrobeniusMatrix H (SemistableCompatibility.ch1 (1 : Γ p → (Qp p)ˣ)) f (Matrix.scalar (Fin 1) 1) := by
  refine ⟨1, fun g _ => ?_, ?_⟩
  · have h1 : (SemistableCompatibility.ch1 (1 : Γ p → (Qp p)ˣ) g).val = 1 := one_ext _ _ (by simp [ch1_val])
    simp only [act, Units.val_one, h1]
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
  · simp only [Units.val_one, map_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
    exact Matrix.map_one _ (Function.iterate_fixed (map_zero _) _) (Function.iterate_fixed (map_one _) _)

theorem frobeniusMatrix_character_inv (hF : EichlerShimuraIwahori.Laws p) (H : Subgroup (Γ p)) (f : ℕ) (hH : IsOpen (H : Set (Γ p))) (hf : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f)
    (ψ : Γ p → (Qp p)ˣ) (c : Qp p) (hc : Crys H (SemistableCompatibility.ch1 ψ)) (h : EichlerShimuraIwahori.HasFrobeniusMatrix H (SemistableCompatibility.ch1 ψ) f (Matrix.scalar (Fin 1) c)) :
    EichlerShimuraIwahori.HasFrobeniusMatrix H (SemistableCompatibility.ch1 ψ⁻¹) f (Matrix.scalar (Fin 1) c⁻¹) := by
  obtain ⟨A, hA⟩ := hF.ex 1 H (SemistableCompatibility.ch1 ψ⁻¹) f hf (crys_inv H ψ hc)
  have hA' : A = Matrix.scalar (Fin 1) (A 0 0) := one_ext _ _ (by simp)
  have h1 := hF.tw 1 H (SemistableCompatibility.ch1 ψ⁻¹) (SemistableCompatibility.ch1 1) (SemistableCompatibility.ch1 ψ) f A c (fun g _ => one_ext _ _ (by
    simp only [ch1_val, Matrix.smul_apply, smul_eq_mul, Pi.inv_apply, Pi.one_apply, Units.val_one]
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one])) hA h
  obtain ⟨X, hX⟩ := hF.uniq 1 H (SemistableCompatibility.ch1 1) f _ _ hH hf h1 (frobeniusMatrix_character_one H f)
  have e := congrFun (congrFun hX 0) 0
  rw [matrix_fin_one_mul_apply₃, matrix_fin_one_mul_apply₃] at e
  have hX0 : X.val 0 0 ≠ 0 := by
    intro h0
    have := congrFun (congrFun X.mul_inv 0) 0
    rw [matrix_fin_one_mul_apply₃, h0, zero_mul] at this
    simp at this
  simp only [Matrix.scalar_apply, Matrix.diagonal_apply_eq, one_mul, Matrix.smul_apply, smul_eq_mul] at e
  have hcA : c * A 0 0 = 1 := by
    have := mul_left_cancel₀ hX0 (e.symm.trans (mul_one _).symm)
    exact this
  rw [hA', show A 0 0 = c⁻¹ from eq_inv_of_mul_eq_one_right hcA] at hA
  exact hA

theorem crys_congr (H : Subgroup (Γ p)) (hH : IsOpen (H : Set (Γ p))) {n : ℕ} (ρ ρ' : LRep p n)
    (e : ∀ g ∈ H, ρ' g = ρ g) (h : Crys H ρ) : Crys H ρ' :=
  ((PadicHodge.local_admissibility_laws p).res n H H ρ ρ' 1 1 hH (fun g hg => by simpa using hg) (fun g hg => by simp [e g hg])).1 h

theorem frobeniusMatrix_of_eqOn (H : Subgroup (Γ p)) {n : ℕ} (ρ ρ' : LRep p n) (f : ℕ) (A : Matrix (Fin n) (Fin n) (Qp p))
    (e : ∀ g ∈ H, ρ' g = ρ g) (h : EichlerShimuraIwahori.HasFrobeniusMatrix H ρ f A) : EichlerShimuraIwahori.HasFrobeniusMatrix H ρ' f A := by
  obtain ⟨W, hW, hφ⟩ := h
  exact ⟨W, fun g hg => by simp only [act, e g hg]; exact hW g hg, hφ⟩

theorem deRhamBasis_of_eqOn_open (H : Subgroup (Γ p)) (hH : IsOpen (H : Set (Γ p))) {n : ℕ} (ρ ρ' : LRep p n) (δ : Γ p)
    (w : Fin n → ℤ) (e : ∀ g ∈ H, ρ' g = ρ g) (h : PhiModuleTheory.T.DBs ρ δ w) : PhiModuleTheory.T.DBs ρ' δ w := by
  obtain ⟨U, M, hU, hM⟩ := h
  exact ⟨U ⊓ H, M, hU.inter hH, fun g hg => by rw [e g hg.2]; exact hM g hg.1⟩

end
end PeriodDataCongruence
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
open PeriodDataCongruence
namespace CharacterProductWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem crys_res {H H₀ : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) (hle : H ≤ H₀) {n : ℕ} (ρ : LRep p n)
    (h : Crys H₀ ρ) : Crys H ρ :=
  ((PadicHodge.local_admissibility_laws p).res n H₀ H ρ ρ 1 1 hH (fun g hg => by simpa using hle hg) (fun g _ => by simp)).1 h

theorem ch1_one_eq (g : Γ p) : SemistableCompatibility.ch1 (1 : Γ p → (Qp p)ˣ) g = (1 : LRep p 1) g := by
  apply Units.ext; apply one_ext; simp [ch1_val]

theorem deRham_weight_trivial_char (δ : Γ p) : PhiModuleTheory.T.DBs (SemistableCompatibility.ch1 (1 : Γ p → (Qp p)ˣ)) δ ![0] := by
  rw [dbs_rank_one_iff_exists_period]
  refine ⟨⊤, 1, isOpen_univ, fun g _ => ?_⟩
  simp [ch1_val]

variable {ι : Type} (χ : ι → Γ p → (Qp p)ˣ)

theorem crys_prod (H : Subgroup (Γ p)) (hH : IsOpen (H : Set (Γ p))) (hχ : ∀ a, Crys H (SemistableCompatibility.ch1 (χ a))) (S : Finset ι) :
    Crys H (SemistableCompatibility.ch1 (∏ a ∈ S, χ a)) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact crys_congr H hH _ _ (fun g _ => ch1_one_eq g) ((PadicHodge.local_admissibility_laws p).triv 1 H hH).1
  | insert x S hx ih => rw [Finset.prod_insert hx]; exact crys_mul H _ _ (hχ x) ih

theorem dbs_prod_characters (δ : Γ p) (w : ι → ℤ) (hχ : ∀ a, PhiModuleTheory.T.DBs (SemistableCompatibility.ch1 (χ a)) δ ![w a]) (S : Finset ι) :
    PhiModuleTheory.T.DBs (SemistableCompatibility.ch1 (∏ a ∈ S, χ a)) δ ![∑ a ∈ S, w a] := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact deRham_weight_trivial_char δ
  | insert x S hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx]; exact deRhamBasis_character_mul _ _ δ _ _ (hχ x) ih

theorem frobeniusMatrix_character_prod (hF : EichlerShimuraIwahori.Laws p) (H : Subgroup (Γ p)) (f : ℕ) (c : ι → Qp p)
    (hχ : ∀ a, EichlerShimuraIwahori.HasFrobeniusMatrix H (SemistableCompatibility.ch1 (χ a)) f (Matrix.scalar (Fin 1) (c a))) (S : Finset ι) :
    EichlerShimuraIwahori.HasFrobeniusMatrix H (SemistableCompatibility.ch1 (∏ a ∈ S, χ a)) f (Matrix.scalar (Fin 1) (∏ a ∈ S, c a)) := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact frobeniusMatrix_character_one H f
  | insert x S hx ih => rw [Finset.prod_insert hx, Finset.prod_insert hx]; exact frobeniusMatrix_character_mul hF H f _ _ _ _ (hχ x) ih

end
end CharacterProductWeights
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
open PeriodDataCongruence CharacterProductWeights
namespace SubsetDiagonalCharacter
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n₀ m : ℕ} {o : Fin (n₀ * m) ≃ Fin n₀ × Fin m}
  {lam : Sg E → Fin m → ℕ} {δ : Dat lam (inc (le_refl E))} {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))} {f : ℕ} [NeZero f]
  {ε : ZMod f → AinfWithCoefficients p (OE E)} {α : ZMod f → Fin m → OE E} {ν : ZMod f → Matrix (Fin m) (Fin m) (OE E)}
  {cs : Sg E → ∀ i : ℕ, i ≤ m → SemistableCompatibility.FinSubsetsOfCard m i}

theorem prod_dA_eq_sum (hG : SemistableCompatibility.GenericSemistableDatum lam δ N f ε α ν cs) (S : Finset (Fin (n₀ * m))) :
    ∏ l ∈ S, UnipotentCompoundMatrix.dA ε α (o l).2 = ∑ j, rB p _ (ε j) * BreuilKisin.aB (p := p) (OE E) (∏ l ∈ S, α j (o l).2) := by
  obtain ⟨ho, hi, hs⟩ := UnipotentCompoundMatrix.eps_o hG
  unfold UnipotentCompoundMatrix.dA
  rw [UnipotentCompoundMatrix.prod_idem (fun j => rB p _ (ε j)) (fun j l => BreuilKisin.aB (p := p) (OE E) (α j (o l).2)) ho hi hs S]
  simp only [map_prod]

def DgS (o : Fin (n₀ * m) ≃ Fin n₀ × Fin m) (χ' : Fin n₀ → Γ p → (OE E)ˣ) (η' : Γ p → (OE E)ˣ) (S : Finset (Fin (n₀ * m)))
    (h : Γ p) : BmaxPlusWithCoefficients p (OE E) :=
  BreuilKisin.aB (p := p) (OE E) ((η' h)⁻¹ : (OE E)ˣ) * ∏ l ∈ S, BreuilKisin.aB (p := p) (OE E) (χ' (o l).1 h)

def psS (o : Fin (n₀ * m) ≃ Fin n₀ × Fin m) (χ' : Fin n₀ → Γ p → (OE E)ˣ) (η' : Γ p → (OE E)ˣ) (S : Finset (Fin (n₀ * m)))
    (h : Γ p) : (OE E)ˣ := (∏ l ∈ S, χ' (o l).1 h) * (η' h)⁻¹

omit [FiniteDimensional ℚ_[p] E] in
theorem DgS_eq (χ' : Fin n₀ → Γ p → (OE E)ˣ) (η' : Γ p → (OE E)ˣ) (S : Finset (Fin (n₀ * m))) (h : Γ p) :
    DgS o χ' η' S h = BreuilKisin.aB (p := p) (OE E) (psS o χ' η' S h : OE E) := by
  simp only [DgS, psS, Units.val_mul, Units.coe_prod, map_mul, map_prod]
  ring

theorem qpBarCharacter_prod_mul_inv {H : Subgroup (Γ p)} (χ : Fin n₀ → Γ p → (Qp p)ˣ) (χ' : Fin n₀ → Γ p → (OE E)ˣ)
    (hχ' : ∀ a, ∀ h ∈ H, ((χ' a h : OE E) : Qp p) = χ a h) (η : Γ p → (Qp p)ˣ) (η' : Γ p → (OE E)ˣ)
    (hη' : ∀ h ∈ H, ((η' h : OE E) : Qp p) = η h) (S : Finset (Fin (n₀ * m))) (h : Γ p) (hh : h ∈ H) :
    chL (psS o χ' η' S) h = SemistableCompatibility.ch1 ((∏ l ∈ S, χ (o l).1) * η⁻¹) h := by
  apply Units.ext; apply one_ext
  rw [ch1_val]
  simp only [chL, dgL, Matrix.diagonal_apply_eq, Units.coe_map, psS, Units.val_mul,
    Units.coe_prod, Pi.mul_apply, Pi.inv_apply, Finset.prod_apply]
  change (((∏ i ∈ S, (χ' (o i).1 h : OE E)) * (((η' h)⁻¹ : (OE E)ˣ) : OE E) : OE E) : Qp p) = _
  rw [Subalgebra.coe_mul, show ((∏ i ∈ S, (χ' (o i).1 h : OE E) : OE E) : Qp p) =
    ∏ i ∈ S, ((χ' (o i).1 h : OE E) : Qp p) from map_prod (OE E).val _ _, SemistableCompatibility.CompoundMatrixValues.val_inv, hη' h hh]
  congr 1
  · exact Finset.prod_congr rfl fun l _ => hχ' _ h hh
  · simp

end
end SubsetDiagonalCharacter
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
open PeriodDataCongruence CharacterProductWeights SubsetDiagonalCharacter
namespace SubsetCharacterVanishing
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n₀ m : ℕ} {o : Fin (n₀ * m) ≃ Fin n₀ × Fin m}

theorem frobeniusMatrix_and_deRhamBasis_prod_mul_inv (hF : EichlerShimuraIwahori.Laws p) {H H₀ : Subgroup (Γ p)} (hle : H ≤ H₀) (hH : IsOpen (H : Set (Γ p))) (f : ℕ)
    (hRD : RDx H f) (χ : Fin n₀ → Γ p → (Qp p)ˣ) (bb : Fin n₀ → Qp p) (aw : Fin n₀ → Γ p → ℤ)
    (hχ : ∀ a, SemistableCompatibility.IsIntegralCrystallineCharacter H₀ (χ a) (bb a) (aw a)) (χ' : Fin n₀ → Γ p → (OE E)ˣ)
    (hχ' : ∀ a, ∀ h ∈ H, ((χ' a h : OE E) : Qp p) = χ a h) (η : Γ p → (Qp p)ˣ) (B : Qp p) (ew : Γ p → ℤ)
    (hη : SemistableCompatibility.IsIntegralCrystallineCharacter H₀ η B ew) (η' : Γ p → (OE E)ˣ) (hη' : ∀ h ∈ H, ((η' h : OE E) : Qp p) = η h)
    (S : Finset (Fin (n₀ * m))) :
    Crys H (chL (psS o χ' η' S)) ∧
    EichlerShimuraIwahori.HasFrobeniusMatrix H (chL (psS o χ' η' S)) f (Matrix.scalar (Fin 1) ((∏ l ∈ S, bb (o l).1) ^ f * (B ^ f)⁻¹)) ∧
    ∀ δ, PhiModuleTheory.T.DBs (chL (psS o χ' η' S)) δ ![∑ l ∈ S, aw (o l).1 δ - ew δ] := by
  have e := qpBarCharacter_prod_mul_inv (o := o) χ χ' hχ' η η' hη' S
  refine ⟨crys_congr H hH _ _ e (crys_mul H _ _ (crys_prod (fun l => χ (o l).1) H hH
      (fun l => crys_res hH hle _ (hχ _).1) S) (crys_inv H η (crys_res hH hle _ hη.1))), ?_, fun δ => ?_⟩
  · refine frobeniusMatrix_of_eqOn H _ _ f _ e ?_
    have := frobeniusMatrix_character_mul hF H f _ _ _ _ (frobeniusMatrix_character_prod (fun l => χ (o l).1) hF H f (fun l => bb (o l).1 ^ f)
      (fun l => (hχ _).2.2.2.2 H hle hH f hRD) S)
      (frobeniusMatrix_character_inv hF H f hH hRD.1 η (B ^ f) (crys_res hH hle _ hη.1) (hη.2.2.2.2 H hle hH f hRD))
    rwa [Finset.prod_pow] at this
  · refine deRhamBasis_of_eqOn_open H hH _ _ δ _ e ?_
    have := deRhamBasis_character_mul _ _ δ _ _ (dbs_prod_characters (fun l => χ (o l).1) δ (fun l => aw (o l).1 δ)
      (fun l => (hχ _).2.2.2.1 δ) S) (deRhamBasis_character_inv η δ (ew δ) (hη.2.2.2.1 δ))
    rwa [← sub_eq_add_neg] at this

variable {lam : Sg E → Fin m → ℕ} {δ : Dat lam (inc (le_refl E))} {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))} {f : ℕ}
  [NeZero f] {ε : ZMod f → AinfWithCoefficients p (OE E)} {α : ZMod f → Fin m → OE E} {ν : ZMod f → Matrix (Fin m) (Fin m) (OE E)}
  {cs : Sg E → ∀ i : ℕ, i ≤ m → SemistableCompatibility.FinSubsetsOfCard m i}

theorem van (hP : PerChrE p) (hF : EichlerShimuraIwahori.Laws p) {H H₀ : Subgroup (Γ p)} (hle : H ≤ H₀) (hB : Big H E)
    (hH : IsOpen (H : Set (Γ p))) (hRD : RDx H f) (hG : SemistableCompatibility.GenericSemistableDatum lam δ N f ε α ν cs)
    (hε : ∀ h ∈ H, ∀ j, (mσ _ h).R (ε j) = ε j) (χ : Fin n₀ → Γ p → (Qp p)ˣ) (bb : Fin n₀ → Qp p)
    (aw : Fin n₀ → Γ p → ℤ) (hχ : ∀ a, SemistableCompatibility.IsIntegralCrystallineCharacter H₀ (χ a) (bb a) (aw a)) (χ' : Fin n₀ → Γ p → (OE E)ˣ)
    (hχ' : ∀ a, ∀ h ∈ H, ((χ' a h : OE E) : Qp p) = χ a h) (η : Γ p → (Qp p)ˣ) (B : Qp p) (ew : Γ p → ℤ)
    (hη : SemistableCompatibility.IsIntegralCrystallineCharacter H₀ η B ew) (η' : Γ p → (OE E)ˣ) (hη' : ∀ h ∈ H, ((η' h : OE E) : Qp p) = η h)
    (S : Finset (Fin (n₀ * m))) (G : ℕ) (z : BmaxPlusWithCoefficients p (OE E))
    (hne : (∏ l ∈ S, bb (o l).1) ^ f * ((∏ j, ∏ l ∈ S, α j (o l).2 : OE E) : Qp p) ≠ B ^ f)
    (hinv : ∀ h ∈ H, SubsetDiagonalCharacter.DgS o χ' η' S h * BreuilKisin.gB (p := p) (OE E) h z = PadicHodge.W.zB p (OE E) (chi h) ^ G * z)
    (hphi : (∏ l ∈ S, UnipotentCompoundMatrix.dA ε α (o l).2) * BreuilKisin.fB (p := p) (OE E) z = (p : BmaxPlusWithCoefficients p (OE E)) ^ G * z) : z = 0 := by
  have hB0 : B ≠ 0 := hη.2.2.1
  obtain ⟨hc, hfm, hd⟩ := frobeniusMatrix_and_deRhamBasis_prod_mul_inv hF hle hH f hRD χ bb aw hχ χ' hχ' η B ew hη η' hη' S
  have hPS := hP E H f G ε (fun j => ∏ l ∈ S, α j (o l).2) (psS o χ' η' S) _ _ hB hH hRD hG.eps hε
    (fun j => Finset.prod_ne_zero_iff.2 fun l _ => FrobeniusEigenvalueNonzero.alpha_ne hG j _) hc hfm hd
  refine hPS.1 ?_ z (fun h hh => by rw [← DgS_eq]; exact hinv h hh) (by rw [← prod_dA_eq_sum hG]; exact hphi)
  intro h1
  apply hne
  have e2 : ((∏ j, ∏ l ∈ S, α j (o l).2 : OE E) : Qp p) = ∏ j, (((∏ l ∈ S, α j (o l).2 : OE E)) : Qp p) :=
    map_prod (OE E).val _ _
  rw [e2]
  have hBf : B ^ f ≠ 0 := pow_ne_zero _ hB0
  calc (∏ l ∈ S, bb (o l).1) ^ f * ∏ j, (((∏ l ∈ S, α j (o l).2 : OE E)) : Qp p)
      = ((∏ l ∈ S, bb (o l).1) ^ f * (B ^ f)⁻¹ * ∏ j, (((∏ l ∈ S, α j (o l).2 : OE E)) : Qp p)) * B ^ f := by
        field_simp
    _ = B ^ f := by rw [h1, one_mul]

end
end SubsetCharacterVanishing
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
open BlockCopiesTriangular TupleWedgeEquivariance TuplePeriodStructure SubsetDiagonalCharacter SubsetCharacterVanishing
namespace InitialSubsetPeriod
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n₀ m : ℕ} {γ : Fin m → Qp p} {o : Fin (n₀ * m) ≃ Fin n₀ × Fin m}
  {lam : Sg E → Fin m → ℕ} {δ : Dat lam (inc (le_refl E))} {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))} {f : ℕ}
  [NeZero f] {ε : ZMod f → AinfWithCoefficients p (OE E)} {α : ZMod f → Fin m → OE E} {ν : ZMod f → Matrix (Fin m) (Fin m) (OE E)}
  {cs : Sg E → ∀ i : ℕ, i ≤ m → SemistableCompatibility.FinSubsetsOfCard m i}

theorem initialSegmentSubset_val_eq (n i : ℕ) (hi : i ≤ n) : (SemistableCompatibility.initialSegmentSubset n i hi).1 = InitialBlockSegments.initialSegment₂ n i := by
  ext a; rw [UnipotentCompoundMatrix.mem_initialSegmentSubset, InitialBlockSegments.mem_initialSegment_iff]

theorem prod_ite_lt_eq_prod_initialSegment₂ {n : ℕ} (F : Fin n → Qp p) (i : ℕ) :
    (∏ l : Fin n, if l.val < i then F l else 1) = ∏ l ∈ InitialBlockSegments.initialSegment₂ n i, F l := by
  rw [InitialBlockSegments.initialSegment₂, Finset.prod_filter]

omit [FiniteDimensional ℚ_[p] E] in
theorem ne_of_ne (hO : SemistableCompatibility.OrdMono o) (hα : ∀ l, ((∏ j, α j l : OE E) : Qp p) = γ l ^ f)
    (bb : Fin n₀ → Qp p) (β : ℕ → Qp p) (blk lev : Fin m → ℕ) (hb : ∀ a, bb a ≠ 0) (hβ : ∀ j, β (blk j) ≠ 0)
    (hGB : SemistableCompatibility.IsGenericFrobeniusValues bb β) (hγ : ∀ j, γ j = β (blk j) * (p : Qp p) ^ lev j) (hm : Monotone blk)
    (hlev : ∀ j j', blk j = blk j' → j < j' → lev j < lev j') (hf : 0 < f) (i : ℕ) (hi : i ≤ n₀ * m)
    (s : Sub (n₀ * m) i) (hs : s ≠ SemistableCompatibility.initialSegmentSubset (n₀ * m) i hi) :
    (∏ l ∈ s.1, bb (o l).1) ^ f * ((∏ j, ∏ l ∈ s.1, α j (o l).2 : OE E) : Qp p) ≠
      (∏ l : Fin (n₀ * m), if l.val < i then bb (o l).1 * γ (o l).2 else 1) ^ f := by
  intro h
  apply hs
  apply Subtype.ext
  rw [initialSegmentSubset_val_eq]
  refine InitialSegmentUniqueness.simple hO bb (fun _ j => γ j) β blk lev hb hβ hGB (fun _ j => hγ j) hm hlev f hf i s.1 ?_
  rw [prod_ite_lt_eq_prod_initialSegment₂] at h
  unfold BlockCountDetermination.pr
  rw [← h]
  have e : ((∏ j, ∏ l ∈ s.1, α j (o l).2 : OE E) : Qp p) = ∏ l ∈ s.1, γ (o l).2 ^ f := by
    rw [Finset.prod_comm, show ((∏ y ∈ s.1, ∏ x, α x (o y).2 : OE E) : Qp p) = ∏ y ∈ s.1, ((∏ x, α x (o y).2 : OE E) : Qp p)
      from map_prod (OE E).val _ _]
    exact Finset.prod_congr rfl fun l _ => hα _
  show (∏ l ∈ s.1, bb (o l).1 * γ (o l).2) ^ f = _
  rw [e, Finset.prod_mul_distrib, mul_pow, Finset.prod_pow]

theorem per_str (hP : PerChrE p) (hF : EichlerShimuraIwahori.Laws p) {H H₀ : Subgroup (Γ p)} (hle : H ≤ H₀) (hB : Big H E)
    (hH : IsOpen (H : Set (Γ p))) (hRD : RDx H f) (hG : SemistableCompatibility.GenericSemistableDatum lam δ N f ε α ν cs) {ρ₀ : Γ p → GL (Fin m) (OE E)}
    (hN : SemistableCompatibility.GalN δ N H ρ₀) (hε : ∀ h ∈ H, ∀ j, (mσ _ h).R (ε j) = ε j)
    (hα : ∀ l, ((∏ j, α j l : OE E) : Qp p) = γ l ^ f) (hO : SemistableCompatibility.OrdMono o)
    (χ : Fin n₀ → Γ p → (Qp p)ˣ) (bb : Fin n₀ → Qp p) (aw : Fin n₀ → Γ p → ℤ) (hχ : ∀ a, SemistableCompatibility.IsIntegralCrystallineCharacter H₀ (χ a) (bb a) (aw a))
    (χ' : Fin n₀ → Γ p → (OE E)ˣ) (hχ' : ∀ a, ∀ h ∈ H, ((χ' a h : OE E) : Qp p) = χ a h)
    (ρ : Γ p → GL (Fin (n₀ * m)) (OE E))
    (hρ : ∀ h ∈ H, (ρ h).val = Matrix.diagonal (fun l => (χ' (o l).1 h : OE E)) * bT o (ρ₀ h).val)
    (β : ℕ → Qp p) (blk lev : Fin m → ℕ) (hβ : ∀ j, β (blk j) ≠ 0) (hGB : SemistableCompatibility.IsGenericFrobeniusValues bb β)
    (hγ : ∀ j, γ j = β (blk j) * (p : Qp p) ^ lev j) (hm : Monotone blk)
    (hlev : ∀ j j', blk j = blk j' → j < j' → lev j < lev j') (i : ℕ) (hi : i ≤ n₀ * m) (η : Γ p → (Qp p)ˣ)
    (ew : Γ p → ℤ) (hη : SemistableCompatibility.IsIntegralCrystallineCharacter H₀ η (∏ l : Fin (n₀ * m), if l.val < i then bb (o l).1 * γ (o l).2 else 1) ew)
    (η' : Γ p → (OE E)ˣ) (hη' : ∀ h ∈ H, ((η' h : OE E) : Qp p) = η h) (g : ℕ) (k : Sg E → ℕ)
    (x : Sub (n₀ * m) i → BmaxPlusWithCoefficients p (OE E)) (hx : Per H (twistedExteriorPower₂ i (fun h => (ρ h).val) η') (AlgHom.id ℤ_[p] (OE E)) g k x) :
    (∀ s, s ≠ SemistableCompatibility.initialSegmentSubset (n₀ * m) i hi → (cmp i (bT o δ.Q) *ᵥ x) s = 0) ∧
    (∀ h ∈ H, DgS o χ' η' (SemistableCompatibility.initialSegmentSubset (n₀ * m) i hi).1 h *
      BreuilKisin.gB (p := p) (OE E) h ((cmp i (bT o δ.Q) *ᵥ x) (SemistableCompatibility.initialSegmentSubset (n₀ * m) i hi)) =
        PadicHodge.W.zB p (OE E) (chi h) ^ (g + δ.c * i) * (cmp i (bT o δ.Q) *ᵥ x) (SemistableCompatibility.initialSegmentSubset (n₀ * m) i hi)) ∧
    (∏ l ∈ (SemistableCompatibility.initialSegmentSubset (n₀ * m) i hi).1, UnipotentCompoundMatrix.dA ε α (o l).2) *
      BreuilKisin.fB (p := p) (OE E) ((cmp i (bT o δ.Q) *ᵥ x) (SemistableCompatibility.initialSegmentSubset (n₀ * m) i hi)) =
        (p : BmaxPlusWithCoefficients p (OE E)) ^ (g + δ.c * i) * (cmp i (bT o δ.Q) *ᵥ x) (SemistableCompatibility.initialSegmentSubset (n₀ * m) i hi) := by
  have hb : ∀ a, bb a ≠ 0 := fun a => (hχ a).2.2.1
  have hf : 0 < f := Nat.pos_of_ne_zero (NeZero.ne f)
  have hphi := z_phi (o := o) hG i g x hx.1
  obtain ⟨h1, h2⟩ := z_str hO hG hN χ' ρ hρ i hi η' g x hx.2.1 (fun s hs hinv =>
    van hP hF hle hB hH hRD hG hε χ bb aw hχ χ' hχ' η _ ew hη η' hη' s.1 (g + δ.c * i) _
      (ne_of_ne hO hα bb β blk lev hb hβ hGB hγ hm hlev hf i hi s hs) hinv (hphi s))
  exact ⟨h1, h2, hphi _⟩

end
end InitialSubsetPeriod
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
open BlockCopiesTriangular TupleWedgeEquivariance TuplePeriodStructure SubsetDiagonalCharacter SubsetCharacterVanishing InitialSubsetPeriod
namespace TuplePeriodUniqueness
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n₀ m : ℕ} {o : Fin (n₀ * m) ≃ Fin n₀ × Fin m}
  {γ : Fin m → Qp p} {lam : Sg E → Fin m → ℕ} {δ : Dat lam (inc (le_refl E))} {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))}
  {f : ℕ} [NeZero f] {ε : ZMod f → AinfWithCoefficients p (OE E)} {α : ZMod f → Fin m → OE E} {ν : ZMod f → Matrix (Fin m) (Fin m) (OE E)}
  {cs : Sg E → ∀ i : ℕ, i ≤ m → SemistableCompatibility.FinSubsetsOfCard m i}

omit [FiniteDimensional ℚ_[p] E] in
theorem eigenvalue_initialSegment_eq (hα : ∀ l, ((∏ j, α j l : OE E) : Qp p) = γ l ^ f) (bb : Fin n₀ → Qp p) (i : ℕ) (hi : i ≤ n₀ * m)
    (hB : (∏ l : Fin (n₀ * m), if l.val < i then bb (o l).1 * γ (o l).2 else 1) ≠ 0) :
    (∏ l ∈ (SemistableCompatibility.initialSegmentSubset (n₀ * m) i hi).1, bb (o l).1) ^ f *
      ((∏ l : Fin (n₀ * m), if l.val < i then bb (o l).1 * γ (o l).2 else 1) ^ f)⁻¹ *
      ∏ j, ((∏ l ∈ (SemistableCompatibility.initialSegmentSubset (n₀ * m) i hi).1, α j (o l).2 : OE E) : Qp p) = 1 := by
  set I := (SemistableCompatibility.initialSegmentSubset (n₀ * m) i hi).1 with hI
  have e : ∏ j, ((∏ l ∈ I, α j (o l).2 : OE E) : Qp p) = (∏ l ∈ I, γ (o l).2) ^ f := by
    have e1 : ∀ j, ((∏ l ∈ I, α j (o l).2 : OE E) : Qp p) = ∏ l ∈ I, ((α j (o l).2 : OE E) : Qp p) :=
      fun j => map_prod (OE E).val _ _
    simp only [e1]
    rw [Finset.prod_comm, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun l _ => (map_prod (OE E).val _ _).symm.trans (hα _)
  have eB : (∏ l : Fin (n₀ * m), if l.val < i then bb (o l).1 * γ (o l).2 else 1) =
      (∏ l ∈ I, bb (o l).1) * ∏ l ∈ I, γ (o l).2 := by
    rw [prod_ite_lt_eq_prod_initialSegment₂, ← initialSegmentSubset_val_eq _ i hi, Finset.prod_mul_distrib]
  rw [e, eB]
  rw [eB] at hB
  have h1 : (∏ l ∈ I, bb (o l).1) ≠ 0 := left_ne_zero_of_mul hB
  have h2 : (∏ l ∈ I, γ (o l).2) ≠ 0 := right_ne_zero_of_mul hB
  field_simp
  ring

theorem uniq (hP : PerChrE p) (hF : EichlerShimuraIwahori.Laws p) {H H₀ : Subgroup (Γ p)} (hle : H ≤ H₀) (hB : Big H E)
    (hH : IsOpen (H : Set (Γ p))) (hRD : RDx H f) (hG : SemistableCompatibility.GenericSemistableDatum lam δ N f ε α ν cs) {ρ₀ : Γ p → GL (Fin m) (OE E)}
    (hN : SemistableCompatibility.GalN δ N H ρ₀) (hε : ∀ h ∈ H, ∀ j, (mσ _ h).R (ε j) = ε j)
    (hα : ∀ l, ((∏ j, α j l : OE E) : Qp p) = γ l ^ f) (hO : SemistableCompatibility.OrdMono o)
    (χ : Fin n₀ → Γ p → (Qp p)ˣ) (bb : Fin n₀ → Qp p) (aw : Fin n₀ → Γ p → ℤ) (hχ : ∀ a, SemistableCompatibility.IsIntegralCrystallineCharacter H₀ (χ a) (bb a) (aw a))
    (χ' : Fin n₀ → Γ p → (OE E)ˣ) (hχ' : ∀ a, ∀ h ∈ H, ((χ' a h : OE E) : Qp p) = χ a h)
    (ρ : Γ p → GL (Fin (n₀ * m)) (OE E))
    (hρ : ∀ h ∈ H, (ρ h).val = Matrix.diagonal (fun l => (χ' (o l).1 h : OE E)) * bT o (ρ₀ h).val)
    (β : ℕ → Qp p) (blk lev : Fin m → ℕ) (hβ : ∀ j, β (blk j) ≠ 0) (hGB : SemistableCompatibility.IsGenericFrobeniusValues bb β)
    (hγ : ∀ j, γ j = β (blk j) * (p : Qp p) ^ lev j) (hm : Monotone blk)
    (hlev : ∀ j j', blk j = blk j' → j < j' → lev j < lev j') (i : ℕ) (hi : i ≤ n₀ * m) (η : Γ p → (Qp p)ˣ)
    (ew : Γ p → ℤ) (hη : SemistableCompatibility.IsIntegralCrystallineCharacter H₀ η (∏ l : Fin (n₀ * m), if l.val < i then bb (o l).1 * γ (o l).2 else 1) ew)
    (η' : Γ p → (OE E)ˣ) (hη' : ∀ h ∈ H, ((η' h : OE E) : Qp p) = η h) (g : ℕ)
    (x x' : Sub (n₀ * m) i → BmaxPlusWithCoefficients p (OE E))
    (hx : Per H (twistedExteriorPower₂ i (fun h => (ρ h).val) η') (AlgHom.id ℤ_[p] (OE E)) g 0 x)
    (hx' : Per H (twistedExteriorPower₂ i (fun h => (ρ h).val) η') (AlgHom.id ℤ_[p] (OE E)) g 0 x') :
    ∃ a b : OE E, (a ≠ 0 ∨ b ≠ 0) ∧
      (fun l => BreuilKisin.aB (p := p) (OE E) a * x l) = fun l => BreuilKisin.aB (p := p) (OE E) b * x' l := by
  obtain ⟨z0, zi, zp⟩ := per_str hP hF hle hB hH hRD hG hN hε hα hO χ bb aw hχ χ' hχ' ρ hρ β blk lev hβ hGB hγ hm hlev
    i hi η ew hη η' hη' g 0 x hx
  obtain ⟨z0', zi', zp'⟩ := per_str hP hF hle hB hH hRD hG hN hε hα hO χ bb aw hχ χ' hχ' ρ hρ β blk lev hβ hGB hγ hm
    hlev i hi η ew hη η' hη' g 0 x' hx'
  set I := SemistableCompatibility.initialSegmentSubset (n₀ * m) i hi with hI
  set Qw := cmp i (bT o δ.Q) with hQw
  obtain ⟨hc, hfm, hd⟩ := frobeniusMatrix_and_deRhamBasis_prod_mul_inv hF hle hH f hRD χ bb aw hχ χ' hχ' η _ ew hη η' hη' I.1
  have hPS := hP E H f (g + δ.c * i) ε (fun j => ∏ l ∈ I.1, α j (o l).2) (psS o χ' η' I.1) _ _ hB hH hRD hG.eps hε
    (fun j => Finset.prod_ne_zero_iff.2 fun l _ => FrobeniusEigenvalueNonzero.alpha_ne hG j _) hc hfm hd
  have heig := eigenvalue_initialSegment_eq hα bb i hi (by
    rw [prod_ite_lt_eq_prod_initialSegment₂]; exact Finset.prod_ne_zero_iff.2 fun l _ => by
      have := hη.2.2.1; rw [prod_ite_lt_eq_prod_initialSegment₂] at this; exact Finset.prod_ne_zero_iff.1 this l ‹_›)
  obtain ⟨a, b, hab, hline⟩ := (hPS.2.2 heig).1 ((Qw *ᵥ x) I) ((Qw *ᵥ x') I)
    (fun h hh => by rw [← DgS_eq]; exact zi h hh) (fun h hh => by rw [← DgS_eq]; exact zi' h hh)
    (by rw [← prod_dA_eq_sum hG]; exact zp) (by rw [← prod_dA_eq_sum hG]; exact zp')
  refine ⟨a, b, hab, ?_⟩
  have hz : BreuilKisin.aB (p := p) (OE E) a • (Qw *ᵥ x) = BreuilKisin.aB (p := p) (OE E) b • (Qw *ᵥ x') := by
    funext s
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hs : s = I
    · rw [hs]; exact hline
    · rw [z0 s hs, z0' s hs, mul_zero, mul_zero]
  have hu := TuplePeriodStructure.t_pow_pow_mem_nonZeroDivisors (δ := δ) i
  have e1 := VectorEquivarianceCancel.pz (cmp i (bT o δ.P)) Qw _ (compound_P_mul_compound_Q i) x
  have e2 := VectorEquivarianceCancel.pz (cmp i (bT o δ.P)) Qw _ (compound_P_mul_compound_Q i) x'
  have key : (cmp i (bT o δ.P)) *ᵥ (BreuilKisin.aB (p := p) (OE E) a • (Qw *ᵥ x)) =
      (cmp i (bT o δ.P)) *ᵥ (BreuilKisin.aB (p := p) (OE E) b • (Qw *ᵥ x')) := by rw [hz]
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul, e1, e2] at key
  funext s
  have := congrFun key s
  simp only [Pi.smul_apply, smul_eq_mul] at this
  refine sub_eq_zero.1 ((mem_nonZeroDivisors_iff.1 hu).2 _ ?_)
  linear_combination this

end
end TuplePeriodUniqueness
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
open BlockCopiesTriangular TupleWedgeEquivariance TuplePeriodStructure SubsetDiagonalCharacter SubsetCharacterVanishing InitialSubsetPeriod TuplePeriodUniqueness
namespace TupleNoJordanBlock
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n₀ m : ℕ} {o : Fin (n₀ * m) ≃ Fin n₀ × Fin m}
  {γ : Fin m → Qp p} {lam : Sg E → Fin m → ℕ} {δ : Dat lam (inc (le_refl E))} {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))}
  {f : ℕ} [NeZero f] {ε : ZMod f → AinfWithCoefficients p (OE E)} {α : ZMod f → Fin m → OE E} {ν : ZMod f → Matrix (Fin m) (Fin m) (OE E)}
  {cs : Sg E → ∀ i : ℕ, i ≤ m → SemistableCompatibility.FinSubsetsOfCard m i}

omit [FiniteDimensional ℚ_[p] E] in
theorem frob_gen {ι : Type} [Fintype ι] [DecidableEq ι] (Pw Qw : Matrix ι ι (BmaxPlusWithCoefficients p (OE E))) (u : BmaxPlusWithCoefficients p (OE E))
    (hu : u ∈ nonZeroDivisors (BmaxPlusWithCoefficients p (OE E))) (hQP : Qw * Pw = u • (1 : Matrix ι ι _))
    (hPQ : Pw * Qw = u • (1 : Matrix ι ι _)) (d : ι → BmaxPlusWithCoefficients p (OE E))
    (hφ : Pw.map (BreuilKisin.fB (p := p) (OE E)) = Pw * Matrix.diagonal d) (c' : ℕ)
    (hut : BreuilKisin.fB (p := p) (OE E) u = (p : BmaxPlusWithCoefficients p (OE E)) ^ c' * u) (g : ℕ) (x x₂ : ι → BmaxPlusWithCoefficients p (OE E))
    (hx : ∀ s, BreuilKisin.fB (p := p) (OE E) (x s) = (p : BmaxPlusWithCoefficients p (OE E)) ^ g * x₂ s) (s : ι) :
    d s * BreuilKisin.fB (p := p) (OE E) ((Qw *ᵥ x) s) = (p : BmaxPlusWithCoefficients p (OE E)) ^ (g + c') * (Qw *ᵥ x₂) s := by
  have e1 : Pw *ᵥ (fun s => d s * BreuilKisin.fB (p := p) (OE E) ((Qw *ᵥ x) s)) =
      fun s => (p : BmaxPlusWithCoefficients p (OE E)) ^ (g + c') * u * x₂ s := by
    have : (fun s => d s * BreuilKisin.fB (p := p) (OE E) ((Qw *ᵥ x) s)) =
        Matrix.diagonal d *ᵥ (fun s => BreuilKisin.fB (p := p) (OE E) ((Qw *ᵥ x) s)) := by
      funext s; rw [Matrix.mulVec_diagonal]
    rw [this, Matrix.mulVec_mulVec, ← hφ, VectorEquivarianceCancel.map_mv, VectorEquivarianceCancel.pz Pw Qw u hPQ]
    funext s
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, hx, hut]
    ring
  have e2 : Pw *ᵥ (fun s => (p : BmaxPlusWithCoefficients p (OE E)) ^ (g + c') * (Qw *ᵥ x₂) s) =
      fun s => (p : BmaxPlusWithCoefficients p (OE E)) ^ (g + c') * u * x₂ s := by
    have : (fun s => (p : BmaxPlusWithCoefficients p (OE E)) ^ (g + c') * (Qw *ᵥ x₂) s) = ((p : BmaxPlusWithCoefficients p (OE E)) ^ (g + c')) • (Qw *ᵥ x₂) := rfl
    rw [this, Matrix.mulVec_smul, VectorEquivarianceCancel.pz Pw Qw u hPQ]
    funext s; simp only [Pi.smul_apply, smul_eq_mul]; ring
  have e3 := VectorEquivarianceCancel.cancel_vec Pw Qw u hu hQP
    (fun s => d s * BreuilKisin.fB (p := p) (OE E) ((Qw *ᵥ x) s) - (p : BmaxPlusWithCoefficients p (OE E)) ^ (g + c') * (Qw *ᵥ x₂) s) (by
      have : (fun s => d s * BreuilKisin.fB (p := p) (OE E) ((Qw *ᵥ x) s) - (p : BmaxPlusWithCoefficients p (OE E)) ^ (g + c') * (Qw *ᵥ x₂) s) =
          (fun s => d s * BreuilKisin.fB (p := p) (OE E) ((Qw *ᵥ x) s)) -
            fun s => (p : BmaxPlusWithCoefficients p (OE E)) ^ (g + c') * (Qw *ᵥ x₂) s := rfl
      rw [this, Matrix.mulVec_sub, e1, e2, sub_self])
  exact sub_eq_zero.1 (congrFun e3 s)

theorem not_jordanBlock (hP : PerChrE p) (hPF : PerChrF p) (hF : EichlerShimuraIwahori.Laws p) {H H₀ : Subgroup (Γ p)} (hle : H ≤ H₀)
    (hB : Big H E) (hH : IsOpen (H : Set (Γ p))) (hRD : RDx H f) (hG : SemistableCompatibility.GenericSemistableDatum lam δ N f ε α ν cs)
    {ρ₀ : Γ p → GL (Fin m) (OE E)} (hN : SemistableCompatibility.GalN δ N H ρ₀) (hε : ∀ h ∈ H, ∀ j, (mσ _ h).R (ε j) = ε j)
    (hα : ∀ l, ((∏ j, α j l : OE E) : Qp p) = γ l ^ f) (hO : SemistableCompatibility.OrdMono o)
    (χ : Fin n₀ → Γ p → (Qp p)ˣ) (bb : Fin n₀ → Qp p) (aw : Fin n₀ → Γ p → ℤ) (hχ : ∀ a, SemistableCompatibility.IsIntegralCrystallineCharacter H₀ (χ a) (bb a) (aw a))
    (χ' : Fin n₀ → Γ p → (OE E)ˣ) (hχ' : ∀ a, ∀ h ∈ H, ((χ' a h : OE E) : Qp p) = χ a h)
    (ρ : Γ p → GL (Fin (n₀ * m)) (OE E))
    (hρ : ∀ h ∈ H, (ρ h).val = Matrix.diagonal (fun l => (χ' (o l).1 h : OE E)) * bT o (ρ₀ h).val)
    (β : ℕ → Qp p) (blk lev : Fin m → ℕ) (hβ : ∀ j, β (blk j) ≠ 0) (hGB : SemistableCompatibility.IsGenericFrobeniusValues bb β)
    (hγ : ∀ j, γ j = β (blk j) * (p : Qp p) ^ lev j) (hm : Monotone blk)
    (hlev : ∀ j j', blk j = blk j' → j < j' → lev j < lev j') (i : ℕ) (hi : i ≤ n₀ * m) (η : Γ p → (Qp p)ˣ)
    (ew : Γ p → ℤ) (hη : SemistableCompatibility.IsIntegralCrystallineCharacter H₀ η (∏ l : Fin (n₀ * m), if l.val < i then bb (o l).1 * γ (o l).2 else 1) ew)
    (η' : Γ p → (OE E)ˣ) (hη' : ∀ h ∈ H, ((η' h : OE E) : Qp p) = η h) (g : ℕ) :
    ¬ IsFrobeniusJordanBlock H (twistedExteriorPower₂ i (fun h => (ρ h).val) η') g := by
  rintro ⟨x, y, hx0, hxφ, hyφ, hxI, hyI⟩
  have hxP : Per H (twistedExteriorPower₂ i (fun h => (ρ h).val) η') (AlgHom.id ℤ_[p] (OE E)) g 0 x :=
    ⟨hxφ, hxI, fun σ s => by rw [Pi.zero_apply, pow_zero]; exact one_dvd _⟩
  obtain ⟨zx0, zxi, zxp⟩ := per_str hP hF hle hB hH hRD hG hN hε hα hO χ bb aw hχ χ' hχ' ρ hρ β blk lev hβ hGB hγ hm
    hlev i hi η ew hη η' hη' g 0 x hxP
  set I := SemistableCompatibility.initialSegmentSubset (n₀ * m) i hi with hI
  set Qw := cmp i (bT o δ.Q) with hQw
  set G := g + δ.c * i with hGdef
  have hb : ∀ a, bb a ≠ 0 := fun a => (hχ a).2.2.1
  have hf : 0 < f := Nat.pos_of_ne_zero (NeZero.ne f)
  have hxy : Qw *ᵥ (fun s => y s + x s) = fun s => (Qw *ᵥ y) s + (Qw *ᵥ x) s := by
    funext s; rw [show (fun s => y s + x s) = y + x from rfl, Matrix.mulVec_add]; rfl
  have hyF : ∀ s, (∏ l ∈ s.1, UnipotentCompoundMatrix.dA ε α (o l).2) * BreuilKisin.fB (p := p) (OE E) ((Qw *ᵥ y) s) =
      (p : BmaxPlusWithCoefficients p (OE E)) ^ G * ((Qw *ᵥ y) s + (Qw *ᵥ x) s) := fun s => by
    have := frob_gen _ _ _ (t_pow_pow_mem_nonZeroDivisors (δ := δ) i) (compound_Q_mul_compound_P i) (compound_P_mul_compound_Q i) _ (compound_map_frobenius (o := o) hG i) _ (frobenius_t_pow_pow (δ := δ) i) g y
      (fun s => y s + x s) hyφ s
    rw [this, hxy]
  obtain ⟨zy0, zyi⟩ := z_str hO hG hN χ' ρ hρ i hi η' g y hyI (fun s hs hinv =>
    van hP hF hle hB hH hRD hG hε χ bb aw hχ χ' hχ' η _ ew hη η' hη' s.1 G _
      (ne_of_ne hO hα bb β blk lev hb hβ hGB hγ hm hlev hf i hi s hs) hinv
      (by rw [hyF s, zx0 s hs, add_zero]))
  set b : ZMod f → OE E := fun j => ∏ l ∈ I.1, α j (o l).2 with hbdef
  set Bi := ∑ j, rB p _ (ε j) * BreuilKisin.aB (p := p) (OE E) (b j) with hBi
  have hm1 : Bi * BreuilKisin.fB (p := p) (OE E) ((Qw *ᵥ x) I) = (p : BmaxPlusWithCoefficients p (OE E)) ^ G * (Qw *ᵥ x) I := by
    rw [hBi, ← prod_dA_eq_sum hG]; exact zxp
  have hmy : Bi * BreuilKisin.fB (p := p) (OE E) ((Qw *ᵥ y) I) = (p : BmaxPlusWithCoefficients p (OE E)) ^ G * ((Qw *ᵥ y) I + (Qw *ᵥ x) I) := by
    rw [hBi, ← prod_dA_eq_sum hG]; exact hyF I
  have hq : BreuilKisin.fB (p := p) (OE E) ((p : BmaxPlusWithCoefficients p (OE E)) ^ G) = (p : BmaxPlusWithCoefficients p (OE E)) ^ G := by
    rw [map_pow, map_natCast]
  have it := (FrobeniusIterateProduct₂.iter_eq (BreuilKisin.fB (p := p) (OE E)) Bi _ _ _ hq hm1 hmy f).2
  rw [FrobeniusIterateProduct₂.prod_B hG b] at it
  obtain ⟨hc, hfm, hd⟩ := frobeniusMatrix_and_deRhamBasis_prod_mul_inv hF hle hH f hRD χ bb aw hχ χ' hχ' η _ ew hη η' hη' I.1
  have heig := eigenvalue_initialSegment_eq hα bb i hi (by
    have := hη.2.2.1; exact this)
  have hβ' : (∏ l ∈ I.1, bb (o l).1) ^ f *
      ((∏ l : Fin (n₀ * m), if l.val < i then bb (o l).1 * γ (o l).2 else 1) ^ f)⁻¹ *
      (((∏ j, b j : OE E)) : Qp p) = 1 := by
    rw [show (((∏ j, b j : OE E)) : Qp p) = ∏ j, ((b j : OE E) : Qp p) from map_prod (OE E).val _ _]
    exact heig
  have pf := hPF E H f G (∏ j, b j) (psS o χ' η' I.1) _ _ hB hH hRD hc hfm hd hβ' ((Qw *ᵥ y) I)
    (fun h hh => by rw [← DgS_eq]; exact zyi h hh)
  rw [pf, ← pow_mul, mul_comm f G] at it
  have e1 : (p : BmaxPlusWithCoefficients p (OE E)) ^ (G * f) * ((f : BmaxPlusWithCoefficients p (OE E)) * (Qw *ᵥ x) I) = 0 := by
    linear_combination -it
  have hu : IsUnit ((p : BmaxPlusWithCoefficients p (OE E)) ^ (G * f) * (f : BmaxPlusWithCoefficients p (OE E))) :=
    (PadicHodge.isUnit_p_bmaxPlusWithCoefficients.pow _).mul (DiagonalExactPeriod.isUnit_nat (NeZero.ne f))
  have e2 : (Qw *ᵥ x) I = 0 := by
    rw [← mul_assoc] at e1; exact hu.mul_right_eq_zero.1 e1
  apply hx0
  have hX : Qw *ᵥ x = 0 := funext fun s => by
    by_cases hs : s = I
    · rw [hs]; exact e2
    · exact zx0 s hs
  have e3 := VectorEquivarianceCancel.pz (cmp i (bT o δ.P)) Qw _ (compound_P_mul_compound_Q i) x
  rw [hX, Matrix.mulVec_zero] at e3
  funext s
  have := congrFun e3 s
  simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at this
  exact (mem_nonZeroDivisors_iff.1 (t_pow_pow_mem_nonZeroDivisors (δ := δ) i)).2 _ (by rw [mul_comm]; exact this.symm)

end
end TupleNoJordanBlock
end PeriodModule
end
