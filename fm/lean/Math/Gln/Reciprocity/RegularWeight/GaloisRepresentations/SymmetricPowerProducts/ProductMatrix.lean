import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.SymmetricPowerStatements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity.F.SymmetricPowerProduct

def symmetricPowerProductMatrix {T : Type} [CommRing T] {s D : ℕ} (k : Fin s → ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1)) (c : T)
    (y : Fin s → Matrix (Fin 2) (Fin 2) T) : Matrix (Fin D) (Fin D) T :=
  fun u v => c * ∏ t, symMat (k t) (y t) (e u t) (e v t)

def SymPowerProductMultiplicative : Prop := ∀ (T : Type) [CommRing T] (s D : ℕ) (k : Fin s → ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1)),
  (∀ (c c' : T) (y y' : Fin s → Matrix (Fin 2) (Fin 2) T),
    symmetricPowerProductMatrix k e (c * c') (fun t => y t * y' t) = symmetricPowerProductMatrix k e c y * symmetricPowerProductMatrix k e c' y') ∧
  symmetricPowerProductMatrix k e (1 : T) (fun _ => 1) = 1 ∧
  (∀ (T' : Type) [CommRing T'] (f : T →+* T') (c : T) (y : Fin s → Matrix (Fin 2) (Fin 2) T),
    (symmetricPowerProductMatrix k e c y).map f = symmetricPowerProductMatrix k e (f c) (fun t => (y t).map f)) ∧
  ∀ (c : T) (a b : Fin s → T), symmetricPowerProductMatrix k e c (fun t => Matrix.diagonal ![a t, b t]) =
    Matrix.diagonal fun u => c * ∏ t, a t ^ (k t - (e u t : ℕ)) * b t ^ (e u t : ℕ)

def TensorSymPowerWeights : Prop := ∀ (N d : ℕ) (k : Fin 2 → ℕ) (e : Fin N ≃ ∀ t, Fin (k t + 1)) (c : ℤ) (a b : Fin 2 → ℤ)
  (ν : Multiset ℤ), k 0 = 1 → k 1 = d → ({a 0, b 0} : Multiset ℤ) = ν → ({a 1, b 1} : Multiset ℤ) = {0, 1} →
  Finset.univ.val.map (fun u => c + ∑ t, ((((k t - (e u t : ℕ) : ℕ) : ℤ) * a t + ((e u t : ℕ) : ℤ) * b t))) =
    ν.bind fun x => (Multiset.range (d + 1)).map fun v : ℕ => c + x + v

def SymPowerProductWeights : Prop := ∀ (s D : ℕ) (k : Fin s → ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1)) (c : ℤ) (a b x y : Fin s → ℤ),
  (∀ t, ({x t, y t} : Multiset ℤ) = {a t, b t}) →
  Finset.univ.val.map (fun u => c + ∑ t, ((((k t - (e u t : ℕ) : ℕ) : ℤ) * x t + ((e u t : ℕ) : ℤ) * y t))) =
    (Finset.univ : Finset (∀ t : Fin s, Fin (k t + 1))).val.map fun z =>
      c + ∑ t, (((k t : ℤ) - (z t : ℕ)) * a t + ((z t : ℕ) : ℤ) * b t)

end DeRhamReciprocity.F.SymmetricPowerProduct
end
end
section

open scoped TensorProduct Classical Matrix Kronecker
open Matrix PadicHodge.G

noncomputable section
namespace DeRhamReciprocity.F.ProductCrystallineHodgeTate
open DeRhamReciprocity.F.SymmetricPowerProduct

theorem entry_mul_inv_entry_fin_one {T : Type} [CommRing T] (W : GL (Fin 1) T) : W.val 0 0 * W⁻¹.val 0 0 = 1 := by
  have := congrFun (congrFun W.mul_inv 0) 0
  simpa [Matrix.mul_apply] using this

theorem inv_entry_mul_entry_fin_one {T : Type} [CommRing T] (W : GL (Fin 1) T) : W⁻¹.val 0 0 * W.val 0 0 = 1 := by
  rw [mul_comm]; exact entry_mul_inv_entry_fin_one W

section
variable (hA : SymPowerProductMultiplicative) {T : Type} [CommRing T] {s D : ℕ} (k : Fin s → ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1))
include hA

theorem productMatrix_mul (c c' : T) (y y' : Fin s → Matrix (Fin 2) (Fin 2) T) :
    symmetricPowerProductMatrix k e c y * symmetricPowerProductMatrix k e c' y' = symmetricPowerProductMatrix k e (c * c') (fun t => y t * y' t) :=
  ((hA T s D k e).1 c c' y y').symm

theorem productMatrix_map_ringHom {T' : Type} [CommRing T'] (f : T →+* T') (c : T) (y : Fin s → Matrix (Fin 2) (Fin 2) T) :
    (symmetricPowerProductMatrix k e c y).map f = symmetricPowerProductMatrix k e (f c) (fun t => (y t).map f) := (hA T s D k e).2.2.1 T' f c y

def productPeriodMatrix (c : GL (Fin 1) T) (y : Fin s → GL (Fin 2) T) : GL (Fin D) T where
  val := symmetricPowerProductMatrix k e (c.val 0 0) fun t => (y t).val
  inv := symmetricPowerProductMatrix k e (c⁻¹.val 0 0) fun t => (y t)⁻¹.val
  val_inv := by
    rw [productMatrix_mul hA, entry_mul_inv_entry_fin_one c]
    simp only [Units.mul_inv]
    exact (hA T s D k e).2.1
  inv_val := by
    rw [productMatrix_mul hA, inv_entry_mul_entry_fin_one c]
    simp only [Units.inv_mul]
    exact (hA T s D k e).2.1
theorem productMatrix_map_algHom {R T' : Type} [CommRing R] [Algebra R T] [CommRing T'] [Algebra R T'] (f : T →ₐ[R] T') (c : T)
    (y : Fin s → Matrix (Fin 2) (Fin 2) T) : (symmetricPowerProductMatrix k e c y).map f = symmetricPowerProductMatrix k e (f c) (fun t => (y t).map f) :=
  productMatrix_map_ringHom hA k e f.toRingHom c y
end

theorem zpow_sum' {K ι : Type} [Field K] (s : Finset ι) {x : K} (hx : x ≠ 0) (f : ι → ℤ) :
    x ^ (∑ i ∈ s, f i) = ∏ i ∈ s, x ^ f i := by
  classical
  refine Finset.induction_on s (by simp) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hx, ih]

theorem fin2_fun {A : Type} (f : Fin 2 → A) : f = ![f 0, f 1] := by
  funext l; fin_cases l <;> rfl

section
variable (hA : SymPowerProductMultiplicative) {s D : ℕ} (k : Fin s → ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1)) {p : ℕ} [Fact p.Prime]
  {H : Subgroup (PadicHodge.Γ p)} (χ : PadicHodge.LRep p 1) (ρ : Fin s → PadicHodge.LRep p 2) (τ : PadicHodge.LRep p D)
  (he : ∀ g ∈ H, (τ g).val = symmetricPowerProductMatrix k e ((χ g).val 0 0) fun t => (ρ t g).val)
include hA he

theorem adT_productMatrix {T : Type} [CommRing T] [Algebra (PadicHodge.Qp p) T] {σ : PadicHodge.Γ p → T →ₐ[PadicHodge.Qp p] T}
    (h0 : PadicHodge.W.IsAdmissibleOver σ H χ) (h : ∀ t, PadicHodge.W.IsAdmissibleOver σ H (ρ t)) : PadicHodge.W.IsAdmissibleOver σ H τ := by
  obtain ⟨W0, h0⟩ := h0
  choose W h using h
  refine ⟨productPeriodMatrix hA k e W0 W, fun g hg => ?_⟩
  have a0 := congrFun (congrFun (h0 g hg) 0) 0
  simp only [PadicHodge.W.acT, Matrix.mul_apply, Fin.sum_univ_one, Matrix.map_apply] at a0
  rw [PadicHodge.W.acT, he g hg]
  change (symmetricPowerProductMatrix k e _ _).map (algebraMap (PadicHodge.Qp p) T) * (symmetricPowerProductMatrix k e _ _).map (σ g) = symmetricPowerProductMatrix k e _ _
  rw [productMatrix_map_ringHom hA k e (algebraMap (PadicHodge.Qp p) T), productMatrix_map_algHom hA k e (σ g), productMatrix_mul hA]
  congr 1
  funext t
  exact h t g hg

theorem hb_symPower_product (ho : IsOpen (H : Set (PadicHodge.Γ p))) {δ : PadicHodge.Γ p} (a0 : Fin 1 → ℤ) (a : Fin s → Fin 2 → ℤ)
    (h0 : PadicHodge.W.HasWeightEigenbasis₂ χ δ a0) (h : ∀ t, PadicHodge.W.HasWeightEigenbasis₂ (ρ t) δ (a t)) :
    PadicHodge.W.HasWeightEigenbasis₂ τ δ (fun u => a0 0 + ∑ t, ((((k t - (e u t : ℕ) : ℕ) : ℤ) * a t 0 + ((e u t : ℕ) : ℤ) * a t 1))) := by
  obtain ⟨U0, A0, o0, h0⟩ := h0
  choose U A o h using h
  refine ⟨H ⊓ U0 ⊓ ⨅ t, U t, productPeriodMatrix hA k e A0 A, (ho.inter o0).inter (by
    show IsOpen ((⨅ t, U t : Subgroup (PadicHodge.Γ p)) : Set (PadicHodge.Γ p))
    rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite o), fun g hg => ?_⟩
  have hx := PadicHodge.G.cyclotomicCharacter_padicComplex_ne_zero g
  have hd : diagonal (fun u => PadicHodge.G.eC g ^ (a0 0 + ∑ t, ((((k t - (e u t : ℕ) : ℕ) : ℤ) * a t 0 +
      ((e u t : ℕ) : ℤ) * a t 1)))) = symmetricPowerProductMatrix k e (PadicHodge.G.eC g ^ a0 0)
      (fun t => diagonal ![PadicHodge.G.eC g ^ a t 0, PadicHodge.G.eC g ^ a t 1]) := by
    rw [((hA _ s D k e).2.2.2 _ _ _)]
    congr 1; funext u
    rw [zpow_add₀ hx, zpow_sum' _ hx]
    congr 1
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [zpow_add₀ hx, mul_comm (((k t - (e u t : ℕ) : ℕ) : ℤ)), mul_comm ((e u t : ℕ) : ℤ), _root_.zpow_mul, _root_.zpow_mul,
      zpow_natCast, zpow_natCast]
  have a1 := congrFun (congrFun (h0 g hg.1.2) 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.map_apply, diagonal_apply_eq] at a1
  rw [he g hg.1.1, hd]
  change (symmetricPowerProductMatrix k e _ _).map (PadicHodge.W.cI δ) * (symmetricPowerProductMatrix k e _ _).map (PadicHodge.σC g) * symmetricPowerProductMatrix k e _ _ = symmetricPowerProductMatrix k e _ _
  rw [productMatrix_map_ringHom hA, productMatrix_map_ringHom hA, productMatrix_mul hA, productMatrix_mul hA, a1]
  congr 1
  funext t
  rw [← fin2_fun (fun l => PadicHodge.G.eC g ^ a t l)]
  exact h t g (Subgroup.mem_iInf.1 hg.2 t)

theorem adm_symPower_product {B : Type} [CommRing B] [Algebra ℤ_[p] B] {σ : PadicHodge.Γ p → B →ₐ[ℤ_[p]] B}
    (h0 : PadicHodge.Adm σ H χ) (h : ∀ t, PadicHodge.Adm σ H (ρ t)) : PadicHodge.Adm σ H τ :=
  (adT_productMatrix hA k e χ ρ τ he (PadicHodge.W.ad h0) fun t => PadicHodge.W.ad (h t)).adm

theorem deRham_productMatrix (rL : PadicHodge.IsRepL H τ) (h0 : PadicHodge.DeR H χ) (h : ∀ t, PadicHodge.DeR H (ρ t)) : PadicHodge.DeR H τ :=
  ⟨rL, adm_symPower_product hA k e χ ρ τ he h0.2 fun t => (h t).2⟩

theorem crystalline_productMatrix (rL : PadicHodge.IsRepL H τ) (h0 : PadicHodge.Crys H χ) (h : ∀ t, PadicHodge.Crys H (ρ t)) : PadicHodge.Crys H τ :=
  ⟨rL, adm_symPower_product hA k e χ ρ τ he h0.2 fun t => (h t).2⟩

theorem hasHodgeTate_productMatrix (rL : PadicHodge.IsRepL H τ) {μθ : Multiset ℤ} {μ : Fin s → Multiset ℤ} (h0 : PadicHodge.DeR H χ)
    (h : ∀ t, PadicHodge.DeR H (ρ t)) (k0 : PadicHodge.HasHT H χ 1 μθ) (k1 : ∀ t, PadicHodge.HasHT H (ρ t) 1 (μ t)) :
    ∃ (a0 : Fin 1 → ℤ) (aw : Fin s → Fin 2 → ℤ), Finset.univ.val.map a0 = μθ ∧
      (∀ t, Finset.univ.val.map (aw t) = μ t) ∧ PadicHodge.HasHT H τ 1 (Finset.univ.val.map fun u =>
        a0 0 + ∑ t, ((((k t - (e u t : ℕ) : ℕ) : ℤ) * aw t 0 + ((e u t : ℕ) : ℤ) * aw t 1))) := by
  obtain ⟨a0, ha0, hb0⟩ := PadicHodge.W.exists_hodgeTateBasis_of_isHodgeTateLocal (PadicHodge.W.isHodgeTateLocal_of_deRham h0) k0
  choose aw haw hbw using fun t => PadicHodge.W.exists_hodgeTateBasis_of_isHodgeTateLocal (PadicHodge.W.isHodgeTateLocal_of_deRham (h t)) (k1 t)
  exact ⟨a0, aw, ha0, haw, (hb_symPower_product hA k e _ _ _ he rL.1 a0 aw hb0 hbw).has rL⟩
end

end DeRhamReciprocity.F.ProductCrystallineHodgeTate
end
end
