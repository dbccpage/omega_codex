import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.TensorWithLattice
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.DeRhamRestriction
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.TorsionFreeQuotient
section

open scoped TensorProduct Matrix Classical
open PadicHodge

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def PerChrE : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (H : Subgroup (Γ p)) (f g : ℕ) [NeZero f]
  (ε : ZMod f → AinfWithCoefficients p (OE E)) (b : ZMod f → OE E) (ψ : Γ p → (OE E)ˣ) (β : Qp p) (w : Γ p → ℤ),
  Big H E → IsOpen (H : Set (Γ p)) → RDx H f → SemistableCompatibility.Eps E f ε → (∀ h ∈ H, ∀ j, (mσ _ h).R (ε j) = ε j) →
  (∀ j, b j ≠ 0) → Crys H (chL ψ) → EichlerShimuraIwahori.HasFrobeniusMatrix H (chL ψ) f (Matrix.scalar (Fin 1) β) → (∀ δ, PhiModuleTheory.T.DBs (chL ψ) δ ![w δ]) →
  (β * ∏ j, ((b j : OE E) : Qp p) ≠ 1 → ∀ z, IsTwistedInvariantPeriod p H ψ g z →
    (∑ j, rB p _ (ε j) * BreuilKisin.aB _ (b j)) * BreuilKisin.fB _ z = (p : BmaxPlusWithCoefficients p (OE E)) ^ g * z → z = 0) ∧
  (∀ z, z ≠ 0 → IsTwistedInvariantPeriod p H ψ g z → (∑ j, rB p _ (ε j) * BreuilKisin.aB _ (b j)) * BreuilKisin.fB _ z = (p : BmaxPlusWithCoefficients p (OE E)) ^ g * z →
    z ∈ nonZeroDivisors (BmaxPlusWithCoefficients p (OE E))) ∧
  (β * ∏ j, ((b j : OE E) : Qp p) = 1 →
    (∀ z z', IsTwistedInvariantPeriod p H ψ g z → IsTwistedInvariantPeriod p H ψ g z' →
      (∑ j, rB p _ (ε j) * BreuilKisin.aB _ (b j)) * BreuilKisin.fB _ z = (p : BmaxPlusWithCoefficients p (OE E)) ^ g * z →
      (∑ j, rB p _ (ε j) * BreuilKisin.aB _ (b j)) * BreuilKisin.fB _ z' = (p : BmaxPlusWithCoefficients p (OE E)) ^ g * z' →
      ∃ a a' : OE E, (a ≠ 0 ∨ a' ≠ 0) ∧ BreuilKisin.aB _ a * z = BreuilKisin.aB _ a' * z') ∧
    (∀ z, z ≠ 0 → IsTwistedInvariantPeriod p H ψ g z → (∑ j, rB p _ (ε j) * BreuilKisin.aB _ (b j)) * BreuilKisin.fB _ z = (p : BmaxPlusWithCoefficients p (OE E)) ^ g * z →
      ∀ δ σ, Cmp δ σ → 0 ≤ (g : ℤ) + w δ ∧
        xiD p (OE E) ^ ((g : ℤ) + w δ).toNat ∣ xD (AlgHom.id ℤ_[p] (OE E)) (eS E σ) * iota p _ z ∧
        ¬ xiD p (OE E) ^ (((g : ℤ) + w δ).toNat + 1) ∣ xD (AlgHom.id ℤ_[p] (OE E)) (eS E σ) * iota p _ z) ∧
    ((∀ δ, 0 ≤ (g : ℤ) + w δ) → ∃ z, z ≠ 0 ∧ IsTwistedInvariantPeriod p H ψ g z ∧
      (∑ j, rB p _ (ε j) * BreuilKisin.aB _ (b j)) * BreuilKisin.fB _ z = (p : BmaxPlusWithCoefficients p (OE E)) ^ g * z))

def SemistablePointGenericity : Prop := ∀ (m g f G : ℕ) (H : Subgroup (Γ p)) (J : Matrix (Fin m) (Fin m) ℤ) (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E]
  (lam : Sg E → Fin m → ℕ) (δ : Dat lam (inc (le_refl E))) (N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))) (F : ℕ) [NeZero F]
  (ε : ZMod F → AinfWithCoefficients p (OE E)) (α : ZMod F → Fin m → OE E) (ν : ZMod F → Matrix (Fin m) (Fin m) (OE E))
  (cs : Sg E → ∀ i : ℕ, i ≤ m → SemistableCompatibility.FinSubsetsOfCard m i) (ρ₀ : Γ p → GL (Fin m) (OE E)) (η₀ : ℕ → Γ p → (OE E)ˣ)
  (ew : ℕ → Γ p → ℤ) (kB : ℕ → Sg E → ℕ),
  Big H E → IsOpen (H : Set (Γ p)) → RDx H f → F = f → (∀ h ∈ H, ∀ j, (mσ _ h).R (ε j) = ε j) →
  SemistableCompatibility.GenericSemistableDatum lam δ N F ε α ν cs → SemistableCompatibility.TyN J N → SemistableCompatibility.GalN δ N H ρ₀ →
  (∀ σ, Finset.univ.val.map (lam σ) = Finset.univ.val.map fun i : Fin m => i.val * G) →
  (∀ σ i hi, ∀ l ∈ (cs σ i hi).1, ∀ l' ∉ (cs σ i hi).1, lam σ l < lam σ l') → 0 < G →
  (∀ h ∈ H, ∀ a b, (p : OE E) ∣ ((ρ₀ h).val - 1) a b) → (∀ h ∈ H, (p : ℤ_[p]) ∣ chi h - 1) →
  (∀ i, Crys H (chL (η₀ i)) ∧
    EichlerShimuraIwahori.HasFrobeniusMatrix H (chL (η₀ i)) f (Matrix.scalar (Fin 1) (((∏ l : Fin m, if l.val < i then ∏ ψ, α ψ l else 1 : OE E)) : Qp p)) ∧
    ∀ d, PhiModuleTheory.T.DBs (chL (η₀ i)) d ![ew i d]) →
  (∀ i d σ, 1 ≤ i → i ≤ m → Cmp d σ → (kB i σ : ℤ) = g + (G * (i * (i - 1) / 2) : ℕ) - ew i d) →
  (∀ i d, 1 ≤ i → i ≤ m → ew i d ≤ g + (G * (i * (i - 1) / 2) : ℕ)) →
  BasePointHypotheses H m g (fun _ => True) kB (fun _ => False) (fun _ => 0) (fun _ => 0) ρ₀ η₀ (fun _ l => (l.val * G : ℕ)) ew

end
end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge

namespace PeriodModule
namespace LinearWeightUniqueness
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem partialSum_linear_weights (m G i : ℕ) (hi : i ≤ m) :
    partialWeightSum (fun l : Fin m => ((l.val * G : ℕ) : ℤ)) i = ((G * (i * (i - 1) / 2) : ℕ) : ℤ) := by
  unfold partialWeightSum
  rw [Fin.sum_univ_eq_sum_range (fun l => if l < i then ((l * G : ℕ) : ℤ) else 0) m]
  rw [← Finset.sum_filter, show (Finset.range m).filter (· < i) = Finset.range i by
    ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega]
  push_cast
  rw [← Finset.sum_mul, mul_comm]
  congr 1
  have := Finset.sum_range_id_mul_two i
  have h2 : ((∑ x ∈ Finset.range i, x : ℕ) : ℤ) = ((i * (i - 1) / 2 : ℕ) : ℤ) := by
    congr 1; omega
  push_cast at h2; exact h2

theorem mono_lin (m G : ℕ) (hG : 0 < G) : StrictMono (fun l : Fin m => ((l.val * G : ℕ) : ℤ)) := by
  intro a b h
  have : a.val * G < b.val * G := Nat.mul_lt_mul_of_pos_right h hG
  show ((a.val * G : ℕ) : ℤ) < ((b.val * G : ℕ) : ℤ)
  exact_mod_cast this

theorem sub_sum {m i : ℕ} (s : Sub m i) (G : ℕ) :
    ((G * (i * (i - 1) / 2) : ℕ) : ℤ) ≤ ∑ l ∈ s.1, ((l.val * G : ℕ) : ℤ) := by
  have hinj : Function.Injective (fun l : Fin m => (l.val : ℤ)) := fun a b h => Fin.ext (by simpa using h)
  set t := s.1.image (fun l : Fin m => (l.val : ℤ))
  have ht : t.card = i := by rw [Finset.card_image_of_injective _ hinj, s.2]
  have h1 := Finset.sum_range_le_sum (s := t) (c := 0) (fun x hx => by
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.1 hx; positivity)
  rw [ht, Finset.sum_image (fun a _ b _ h => hinj h)] at h1
  have h2 : ∑ n ∈ Finset.range i, ((0 : ℤ) + n) = ((i * (i - 1) / 2 : ℕ) : ℤ) := by
    have := Finset.sum_range_id_mul_two i
    simp only [zero_add]
    rw [← Nat.cast_sum]; congr 1; omega
  rw [h2] at h1
  have h3 : ∑ l ∈ s.1, ((l.val * G : ℕ) : ℤ) = (G : ℤ) * ∑ l ∈ s.1, (l.val : ℤ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_; push_cast; ring
  rw [h3]; push_cast
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) (by positivity)

theorem exists_perm_of_multiset_eq {n : ℕ} (f g : Fin n → ℤ) (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ π : Equiv.Perm (Fin n), g = f ∘ π := by
  rw [Fin.univ_val_map, Fin.univ_val_map] at h
  have hl : List.Perm (List.ofFn f) (List.ofFn g) := Multiset.coe_eq_coe.1 h
  have h1 : f ∘ Tuple.sort f = g ∘ Tuple.sort g := List.ofFn_injective <|
    (((Tuple.sort f).ofFn_comp_perm f).trans (hl.trans ((Tuple.sort g).ofFn_comp_perm g).symm)).eq_of_pairwise'
      (Tuple.monotone_sort f).sortedLE_ofFn.pairwise (Tuple.monotone_sort g).sortedLE_ofFn.pairwise
  refine ⟨(Tuple.sort g).symm.trans (Tuple.sort f), funext fun x => ?_⟩
  have := congrFun h1 ((Tuple.sort g).symm x)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
  simp only [Function.comp_apply, Equiv.trans_apply]
  exact this.symm

theorem mul_sub_id {R : Type} [CommRing R] {n : ℕ} (A B : Matrix (Fin n) (Fin n) R) (π : Equiv.Perm (Fin n)) :
    A * B.submatrix id π = (A * B).submatrix id π := by
  ext i j; simp [Matrix.mul_apply]

theorem deRhamBasis_comp_perm {n : ℕ} (ρ : LRep p n) (δ : Γ p) (w : Fin n → ℤ) (π : Equiv.Perm (Fin n))
    (h : PhiModuleTheory.T.DBs ρ δ w) : PhiModuleTheory.T.DBs ρ δ (w ∘ π) := by
  obtain ⟨U, M, o, e⟩ := h
  have hinv : M.val.submatrix id π * (M⁻¹).val.submatrix π id = 1 := by
    rw [Matrix.submatrix_mul_equiv, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.submatrix_id_id]
  refine ⟨U, ⟨_, _, hinv, mul_eq_one_comm.1 hinv⟩, o, fun g hg => ?_⟩
  have e1 := e g hg
  simp only
  have hd : (Matrix.diagonal fun l => G.fD p ((epsL g ^ (w ∘ π) l : (Qp p)ˣ) : Qp p)) =
      (Matrix.diagonal fun l => G.fD p ((epsL g ^ w l : (Qp p)ˣ) : Qp p)).submatrix π π := by
    rw [Matrix.submatrix_diagonal_equiv]; rfl
  rw [hd, show (M.val.submatrix id π).map (σDp g) = (M.val.map (σDp g)).submatrix id π from rfl,
    mul_assoc, Matrix.submatrix_mul_equiv, mul_sub_id, ← mul_assoc, e1]

def inverseEmbedding (E : PadicCoeffField p) (γ : Γ p) : Sg E := (γ⁻¹ : Γ p).toAlgHom.comp E.val

theorem cmp_self_sgOf (E : PadicCoeffField p) (γ : Γ p) : Cmp γ (inverseEmbedding E γ) := fun _ => rfl

theorem ht_uniq {n : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n} {γ : Γ p} {M M' : Multiset ℤ} (h : HasHT H ρ γ M)
    (h' : HasHT H ρ γ M') : M = M' := Multiset.ext.2 fun i => (h i).trans (h' i).symm

theorem deRhamBasis_linear_weights (hD : PhiModuleTheory.T.DeRhamBasisLaws p) {E : PadicCoeffField p} {m G : ℕ} (H : Subgroup (Γ p)) (ρ₀ : Γ p → GL (Fin m) (OE E))
    (lam : Sg E → Fin m → ℕ) (hR : DeR H (toL ρ₀))
    (hHT : ∀ (γ : Γ p) (σ : Sg E), (∀ a : E, γ (σ a) = a) →
      HasHT H (toL ρ₀) γ (Finset.univ.val.map fun l => (lam σ l : ℤ)))
    (hlam : ∀ σ, Finset.univ.val.map (lam σ) = Finset.univ.val.map fun i : Fin m => i.val * G) (δ : Γ p) :
    PhiModuleTheory.T.DBs (toL ρ₀) δ (fun l => ((l.val * G : ℕ) : ℤ)) := by
  obtain ⟨w, hw⟩ := ((hD.dR _ H _).1 hR).2 δ
  have h1 := PadicHodge.W.HasWeightEigenbasis₂.has (hD.hb _ _ δ w hw) hR.1
  have h2 := hHT δ (inverseEmbedding E δ) (fun a => by simp [inverseEmbedding])
  have h3 := ht_uniq h1 h2
  have h4 : (Finset.univ.val.map fun l => (lam (inverseEmbedding E δ) l : ℤ)) =
      Finset.univ.val.map fun l : Fin m => ((l.val * G : ℕ) : ℤ) := by
    have := congrArg (Multiset.map (fun k : ℕ => (k : ℤ))) (hlam (inverseEmbedding E δ))
    rw [Multiset.map_map, Multiset.map_map] at this
    exact this
  obtain ⟨π, hπ⟩ := exists_perm_of_multiset_eq w _ (h3.trans h4)
  rw [hπ]; exact deRhamBasis_comp_perm _ δ w π hw

end
end LinearWeightUniqueness
end PeriodModule
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace PeriodModule
namespace DerivationEvaluation
variable {p : ℕ} [Fact p.Prime] {E : Cf p}

noncomputable def evL (A : CompleteNoetherianLocalAlgebra E) (a : A.R) : (A.R →ₗ[OE E] Ql p) →ₗ[Ql p] Ql p where
  toFun D := D a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pt_sub (A : CompleteNoetherianLocalAlgebra E) (y : FramedDeformation.OPt A) (s : A.R) :
    y.pt (s - algebraMap (OE E) A.R (y s)) = 0 := by
  simp [FramedDeformation.OPt.pt]

theorem mem_top (A : CompleteNoetherianLocalAlgebra E) (J : Ideal A.R) (r k : ℕ) (σ : Fin r → A.R) (y : FramedDeformation.OPt A)
    (D : A.R →ₗ[OE E] Ql p)
    (hD : D ∈ PolarisedDeformation.Tan A (J ⊔ Ideal.span {x | ∃ i : Fin r, (i : ℕ) < k ∧
      x = σ i - algebraMap (OE E) A.R (y (σ i))}) y.pt)
    (hf : ∀ l : Fin r, k ≤ (l : ℕ) → D (σ l - algebraMap (OE E) A.R (y (σ l))) = 0) :
    D ∈ PolarisedDeformation.Tan A (J ⊔ Ideal.span (Set.range fun l => σ l - algebraMap (OE E) A.R (y (σ l)))) y.pt := by
  refine ⟨hD.1, fun a ha => ?_⟩
  have hgen : ∀ l : Fin r, D (σ l - algebraMap (OE E) A.R (y (σ l))) = 0 := by
    intro l
    by_cases hl : (l : ℕ) < k
    · exact hD.2 _ (Ideal.mem_sup_right (Ideal.subset_span ⟨l, hl, rfl⟩))
    · exact hf l (by omega)
  obtain ⟨j, hj, s, hs, rfl⟩ := Submodule.mem_sup.1 ha
  rw [map_add, hD.2 j (Ideal.mem_sup_left hj), zero_add]
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A.R).1 hs
  rw [map_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [smul_eq_mul, hD.1, hgen, pt_sub]
  simp

end DerivationEvaluation

open DerivationEvaluation in
theorem tanKk (p : ℕ) [Fact p.Prime] : TangentBoundFixedParameters p := by
  intro E _ A J r d σ y h k hk
  unfold FramedDeformation.TanLe at h ⊢
  have h1 := TangentFinrankBound.finrank_le_add
    (PolarisedDeformation.Tan A (J ⊔ Ideal.span {x | ∃ i : Fin r, (i : ℕ) < k ∧
      x = σ i - algebraMap (OE E) A.R (y (σ i))}) y.pt)
    (PolarisedDeformation.Tan A (J ⊔ Ideal.span (Set.range fun l => σ l - algebraMap (OE E) A.R (y (σ l)))) y.pt)
    (fun j : Fin (r - k) => evL A (σ ⟨k + j, by omega⟩ - algebraMap (OE E) A.R (y (σ ⟨k + j, by omega⟩))))
    (fun D hD hf => mem_top A J r k σ y D hD fun l hl => by
      have e : l = ⟨k + (l - k : ℕ), by omega⟩ := Fin.ext (by simp only; omega)
      have := hf ⟨l - k, by omega⟩
      rw [e]
      exact this)
  have h2 := TangentFinrankBound.tan_anti A (sup_le_sup_left (Ideal.span_mono (by
      rintro x ⟨i, -, rfl⟩
      exact ⟨i, rfl⟩) :
    Ideal.span {x | ∃ i : Fin r, (i : ℕ) < k ∧ x = σ i - algebraMap (OE E) A.R (y (σ i))} ≤
      Ideal.span (Set.range fun l => σ l - algebraMap (OE E) A.R (y (σ l)))) J) y.pt
  rw [inf_eq_right.2 h2] at h1
  omega

end PeriodModule
end
section

open scoped TensorProduct Matrix Classical
open PadicHodge

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def PerChrF : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (H : Subgroup (Γ p)) (f g : ℕ) (c : OE E)
  (ψ : Γ p → (OE E)ˣ) (β : Qp p) (w : Γ p → ℤ), Big H E → IsOpen (H : Set (Γ p)) → RDx H f → Crys H (chL ψ) →
  EichlerShimuraIwahori.HasFrobeniusMatrix H (chL ψ) f (Matrix.scalar (Fin 1) β) → (∀ δ, PhiModuleTheory.T.DBs (chL ψ) δ ![w δ]) → β * ((c : OE E) : Qp p) = 1 →
  ∀ z, IsTwistedInvariantPeriod p H ψ g z → BreuilKisin.aB (p := p) (OE E) c * (BreuilKisin.fB (p := p) (OE E))^[f] z = (p : BmaxPlusWithCoefficients p (OE E)) ^ (f * g) * z

def InvEps : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (H : Subgroup (Γ p)) (f : ℕ) [NeZero f]
  (ε : ZMod f → AinfWithCoefficients p (OE E)), Big H E → IsOpen (H : Set (Γ p)) → RDx H f → SemistableCompatibility.Eps E f ε →
  (∀ h ∈ H, ∀ j, (mσ _ h).R (ε j) = ε j) → ∀ b : BmaxPlusWithCoefficients p (OE E), (∀ h ∈ H, BreuilKisin.gB (OE E) h b = b) →
  ∃ (c : ℕ) (a : ZMod f → OE E), (p : BmaxPlusWithCoefficients p (OE E)) ^ c * b = ∑ j, rB p _ (ε j) * BreuilKisin.aB (p := p) (OE E) (a j)

def DeRhamOrderAdditivity : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E],
  (∃ u : BdRPlusWithCoefficients p (OE E), IsUnit u ∧ iota p _ (tB p (OE E)) = xiD p _ * u) ∧
  ∀ (σ : Sg E) (X Y : BdRPlusWithCoefficients p (OE E)) (a b : ℕ), ¬ xiD p (OE E) ^ (a + 1) ∣ eS E σ * X →
    ¬ xiD p (OE E) ^ (b + 1) ∣ eS E σ * Y → ¬ xiD p (OE E) ^ (a + b + 1) ∣ eS E σ * (X * Y)

def BaseDesc : Prop := ∀ (E E' : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] E'] (hE : E ≤ E')
  (H : Subgroup (Γ p)) (m g : ℕ) (IsB : Sg E → Prop) (kB : ℕ → Sg E → ℕ) (IsA : Γ p → Prop) (lo hi : Γ p → ℤ)
  (ρ : Γ p → GL (Fin m) (OE E)) (ρ' : Γ p → GL (Fin m) (OE E')) (η : ℕ → Γ p → (OE E)ˣ) (η' : ℕ → Γ p → (OE E')ˣ)
  (wt : Γ p → Fin m → ℤ) (ew : ℕ → Γ p → ℤ), Big H E → Rp H (fun h => (ρ h).val) →
  (∀ i, 1 ≤ i → i ≤ m → Rp H fun h => Matrix.diagonal fun _ : Fin 1 => ((η i h : (OE E)ˣ) : OE E)) →
  (∀ h ∈ H, (ρ' h).val = (ρ h).val.map (inc hE)) →
  (∀ i, ∀ h ∈ H, ((η' i h : (OE E')ˣ) : OE E') = inc hE ((η i h : (OE E)ˣ) : OE E)) →
  BasePointHypotheses H m g (fun σ' => IsB (σ'.comp (IntermediateField.inclusion hE)))
    (fun i σ' => kB i (σ'.comp (IntermediateField.inclusion hE))) IsA lo hi ρ' η' wt ew →
  BasePointHypotheses H m g IsB kB IsA lo hi ρ η wt ew

def BaseAsc : Prop := ∀ (E E' : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] E'] (hE : E ≤ E')
  (H : Subgroup (Γ p)) (m g : ℕ) (IsB : Sg E → Prop) (kB : ℕ → Sg E → ℕ) (IsA : Γ p → Prop) (lo hi : Γ p → ℤ)
  (ρ : Γ p → GL (Fin m) (OE E)) (ρ' : Γ p → GL (Fin m) (OE E')) (η : ℕ → Γ p → (OE E)ˣ) (η' : ℕ → Γ p → (OE E')ˣ)
  (wt : Γ p → Fin m → ℤ) (ew : ℕ → Γ p → ℤ), Big H E → Rp H (fun h => (ρ h).val) →
  (∀ i, 1 ≤ i → i ≤ m → Rp H fun h => Matrix.diagonal fun _ : Fin 1 => ((η i h : (OE E)ˣ) : OE E)) →
  (∀ h ∈ H, (ρ' h).val = (ρ h).val.map (inc hE)) →
  (∀ i, ∀ h ∈ H, ((η' i h : (OE E')ˣ) : OE E') = inc hE ((η i h : (OE E)ˣ) : OE E)) →
  BasePointHypotheses H m g IsB kB IsA lo hi ρ η wt ew →
  BasePointHypotheses H m g (fun σ' => IsB (σ'.comp (IntermediateField.inclusion hE)))
    (fun i σ' => kB i (σ'.comp (IntermediateField.inclusion hE))) IsA lo hi ρ' η' wt ew

end
end PeriodModule
end
section

open PadicHodge

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace PeriodDivisibilityCriterion
noncomputable section

theorem prime_pow_not_dvd {B : Type} [CommRing B] [IsDomain B] {x : B} (hx : Prime x) {a b : ℕ}
    {u v : B} (hu : ¬ x ^ (a + 1) ∣ u) (hv : ¬ x ^ (b + 1) ∣ v) : ¬ x ^ (a + b + 1) ∣ u * v := by
  rw [← emultiplicity_lt_iff_not_dvd] at hu hv ⊢
  rw [emultiplicity_mul hx]
  have hu' : emultiplicity x u ≤ (a : ℕ∞) := Order.le_of_lt_add_one (by exact_mod_cast hu)
  have hv' : emultiplicity x v ≤ (b : ℕ∞) := Order.le_of_lt_add_one (by exact_mod_cast hv)
  calc emultiplicity x u + emultiplicity x v ≤ (a : ℕ∞) + b := add_le_add hu' hv'
    _ < ((a + b + 1 : ℕ) : ℕ∞) := by rw [← Nat.cast_add]; exact_mod_cast Nat.lt_succ_self (a + b)

variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

theorem pow_dvd_projection_of_dvd_idempotent_mul (σ : Sg E) (n : ℕ) (X : BdRPlusWithCoefficients p (OE E)) (h : xiD p (OE E) ^ n ∣ eS E σ * X) :
    G.xiBdRPlus p ^ n ∣ G.piD σ X := by
  obtain ⟨c, hc⟩ := h
  have := congrArg (G.piD σ) hc
  simp only [map_mul, map_pow, G.deRhamProj_embeddingIdempotent, G.deRhamProj_xi] at this
  rw [if_pos trivial, one_mul] at this
  exact ⟨_, this⟩

theorem xiD_pow_dvd_eS_mul_iff (σ : Sg E) (n : ℕ) (X : BdRPlusWithCoefficients p (OE E)) :
    xiD p (OE E) ^ n ∣ eS E σ * X ↔ G.xiBdRPlus p ^ n ∣ G.piD σ X :=
  ⟨pow_dvd_projection_of_dvd_idempotent_mul σ n X, EmbeddingwiseDivisibility.xiD_pow_dvd_eS_mul_of_dvd σ n X⟩

end
end PeriodDivisibilityCriterion

theorem deRhamOrderAdditivity_holds (p : ℕ) [Fact p.Prime] : DeRhamOrderAdditivity p := by
  intro E _
  refine ⟨?_, fun σ X Y a b hX hY => ?_⟩
  · obtain ⟨u, hu⟩ := (associated_io_tB_xiD (integers_isCoefficientRing E)).symm
    refine ⟨(u : BdRPlusWithCoefficients p (OE E)), u.isUnit, ?_⟩
    rw [← coe_bmaxToDeRham_eq_iota (integers_isCoefficientRing E), ← hu]
  · rw [PeriodDivisibilityCriterion.xiD_pow_dvd_eS_mul_iff] at hX hY ⊢
    rw [map_mul]
    exact PeriodDivisibilityCriterion.prime_pow_not_dvd G.prime_xB hX hY
end PeriodModule
end
section

open scoped Matrix

namespace PeriodModule
namespace SubsetImageWeightSum
noncomputable section

theorem mem_img {m G : ℕ} (w : Fin m → ℕ) (hw : Finset.univ.val.map w = Finset.univ.val.map fun l : Fin m => l.val * G)
    (l : Fin m) : ∃ k : Fin m, w l = k.val * G := by
  have : w l ∈ Finset.univ.val.map w := Multiset.mem_map_of_mem _ (Finset.mem_univ_val l)
  rw [hw] at this
  obtain ⟨k, -, hk⟩ := Multiset.mem_map.1 this
  exact ⟨k, hk.symm⟩

theorem img_mem {m G : ℕ} (w : Fin m → ℕ) (hw : Finset.univ.val.map w = Finset.univ.val.map fun l : Fin m => l.val * G)
    (k : ℕ) (hk : k < m) : ∃ l, w l = k * G := by
  have : k * G ∈ Finset.univ.val.map w := by
    rw [hw]; exact Multiset.mem_map.2 ⟨⟨k, hk⟩, Finset.mem_univ_val _, rfl⟩
  obtain ⟨l', -, h⟩ := Multiset.mem_map.1 this
  exact ⟨l', h⟩

theorem inj_of {m G : ℕ} (hG : 0 < G) (w : Fin m → ℕ)
    (hw : Finset.univ.val.map w = Finset.univ.val.map fun l : Fin m => l.val * G) : Function.Injective w := by
  have hnd : (Finset.univ.val.map fun l : Fin m => l.val * G).Nodup :=
    Multiset.Nodup.map (fun a b h => Fin.ext (Nat.eq_of_mul_eq_mul_right hG h)) Finset.univ.nodup
  rw [← hw] at hnd
  exact Fintype.nodup_map_univ_iff_injective.1 hnd

theorem sum_small {m G i : ℕ} (hG : 0 < G) (w : Fin m → ℕ)
    (hw : Finset.univ.val.map w = Finset.univ.val.map fun l : Fin m => l.val * G) (hi : i ≤ m)
    (s : Finset (Fin m)) (hs : s.card = i) (hsm : ∀ l ∈ s, ∀ l' ∉ s, w l < w l') :
    ∑ l ∈ s, w l = G * (i * (i - 1) / 2) := by
  classical
  have hinj := inj_of hG w hw
  have hGi : Function.Injective fun k : ℕ => k * G := fun a b h => Nat.eq_of_mul_eq_mul_right hG h
  have himg : s.image w = (Finset.range i).image fun k => k * G := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨j, hj⟩ := mem_img w hw l
      rw [hj]
      refine Finset.mem_image.2 ⟨j.val, Finset.mem_range.2 ?_, rfl⟩
      by_contra hji
      have key : ∀ k, k < i → ∀ l', w l' = k * G → l' ∈ s := by
        intro k hk l' hl'
        by_contra hns
        have h1 := hsm l hl l' hns
        rw [hj, hl'] at h1
        have := Nat.lt_of_mul_lt_mul_right h1
        omega
      choose f hf using fun k : Fin i => img_mem w hw k.val (lt_of_lt_of_le k.2 hi)
      have hfs : ∀ k : Fin i, f k ∈ s.erase l := fun k => by
        refine Finset.mem_erase.2 ⟨fun e => ?_, key k k.2 (f k) (hf k)⟩
        have h2 := hf k
        rw [e, hj] at h2
        have := hGi h2
        have := k.2
        omega
      have hfi : Function.Injective f := fun a b h => by
        have := hf a; rw [h, hf b] at this; exact Fin.ext (hGi this).symm
      have h3 := Finset.card_le_card_of_injOn (s := Finset.univ) (t := s.erase l) f (fun k _ => hfs k)
        (fun a _ b _ h => hfi h)
      rw [Finset.card_univ, Fintype.card_fin, Finset.card_erase_of_mem hl, hs] at h3
      have : 1 ≤ i := by
        have := Finset.card_pos.2 ⟨l, hl⟩; omega
      omega
    · rw [Finset.card_image_of_injective _ hinj, hs, Finset.card_image_of_injective _ hGi, Finset.card_range]
  have e1 : ∑ l ∈ s, w l = ∑ v ∈ s.image w, v := (Finset.sum_image (f := fun v => v) fun a _ b _ h => hinj h).symm
  rw [e1, himg, Finset.sum_image (f := fun v => v) fun a _ b _ h => hGi h, ← Finset.sum_mul, Finset.sum_range_id,
    mul_comm]

end
end SubsetImageWeightSum
end PeriodModule
end
