import Gln.Reciprocity.RegularWeight.Heights.UnitaryReduction.CellsAndHeights
import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.GroupActions
import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.Statements
section
open NumberField Matrix
open scoped ComplexOrder
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLq GLa rationalToAdelicGL₅ prodGL atC absF finiteLatticeHeight IsTorsionFreeLevel)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUq UUa rationalToAdelicUnitary₂ unitaryProductLevel₂ unitaryLocalComponent reindexGL₃ ix4)
open IntegralDuality (IsUnitaryLevel standardHermitianForm)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps.UnitarySymmetricSpace₂
namespace UnitaryCellGeometry
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Rank]

def cosetRepresentative₂ (K : Subgroup (UUa E)) (σ : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicUnitary₂ E) K) : UUa E := Quotient.out (s := QuotientGroup.leftRel K) σ

def htLine (K : Subgroup (UUa E)) (ℓ : HermitianSpaceLine E) (σ : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicUnitary₂ E) K) (x : MajorantCell E) : ℝ :=
  archimedeanHeight x.1 (Projectivization.rep ℓ) * finiteLatticeHeight (cosetRepresentative₂ K σ).1 (Projectivization.rep ℓ)

variable {K : Subgroup (UUa E)}

theorem rep_mk (hK : K ≤ unitaryProductLevel₂ (fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)))) (h1 : HtAll) (g : UUa E) (v : UnitaryLift.EvenUnitaryIndex Rank.r → E) :
    finiteLatticeHeight (cosetRepresentative₂ K (IntegralDuality.cosMk (rationalToAdelicUnitary₂ E) K g)).1 v = finiteLatticeHeight g.1 v := by
  obtain ⟨k, hk, e⟩ := out_mul K g
  obtain ⟨-, -, -, a4, -⟩ := h1 E (UnitaryLift.EvenUnitaryIndex Rank.r)
  rw [cosetRepresentative₂, e]
  exact (a4 g.1 k.1 v (mem_prodGL_integral_of_mem_prodUU (hK hk))).1

theorem mem_of_smul {γ : UUq E} {σ σ' : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicUnitary₂ E) K} (h : γ • σ = σ') :
    (cosetRepresentative₂ K σ')⁻¹ * (rationalToAdelicUnitary₂ E γ * cosetRepresentative₂ K σ) ∈ K := by
  have e : IntegralDuality.cosMk (rationalToAdelicUnitary₂ E) K (cosetRepresentative₂ K σ') = IntegralDuality.cosMk (rationalToAdelicUnitary₂ E) K (rationalToAdelicUnitary₂ E γ * cosetRepresentative₂ K σ) := by
    rw [← smul_cos, cosetRepresentative₂, cosetRepresentative₂, cos_surj, cos_surj, h]
  exact QuotientGroup.eq.1 e

theorem ht_line (h1 : HtAll) (v : UnitaryLift.EvenUnitaryIndex Rank.r → E) (hv : v ≠ 0) (σ : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicUnitary₂ E) K) (x : MajorantCell E) :
    htLine K (Projectivization.mk E v hv) σ x = archimedeanHeight x.1 v * finiteLatticeHeight (cosetRepresentative₂ K σ).1 v := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep E v hv
  obtain ⟨-, -, a3, -⟩ := h1 E (UnitaryLift.EvenUnitaryIndex Rank.r)
  rw [show htLine K (Projectivization.mk E v hv) σ x = archimedeanHeight x.1 (Projectivization.mk E v hv).rep *
    finiteLatticeHeight (cosetRepresentative₂ K σ).1 (Projectivization.mk E v hv).rep from rfl, ← ha]
  exact a3 x.1 (cosetRepresentative₂ K σ).1 v a.val a.ne_zero

theorem ht_inv (hK : K ≤ unitaryProductLevel₂ (fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)))) (h1 : HtAll) (γ : UUq E) (ℓ : HermitianSpaceLine E)
    (σ : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicUnitary₂ E) K) (x : MajorantCell E) : htLine K (γ • ℓ) (γ • σ) (γ • x) = htLine K ℓ σ x := by
  obtain ⟨-, -, -, -, -, -, -, -, a9⟩ := h1 E (UnitaryLift.EvenUnitaryIndex Rank.r)
  have hv := Projectivization.rep_nonzero ℓ
  have hσ : γ • σ = IntegralDuality.cosMk (rationalToAdelicUnitary₂ E) K (rationalToAdelicUnitary₂ E γ * cosetRepresentative₂ K σ) := by rw [← smul_cos, cosetRepresentative₂, cos_surj]
  obtain ⟨hA, hF⟩ := a9 γ.1 x.1 (cosetRepresentative₂ K σ).1 (Projectivization.rep ℓ)
  conv_lhs => rw [← Projectivization.mk_rep ℓ]
  show htLine K (Projectivization.map _ _ (Projectivization.mk E _ hv)) _ _ = _
  rw [Projectivization.map_mk, ht_line h1, hσ, rep_mk hK h1]
  exact congrArg₂ (· * ·) hA hF

theorem prop_fin (hK : K ≤ unitaryProductLevel₂ (fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)))) (h3 : PropAll) (C : Set (MajorantCell E))
    (hC : IsCompact C) (σ σ' : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicUnitary₂ E) K) :
    {γ : UUq E | (∃ x ∈ C, γ • x ∈ C) ∧ γ • σ = σ'}.Finite := by
  have hC1 : IsCompact (Subtype.val '' C) := hC.image continuous_subtype_val
  have hpd : ∀ Q ∈ Subtype.val '' C, ∀ w, (Q w).PosDef := by
    rintro _ ⟨x, -, rfl⟩ w
    exact (x.2 w).1
  have hF := h3 E (UnitaryLift.EvenUnitaryIndex Rank.r) _ _ (cosetRepresentative₂ K σ).1 (cosetRepresentative₂ K σ').1 hC1 hC1 hpd hpd
  refine (hF.preimage Subtype.val_injective.injOn).subset ?_
  rintro γ ⟨⟨x, hx, hγx⟩, hγ⟩
  exact ⟨⟨x.1, ⟨x, hx, rfl⟩, ⟨γ • x, hγx, rfl⟩⟩, mem_prodGL_integral_of_mem_prodUU (hK (mem_of_smul hγ))⟩

theorem free_of (hK : K ≤ unitaryProductLevel₂ (fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)))) (h3 : PropAll) (hN : IsTorsionFreeLevel (rationalToAdelicUnitary₂ E) K)
    (γ : UUq E) (σ : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicUnitary₂ E) K) (x : MajorantCell E) (hσ : γ • σ = σ) (hx : γ • x = x) : γ = 1 := by
  let H : Subgroup (UUq E) := MulAction.stabilizer (UUq E) σ ⊓ MulAction.stabilizer (UUq E) x
  have hH : (H : Set (UUq E)).Finite := (prop_fin hK h3 {x} isCompact_singleton σ σ).subset fun δ hδ =>
    ⟨⟨x, rfl, Set.mem_singleton_iff.2 (Subgroup.mem_inf.1 hδ).2⟩, (Subgroup.mem_inf.1 hδ).1⟩
  have : Finite H := hH.to_subtype
  have hfo : IsOfFinOrder γ := H.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨γ, Subgroup.mem_inf.2 ⟨hσ, hx⟩⟩ : H))
  refine hN (cosetRepresentative₂ K σ) γ ?_ hfo
  have := mem_of_smul hσ
  rwa [← mul_assoc] at this

theorem core_of (h1 : HtAll) (h9 : UnitaryCoreCompactness) (hU : UnitaryLift.Unr E) (hL : IsUnitaryLevel K) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : Set (ArithmeticGroupCohomology.Top.Cos (rationalToAdelicUnitary₂ E) K × MajorantCell E), ArithmeticGroupCohomology.Top.Cpc C ∧
      ∀ σ x, (∀ ℓ, ε ≤ htLine K ℓ σ x) → (σ, x) ∈ ArithmeticGroupCohomology.Top.sat (UUq E) C := by
  obtain ⟨C, hC, s, hs⟩ := h9 E K hU hL ε hε
  refine ⟨{p | p.1 ∈ (IntegralDuality.cosMk (rationalToAdelicUnitary₂ E) K) '' (s : Set (UUa E)) ∧ p.2 ∈ C},
    ⟨(s.finite_toSet.image (IntegralDuality.cosMk (rationalToAdelicUnitary₂ E) K)).subset ?_, fun σ => ?_⟩, fun σ x hx => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hp.1
  · by_cases h : σ ∈ (IntegralDuality.cosMk (rationalToAdelicUnitary₂ E) K) '' (s : Set (UUa E))
    · convert hC using 1
      ext y
      simp only [Set.mem_ofPred_eq, h, true_and]
    · convert isCompact_empty
      ext y
      simp only [Set.mem_ofPred_eq, h, false_and, Set.mem_empty_iff_false]
  · obtain ⟨γ, hγ, y, hy, hyK⟩ := hs (cosetRepresentative₂ K σ) x fun v hv => by
      have := hx (Projectivization.mk E v hv)
      rwa [ht_line h1] at this
    refine ⟨γ, ⟨y, hy, ?_⟩, hγ⟩
    show IntegralDuality.cosMk (rationalToAdelicUnitary₂ E) K y = γ • σ
    rw [← cos_surj K σ, smul_cos]
    exact QuotientGroup.eq.2 hyK

theorem finite_lines_htLine_lt_one (h2 : NorthcottProperty) (σ : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicUnitary₂ E) K) (C : Set (MajorantCell E)) (hC : IsCompact C) :
    {ℓ : HermitianSpaceLine E | ∃ x ∈ C, htLine K ℓ σ x < 1}.Finite :=
  (h2 E (UnitaryLift.EvenUnitaryIndex Rank.r) (cosetRepresentative₂ K σ).1 (Subtype.val '' C) 1 (hC.image continuous_subtype_val)
    (by rintro _ ⟨x, -, rfl⟩ w; exact (x.2 w).1)).subset fun _ ⟨x, hx, h⟩ => ⟨x.1, ⟨x, hx, rfl⟩, h⟩

theorem small_of (h7 : SmallU) (σ : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicUnitary₂ E) K) (x : MajorantCell E) :
    (IntegralDuality.unitaryIsotropicSubspaces E (MonoidHom.id (UUq E))).spanDownwardFamily.mem {ℓ | htLine K ℓ σ x < 1} :=
  mem_unitaryIsotropicSubspaces_of_hermS_eq_zero fun _ hℓ _ hℓ' => (h7 E).1 x (cosetRepresentative₂ K σ) _ _ hℓ hℓ'

theorem pos_of (h1 : HtAll) (ℓ : HermitianSpaceLine E) (σ : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicUnitary₂ E) K) (x : MajorantCell E) : 0 < htLine K ℓ σ x := by
  obtain ⟨a1, a2, -⟩ := h1 E (UnitaryLift.EvenUnitaryIndex Rank.r)
  exact mul_pos (a1 x.1 _ (fun w => (x.2 w).1) (Projectivization.rep_nonzero ℓ))
    (a2 (cosetRepresentative₂ K σ).1 _ (Projectivization.rep_nonzero ℓ))

theorem cont_of (h1 : HtAll) (ℓ : HermitianSpaceLine E) (σ : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicUnitary₂ E) K) : Continuous (htLine K ℓ σ) := by
  obtain ⟨-, -, -, -, -, a6, -⟩ := h1 E (UnitaryLift.EvenUnitaryIndex Rank.r)
  exact ((a6 _).comp continuous_subtype_val).mul continuous_const

theorem shift_of (hK : K ≤ unitaryProductLevel₂ (fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)))) (h1 : HtAll) (h : UUa E) :
    ∃ c : ℝ, 0 < c ∧ ∀ ℓ g x, htLine K ℓ (IntegralDuality.cosMk (rationalToAdelicUnitary₂ E) K (g * h)) x ≤ c * htLine K ℓ (IntegralDuality.cosMk (rationalToAdelicUnitary₂ E) K g) x := by
  obtain ⟨a1, -, -, -, a5, -⟩ := h1 E (UnitaryLift.EvenUnitaryIndex Rank.r)
  obtain ⟨c, hc, hb⟩ := a5 h.1
  refine ⟨c, hc, fun ℓ g x => ?_⟩
  have hA := (a1 x.1 _ (fun w => (x.2 w).1) (Projectivization.rep_nonzero ℓ)).le
  show archimedeanHeight x.1 ℓ.rep * finiteLatticeHeight (cosetRepresentative₂ K _).1 ℓ.rep ≤ c * (archimedeanHeight x.1 ℓ.rep * finiteLatticeHeight (cosetRepresentative₂ K _).1 ℓ.rep)
  rw [rep_mk hK h1, rep_mk hK h1]
  calc _ ≤ archimedeanHeight x.1 ℓ.rep * (c * finiteLatticeHeight g.1 ℓ.rep) := mul_le_mul_of_nonneg_left (hb g.1 _) hA
    _ = _ := by ring

end UnitaryCellGeometry
end UnitaryCusps.UnitarySymmetricSpace₂
end
end
section
open NumberField Matrix
open scoped ComplexOrder
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLq GLa rationalToAdelicGL₅ prodGL atC absF finiteLatticeHeight IsTorsionFreeLevel)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUq UUa rationalToAdelicUnitary₂ unitaryProductLevel₂ unitaryLocalComponent reindexGL₃ ix4)
open IntegralDuality (IsUnitaryLevel standardHermitianForm)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps.UnitarySymmetricSpace₂
namespace UnitaryCellGeometry

theorem conv_inter {D ι : Type} {r : ℕ} {φ : D → Fin r → ℝ} (hinj : Function.Injective φ) (A : Finset ι)
    (hA : A.Nonempty) (S : ι → Set D) (hS : ∀ i ∈ A, Convex ℝ (φ '' S i)) :
    Convex ℝ (φ '' {x | ∀ i ∈ A, x ∈ S i}) := by
  rw [convex_iff_segment_subset]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ z hz
  obtain ⟨i0, hi0⟩ := hA
  obtain ⟨q, -, rfl⟩ := (hS i0 hi0).segment_subset ⟨x, hx i0 hi0, rfl⟩ ⟨y, hy i0 hi0, rfl⟩ hz
  refine ⟨q, fun i hi => ?_, rfl⟩
  obtain ⟨q', hq', e⟩ := (hS i hi).segment_subset ⟨x, hx i hi, rfl⟩ ⟨y, hy i hi, rfl⟩ hz
  exact hinj e ▸ hq'

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Rank] {K : Subgroup (UUa E)}

theorem elim_eq (u : UnitaryLift.EvenUnitaryIndex Rank.r → E) (h : ∀ i, u (Sum.inr i) = 0) :
    u = Sum.elim (fun i => u (Sum.inl i)) 0 := by
  funext j
  rcases j with j | j
  · rfl
  · exact h j

theorem rep_mem_sub (ℓ : Projectivization E (UnitaryLift.EvenUnitaryIndex Rank.r → E)) : ℓ.rep ∈ ℓ.submodule := by
  rw [Projectivization.submodule_eq]
  exact Submodule.mem_span_singleton_self _

theorem hermitianSpaceLine_rep_mem_span {A : Set (HermitianSpaceLine E)} {ℓ : HermitianSpaceLine E} (h : ℓ ∈ A) : Projectivization.rep ℓ ∈ IntegralDuality.spn A :=
  (le_biSup (fun ℓ : HermitianSpaceLine E => ℓ.sub) h) (rep_mem_sub ℓ)

theorem ht_move (h1 : HtAll) (γ : UUq E) (ℓ : HermitianSpaceLine E) (σ : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicUnitary₂ E) K) (x : MajorantCell E) :
    htLine K ℓ σ x = archimedeanHeight (γ • x).1 (UnitaryLift.mat γ *ᵥ Projectivization.rep ℓ) * finiteLatticeHeight (cosetRepresentative₂ K σ).1 (Projectivization.rep ℓ) := by
  obtain ⟨-, -, -, -, -, -, -, -, a9⟩ := h1 E (UnitaryLift.EvenUnitaryIndex Rank.r)
  rw [show (γ • x).1 = fun w => congruenceByInverse (atC w γ.1) (x.1 w) from rfl, (a9 γ.1 x.1 (cosetRepresentative₂ K σ).1 _).1]
  rfl

theorem meet_of (h1 : HtAll) (h7 : SmallU) (h8 : UnitaryConvexity) (σ : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicUnitary₂ E) K) (ε : ℝ) (hε : 0 < ε)
    (A : Finset (HermitianSpaceLine E)) (hA : (IntegralDuality.unitaryIsotropicSubspaces E (MonoidHom.id (UUq E))).spanDownwardFamily.mem (A : Set (HermitianSpaceLine E))) :
    ∃ x : MajorantCell E, ∀ ℓ ∈ A, htLine K ℓ σ x < ε := by
  classical
  obtain ⟨-, a2, -⟩ := h1 E (UnitaryLift.EvenUnitaryIndex Rank.r)
  obtain ⟨γ, hγ⟩ := (h7 E).2 (IntegralDuality.spn (A : Set (HermitianSpaceLine E))) hA
  obtain ⟨r, φ, -, hc⟩ := h8 E
  have hF : ∀ ℓ : HermitianSpaceLine E, 0 < finiteLatticeHeight (cosetRepresentative₂ K σ).1 (Projectivization.rep ℓ) := fun ℓ =>
    a2 _ _ (Projectivization.rep_nonzero ℓ)
  have hM : 0 < ∑ ℓ ∈ A, finiteLatticeHeight (cosetRepresentative₂ K σ).1 (Projectivization.rep ℓ) + 1 :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun ℓ _ => (hF ℓ).le) one_pos
  have hle : ∀ ℓ ∈ A, finiteLatticeHeight (cosetRepresentative₂ K σ).1 (Projectivization.rep ℓ) ≤
      ∑ ℓ ∈ A, finiteLatticeHeight (cosetRepresentative₂ K σ).1 (Projectivization.rep ℓ) + 1 := fun ℓ hℓ =>
    (Finset.single_le_sum (fun ℓ _ => (hF ℓ).le) hℓ).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨Q, hQ⟩ := (hc _ (div_pos hε hM)).2 (A.image fun ℓ i => (UnitaryLift.mat γ *ᵥ Projectivization.rep ℓ) (Sum.inl i))
  refine ⟨γ⁻¹ • Q, fun ℓ hℓ => ?_⟩
  have hs := hQ _ (Finset.mem_image_of_mem _ hℓ)
  rw [← elim_eq _ (hγ _ (hermitianSpaceLine_rep_mem_span hℓ))] at hs
  rw [ht_move h1 γ, smul_inv_smul]
  calc _ < _ * finiteLatticeHeight (cosetRepresentative₂ K σ).1 (Projectivization.rep ℓ) := mul_lt_mul_of_pos_right hs (hF ℓ)
    _ ≤ _ * (∑ ℓ ∈ A, finiteLatticeHeight (cosetRepresentative₂ K σ).1 (Projectivization.rep ℓ) + 1) :=
      mul_le_mul_of_nonneg_left (hle ℓ hℓ) (div_pos hε hM).le
    _ = ε := div_mul_cancel₀ ε hM.ne'

theorem conv_of (h1 : HtAll) (h6 : OrientationUnitary) (h7 : SmallU) (h8 : UnitaryConvexity) (σ : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicUnitary₂ E) K) (ε : ℝ) (hε : 0 < ε)
    (A : Finset (HermitianSpaceLine E)) (hne : A.Nonempty) (hA : (IntegralDuality.unitaryIsotropicSubspaces E (MonoidHom.id (UUq E))).spanDownwardFamily.mem (A : Set (HermitianSpaceLine E)))
    (C : Set (MajorantCell E)) (hC : IsCompact C) (hCU : C ⊆ {x | ∀ ℓ ∈ A, htLine K ℓ σ x < ε}) :
    ArithmeticGroupCohomology.Top.StarHull {x | ∀ ℓ ∈ A, htLine K ℓ σ x < ε} C := by
  have := (h6 E).1
  obtain ⟨-, a2, -⟩ := h1 E (UnitaryLift.EvenUnitaryIndex Rank.r)
  obtain ⟨γ, hγ⟩ := (h7 E).2 (IntegralDuality.spn (A : Set (HermitianSpaceLine E))) hA
  obtain ⟨r, φ, hφ, hc⟩ := h8 E
  have hF : ∀ ℓ : HermitianSpaceLine E, 0 < finiteLatticeHeight (cosetRepresentative₂ K σ).1 (Projectivization.rep ℓ) := fun ℓ =>
    a2 _ _ (Projectivization.rep_nonzero ℓ)
  have hU : {x | ∀ ℓ ∈ A, htLine K ℓ σ x < ε} = {x : MajorantCell E | ∀ ℓ ∈ A, x ∈ (fun y => γ • y) ⁻¹'
      {Q : MajorantCell E | archimedeanHeight Q.1 (Sum.elim (fun i => (UnitaryLift.mat γ *ᵥ Projectivization.rep ℓ) (Sum.inl i)) 0) <
        ε / finiteLatticeHeight (cosetRepresentative₂ K σ).1 (Projectivization.rep ℓ)}} := by
    ext x
    refine forall₂_congr fun ℓ hℓ => ?_
    show _ ↔ archimedeanHeight (γ • x).1 (Sum.elim (fun i => (UnitaryLift.mat γ *ᵥ Projectivization.rep ℓ) (Sum.inl i)) 0) <
        ε / finiteLatticeHeight (cosetRepresentative₂ K σ).1 (Projectivization.rep ℓ)
    rw [lt_div_iff₀ (hF ℓ), ← elim_eq _ (hγ _ (hermitianSpaceLine_rep_mem_span hℓ)), ht_move h1 γ]
  obtain ⟨x0, hx0⟩ := meet_of h1 h7 h8 σ ε hε A hA
  rw [hU] at hCU ⊢
  refine starHull_of (φ := φ ∘ fun y => γ • y) (hφ.comp (Homeomorph.smul γ).isEmbedding) ?_ ⟨x0, ?_⟩ hC hCU
  · refine conv_inter (hφ.injective.comp (MulAction.injective γ)) A hne _ fun ℓ _ => ?_
    rw [Set.image_comp, Set.image_preimage_eq _ (MulAction.surjective γ)]
    exact (hc _ (div_pos hε (hF ℓ))).1 _
  · rw [← hU]
    exact hx0

end UnitaryCellGeometry
end UnitaryCusps.UnitarySymmetricSpace₂
end
end
section
open NumberField Matrix
open scoped ComplexOrder
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLq GLa rationalToAdelicGL₅ prodGL atC absF finiteLatticeHeight IsTorsionFreeLevel)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUq UUa rationalToAdelicUnitary₂ unitaryProductLevel₂)
open IntegralDuality (IsUnitaryLevel standardHermitianForm)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps.UnitarySymmetricSpace₂
namespace UnitaryCellGeometry
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Rank] {K : Subgroup (UUa E)}

def unitaryGeometricDatum (h1 : HtAll) (h2 : NorthcottProperty) (h3 : PropAll) (h4 : CntAll) (h5 : UnitaryCellProperty) (h6 : OrientationUnitary) (h7 : SmallU) (h8 : UnitaryConvexity)
    (h9 : UnitaryCoreCompactness) (hU : UnitaryLift.Unr E) (hL : IsUnitaryLevel K) (hN : IsTorsionFreeLevel (rationalToAdelicUnitary₂ E) K) :
    IntegralDuality.HoroballGeometricDatum (ArithmeticGroupCohomology.Top.Cos (rationalToAdelicUnitary₂ E) K) (IntegralDuality.unitaryIsotropicSubspaces E (MonoidHom.id (UUq E))).spanDownwardFamily
      (2 * Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP E)) where
  D := MajorantCell E
  top := inferInstance
  act := actU
  nice :=
    { cts := (h6 E).1
      cell := h5 E
      ori := (h6 E).2
      cnt := h4.2 E K hL
      prop := fun C hC σ σ' => prop_fin hL.1 h3 C hC σ σ'
      free := fun γ σ x hσ hx => free_of hL.1 h3 hN γ σ x hσ hx }
  ne := ⟨Projectivization.mk E (Pi.single (Sum.inl ⟨0, Rank.pos⟩) 1) (by simp)⟩
  ht := htLine K
  pos := pos_of h1
  cont := cont_of h1
  inv := ht_inv hL.1 h1
  locallyFiniteHeight := finite_lines_htLine_lt_one h2
  small := small_of h7
  meet σ ε hε A hA := meet_of h1 h7 h8 σ ε hε A hA
  conv σ ε hε A hne hA C hC hCU := conv_of h1 h6 h7 h8 σ ε hε A hne hA C hC hCU
  core ε hε := core_of h1 h9 hU hL ε hε

end UnitaryCellGeometry

theorem unitaryGeometricData_of_components (h1 : HtAll) (h2 : NorthcottProperty) (h3 : PropAll) (h4 : CntAll) (h5 : UnitaryCellProperty) (h6 : OrientationUnitary) (h7 : SmallU)
    (h8 : UnitaryConvexity) (h9 : UnitaryCoreCompactness) : IntegralDuality.UnitaryGeometricData := by
  intro _ E _ _ _ K hU hL hN
  exact ⟨UnitaryCellGeometry.unitaryGeometricDatum h1 h2 h3 h4 h5 h6 h7 h8 h9 hU hL hN, fun h => UnitaryCellGeometry.shift_of hL.1 h1 h⟩

end UnitaryCusps.UnitarySymmetricSpace₂
end
end
section
open NumberField Matrix
open ArithmeticGroupCohomology (GLq GLa rationalToAdelicGL₅ prodGL atC finiteLatticeHeight)
open UnitaryCusps.UnitarySymmetricSpace₂
open scoped LinearAlgebra.Projectivization
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps.HeightOnCosets
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem quad_smul {ι : Type} [Fintype ι] (c : ℝ) (Q : Matrix ι ι ℂ) (u : ι → ℂ) :
    (star u ⬝ᵥ (((c : ℂ) • Q) *ᵥ u)).re = c * (star u ⬝ᵥ (Q *ᵥ u)).re := by
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
theorem archimedeanHeight_smul {ι : Type} [Fintype ι] (c : ℝ) (Q : AutomorphicRepresentationsGL.CP E → Matrix ι ι ℂ) (v : ι → E) :
    archimedeanHeight (fun w => (c : ℂ) • Q w) v = c ^ Fintype.card (AutomorphicRepresentationsGL.CP E) * archimedeanHeight Q v := by
  simp only [archimedeanHeight, quad_smul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
theorem archimedeanHeight_act (hH : HtAll) {N : ℕ} (γ : GLq E N) (x : PosDefHermitianCell E N) (v : Fin N → E) :
    archimedeanHeight (γ • x).1 (γ.val *ᵥ v) = actionNormalisingFactor γ ^ Fintype.card (AutomorphicRepresentationsGL.CP E) * archimedeanHeight x.1 v := by
  have e : (γ • x).1 = fun w => (actionNormalisingFactor γ : ℂ) • congruenceByInverse (atC w γ) (x.1 w) := funext fun w => posDefHermitianCell_smul_val γ x w
  rw [e, archimedeanHeight_smul, ((hH E (Fin N)).2.2.2.2.2.2.2.2 γ x.1 1 v).1]
theorem fac_det (hH : HtAll) {N : ℕ} (γ : GLq E N) :
    actionNormalisingFactor γ ^ Fintype.card (AutomorphicRepresentationsGL.CP E) * detF (rationalToFiniteAdelic γ) ^ (N : ℝ)⁻¹ = 1 := by
  have h8 := (hH E (Fin N)).2.2.2.2.2.2.2.1 γ
  have ha := archimedeanDetNormSq_pos γ
  have hd : detF (rationalToFiniteAdelic γ) = (archimedeanDetNormSq γ)⁻¹ := eq_inv_of_mul_eq_one_left h8
  rw [hd, actionNormalisingFactor]
  rcases Nat.eq_zero_or_pos (Fintype.card (AutomorphicRepresentationsGL.CP E)) with h | h
  · have : archimedeanDetNormSq γ = 1 := by
      have := Fintype.card_eq_zero_iff.1 h
      simp [archimedeanDetNormSq]
    simp [this, h]
  · rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le, Real.inv_rpow ha.le, ← Real.rpow_neg ha.le,
      ← Real.rpow_add ha]
    have : ((N : ℝ) * (Fintype.card (AutomorphicRepresentationsGL.CP E) : ℝ))⁻¹ * (Fintype.card (AutomorphicRepresentationsGL.CP E) : ℝ) + -(N : ℝ)⁻¹ = 0 := by
      have hc : (Fintype.card (AutomorphicRepresentationsGL.CP E) : ℝ) ≠ 0 := by exact_mod_cast h.ne'
      rw [mul_inv, mul_assoc, inv_mul_cancel₀ hc, mul_one, add_neg_cancel]
    rw [this, Real.rpow_zero]
theorem normalizedHeightGL_scale (hH : HtAll) {N : ℕ} (x : PosDefHermitianCell E N) (g : GLa E N) (v : Fin N → E) {c : E} (hc : c ≠ 0) :
    normalizedHeightGL x g (c • v) = normalizedHeightGL x g v := by
  simp only [normalizedHeightGL]; rw [(hH E (Fin N)).2.2.1 x.1 g v c hc]
theorem normalizedHeightGL_mulK (hH : HtAll) {N : ℕ} (x : PosDefHermitianCell E N) (g k : GLa E N) (v : Fin N → E)
    (hk : k ∈ prodGL (fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin N))) : normalizedHeightGL x (g * k) v = normalizedHeightGL x g v := by
  obtain ⟨h1, h2⟩ := (hH E (Fin N)).2.2.2.1 g k v hk
  simp only [normalizedHeightGL, h1, ((hH E (Fin N)).2.2.2.2.2.2.1 g k).2, h2, mul_one]
theorem finite_det_norm_pos_of_heights (hH : HtAll) {N : ℕ} (g : GLa E N) : 0 < detF g := ((hH E (Fin N)).2.2.2.2.2.2.1 g g).1
theorem normalizedHeightGL_pos (hH : HtAll) {N : ℕ} (x : PosDefHermitianCell E N) (g : GLa E N) {v : Fin N → E} (hv : v ≠ 0) :
    0 < normalizedHeightGL x g v :=
  mul_pos (mul_pos ((hH E (Fin N)).1 x.1 v x.2.1 hv) ((hH E (Fin N)).2.1 g v hv))
    (Real.rpow_pos_of_pos (finite_det_norm_pos_of_heights hH g) _)
theorem normalizedHeightGL_act (hH : HtAll) {N : ℕ} (γ : GLq E N) (x : PosDefHermitianCell E N) (g : GLa E N) (v : Fin N → E) :
    normalizedHeightGL (γ • x) (rationalToFiniteAdelic γ * g) (γ.val *ᵥ v) = normalizedHeightGL x g v := by
  have hF := ((hH E (Fin N)).2.2.2.2.2.2.2.2 γ x.1 g v).2
  have hD := (hH E (Fin N)).2.2.2.2.2.2.1 (rationalToFiniteAdelic γ) g
  simp only [normalizedHeightGL]
  rw [archimedeanHeight_act hH, hF, hD.2, Real.mul_rpow hD.1.le (finite_det_norm_pos_of_heights hH g).le]
  linear_combination (archimedeanHeight x.1 v * finiteLatticeHeight g v * detF g ^ (N : ℝ)⁻¹) * fac_det hH γ
theorem stdRep_apply {N : ℕ} (γ : GLq E N) (v : Fin N → E) : IntegralDuality.stdRep E (Fin N) γ v = γ.val *ᵥ v := rfl
theorem smul_line {N : ℕ} (γ : GLq E N) (ℓ : IntegralDuality.RepresentationLines (IntegralDuality.stdRep E (Fin N))) (v : Fin N → E) (hv : v ≠ 0)
    (hl : Projectivization.mk E v hv = ℓ) (hv' : γ.val *ᵥ v ≠ 0) : γ • ℓ = Projectivization.mk E (γ.val *ᵥ v) hv' := by
  subst hl
  show Projectivization.map _ _ _ = _
  rw [Projectivization.map_mk]; rfl
def htCos {N : ℕ} (K : Subgroup (GLa E N)) (ℓ : ℙ E (Fin N → E)) (σ : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicGL₅ E N) K) (x : PosDefHermitianCell E N) : ℝ :=
  normalizedHeightGL x (Quotient.out (s := QuotientGroup.leftRel K) σ) ℓ.rep
theorem htCos_eq (hH : HtAll) {N : ℕ} {K : Subgroup (GLa E N)} (hK : K ≤ prodGL (fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin N)))
    (ℓ : ℙ E (Fin N → E)) (σ : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicGL₅ E N) K) (x : PosDefHermitianCell E N) (g : GLa E N)
    (hg : (QuotientGroup.mk g : GLa E N ⧸ K) = σ) (v : Fin N → E) (hv : v ≠ 0)
    (hl : Projectivization.mk E v hv = ℓ) : htCos K ℓ σ x = normalizedHeightGL x g v := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep E v hv
  have hk : g⁻¹ * Quotient.out (s := QuotientGroup.leftRel K) σ ∈ K :=
    QuotientGroup.eq.1 (hg.trans (QuotientGroup.out_eq' σ).symm)
  have e : Quotient.out (s := QuotientGroup.leftRel K) σ = g * (g⁻¹ * Quotient.out (s := QuotientGroup.leftRel K) σ) := by
    group
  subst hl
  rw [htCos, e, normalizedHeightGL_mulK hH _ _ _ _ (hK hk), ← ha, Units.smul_def, normalizedHeightGL_scale hH _ _ _ a.ne_zero]
def mvLast {n : ℕ} (f : (Fin (n + 1) → E) →ₗ[E] E) (j : Fin (n + 1)) : (Fin (n + 1) → E) →ₗ[E] (Fin (n + 1) → E) :=
  LinearMap.pi fun i => if i = Fin.last n then f else LinearMap.proj (Equiv.swap j (Fin.last n) i)
theorem mvLast_apply {n : ℕ} (f : (Fin (n + 1) → E) →ₗ[E] E) (j : Fin (n + 1)) (v : Fin (n + 1) → E) (i : Fin (n + 1)) :
    mvLast f j v i = if i = Fin.last n then f v else v (Equiv.swap j (Fin.last n) i) := by
  simp only [mvLast, LinearMap.pi_apply]
  split_ifs <;> rfl
theorem mvLast_inj {n : ℕ} (f : (Fin (n + 1) → E) →ₗ[E] E) (j : Fin (n + 1)) (hj : f (Pi.single j 1) ≠ 0) :
    Function.Injective (mvLast f j) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have h0 : ∀ k, k ≠ j → v k = 0 := fun k hk => by
    have := congrFun hv (Equiv.swap j (Fin.last n) k)
    rw [mvLast_apply, if_neg, Equiv.swap_apply_self] at this
    · exact this
    · intro h
      apply hk
      have := congrArg (Equiv.swap j (Fin.last n)) h
      rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
  have hv' : v = v j • Pi.single j 1 := funext fun k => by
    by_cases hk : k = j
    · subst hk; simp
    · simp [h0 k hk, hk]
  have hf := congrFun hv (Fin.last n)
  rw [mvLast_apply, if_pos rfl, hv', map_smul, smul_eq_mul] at hf
  have hvj : v j = 0 := (mul_eq_zero.1 hf).resolve_right hj
  rw [hv', hvj, zero_smul]
theorem move_last {n : ℕ} (W : Submodule E (Fin (n + 1) → E)) (hW : W ≠ ⊤) :
    ∃ γ : GLq E (n + 1), ∀ v ∈ W, (γ.val *ᵥ v) (Fin.last n) = 0 := by
  obtain ⟨f, hf0, hWf⟩ := Submodule.exists_le_ker_of_lt_top W (lt_top_iff_ne_top.2 hW)
  obtain ⟨j, hj⟩ : ∃ j, f (Pi.single j 1) ≠ 0 := by
    by_contra h
    push Not at h
    exact hf0 ((Pi.basisFun E (Fin (n + 1))).ext fun i => by simp [h i])
  let e := LinearEquiv.ofInjectiveEndo (mvLast f j) (mvLast_inj f j hj)
  let γ : GLq E (n + 1) := ⟨LinearMap.toMatrix' e.toLinearMap, LinearMap.toMatrix' e.symm.toLinearMap,
    by rw [← LinearMap.toMatrix'_comp]; simp, by rw [← LinearMap.toMatrix'_comp]; simp⟩
  refine ⟨γ, fun v hv => ?_⟩
  show (LinearMap.toMatrix' e.toLinearMap *ᵥ v) (Fin.last n) = 0
  rw [LinearMap.toMatrix'_mulVec]
  show mvLast f j v (Fin.last n) = 0
  rw [mvLast_apply, if_pos rfl]
  exact hWf hv
end UnitaryCusps.HeightOnCosets
end
end
section
open NumberField Matrix
open ArithmeticGroupCohomology (GLq GLa rationalToAdelicGL₅ prodGL atC finiteLatticeHeight IsTorsionFreeLevel)
open UnitaryCusps.UnitarySymmetricSpace₂
open scoped ComplexOrder
open scoped LinearAlgebra.Projectivization
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps.HeightOnCosets
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem mk_smul {N : ℕ} {K : Subgroup (GLa E N)} (γ : GLq E N) (σ : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicGL₅ E N) K) :
    γ • σ = (QuotientGroup.mk (rationalToFiniteAdelic γ * Quotient.out (s := QuotientGroup.leftRel K) σ) : GLa E N ⧸ K) := by
  conv_lhs => rw [← QuotientGroup.out_eq' σ]
  rfl
theorem mulVec_ne {N : ℕ} (γ : GLq E N) {v : Fin N → E} (hv : v ≠ 0) : γ.val *ᵥ v ≠ 0 := fun h => hv (by
  have := congrArg ((γ⁻¹).val *ᵥ ·) h
  simpa [Matrix.mulVec_mulVec] using this)
variable (hH : HtAll) {N : ℕ} {K : Subgroup (GLa E N)}
include hH
theorem htCos_pos (ℓ : ℙ E (Fin N → E)) (σ : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicGL₅ E N) K) (x : PosDefHermitianCell E N) : 0 < htCos K ℓ σ x :=
  normalizedHeightGL_pos hH _ _ ℓ.rep_nonzero
theorem htCos_cont (ℓ : ℙ E (Fin N → E)) (σ : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicGL₅ E N) K) : Continuous (htCos K ℓ σ) :=
  ((((hH E (Fin N)).2.2.2.2.2.1 ℓ.rep).comp continuous_subtype_val).mul continuous_const).mul continuous_const
theorem htCos_inv (hK : K ≤ prodGL (fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin N))) (γ : GLq E N) (ℓ : IntegralDuality.RepresentationLines (IntegralDuality.stdRep E (Fin N)))
    (σ : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicGL₅ E N) K) (x : PosDefHermitianCell E N) : htCos K (γ • ℓ) (γ • σ) (γ • x) = htCos K ℓ σ x := by
  have hv := mulVec_ne γ (Projectivization.rep_nonzero (ℓ : ℙ E (Fin N → E)))
  rw [htCos_eq hH hK (γ • ℓ) (γ • σ) (γ • x) (rationalToFiniteAdelic γ * Quotient.out (s := QuotientGroup.leftRel K) σ) ?_ _ hv ?_,
    normalizedHeightGL_act hH]
  · rfl
  · exact (mk_smul γ σ).symm
  · exact (smul_line γ ℓ _ _ (Projectivization.mk_rep _) hv).symm
theorem finite_lines_htCos_lt_one (hL : NorthcottProperty) (σ : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicGL₅ E N) K) (C : Set (PosDefHermitianCell E N)) (hC : IsCompact C) :
    {ℓ : ℙ E (Fin N → E) | ∃ x ∈ C, htCos K ℓ σ x < 1}.Finite := by
  set g := Quotient.out (s := QuotientGroup.leftRel K) σ
  have hd : 0 < detF g ^ (N : ℝ)⁻¹ := Real.rpow_pos_of_pos (finite_det_norm_pos_of_heights hH g) _
  refine (hL E (Fin N) g (Subtype.val '' C) (1 / detF g ^ (N : ℝ)⁻¹) (hC.image continuous_subtype_val)
    (by rintro _ ⟨x, _, rfl⟩; exact x.2.1)).subset fun ℓ ⟨x, hx, h⟩ => ⟨x.1, ⟨x, hx, rfl⟩, ?_⟩
  rw [lt_div_iff₀ hd]
  exact h
theorem htCos_small (hS : SmallG) (hN : 0 < N) (σ : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicGL₅ E N) K) (x : PosDefHermitianCell E N) :
    IntegralDuality.spn {ℓ : IntegralDuality.RepresentationLines (IntegralDuality.stdRep E (Fin N)) | htCos K ℓ σ x < 1} ≠ ⊤ := by
  refine ne_top_of_le_ne_top (hS E N x (Quotient.out (s := QuotientGroup.leftRel K) σ) hN) (iSup₂_le fun ℓ hℓ => ?_)
  rw [IntegralDuality.RepresentationLines.sub]
  exact (Projectivization.submodule_eq (K := E) (V := Fin N → E) ℓ).le.trans
    (Submodule.span_mono (Set.singleton_subset_iff.2 hℓ))
theorem htCos_shift (hK : K ≤ prodGL (fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin N))) (h : GLa E N) : ∃ c : ℝ, 0 < c ∧
    ∀ (ℓ : ℙ E (Fin N → E)) (g : GLa E N) (x : PosDefHermitianCell E N),
      htCos K ℓ (QuotientGroup.mk (g * h)) x ≤ c * htCos K ℓ (QuotientGroup.mk g) x := by
  obtain ⟨c, hc, hF⟩ := (hH E (Fin N)).2.2.2.2.1 h
  have hdh : 0 < detF h ^ (N : ℝ)⁻¹ := Real.rpow_pos_of_pos (finite_det_norm_pos_of_heights hH h) _
  refine ⟨c * detF h ^ (N : ℝ)⁻¹, mul_pos hc hdh, fun ℓ g x => ?_⟩
  rw [htCos_eq hH hK ℓ _ x (g * h) rfl ℓ.rep ℓ.rep_nonzero (Projectivization.mk_rep ℓ),
    htCos_eq hH hK ℓ _ x g rfl ℓ.rep ℓ.rep_nonzero (Projectivization.mk_rep ℓ)]
  have hA := ((hH E (Fin N)).1 x.1 ℓ.rep x.2.1 ℓ.rep_nonzero).le
  have hD := (hH E (Fin N)).2.2.2.2.2.2.1 g h
  have hdg : 0 ≤ detF g ^ (N : ℝ)⁻¹ := (Real.rpow_pos_of_pos hD.1 _).le
  simp only [normalizedHeightGL]
  rw [hD.2, Real.mul_rpow hD.1.le (finite_det_norm_pos_of_heights hH h).le]
  calc archimedeanHeight x.1 ℓ.rep * finiteLatticeHeight (g * h) ℓ.rep * (detF g ^ (N : ℝ)⁻¹ * detF h ^ (N : ℝ)⁻¹)
      ≤ archimedeanHeight x.1 ℓ.rep * (c * finiteLatticeHeight g ℓ.rep) * (detF g ^ (N : ℝ)⁻¹ * detF h ^ (N : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hF g ℓ.rep) hA) (mul_nonneg hdg hdh.le)
    _ = _ := by ring
theorem finite_setOf_smul_mem_compact_of_mem_level (hP : PropAll) (hK : K ≤ prodGL (fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin N))) (C : Set (PosDefHermitianCell E N)) (hC : IsCompact C)
    (g g' : GLa E N) : {γ : GLq E N | (∃ x ∈ C, γ • x ∈ C) ∧ g'⁻¹ * (rationalToFiniteAdelic γ * g) ∈ K}.Finite := by
  have hm := (hH E (Fin N)).2.2.2.2.2.2.1
  have hf0 : 0 < (detF g'⁻¹ * detF g) ^ ((N * Fintype.card (AutomorphicRepresentationsGL.CP E) : ℝ))⁻¹ :=
    Real.rpow_pos_of_pos (mul_pos (finite_det_norm_pos_of_heights hH _) (finite_det_norm_pos_of_heights hH _)) _
  have hfac : ∀ γ : GLq E N, g'⁻¹ * (rationalToFiniteAdelic γ * g) ∈ K →
      actionNormalisingFactor γ = (detF g'⁻¹ * detF g) ^ ((N * Fintype.card (AutomorphicRepresentationsGL.CP E) : ℝ))⁻¹ := by
    intro γ hγ
    have h1 := ((hH E (Fin N)).2.2.2.1 1 _ 0 (hK hγ)).2
    rw [(hm _ _).2, (hm _ _).2] at h1
    have h8 := (hH E (Fin N)).2.2.2.2.2.2.2.1 γ
    have : archimedeanDetNormSq γ = detF g'⁻¹ * detF g := by
      linear_combination (-archimedeanDetNormSq γ) * h1 + (detF g'⁻¹ * detF g) * h8
    rw [actionNormalisingFactor, this]
  have hC1 : IsCompact (Subtype.val '' C) := hC.image continuous_subtype_val
  refine (hP E (Fin N) (Subtype.val '' C)
    ((fun Q : AutomorphicRepresentationsGL.CP E → Matrix (Fin N) (Fin N) ℂ => fun w => ((((detF g'⁻¹ * detF g) ^
      ((N * Fintype.card (AutomorphicRepresentationsGL.CP E) : ℝ))⁻¹)⁻¹ : ℝ) : ℂ) • Q w) '' (Subtype.val '' C)) g g' hC1
    (hC1.image (by fun_prop))
    (by rintro _ ⟨x, _, rfl⟩; exact x.2.1)
    (by rintro _ ⟨_, ⟨x, _, rfl⟩, rfl⟩ w; exact (x.2.1 w).smul (Complex.zero_lt_real.2 (inv_pos.2 hf0)))).subset
    fun γ ⟨⟨x, hx, hγx⟩, hγ⟩ => ⟨⟨x.1, ⟨x, hx, rfl⟩, ⟨(γ • x).1, ⟨γ • x, hγx, rfl⟩, ?_⟩⟩, hK hγ⟩
  funext w
  beta_reduce
  erw [posDefHermitianCell_smul_val]
  rw [hfac γ hγ, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hf0.ne', Complex.ofReal_one, one_smul]
theorem finite_setOf_smul_mem_compact_of_smul_coset (hP : PropAll) (hK : K ≤ prodGL (fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin N))) (C : Set (PosDefHermitianCell E N)) (hC : IsCompact C)
    (σ σ' : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicGL₅ E N) K) : {γ : GLq E N | (∃ x ∈ C, γ • x ∈ C) ∧ γ • σ = σ'}.Finite :=
  (finite_setOf_smul_mem_compact_of_mem_level hH hP hK C hC (Quotient.out (s := QuotientGroup.leftRel K) σ) (Quotient.out (s := QuotientGroup.leftRel K) σ')).subset
    fun γ ⟨hx, h⟩ => ⟨hx, QuotientGroup.eq.1 ((QuotientGroup.out_eq' σ').trans (h.symm.trans (mk_smul γ σ)))⟩
theorem eq_one_of_neat_of_smul_eq (hP : PropAll) (hK : K ≤ prodGL (fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin N))) (hNt : IsTorsionFreeLevel (rationalToAdelicGL₅ E N) K) (γ : GLq E N)
    (σ : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicGL₅ E N) K) (x : PosDefHermitianCell E N) (hσ : γ • σ = σ) (hx : γ • x = x) : γ = 1 :=
  ArithmeticGroupCohomology.FreeActionOrbits.free_of (rationalToAdelicGL₅ E N) K hNt γ x (Quotient.out (s := QuotientGroup.leftRel K) σ)
    (finite_setOf_smul_mem_compact_of_mem_level hH hP hK {x} isCompact_singleton _ _) hx
    (QuotientGroup.eq.1 ((QuotientGroup.out_eq' σ).trans ((mk_smul γ σ).symm.trans hσ).symm))
theorem exists_compact_core_of_le_htCos (hCo : GeneralLinearCoreCompactness) (hK : K ≤ prodGL (fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin N))) (hN : 0 < N) (hL : IntegralDuality.IsGeneralLinearLevel K) (ε : ℝ)
    (hε : 0 < ε) : ∃ C : Set (ArithmeticGroupCohomology.Top.Cos (rationalToAdelicGL₅ E N) K × PosDefHermitianCell E N), ArithmeticGroupCohomology.Top.Cpc C ∧
      ∀ σ x, (∀ ℓ : ℙ E (Fin N → E), ε ≤ htCos K ℓ σ x) → (σ, x) ∈ ArithmeticGroupCohomology.Top.sat (GLq E N) C := by
  obtain ⟨C, hC, s, hs⟩ := hCo E N K hN hL ε hε
  refine ⟨(IntegralDuality.cosMk (rationalToAdelicGL₅ E N) K '' (s : Set (GLa E N))) ×ˢ C, ⟨?_, fun σ => ?_⟩, fun σ x hx => ?_⟩
  · exact (s.finite_toSet.image _).subset (Set.fst_image_prod_subset _ _)
  · by_cases h : σ ∈ IntegralDuality.cosMk (rationalToAdelicGL₅ E N) K '' (s : Set (GLa E N))
    · convert hC using 1
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_prod, h, true_and]
    · convert isCompact_empty using 1
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_prod, h, false_and, Set.mem_empty_iff_false]
  · obtain ⟨γ, hγC, y, hy, hyK⟩ := hs (Quotient.out (s := QuotientGroup.leftRel K) σ) x fun v hv => by
      rw [← htCos_eq hH hK (Projectivization.mk E v hv) σ x _ (QuotientGroup.out_eq' σ) v hv rfl]
      exact hx _
    refine ⟨γ, ⟨y, hy, ?_⟩, hγC⟩
    show IntegralDuality.cosMk (rationalToAdelicGL₅ E N) K y = γ • σ
    rw [mk_smul]
    exact QuotientGroup.eq.2 hyK
end UnitaryCusps.HeightOnCosets
end
end
section
open NumberField Matrix
open ArithmeticGroupCohomology (GLq GLa rationalToAdelicGL₅ prodGL atC finiteLatticeHeight)
open UnitaryCusps.UnitarySymmetricSpace₂
open scoped LinearAlgebra.Projectivization
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps.HeightOnCosets
theorem starHull_of {D : Type} [TopologicalSpace D] {r : ℕ} (ψ : D → Fin r → ℝ) (hψ : Topology.IsEmbedding ψ)
    (U : Set D) (hU : Convex ℝ (ψ '' U)) (x0 : D) (hx0 : x0 ∈ U) (C : Set D) (hC : IsCompact C) (hCU : C ⊆ U) :
    ArithmeticGroupCohomology.Top.StarHull U C :=
  ArithmeticGroupCohomology.MinimalHeightLines.starLem ψ hψ U C hC x0 hx0 fun c hc => hU.segment_subset ⟨x0, hx0, rfl⟩ ⟨c, hCU hc, rfl⟩
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem stdRep_line_rep_mem_span {N : ℕ} (A : Set (IntegralDuality.RepresentationLines (IntegralDuality.stdRep E (Fin N)))) (ℓ : IntegralDuality.RepresentationLines (IntegralDuality.stdRep E (Fin N))) (hℓ : ℓ ∈ A) :
    (ℓ : ℙ E (Fin N → E)).rep ∈ IntegralDuality.spn A := by
  refine (le_iSup₂ (f := fun ℓ (_ : ℓ ∈ A) => IntegralDuality.RepresentationLines.sub ℓ) ℓ hℓ) ?_
  rw [IntegralDuality.RepresentationLines.sub]
  exact (Projectivization.submodule_eq (K := E) (V := Fin N → E) ℓ).symm ▸ Submodule.mem_span_singleton_self _
def htFac {N : ℕ} {K : Subgroup (GLa E N)} (γ : GLq E N) (ℓ : ℙ E (Fin N → E)) (σ : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicGL₅ E N) K) : ℝ :=
  finiteLatticeHeight (rationalToFiniteAdelic γ * Quotient.out (s := QuotientGroup.leftRel K) σ) (γ.val *ᵥ ℓ.rep) *
    detF (rationalToFiniteAdelic γ * Quotient.out (s := QuotientGroup.leftRel K) σ) ^ (N : ℝ)⁻¹
variable (hH : HtAll) {N : ℕ} {K : Subgroup (GLa E N)}
include hH
theorem htFac_pos (γ : GLq E N) (ℓ : ℙ E (Fin N → E)) (σ : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicGL₅ E N) K) : 0 < htFac γ ℓ σ :=
  mul_pos ((hH E (Fin N)).2.1 _ _ (mulVec_ne γ ℓ.rep_nonzero)) (Real.rpow_pos_of_pos (finite_det_norm_pos_of_heights hH _) _)
theorem htCos_via (γ : GLq E N) (ℓ : ℙ E (Fin N → E)) (σ : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicGL₅ E N) K) (x : PosDefHermitianCell E N) :
    htCos K ℓ σ x = archimedeanHeight (γ • x).1 (γ.val *ᵥ ℓ.rep) * htFac γ ℓ σ := by
  rw [htCos, ← normalizedHeightGL_act hH γ x]
  simp only [normalizedHeightGL, htFac, mul_assoc]
theorem htCos_via' (γ : GLq E N) (ℓ : IntegralDuality.RepresentationLines (IntegralDuality.stdRep E (Fin N))) (σ : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicGL₅ E N) K) (x : PosDefHermitianCell E N) :
    htCos K ℓ σ x = archimedeanHeight (γ • x).1 (γ.val *ᵥ (ℓ : ℙ E (Fin N → E)).rep) * htFac γ ℓ σ := htCos_via hH γ ℓ σ x
theorem htCos_meet (hC : GeneralLinearConvexity) {n : ℕ} {K : Subgroup (GLa E (n + 1))} (σ : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicGL₅ E (n + 1)) K) (ε : ℝ)
    (hε : 0 < ε) (A : Finset (IntegralDuality.RepresentationLines (IntegralDuality.stdRep E (Fin (n + 1))))) (hA : IntegralDuality.spn (↑A : Set (IntegralDuality.RepresentationLines (IntegralDuality.stdRep E (Fin (n + 1))))) ≠ ⊤) :
    ∃ x : PosDefHermitianCell E (n + 1), ∀ ℓ ∈ A, htCos K ℓ σ x < ε := by
  classical
  obtain ⟨γ, hγ⟩ := move_last _ hA
  obtain ⟨r, φ, -, hφ⟩ := hC E n
  have hs : 0 ≤ ∑ ℓ ∈ A, htFac γ ℓ σ := Finset.sum_nonneg fun ℓ _ => (htFac_pos hH γ ℓ σ).le
  have hc : 0 < ε / (1 + ∑ ℓ ∈ A, htFac γ ℓ σ) := div_pos hε (by linarith)
  obtain ⟨Q, hQ⟩ := (hφ _ hc).2 (A.image fun ℓ : IntegralDuality.RepresentationLines (IntegralDuality.stdRep E (Fin (n + 1))) => γ.val *ᵥ (ℓ : ℙ E (Fin (n + 1) → E)).rep) (by
    simp only [Finset.mem_image]; rintro _ ⟨ℓ, hℓ, rfl⟩; exact hγ _ (stdRep_line_rep_mem_span _ ℓ hℓ))
  refine ⟨γ⁻¹ • Q, fun ℓ hℓ => ?_⟩
  rw [htCos_via' hH γ, smul_inv_smul]
  have h1 := hQ _ (Finset.mem_image_of_mem _ hℓ)
  have h2 : htFac γ ℓ σ ≤ 1 + ∑ ℓ ∈ A, htFac γ ℓ σ := by
    have := Finset.single_le_sum (f := fun ℓ : IntegralDuality.RepresentationLines (IntegralDuality.stdRep E (Fin (n + 1))) => htFac γ ℓ σ) (fun ℓ _ => (htFac_pos hH γ ℓ σ).le) hℓ
    linarith
  calc archimedeanHeight Q.1 _ * htFac γ ℓ σ < ε / (1 + ∑ ℓ ∈ A, htFac γ ℓ σ) * htFac γ ℓ σ := mul_lt_mul_of_pos_right h1 (htFac_pos hH γ ℓ σ)
    _ ≤ ε / (1 + ∑ ℓ ∈ A, htFac γ ℓ σ) * (1 + ∑ ℓ ∈ A, htFac γ ℓ σ) := mul_le_mul_of_nonneg_left h2 hc.le
    _ = ε := div_mul_cancel₀ _ (by linarith)
theorem htCos_conv (hC : GeneralLinearConvexity) (hO : OrientationGeneralLinear) {n : ℕ} {K : Subgroup (GLa E (n + 1))} (σ : ArithmeticGroupCohomology.Top.Cos (rationalToAdelicGL₅ E (n + 1)) K)
    (ε : ℝ) (hε : 0 < ε) (A : Finset (IntegralDuality.RepresentationLines (IntegralDuality.stdRep E (Fin (n + 1))))) (hA0 : A.Nonempty)
    (hA : IntegralDuality.spn (↑A : Set (IntegralDuality.RepresentationLines (IntegralDuality.stdRep E (Fin (n + 1))))) ≠ ⊤) (C : Set (PosDefHermitianCell E (n + 1))) (hCc : IsCompact C)
    (hCU : C ⊆ {x | ∀ ℓ ∈ A, htCos K ℓ σ x < ε}) : ArithmeticGroupCohomology.Top.StarHull {x | ∀ ℓ ∈ A, htCos K ℓ σ x < ε} C := by
  have := (hO E (n + 1)).1
  obtain ⟨γ, hγ⟩ := move_last _ hA
  obtain ⟨r, φ, hφe, hφ⟩ := hC E n
  obtain ⟨x0, hx0⟩ := htCos_meet hH hC σ ε hε A hA
  have hS : ∀ ℓ ∈ A, Convex ℝ (φ '' {Q | archimedeanHeight Q.1 (γ.val *ᵥ (ℓ : ℙ E (Fin (n + 1) → E)).rep) < ε / htFac γ ℓ σ}) :=
    fun ℓ hℓ => (hφ _ (div_pos hε (htFac_pos hH γ ℓ σ))).1 _ (hγ _ (stdRep_line_rep_mem_span _ ℓ hℓ))
  have hmem : ∀ x, (∀ ℓ ∈ A, htCos K ℓ σ x < ε) ↔
      ∀ ℓ ∈ A, archimedeanHeight (γ • x).1 (γ.val *ᵥ (ℓ : ℙ E (Fin (n + 1) → E)).rep) < ε / htFac γ ℓ σ :=
    fun x => forall₂_congr fun ℓ _ => by rw [htCos_via' hH γ, lt_div_iff₀ (htFac_pos hH γ ℓ σ)]
  refine starHull_of (φ ∘ (γ • ·)) (hφe.comp (Homeomorph.smul γ).isEmbedding) {x | ∀ ℓ ∈ A, htCos K ℓ σ x < ε} ?_ x0 hx0
    C hCc hCU
  obtain ⟨ℓ0, hℓ0⟩ := hA0
  intro p hp q hq a b ha hb hab
  obtain ⟨x, hx, rfl⟩ := hp
  obtain ⟨y, hy, rfl⟩ := hq
  have hz : ∀ ℓ ∈ A, ∃ R ∈ {Q : PosDefHermitianCell E (n + 1) | archimedeanHeight Q.1 (γ.val *ᵥ (ℓ : ℙ E (Fin (n + 1) → E)).rep) < ε / htFac γ ℓ σ},
      φ R = a • φ (γ • x) + b • φ (γ • y) := fun ℓ hℓ =>
    hS ℓ hℓ ⟨γ • x, (hmem x).1 hx ℓ hℓ, rfl⟩ ⟨γ • y, (hmem y).1 hy ℓ hℓ, rfl⟩ ha hb hab
  obtain ⟨R, -, hR⟩ := hz ℓ0 hℓ0
  refine ⟨γ⁻¹ • R, (hmem _).2 fun ℓ hℓ => ?_, by simp [hR]⟩
  obtain ⟨R', hR', e⟩ := hz ℓ hℓ
  rw [smul_inv_smul, ← hφe.injective (e.trans hR.symm)]
  exact hR'
end UnitaryCusps.HeightOnCosets
end
end
section
open NumberField Matrix
open ArithmeticGroupCohomology (GLq GLa rationalToAdelicGL₅ prodGL IsTorsionFreeLevel)
open UnitaryCusps.UnitarySymmetricSpace₂
open scoped LinearAlgebra.Projectivization
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps.HeightOnCosets
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
def generalLinearGeometricDatum (hH : HtAll) (hL : NorthcottProperty) (hP : PropAll) (hCt : CntAll) (hCe : GeneralLinearCellProperty) (hO : OrientationGeneralLinear) (hS : SmallG)
    (hC : GeneralLinearConvexity) (hCo : GeneralLinearCoreCompactness) {n : ℕ} (K : Subgroup (GLa E (n + 1))) (hK : IntegralDuality.IsGeneralLinearLevel K) (hNt : IsTorsionFreeLevel (rationalToAdelicGL₅ E (n + 1)) K) :
    IntegralDuality.HoroballGeometricDatum (ArithmeticGroupCohomology.Top.Cos (rationalToAdelicGL₅ E (n + 1)) K) (IntegralDuality.InvariantSubspaceFamily.prop (IntegralDuality.stdRep E (Fin (n + 1)))).spanDownwardFamily
      (Fintype.card (AutomorphicRepresentationsGL.CP E) * (n + 1) ^ 2 - 1) where
  D := PosDefHermitianCell E (n + 1)
  nice :=
    { cts := (hO E (n + 1)).1
      cell := hCe E (n + 1) n.succ_pos
      ori := (hO E (n + 1)).2
      cnt := hCt.1 E (n + 1) K hK
      prop := finite_setOf_smul_mem_compact_of_smul_coset hH hP hK.1
      free := eq_one_of_neat_of_smul_eq hH hP hK.1 hNt }
  ne := ⟨Projectivization.mk E (Pi.single (0 : Fin (n + 1)) (1 : E)) fun h => by simpa using congrFun h 0⟩
  ht := htCos K
  pos := htCos_pos hH
  cont := htCos_cont hH
  inv := htCos_inv hH hK.1
  locallyFiniteHeight := finite_lines_htCos_lt_one hH hL
  small σ x := htCos_small hH hS n.succ_pos σ x
  meet σ ε hε A hA := htCos_meet hH hC σ ε hε A hA
  conv σ ε hε A hA0 hA C hC' hCU := htCos_conv hH hC hO σ ε hε A hA0 hA C hC' hCU
  core ε hε := exists_compact_core_of_le_htCos hH hCo hK.1 n.succ_pos hK ε hε
end UnitaryCusps.HeightOnCosets
namespace UnitaryCusps.UnitarySymmetricSpace₂
theorem geoGL_of_height_and_cell_properties (h1 : HtAll) (h2 : NorthcottProperty) (h3 : PropAll) (h4 : CntAll) (h5 : GeneralLinearCellProperty) (h6 : OrientationGeneralLinear) (h7 : SmallG)
    (h8 : GeneralLinearConvexity) (h9 : GeneralLinearCoreCompactness) : IntegralDuality.GeneralLinearGeometricData := by
  intro E _ _ _ N K hN hK hNt
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  exact ⟨HeightOnCosets.generalLinearGeometricDatum h1 h2 h3 h4 h5 h6 h7 h8 h9 K hK hNt, fun h => HeightOnCosets.htCos_shift h1 hK.1 h⟩
end UnitaryCusps.UnitarySymmetricSpace₂
end
end
