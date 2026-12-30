import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.TorsionLimits
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.UniformiserEmbeddings
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.DworkArgument
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.ThorneLifting
import Gln.Functoriality.SmallRank.GroupTheory.Adequacy.Burnside
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineBox.SemisimpleLimit
section
noncomputable section
open scoped Matrix Classical
open PadicHodge PadicHodge.G Matrix BreuilKisin.LimitsOfData
set_option linter.unusedVariables false
namespace NonPolarizableAndCovers
open NonPolarizableAndCovers.SenOperatorLattice NonPolarizableAndCovers.CornerCommutatorSpan NonPolarizableAndCovers.IntegralCoefficientStep NonPolarizableAndCovers.IntegralCoefficientStep

theorem distinctWeightsLimit_holds : ∀ (p : ℕ) [Fact p.Prime], NonPolarizableAndCovers.DistL p := by
  intro p _ N Δ _ H i C R ρ γ M d ho hC hρR hRn hRE hspan hIn hHT hM hd hlim
  obtain ⟨ER, fER, hER⟩ := hRE
  obtain ⟨η, h, hη, hs⟩ := sen_of hC
  haveI := fER
  obtain ⟨c0, hc0⟩ := thetaFam i ho hC η h hs γ (fun _ : Unit => N) (fun _ => R) (fun _ => ρ) ER (fun _ => hER)
    (fun _ => hRn) (fun _ => hρR) (fun _ => hIn)
  obtain ⟨U0, P0, ν0, hU0, -, hν0, hb0, hθ0⟩ := hc0 ()
  set θs := c0.sum fun g a => complexIntegersInclusion a • (R g).val.map (W.cI γ)
  have hB : W.HasWeightEigenbasis₂ ρ γ (fun l => (ν0 l : ℤ)) := ⟨U0, P0, hU0, fun g hg => by
    have := hb0 g hg; simp only [zpow_natCast]; exact this⟩
  have hMe : M = Finset.univ.val.map (fun l => (ν0 l : ℤ)) := W.hasHodgeTateWeights_unique hM (hB.has hHT.1)
  rw [hMe, Multiset.nodup_map_iff_inj_on Finset.univ.nodup]
  intro l1 _ l2 _ h12
  by_contra hne
  have h12' : ν0 l1 = ν0 l2 := by exact_mod_cast h12
  set t := ν0 l1 with ht
  set Es := (((otherEig η h t).map complexIntegersInclusion).map fun c => θs - c • (1 : Matrix (Fin N) (Fin N) ℂ_[p])).prod
  have hθ1 : θs = P0.val * diagonal (fun l => complexIntegersInclusion η * ((h : ℂ_[p]) - ν0 l)) * P0⁻¹.val := by
    have := congrArg (· * P0⁻¹.val) hθ0
    simpa [Matrix.mul_assoc] using this
  have hEs : Es = P0.val * diagonal (fun l => (((otherEig η h t).map complexIntegersInclusion).map
      fun c => complexIntegersInclusion η * ((h : ℂ_[p]) - ν0 l) - c).prod) * P0⁻¹.val :=
    NonPolarizableAndCovers.IdempotentCornerCommutation.conj_list θs P0.val P0⁻¹.val (by simp) _ hθ1 _
  have pn : ‖(p : ℂ_[p])‖ = ‖(p : Qp p)‖ := by
    rw [← map_natCast (algebraMap (Qp p) ℂ_[p]), NonPolarizableAndCovers.IdempotentCornerCommutation.normIota]
  have hd' : algebraMap (Qp p) ℂ_[p] ((γ⁻¹ : Γ p) d) ≠ 0 := by
    rw [Ne, ← norm_eq_zero, NonPolarizableAndCovers.IdempotentCornerCommutation.normIota, norm_gal, norm_eq_zero]; exact hd
  have kz : ∀ g1 g2, cornerComm Es ((R g1).val.map (W.cI γ)) ((R g2).val.map (W.cI γ)) = 0 := fun g1 g2 => by
    ext a b
    have hz := NonPolarizableAndCovers.ScalarRestrictionRep.small_zero (algebraMap (Qp p) ℂ_[p] ((γ⁻¹ : Γ p) d) *
      cornerComm Es ((R g1).val.map (W.cI γ)) ((R g2).val.map (W.cI γ)) a b) 0 fun m _ => by
        have := torsion_limit_step i ho hC η hη h hs γ R ρ hρR hRn ER hER hIn d θs U0 P0 ν0 hU0 hb0 hθ0 t m (hlim m) g1 g2 a b
        rw [Matrix.smul_apply, smul_eq_mul] at this
        rw [pn]; exact this
    exact (mul_eq_zero.1 hz).resolve_left hd'
  have all := NonPolarizableAndCovers.CornerCommutatorSpan.cornerComm_eq_zero_of_span (fun g => (R g).val) hspan (W.cI γ) Es kz
  refine NonPolarizableAndCovers.IdempotentCornerCommutation.conj_diagonal_corner_comm P0.val P0⁻¹.val (by simp)
    (fun l => (((otherEig η h t).map complexIntegersInclusion).map fun c => complexIntegersInclusion η * ((h : ℂ_[p]) - ν0 l) - c).prod) l1 l2 hne ((u_ne η hη h t _ (hν0 l1)).2 rfl)
    ((u_ne η hη h t _ (hν0 l2)).2 h12'.symm) ?_
  rw [← hEs]
  exact fun X Y => sub_eq_zero.1 (all X Y)

end NonPolarizableAndCovers
end
end
section
noncomputable section
open scoped Matrix Classical
open PadicHodge PadicHodge.G Matrix BreuilKisin.LimitsOfData
set_option linter.unusedVariables false
namespace NonPolarizableAndCovers.DistinctWeightsLimit
open NonPolarizableAndCovers.SenOperatorLattice NonPolarizableAndCovers.CornerCommutatorSpan NonPolarizableAndCovers.IntegralCoefficientStep NonPolarizableAndCovers.IntegralCoefficientStep NonPolarizableAndCovers.IntegralCoefficientStep
variable {p : ℕ} [Fact p.Prime]

def homOf {H : Subgroup (Γ p)} {n : ℕ} (σ : LRep p n) (hσ : IsRepL H σ) : H →* GL (Fin n) (Qp p) where
  toFun g := σ g
  map_one' := by
    have := hσ.2.1 1 H.one_mem 1 H.one_mem
    rw [mul_one] at this
    have e := congrArg (fun x => (σ 1)⁻¹ * x) this
    simp only [inv_mul_cancel] at e
    simpa [← mul_assoc] using e.symm
  map_mul' a b := hσ.2.1 a a.2 b b.2

theorem homOf_apply {H : Subgroup (Γ p)} {n : ℕ} (σ : LRep p n) (hσ : IsRepL H σ) (g : H) :
    homOf σ hσ g = σ g := rfl

theorem fin_ent {H : Subgroup (Γ p)} {n : ℕ} (σ : LRep p n) (hσ : IsRepL H σ) (hI : IsIntegralRepOn H σ) :
    ∃ E : PadicCoeffField p, FiniteDimensional ℚ_[p] E ∧ ∀ (g : H) a b, (homOf σ hσ g).val a b ∈ E := by
  obtain ⟨E, σ', -, hE, h⟩ := (trans p).fld n H σ hσ hI ⊥ inferInstance
  refine ⟨E, hE, fun g a b => ?_⟩
  rw [homOf_apply, ← h g g.2]
  exact ((σ' g).val a b).2.1

theorem int_ent {H : Subgroup (Γ p)} {n : ℕ} (σ : LRep p n) (hσ : IsRepL H σ) (hI : IsIntegralRepOn H σ) (g : H) (a b) :
    ‖(homOf σ hσ g).val a b‖ ≤ 1 := hI g g.2 a b

theorem norm_relation_entries_le {H : Subgroup (Γ p)} {J : Type} [Fintype J] {n : J → ℕ} {N : ℕ} (σ : ∀ j, LRep p (n j))
    (hσ : ∀ j, IsRepL H (σ j)) (ρ : LRep p N) (hρ : IsRepL H ρ) (d : Qp p) (B : ℝ)
    (hrel : ∀ c : Γ p →₀ Qp p, (∀ g ∈ c.support, g ∈ H ∧ ‖c g‖ ≤ 1) → (∀ j, (c.sum fun g a => a • (σ j g).val) = 0) →
      ∀ a b, ‖(d • c.sum fun g a => a • (ρ g).val) a b‖ ≤ B) :
    ∀ c : H →₀ Qp p, (∀ g, ‖c g‖ ≤ 1) → (∀ j, (c.sum fun g a => a • (homOf (σ j) (hσ j) g).val) = 0) →
      ∀ a b, ‖(d • c.sum fun g a => a • (homOf ρ hρ g).val) a b‖ ≤ B := by
  intro c hc hS a b
  have key : ∀ {m : ℕ} (T : LRep p m), ((c.mapDomain Subtype.val).sum fun g a => a • (T g).val) =
      c.sum fun g a => a • (T g).val := fun T =>
    Finsupp.sum_mapDomain_index_inj Subtype.val_injective
  have := hrel (c.mapDomain Subtype.val) (fun g hg => by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hg)
      exact ⟨x.2, by rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective]; exact hc x⟩)
    (fun j => by rw [key]; exact hS j) a b
  rw [key] at this
  exact this

def wList (η : PadicComplexIntegers₃ p) (h : ℕ) (W : Finset ℤ) : List (PadicComplexIntegers₃ p) := W.toList.map fun w : ℤ => η * ((h : PadicComplexIntegers₃ p) - (w : PadicComplexIntegers₃ p))

theorem prod_zero (η : PadicComplexIntegers₃ p) (h : ℕ) (W : Finset ℤ) (m : ℕ) (hm : (m : ℤ) ∈ W) :
    (((wList η h W).map complexIntegersInclusion).map fun c => complexIntegersInclusion η * ((h : ℂ_[p]) - m) - c).prod = 0 := by
  rw [List.prod_eq_zero_iff, wList, List.map_map, List.map_map, List.mem_map]
  exact ⟨m, Finset.mem_toList.2 hm, by simp⟩

theorem mem_of_prod (η : PadicComplexIntegers₃ p) (hη : η ≠ 0) (h : ℕ) (W : Finset ℤ) (m : ℕ)
    (h0 : (((wList η h W).map complexIntegersInclusion).map fun c => complexIntegersInclusion η * ((h : ℂ_[p]) - m) - c).prod = 0) : (m : ℤ) ∈ W := by
  rw [List.prod_eq_zero_iff, wList, List.map_map, List.map_map, List.mem_map] at h0
  obtain ⟨w, hw, h1⟩ := h0
  have hη' : complexIntegersInclusion η ≠ 0 := fun h0 => hη (Subtype.ext h0)
  simp only [Function.comp_apply, map_mul, map_sub, map_natCast, map_intCast] at h1
  have h2 : complexIntegersInclusion η * ((w : ℂ_[p]) - ((m : ℤ) : ℂ_[p])) = 0 := by rw [Int.cast_natCast]; linear_combination h1
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd h3 hη'
  · have : w = (m : ℤ) := by exact_mod_cast sub_eq_zero.1 h3
    rw [← this]; exact Finset.mem_toList.1 hw

theorem stepS {C : ∀ N : ℕ, (Γ p → GL (Fin N) ℤ_[p]) → Prop} {H : Subgroup (Γ p)}
    (ho : IsOpen (H : Set (Γ p))) (hC : NonPolarizableAndCovers.SenLatticeClass p H C) (η : PadicComplexIntegers₃ p) (h : ℕ) (hs : ClassSenCondition H C η h)
    (γ : Γ p) {N : ℕ} (ρ : LRep p N) (hρ : IsRepL H ρ) (hI : IsIntegralRepOn H ρ) (ER : PadicCoeffField p) [FiniteDimensional ℚ_[p] ER]
    (hER : ∀ (g : H) a b, (homOf ρ hρ g).val a b ∈ ER) (hIn : InC p H C ρ) (d : Qp p) (Wt : Finset ℤ)
    (θs : Matrix (Fin N) (Fin N) ℂ_[p]) (U0 : Subgroup (Γ p)) (P0 : GL (Fin N) ℂ_[p])
    (ν0 : Fin N → ℕ) (hU0 : IsOpen (U0 : Set (Γ p)))
    (hb0 : ∀ g ∈ U0, (ρ g).val.map (W.cI γ) * P0.val.map (σC g) * diagonal (fun l => eC g ^ ν0 l) = P0.val)
    (hθ0 : θs * P0.val = P0.val * diagonal fun l => complexIntegersInclusion η * ((h : ℂ_[p]) - ν0 l)) (m : ℕ)
    (hm : ∃ (J : Type) (_ : Fintype J) (n : J → ℕ) (σ : ∀ j, LRep p (n j)),
      (∀ j, InC p H C (σ j) ∧ IsHodgeTateLocal H (σ j) ∧ ∃ M', HasHT H (σ j) γ M' ∧ ∀ x ∈ M', x ∈ Wt) ∧
      ∀ c : Γ p →₀ Qp p, (∀ g ∈ c.support, g ∈ H ∧ ‖c g‖ ≤ 1) → (∀ j, (c.sum fun g a => a • (σ j g).val) = 0) →
        ∀ a b, ‖(d • c.sum fun g a => a • (ρ g).val) a b‖ ≤ ‖(p : Qp p)‖ ^ m) (a b : Fin N) :
    ‖(algebraMap (Qp p) ℂ_[p] ((γ⁻¹ : Γ p) d) • (((wList η h Wt).map complexIntegersInclusion).map
      fun c => θs - c • (1 : Matrix (Fin N) (Fin N) ℂ_[p])).prod) a b‖ ≤ ‖(p : Qp p)‖ ^ m := by
  obtain ⟨J, _, n, σ, hprop, hrel⟩ := hm
  choose hσIn hσHT hM' using hprop
  have hσR : ∀ j, IsRepL H (σ j) := fun j => (hσIn j).1
  choose Ej hEjfd hEj using fun j => fin_ent (σ j) (hσR j) (hσIn j).2.1
  haveI := hEjfd
  let E : PadicCoeffField p := ER ⊔ ⨆ j, Ej j
  haveI : FiniteDimensional ℚ_[p] E := inferInstance
  let S : ∀ j, H →* GL (Fin (n j)) (Qp p) := fun j => homOf (σ j) (hσR j)
  let R : H →* GL (Fin N) (Qp p) := homOf ρ hρ
  let n' : Option J → ℕ := fun k => Option.elim k N n
  let T : ∀ k, H →* GL (Fin (n' k)) (Qp p) := fun k => match k with
    | none => R
    | some j => S j
  let σ' : ∀ k, LRep p (n' k) := fun k => match k with
    | none => ρ
    | some j => σ j
  obtain ⟨c, hc⟩ := thetaFam (MonoidHom.id H) ho hC η h hs γ n' T σ' E
    (fun k g a b => match k with
      | none => (le_sup_left : ER ≤ E) (hER g a b)
      | some j => ((le_iSup Ej j).trans (le_sup_right : (⨆ j, Ej j) ≤ E)) (hEj j g a b))
    (fun k g a b => match k with
      | none => int_ent ρ hρ hI g a b
      | some j => int_ent (σ j) (hσR j) (hσIn j).2.1 g a b)
    (fun k g => match k with
      | none => rfl
      | some j => rfl)
    (fun k => match k with
      | none => hIn
      | some j => hσIn j)
  obtain ⟨UR, PR, νR, hUR, -, -, hbR, hθR⟩ := hc none
  have eqθ : (c.sum fun g a => complexIntegersInclusion a • (R g).val.map (W.cI γ)) = θs :=
    NonPolarizableAndCovers.IdempotentCornerCommutation.uniq hU0 hUR (fun g => (ρ g).val.map (W.cI γ)) P0 PR (fun l => (ν0 l : ℤ)) (fun l => (νR l : ℤ))
      (fun z => complexIntegersInclusion η * ((h : ℂ_[p]) - z)) θs _
      (fun g hg => by simpa only [zpow_natCast] using hb0 g hg)
      (fun g hg => by have := hbR g hg; simp only [zpow_natCast]; exact this)
      (by simpa only [Int.cast_natCast] using hθ0) (by have := hθR; simp only [Int.cast_natCast]; exact this)
  let θa : MonoidAlgebra (PadicComplexIntegers₃ p) H := MonoidAlgebra.ofCoeff c
  have Φθ : ∀ {n₀ : ℕ} (T₀ : H →* GL (Fin n₀) (Qp p)),
      actAlg (twistRep γ T₀) θa = c.sum fun g a => complexIntegersInclusion a • (T₀ g).val.map (W.cI γ) := fun T₀ => by
    rw [actAlg_apply]; rfl
  set z := lagrangeProd θa (wList η h Wt)
  have blocks : ∀ j, actAlg (twistRep γ (S j)) z = 0 := fun j => by
    obtain ⟨Uj, Pj, νj, hUj, -, -, hbj, hθj⟩ : MemberSenData H γ η h (σ j) (S j) c := hc (some j)
    obtain ⟨M', hM1, hM2⟩ := hM' j
    have hB : W.HasWeightEigenbasis₂ (σ j) γ (fun l => (νj l : ℤ)) := ⟨Uj, Pj, hUj, fun g hg => by
      have := hbj g hg; simp only [zpow_natCast]; exact this⟩
    have hMe := W.hasHodgeTateWeights_unique hM1 (hB.has (hσR j))
    rw [conj_e (twistRep γ (S j)) θa _ Pj _ (by rw [Φθ]; exact hθj)]
    have hz : ∀ l, (((wList η h Wt).map complexIntegersInclusion).map fun c => complexIntegersInclusion η * ((h : ℂ_[p]) - νj l) - c).prod = 0 :=
      fun l => prod_zero η h Wt (νj l) (hM2 _ (by rw [hMe]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ l)))
    simp only [hz, diagonal_zero, Matrix.mul_zero, Matrix.zero_mul]
  have hR := smallOnR S R d _ (pow_pos (norm_pos_iff.2 (by exact_mod_cast (Fact.out : p.Prime).ne_zero)) m)
    (fun j => int_ent (σ j) (hσR j) (hσIn j).2.1) (int_ent ρ hρ hI) (norm_relation_entries_le σ hσR ρ hρ d _ hrel) γ z blocks a b
  rw [actAlg_lagrangeProd, Φθ, eqθ] at hR
  exact hR

end NonPolarizableAndCovers.DistinctWeightsLimit

namespace NonPolarizableAndCovers
open NonPolarizableAndCovers.SenOperatorLattice NonPolarizableAndCovers.CornerCommutatorSpan NonPolarizableAndCovers.IntegralCoefficientStep NonPolarizableAndCovers.IntegralCoefficientStep NonPolarizableAndCovers.DistinctWeightsLimit

theorem weightSetLimit_holds : ∀ (p : ℕ) [Fact p.Prime], NonPolarizableAndCovers.LimitWeightsInSet p := by
  intro p _ N H C ρ γ M Wt d ho hC hIn hHT hM hd hlim
  obtain ⟨η, h, hη, hs⟩ := sen_of hC
  have hρ := hIn.1
  have hI := hIn.2.1
  obtain ⟨ER, fER, hER⟩ := fin_ent ρ hρ hI
  haveI := fER
  obtain ⟨c0, hc0⟩ := thetaFam (MonoidHom.id H) ho hC η h hs γ (fun _ : Unit => N) (fun _ => homOf ρ hρ)
    (fun _ => ρ) ER (fun _ => hER) (fun _ => int_ent ρ hρ hI) (fun _ _ => rfl) (fun _ => hIn)
  obtain ⟨U0, P0, ν0, hU0, -, hν0, hb0, hθ0⟩ := hc0 ()
  set θs := c0.sum fun g a => complexIntegersInclusion a • (homOf ρ hρ g).val.map (W.cI γ)
  have hB : W.HasWeightEigenbasis₂ ρ γ (fun l => (ν0 l : ℤ)) := ⟨U0, P0, hU0, fun g hg => by
    have := hb0 g hg; simp only [zpow_natCast]; exact this⟩
  have hMe : M = Finset.univ.val.map (fun l => (ν0 l : ℤ)) := W.hasHodgeTateWeights_unique hM (hB.has hρ)
  intro x hx
  rw [hMe] at hx
  obtain ⟨l, -, rfl⟩ := Multiset.mem_map.1 hx
  set Es := (((wList η h Wt).map complexIntegersInclusion).map fun c => θs - c • (1 : Matrix (Fin N) (Fin N) ℂ_[p])).prod
  have hθ1 : θs = P0.val * diagonal (fun l => complexIntegersInclusion η * ((h : ℂ_[p]) - ν0 l)) * P0⁻¹.val := by
    have := congrArg (· * P0⁻¹.val) hθ0
    simpa [Matrix.mul_assoc] using this
  have hEs : Es = P0.val * diagonal (fun l => (((wList η h Wt).map complexIntegersInclusion).map
      fun c => complexIntegersInclusion η * ((h : ℂ_[p]) - ν0 l) - c).prod) * P0⁻¹.val :=
    NonPolarizableAndCovers.IdempotentCornerCommutation.conj_list θs P0.val P0⁻¹.val (by simp) _ hθ1 _
  have pn : ‖(p : ℂ_[p])‖ = ‖(p : Qp p)‖ := by
    rw [← map_natCast (algebraMap (Qp p) ℂ_[p]), NonPolarizableAndCovers.IdempotentCornerCommutation.normIota]
  have hd' : algebraMap (Qp p) ℂ_[p] ((γ⁻¹ : Γ p) d) ≠ 0 := by
    rw [Ne, ← norm_eq_zero, NonPolarizableAndCovers.IdempotentCornerCommutation.normIota, norm_gal, norm_eq_zero]; exact hd
  have hE0 : Es = 0 := by
    ext a b
    have hz := NonPolarizableAndCovers.ScalarRestrictionRep.small_zero (algebraMap (Qp p) ℂ_[p] ((γ⁻¹ : Γ p) d) * Es a b) 0 fun m _ => by
      have := stepS ho hC η h hs γ ρ hρ hI ER hER hIn d Wt θs U0 P0 ν0 hU0 hb0 hθ0 m (hlim m) a b
      rw [Matrix.smul_apply, smul_eq_mul] at this
      rw [pn]; exact this
    exact (mul_eq_zero.1 hz).resolve_left hd'
  have hD : P0⁻¹.val * Es * P0.val = diagonal (fun l => (((wList η h Wt).map complexIntegersInclusion).map
      fun c => complexIntegersInclusion η * ((h : ℂ_[p]) - ν0 l) - c).prod) := by
    rw [hEs]
    simp only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
    rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  rw [hE0, Matrix.mul_zero, Matrix.zero_mul] at hD
  have := congrFun (congrFun hD l) l
  rw [diagonal_apply_eq, Matrix.zero_apply] at this
  exact mem_of_prod η hη h Wt (ν0 l) this.symm

end NonPolarizableAndCovers
end
end
section
open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge NonPolarizableAndCovers.GenericFibreOfIntegralRep

noncomputable section
namespace NonPolarizableAndCovers.CyclotomicLocalWeights
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem localCyclotomic_mul₂ (a b : Γ p) : epsL (a * b) = epsL a * epsL b := by
  rw [epsL, epsL, epsL, ← map_mul, ← map_mul]; rfl

theorem eps_cont {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) (c : ℤ) :
    ContinuousOn (fun g => ((epsL g ^ c : (Qp p)ˣ) : Qp p)) H := by
  have t := ((local_admissibility_laws p).twist 1 H 1 (twL c 1) c fun g _ => tateTwist_val c 1 g).1 ((local_admissibility_laws p).triv 1 H ho).1
  have h2 := ((continuous_apply 0).comp (continuous_apply 0)).comp_continuousOn t.1.2.2
  refine h2.congr fun g _ => ?_
  show _ = (twL c 1 g).val 0 0
  rw [tateTwist_val]; simp

theorem rep_tw {H : Subgroup (Γ p)} {ρ : LRep p n} (c : ℤ) (h : IsRepL H ρ) : IsRepL H (twL c ρ) := by
  refine ⟨h.1, fun a ha b hb => Units.ext ?_, ?_⟩
  · rw [Units.val_mul, tateTwist_val, tateTwist_val, tateTwist_val, h.2.1 a ha b hb, localCyclotomic_mul₂, mul_zpow, Units.val_mul,
      Units.val_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  · exact ((eps_cont h.1 c).smul h.2.2).congr fun g _ => tateTwist_val c ρ g

theorem loc_mem {j : Qb →+* Ql p} {k : Fld} {P : Ideal Zb} {g : Γ p} :
    g ∈ localGaloisComap j k P ↔ res j g ∈ loc k P := Subgroup.mem_comap

theorem ht_at {σ : Rep n (Ol p)} {k : Fld} [NumberField k] {P : Ideal Zb} {M : LocalLiftingRing.HodgeTateWeightFamily p}
    (hd : PadicHodge.deRhamWithHodgeTateWeights n p k P σ M) {j : Qb →+* Ql p} (hj : LocalLiftingRing.Induces j P) (δ : Γ p) :
    HasHT (localGaloisComap j k P) (localPullbackRep j σ) δ (M ((δ : Qp p →+* Qp p).comp j)) := by
  have hj' := ind_conj δ hj
  obtain ⟨hdr, hht⟩ := hd.2 _ hj'
  have hL := (local_admissibility_laws p).res n (localGaloisComap ((δ : Qp p →+* Qp p).comp j) k P) (localGaloisComap j k P)
    (localPullbackRep ((δ : Qp p →+* Qp p).comp j) σ) (localPullbackRep j σ) 1 δ⁻¹ (isOpen_localSubgroup₃ hj)
    (fun g hg => by
      rw [inv_inv, loc_mem, res_conj]; exact loc_mem.1 hg)
    (fun g hg => by
      rw [inv_inv, one_mul, inv_one, mul_one]
      show gen σ (res j g) = gen σ (res _ (δ * g * δ⁻¹))
      rw [res_conj])
  have h4 := (hL.2.2.2.1 ((local_admissibility_laws p).hodgeTateOfDeRham _ _ _ hdr)).2 δ (M ((δ : Qp p →+* Qp p).comp j))
  rw [mul_inv_cancel] at h4
  exact h4.1 hht

theorem wt_of {σ : Rep n (Ol p)} {k : Fld} [NumberField k] {P : Ideal Zb} {M : LocalLiftingRing.HodgeTateWeightFamily p} {lo hi : ℤ}
    (hd : PadicHodge.deRhamWithHodgeTateWeights n p k P σ M) (hb : ∀ j, LocalLiftingRing.Induces j P → ∀ x ∈ M j, lo ≤ x ∧ x ≤ hi)
    {j : Qb →+* Ql p} (hj : LocalLiftingRing.Induces j P) : PerfectRingCohomology.Wt (localGaloisComap j k P) (localPullbackRep j σ) (Set.Icc lo hi) := by
  intro γ i hi0
  have h := ht_at hd hj γ i
  rw [← h] at hi0
  exact hb _ (ind_conj γ hj) i (Multiset.count_ne_zero.1 hi0)

theorem loc_pkg (hS : SenSt p) {σ : Rep n (Ol p)} {k : Fld} [NumberField k] {P : Ideal Zb} {M : LocalLiftingRing.HodgeTateWeightFamily p} {lo hi : ℤ}
    (hl : lo ≤ hi) (hr : IsRep (Gal k) σ) (hs : PadicHodge.sst n p k P σ) (hd : PadicHodge.deRhamWithHodgeTateWeights n p k P σ M)
    (hb : ∀ j, LocalLiftingRing.Induces j P → ∀ x ∈ M j, lo ≤ x ∧ x ≤ hi) {j : Qb →+* Ql p} (hj : LocalLiftingRing.Induces j P) :
    InC p (localGaloisComap j k P) (fun _ ρ => SemistableCompatibility.IsSemistableBoundedWeights (localGaloisComap j k P) ρ (hi - lo).toNat) (twL lo (localPullbackRep j σ)) ∧
      IsHodgeTateLocal (localGaloisComap j k P) (twL lo (localPullbackRep j σ)) ∧
      HasHT (localGaloisComap j k P) (twL lo (localPullbackRep j σ)) 1 ((M j).map (· - lo)) ∧ IsIntegralRepOn (localGaloisComap j k P) (twL lo (localPullbackRep j σ)) := by
  have hI : IsIntegralRepOn (localGaloisComap j k P) (twL lo (localPullbackRep j σ)) := IsIntegralRepOn.tw (fun g _ a b => gen_le σ _ a b) lo
  have hw := wt_of hd hb hj
  have hsw : SemistableCompatibility.SWt (localGaloisComap j k P) (twL lo (localPullbackRep j σ)) (Set.Icc 0 ((hi - lo).toNat : ℤ)) := by
    obtain ⟨-, h1, -, h4⟩ := (local_admissibility_laws p).twist n (localGaloisComap j k P) (localPullbackRep j σ) (twL lo (localPullbackRep j σ)) lo
      fun g _ => tateTwist_val lo _ g
    refine ⟨h1 (hs.2 j hj), fun γ i hi0 => ?_⟩
    rw [h4] at hi0
    obtain ⟨a, b⟩ := hw γ (i + lo) hi0
    rw [Int.toNat_of_nonneg (sub_nonneg.2 hl)]
    exact ⟨by linarith, by linarith⟩
  have hdr := (hd.2 j hj)
  have hH := (local_admissibility_laws p).hodgeTateOfDeRham _ _ _ hdr.1
  have hR : IsRepL (localGaloisComap j k P) (twL lo (localPullbackRep j σ)) := rep_tw lo (isRep_local_pullback hj hr)
  refine ⟨(hS _ _ (isOpen_localSubgroup₃ hj)).2 n _ hI hsw, ⟨hR, fun γ => ?_⟩, hasHT_of_epsL_zpow_twist (local_admissibility_laws p) lo
    (fun g _ => tateTwist_val lo _ g) hdr.2, hI⟩
  obtain ⟨M', hc, hM'⟩ := hH.2 γ
  exact ⟨M'.map (· - lo), by rw [Multiset.card_map, hc], hasHT_of_epsL_zpow_twist (local_admissibility_laws p) lo (fun g _ => tateTwist_val lo _ g) hM'⟩

end NonPolarizableAndCovers.CyclotomicLocalWeights
end
end
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge NonPolarizableAndCovers.GenericFibreOfIntegralRep

noncomputable section
namespace NonPolarizableAndCovers.CharacterTwistCoefficients
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def chi (g : G) : (Ql p)ˣ := Units.map (algebraMap ℤ_[p] (Ql p)).toMonoidHom (cyclotomicCharacter Qb p g.toRingEquiv)

theorem chi_mul (a b : G) : (chi (a * b) : (Ql p)ˣ) = chi a * chi b := by
  rw [chi, chi, chi, ← map_mul, ← map_mul]; rfl

theorem chi_val (g : G) : ((chi g : (Ql p)ˣ) : Ql p) = eps p g := by
  rw [chi, eps]; rfl

theorem chi_res (j : Qb →+* Ql p) (g : Γ p) : (chi (res j g) : (Ql p)ˣ) = epsL g :=
  Units.ext (by rw [chi_val]; exact (trans p).eps j g)

theorem norm_chi (g : G) (c : ℤ) : ‖((chi g ^ c : (Ql p)ˣ) : Ql p)‖ = 1 := by
  rw [Units.val_zpow_eq_zpow_val, norm_zpow, chi]
  have : ‖algebraMap ℤ_[p] (Ql p) ((cyclotomicCharacter Qb p g.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p])‖ = 1 := by
    rw [norm_algebraMap_padicInt_eq]; exact PadicInt.isUnit_iff.1 (Units.isUnit _)
  simp only [Units.coe_map]
  rw [show ((algebraMap ℤ_[p] (Ql p)).toMonoidHom : ℤ_[p] → Ql p) = algebraMap ℤ_[p] (Ql p) from rfl, this, one_zpow]

def twG (c : ℤ) (ρ : Rep n (Ol p)) (g : G) : GL (Fin n) (Ql p) :=
  Units.map (algebraMap (Ql p) (Matrix (Fin n) (Fin n) (Ql p))).toMonoidHom (chi g ^ c) * gen ρ g

theorem twistedRep_val (c : ℤ) (ρ : Rep n (Ol p)) (g : G) :
    (twG c ρ g).val = ((chi g ^ c : (Ql p)ˣ) : Ql p) • (gen ρ g).val := by
  rw [twG, Units.val_mul, Matrix.smul_eq_diagonal_mul]; rfl

theorem gen_one {k : Fld} {ρ : Rep n (Ol p)} (hr : IsRep (Gal k) ρ) : gen ρ 1 = 1 := by
  have h := gen_mul hr 1 (Gal k).one_mem 1 (Gal k).one_mem
  rw [mul_one] at h
  exact (mul_eq_left.1 h.symm)

theorem twistedRep_mul {k : Fld} {ρ : Rep n (Ol p)} (hr : IsRep (Gal k) ρ) (c : ℤ) :
    ∀ a ∈ Gal k, ∀ b ∈ Gal k, twG c ρ (a * b) = twG c ρ a * twG c ρ b := fun a ha b hb => by
  ext1
  rw [Units.val_mul, twistedRep_val, twistedRep_val, twistedRep_val, gen_mul hr a ha b hb, chi_mul, mul_zpow, Units.val_mul,
    Units.val_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

def twH {k : Fld} {ρ : Rep n (Ol p)} (hr : IsRep (Gal k) ρ) (c : ℤ) : Gal k →* GL (Fin n) (Ql p) :=
  MonoidHom.mk' (fun g => twG c ρ g.1) fun a b => twistedRep_mul hr c a.1 a.2 b.1 b.2

theorem twistedHom_val {k : Fld} {ρ : Rep n (Ol p)} (hr : IsRep (Gal k) ρ) (c : ℤ) (g : Gal k) :
    (twH hr c g).val = ((chi g.1 ^ c : (Ql p)ˣ) : Ql p) • (gen ρ g.1).val := twistedRep_val c ρ g.1

theorem norm_twistedHom_le_one {k : Fld} {ρ : Rep n (Ol p)} (hr : IsRep (Gal k) ρ) (c : ℤ) (g : Gal k) (a b : Fin n) :
    ‖(twH hr c g).val a b‖ ≤ 1 := by
  rw [twistedHom_val, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_chi, one_mul]; exact gen_le ρ _ a b

theorem exists_finite_field_twistedHom_mem {k : Fld} {ρ : Rep n (Ol p)} (hr : IsRep (Gal k) ρ) (c : ℤ) :
    ∃ E : PadicCoeffField p, FiniteDimensional ℚ_[p] E ∧ ∀ g a b, (twH hr c g).val a b ∈ E := by
  obtain ⟨E, hE, h⟩ := AutomorphicRepresentationsGL.LB.def_fld (ρ := gen ρ) (k := k) ⟨fun a ha b hb => gen_mul hr a ha b hb, hr.2⟩
  refine ⟨E, hE, fun g a b => ?_⟩
  rw [twistedHom_val, Matrix.smul_apply, smul_eq_mul, Units.val_zpow_eq_zpow_val]
  refine mul_mem (zpow_mem ?_ c) (h g.1 g.2 a b)
  rw [chi_val, eps]
  exact E.algebraMap_mem _

theorem span_twistedHom_eq_top {k : Fld} {ρ : Rep n (Ol p)} (hr : IsRep (Gal k) ρ) (hirr : Irr (Gal k) (gen ρ)) (c : ℤ) :
    Submodule.span (Ql p) (Set.range fun g => (twH hr c g).val) = ⊤ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact eq_top_iff.2 fun x _ => by rw [Subsingleton.elim x 0]; exact zero_mem _
  · let gH : Gal k →* GL (Fin n) (Ql p) := MonoidHom.mk' (fun g => gen ρ g.1) fun a b => gen_mul hr a.1 a.2 b.1 b.2
    have hb := AutomorphyLifting.Q.BurnsideAndUltralimits.burnside_span_eq_top_of_irreducible hn (H := gH.range)
      (fun V hV => hirr V fun h hh v hv => hV _ ⟨⟨h, hh⟩, rfl⟩ v hv)
    rw [eq_top_iff, ← hb, Submodule.span_le]
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    have e : (gH g).val = (((chi g.1 ^ c)⁻¹ : (Ql p)ˣ) : Ql p) • (twH hr c g).val := by
      rw [twistedHom_val, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]; rfl
    show (gH g).val ∈ _
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)

def twistedCoefficients {k : Fld} (c : ℤ) (f : Gal k →₀ Ql p) : G →₀ Ql p :=
  f.sum fun g a => Finsupp.single g.1 (a * (chi g.1 ^ c : (Ql p)ˣ))

theorem twistedCoeff_sum {k : Fld} (c : ℤ) (f : Gal k →₀ Ql p) (A : G → Matrix (Fin n) (Fin n) (Ql p)) :
    ((twistedCoefficients c f).sum fun g a => a • A g) = f.sum fun g a => a • (((chi g.1 ^ c : (Ql p)ˣ) : Ql p) • A g.1) := by
  rw [twistedCoefficients, Finsupp.sum_sum_index (h := fun g a => a • A g) (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  refine Finsupp.sum_congr fun g _ => ?_
  rw [Finsupp.sum_single_index (h := fun g a => a • A g) (zero_smul _ _), mul_smul]

theorem twistedCoeff_support_mem_and_norm_le {k : Fld} (c : ℤ) {f : Gal k →₀ Ql p} (hf : ∀ g, ‖f g‖ ≤ 1) :
    ∀ g ∈ (twistedCoefficients c f).support, g ∈ Gal k ∧ ‖twistedCoefficients c f g‖ ≤ 1 := by
  intro g hg
  constructor
  · obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum hg)
    rw [Finsupp.mem_support_iff, Finsupp.single_apply] at ha
    split_ifs at ha with h
    · rw [← h]; exact a.2
    · exact absurd rfl ha
  · rw [twistedCoefficients, Finsupp.sum_apply]
    simp only [Finsupp.sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun a _ => ?_
    rw [Finsupp.single_apply]
    split_ifs
    · rw [norm_mul, norm_chi, mul_one]; exact hf a
    · simp

end NonPolarizableAndCovers.CharacterTwistCoefficients
end
end
section
open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge NonPolarizableAndCovers.GenericFibreOfIntegralRep NonPolarizableAndCovers.CyclotomicLocalWeights NonPolarizableAndCovers.CharacterTwistCoefficients

noncomputable section
namespace NonPolarizableAndCovers.TwistWeightsNodup
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def Hyp (s : Prop) {d : ℕ} (lo hi : ℤ) (k : Fld) (P : Ideal Zb) (ρ : Rep d (Ol p)) (u : Ql p) : Prop :=
  ∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (n : J → ℕ) (σ : ∀ j, Rep (n j) (Ol p)),
    (∀ j, IsRep (Gal k) (σ j) ∧ RegAt s lo hi k P (σ j)) ∧
    ∀ c : G →₀ Ql p, (∀ g ∈ c.support, g ∈ Gal k ∧ ‖c g‖ ≤ 1) → (∀ j, (c.sum fun g x => x • (gen (σ j) g).val) = 0) →
      ∀ i j, ‖(u • c.sum fun g x => x • (gen ρ g).val) i j‖ ≤ ‖(p : Ql p)‖ ^ m

theorem tw_eq (c : ℤ) (j : Qb →+* Ql p) (ρ : Rep n (Ol p)) (g : Γ p) :
    twL c (localPullbackRep j ρ) g = twG c ρ (res j g) := by
  rw [twG, chi_res]; rfl

theorem sum_twistedHom_eq {k : Fld} {τ : Rep n (Ol p)} (hτ : IsRep (Gal k) τ) (c : ℤ) (f : Gal k →₀ Ql p) :
    (f.sum fun g a => a • (twH hτ c g).val) = (twistedCoefficients c f).sum fun g a => a • (gen τ g).val := by
  rw [twistedCoeff_sum]
  exact Finsupp.sum_congr fun g _ => by rw [twistedHom_val]

theorem nodup_of (hD : DistL p) (hS : SenSt p) {s : Prop} {d : ℕ} {lo hi : ℤ} {k : Fld} [NumberField k]
    {P : Ideal Zb} {ρ : Rep d (Ol p)} {u : Ql p} (hl : lo ≤ hi) (hr : IsRep (Gal k) ρ) (hirr : Irr (Gal k) (gen ρ))
    (hu : u ≠ 0) (hh : Hyp s lo hi k P ρ u) {M : LocalLiftingRing.HodgeTateWeightFamily p} (hs : PadicHodge.sst d p k P ρ) (hd : PadicHodge.deRhamWithHodgeTateWeights d p k P ρ M)
    (hb : ∀ j, LocalLiftingRing.Induces j P → ∀ x ∈ M j, lo ≤ x ∧ x ≤ hi) {j : Qb →+* Ql p} (hj : LocalLiftingRing.Induces j P) :
    (M j).Nodup := by
  let i : localGaloisComap j k P →* Gal k := ((res j).comp (localGaloisComap j k P).subtype).codRestrict (Gal k) fun g => mem_gal g.2
  obtain ⟨hC, hI, hH, -⟩ := loc_pkg hS hl hr hs hd hb hj
  refine Multiset.Nodup.of_map (· - lo) (hD d (Gal k) (localGaloisComap j k P) i
    (fun _ τ => SemistableCompatibility.IsSemistableBoundedWeights (localGaloisComap j k P) τ (hi - lo).toNat) (twH hr lo) (twL lo (localPullbackRep j ρ)) 1 ((M j).map (· - lo)) u
    (isOpen_localSubgroup₃ hj) (hS _ _ (isOpen_localSubgroup₃ hj)).1 (fun g => tw_eq lo j ρ g) (norm_twistedHom_le_one hr lo) (exists_finite_field_twistedHom_mem hr lo)
    (span_twistedHom_eq_top hr hirr lo) hC hI hH hu fun m => ?_)
  obtain ⟨J, _, n, σ, hσ, hc⟩ := hh m
  refine ⟨J, inferInstance, n, fun b => twH (hσ b).1 lo, fun b => twL lo (localPullbackRep j (σ b)), fun b => ?_,
    fun c hc1 hc0 a b => ?_⟩
  · obtain ⟨hrb, -, hsb, Mb, hdb, hbb⟩ := hσ b
    obtain ⟨hC', hI', hH', -⟩ := loc_pkg hS hl hrb hsb hdb (fun j' hj' => (hbb j' hj').2) hj
    exact ⟨fun g => tw_eq lo j (σ b) g, norm_twistedHom_le_one hrb lo, exists_finite_field_twistedHom_mem hrb lo, hC', hI', _, hH',
      (hbb j hj).1.map sub_left_injective⟩
  · rw [sum_twistedHom_eq hr]
    exact hc (twistedCoefficients lo c) (twistedCoeff_support_mem_and_norm_le lo hc1) (fun b => by rw [← sum_twistedHom_eq (hσ b).1]; exact hc0 b) a b

end NonPolarizableAndCovers.TwistWeightsNodup
end
end
section
open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge NonPolarizableAndCovers.GenericFibreOfIntegralRep NonPolarizableAndCovers.TwistWeightsNodup

noncomputable section
namespace NonPolarizableAndCovers.LimitCoefficientSum
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def cq (c : G →₀ ℤ_[p]) : G →₀ Ql p := c.mapRange (algebraMap ℤ_[p] (Ql p)) (map_zero _)

theorem sum_cq_smul_eq (c : G →₀ ℤ_[p]) (A : G → Matrix (Fin n) (Fin n) (Ql p)) :
    ((cq c).sum fun g x => x • A g) = c.sum fun g a => a • A g := by
  rw [cq, Finsupp.sum_mapRange_index (h := fun g x => x • A g) (fun _ => zero_smul _ _)]
  exact Finsupp.sum_congr fun g _ => algebraMap_smul (Ql p) _ _

theorem mem_gal_and_norm_le_one_of_mem_support_cq {k : Fld} {P : Ideal Zb} (c : G →₀ ℤ_[p]) (hc : ∀ g ∈ c.support, g ∈ loc k P) :
    ∀ g ∈ (cq c).support, g ∈ Gal k ∧ ‖cq c g‖ ≤ 1 := fun g hg => by
  have hg' := Finsupp.support_mapRange hg
  refine ⟨(Subgroup.mem_inf.1 (hc g hg')).2, ?_⟩
  rw [cq, Finsupp.mapRange_apply, norm_algebraMap_padicInt_eq]
  exact PadicInt.norm_le_one _

theorem regularAt_of_algebra_limit (A1 : FramedDeformation.CrystallineBox.AlgBox) (A2 : SemistableCompatibility.CrystallineLimits.AlgBox) (hD : DistL p) (hS : SenSt p) (s : Prop) (d : ℕ) (lo hi : ℤ)
    (k : Fld) [NumberField k] (P : Ideal Zb) (ρ : Rep d (Ol p)) (u : Ql p) (hl : lo ≤ hi) (hP : P.IsMaximal)
    (hp : (p : Zb) ∈ P) (hr : IsRep (Gal k) ρ) (hirr : Irr (Gal k) (gen ρ)) (hu : u ≠ 0)
    (hh : Hyp s lo hi k P ρ u) : RegAt s lo hi k P ρ := by
  have hat : LocalLiftingRing.At p k P := ⟨inferInstance, hP, hp⟩
  have hrl : IsRep (loc k P) ρ := isRep_loc hr
  have hbox2 : SemistableCompatibility.IsSemistableWeightsInRange d lo hi k P ρ := A2 p d lo hi k P ρ u hl hat hrl hu fun m => by
    obtain ⟨J, _, n, σ, hσ, hc⟩ := hh m
    refine ⟨J, inferInstance, n, σ, loc k P, subset_rfl, subset_closure, fun j => ?_, fun c hc1 hc0 a b => ?_⟩
    · obtain ⟨-, -, hsb, Mb, hdb, hbb⟩ := hσ j
      exact ⟨hsb, Mb, hdb, fun j' hj' => (hbb j' hj').2⟩
    · rw [← sum_cq_smul_eq]
      exact hc (cq c) (mem_gal_and_norm_le_one_of_mem_support_cq c hc1) (fun j => by rw [sum_cq_smul_eq]; exact hc0 j) a b
  have hbox1 : s → AutomorphyLifting.X.IsCrystallineWeightsIn d lo hi k P ρ := fun hs => A1 p d lo hi k P ρ u hl hat hrl hu fun m => by
    obtain ⟨J, _, n, σ, hσ, hc⟩ := hh m
    refine ⟨J, inferInstance, n, σ, loc k P, subset_rfl, subset_closure, fun j => ?_, fun c hc1 hc0 a b => ?_⟩
    · obtain ⟨-, hcb, -, Mb, hdb, hbb⟩ := hσ j
      exact ⟨hcb hs, Mb, hdb, fun j' hj' => (hbb j' hj').2⟩
    · rw [← sum_cq_smul_eq]
      exact hc (cq c) (mem_gal_and_norm_le_one_of_mem_support_cq c hc1) (fun j => by rw [sum_cq_smul_eq]; exact hc0 j) a b
  obtain ⟨hsst, M, hdR, hbd⟩ := hbox2
  exact ⟨fun hs => (hbox1 hs).1, hsst, M, hdR, fun j hj =>
    ⟨nodup_of hD hS hl hr hirr hu hh hsst hdR hbd hj, hbd j hj⟩⟩

end NonPolarizableAndCovers.LimitCoefficientSum
end
end
section
open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement FramedDeformation.CrystallineBox.TraceLatticeStep FramedDeformation.CrystallineBox.SemisimpleLimitInBox HilbertGaloisRepresentation.A.PolynomialEvaluation

noncomputable section
namespace NonPolarizableAndCovers.IntegralBlockHypothesis
variable {p : ℕ} [Fact p.Prime] {n N d : ℕ}

def toO (a : Ql p) : Ol p := if h : ‖a‖ ≤ 1 then ⟨a, mem_padicClosureIntegers_iff_norm_le_one₂.2 h⟩ else 0

theorem coe_toIntegerRing_of_norm_le_one {a : Ql p} (h : ‖a‖ ≤ 1) : ((toO a : Ol p) : Ql p) = a := by rw [toO, dif_pos h]

def linO (H : Set G) (c : G →₀ Ql p) (x : G) : MvPolynomial H (Ol p) :=
  c.sum fun g a => MvPolynomial.C (toO a) * var H (x * g)

theorem eval_linearCombination_eq_sum_trace {H : Set G} (τ : Rep n (Ol p)) (c : G →₀ Ql p) {x : G}
    (hc : ∀ g ∈ c.support, x * g ∈ H ∧ ‖c g‖ ≤ 1) :
    ev H τ (linO H c x) = c.sum fun g a => a * (gen τ (x * g)).val.trace := by
  rw [linO, Finsupp.sum, map_sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [map_mul, ev_C, var, dif_pos (hc g hg).1, ev_X, TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra.gen_tr, coe_toIntegerRing_of_norm_le_one (hc g hg).2]

theorem tr_hom {H : Subgroup G} {τ : Rep n (Ol p)} (hτ : IsHom H τ) (c : G →₀ Ql p) (hc : ∀ g ∈ c.support, g ∈ H)
    {x : G} (hx : x ∈ H) :
    (c.sum fun g a => a * (gen τ (x * g)).val.trace) = ((gen τ x).val * c.sum fun g a => a • (gen τ g).val).trace := by
  rw [tr_sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  show c g * _ = c g • _
  rw [hτ.gen x hx g (hc g hg), smul_eq_mul]; rfl

theorem norm_mul_mul_apply_le₃ {X : Matrix (Fin d) (Fin N) (Ql p)} {A : Matrix (Fin N) (Fin N) (Ql p)} {Y : Matrix (Fin N) (Fin d) (Ql p)}
    {KX KY B : ℝ} (hX : ∀ a i, ‖X a i‖ ≤ KX) (hY : ∀ j b, ‖Y j b‖ ≤ KY) (hA : ∀ i j, ‖A i j‖ ≤ B)
    (h0 : 0 ≤ KX) (h1 : 0 ≤ KY) (h2 : 0 ≤ B) : ∀ a b, ‖(X * A * Y) a b‖ ≤ KX * B * KY := by
  intro a b
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_
  rw [norm_mul, Matrix.mul_apply]
  refine mul_le_mul ?_ (hY j b) (norm_nonneg _) (by positivity)
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hX a i) (hA i j) (norm_nonneg _) h0

theorem entry_le {a b : ℕ} (X : Matrix (Fin a) (Fin b) (Ql p)) (i : Fin a) (j : Fin b) :
    ‖X i j‖ ≤ ∑ i', ∑ j', ‖X i' j'‖ :=
  (Finset.single_le_sum (f := fun j' => ‖X i j'‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i' => ∑ j', ‖X i' j'‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))

theorem blk_zero {k : Fld} {τ : Rep N (Ol p)} {I : Type} [Fintype I] {m : I → ℕ} {σ : ∀ i, Rep (m i) (Ol p)}
    (hσ : ∀ i, IsRep (Gal k) (σ i)) (htr : ∀ g ∈ Gal k, (τ g).val.trace = ∑ i, (σ i g).val.trace)
    (c : G →₀ Ql p) (hc : ∀ g ∈ c.support, g ∈ Gal k) (h0 : ∀ i, (c.sum fun g x => x • (gen (σ i) g).val) = 0)
    {x : G} (hx : x ∈ Gal k) : (c.sum fun g a => a * (gen τ (x * g)).val.trace) = 0 := by
  have e : (c.sum fun g a => a * (gen τ (x * g)).val.trace) =
      ∑ i, c.sum fun g a => a * (gen (σ i) (x * g)).val.trace := by
    simp only [Finsupp.sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [← Finset.mul_sum, TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra.gen_tr, htr _ ((Gal k).mul_mem hx (hc g hg))]
    push_cast
    simp only [TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra.gen_tr]
  rw [e]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [tr_hom (hσ i).1 c hc hx, h0 i, Matrix.mul_zero, Matrix.trace_zero]

theorem hyp_of (T : FramedDeformation.CrystallineBox.TQs) {s : Prop} {lo hi : ℤ} {k : Fld} {P : Ideal Zb} {r : Rep N (Ol p)} {ρ : Rep d (Ol p)}
    {X : Matrix (Fin d) (Fin N) (Ql p)} {Y : Matrix (Fin N) (Fin d) (Ql p)} (hr : IsRep (Gal k) r)
    (hss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r)) (hlim : IsTraceLimit k r (BlkAt s lo hi k P)) (hXY : X * Y = 1)
    (hX : ∀ g ∈ Gal k, X * (gen r g).val = (gen ρ g).val * X) :
    ∃ a : ℕ, TwistWeightsNodup.Hyp s lo hi k P ρ ((p : Ql p) ^ a) := by
  obtain ⟨s0, C, hs0, hC, hB⟩ := T p N (Gal k) (gen r) hr.1.gen hss
  have hKX : 0 ≤ ∑ i', ∑ j', ‖X i' j'‖ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hKY : 0 ≤ ∑ i', ∑ j', ‖Y i' j'‖ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  set KX := ∑ i', ∑ j', ‖X i' j'‖
  set KY := ∑ i', ∑ j', ‖Y i' j'‖
  have hK : 0 < KX * C * KY + 1 := by positivity
  obtain ⟨a, ha⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hK) (FramedDeformation.CrystallineBox.SemisimpleLimitInBox.lt_one (l := p))
  have h1 : ‖(p : Ql p)‖ ^ a * (KX * C * KY) ≤ 1 := by
    have h2 := mul_lt_mul_of_pos_right ha hK
    rw [inv_mul_cancel₀ hK.ne'] at h2
    calc _ ≤ ‖(p : Ql p)‖ ^ a * (KX * C * KY + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ 1 := h2.le
  refine ⟨a, fun m => ?_⟩
  obtain ⟨J, _, ρs, D, hD, hcl, hQ, hrel⟩ := hlim m
  choose I hI n σ hσ htr using fun j => (hQ j).2
  obtain ⟨ε, ε0, hε⟩ := rel_of hD hcl (fun j => (hQ j).1) hr hrel
  letI : ∀ j, Fintype (I j) := hI
  refine ⟨Σ j, I j, inferInstance, fun b => n b.1 b.2, fun b => σ b.1 b.2, fun b => hσ b.1 b.2, fun c hc hc0 i j => ?_⟩
  have hcG : ∀ g ∈ c.support, g ∈ Gal k := fun g hg => (hc g hg).1
  have hAr : ∀ i j, ‖(c.sum fun g x => x • (gen r g).val) i j‖ ≤ C * ‖(p : Ql p)‖ ^ m := by
    have hXs : (c.sum fun g x => x • (gen r g).val) ∈
        Submodule.span (Ql p) ((fun g => (gen r g).val) '' (Gal k : Set G)) :=
      Submodule.sum_mem _ fun g hg => Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, hcG g hg, rfl⟩)
    exact hB _ hXs _ (by positivity) fun x hx => by
      have hx' := hs0 x hx
      have hcx : ∀ g ∈ c.support, x * g ∈ (Gal k : Set G) ∧ ‖c g‖ ≤ 1 :=
        fun g hg => ⟨(Gal k).mul_mem hx' (hcG g hg), (hc g hg).2⟩
      rw [← tr_hom hr.1 c hcG hx', ← eval_linearCombination_eq_sum_trace r c hcx]
      refine hε _ fun j => ?_
      rw [eval_linearCombination_eq_sum_trace (ρs j) c hcx, blk_zero (fun i => (hσ j i).1) (htr j) c hcG
        (fun i => hc0 ⟨j, i⟩) hx', norm_zero]
      exact ε0
  have hrho : (c.sum fun g x => x • (gen ρ g).val) = X * (c.sum fun g x => x • (gen r g).val) * Y := by
    rw [Finsupp.sum, Finsupp.sum, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, hX g (hcG g hg), Matrix.mul_assoc, hXY, Matrix.mul_one]
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_pow, hrho]
  have hb := norm_mul_mul_apply_le₃ (fun a i => entry_le X a i) (fun j b => entry_le Y j b) hAr hKX hKY (by positivity) i j
  calc ‖(p : Ql p)‖ ^ a * ‖(X * (c.sum fun g x => x • (gen r g).val) * Y) i j‖
      ≤ ‖(p : Ql p)‖ ^ a * (KX * (C * ‖(p : Ql p)‖ ^ m) * KY) := by gcongr
    _ = (‖(p : Ql p)‖ ^ a * (KX * C * KY)) * ‖(p : Ql p)‖ ^ m := by ring
    _ ≤ 1 * ‖(p : Ql p)‖ ^ m := by gcongr
    _ = ‖(p : Ql p)‖ ^ m := one_mul _

end NonPolarizableAndCovers.IntegralBlockHypothesis
end
end
section
open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement

theorem NonPolarizableAndCovers.regularAt_of_congruent_algebra_limit (A1 : FramedDeformation.CrystallineBox.AlgBox) (A2 : SemistableCompatibility.CrystallineLimits.AlgBox) (hDS : ∀ (p : ℕ) [Fact p.Prime], NonPolarizableAndCovers.DistL p ∧ NonPolarizableAndCovers.SenSt p)
    (s : Prop) : ∀ (p : ℕ) [Fact p.Prime] (d : ℕ) (lo hi : ℤ) (k : Fld) [NumberField k] (P : Ideal Zb) (ρ : Rep d (Ol p)) (u : Ql p),
  lo ≤ hi → P.IsMaximal → (p : Zb) ∈ P → IsRep (Gal k) ρ → Irr (Gal k) (gen ρ) → u ≠ 0 →
  (∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (n : J → ℕ) (σ : ∀ j, Rep (n j) (Ol p)), (∀ j, IsRep (Gal k) (σ j) ∧ NonPolarizableAndCovers.RegAt s lo hi k P (σ j)) ∧
    ∀ c : G →₀ Ql p, (∀ g ∈ c.support, g ∈ Gal k ∧ ‖c g‖ ≤ 1) → (∀ j, (c.sum fun g x => x • (gen (σ j) g).val) = 0) →
      ∀ i j, ‖(u • c.sum fun g x => x • (gen ρ g).val) i j‖ ≤ ‖(p : Ql p)‖ ^ m) → NonPolarizableAndCovers.RegAt s lo hi k P ρ :=
  fun p _ d lo hi k _ P ρ u hl hP hp hr hirr hu hh =>
    NonPolarizableAndCovers.LimitCoefficientSum.regularAt_of_algebra_limit A1 A2 (hDS p).1 (hDS p).2 s d lo hi k P ρ u hl hP hp hr hirr hu hh

theorem NonPolarizableAndCovers.torsionLimitImplication_holds : NonPolarizableAndCovers.TorsionLimitImplication := fun A1 A2 T hDS s p _ N d lo hi k _ P r ρ X Y hl hP hp hr hss hlim hρ hirr hXY hX => by
  obtain ⟨a, hh⟩ := NonPolarizableAndCovers.IntegralBlockHypothesis.hyp_of T hr hss hlim hXY hX
  exact NonPolarizableAndCovers.LimitCoefficientSum.regularAt_of_algebra_limit A1 A2 (hDS p).1 (hDS p).2 s d lo hi k P ρ _ hl hP hp hρ hirr
    (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)) hh

end
