import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RefinementsAtP.LocalDataOverP
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.DeepSubgroups
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.CrystallineCharacters
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.Transport
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Polytope.UnitMoves
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Points
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.LocalToGlobal
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.PolarisedStatement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.DworkArgument
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.DeRhamRestriction
section

open scoped Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink

noncomputable section
namespace PeriodModule.GlobalExtensionOfLocalRep
variable {l : ℕ} [Fact l.Prime] {N : ℕ}

theorem mem_integers_iff_norm_le_one₁₁ (x : Ql l) : x ∈ Ol l ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, PadicAlgCl.valuation_def, ← NNReal.coe_le_coe]
  simp

def IsIntegralInvertible (A : GL (Fin N) (Ql l)) : Prop :=
  (∀ a b, ‖(A : Matrix (Fin N) (Fin N) (Ql l)) a b‖ ≤ 1) ∧
    ∀ a b, ‖((A⁻¹ : GL (Fin N) (Ql l)) : Matrix (Fin N) (Fin N) (Ql l)) a b‖ ≤ 1

def toM (M : Matrix (Fin N) (Fin N) (Ql l)) (h : ∀ a b, ‖M a b‖ ≤ 1) : Matrix (Fin N) (Fin N) (Ol l) :=
  Matrix.of fun a b => ⟨M a b, (mem_integers_iff_norm_le_one₁₁ _).2 (h a b)⟩

theorem integralMatrix_map_subtype (M : Matrix (Fin N) (Fin N) (Ql l)) (h : ∀ a b, ‖M a b‖ ≤ 1) :
    (toM M h).map (Ol l).subtype = M := by
  ext a b; rfl

theorem map_inj {M M' : Matrix (Fin N) (Fin N) (Ol l)} (e : M.map (Ol l).subtype = M'.map (Ol l).subtype) :
    M = M' := by
  ext a b
  exact congrFun (congrFun e a) b

def lft (A : GL (Fin N) (Ql l)) : GL (Fin N) (Ol l) :=
  if h : IsIntegralInvertible A then
    { val := toM _ h.1, inv := toM _ h.2,
      val_inv := map_inj (by rw [Matrix.map_mul, integralMatrix_map_subtype, integralMatrix_map_subtype, Matrix.map_one _ (map_zero _) (map_one _)]; simp),
      inv_val := map_inj (by rw [Matrix.map_mul, integralMatrix_map_subtype, integralMatrix_map_subtype, Matrix.map_one _ (map_zero _) (map_one _)]; simp) }
  else 1

theorem integralLift_map_subtype {A : GL (Fin N) (Ql l)} (h : IsIntegralInvertible A) :
    ((lft A : GL (Fin N) (Ol l)) : Matrix (Fin N) (Fin N) (Ol l)).map (Ol l).subtype = A := by
  rw [lft, dif_pos h]; exact integralMatrix_map_subtype _ h.1

theorem generalLinearGroup_map_lft {A : GL (Fin N) (Ql l)} (h : IsIntegralInvertible A) :
    Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) (lft A) = A := by
  ext a b
  exact congrFun (congrFun (integralLift_map_subtype h) a) b

theorem integralLift_mul {A B : GL (Fin N) (Ql l)} (hA : IsIntegralInvertible A) (hB : IsIntegralInvertible B) (hAB : IsIntegralInvertible (A * B)) :
    lft (A * B) = lft A * lft B := by
  ext1
  apply map_inj
  rw [Units.val_mul, Matrix.map_mul, integralLift_map_subtype hA, integralLift_map_subtype hB, integralLift_map_subtype hAB]; rfl

def glb (j : Qb →+* Ql l) (H : Subgroup (Γ l)) (x : LRep l N) : Rep N (Ol l) := fun g =>
  if h : ∃ γ ∈ H, res j γ = g then lft (x h.choose) else 1

theorem glb_res_eq_lft (j : Qb →+* Ql l) (H : Subgroup (Γ l)) (x : LRep l N) {γ : Γ l} (hγ : γ ∈ H) :
    glb j H x (res j γ) = lft (x γ) := by
  have h : ∃ γ' ∈ H, res j γ' = res j γ := ⟨γ, hγ, rfl⟩
  rw [glb, dif_pos h, res_inj j h.choose_spec.2]

theorem glb_eq_one_of_not_exists (j : Qb →+* Ql l) (H : Subgroup (Γ l)) (x : LRep l N) {g : G} (hg : ¬ ∃ γ ∈ H, res j γ = g) :
    glb j H x g = 1 := by
  rw [glb, dif_neg hg]

variable {j : Qb →+* Ql l} {H : Subgroup (Γ l)} {x : LRep l N}

theorem pullL_glb (hx : ∀ γ ∈ H, IsIntegralInvertible (x γ)) {γ : Γ l} (hγ : γ ∈ H) : localPullbackRep j (glb j H x) γ = x γ := by
  rw [localPullbackRep, gen, glb_res_eq_lft j H x hγ, generalLinearGroup_map_lft (hx γ hγ)]

theorem real_glb_of_itg (hx : ∀ γ ∈ H, IsIntegralInvertible (x γ)) : SemistableCompatibility.Real j H (glb j H x) x := fun _ hγ => pullL_glb hx hγ

theorem isRep_loc_glb {P : Ideal Zb} (hP : Ind j P) {k : Fld} (hk : localGaloisComap j k P ≤ H)
    (hx : ∀ γ ∈ H, IsIntegralInvertible (x γ)) (hr : IsRepL H x) : IsRep (loc k P) (glb j H x) := by
  have hi : ∀ g ∈ loc k P, ∃ γ ∈ localGaloisComap j k P, res j γ = g := fun g hg => by
    have : g ∈ (loc k P : Set G) := hg
    rw [loc_image hP] at this; exact this
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · obtain ⟨α, hα, rfl⟩ := hi a ha
    obtain ⟨β, hβ, rfl⟩ := hi b hb
    have e := hr.2.1 _ (hk hα) _ (hk hβ)
    rw [← map_mul, glb_res_eq_lft _ _ _ (hk (mul_mem hα hβ)), glb_res_eq_lft _ _ _ (hk hα), glb_res_eq_lft _ _ _ (hk hβ), e]
    exact integralLift_mul (hx _ (hk hα)) (hx _ (hk hβ)) (by rw [← e]; exact hx _ (hk (mul_mem hα hβ)))
  · rw [show (loc k P : Set G) = res j '' localGaloisComap j k P from loc_image hP k,
      (res_homeo hP).1.isInducing.continuousOn_image_iff]
    refine (hr.2.2.mono hk).congr fun γ hγ => ?_
    show ((localPullbackRep j (glb j H x) γ : GL (Fin N) (Ql l)) : Matrix (Fin N) (Fin N) (Ql l)) = _
    rw [pullL_glb hx (hk hγ)]

end PeriodModule.GlobalExtensionOfLocalRep

end
end
section

open scoped Matrix Classical Pointwise
open PadicHodge PadicHodge.Z CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PeriodModule.GlobalExtensionOfLocalRep

noncomputable section
namespace PeriodModule.LocalPlaceData
variable {l : ℕ} [Fact l.Prime] {n : ℕ}

def Body (c : ℕ) (H : Subgroup (Γ l)) (S : Fin 2 → SemistableCompatibility.WeightChangeStepData l n 1) : Prop :=
  (∃ δ, (S 0).IsB δ) ∧ (∃ δ, ¬ (S 0).IsB δ) ∧
      (∀ (k : Fin 2) (e : ℕ) δ, e ≤ 1 →
        ((S k).IsB δ → StrictMono ((S k).wt e δ)) ∧ (¬ (S k).IsB δ → StrictAnti ((S k).wt e δ))) ∧
      (∀ (k : Fin 2) (e : ℕ), e ≤ 1 → IsGenericTuple ((S k).twistedFrobeniusEigenvalue e)) ∧
      (∀ k : Fin 2, (∀ δ l, ¬ (S k).IsB δ → (S k).lo δ + (n * 1 : ℕ) ≤ (S k).w δ l ∧
          (S k).w δ l + (n * 1 : ℕ) ≤ (S k).hi δ) ∧
        (∀ i δ, (S k).ew i δ = partialWeightSum ((S k).w δ) i) ∧ (∀ i δ, (S k).kB i δ = if (S k).IsB δ then (S k).g else 0) ∧
        ∀ i h, (S k).η i h = ∏ l : Fin (n * 1), if l.val < i then (S k).χ ((S k).blk l) h else 1) ∧
      (∀ (k : Fin 2) (b : Fin n) (H'' : Subgroup (Γ l)) (f'' : ℕ) (T'' : Finset (Γ l)) (ϖ : Qp l), H'' ≤ H →
        IsOpen (H'' : Set (Γ l)) → RDx H'' f'' → (∀ δ, ∃! δ', δ' ∈ T'' ∧ Classicality.SameFixedFieldEmbedding H'' δ δ') → (∀ h ∈ H'', h ϖ = ϖ) →
        ‖ϖ‖ ^ T''.card = ‖(l : Qp l)‖ ^ f'' →
        ‖(S k).bθ b ^ f'' / ∏ δ ∈ T'', (δ ϖ) ^ (S k).dθ b δ - 1‖ ≤ ‖(4 * (l : Qp l) ^ c)‖) ∧
      (∀ (k : Fin 2) (e : ℕ) (g : Γ l) (d : ℕ), e ≤ 1 → g ∈ H → 0 < d → Deg g 0 d → (∀ i : ℕ, 0 < i → epsL g ^ i ≠ 1) →
        ∀ (x y : Fin n) (ee : ℤ), (x ≠ y ∨ ee ≠ 0) → (S k).chi e x g ≠ epsL g ^ ee * (S k).chi e y g) ∧
      (∀ (k : Fin 2) (i : ℕ) δ, 1 ≤ i → i ≤ n * 1 → ¬ (S k).IsB δ → (S k).ew i δ ≤ (S k).g + i * (S k).lo δ) ∧
      (∀ (k : Fin 2) (e : ℕ), e ≤ 1 → ∃ (E : PadicHodge.PadicCoeffField l) (_ : FiniteDimensional ℚ_[l] E)
        (χE : Fin (n * 1) → Γ l → (PadicHodge.OE E)ˣ), Big H E ∧ ∀ x, Classicality.IsCrystallineCharacter H (S k).f (χE x)
          ((S k).twistedFrobeniusEigenvalue e x ^ (S k).f) (fun δ => (S k).wt e δ x) ∧
          ∀ h ∈ H, (((χE x h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp l) = (S k).chi e ((S k).blk x) h) ∧
      ∀ (k : Fin 2) (b : Fin n) (H'' : Subgroup (Γ l)) (T : Finset (Γ l)), H'' ≤ H → IsOpen (H'' : Set (Γ l)) →
        (∀ δ, ∃! δ', δ' ∈ T ∧ Classicality.SameFixedFieldEmbedding H'' δ δ') → ∀ x : Qp l, ‖x‖ = 1 → (∀ h ∈ H'', h x = x) →
        ‖∏ δ ∈ T, (δ x) ^ (S k).dθ b δ - 1‖ ≤ ‖(4 * (l : Qp l) ^ c)‖

structure PlaceHypotheses (K : Fld) (μ μ' : HodgeTateWeightFamily l) (R R' : Rep (n * 1) (Ol l)) (c : ℕ) (P : Ideal Zb) (j : Qb →+* Ql l)
    (E₀ : PadicHodge.PadicCoeffField l) (H : Subgroup (Γ l)) (S : Fin 2 → SemistableCompatibility.WeightChangeStepData l n 1) (E : PadicHodge.PadicCoeffField l) : Prop where
  op : IsOpen (H : Set (Γ l))
  le : H ≤ localGaloisComap j K P
  plc : SemistableCompatibility.LocalWeightChangeData H (fun _ => 1) c 2 S
  wt0 : ∀ δ : Γ l, Finset.univ.val.map ((S 0).wt 0 δ) = μ' ((δ : Ql l →+* Ql l).comp j)
  wt1 : ∀ δ : Γ l, Finset.univ.val.map ((S 1).wt 1 δ) = μ ((δ : Ql l →+* Ql l).comp j)
  mid : ∀ δ : Γ l, Finset.univ.val.map ((S 1).wt 0 δ) = Finset.univ.val.map ((S 0).wt 1 δ)
  body : Body c H S
  val : ∀ (k : Fin 2) (e : ℕ), e ≤ 1 → ∀ (b : Fin n), ∀ h ∈ H, (((S k).chi e b h : (Qp l)ˣ) : Qp l) ∈ E
  prod : ∀ (k k' : Fin 2) (e e' : ℕ) (g g' : Γ l) (d d' : ℕ), e ≤ 1 → e' ≤ 1 → g ∈ H → g' ∈ H → 0 < d → 0 < d' →
    Deg g 0 d → Deg g' 0 d' → ∀ x y : Fin n, (((S k).chi e x g : (Qp l)ˣ) : Qp l) ∉ E₀ ∧
      ((((S k).chi e x g * (S k').chi e' y g' : (Qp l)ˣ)) : Qp l) ∉ E₀
  relA : Rel (localPullbackRep j R') ((S 0).pt (fun _ => 1) 0)
  relB : Rel ((S 1).pt (fun _ => 1) 1) (localPullbackRep j R)
  pt : ∀ (k : Fin 2) (e : ℕ), e ≤ 1 → (∀ h ∈ H, IsIntegralInvertible ((S k).pt (fun _ => 1) e h)) ∧
    Crys H ((S k).pt (fun _ => 1) e) ∧ DeR H ((S k).pt (fun _ => 1) e) ∧
    ∀ δ, HasHT H ((S k).pt (fun _ => 1) e) δ (Finset.univ.val.map ((S k).wt e δ))

end PeriodModule.LocalPlaceData

end
end
section

open scoped Matrix Classical
open PadicHodge PeriodModule.GlobalExtensionOfLocalRep

noncomputable section
namespace PeriodModule.TupleLocalPoint
variable {l : ℕ} [Fact l.Prime] {n : ℕ}

def ix (i : Fin (n * 1)) : Fin n := (finProdFinEquiv.symm i).1

theorem sumCharTensor_one (χ : Fin n → Γ l → (Qp l)ˣ) :
    SemistableCompatibility.sumCharTensor χ (fun _ => (1 : LRep l 1)) = dgL fun i => χ (ix i) := by
  funext g
  ext i i'
  obtain ⟨⟨x, a⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨y, b⟩, rfl⟩ := finProdFinEquiv.surjective i'
  rw [EichlerShimuraIwahori.CharacterTupleApply.sumCharTensor_apply₂]
  have ha : a = 0 := Subsingleton.elim _ _
  have hb : b = 0 := Subsingleton.elim _ _
  subst ha hb
  simp only [dgL, ix, Equiv.symm_apply_apply, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h, if_neg]
    intro e
    exact h (congrArg Prod.fst (finProdFinEquiv.injective e))

theorem integral_diagonal_of_norm_le {ψ : Fin n → Γ l → (Qp l)ˣ} {g : Γ l} (h : ∀ i, ‖((ψ i g : (Qp l)ˣ) : Qp l)‖ ≤ 1 ∧
    ‖(((ψ i g)⁻¹ : (Qp l)ˣ) : Qp l)‖ ≤ 1) : IsIntegralInvertible (dgL ψ g) := by
  constructor
  · intro a b
    show ‖Matrix.diagonal (fun i => ((ψ i g : (Qp l)ˣ) : Qp l)) a b‖ ≤ 1
    rw [Matrix.diagonal_apply]; split_ifs with e
    · subst e; exact (h a).1
    · simp
  · intro a b
    show ‖Matrix.diagonal (fun i => (((ψ i g)⁻¹ : (Qp l)ˣ) : Qp l)) a b‖ ≤ 1
    rw [Matrix.diagonal_apply]; split_ifs with e
    · subst e; exact (h a).2
    · simp

theorem norm_unit_le_one_and_inv {E : PadicCoeffField l} (u : (OE E)ˣ) : ‖(((u : OE E) : Qp l))‖ ≤ 1 ∧
    ‖((((u⁻¹ : (OE E)ˣ) : OE E) : Qp l))‖ ≤ 1 := ⟨(u : OE E).2.2, ((u⁻¹ : (OE E)ˣ) : OE E).2.2⟩

theorem coe_unit_inv_eq_inv {E : PadicCoeffField l} (u : (OE E)ˣ) :
    ((((u⁻¹ : (OE E)ˣ) : OE E) : Qp l)) = (((u : OE E) : Qp l))⁻¹ := by
  refine (eq_inv_of_mul_eq_one_left ?_)
  have : ((u⁻¹ : (OE E)ˣ) : OE E) * (u : OE E) = 1 := by simp
  exact congrArg (fun z : OE E => (z : Qp l)) this

theorem loc_pt {H' : Subgroup (Γ l)} (o : IsOpen (H' : Set (Γ l))) {E : PadicCoeffField l} {χ : Fin n → Γ l → (Qp l)ˣ}
    {blk : Fin (n * 1) → Fin n} (hs : Function.Surjective blk) {η : Fin (n * 1) → Γ l → (OE E)ˣ}
    (hc : ∀ x, Crys H' (PeriodModule.chL (η x)))
    (hv : ∀ x, ∀ h ∈ H', (((η x h : (OE E)ˣ) : OE E) : Qp l) = χ (blk x) h) :
    (∀ h ∈ H', IsIntegralInvertible (SemistableCompatibility.sumCharTensor χ (fun _ => (1 : LRep l 1)) h)) ∧ Crys H' (SemistableCompatibility.sumCharTensor χ (fun _ => (1 : LRep l 1))) ∧
      DeR H' (SemistableCompatibility.sumCharTensor χ (fun _ => (1 : LRep l 1))) := by
  rw [sumCharTensor_one]
  have key : ∀ a : Fin n, ∃ x, blk x = a := hs
  have c1 : ∀ i : Fin (n * 1), Crys H' (dgL fun _ : Fin 1 => χ (ix i)) := fun i => by
    obtain ⟨x, hx⟩ := key (ix i)
    refine ((PadicHodge.local_admissibility_laws l).res 1 H' H' (PeriodModule.chL (η x)) _ 1 1 o (fun g hg => by simpa using hg)
      (fun g hg => ?_)).1 (hc x)
    simp only [inv_one, mul_one, one_mul]
    ext a b
    simp only [PeriodModule.chL, dgL, Matrix.diagonal_apply]
    split_ifs
    · rw [← hx, ← hv x g hg]; rfl
    · rfl
  have cr : Crys H' (dgL fun i => χ (ix i)) := ((PadicHodge.local_admissibility_laws l).diag _ H' _ o).1.2 c1
  refine ⟨fun h hh => integral_diagonal_of_norm_le fun i => ?_, cr, (PadicHodge.local_admissibility_laws l).cris_dR _ _ _ cr⟩
  obtain ⟨x, hx⟩ := key (ix i)
  have e := hv x h hh
  rw [hx] at e
  refine ⟨e ▸ (norm_unit_le_one_and_inv (η x h)).1, ?_⟩
  rw [Units.val_inv_eq_inv_val, ← e, ← coe_unit_inv_eq_inv]
  exact (norm_unit_le_one_and_inv (η x h)).2

end PeriodModule.TupleLocalPoint

end
end
section

open scoped Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink PeriodModule.GlobalExtensionOfLocalRep

noncomputable section
namespace PeriodModule.GlobalExtensionDeRham
variable {l : ℕ} [Fact l.Prime] {N : ℕ} {j : Qb →+* Ql l} {H : Subgroup (Γ l)} {x : LRep l N} {P : Ideal Zb}

theorem eq_on (hx : ∀ γ ∈ H, IsIntegralInvertible (x γ)) : ∀ g ∈ H, localPullbackRep j (glb j H x) g = x g := fun _ hg => pullL_glb hx hg

theorem crys_pull (hP : Ind j P) {k : Fld} [FiniteDimensional ℚ k] (hk : localGaloisComap j k P ≤ H)
    (hx : ∀ γ ∈ H, IsIntegralInvertible (x γ)) (hc : Crys H x) : Crys (localGaloisComap j k P) (localPullbackRep j (glb j H x)) :=
  ((PadicHodge.local_admissibility_laws l).res N H (localGaloisComap j k P) x (localPullbackRep j (glb j H x)) 1 1 (isOpen_localGaloisSubgroup hP k)
    (fun g hg => by simpa using hk hg) (fun g hg => by simpa using pullL_glb hx (hk hg))).1 hc

theorem cris_glb_of_crys (hP : Ind j P) {k : Fld} [FiniteDimensional ℚ k] (hk : localGaloisComap j k P ≤ H)
    (hx : ∀ γ ∈ H, IsIntegralInvertible (x γ)) (hc : Crys H x) : D.cris N l k P (glb j H x) :=
  ⟨⟨inferInstance, hP.max, Ind.mem hP, isRep_loc_glb hP hk hx hc.1⟩, fun _ hj' =>
    (local_properties_change_embedding (PadicHodge.local_admissibility_laws l) hP hj' _).1 (crys_pull hP hk hx hc)⟩

def htF (j : Qb →+* Ql l) (w : Γ l → Multiset ℤ) : LocalLiftingRing.HodgeTateWeightFamily l := fun j' =>
  if h : ∃ γ : Γ l, (γ : Ql l →+* Ql l).comp j = j' then w h.choose else 0

theorem comp_inj {γ γ' : Γ l} (h : (γ' : Ql l →+* Ql l).comp j = (γ : Ql l →+* Ql l).comp j) : γ' = γ := by
  apply res_inj j
  apply AlgEquiv.ext
  intro a
  apply j.injective
  rw [res_spec, res_spec]
  exact congrArg (fun f : Qb →+* Ql l => f a) h

theorem htF_comp (j : Qb →+* Ql l) (w : Γ l → Multiset ℤ) (γ : Γ l) :
    htF j w ((γ : Ql l →+* Ql l).comp j) = w γ := by
  have h : ∃ γ' : Γ l, (γ' : Ql l →+* Ql l).comp j = (γ : Ql l →+* Ql l).comp j := ⟨γ, rfl⟩
  rw [htF, dif_pos h, comp_inj h.choose_spec]

theorem dR_glb_of_deR (hP : Ind j P) {k : Fld} [FiniteDimensional ℚ k] (hk : localGaloisComap j k P ≤ H)
    (hx : ∀ γ ∈ H, IsIntegralInvertible (x γ)) (hr : IsRepL H x) (hD : DeR H x) (w : Γ l → Multiset ℤ)
    (hw : ∀ γ, HasHT H x γ (w γ)) : D.dR N l k P (glb j H x) (htF j w) := by
  have t := EichlerShimuraIwahori.LocalPropertyRestriction.tr (ρ := x) (ρ' := localPullbackRep j (glb j H x)) hr.1 (eq_on hx)
  have hh := (t.2.2.1 ((PadicHodge.local_admissibility_laws l).hodgeTateOfDeRham _ _ _ hD)).2
  exact EichlerShimuraIwahori.LocalPropertyAllPlaces.deRham_of_hasHodgeTateWeights hP hk (t.2.1 hD) _ fun γ => by rw [htF_comp]; exact (hh γ _).1 (hw γ)

end PeriodModule.GlobalExtensionDeRham

end
end
section

open scoped Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink

noncomputable section
namespace PeriodModule.HodgeTateWeightMatching
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {j : Qb →+* Ql l} {P : Ideal Zb}

theorem map_equiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℤ) :
    Finset.univ.val.map (f ∘ e) = Finset.univ.val.map f := by
  rw [← Multiset.map_map, ← Finset.map_univ_equiv e]
  rfl

theorem ht_match (hP : Ind j P) {K : Fld} [FiniteDimensional ℚ K] {R : Rep m (Ol l)} {μ : LocalLiftingRing.HodgeTateWeightFamily l}
    (hd : D.dR m l K P R μ) {k' : Fld} [FiniteDimensional ℚ k'] (le : K ≤ k') (hc : D.cris m l k' P R)
    {H : Subgroup (Γ l)} {χ : Fin m → Γ l → (Qp l)ˣ} {a : Γ l → Fin m → ℤ}
    (hch : PhiModuleTheory.P.Chr H χ a) (o : IsOpen (H : Set (Γ l))) (r : Rel (localPullbackRep j R) (dgL χ)) (δ : Γ l) :
    Finset.univ.val.map (a δ) = μ ((δ : Ql l →+* Ql l).comp j) := by
  have L := PadicHodge.local_admissibility_laws l
  have c' : Crys (localGaloisComap j k' P) (localPullbackRep j R) := hc.2 j hP
  obtain ⟨H', c2, e2⟩ := PhiModuleTheory.P.rel_ht r c'
  have dK := (hd.2 j hP).1
  have h1 : HasHT (localGaloisComap j k' P) (localPullbackRep j R) δ (μ ((δ : Ql l →+* Ql l).comp j)) :=
    ((EichlerShimuraIwahori.LocalPropertyRestriction.rs (isOpen_localGaloisSubgroup hP k') (BreuilKisin.PointClosedness.locH_anti₂ le)).2.2.1 (L.hodgeTateOfDeRham _ _ _ dK)).2 δ _ |>.1 (hd.ht hP δ)
  have h2 : HasHT H' (dgL χ) δ (μ ((δ : Ql l →+* Ql l).comp j)) := (e2 δ _).1 h1
  have ct : ∀ i, Crys H (dgL fun _ : Fin 1 => χ i) := fun i => (hch i).1
  have h3 : HasHT H (dgL χ) δ (Finset.univ.val.map (a δ)) :=
    (L.diag m H χ o).2.2 δ (a δ) fun i => ⟨L.hodgeTateOfDeRham _ _ _ (L.cris_dR _ _ _ (ct i)), (hch i).2 δ⟩
  have cH : Crys H (dgL χ) := (L.diag m H χ o).1.2 ct
  have o' : IsOpen (H' : Set (Γ l)) := c2.1.1
  have oo : IsOpen ((H ⊓ H' : Subgroup (Γ l)) : Set (Γ l)) := o.inter o'
  have t3 := ((EichlerShimuraIwahori.LocalPropertyRestriction.rs oo inf_le_left).2.2.1 (L.hodgeTateOfDeRham _ _ _ (L.cris_dR _ _ _ cH))).2 δ _ |>.1 h3
  have t2 := ((EichlerShimuraIwahori.LocalPropertyRestriction.rs oo inf_le_right).2.2.1 (L.hodgeTateOfDeRham _ _ _ (L.cris_dR _ _ _ c2))).2 δ _ |>.1 h2
  exact t3.uniq t2

end PeriodModule.HodgeTateWeightMatching

end
end
section

open scoped Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink PeriodModule.GlobalExtensionOfLocalRep

noncomputable section
namespace PeriodModule.LocalSubgroupRestriction
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {j : Qb →+* Ql l} {P : Ideal Zb}

theorem isRep_le {H H' : Subgroup G} {σ : Rep m (Ol l)} (h : IsRep H' σ) (le : H ≤ H') : IsRep H σ :=
  ⟨fun a ha b hb => h.1 a (le ha) b (le hb), h.2.mono le⟩

theorem localSubgroup_mono {k k' : Fld} (hle : loc k P ≤ loc k' P) : localGaloisComap j k P ≤ localGaloisComap j k' P := fun _ hg => hle hg

theorem cris_le {k k' : Fld} [FiniteDimensional ℚ k] (hle : loc k P ≤ loc k' P) {σ : Rep m (Ol l)}
    (h : D.cris m l k' P σ) : D.cris m l k P σ :=
  ⟨⟨inferInstance, h.1.2.1, h.1.2.2.1, isRep_le h.1.2.2.2 hle⟩, fun j hj =>
    ((PadicHodge.local_admissibility_laws l).res m _ _ _ _ 1 1 (isOpen_localGaloisSubgroup hj k) (fun g hg => by simpa using localSubgroup_mono hle hg)
      (fun g _ => by simp)).1 (h.2 j hj)⟩

theorem dR_of_loc_le {k k' : Fld} [FiniteDimensional ℚ k] (hle : loc k P ≤ loc k' P) {σ : Rep m (Ol l)} {M : LocalLiftingRing.HodgeTateWeightFamily l}
    (h : D.dR m l k' P σ M) : D.dR m l k P σ M := by
  refine ⟨⟨inferInstance, h.1.2.1, h.1.2.2.1, isRep_le h.1.2.2.2 hle⟩, fun j hj => ?_⟩
  have r := EichlerShimuraIwahori.LocalPropertyRestriction.rs (ρ := localPullbackRep j σ) (isOpen_localGaloisSubgroup hj k) (localSubgroup_mono (j := j) hle)
  exact ⟨r.2.1 (h.2 j hj).1, ((r.2.2.1 ((PadicHodge.local_admissibility_laws l).hodgeTateOfDeRham _ _ _ (h.2 j hj).1)).2 1 _).1 (h.2 j hj).2⟩

variable {N : ℕ} {H : Subgroup (Γ l)} {x : LRep l N}

theorem crystalline_pullback_globalExtension (hx : ∀ γ ∈ H, IsIntegralInvertible (x γ)) (hc : Crys H x) : Crys H (localPullbackRep j (glb j H x)) :=
  ((PadicHodge.local_admissibility_laws l).res N H H x _ 1 1 hc.1.1 (fun g hg => by simpa using hg)
    (fun g hg => by simpa using pullL_glb hx hg)).1 hc

theorem isIntegralRep_of_forall_integral (hx : ∀ γ ∈ H, IsIntegralInvertible (x γ)) : IsIntegralRepOn H x := fun g hg a b => (hx g hg).1 a b

theorem rel_pullL_glb_right (hx : ∀ γ ∈ H, IsIntegralInvertible (x γ)) (hc : Crys H x) : Rel x (localPullbackRep j (glb j H x)) :=
  Relation.ReflTransGen.single (Or.inl ⟨H, 1, hc, isIntegralRep_of_forall_integral hx, integral_pullback₅ H _, fun g hg => by
    rw [pullL_glb hx hg]; simp⟩)

theorem rel_pullL_glb_left (hx : ∀ γ ∈ H, IsIntegralInvertible (x γ)) (hc : Crys H x) : Rel (localPullbackRep j (glb j H x)) x :=
  Relation.ReflTransGen.single (Or.inl ⟨H, 1, crystalline_pullback_globalExtension hx hc, integral_pullback₅ H _, isIntegralRep_of_forall_integral hx, fun g hg => by
    rw [pullL_glb hx hg]; simp⟩)

def cut {n : ℕ} {α : Type} (χ : Fin (n * 1) → α) : Fin n → α := fun i => χ (finCongr (Nat.mul_one n).symm i)

theorem toSizeMulOne_diagonal_cut {n : ℕ} (χ : Fin (n * 1) → Γ l → (Qp l)ˣ) : PeriodModule.toSizeMulOne (dgL (cut χ)) = dgL χ := by
  funext g
  ext a b
  obtain ⟨a', rfl⟩ := (finCongr (Nat.mul_one n).symm).surjective a
  obtain ⟨b', rfl⟩ := (finCongr (Nat.mul_one n).symm).surjective b
  simp [PeriodModule.toSizeMulOne, dgL, cut, Matrix.diagonal_apply]

end PeriodModule.LocalSubgroupRestriction

end
end
section

open scoped Matrix Classical Pointwise
open PadicHodge PadicHodge.Z CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PeriodModule.GlobalExtensionOfLocalRep PeriodModule.LocalPlaceData

noncomputable section
namespace PeriodModule.PlaceDataConstruction
variable {l : ℕ} [Fact l.Prime] {n : ℕ}

theorem break_finCongr_iff {n m : ℕ} (h : n = m) {G : Type} (a : G → Fin m → ℤ) (k : ℕ) :
    PhiModuleTheory.P.Brk (fun δ i => a δ (finCongr h i)) k ↔ PhiModuleTheory.P.Brk a k := by
  subst h; rfl

theorem open_chr {m : ℕ} (hm : 0 < m) {H : Subgroup (Γ l)} {χ : Fin m → Γ l → (Qp l)ˣ} {a : Γ l → Fin m → ℤ}
    (h : PhiModuleTheory.P.Chr H χ a) : IsOpen (H : Set (Γ l)) := (h ⟨0, hm⟩).1.1.1

theorem blk_surj (S : SemistableCompatibility.WeightChangeStepData l n 1) : Function.Surjective S.blk := fun b =>
  ⟨S.ord.symm (b, 0), by simp [SemistableCompatibility.WeightChangeStepData.blk]⟩

theorem place (hDL : DiagLoc l) (hn : 1 < n) (c : ℕ) {K : Fld} [FiniteDimensional ℚ K] {μ μ' : HodgeTateWeightFamily l}
    {R R' : Rep (n * 1) (Ol l)} (pcR : DeRhamReciprocity.IsPotCrystallineWithWeights K μ R) (pcR' : DeRhamReciprocity.IsPotCrystallineWithWeights K μ' R') (nbR : DeRhamReciprocity.IsBreakFreeDiagonalisable R)
    (nbR' : DeRhamReciprocity.IsBreakFreeDiagonalisable R') {P : Ideal Zb} {j : Qb →+* Ql l} (hj : Ind j P) (E₀ : PadicHodge.PadicCoeffField l)
    [FiniteDimensional ℚ_[l] E₀] :
    ∃ (H : Subgroup (Γ l)) (S : Fin 2 → SemistableCompatibility.WeightChangeStepData l n 1) (E : PadicHodge.PadicCoeffField l), FiniteDimensional ℚ_[l] E ∧ E₀ ≤ E ∧
      PlaceHypotheses K μ μ' R R' c P j E₀ H S E := by
  have hPm := hj.max
  have hl := LarsenPink.Ind.mem hj
  have hn1 : 0 < n * 1 := by omega
  obtain ⟨H₁, χ'₀, a'₀, ch', inj', nb', rel'⟩ := nbR' P j hPm hl hj
  obtain ⟨H₂, χ₀, a₀, ch, inj, nb, rel⟩ := nbR P j hPm hl hj
  have o₁ := open_chr hn1 ch'
  have o₂ := open_chr hn1 ch
  have o : IsOpen ((H₁ ⊓ H₂ ⊓ localGaloisComap j K P : Subgroup (Γ l)) : Set (Γ l)) :=
    (o₁.inter o₂).inter (LarsenPink.isOpen_localGaloisSubgroup hj K)
  have ch'H := EichlerShimuraIwahori.CrystallineRestrictionMonotone.chr_mono ch' (le_trans inf_le_left inf_le_left) o
  have chH := EichlerShimuraIwahori.CrystallineRestrictionMonotone.chr_mono ch (le_trans inf_le_left inf_le_right) o
  obtain ⟨H', S, le, o', ex1, ex2, plc, mht, wts, rA, rB, genv, nores, prd, d3, d2,
      ⟨E, fdE, Obj7, big, crys⟩, ewb, kap⟩ :=
    hDL n c _ (LocalSubgroupRestriction.cut χ'₀) (LocalSubgroupRestriction.cut χ₀) (fun δ => LocalSubgroupRestriction.cut (a'₀ δ)) (fun δ => LocalSubgroupRestriction.cut (a₀ δ)) E₀ o
      (by omega) (fun i => ch'H _) (fun i => chH _)
      (fun γ => (inj' γ).comp (finCongr (Nat.mul_one n).symm).injective)
      (fun γ => (inj γ).comp (finCongr (Nat.mul_one n).symm).injective)
      (fun k hk hkn => (break_finCongr_iff (Nat.mul_one n).symm a'₀ k).not.2 (nb' k hk (by omega)))
      (fun k hk hkn => (break_finCongr_iff (Nat.mul_one n).symm a₀ k).not.2 (nb k hk (by omega)))
  obtain ⟨k'₁, Kle₁, fd₁, cr₁⟩ := (pcR' P hPm hl).1
  obtain ⟨k'₂, Kle₂, fd₂, cr₂⟩ := (pcR P hPm hl).1
  have m' : ∀ δ : Γ l, Finset.univ.val.map (a'₀ δ) = μ' ((δ : Ql l →+* Ql l).comp j) := fun δ =>
    HodgeTateWeightMatching.ht_match hj (pcR' P hPm hl).2 Kle₁ cr₁ ch' o₁ rel' δ
  have m : ∀ δ : Γ l, Finset.univ.val.map (a₀ δ) = μ ((δ : Ql l →+* Ql l).comp j) := fun δ =>
    HodgeTateWeightMatching.ht_match hj (pcR P hPm hl).2 Kle₂ cr₂ ch o₂ rel δ
  have mc : ∀ f : Fin (n * 1) → ℤ, Finset.univ.val.map (LocalSubgroupRestriction.cut f) = Finset.univ.val.map f := fun f =>
    HodgeTateWeightMatching.map_equiv (finCongr (Nat.mul_one n).symm) f
  refine ⟨H', S, E, fdE, Obj7, ⟨o', le.trans inf_le_right, plc, fun δ => ?_, fun δ => ?_, fun δ => (wts δ).2.1,
    ⟨ex1, ex2, fun k e δ he => ⟨(mht k e δ he).1, (mht k e δ he).2.1⟩, genv, d3, d2, nores, ewb,
      fun k e he => ?_, kap⟩, fun k e he b h hh => ?_, prd, ?_, ?_, fun k e he => ?_⟩⟩
  · rw [(wts δ).1, mc, m']
  · rw [(wts δ).2.2, mc, m]
  · obtain ⟨χE, hχ⟩ := crys k e he
    exact ⟨E, fdE, χE, big, hχ⟩
  · obtain ⟨χE, hχ⟩ := crys k e he
    obtain ⟨x, hx⟩ := blk_surj (S k) b
    rw [← hx, ← (hχ x).2 h hh]
    exact (χE x h : PadicHodge.OE E).2.1
  · exact rel'.trans (LocalSubgroupRestriction.toSizeMulOne_diagonal_cut χ'₀ ▸ rA)
  · exact (LocalSubgroupRestriction.toSizeMulOne_diagonal_cut χ₀ ▸ rB).trans (PadicHodge.rel_symm (PadicHodge.local_admissibility_laws l) rel)
  · obtain ⟨χE, hχ⟩ := crys k e he
    have t := TupleLocalPoint.loc_pt o' (blk_surj (S k)) (fun x => (hχ x).1.2.1) (fun x => (hχ x).2)
    exact ⟨t.1, t.2.1, t.2.2, fun δ => (mht k e δ he).2.2⟩

end PeriodModule.PlaceDataConstruction

end
end
section

open scoped Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink PeriodModule.GlobalExtensionOfLocalRep PeriodModule.GlobalExtensionDeRham

noncomputable section
namespace PeriodModule.GlobalPointTangentBox
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {j : Qb →+* Ql l} {P : Ideal Zb}

theorem comp_of_ind (hj : Ind j P) {j' : Qb →+* Ql l} (hj' : LocalLiftingRing.Induces j' P) :
    ∃ γ : Γ l, (γ : Ql l →+* Ql l).comp j = j' := by
  obtain ⟨γ, e⟩ := exists_gal hj.max hj hj'
  exact ⟨γ, RingHom.ext e⟩

theorem box_tan (hBL : FramedDeformation.T.BoxLaw) {lo hi : ℤ} (hlh : lo ≤ hi) {k : Fld} {σ : Rep m (Ol l)} {M : LocalLiftingRing.HodgeTateWeightFamily l}
    (hc : D.cris m l k P σ) (hd : D.dR m l k P σ M)
    (hb : ∀ j', LocalLiftingRing.Induces j' P → ∀ y ∈ M j', lo ≤ y ∧ y ≤ hi)
    (hr : ∀ j', LocalLiftingRing.Induces j' P → ∃ ν : Fin m → ℤ, Function.Injective ν ∧ M j' = Finset.univ.val.map ν) :
    FramedDeformation.crystallineBoxCondition l m lo hi k P σ ∧ (FramedDeformation.crystallineBoxCondition l m lo hi).TanAt k P σ (PerfectRingCohomology.deg l k P * (m * (m - 1) / 2)) := by
  have bx : FramedDeformation.crystallineBoxCondition l m lo hi k P σ := ⟨hc, M, hd, hb⟩
  refine ⟨bx, ?_⟩
  have t := ((hBL l m lo hi hlh).2.2.2.2 k P σ M bx hd).2
  rwa [RegularWeightCount.dm_sub_sq_eq_of_distinct_weights hr] at t

variable {H : Subgroup (Γ l)} {x : LRep l m}

theorem pt_glob (hBL : FramedDeformation.T.BoxLaw) (hj : Ind j P) (hx : ∀ γ ∈ H, IsIntegralInvertible (x γ)) (hc : Crys H x) (hD : DeR H x)
    (w : Γ l → Multiset ℤ) (hw : ∀ δ, HasHT H x δ (w δ))
    (hr : ∀ δ, ∃ ν : Fin m → ℤ, Function.Injective ν ∧ w δ = Finset.univ.val.map ν)
    {lo hi : ℤ} (hlh : lo ≤ hi) (hb : ∀ δ, ∀ y ∈ w δ, lo ≤ y ∧ y ≤ hi)
    {k : Fld} [FiniteDimensional ℚ k] (hk : localGaloisComap j k P ≤ H) :
    IsRep (loc k P) (glb j H x) ∧ FramedDeformation.crystallineBoxCondition l m lo hi k P (glb j H x) ∧
      (FramedDeformation.crystallineBoxCondition l m lo hi).TanAt k P (glb j H x) (PerfectRingCohomology.deg l k P * (m * (m - 1) / 2)) := by
  refine ⟨isRep_loc_glb hj hk hx hc.1, box_tan hBL hlh (cris_glb_of_crys hj hk hx hc) (dR_glb_of_deR hj hk hx hc.1 hD w hw)
    (fun j' hj' => ?_) (fun j' hj' => ?_)⟩
  · obtain ⟨γ, rfl⟩ := comp_of_ind hj hj'
    rw [htF_comp]; exact hb γ
  · obtain ⟨γ, rfl⟩ := comp_of_ind hj hj'
    rw [htF_comp]; exact hr γ

end PeriodModule.GlobalPointTangentBox

end
end
