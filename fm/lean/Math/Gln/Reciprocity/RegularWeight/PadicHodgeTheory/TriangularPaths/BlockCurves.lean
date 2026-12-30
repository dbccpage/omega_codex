import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.LatticeDatum
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.SmoothElements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.DworkArgument
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TriangularPaths.DiagonalModule
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TriangularPaths.MonodromyCocycle
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.IdempotentComponents
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TriangularPaths.CurveParameters
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.DiagonalCurves
section

open scoped Matrix

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace SemistableCompatibility.TriangularBlockNaturality
open PadicHodge PadicHodge.Z BreuilKisin Matrix SemistableCompatibility.BlockFrobeniusMatrix SemistableCompatibility.FrobeniusPairProduct SemistableCompatibility.FrobeniusMatrixOverRing SemistableCompatibility.FrobeniusCycleProduct SemistableCompatibility.IdempotentSumCyclicRecursion SemistableCompatibility.SmoothElementsIdempotents
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {m : ℕ}

def trc {T : Type} [Zero T] (m : ℕ) (α : ℕ → T) (l : ℕ) : T := if l ≤ m then α l else 0

variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {F : ℕ} [NeZero F]

def blA (ε : ZMod F → AinfWithCoefficients p (OE E)) (o : OE E →ₐ[ℤ_[p]] A) (g : ℕ) (α β : ℕ → A) (U : Matrix (Fin m) (Fin m) A) :
    Matrix (Fin m) (Fin m) (AinfWithCoefficients p A) :=
  ∑ ψ, (mx o).R (ε ψ) • FrobeniusComponentMatrixRA p A m g (trc m α) (trc m β) U ψ.val

def blockFrobeniusComponent (p : ℕ) {A : Type} [CommRing A] (g : ℕ) (α β : ℕ → A) (U : Matrix (Fin m) (Fin m) A) (ψ : ZMod F) :
    Matrix (Fin m) (Fin m) A :=
  FrobeniusComponentMatrix m (2 * g) (p : A) 0 0 ((p : A) ^ g) (trc m α) (trc m β) U (ψ - 1).val

def blL (m g : ℕ) (cl : Sg E → ZMod F) : Sg E → Fin m → ℕ := fun σ i => hodgeExponents m (2 * g) (cl σ).val i

theorem comp_truncation_eq {T T' : Type} [CommRing T] [CommRing T'] (f : T →+* T') (α : ℕ → T) (α' : ℕ → T')
    (h : ∀ l ≤ m, f (α l) = α' l) : f ∘ trc m α = trc m α' := by
  funext l
  simp only [Function.comp, trc]
  split_ifs with hl
  · exact h l hl
  · exact map_zero f

theorem blockFrobeniusComponent_map {T T' : Type} [CommRing T] [CommRing T'] (f : T →+* T') (g : ℕ) (α β : ℕ → T) (α' β' : ℕ → T')
    (U : Matrix (Fin m) (Fin m) T) (hα : ∀ l ≤ m, f (α l) = α' l) (hβ : ∀ l ≤ m, f (β l) = β' l) (ψ : ZMod F) :
    (blockFrobeniusComponent p g α β U ψ).map f = blockFrobeniusComponent p g α' β' (U.map f) ψ := by
  unfold blockFrobeniusComponent
  rw [frobeniusComponentMatrix_map, comp_truncation_eq f α α' hα, comp_truncation_eq f β β' hβ, map_pow, map_natCast, map_zero]

omit [FiniteDimensional ℚ_[p] ↥E] in
theorem blockFrobeniusMatrix_map {A' : Type} [CommRing A'] [Algebra ℤ_[p] A'] (x : A →ₐ[ℤ_[p]] A') (ε : ZMod F → AinfWithCoefficients p (OE E))
    (o : OE E →ₐ[ℤ_[p]] A) (o' : OE E →ₐ[ℤ_[p]] A') (ho : x.comp o = o') (g : ℕ) (α β : ℕ → A) (α' β' : ℕ → A')
    (U : Matrix (Fin m) (Fin m) A) (hα : ∀ l ≤ m, x (α l) = α' l) (hβ : ∀ l ≤ m, x (β l) = β' l) :
    (blA ε o g α β U).map (mx x).R = blA ε o' g α' β' (U.map x) := by
  subst ho
  unfold blA
  rw [map_sum_smul_matrix]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [mx_R_mx_R_eq_comp, FrobeniusComponentMatrixRA, FrobeniusComponentMatrixRA, frobeniusComponentMatrix_map, PadicHodge.Mv.mx_R_iR_eq_iR, PadicHodge.Mv.mx_R_iR_eq_iR, PadicHodge.Mv.mx_R_iR_eq_iR, map_pow, map_natCast,
    ← comp_truncation_eq x.toRingHom α α' hα, ← comp_truncation_eq x.toRingHom β β' hβ]
  congr 2 <;> first | (funext l; exact Mor.morphism_map_coeff _ _) | (ext i j; exact Mor.morphism_map_coeff _ _)

theorem exists_block_with_matrix {ε : ZMod F → AinfWithCoefficients p (OE E)} (hε : Eps E F ε) (cl : Sg E → ZMod F)
    (hcl : ∀ ψ, coeffAinfToBdRPlus p _ (ε ψ) = ∑ σ, if cl σ = ψ then eS E σ else 0) (F' : ℕ) (o : OE E →ₐ[ℤ_[p]] A) (g : ℕ)
    (α β : ℕ → A) (U : Matrix (Fin m) (Fin m) A) (hA : Coef p A) (hF : F = 2 * F') (hm : m ≤ F' + 1) (hg : 0 < g)
    (hαβ : ∀ i ≤ m, α i * β i = (p : A) ^ (2 * g) ∧ (p : A) ∣ α i ∧ (p : A) ∣ β i)
    (hb0 : β 0 = (p : A) ^ g) (ham : α m = (p : A) ^ g) (hU : ∀ i j, (p : A) ∣ (U - 1) i j) :
    ∃ (δ : Dat (blL m g cl) o) (b : ZMod F → Matrix (Fin m) (Fin m) A) (k : ℕ),
      IsNiceBreuilKisinFargues (blA ε o g α β U) ∧ IsDatOf (blA ε o g α β U) δ ∧
      δ.A0.val = cs (eB ε o) (fun ψ => (blockFrobeniusComponent p g α β U ψ).map (aB A)) ∧
      (∀ ψ, blockFrobeniusComponent p g α β U ψ * b ψ = (p : A) ^ k • (1 : Matrix _ _ _)) ∧
      (p : A) ^ (2 * g) • (List.ofFn fun t : Fin F => blockFrobeniusComponent p g α β U (-(t.val : ZMod F))).prod =
        (p : A) ^ ((m - 1) * (2 * g) * F') • (Matrix.diagonal (fun i : Fin m => α (i.val + 1) * β i.val) * U) := by
  have h1 : ∀ l, l < m → trc m α l * trc m β l = (p : A) ^ (2 * g) := fun l hl => by
    simp only [trc, if_pos hl.le]; exact (hαβ l hl.le).1
  have h2 : ∀ l, (p : A) ∣ trc m α l := fun l => by
    simp only [trc]; split_ifs with h
    · exact (hαβ l h).2.1
    · exact dvd_zero _
  have h3 : ∀ l, (p : A) ∣ trc m β l := fun l => by
    simp only [trc]; split_ifs with h
    · exact (hαβ l h).2.2
    · exact dvd_zero _
  obtain ⟨U', hUU⟩ := U_inv hA U hU
  let e : ZMod F → AinfWithCoefficients p A := fun ψ => (mx o).R (ε ψ)
  have he : CompleteOrthogonalIdempotents e := hε.idem.map _
  have hφ : ∀ ψ, (mφ p A).R (e ψ) = e (ψ + 1) := fun ψ => by simp only [e]; rw [eps_φ, hε.phi]
  have hπ : ∀ ψ, (mπ p A).R (e ψ) = e ψ := fun ψ => by simp only [e]; rw [eps_π, hε.pi]
  have hbkf := BreuilKisinFarguesReduction.breuilKisinFargues_sum_frobeniusComponent hA e he hφ (eps_nice o hε) g hg _ _ h1 h2 h3 U U' hUU hU
  have hex := IdempotentSumUnit.exact o e he cl (deRham_baseChange_idempotent o cl hcl) g _ _ h1 U U' hUU
  obtain ⟨δ, hδ⟩ := (mkDat fl1 ai max drs : T.MkDat p) A E m _ o _ hA hbkf hex
  refine ⟨δ, fun ψ => ScaledInverseMatrix m (2 * g) (p : A) 0 0 ((p : A) ^ g) (trc m α) (trc m β) U' (ψ - 1).val,
    (m - 1) * (2 * g), hbkf, hδ, ?_, fun ψ => frobeniusComponentMatrix_mul_Bmat _ _ _ _ _ _ _ _ hUU (by rw [← pow_add, two_mul]; ring)
      (fun l hl => by rw [mul_comm (trc m β l), h1 l hl]; ring) _, ?_⟩
  · obtain ⟨X, H, -, hA0, -⟩ := hδ
    rw [hA0, A0_eq e (fun ψ => by rw [hπ, hφ]) g _ _ U]
    rfl
  · unfold blockFrobeniusComponent
    rw [prod_main hA hF hm g _ _ (by simp [trc, hb0]) (by simp [trc, ham]) U]
    congr 2
    refine congrArg diagonal (funext fun i => ?_)
    simp only [trc, if_pos (show i.val + 1 ≤ m by omega), if_pos (show i.val ≤ m by omega)]

theorem same_lat {lam : Sg E → Fin m → ℕ} {o : OE E →ₐ[ℤ_[p]] A} (hA : Coef p A) {𝒜} (hb : IsNiceBreuilKisinFargues 𝒜)
    {δ δ' : Dat lam o} (h1 : IsDatOf 𝒜 δ) (h2 : IsDatOf 𝒜 δ') :
    ∃ u u' : GL (Fin m) (BdRPlusWithCoefficients p A), Del lam o * u.val = u'.val * Del lam o ∧ δ.γ.val * u.val = δ'.γ.val := by
  obtain ⟨hn, -, -, ℬ, k, -, -, e⟩ := hb
  obtain ⟨X, H, a1, a2, a3⟩ := h1
  obtain ⟨X', H', b1, b2, b3⟩ := h2
  obtain rfl := ((dwork fl1 ai max : T.Dwork p) _ hA m k 𝒜 ℬ hn e).1.unique a1 b1
  refine ⟨δ.γ⁻¹ * δ'.γ, H⁻¹ * H', ?_, by rw [← Units.val_mul, mul_inv_cancel_left]⟩
  rw [Units.val_mul H⁻¹, Matrix.mul_assoc, ← b3, Units.eq_inv_mul_iff_mul_eq, ← Matrix.mul_assoc, ← a3,
    Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel_left]

theorem spec {lam : Sg E → Fin m → ℕ} {o : OE E →ₐ[ℤ_[p]] A} (hA : Coef p A)
    {Ah : Type} [CommRing Ah] [Algebra ℤ_[p] Ah] {oh : OE E →ₐ[ℤ_[p]] Ah} (hAh : Coef p Ah)
    {A' : Type} [CommRing A'] [Algebra ℤ_[p] A'] {o' : OE E →ₐ[ℤ_[p]] A'} (hA' : Coef p A')
    (x : A →ₐ[ℤ_[p]] A') (y : Ah →ₐ[ℤ_[p]] A') (hx : x.comp o = o') (hy : y.comp oh = o')
    {𝒜 𝒜h} (hb : IsNiceBreuilKisinFargues 𝒜) {δ : Dat lam o} {δh δs : Dat lam oh} (h1 : IsDatOf 𝒜 δ) (h2 : IsDatOf 𝒜h δh)
    (he : 𝒜.map (mx x).R = 𝒜h.map (mx y).R) (c : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p Ah))
    (hc : c.map (iota p _) * δh.γ.val = δs.γ.val) :
    ∃ (δ₀ : Dat lam o') (u u' : GL (Fin m) (BdRPlusWithCoefficients p A')), Del lam o' * u.val = u'.val * Del lam o' ∧ Over x δ δ₀ ∧
      δ₀.A0.val = δh.A0.val.map (mx y).B ∧
      (c.map (mx y).B).map (iota p A') * δ₀.γ.val * u.val = δs.γ.val.map (xD y) := by
  obtain ⟨δ₀, ov, -⟩ := ((bas p).L A E m lam o δ hA).map A' x o' hA' hx
  obtain ⟨δ₁, ov1, -⟩ := ((bas p).L Ah E m lam oh δh hAh).map A' y o' hA' hy
  have d0 := PadicHodge.Mv.datOf_map ai nat hA hA' x hx h1 ov
  have d1 := PadicHodge.Mv.datOf_map ai nat hAh hA' y hy h2 ov1
  rw [← he] at d1
  obtain ⟨u, u', hu, hγ⟩ := same_lat hA' (PadicHodge.Mv.isNiceBreuilKisinFargues_map ai x hb) d0 d1
  refine ⟨δ₀, u, u', hu, ov, ?_, ?_⟩
  · obtain ⟨-, -, -, a, -⟩ := d0
    obtain ⟨-, -, -, b, -⟩ := d1
    rw [a, ← b, ov1.2.1]
  · rw [Matrix.mul_assoc, hγ, ov1.2.2, ← hc, Matrix.map_mul]
    congr 1
    ext i j
    exact nat.iota_x Ah A' y hAh hA' _
end
end SemistableCompatibility.TriangularBlockNaturality
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin SemistableCompatibility.IdempotentSumCyclicRecursion SemistableCompatibility.SmoothElementsIdempotents SemistableCompatibility.CyclicConjugationIterate SemistableCompatibility.ScalarMultipleMonodromyRecursion SemistableCompatibility.MatrixLiftToSubfield SemistableCompatibility.GeneralLinearOfMatrix SemistableCompatibility.ParameterCommutingUnits SemistableCompatibility.TriangularBlockNaturality SemistableCompatibility.DiagonalModuleMonodromy

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace SemistableCompatibility.TriangularBlockIsomorphism
noncomputable section
variable {p : ℕ} [Fact p.Prime] {m F : ℕ} [NeZero F]

theorem iso_symm {A : Type} [CommRing A] [Algebra ℤ_[p] A] {X N X' N' : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p A)}
    (h : IsSmoothlyIsomorphicPhiN X N X' N') : IsSmoothlyIsomorphicPhiN X' N' X N := by
  obtain ⟨c, hc, h1, h2⟩ := h
  refine ⟨c⁻¹, ?_, ?_, ?_⟩
  · obtain ⟨U, u1, u2⟩ := smoothM _ _ hc
    exact fun i j => ⟨U, u1, fun g hg => congrFun (congrFun (AttachedNearbyDatum.unit_fix c (u2 g hg)) i) j⟩
  · have e : c.val.map (fB A) * (c⁻¹).val.map (fB A) = 1 := by
      rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, h1, mul_assoc, e, mul_one]
  · rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, h2, mul_assoc, Units.mul_inv, mul_one]

variable {L : PadicCoeffField p}
theorem jL_p_pow (L : PadicCoeffField p) (k : ℕ) : integersToField₃ L ((p : OE L) ^ k) = (pL L k).val := by simp [pL]

def acH (a b : ZMod F → Matrix (Fin m) (Fin m) (OE L)) (k : ℕ) (h : ∀ ψ, a ψ * b ψ = (p : OE L) ^ k • 1)
    (ψ : ZMod F) : GL (Fin m) L := glOf (integersToField₃ L) (a ψ) (b ψ) _ _ (jL_p_pow L k) (h ψ)

def transportedMonodromy {E : PadicCoeffField p} (ε : ZMod F → AinfWithCoefficients p (OE E)) (o : OE E →ₐ[ℤ_[p]] OE L) (ac : ZMod F → GL (Fin m) L)
    (N0 : Matrix (Fin m) (Fin m) L) : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE L)) :=
  cs (eB ε o) (fun ψ => (cyclicRecursion (fun ψ => (p : L) • (ac ψ).val) (fun ψ => ((ac ψ)⁻¹).val) N0 ψ.val).map
    (ιo (AlgHom.id ℤ_[p] (OE L))))

theorem eq_diagonal_and_diagonal_entries (P : Matrix (Fin m) (Fin m) (OE L)) (g F' : ℕ) (hF : F = 2 * F') (d : Fin m → OE L) (u₀ : OE L)
    (h : (p : OE L) ^ (2 * g) • P = (p : OE L) ^ ((m - 1) * (2 * g) * F') • (Matrix.diagonal d * (u₀ • 1)))
    (X : Fin m → Qp p) (hX : ∀ i, (d i : Qp p) = (p : Qp p) ^ (2 * g) * X i) :
    P = Matrix.diagonal (fun i => P i i) ∧ ∀ l, (P l l : Qp p) = (p : Qp p) ^ ((m - 1) * g * F) * X l * u₀ := by
  have hp : (p : Qp p) ^ (2 * g) ≠ 0 := pow_ne_zero _ p_ne
  have k := fun i j => congrArg (fun z : OE L => (z : Qp p)) (congrFun (congrFun h i) j)
  simp only [Matrix.smul_apply, Matrix.diagonal_mul, smul_eq_mul] at k
  push_cast at k
  refine ⟨?_, fun l => ?_⟩
  · ext i j
    by_cases e : i = j
    · subst e; simp
    · have := k i j
      simp only [Matrix.one_apply_ne e, ZeroMemClass.coe_zero, mul_zero, mul_eq_zero, hp, false_or] at this
      simp [Matrix.diagonal_apply_ne _ e, this]
  · have := k l l
    simp only [Matrix.one_apply_eq, OneMemClass.coe_one, hX] at this
    refine mul_left_cancel₀ hp ?_
    rw [this, hF, show (m - 1) * g * (2 * F') = (m - 1) * (2 * g) * F' by ring]; ring

variable [FiniteDimensional ℚ_[p] L] {ε : ZMod F → AinfWithCoefficients p (OE L)}

theorem iso_transportedMonodromy (hε : Eps L F ε) (a b : ZMod F → Matrix (Fin m) (Fin m) (OE L)) (k : ℕ)
    (h : ∀ ψ, a ψ * b ψ = (p : OE L) ^ k • 1) {D : Fin m → OE L} (hD : ∀ l, D l ≠ 0) (N₀ : Matrix (Fin m) (Fin m) ℤ)
    (st : ∀ i j, N₀ i j ≠ 0 → D j = (p : OE L) ^ F * D i)
    (hP : (List.ofFn fun t : Fin F => a (-(t.val : ZMod F))).prod = Matrix.diagonal D) :
    IsSmoothlyIsomorphicPhiN (ahM ε hD) (diagonalModuleMonodromy₂ ε N₀) (cs (eB ε (AlgHom.id ℤ_[p] (OE L))) (fun ψ => (a ψ).map (aB _)))
      (transportedMonodromy ε (AlgHom.id ℤ_[p] (OE L)) (acH a b k h) (N₀.map (Int.castRingHom L))) := by
  have hc : pa (fun ψ => (acH a b k h ψ).val) F * (1 : GL (Fin m) L).val =
      (1 : GL (Fin m) L).val * ((1 : L) ^ F • pa (fun ψ : ZMod F => (diagonalModuleComponent hD ψ).val) F) := by
    rw [Units.val_one, mul_one, one_mul, one_pow, one_smul, pa_diagonalModuleComponent_eq_diagonal]
    have : pa (fun ψ => (acH a b k h ψ).val) F = (pa a F).map (integersToField₃ L) := by rw [cyclicProduct_map]; rfl
    rw [this, pa_period_eq_prod_ofFn, hP, Matrix.diagonal_map (map_zero _)]
  have key := iso_pt hε (AlgHom.id ℤ_[p] (OE L)) (acH a b k h) (diagonalModuleComponent hD) (monodromyComponent L N₀) (N₀.map (Int.castRingHom L)) 1
    one_ne_zero 1 (relH hD N₀ st) hc (by rw [monodromyComponent_zero, Units.val_one, mul_one, one_mul])
  rw [map_one, one_smul] at key
  have e : (fun ψ => (a ψ).map (aB (p := p) (OE L))) =
      fun ψ => (acH a b k h ψ).val.map (ιo (AlgHom.id ℤ_[p] (OE L))) := by
    funext ψ; ext i j; exact (fieldEmbedding_integer_eq_coeff (AlgHom.id ℤ_[p] (OE L)) _).symm
  rw [e]
  exact iso_symm key

theorem inc_id : inc (le_refl L) = AlgHom.id ℤ_[p] (OE L) := AlgHom.ext fun _ => rfl

theorem hub (hε : Eps L F ε) (cl : Sg L → ZMod F)
    (hcl : ∀ ψ, coeffAinfToBdRPlus p _ (ε ψ) = ∑ σ, if cl σ = ψ then eS L σ else 0) (F' g : ℕ) (α β : ℕ → OE L) (u₀ : OE L)
    (hF : F = 2 * F') (hm : m ≤ F' + 1) (hg : 0 < g)
    (hαβ : ∀ i ≤ m, α i * β i = (p : OE L) ^ (2 * g) ∧ (p : OE L) ∣ α i ∧ (p : OE L) ∣ β i)
    (hb0 : β 0 = (p : OE L) ^ g) (ham : α m = (p : OE L) ^ g) (hu : (p : OE L) ∣ u₀ - 1) (u0 : u₀ ≠ 0)
    (X : Fin m → Qp p) (hX : ∀ i : Fin m, ((α (i.val + 1) * β i.val : OE L) : Qp p) = (p : Qp p) ^ (2 * g) * X i)
    (X0 : ∀ i, X i ≠ 0) (N₀ : Matrix (Fin m) (Fin m) ℤ) (st : ∀ i j, N₀ i j ≠ 0 → X j = (p : Qp p) ^ F * X i) :
    ∃ (D : Fin m → OE L) (hD : ∀ l, D l ≠ 0) (δh δs : Dat (blL m g cl) (inc (le_refl L)))
      (b : ZMod F → Matrix (Fin m) (Fin m) (OE L)) (k : ℕ)
      (hab : ∀ ψ, blockFrobeniusComponent p g α β (u₀ • 1) ψ * b ψ = (p : OE L) ^ k • 1) (c : GL (Fin m) (BmaxPlusWithCoefficients p (OE L))),
      (∀ l, (D l : Qp p) = (p : Qp p) ^ ((m - 1) * g * F) * X l * u₀) ∧
      (∀ i j, N₀ i j ≠ 0 → D j = (p : OE L) ^ F * D i) ∧
      IsDatOf (blA ε (inc (le_refl L)) g α β (u₀ • 1)) δh ∧ δs.A0.val = ahM ε hD ∧ IsSmoothMatrix c.val ∧
      c.val.map (iota p _) * δh.γ.val = δs.γ.val ∧ c.val * δh.A0.val = δs.A0.val * c.val.map (fB _) ∧
      c.val * transportedMonodromy ε (AlgHom.id ℤ_[p] (OE L)) (acH _ b k hab) (N₀.map (Int.castRingHom L)) = diagonalModuleMonodromy₂ ε N₀ * c.val := by
  obtain ⟨δh, b, k, -, hd, hA0, hab, hprd⟩ := exists_block_with_matrix hε cl hcl F' (inc (le_refl L)) g α β (u₀ • (1 : Matrix (Fin m) (Fin m) _))
    (integers_isCoefficientRing (E := L)) hF hm hg hαβ hb0 ham (fun i j => by
      by_cases e : i = j
      · subst e; simpa using hu
      · simp [e])
  obtain ⟨hP, hv⟩ := eq_diagonal_and_diagonal_entries _ g F' hF _ u₀ hprd X hX
  generalize hDD : (fun i => (List.ofFn fun t : Fin F => blockFrobeniusComponent p g α β (u₀ • (1 : Matrix (Fin m) (Fin m) _))
    (-(t.val : ZMod F))).prod i i) = D at hP
  have hv' : ∀ l, (D l : Qp p) = (p : Qp p) ^ ((m - 1) * g * F) * X l * u₀ := by subst hDD; exact hv
  have hD : ∀ l, D l ≠ 0 := fun l h => by
    have := hv' l
    rw [h] at this
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ p_ne) (X0 l)) (fun e => u0 (Subtype.ext e)) this.symm
  have st' : ∀ i j, N₀ i j ≠ 0 → D j = (p : OE L) ^ F * D i := fun i j h => by
    apply Subtype.ext
    push_cast
    rw [hv', hv', st i j h]; ring
  obtain ⟨c, hc, h1, h2⟩ := iso_transportedMonodromy hε _ b k hab hD N₀ st' hP
  obtain ⟨δs, s1, s2⟩ := datBas L L (le_refl L) m _ δh c inferInstance hc
  have hA0' : δh.A0.val = cs (eB ε (AlgHom.id ℤ_[p] (OE L))) (fun ψ => (blockFrobeniusComponent p g α β (u₀ • 1) ψ).map (aB _)) := hA0
  rw [← hA0', s1] at h1
  have e : c.val.map (fB _) * (c⁻¹).val.map (fB _) = 1 := by
    rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨D, hD, δh, δs, b, k, hab, c, hv', st', hd, ?_, hc, s2, s1, h2⟩
  rw [← mul_one δs.A0.val, ← e, ← mul_assoc, h1, mul_assoc, e, mul_one]
end
end SemistableCompatibility.TriangularBlockIsomorphism
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin SemistableCompatibility.IdempotentSumCyclicRecursion SemistableCompatibility.SmoothElementsIdempotents SemistableCompatibility.CyclicConjugationIterate SemistableCompatibility.FrobeniusFixedSmoothConstants SemistableCompatibility.GeneralLinearOfMatrix SemistableCompatibility.IdempotentRingDecomposition SemistableCompatibility.TriangularBlockNaturality SemistableCompatibility.DiagonalModuleMonodromy SemistableCompatibility.TriangularBlockIsomorphism

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace SemistableCompatibility.TriangularCurveStart
noncomputable section
variable {p : ℕ} [Fact p.Prime] {m F : ℕ} [NeZero F]

theorem inv_map {R T : Type} [CommRing R] [CommRing T] (f : R →+* T) (a : GL (Fin m) R) (a' : GL (Fin m) T)
    (h : a'.val = a.val.map f) : (a'⁻¹).val = (a⁻¹).val.map f := by
  have e : a'.val * (a⁻¹).val.map f = 1 := by
    rw [h, ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
  rw [← one_mul ((a⁻¹).val.map f), ← a'.inv_mul, mul_assoc, e, mul_one]

variable {L K : PadicCoeffField p} [FiniteDimensional ℚ_[p] L] {ε : ZMod F → AinfWithCoefficients p (OE L)}

theorem nIt_map (hle : L ≤ K) (ac : ZMod F → GL (Fin m) L) (ac' : ZMod F → GL (Fin m) K)
    (h : ∀ ψ, (ac' ψ).val = (ac ψ).val.map (IntermediateField.inclusion hle).toRingHom)
    (N₀ : Matrix (Fin m) (Fin m) ℤ) :
    (transportedMonodromy ε (AlgHom.id ℤ_[p] (OE L)) ac (N₀.map (Int.castRingHom L))).map (mx (inc hle)).B =
      transportedMonodromy ε (inc hle) ac' (N₀.map (Int.castRingHom K)) := by
  let f : L →+* K := (IntermediateField.inclusion hle).toRingHom
  have e : ∀ t, (cyclicRecursion (fun ψ => (p : L) • (ac ψ).val) (fun ψ => ((ac ψ)⁻¹).val) (N₀.map (Int.castRingHom L)) t).map f =
      cyclicRecursion (fun ψ => (p : K) • (ac' ψ).val) (fun ψ => ((ac' ψ)⁻¹).val) (N₀.map (Int.castRingHom K)) t := fun t => by
    rw [map_itr]
    congr 1
    · funext ψ; rw [Matrix.map_smul' _ _ _ (map_mul f), map_natCast, h]
    · funext ψ; exact (inv_map f _ _ (h ψ)).symm
  unfold transportedMonodromy
  rw [cs_map]
  congr 1
  · funext ψ; exact mx_B_eB_id _ ψ
  · funext ψ
    rw [← e]
    ext i j
    exact ιo_incl hle _

omit [FiniteDimensional ℚ_[p] L] in
theorem exists_intertwiner_coefficient_change {A A' : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing A'] [Algebra ℤ_[p] A'] (y : A →ₐ[ℤ_[p]] A')
    (c : GL (Fin m) (BmaxPlusWithCoefficients p A)) (sm : IsSmoothMatrix c.val) : ∃ c' : GL (Fin m) (BmaxPlusWithCoefficients p A'), c'.val = c.val.map (mx y).B ∧
      IsSmoothMatrix c'.val ∧ (∀ X X', c.val * X = X' * c.val.map (fB _) →
        c'.val * X.map (mx y).B = X'.map (mx y).B * c'.val.map (fB _)) ∧
      ∀ X X', c.val * X = X' * c.val → c'.val * X.map (mx y).B = X'.map (mx y).B * c'.val := by
  refine ⟨Matrix.GeneralLinearGroup.map (mx y).B c, rfl, fun i j => ?_, fun X X' h => ?_, fun X X' h => ?_⟩
  · obtain ⟨U, u1, u2⟩ := sm i j
    exact ⟨U, u1, fun g hg => (coeffMap_galois_comm y g _).symm.trans (congrArg (mx y).B (u2 g hg))⟩
  · have := congrArg (fun M => M.map (mx y).B) h
    simp only [Matrix.map_mul] at this
    refine this.trans ?_
    congr 1
    ext i j
    exact coeffMap_frobenius_comm y _
  · have := congrArg (fun M => M.map (mx y).B) h
    simp only [Matrix.map_mul] at this
    exact this

variable {A : Type} [CommRing A] [Algebra ℤ_[p] A] (S : Dom L A) (x : S.X)

theorem acL_eq_map_inclusion (g : ℕ) (α β : ℕ → A) (U : Matrix (Fin m) (Fin m) A) (b : ZMod F → Matrix (Fin m) (Fin m) A) (k : ℕ)
    (hab : ∀ ψ, blockFrobeniusComponent p g α β U ψ * b ψ = (p : A) ^ k • 1)
    (αh βh : ℕ → OE L) (Uh : Matrix (Fin m) (Fin m) (OE L)) (bh : ZMod F → Matrix (Fin m) (Fin m) (OE L)) (kh : ℕ)
    (habh : ∀ ψ, blockFrobeniusComponent p g αh βh Uh ψ * bh ψ = (p : OE L) ^ kh • 1)
    (hα : ∀ l ≤ m, S.pt x (α l) = inc (S.le x) (αh l)) (hβ : ∀ l ≤ m, S.pt x (β l) = inc (S.le x) (βh l))
    (hU : U.map (S.pt x) = Uh.map (inc (S.le x))) (ψ : ZMod F) :
    (acL S _ b k hab x ψ).val = (acH _ bh kh habh ψ).val.map (IntermediateField.inclusion (S.le x)).toRingHom := by
  have e1 := blockFrobeniusComponent_map (p := p) (S.pt x).toRingHom g α β _ _ U hα hβ ψ
  have e2 := blockFrobeniusComponent_map (p := p) (m := m) (inc (S.le x)).toRingHom g αh βh _ _ Uh (fun _ _ => rfl) (fun _ _ => rfl) ψ
  have e3 : (blockFrobeniusComponent p g α β U ψ).map (S.pt x).toRingHom = (blockFrobeniusComponent p g αh βh Uh ψ).map (inc (S.le x)).toRingHom := by
    rw [e1, e2]; exact congrArg (fun M => blockFrobeniusComponent p g _ _ M ψ) hU
  ext i j
  exact congrArg (fun z : OE (S.fld x) => (z : Qp p)) (congrFun (congrFun e3 i) j)

set_option maxHeartbeats 800000 in
theorem start (hε : Eps L F ε) {lam : Sg L → Fin m → ℕ} (g : ℕ) (α β : ℕ → A) (U : Matrix (Fin m) (Fin m) A)
    (b : ZMod F → Matrix (Fin m) (Fin m) A) (k : ℕ) (hab : ∀ ψ, blockFrobeniusComponent p g α β U ψ * b ψ = (p : A) ^ k • 1)
    (αh βh : ℕ → OE L) (Uh : Matrix (Fin m) (Fin m) (OE L)) (bh : ZMod F → Matrix (Fin m) (Fin m) (OE L)) (kh : ℕ)
    (habh : ∀ ψ, blockFrobeniusComponent p g αh βh Uh ψ * bh ψ = (p : OE L) ^ kh • 1)
    (hα : ∀ l ≤ m, S.pt x (α l) = inc (S.le x) (αh l)) (hβ : ∀ l ≤ m, S.pt x (β l) = inc (S.le x) (βh l))
    (hU : U.map (S.pt x) = Uh.map (inc (S.le x)))
    (δ : Dat lam S.o) (hb : IsNiceBreuilKisinFargues (blA ε S.o g α β U)) (hd : IsDatOf (blA ε S.o g α β U) δ)
    (N₀ : Matrix (Fin m) (Fin m) ℤ) (N0 : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p A))
    (hN0 : N0.map (mx (S.pt x)).B = (N₀.map (Int.castRingHom (S.fld x))).map (ιo (AlgHom.id ℤ_[p] (OE (S.fld x)))))
    (δh δs : Dat lam (inc (le_refl L))) (c : GL (Fin m) (BmaxPlusWithCoefficients p (OE L))) (Nh : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE L)))
    (hdh : IsDatOf (blA ε (inc (le_refl L)) g αh βh Uh) δh) (sm : IsSmoothMatrix c.val)
    (hγ : c.val.map (iota p _) * δh.γ.val = δs.γ.val) (hA : c.val * δh.A0.val = δs.A0.val * c.val.map (fB _))
    (hN : c.val * transportedMonodromy ε (AlgHom.id ℤ_[p] (OE L)) (acH _ bh kh habh) (N₀.map (Int.castRingHom L)) = Nh * c.val) :
    ∃ (δ₀ : Dat lam (inc (S.le x))) (c₀ : GL (Fin m) (BmaxPlusWithCoefficients p (OE (S.fld x)))) (u u' : GL (Fin m) (BdRPlusWithCoefficients p (OE (S.fld x)))),
      Del lam (inc (S.le x)) * u.val = u'.val * Del lam (inc (S.le x)) ∧ Over (S.pt x) δ δ₀ ∧ IsSmoothMatrix c₀.val ∧
      c₀.val * δ₀.A0.val = δs.A0.val.map (mx (inc (S.le x))).B * c₀.val.map (fB _) ∧
      c₀.val * (ncF S.o ε (componentGL _ b k hab) N0).map (mx (S.pt x)).B = Nh.map (mx (inc (S.le x))).B * c₀.val ∧
      c₀.val.map (iota p _) * δ₀.γ.val * u.val = δs.γ.val.map (xD (inc (S.le x))) := by
  have := S.fin x
  have he : (blA ε S.o g α β U).map (mx (S.pt x)).R =
      (blA ε (inc (le_refl L)) g αh βh Uh).map (mx (inc (S.le x))).R := by
    have k1 := blockFrobeniusMatrix_map (S.pt x) ε S.o (inc (S.le x)) (S.pt_o x) g α β (fun l => inc (S.le x) (αh l))
      (fun l => inc (S.le x) (βh l)) U hα hβ
    have k2 := blockFrobeniusMatrix_map (inc (S.le x)) ε (inc (le_refl L)) (inc (S.le x)) (AlgHom.ext fun _ => Subtype.ext rfl) g αh βh
      (fun l => inc (S.le x) (αh l)) (fun l => inc (S.le x) (βh l)) Uh (fun _ _ => rfl) (fun _ _ => rfl)
    rw [k1, k2, hU]
  obtain ⟨δ₀, u, u', hu, ov, a0, hs⟩ := spec S.coef (integers_isCoefficientRing (E := L)) (integers_isCoefficientRing (E := S.fld x)) (S.pt x)
    (inc (S.le x)) (S.pt_o x) (AlgHom.ext fun _ => Subtype.ext rfl) hb hd hdh he c.val hγ
  obtain ⟨c₀, e, sm', m1, m2⟩ := exists_intertwiner_coefficient_change (inc (S.le x)) c sm
  refine ⟨δ₀, c₀, u, u', hu, ov, sm', by rw [a0]; exact m1 _ _ hA, ?_, by rw [e]; exact hs⟩
  have h1 := m2 _ _ hN
  rw [nIt_map (S.le x) _ _ (acL_eq_map_inclusion S x g α β U b k hab αh βh Uh bh kh habh hα hβ hU)] at h1
  rw [monodromyOfComponents_map_point S _ b k hab hε x N0 _ hN0]
  exact h1
end
end SemistableCompatibility.TriangularCurveStart
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin SemistableCompatibility.IdempotentSumCyclicRecursion SemistableCompatibility.SmoothElementsIdempotents SemistableCompatibility.CyclicConjugationIterate SemistableCompatibility.FrobeniusFixedSmoothConstants SemistableCompatibility.RootsScalingFieldAdjunction SemistableCompatibility.ScalarFamilyRecursion SemistableCompatibility.MatrixLiftToSubfield SemistableCompatibility.GeneralLinearOfMatrix SemistableCompatibility.ScalarFamilyAtPoints SemistableCompatibility.ParameterCommutingUnits
  SemistableCompatibility.ComponentDataExistence SemistableCompatibility.ParameterPointValues SemistableCompatibility.FrobeniusTypeParts SemistableCompatibility.CurveStartParameters

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace SemistableCompatibility.TriangularCurveMatching
noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem inv_mem {A : Type} [CommRing A] [Algebra ℤ_[p] A] (u : (BmaxPlusWithCoefficients p A)ˣ) (h : u.val ∈ frobeniusFixedSmooth A) :
    (u⁻¹ : (BmaxPlusWithCoefficients p A)ˣ).val ∈ frobeniusFixedSmooth A := by
  have k : ∀ f : BmaxPlusWithCoefficients p A →+* BmaxPlusWithCoefficients p A, f u.val = u.val → f (u⁻¹ : (BmaxPlusWithCoefficients p A)ˣ).val = (u⁻¹ : (BmaxPlusWithCoefficients p A)ˣ).val := fun f hf => by
    have e : f (u⁻¹ : (BmaxPlusWithCoefficients p A)ˣ).val * u.val = 1 := by rw [← hf, ← map_mul, Units.inv_mul, map_one]
    calc f (u⁻¹ : (BmaxPlusWithCoefficients p A)ˣ).val = f (u⁻¹ : (BmaxPlusWithCoefficients p A)ˣ).val * (u.val * (u⁻¹ : (BmaxPlusWithCoefficients p A)ˣ).val) := by
          rw [Units.mul_inv, mul_one]
      _ = _ := by rw [← mul_assoc, e, one_mul]
  obtain ⟨⟨H, hH, hg⟩, hf⟩ := h
  exact ⟨⟨H, hH, fun g hgH => k _ (hg g hgH)⟩, k _ hf⟩

theorem componentGL_and_inv_inC {A : Type} [CommRing A] [Algebra ℤ_[p] A] {F : ℕ} (a b : ZMod F → Matrix (Fin m) (Fin m) A) (k : ℕ)
    (h : ∀ ψ, a ψ * b ψ = (p : A) ^ k • 1) (ψ : ZMod F) :
    InC (componentGL a b k h ψ).val ∧ InC ((componentGL a b k h ψ)⁻¹).val := by
  refine ⟨fun i j => aB_mem _, fun i j => ?_⟩
  rw [componentGL, glOf_inv, Matrix.smul_apply, smul_eq_mul]
  exact Subring.mul_mem _ (inv_mem _ (by rw [GeneralLinearOfMatrix.primePowUnit_val]; exact Subring.pow_mem _ p_mem _)) (aB_mem _)

variable {L E₂ : PadicCoeffField p} [FiniteDimensional ℚ_[p] E₂] (h₁₂ : L ≤ E₂) {F : ℕ} {N₀ : Matrix (Fin m) (Fin m) ℤ}
  (d : Par E₂ m F N₀) {A : Type} [CommRing A] [Algebra ℤ_[p] A] (S₂ : Dom E₂ A) (Nc : ℕ) (q : SwissCheeseData d S₂ Nc)
  (g : ℕ) (hg : m * (auxNatConstant d S₂ Nc q + kQ' d S₂ Nc q) < g) (x : S₂.X) (hs : S₂.pt x S₂.s = 0)
include hg hs

theorem point_alphaSequence_eq_inclusion (αh : ℕ → OE L) (hα : ∀ l ≤ m, (αh l : Qp p) = (p : Qp p) ^ g * sig (xn d) l) (l : ℕ) (hl : l ≤ m) :
    S₂.pt x (alphaSequence d S₂ Nc q g l) = inc (h₁₂.trans (S₂.le x)) (αh l) :=
  Subtype.ext ((point_alphaSequence_eq d S₂ Nc q g hg x hs l hl).trans (hα l hl).symm)

theorem point_betaSequence_eq_inclusion (αh βh : ℕ → OE L) (hα : ∀ l ≤ m, (αh l : Qp p) = (p : Qp p) ^ g * sig (xn d) l)
    (hαβ : ∀ l ≤ m, αh l * βh l = (p : OE L) ^ (2 * g)) (l : ℕ) (hl : l ≤ m) :
    S₂.pt x (beQ d S₂ Nc q g l) = inc (h₁₂.trans (S₂.le x)) (βh l) := by
  have e1 := alF_mul_betaProduct (p : A) m g _ _ _ _ _ _ (h1Q d S₂ Nc q) (h2Q d S₂ Nc q) hg l hl
  have e2 := congrArg (fun z => ((S₂.pt x z : OE (S₂.fld x)) : Qp p)) e1
  have e3 := congrArg (fun z : OE L => (z : Qp p)) (hαβ l hl)
  simp only [map_mul, map_pow, map_natCast] at e2
  push_cast at e2 e3
  have ha := point_alphaSequence_eq d S₂ Nc q g hg x hs l hl
  have h0 : (p : Qp p) ^ g * sig (xn d) l ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ p_ne) (Finset.prod_ne_zero_iff.2 fun j _ => xn_ne d j)
  have e4 : ((S₂.pt x (alphaSequence d S₂ Nc q g l) : OE (S₂.fld x)) : Qp p) * (S₂.pt x (beQ d S₂ Nc q g l) : OE (S₂.fld x)) =
      ((S₂.pt x (alphaSequence d S₂ Nc q g l) : OE (S₂.fld x)) : Qp p) * (βh l : Qp p) := by
    rw [e2, ← e3, hα l hl, ← ha]
  rw [ha] at e4
  exact Subtype.ext (mul_left_cancel₀ h0 e4)

omit hg in
theorem match_U {u₀ : OE L} (hη : d.η = ((u₀ : Qp p) - 1) • 1) :
    (uQ d S₂).map (S₂.pt x) = (u₀ • (1 : Matrix (Fin m) (Fin m) (OE L))).map (inc (h₁₂.trans (S₂.le x))) := by
  have hs' : ((S₂.pt x S₂.s : OE (S₂.fld x)) : Qp p) = 0 := by rw [hs]; rfl
  have := map_uQ_at_point d S₂ h₁₂ x 0 hs'
  rw [hη] at this
  ext i j
  have k := congrFun (congrFun this i) j
  first | apply Subtype.ext | skip
  refine k.trans ?_
  by_cases e : i = j
  · subst e; simp; rfl
  · simp [e]

omit hg in
theorem match_N (hc : d.c = 1) :
    (monodromyComponentZero d S₂ Nc q).map (mx (S₂.pt x)).B =
      (N₀.map (Int.castRingHom (S₂.fld x))).map (ιo (AlgHom.id ℤ_[p] (OE (S₂.fld x)))) := by
  have hs' : ((S₂.pt x S₂.s : OE (S₂.fld x)) : Qp p) = 0 := by rw [hs]; rfl
  obtain ⟨l, hl, hl'⟩ := lam_pt d S₂ Nc q x 0 hs'
  have l1 : l = 1 := Subtype.ext (by rw [hl, hc]; simp)
  subst l1
  rw [map_one] at hl'
  ext i j
  simp [monodromyComponentZero, Matrix.map_apply, Matrix.smul_apply, hl']
end
end SemistableCompatibility.TriangularCurveMatching
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin SemistableCompatibility.IdempotentSumCyclicRecursion SemistableCompatibility.SmoothElementsIdempotents SemistableCompatibility.CyclicConjugationIterate SemistableCompatibility.FrobeniusFixedSmoothConstants SemistableCompatibility.RootsScalingFieldAdjunction SemistableCompatibility.ScalarFamilyRecursion SemistableCompatibility.MatrixLiftToSubfield SemistableCompatibility.GeneralLinearOfMatrix SemistableCompatibility.ScalarFamilyAtPoints SemistableCompatibility.ParameterCommutingUnits
  SemistableCompatibility.ComponentDataExistence SemistableCompatibility.ParameterPointValues SemistableCompatibility.FrobeniusTypeParts SemistableCompatibility.TriangularBlockNaturality SemistableCompatibility.DiagonalModuleMonodromy SemistableCompatibility.TriangularBlockIsomorphism SemistableCompatibility.CurveStartParameters

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace SemistableCompatibility.TriangularCurveLevel
noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem n0_pt {E₂ : PadicCoeffField p} [FiniteDimensional ℚ_[p] E₂] {F : ℕ} {N₀ : Matrix (Fin m) (Fin m) ℤ}
    (d : Par E₂ m F N₀) {A : Type} [CommRing A] [Algebra ℤ_[p] A] (S₂ : Dom E₂ A) (Nc : ℕ) (q : SwissCheeseData d S₂ Nc)
    (x : S₂.X) (s0 : Qp p) (hs : ((S₂.pt x S₂.s : OE (S₂.fld x)) : Qp p) = s0) :
    ∃ l : S₂.fld x, (l : Qp p) = d.c * (1 + s0 * (d.v - 1)) ^ m ∧ (monodromyComponentZero d S₂ Nc q).map (mx (S₂.pt x)).B =
      (l • N₀.map (Int.castRingHom (S₂.fld x))).map (ιo (AlgHom.id ℤ_[p] (OE (S₂.fld x)))) := by
  obtain ⟨l, hl, hl'⟩ := lam_pt d S₂ Nc q x s0 hs
  refine ⟨l, hl, ?_⟩
  ext i j
  simp [monodromyComponentZero, Matrix.map_apply, Matrix.smul_apply, hl']

theorem lev_J (μ : TameTaylorWilesSystems.TameRingJordanTypes.Sh m) (i j : Fin m) (h : μ.J ℤ 1 i j ≠ 0) : μ.lev j = μ.lev i + 1 := by
  by_contra e
  exact h (if_neg fun k => e k.2.symm)

variable {E L E₂ : PadicCoeffField p} [FiniteDimensional ℚ_[p] L] [FiniteDimensional ℚ_[p] E₂] (h : E ≤ L) (h₁₂ : L ≤ E₂)
  {F : ℕ} [NeZero F] (F' : ℕ) (hF : F = 2 * F') (hm : m ≤ F' + 1) {ε : ZMod F → AinfWithCoefficients p (OE L)} (hε : Eps L F ε)
  (cl : Sg L → ZMod F) (hcl : ∀ ψ, coeffAinfToBdRPlus p _ (ε ψ) = ∑ σ, if cl σ = ψ then eS L σ else 0)
  (J : Matrix (Fin m) (Fin m) ℤ) (hJ : IsNilpotent J) (μ : TameTaylorWilesSystems.TameRingJordanTypes.Sh m) (hr : ∀ i, rkJ J i = μ.r i)
  (d : Par E₂ m F (μ.J ℤ 1)) (hc : d.c = 1) (u₀ : OE L) (hu : (p : OE L) ∣ u₀ - 1) (hη : d.η = ((u₀ : Qp p) - 1) • 1)
  {A : Type} [CommRing A] [Algebra ℤ_[p] A] (S₂ : Dom E₂ A) (Nc : ℕ) (q : SwissCheeseData d S₂ Nc) (g : ℕ)
  (hg : m * (auxNatConstant d S₂ Nc q + kQ' d S₂ Nc q) < g)
  (αh βh : ℕ → OE L) (hα : ∀ l ≤ m, (αh l : Qp p) = (p : Qp p) ^ g * sig (xn d) l)
  (hαβ : ∀ l ≤ m, αh l * βh l = (p : OE L) ^ (2 * g))
  {D : Fin m → OE L} (hD : ∀ l, D l ≠ 0) (st : ∀ i j, μ.J ℤ 1 i j ≠ 0 → D j = (p : OE L) ^ F * D i)
  (δh δs : Dat (blL m g cl) (inc (le_refl L))) (bh : ZMod F → Matrix (Fin m) (Fin m) (OE L)) (kh : ℕ)
  (habh : ∀ ψ, blockFrobeniusComponent p g αh βh (u₀ • 1) ψ * bh ψ = (p : OE L) ^ kh • 1) (c : GL (Fin m) (BmaxPlusWithCoefficients p (OE L)))
  (hdh : IsDatOf (blA ε (inc (le_refl L)) g αh βh (u₀ • 1)) δh) (sm : IsSmoothMatrix c.val)
  (hγ : c.val.map (iota p _) * δh.γ.val = δs.γ.val) (hA : c.val * δh.A0.val = δs.A0.val * c.val.map (fB _))
  (hN : c.val * transportedMonodromy ε (AlgHom.id ℤ_[p] (OE L)) (acH _ bh kh habh) ((μ.J ℤ 1).map (Int.castRingHom L)) =
    diagonalModuleMonodromy₂ ε (μ.J ℤ 1) * c.val)

include h₁₂ hF hm hε hcl hJ hr hc hu hη hg hα hαβ hD st hdh sm hγ hA hN in
set_option maxHeartbeats 1600000 in
theorem curve (A₁ : GL (Fin m) (BmaxPlusWithCoefficients p (OE E))) (N₁ : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E)))
    (ax : ZMod F → GL (Fin m) L) (nx : ZMod F → Matrix (Fin m) (Fin m) L)
    (hAx : A₁.val.map (mx (inc h)).B = cs (eB ε (AlgHom.id ℤ_[p] (OE L)))
      (fun ψ => (ax ψ).val.map (ιo (AlgHom.id ℤ_[p] (OE L)))))
    (hNx : N₁.map (mx (inc h)).B = cs (eB ε (AlgHom.id ℤ_[p] (OE L)))
      (fun ψ => (nx ψ).map (ιo (AlgHom.id ℤ_[p] (OE L)))))
    (hrx : ∀ ψ, nx ψ * (ax ψ).val = (p : L) • ((ax ψ).val * nx (ψ - 1)))
    (c0 : GL (Fin m) (S₂.fld S₂.x1)) (Dm : Matrix (Fin m) (Fin m) (Qp p)) (σ : Qp p)
    (hΦx : (pa (fun ψ => (ax ψ).val) F).map (algebraMap L (Qp p)) * ((c0⁻¹).val.map (algebraMap _ (Qp p))) =
      ((c0⁻¹).val.map (algebraMap _ (Qp p))) * (Dm * (1 + ((1 : Qp p) - 1) • d.η + (1 : Qp p) • d.η')))
    (hXD : Matrix.diagonal (fun i => d.x i * (1 + 1 * (d.y i - 1)) ^ m / (d.u * ∏ j, (1 + 1 * (d.y j - 1)))) = σ • Dm)
    (hNYx : (nx 0).map (algebraMap L (Qp p)) * ((c0⁻¹).val.map (algebraMap _ (Qp p))) =
      ((c0⁻¹).val.map (algebraMap _ (Qp p))) * ((d.c * (1 + 1 * (d.v - 1)) ^ m) • (μ.J ℤ 1).map (Int.castRingHom (Qp p))))
    (k0 : S₂.fld S₂.x1) (hk0 : k0 ≠ 0) (hk : (k0 : Qp p) ^ F = (p : Qp p) ^ ((m - 1) * g * F) * σ) :
    ∃ cv : CurveOfData L m (blL m g cl), cv.Joins h J δs.A0.val (diagonalModuleMonodromy₂ ε (μ.J ℤ 1)) A₁.val N₁ ∧ cv.Same δs := by
  let S := resDom h₁₂ S₂
  let α := alphaSequence d S₂ Nc q g
  let β := beQ d S₂ Nc q g
  have hm0 : ∀ l ≤ m, α l * β l = (p : A) ^ (2 * g) ∧ (p : A) ∣ α l ∧ (p : A) ∣ β l := fun l hl =>
    ⟨alF_mul_betaProduct (p : A) m g _ _ _ _ _ _ (h1Q d S₂ Nc q) (h2Q d S₂ Nc q) hg l hl,
      dvd_alphaProduct (p : A) m g _ _ _ _ _ _ (h1Q d S₂ Nc q) (h2Q d S₂ Nc q) hg l hl,
      dvd_betaProduct (p : A) m g _ _ _ _ _ _ (h1Q d S₂ Nc q) (h2Q d S₂ Nc q) hg l hl⟩
  have hg0 : 0 < g := by omega
  obtain ⟨δ, b, k, hb, hd, hA0, hab, hprd⟩ := exists_block_with_matrix hε cl hcl F' S.o g α β (uQ d S₂) S.coef hF hm hg0 hm0
    (betaProduct_zero _ m g _ _ _ _ _ _ (h1Q d S₂ Nc q) (h2Q d S₂ Nc q) hg)
    (alphaProduct_top _ m g _ _ _ _ _ _ (h1Q d S₂ Nc q) (h2Q d S₂ Nc q) hg
      (nu_prod S₂ q.M q.zl q.κ q.hh (q.hh + q.hh₂) Nc q.hκp)) (p_dvd_uQ_sub_one d S₂)
  let NC := ncF S.o ε (componentGL _ b k hab) (monodromyComponentZero d S₂ Nc q)
  have hphi := phi_part d S₂ Nc q g hg F' _ b k hab hprd
  have hty : TyN J NC := by
    refine monodromyType_part (le_refl L) h₁₂ hε d S₂ Nc q _ b k hab J μ.lev (lev_J μ) (diagonalModuleMonodromy₂ ε (μ.J ℤ 1))
      (diagonalModuleComponent hD) (monodromyComponent L (μ.J ℤ 1)) ?_ (relH hD _ st) (tyN_diagonalModuleMonodromy hε μ J hr) 1 (fun i j => ?_) (fun i j => ?_) ?_ hphi
    · rw [inc_id]; ext i j; exact coeffMap_id_apply _
    · by_cases e : i = j <;> simp [Matrix.one_apply, e, one_mem, zero_mem]
    · by_cases e : i = j <;> simp [Matrix.one_apply, e, one_mem, zero_mem]
    · rw [hc, monodromyComponent_zero, one_smul, Units.val_one, mul_one, one_mul]; ext; simp
  have hmon : IsMon δ NC := monodromyOfComponents_isMonodromy S.o hε δ (componentGL _ b k hab) (monodromyComponentZero d S₂ Nc q) J hJ hA0
    (fun ψ => TriangularCurveMatching.componentGL_and_inv_inC _ b k hab ψ) (frobeniusFixed_monodromyComponentZero d S₂ Nc q) hphi hty
  obtain ⟨δ₀, c₀, u, u', hu', ov, sm', e1, e2, e3⟩ := TriangularCurveStart.start S S₂.x0 hε g α β (uQ d S₂) b k hab αh βh (u₀ • 1)
    bh kh habh (TriangularCurveMatching.point_alphaSequence_eq_inclusion h₁₂ d S₂ Nc q g hg S₂.x0 S₂.s0 αh hα)
    (TriangularCurveMatching.point_betaSequence_eq_inclusion h₁₂ d S₂ Nc q g hg S₂.x0 S₂.s0 αh βh hα hαβ) (TriangularCurveMatching.match_U h₁₂ d S₂ S₂.x0 S₂.s0 hη)
    δ hb hd (μ.J ℤ 1) (monodromyComponentZero d S₂ Nc q) (TriangularCurveMatching.match_N d S₂ Nc q S₂.x0 S₂.s0 hc) δh δs c _ hdh sm hγ hA hN
  have hs1 : ((S₂.pt S₂.x1 S₂.s : OE (S₂.fld S₂.x1)) : Qp p) = 1 := by rw [S₂.s1]; rfl
  obtain ⟨l, hl, hl'⟩ := n0_pt d S₂ Nc q S₂.x1 1 hs1
  have iso := IdempotentComponentConjugation.iso_end h hε S F' g hF _ b k hab α β (uQ d S₂) hprd S₂.x1 _
    (fun i => val_pt d S₂ Nc q h₁₂ g hg S₂.x1 1 hs1 (fun j => by simpa using d.y0 j) i) _
    (map_uQ_at_point d S₂ h₁₂ S₂.x1 1 hs1) (μ.J ℤ 1) (monodromyComponentZero d S₂ Nc q) l hl' A₁ N₁ ax nx hAx hNx hrx c0 Dm σ hΦx hXD
    (by rw [hl]; exact hNYx) k0 hk0 hk
  refine ⟨⟨A, S, δ, NC, δ₀, ιo (AlgHom.id ℤ_[p] (OE (S₂.fld S₂.x1))) k0, c₀, u, u', hu'⟩,
    ⟨hmon, hty, ov, sm', e1, e2, ?_⟩, e3⟩
  dsimp only
  rw [hA0]
  exact iso
end
end SemistableCompatibility.TriangularCurveLevel
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin SemistableCompatibility.IdempotentSumCyclicRecursion SemistableCompatibility.SmoothElementsIdempotents SemistableCompatibility.CyclicConjugationIterate SemistableCompatibility.RootsScalingFieldAdjunction SemistableCompatibility.MatrixLiftToSubfield SemistableCompatibility.ParameterCommutingUnits SemistableCompatibility.ComponentDataExistence SemistableCompatibility.ParameterPointValues
  SemistableCompatibility.TriangularBlockNaturality SemistableCompatibility.DiagonalModuleMonodromy SemistableCompatibility.TriangularBlockIsomorphism SemistableCompatibility.CurveStartParameters SemistableCompatibility.UnitPowerParameters SemistableCompatibility.RationalEigenvalueIndependence

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace SemistableCompatibility
namespace TriangularCurveAssembly
noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem sig_succ (Xn : ℕ → Qp p) (i : ℕ) : sig Xn (i + 1) = sig Xn i * Xn i := Finset.prod_range_succ _ _

theorem alpha_succ_mul_beta_eq (g : ℕ) (Xn : ℕ → Qp p) (X0 : ∀ j, Xn j ≠ 0) {L : PadicCoeffField p} (αh βh : ℕ → OE L)
    (hα : ∀ l ≤ m, (αh l : Qp p) = (p : Qp p) ^ g * sig Xn l)
    (hαβ : ∀ l ≤ m, αh l * βh l = (p : OE L) ^ (2 * g)) (i : Fin m) :
    ((αh (i.val + 1) * βh i.val : OE L) : Qp p) = (p : Qp p) ^ (2 * g) * Xn i.val := by
  have s0 : sig Xn i.val ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => X0 j
  have p0 : (p : Qp p) ≠ 0 := FrobeniusEndNormalForm.p_ne
  have e := congrArg (fun z : OE L => (z : Qp p)) (hαβ i.val i.2.le)
  push_cast at e ⊢
  rw [hα i.val i.2.le] at e
  rw [hα (i.val + 1) i.2, sig_succ]
  have : (βh i.val : Qp p) = (p : Qp p) ^ g / sig Xn i.val := by
    field_simp
    rw [show 2 * g = g + g by ring, pow_add] at e
    have := mul_left_cancel₀ (pow_ne_zero g p0) ((mul_assoc _ _ _).symm.trans e)
    linear_combination this
  rw [this]; field_simp; ring

theorem prodX (F : ℕ) (hmF : m ∣ F) (μ : TameTaylorWilesSystems.TameRingJordanTypes.Sh m) (wv : μ.κ → ℕ) (hw : ∀ k, wv k ≠ 0) :
    sig (fun j => if hj : j < m then xF (p := p) F μ wv ⟨j, hj⟩ / uF F μ wv else 1) m = 1 := by
  have u0 : uF (p := p) F μ wv ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => by exact_mod_cast hw _) (pow_ne_zero _ FrobeniusEndNormalForm.p_ne)
  unfold sig
  rw [← Fin.prod_univ_eq_prod_range (fun j => if hj : j < m then xF (p := p) F μ wv ⟨j, hj⟩ / uF F μ wv else 1)]
  simp only [Fin.is_lt, dite_true, Fin.eta, Finset.prod_div_distrib, uF_pow_eq_prod_xF F hmF, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  exact div_self (pow_ne_zero _ u0)
end
end TriangularCurveAssembly

variable {p : ℕ} [Fact p.Prime]

open TriangularCurveAssembly in
set_option maxHeartbeats 4000000 in
theorem triCur (hC : T.SmoothElementsInWittProduct p) : T.ExistsCurvesFromDiagonalDatum p := by
  intro E _ m J ι _ A₀ N hm hJ hA hNs hrel hty
  classical
  obtain ⟨μ, bk, hbk, hr, hmono, hlev⟩ := ShapePrimeIndependence.sortSh J hJ
  let Sset : Finset (BmaxPlusWithCoefficients p (OE E)) := Finset.univ.biUnion fun k : ι =>
    Finset.univ.image (fun ij : Fin m × Fin m => (A₀ k).val ij.1 ij.2) ∪
      Finset.univ.image (fun ij : Fin m × Fin m => N k ij.1 ij.2)
  have memS : ∀ k i j, (A₀ k).val i j ∈ Sset ∧ N k i j ∈ Sset := fun k i j => by
    simp only [Sset, Finset.mem_biUnion, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨⟨k, Or.inl ⟨(i, j), rfl⟩⟩, ⟨k, Or.inr ⟨(i, j), rfl⟩⟩⟩
  have hsm : ∀ s ∈ Sset, Smooth (fun g => (mσ _ g).B) s := by
    intro s hs
    simp only [Sset, Finset.mem_biUnion, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hs
    obtain ⟨k, ⟨ij, rfl⟩ | ⟨ij, rfl⟩⟩ := hs
    · exact hA k ij.1 ij.2
    · exact hNs k ij.1 ij.2
  obtain ⟨E₁, h, F, hF0, fd1, ⟨r, hr2⟩, hE⟩ := hC E Sset (2 * m) (by omega) hsm
  obtain ⟨ε, hε, hdec⟩ := hE E₁ (le_refl E₁)
  have hF : F = 2 * (m * r) := by rw [hr2]; ring
  have hr1 : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with e | e
    · exact absurd (by rw [hr2, e, mul_zero]) (NeZero.ne F)
    · exact e
  have hm' : m ≤ m * r + 1 := by nlinarith
  have hmF : m ∣ F := ⟨2 * r, by rw [hr2]; ring⟩
  obtain ⟨cl, hcl⟩ := hε.dR
  have comp := fun k => FrobeniusComponents.comps h hε J (A₀ k) (N k) (fun i j => hdec _ (memS k i j).1)
    (fun i j => hdec _ (memS k i j).2) (hrel k) (hty k)
  choose ax nx hAx hNx hrx hrank using comp
  obtain ⟨u₀n, w, hu, hup, ⟨z, hz⟩, hw, hw'⟩ := ShapePrimeIndependence.primes p (Fact.out)
  let u₀ : OE E₁ := (u₀n : OE E₁)
  have hzQ : (u₀ : Qp p) - 1 = (p : Qp p) * (z : Qp p) := by
    have := congrArg (Int.cast : ℤ → Qp p) hz
    push_cast at this
    simpa [u₀] using this
  have hu₀ : ‖(u₀ : Qp p) - 1‖ ≤ ‖(p : Qp p)‖ := by
    rw [hzQ, norm_mul]
    have : ‖(z : Qp p)‖ ≤ 1 := by
      rw [show (z : Qp p) = algebraMap ℚ_[p] (Qp p) (z : ℚ_[p]) by simp, PadicAlgCl.norm_extends]
      exact Padic.norm_int_le_one z
    nlinarith [norm_nonneg (p : Qp p)]
  have hudvd : (p : OE E₁) ∣ u₀ - 1 := ⟨(z : OE E₁), Subtype.ext (by push_cast; exact hzQ)⟩
  have u0 : u₀ ≠ 0 := fun e => by
    have := congrArg (fun x : OE E₁ => (x : Qp p)) e
    simp only [u₀] at this
    push_cast at this
    exact hu.ne_zero (by exact_mod_cast this)
  let wv : μ.κ → ℕ := fun k => w (bk k)
  have hwv : ∀ k, wv k ≠ 0 := fun k => (hw' _).1.ne_zero
  have ends := fun k => endPar hm hmF μ J hr wv hwv u₀ hu₀ (ax k) (nx k) (hrx k) (hrank k)
  choose E₂ fd2 h₁₂ d A cA aA S₂ Nc q Y Dm w' σ hdx hdu hdc hdη hY hYi hw2 hw0 hwσ hΦ hXD hNY using ends
  let Xn : ℕ → Qp p := fun j => if hj : j < m then xF F μ wv ⟨j, hj⟩ / uF F μ wv else 1
  have uF0 : uF (p := p) F μ wv ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => by exact_mod_cast hwv _) (pow_ne_zero _ FrobeniusEndNormalForm.p_ne)
  have xF0 : ∀ i, xF (p := p) F μ wv i ≠ 0 := fun i =>
    mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hwv _)) (pow_ne_zero _ (pow_ne_zero _ FrobeniusEndNormalForm.p_ne))
  have X0 : ∀ j, Xn j ≠ 0 := fun j => by
    simp only [Xn]; split_ifs
    · exact div_ne_zero (xF0 _) uF0
    · exact one_ne_zero
  have iX : ∀ j, Xn j ∈ E₁ := fun j => by
    simp only [Xn]; split_ifs
    · exact div_mem (xF_mem_coeffField E₁ F μ wv _) (diagonalModuleScalar_mem E₁ F μ wv)
    · exact one_mem _
  have hxn : ∀ k, xn (d k) = Xn := fun k => funext fun j => by simp [xn, Xn, hdx k, hdu k]
  obtain ⟨M, hM⟩ := exists_factorisation_parameters E₁ Xn iX X0 (prodX F hmF μ wv hwv)
  let bnd : ℕ := ∑ k, m * (auxNatConstant (d k) (S₂ k) (Nc k) (q k) + kQ' (d k) (S₂ k) (Nc k) (q k))
  refine ⟨E₁, fd1, h, 2 * (M + bnd + 1), fun G hG hGe => ?_⟩
  obtain ⟨g, hg⟩ := hGe
  have g2 : G = 2 * g := by omega
  have hgM : M < g := by omega
  have hgk : ∀ k, m * (auxNatConstant (d k) (S₂ k) (Nc k) (q k) + kQ' (d k) (S₂ k) (Nc k) (q k)) < g := fun k => by
    have := Finset.single_le_sum (f := fun k => m * (auxNatConstant (d k) (S₂ k) (Nc k) (q k) + kQ' (d k) (S₂ k) (Nc k) (q k)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    simp only [bnd] at hG
    omega
  obtain ⟨αh, βh, hα, hαβ, hb0, ham⟩ := hM g hgM
  have stX : ∀ i j, μ.J ℤ 1 i j ≠ 0 → Xn j.val = (p : Qp p) ^ F * Xn i.val := fun i j hij => by
    obtain ⟨e1, e2⟩ := J_ne hij
    simp only [Xn, i.2, j.2, dite_true, Fin.eta, xF, e1, ← e2, pow_succ]
    ring
  obtain ⟨D, hD, δh, δs, bh, kh, habh, c, hDv, st', hdh, hsA, sm, hγ, hA', hN'⟩ :=
    hub hε cl hcl (m * r) g αh βh u₀ hF hm' (by omega) hαβ hb0 ham hudvd u0 (fun i => Xn i.val)
      (alpha_succ_mul_beta_eq g Xn X0 αh βh hα (fun l hl => (hαβ l hl).1)) (fun i => X0 _) (μ.J ℤ 1) stX
  have curves : ∀ k, ∃ cv : CurveOfData E₁ m (blL m g cl),
      cv.Joins h J δs.A0.val (diagonalModuleMonodromy₂ ε (μ.J ℤ 1)) (A₀ k).val (N k) ∧ cv.Same δs := by
    intro k
    have := fd2 k
    letI := cA k
    letI := aA k
    have hle := (S₂ k).le (S₂ k).x1
    let Yl := liftGLToSubfield ((S₂ k).fld (S₂ k).x1) (Y k) (fun i j => hle (hY k i j)) (fun i j => hle (hYi k i j))
    have hYl : (Yl⁻¹⁻¹).val.map (algebraMap _ (Qp p)) = (Y k).val := by rw [inv_inv]; rfl
    let k0 : (S₂ k).fld (S₂ k).x1 := ⟨(p : Qp p) ^ ((m - 1) * g) * w' k,
      mul_mem (pow_mem (natCast_mem _ _) _) (hle (hw2 k))⟩
    refine TriangularCurveLevel.curve h (h₁₂ k) (m * r) hF hm' hε cl hcl J hJ μ hr (d k) (hdc k) u₀ hudvd (hdη k) (S₂ k) (Nc k)
      (q k) g (hgk k) αh βh (by rw [hxn k]; exact hα) (fun l hl => (hαβ l hl).1) hD st' δh δs bh kh habh c hdh sm
      hγ hA' hN' (A₀ k) (N k) (ax k) (nx k) (hAx k) (hNx k) (hrx k) Yl⁻¹ (Dm k) (σ k) (by rw [hYl]; exact hΦ k)
      (hXD k) (by rw [hYl]; exact hNY k) k0 ?_ ?_
    · intro e
      have := congrArg (fun x : (S₂ k).fld (S₂ k).x1 => (x : Qp p)) e
      exact mul_ne_zero (pow_ne_zero _ FrobeniusEndNormalForm.p_ne) (hw0 k) this
    · change ((p : Qp p) ^ ((m - 1) * g) * w' k) ^ F = _
      rw [mul_pow, hwσ, ← pow_mul]
  choose cv hcv using curves
  refine ⟨blL m g cl, δs, diagonalModuleMonodromy₂ ε (μ.J ℤ 1), F, hF0, ε, alH D, nuH E₁ (μ.J ℤ 1), fun l => bk (μ.blk l), μ.lev,
    fun a => ((rationalFrobeniusEigenvalue (p := p) m F g u₀n μ wv w a : ℚ) : Qp p), fun σ' => ?_, tyN_diagonalModuleMonodromy hε μ J hr, hε,
    hsA.trans (ahM_eq_sum_diagonal ε hD), diagonalModuleMonodromy_eq_sum ε _, isMon_diagonalModuleMonodromy hε hD (μ.J ℤ 1) J hJ st' (tyN_diagonalModuleMonodromy hε μ J hr) δs hsA,
    fun ψ a b hba => RationalEigenvalueIndependence.nu_le E₁ μ hlev ψ a b hba, fun l => ?_, fun a => ?_,
    fun e k j hk hprod => RationalEigenvalueIndependence.indep m F g u₀n μ bk w hm hu hup hw hw' e k j hk hprod,
    fun a b => RationalEigenvalueIndependence.nuH_zero_ne_zero_iff E₁ μ bk hbk a b, fun j j' e hj => hlev j j' (hbk e) hj, hmono, fun j hj => ?_, cv, hcv⟩
  · rw [g2]; exact FrobeniusPairProduct.map_lamk_univ_val _
  · dsimp only
    have hu0c : ((u₀ : OE E₁) : Qp p) = (u₀n : Qp p) := by simp [u₀]
    rw [prod_alH, hDv, cast_betQ_eq, hu0c]
    simp only [Xn, l.2, dite_true, Fin.eta, xF, wv, pow_mul]
    field_simp
  · dsimp only
    rw [cast_betQ_eq]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ FrobeniusEndNormalForm.p_ne) (by exact_mod_cast hu.ne_zero))
      (pow_ne_zero _ (by exact_mod_cast (hw' a).1.ne_zero))) uF0
  · obtain ⟨j', h1, h2⟩ := μ.down j (Nat.sub_le (μ.lev j) 1)
    exact ⟨j', by simp only [h1], by omega⟩

end SemistableCompatibility
end
