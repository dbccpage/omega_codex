import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.IwahoriEigenvectors
import Gln.Functoriality.SmallRank.PadicGroups.CharacterTraces.IwahoriTestFunctions
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.NonSplitPlaces
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open UnitaryTraceFormula UnitaryTraceFormula.MatrixAlgebraLatticeDatum OrbitalEulerProduct UnitaryTraceFormula.UnitaryOrbitalIntegral UnitaryBaseChange.CocompactLatticeForms UnitaryTraceFormula.SplitPlaceFrame UnitaryTraceFormula.SmallMatrixCongruences
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.LevelFixedVector
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (q : HermitianMatrixFrame (A0 E n))
theorem peel {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1)))} {y : M.Y} (S : Finset (Pl E)) (P : ∀ v : Pl E, GLv (Fin (n + 1)) v → Prop)
    (P1 : ∀ v, P v 1)
    (loc : ∀ v ∈ S, ∀ g ∈ U1 q, P v (pG q v g) → ∃ i ∈ U1 q, pG q v i = pG q v g ∧
      (∀ x, x ≠ v → x ≠ cP v → pG q x i = 1) ∧ M.π i y = y)
    (base : ∀ g ∈ U1 q, (∀ v ∈ S, pG q v g = 1) → M.π g y = y) :
    ∀ R ⊆ S, ∀ g ∈ U1 q, (∀ v ∈ S, v ∉ R → cP v ∉ R → pG q v g = 1) → (∀ v ∈ R, P v (pG q v g)) → M.π g y = y := by
  intro R
  induction R using Finset.induction_on with
  | empty => exact fun _ g hg h1 _ => base g hg fun v hv => h1 v hv (Finset.notMem_empty v) (Finset.notMem_empty _)
  | insert u R hu ih =>
    intro hsub g hg h1 h2
    obtain ⟨i, iU, i1, i2, i3⟩ := loc u (hsub (Finset.mem_insert_self u R)) g hg (h2 u (Finset.mem_insert_self u R))
    have gu : pG q u (i⁻¹ * g) = 1 := by rw [map_mul, map_inv, i1, inv_mul_cancel]
    have gc : pG q (cP u) (i⁻¹ * g) = 1 := component_conjPlace_eq_one₂ q gu
    have oth : ∀ x, x ≠ u → x ≠ cP u → pG q x (i⁻¹ * g) = pG q x g := fun x a b => by
      rw [map_mul, map_inv, i2 x a b, inv_one, one_mul]
    have := ih ((Finset.subset_insert u R).trans hsub) (i⁻¹ * g) (mul_mem (inv_mem iU) hg) (fun v hv a b => ?_) (fun v hv => ?_)
    · rw [← mul_inv_cancel_left i g, map_mul, Module.End.mul_apply, this, i3]
    · by_cases e1 : v = u
      · rw [e1]; exact gu
      by_cases e2 : v = cP u
      · rw [e2]; exact gc
      rw [oth v e1 e2]
      refine h1 v hv (fun h => (Finset.mem_insert.1 h).elim e1 a) fun h => (Finset.mem_insert.1 h).elim (fun e => e2 ?_) b
      rw [← e, conjPlace_conjPlace_eq_self]
    · by_cases e2 : v = cP u
      · rw [e2, gc]; exact P1 _
      rw [oth v (fun e => hu (e ▸ hv)) e2]
      exact h2 v (Finset.mem_insert_of_mem hv)
theorem inert {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1)))} {y : M.Y} (S : Finset (Pl E)) (hy : ∀ g ∈ SphericalVectorFixers q S, M.π g y = y) {w : Pl E}
    (c : cP w = w) {g} (hg : g ∈ U1 q) : ∃ i ∈ U1 q, pG q w i = pG q w g ∧ (∀ x, x ≠ w → x ≠ cP w → pG q x i = 1) ∧
      M.π i y = y := by
  have m : finiteAdelicPlaceInclusion w (pG q w g) ∈ FiniteAdelicUnitaryGroup₂ E (n + 1) := mem_finiteAdelicUnitary_iff_localComponent.2 fun u u' e => by
    by_cases b : u = w
    · subst b
      obtain rfl : u = u' := c.symm.trans e
      rw [cp_iw_self]; exact mem_finiteAdelicUnitary_iff_localComponent.1 (e_mem q g) _ _ e
    · rw [cp_iw_eq_one_of_ne _ b, cp_iw_eq_one_of_ne, map_one]
      exact fun h => b (by rw [← conjPlace_conjPlace_eq_self u, e, h, c])
  have ev : q.e ((phi q).symm ⟨_, m⟩).1 = finiteAdelicPlaceInclusion w (pG q w g) := by rw [← phi_val, MulEquiv.apply_symm_apply]
  have sp : FixesSphericalVector q ((phi q).symm ⟨_, m⟩) := fun u => by
    rw [ev]
    by_cases b : u = w
    · subst b; rw [if_pos c, cp_iw_self]; exact (mem_U1 q).1 hg u
    · rw [cp_iw_eq_one_of_ne _ b]; split_ifs; exacts [one_mem _, rfl]
  refine ⟨_, sph_U1 q sp, by rw [pG_eq_cp, ev, cp_iw_self], fun x h1 h2 => by rw [pG_eq_cp, ev, cp_iw_eq_one_of_ne _ h1], hy _ (.inr sp)⟩
theorem exists_congruence_level_fixing_vector (os : LocalOrbitalIntegralBasics) {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1)))} (hM : IsSmoothAdmissibleUnitarisable M) (y : M.Y) (S : Finset (Pl E)) :
    ∃ m₀, ∀ v ∈ S, ∀ h : cP v ≠ v, ∀ m ≥ m₀, ∀ a ∈ PrincipalCongruenceSubgroup₆ v (n + 1) m, M.π (jG q h a) y = y := by
  have : ∀ v, ∃ m, ∀ h : cP v ≠ v, ∀ k ≥ m, ∀ a ∈ PrincipalCongruenceSubgroup₆ v (n + 1) k, M.π (jG q h a) y = y := fun v => by
    by_cases h : cP v ≠ v
    · obtain ⟨m, hm⟩ := kmJ q os h (LocalHarmonicAnalysis.stab M.π y) (hM.1 y)
      exact ⟨m, fun h' k hk a ha => (hm k hk a ha).1⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose f hf using this
  exact ⟨S.sup f, fun v hv h m hm a ha => hf v h m (le_trans (Finset.le_sup hv) hm) a ha⟩
end NonPolarizableAndCovers.LevelFixedVector
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open UnitaryTraceFormula UnitaryTraceFormula.MatrixAlgebraLatticeDatum OrbitalEulerProduct UnitaryTraceFormula.UnitaryOrbitalIntegral UnitaryBaseChange.CocompactLatticeForms UnitaryTraceFormula.SplitPlaceFrame UnitaryTraceFormula.SmallMatrixCongruences NonPolarizableAndCovers.IwahoriTestVector NonPolarizableAndCovers.LevelFixedVector
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.FixedVectorExistence
set_option maxHeartbeats 1000000 in
theorem levelFixedVector_of_iwahoriOperatorsMultiply (h0 : LocalInputs₃) (hl : HeckePreservesSpherical) (lr : LocalTraceProperties) (im : IwahoriOperatorsMultiply) : Vec := by
  intro E _ _ p _ ι n q S T qe un pl M Y α hM hY sY off hT
  have os : LocalOrbitalIntegralBasics := h0.2.2.1
  have Sc : ∀ w ∈ S, cP w ∈ S := pl.cl
  obtain ⟨y, yY, y0, hy⟩ := glob q os hM hY sY S Sc off
  have TS : ∀ w ∈ T, w ∈ S ∧ cP w ≠ w ∧ cP w ∉ T := fun w hw =>
    ⟨(pl.ov w (pl.iw w hw).1).2, (pl.ov w (pl.iw w hw).1).1, (pl.iw w hw).2⟩
  obtain ⟨z, zY, z0, zS, zT⟩ := exists_iwahori_eigenvector q os hl lr im hY TS hT yY y0 hy
  obtain ⟨m₀, hm⟩ := exists_congruence_level_fixing_vector q os hM z S
  refine ⟨z, zY, z0, ⟨m₀, fun m hm' g hg => ?_⟩, fun w hw a ha => (zT w hw (TS w hw).2.1).2 a ha⟩
  obtain ⟨⟨gU, gT⟩, gS⟩ := hg
  have gT' : ∀ w ∈ T, pG q w g ∈ AutomorphicRepresentationsGL.Iw w (n + 1) := fun w hw => Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 gT w) hw
  have gS' : ∀ u ∈ S, cP u ≠ u → u ∉ T → cP u ∉ T → pG q u g ∈ PrincipalCongruenceSubgroup₆ u (n + 1) m := fun u hu a b c =>
    Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 gS u) hu) ⟨a, b, c⟩
  let P : ∀ v : Pl E, GLv (Fin (n + 1)) v → Prop := fun v a =>
    if v ∈ T then a ∈ AutomorphicRepresentationsGL.Iw v (n + 1) else if cP v = v then True else a ∈ PrincipalCongruenceSubgroup₆ v (n + 1) m
  have P1 : ∀ v, P v 1 := fun v => by
    dsimp only [P]; split_ifs
    · exact one_mem _
    · exact one_mem _
  refine peel q S P P1 (fun v hv g hg hP => ?_) (fun g hg h => zS g (.inl ⟨hg, fun v hv => h v (Finset.mem_coe.1 hv)⟩))
    (S.filter fun v => cP v ∉ T) (Finset.filter_subset _ _) g gU (fun v hv h1 h2 => ?_) (fun v hv => ?_)
  · by_cases vT : v ∈ T
    · have cv := (TS v vT).2.1
      have hP' : pG q v g ∈ AutomorphicRepresentationsGL.Iw v (n + 1) := by simpa [P, vT] using hP
      exact ⟨jG q cv (pG q v g), jG_mem_U1 q cv ((mem_U1 q).1 hg v), (spl q cv).pj _, fun x a b => pG_jG_eq_one_of_ne q cv a b _,
        (zT v vT cv).1 _ hP'⟩
    · by_cases c : cP v = v
      · exact inert q S zS c hg
      · have hP' : pG q v g ∈ PrincipalCongruenceSubgroup₆ v (n + 1) m := by simpa [P, vT, c] using hP
        exact ⟨jG q c (pG q v g), jG_mem_U1 q c ((mem_U1 q).1 hg v), (spl q c).pj _, fun x a b => pG_jG_eq_one_of_ne q c a b _,
          hm v hv c m hm' _ hP'⟩
  · exfalso
    have cT : cP v ∈ T := by
      by_contra h
      exact h1 (Finset.mem_filter.2 ⟨hv, h⟩)
    exact h2 (Finset.mem_filter.2 ⟨Sc v hv, (TS _ cT).2.2⟩)
  · obtain ⟨vS, vc⟩ := Finset.mem_filter.1 hv
    dsimp only [P]
    split_ifs with a b
    · exact gT' v a
    · exact gS' v vS b a vc
end NonPolarizableAndCovers.FixedVectorExistence
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.HeckeMultiplicativity
theorem antitone_fundamentalCoweight (N k : ℕ) : Antitone (fundamentalCoweight N k) := fun i j hij => by
  unfold fundamentalCoweight
  have : (i : ℕ) ≤ j := hij
  split_ifs <;> omega
theorem exists_eq_fundamentalCoweight_of_zero_or_one {N : ℕ} (χ : Fin N → ℤ) (ha : Antitone χ) (h01 : ∀ i, χ i = 0 ∨ χ i = 1) : ∃ k ≤ N, χ = fundamentalCoweight N k := by
  have ex : ∃ j : ℕ, j = N ∨ ∃ h : j < N, χ ⟨j, h⟩ = 0 := ⟨N, .inl rfl⟩
  refine ⟨Nat.find ex, ?_, funext fun i => ?_⟩
  · rcases Nat.find_spec ex with h | ⟨h, -⟩ <;> omega
  · unfold fundamentalCoweight
    split_ifs with hi
    · rcases h01 i with h | h
      · exact absurd (.inr ⟨i.2, h⟩) (Nat.find_min ex hi)
      · exact h
    · push Not at hi
      rcases Nat.find_spec ex with h | ⟨h, h0⟩
      · omega
      · have := ha (show (⟨Nat.find ex, h⟩ : Fin N) ≤ i from hi)
        rcases h01 i with e | e
        · exact e
        · omega
theorem char_eq {N : ℕ} (hN : 0 < N) (f g : (Fin N → ℤ) → ℂ)
    (hf : ∀ a b, Antitone a → Antitone b → f (a + b) = f a * f b)
    (hg : ∀ a b, Antitone a → Antitone b → g (a + b) = g a * g b) (g0 : g 0 = 1)
    (h : ∀ k ≤ N, f (fundamentalCoweight N k) = g (fundamentalCoweight N k)) : ∀ a, Antitone a → f a = g a := by
  have A : ∀ m : ℕ, ∀ a : Fin N → ℤ, Antitone a → (∀ i, 0 ≤ a i ∧ a i ≤ (m : ℤ)) → f a = g a := by
    intro m
    induction m with
    | zero =>
      intro a ha hb
      have : a = fundamentalCoweight N 0 := funext fun i => by
        have := hb i
        simp only [fundamentalCoweight, Nat.not_lt_zero, if_false]
        push_cast at this
        omega
      rw [this]; exact h 0 (Nat.zero_le _)
    | succ m ih =>
      intro a ha hb
      set χ : Fin N → ℤ := fun i => min (a i) 1 with hχd
      have hχ : Antitone χ := fun i j hij => min_le_min_right 1 (ha hij)
      obtain ⟨k, hk, e⟩ := exists_eq_fundamentalCoweight_of_zero_or_one χ hχ (fun i => by have := hb i; simp only [χ]; omega)
      have ha' : Antitone (a - χ) := fun i j hij => by
        have := ha hij
        simp only [Pi.sub_apply, χ]
        omega
      have fχ : f χ = g χ := by rw [e]; exact h k hk
      have e2 : χ + (a - χ) = a := add_sub_cancel χ a
      rw [← e2, hf _ _ hχ ha', hg _ _ hχ ha', fχ, ih _ ha' (fun i => by
        have := hb i
        simp only [Pi.sub_apply, χ]
        push_cast at this ⊢
        omega)]
  intro a ha
  let l : Fin N := ⟨N - 1, by omega⟩
  let c : ℤ := |a l|
  let e : Fin N → ℤ := fun _ => c
  have he : Antitone e := fun _ _ _ => le_rfl
  have hne : Antitone (-e) := fun _ _ _ => le_rfl
  have hae : Antitone (a + e) := fun i j hij => by
    simp only [Pi.add_apply]
    exact add_le_add_left (ha hij) _
  have fe : f e = g e := A c.toNat e he fun i => ⟨abs_nonneg _, by simp [e, c]⟩
  have fae : f (a + e) = g (a + e) := by
    refine A (a ⟨0, hN⟩ + c).toNat _ hae fun i => ?_
    have h1 : a l ≤ a i := ha (show i ≤ l from by show (i : ℕ) ≤ N - 1; omega)
    have h2 : a i ≤ a ⟨0, hN⟩ := ha (show (⟨0, hN⟩ : Fin N) ≤ i from Nat.zero_le _)
    have h3 : -c ≤ a l := neg_abs_le _
    simp only [Pi.add_apply, e]
    omega
  have ge : g e ≠ 0 := fun h0 => by
    have := hg e (-e) he hne
    rw [add_neg_cancel, g0, h0, zero_mul] at this
    exact one_ne_zero this
  rw [hf a e ha he, hg a e ha he, fe] at fae
  exact mul_right_cancel₀ ge fae
theorem iwahoriHecke_smul {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ} (ρ : Rp (GLv (Fin N) w)) {t : GLv (Fin N) w}
    (fin : (UnitaryTraceComparison.dc (AutomorphicRepresentationsGL.Iw w N) t).Finite) (c : ℂ) (y : ρ.Y) : hk ρ (AutomorphicRepresentationsGL.Iw w N) t (c • y) = c • hk ρ (AutomorphicRepresentationsGL.Iw w N) t y := by
  unfold hk
  rw [finsum_mem_eq_finite_toFinset_sum _ fin, finsum_mem_eq_finite_toFinset_sum _ fin, Finset.smul_sum]
  simp only [map_smul]
theorem eigenvalue_add_eq_mul_of_antitone (im : IwahoriOperatorsMultiply) {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ} (ρ : Rp (GLv (Fin N) w)) {y : ρ.Y}
    (y0 : y ≠ 0) (hy : ∀ k ∈ AutomorphicRepresentationsGL.Iw w N, ρ.π k y = y) (F : (Fin N → ℤ) → ℂ)
    (hF : ∀ b, Antitone b → hk ρ (AutomorphicRepresentationsGL.Iw w N) (SymplecticTransfer.tμ N w b) y = F b • y) :
    ∀ a b, Antitone a → Antitone b → F (a + b) = F a * F b := by
  intro a b ha hb
  obtain ⟨fin, mul⟩ := im E w N
  let ρA : GLv (Fin N) w →* AddMonoid.End ρ.Y :=
    { toFun := fun g => (ρ.π g).toAddMonoidHom
      map_one' := AddMonoidHom.ext fun x => by simp; rfl
      map_mul' := fun g h => AddMonoidHom.ext fun x => by simp [Module.End.mul_apply]; rfl }
  have := mul ρ.Y ρA y hy a b ha hb
  change hk ρ (AutomorphicRepresentationsGL.Iw w N) (SymplecticTransfer.tμ N w a) (hk ρ (AutomorphicRepresentationsGL.Iw w N) (SymplecticTransfer.tμ N w b) y) = hk ρ (AutomorphicRepresentationsGL.Iw w N) (SymplecticTransfer.tμ N w (a + b)) y at this
  rw [hF b hb, iwahoriHecke_smul ρ (fin _), hF a ha, hF (a + b) (ha.add hb), smul_smul] at this
  exact (smul_left_injective ℂ y0 this).symm.trans (mul_comm _ _)
end NonPolarizableAndCovers.HeckeMultiplicativity
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open UnitaryTraceFormula UnitaryTraceFormula.MatrixAlgebraLatticeDatum OrbitalEulerProduct UnitaryTraceFormula.UnitaryOrbitalIntegral UnitaryBaseChange.CocompactLatticeForms UnitaryTraceFormula.SplitPlaceFrame UnitaryTraceFormula.SmallMatrixCongruences
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.IwahoriLevelComparison
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (q : HermitianMatrixFrame (A0 E n))
theorem iwahori_le_Kw (w : Pl E) (N : ℕ) : AutomorphicRepresentationsGL.Iw w N ≤ Kw w N := (Subgroup.closure_le _).2 fun _ h => h.1
theorem lev_of {S T : Finset (Pl E)} {m : ℕ} {g} (gU : g ∈ U1 q) (gT : ∀ w ∈ T, pG q w g ∈ AutomorphicRepresentationsGL.Iw w (n + 1))
    (gS : ∀ u ∈ S, cP u ≠ u → u ∉ T → cP u ∉ T → pG q u g ∈ PrincipalCongruenceSubgroup₆ u (n + 1) m) : g ∈ IwahoriPrincipalLevel₂ q S T m :=
  ⟨⟨gU, Subgroup.mem_iInf.2 fun w => Subgroup.mem_iInf.2 fun hw => gT w hw⟩,
    Subgroup.mem_iInf.2 fun u => Subgroup.mem_iInf.2 fun hu => Subgroup.mem_iInf.2 fun h => gS u hu h.1 h.2.1 h.2.2⟩
theorem mem_levI_of_mem_US {S T : Finset (Pl E)} (TS : ∀ w ∈ T, w ∈ S ∧ cP w ≠ w) (m : ℕ) {g} (hg : g ∈ SphericalVectorFixers q S) : g ∈ IwahoriPrincipalLevel₂ q S T m := by
  rcases hg with h | h
  · exact lev_of q h.1 (fun w hw => by rw [h.2 w (Finset.mem_coe.2 (TS w hw).1)]; exact one_mem _)
      fun u hu _ _ _ => by rw [h.2 u (Finset.mem_coe.2 hu)]; exact one_mem _
  · exact lev_of q (sph_U1 q h) (fun w hw => by rw [sph_one q h (TS w hw).2]; exact one_mem _)
      fun u hu c _ _ => by rw [sph_one q h c]; exact one_mem _
theorem jG_mem_levI_of_mem_Iw {S T : Finset (Pl E)} (TS : ∀ w ∈ T, cP w ∉ T) (m : ℕ) {w} (wT : w ∈ T) (cw : cP w ≠ w) {k}
    (hk : k ∈ AutomorphicRepresentationsGL.Iw w (n + 1)) : jG q cw k ∈ IwahoriPrincipalLevel₂ q S T m := by
  refine lev_of q (jG_mem_U1 q cw (iwahori_le_Kw w _ hk)) (fun w' hw' => ?_) fun u hu c a b => ?_
  · by_cases e : w' = w
    · subst e; rw [(spl q cw).pj]; exact hk
    · rw [pG_jG_eq_one_of_ne q cw e fun h => TS w wT (h ▸ hw')]; exact one_mem _
  · rw [pG_jG_eq_one_of_ne q cw (fun h : u = w => a (by rw [h]; exact wT)) fun h : u = cP w => b (by rw [h, conjPlace_conjPlace_eq_self]; exact wT)]; exact one_mem _
end NonPolarizableAndCovers.IwahoriLevelComparison
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open UnitaryTraceFormula UnitaryTraceFormula.MatrixAlgebraLatticeDatum OrbitalEulerProduct UnitaryTraceFormula.UnitaryOrbitalIntegral UnitaryBaseChange.CocompactLatticeForms UnitaryTraceFormula.SplitPlaceFrame UnitaryTraceFormula.SmallMatrixCongruences
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.LocalHeckeEigenvector
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (q : HermitianMatrixFrame (A0 E n))
set_option maxHeartbeats 1000000 in
theorem exists_local_iwahori_eigenvector {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1)))} (hM : IsSmoothAdmissibleUnitarisable M) {Y} (hY : IsIrreducibleSubrepresentation M Y) {z} (zY : z ∈ Y) (z0 : z ≠ 0) {w : Pl E}
    (cw : cP w ≠ w) (hz : ∀ k ∈ AutomorphicRepresentationsGL.Iw w (n + 1), M.π (jG q cw k) z = z)
    (fin : ∀ g, (UnitaryTraceComparison.dc (AutomorphicRepresentationsGL.Iw w (n + 1)) g).Finite) (F : (Fin (n + 1) → ℤ) → ℂ)
    (hF : ∀ a, Antitone a → ∑ c ∈ (fin (SymplecticTransfer.tμ (n + 1) w a)).toFinset, M.π (jG q cw c.out) z = F a • z) :
    ∃ ρ, IsSplitLocalComponent q M Y w ρ ∧ ∃ u, u ≠ 0 ∧ u ∈ fx ρ (AutomorphicRepresentationsGL.Iw w (n + 1)) ∧
      ∀ a, Antitone a → hk ρ (AutomorphicRepresentationsGL.Iw w (n + 1)) (SymplecticTransfer.tμ (n + 1) w a) u = F a • u := by
  let X : Submodule ℂ M.Y := Submodule.span ℂ (Set.range fun a => M.π (jG q cw a) z)
  have XY : X ≤ Y := Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact hY.2.1 _ z zY)
  have zX : z ∈ X := Submodule.subset_span ⟨1, by simp⟩
  have inv : ∀ a, ∀ x ∈ X, M.π (jG q cw a) x ∈ X := fun a x hx => by
    induction hx using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨b, rfl⟩ := h
      exact Submodule.subset_span ⟨a * b, by simp only [map_mul, Module.End.mul_apply]⟩
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [map_add]; exact X.add_mem h1 h2
    | smul c _ _ h => rw [map_smul]; exact X.smul_mem c h
  let r : GLv (Fin (n + 1)) w → X →ₗ[ℂ] X := fun a => (M.π (jG q cw a)).restrict (inv a)
  let x₀ : X := ⟨z, zX⟩
  obtain ⟨ρ, ho, ad, t', t0, ht⟩ := exists_admissible_constituent_of_ne_zero (spl q cw) hY hM X.subtype (fun x => XY x.2) (x₀ := x₀) z0 ⊤ r
    (fun k _ x => rfl)
  have u0 : t' x₀ ≠ 0 := fun h0 => t0 (LinearMap.ext fun x => by
    obtain ⟨x, hx⟩ := x
    rw [LinearMap.zero_apply]
    induction hx using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨a, rfl⟩ := h
      have := ht a trivial x₀
      rw [h0, map_zero] at this
      exact this
    | zero => exact map_zero t'
    | add x y hx hy h1 h2 =>
      have : (⟨x + y, X.add_mem hx hy⟩ : X) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [this, map_add, h1, h2, add_zero]
    | smul c x hx h =>
      have : (⟨c • x, X.smul_mem c hx⟩ : X) = c • ⟨x, hx⟩ := rfl
      rw [this, map_smul, h, smul_zero])
  have fxd : ∀ k ∈ AutomorphicRepresentationsGL.Iw w (n + 1), ρ.π k (t' x₀) = t' x₀ := fun k hk => by
    rw [← ht k trivial]
    congr 1
    exact Subtype.ext (hz k hk)
  refine ⟨ρ, (localComponent_iff_occurs q cw).2 ho, t' x₀, u0, (Representation.mem_invariants _ _).2 fun k => fxd k.1 k.2, fun a ha => ?_⟩
  have e : ∑ c ∈ (fin (SymplecticTransfer.tμ (n + 1) w a)).toFinset, r c.out x₀ = F a • x₀ := Subtype.ext (by
    rw [Submodule.coe_sum]
    exact hF a ha)
  rw [hk, finsum_mem_eq_finite_toFinset_sum _ (fin _), ← map_smul, ← e, map_sum]
  exact Finset.sum_congr rfl fun c _ => (ht _ trivial x₀).symm
end NonPolarizableAndCovers.LocalHeckeEigenvector
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open UnitaryTraceFormula UnitaryTraceFormula.MatrixAlgebraLatticeDatum OrbitalEulerProduct UnitaryTraceFormula.UnitaryOrbitalIntegral UnitaryBaseChange.CocompactLatticeForms UnitaryTraceFormula.SplitPlaceFrame UnitaryTraceFormula.SmallMatrixCongruences NonPolarizableAndCovers.IwahoriOperatorSums NonPolarizableAndCovers.HeckeMultiplicativity NonPolarizableAndCovers.IwahoriLevelComparison NonPolarizableAndCovers.LocalHeckeEigenvector
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.LocalSatakeParameters
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (q : HermitianMatrixFrame (A0 E n))
set_option maxHeartbeats 1000000 in
theorem hecke_sum_eq_satake_eigenvalue_smul (os : LocalOrbitalIntegralBasics) (hl : HeckePreservesSpherical) (lr : LocalTraceProperties) {S : Finset (Pl E)} (Sc : ∀ w ∈ S, cP w ∈ S)
    {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1)))} {Y} (hY : IsIrreducibleSubrepresentation M Y) {z} (zY : z ∈ Y) (hz : ∀ g ∈ SphericalVectorFixers q S, M.π g z = z)
    {lam : Pl E → Multiset ℂ} (off : ∀ w ∉ S, cP w ≠ w → ∃ ρ, IsSplitLocalComponent q M Y w ρ ∧ ρ.Sph ∧ AutomorphicTensorProduct.sat ρ = lam w)
    (x : Ix (n + 1) S) : (lam x.1.1).card = n + 1 ∧ ∑ g ∈ HeckeCosetImages q S x, M.π g z = ev x.1.1 (n + 1) x.2 (lam x.1.1) • z := by
  obtain ⟨ρ, h1, h2, h3⟩ := off _ x.1.2.1 x.1.2.2
  obtain ⟨ad, -, -, -, -, -, -, h⟩ := lr os hl E (n + 1) x.1.1 n.succ_pos ρ h1.1
  obtain ⟨c, -, -, -, h, -⟩ := h h2
  have fin := (hl os E x.1.1 (n + 1) (tk x.1.1 (n + 1) x.2)).1
  have := eig (spl q x.1.2.2) hY ((localComponent_iff_occurs q _).1 h1) ad fin (fun u hu => h u hu x.2 (Nat.lt_succ_iff.1 x.2.2)) zY
    fun k hk => hz _ (jG_mem_US q Sc x.1.2.1 _ hk)
  refine ⟨h3 ▸ c, ?_⟩
  rw [← h3, ← this, HeckeCosetImages, dif_pos fin, Finset.sum_image fun a _ b _ e => Quotient.out_injective (by
    simpa only [(spl q x.1.2.2).pj] using congrArg (pG q x.1.1) e)]
  rfl
set_option maxHeartbeats 1000000 in
theorem exists_iwahori_eigenvalues (im : IwahoriOperatorsMultiply) (il : IwahoriRefinements) {S T : Finset (Pl E)} (TS : ∀ w ∈ T, cP w ≠ w ∧ cP w ∉ T) {m : ℕ}
    {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E (StandardMatrixAlgebra E (n + 1)))} (hM : IsSmoothAdmissibleUnitarisable M) {Y} (hY : IsIrreducibleSubrepresentation M Y) {z} (zY : z ∈ Y) (z0 : z ≠ 0)
    (hz : ∀ g ∈ IwahoriPrincipalLevel₂ q S T m, M.π g z = z) {s : Ix (n + 1) S ⊕ T × {a : Fin (n + 1) → ℤ // Antitone a} → ℂ}
    (hs : ∀ b, ∑ x ∈ AllHeckeOperators q S T b, M.π x z = s b • z) (w : Pl E) :
    ∃ α : Fin (n + 1) → ℂ, ∀ hw : w ∈ T, (∃ ρ, IsSplitLocalComponent q M Y w ρ ∧ HasIwahoriEigenvector ρ α) ∧
      ∀ b (hb : Antitone b), s (.inr (⟨w, hw⟩, ⟨b, hb⟩)) = refinementEigenvalue w α b := by
  by_cases hw : w ∈ T
  swap
  · exact ⟨0, fun h => absurd h hw⟩
  obtain ⟨cw, cT⟩ := TS w hw
  have fin := (im _ w (n + 1)).1
  have hz' : ∀ k ∈ AutomorphicRepresentationsGL.Iw w (n + 1), M.π (jG q cw k) z = z := fun k hk =>
    hz _ (jG_mem_levI_of_mem_Iw q (fun w h => (TS w h).2) m hw cw hk)
  let F : (Fin (n + 1) → ℤ) → ℂ := fun b => if hb : Antitone b then s (.inr (⟨w, hw⟩, ⟨b, hb⟩)) else 0
  have hF : ∀ a, Antitone a → ∑ c ∈ (fin (SymplecticTransfer.tμ (n + 1) w a)).toFinset, M.π (jG q cw c.out) z = F a • z := fun a ha => by
    rw [← sum_iwahoriReps_eq q cw (fin _) hz']
    simp only [F, dif_pos ha]
    exact hs (.inr (⟨w, hw⟩, ⟨a, ha⟩))
  obtain ⟨ρ, hρ, u, u0, uf, ue⟩ := exists_local_iwahori_eigenvector q hM hY zY z0 cw hz' fin F hF
  have uf' : ∀ k ∈ AutomorphicRepresentationsGL.Iw w (n + 1), ρ.π k u = u := fun k hk => (Representation.mem_invariants _ _).1 uf ⟨k, hk⟩
  obtain ⟨α, ev, hc⟩ := (il E w (n + 1) ρ n.succ_pos hρ.1).2.1 u uf u0 (fun k => F (fundamentalCoweight (n + 1) k))
    fun k _ => ue _ (antitone_fundamentalCoweight _ _)
  obtain ⟨αne, v, v0, vf, ve⟩ := ev
  have hf := eigenvalue_add_eq_mul_of_antitone im ρ u0 uf' F ue
  have hg := eigenvalue_add_eq_mul_of_antitone im ρ v0 (fun k hk => (Representation.mem_invariants _ _).1 vf ⟨k, hk⟩) (refinementEigenvalue w α) ve
  have g0 : refinementEigenvalue w α 0 = 1 := by simp [refinementEigenvalue]
  have key := char_eq n.succ_pos F (refinementEigenvalue w α) hf hg g0 hc
  refine ⟨α, fun hw' => ⟨⟨ρ, hρ, αne, v, v0, vf, ve⟩, fun b hb => ?_⟩⟩
  have := key b hb
  simp only [F, dif_pos hb] at this
  exact this
end NonPolarizableAndCovers.LocalSatakeParameters
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open UnitaryTraceFormula UnitaryTraceFormula.MatrixAlgebraLatticeDatum OrbitalEulerProduct UnitaryTraceFormula.UnitaryOrbitalIntegral UnitaryBaseChange.CocompactLatticeForms UnitaryTraceFormula.SplitPlaceFrame UnitaryTraceFormula.SmallMatrixCongruences NonPolarizableAndCovers.IwahoriLevelComparison NonPolarizableAndCovers.LocalSatakeParameters
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.EigenvectorExtension
set_option maxHeartbeats 1000000 in
theorem ext_of_iwahoriRefinements (h0 : LocalInputs₃) (hl : HeckePreservesSpherical) (lr : LocalTraceProperties) (im : IwahoriOperatorsMultiply) (il : IwahoriRefinements) : Ext := by
  intro E _ _ p _ ι n q S T qe un pl M y m s hM y0 hy hs
  have os : LocalOrbitalIntegralBasics := h0.2.2.1
  have Sc : ∀ w ∈ S, cP w ∈ S := pl.cl
  have TS : ∀ w ∈ T, w ∈ S ∧ cP w ≠ w := fun w hw => ⟨(pl.ov w (pl.iw w hw).1).2, (pl.ov w (pl.iw w hw).1).1⟩
  let D : Submodule ℂ M.Y :=
    { carrier := {z | (∀ g ∈ IwahoriPrincipalLevel₂ q S T m, M.π g z = z) ∧ ∀ b, ∑ x ∈ AllHeckeOperators q S T b, M.π x z = s b • z}
      add_mem' := fun {a b} ha hb => ⟨fun g hg => by rw [map_add, ha.1 g hg, hb.1 g hg], fun c => by
        simp only [map_add, Finset.sum_add_distrib, ha.2 c, hb.2 c, smul_add]⟩
      zero_mem' := ⟨fun g hg => map_zero _, fun c => by simp⟩
      smul_mem' := fun c a ha => ⟨fun g hg => by rw [map_smul, ha.1 g hg], fun b => by
        simp only [map_smul, ← Finset.smul_sum, ha.2 b, smul_comm c (s b)]⟩ }
  have yD := (UnitaryDescentAscent.ss Sf.locallyProfinite_finAdelicUnitary hM).span_fn (Y := ⊤) (D := D) (fun _ _ _ => trivial)
    (fun f a z hz => ⟨fun g hg => by rw [← a, hz.1 g hg], fun b => by
      rw [Finset.sum_congr rfl fun x _ => (a x z).symm, ← map_sum, hz.2 b, map_smul]⟩) ⟨Submodule.mem_top, hy, hs⟩
  obtain ⟨N, z, hz, z0⟩ : ∃ N : {N // IsIrreducibleSubrepresentation M N ∧ N ≤ ⊤}, ∃ z ∈ N.1 ⊓ D, z ≠ 0 := by
    by_contra h
    push Not at h
    have hle : (⨆ N : {N // IsIrreducibleSubrepresentation M N ∧ N ≤ ⊤}, N.1 ⊓ D) ≤ ⊥ := iSup_le fun N z hz => (Submodule.mem_bot ℂ).2 (h N z hz)
    exact y0 ((Submodule.mem_bot ℂ).1 (hle yD))
  obtain ⟨zY, zl, zs⟩ := hz
  have hY := N.2.1
  have zU : ∀ g ∈ SphericalVectorFixers q S, M.π g z = z := fun g hg => zl g (mem_levI_of_mem_US q TS m hg)
  have lamex : ∀ w, ∃ l, w ∉ S → cP w ≠ w → ∃ ρ, IsSplitLocalComponent q M N.1 w ρ ∧ ρ.Sph ∧ AutomorphicTensorProduct.sat ρ = l := fun w => by
    by_cases h : w ∉ S ∧ cP w ≠ w
    · obtain ⟨ρ, a, v, v0, b⟩ := exists_local_eigenvector q h.2 hM hY zY z0 (Kw w (n + 1)) (fun _ => 1) fun k hk => by
        rw [zU _ (jG_mem_US q Sc h.1 h.2 hk), one_smul]
      exact ⟨_, fun _ _ => ⟨ρ, a, ⟨v, v0, by simpa using b⟩, rfl⟩⟩
    · exact ⟨0, fun a b => (h ⟨a, b⟩).elim⟩
  choose lam off using lamex
  have alex := exists_iwahori_eigenvalues q im il (fun w hw => ⟨(TS w hw).2, (pl.iw w hw).2⟩) hM hY zY z0 zl zs
  choose α hα using alex
  refine ⟨N.1, lam, α, hY, ⟨z, zY, z0, fun g hg => zl g (mem_levI_of_mem_US q TS m (.inr hg))⟩, off, fun x => ?_,
    fun w hw => (hα w hw).1, fun x => (hα x.1.1 x.1.2).2 x.2.1 x.2.2⟩
  obtain ⟨c, e⟩ := hecke_sum_eq_satake_eigenvalue_smul q os hl lr Sc hY zY zU off x
  refine ⟨c, smul_left_injective ℂ z0 ?_⟩
  show s (.inl x) • z = ev x.1.1 (n + 1) x.2 (lam x.1.1) • z
  rw [← e, ← zs (.inl x)]
  rfl
end NonPolarizableAndCovers.EigenvectorExtension
end
end
section
namespace NonPolarizableAndCovers
theorem vec_holds : EigenvectorImplication := fun h0 hl lr im => FixedVectorExistence.levelFixedVector_of_iwahoriOperatorsMultiply h0 hl lr im
theorem ext_holds : ExtensionImplication := fun h0 hl lr im il => EigenvectorExtension.ext_of_iwahoriRefinements h0 hl lr im il
end NonPolarizableAndCovers
end
section
open scoped NumberField Matrix Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula UnitaryTraceFormula.SplitPlaceFrame UnitaryTraceFormula.UnitaryOrbitalIntegral
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.AbsoluteValueComparison
section two
variable {k : Fld} [NumberField k] [IsCMField k] {n : ℕ} {q q' : HermitianMatrixFrame (A0 k n)}
theorem pG_eq_of_e_eq (h : q.e = q'.e) : pG q = pG q' := by
  funext w
  exact MonoidHom.ext fun g => by rw [pG_eq_cp, pG_eq_cp, h]
theorem jG_congr (h : q.e = q'.e) {w : Pl k} (hw : cP w ≠ w) : jG q hw = jG q' hw := by
  refine MonoidHom.ext fun a => Subtype.ext (q.e.injective ?_)
  rw [frame_splitPlaceSection, h, frame_splitPlaceSection]
theorem U1_eq (h : q.e = q'.e) : U1 q = U1 q' := by
  ext u; rw [UnitaryOrbitalIntegral.mem_U1, UnitaryOrbitalIntegral.mem_U1, h]
theorem LevI_congr (h : q.e = q'.e) (S T : Finset (Pl k)) (m : ℕ) : IwahoriPrincipalLevel₂ q S T m = IwahoriPrincipalLevel₂ q' S T m := by
  unfold IwahoriPrincipalLevel₂; rw [U1_eq h, pG_eq_of_e_eq h]
theorem JJ_congr (h : q.e = q'.e) (S : Finset (Pl k)) : UnitaryTraceFormula.SmallMatrixCongruences.HeckeCosetImages q S = UnitaryTraceFormula.SmallMatrixCongruences.HeckeCosetImages q' S := by
  funext x; unfold UnitaryTraceFormula.SmallMatrixCongruences.HeckeCosetImages; simp only [jG_congr h]
theorem JIw_congr (h : q.e = q'.e) : JIw q = JIw q' := by
  funext w a; unfold JIw; simp only [jG_congr h]
theorem JAll_congr (h : q.e = q'.e) (S T : Finset (Pl k)) : AllHeckeOperators q S T = AllHeckeOperators q' S T := by
  funext b; rcases b with x | x
  · exact congrFun (JJ_congr h S) x
  · exact congrFun (congrFun (JIw_congr h) _) _
end two
section av
variable {p : ℕ} [Fact p.Prime]
def av (ι : Ql p ≃+* ℂ) : AbsoluteValue ℂ ℝ where
  toFun z := ‖ι.symm z‖
  map_mul' x y := by simp only [map_mul, norm_mul]
  nonneg' x := norm_nonneg _
  eq_zero' x := by simp
  add_le' x y := by rw [map_add]; exact norm_add_le _ _
variable (ι : Ql p ≃+* ℂ)
theorem transportedAbsValue_apply (z : ℂ) : av ι z = ‖ι.symm z‖ := rfl
theorem isNonarchimedean_av : IsNonarchimedean (av ι) := fun x y => by
  simp only [transportedAbsValue_apply, map_add]; exact IsUltrametricDist.norm_add_le_max _ _
theorem av_p_lt_one_and_pos : av ι (p : ℂ) < 1 ∧ 0 < av ι (p : ℂ) := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [transportedAbsValue_apply, map_natCast, ← PadicAlgCl.valuation_coe, PadicAlgCl.valuation_p]
  push_cast
  exact ⟨by rw [div_lt_one (by linarith)]; exact h1, by positivity⟩
end av
end NonPolarizableAndCovers.AbsoluteValueComparison
end
end
section
open scoped NumberField Matrix Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula UnitaryTraceFormula.SplitPlaceFrame UnitaryTraceFormula.UnitaryOrbitalIntegral
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.RatioClosenessIdentity
open NonPolarizableAndCovers.AbsoluteValueComparison
theorem ratio_close {K : Type} [NormedField K] {J : Type} [Fintype J] (X Y : J → K) (hY : ∀ i, Y i ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ X' Y' : J → K, (∀ i, ‖X' i - X i‖ ≤ δ) → (∀ i, ‖Y' i - Y i‖ ≤ δ) → ∀ i, ‖X' i / Y' i - X i / Y i‖ ≤ ε := by
  have hc : ContinuousAt (fun z : (J → K) × (J → K) => fun i => z.1 i / z.2 i) (X, Y) :=
    continuousAt_pi.2 fun i => (((continuous_apply i).comp continuous_fst).continuousAt).div
      (((continuous_apply i).comp continuous_snd).continuousAt) (hY i)
  obtain ⟨δ, δ0, hδ⟩ := Metric.continuousAt_iff.1 hc ε hε
  refine ⟨δ / 2, by positivity, fun X' Y' hX hY' i => ?_⟩
  have d : dist (X', Y') (X, Y) < δ := by
    have h1 : dist X' X ≤ δ / 2 := (dist_pi_le_iff (by positivity)).2 fun i => by rw [dist_eq_norm]; exact hX i
    have h2 : dist Y' Y ≤ δ / 2 := (dist_pi_le_iff (by positivity)).2 fun i => by rw [dist_eq_norm]; exact hY' i
    rw [Prod.dist_eq]
    exact max_lt (by linarith) (by linarith)
  have := (dist_le_pi_dist _ _ i).trans (hδ d).le
  rwa [dist_eq_norm] at this
theorem cpow_finset_sum_eq_prod {J : Type} (s : Finset J) {x : ℂ} (hx : x ≠ 0) (f : J → ℂ) : x ^ (∑ i ∈ s, f i) = ∏ i ∈ s, x ^ f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, Complex.cpow_add _ _ hx, ih]
section one
variable {k : Fld} [NumberField k] {N : ℕ}
abbrev Lo (N K : ℕ) : Finset (Fin N) := Finset.univ.filter fun j : Fin N => (j : ℕ) < K
theorem iwahoriEigenvalue_fundamentalCoweight (u : Pl k) (α : Fin N → ℂ) (K : ℕ) :
    refinementEigenvalue u α (fundamentalCoweight N K) = ∏ j ∈ Lo N K, ((SymplecticTransfer.qv u : ℂ) ^ AutomorphicRepresentationsGL.rhoB N j * α j) := by
  have q0 : (SymplecticTransfer.qv u : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ u).ne'
  unfold refinementEigenvalue
  rw [Finset.prod_mul_distrib, ← cpow_finset_sum_eq_prod _ q0, Finset.sum_filter, Finset.prod_filter]
  congr 1
  · congr 1; refine Finset.sum_congr rfl fun j _ => ?_; unfold fundamentalCoweight; split_ifs <;> simp
  · refine Finset.prod_congr rfl fun j _ => ?_; unfold fundamentalCoweight; split_ifs <;> simp
theorem lo_succ (j : Fin N) : Lo N (j + 1) = insert j (Lo N j) := by
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
theorem ratio {K : Type} [Field K] (f : Fin N → K) (hf : ∀ j, f j ≠ 0) (j : Fin N) :
    f j = (∏ i ∈ Lo N (j + 1), f i) / ∏ i ∈ Lo N j, f i := by
  rw [lo_succ, Finset.prod_insert (by simp), mul_div_cancel_right₀ _ (Finset.prod_ne_zero_iff.2 fun i _ => hf i)]
end one
section two
variable {k : Fld} [NumberField k] {N : ℕ} {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)
theorem chB_of_fundamentalCoweight {I : Type} [Fintype I] [DecidableEq I] (w : I → Pl k) (u : Pl k) (c : I → Ql p) (A : I → Fin N → ℤ) (K : ℕ)
    (d : I → GL (Fin N) ℂ) (hd : ∀ i j, (d i).val j j = if w i = u then ι (c i) ^ fundamentalCoweight N K j else 1) :
    chB A d = ι (∏ i ∈ Finset.univ.filter (fun i => w i = u), ∏ j ∈ Lo N K, c i ^ A i j.rev) := by
  unfold chB
  rw [map_prod, Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [map_prod, Finset.prod_filter]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hd, if_pos h]; unfold fundamentalCoweight; split_ifs <;> simp [map_zpow₀]
  · simp [hd, h]
theorem key_id {I : Type} [Fintype I] [DecidableEq I] (τ : I → (k →+* ℂ)) (hτ : Function.Injective τ) (w : I → Pl k)
    (c : I → Ql p) (u : Pl k) (hO : ∀ τ', OvT ι τ' u ↔ ∃ i, τ i = τ' ∧ w i = u)
    (hU : ∀ i, w i = u → uniformiserImage ι (τ i) u = c i) (A : (k →+* ℂ) → Fin N → ℤ) (α : Fin N → ℂ) (K : ℕ)
    (d : I → GL (Fin N) ℂ) (hd : ∀ i j, (d i).val j j = if w i = u then ι (c i) ^ fundamentalCoweight N K j else 1) :
    ι.symm (refinementEigenvalue u α (fundamentalCoweight N K) / chB (fun i => A (τ i)) d) = ∏ j ∈ Lo N K, normalisedRefinement ι A u α j := by
  rw [chB_of_fundamentalCoweight ι w u c _ K d hd, map_div₀, RingEquiv.symm_apply_apply, iwahoriEigenvalue_fundamentalCoweight, map_prod]
  unfold normalisedRefinement
  rw [Finset.prod_div_distrib]
  congr 1
  have im : Finset.univ.filter (fun τ' => OvT ι τ' u) = (Finset.univ.filter fun i => w i = u).image τ := by
    ext τ'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hO]
    exact ⟨fun ⟨i, h1, h2⟩ => ⟨i, h2, h1⟩, fun ⟨i, h1, h2⟩ => ⟨i, h2, h1⟩⟩
  simp only [im, Finset.prod_image fun x _ y _ h => hτ h]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i hi => ?_
  rw [hU i (Finset.mem_filter.1 hi).2]
theorem normFactor_ne {I : Type} (τ : I → (k →+* ℂ)) (w : I → Pl k) (c : I → Ql p) (u : Pl k)
    (hO : ∀ τ', OvT ι τ' u ↔ ∃ i, τ i = τ' ∧ w i = u) (hU : ∀ i, w i = u → uniformiserImage ι (τ i) u = c i) (hc : ∀ i, c i ≠ 0)
    (A : (k →+* ℂ) → Fin N → ℤ) (α : Fin N → ℂ) (j : Fin N) (hα : α j ≠ 0) : normalisedRefinement ι A u α j ≠ 0 := by
  have q0 : (SymplecticTransfer.qv u : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ u).ne'
  unfold normalisedRefinement
  refine div_ne_zero ((map_ne_zero ι.symm).2 (mul_ne_zero (fun h => q0 ((Complex.cpow_eq_zero_iff _ _).1 h).1) hα))
    (Finset.prod_ne_zero_iff.2 fun τ' h => zpow_ne_zero _ ?_)
  obtain ⟨i, rfl, hi⟩ := (hO τ').1 (Finset.mem_filter.1 h).2
  rw [hU i hi]; exact hc i
end two
end NonPolarizableAndCovers.RatioClosenessIdentity
end
end
section
open scoped NumberField Matrix Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula UnitaryTraceFormula.SplitPlaceFrame UnitaryTraceFormula.UnitaryOrbitalIntegral
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.IwahoriDominantDiagonal
open NonPolarizableAndCovers.AbsoluteValueComparison
section loc
variable {k : Fld} [NumberField k] {w : Pl k} {N : ℕ}
theorem diag_one {g : GLv (Fin N) w} (hg : g ∈ AutomorphicRepresentationsGL.Iw w N) (j : Fin N) : ‖g.val j j‖ = 1 := by
  have hi : g⁻¹ ∈ AutomorphicRepresentationsGL.Iw w N := inv_mem hg
  obtain ⟨g1, g2⟩ := SimpleTraceFormula.Iw.mem_I.1 hg
  obtain ⟨h1, h2⟩ := SimpleTraceFormula.Iw.mem_I.1 hi
  have gI := (SymplecticTransfer.mem_integralGLSubgroup.1 g1).1
  have hI := (SymplecticTransfer.mem_integralGLSubgroup.1 h1).1
  have e : ∑ c, (g⁻¹).val j c * g.val c j = 1 := by
    have := congrArg (fun x : GLv (Fin N) w => x.val j j) (inv_mul_cancel g)
    simp only [Units.val_mul, Matrix.mul_apply, Units.val_one, Matrix.one_apply_eq] at this
    exact this
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at e
  have r : ‖∑ c ∈ Finset.univ.erase j, (g⁻¹).val j c * g.val c j‖ ≤ (SymplecticTransfer.qv w)⁻¹ := by
    refine SymplecticTransfer.norm_sum_le_of_le_local _ _ (SymplecticTransfer.inv_residueCard_pos₂ w).le fun c hc => (SymplecticTransfer.norm_lt_one_iff _).1 ?_
    rw [norm_mul]
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hc) with l | l
    · exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (h2 j c l) (gI c j)
    · exact mul_lt_one_of_nonneg_of_lt_one_right (hI j c) (norm_nonneg _) (g2 c j l)
  refine le_antisymm (gI j j) (not_lt.1 fun lt => ?_)
  have a : ‖(g⁻¹).val j j * g.val j j‖ ≤ (SymplecticTransfer.qv w)⁻¹ := (SymplecticTransfer.norm_lt_one_iff _).1 (by
    rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right (hI j j) (norm_nonneg _) lt)
  have := IsUltrametricDist.norm_add_le_max ((g⁻¹).val j j * g.val j j) (∑ c ∈ Finset.univ.erase j, (g⁻¹).val j c * g.val c j)
  rw [e, norm_one] at this
  exact absurd (this.trans (max_le a r)) (not_le.2 (SymplecticTransfer.inv_residueCard_lt_one₂ w))
theorem mem_Iw_of_mem_Km (hO : LocalOrbitalIntegralBasics) {m : ℕ} (hm : 1 ≤ m) {g : GLv (Fin N) w} (hg : g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m) : g ∈ AutomorphicRepresentationsGL.Iw w N := by
  obtain ⟨-, -, c, -⟩ := UnitaryTraceFormula.IndicatorTracePositivity.principalCongruenceSubgroup_mem_iff_and_conj_mem (w := w) hO N m
  obtain ⟨-, -, c1, -⟩ := UnitaryTraceFormula.IndicatorTracePositivity.principalCongruenceSubgroup_mem_iff_and_conj_mem (w := w) hO N 1
  refine UnitaryTraceFormula.IndicatorTracePositivity.Km_one_le_iwahori hO ((c1 g).2 ⟨((c g).1 hg).1, fun i j => (((c g).1 hg).2 i j).trans ?_⟩)
  rw [pow_one]; exact pow_le_of_le_one (SymplecticTransfer.inv_residueCard_pos₂ w).le (SymplecticTransfer.inv_residueCard_lt_one₂ w).le (by omega)
end loc
section map
variable {k : Fld} [NumberField k] {w : Pl k} {N : ℕ} {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (e : Fv k w →+* Ql p)
abbrev mp : GLv (Fin N) w →* GL (Fin N) ℂ := Matrix.GeneralLinearGroup.map (ι.toRingHom.comp e)
theorem mp_val (g : GLv (Fin N) w) (a b) : (mp ι e g).val a b = ι (e (g.val a b)) := rfl
theorem av_mp_entry_eq_norm (g : GLv (Fin N) w) (a b) : av ι ((mp ι e g).val a b) = ‖e (g.val a b)‖ := by
  rw [mp_val, transportedAbsValue_apply, RingEquiv.symm_apply_apply]
variable {e}
theorem eq_one (h1 : ∀ x, ‖e x‖ ≤ 1 ↔ ‖x‖ ≤ 1) (h2 : ∀ x, ‖e x‖ < 1 ↔ ‖x‖ < 1) {x} (hx : ‖x‖ = 1) : ‖e x‖ = 1 :=
  le_antisymm ((h1 x).2 hx.le) (not_lt.1 fun l => ((h2 x).1 l).ne hx)
theorem iwR_mp_of_mem_iwahori (h1 : ∀ x, ‖e x‖ ≤ 1 ↔ ‖x‖ ≤ 1) (h2 : ∀ x, ‖e x‖ < 1 ↔ ‖x‖ < 1) {ρ : ℝ} (h3 : ∀ x, ‖x‖ < 1 → ‖e x‖ ≤ ρ)
    {g : GLv (Fin N) w} (hg : g ∈ AutomorphicRepresentationsGL.Iw w N) : IwR (av ι) ρ (mp ι e g) := by
  obtain ⟨g1, g2⟩ := SimpleTraceFormula.Iw.mem_I.1 hg
  obtain ⟨i1, i2⟩ := SymplecticTransfer.mem_integralGL_iff_norm_det.1 g1
  refine ⟨fun a b => ?_, ?_, fun a b h => ?_⟩
  · rw [av_mp_entry_eq_norm]; exact (h1 _).2 (i1 a b)
  · have : (mp ι e g).val.det = ι (e g.val.det) := by
      rw [show (mp ι e g).val = (ι.toRingHom.comp e).mapMatrix g.val from rfl, ← RingHom.map_det]; rfl
    rw [this, transportedAbsValue_apply, RingEquiv.symm_apply_apply]; exact eq_one h1 h2 i2
  · rw [av_mp_entry_eq_norm]; exact h3 _ (g2 a b h)
theorem diag_mp {ρ : ℝ} (h3 : ∀ x, ‖x‖ < 1 → ‖e x‖ ≤ ρ) {Q : ℕ} (h4 : ∀ x : Fv k w, ‖x‖ = 1 → ‖x ^ Q - 1‖ < 1)
    {g : GLv (Fin N) w} (hg : g ∈ AutomorphicRepresentationsGL.Iw w N) (j : Fin N) : av ι ((mp ι e g).val j j ^ Q - 1) ≤ ρ := by
  have : (mp ι e g).val j j ^ Q - 1 = ι (e (g.val j j ^ Q - 1)) := by rw [mp_val]; simp [map_sub, map_pow]
  rw [this, transportedAbsValue_apply, RingEquiv.symm_apply_apply]
  exact h3 _ (h4 _ (diag_one hg j))
theorem mp_tmu_eq_diagonal (a : Fin N → ℤ) : (mp ι e (SymplecticTransfer.tμ N w a)).val = Matrix.diagonal fun j => ι (e (SymplecticTransfer.unif w).val) ^ a j := by
  ext a' b'
  rw [mp_val]
  show ι (e ((Matrix.diagonal fun i => ((SymplecticTransfer.unif w) ^ a i).val) a' b')) = _
  by_cases h : a' = b'
  · subst h; simp [Matrix.diagonal_apply_eq, Units.val_zpow_eq_zpow_val, map_zpow₀]
  · simp [Matrix.diagonal_apply_ne _ h]
theorem av_uniformizer_eq_norm : av ι (ι (e (SymplecticTransfer.unif w).val)) = ‖e (SymplecticTransfer.unif w).val‖ := by rw [transportedAbsValue_apply, RingEquiv.symm_apply_apply]
theorem isDiag_mp_tmu_and_av_diag_le (h2 : ∀ x, ‖e x‖ < 1 ↔ ‖x‖ < 1) (a : Fin N → ℤ) (ha : Antitone a) :
    (mp ι e (SymplecticTransfer.tμ N w a)).val.IsDiag ∧ ∀ j j', j < j' →
      av ι ((mp ι e (SymplecticTransfer.tμ N w a)).val j j) ≤ av ι ((mp ι e (SymplecticTransfer.tμ N w a)).val j' j') := by
  have r0 : 0 < ‖e (SymplecticTransfer.unif w).val‖ := norm_pos_iff.2 (map_ne_zero e |>.2 (SymplecticTransfer.unif w).ne_zero)
  have r1 : ‖e (SymplecticTransfer.unif w).val‖ < 1 := (h2 _).2 (by rw [SymplecticTransfer.norm_unif]; exact SymplecticTransfer.inv_residueCard_lt_one₂ w)
  rw [mp_tmu_eq_diagonal]
  refine ⟨Matrix.isDiag_diagonal _, fun j j' h => ?_⟩
  simp only [Matrix.diagonal_apply_eq, map_zpow₀, av_uniformizer_eq_norm]
  exact zpow_le_zpow_right_of_le_one₀ r0 r1.le (ha h.le)
end map
end NonPolarizableAndCovers.IwahoriDominantDiagonal
end
end
section
open scoped NumberField Matrix Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula UnitaryTraceFormula.SplitPlaceFrame UnitaryTraceFormula.UnitaryOrbitalIntegral
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.IwahoriLevelEmbedding
open NonPolarizableAndCovers.AbsoluteValueComparison NonPolarizableAndCovers.IwahoriDominantDiagonal
variable {k : Fld} [NumberField k] [IsCMField k] {n : ℕ} {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (q : HermitianMatrixFrame (A0 k n))
  {w : AutomorphicRepresentationsGL.CP k → Pl k} (e : ∀ i, Fv k (w i) →+* Ql p)
def bt : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1)) →* AutomorphicRepresentationsGL.CP k → GL (Fin (n + 1)) ℂ := MonoidHom.pi fun i => (mp ι (e i)).comp (pG q (w i))
theorem localComponentTuple_apply (g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1))) (i) : bt ι q e g i = mp ι (e i) (pG q (w i) g) := rfl
def dd (S T : Finset (Pl k)) : Ix (n + 1) S ⊕ T × {a : Fin (n + 1) → ℤ // Antitone a} → AutomorphicRepresentationsGL.CP k → GL (Fin (n + 1)) ℂ
  | .inl _ => 1
  | .inr x => fun i => if h : cP x.1.1 ≠ x.1.1 then mp ι (e i) (pG q (w i) (jG q h (SymplecticTransfer.tμ (n + 1) x.1.1 x.2.1))) else 1
variable {q}
theorem ne_conjugatePlace_of_mem {T : Finset (Pl k)} (hT : ∀ i, cP (w i) ∉ T) {u : Pl k} (uT : u ∈ T) (i) : w i ≠ cP u := fun h =>
  hT i (by rw [h, conjPlace_conjPlace_eq_self]; exact uT)
theorem mp_pG_jG_tmu_eq_ite {T : Finset (Pl k)} (hT : ∀ i, cP (w i) ∉ T) {u : Pl k} (uT : u ∈ T) (hu : cP u ≠ u) (a : Fin (n + 1) → ℤ) (i) :
    mp ι (e i) (pG q (w i) (jG q hu (SymplecticTransfer.tμ (n + 1) u a))) = if w i = u then mp ι (e i) (SymplecticTransfer.tμ (n + 1) (w i) a) else 1 := by
  by_cases h : w i = u
  · rw [if_pos h]; subst h; rw [(spl q hu).pj]
  · rw [if_neg h, UnitaryTraceFormula.SmallMatrixCongruences.pG_jG_eq_one_of_ne q hu h (ne_conjugatePlace_of_mem hT uT i), map_one]
theorem pG_jG_mem_Iw {T : Finset (Pl k)} (hT : ∀ i, cP (w i) ∉ T) {u : Pl k} (uT : u ∈ T) (hu : cP u ≠ u) {g} (hg : g ∈ AutomorphicRepresentationsGL.Iw u (n + 1))
    (i) : pG q (w i) (jG q hu g) ∈ AutomorphicRepresentationsGL.Iw (w i) (n + 1) := by
  by_cases h : w i = u
  · subst h; rw [(spl q hu).pj]; exact hg
  · rw [UnitaryTraceFormula.SmallMatrixCongruences.pG_jG_eq_one_of_ne q hu h (ne_conjugatePlace_of_mem hT uT i)]; exact one_mem _
theorem pG_mem_iwahori_of_mem_levI (hO : LocalOrbitalIntegralBasics) {S T : Finset (Pl k)} (hT : ∀ i, cP (w i) ∉ T) (hS : ∀ i, w i ∈ S) (hsp : ∀ i, cP (w i) ≠ w i)
    {m : ℕ} (hm : 1 ≤ m) {g} (hg : g ∈ IwahoriPrincipalLevel₂ q S T m) (i) : pG q (w i) g ∈ AutomorphicRepresentationsGL.Iw (w i) (n + 1) := by
  unfold IwahoriPrincipalLevel₂ at hg
  simp only [Subgroup.mem_inf, Subgroup.mem_iInf, Subgroup.mem_comap] at hg
  obtain ⟨⟨-, hT'⟩, hK⟩ := hg
  by_cases c : w i ∈ T
  · exact hT' _ c
  · exact mem_Iw_of_mem_Km hO hm (hK (w i) (hS i) ⟨hsp i, c, hT i⟩)
theorem jIw_mem {u : Pl k} {a : Fin (n + 1) → ℤ} {x} (hx : x ∈ JIw q u a) :
    ∃ hu : cP u ≠ u, ∃ g ∈ AutomorphicRepresentationsGL.Iw u (n + 1), x = jG q hu (g * SymplecticTransfer.tμ (n + 1) u a) := by
  unfold JIw at hx
  split_ifs at hx with h
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨g, hg, hcg⟩ := h.2.mem_toFinset.1 hc
    obtain ⟨⟨g', hg', e'⟩, -⟩ := Classical.epsilon_spec (p := fun x => (∃ y ∈ AutomorphicRepresentationsGL.Iw u (n + 1), x = y * SymplecticTransfer.tμ (n + 1) u a) ∧
      (x : _ ⧸ AutomorphicRepresentationsGL.Iw u (n + 1)) = c) ⟨g * SymplecticTransfer.tμ (n + 1) u a, ⟨g, hg, rfl⟩, hcg.symm⟩
    exact ⟨h.1, g', hg', by rw [e']⟩
  · simp at hx
end NonPolarizableAndCovers.IwahoriLevelEmbedding
end
end
section
open scoped NumberField Matrix Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula UnitaryTraceFormula.SplitPlaceFrame UnitaryTraceFormula.UnitaryOrbitalIntegral
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.DominantCoweightGap
open NonPolarizableAndCovers.AbsoluteValueComparison NonPolarizableAndCovers.IwahoriDominantDiagonal NonPolarizableAndCovers.IwahoriLevelEmbedding
variable {k : Fld} [NumberField k] [IsCMField k] {n : ℕ} {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {q : HermitianMatrixFrame (A0 k n)}
  {w : AutomorphicRepresentationsGL.CP k → Pl k} {e : ∀ i, Fv k (w i) →+* Ql p}
theorem iwQ_of_forall_mem_iwahori (h1 : ∀ i x, ‖e i x‖ ≤ 1 ↔ ‖x‖ ≤ 1) (h2 : ∀ i x, ‖e i x‖ < 1 ↔ ‖x‖ < 1) (π : ℂ)
    (h3 : ∀ i x, ‖x‖ < 1 → ‖e i x‖ ≤ av ι π) (Q : ℕ) (i₀ : AutomorphicRepresentationsGL.CP k) (h4 : ∀ x : Fv k (w i₀), ‖x‖ = 1 → ‖x ^ Q - 1‖ < 1)
    (g : ∀ i, GLv (Fin (n + 1)) (w i)) (hg : ∀ i, g i ∈ AutomorphicRepresentationsGL.Iw (w i) (n + 1)) :
    IwQ (av ι) π Q i₀ (fun i => mp ι (e i) (g i)) :=
  ⟨fun i => iwR_mp_of_mem_iwahori ι (h1 i) (h2 i) (h3 i) (hg i), fun j => diag_mp ι (h3 i₀) h4 (hg i₀) j⟩
theorem iwQ_bt_of_mem_levI (hO : LocalOrbitalIntegralBasics) {S T : Finset (Pl k)} (hT : ∀ i, cP (w i) ∉ T) (hS : ∀ i, w i ∈ S) (hsp : ∀ i, cP (w i) ≠ w i)
    {m : ℕ} (hm : 1 ≤ m) (h1 : ∀ i x, ‖e i x‖ ≤ 1 ↔ ‖x‖ ≤ 1) (h2 : ∀ i x, ‖e i x‖ < 1 ↔ ‖x‖ < 1) (π : ℂ)
    (h3 : ∀ i x, ‖x‖ < 1 → ‖e i x‖ ≤ av ι π) (Q : ℕ) (i₀ : AutomorphicRepresentationsGL.CP k) (h4 : ∀ x : Fv k (w i₀), ‖x‖ = 1 → ‖x ^ Q - 1‖ < 1) :
    ∀ g ∈ IwahoriPrincipalLevel₂ q S T m, IwQ (av ι) π Q i₀ (bt ι q e g) := fun g hg =>
  iwQ_of_forall_mem_iwahori ι h1 h2 π h3 Q i₀ h4 (fun i => pG q (w i) g) (pG_mem_iwahori_of_mem_levI hO hT hS hsp hm hg)
theorem dom_one : Dom (av ι) (1 : AutomorphicRepresentationsGL.CP k → GL (Fin (n + 1)) ℂ) := fun i => by
  simp only [Pi.one_apply, Units.val_one]; exact ⟨Matrix.isDiag_one, fun _ _ _ => by simp [Matrix.one_apply_eq]⟩
theorem dom_dd_and_bt_factorization {S T : Finset (Pl k)} (hPl : IwahoriPlaceSets p S T) (hT : ∀ i, cP (w i) ∉ T) (hS : ∀ i, w i ∈ S)
    (h1 : ∀ i x, ‖e i x‖ ≤ 1 ↔ ‖x‖ ≤ 1) (h2 : ∀ i x, ‖e i x‖ < 1 ↔ ‖x‖ < 1) (π : ℂ)
    (h3 : ∀ i x, ‖x‖ < 1 → ‖e i x‖ ≤ av ι π) (Q : ℕ) (i₀ : AutomorphicRepresentationsGL.CP k) (h4 : ∀ x : Fv k (w i₀), ‖x‖ = 1 → ‖x ^ Q - 1‖ < 1) :
    ∀ b, Dom (av ι) (dd ι q e S T b) ∧ ∀ x ∈ AllHeckeOperators q S T b, ∃ kk, IwQ (av ι) π Q i₀ kk ∧ bt ι q e x = kk * dd ι q e S T b := by
  rintro (x | ⟨⟨u, uT⟩, ⟨a, ha⟩⟩)
  · refine ⟨dom_one ι, fun x' hx' => ⟨1, ?_, ?_⟩⟩
    · have := iwQ_of_forall_mem_iwahori (n := n) ι h1 h2 π h3 Q i₀ h4 (fun i => 1) (fun i => one_mem _)
      convert this using 1; funext i; simp
    · funext i
      rw [localComponentTuple_apply, UnitaryTraceFormula.SmallMatrixCongruences.pG_eq_one_of_mem_JJ q hPl.cl x x' hx' (w i) (hS i)]
      simp [dd]
  · have hu : cP u ≠ u := (hPl.ov u (hPl.iw u uT).1).1
    have ed : dd ι q e S T (.inr ⟨⟨u, uT⟩, ⟨a, ha⟩⟩) = fun i => if w i = u then mp ι (e i) (SymplecticTransfer.tμ (n + 1) (w i) a) else 1 :=
      funext fun i => by simp only [dd, dif_pos hu]; exact mp_pG_jG_tmu_eq_ite ι e hT uT hu a i
    refine ⟨fun i => ?_, fun x' hx' => ?_⟩
    · rw [ed]; dsimp only
      split_ifs
      · exact isDiag_mp_tmu_and_av_diag_le ι (h2 i) a ha
      · exact dom_one (n := n) ι i
    · obtain ⟨hu', g, hg, rfl⟩ := jIw_mem hx'
      refine ⟨fun i => mp ι (e i) (pG q (w i) (jG q hu' g)), iwQ_of_forall_mem_iwahori ι h1 h2 π h3 Q i₀ h4 _ (pG_jG_mem_Iw hT uT hu' hg), ?_⟩
      funext i
      simp only [localComponentTuple_apply, map_mul, Pi.mul_apply, dd, dif_pos hu]
theorem antitone_natCast_sub_fin : Antitone fun j : Fin (n + 1) => (n : ℤ) - j := fun a b h => by
  have : (a : ℕ) ≤ b := h
  simp only; omega
theorem av_diag_le_uniformizer_mul {S T : Finset (Pl k)} (hT : ∀ i, cP (w i) ∉ T) (h2 : ∀ i x, ‖e i x‖ < 1 ↔ ‖x‖ < 1) (π : ℂ)
    (hπ : ∀ i, ‖e i (SymplecticTransfer.unif (w i)).val‖ ≤ av ι π) (i₀ : AutomorphicRepresentationsGL.CP k) {w₀ : Pl k} (hw0 : w i₀ = w₀) (w0T : w₀ ∈ T)
    (hu : cP w₀ ≠ w₀) :
    ∀ c c', c < c' → av ι ((dd ι q e S T (.inr ⟨⟨w₀, w0T⟩, ⟨_, antitone_natCast_sub_fin⟩⟩) i₀).val c c) ≤
      av ι π * av ι ((dd ι q e S T (.inr ⟨⟨w₀, w0T⟩, ⟨_, antitone_natCast_sub_fin⟩⟩) i₀).val c' c') := by
  intro c c' h
  have ed : dd ι q e S T (.inr ⟨⟨w₀, w0T⟩, ⟨_, antitone_natCast_sub_fin⟩⟩) i₀ = mp ι (e i₀) (SymplecticTransfer.tμ (n + 1) (w i₀) fun j : Fin (n + 1) => (n : ℤ) - j) := by
    simp only [dd, dif_pos hu]; rw [mp_pG_jG_tmu_eq_ite ι e hT w0T hu _ i₀, if_pos hw0]
  have r0 : 0 < ‖e i₀ (SymplecticTransfer.unif (w i₀)).val‖ := norm_pos_iff.2 (map_ne_zero (e i₀) |>.2 (SymplecticTransfer.unif (w i₀)).ne_zero)
  have r1 : ‖e i₀ (SymplecticTransfer.unif (w i₀)).val‖ < 1 := (h2 i₀ _).2 (by rw [SymplecticTransfer.norm_unif]; exact SymplecticTransfer.inv_residueCard_lt_one₂ _)
  rw [ed, mp_tmu_eq_diagonal]
  simp only [Matrix.diagonal_apply_eq, map_zpow₀, av_uniformizer_eq_norm]
  have hc : (c : ℕ) < c' := h
  calc ‖e i₀ (SymplecticTransfer.unif (w i₀)).val‖ ^ ((n : ℤ) - c) ≤ ‖e i₀ (SymplecticTransfer.unif (w i₀)).val‖ ^ ((n : ℤ) - c' + 1) :=
        zpow_le_zpow_right_of_le_one₀ r0 r1.le (by omega)
    _ = ‖e i₀ (SymplecticTransfer.unif (w i₀)).val‖ * ‖e i₀ (SymplecticTransfer.unif (w i₀)).val‖ ^ ((n : ℤ) - c') := by
        rw [zpow_add_one₀ r0.ne', mul_comm]
    _ ≤ av ι π * ‖e i₀ (SymplecticTransfer.unif (w i₀)).val‖ ^ ((n : ℤ) - c') :=
        mul_le_mul_of_nonneg_right (hπ i₀) (zpow_nonneg (norm_nonneg _) _)
end NonPolarizableAndCovers.DominantCoweightGap
end
end
section
open scoped NumberField Matrix Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula UnitaryTraceFormula.SplitPlaceFrame UnitaryTraceFormula.UnitaryOrbitalIntegral
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.NormalisationFactorContinuity
open NonPolarizableAndCovers.AbsoluteValueComparison NonPolarizableAndCovers.IwahoriDominantDiagonal NonPolarizableAndCovers.RatioClosenessIdentity NonPolarizableAndCovers.IwahoriLevelEmbedding
theorem mem_Ol_of_norm_le_one {p : ℕ} [Fact p.Prime] {x : Ql p} (h : ‖x‖ ≤ 1) : x ∈ Ol p := by
  rw [Valuation.mem_valuationSubring_iff]; rw [← PadicAlgCl.valuation_coe] at h; exact_mod_cast h
theorem tau_ne {k : Fld} [NumberField k] [IsCMField k] (τ : AutomorphicRepresentationsGL.CP k → (k →+* ℂ))
    (hτc : ∀ i, τ i = AutomorphicRepresentationsGL.coE i ∨ τ i = ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)) (hτ : Function.Injective τ) {i i₀ : AutomorphicRepresentationsGL.CP k}
    (h : i ≠ i₀) : τ i ≠ τ i₀ ∧ τ i ≠ ComplexEmbedding.conjugate (τ i₀) := by
  have mk : ∀ j, InfinitePlace.mk (τ j) = j.1 := fun j => by
    rcases hτc j with e | e <;> rw [e] <;> simp only [InfinitePlace.mk_conjugate_eq, AutomorphicRepresentationsGL.coE, InfinitePlace.mk_embedding]
  refine ⟨fun e => h (hτ e), fun e => h (Subtype.ext ?_)⟩
  rw [← mk i, ← mk i₀, e, InfinitePlace.mk_conjugate_eq]
theorem fundamentalCoweight_antitone (N K : ℕ) : Antitone (fundamentalCoweight N K) := fun a b h => by
  have : (a : ℕ) ≤ b := h
  unfold fundamentalCoweight; split_ifs <;> omega
section lev
variable {k : Fld} [NumberField k] [IsCMField k] {n : ℕ} {q : HermitianMatrixFrame (A0 k n)} {p : ℕ} [Fact p.Prime]
theorem mem_levI_of_mem_US₂ {S T : Finset (Pl k)} (hPl : IwahoriPlaceSets p S T) (m : ℕ) {g} (hg : g ∈ UnitaryTraceFormula.SmallMatrixCongruences.SphericalVectorFixers q (S : Set (Pl k))) :
    g ∈ IwahoriPrincipalLevel₂ q S T m := by
  unfold IwahoriPrincipalLevel₂
  simp only [Subgroup.mem_inf, Subgroup.mem_iInf, Subgroup.mem_comap]
  rcases hg with ⟨hu1, hS⟩ | hsph
  · refine ⟨⟨hu1, fun u hu => ?_⟩, fun u hu _ => ?_⟩
    · rw [hS u (hPl.ov u (hPl.iw u hu).1).2]; exact one_mem _
    · rw [hS u hu]; exact one_mem _
  · refine ⟨⟨UnitaryTraceFormula.SmallMatrixCongruences.sph_U1 q hsph, fun u hu => ?_⟩, fun u hu h => ?_⟩
    · rw [UnitaryTraceFormula.SmallMatrixCongruences.sph_one q hsph (hPl.ov u (hPl.iw u hu).1).1]; exact one_mem _
    · rw [UnitaryTraceFormula.SmallMatrixCongruences.sph_one q hsph h.1]; exact one_mem _
end lev
section form
variable {G : Type} [Group G] [TopologicalSpace G] {κ : Type} {M : Rp G} {i : M.Y →ₗ[ℂ] (G → κ → ℂ)}
theorem tt_of (af : ∀ x y g, i (M.π x y) g = i y (g * x)) (J : Finset G) (y : M.Y) (c : ℂ) (h : ∑ x ∈ J, M.π x y = c • y) :
    TT J (i y) = c • i y := by
  funext g
  have := congrFun (congrArg i h) g
  rw [map_sum, Finset.sum_apply, map_smul] at this
  simp only [TT, ← this, af]
theorem of_tt (inj : Function.Injective i) (af : ∀ x y g, i (M.π x y) g = i y (g * x)) (J : Finset G) (y : M.Y) (c : ℂ)
    (h : TT J (i y) = c • i y) : ∑ x ∈ J, M.π x y = c • y := inj (by
  rw [map_sum, map_smul, ← h]; funext g; simp only [TT, Finset.sum_apply, af])
end form
theorem norm_sub_le_of_partial_products_close {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] {N : ℕ} (f : J → Fin N → Ql p) (hf : ∀ u j, f u j ≠ 0) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ f' : J → Fin N → Ql p, (∀ u j, f' u j ≠ 0) →
      (∀ u (K : ℕ), K ≤ N → ‖∏ j ∈ Lo N K, f' u j - ∏ j ∈ Lo N K, f u j‖ ≤ δ) → ∀ u j, ‖f' u j - f u j‖ ≤ ε := by
  obtain ⟨δ, δ0, hδ⟩ := ratio_close (fun z : J × Fin N => ∏ j ∈ Lo N (z.2 + 1), f z.1 j) (fun z => ∏ j ∈ Lo N z.2, f z.1 j)
    (fun z => Finset.prod_ne_zero_iff.2 fun j _ => hf _ _) hε
  refine ⟨δ, δ0, fun f' hf' h u j => ?_⟩
  have := hδ (fun z => ∏ j ∈ Lo N (z.2 + 1), f' z.1 j) (fun z => ∏ j ∈ Lo N z.2, f' z.1 j)
    (fun z => h _ _ (by have := z.2.2; omega)) (fun z => h _ _ z.2.2.le) (u, j)
  rwa [← ratio _ (hf' u) j, ← ratio _ (hf u) j] at this
end NonPolarizableAndCovers.NormalisationFactorContinuity
end
end
section
open scoped NumberField Matrix Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula UnitaryTraceFormula.SplitPlaceFrame UnitaryTraceFormula.UnitaryOrbitalIntegral
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.FundamentalCoweightDiagonal
open NonPolarizableAndCovers.AbsoluteValueComparison NonPolarizableAndCovers.IwahoriDominantDiagonal NonPolarizableAndCovers.IwahoriLevelEmbedding NonPolarizableAndCovers.NormalisationFactorContinuity
variable {k : Fld} [NumberField k] [IsCMField k] {n : ℕ} {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {q : HermitianMatrixFrame (A0 k n)}
  {w : AutomorphicRepresentationsGL.CP k → Pl k} (e : ∀ i, Fv k (w i) →+* Ql p)
theorem dd_fundamentalCoweight_diag {S T : Finset (Pl k)} (hT : ∀ i, cP (w i) ∉ T) {u : Pl k} (uT : u ∈ T) (hu : cP u ≠ u) (K : ℕ) (i j) :
    (dd ι q e S T (.inr ⟨⟨u, uT⟩, ⟨fundamentalCoweight (n + 1) K, fundamentalCoweight_antitone _ _⟩⟩) i).val j j =
      if w i = u then ι (e i (SymplecticTransfer.unif (w i)).val) ^ fundamentalCoweight (n + 1) K j else 1 := by
  simp only [dd, dif_pos hu]
  rw [mp_pG_jG_tmu_eq_ite ι e hT uT hu _ i]
  split_ifs
  · rw [mp_tmu_eq_diagonal, Matrix.diagonal_apply_eq]
  · simp
end NonPolarizableAndCovers.FundamentalCoweightDiagonal
end
end
section
open scoped NumberField Matrix Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula UnitaryTraceFormula.SplitPlaceFrame UnitaryTraceFormula.UnitaryOrbitalIntegral
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers
open NonPolarizableAndCovers.AbsoluteValueComparison NonPolarizableAndCovers.IwahoriDominantDiagonal NonPolarizableAndCovers.RatioClosenessIdentity NonPolarizableAndCovers.IwahoriLevelEmbedding NonPolarizableAndCovers.DominantCoweightGap NonPolarizableAndCovers.NormalisationFactorContinuity NonPolarizableAndCovers.FundamentalCoweightDiagonal
set_option maxHeartbeats 1600000 in
theorem interpolationImplication_holds : InterpolationImplication := by
  intro h0 hl lr iwm mex core frm hec vec ext
  intro k _ _ p _ ι n l D S T Y lam α τ₀ w₀ hUn hPl w0T hOv hP
  have os : LocalOrbitalIntegralBasics := h0.2.2.1
  obtain ⟨τ, w, e, hfr, hOvT, hτ, hζ⟩ := frm k p ι n D.q S T D.qe hUn hPl
  have hτc : ∀ i, τ i = AutomorphicRepresentationsGL.coE i ∨ τ i = ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i) := fun i => (hfr i).1
  have hTi : ∀ i, cP (w i) ∉ T := fun i => (hfr i).2.2.2.1
  have hSi : ∀ i, w i ∈ S := fun i => (hPl.ov _ (hfr i).2.1).2
  have hsp : ∀ i, cP (w i) ≠ w i := fun i => (hPl.ov _ (hfr i).2.1).1
  have hun : ∀ i, uniformiserImage ι (τ i) (w i) = e i (SymplecticTransfer.unif (w i)).val := fun i => (hfr i).2.2.2.2.2.1
  have h1 : ∀ i x, ‖e i x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := fun i => (hfr i).2.2.2.2.2.2.1
  have h2 : ∀ i x, ‖e i x‖ < 1 ↔ ‖x‖ < 1 := fun i => (hfr i).2.2.2.2.2.2.2.1
  have h3 : ∀ i x, ‖x‖ < 1 → ‖e i x‖ ≤ ‖e i (SymplecticTransfer.unif (w i)).val‖ := fun i => (hfr i).2.2.2.2.2.2.2.2.1
  have h4 : ∀ i (x : Fv k (w i)), ‖x‖ = 1 → ‖x ^ (Ideal.absNorm (w i).asIdeal - 1) - 1‖ < 1 :=
    fun i => (hfr i).2.2.2.2.2.2.2.2.2
  have hc0 : ∀ i, e i (SymplecticTransfer.unif (w i)).val ≠ 0 := fun i => (map_ne_zero (e i)).2 (SymplecticTransfer.unif (w i)).ne_zero
  obtain ⟨i₀, hτ0, hw0⟩ := (hOvT w₀ w0T τ₀).1 hOv
  obtain ⟨imx, -, himx⟩ := Finset.exists_max_image Finset.univ (fun i => ‖e i (SymplecticTransfer.unif (w i)).val‖) ⟨i₀, Finset.mem_univ _⟩
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (ι (e imx (SymplecticTransfer.unif (w imx)).val)) two_pos
  have hπ : ∀ i, ‖e i (SymplecticTransfer.unif (w i)).val‖ ≤ av ι (s ^ 2) := fun i => by
    rw [hs, av_uniformizer_eq_norm]; exact himx i (Finset.mem_univ _)
  have r0 : 0 < av ι (s ^ 2) := by rw [hs, av_uniformizer_eq_norm]; exact norm_pos_iff.2 (hc0 imx)
  have r1 : av ι (s ^ 2) < 1 := by rw [hs, av_uniformizer_eq_norm]; exact (h2 imx _).2 (by rw [SymplecticTransfer.norm_unif]; exact SymplecticTransfer.inv_residueCard_lt_one₂ _)
  have sq : av ι (s ^ 2) = av ι s ^ 2 := map_pow _ _ _
  have sn := AbsoluteValue.nonneg (av ι) s
  have s0 : 0 < av ι s := by
    rcases sn.lt_or_eq with h | h
    · exact h
    · rw [sq, ← h] at r0; simp at r0
  have s1 : av ι s < 1 := by nlinarith
  have h3' : ∀ i x, ‖x‖ < 1 → ‖e i x‖ ≤ av ι (s ^ 2) := fun i x h => (h3 i x h).trans (hπ i)
  have h4' : ∀ x : Fv k (w i₀), ‖x‖ = 1 → ‖x ^ (Ideal.absNorm w₀.asIdeal - 1) - 1‖ < 1 := by
    rw [← hw0]; exact h4 i₀
  obtain ⟨y, yY, y0, ⟨m₀, hm₀⟩, hJy⟩ := vec k p ι n D.q S T D.qe hUn hPl D.M Y α D.tr.1 hP.irr hP.sph
    (fun w' h h' => (hP.off w' h h').imp fun ρ hρ => ⟨hρ.1, hρ.2.1⟩) hP.iw
  obtain ⟨⟨m₁, htf⟩, hrest⟩ := hec k p ι n D.q S T D.qe hUn hPl
  obtain ⟨m, hmm₀, hmm₁, hm1⟩ : ∃ m, m₀ ≤ m ∧ m₁ ≤ m ∧ 1 ≤ m := ⟨m₀ + m₁ + 1, by omega, by omega, by omega⟩
  obtain ⟨Uo, ⟨R, hR⟩, hcomm⟩ := hrest m
  have hy : ∀ g ∈ IwahoriPrincipalLevel₂ D.q S T m, D.M.π g y = y := hm₀ m hmm₀
  have htf' := htf m hmm₁
  have hk := fun x => UnitaryTraceFormula.SmallMatrixCongruences.hecke_eigenvalue_eq_satake₂ D.q hPl.cl os hl lr D.af hP.irr yY (fun g hg => hy g (mem_levI_of_mem_US₂ hPl _ hg)) hP.off x
  have hαne : ∀ u ∈ T, ∀ j, α u j ≠ 0 := fun u hu j => by
    obtain ⟨ρ, -, hα, -⟩ := hP.iw u hu; exact hα j
  let t : Ix (n + 1) S ⊕ T × {a : Fin (n + 1) → ℤ // Antitone a} → ℂ :=
    Sum.elim (fun x => ev x.1.1 (n + 1) x.2 (lam x.1.1)) (fun x => refinementEigenvalue x.1.1 (α x.1.1) x.2.1)
  have hF : ∀ b, TT (AllHeckeOperators D.q S T b) (D.i y) = t b • D.i y := by
    rintro (x | ⟨uu, a, ha⟩)
    · exact (hk x).2
    · exact tt_of D.af.2.2 _ y _ (hJy uu.1 uu.2 a ha)
  have Fo := (D.af.2.1 (D.i y)).1 ⟨y, rfl⟩
  have F0 : D.i y ≠ 0 := fun h => y0 (D.af.1 (h.trans (map_zero _).symm))
  have q0 : (SymplecticTransfer.qv w₀ : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ w₀).ne'
  have tu0 : t (.inr ⟨⟨w₀, w0T⟩, ⟨_, antitone_natCast_sub_fin⟩⟩) ≠ 0 := by
    show refinementEigenvalue w₀ (α w₀) _ ≠ 0
    refine mul_ne_zero (fun h => q0 ((Complex.cpow_eq_zero_iff _ _).1 h).1)
      (Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (hαne w₀ w0T j))
  obtain ⟨Dg, hDg⟩ := mex (n + 1)
  obtain ⟨ζ, hζhw, hζρ⟩ := hζ l
  obtain ⟨mdl, hmdl⟩ := hDg (AutomorphicRepresentationsGL.CP k) (fun i => l.a (τ i)) l.d ζ hζhw
  have CC := fun (δ : ℝ) (hδ : 0 < δ) => core ℂ (av ι) (isNonarchimedean_av ι) ⟨(p : ℂ), (av_p_lt_one_and_pos ι).2, (av_p_lt_one_and_pos ι).1⟩ (n + 1) (AutomorphicRepresentationsGL.CP k)
    (∀ i, Fin (l.d i)) (fun i => l.a (τ i)) _ mdl s s0 s1 p (Ideal.absNorm w₀.asIdeal - 1) i₀ (fun i => Dg (l.a (τ i)))
    (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ k (StandardMatrixAlgebra k (n + 1))) _ rationalUnitaryInclusion (IwahoriPrincipalLevel₂ D.q S T m) (bt ι D.q e) _ (AllHeckeOperators D.q S T) (dd ι D.q e S T)
    (.inr ⟨⟨w₀, w0T⟩, ⟨_, antitone_natCast_sub_fin⟩⟩) (D.i y) t δ Fact.out (av_p_lt_one_and_pos ι).1 hδ ⟨R, hR⟩ htf'
    (iwQ_bt_of_mem_levI ι os hTi hSi hsp hm1 h1 h2 _ h3' _ i₀ h4') (dom_dd_and_bt_factorization ι hPl hTi hSi h1 h2 _ h3' _ i₀ h4')
    (av_diag_le_uniformizer_mul ι hTi h2 _ hπ i₀ hw0 w0T (hPl.ov _ (hPl.iw _ w0T).1).1) hcomm F0
    (fun γ g => by rw [Fo.1 γ g, ← hζρ γ]; rfl) (fun w' hw' g => by rw [← D.af.2.2, hy w' hw']) hF tu0
  have dd1 : ∀ (A : AutomorphicRepresentationsGL.CP k → Fin (n + 1) → ℤ) x, chB A (dd ι D.q e S T (.inl x)) = 1 := fun A x => by
    simp [chB, dd]
  obtain ⟨cb, -⟩ := CC 1 one_pos
  have tb : ∀ x, ‖ι.symm (t (.inl x))‖ ≤ 1 := fun x => by
    have := cb (.inl x); rwa [dd1, div_one] at this
  refine ⟨fun x => ⟨ι.symm (t (.inl x)), mem_Ol_of_norm_le_one (tb x)⟩, fun x => ⟨(hk x).1, ?_⟩, fun ε hε => ?_⟩
  · show ι (ι.symm _) = _; rw [RingEquiv.apply_symm_apply]; rfl
  let f : T → Fin (n + 1) → Ql p := fun u j => normalisedRefinement ι l.a u.1 (α u.1) j
  have hOU : ∀ (u : Pl k) i, w i = u → uniformiserImage ι (τ i) u = e i (SymplecticTransfer.unif (w i)).val := fun u i h => by rw [← h]; exact hun i
  have hfne : ∀ u j, f u j ≠ 0 := fun u j =>
    normFactor_ne ι τ w _ u.1 (hOvT u.1 u.2) (hOU u.1) hc0 l.a (α u.1) j (hαne u.1 u.2 j)
  obtain ⟨δ₀, δ₀0, hδ₀⟩ := norm_sub_le_of_partial_products_close f hfne hε
  obtain ⟨-, M, hM⟩ := CC (min (min δ₀ ε) 1) (by positivity)
  have dle : min (min δ₀ ε) 1 ≤ δ₀ ∧ min (min δ₀ ε) 1 ≤ ε ∧ min (min δ₀ ε) 1 ≤ 1 :=
    ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
  refine ⟨M, fun l' D' hN => ?_⟩
  obtain ⟨ζ', hζ'hw, hζ'ρ⟩ := hζ l'
  obtain ⟨mdl', hmdl'⟩ := hDg (AutomorphicRepresentationsGL.CP k) (fun i => l'.a (τ i)) l'.d ζ' hζ'hw
  have hA : ∀ i, i ≠ i₀ → l'.a (τ i) = l.a (τ i) := fun i hi => by
    obtain ⟨a1, a2⟩ := tau_ne τ hτc hτ hi
    rw [hτ0] at a1 a2
    exact hN.1 _ a1 a2
  obtain ⟨F', t', F'0, F'eq, F'inv, F'T, hcl⟩ := hM (∀ i, Fin (l'.d i)) (fun i => l'.a (τ i)) _ mdl'
    (fun i hi => ⟨hA i hi, by have := hmdl' i; rwa [hA i hi] at this⟩) (fun c => by show _ ∣ l'.a (τ i₀) c - l.a (τ i₀) c; rw [hτ0]; exact hN.2 c)
  obtain ⟨y', rfl⟩ : F' ∈ LinearMap.range D'.i :=
    (D'.af.2.1 F').2 ⟨fun γ g => by rw [F'eq, ← hζ'ρ γ]; rfl, IwahoriPrincipalLevel₂ D.q S T m, Uo, F'inv⟩
  have qq : D.q.e = D'.q.e := D.qe.trans D'.qe.symm
  have y'0 : y' ≠ 0 := fun h => F'0 (by rw [h, map_zero])
  have hy' : ∀ g ∈ IwahoriPrincipalLevel₂ D'.q S T m, D'.M.π g y' = y' := fun g hg => D'.af.1 (by
    funext h; rw [D'.af.2.2]; exact F'inv g (by rwa [LevI_congr qq]) h)
  have ht' : ∀ b, ∑ x ∈ AllHeckeOperators D'.q S T b, D'.M.π x y' = t' b • y' := fun b => by
    rw [← JAll_congr qq]; exact of_tt D'.af.1 D'.af.2.2 _ y' _ (F'T b)
  obtain ⟨Y', lam', α', irr', sph', off', ev', iw', uv'⟩ :=
    ext k p ι n D'.q S T D'.qe hUn hPl D'.M y' m t' D'.tr.1 y'0 hy' ht'
  have hα'ne : ∀ u ∈ T, ∀ j, α' u j ≠ 0 := fun u hu j => by
    obtain ⟨ρ, -, hα, -⟩ := iw' u hu; exact hα j
  have cl1 : ∀ x, ‖ι.symm (t' (.inl x)) - ι.symm (t (.inl x))‖ ≤ min (min δ₀ ε) 1 := fun x => by
    have := hcl (.inl x); rwa [dd1, dd1, div_one, div_one, transportedAbsValue_apply, map_sub] at this
  have tb' : ∀ x, ‖ι.symm (t' (.inl x))‖ ≤ 1 := fun x => by
    have := IsUltrametricDist.norm_add_le_max (ι.symm (t' (.inl x)) - ι.symm (t (.inl x))) (ι.symm (t (.inl x)))
    rw [sub_add_cancel] at this
    exact this.trans (max_le ((cl1 x).trans dle.2.2) (tb x))
  refine ⟨Y', lam', α', fun x => ⟨ι.symm (t' (.inl x)), mem_Ol_of_norm_le_one (tb' x)⟩, ⟨irr', sph', off', iw'⟩,
    fun x => ⟨(ev' x).1, by show ι (ι.symm _) = _; rw [RingEquiv.apply_symm_apply]; exact (ev' x).2⟩,
    fun x => (cl1 x).trans dle.2.1, fun u hu j => ?_⟩
  let f' : T → Fin (n + 1) → Ql p := fun u j => normalisedRefinement ι l'.a u.1 (α' u.1) j
  have hf'ne : ∀ u j, f' u j ≠ 0 := fun u j =>
    normFactor_ne ι τ w _ u.1 (hOvT u.1 u.2) (hOU u.1) hc0 l'.a (α' u.1) j (hα'ne u.1 u.2 j)
  refine hδ₀ f' hf'ne (fun u K _ => ?_) ⟨u, hu⟩ j
  have hu' : cP u.1 ≠ u.1 := (hPl.ov _ (hPl.iw _ u.2).1).1
  have hd := dd_fundamentalCoweight_diag ι e (q := D.q) (S := S) hTi u.2 hu' K
  rw [← key_id ι τ hτ w _ u.1 (hOvT u.1 u.2) (hOU u.1) l'.a (α' u.1) K _ hd,
    ← key_id ι τ hτ w _ u.1 (hOvT u.1 u.2) (hOU u.1) l.a (α u.1) K _ hd, ← map_sub]
  have := hcl (.inr ⟨u, ⟨fundamentalCoweight (n + 1) K, fundamentalCoweight_antitone _ _⟩⟩)
  rw [uv'] at this
  exact this.trans dle.1
end NonPolarizableAndCovers
end
end
section
open scoped NumberField Matrix Classical Topology
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace EigenvalueInterpolation

theorem pos_low {β : Type} (s : Finset β) (f : β → ℝ) (h : ∀ x ∈ s, 0 < f x) : ∃ δ > 0, ∀ x ∈ s, δ ≤ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s ha ih =>
    obtain ⟨δ, hδ, hs⟩ := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
    refine ⟨min (f a) δ, lt_min (h a (Finset.mem_insert_self a s)) hδ, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hs x hx)

theorem norm_eq_near {p : ℕ} [Fact p.Prime] {x y : Ql p} (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  have e : x = (x - y) + y := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne, max_eq_right h.le]

theorem a_of {k : Fld} [NumberField k] [IsCMField k] {n : ℕ} (l : AlgebraicWeight₂ (A0 k n)) (a : (k →+* ℂ) → Fin (n + 1) → ℤ)
    (cj : ∀ τ i, a (ComplexEmbedding.conjugate τ) i = -a τ i.rev) (h : wt l = fun i => a (AutomorphicRepresentationsGL.coE i)) : l.a = a := by
  have hc : ∀ i : AutomorphicRepresentationsGL.CP k, l.a (AutomorphicRepresentationsGL.coE i) = a (AutomorphicRepresentationsGL.coE i) := fun i => congrFun h i
  funext φ
  have hv : (InfinitePlace.mk φ).IsComplex := IsTotallyComplex.isComplex _
  let i : AutomorphicRepresentationsGL.CP k := ⟨InfinitePlace.mk φ, hv⟩
  have hi : AutomorphicRepresentationsGL.coE i = (InfinitePlace.mk φ).embedding := rfl
  rcases InfinitePlace.embedding_mk_eq φ with e | e
  · rw [← e, ← hi]; exact hc i
  · have e2 : φ = ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i) := by
      rw [hi, e]; exact (star_star φ).symm
    funext j
    rw [e2, l.cj, cj, hc i]

theorem exists_weight_of_antitone_of_conjugate {k : Fld} [NumberField k] [IsCMField k] {n : ℕ} (I : SpectralInputs) (a : (k →+* ℂ) → Fin (n + 1) → ℤ)
    (anti : ∀ τ, Antitone (a τ)) (cj : ∀ τ i, a (ComplexEmbedding.conjugate τ) i = -a τ i.rev) :
    ∃ l : AlgebraicWeight₂ (A0 k n), l.a = a := by
  obtain ⟨l, h⟩ := AttachedGaloisRepresentation.exists_algebraicWeight_of_antitone I (fun i => a (AutomorphicRepresentationsGL.coE i)) (fun i => anti _)
  exact ⟨l, a_of l a cj h⟩

theorem normFactor_ne {k : Fld} [NumberField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {N : ℕ}
    (a : (k →+* ℂ) → Fin N → ℤ) (w : Pl k) (α : Fin N → ℂ) (j : Fin N) (hα : α j ≠ 0)
    (hu : ∀ τ, OvT ι τ w → uniformiserImage ι τ w ≠ 0) : normalisedRefinement ι a w α j ≠ 0 := by
  unfold normalisedRefinement
  refine div_ne_zero ?_ (Finset.prod_ne_zero_iff.2 fun τ hτ => zpow_ne_zero _ (hu τ (Finset.mem_filter.1 hτ).2))
  refine (map_ne_zero ι.symm).2 (mul_ne_zero ?_ hα)
  have hq : (SymplecticTransfer.qv w : ℂ) ≠ 0 := by exact_mod_cast SymplecticTransfer.residueCard_ne_zero₄ w
  intro h
  exact hq ((Complex.cpow_eq_zero_iff _ _).1 h).1

theorem intg (I : SpectralInputs) (hG : GaloisDefiniteAllForms) (hS : Slp) (h0 : WeightInterpolation) (hT : TrCl) : GaloisWeightInterpolation := by
  intro k _ _ p _ ι n l D S T Y lam α r τ₀ w₀ hB hP hw₀ hov hpt ε hε
  obtain ⟨b, hb, hM⟩ := h0 k p ι n l D S T Y lam α τ₀ w₀ hB.1.1 hP hw₀ hov hpt.pt
  have hpos : ∀ x ∈ T ×ˢ (Finset.univ : Finset (Fin (n + 1))), 0 < ‖normalisedRefinement ι l.a x.1 (α x.1) x.2‖ := by
    intro x hx
    obtain ⟨hx1, -⟩ := Finset.mem_product.1 hx
    obtain ⟨ρ, -, hρ⟩ := hpt.pt.iw x.1 hx1
    exact norm_pos_iff.2 (normFactor_ne _ _ _ _ (hρ.1 x.2)
      fun τ hτ => ((hS k p ι (n + 1) x.1 (hP.iw x.1 hx1).1).1 τ hτ).2.1)
  obtain ⟨δ, hδ, hδl⟩ := pos_low _ _ hpos
  obtain ⟨M, hM'⟩ := hM (min ε (δ / 2)) (lt_min hε (by linarith))
  refine ⟨M, fun a' anti cj near => ?_⟩
  obtain ⟨l', hl'⟩ := exists_weight_of_antitone_of_conjugate I a' anti cj
  obtain ⟨D'⟩ := AttachedGaloisRepresentation.ex_df I l'
  obtain ⟨Y', lam', α', b', hpt', hb', hbn, hnr⟩ := hM' l' D' (hl' ▸ near)
  obtain ⟨r', hr1, hr2, hr3, hr4, hr5⟩ := hG k p ι n l' D' Y' hB (fun w hw => (hP.ov w hw).1) hpt'.irr hpt'.sph
  have hoff : ∀ w ∉ S, w ∉ ovP k p := fun w hw h => hw (hP.ov w h).2
  have ev : ∀ (P : Pl k → Prop), (∀ w ∉ S, P w) → ∀ᶠ w in cofinite, P w := fun P h =>
    Filter.eventually_cofinite.2 (S.finite_toSet.subset fun w hw => by_contra fun h' => hw (h w h'))
  have hat : AtL ι lam' r' := ⟨hr1, hr2, ev _ fun w hw hc v => by
    obtain ⟨ρ, h1, h2, h3⟩ := hpt'.off w hw hc
    rw [← h3]; exact hr4 w v ρ (hoff w hw) hc h1 h2⟩
  have hun : ∀ᶠ w in cofinite, ∀ v : UnitarySimilitudeShimura.Over k w, Unram k v.P r' := ev _ fun w hw v => by
    by_cases hc : cP w = w
    · exact hr5 w v hc
    · obtain ⟨ρ, h1, h2, -⟩ := hpt'.off w hw hc
      exact (hr4 w v ρ (hoff w hw) hc h1 h2).1
  refine ⟨l', D', Y', lam', α', r', hl', ⟨hpt', hat, hr3, hun⟩, fun g hg => ?_, fun w hw j => ?_⟩
  · exact (hT k p ι (n + 1) S lam lam' b b' r r' _ (Nat.succ_pos n) hb hb' hpt.att hat hbn g hg).trans (min_le_left _ _)
  · have h1 := hnr w hw j
    rw [hl'] at h1
    have h2 := hδl (w, j) (Finset.mem_product.2 ⟨hw, Finset.mem_univ _⟩)
    refine ⟨h1.trans (min_le_left _ _), norm_eq_near ?_⟩
    exact lt_of_le_of_lt (h1.trans (min_le_right _ _)) (by simp only at h2; linarith)

end EigenvalueInterpolation
end NonPolarizableAndCovers
end
end
section
open scoped NumberField Matrix Classical Topology
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers
namespace WeightGapFrobenius
open ComplexEmbedding (conjugate)

variable {k : Fld} [NumberField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ}

theorem ovT_of_induces {w : Pl k} (v : UnitarySimilitudeShimura.Over k w) {j : Qb →+* Ql p} (hj : LocalLiftingRing.Induces j v.P) : OvT ι (emb ι k j) w := fun x => by
  rw [v.ov, Ideal.mem_comap, hj]
  simp only [emb, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply]
  rfl

theorem p_mem {w : Pl k} (v : UnitarySimilitudeShimura.Over k w) (h : w ∈ ovP k p) : (p : Zb) ∈ v.P := by
  have h' : (p : 𝓞 k) ∈ w.asIdeal := h
  rw [v.ov, Ideal.mem_comap, map_natCast] at h'
  exact h'

variable [IsCMField k]

theorem conj_ne {w : Pl k} (hw : cP w ≠ w) {τ τ' : k →+* ℂ} (h : OvT ι τ w) (h' : OvT ι τ' w) : τ' ≠ conjugate τ := by
  rintro rfl
  exact hw (InverseTransposeAtComplexPlaces.place_unique_of_over (InverseTransposeAtComplexPlaces.over_conjugate h) h')

def mvB {n : ℕ} (a : (k →+* ℂ) → Fin (n + 1) → ℤ) (τ₀ : k →+* ℂ) (s : ℤ) : Fin (n + 1) → ℤ :=
  fun i => a τ₀ i + s * ((n : ℤ) - i.val)
def mvW {n : ℕ} (a : (k →+* ℂ) → Fin (n + 1) → ℤ) (τ₀ : k →+* ℂ) (s : ℤ) : (k →+* ℂ) → Fin (n + 1) → ℤ :=
  fun τ => if τ = τ₀ then mvB a τ₀ s else if τ = conjugate τ₀ then fun i => -mvB a τ₀ s i.rev else a τ

variable {n : ℕ} {a : (k →+* ℂ) → Fin (n + 1) → ℤ} {τ₀ : k →+* ℂ} {s : ℤ}

theorem antitone_mvB (ha : ∀ τ, Antitone (a τ)) (hs : 0 ≤ s) : Antitone (mvB a τ₀ s) := by
  intro i j hij
  have h1 := ha τ₀ hij
  have h2 : (i.val : ℤ) ≤ j.val := by exact_mod_cast hij
  simp only [mvB]
  nlinarith

theorem antitone_mvW (ha : ∀ τ, Antitone (a τ)) (hs : 0 ≤ s) : ∀ τ, Antitone (mvW a τ₀ s τ) := by
  intro τ
  unfold mvW
  split_ifs
  · exact antitone_mvB ha hs
  · intro i j hij
    exact neg_le_neg (antitone_mvB ha hs (Fin.rev_le_rev.2 hij))
  · exact ha τ

theorem cc (τ : k →+* ℂ) : conjugate (conjugate τ) = τ := star_star τ

theorem mvW_conjugate (hc : ∀ τ i, a (conjugate τ) i = -a τ i.rev) (h0 : conjugate τ₀ ≠ τ₀) :
    ∀ τ i, mvW a τ₀ s (conjugate τ) i = -mvW a τ₀ s τ i.rev := by
  intro τ i
  by_cases e1 : τ = τ₀
  · subst e1
    simp [mvW, h0]
  · by_cases e2 : τ = conjugate τ₀
    · subst e2
      simp [mvW, e1]
    · have e3 : conjugate τ ≠ τ₀ := fun h => e2 (by rw [← h, cc])
      have e4 : conjugate τ ≠ conjugate τ₀ := fun h => e1 (by
        rw [← cc τ, h, cc])
      simp [mvW, e1, e2, e3, e4, hc]

theorem mvW_of_ne {τ : k →+* ℂ} (h1 : τ ≠ τ₀) (h2 : τ ≠ conjugate τ₀) : mvW a τ₀ s τ = a τ := by
  simp [mvW, h1, h2]

theorem nearW_mvW {w₀ : Pl k} {M g : ℕ} :
    IsNearWeight₂ a (mvW a τ₀ ((((Ideal.absNorm w₀.asIdeal - 1) * p ^ M : ℕ) : ℤ) * (g + 1))) τ₀ w₀ p M := by
  refine ⟨fun τ h1 h2 => mvW_of_ne h1 h2, fun j => ?_⟩
  simp only [mvW, if_pos rfl, mvB]
  exact ⟨(g + 1) * ((n : ℤ) - j.val), by ring⟩

theorem mvW_gap {w₀ : Pl k} {M g : ℕ} (ha : ∀ τ, Antitone (a τ)) :
    ∀ i j, i < j → mvW a τ₀ ((((Ideal.absNorm w₀.asIdeal - 1) * p ^ M : ℕ) : ℤ) * (g + 1)) τ₀ j + g ≤
      mvW a τ₀ ((((Ideal.absNorm w₀.asIdeal - 1) * p ^ M : ℕ) : ℤ) * (g + 1)) τ₀ i := by
  intro i j hij
  have hq : 1 ≤ (Ideal.absNorm w₀.asIdeal - 1) * p ^ M := by
    have := NumberField.HeightOneSpectrum.one_lt_absNorm w₀
    have : 1 ≤ p ^ M := Nat.one_le_pow _ _ (Nat.Prime.pos Fact.out)
    nlinarith [Nat.sub_add_cancel (le_of_lt (NumberField.HeightOneSpectrum.one_lt_absNorm w₀))]
  set c : ℕ := (Ideal.absNorm w₀.asIdeal - 1) * p ^ M
  have hc : (1 : ℤ) ≤ c := by exact_mod_cast hq
  have h1 := ha τ₀ hij.le
  have h2 : (i.val : ℤ) + 1 ≤ j.val := by exact_mod_cast hij
  simp only [mvW, if_pos rfl, mvB]
  have hg : (0 : ℤ) ≤ g := by positivity
  have e : (c : ℤ) * (g + 1) * ((n : ℤ) - i.val) - c * (g + 1) * ((n : ℤ) - j.val) = c * (g + 1) * (j.val - i.val) := by ring
  have h3 : (g + 1 : ℤ) ≤ c * (g + 1) := by nlinarith
  have h4 : (c : ℤ) * (g + 1) ≤ c * (g + 1) * (j.val - i.val) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  linarith

theorem frob_of (I : SpectralInputs) {l : AlgebraicWeight₂ (A0 k n)} {D : DefiniteUnitaryForms₂ l} {S T : Finset (Pl k)} {Y : Submodule ℂ D.M.Y} {lam α}
    {r : Rep (n + 1) (Ol p)} (h : PointWithGaloisRep ι D S T Y lam α r) :
    ∀ᶠ w in cofinite, ∀ (v : UnitarySimilitudeShimura.Over k w) ρ, cP w ≠ w → IsSplitLocalComponent D.q D.M Y w ρ → ρ.Sph →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat ρ)) := by
  have ev : ∀ᶠ w in cofinite, w ∉ S :=
    Filter.eventually_cofinite.2 (S.finite_toSet.subset fun w hw => by_contra fun h' => hw h')
  refine (h.att.2.2.and ev).mono fun w ⟨h1, h2⟩ v ρ hc hL hs => ?_
  obtain ⟨ρ0, a, b, c⟩ := h.pt.off w h2 hc
  have e := AttachedGaloisRepresentation.uniq I D h.pt.irr hc a hL
  obtain ⟨-, e2⟩ := AttachedGaloisRepresentation.sat_eq I a.1 e b
  rw [e2, c]
  exact h1 hc v

end WeightGapFrobenius
end NonPolarizableAndCovers
end
end
section
open scoped NumberField Matrix Classical Topology
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace GeometricLimitAssembly
open ComplexEmbedding (conjugate)
open WeightGapFrobenius

theorem member (I : SpectralInputs) (hI : IwahoriRefinements) (hS : Slp) (hG : GaloisWeightInterpolation) (hGl : Glue) (hC : CrystallineConstituents)
    {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {n : ℕ} {l : AlgebraicWeight₂ (A0 k n)} {D : DefiniteUnitaryForms₂ l}
    {S T : Finset (Pl k)} {Y : Submodule ℂ D.M.Y} {lam α} {r : Rep (n + 1) (Ol p)} {w₀ : Pl k} (v : UnitarySimilitudeShimura.Over k w₀)
    (hn : 0 < n) (hB : IsLargeCMField k (n + 1)) (hP : IwahoriPlaceSets p S T) (hw₀ : w₀ ∈ T) (hw₁ : ∃ w₁ ∈ ovP k p, w₁ ≠ w₀ ∧ w₁ ≠ cP w₀)
    (hpt : PointWithGaloisRep ι D S T Y lam α r) {τ₀ : k →+* ℂ} (hτ₀ : OvT ι τ₀ w₀) {j : Qb →+* Ql p} (hj : LocalLiftingRing.Induces j v.P)
    (h1 : emb ι k j ≠ τ₀) (h2 : emb ι k j ≠ conjugate τ₀) (ε : ℝ) (hε : 0 < ε) :
    ∃ r' : Rep (n + 1) (Ol p), IsRep (Gal k) r' ∧ (∀ g ∈ Gal k, ‖(gen r' g).val.trace - (gen r g).val.trace‖ ≤ ε) ∧
      ∃ w : Fin (n + 1) → ℤ, (∀ i, l.a (emb ι k j) (Fin.last n) ≤ w i ∧ w i ≤ l.a (emb ι k j) 0 + n) ∧ DRj j r' w := by
  have hov : w₀ ∈ ovP k p := (hP.iw w₀ hw₀).1
  have hsp : cP w₀ ≠ w₀ := (hP.ov w₀ hov).1
  have hc0 : conjugate τ₀ ≠ τ₀ := (conj_ne hsp hτ₀ hτ₀).symm
  obtain ⟨M, hM⟩ := hG k p ι n l D S T Y lam α r τ₀ w₀ hB hP hw₀ hτ₀ hpt ε hε
  obtain ⟨hS1, hS2⟩ := hS k p ι (n + 1) w₀ hov
  have hνpos : ∀ i, 0 < ‖normalisedRefinement ι l.a w₀ (α w₀) i‖ := by
    intro i
    obtain ⟨ρ, -, hρ⟩ := hpt.pt.iw w₀ hw₀
    exact norm_pos_iff.2 (EigenvalueInterpolation.normFactor_ne _ _ _ _ (hρ.1 i) fun τ hτ => (hS1 τ hτ).2.1)
  obtain ⟨g, hg⟩ := hS2 _ hνpos
  have hs0 : (0 : ℤ) ≤ (((Ideal.absNorm w₀.asIdeal - 1) * p ^ M : ℕ) : ℤ) * (g + 1) := by positivity
  obtain ⟨l', D', Y', lam', α', r', hl', hpt', htr, hnrf⟩ :=
    hM (mvW l.a τ₀ ((((Ideal.absNorm w₀.asIdeal - 1) * p ^ M : ℕ) : ℤ) * (g + 1)))
      (antitone_mvW l.anti hs0) (mvW_conjugate l.cj hc0) nearW_mvW
  obtain ⟨ρ, hρL, hρI⟩ := hpt'.pt.iw w₀ hw₀
  have hun : SimpleTraceFormula.IsUnlinkedParameter (SymplecticTransfer.qv w₀) (α' w₀) := hg _ (α' w₀) τ₀ hτ₀ (antitone_mvW l.anti hs0) (mvW_gap l.anti)
    fun i => (hnrf w₀ hw₀ i).2
  have hsph : ρ.Sph := ((hI k w₀ (n + 1) ρ (Nat.succ_pos n) hρL.1).2.2 (α' w₀) hρI).1 hun
  obtain ⟨-, Mh, hdR, hMb⟩ := hC k p ι n l' D' Y' r' hn hB (fun w hw => (hP.ov w hw).1) hpt'.pt.irr hpt'.pt.sph
    hpt'.att.1 hpt'.att.2.1 (frob_of I hpt') w₀ v hov ⟨ρ, hρL, hsph⟩ hw₁
  obtain ⟨wt, hwt, hMj⟩ := ((hGl p (n + 1) k v.P r' v.max (p_mem v hov) hpt'.att.1).1 Mh).1 hdR j hj
  refine ⟨r', hpt'.att.1, htr, wt, fun i => ?_, hwt⟩
  have hb : l'.a (emb ι k j) (Fin.last n) ≤ wt i ∧ wt i ≤ l'.a (emb ι k j) 0 + n :=
    hMb j hj (wt i) (by rw [hMj]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val i))
  have e : l'.a (emb ι k j) = l.a (emb ι k j) := by rw [hl', mvW_of_ne h1 h2]
  rwa [e] at hb

theorem geometric_of_interpolation_limit (I : SpectralInputs) (hI : IwahoriRefinements) (hS : Slp) (hG : GaloisWeightInterpolation) (hGl : Glue) (hL : LimitsOfPoints) (hC : CrystallineConstituents) : PointsDeRhamInBox := by
  intro k _ _ p _ ι n l D S T Y lam α r w₀ v hn hB hP hw₀ hw₁ htwo hpt
  have hov : w₀ ∈ ovP k p := (hP.iw w₀ hw₀).1
  have hsp : cP w₀ ≠ w₀ := (hP.ov w₀ hov).1
  obtain ⟨hg1, -, -, -⟩ := hGl p (n + 1) k v.P r v.max (p_mem v hov) hpt.att.1
  suffices H : ∀ j, LocalLiftingRing.Induces j v.P → ∃ w : Fin (n + 1) → ℤ, DRj j r w ∧
      ∀ i, l.a (emb ι k j) (Fin.last n) ≤ w i ∧ w i ≤ l.a (emb ι k j) 0 + n by
    choose! W hW using H
    refine ⟨fun j => Finset.univ.val.map (W j), (hg1 _).2 fun j hj => ⟨W j, (hW j hj).1, rfl⟩, fun j hj h hh => ?_⟩
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hh
    exact (hW j hj).2 i
  intro j hj
  have hτ : OvT ι (emb ι k j) w₀ := ovT_of_induces v hj
  obtain ⟨τ₀, hτ₀, hne⟩ : ∃ τ₀, OvT ι τ₀ w₀ ∧ emb ι k j ≠ τ₀ := by
    obtain ⟨τ1, τ2, h12, h1, h2⟩ := htwo
    by_cases e : emb ι k j = τ1
    · exact ⟨τ2, h2, fun h => h12 (e.symm.trans h)⟩
    · exact ⟨τ1, h1, e⟩
  have hne2 : emb ι k j ≠ conjugate τ₀ := conj_ne hsp hτ₀ hτ
  have fam : ∀ m : ℕ, ∃ r' : Rep (n + 1) (Ol p), IsRep (Gal k) r' ∧
      (∀ g ∈ Gal k, ‖(gen r' g).val.trace - (gen r g).val.trace‖ ≤ 1 / ((m : ℝ) + 1)) ∧
      ∃ w : Fin (n + 1) → ℤ, (∀ i, l.a (emb ι k j) (Fin.last n) ≤ w i ∧ w i ≤ l.a (emb ι k j) 0 + n) ∧ DRj j r' w :=
    fun m => member I hI hS hG hGl hC v hn hB hP hw₀ hw₁ hpt hτ₀ hj hne hne2 _ (by positivity)
  choose s hs1 hs2 hs3 using fam
  obtain ⟨H1, -⟩ := hL p (n + 1) k r s (fun m => 1 / ((m : ℝ) + 1)) hpt.att.1 hpt.att.2.1 hs1
    tendsto_one_div_add_atTop_nhds_zero_nat hs2 v.P j v.max hj
  obtain ⟨w, hw, hd⟩ := H1 _ _ hs3
  exact ⟨w, hd, hw⟩

end GeometricLimitAssembly
end NonPolarizableAndCovers
end
end
section
namespace NonPolarizableAndCovers

theorem galoisInterpolationImplication_holds : NonPolarizableAndCovers.GaloisInterpolationImplication := EigenvalueInterpolation.intg

theorem definiteGeometricImplication_holds : NonPolarizableAndCovers.DefiniteGeometricImplication := GeometricLimitAssembly.geometric_of_interpolation_limit

end NonPolarizableAndCovers
end
