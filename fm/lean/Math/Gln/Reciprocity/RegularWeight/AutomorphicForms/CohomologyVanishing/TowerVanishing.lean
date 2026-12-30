import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.KernelMapStatements
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CohomologyBounds.Devissage
import Gln.Reciprocity.RegularWeight.PadicGroups.Parahorics.TaylorWilesParahoric
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.CosetRepresentatives

open ChangeOfWeight Filter CategoryTheory Classicality NumberField
open NormFunctor (diamondEliminationIdeal)
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL prodGL IsLev)
open NormFunctor (LvJ levelAwayFromPrime IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace VanishingAboveDimension

variable {L : Fld} [NumberField L] {m q : ℕ}

def levelInfAtPlaces (Jl : LvJ L m) (w : Fin q → Pl L) (G : ∀ i, Subgroup (GL (Fin m) (Fv L (w i)))) : LvJ L m :=
  fun v => Jl v ⊓ ⨅ i, ⨅ (h : w i = v), h ▸ G i

theorem levelInfAtPlaces_apply_self (Jl : LvJ L m) {w : Fin q → Pl L} (hw : Function.Injective w) (G : ∀ i, Subgroup (GL (Fin m) (Fv L (w i))))
    (i : Fin q) : levelInfAtPlaces Jl w G (w i) = Jl (w i) ⊓ G i := by
  unfold levelInfAtPlaces
  congr 1
  apply le_antisymm
  · exact (iInf_le _ i).trans (iInf_le _ rfl)
  · refine le_iInf fun i' => le_iInf fun h => ?_
    obtain rfl := hw h
    exact le_rfl

theorem levelInfAtPlaces_of_ne (Jl : LvJ L m) (w : Fin q → Pl L) (G : ∀ i, Subgroup (GL (Fin m) (Fv L (w i)))) (v : Pl L)
    (hv : ∀ i, w i ≠ v) : levelInfAtPlaces Jl w G v = Jl v := by
  unfold levelInfAtPlaces
  have : (⨅ i, ⨅ (h : w i = v), h ▸ G i) = ⊤ := by
    refine eq_top_iff.2 (le_iInf fun i => le_iInf fun h => absurd h (hv i))
  rw [this, inf_top_eq]


theorem prodGL_mono {J J' : LvJ L m} (h : ∀ v, J v ≤ J' v) : prodGL J ≤ prodGL J' :=
  iInf_mono fun v => Subgroup.comap_mono (h v)

theorem levelInfAtPlaces_le (Jl : LvJ L m) (w : Fin q → Pl L) (G : ∀ i, Subgroup (GL (Fin m) (Fv L (w i)))) (v : Pl L) :
    levelInfAtPlaces Jl w G v ≤ Jl v := inf_le_left

theorem good_levelInfAtPlaces {l : ℕ} (Jl : LvJ L m) (S : Finset (Pl L)) {w : Fin q → Pl L} (hw : Function.Injective w)
    (G : ∀ i, Subgroup (GL (Fin m) (Fv L (w i)))) (hJ : IsHyperspecialOutsideLevel l Jl S) (hGo : ∀ i, IsOpen (G i : Set (GL (Fin m) (Fv L (w i)))))
    (hGK : ∀ i, G i ≤ SymplecticTransfer.IntegralGLSubgroup (w i) (Fin m)) : IsHyperspecialOutsideLevel l (levelInfAtPlaces Jl w G) (S ∪ Finset.univ.image w) := by
  refine ⟨⟨fun v => ?_, ?_⟩, fun g γ h ho => hJ.neat g γ (prodGL_mono (levelInfAtPlaces_le Jl w G) h) ho, fun v hv => ?_,
    fun v hv => Finset.mem_union_left _ (hJ.ell v hv)⟩
  · by_cases h : ∃ i, w i = v
    · obtain ⟨i, rfl⟩ := h
      rw [levelInfAtPlaces_apply_self Jl hw G i, Subgroup.coe_inf]
      exact ⟨(hJ.lev.1 _).1.inter (hGo i), inf_le_left.trans (hJ.lev.1 _).2⟩
    · simp only [not_exists] at h
      rw [levelInfAtPlaces_of_ne Jl w G v h]; exact hJ.lev.1 v
  · refine (hJ.lev.2.union (Set.finite_range w)).subset fun v hv => ?_
    by_cases h : ∃ i, w i = v
    · exact Or.inr h
    · simp only [not_exists] at h
      refine Or.inl ?_
      simp only [Set.mem_ofPred_eq] at hv ⊢
      rwa [levelInfAtPlaces_of_ne Jl w G v h] at hv
  · have h : ∀ i, w i ≠ v := fun i e => hv (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, e⟩))
    rw [levelInfAtPlaces_of_ne Jl w G v h]
    exact hJ.off v fun h' => hv (Finset.mem_union_left _ h')

theorem mem_prodGL (J : LvJ L m) (g : GLa L m) : g ∈ prodGL J ↔ ∀ v, localComponentGL v g ∈ J v := by
  unfold prodGL; simp only [Subgroup.mem_iInf, Subgroup.mem_comap]

theorem mem_primeToLLevel_iff (l : ℕ) (J : LvJ L m) (g : GLa L m) :
    g ∈ levelAwayFromPrime l J ↔ ∀ v, v ∉ UnitaryTraceFormula.ovP L l → localComponentGL v g ∈ J v := by
  unfold levelAwayFromPrime; rw [mem_prodGL]
  refine forall_congr' fun v => ?_
  split_ifs with hv
  · exact ⟨fun _ h => absurd hv h, fun _ => trivial⟩
  · exact ⟨fun h _ => h, fun h => h hv⟩

theorem lev_rep {l q' : ℕ} {U : Ultrafilter ℕ} {Λ : Classicality.AuxiliaryLocalData L l q' U} {𝒬 : Classicality.GlobalLevelData Λ m (GLa L m)} {Jl : LvJ L m}
    {ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool} (hG : Classicality.GeneralLinearGlobalData 𝒬 Jl ix) (n : ℕ) (G : ∀ i, Subgroup (GL (Fin m) (Fv L (Λ.w n i)))) :
    (𝒬.D n).lev (Subgroup.pi Set.univ G) = levelAwayFromPrime l (levelInfAtPlaces Jl (Λ.w n) G) := by
  ext g
  rw [LevelClosure.mem_lev, show g ∈ 𝒬.K ↔ g ∈ levelAwayFromPrime l Jl by rw [hG.K], mem_primeToLLevel_iff, mem_primeToLLevel_iff, Subgroup.mem_pi]
  constructor
  · rintro ⟨h1, h2⟩ v hv
    by_cases h : ∃ i, Λ.w n i = v
    · obtain ⟨i, rfl⟩ := h
      rw [levelInfAtPlaces_apply_self Jl (hG.inj n) G i]
      exact ⟨h1 _ hv, by rw [← hG.proj]; exact h2 i trivial⟩
    · simp only [not_exists] at h
      rw [levelInfAtPlaces_of_ne Jl _ G v h]; exact h1 v hv
  · intro h
    refine ⟨fun v hv => levelInfAtPlaces_le Jl _ G v (h v hv), fun i _ => ?_⟩
    have := h _ (hG.off n i).1
    rw [levelInfAtPlaces_apply_self Jl (hG.inj n) G i] at this
    rw [hG.proj]; exact this.2

abbrev enlargedLocalLevel (w : Fin q → Pl L) (M : ℕ) (u : ∀ i, (Fv L (w i))ˣ) (S : Set (Fin q × Fin m)) (i : Fin q) :
    Subgroup (GL (Fin m) (Fv L (w i))) := LevelClosure.diagonalEnlargedSubgroup (fun i => NormFunctor.IwahoriPowerSubgroup (v := w i) m M) u S i

theorem enlargedLocalLevel_le_integralGL (w : Fin q → Pl L) (M : ℕ) (u : ∀ i, (Fv L (w i))ˣ) (hu : ∀ i, Valued.v (u i : Fv L (w i)) = 1)
    (S : Set (Fin q × Fin m)) (i : Fin q) : enlargedLocalLevel w M u S i ≤ SymplecticTransfer.IntegralGLSubgroup (w i) (Fin m) :=
  sup_le (WeightedShifting.ParahoricBlockLemmas.iwahoriPowerSubgroup_le₃ M) ((Subgroup.closure_le _).2 fun g ⟨k, _, hg⟩ =>
    hg ▸ WeightedShifting.ParahoricBlockLemmas.par_le _ (NormFunctor.IwahoriNormalityHecke.diagonalUnitAt_mem_iwahori (hu i) k))

theorem isOpen_enlargedLocalLevel (w : Fin q → Pl L) (M : ℕ) (u : ∀ i, (Fv L (w i))ˣ) (S : Set (Fin q × Fin m)) (i : Fin q) :
    IsOpen (enlargedLocalLevel w M u S i : Set (GL (Fin m) (Fv L (w i)))) :=
  Subgroup.isOpen_mono le_sup_left (WeightedShifting.IwahoriPowerSubgroupOpenCompact.isOpen_kone M)

theorem prod_iff {l : ℕ} {Jl J' : LvJ L m} (hJ' : ∀ v ∈ UnitaryTraceFormula.ovP L l, J' v = Jl v) {𝒢 σ : Type} [Group 𝒢]
    {jp : GLa L m →* 𝒢} {P : Classicality.HeckeMonoidDatum (GLq L m) 𝒢 σ} (hA : Classicality.GeneralLinearAtP l jp Jl P) (pr : GLa L m →* GLa L m)
    (hpr : ∀ g w, localComponentGL w (pr g) = if w ∈ UnitaryTraceFormula.ovP L l then localComponentGL w g else 1) (g : GLa L m) :
    g ∈ prodGL J' ↔ g ∈ levelAwayFromPrime l J' ∧ jp g ∈ P.K := by
  have hj : jp g = jp (pr g) := by
    have : jp ((pr g)⁻¹ * g) = 1 := (hA.ker _).2 fun w hw => by
      rw [map_mul, map_inv, hpr, if_pos hw, inv_mul_cancel]
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    exact this.symm
  have hK : jp g ∈ P.K ↔ ∀ v ∈ UnitaryTraceFormula.ovP L l, localComponentGL v g ∈ Jl v := by
    rw [hj, ← (hA.lev (pr g)).trans (and_iff_right ((mem_primeToLLevel_iff l Jl _).2 fun v hv => ?_)), mem_prodGL]
    · refine forall_congr' fun v => ?_
      rw [hpr]
      split_ifs with hv
      · exact ⟨fun h _ => h, fun h => h hv⟩
      · exact ⟨fun _ h => absurd h hv, fun _ => one_mem _⟩
    · rw [hpr, if_neg hv]; exact one_mem _
  rw [hK, mem_prodGL, mem_primeToLLevel_iff]
  constructor
  · intro h
    exact ⟨fun v _ => h v, fun v hv => hJ' v hv ▸ h v⟩
  · rintro ⟨h1, h2⟩ v
    by_cases hv : v ∈ UnitaryTraceFormula.ovP L l
    · rw [hJ' v hv]; exact h2 v hv
    · exact h1 v hv

theorem levelInfAtPlaces_of_over_residueChar {l : ℕ} (Jl : LvJ L m) (w : Fin q → Pl L) (G : ∀ i, Subgroup (GL (Fin m) (Fv L (w i))))
    (hw : ∀ i, w i ∉ UnitaryTraceFormula.ovP L l) : ∀ v ∈ UnitaryTraceFormula.ovP L l, levelInfAtPlaces Jl w G v = Jl v :=
  fun v hv => levelInfAtPlaces_of_ne Jl w G v fun i e => hw i (e ▸ hv)


theorem elimS_univ {R ι : Type} [CommRing R] (δ : ι → Rˣ) (P : ι → R) : relationIdealOn δ P Set.univ = diamondEliminationIdeal δ P := by
  unfold relationIdealOn diamondEliminationIdeal; rw [Set.image_univ]

section
variable {A Γ 𝒢 σ Y ι : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type}
  [∀ n, CommRing (R n)]

theorem vanishing_above_of_quotient_vanishing {𝒞 ℰ : PrimeToPFunctor A Γ U R} {M : ℕ → ℕ} {δ : ∀ n, ι → (R n)ˣ} {Pl : ∀ n, ι → R n} (hE : IsElim 𝒞 ℰ M δ Pl)
    (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (D : ℕ) (h : QuotientCohomologyVanishesAbove 𝒞 P 𝒜 ℬ D δ Pl) : CohomologyVanishesAbove ℰ P 𝒜 ℬ D := by
  intro n a j _ hj
  have := h n Set.univ a j hj
  rw [elimS_univ] at this
  rw [hE.F n]
  exact this

theorem killsAllFiniteCohomology_of_topN (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (D : ℕ) (h : CohomologyVanishesAbove 𝒳 P 𝒜 ℬ D) :
    ∀ j > D, KillsAllFiniteCohomology 𝒳 P 𝒜 ℬ j 1 := by
  intro j hj M hM i
  obtain ⟨k, hk⟩ := hM i
  filter_upwards [tendsto_atTop.1 𝒳.lim k] with n hn
  intro x
  have hkill : (𝒳.I ^ 𝒳.κ n • ⊤ : Submodule A (M.q i).X) = ⊥ := (FixedLevelDevissage.kill_iff _).2 fun x hx v => by
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective (M.F i) v
    exact (Submodule.Quotient.mk_smul _ x w).symm.trans
      ((Submodule.Quotient.mk_eq_zero _).2 (hk x (Ideal.pow_le_pow_right hn hx) w))
  exact @Subsingleton.elim _ (h n (M.q i) j hkill hj) _ _
end

end VanishingAboveDimension
end IntegralDuality
