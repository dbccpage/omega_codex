import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.QuadraticFields
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.PointIdeals
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.ExistenceOfForms
import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.AuxiliaryLevel
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.FromSplitPrimes
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.WeilGroupTrace
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.PlaceRepresentatives
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.CharactersOverTowers
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
section

open NumberField
open scoped Classical
noncomputable section
namespace NormFunctor.QuadraticTowerStep₂
open CharactersWithLocalConditions AutomorphyLiftingStatement UnitarySimilitudeShimura.ImaginaryQuadraticFields₂ UnitaryTraceFormula.SquareRootSplitting

structure DisjointTowerInvariants (K Y L : Fld) : Prop where
  fd : PolarisedDeformation.Fd L
  le : K ≤ L
  chain : Relation.ReflTransGen (fun E E' : Fld => GalOver E E') K L
  disj : LinearlyDisjointFromGalois K L Y
  gal : GalOver (PolarisedDeformation.kp K) L

theorem galOver_refl (L : Fld) : GalOver L L :=
  ⟨le_rfl, fun _ hg _ hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩

theorem galOver_Kd_of_sq_eq {F L : Fld} {δ : Qb} {e : ℤ} {m : ℕ} (h : GalOver F L) (hδ : δ ^ 2 = (e : Qb) * m) :
    GalOver F (Kd L δ) := by
  refine ⟨h.1.trans le_quadraticCompositum, fun g hg x hx => ?_⟩
  obtain ⟨hxa, hxL⟩ := mem_Gal_sup.1 hx
  refine mem_Gal_sup.2 ⟨mem_Gal_adjoin.2 ?_, h.2 g hg x hxL⟩
  have hxd : x δ = δ := mem_Gal_adjoin.1 hxa
  have hx' : x (g⁻¹ δ) = g⁻¹ δ := by
    rcases map_eq_or_eq_neg_of_sq_eq g⁻¹ (g_int g⁻¹ e m) hδ with h1 | h1 <;> rw [h1]
    · exact hxd
    · rw [map_neg, hxd]
  show g (x (g⁻¹ δ)) = δ
  rw [hx']
  exact AlgEquiv.apply_symm_apply g δ

theorem disj_trans {K L L' X Y : Fld} (h1 : LinearlyDisjointFromGalois K L Y) (h2 : LinearlyDisjointFromGalois L L' X) (hXY : Gal X ≤ Gal Y) :
    LinearlyDisjointFromGalois K L' Y := fun g hg => by
  obtain ⟨a, ha, ea⟩ := h1 g hg
  obtain ⟨b, hb, eb⟩ := h2 a ha
  refine ⟨b, hb, ?_⟩
  have := mul_mem (hXY eb) ea
  rwa [mul_assoc, mul_inv_cancel_left] at this

theorem finrank_Kd_eq_two_mul {L : Fld} {δ : Qb} {e : ℤ} {m : ℕ} (he : e = 1 ∨ e = -1) (mp : m.Prime)
    (hδ : δ ^ 2 = (e : Qb) * m) (hout : δ ∉ L) : Module.finrank ℚ (Kd L δ) = 2 * Module.finrank ℚ L := by
  have := Subgroup.relIndex_mul_index (Gal_anti (le_quadraticCompositum (k := L) (δ := δ)))
  rw [WeilDeligneTheory.gal_index, WeilDeligneTheory.gal_index, idxK he mp hδ hout] at this
  exact this.symm

theorem disjointTowerInvariants_Kd {K Y L : Fld} {δ : Qb} {e : ℤ} {m : ℕ} (t : DisjointTowerInvariants K Y L) (he : e = 1 ∨ e = -1) (mp : m.Prime)
    (hδ : δ ^ 2 = (e : Qb) * m) (hout : δ ∉ Y ⊔ L) (fd : PolarisedDeformation.Fd (Kd L δ)) : DisjointTowerInvariants K Y (Kd L δ) where
  fd := fd
  le := t.le.trans le_quadraticCompositum
  chain := t.chain.tail (galOver_Kd_of_sq_eq (galOver_refl L) hδ)
  disj := disj_trans t.disj (disjoint_compositum he mp hδ le_sup_right hout) (Gal_anti le_sup_left)
  gal := galOver_Kd_of_sq_eq t.gal hδ

theorem base_up {L L' : Fld} [NumberField L'] [IsCMField L'] (h : PolarisedDeformation.Fd L) (le : L ≤ L') (u : AutomorphicTensorProduct.IsUnramifiedCMField L') :
    AutomorphicTensorProduct.Base L' := by
  obtain ⟨-, ⟨E₀, hE, hle, d, δ, hd, hδ, hδ2⟩, m, x, hm, hx, hx2⟩ := h
  exact ⟨u, E₀, hE, hle.trans le, ⟨m, x, hm, le hx, hx2⟩, d, δ, hd, hδ, hδ2⟩

theorem realStep {K Y L : Fld} [FiniteDimensional ℚ Y] (t : DisjointTowerInvariants K Y L) (M : ℕ) (hM : 2 ≤ M) :
    ∃ (m : ℕ) (δ : Qb), m.Prime ∧ (M : ℤ) ∣ 1 - m ∧ δ ^ 2 = (m : Qb) ∧ δ ∉ Y ⊔ L ∧ DisjointTowerInvariants K Y (Kd L δ) ∧
      Module.finrank ℚ (Kd L δ) = 2 * Module.finrank ℚ L := by
  have : FiniteDimensional ℚ L := t.fd.1.fd
  have := nf L
  obtain ⟨_, hu⟩ := PolarisedDeformation.fd_cm L t.fd
  obtain ⟨m, mp, -, hd, δ, hδ, hout⟩ := exists_m (Y ⊔ L) M 0 hM 1 (.inl rfl)
  have hδ' : δ ^ 2 = (m : Qb) := by rw [hδ]; simp
  have := fdK (k := L) (δ := δ)
  have := nf (Kd L δ)
  have := cmReal (k := L) mp.pos hδ'
  have fd := PolarisedDeformation.ke.isUnramifiedCMField_of_base (Kd L δ) (base_up t.fd le_quadraticCompositum (unrReal mp.pos hδ' hu))
  refine ⟨m, δ, mp, by simpa using hd, hδ', hout, disjointTowerInvariants_Kd t (.inl rfl) mp hδ hout fd, ?_⟩
  exact finrank_Kd_eq_two_mul (.inl rfl) mp hδ fun h => hout ((le_sup_right : L ≤ Y ⊔ L) h)

end NormFunctor.QuadraticTowerStep₂
end
end
section

open NumberField
open scoped Classical
noncomputable section
namespace NormFunctor.QuadraticTowerSteps
open CharactersWithLocalConditions AutomorphyLiftingStatement UnitarySimilitudeShimura.ImaginaryQuadraticFields₂ UnitaryTraceFormula.SquareRootSplitting NormFunctor.QuadraticTowerStep₂

theorem imagStep {K Y L : Fld} [FiniteDimensional ℚ Y] (t : DisjointTowerInvariants K Y L) (M : ℕ) (hM : 0 < M) :
    ∃ (m : ℕ) (δ : Qb), m.Prime ∧ (M : ℤ) ∣ 1 + m ∧ m % 8 = 7 ∧ δ ^ 2 = -(m : Qb) ∧ δ ∉ Y ⊔ L ∧
      DisjointTowerInvariants K Y (Kd L δ) ∧ Module.finrank ℚ (Kd L δ) = 2 * Module.finrank ℚ L := by
  have : FiniteDimensional ℚ L := t.fd.1.fd
  have := nf L
  obtain ⟨_, hu⟩ := PolarisedDeformation.fd_cm L t.fd
  obtain ⟨A, A0, hA⟩ := TotallyRealFunctoriality.V4.exists_A L
  have pos : 2 ≤ 8 * M * A := by
    have := Nat.mul_pos hM A0
    nlinarith
  obtain ⟨m, mp, -, hd, δ, hδ, hout⟩ := exists_m (Y ⊔ L) (8 * M * A) 0 pos (-1) (.inr rfl)
  have hδ' : δ ^ 2 = -(m : Qb) := by rw [hδ]; simp
  have hd' : ((8 * M * A : ℕ) : ℤ) ∣ 1 + m := by simpa using hd
  obtain ⟨j, hj⟩ : (8 : ℤ) ∣ 1 + m := Dvd.dvd.trans ⟨M * A, by push_cast; ring⟩ hd'
  have h7 : m % 8 = 7 := by omega
  have hAm : ∀ P : Ideal Zb, P.IsMaximal → (m : Zb) ∈ P → (A : Zb) ∉ P := fun P hP hmP h => by
    obtain ⟨s, hs⟩ : (A : ℤ) ∣ 1 + m := Dvd.dvd.trans ⟨8 * M, by push_cast; ring⟩ hd'
    have e1 : (1 : Zb) = -(m : Zb) + (A : Zb) * s := by
      have := congrArg (Int.cast : ℤ → Zb) hs
      push_cast at this
      linear_combination this
    have : (1 : Zb) ∈ P := e1 ▸ P.add_mem (P.neg_mem hmP) (P.mul_mem_right _ h)
    exact hP.ne_top ((Ideal.eq_top_iff_one _).2 this)
  have := fdK (k := L) (δ := δ)
  have := nf (Kd L δ)
  have := cmImag (k := L) mp.pos hδ'
  have fd := PolarisedDeformation.ke.isUnramifiedCMField_of_base (Kd L δ)
    (base_up t.fd le_quadraticCompositum (unrImag mp.pos (t := (m + 1) / 4) (by omega) hδ' hA hAm))
  refine ⟨m, δ, mp, Dvd.dvd.trans ⟨8 * A, by push_cast; ring⟩ hd', h7, hδ', hout,
    disjointTowerInvariants_Kd t (.inr rfl) mp hδ hout fd, ?_⟩
  exact finrank_Kd_eq_two_mul (.inr rfl) mp hδ fun h => hout ((le_sup_right : L ≤ Y ⊔ L) h)

theorem tower {K Y : Fld} [FiniteDimensional ℚ Y] (n : ℕ) : ∀ L, DisjointTowerInvariants K Y L →
    ∃ L', DisjointTowerInvariants K Y L' ∧ L ≤ L' ∧ 2 ^ n * Module.finrank ℚ L ≤ Module.finrank ℚ L' := by
  induction n with
  | zero => exact fun L t => ⟨L, t, le_rfl, by simp⟩
  | succ n ih =>
    intro L t
    obtain ⟨m, δ, -, -, -, -, t', hr⟩ := realStep t 2 le_rfl
    obtain ⟨L', t'', le', hr'⟩ := ih _ t'
    refine ⟨L', t'', le_quadraticCompositum.trans le', ?_⟩
    rw [hr] at hr'
    calc 2 ^ (n + 1) * Module.finrank ℚ L = 2 ^ n * (2 * Module.finrank ℚ L) := by ring
      _ ≤ _ := hr'

end NormFunctor.QuadraticTowerSteps
end
end
section

open NumberField
open scoped Classical
noncomputable section
namespace NormFunctor.PreliminaryFieldExistence
open CharactersWithLocalConditions AutomorphyLiftingStatement UnitarySimilitudeShimura.ImaginaryQuadraticFields₂ UnitaryTraceFormula.SquareRootSplitting NormFunctor.QuadraticTowerStep₂ NormFunctor.QuadraticTowerSteps

theorem tw_start {K Y : Fld} (hK : PolarisedDeformation.Fd K) : DisjointTowerInvariants K Y K where
  fd := hK
  le := le_rfl
  chain := Relation.ReflTransGen.refl
  disj := fun g hg => ⟨g, hg, by simp⟩
  gal := by
    refine ⟨hK.1.le, fun g hg h hh => ?_⟩
    by_cases gk : g ∈ Gal K
    · exact mul_mem (mul_mem gk hh) (inv_mem gk)
    · have hF : h ∈ Gal (PolarisedDeformation.kp K) := Gal_anti hK.1.le hh
      have n1 : h * g⁻¹ ∉ Gal K := fun e => gk (by
        have := mul_mem (inv_mem hh) e
        rw [← mul_assoc, inv_mul_cancel, one_mul] at this
        simpa using inv_mem this)
      have := hK.1.two g hg (h * g⁻¹) (mul_mem hF (inv_mem hg)) gk n1
      rwa [← mul_assoc] at this

theorem finrank_eq_two_mul_finrank_kp (L : Fld) (h : PolarisedDeformation.Fd L) : Module.finrank ℚ L = 2 * Module.finrank ℚ (PolarisedDeformation.kp L) := by
  have : FiniteDimensional ℚ L := h.1.fd
  have := nf L
  obtain ⟨_, -⟩ := PolarisedDeformation.fd_cm L h
  rw [← DerivedPatching.FiniteDetectionOfClasses.card_complexPlaces_eq_finrank_realSubfield, AutomorphyLifting.U.UnitaryFieldDictionary.two_mul_card_complexPlaces₂]

theorem adjoin_sqrt_le_kp {L : Fld} {α : Qb} {m : ℕ} (m0 : 0 < m) (hα : α ^ 2 = (m : Qb)) (hL : α ∈ L) :
    IntermediateField.adjoin ℚ {α} ≤ PolarisedDeformation.kp L := by
  refine le_inf (IntermediateField.adjoin_simple_le_iff.2 hL) (IntermediateField.adjoin_simple_le_iff.2 ?_)
  refine (IntermediateField.mem_fixedField_iff _ _).2 fun f hf => ?_
  have : Subgroup.closure {c : G | PolarisedDeformation.GreenbergWilesCohomology.Conj c} ≤ MulAction.stabilizer G α :=
    (Subgroup.closure_le _).2 fun c hc => MulAction.mem_stabilizer_iff.2 (conj_fix hc m0 hα)
  exact MulAction.mem_stabilizer_iff.1 (this hf)

theorem preFld : NormFunctor.C.PreFld := by
  intro K Y B l N hl hK hav
  have := hav.fin
  have pB : 0 < ∏ r ∈ B.filter Nat.Prime, r :=
    Finset.prod_pos fun r hr => (Finset.mem_filter.1 hr).2.pos
  obtain ⟨d, δ, dp, hdB, h7, hδ, -, t1, -⟩ := imagStep (tw_start (Y := Y) hK) _ pB
  obtain ⟨m₀, α, mp, hml, hα, hαo, t2, r2⟩ := realStep t1 (8 * l) (by have := hl.two_le; omega)
  obtain ⟨L, t3, le3, r3⟩ := tower N _ t2
  have hk1 : FiniteDimensional ℚ (Kd K δ) := t1.fd.1.fd
  have p1 : 0 < Module.finrank ℚ (Kd K δ) := Module.finrank_pos
  have hδL : δ ∈ L := le3 (le_quadraticCompositum (mem_Kd' (k := K)))
  have hαL : α ∈ L := le3 mem_Kd'
  refine ⟨L, IntermediateField.adjoin ℚ {δ}, IntermediateField.adjoin ℚ {α}, ⟨t3.fd, t3.chain, t3.disj⟩, t3.gal,
    ⟨⟨d, δ, dp.pos, hδ, rfl⟩, IntermediateField.adjoin_simple_le_iff.2 hδL, t3.fd.2.2,
      d, δ, h7, IntermediateField.mem_adjoin_simple_self ℚ δ, hδ⟩, ?_, ?_, adjoin_sqrt_le_kp mp.pos hα hαL, ?_, ?_⟩
  · have e := finrank_eq_two_mul_finrank_kp L t3.fd
    rw [r2] at r3
    have := Nat.lt_two_pow_self (n := N)
    have : 2 ^ N * 2 ≤ 2 ^ N * (2 * Module.finrank ℚ (Kd K δ)) := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  · intro P hP hB
    simp only [Off, not_forall, not_not] at hB
    obtain ⟨p, hpB, pp, hpP⟩ := hB
    have hδ' : δ ^ 2 = (((-d : ℤ)) : Qb) := by rw [hδ]; push_cast; ring
    have hpd : (p : ℤ) ∣ 1 - (-d : ℤ) := by
      have : p ∣ ∏ r ∈ B.filter Nat.Prime, r :=
        Finset.dvd_prod_of_mem (fun r => r) (Finset.mem_filter.2 ⟨hpB, pp⟩)
      have := (Int.natCast_dvd_natCast.2 this).trans hdB
      simpa [sub_neg_eq_add] using this
    exact decomposition_le_gal_adjoin_sqrt (-d : ℤ) pp hpP (by omega) hpd hδ'
  · have hb : α ∉ (⊥ : Fld) := fun h => hαo ((bot_le : (⊥ : Fld) ≤ Y ⊔ Kd K δ) h)
    have := finrank_Kd_eq_two_mul (L := ⊥) (.inl rfl) mp (by rw [hα]; simp) hb
    rwa [Kd, sup_bot_eq, IntermediateField.finrank_bot, mul_one] at this
  · intro P hP hlP
    have hα' : α ^ 2 = (((m₀ : ℤ)) : Qb) := by rw [hα]; simp
    have h8 : (8 : ℤ) ∣ 1 - (m₀ : ℤ) := Dvd.dvd.trans ⟨l, by push_cast; ring⟩ hml
    have hl' : (l : ℤ) ∣ 1 - (m₀ : ℤ) := Dvd.dvd.trans ⟨8, by push_cast; ring⟩ hml
    exact decomposition_le_gal_adjoin_sqrt (m₀ : ℤ) hl hlP h8 hl' hα'

end NormFunctor.PreliminaryFieldExistence
end
end
section

open NumberField
open scoped Classical
noncomputable section
namespace NormFunctor.PreliminaryFieldExtension
open CharactersWithLocalConditions AutomorphyLiftingStatement UnitarySimilitudeShimura.ImaginaryQuadraticFields₂

theorem fldUp : NormFunctor.C.FldUp := by
  intro L L' E₀ k₀ _ _ B l m S hl hlB hB hL hLL' hL' hbase hrank hsplit hk₀ hk2 hkl hS
  obtain ⟨un, -, ex, same, -, pm, -, -⟩ := TameTaylorWilesSystems.UnitaryDatumConstruction₂.dict L' hL'
  have base' : UnitarySimilitudeShimura.Base L' E₀ := ⟨hbase.iq, hbase.le.trans hLL',
    let ⟨m', x, h1, h2, h3⟩ := hbase.rq; ⟨m', x, h1, hLL' h2, h3⟩, hbase.two⟩
  have splw : ∀ (w : TameTaylorWilesSystems.Pl L') P, TameTaylorWilesSystems.Ov w P → ¬ Off B P → UnitarySimilitudeShimura.SplitE E₀ w := fun w P o hn => by
    obtain ⟨hP, rfl⟩ := (TameTaylorWilesSystems.UnitaryDatumConstruction₂.liesOver_iff_exists w P).1 o
    exact UnitarySimilitudeShimura.FromSplitPrimes.split_of_dec base'.iq base'.le hP (hsplit P hP hn)
  have ne : ∀ (w : TameTaylorWilesSystems.Pl L') P, TameTaylorWilesSystems.Ov w P → ¬ Off B P → conjPlace L' w ≠ w := fun w P o hn =>
    HilbertGaloisRepresentation.A.Y.split_ne (splw w P o hn)
  have kpm : PolarisedDeformation.kp L ≤ PolarisedDeformation.kp L' := inf_le_inf_right _ hLL'
  have r1 : Module.finrank ℚ (PolarisedDeformation.kp L) ≤ Module.finrank ℚ (PolarisedDeformation.kp L') := by
    have hd := Subgroup.index_dvd_of_le (Gal_anti kpm)
    rw [WeilDeligneTheory.gal_index, WeilDeligneTheory.gal_index] at hd
    have e := NormFunctor.PreliminaryFieldExistence.finrank_eq_two_mul_finrank_kp L' hL'
    have : 0 < Module.finrank ℚ L' := Module.finrank_pos
    exact Nat.le_of_dvd (by omega) hd
  have ck := DerivedPatching.FiniteDetectionOfClasses.card_complexPlaces_eq_finrank_realSubfield (F := L')
  refine ⟨hL', ⟨base', ⟨⟨un, fun w hw => ?_⟩, by omega, by omega⟩, fun w hw => ?_⟩,
    ⟨k₀, hk₀.trans kpm, hk2, hkl⟩, fun w hw => ?_⟩
  · obtain ⟨P, o⟩ := ex w
    have hP := o.1
    have hOff : Off B P := by
      by_contra h
      exact ne w P o h hw
    obtain ⟨p, pp, hpP⟩ := CharactersWithLocalConditions.exists_prime_under P
    have hp : (2 * m + 1) ^ 2 < p := by
      by_contra h
      exact hOff p (hB p (by omega) pp) pp hpP
    have := DworkFamily.CharacterTwistImage.prime_le_residueCard₂ (K := L') pp hP hpP
    rw [TameTaylorWilesSystems.S1.residueCard_eq_absNorm₁₀ o] at this
    have e : SymplecticTransfer.qv w = Ideal.absNorm w.asIdeal := rfl
    rw [e]
    have : (2 * m + 1) ^ 2 ≤ Ideal.absNorm w.asIdeal := by omega
    exact_mod_cast this
  · obtain ⟨P, o⟩ := ex w
    exact ne w P o fun h => h l hlB hl ((pm l w P o).2 hw)
  · obtain ⟨P, o⟩ := ex w
    have hn : ¬ Off B P := fun h => ((hS w P o).1 h) hw
    refine ⟨splw w P o hn, ?_⟩
    obtain ⟨P', o'⟩ := ex (UnitaryLift.cP w)
    obtain ⟨g, -, rfl⟩ := (same w _ P P' o o').2 (.inr rfl)
    by_contra hc
    apply hn
    intro p hp pp hpP
    have := Ideal.smul_mem_pointwise_smul g _ _ hpP
    have e : g • (p : Zb) = (p : Zb) := map_natCast (MulSemiringAction.toRingHom G Zb g) p
    exact (hS _ _ o').2 hc p hp pp (e ▸ this)

end NormFunctor.PreliminaryFieldExtension
end
end
section

namespace NormFunctor.C

theorem preFldM : NormFunctor.C.PreFld := NormFunctor.PreliminaryFieldExistence.preFld

theorem fldUpM : NormFunctor.C.FldUp := NormFunctor.PreliminaryFieldExtension.fldUp

end NormFunctor.C
end
