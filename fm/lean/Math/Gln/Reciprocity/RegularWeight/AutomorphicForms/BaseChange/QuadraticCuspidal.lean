import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GaloisDefinitions
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.Statement
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.DegreeShifting.LatticeMonomialCochains
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.CoboundaryAntisymmetrisation
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.GroupCohomology.PolynomialResolution
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.DegreeShifting.HeckeActionStatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.HeckeSystem
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.LevelChangeMap
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace QuadraticCuspidalBaseChange
open RegularReciprocity RegularReciprocity.St RegularReciprocity.World

variable {W : World}

theorem one_le_ip_self {k : Fld} (A : W.I k) (h : A ≠ 0) : 1 ≤ ip A A := by
  unfold ip
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero h
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [Multiset.map_cons, Multiset.sum_cons]
  have : 1 ≤ (a ::ₘ t).count a := Multiset.one_le_count_iff_mem.2 (Multiset.mem_cons_self a t)
  omega

theorem ip_singleton_eq_count {k : Fld} (π : W.C k) (B : W.I k) : ip ({π} : W.I k) B = B.count π := by
  simp [ip]

theorem rank_single {k : Fld} (π : W.C k) : rank ({π} : W.I k) = W.rk π := by
  simp [rank]

theorem infI_singleton {k : Fld} (π : W.C k) (j : Qb →+* ℂ) : isobaricInfinityType ({π} : W.I k) j = W.inf π j := by
  simp [isobaricInfinityType]

theorem eq_zero_of_rank (L : W.Laws) {k : Fld} (hk : Nice k) (A : W.I k) (h : rank A = 0) : A = 0 := by
  by_contra hA
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hA
  have h1 := (L.bas k hk a).1
  have h2 : W.rk a = 0 := (Multiset.sum_eq_zero_iff.1 h) _ (Multiset.mem_map_of_mem _ ha)
  omega

theorem conj_out {k K : Fld} (hq : ∀ a ∈ Gal k, ∀ b ∈ Gal k, a ∉ Gal K → b ∉ Gal K → a * b ∈ Gal K)
    {g x : AbsGaloisRat} (hg : g ∉ Gal K) (hx : x ∈ Gal k) (hgk : g ∈ Gal k) : x⁻¹ * g * x ∉ Gal K := by
  intro h
  by_cases hxK : x ∈ Gal K
  · apply hg
    have e : x * (x⁻¹ * g * x) * x⁻¹ = g := by group
    rw [← e]
    exact (Gal K).mul_mem ((Gal K).mul_mem hxK h) ((Gal K).inv_mem hxK)
  · have hxi : x⁻¹ ∉ Gal K := fun h' => hxK (by simpa using (Gal K).inv_mem h')
    have h1 : x⁻¹ * g ∈ Gal K := hq _ ((Gal k).inv_mem hx) _ hgk hxi hg
    apply hxK
    have e : (x⁻¹ * g)⁻¹ * (x⁻¹ * g * x) = x := by group
    rw [← e]
    exact (Gal K).mul_mem ((Gal K).inv_mem h1) h

theorem trace_induced_eq_zero_of_notMem_gal (B : Basic) {p : ℕ} [Fact p.Prime] {k K : Fld} (fK : IsFiniteOverRat K) (hle : k ≤ K)
    (hq : ∀ a ∈ Gal k, ∀ b ∈ Gal k, a ∉ Gal K → b ∉ Gal K → a * b ∈ Gal K) {m n : ℕ} {I : Type} [Fintype I] {x : I → AbsGaloisRat}
    {σ : Rep p m} {r : Rep p n} (hσ : IsRep K σ) (hr : IsRep k r) (hi : IsInd k K x σ r) {g : AbsGaloisRat} (hg : g ∈ Gal k)
    (hg' : g ∉ Gal K) : trc r g = 0 := by
  rw [((B.ind p m k K I x σ fK hle hσ).2 n r hr hi).2.1 g hg]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [if_neg (conj_out hq hg' (hi.1.1 i) hg)]

theorem cusp_step (B : Basic) (L : W.Laws) (C : W.Calc) {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)
    {k K : Fld} (hk : Nice k) (hK : Nice K) (hle : k ≤ K) (hi : (Gal K).relIndex (Gal k) = 2)
    (hq : ∀ a ∈ Gal k, ∀ b ∈ Gal k, a ∉ Gal K → b ∉ Gal K → a * b ∈ Gal K)
    (π : W.C k) {n : ℕ} (w : ℤ) (ρ : Rep p n) (hρ : IsRep k ρ) (hu : IsUnramifiedAlmostEverywhere k ρ) (hm : FrobeniusSatakeMatch ι {π} w ρ)
    {g : AbsGaloisRat} (hg : g ∈ Gal k) (hg' : g ∉ Gal K) (ht : trc ρ g ≠ 0) : ∃ π' : W.C K, IsBC {π} {π'} := by
  have fk : IsFiniteOverRat k := by obtain ⟨i, -⟩ := hk; infer_instance
  have fK : IsFiniteOverRat K := by obtain ⟨i, -⟩ := hK; infer_instance
  obtain ⟨A', hA'⟩ := L.bc k K hk hK hle {π}
  obtain ⟨Bi, hB⟩ := L.ai k K hk hK hle A'
  have e1 : ip A' A' = ip ({π} : W.I k) Bi := L.px2 k K hk hK hle {π} Bi A' A' hA' hB
  have rA : rank A' = W.rk π := by
    rw [((C.a k hk).2.2 K hK hle).1 {π} A' hA' |>.1, rank_single]
  have rB : rank Bi = rank A' * 2 := by rw [((C.a k hk).2.2 K hK hle).2 A' Bi hB, hi]
  have pos := (L.bas k hk π).1
  have hA0 : A' ≠ 0 := by
    rintro rfl
    simp [rank] at rA
    omega
  have hcnt : Bi.count π ≤ 1 := by
    by_contra hc
    push Not at hc
    obtain ⟨B₀, hB₀⟩ := Multiset.le_iff_exists_add.1 ((Multiset.le_count_iff_replicate_le).1 hc)
    have r0 : rank B₀ = 0 := by
      have : rank Bi = 2 * W.rk π + rank B₀ := by
        rw [hB₀]
        simp [rank]
        ring
      omega
    have e0 := eq_zero_of_rank L hk B₀ r0
    rw [e0, add_zero] at hB₀
    have oK := (B.ops p n k ρ fk hρ).2.2.2.2.2 K fK hle
    have hρK := oK.1
    have huK := oK.2.2.2.1 hu
    have hmK : FrobeniusSatakeMatch ι A' w ρ := (((C.m k hk p ι n {π} w ρ hρ hu).2 hm).2.2.2.1 K A' hK hle).1 hA'
    obtain ⟨r, x, hx⟩ := ((B.gal.1 k K).2.2.2 fK hle).2.1
    obtain ⟨rr, hrr, hind⟩ := (B.ind p n k K (Fin r) x ρ fK hle hρK).1 hx
    have hurr : IsUnramifiedAlmostEverywhere k rr := (((B.ind p n k K (Fin r) x ρ fK hle hρK).2 _ rr hrr hind).2.2.2.1).1 huK
    have hmB : FrobeniusSatakeMatch ι Bi w rr :=
      (((C.m K hK p ι n A' w ρ hρK huK).2 hmK).2.2.2.2.2.2.2.2.1 k (Fin r) x _ rr Bi hk hle hrr hind).1 hB
    have hS := (C.s k hk p ι _ w rr (Fin 2) (fun _ => n) (fun _ => ρ) (fun _ => ({π} : W.I k)) hrr hurr
      (fun _ => ⟨hρ, hu, hm⟩)).1
    have e2 : (∑ _i : Fin 2, ({π} : W.I k)) = Bi := by
      rw [hB₀, Fin.sum_univ_two]
      rfl
    rw [e2] at hS
    have h3 := hS hmB g hg
    rw [Fin.sum_univ_two, trace_induced_eq_zero_of_notMem_gal B fK hle hq hρK hrr hind hg hg'] at h3
    apply ht
    have h4 : (2 : Ql p) * trc ρ g = 0 := by rw [two_mul]; exact h3.symm
    exact (mul_eq_zero.1 h4).resolve_left two_ne_zero
  have e3 : ip A' A' = 1 := by
    have := one_le_ip_self A' hA0
    rw [e1, ip_singleton_eq_count] at this ⊢
    omega
  obtain ⟨π', hπ'⟩ := ((C.a K hK).1 A').2.2.1 hA0 e3
  exact ⟨π', hπ' ▸ hA'⟩

theorem exists_nz (B : Basic) {p n : ℕ} [Fact p.Prime] {k : Fld} (fk : IsFiniteOverRat k) (ρ : Rep p n) (hρ : IsRep k ρ) (hn : 0 < n) :
    ∃ Y : Fld, IsFiniteOverRat Y ∧ (Gal Y).Normal ∧ ∀ g ∈ Gal k, g ∈ Gal Y → trc ρ g ≠ 0 := by
  have hopen : IsOpen (Gal k : Set AbsGaloisRat) := (B.gal.2.1 k fk).1
  have h1 : ρ 1 = 1 := by
    have e := hρ.1 1 (Gal k).one_mem 1 (Gal k).one_mem
    rw [one_mul] at e
    have := congrArg (fun x => (ρ 1)⁻¹ * x) e
    simpa using this.symm
  have ht1 : trc ρ 1 ≠ 0 := by
    simp only [trc, h1, Units.val_one, Matrix.trace_one, Fintype.card_fin]
    exact_mod_cast hn.ne'
  have hc : ContinuousOn (fun g => trc ρ g) (Gal k) := (continuous_id.matrix_trace).comp_continuousOn hρ.2
  have hca : ContinuousAt (fun g => trc ρ g) 1 := hc.continuousAt (hopen.mem_nhds (Gal k).one_mem)
  have hs : {g : AbsGaloisRat | g ∈ Gal k ∧ trc ρ g ≠ 0} ∈ nhds (1 : AbsGaloisRat) :=
    Filter.inter_mem (hopen.mem_nhds (Gal k).one_mem) (hca.eventually_ne ht1)
  obtain ⟨E, fE, nE, hE⟩ := (krullTopology_mem_nhds_one_iff_of_normal ℚ Qb _).1 hs
  have : IsGalois ℚ E := isGalois_iff.mpr ⟨inferInstance, nE⟩
  exact ⟨E, fE, @IsGalois.fixingSubgroup_normal_of_isGalois _ _ _ _ _ E _ this, fun g _ hg => (hE hg).2⟩

end QuadraticCuspidalBaseChange
end NonPolarizableAndCovers
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace QuadraticTowerStep
open RegularReciprocity RegularReciprocity.St RegularReciprocity.World

variable {W : World}

theorem nice_of (k : Fld) [NumberField k] [IsCMField k] : Nice k := ⟨inferInstance, Or.inr inferInstance⟩

theorem zmod_two_mul : ∀ x y : Multiplicative (ZMod 2), x ≠ 1 → y ≠ 1 → x * y = 1 := by decide

theorem quad_of {k k' : Fld} [NumberField k] [NumberField k'] {s : AbsGaloisRat} {σ : k' ≃+* k'} {η : AutomorphicRepresentationsGL.Hecke k}
    (c : AutomorphicRepresentationsGL.CycExt k k' 2 s σ η) : (∀ a ∈ Gal k, ∀ b ∈ Gal k, a ∉ Gal k' → b ∉ Gal k' → a * b ∈ Gal k') ∧
      s ∈ Gal k ∧ s ∉ Gal k' := by
  obtain ⟨ξ, h1, h2⟩ := c.hom
  refine ⟨fun a ha b hb na nb => ?_, c.mem, fun hs => ?_⟩
  · have ea : ξ ⟨a, ha⟩ ≠ 1 := fun e => na ((h1 _).1 e)
    have eb : ξ ⟨b, hb⟩ ≠ 1 := fun e => nb ((h1 _).1 e)
    have := zmod_two_mul _ _ ea eb
    rw [← map_mul] at this
    exact (h1 ⟨a * b, (Gal k).mul_mem ha hb⟩).1 this
  · have := (h1 ⟨s, c.mem⟩).2 hs
    rw [h2] at this
    exact absurd this (by decide)

theorem step (B : Basic) (L : W.Laws) (C : W.Calc) {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)
    {F k k' : Fld} [NumberField F] [IsCMField F] [NumberField k] [IsCMField k] [NumberField k'] [IsCMField k']
    {R T : Finset ℕ} {Y : Fld} {e : ℤ} {m : ℕ} {δ : Qb} {η : AutomorphicRepresentationsGL.Hecke k}
    (q : UnitaryTraceFormula.IsQuadraticStep k R T (Y ⊔ k) e k' m δ η) (hFk : F ≤ k) (π : W.C F) (πk : W.C k) (hbc : IsBC {π} {πk}) (w : ℤ)
    (ρ : Rep p n) (hρ : IsRep F ρ) (hu : IsUnramifiedAlmostEverywhere F ρ) (hm : FrobeniusSatakeMatch ι {π} w ρ)
    (hY : ∀ g ∈ Gal k, g ∈ Gal Y → trc ρ g ≠ 0) : ∃ πk' : W.C k', IsBC {π} {πk'} := by
  have hF := nice_of F
  have hk := nice_of k
  have hk' := nice_of k'
  obtain ⟨s, σ, c⟩ := q.cyc
  have hkk' : k ≤ k' := c.le
  obtain ⟨hq, hs, hs'⟩ := quad_of c
  have oK := (B.ops p n F ρ inferInstance hρ).2.2.2.2.2 k inferInstance hFk
  have hmk : FrobeniusSatakeMatch ι {πk} w ρ := (((C.m F hF p ι n {π} w ρ hρ hu).2 hm).2.2.2.1 k {πk} hk hFk).1 hbc
  obtain ⟨h, hh, hx⟩ := q.dis s hs
  have hgk : h⁻¹ * s ∈ Gal k := (Gal k).mul_mem ((Gal k).inv_mem (CharactersWithLocalConditions.Gal_anti hkk' hh)) hs
  have hgk' : h⁻¹ * s ∉ Gal k' := fun e => hs' (by
    have := (Gal k').mul_mem hh e
    simpa using this)
  have hgY : h⁻¹ * s ∈ Gal Y := CharactersWithLocalConditions.Gal_anti le_sup_left hx
  obtain ⟨πk', hπ⟩ := QuadraticCuspidalBaseChange.cusp_step B L C ι hk hk' hkk' q.idx hq πk w ρ oK.1 (oK.2.2.2.1 hu) hmk hgk hgk'
    (hY _ hgk hgY)
  exact ⟨πk', (((C.a F hF).2.2 k hk hFk).1 {π} {πk} hbc).2.2 k' {πk'} hk' hkk' |>.1 hπ⟩

end QuadraticTowerStep
end NonPolarizableAndCovers
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace QuadraticTowerIteration
open DworkFamily.St (Fld AbsGaloisRat Zb Qb Gal Rep Ql IsRep)
open RegularReciprocity RegularReciprocity.St RegularReciprocity.World

variable {W : World}

structure TowerFieldState (W : World) (p : ℕ) {F : Fld} (π : W.C F) (T : Finset ℕ) (M : ℕ) (k E₀ : Fld) [NumberField k] [IsCMField k] :
    Prop where
  le : F ≤ k
  bc : ∃ πk : W.C k, IsBC {π} {πk}
  sp : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → AutomorphyLiftingStatement.loc F Q ≤ Gal k
  gd : UnitaryTraceFormula.Gd k E₀ M p
  ts : ∀ l ∈ T, l.Prime → ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → CharactersWithLocalConditions.Dec Q ≤ Gal E₀

theorem isBC_singleton_refl (B : Basic) {F : Fld} (fF : IsFiniteOverRat F) (π : W.C F) : IsBC ({π} : W.I F) {π} := by
  refine ⟨∅, fun P hP _ => ?_⟩
  have h0 := ((B.frob F fF).1 P hP).2.2.1
  show satI _ P = _
  rw [Nat.div_self h0]
  simp

theorem galOver {k Y : Fld} (nY : (Gal Y).Normal) : CharactersWithLocalConditions.GalOver k (Y ⊔ k) := by
  refine ⟨le_sup_right, fun g hg h hh => ?_⟩
  have e : CharactersWithLocalConditions.Gal (Y ⊔ k) = CharactersWithLocalConditions.Gal Y ⊓ CharactersWithLocalConditions.Gal k := IntermediateField.fixingSubgroup_sup
  rw [e] at hh ⊢
  exact ⟨nY.conj_mem h hh.1 g, (CharactersWithLocalConditions.Gal k).mul_mem ((CharactersWithLocalConditions.Gal k).mul_mem hg hh.2) ((CharactersWithLocalConditions.Gal k).inv_mem hg)⟩

variable (B : Basic) (L : W.Laws) (C : W.Calc) (hQF : UnitaryTraceFormula.QuadraticStepExistence) {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)
  {F : Fld} [NumberField F] [IsCMField F] {π : W.C F} {T : Finset ℕ} {M : ℕ} (w : ℤ) (ρ : Rep p n)
  (hρ : IsRep F ρ) (hu : IsUnramifiedAlmostEverywhere F ρ) (hm : FrobeniusSatakeMatch ι {π} w ρ) {Y : Fld} (fY : IsFiniteOverRat Y) (nY : (Gal Y).Normal)
  (hY : ∀ g ∈ Gal F, g ∈ Gal Y → trc ρ g ≠ 0)
include B L C hQF hρ hu hm fY nY hY

theorem real_step {k E₀ : Fld} [NumberField k] [IsCMField k] (S : TowerFieldState W p π T M k E₀) :
    ∃ (k' : Fld) (_ : NumberField k') (_ : IsCMField k'), TowerFieldState W p π T M k' E₀ ∧
      Module.finrank ℚ k' = 2 * Module.finrank ℚ k ∧ (∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ k' ∧ x ^ 2 = m) := by
  have := fY
  obtain ⟨πk, hbc⟩ := S.bc
  obtain ⟨k', i1, i2, m, δ, η, q, hU⟩ := (hQF k).1 {p} ∅ (Y ⊔ k) inferInstance (galOver nY) S.gd.unr
  obtain ⟨s, σ, c⟩ := q.cyc
  have hkk' : k ≤ k' := c.le
  obtain ⟨πk', hπ⟩ := QuadraticTowerStep.step B L C ι q S.le π πk hbc w ρ hρ hu hm
    (fun g hg hgY => hY g (CharactersWithLocalConditions.Gal_anti S.le hg) hgY)
  refine ⟨k', i1, i2, ⟨S.le.trans hkk', ⟨πk', hπ⟩, fun Q hQ hp => ?_,
    ⟨S.gd.iq, S.gd.le.trans hkk', S.gd.two, hU, S.gd.spl⟩, S.ts⟩, q.deg,
    ⟨m, δ, q.pr.1.prime.irreducible.not_isSquare, q.mem, by have := q.sq; simpa using this⟩⟩
  intro g hg
  exact q.at' Q (q.spl p (by simp) Fact.out Q hQ hp) ⟨hg.1, S.sp Q hQ hp hg⟩

theorem start :
    ∃ (k' : Fld) (_ : NumberField k') (_ : IsCMField k') (E₀ : Fld), TowerFieldState W p π T M k' E₀ := by
  have := fY
  obtain ⟨R₀, hR₀⟩ := (hQF F).2
  obtain ⟨k', i1, i2, m, δ, η, q, h7, hU⟩ := hR₀ (R₀ ∪ insert p (Finset.range (M + 4)) ∪ T) ∅ (Y ⊔ F)
    (by intro x hx; simp [hx]) inferInstance (galOver nY)
  obtain ⟨s, σ, c⟩ := q.cyc
  have hle : F ≤ k' := c.le
  obtain ⟨π', hπ⟩ := QuadraticTowerStep.step B L C ι q le_rfl π π (isBC_singleton_refl B inferInstance π) w ρ hρ hu hm hY
  have hm0 : 0 < m := q.pr.1.pos
  have hsq : δ ^ 2 = -(m : Qb) := by have := q.sq; simpa using this
  have hE0 : IntermediateField.adjoin ℚ {δ} ≤ k' := IntermediateField.adjoin_le_iff.2 (by
    intro x hx; rw [Set.mem_singleton_iff.1 hx]; exact q.mem)
  have iq : AutomorphyLiftingStatement.ImaginaryQuadratic (IntermediateField.adjoin ℚ {δ}) := ⟨m, δ, hm0, hsq, rfl⟩
  refine ⟨k', i1, i2, _, ⟨hle, ⟨π', hπ⟩, fun Q hQ hp => ?_,
    ⟨iq, hE0, ⟨m, δ, h7, IntermediateField.mem_adjoin_simple_self ℚ δ, hsq⟩, hU, ?_⟩, ?_⟩⟩
  · exact q.at' Q (q.spl p (by simp) Fact.out Q hQ hp)
  · intro l hl hor Q hQ' hlQ
    refine q.spl l ?_ hl Q hQ' hlQ
    rcases hor with h | h
    · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_range]
      left; right; right; omega
    · simp [h]
  · intro l hl hlp Q hQ hlQ
    exact q.spl l (by simp [hl]) hlp Q hQ hlQ

theorem iter {E₀ : Fld} (j : ℕ) : ∀ {k : Fld} [NumberField k] [IsCMField k], TowerFieldState W p π T M k E₀ →
    ∃ (k' : Fld) (_ : NumberField k') (_ : IsCMField k'), TowerFieldState W p π T M k' E₀ ∧
      2 ^ (j + 1) * Module.finrank ℚ k ≤ Module.finrank ℚ k' ∧
      (∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ k' ∧ x ^ 2 = m) := by
  induction j with
  | zero =>
    intro k _ _ S
    obtain ⟨k', i1, i2, S', d, rq⟩ := real_step B L C hQF ι w ρ hρ hu hm fY nY hY S
    exact ⟨k', i1, i2, S', by rw [d]; norm_num, rq⟩
  | succ j ih =>
    intro k _ _ S
    obtain ⟨k', i1, i2, S', d, -⟩ := ih S
    obtain ⟨k'', j1, j2, S'', d', rq⟩ := real_step B L C hQF ι w ρ hρ hu hm fY nY hY S'
    refine ⟨k'', j1, j2, S'', ?_, rq⟩
    rw [d', pow_succ]
    calc 2 ^ (j + 1) * 2 * Module.finrank ℚ k = 2 * (2 ^ (j + 1) * Module.finrank ℚ k) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 d

end QuadraticTowerIteration
end NonPolarizableAndCovers
end
end
section
open scoped Classical Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J.KernelCocycleTwist
open WeightedShifting.AlternatingMapExtension

section crossed
variable {Λ Γ Q : Type} [CommRing Λ] [Group Γ] [Group Q] (π : Γ →* Q) {R : ℕ} (y : Γ → Fin R → Λ)
  (A : Q →* Matrix (Fin R) (Fin R) Λ) (hy : ∀ g h, y (g * h) = y g + A (π g) *ᵥ y h)
include hy

theorem y_one : y 1 = 0 := by
  have h := hy 1 1
  rw [mul_one, map_one, map_one, Matrix.one_mulVec] at h
  exact left_eq_add.1 h

theorem y_ker_mul (a : Γ) (ha : a ∈ π.ker) (c : Γ) : y (a * c) = y a + y c := by
  rw [hy, MonoidHom.mem_ker.1 ha, map_one, Matrix.one_mulVec]

theorem y_conj (γ n : Γ) (hn : n ∈ π.ker) : y (γ⁻¹ * n * γ) = A (π γ)⁻¹ *ᵥ y n := by
  have h0 : y γ⁻¹ + A (π γ)⁻¹ *ᵥ y γ = 0 := by
    have := hy γ⁻¹ γ
    rw [inv_mul_cancel, y_one π y A hy, map_inv] at this
    exact this.symm
  rw [mul_assoc, hy, y_ker_mul π y A hy n hn, Matrix.mulVec_add, map_inv]
  calc y γ⁻¹ + (A (π γ)⁻¹ *ᵥ y n + A (π γ)⁻¹ *ᵥ y γ)
      = A (π γ)⁻¹ *ᵥ y n + (y γ⁻¹ + A (π γ)⁻¹ *ᵥ y γ) := by abel
    _ = A (π γ)⁻¹ *ᵥ y n := by rw [h0, add_zero]

end crossed

section alt
variable {Λ M : Type} [CommRing Λ] [AddCommGroup M] [Module Λ M] {R b : ℕ}

def twC (A' : Matrix (Fin R) (Fin R) Λ) (g : (Fin b → Fin R) → M) (E' : Fin b → Fin R) : M :=
  ∑ E ∈ strictMonoTuples b R, (A'.submatrix E E').det • g E

theorem altF_mulVec_eq_altF_twC (A' : Matrix (Fin R) (Fin R) Λ) (g : (Fin b → Fin R) → M) (u : Fin b → Fin R → Λ) :
    alternatingOfStrictMonoValues g (fun i => A' *ᵥ u i) = alternatingOfStrictMonoValues (twC A' g) u := by
  let Ψ : (Fin R → Λ) [⋀^Fin b]→ₗ[Λ] M := (alternatingOfStrictMonoValues g).compLinearMap (Matrix.mulVecLin A')
  have h1 : alternatingOfStrictMonoValues g (fun i => A' *ᵥ u i) = Ψ u := rfl
  have h2 : (fun E => Ψ (fun i => Pi.single (E i) 1)) = twC A' g := by
    funext E'
    show alternatingOfStrictMonoValues g (fun i => A' *ᵥ Pi.single (E' i) 1) = _
    rw [alternatingOfStrictMonoValues_apply]
    refine Finset.sum_congr rfl fun E _ => ?_
    congr 1
    rw [← Matrix.det_transpose]
    congr 1
    ext i j
    simp
  rw [h1, ← alternatingOfStrictMonoValues_eq_self Ψ, h2]

end alt
end NonPolarizableAndCovers.J.KernelCocycleTwist
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J.CohomologyClassDetection
open WeightedShifting WeightedShifting.AlternatingMapExtension WeightedShifting.LatticeMonomialCochains
variable {Γ Λ V : Type} [Group Γ] [CommRing Λ] [AddCommGroup V] [Module Λ V] {R b : ℕ}

theorem detect (H : Subgroup Γ) (y : Γ → Fin R → Λ) (hH : ∃ N₀ ≤ H, ArithmeticGroupCohomology.IsLatticeSubgroup Λ N₀ y) (hmb : HasMonomialCohomologyBasis Λ H y)
    (z : (Fin b → H) → V) (hz : ArithmeticGroupCohomology.IsCoc (Rep.trivial Λ H V) b z) (h : (Fin b → Fin R) → V)
    (halt : ∀ n : Fin b → H, ∑ σ : Equiv.Perm (Fin b), (σ.sign : ℤ) • z (fun i => n (σ i)) = alternatingOfStrictMonoValues h (fun i => y (n i))) :
    ArithmeticGroupCohomology.IsCob (Rep.trivial Λ H V) b (z - cf H y h) := by
  obtain ⟨N₀, hle, r, e, B, hB⟩ := hH
  obtain ⟨f, hf⟩ := (hmb V b).2 z hz
  have hcf : (fun γ : Fin b → H => ∑ e ∈ Finset.univ.filter (fun e : Fin b → Fin R => StrictMono e),
      mono y e (fun i => (γ i).1) • f e) = cf H y f := rfl
  rw [hcf] at hf
  let φ₀ : Multiplicative (Fin r → ℤ) →* H := (Subgroup.inclusion hle).comp e.toMonoidHom
  have hp := (ArithmeticGroupCohomology.InitialProductCocycle.pull (Λ := Λ) φ₀ b _).2 hf
  have key : ∀ v : Fin b → Fin r → ℤ, alternatingOfStrictMonoValues f (fun i => y (φ₀ (Multiplicative.ofAdd (v i)))) =
      alternatingOfStrictMonoValues h (fun i => y (φ₀ (Multiplicative.ofAdd (v i)))) := by
    intro v
    have h0 := ArithmeticGroupCohomology.AntisymmetrizedCoboundary.antisymmetrize_eq_zero_of_isCob _ hp (fun i => Multiplicative.ofAdd (v i))
    unfold ArithmeticGroupCohomology.AntisymmetrizedCoboundary.antisymmetrize at h0
    simp only [Pi.sub_apply, smul_sub, Finset.sum_sub_distrib, sub_eq_zero, Function.comp_def] at h0
    rw [← alternating_sum_monomialCochain H y f (fun i => φ₀ (Multiplicative.ofAdd (v i))),
      ← halt (fun i => φ₀ (Multiplicative.ofAdd (v i)))]
    exact h0.symm
  have hA : alternatingOfStrictMonoValues f = alternatingOfStrictMonoValues h := B.ext_alternating fun w _ => by
    have := key (fun j => Pi.single (w j) 1)
    simpa [φ₀, ← hB] using this
  have hfh : cf H y f = cf H y h := by
    funext γ
    refine Finset.sum_congr rfl fun E hE => ?_
    have hE' := (Finset.mem_filter.1 hE).2
    rw [← alternatingOfStrictMonoValues_single (Λ := Λ) f E hE', ← alternatingOfStrictMonoValues_single (Λ := Λ) h E hE', hA]
  rwa [hfh] at hf

end NonPolarizableAndCovers.J.CohomologyClassDetection
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level)
open AutomorphicCohomology (coefficientCohomology coefficientModule)
open WeightedShifting (Kills)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace NonPolarizableAndCovers.J.SplitAnnihilationAdditivity
section add
variable {T Γ : Type} [CommRing T] [Group Γ]

theorem map_add' {A B : Rep T Γ} (f g : A ⟶ B) (n : ℕ) :
    groupCohomology.map (MonoidHom.id Γ) (f + g) n =
      groupCohomology.map (MonoidHom.id Γ) f n + groupCohomology.map (MonoidHom.id Γ) g n := by
  have h := (groupCohomology.cochainsFunctor T Γ).map_add (f := f) (g := g)
  simp only [groupCohomology.cochainsFunctor_map] at h
  rw [groupCohomology.map, groupCohomology.map, groupCohomology.map, h, HomologicalComplex.homologyMap_add]

theorem map_zero' (A B : Rep T Γ) (n : ℕ) : groupCohomology.map (MonoidHom.id Γ) (0 : A ⟶ B) n = 0 := by
  have h := (groupCohomology.functor T Γ n).map_zero A B
  simpa only [groupCohomology.functor_map] using h

theorem groupCohomology_map_finset_sum {A B : Rep T Γ} {J : Type} (s : Finset J) (f : J → (A ⟶ B)) (n : ℕ) (w : groupCohomology A n) :
    (groupCohomology.map (MonoidHom.id Γ) (∑ i ∈ s, f i) n).hom w =
      ∑ i ∈ s, (groupCohomology.map (MonoidHom.id Γ) (f i) n).hom w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [map_zero']
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, map_add', ModuleCat.hom_add, LinearMap.add_apply, ih]
end add
section split
variable {S T 𝒢 Γ N : Type} [CommRing S] [CommRing T] [Algebra S T] [Group 𝒢] [Group Γ] [AddCommGroup N] [Module S N]
  {L : Level S 𝒢}

theorem fn_sum (a : L.Act T) {J : Type} (s : Finset J) (F : J → ArithmeticGroupCohomology.Fn a N) (g : 𝒢) :
    (∑ i ∈ s, F i).val g = ∑ i ∈ s, (F i).val g := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, ← ih]; rfl

theorem fn_smul (a : L.Act T) (c : S) (F : ArithmeticGroupCohomology.Fn a N) (g : 𝒢) : (algebraMap S T c • F).val g = c • F.val g := by
  rw [algebraMap_smul]; rfl

theorem kill_split (a : L.Act T) (ι : Γ →* 𝒢) {J : Type} [Fintype J] {M : J → Type} [∀ i, AddCommGroup (M i)]
    [∀ i, Module S (M i)] (ρ : Representation S Γ N) (σ : ∀ i, Representation S Γ (M i)) (x : ∀ i, N →ₗ[S] M i)
    (y : ∀ i, M i →ₗ[S] N) (hx : ∀ i γ v, x i (ρ γ v) = σ i γ (x i v)) (hy : ∀ i γ v, y i (σ i γ v) = ρ γ (y i v))
    (c : S) (hs : ∀ v, ∑ i, y i (x i v) = c • v) (I : Ideal T) (n : ℕ) (hk : ∀ i, Kills I (coefficientCohomology a (σ i) ι n)) :
    ∀ t ∈ I, ∀ z : coefficientCohomology a ρ ι n, (algebraMap S T c * t) • z = 0 := by
  intro t ht z
  let X := fun i => AutomorphicCohomology.FunctionModuleMaps.fnHom a ι ρ (σ i) (x i) (hx i)
  let Y := fun i => AutomorphicCohomology.FunctionModuleMaps.fnHom a ι (σ i) ρ (y i) (hy i)
  have hsc : ∀ v, (∑ i, X i ≫ Y i).hom v = algebraMap S T c • v := by
    intro v
    rw [Rep.sum_hom, Representation.IntertwiningMap.sum_apply]
    refine ArithmeticGroupCohomology.Fn.ext (a := a) fun g => ?_
    rw [fn_sum, fn_smul, ← hs]
    rfl
  have key := AutomorphicCohomology.FunctionModuleMaps.mapSmul (coefficientModule a ρ ι) (∑ i, X i ≫ Y i) (algebraMap S T c) hsc n (t • z)
  rw [mul_smul, ← key, groupCohomology_map_finset_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [groupCohomology.map_id_comp, ModuleCat.hom_comp, LinearMap.comp_apply, map_smul, hk i t ht, map_zero]
end split
end NonPolarizableAndCovers.J.SplitAnnihilationAdditivity
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level)
open AutomorphicCohomology (coefficientCohomology coefficientModule)
open WeightedShifting (Kills)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace NonPolarizableAndCovers.J.ShortExactAnnihilation
open AutomorphicCohomology.FunctionModuleMaps
section ses
variable {T Γ : Type} [CommRing T] [Group Γ]

theorem kills_mul_of_shortExact {X : ShortComplex (Rep T Γ)} (hX : X.ShortExact) (n : ℕ) (A B : Ideal T)
    (hA : Kills A (groupCohomology X.X₁ n)) (hB : Kills B (groupCohomology X.X₃ n)) : Kills (A * B) (groupCohomology X.X₂ n) := by
  intro u hu z
  refine Submodule.mul_induction_on (C := fun u => u • z = 0) hu ?_ ?_
  · intro s hs t ht
    have hS := groupCohomology.mapShortComplex₂_exact hX n
    rw [ShortComplex.moduleCat_exact_iff] at hS
    obtain ⟨w, hw⟩ := hS (t • z) (by
      show (groupCohomology.map (MonoidHom.id Γ) X.g n).hom (t • z) = 0
      rw [map_smul]; exact hB t ht _)
    rw [mul_smul, ← hw]
    show s • (groupCohomology.map (MonoidHom.id Γ) X.f n).hom w = 0
    rw [← map_smul, hA s hs, map_zero]
  · intro u v hu hv
    rw [add_smul, hu, hv, add_zero]

theorem kill_sub (M : Rep T Γ) (hM : ∀ v w : M.V, v = w) (n : ℕ) : Kills (⊤ : Ideal T) (groupCohomology M n) := by
  intro t _ x
  have h := mapSmul M (𝟙 M) 0 (fun v => hM _ _) n x
  rw [groupCohomology.map_id, zero_smul] at h
  have h' : x = 0 := h
  rw [h', smul_zero]
end ses

section fn
variable {S T 𝒢 Γ N N' N'' : Type} [CommRing S] [CommRing T] [Algebra S T] [Group 𝒢] [Group Γ] [AddCommGroup N] [Module S N]
  [AddCommGroup N'] [Module S N'] [AddCommGroup N''] [Module S N''] {L : Level S 𝒢}

theorem comp_zero (a : L.Act T) (ι : Γ →* 𝒢) (ρ : Representation S Γ N) (ρ' : Representation S Γ N')
    (ρ'' : Representation S Γ N'') (f : N →ₗ[S] N') (g : N' →ₗ[S] N'') (hf : ∀ γ x, f (ρ γ x) = ρ' γ (f x))
    (hg : ∀ γ x, g (ρ' γ x) = ρ'' γ (g x)) (w : ∀ x, g (f x) = 0) :
    fnHom a ι ρ ρ' f hf ≫ fnHom a ι ρ' ρ'' g hg = 0 := by
  ext F
  exact ArithmeticGroupCohomology.Fn.ext (a := a) fun x => w _

theorem shortExact_coefficients_of_split (a : L.Act T) (ι : Γ →* 𝒢) (ρ : Representation S Γ N) (ρ' : Representation S Γ N')
    (ρ'' : Representation S Γ N'') (f : N →ₗ[S] N') (g : N' →ₗ[S] N'') (hf : ∀ γ x, f (ρ γ x) = ρ' γ (f x))
    (hg : ∀ γ x, g (ρ' γ x) = ρ'' γ (g x)) (w : ∀ x, g (f x) = 0) (r : N' →ₗ[S] N) (s : N'' →ₗ[S] N')
    (hrf : ∀ x, r (f x) = x) (hgs : ∀ x, g (s x) = x) (hsum : ∀ x, f (r x) + s (g x) = x) :
    (ShortComplex.mk _ _ (comp_zero a ι ρ ρ' ρ'' f g hf hg w)).ShortExact := by
  have key : ∀ v : N', g v = 0 → f (r v) = v := fun v hv => by
    have := hsum v
    rwa [hv, map_zero, add_zero] at this
  refine AutomorphicCohomology.FunctionModuleExactness.shortExact_of _ (fun F F' h => ArithmeticGroupCohomology.Fn.ext (a := a) fun x => ?_) (fun F hF => ?_) (fun F => ?_)
  · have h1 : f (F.val x) = f (F'.val x) := congrArg (fun E : ArithmeticGroupCohomology.Fn a N' => E.val x) h
    have h2 := congrArg r h1
    rwa [hrf, hrf] at h2
  · refine ⟨AutomorphicCohomology.FunctionModuleMaps.fnLin (T := T) a r F, ArithmeticGroupCohomology.Fn.ext (a := a) fun x => ?_⟩
    have h0 : g ((F : ArithmeticGroupCohomology.Fn a N').val x) = 0 := congrArg (fun E : ArithmeticGroupCohomology.Fn a N'' => E.val x) hF
    exact key _ h0
  · exact ⟨AutomorphicCohomology.FunctionModuleMaps.fnLin (T := T) a s F, ArithmeticGroupCohomology.Fn.ext (a := a) fun x => hgs ((F : ArithmeticGroupCohomology.Fn a N'').val x)⟩
end fn
end NonPolarizableAndCovers.J.ShortExactAnnihilation
end
end
section
open CategoryTheory groupCohomology
open ArithmeticGroupCohomology (Level Fn transl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace FunctionMultiplicationTransfer
variable {S 𝒢 T : Type} [CommRing S] [Group 𝒢] [CommRing T] [Algebra S T] {N : Type} [AddCommGroup N] [Module S N]
def mulFn (L : Level S 𝒢) (a : L.Act T) (ν : 𝒢 →* Sˣ) (hν : ∀ u ∈ L.K, ν u = 1) : Fn a N →+ Fn a N where
  toFun f := ⟨fun g => (ν g : S) • f.val g, fun k g => by
    show (ν (g * k) : S) • f.val (g * k) = _ • (ν g : S) • f.val g
    rw [map_mul, hν k.1 k.2, mul_one, smul_comm]
    exact congrArg _ (f.2 k g)⟩
  map_zero' := Fn.ext fun g => smul_zero _
  map_add' f f' := Fn.ext fun g => smul_add _ (f.val g) (f'.val g)
theorem mulFn_val (L : Level S 𝒢) (a : L.Act T) (ν : 𝒢 →* Sˣ) (hν : ∀ u ∈ L.K, ν u = 1) (f : Fn a N) (g : 𝒢) :
    (mulFn L a ν hν f).val g = (ν g : S) • f.val g := rfl
theorem mulFn_inv (L : Level S 𝒢) (a : L.Act T) (ν : 𝒢 →* Sˣ) (hν : ∀ u ∈ L.K, ν u = 1)
    (hν' : ∀ u ∈ L.K, ν⁻¹ u = 1) (f : Fn a N) : mulFn L a ν⁻¹ hν' (mulFn L a ν hν f) = f :=
  Fn.ext fun g => by
    rw [mulFn_val, mulFn_val, smul_smul, MonoidHom.inv_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
theorem mulFn_smul (L : Level S 𝒢) (a : L.Act T) (ν : 𝒢 →* Sˣ) (hν : ∀ u ∈ L.K, ν u = 1) (s t : T)
    (h : AutomorphicCohomology.CharacterTwistCohomology.twist ν⁻¹ (a.op s) - a.op t ∈ L.ideal) (f : Fn a N) :
    mulFn L a ν hν (s • f) = t • mulFn L a ν hν f := Fn.ext fun g => by
  rw [mulFn_val, Fn.smul_val, Fn.smul_val, ← AutomorphicCohomology.CharacterTwistCohomology.transl_twist]
  exact congrFun (Level.Act.congr N h (mulFn L a ν hν f).2) g
theorem mulFn_rho {Γ : Type} [Group Γ] (L : Level S 𝒢) (a : L.Act T) (ν : 𝒢 →* Sˣ) (hν : ∀ u ∈ L.K, ν u = 1)
    (ρ : Representation S Γ N) (ι : Γ →* 𝒢) (h1 : ∀ γ, ν (ι γ) = 1) (γ : Γ) (f : Fn a N) :
    mulFn L a ν hν (AutomorphicCohomology.coefficientRepresentation a ρ ι γ f) = AutomorphicCohomology.coefficientRepresentation a ρ ι γ (mulFn L a ν hν f) := Fn.ext fun g => by
  show (ν g : S) • ρ γ (f.val ((ι γ)⁻¹ * g)) = ρ γ ((ν ((ι γ)⁻¹ * g) : S) • f.val ((ι γ)⁻¹ * g))
  rw [map_smul, map_mul, map_inv, h1, inv_one, one_mul]
def idMor {Γ Y : Type} [Group Γ] [MulAction Γ Y] (𝒜 : IntegralDuality.InvariantDownwardFamily Γ Y) : IntegralDuality.Mor 𝒜 IntegralDuality.InvariantDownwardFamily.emp 𝒜 IntegralDuality.InvariantDownwardFamily.emp where
  φ := MonoidHom.id Γ
  ψ := id
  eqv _ _ := rfl
  hA A h := by simpa using h
  hB A _ h := by simpa using h
theorem kill_transfer {Γ Y T : Type} [Group Γ] [MulAction Γ Y] [CommRing T] (𝒜 : IntegralDuality.InvariantDownwardFamily Γ Y) (M : Rep.{0} T Γ)
    (b b' : M.V →+ M.V) (hb : ∀ γ v, b (M.ρ γ v) = M.ρ γ (b v)) (hb' : ∀ γ v, b' (M.ρ γ v) = M.ρ γ (b' v))
    (hinv : ∀ v, b' (b v) = v) (s t : T) (hst : ∀ v, b (s • v) = t • b v) (n : ℕ)
    (hk : ∀ z ∈ IntegralDuality.InteriorCohomology 𝒜 M n, t • z = 0) : ∀ y ∈ IntegralDuality.InteriorCohomology 𝒜 M n, s • y = 0 := by
  obtain ⟨β, hβ, hsm, -⟩ := ArithmeticGroupCohomology.semiMap T T Γ Γ (MonoidHom.id Γ) M M b n (fun γ x => hb γ x)
  obtain ⟨β', hβ', -, -⟩ := ArithmeticGroupCohomology.semiMap T T Γ Γ (MonoidHom.id Γ) M M b' n (fun γ x => hb' γ x)
  have hcomp : ∀ x, β' (β x) = x := by
    intro x
    induction x using groupCohomology_induction_on with | h z => ?_
    obtain ⟨z1, hz1, e1⟩ := hβ z
    obtain ⟨z2, hz2, e2⟩ := hβ' z1
    rw [e1, e2]
    congr 1
    apply (ModuleCat.mono_iff_injective (iCocycles M n)).1 inferInstance
    funext γ
    rw [hz2, hz1]
    exact hinv _
  intro y hy
  have hβy : β y ∈ IntegralDuality.InteriorCohomology 𝒜 M n := IntegralDuality.intN1 Γ Γ Y Y T T 𝒜 𝒜 M M (idMor 𝒜) b n β (fun γ v => hb γ v) hβ y hy
  rw [← hcomp (s • y), hsm t s hst y, hk _ hβy, map_zero]
end FunctionMultiplicationTransfer
end NonPolarizableAndCovers.J
end
end
