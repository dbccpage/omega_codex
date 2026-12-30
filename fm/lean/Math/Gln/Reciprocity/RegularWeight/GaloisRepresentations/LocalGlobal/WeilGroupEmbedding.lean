import Gln.Reciprocity.RegularWeight.Statements.EndStatements.LocalGlobalCompatibility
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.Defs
import Gln.Functoriality.SmallRank.Statements.CuspForms.Defs
import Gln.Functoriality.SmallRank.Statements.CuspForms.Converses
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ExactParameters
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.BrauerNesbitt
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.Recognition
section
open NumberField DworkFamily.St
open scoped Pointwise
noncomputable section
namespace RegularReciprocity.WeilDeligneComparison₂
variable {F : Fld} [NumberField F] (v : RamanujanSelberg.Pl F)

set_option synthInstance.maxHeartbeats 400000 in
theorem over_ex : ∃ i, St.Over v i := by
  letI : Algebra F (LocalCorrespondence.lf v).Kb := ((algebraMap (LocalCorrespondence.lf v).K (LocalCorrespondence.lf v).Kb).comp (algebraMap F (LocalCorrespondence.lf v).K)).toAlgebra
  haveI : Algebra.IsAlgebraic F Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  let j : Qb →ₐ[F] (LocalCorrespondence.lf v).Kb := IsAlgClosed.lift
  exact ⟨j.toRingHom, fun a => j.commutes a⟩

variable {v}
theorem mem_range {L : Type} [Field L] [CharZero L] (i : Qb →+* L) (w : L ≃+* L) (x : Qb) : ∃ y, i y = w (i x) := by
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  set p := minpoly ℚ x
  set q := p.map (algebraMap ℚ Qb)
  have hq : q ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hx)
  have hs : q.Splits := IsAlgClosed.splits q
  have hr : (q.map i).roots = q.roots.map i := hs.roots_map i
  have hmap : ∀ f : Qb →+* L, q.map f = p.map (algebraMap ℚ L) := fun f => by
    rw [Polynomial.map_map]; congr 1; exact RingHom.ext_rat _ _
  have hw : w (i x) ∈ (q.map i).roots := by
    rw [Polynomial.mem_roots (Polynomial.map_ne_zero hq), Polynomial.IsRoot, hmap i]
    have h1 : Polynomial.aeval x p = 0 := minpoly.aeval ℚ x
    have h2 := congrArg ((w.toRingHom.comp i).toRatAlgHom) h1
    rw [map_zero, ← Polynomial.aeval_algHom_apply, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at h2
    convert h2 using 2 <;> rfl
  rw [hr, Multiset.mem_map] at hw
  obtain ⟨y, -, hy⟩ := hw
  exact ⟨y, hy⟩

theorem ex_aut {L : Type} [Field L] [CharZero L] (i : Qb →+* L) (w : L ≃+* L) : ∃ g : AbsGaloisRat, ∀ x, i (g x) = w (i x) := by
  have hinj : Function.Injective i := i.injective
  choose f hf using mem_range i w
  let φ : Qb →+* Qb :=
    { toFun := f
      map_one' := hinj (by rw [hf, map_one, map_one])
      map_mul' := fun a b => hinj (by rw [map_mul, hf, hf, hf, map_mul, map_mul])
      map_zero' := hinj (by rw [hf, map_zero, map_zero])
      map_add' := fun a b => hinj (by rw [map_add, hf, hf, hf, map_add, map_add]) }
  let ψ : Qb →ₐ[ℚ] Qb := φ.toRatAlgHom
  have hb : Function.Bijective ψ := Algebra.IsAlgebraic.algHom_bijective ψ
  exact ⟨AlgEquiv.ofBijective ψ hb, hf⟩

theorem img_ex (i : Qb →+* (LocalCorrespondence.lf v).Kb) (hi : St.Over v i) (w : (LocalCorrespondence.lf v).W) :
    ∃! g, St.IsWeilGroupImage i w g ∧ g ∈ Gal F := by
  have hinj : Function.Injective i := i.injective
  haveI : CharZero (LocalCorrespondence.lf v).Kb := (RingHom.charZero_iff hinj).1 inferInstance
  obtain ⟨g, hg⟩ := ex_aut i w.1.1.toRingEquiv
  refine ⟨g, ⟨hg, ?_⟩, ?_⟩
  · rw [Gal, IntermediateField.mem_fixingSubgroup_iff]
    intro a ha
    apply hinj
    have h1 := hi ⟨a, ha⟩
    have h2 := hg a
    simp only at h1
    rw [h2, h1]
    exact w.1.1.commutes _
  · rintro g' ⟨h1, -⟩
    ext x
    exact hinj ((h1 x).trans (hg x).symm)

theorem exists_over' (v : RamanujanSelberg.Pl F) : ∃ P : Ideal Zb, P.IsMaximal ∧ v.asIdeal = P.under (𝓞 F) := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨P, hP, hPv⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb) v.asIdeal (by
    intro x hx
    rw [RingHom.mem_ker] at hx
    have : x = 0 := (FaithfulSMul.algebraMap_injective (𝓞 F) Zb) (by simpa using hx)
    simp [this])
  exact ⟨P, hP, hPv.symm⟩

theorem cc_ex' : ∃ c, St.IsComplexConjugationElement c := by
  let φ : Qb →+* ℂ := (IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := Qb)).toRingHom
  obtain ⟨c, hc⟩ := ex_aut φ Complex.conjAe.toRingEquiv
  exact ⟨c, φ, fun z => hc z⟩

def placeUnder₃ (Q : Ideal Zb) (hQ : Q.IsMaximal) : RamanujanSelberg.Pl F :=
  ⟨Q.under (𝓞 F), (Ideal.IsMaximal.under (𝓞 F) Q).isPrime,
    Ring.ne_bot_of_isMaximal_of_not_isField (Ideal.IsMaximal.under (𝓞 F) Q) (RingOfIntegers.not_isField F)⟩

theorem conj_ex (v : RamanujanSelberg.Pl F) : ∃ v', St.ConjAt v v' := by
  obtain ⟨P, hP, hv⟩ := exists_over' v
  obtain ⟨c, hc⟩ := cc_ex'
  have hQ : (c • P).IsMaximal := by
    have := hP
    rw [Ideal.pointwise_smul_eq_comap]
    exact Ideal.comap_isMaximal_of_equiv _
  exact ⟨placeUnder₃ (c • P) hQ, c, P, hc, hP, hv, rfl⟩

end RegularReciprocity.WeilDeligneComparison₂
end
end
section
noncomputable section
namespace RegularReciprocity.WeilDeligneComparison₂
variable {H V Y : Type} [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]

def translateCombination (π : Representation ℂ H V) (y0 : V) : (H →₀ ℂ) →ₗ[ℂ] V := Finsupp.linearCombination ℂ fun g => π g y0

theorem cmb_eq_sum_support (π : Representation ℂ H V) (y0 : V) (f : H →₀ ℂ) :
    translateCombination π y0 f = ∑ i : f.support, f i • π i y0 := by
  rw [translateCombination, Finsupp.linearCombination_apply, Finsupp.sum, ← Finset.sum_coe_sort]

theorem cmb_single_one (π : Representation ℂ H V) (y0 : V) : translateCombination π y0 (Finsupp.single 1 1) = y0 := by
  simp [translateCombination]

theorem apply_cmb_eq_cmb_mapDomain (π : Representation ℂ H V) (y0 : V) (g : H) (f : H →₀ ℂ) :
    π g (translateCombination π y0 f) = translateCombination π y0 (Finsupp.mapDomain (g * ·) f) := by
  rw [translateCombination, Finsupp.linearCombination_mapDomain, Finsupp.apply_linearCombination]
  congr 1; refine congrArg _ (funext fun a => ?_)
  simp [Function.comp, map_mul]

theorem ker_le (πV : Representation ℂ H V) (πY : Representation ℂ H Y) (y0 : V) (y : Y)
    (hA : ∀ (ι : Type) [Fintype ι] (c : ι → ℂ) (g : ι → H), ∑ i, c i • πV (g i) y0 = 0 → ∑ i, c i • πY (g i) y = 0) :
    LinearMap.ker (translateCombination πV y0) ≤ LinearMap.ker (translateCombination πY y) := by
  intro f hf
  rw [LinearMap.mem_ker, cmb_eq_sum_support] at hf ⊢
  exact hA f.support (fun i => f i) (fun i => i) hf

theorem cmb_surjective_of_irreducible (π : Representation ℂ H V) (h : SymplecticTransfer.Irred π) (y0 : V) (h0 : y0 ≠ 0) :
    Function.Surjective (translateCombination π y0) := by
  rw [← LinearMap.range_eq_top]
  refine (h.2 _ fun g ξ hξ => ?_).resolve_left fun e => h0 ?_
  · obtain ⟨f, rfl⟩ := hξ
    exact ⟨_, (apply_cmb_eq_cmb_mapDomain π y0 g f).symm⟩
  · have : y0 ∈ LinearMap.range (translateCombination π y0) := ⟨_, cmb_single_one π y0⟩
    rw [e] at this; exact (Submodule.mem_bot ℂ).1 this

theorem schur (πV : Representation ℂ H V) (πY : Representation ℂ H Y) (hV : SymplecticTransfer.Irred πV) (hY : SymplecticTransfer.Irred πY)
    (y0 : V) (y : Y) (hy : y ≠ 0)
    (hA : ∀ (ι : Type) [Fintype ι] (c : ι → ℂ) (g : ι → H), ∑ i, c i • πV (g i) y0 = 0 → ∑ i, c i • πY (g i) y = 0) :
    ∃ e : V ≃ₗ[ℂ] Y, ∀ g x, e (πV g x) = πY g (e x) := by
  have h0 : y0 ≠ 0 := fun e => hy (by
    have := hA Unit (fun _ => 1) (fun _ => 1) (by simp [e])
    simpa using this)
  have hs := cmb_surjective_of_irreducible πV hV y0 h0
  let M : V →ₗ[ℂ] Y := ((LinearMap.ker (translateCombination πV y0)).liftQ (translateCombination πY y) (ker_le πV πY y0 y hA)).comp
    (LinearMap.quotKerEquivOfSurjective _ hs).symm.toLinearMap
  have hM : ∀ f, M (translateCombination πV y0 f) = translateCombination πY y f := fun f => by
    have : (LinearMap.quotKerEquivOfSurjective _ hs).symm (translateCombination πV y0 f) = Submodule.Quotient.mk f :=
      (LinearEquiv.symm_apply_eq _).2 rfl
    simp only [M, LinearMap.comp_apply, LinearEquiv.coe_coe, this, Submodule.liftQ_apply]
  have heq : ∀ g x, M (πV g x) = πY g (M x) := fun g x => by
    obtain ⟨f, rfl⟩ := hs x
    rw [apply_cmb_eq_cmb_mapDomain, hM, hM, apply_cmb_eq_cmb_mapDomain]
  have hne : M y0 ≠ 0 := by rw [← cmb_single_one πV y0, hM, cmb_single_one]; exact hy
  have hk : LinearMap.ker M = ⊥ := (hV.2 _ fun g ξ hξ => by
      rw [LinearMap.mem_ker] at hξ ⊢; rw [heq, hξ, map_zero]).resolve_right fun e =>
    hne (LinearMap.mem_ker.1 (e ▸ Submodule.mem_top))
  have hr : LinearMap.range M = ⊤ := (hY.2 _ fun g ξ hξ => by
      obtain ⟨x, rfl⟩ := hξ; exact ⟨_, heq g x⟩).resolve_left fun e =>
    hne ((Submodule.mem_bot ℂ).1 (e ▸ LinearMap.mem_range_self M y0))
  exact ⟨LinearEquiv.ofBijective M ⟨LinearMap.ker_eq_bot.1 hk, LinearMap.range_eq_top.1 hr⟩, heq⟩

end RegularReciprocity.WeilDeligneComparison₂
end
end
section
open NumberField DworkFamily.St
noncomputable section
namespace RegularReciprocity.WeilDeligneComparison₂
open AutomorphicComparison (Rp GLv)

theorem irred_of {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) : SymplecticTransfer.Irred σ.π := by
  have h := σ.irr
  refine ⟨?_, fun W hW => ?_⟩
  · by_contra c
    rw [not_nontrivial_iff_subsingleton] at c
    have : Subsingleton σ.V := c
    exact (h.toNontrivial.exists_pair_ne).elim fun a ⟨b, e⟩ => e (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
  · rcases h.eq_bot_or_eq_top ⟨W, fun g v hv => hW g v hv⟩ with e | e
    · exact .inl (congrArg Subrepresentation.toSubmodule e)
    · exact .inr (congrArg Subrepresentation.toSubmodule e)

theorem repIso_trans {H : Type} [Group H] {a b c : Rp H} : AutomorphicRepresentationsGL.IsIsomorphicRep a b → AutomorphicRepresentationsGL.IsIsomorphicRep b c → AutomorphicRepresentationsGL.IsIsomorphicRep a c :=
  fun ⟨e, h⟩ ⟨e', h'⟩ => ⟨e.trans e', fun g y => by simp [h, h']⟩
theorem repIso_symm {H : Type} [Group H] {a b : Rp H} : AutomorphicRepresentationsGL.IsIsomorphicRep a b → AutomorphicRepresentationsGL.IsIsomorphicRep b a :=
  fun ⟨e, h⟩ => ⟨e.symm, fun g y => e.injective (by simp [h])⟩

variable {F : Fld} [NumberField F] {v : RamanujanSelberg.Pl F} {n : ℕ}

def underlyingRep₂ (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) n) : Rp (GLv (Fin n) v) := ⟨σ.V, σ.π⟩

theorem loc_iso (hD : RamanujanSelberg.Down) (hS : RamanujanSelberg.SatakeLocalComponentProperties) {φ : RamanujanSelberg.G F n → ℂ} (hn : 0 < n) {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) n}
    (h : St.LocOf v φ σ) : ∃ (ψ : RamanujanSelberg.G F n → ℂ) (π : AutomorphicRepresentationsGL.Cusp F (Fin n)), RamanujanSelberg.Link ψ π ∧
      (∀ᶠ u in Filter.cofinite, ∀ a, RamanujanSelberg.Sat u φ a → RamanujanSelberg.Sat u ψ a) ∧ AutomorphicRepresentationsGL.IsIsomorphicRep (underlyingRep₂ σ) (π.loc v) := by
  obtain ⟨T, hT0, hTe, hTc⟩ := h
  obtain ⟨y0, hy0⟩ : ∃ y0, T y0 ≠ 0 := by
    by_contra c; push Not at c; exact hT0 (LinearMap.ext c)
  obtain ⟨hc, hs⟩ := hTc y0 hy0
  obtain ⟨π, -, hL⟩ := hD F ⟨n, hn, T y0, hc⟩
  have hop : IsOpen {k | ∀ g, T y0 (g * RamanujanSelberg.finitePlaceEmbedding v k) = T y0 g} := by
    let S : Subgroup (GL (Fin n) (v.adicCompletion F)) :=
      { carrier := {k | ∀ g, T y0 (g * RamanujanSelberg.finitePlaceEmbedding v k) = T y0 g}
        one_mem' := fun g => by simp
        mul_mem' := fun {a b} ha hb g => by
          simp only [Set.mem_setOf_eq] at ha hb ⊢
          rw [map_mul, ← mul_assoc, hb, ha]
        inv_mem' := fun {a} ha g => by
          simp only [Set.mem_setOf_eq] at ha ⊢
          have := ha (g * RamanujanSelberg.finitePlaceEmbedding v a⁻¹)
          rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at this
          exact this.symm }
    let Sb : Subgroup (GL (Fin n) (v.adicCompletion F)) :=
      { carrier := {k | σ.π k y0 = y0}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb => by
          simp only [Set.mem_setOf_eq] at ha hb ⊢
          rw [map_mul, Module.End.mul_apply, hb, ha]
        inv_mem' := fun {a} ha => by
          simp only [Set.mem_setOf_eq] at ha ⊢
          calc σ.π a⁻¹ y0 = σ.π a⁻¹ (σ.π a y0) := by rw [ha]
            _ = y0 := by rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] }
    have hle : Sb ≤ S := fun k hk g => by
      have e1 : σ.π k y0 = y0 := hk
      show T y0 (g * RamanujanSelberg.finitePlaceEmbedding v k) = T y0 g
      rw [← hTe, e1]
    exact Subgroup.isOpen_mono hle (σ.smooth y0)
  obtain ⟨y, hy, hA⟩ := hL.1 v hop
  obtain ⟨e, he⟩ := schur σ.π (π.loc v).π (irred_of σ) (hS F n π v).1.2 y0 y hy fun ι _ c g hz => hA ι c g fun x => by
    have := congrArg (fun z => T z x) hz
    simpa [map_sum, Finset.sum_apply, hTe] using this
  exact ⟨T y0, π, hL, hs, e, he⟩

theorem loc_uniq (hD : RamanujanSelberg.Down) (hS : RamanujanSelberg.SatakeLocalComponentProperties) (hH : RamanujanSelberg.HkL) (hLD : RamanujanSelberg.LinkedFormLocalComparison) (hM : RamanujanSelberg.StrongMultiplicityOneSatake) (f : RamanujanSelberg.Form F)
    (hf : St.HasSatakeAlmostEverywhere f.φ) (σ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf v) f.n) (h : St.LocOf v f.φ σ) (h' : St.LocOf v f.φ σ') : σ.Iso σ' := by
  obtain ⟨ψ, π, hL, hs, e⟩ := loc_iso hD hS f.pos h
  obtain ⟨ψ', π', hL', hs', e'⟩ := loc_iso hD hS f.pos h'
  have hsat : ∀ᶠ u in Filter.cofinite, RamanujanSelberg.satR π u = RamanujanSelberg.satR π' u := by
    filter_upwards [hf, hs, hs'] with u ha h1 h2
    obtain ⟨a, ha⟩ := ha
    rw [((hLD hH hS F f.n ψ π u hL).1 a (h1 a ha)).2, ((hLD hH hS F f.n ψ' π' u hL').1 a (h2 a ha)).2]
  obtain ⟨E, hE⟩ := repIso_trans (repIso_trans e (hM F f.n π π' f.pos hsat v).1) (repIso_symm e')
  refine ⟨E, fun g a => ?_⟩
  have h1 : E (σ.π g a) = σ'.π g (E a) := hE g a
  simp only [MonoidHom.one_apply, Units.val_one, one_smul]
  exact h1.symm

theorem loc_link (hD : RamanujanSelberg.Down) (hS : RamanujanSelberg.SatakeLocalComponentProperties) (hH : RamanujanSelberg.HkL) (hLD : RamanujanSelberg.LinkedFormLocalComparison) (hM : RamanujanSelberg.StrongMultiplicityOneSatake) {φ : RamanujanSelberg.G F n → ℂ}
    (hn : 0 < n) (hf : St.HasSatakeAlmostEverywhere φ) {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) n} (h : St.LocOf v φ σ) (π : AutomorphicRepresentationsGL.Cusp F (Fin n))
    (hL : RamanujanSelberg.Link φ π) : AutomorphicRepresentationsGL.IsIsomorphicRep (underlyingRep₂ σ) (π.loc v) := by
  obtain ⟨ψ, π', hL', hs, e⟩ := loc_iso hD hS hn h
  have hsat : ∀ᶠ u in Filter.cofinite, RamanujanSelberg.satR π' u = RamanujanSelberg.satR π u := by
    filter_upwards [hf, hs] with u ha h1
    obtain ⟨a, ha⟩ := ha
    rw [((hLD hH hS F n ψ π' u hL').1 a (h1 a ha)).2, ((hLD hH hS F n φ π u hL).1 a ha).2]
  exact repIso_trans e (hM F n π' π hn hsat v).1

end RegularReciprocity.WeilDeligneComparison₂
end
end
section
open NumberField DworkFamily.St
noncomputable section
namespace RegularReciprocity.WeilDeligneComparison₂
open AutomorphicComparison (Rp GLv)

def FlJ : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : AutomorphicRepresentationsGL.Cusp K (Fin n)) (v : AdelicSymplecticBasics.Pl K),
  ∃ (ρ : Rp (GLv (Fin n) v)) (j : ρ.Y →ₗ[ℂ] (RamanujanSelberg.GK K n → ℂ)), ρ.Good ∧ SymplecticTransfer.Admis ρ.π ∧ (∀ y, j y ∈ π.fin) ∧
    (∀ g y, j (ρ.π g y) = SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v g) (j y)) ∧ Function.Injective j
def EvFix : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : AutomorphicRepresentationsGL.Cusp K (Fin n)) (ψ : RamanujanSelberg.GK K n → ℂ),
  ψ ∈ π.fin → ∀ᶠ v : AdelicSymplecticBasics.Pl K in Filter.cofinite, ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v k) ψ = ψ

theorem irr_of' {H V : Type} [Group H] [AddCommGroup V] [Module ℂ V] {π : Representation ℂ H V} (h : SymplecticTransfer.Irred π) :
    π.IsIrreducible := by
  have := h.1
  refine { exists_pair_ne := ⟨⊥, ⊤, fun e => ?_⟩, eq_bot_or_eq_top := fun W => ?_ }
  · exact bot_ne_top (congrArg Subrepresentation.toSubmodule e : (⊥ : Submodule ℂ V) = ⊤)
  · rcases h.2 W.toSubmodule fun g v hv => W.apply_mem_toSubmodule g hv with e | e
    · exact .inl (Subrepresentation.toSubmodule_injective e)
    · exact .inr (Subrepresentation.toSubmodule_injective e)

variable {F : Fld} [NumberField F] {v : RamanujanSelberg.Pl F}

theorem loc_ex (hD : RamanujanSelberg.Down) (hS : RamanujanSelberg.SatakeLocalComponentProperties) (hH : RamanujanSelberg.HkL) (hLD : RamanujanSelberg.LinkedFormLocalComparison) (iA : RamanujanSelberg.AdelicModelComparisonExists) (iB : RamanujanSelberg.AdelicModelComparisonProperties)
    (sD : RamanujanSelberg.FundamentalDomainCuspidalityTest) (iD : RamanujanSelberg.AdelicModelCuspidalityTransfer) (bd : RamanujanSelberg.Bdd) (uH : RamanujanSelberg.UpH) (fj : FlJ) (ef : EvFix) (f : RamanujanSelberg.Form F) :
    ∃ σ, St.LocOf v f.φ σ := by
  obtain ⟨π, hU, hL⟩ := hD F f
  obtain ⟨ρ, j, hg, -, hjf, hji, hinj⟩ := fj F f.n π v
  obtain ⟨e, he⟩ := iA F f.n
  obtain ⟨-, hjF, -⟩ := iB F f.n e he
  let σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) f.n := ⟨ρ.Y, ρ.π, hg.1, irr_of' hg.2⟩
  let T : σ.V →ₗ[ℂ] (RamanujanSelberg.G F f.n → ℂ) := (LinearMap.funLeft ℂ ℂ e) ∘ₗ j
  have hT : ∀ y x, T y x = j y (e x) := fun y x => rfl
  have hne : ∀ y, T y ≠ 0 → j y ≠ 0 := fun y h c => h (by funext x; rw [hT, c]; rfl)
  refine ⟨σ, T, ?_, ?_, ?_⟩
  · have := hg.2.1
    obtain ⟨y, hy⟩ := exists_ne (0 : ρ.Y)
    intro c
    apply hy; apply hinj; rw [map_zero]
    funext x
    have := congrArg (fun t => t (e.symm x)) (LinearMap.congr_fun c y)
    simpa [hT] using this
  · intro g y x
    show j (ρ.π g y) (e x) = j y (e (x * RamanujanSelberg.finitePlaceEmbedding v g))
    rw [hji, map_mul, hjF]; rfl
  · intro y hy
    have hj := hne y hy
    have hcb := bd F f.n π f.pos hU (j y) (hjf y) hj
    refine ⟨iD iB sD F f.n e (j y) he hcb, ?_⟩
    filter_upwards [ef F f.n π (j y) (hjf y)] with u hu a ha
    obtain ⟨hK, -, -, -⟩ := hH F f.n u
    obtain ⟨-, -, hsph, hsat⟩ := hS F f.n π u
    obtain ⟨hs, hsr⟩ := (hLD hH hS F f.n f.φ π u hL).1 a ha
    obtain ⟨α, hα⟩ := hsph.1 hs
    show RamanujanSelberg.Sat u (fun g => j y (e g)) a
    rw [← hsr]
    refine And.intro ?_ (And.intro ?_ ?_)
    · rw [hsat α hα]; simp
    · intro k hk' g
      show j y (e (g * RamanujanSelberg.finitePlaceEmbedding u k)) = j y (e g)
      rw [map_mul, hjF]
      exact congrFun (hu k (hK ▸ hk')) (e g)
    · intro ϖ hϖ i hi g
      have h := uH hH hS F f.n π u α hα (j y) (hjf y) hu ϖ hϖ i hi (e g)
      rw [hsat α hα]
      simp only [RamanujanSelberg.hecke, map_mul, hjF]
      exact h

end RegularReciprocity.WeilDeligneComparison₂
end
end
section
open NumberField DworkFamily.St
noncomputable section
namespace RegularReciprocity.WeilDeligneComparison₂

def LocEx : Prop := ∀ (F : Fld) [NumberField F] (v : RamanujanSelberg.Pl F) (f : RamanujanSelberg.Form F), St.HasSatakeAlmostEverywhere f.φ → ∃ σ, St.LocOf v f.φ σ

def PadicCl : Prop := ∀ (F : Fld) [NumberField F] (v : RamanujanSelberg.Pl F) (p : ℕ) [Fact p.Prime] (i : Qb →+* (LocalCorrespondence.lf v).Kb),
  St.Over v i → (p : 𝓞 F) ∈ v.asIdeal → ∃ (j : Qb →+* Ql p) (P : Ideal Zb),
    St.InduceSamePrime i j P ∧ v.asIdeal = P.under (𝓞 F) ∧ ∀ w, ∃! γ, γ ∈ localGaloisSubgroup j F P ∧ St.IsWeilGroupImage i w (res j γ) ∧
      ∀ m a b : ℕ, qN F P = p ^ m → (a : ℤ) - b = m * LocalCorrespondence.LF.deg w → PadicHodge.Deg γ a b

theorem locEx_of (hD : RamanujanSelberg.Down) (hS : RamanujanSelberg.SatakeLocalComponentProperties) (hH : RamanujanSelberg.HkL) (hLD : RamanujanSelberg.LinkedFormLocalComparison) (iA : RamanujanSelberg.AdelicModelComparisonExists) (iB : RamanujanSelberg.AdelicModelComparisonProperties)
    (sD : RamanujanSelberg.FundamentalDomainCuspidalityTest) (iD : RamanujanSelberg.AdelicModelCuspidalityTransfer) (bd : RamanujanSelberg.Bdd) (uH : RamanujanSelberg.UpH) (fj : FlJ) (ef : EvFix) : LocEx :=
  fun _ _ _ f _ => loc_ex hD hS hH hLD iA iB sD iD bd uH fj ef f

theorem locSan_of (hL : LocalCorrespondence.LLC) (hD : RamanujanSelberg.Down) (hS : RamanujanSelberg.SatakeLocalComponentProperties) (hH : RamanujanSelberg.HkL) (hLD : RamanujanSelberg.LinkedFormLocalComparison) (hM : RamanujanSelberg.StrongMultiplicityOneSatake)
    (hE : LocEx) (hP : PadicCl) : St.LocalComponentsWellDefined :=
  ⟨hL, fun F _ v => ⟨fun f hf => ⟨hE F v f hf, fun σ σ' h h' => loc_uniq hD hS hH hLD hM f hf σ σ' h h'⟩,
    over_ex v, fun i hi w => img_ex i hi w, conj_ex v, fun p _ i hi hp => hP F v p i hi hp⟩⟩

end RegularReciprocity.WeilDeligneComparison₂
end
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
noncomputable section
namespace RegularReciprocity
namespace ComplexConjugationOnCM
variable {x y : Pt}

theorem chP_zero : chP x 0 = 0 := by
  simp [chP]

theorem chP_add (φ ψ : Par x) : chP x (φ + ψ) = chP x φ + chP x ψ := by
  simp [chP, Multiset.map_add, Multiset.sum_add]

theorem chP_sum {α : Type} (s : Finset α) (φ : α → Par x) :
    chP x (∑ i ∈ s, φ i) = ∑ i ∈ s, chP x (φ i) := by
  induction s using Finset.induction_on with
  | empty => simp [chP_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, chP_add, ih]

theorem resP_zero (s : G) : AutomorphicRepresentationsGL.resP x y s 0 = 0 := by
  simp [AutomorphicRepresentationsGL.resP]

theorem resP_add (s : G) (φ ψ : Par x) : AutomorphicRepresentationsGL.resP x y s (φ + ψ) = AutomorphicRepresentationsGL.resP x y s φ + AutomorphicRepresentationsGL.resP x y s ψ := by
  simp [AutomorphicRepresentationsGL.resP, Multiset.add_bind]

theorem resP_sum (s : G) {α : Type} (t : Finset α) (φ : α → Par x) :
    AutomorphicRepresentationsGL.resP x y s (∑ i ∈ t, φ i) = ∑ i ∈ t, AutomorphicRepresentationsGL.resP x y s (φ i) := by
  induction t using Finset.induction_on with
  | empty => simp [resP_zero]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, resP_add, ih]

theorem chP_resP_one (o : Ov x y 1) (φ : Par x) {g : G} (hg : g ∈ y.W) :
    chP y (AutomorphicRepresentationsGL.resP x y 1 φ) g = chP x φ g := by
  rw [LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.paramChar_restrict_of_over o]
  simp [restrictConjCharacter, subgroupExtendByZero₃, hg]

theorem tr_decomp {l m : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) (r : Rep m (Ol l)) {α : Type} (t : Finset α)
    (d : α → ℕ) (σ : ∀ i, Rep (d i) (Ol l)) (φ : α → Par y) (ψ : Par x) (o : Ov x y 1)
    (hsum : ∑ i ∈ t, φ i = AutomorphicRepresentationsGL.resP x y 1 ψ)
    (htr : ∀ g ∈ y.W, (gen r g).val.trace = ∑ i ∈ t, (gen (σ i) g).val.trace)
    (hσ : ∀ i ∈ t, ∀ g ∈ y.W, ι (gen (σ i) g).val.trace = chP y (φ i) g) :
    ∀ g ∈ y.W, ι (gen r g).val.trace = chP x ψ g := by
  intro g hg
  rw [htr g hg, map_sum, ← chP_resP_one o ψ hg, ← hsum, chP_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i hi => hσ i hi g hg

section bn
variable {l m : ℕ} [Fact l.Prime]

theorem gen_one_of {H : Subgroup G} {r : Rep m (Ol l)} (h : IsRep H r) : gen r 1 = 1 := by
  have e := h.1 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at e
  have e1 : r 1 = 1 := by
    have := congrArg (fun z => (r 1)⁻¹ * z) e
    simpa using this.symm
  simp [gen, e1]

def toHom {H : Subgroup G} {r : Rep m (Ol l)} (h : IsRep H r) : H →* Mat m (Ql l) where
  toFun g := (gen r g).val
  map_one' := by simp [gen_one_of h]
  map_mul' a b := by simp [gen, h.1 a a.2 b b.2]

theorem semisimple_toHom_of_gen {H : Subgroup G} {r : Rep m (Ol l)} (h : IsRep H r) (hs : AutomorphicRepresentationsGL.IsSemisimpleOn₂ H (gen r)) :
    AutomorphicRepresentationsGL.GaloisRepresentationBasics.IsSemisimpleMatrixRep (toHom h) := by
  intro U hU
  obtain ⟨W, hW, c⟩ := hs U fun g hg v hv => hU ⟨g, hg⟩ v hv
  exact ⟨W, fun g v hv => hW g g.2 v hv, c⟩

theorem triv_of_tr {H : Subgroup G} {r ρ : Rep m (Ol l)} (hr : IsRep H r) (hρ : IsRep H ρ)
    (sr : AutomorphicRepresentationsGL.IsSemisimpleOn₂ H (gen r)) (sρ : AutomorphicRepresentationsGL.IsSemisimpleOn₂ H (gen ρ))
    (e : ∀ g ∈ H, (gen r g).val.trace = (gen ρ g).val.trace) {s : G} (hs : s ∈ H) (h1 : gen ρ s = 1) :
    gen r s = 1 := by
  obtain ⟨X, hX⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.brauer_nesbitt_semisimple₂ (semisimple_toHom_of_gen hr sr) (semisimple_toHom_of_gen hρ sρ) (funext fun g => e g g.2)
  have k := hX ⟨s, hs⟩
  simp only [toHom, MonoidHom.coe_mk, OneHom.coe_mk, h1, Units.val_one, Matrix.one_mul] at k
  apply Units.ext
  have : (X⁻¹).val * (X.val * (gen r s).val) = (X⁻¹).val * X.val := by rw [k]
  rwa [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul] at this
end bn

end ComplexConjugationOnCM
end RegularReciprocity
end
end
