import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.MultisetEnumeration
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GaloisDefinitions
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.Defs
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Comparison.Definitions
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Automorphy.Uniqueness
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.PoleCounts
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
section
open scoped NumberField Polynomial Matrix
open Polynomial NumberField IsDedekindDomain DworkFamily.St
noncomputable section
namespace RegularReciprocity.ReciprocityStatementComparison
variable {p n : ℕ} [Fact p.Prime]

theorem map_bind_intCast (s : Multiset ℤ) (g : ℂ → ℂ) :
    Multiset.map g (do let a ← s; pure (a : ℂ)) = s.map fun m : ℤ => g (m : ℂ) := by
  simp [Multiset.bind_def, Multiset.pure_def, Multiset.bind_singleton, Multiset.map_map]

theorem map_shift_intCast (s : Multiset ℤ) (e : ℤ) : Multiset.map (fun m : ℂ => ((n : ℂ) - 1) / 2 - m - (((e : ℝ) / 2 : ℝ) : ℂ))
    (do let a ← s; pure (a : ℂ)) = s.map fun m : ℤ => ((n : ℂ) - 1 - e) / 2 - m := by
  refine (map_bind_intCast s (fun m : ℂ => ((n : ℂ) - 1) / 2 - m - (((e : ℝ) / 2 : ℝ) : ℂ))).trans ?_
  apply Multiset.map_congr rfl; intro m _; push_cast; ring

def resμ {F : Fld} (μ : RegularReciprocityRestated.Emb F p → Multiset ℤ) : (Qb →+* Ql p) → Multiset ℤ :=
  fun j => μ (j.comp (algebraMap F Qb))

theorem wt_to {F : Fld} [NumberField F] (ι : Ql p ≃+* ℂ) (φ : RamanujanSelberg.G F n → ℂ) (h : RamanujanSelberg.IsCuspForm φ) (e : ℤ)
    (μ : RegularReciprocityRestated.Emb F p → Multiset ℤ) (hw : St.Wt ι φ e (resμ μ)) : RegularReciprocityRestated.HasWt ι (toAut φ h e) μ := by
  intro τ
  obtain ⟨j, rfl⟩ := ext_emb F τ
  have := hw j
  unfold resμ at this
  simp only [toAut]
  convert this using 2
  exact map_shift_intCast _ _

theorem wt_of {F : Fld} [NumberField F] (ι : Ql p ≃+* ℂ) (φ : RamanujanSelberg.G F n → ℂ) (h : RamanujanSelberg.IsCuspForm φ) (e : ℤ)
    (μ : RegularReciprocityRestated.Emb F p → Multiset ℤ) (hw : RegularReciprocityRestated.HasWt ι (toAut φ h e) μ) : St.Wt ι φ e (resμ μ) := by
  intro j
  have := hw (j.comp (algebraMap F Qb))
  simp only [toAut] at this
  unfold resμ
  convert this using 2
  exact (map_shift_intCast _ _).symm

theorem regGeom_of {k : RegularReciprocityRestated.Kind} {k' : St.Kind} {F : Fld} {r : Rep p n} {μ : RegularReciprocityRestated.Emb F p → Multiset ℤ}
    (hloc : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → St.LocAt k' F P r)
    (hr : IsRep F r) (h : RegularReciprocityRestated.RegGeo k F r μ) : St.RegGeom k' F (resμ μ) r where
  rep := hr
  unr := h.1
  loc := fun P hP hp => ⟨hloc P hP hp, fun j hj => ⟨(h.2.2 j P hj).1, (h.2.2 j P hj).2.2⟩⟩
  reg := fun j => ⟨(h.2.1 _).2, (h.2.1 _).1⟩

theorem aut_to {F : Fld} [NumberField F] (ι : Ql p ≃+* ℂ) (hn : 1 ≤ n) (r : Rep p n)
    (μ : RegularReciprocityRestated.Emb F p → Multiset ℤ) (h : St.Aut F ι (resμ μ) r) :
    ∃ π : RegularReciprocityRestated.Aut F n, RegularReciprocityRestated.Attached ι r π ∧ RegularReciprocityRestated.HasWt ι π μ := by
  obtain ⟨φ, e, hc, hw, ha⟩ := h
  exact ⟨toAut φ hc e, (attached_iff_attached_toAut ι φ hc e hn r).1 ha, wt_to ι φ hc e μ hw⟩

theorem gal_sup_le (F K : Fld) : DworkFamily.St.Gal (F ⊔ K) ≤ DworkFamily.St.Gal F := by
  intro g hg
  unfold DworkFamily.St.Gal at *
  rw [IntermediateField.mem_fixingSubgroup_iff] at *
  intro x hx; exact hg x (le_sup_left (a := F) hx)

theorem irr_mono {H H' : Subgroup AbsGaloisRat} (le : H ≤ H') (r : Rep p n) (h : RegularReciprocityRestated.Irr H r) : RegularReciprocityRestated.Irr H' r :=
  fun W hW => h W fun g hg => hW g (le hg)

theorem restated_L4_of_deRham (h : St.FontaineMazurIrreducible .dR) (k : RegularReciprocityRestated.Kind) : RegularReciprocityRestated.L4 k := by
  intro p _ n F _ ι r μ hn hF hrep hirr hgeo
  exact aut_to ι hn r μ (h p n F ι (resμ μ) r hF (by omega)
    (regGeom_of (fun _ _ _ => trivial) hrep hgeo) hirr)

theorem restated_L12_of_L4_deRham (h : St.FontaineMazurIrreducible .dR) (k : RegularReciprocityRestated.Kind) : RegularReciprocityRestated.RegularFontaineMazur k := by
  intro p _ n F _ ι r μ hn hF hrep hc hgeo
  have hirr : RegularReciprocityRestated.Irr (DworkFamily.St.Gal F) r := by
    rcases hc with ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨_, _, h1⟩
    · exact irr_mono (gal_sup_le F _) r h1
    · exact h1
    · exact h1
  exact restated_L4_of_deRham h k p n F ι r μ hn hF hrep hirr hgeo

end RegularReciprocity.ReciprocityStatementComparison
end
end
section
open scoped NumberField Polynomial Matrix
open Polynomial NumberField IsDedekindDomain DworkFamily.St
noncomputable section
namespace RegularReciprocity.ReciprocityStatementComparison
variable {p n : ℕ} [Fact p.Prime]

theorem eps_fix (g : AbsGaloisRat) (h : eps p g = 1) (t : Qb) (m : ℕ) (ht : t ^ p ^ m = 1) : g t = t := by
  have h1 : ((cyclotomicCharacter Qb p g.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
    unfold eps at h
    have h2 : (((cyclotomicCharacter Qb p g.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) = 1 := by
      apply (algebraMap ℚ_[p] (Ql p)).injective; rw [h, map_one]
    exact PadicInt.ext (h2.trans PadicInt.coe_one.symm)
  have h3 := cyclotomicCharacter.spec p g.toRingEquiv t ht
  rw [h1, map_one] at h3
  rcases m with _ | m
  · simp at ht; subst ht; simp
  · have : (1 : ZMod (p ^ (m + 1))).val = 1 := by
      haveI : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt⟩
      exact ZMod.val_one _
    rw [this, pow_one] at h3; exact h3

theorem mem_gal_cycP_of_eps_eq_one (g : AbsGaloisRat) (h : eps p g = 1) : g ∈ DworkFamily.St.Gal (RegularReciprocityRestated.primePowerCyclotomicField p) := by
  have hle : RegularReciprocityRestated.primePowerCyclotomicField p ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
    unfold RegularReciprocityRestated.primePowerCyclotomicField
    rw [IntermediateField.adjoin_le_iff]
    rintro t ⟨m, hm⟩
    rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    intro f hf
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hf
    have : g ∈ MulAction.stabilizer AbsGaloisRat t := eps_fix g h t m hm
    exact (MulAction.stabilizer AbsGaloisRat t).zpow_mem this k
  exact (IntermediateField.le_iff_le _ _).1 hle (Subgroup.mem_zpowers g)

theorem eps_one_of_fix (g : AbsGaloisRat) (h : ∀ t : Qb, ∀ m : ℕ, t ^ p ^ m = 1 → g t = t) : eps p g = 1 := by
  have hc : ((cyclotomicCharacter Qb p g.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
    apply PadicInt.ext_of_toZModPow.mp
    intro m
    rw [map_one, cyclotomicCharacter.toZModPow]
    rw [← modularCyclotomicCharacter.unique _ _ g.toRingEquiv (c := 1)]
    intro t ht
    have ht' : (t : Qb) ^ p ^ m = 1 := by
      rw [mem_rootsOfUnity] at ht; rw [← Units.val_pow_eq_pow_val, ht, Units.val_one]
    have hg : g.toRingEquiv (t : Qb) = t := h t m ht'
    rw [ZMod.val_one_eq_one_mod]
    rcases Nat.lt_or_ge 1 (p ^ m) with hl | hl
    · rw [Nat.mod_eq_of_lt hl]; simpa using hg
    · have h1 : p ^ m = 1 := le_antisymm hl (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)
      rw [h1, pow_one] at ht'
      have : t = 1 := Units.ext (by simpa using ht')
      subst this; simp
  unfold eps; rw [hc]; simp

theorem fix_of_cyc {g : AbsGaloisRat} (hg : g ∈ DworkFamily.St.Gal (RegularReciprocityRestated.primePowerCyclotomicField p)) (t : Qb) (m : ℕ) (ht : t ^ p ^ m = 1) : g t = t :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg t (IntermediateField.subset_adjoin _ _ ⟨m, ht⟩)

theorem irrInf_of (B : Basic) {F : Fld} {r : Rep p n} (h : RegularReciprocityRestated.Irr (DworkFamily.St.Gal (F ⊔ RegularReciprocityRestated.primePowerCyclotomicField p)) r) :
    St.IrrInf F r := by
  intro V hV
  apply h V
  intro g hg
  rw [(B.gal.1 F (RegularReciprocityRestated.primePowerCyclotomicField p)).2.1] at hg
  exact hV g hg.1 (eps_one_of_fix g fun t m ht => fix_of_cyc hg.2 t m ht)

theorem pure_of {F : Fld} (ι : Ql p ≃+* ℂ) (μ : RegularReciprocityRestated.Emb F p → Multiset ℤ) (h : RegularReciprocityRestated.Pure ι μ) :
    St.IsPureWeight ι (resμ μ) := by
  obtain ⟨w, hw⟩ := h
  refine ⟨w, fun j j' hj => ?_⟩
  unfold resμ
  rw [← hw (j.comp (algebraMap F Qb))]
  congr 1
  ext x
  apply ι.injective
  simp [hj]

end RegularReciprocity.ReciprocityStatementComparison
end
end
section
open scoped NumberField Polynomial Matrix
open Polynomial NumberField IsDedekindDomain DworkFamily.St
noncomputable section
namespace RegularReciprocity.ReciprocityStatementComparison
variable {p n : ℕ} [Fact p.Prime]

theorem finiteDimensional_cyc (N : ℕ) (hN : 0 < N) : IsFiniteOverRat (cyc N) := by
  classical
  unfold cyc
  have hS : {z : Qb | z ^ N = 1} = {z : Qb | z ∈ Polynomial.nthRoots N (1 : Qb)} := by
    ext z; simp [Polynomial.mem_nthRoots hN]
  haveI : Finite {z : Qb | z ^ N = 1} := by
    rw [hS]; exact (Polynomial.nthRoots N (1 : Qb)).toFinset.finite_toSet.subset (fun z hz => by simpa using hz)
  exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x

theorem cyc_stable (N : ℕ) (s : AbsGaloisRat) (x : Qb) (hx : x ∈ cyc N) : s x ∈ cyc N := by
  have hle : (cyc N).map s.toAlgHom ≤ cyc N := by
    unfold cyc
    rw [IntermediateField.adjoin_map]
    apply IntermediateField.adjoin.mono
    rintro _ ⟨z, hz, rfl⟩
    show (s z) ^ N = 1
    rw [← map_pow, show z ^ N = 1 from hz, map_one]
  exact hle ⟨x, hx, rfl⟩

theorem cyc_pow_le_cycP (m : ℕ) : cyc (p ^ m) ≤ RegularReciprocityRestated.primePowerCyclotomicField p := by
  unfold cyc RegularReciprocityRestated.primePowerCyclotomicField
  apply IntermediateField.adjoin.mono
  intro z hz; exact ⟨m, hz⟩

theorem cyc_mono {m m' : ℕ} (h : m ≤ m') : cyc (p ^ m) ≤ cyc (p ^ m') := by
  unfold cyc
  apply IntermediateField.adjoin.mono
  intro z (hz : z ^ p ^ m = 1)
  show z ^ p ^ m' = 1
  obtain ⟨d, hd⟩ := pow_dvd_pow p h
  rw [hd, pow_mul, hz, one_pow]

theorem realCyc_of (B : Basic) {F : Fld} [NumberField F] (h : RegularReciprocityRestated.CyclotomicIntersectionTotallyReal F p) : St.RealCyc p F := by
  intro c hc
  obtain ⟨e, he⟩ := hc
  have hcF : ∀ x ∈ F, x ∈ RegularReciprocityRestated.primePowerCyclotomicField p → c x = x := fun x hx hx' =>
    e.injective (by rw [he, h e x hx hx'])
  let S : ℕ → Set AbsGaloisRat := fun m => (DworkFamily.St.Gal (cyc (p ^ m)) : Set AbsGaloisRat) ∩ {g | c⁻¹ * g ∈ DworkFamily.St.Gal F}
  have hfin : ∀ m, IsFiniteOverRat (cyc (p ^ m)) := fun m => finiteDimensional_cyc _ (pow_pos (Fact.out : p.Prime).pos m)
  have hFF : IsFiniteOverRat F := inferInstance
  have hcl : ∀ m, IsClosed (S m) := fun m => by
    apply IsClosed.inter
    · exact Subgroup.isClosed_of_isOpen _ ((B.gal.2.1 _ (hfin m)).1)
    · exact (Subgroup.isClosed_of_isOpen _ ((B.gal.2.1 F hFF).1)).preimage (continuous_mul_left c⁻¹)
  have hne : ∀ m, (S m).Nonempty := fun m => by
    have key := (B.gal.2.2.2 (F ⊓ cyc (p ^ m)) (cyc (p ^ m)) F (hfin m) hFF inf_le_right inf_le_left
      (fun s _ x hx => cyc_stable _ s x hx)).1 rfl
    have hc' : c⁻¹ ∈ DworkFamily.St.Gal (F ⊓ cyc (p ^ m)) := by
      apply Subgroup.inv_mem
      rw [DworkFamily.St.Gal, IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      exact hcF x (IntermediateField.mem_inf.1 hx).1 (cyc_pow_le_cycP m (IntermediateField.mem_inf.1 hx).2)
    obtain ⟨g, hg, hg'⟩ := key _ hc'
    refine ⟨c * g, ?_, ?_⟩
    · have := Subgroup.inv_mem _ hg'; simpa [mul_inv_rev] using this
    · show c⁻¹ * (c * g) ∈ DworkFamily.St.Gal F; simpa using hg
  have hdir : Directed (· ⊇ ·) S := by
    intro i j
    refine ⟨max i j, ?_, ?_⟩
    · intro g hg
      exact ⟨(B.gal.1 (cyc (p ^ i)) (cyc (p ^ max i j))).1.2 (cyc_mono (le_max_left _ _)) hg.1, hg.2⟩
    · intro g hg
      exact ⟨(B.gal.1 (cyc (p ^ j)) (cyc (p ^ max i j))).1.2 (cyc_mono (le_max_right _ _)) hg.1, hg.2⟩
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S hdir hne
    (fun m => (hcl m).isCompact) hcl
  rw [Set.mem_iInter] at hg
  refine ⟨g, eps_one_of_fix g fun t m ht => ?_, fun x hx => ?_⟩
  · exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 (hg m).1 t (IntermediateField.subset_adjoin _ _ ht)
  · have h1 := (IntermediateField.mem_fixingSubgroup_iff _ _).1 (hg 0).2 x hx
    have h2 := congrArg c h1
    rw [AlgEquiv.mul_apply] at h2
    simpa [AlgEquiv.aut_inv] using h2

end RegularReciprocity.ReciprocityStatementComparison
end
end
section
open scoped NumberField Polynomial Matrix
open Polynomial NumberField IsDedekindDomain DworkFamily.St
noncomputable section
namespace RegularReciprocity.ReciprocityStatementComparison

def KindImpliesLocalCondition (k : RegularReciprocityRestated.Kind) (k' : St.Kind) : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (F : Fld) [NumberField F]
  (r : Rep p n) (μ : RegularReciprocityRestated.Emb F p → Multiset ℤ) (P : Ideal Zb), IsRep F r → RegularReciprocityRestated.RegGeo k F r μ → P.IsMaximal →
  (p : Zb) ∈ P → St.LocAt k' F P r

theorem kindImpliesLocalCondition_deRham (k : RegularReciprocityRestated.Kind) : KindImpliesLocalCondition k .dR := fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial

def PolarSym {p : ℕ} [Fact p.Prime] {n : ℕ} (F : Fld) (r : Rep p n) : Prop :=
  ∃ χ : AbsGaloisRat → Ql p, (∀ a ∈ DworkFamily.St.Gal F, ∀ b ∈ DworkFamily.St.Gal F, χ (a * b) = χ a * χ b) ∧ ContinuousOn χ (DworkFamily.St.Gal F) ∧
    ∀ c, RegularReciprocityRestated.IsCC c → (∀ g ∈ DworkFamily.St.Gal F, χ (c * g * c) = χ g) ∧ ∃ A : Matrix (Fin n) (Fin n) (Ql p), IsUnit A.det ∧
      ∀ g ∈ DworkFamily.St.Gal F, (r g).val.transpose * A * (r (c * g * c)).val = χ g • A

variable {p n : ℕ} [Fact p.Prime]

theorem polarSym_polar {F : Fld} {r : Rep p n} (h : PolarSym F r) : RegularReciprocityRestated.Polar false F r := by
  obtain ⟨χ, h1, h2, h3⟩ := h
  exact ⟨χ, h1, h2, fun c hc => by
    obtain ⟨_, A, hA, he⟩ := h3 c hc
    exact ⟨A, hA, fun h => absurd h (by decide), he⟩⟩

theorem pol_of {F : Fld} {r : Rep p n} (h : RegularReciprocityRestated.Polar true F r) : St.Pol F r := by
  obtain ⟨χ, _, _, h3⟩ := h
  refine ⟨χ, fun c hc => ?_⟩
  obtain ⟨A, hA, hs, he⟩ := h3 c hc
  exact ⟨Matrix.nonsingInvUnit A hA, hs rfl, he⟩

theorem polAny_of {F : Fld} {r : Rep p n} (h : PolarSym F r) : St.PolAny F r := by
  obtain ⟨χ, _, _, h3⟩ := h
  refine ⟨χ, fun c hc => ?_⟩
  obtain ⟨hχ, A, hA, he⟩ := h3 c hc
  exact ⟨hχ, Matrix.nonsingInvUnit A hA, he⟩

end RegularReciprocity.ReciprocityStatementComparison
end
end
section
open scoped NumberField Polynomial Matrix
open Polynomial NumberField IsDedekindDomain DworkFamily.St
noncomputable section
namespace RegularReciprocity.ReciprocityStatementComparison

theorem conv {k : RegularReciprocityRestated.Kind} {k' : St.Kind} (hk : KindImpliesLocalCondition k k') {Bf : ∀ (F : Fld) [NumberField F], Prop}
    {C : ∀ (p n : ℕ) [Fact p.Prime], Fld → Rep p n → Prop} (h : St.FontaineMazurLanglandsOn k' Bf C)
    (p : ℕ) [Fact p.Prime] (n : ℕ) (F : Fld) [NumberField F] (ι : Ql p ≃+* ℂ) (r : Rep p n)
    (μ : RegularReciprocityRestated.Emb F p → Multiset ℤ) (hn : 1 ≤ n) (hB : Bf F) (hrep : IsRep F r) (hC : C p n F r)
    (hgeo : RegularReciprocityRestated.RegGeo k F r μ) : ∃ π : RegularReciprocityRestated.Aut F n, RegularReciprocityRestated.Attached ι r π ∧ RegularReciprocityRestated.HasWt ι π μ :=
  aut_to ι hn r μ (h p n F ι (resμ μ) r hB (by omega)
    (regGeom_of (fun P hP hp => hk p n F r μ P hrep hgeo hP hp) hrep hgeo) hC)

theorem l4_gen {k : RegularReciprocityRestated.Kind} {k' : St.Kind} (hk : KindImpliesLocalCondition k k') (h : St.FontaineMazurIrreducible k') : RegularReciprocityRestated.L4 k := by
  intro p _ n F _ ι r μ hn hF hrep hirr hgeo
  exact conv hk h p n F ι r μ hn hF hrep hirr hgeo

theorem l4pure_gen (B : Basic) {k : RegularReciprocityRestated.Kind} {k' : St.Kind} (hk : KindImpliesLocalCondition k k') (h : St.FontaineMazurPureWeights k') :
    RegularReciprocityRestated.L4pure k := by
  intro p _ n F _ ι r μ hn hF hrep hirr hpure hcap hgeo
  exact aut_to ι hn r μ (h p n F ι (resμ μ) r hF (by omega)
    (regGeom_of (fun P hP hp => hk p n F r μ P hrep hgeo hP hp) hrep hgeo)
    (irrInf_of B hirr) (pure_of ι μ hpure) (realCyc_of B hcap))

end RegularReciprocity.ReciprocityStatementComparison
end
end
section
open scoped NumberField Polynomial Matrix
open Polynomial NumberField IsDedekindDomain DworkFamily.St
noncomputable section
namespace RegularReciprocity.ReciprocityStatementComparison

def TwistExponentHalfIntegral : Prop := ∀ (F : Fld) [NumberField F] (n : ℕ) (π : RegularReciprocityRestated.Aut F n), 1 ≤ n →
  (IsTotallyReal F ∨ IsCMField F) → RegularReciprocityRestated.RegAlg π → ∃ e : ℤ, π.s = (e : ℝ) / 2

def IndMax : Prop := ∀ (p : ℕ) [Fact p.Prime] (j : Qb →+* Ql p) (P : Ideal Zb), Ind j P → P.IsMaximal ∧ (p : Zb) ∈ P

variable {p n : ℕ} [Fact p.Prime]

def toForm {F : Fld} [NumberField F] (π : RegularReciprocityRestated.Aut F n) (hn : 1 ≤ n) : RamanujanSelberg.Form F := ⟨n, hn, π.φ, π.cusp⟩

theorem aut_eq {F : Fld} [NumberField F] (π : RegularReciprocityRestated.Aut F n) (e : ℤ) (he : π.s = (e : ℝ) / 2) :
    π = toAut π.φ π.cusp e := by
  cases π; simp only [toAut] at *; rw [he]

theorem regAlgTw_of {F : Fld} [NumberField F] (π : RegularReciprocityRestated.Aut F n) (hn : 1 ≤ n) (e : ℤ) (he : π.s = (e : ℝ) / 2)
    (h : RegularReciprocityRestated.RegAlg π) : UnitaryTraceFormula.RegAlgTw (toForm π hn) e := by
  intro τ
  obtain ⟨l, hl, hnd, hz⟩ := h τ
  refine ⟨l, hl, Multiset.Nodup.of_map _ hnd, fun z hz' => ?_⟩
  obtain ⟨m, hm⟩ := hz z hz'
  refine ⟨m, ?_⟩
  rw [he] at hm
  simp only [toForm]
  push_cast at hm ⊢
  rw [hm]; ring

theorem satAE_of_attached₂ {F : Fld} [NumberField F] (ι : Ql p ≃+* ℂ) (r : Rep p n) (π : RegularReciprocityRestated.Aut F n)
    (h : RegularReciprocityRestated.Attached ι r π) : St.HasSatakeAlmostEverywhere π.φ := by
  obtain ⟨B, hB⟩ := h
  exact TensorDualLaws.cof_of (Q := fun v => ∃ a, RamanujanSelberg.Sat v π.φ a)
    (q := fun P => ∀ v : RamanujanSelberg.Pl F, v.asIdeal = P.under (𝓞 F) → ∃ a, RamanujanSelberg.Sat v π.φ a)
    ⟨B, fun P hP o v hv => (hB P v hP o hv).imp fun _ h => h.1⟩
    (fun P hP h => h _ (TensorDualLaws.place_asIdeal_eq_under P hP))

theorem semisimple_of_restated_semisimple {F : Fld} {r : Rep p n} (h : RegularReciprocityRestated.IsSemisimpleOnSubgroup (DworkFamily.St.Gal F) r) : St.IsSemisimpleOver F r := by
  intro V hV
  obtain ⟨W, hc, hW⟩ := h V hV
  exact ⟨W, hW, hc⟩

theorem restated_L3irr_of_twistExponentHalfIntegral (hh : TwistExponentHalfIntegral) (h : St.GaloisRepresentationIrreducible) : RegularReciprocityRestated.L3irr := by
  intro p _ n F _ ι π r hn hF hra hrep hss hatt
  obtain ⟨e, he⟩ := hh F n π hn hF hra
  have hatt' : St.AttachedAlmostEverywhere ι π.φ e r := (attached_iff_attached_toAut ι π.φ π.cusp e hn r).2 (aut_eq π e he ▸ hatt)
  exact h p F ι (toForm π hn) e hF (regAlgTw_of π hn e he hra) (satAE_of_attached₂ ι r π hatt) r hrep (semisimple_of_restated_semisimple hss) hatt'

end RegularReciprocity.ReciprocityStatementComparison
end
end
section
open scoped NumberField Polynomial Matrix
open Polynomial NumberField IsDedekindDomain DworkFamily.St
noncomputable section
namespace RegularReciprocity.ReciprocityStatementComparison

theorem restated_L3geo_deRham (hh : TwistExponentHalfIntegral) (hu : St.StrongMultiplicityOneForAttached) (hi : IndMax) (h : St.GaloisRepresentationGeometric .dR) : RegularReciprocityRestated.L3geo .dR := by
  intro p _ n F _ ι π r hn hF hra hrep hss hatt
  obtain ⟨e, he⟩ := hh F n π hn hF hra
  have hatt' : St.AttachedAlmostEverywhere ι π.φ e r := (attached_iff_attached_toAut ι π.φ π.cusp e hn r).2 (aut_eq π e he ▸ hatt)
  obtain ⟨μ', hg, hw⟩ := h p F ι (toForm π hn) e hF (regAlgTw_of π hn e he hra) (satAE_of_attached₂ ι r π hatt) r hrep
    (semisimple_of_restated_semisimple hss) hatt'
  choose ext hext using fun τ => ext_emb (p := p) F τ
  have hμ : ∀ j, μ' j = μ' (ext (j.comp (algebraMap F Qb))) := by
    intro j
    have h1 := hw j
    have h2 := hw (ext (j.comp (algebraMap F Qb)))
    rw [hext] at h2
    have := (hu p n F ι π.φ π.φ e e r (by omega) π.cusp π.cusp hatt' hatt').2.2 _ _ _ h1 h2
    exact Multiset.map_injective (fun a b hab => by simpa using hab) this
  refine ⟨fun τ => μ' (ext τ), ⟨hg.unr, fun τ => ?_, fun j P hj => ?_⟩, ?_⟩
  · have := hg.reg (ext τ); exact ⟨this.2, this.1⟩
  · obtain ⟨hP, hp⟩ := hi p j P hj
    have := (hg.loc P hP hp).2 j hj
    rw [hμ j] at this
    exact ⟨this.1, this.1, this.2⟩
  · rw [aut_eq π e he]
    apply wt_to
    intro j
    unfold resμ
    show RamanujanSelberg.HasInfinitesimalCharacter _ _ (Multiset.map _ (μ' (ext (j.comp (algebraMap F Qb)))))
    rw [← hμ j]
    exact hw j

end RegularReciprocity.ReciprocityStatementComparison
end
end
section
open scoped NumberField Polynomial Matrix
open Polynomial NumberField IsDedekindDomain DworkFamily.St
noncomputable section
namespace RegularReciprocity.ReciprocityStatementComparison

theorem res_conj' {p : ℕ} [Fact p.Prime] {j j' : Qb →+* Ql p} {γ : Γ p} (h : ∀ x, j' x = γ (j x)) (g : Γ p) :
    res j' g = res j (γ⁻¹ * g * γ) := by
  refine AlgEquiv.ext fun x => j'.injective ?_
  have a : j' (res j' g x) = g (j' x) := PadicHodge.res_spec j' g x
  have b : j (res j (γ⁻¹ * g * γ) x) = (γ⁻¹ * g * γ) (j x) := PadicHodge.res_spec j _ x
  rw [a, h, h, b]; simp

theorem kindImpliesLocalCondition_potCrystalline (C : ∀ (p : ℕ) [Fact p.Prime], PadicHodgeComparison.Ctx p) : KindImpliesLocalCondition .pcris .pcr := by
  intro p _ n F _ r μ P hrep hgeo hP hp
  obtain ⟨j, hj⟩ := (C p).tr.ex P hP hp
  obtain ⟨U, le, hUo, hU⟩ := (hgeo.2.2 j P hj).2.1
  obtain ⟨F', a, c, e⟩ := (C p).tr.exact P j F hj inferInstance U le hUo
  refine ⟨F', a, c, fun j' hj' => ?_⟩
  obtain ⟨γ, hγ⟩ := (C p).tr.conj P j j' hj hj'
  refine ((C p).law.res n U (localGaloisSubgroup j' F' P) (pullbackToLocalGalois j r) (pullbackToLocalGalois j' r) 1 γ ((C p).tr.op P j' F' hj' c).1
    (fun g hg => ?_) fun g _ => ?_).1 hU
  · rw [← e]
    change res j (γ⁻¹ * g * γ) ∈ DecompositionGroupAt P ⊓ Gal F'
    rw [← res_conj' hγ]; exact hg
  · simp only [pullbackToLocalGalois, res_conj' hγ, one_mul, inv_one, mul_one]

end RegularReciprocity.ReciprocityStatementComparison
end
end
section
open scoped NumberField Polynomial Matrix
open Polynomial NumberField IsDedekindDomain DworkFamily.St
noncomputable section
namespace RegularReciprocity.ReciprocityStatementComparison
open World

theorem ram_conj (PI : CyclicBaseChange.TemperedOfCongruentAtInfinity) {k : Fld} [NumberField k] (hc : St.IsTotallyRealOrCM k) (π : W0.C k) (j : Qb →+* ℂ) (c0 : ℝ)
    (ha : ∀ z ∈ W0.inf π j, ∃ m : ℤ, z = (c0 : ℂ) + m) :
    W0.inf π (conjugateEmbedding₂ j) = (W0.inf π j).map (- ·) := by
  have ha' : ∀ z ∈ π.π.1.2.inf (j.comp (algebraMap k Qb)), ∃ m : ℤ, z = (c0 : ℂ) + m := ha
  have T := PI k hc π.π ⟨j.comp (algebraMap k Qb), fun x hx y hy => by
      obtain ⟨x', hx', rfl⟩ := Multiset.mem_map.1 hx
      obtain ⟨y', hy', rfl⟩ := Multiset.mem_map.1 hy
      obtain ⟨m, rfl⟩ := ha' x' hx'
      obtain ⟨m', rfl⟩ := ha' y' hy'
      exact ⟨m - m', by simp⟩⟩
  rw [TensorDualLaws.inf_eq, TensorDualLaws.inf_eq]
  show π.π.1.2.inf (AutomorphicRepresentationsGL.GaloisRepresentationBasics.conjugateEmbedding₄ (j.comp (algebraMap k Qb))) = _
  rw [AutomorphicRepresentationsGL.GaloisRepresentationBasics.inf_eq, AutomorphicRepresentationsGL.GaloisRepresentationBasics.inf_eq, AutomorphicRepresentationsGL.GaloisRepresentationBasics.embeddingParam_conj]
  simp only [AutomorphicRepresentationsGL.pz, Multiset.map_map, Function.comp]
  refine Multiset.map_congr rfl fun b hb => ?_
  have re0 := TensorDualLaws.exps T _ b hb
  obtain ⟨m, hm⟩ := ha' _ (by rw [AutomorphicRepresentationsGL.GaloisRepresentationBasics.inf_eq]; exact Multiset.mem_map_of_mem _ hb)
  have im0 : b.2.im = 0 := by
    have := congrArg Complex.im hm
    simpa using this
  have b0 : b.2 = 0 := Complex.ext re0 im0
  rw [b0]; push_cast; ring

theorem twistExponentHalfIntegral_of_laws (PI : CyclicBaseChange.TemperedOfCongruentAtInfinity) (D : W0.LDown) (Bs : W0.CuspFormBasicLaws) : TwistExponentHalfIntegral := by
  intro F _ n π hn hF hra
  obtain ⟨π0, hrk, -, hinf⟩ := D F n π.φ hF (by omega) π.cusp
  let j0 : Qb →+* ℂ := (IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨l, hl, -, hz⟩ := hra (j0.comp (algebraMap F Qb))
  obtain ⟨l', hl', -, hz'⟩ := hra ((conjugateEmbedding₂ j0).comp (algebraMap F Qb))
  have e1 : W0.inf π0 j0 = l := hinf j0 l hl
  have e2 : W0.inf π0 (conjugateEmbedding₂ j0) = l' := hinf _ l' hl'
  have hre : ∀ z ∈ W0.inf π0 j0, ∃ m : ℤ, z = ((((n : ℝ) - 1) / 2 - π.s : ℝ) : ℂ) + m := by
    rw [e1]; intro z hz0; obtain ⟨m, hm⟩ := hz z hz0
    exact ⟨m, by push_cast; linear_combination hm⟩
  have hc := ram_conj PI hF π0 j0 _ hre
  have hb := Bs F ⟨inferInstance, hF⟩ π0
  have hpos : 0 < (W0.inf π0 j0).card := by rw [(hb.2.2.2.2 j0).1]; exact hb.1
  rw [e1, e2] at hc
  rw [e1] at hpos
  obtain ⟨z, hzl⟩ := Multiset.card_pos_iff_exists_mem.1 hpos
  obtain ⟨m, hm⟩ := hz z hzl
  obtain ⟨m', hm'⟩ := hz' (-z) (by rw [hc]; exact Multiset.mem_map_of_mem _ hzl)
  refine ⟨(n : ℤ) - 1 + m + m', ?_⟩
  have h2 : ((2 * π.s : ℝ) : ℂ) = ((((n : ℤ) - 1 + m + m' : ℤ) : ℝ) : ℂ) := by
    push_cast; linear_combination hm + hm'
  have h3 : 2 * π.s = (((n : ℤ) - 1 + m + m' : ℤ) : ℝ) := Complex.ofReal_injective h2
  linarith

end RegularReciprocity.ReciprocityStatementComparison
end
end
section
open scoped NumberField Polynomial Matrix
open Polynomial NumberField IsDedekindDomain DworkFamily.St
noncomputable section
namespace RegularReciprocity
open ReciprocityStatementComparison

def AutomorphyCyclotomicIrreducible (k : RegularReciprocityRestated.Kind) : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (F : Fld) [NumberField F] (ι : Ql p ≃+* ℂ)
  (r : Rep p n) (μ : RegularReciprocityRestated.Emb F p → Multiset ℤ), 1 ≤ n → (IsTotallyReal F ∨ IsCMField F) → IsRep F r →
  RegularReciprocityRestated.Polar true F r → RegularReciprocityRestated.Irr (Gal (F ⊔ RegularReciprocityRestated.primePowerCyclotomicField p)) r →
  RegularReciprocityRestated.RegGeo k F r μ → ∃ π : RegularReciprocityRestated.Aut F n, RegularReciprocityRestated.Attached ι r π ∧ RegularReciprocityRestated.HasWt ι π μ
def AutomorphyRankTwo (k : RegularReciprocityRestated.Kind) : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (F : Fld) [NumberField F] (ι : Ql p ≃+* ℂ)
  (r : Rep p n) (μ : RegularReciprocityRestated.Emb F p → Multiset ℤ), 1 ≤ n → (IsTotallyReal F ∨ IsCMField F) → IsRep F r →
  n = 2 → RegularReciprocityRestated.Polar true F r → RegularReciprocityRestated.Irr (Gal F) r →
  RegularReciprocityRestated.RegGeo k F r μ → ∃ π : RegularReciprocityRestated.Aut F n, RegularReciprocityRestated.Attached ι r π ∧ RegularReciprocityRestated.HasWt ι π μ
def AutomorphyOddRank (k : RegularReciprocityRestated.Kind) : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (F : Fld) [NumberField F] (ι : Ql p ≃+* ℂ)
  (r : Rep p n) (μ : RegularReciprocityRestated.Emb F p → Multiset ℤ), 1 ≤ n → (IsTotallyReal F ∨ IsCMField F) → IsRep F r →
  Odd n → PolarSym F r → RegularReciprocityRestated.Irr (Gal F) r →
  RegularReciprocityRestated.RegGeo k F r μ → ∃ π : RegularReciprocityRestated.Aut F n, RegularReciprocityRestated.Attached ι r π ∧ RegularReciprocityRestated.HasWt ι π μ

theorem kindImpliesLocalCondition_potentiallyCrystalline : KindImpliesLocalCondition .pcris .pcr := kindImpliesLocalCondition_potCrystalline PadicHodgeComparison.ctx

theorem automorphy_cyclotomic_irreducible_of (B : Basic) {k : RegularReciprocityRestated.Kind} {k' : St.Kind} (hk : KindImpliesLocalCondition k k') (h : St.FontaineMazurCyclotomicIrred k') : AutomorphyCyclotomicIrreducible k :=
  fun p _ n F _ ι r μ hn hF hrep polarization_condition hirr hgeo =>
    conv hk h p n F ι r μ hn hF hrep ⟨irrInf_of B hirr, pol_of polarization_condition⟩ hgeo

theorem automorphy_rank_two_of {k : RegularReciprocityRestated.Kind} {k' : St.Kind} (hk : KindImpliesLocalCondition k k') (h : St.FontaineMazurRankTwo k') : AutomorphyRankTwo k :=
  fun p _ n F _ ι r μ hn hF hrep h2 polarization_condition hirr hgeo =>
    conv hk h p n F ι r μ hn hF hrep ⟨h2, hirr, pol_of polarization_condition⟩ hgeo

theorem automorphy_odd_rank_of {k : RegularReciprocityRestated.Kind} {k' : St.Kind} (hk : KindImpliesLocalCondition k k') (h : St.FontaineMazurOddRank k') : AutomorphyOddRank k :=
  fun p _ n F _ ι r μ hn hF hrep ho polarization_condition hirr hgeo =>
    conv hk h p n F ι r μ hn hF hrep ⟨ho, hirr, polAny_of polarization_condition⟩ hgeo

theorem restated_l4_of_l4 (B : Basic) (H : Hodge) : (St.FontaineMazurIrreducible .dR → ∀ k, RegularReciprocityRestated.L4 k) ∧ (St.FontaineMazurIrreducible .pcr → RegularReciprocityRestated.L4 .pcris) :=
  ⟨fun h k => l4_gen (kindImpliesLocalCondition_deRham k) h, fun h => l4_gen kindImpliesLocalCondition_potentiallyCrystalline h⟩

theorem restated_l4pure_of_l4pure (B : Basic) (H : Hodge) :
    (St.FontaineMazurPureWeights .dR → ∀ k, RegularReciprocityRestated.L4pure k) ∧ (St.FontaineMazurPureWeights .pcr → RegularReciprocityRestated.L4pure .pcris) :=
  ⟨fun h k => l4pure_gen B (kindImpliesLocalCondition_deRham k) h, fun h => l4pure_gen B kindImpliesLocalCondition_potentiallyCrystalline h⟩

theorem restated_automorphy_of_fontaineMazur (B : Basic) (H : Hodge) :
    (∀ k, (St.FontaineMazurCyclotomicIrred .dR → AutomorphyCyclotomicIrreducible k) ∧ (St.FontaineMazurRankTwo .dR → AutomorphyRankTwo k) ∧ (St.FontaineMazurOddRank .dR → AutomorphyOddRank k)) ∧
    (St.FontaineMazurCyclotomicIrred .pcr → AutomorphyCyclotomicIrreducible .pcris) ∧ (St.FontaineMazurRankTwo .pcr → AutomorphyRankTwo .pcris) ∧ (St.FontaineMazurOddRank .pcr → AutomorphyOddRank .pcris) ∧
    (St.FontaineMazurIrreducible .dR → ∀ k, RegularReciprocityRestated.RegularFontaineMazur k) :=
  ⟨fun k => ⟨automorphy_cyclotomic_irreducible_of B (kindImpliesLocalCondition_deRham k), automorphy_rank_two_of (kindImpliesLocalCondition_deRham k), automorphy_odd_rank_of (kindImpliesLocalCondition_deRham k)⟩,
    automorphy_cyclotomic_irreducible_of B kindImpliesLocalCondition_potentiallyCrystalline, automorphy_rank_two_of kindImpliesLocalCondition_potentiallyCrystalline, automorphy_odd_rank_of kindImpliesLocalCondition_potentiallyCrystalline, fun h k => restated_L12_of_L4_deRham h k⟩

theorem twistExponentHalfIntegral_holds : TwistExponentHalfIntegral := twistExponentHalfIntegral_of_laws CyclicBaseChange.Top.pInf w0_down w0_bas

theorem indMax_closed : IndMax := fun p _ _ _ h => PadicHodgeComparison.ind_max (PadicHodgeComparison.ctx p) h

theorem restated_l3irr_of_l3irr (B : Basic) (H : Hodge) : St.GaloisRepresentationIrreducible → RegularReciprocityRestated.L3irr := restated_L3irr_of_twistExponentHalfIntegral twistExponentHalfIntegral_holds

theorem restated_l3geo_of_l3geo_deRham (B : Basic) (H : Hodge) : St.GaloisRepresentationGeometric .dR → RegularReciprocityRestated.L3geo .dR :=
  restated_L3geo_deRham twistExponentHalfIntegral_holds (RegularReciprocity.uniq B).2 indMax_closed

end RegularReciprocity
end
end
