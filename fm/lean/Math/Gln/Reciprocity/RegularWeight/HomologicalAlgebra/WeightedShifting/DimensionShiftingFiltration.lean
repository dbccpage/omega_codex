import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.PairMorphismsTransfer
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.DegreeShifting.HeckeActionStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.HeckeSystem
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.GroupCohomology.CochainMaps
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeightedShifting.CoefficientAnnihilationFiltration
open ArithmeticGroupCohomology.HochschildSerrePairMaps
theorem smul_coh {T G : Type} [CommRing T] [Group G] (A : Rep T G) (t : T) (ht : ∀ v : A.V, t • v = 0) (n : ℕ)
    (x : groupCohomology A n) : t • x = 0 := by
  induction x using groupCohomology_induction_on with
  | h z =>
    have hz : t • z = 0 := by
      apply (ModuleCat.mono_iff_injective (iCocycles A n)).1 inferInstance
      rw [map_smul, map_zero]
      funext γ
      exact ht _
    rw [← map_smul, hz, map_zero]
variable {T Γ : Type} [CommRing T] [Group Γ] (N : Subgroup Γ) [N.Normal]
theorem step (I : Ideal T) (n : ℕ) : ∀ M : Rep T Γ,
    (∀ b c, b + 1 + c = n → ∀ t ∈ I, ∀ z : groupCohomology (cohomologyQuotientRep N M (b + 1)) c, t • z = 0) →
    ∀ t ∈ I ^ n, ∀ x : groupCohomology M n, t • x ∈ LinearMap.range ((inflationRepMap N M).coh n) := by
  induction n with
  | zero => exact fun M _ t _ x => inf_surj N M _
  | succ n ih =>
    intro M h t ht
    rw [pow_succ] at ht
    refine Submodule.mul_induction_on ht (fun r hr s hs x => ?_) (fun u v hu hv x => ?_)
    · obtain ⟨y, rfl⟩ := ((dimensionShiftShortExact M).ex1 n x).1 (groupCohomology_coind_succ_eq_zero M n _)
      obtain ⟨a, ha⟩ := ih (shift M) (fun b c e u hu z =>
        coh_inj (cohomologyQuotientConnecting N (dimensionShiftShortExact M) (b + 1)) ⟨dimensionShift_res_connecting_injective N M b, dimensionShift_res_connecting_surjective N M (b + 1)⟩ c _ (by
          rw [map_smul]
          exact h (b + 1) c (by omega) u hu _)) r hr y
      rw [mul_comm, mul_smul, ← map_smul, ← ha, ← map_smul, ← map_smul]
      refine lowStep N M n _ ?_
      rw [map_smul]
      exact h 0 n (by omega) s hs _
    · rw [add_smul]
      exact Submodule.add_mem _ (hu x) (hv x)
end WeightedShifting.CoefficientAnnihilationFiltration
end
end
section
open CategoryTheory groupCohomology
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeightedShifting
open ArithmeticGroupCohomology.HochschildSerrePairMaps
theorem nilI_holds : HochschildSerreIdealPower := by
  intro T Γ _ _ N _ M I n hk t ht x
  rw [pow_succ] at ht
  refine Submodule.mul_induction_on ht (fun r hr s hs => ?_) (fun u v hu hv => ?_)
  · obtain ⟨a, ha⟩ := CoefficientAnnihilationFiltration.step N I n M (fun b c e u hu z =>
      CoefficientAnnihilationFiltration.smul_coh (cohomologyQuotientRep N M (b + 1)) u (fun v => hk (b + 1) (by omega) u hu v) c z) r hr x
    rw [mul_comm, mul_smul, ← ha, ← map_smul,
      CoefficientAnnihilationFiltration.smul_coh (cohomologyQuotientRep N M 0) s (fun v => hk 0 (Nat.zero_le _) s hs v) n a, map_zero]
  · rw [add_smul, hu, hv, add_zero]
end WeightedShifting
end
end
section
open groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace CocycleDescent
open ArithmeticGroupCohomology (IsCoc IsCob)
variable {T Γ Γ' : Type} [CommRing T] [Group Γ] [Group Γ'] {M' : Rep T Γ'} {M : Rep T Γ} {q n : ℕ}
  (C : ((Fin q → Γ') → M'.V) →ₗ[T] ((Fin n → Γ) → M.V))

theorem i_inj {k G : Type} [CommRing k] [Group G] (A : Rep k G) (m : ℕ) : Function.Injective (iCocycles A m) :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

def mapCocycle (hc : ∀ z, IsCoc M' q z → IsCoc M n (C z)) (z : cocycles M' q) : cocycles M n :=
  cocyclesMk (C (iCocycles M' q z)) (hc _ (ArithmeticGroupCohomology.CupProductInjectivity₂.d_cocycle M' q z))

theorem i_mapCocycle (hc : ∀ z, IsCoc M' q z → IsCoc M n (C z)) (z : cocycles M' q) :
    iCocycles M n (mapCocycle C hc z) = C (iCocycles M' q z) :=
  iCocycles_mk _ (hc _ (ArithmeticGroupCohomology.CupProductInjectivity₂.d_cocycle M' q z))

def mappedCocycleClass (hc : ∀ z, IsCoc M' q z → IsCoc M n (C z)) : cocycles M' q →ₗ[T] groupCohomology M n where
  toFun z := (π M n).hom (mapCocycle C hc z)
  map_add' z w := by
    have e : mapCocycle C hc (z + w) = mapCocycle C hc z + mapCocycle C hc w := i_inj M n (by
      rw [map_add, i_mapCocycle, i_mapCocycle, i_mapCocycle, map_add, map_add])
    rw [e, map_add]
  map_smul' t z := by
    have e : mapCocycle C hc (t • z) = t • mapCocycle C hc z := i_inj M n (by
      rw [map_smul, i_mapCocycle, i_mapCocycle, map_smul, map_smul])
    rw [e, map_smul]
    rfl

theorem exists_desc (hc : ∀ z, IsCoc M' q z → IsCoc M n (C z)) (hb : ∀ z, IsCob M' q z → IsCob M n (C z)) :
    ∃ α : groupCohomology M' q →ₗ[T] groupCohomology M n,
      (∀ z : cocycles M' q, ∃ z' : cocycles M n, iCocycles M n z' = C (iCocycles M' q z) ∧
        α ((π M' q).hom z) = (π M n).hom z') ∧
      ((∀ z, IsCoc M' q z → IsCob M n (C z) → IsCob M' q z) → Function.Injective α) := by
  let P : cocycles M' q →ₗ[T] groupCohomology M' q := (π M' q).hom
  have hP : Function.Surjective P := ArithmeticGroupCohomology.CupProductInjectivity₂.pi_surj M' q
  have hk : LinearMap.ker P ≤ LinearMap.ker (mappedCocycleClass C hc) := fun z hz => by
    have h1 : (π M' q).hom z = 0 := hz
    show (π M n).hom (mapCocycle C hc z) = 0
    refine (ArithmeticGroupCohomology.CupProductInjectivity₂.pi_zero_iff M n _).2 ?_
    rw [i_mapCocycle]
    exact hb _ ((ArithmeticGroupCohomology.CupProductInjectivity₂.pi_zero_iff M' q z).1 h1)
  let e := LinearMap.quotKerEquivOfSurjective P hP
  let α : groupCohomology M' q →ₗ[T] groupCohomology M n :=
    (LinearMap.ker P).liftQ (mappedCocycleClass C hc) hk ∘ₗ e.symm.toLinearMap
  have hα : ∀ z, α (P z) = (π M n).hom (mapCocycle C hc z) := fun z => by
    show (LinearMap.ker P).liftQ (mappedCocycleClass C hc) hk (e.symm (P z)) = _
    have : e.symm (P z) = Submodule.Quotient.mk z := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    rw [this, Submodule.liftQ_apply]; rfl
  refine ⟨α, fun z => ⟨mapCocycle C hc z, i_mapCocycle C hc z, hα z⟩, fun H => ?_⟩
  refine (injective_iff_map_eq_zero α).2 fun x hx => ?_
  obtain ⟨z, rfl⟩ := hP x
  rw [hα, ArithmeticGroupCohomology.CupProductInjectivity₂.pi_zero_iff, i_mapCocycle] at hx
  exact (ArithmeticGroupCohomology.CupProductInjectivity₂.pi_zero_iff M' q z).2 (H _ (ArithmeticGroupCohomology.CupProductInjectivity₂.d_cocycle M' q z) hx)

end CocycleDescent
end WeightedShifting
end
end
section
open CategoryTheory groupCohomology
open ArithmeticGroupCohomology (Level Fn transl)
open AutomorphicCohomology (coefficientCohomology coefficientModule)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeightedShifting.AnnihilationTranslation

theorem kills_map {T₁ T : Type} [CommRing T₁] [CommRing T] (f : T₁ →+* T) (I : Ideal T₁) (M : Type) [AddCommGroup M]
    [Module T M] (h : ∀ t ∈ I, ∀ x : M, f t • x = 0) : Kills (I.map f) M := by
  have hle : I.map f ≤ Module.annihilator T M := by
    rw [Ideal.map_le_iff_le_comap]
    intro t ht
    rw [Ideal.mem_comap, Module.mem_annihilator]
    exact h t ht
  intro t ht x
  exact Module.mem_annihilator.1 (hle ht) x

theorem kills_sup {T : Type} [CommRing T] (A B : Ideal T) (M : Type) [AddCommGroup M] [Module T M]
    (hA : Kills A M) (hB : Kills B M) : Kills (A ⊔ B) M := by
  intro t ht x
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 ht
  rw [add_smul, hA u hu x, hB v hv x, add_zero]

theorem kills_mono {T : Type} [CommRing T] {A B : Ideal T} (M : Type) [AddCommGroup M] [Module T M]
    (h : A ≤ B) (hB : Kills B M) : Kills A M := fun t ht x => hB t (h ht) x

variable {S : Type} [CommRing S]

theorem triv_mem {G N : Type} [Group G] [AddCommGroup N] [Module S N] {K : Subgroup G} {f : G → N} :
    f ∈ (Level.triv S K).sub N ↔ ∀ k ∈ K, ∀ g, f (g * k) = f g := by
  constructor
  · intro h k hk g
    have := h ⟨k, hk⟩ g
    simpa [Level.triv] using this
  · intro h k g
    have := h k.1 k.2 g
    simpa [Level.triv] using this

theorem transl_pi {G X N : Type} [Group G] [AddCommGroup N] [Module S N] (t : MonoidAlgebra S G) (F : G → X → N)
    (g : G) (x : X) : transl (X → N) t F g x = transl N t (fun y => F y x) g := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [hs, ht]
  | single h c => simp [ArithmeticGroupCohomology.transl_single]

theorem transl_map {G Q N : Type} [Group G] [Group Q] [AddCommGroup N] [Module S N] {j : G →* Q} (qq : Q)
    (hq : ∀ h, j h * qq = qq * j h) (x : MonoidAlgebra S G) (f : Q → N) (g : G) :
    transl N (MonoidAlgebra.mapDomain j x) f (j g * qq) = transl N x (fun y => f (j y * qq)) g := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [MonoidAlgebra.mapDomain_add, hs, ht]
  | single h c =>
    have e1 : j g * qq * j h = j (g * h) * qq := by rw [map_mul, mul_assoc, ← hq, mul_assoc]
    rw [MonoidAlgebra.mapDomain_single, ArithmeticGroupCohomology.transl_single, ArithmeticGroupCohomology.transl_single, e1]

end WeightedShifting.AnnihilationTranslation
end
end
section
open CategoryTheory groupCohomology
open ArithmeticGroupCohomology (Level Fn transl)
open AutomorphicCohomology (coefficientCohomology coefficientModule)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeightedShifting.CutoffAnnihilation
open WeightedShifting.AnnihilationTranslation
variable {S T₁ T 𝒢 𝒬 Γ Qg N J : Type} [CommRing S] [CommRing T₁] [Algebra S T₁] [CommRing T] [Algebra S T]
  [Group 𝒢] [Group 𝒬] [Group Γ] [Group Qg] [AddCommGroup N] [Module S N]
  {K : Subgroup 𝒢} {KP : Subgroup 𝒬} {j : 𝒢 →* 𝒬}
  {b : (Level.triv S KP).Act T} {a : (Level.triv S K).Act T₁}

def cut (hK : ∀ k ∈ K, j k ∈ KP) (q : J → 𝒬) (hq : ∀ i h, j h * q i = q i * j h) : Fn b N →+ Fn a (J → N) :=
  AddMonoidHom.mk' (fun f => ⟨fun g i => f.val (j g * q i), triv_mem.2 fun k hk g => funext fun i => by
    show f.val (j (g * k) * q i) = f.val (j g * q i)
    rw [map_mul, mul_assoc, hq, ← mul_assoc]
    exact triv_mem.1 f.2 _ (hK k hk) _⟩) (fun f f' => rfl)

theorem cut_val (hK : ∀ k ∈ K, j k ∈ KP) (q : J → 𝒬) (hq : ∀ i h, j h * q i = q i * j h) (f : Fn b N) (g : 𝒢) (i : J) :
    (cut (a := a) hK q hq f).val g i = f.val (j g * q i) := rfl

theorem kill_one (K : Subgroup 𝒢) (KP : Subgroup 𝒬) (j : 𝒢 →* 𝒬) (ι : Γ →* 𝒢) (ιP : Qg →* 𝒬) (e : Γ →* Qg)
    (b : (Level.triv S KP).Act T) (a : (Level.triv S K).Act T₁) (f₁ : T₁ →+* T) (q : J → 𝒬)
    (he : Function.Injective e) (hι : ∀ γ, ιP (e γ) = j (ι γ))
    (hq : ∀ i h, j h * q i = q i * j h) (hK : ∀ k ∈ K, j k ∈ KP)
    (hbij : ∀ F : 𝒢 → J → N, F ∈ (Level.triv S K).sub (J → N) →
      ∃! f : 𝒬 → N, f ∈ (Level.triv S KP).sub N ∧ ∀ g i, f (j g * q i) = F g i)
    (ha : ∀ t, b.op (f₁ t) - MonoidAlgebra.mapDomain j (a.op t) ∈ (Level.triv S KP).ideal)
    (k : ℕ) (I : Ideal T₁) (hk : Kills I (coefficientCohomology a (1 : Representation S Γ (J → N)) ι k)) :
    Kills (I.map f₁) (groupCohomology (Rep.res e.range.subtype (coefficientModule b (1 : Representation S Qg N) ιP)) k) := by
  refine kills_map f₁ I _ fun t ht y => ?_
  refine AutomorphicCohomology.CocycleAdditiveEquivalence.kill_family (Rep.res e.range.subtype (coefficientModule b (1 : Representation S Qg N) ιP))
    (coefficientModule a (1 : Representation S Γ (J → N)) ι) (MonoidHom.ofInjective he)
    (fun _ : Unit => cut (b := b) (a := a) hK q hq) ?_ ?_ t (f₁ t) ?_ k (hk t ht) y
  · intro _ g (f : Fn b N)
    refine Subtype.ext (funext fun y => funext fun i => ?_)
    show (1 : Representation S Qg N) (e g) (f.val ((ιP (e g))⁻¹ * (j y * q i))) =
      (1 : Representation S Γ (J → N)) g (fun i => f.val (j ((ι g)⁻¹ * y) * q i)) i
    simp only [MonoidHom.one_apply, Module.End.one_apply]
    rw [hι, map_mul, map_inv, mul_assoc]
  · constructor
    · intro (f : Fn b N) (f' : Fn b N) h
      have hv : ∀ g i, f.val (j g * q i) = f'.val (j g * q i) := fun g i =>
        congrFun (congrArg (fun u : Fn a (J → N) => u.val g) (congrFun h ())) i
      obtain ⟨u, -, hu⟩ := hbij (fun g i => f.val (j g * q i)) (cut (b := b) (a := a) hK q hq f).2
      have h1 := hu f.val ⟨f.2, fun _ _ => rfl⟩
      have h2 := hu f'.val ⟨f'.2, fun g i => (hv g i).symm⟩
      exact Subtype.ext (h1.trans h2.symm)
    · intro (F : Unit → Fn a (J → N))
      obtain ⟨u, ⟨hu, hu'⟩, -⟩ := hbij (F ()).val (F ()).2
      exact ⟨⟨u, hu⟩, funext fun _ => Subtype.ext (funext fun g => funext fun i => hu' g i)⟩
  · intro _ (f : Fn b N)
    refine Subtype.ext (funext fun g => funext fun i => ?_)
    show transl N (b.op (f₁ t)) f.val (j g * q i) = transl (J → N) (a.op t) (fun y i => f.val (j y * q i)) g i
    have h1 : transl N (b.op (f₁ t)) f.val = transl N (MonoidAlgebra.mapDomain j (a.op t)) f.val :=
      Level.Act.congr N (ha t) f.2
    rw [transl_pi, h1, transl_map (q i) (hq i)]

end WeightedShifting.CutoffAnnihilation
end
end
section
open CategoryTheory groupCohomology
open ArithmeticGroupCohomology (Level Fn transl)
open AutomorphicCohomology (coefficientCohomology coefficientModule)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeightedShifting.ProductFactorNormal
open WeightedShifting.AnnihilationTranslation
variable {S 𝒢 𝒢' Γ Γ' N : Type} [CommRing S] [Group 𝒢] [Group 𝒢'] [Group Γ] [Group Γ'] [AddCommGroup N] [Module S N]

theorem glue_inl (K : Subgroup 𝒢) (K' : Subgroup 𝒢') (F : 𝒢 → 𝒢' ⧸ K' → N) (hF : F ∈ (Level.triv S K).sub (𝒢' ⧸ K' → N)) :
    ∃! f : 𝒢 × 𝒢' → N, f ∈ (Level.triv S (K.prod K')).sub N ∧
      ∀ g i, f (MonoidHom.inl 𝒢 𝒢' g * ((1 : 𝒢), i.out)) = F g i := by
  refine ⟨fun x => F x.1 (QuotientGroup.mk x.2), ⟨triv_mem.2 ?_, ?_⟩, ?_⟩
  · rintro ⟨k, k'⟩ ⟨hk, hk'⟩ ⟨g, g'⟩
    show F (g * k) (QuotientGroup.mk (g' * k')) = F g (QuotientGroup.mk g')
    rw [QuotientGroup.mk_mul_of_mem _ hk']
    exact congrFun (triv_mem.1 hF k hk g) _
  · intro g i
    show F (g * 1) (QuotientGroup.mk (1 * i.out)) = F g i
    simp
  · rintro f ⟨hf, h⟩
    funext ⟨g, g'⟩
    have h1 := h g (QuotientGroup.mk g')
    have hmem : (QuotientGroup.mk g' : 𝒢' ⧸ K').out⁻¹ * g' ∈ K' := QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
    have h2 := triv_mem.1 hf ((1 : 𝒢), (QuotientGroup.mk g' : 𝒢' ⧸ K').out⁻¹ * g') ⟨K.one_mem, hmem⟩
      (g, (QuotientGroup.mk g' : 𝒢' ⧸ K').out)
    have e1 : MonoidHom.inl 𝒢 𝒢' g * ((1 : 𝒢), (QuotientGroup.mk g' : 𝒢' ⧸ K').out) =
        (g, (QuotientGroup.mk g' : 𝒢' ⧸ K').out) := by simp
    have e2 : (g, (QuotientGroup.mk g' : 𝒢' ⧸ K').out) *
        ((1 : 𝒢), (QuotientGroup.mk g' : 𝒢' ⧸ K').out⁻¹ * g') = (g, g') := by simp
    rw [e1] at h1
    rw [e2] at h2
    exact h2.trans h1

theorem glue_inr (K : Subgroup 𝒢) (K' : Subgroup 𝒢') (F : 𝒢' → 𝒢 ⧸ K → N) (hF : F ∈ (Level.triv S K').sub (𝒢 ⧸ K → N)) :
    ∃! f : 𝒢 × 𝒢' → N, f ∈ (Level.triv S (K.prod K')).sub N ∧
      ∀ g i, f (MonoidHom.inr 𝒢 𝒢' g * (i.out, (1 : 𝒢'))) = F g i := by
  refine ⟨fun x => F x.2 (QuotientGroup.mk x.1), ⟨triv_mem.2 ?_, ?_⟩, ?_⟩
  · rintro ⟨k, k'⟩ ⟨hk, hk'⟩ ⟨g, g'⟩
    show F (g' * k') (QuotientGroup.mk (g * k)) = F g' (QuotientGroup.mk g)
    rw [QuotientGroup.mk_mul_of_mem _ hk]
    exact congrFun (triv_mem.1 hF k' hk' g') _
  · intro g i
    show F (g * 1) (QuotientGroup.mk (1 * i.out)) = F g i
    simp
  · rintro f ⟨hf, h⟩
    funext ⟨g, g'⟩
    have h1 := h g' (QuotientGroup.mk g)
    have hmem : (QuotientGroup.mk g : 𝒢 ⧸ K).out⁻¹ * g ∈ K := QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
    have h2 := triv_mem.1 hf ((QuotientGroup.mk g : 𝒢 ⧸ K).out⁻¹ * g, (1 : 𝒢')) ⟨hmem, K'.one_mem⟩
      ((QuotientGroup.mk g : 𝒢 ⧸ K).out, g')
    have e1 : MonoidHom.inr 𝒢 𝒢' g' * ((QuotientGroup.mk g : 𝒢 ⧸ K).out, (1 : 𝒢')) =
        ((QuotientGroup.mk g : 𝒢 ⧸ K).out, g') := by simp
    have e2 : ((QuotientGroup.mk g : 𝒢 ⧸ K).out, g') *
        ((QuotientGroup.mk g : 𝒢 ⧸ K).out⁻¹ * g, (1 : 𝒢')) = (g, g') := by simp
    rw [e1] at h1
    rw [e2] at h2
    exact h2.trans h1

theorem normal_inl : (MonoidHom.inl Γ Γ').range.Normal := by
  constructor
  rintro _ ⟨x, rfl⟩ ⟨g, g'⟩
  exact ⟨g * x * g⁻¹, by simp⟩

theorem normal_inr : (MonoidHom.inr Γ Γ').range.Normal := by
  constructor
  rintro _ ⟨x, rfl⟩ ⟨g, g'⟩
  exact ⟨g' * x * g'⁻¹, by simp⟩

end WeightedShifting.ProductFactorNormal
namespace WeightedShifting
open WeightedShifting.AnnihilationTranslation

theorem prodI_holds : ProductFactorOperators := by
  intro S T₁ T₂ T 𝒢₁ 𝒢₂ Γ₁ Γ₂ N _ _ _ _ _ _ _ _ _ _ _ _ _ K₁ K₂ ι₁ ι₂ a₁ a₂ b f₁ f₂ I₁ I₂ n h₁ h₂ hk₁ hk₂
  have e1 : Kills ((I₁.map f₁) ^ (n + 1)) (coefficientCohomology b (1 : Representation S (Γ₁ × Γ₂) N) (ι₁.prodMap ι₂) n) := by
    have := ProductFactorNormal.normal_inl (Γ := Γ₁) (Γ' := Γ₂)
    exact nilI_holds T (Γ₁ × Γ₂) (MonoidHom.inl Γ₁ Γ₂).range _ (I₁.map f₁) n fun j hj =>
      CutoffAnnihilation.kill_one K₁ (K₁.prod K₂) (MonoidHom.inl 𝒢₁ 𝒢₂) ι₁ (ι₁.prodMap ι₂) (MonoidHom.inl Γ₁ Γ₂) b a₁ f₁
        (fun i : 𝒢₂ ⧸ K₂ => ((1 : 𝒢₁), i.out)) (fun x y h => congrArg Prod.fst h) (fun γ => by simp)
        (fun i h => by simp) (fun k hk => ⟨hk, K₂.one_mem⟩)
        (fun F hF => ProductFactorNormal.glue_inl K₁ K₂ F hF) h₁ j I₁ (hk₁ j hj _)
  have e2 : Kills ((I₂.map f₂) ^ (n + 1)) (coefficientCohomology b (1 : Representation S (Γ₁ × Γ₂) N) (ι₁.prodMap ι₂) n) := by
    have := ProductFactorNormal.normal_inr (Γ := Γ₁) (Γ' := Γ₂)
    exact nilI_holds T (Γ₁ × Γ₂) (MonoidHom.inr Γ₁ Γ₂).range _ (I₂.map f₂) n fun j hj =>
      CutoffAnnihilation.kill_one K₂ (K₁.prod K₂) (MonoidHom.inr 𝒢₁ 𝒢₂) ι₂ (ι₁.prodMap ι₂) (MonoidHom.inr Γ₁ Γ₂) b a₂ f₂
        (fun i : 𝒢₁ ⧸ K₁ => (i.out, (1 : 𝒢₂))) (fun x y h => congrArg Prod.snd h) (fun γ => by simp)
        (fun i h => by simp) (fun k hk => ⟨K₁.one_mem, hk⟩)
        (fun F hF => ProductFactorNormal.glue_inr K₁ K₂ F hF) h₂ j I₂ (hk₂ j hj _)
  have hle : (I₁.map f₁ ⊔ I₂.map f₂) ^ (2 * n + 2) ≤ (I₁.map f₁) ^ (n + 1) ⊔ (I₂.map f₂) ^ (n + 1) := by
    rw [show 2 * n + 2 = (n + 1) + (n + 1) by ring]
    exact Ideal.sup_pow_add_le_pow_sup_pow
  exact kills_mono _ hle (kills_sup _ _ _ e1 e2)

end WeightedShifting
end
end
section
open groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace CocycleImageDescent
open ArithmeticGroupCohomology (IsCoc IsCob)
variable {T Γ Γ' : Type} [CommRing T] [Group Γ] [Group Γ'] {M' : Rep T Γ'} {M : Rep T Γ} {q n : ℕ}
  (C : ((Fin q → Γ') → M'.V) →ₗ[T] ((Fin n → Γ) → M.V))

theorem i_inj {k G : Type} [CommRing k] [Group G] (A : Rep k G) (m : ℕ) : Function.Injective (iCocycles A m) :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

def mapCocycle (hc : ∀ z, IsCoc M' q z → IsCoc M n (C z)) (z : cocycles M' q) : cocycles M n :=
  cocyclesMk (C (iCocycles M' q z)) (hc _ (ArithmeticGroupCohomology.CupProductInjectivity₂.d_cocycle M' q z))

theorem i_mapCocycle (hc : ∀ z, IsCoc M' q z → IsCoc M n (C z)) (z : cocycles M' q) :
    iCocycles M n (mapCocycle C hc z) = C (iCocycles M' q z) :=
  iCocycles_mk _ (hc _ (ArithmeticGroupCohomology.CupProductInjectivity₂.d_cocycle M' q z))

def mappedCocycleClassMap (hc : ∀ z, IsCoc M' q z → IsCoc M n (C z)) : cocycles M' q →ₗ[T] groupCohomology M n where
  toFun z := (π M n).hom (mapCocycle C hc z)
  map_add' z w := by
    have e : mapCocycle C hc (z + w) = mapCocycle C hc z + mapCocycle C hc w := i_inj M n (by
      rw [map_add, i_mapCocycle, i_mapCocycle, i_mapCocycle, map_add, map_add])
    rw [e, map_add]
  map_smul' t z := by
    have e : mapCocycle C hc (t • z) = t • mapCocycle C hc z := i_inj M n (by
      rw [map_smul, i_mapCocycle, i_mapCocycle, map_smul, map_smul])
    rw [e, map_smul]
    rfl

theorem exists_desc (hc : ∀ z, IsCoc M' q z → IsCoc M n (C z)) (hb : ∀ z, IsCob M' q z → IsCob M n (C z)) :
    ∃ α : groupCohomology M' q →ₗ[T] groupCohomology M n,
      (∀ z : cocycles M' q, ∃ z' : cocycles M n, iCocycles M n z' = C (iCocycles M' q z) ∧
        α ((π M' q).hom z) = (π M n).hom z') ∧
      ((∀ z, IsCoc M' q z → IsCob M n (C z) → IsCob M' q z) → Function.Injective α) := by
  let P : cocycles M' q →ₗ[T] groupCohomology M' q := (π M' q).hom
  have hP : Function.Surjective P := ArithmeticGroupCohomology.CupProductInjectivity₂.pi_surj M' q
  have hk : LinearMap.ker P ≤ LinearMap.ker (mappedCocycleClassMap C hc) := fun z hz => by
    have h1 : (π M' q).hom z = 0 := hz
    show (π M n).hom (mapCocycle C hc z) = 0
    refine (ArithmeticGroupCohomology.CupProductInjectivity₂.pi_zero_iff M n _).2 ?_
    rw [i_mapCocycle]
    exact hb _ ((ArithmeticGroupCohomology.CupProductInjectivity₂.pi_zero_iff M' q z).1 h1)
  let e := LinearMap.quotKerEquivOfSurjective P hP
  let α : groupCohomology M' q →ₗ[T] groupCohomology M n :=
    (LinearMap.ker P).liftQ (mappedCocycleClassMap C hc) hk ∘ₗ e.symm.toLinearMap
  have hα : ∀ z, α (P z) = (π M n).hom (mapCocycle C hc z) := fun z => by
    show (LinearMap.ker P).liftQ (mappedCocycleClassMap C hc) hk (e.symm (P z)) = _
    have : e.symm (P z) = Submodule.Quotient.mk z := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    rw [this, Submodule.liftQ_apply]; rfl
  refine ⟨α, fun z => ⟨mapCocycle C hc z, i_mapCocycle C hc z, hα z⟩, fun H => ?_⟩
  refine (injective_iff_map_eq_zero α).2 fun x hx => ?_
  obtain ⟨z, rfl⟩ := hP x
  rw [hα, ArithmeticGroupCohomology.CupProductInjectivity₂.pi_zero_iff, i_mapCocycle] at hx
  exact (ArithmeticGroupCohomology.CupProductInjectivity₂.pi_zero_iff M' q z).2 (H _ (ArithmeticGroupCohomology.CupProductInjectivity₂.d_cocycle M' q z) hx)

end CocycleImageDescent
end WeightedShifting
end
end
section
open groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace CochainMapDescent
open ArithmeticGroupCohomology (IsCoc IsCob)
variable {T Γ Γ' : Type} [CommRing T] [Group Γ] [Group Γ'] {M' : Rep T Γ'} {M : Rep T Γ} {q n : ℕ}
  (C : ((Fin q → Γ') → M'.V) →ₗ[T] ((Fin n → Γ) → M.V))

theorem i_inj {k G : Type} [CommRing k] [Group G] (A : Rep k G) (m : ℕ) : Function.Injective (iCocycles A m) :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

def mapCocycle (hc : ∀ z, IsCoc M' q z → IsCoc M n (C z)) (z : cocycles M' q) : cocycles M n :=
  cocyclesMk (C (iCocycles M' q z)) (hc _ (ArithmeticGroupCohomology.CupProductInjectivity₂.d_cocycle M' q z))

theorem i_mapCocycle (hc : ∀ z, IsCoc M' q z → IsCoc M n (C z)) (z : cocycles M' q) :
    iCocycles M n (mapCocycle C hc z) = C (iCocycles M' q z) :=
  iCocycles_mk _ (hc _ (ArithmeticGroupCohomology.CupProductInjectivity₂.d_cocycle M' q z))

def mappedCocycleClassHom (hc : ∀ z, IsCoc M' q z → IsCoc M n (C z)) : cocycles M' q →ₗ[T] groupCohomology M n where
  toFun z := (π M n).hom (mapCocycle C hc z)
  map_add' z w := by
    have e : mapCocycle C hc (z + w) = mapCocycle C hc z + mapCocycle C hc w := i_inj M n (by
      rw [map_add, i_mapCocycle, i_mapCocycle, i_mapCocycle, map_add, map_add])
    rw [e, map_add]
  map_smul' t z := by
    have e : mapCocycle C hc (t • z) = t • mapCocycle C hc z := i_inj M n (by
      rw [map_smul, i_mapCocycle, i_mapCocycle, map_smul, map_smul])
    rw [e, map_smul]
    rfl

theorem exists_desc (hc : ∀ z, IsCoc M' q z → IsCoc M n (C z)) (hb : ∀ z, IsCob M' q z → IsCob M n (C z)) :
    ∃ α : groupCohomology M' q →ₗ[T] groupCohomology M n,
      (∀ z : cocycles M' q, ∃ z' : cocycles M n, iCocycles M n z' = C (iCocycles M' q z) ∧
        α ((π M' q).hom z) = (π M n).hom z') ∧
      ((∀ z, IsCoc M' q z → IsCob M n (C z) → IsCob M' q z) → Function.Injective α) := by
  let P : cocycles M' q →ₗ[T] groupCohomology M' q := (π M' q).hom
  have hP : Function.Surjective P := ArithmeticGroupCohomology.CupProductInjectivity₂.pi_surj M' q
  have hk : LinearMap.ker P ≤ LinearMap.ker (mappedCocycleClassHom C hc) := fun z hz => by
    have h1 : (π M' q).hom z = 0 := hz
    show (π M n).hom (mapCocycle C hc z) = 0
    refine (ArithmeticGroupCohomology.CupProductInjectivity₂.pi_zero_iff M n _).2 ?_
    rw [i_mapCocycle]
    exact hb _ ((ArithmeticGroupCohomology.CupProductInjectivity₂.pi_zero_iff M' q z).1 h1)
  let e := LinearMap.quotKerEquivOfSurjective P hP
  let α : groupCohomology M' q →ₗ[T] groupCohomology M n :=
    (LinearMap.ker P).liftQ (mappedCocycleClassHom C hc) hk ∘ₗ e.symm.toLinearMap
  have hα : ∀ z, α (P z) = (π M n).hom (mapCocycle C hc z) := fun z => by
    show (LinearMap.ker P).liftQ (mappedCocycleClassHom C hc) hk (e.symm (P z)) = _
    have : e.symm (P z) = Submodule.Quotient.mk z := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    rw [this, Submodule.liftQ_apply]; rfl
  refine ⟨α, fun z => ⟨mapCocycle C hc z, i_mapCocycle C hc z, hα z⟩, fun H => ?_⟩
  refine (injective_iff_map_eq_zero α).2 fun x hx => ?_
  obtain ⟨z, rfl⟩ := hP x
  rw [hα, ArithmeticGroupCohomology.CupProductInjectivity₂.pi_zero_iff, i_mapCocycle] at hx
  exact (ArithmeticGroupCohomology.CupProductInjectivity₂.pi_zero_iff M' q z).2 (H _ (ArithmeticGroupCohomology.CupProductInjectivity₂.d_cocycle M' q z) hx)

end CochainMapDescent
end WeightedShifting
end
end
