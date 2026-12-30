import Gln.Reciprocity.RegularWeight.Families.DistributionModules.KernelDefs
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight PhiModuleTheory.D

namespace ClassicalExactSequences
variable {A Δ : Type} [CommRing A] [Monoid Δ]

def relSub (M : ProfiniteCoefficientModule A Δ) (S S' : Submodule A M.X) : Submodule A S := S'.comap S.subtype

theorem relSub_stable_in_subM (M : ProfiniteCoefficientModule A Δ) (S S' : Submodule A M.X) (h : IsStableSubmodule₅ M S) (h' : IsStableSubmodule₅ M S') :
    IsStableSubmodule₅ (stableSubmoduleFiltered M S h) (relSub M S S') := fun δ v hv => h' δ v.1 hv

def stableSubmoduleInclusion (M : ProfiniteCoefficientModule A Δ) (S S' : Submodule A M.X) (h : IsStableSubmodule₅ M S) (h' : IsStableSubmodule₅ M S') (hle : S' ≤ S) :
    ProfiniteCoefficientModule.Hom (stableSubmoduleFiltered M S' h') (stableSubmoduleFiltered M S h) :=
  ⟨Submodule.inclusion hle, fun _ _ => rfl, fun i => ⟨i, fun _ hv => hv⟩⟩

def stableQuotientProjection (M : ProfiniteCoefficientModule A Δ) (S : Submodule A M.X) (h' : IsStableSubmodule₅ M S) :
    ProfiniteCoefficientModule.Hom M (stableQuotientFiltered M S h') :=
  ⟨S.mkQ, fun _ _ => rfl, fun i => ⟨i, fun v hv => ⟨v, hv, rfl⟩⟩⟩

theorem shortExact_inclusion_quotient (M : ProfiniteCoefficientModule A Δ) (S S' : Submodule A M.X) (h : IsStableSubmodule₅ M S) (h' : IsStableSubmodule₅ M S') (hle : S' ≤ S) :
    ProfiniteCoefficientModule.ShortExactExists (stableSubmoduleFiltered M S' h') (stableSubmoduleFiltered M S h)
      (stableQuotientFiltered (stableSubmoduleFiltered M S h) (relSub M S S') (relSub_stable_in_subM M S S' h h')) := by
  refine ⟨stableSubmoduleInclusion M S S' h h' hle, stableQuotientProjection _ _ (relSub_stable_in_subM M S S' h h'), ?_, ?_, ?_, ?_, ?_⟩
  · exact Submodule.inclusion_injective hle
  · exact Submodule.mkQ_surjective _
  · ext v
    show v ∈ LinearMap.range (Submodule.inclusion hle) ↔ v ∈ LinearMap.ker (relSub M S S').mkQ
    rw [Submodule.ker_mkQ]
    constructor
    · rintro ⟨w, rfl⟩
      exact w.2
    · intro hv
      exact ⟨⟨v.1, hv⟩, rfl⟩
  · exact fun i => ⟨i, fun _ hv => hv⟩
  · intro i
    refine ⟨i, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨v, hv, rfl⟩

theorem quoTors {Tp : Type} [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A)
    (p c : ℕ) (M : ProfiniteCoefficientModule A Δ) (S : Submodule A M.X) (hS : IsStableSubmodule₅ M S) (hn : IsUniformizerNormalization u p)
    (hmv : ∀ δ, 𝔇.cls δ = t → ∀ x, ((p : ℕ) : A) ^ c • M.act δ x ∈ S) :
    SmallSl 𝔇 t u p (stableQuotientFiltered M S hS) := by
  obtain ⟨ϖ, h, e, he, hu, hp⟩ := hn
  refine Or.inr ⟨ϖ, c, h, e, he, hu, hp, fun δ x hδ => ?_⟩
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact (Submodule.Quotient.mk_eq_zero _).2 (hmv δ hδ y)

end ClassicalExactSequences
end PhiModuleTheory.O
end
end
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight PhiModuleTheory.D

namespace ClassicalExactSequences
variable {A Δ : Type} [CommRing A] [Monoid Δ] {Dl D0 Q W : ProfiniteCoefficientModule A Δ}

def kerComposite (ι : ProfiniteCoefficientModule.Hom Dl D0) (φ : ProfiniteCoefficientModule.Hom D0 W) : Submodule A Dl.X := LinearMap.ker (φ.1.comp ι.1)

theorem kerL_stable (ι : ProfiniteCoefficientModule.Hom Dl D0) (φ : ProfiniteCoefficientModule.Hom D0 W) : IsStableSubmodule₅ Dl (kerComposite ι φ) := by
  intro δ v hv
  have hv' : φ.1 (ι.1 v) = 0 := hv
  show φ.1 (ι.1 (Dl.act δ v)) = 0
  rw [ι.2.1, φ.2.1, hv', map_zero]

theorem range_stable₂ (ι : ProfiniteCoefficientModule.Hom Dl D0) : IsStableSubmodule₅ D0 (LinearMap.range ι.1) := by
  rintro δ _ ⟨x, rfl⟩
  exact ⟨Dl.act δ x, ι.2.1 δ x⟩

def toKer (ι : ProfiniteCoefficientModule.Hom Dl D0) (φ : ProfiniteCoefficientModule.Hom D0 W) (hφ : IsStableSubmodule₅ D0 (LinearMap.ker φ.1)) :
    ProfiniteCoefficientModule.Hom (stableSubmoduleFiltered Dl (kerComposite ι φ) (kerL_stable ι φ)) (stableSubmoduleFiltered D0 (LinearMap.ker φ.1) hφ) :=
  ⟨LinearMap.codRestrict (LinearMap.ker φ.1) (ι.1.comp (kerComposite ι φ).subtype)
      (fun x => LinearMap.mem_ker.2 (LinearMap.mem_ker.1 x.2)),
    fun δ v => Subtype.ext (ι.2.1 δ v.1),
    fun i => ⟨(ι.2.2 i).choose, fun v hv => (ι.2.2 i).choose_spec v.1 hv⟩⟩

theorem shortExact_range_ker {q : ProfiniteCoefficientModule.Hom D0 Q} (ι : ProfiniteCoefficientModule.Hom Dl D0) (φ : ProfiniteCoefficientModule.Hom D0 W)
    (hφ : IsStableSubmodule₅ D0 (LinearMap.ker φ.1)) (hS : ProfiniteCoefficientModule.Ses ι q) :
    ProfiniteCoefficientModule.ShortExactExists (stableSubmoduleFiltered Dl (kerComposite ι φ) (kerL_stable ι φ)) (stableSubmoduleFiltered D0 (LinearMap.ker φ.1) hφ)
      (stableQuotientFiltered (stableSubmoduleFiltered D0 _ hφ) (relSub D0 _ (LinearMap.range ι.1)) (relSub_stable_in_subM D0 _ _ hφ (range_stable₂ ι))) := by
  refine ⟨toKer ι φ hφ, stableQuotientProjection _ _ _, ?_, Submodule.mkQ_surjective _, ?_, ?_, ?_⟩
  · intro a b hab
    exact Subtype.ext (hS.1 (congrArg Subtype.val hab))
  · ext v
    show v ∈ LinearMap.range (toKer ι φ hφ).1 ↔ v ∈ LinearMap.ker (relSub D0 _ (LinearMap.range ι.1)).mkQ
    rw [Submodule.ker_mkQ]
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨w.1, rfl⟩
    · rintro ⟨x, hx⟩
      refine ⟨⟨x, LinearMap.mem_ker.2 ?_⟩, Subtype.ext hx⟩
      rw [LinearMap.comp_apply, hx]
      exact LinearMap.mem_ker.1 v.2
  · intro i
    obtain ⟨k, hk⟩ := hS.2.2.2.1 i
    exact ⟨k, fun v hv => hk v.1 hv⟩
  · intro i
    refine ⟨i, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨v, hv, rfl⟩

end ClassicalExactSequences
end PhiModuleTheory.O
end
end
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight PhiModuleTheory.D

namespace ClassicalExactSequences
variable {A Δ : Type} [CommRing A] [Monoid Δ] {Dl D0 Q W : ProfiniteCoefficientModule A Δ}

theorem artinRees_strict_mod_range (𝔪 : Ideal A) (ι : ProfiniteCoefficientModule.Hom Dl D0) (q : ProfiniteCoefficientModule.Hom D0 Q) (φ : ProfiniteCoefficientModule.Hom D0 W)
    (hA : IsNoetherianRing A) (hW : Module.Finite A W.X) (hWF : ∀ i, W.F i = 𝔪 ^ i • ⊤)
    (hDl : ∀ i, 𝔪 ^ i • (⊤ : Submodule A Dl.X) ≤ Dl.F i) (hS : ProfiniteCoefficientModule.Ses ι q) :
    ∀ i, ∃ k, ∀ v : D0.X, φ.1 v = 0 → q.1 v ∈ Q.F k →
      ∃ z ∈ D0.F i, φ.1 z = 0 ∧ v - z ∈ LinearMap.range ι.1 := by
  intro i
  obtain ⟨m, hm⟩ := ι.2.2 i
  obtain ⟨c0, hc0⟩ := Ideal.exists_pow_inf_eq_pow_smul 𝔪 (LinearMap.range (φ.1.comp ι.1))
  obtain ⟨j, hj⟩ := φ.2.2 (m + c0)
  obtain ⟨k, hk⟩ := hS.2.2.2.2 (max i j)
  refine ⟨k, fun v hv hqv => ?_⟩
  obtain ⟨w, hw, hqw⟩ := hk _ hqv
  have hvw : v - w ∈ LinearMap.range ι.1 := by
    rw [hS.2.2.1, LinearMap.mem_ker, map_sub, hqw, sub_self]
  obtain ⟨x, hx⟩ := hvw
  have hwi : w ∈ D0.F i := D0.anti (le_max_left i j) hw
  have hwj : w ∈ D0.F j := D0.anti (le_max_right i j) hw
  have h1 : φ.1 w ∈ 𝔪 ^ (m + c0) • (⊤ : Submodule A W.X) ⊓ LinearMap.range (φ.1.comp ι.1) := by
    refine ⟨?_, ⟨-x, ?_⟩⟩
    · rw [← hWF]
      exact hj w hwj
    · rw [LinearMap.comp_apply, map_neg, hx, map_neg, map_sub, hv, zero_sub, neg_neg]
  rw [hc0 (m + c0) (by omega), Nat.add_sub_cancel] at h1
  have h2 : φ.1 w ∈ (𝔪 ^ m • (⊤ : Submodule A Dl.X)).map (φ.1.comp ι.1) := by
    rw [Submodule.map_smul'', Submodule.map_top]
    exact Submodule.smul_mono le_rfl inf_le_right h1
  obtain ⟨y, hy, hyw⟩ := h2
  refine ⟨w - ι.1 y, (D0.F i).sub_mem hwi (hm y (hDl m hy)), ?_, ⟨x + y, ?_⟩⟩
  · rw [map_sub, sub_eq_zero]
    exact hyw.symm
  · rw [map_add, hx]
    abel

end ClassicalExactSequences
end PhiModuleTheory.O
end
end
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight PhiModuleTheory.D

namespace ClassicalExactSequences
variable {A Δ : Type} [CommRing A] [Monoid Δ] {Dl D0 Q W : ProfiniteCoefficientModule A Δ}

def imKer (q : ProfiniteCoefficientModule.Hom D0 Q) (φ : ProfiniteCoefficientModule.Hom D0 W) : Submodule A Q.X := (LinearMap.ker φ.1).map q.1

theorem imKer_stable (q : ProfiniteCoefficientModule.Hom D0 Q) (φ : ProfiniteCoefficientModule.Hom D0 W) (hφ : IsStableSubmodule₅ D0 (LinearMap.ker φ.1)) :
    IsStableSubmodule₅ Q (imKer q φ) := by
  rintro δ _ ⟨v, hv, rfl⟩
  exact ⟨D0.act δ v, hφ δ v hv, q.2.1 δ v⟩

theorem rel_le {q : ProfiniteCoefficientModule.Hom D0 Q} (ι : ProfiniteCoefficientModule.Hom Dl D0) (φ : ProfiniteCoefficientModule.Hom D0 W) (hS : ProfiniteCoefficientModule.Ses ι q) :
    relSub D0 (LinearMap.ker φ.1) (LinearMap.range ι.1) ≤ LinearMap.ker (q.1.comp (LinearMap.ker φ.1).subtype) := by
  intro v hv
  have hv' : v.1 ∈ LinearMap.ker q.1 := hS.2.2.1 ▸ hv
  exact hv'

def toQuo (ι : ProfiniteCoefficientModule.Hom Dl D0) (q : ProfiniteCoefficientModule.Hom D0 Q) (φ : ProfiniteCoefficientModule.Hom D0 W) (hφ : IsStableSubmodule₅ D0 (LinearMap.ker φ.1))
    (hS : ProfiniteCoefficientModule.Ses ι q) :
    ProfiniteCoefficientModule.Hom (stableQuotientFiltered (stableSubmoduleFiltered D0 _ hφ) (relSub D0 _ (LinearMap.range ι.1)) (relSub_stable_in_subM D0 _ _ hφ (range_stable₂ ι))) Q :=
  ⟨(relSub D0 (LinearMap.ker φ.1) (LinearMap.range ι.1)).liftQ (q.1.comp (LinearMap.ker φ.1).subtype)
      (rel_le ι φ hS),
    fun δ v => by
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      exact q.2.1 δ w.1,
    fun i => ⟨(q.2.2 i).choose, by
      rintro _ ⟨w, hw, rfl⟩
      exact (q.2.2 i).choose_spec w.1 hw⟩⟩

theorem shortExact_ker_quotient_coker (𝔪 : Ideal A) (ι : ProfiniteCoefficientModule.Hom Dl D0) (q : ProfiniteCoefficientModule.Hom D0 Q) (φ : ProfiniteCoefficientModule.Hom D0 W)
    (hφ : IsStableSubmodule₅ D0 (LinearMap.ker φ.1)) (hA : IsNoetherianRing A) (hW : Module.Finite A W.X)
    (hWF : ∀ i, W.F i = 𝔪 ^ i • ⊤) (hDl : ∀ i, 𝔪 ^ i • (⊤ : Submodule A Dl.X) ≤ Dl.F i)
    (hS : ProfiniteCoefficientModule.Ses ι q) :
    ProfiniteCoefficientModule.ShortExactExists (stableQuotientFiltered (stableSubmoduleFiltered D0 _ hφ) (relSub D0 _ (LinearMap.range ι.1)) (relSub_stable_in_subM D0 _ _ hφ (range_stable₂ ι)))
      Q (stableQuotientFiltered Q (imKer q φ) (imKer_stable q φ hφ)) := by
  refine ⟨toQuo ι q φ hφ hS, stableQuotientProjection _ _ _, ?_, Submodule.mkQ_surjective _, ?_, ?_, ?_⟩
  · intro a b hab
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    have hab' : q.1 a.1 = q.1 b.1 := hab
    apply (Submodule.Quotient.eq _).2
    show a.1 - b.1 ∈ LinearMap.range ι.1
    rw [hS.2.2.1, LinearMap.mem_ker, map_sub, hab', sub_self]
  · show LinearMap.range (toQuo ι q φ hφ hS).1 = LinearMap.ker (imKer q φ).mkQ
    rw [Submodule.ker_mkQ]
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      exact ⟨v.1, v.2, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨Submodule.Quotient.mk ⟨v, hv⟩, rfl⟩
  · intro i
    obtain ⟨k, hk⟩ := artinRees_strict_mod_range 𝔪 ι q φ hA hW hWF hDl hS i
    refine ⟨k, fun v' hv' => ?_⟩
    obtain ⟨κ, rfl⟩ := Submodule.Quotient.mk_surjective _ v'
    obtain ⟨z, hzi, hz0, hκz⟩ := hk κ.1 (LinearMap.mem_ker.1 κ.2) hv'
    refine ⟨⟨z, LinearMap.mem_ker.2 hz0⟩, hzi, ?_⟩
    refine ((Submodule.Quotient.eq _).2 ?_).symm
    exact hκz
  · intro i
    refine ⟨i, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨v, hv, rfl⟩

theorem torsion_pow_smul_act_mem_image_ker (ι : ProfiniteCoefficientModule.Hom Dl D0) (q : ProfiniteCoefficientModule.Hom D0 Q) (φ : ProfiniteCoefficientModule.Hom D0 W) (p c : ℕ)
    (hS : ProfiniteCoefficientModule.Ses ι q) (hc : ∀ w : W.X, ((p : ℕ) : A) ^ c • w ∈ LinearMap.range (φ.1.comp ι.1)) :
    ∀ (δ : Δ) (y : Q.X), ((p : ℕ) : A) ^ c • Q.act δ y ∈ imKer q φ := by
  intro δ y
  obtain ⟨v, rfl⟩ := hS.2.1 y
  obtain ⟨x, hx⟩ := hc (φ.1 (D0.act δ v))
  have hqx : q.1 (ι.1 x) = 0 := by
    rw [← LinearMap.mem_ker, ← hS.2.2.1]
    exact ⟨x, rfl⟩
  refine ⟨((p : ℕ) : A) ^ c • D0.act δ v - ι.1 x, ?_, ?_⟩
  · show φ.1 (((p : ℕ) : A) ^ c • D0.act δ v - ι.1 x) = 0
    rw [map_sub, map_smul, ← LinearMap.comp_apply φ.1 ι.1, hx, sub_self]
  · rw [map_sub, hqx, sub_zero, map_smul, q.2.1]

end ClassicalExactSequences
end PhiModuleTheory.O
end
end
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight PhiModuleTheory.D

theorem clAsm (_hI : GenIso) (_hQ : SubQ) : ClAsm := by
  intro A Δ _ _ Tp _ U 𝔇 t u p c 𝔪 S Dl D0 Q W V ι q φ r ψ hK hφ hA hW hWF hDl hn hSm hS hGQ hGφ hψ hc hr
  have hle : ClassicalExactSequences.kerComposite ι φ ≤ LinearMap.ker ψ.1 := fun x hx => by
    have hx' : φ.1 (ι.1 x) = 0 := hx
    show ψ.1 x = 0
    rw [hψ, hx', map_zero]
  have G1 := Gen.left (ClassicalExactSequences.shortExact_ker_quotient_coker 𝔪 ι q φ hφ hA hW hWF hDl hS) hGQ
    (Gen.base (hSm _ (ClassicalExactSequences.quoTors 𝔇 t u p c Q _ _ hn
      (fun δ _ y => ClassicalExactSequences.torsion_pow_smul_act_mem_image_ker ι q φ p c hS hc δ y))))
  have G2 := Gen.left (ClassicalExactSequences.shortExact_range_ker ι φ hφ hS) hGφ G1
  refine Gen.mid (ClassicalExactSequences.shortExact_inclusion_quotient Dl (LinearMap.ker ψ.1) (ClassicalExactSequences.kerComposite ι φ) hK (ClassicalExactSequences.kerL_stable ι φ) hle) G2
    (Gen.base (hSm _ (ClassicalExactSequences.quoTors 𝔇 t u p c _ _ _ hn ?_)))
  intro δ hδ x
  have hx : φ.1 (ι.1 x.1) ∈ LinearMap.ker r.1 := by
    rw [LinearMap.mem_ker, ← hψ]
    exact x.2
  show φ.1 (ι.1 (((p : ℕ) : A) ^ c • Dl.act δ x.1)) = 0
  rw [map_smul, map_smul, ι.2.1, φ.2.1]
  exact hr δ hδ _ hx

end PhiModuleTheory.O
end
end
