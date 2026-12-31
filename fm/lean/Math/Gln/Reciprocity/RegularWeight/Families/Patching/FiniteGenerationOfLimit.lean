import Gln.Reciprocity.RegularWeight.Families.Patching.PolynomialValuesOnGenerators
import Gln.Reciprocity.RegularWeight.Families.Patching.KonigLemma
import Gln.Reciprocity.RegularWeight.Families.Patching.FiniteSlopeFunctor
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.PatchedCohomology.DiagonalUnitDecomposition
import Gln.Reciprocity.RegularWeight.Families.Patching.TorsionFreeFiniteness
section

namespace ChangeOfWeight.LimitFiniteGenerationExtension
open KilledUltraproductFinite CompatibleFamilyCombination AdmissibleTransitionMaps LimitSurjectivity ArtinReesFiltration AdmissibleShortExact
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
  (𝔇 : PatchedFunctor A Δ Tp U)
variable {N : Type} [AddCommGroup N] [Module A N] (act : Δ →* Module.End A N)
  (hfin : ∀ l, Finite (N ⧸ (𝔇.I ^ l • ⊤ : Submodule A N))) (S : Submodule A N)
  (hS : ∀ δ, ∀ v ∈ S, act δ v ∈ S)

def ρS (hfS : ∀ l, Finite (S ⧸ (𝔇.I ^ l • ⊤ : Submodule A S))) (l : ℕ) :
    FiniteCoefficientModule.Hom ((adicProfiniteModule 𝔇.I S (stableSubmoduleAction₂ act S hS) hfS).q l) ((inducedFiltration 𝔇.I N act hfin S hS).q l) :=
  ⟨Submodule.mapQ _ _ LinearMap.id (fun v hv => smul_top_map S.subtype _ v hv), fun δ v => by
    induction v using Submodule.Quotient.induction_on; rfl⟩

theorem ρS_nat (hfS : ∀ l, Finite (S ⧸ (𝔇.I ^ l • ⊤ : Submodule A S))) :
    Nat' (ρS 𝔇 act hfin S hS hfS) := fun l => Subtype.ext (LinearMap.ext fun v => by
  induction v using Submodule.Quotient.induction_on; rfl)

theorem limitFinitelyGenerated_inducedFiltration [IsNoetherianRing A] [Module.Finite A N]
    (hfS : ∀ l, Finite (S ⧸ (𝔇.I ^ l • ⊤ : Submodule A S))) (j : ℕ)
    (h1 : LimitFinitelyGenerated 𝔇 (adicProfiniteModule 𝔇.I S (stableSubmoduleAction₂ act S hS) hfS) j) : LimitFinitelyGenerated 𝔇 (inducedFiltration 𝔇.I N act hfin S hS) j := by
  obtain ⟨c, hc⟩ := artinRees 𝔇.I S
  refine limitFinitelyGenerated_of_surjective 𝔇 (adm_madic 𝔇 _ hfS) (adm_inducedFiltration 𝔇 act hfin S hS) (ρS 𝔇 act hfin S hS hfS)
    (ρS_nat 𝔇 act hfin S hS hfS) j (fun y hy => lim_surj 𝔇 (adm_madic 𝔇 _ hfS)
      (adm_inducedFiltration 𝔇 act hfin S hS) _ (ρS_nat 𝔇 act hfin S hS hfS) (fun l => ⟨c,
        ⟨Submodule.mapQ _ _ LinearMap.id (fun v hv => hc l v hv), fun δ v => by
          induction v using Submodule.Quotient.induction_on; rfl⟩,
        Subtype.ext (LinearMap.ext fun v => by induction v using Submodule.Quotient.induction_on; rfl)⟩)
      j y hy) h1

theorem limitFinitelyGenerated_of_sub_of_quotient [IsNoetherianRing A] [Module.Finite A N]
    (hfS : ∀ l, Finite (S ⧸ (𝔇.I ^ l • ⊤ : Submodule A S)))
    (hfQ : ∀ l, Finite ((N ⧸ S) ⧸ (𝔇.I ^ l • ⊤ : Submodule A (N ⧸ S)))) (j : ℕ)
    (h1 : LimitFinitelyGenerated 𝔇 (adicProfiniteModule 𝔇.I S (stableSubmoduleAction₂ act S hS) hfS) j)
    (h2 : LimitFinitelyGenerated 𝔇 (adicProfiniteModule 𝔇.I (N ⧸ S) (stableQuotientAction act S hS) hfQ) j) : LimitFinitelyGenerated 𝔇 (adicProfiniteModule 𝔇.I N act hfin) j :=
  FiniteGenerationSubExt.fg_ext (B := ∀ n, 𝔇.H n) (V := fun l => CohomologyUltraproduct 𝔇 ((adicProfiniteModule 𝔇.I N act hfin).q l) j)
    (V1 := fun l => CohomologyUltraproduct 𝔇 ((inducedFiltration 𝔇.I N act hfin S hS).q l) j)
    (V2 := fun l => CohomologyUltraproduct 𝔇 ((adicProfiniteModule 𝔇.I (N ⧸ S) (stableQuotientAction act S hS) hfQ).q l) j) (Pi.ringHom 𝔇.s) (ultraproductTransition 𝔇 (adicProfiniteModule 𝔇.I N act hfin) j) (ultraproductTransition 𝔇 (inducedFiltration 𝔇.I N act hfin S hS) j)
    (ultraproductTransition 𝔇 (adicProfiniteModule 𝔇.I (N ⧸ S) (stableQuotientAction act S hS) hfQ) j) (fun l => CohomologyUltraproductMap 𝔇 (ιS 𝔇 act hfin S hS l) j)
    (fun l => CohomologyUltraproductMap 𝔇 (πS 𝔇 act hfin S hS hfQ l) j)
    (fun l x => tL_VM_comm_of_natural 𝔇 (adm_inducedFiltration 𝔇 act hfin S hS) (adm_madic 𝔇 act hfin) _ (ιS_nat 𝔇 act hfin S hS) j l x)
    (fun l x => tL_VM_comm_of_natural 𝔇 (adm_madic 𝔇 act hfin) (adm_madic 𝔇 _ hfQ) _ (πS_nat 𝔇 act hfin S hS hfQ) j l x)
    (fun y hy h0 => lim_exact 𝔇 (adm_inducedFiltration 𝔇 act hfin S hS) (adm_madic 𝔇 act hfin) (adm_madic 𝔇 _ hfQ)
      _ _ (ιS_nat 𝔇 act hfin S hS) (shortExact_sub_quotient 𝔇 act hfin S hS hfQ) j y hy h0)
    (limitFinitelyGenerated_inducedFiltration 𝔇 act hfin S hS hfS j h1) h2

end ChangeOfWeight.LimitFiniteGenerationExtension
end
section

namespace ChangeOfWeight.ScalarMulNaturality
open KilledUltraproductFinite CompatibleFamilyCombination AdmissibleTransitionMaps LimitSurjectivity ArtinReesFiltration AdmissibleShortExact
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
  (𝔇 : PatchedFunctor A Δ Tp U)

theorem pow_ideal_smul_level_eq_zero {P : ProfiniteCoefficientModule A Δ} (hP : Adm 𝔇 P) (j l : ℕ) (a : A) (ha : a ∈ 𝔇.I ^ l)
    (v : CohomologyUltraproduct 𝔇 (P.q l) j) : Pi.ringHom 𝔇.s a • v = 0 :=
  VV_smul_eq_zero_of_annihilates 𝔇 (P.q l) l (hP l) a (fun w => by
    have : a • w ∈ (𝔇.I ^ l • ⊤ : Submodule A (P.q l).X) := Submodule.smul_mem_smul ha trivial
    rw [hP l] at this; exact this) j v

variable {N : Type} [AddCommGroup N] [Module A N] (act : Δ →* Module.End A N)
  (hfin : ∀ l, Finite (N ⧸ (𝔇.I ^ l • ⊤ : Submodule A N))) (x : A)

def xS : Submodule A N := LinearMap.range (x • LinearMap.id : N →ₗ[A] N)

theorem act_mem_xS : ∀ δ, ∀ v ∈ xS x, act δ v ∈ xS (N := N) x := by
  rintro δ _ ⟨v, rfl⟩
  exact ⟨act δ v, by simp⟩

def φx (l : ℕ) : FiniteCoefficientModule.Hom ((adicProfiniteModule 𝔇.I N act hfin).q l) ((inducedFiltration 𝔇.I N act hfin (xS x) (act_mem_xS act x)).q l) :=
  ⟨Submodule.mapQ _ _ (LinearMap.rangeRestrict (x • LinearMap.id : N →ₗ[A] N))
    (fun v hv => smul_top_map (x • LinearMap.id : N →ₗ[A] N) _ v hv), fun δ v => by
    induction v using Submodule.Quotient.induction_on with
    | H v =>
      change N at v
      apply congrArg (Submodule.Quotient.mk (p := (inducedFiltration 𝔇.I N act hfin (xS x) (act_mem_xS act x)).F l))
      apply Subtype.ext
      change x • act δ v = act δ (x • v)
      exact (LinearMap.map_smul _ _ _).symm⟩

theorem φx_nat : Nat' (φx 𝔇 act hfin x) := fun l => Subtype.ext (LinearMap.ext fun v => by
  induction v using Submodule.Quotient.induction_on; rfl)

theorem ιφ (l : ℕ) : (ιS 𝔇 act hfin (xS x) (act_mem_xS act x) l).comp (φx 𝔇 act hfin x l) =
    FiniteCoefficientModule.smulHom₂ ((adicProfiniteModule 𝔇.I N act hfin).q l) x := Subtype.ext (LinearMap.ext fun v => by
  induction v using Submodule.Quotient.induction_on; rfl)

end ChangeOfWeight.ScalarMulNaturality
end
section

namespace ChangeOfWeight.LimitNakayamaGeneration
open KilledUltraproductFinite CompatibleFamilyCombination AdmissibleTransitionMaps LimitSurjectivity ArtinReesFiltration AdmissibleShortExact ScalarMulNaturality
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
  (𝔇 : PatchedFunctor A Δ Tp U)
variable {N : Type} [AddCommGroup N] [Module A N] (act : Δ →* Module.End A N)
  (hfin : ∀ l, Finite (N ⧸ (𝔇.I ^ l • ⊤ : Submodule A N))) (x : A)

theorem cof_x [IsNoetherianRing A] [Module.Finite A N] (hnzd : ∀ v : N, x • v = 0 → v = 0) (l : ℕ) :
    ∃ d, ∃ θ : FiniteCoefficientModule.Hom ((inducedFiltration 𝔇.I N act hfin (xS x) (act_mem_xS act x)).q (l + d))
      ((adicProfiniteModule 𝔇.I N act hfin).q l),
      (φx 𝔇 act hfin x l).comp θ = trN (inducedFiltration 𝔇.I N act hfin (xS x) (act_mem_xS act x))
        (Nat.le_add_right l d) := by
  obtain ⟨c, hc⟩ := artinRees 𝔇.I (xS (N := N) x)
  have hinj : Function.Injective (x • LinearMap.id : N →ₗ[A] N) :=
    (injective_iff_map_eq_zero _).2 fun v h => hnzd v h
  let e := LinearEquiv.ofInjective (x • LinearMap.id : N →ₗ[A] N) hinj
  refine ⟨c, ⟨Submodule.mapQ _ _ e.symm.toLinearMap
    (fun s hs => smul_top_map e.symm.toLinearMap _ s (hc l s hs)), fun δ s => ?_⟩, ?_⟩
  · induction s using Submodule.Quotient.induction_on with
    | H s =>
      change xS (N := N) x at s
      obtain ⟨v, rfl⟩ := e.surjective s
      apply congrArg (Submodule.Quotient.mk (p := (adicProfiniteModule 𝔇.I N act hfin).F l))
      change e.symm (stableSubmoduleAction₂ act (xS x) (act_mem_xS act x) δ (e v)) = act δ (e.symm (e v))
      have h1 : stableSubmoduleAction₂ act (xS x) (act_mem_xS act x) δ (e v) = e (act δ v) := Subtype.ext (by
        change act δ (x • v) = x • act δ v
        exact LinearMap.map_smul _ _ _)
      rw [h1, e.symm_apply_apply, e.symm_apply_apply]
  · refine Subtype.ext (LinearMap.ext fun s => ?_)
    induction s using Submodule.Quotient.induction_on with
    | H s =>
      change xS (N := N) x at s
      obtain ⟨v, rfl⟩ := e.surjective s
      apply congrArg (Submodule.Quotient.mk
        (p := (inducedFiltration 𝔇.I N act hfin (xS x) (act_mem_xS act x)).F l))
      apply Subtype.ext
      change x • e.symm (e v) = ((e v : xS (N := N) x) : N)
      rw [e.symm_apply_apply]
      rfl

theorem limitFinitelyGenerated_of_nonZeroDivisor [IsNoetherianRing A] [Module.Finite A N] [IsAdicComplete 𝔇.I A]
    (hfinA : ∀ l, Finite (A ⧸ 𝔇.I ^ l)) (hx : x ∈ 𝔇.I) (hnzd : ∀ v : N, x • v = 0 → v = 0)
    (hfQ : ∀ l, Finite ((N ⧸ xS x) ⧸ (𝔇.I ^ l • ⊤ : Submodule A (N ⧸ xS (N := N) x)))) (j : ℕ)
    (h2 : LimitFinitelyGenerated 𝔇 (adicProfiniteModule 𝔇.I (N ⧸ xS x) (stableQuotientAction act (xS x) (act_mem_xS act x)) hfQ) j) :
    LimitFinitelyGenerated 𝔇 (adicProfiniteModule 𝔇.I N act hfin) j := by
  classical
  have hP := adm_madic 𝔇 act hfin
  have hP1 := adm_inducedFiltration 𝔇 act hfin (xS x) (act_mem_xS act x)
  have hP2 := adm_madic 𝔇 (stableQuotientAction act (xS x) (act_mem_xS act x)) hfQ
  let L' : Set (∀ l, CohomologyUltraproduct 𝔇 ((adicProfiniteModule 𝔇.I (N ⧸ xS x) (stableQuotientAction act (xS x) (act_mem_xS act x)) hfQ).q l) j) :=
    {w | ∃ y, IsCompatibleLevelFamily 𝔇 (adicProfiniteModule 𝔇.I N act hfin) j y ∧
      w = fun l => CohomologyUltraproductMap 𝔇 (πS 𝔇 act hfin (xS x) (act_mem_xS act x) hfQ l) j (y l)}
  have hπn := πS_nat 𝔇 act hfin (xS x) (act_mem_xS act x) hfQ
  obtain ⟨r2, g2, hg2, hgy2⟩ := FiniteGenerationSubExt.fg_sub (B := ∀ n, 𝔇.H n)
    (V := fun l => CohomologyUltraproduct 𝔇 ((adicProfiniteModule 𝔇.I (N ⧸ xS x) (stableQuotientAction act (xS x) (act_mem_xS act x)) hfQ).q l) j)
    (Pi.ringHom 𝔇.s) _ h2 L'
    (by rintro _ ⟨y, hy, rfl⟩ l; simp only; rw [tL_VM_comm_of_natural 𝔇 hP hP2 _ hπn, hy l])
    ⟨0, fun l => by simp, by funext l; simp⟩
    (by rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩
        exact ⟨y + y', fun l => by simp [hy l, hy' l], by funext l; simp⟩)
    (by rintro a _ ⟨y, hy, rfl⟩
        exact ⟨Pi.ringHom 𝔇.s a • y, fun l => by simp [hy l], by funext l; simp⟩)
  choose Y hY hYe using hg2
  refine FamilyNakayama.nakayama (B := ∀ n, 𝔇.H n) (V := fun l => CohomologyUltraproduct 𝔇 ((adicProfiniteModule 𝔇.I N act hfin).q l) j)
    (Pi.ringHom 𝔇.s) (ultraproductTransition 𝔇 _ j) 𝔇.I hfinA (fun l a ha v => pow_ideal_smul_level_eq_zero 𝔇 hP j l a ha v) x hx Y hY
    (fun y hy => ?_)
  obtain ⟨c2, hc2⟩ := hgy2 _ ⟨y, hy, rfl⟩
  let u : ∀ l, CohomologyUltraproduct 𝔇 ((adicProfiniteModule 𝔇.I N act hfin).q l) j := fun l => y l - comb (Pi.ringHom 𝔇.s) Y c2 l
  have hu : IsCompatibleLevelFamily 𝔇 (adicProfiniteModule 𝔇.I N act hfin) j u := fun l => by
    simp only [u, map_sub]; rw [hy l, comb_cmp (Pi.ringHom 𝔇.s) (ultraproductTransition 𝔇 _ j) Y hY c2 l]
  have hpu : ∀ l, CohomologyUltraproductMap 𝔇 (πS 𝔇 act hfin (xS x) (act_mem_xS act x) hfQ l) j (u l) = 0 := fun l => by
    simp only [u, map_sub, sub_eq_zero]
    rw [← hc2 l]
    simp only [comb, map_sum, LinearMap.map_smul]
    exact Finset.sum_congr rfl fun e _ => by rw [hYe e]
  obtain ⟨z, hz, hzu⟩ := lim_exact 𝔇 hP1 hP hP2 _ _ (ιS_nat 𝔇 act hfin (xS x) (act_mem_xS act x))
    (shortExact_sub_quotient 𝔇 act hfin (xS x) (act_mem_xS act x) hfQ) j u hu hpu
  obtain ⟨w, hw, hwz⟩ := lim_surj 𝔇 hP hP1 _ (φx_nat 𝔇 act hfin x) (cof_x 𝔇 act hfin x hnzd) j z hz
  refine ⟨c2, w, hw, fun l => ?_⟩
  have h1 : u l = Pi.ringHom 𝔇.s x • w l := by
    rw [← hzu l, ← hwz l, ← VM_comp_apply 𝔇 _ _ l (hP l) (hP1 l) (hP l), ιφ, VM_smulH_apply 𝔇 _ l (hP l)]
  rw [← h1]
  simp [u]

end ChangeOfWeight.LimitNakayamaGeneration
end
section

namespace ChangeOfWeight.TorsionFiniteGeneration
open KilledUltraproductFinite CompatibleFamilyCombination AdmissibleTransitionMaps LimitSurjectivity ArtinReesFiltration AdmissibleShortExact ScalarMulNaturality LimitNakayamaGeneration
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
  (𝔇 : PatchedFunctor A Δ Tp U)

theorem fg_base {N : Type} [AddCommGroup N] [Module A N] (act : Δ →* Module.End A N)
    (hfin : ∀ l, Finite (N ⧸ (𝔇.I ^ l • ⊤ : Submodule A N))) (hI : ∀ a ∈ 𝔇.I, ∀ v : N, a • v = 0)
    (j : ℕ) : LimitFinitelyGenerated 𝔇 (adicProfiniteModule 𝔇.I N act hfin) j := by
  have h0 : ∀ l, 1 ≤ l → (𝔇.I ^ l • ⊤ : Submodule A N) = ⊥ := fun l hl =>
    eq_bot_iff.2 (Submodule.smul_le.2 fun a ha v _ =>
      (Submodule.mem_bot A).2 (hI a (Ideal.pow_le_self (by omega) ha) v))
  exact lim_base 𝔇 (adm_madic 𝔇 act hfin) (fun l hl => by
    change (𝔇.I ^ (l + 1) • ⊤ : Submodule A N) = 𝔇.I ^ l • ⊤
    rw [h0 l hl, h0 (l + 1) (by omega)]) j

variable [IsNoetherianRing A] (hA : Finite (A ⧸ 𝔇.I))

def PI (𝔞 : Ideal A) : Prop := ∀ (N : Type) [AddCommGroup N] [Module A N] [Module.Finite A N]
  (act : Δ →* Module.End A N), (∀ a ∈ 𝔞, ∀ v : N, a • v = 0) → ∀ j,
    LimitFinitelyGenerated 𝔇 (adicProfiniteModule 𝔇.I N act (finite_quotient_pow_smul_top 𝔇.I hA N)) j

theorem kill_sup {N : Type} [AddCommGroup N] [Module A N] (𝔞 : Ideal A) (x : A)
    (h1 : ∀ a ∈ 𝔞, ∀ v : N, a • v = 0) (h2 : ∀ v : N, x • v = 0) :
    ∀ a ∈ 𝔞 ⊔ Ideal.span {x}, ∀ v : N, a • v = 0 := by
  intro a ha v
  obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.1 ha
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hc
  rw [add_smul, h1 b hb v, mul_smul, h2 v, smul_zero, zero_add]

theorem fg_tors (𝔞 : Ideal A) (x : A) (IHb : PI 𝔇 hA (𝔞 ⊔ Ideal.span {x})) (e : ℕ) :
    ∀ (N : Type) [AddCommGroup N] [Module A N] [Module.Finite A N] (act : Δ →* Module.End A N),
      (∀ a ∈ 𝔞, ∀ v : N, a • v = 0) → (∀ v : N, x ^ e • v = 0) → ∀ j,
        LimitFinitelyGenerated 𝔇 (adicProfiniteModule 𝔇.I N act (finite_quotient_pow_smul_top 𝔇.I hA N)) j := by
  induction e with
  | zero =>
    intro N _ _ _ act h1 h2 j
    refine IHb N act (kill_sup 𝔞 x h1 fun v => ?_) j
    have := h2 v; rw [pow_zero, one_smul] at this; rw [this, smul_zero]
  | succ e ih =>
    intro N _ _ _ act h1 h2 j
    refine LimitFiniteGenerationExtension.limitFinitelyGenerated_of_sub_of_quotient 𝔇 act _ (xS x) (act_mem_xS act x) (finite_quotient_pow_smul_top 𝔇.I hA _) (finite_quotient_pow_smul_top 𝔇.I hA _) j ?_ ?_
    · refine ih _ _ (fun a ha s => Subtype.ext ?_) (fun s => Subtype.ext ?_) j
      · exact h1 a ha s
      · obtain ⟨v, hv⟩ := s.2
        change x ^ e • (s : N) = 0
        rw [← hv]
        change x ^ e • x • v = 0
        rw [← mul_smul, ← pow_succ, h2 v]
    · refine IHb _ _ (kill_sup 𝔞 x (fun a ha v => ?_) fun v => ?_) j
      · induction v using Submodule.Quotient.induction_on with
        | H v => rw [← Submodule.Quotient.mk_smul, h1 a ha v, Submodule.Quotient.mk_zero]
      · induction v using Submodule.Quotient.induction_on with
        | H v =>
          rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
          exact ⟨v, rfl⟩

end ChangeOfWeight.TorsionFiniteGeneration
end
section

namespace ChangeOfWeight.AllDegreesFiniteGeneration
open KilledUltraproductFinite CompatibleFamilyCombination AdmissibleTransitionMaps LimitSurjectivity ArtinReesFiltration AdmissibleShortExact ScalarMulNaturality LimitNakayamaGeneration TorsionFiniteGeneration
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
  (𝔇 : PatchedFunctor A Δ Tp U) [IsNoetherianRing A] (hA : Finite (A ⧸ 𝔇.I))

theorem fgAll [IsAdicComplete 𝔇.I A] (𝔞 : Ideal A) : PI 𝔇 hA 𝔞 := by
  have hfinA : ∀ l, Finite (A ⧸ 𝔇.I ^ l) := fun l =>
    Ideal.finite_quotient_pow (IsNoetherian.noetherian _) l
  refine WellFounded.induction (wellFounded_gt (α := Ideal A)) 𝔞 ?_
  intro 𝔞 IH N _ _ _ act h1 j
  by_cases hI : 𝔇.I ≤ 𝔞
  · exact fg_base 𝔇 act _ (fun a ha v => h1 a (hI ha) v) j
  obtain ⟨x, hxI, hxa⟩ := Set.not_subset.1 hI
  have hlt : 𝔞 < 𝔞 ⊔ Ideal.span {x} := lt_of_le_of_ne le_sup_left fun h =>
    hxa (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self x))
  have IHb := IH _ hlt
  let T : ℕ →o Submodule A N := ⟨fun e => LinearMap.ker ((x ^ e) • LinearMap.id : N →ₗ[A] N),
    fun e e' h v hv => by
      simp only [LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply] at hv ⊢
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [pow_add, mul_comm, mul_smul, hv, smul_zero]⟩
  obtain ⟨e0, he0⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance T
  have hT : ∀ v : N, v ∈ T e0 ↔ x ^ e0 • v = 0 := fun v => Iff.rfl
  have hS : ∀ δ, ∀ v ∈ T e0, act δ v ∈ T e0 := fun δ v hv => by
    rw [hT] at hv ⊢; rw [← LinearMap.map_smul, hv, map_zero]
  refine LimitFiniteGenerationExtension.limitFinitelyGenerated_of_sub_of_quotient 𝔇 act _ (T e0) hS (finite_quotient_pow_smul_top 𝔇.I hA _) (finite_quotient_pow_smul_top 𝔇.I hA _) j ?_ ?_
  · exact fg_tors 𝔇 hA 𝔞 x IHb e0 _ _ (fun a ha s => Subtype.ext (h1 a ha s))
      (fun s => Subtype.ext ((hT s).1 s.2)) j
  · have hnzd : ∀ v : N ⧸ T e0, x • v = 0 → v = 0 := fun v => by
      induction v using Submodule.Quotient.induction_on with
      | H v =>
        intro hv
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hT] at hv
        rw [Submodule.Quotient.mk_eq_zero, he0 (e0 + 1) (Nat.le_succ e0)]
        change (x ^ (e0 + 1) • LinearMap.id : N →ₗ[A] N) v = 0
        rw [LinearMap.smul_apply, LinearMap.id_apply, pow_succ, mul_smul, hv]
    refine limitFinitelyGenerated_of_nonZeroDivisor 𝔇 (stableQuotientAction act (T e0) hS) (finite_quotient_pow_smul_top 𝔇.I hA _) x hfinA hxI hnzd (finite_quotient_pow_smul_top 𝔇.I hA _) j ?_
    refine IHb _ _ (kill_sup 𝔞 x (fun a ha v => ?_) fun v => ?_) j
    · induction v using Submodule.Quotient.induction_on with
      | H v =>
        induction v using Submodule.Quotient.induction_on with
        | H v =>
          rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, h1 a ha v,
            Submodule.Quotient.mk_zero, Submodule.Quotient.mk_zero]
    · induction v using Submodule.Quotient.induction_on with
      | H v =>
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        exact ⟨v, rfl⟩

end ChangeOfWeight.AllDegreesFiniteGeneration
end
section

namespace ChangeOfWeight.InfiniteResidueFieldVanishing
open KilledUltraproductFinite CompatibleFamilyCombination AdmissibleTransitionMaps AnnihilatorRelations
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
  (𝔇 : PatchedFunctor A Δ Tp U)

theorem finite_of_gens {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (q : ℕ) (F : Fin q → S)
    (h : ∀ z : S, ∃ a : Fin q → R, z = ∑ e, φ (a e) * F e) : φ.Finite := by
  let := φ.toAlgebra
  refine ⟨Submodule.fg_iff_exists_fin_generating_family.2 ⟨q, F, eq_top_iff.2 fun z _ => ?_⟩⟩
  obtain ⟨a, rfl⟩ := h z
  refine Submodule.sum_mem _ fun e _ => ?_
  have : φ (a e) * F e = a e • F e := by rw [Algebra.smul_def]; rfl
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, rfl⟩)

theorem finite_of_subsingleton {R S : Type} [CommRing R] [CommRing S] [Subsingleton S] (φ : R →+* S) :
    φ.Finite :=
  finite_of_gens φ 0 Fin.elim0 fun _ => ⟨Fin.elim0, Subsingleton.elim _ _⟩

theorem eq_zero_of_topDegree_lt (M : ProfiniteCoefficientModule A Δ) (hM : Adm 𝔇 M) (j l : ℕ) (hj : 𝔇.TopDegree < j) (v : CohomologyUltraproduct 𝔇 (M.q l) j) :
    v = 0 := by
  induction v using Submodule.Quotient.induction_on with
  | H w =>
    rw [mk_eq_zero_iff]
    filter_upwards [ev 𝔇 l] with n hn
    exact (𝔇.top n (M.q l) j (kil_of_le 𝔇 (hM l) hn) hj).elim _ _

theorem mem_annihilator_of_smul_eq_zero_le_topDegree (M : ProfiniteCoefficientModule A Δ) (hM : Adm 𝔇 M) (f : ∀ n, 𝔇.H n)
    (h : ∀ j : Fin (𝔇.TopDegree + 1), ∀ y, IsCompatibleLevelFamily 𝔇 M j.val y → ∀ l, f • y l = 0) : f ∈ 𝔇.PatchedCohomologyAnnihilator₂ M := by
  rw [PatchedFunctor.PatchedCohomologyAnnihilator₂, Submodule.mem_iInf]
  intro j
  rw [Submodule.mem_annihilator]
  intro x hx
  funext l
  change f • x l = 0
  by_cases hj : j ≤ 𝔇.TopDegree
  · exact h ⟨j, by omega⟩ x hx l
  · rw [eq_zero_of_topDegree_lt 𝔇 M hM j l (by omega) (x l), smul_zero]

theorem smul_eq_zero_of_mem_patched_annihilator (M : ProfiniteCoefficientModule A Δ) (f : ∀ n, 𝔇.H n) (hf : f ∈ 𝔇.PatchedCohomologyAnnihilator₂ M) (j : ℕ)
    (y : ∀ l, CohomologyUltraproduct 𝔇 (M.q l) j) (hy : IsCompatibleLevelFamily 𝔇 M j y) (l : ℕ) : f • y l = 0 := by
  have := Submodule.mem_annihilator.1 ((Submodule.mem_iInf _).1 hf j) y hy
  exact congrFun this l

theorem zero_of_inf [IsLocalRing A] (hI : 𝔇.I = IsLocalRing.maximalIdeal A) (hinf : ¬ Finite (A ⧸ 𝔇.I))
    (n : ℕ) {X : Type} [AddCommGroup X] [Module (𝔇.H n) X] [Finite X] (v : X) : v = 0 := by
  classical
  have : Infinite (A ⧸ 𝔇.I) := not_finite_iff_infinite.1 hinf
  choose out hout using fun ξ : A ⧸ 𝔇.I => Ideal.Quotient.mk_surjective ξ
  obtain ⟨ξ, ξ', hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun ξ => 𝔇.s n (out ξ) • v)
  have hu : IsUnit (out ξ - out ξ') := by
    by_contra hnu
    apply hne
    rw [← hout ξ, ← hout ξ', Ideal.Quotient.eq, hI]
    exact (IsLocalRing.mem_maximalIdeal _).2 (mem_nonunits_iff.2 hnu)
  have h0 : 𝔇.s n (out ξ - out ξ') • v = 0 := by
    rw [map_sub, sub_smul]; exact sub_eq_zero.2 heq
  obtain ⟨u, hu'⟩ := hu
  calc v = 𝔇.s n (↑u⁻¹ * ↑u) • v := by rw [Units.inv_mul, map_one, one_smul]
    _ = 0 := by rw [map_mul, mul_smul, hu', h0, smul_zero]

theorem patched_annihilator_eq_top_of_infinite_residue [IsLocalRing A] (hI : 𝔇.I = IsLocalRing.maximalIdeal A) (hinf : ¬ Finite (A ⧸ 𝔇.I))
    (M : ProfiniteCoefficientModule A Δ) : 𝔇.PatchedCohomologyAnnihilator₂ M = ⊤ := by
  refine eq_top_iff.2 fun f _ => ?_
  rw [PatchedFunctor.PatchedCohomologyAnnihilator₂, Submodule.mem_iInf]
  intro j
  rw [Submodule.mem_annihilator]
  intro x _
  funext k
  change f • x k = 0
  induction x k using Submodule.Quotient.induction_on with
  | H w =>
    obtain ⟨c, hc⟩ := 𝔇.bnd (M.q k)
    have : (Submodule.Quotient.mk w : CohomologyUltraproduct 𝔇 (M.q k) j) = 0 := by
      rw [mk_eq_zero_iff]
      filter_upwards [hc] with n hn
      have := (hn j).1
      exact zero_of_inf 𝔇 hI hinf n (w n)
    rw [this, smul_zero]

end ChangeOfWeight.InfiniteResidueFieldVanishing
end
section

noncomputable section
namespace ChangeOfWeight
namespace PatchedNakayamaKilling
open Pk

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
  (𝔇 : PatchedFunctor A Δ Tp U) (p : ℕ) (𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ)) (V : ProfiniteCoefficientModule A Δ)

theorem exists_pow_mul_smul_eq_zero_of_localised (hA : IsAnchoredToPlainComplexes 𝔇 p 𝒦) (f : ∀ n, 𝔇.H n)
    (hf : ∀ j (v : 𝒦.K j V), algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) f • v = 0) (j : ℕ) (y : PlainCohomologyLimit 𝔇 V j) :
    ∃ m : ℕ, (((p : ℕ) : ∀ n, 𝔇.H n) ^ m * f) • y = 0 := by
  obtain ⟨e⟩ := hA V j
  have h1 : algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) f •
      (LocalizedModule.mk y 1 : LocalizedModule (Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n)) (PlainCohomologyLimit 𝔇 V j)) = 0 := by
    have h2 := hf j (e.symm (LocalizedModule.mk y 1))
    rw [← e.symm.map_smul] at h2
    exact e.symm.map_eq_zero_iff.1 h2
  rw [algebraMap_smul, LocalizedModule.smul'_mk, ← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at h1
  obtain ⟨⟨c, m, rfl⟩, hc⟩ := h1
  refine ⟨m, ?_⟩
  rw [mul_smul]
  simpa only [Submonoid.smul_def, one_smul, smul_zero] using hc

theorem kill_all (hA : IsAnchoredToPlainComplexes 𝔇 p 𝒦)
    (hfg : ∀ j, ∃ s : Finset (PlainCohomologyLimit 𝔇 V j), ∀ x : PlainCohomologyLimit 𝔇 V j, ∃ coef : PlainCohomologyLimit 𝔇 V j → A,
      x = ∑ y ∈ s, (RingHom.pi fun n => 𝔇.s n) (coef y) • y) (f : ∀ n, 𝔇.H n)
    (hf : ∀ j (v : 𝒦.K j V), algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) f • v = 0) (D : ℕ) :
    ∃ N : ℕ, ∀ j ≤ D, ∀ x : PlainCohomologyLimit 𝔇 V j, (((p : ℕ) : ∀ n, 𝔇.H n) ^ N * f) • x = 0 := by
  classical
  choose s hs using hfg
  choose m hm using exists_pow_mul_smul_eq_zero_of_localised 𝔇 p 𝒦 V hA f hf
  refine ⟨∑ j ∈ Finset.range (D + 1), ∑ y ∈ s j, m j y, fun j hj x => ?_⟩
  have hle : ∀ y ∈ s j, m j y ≤ ∑ j ∈ Finset.range (D + 1), ∑ y ∈ s j, m j y := fun y hy =>
    (Finset.single_le_sum (f := fun y => m j y) (fun _ _ => Nat.zero_le _) hy).trans
      (Finset.single_le_sum (f := fun j => ∑ y ∈ s j, m j y) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))
  obtain ⟨coef, rfl⟩ := hs j x
  rw [Finset.smul_sum]
  refine Finset.sum_eq_zero fun y hy => ?_
  rw [smul_comm, ← Nat.sub_add_cancel (hle y hy), pow_add, mul_assoc, mul_smul, hm j y, smul_zero, smul_zero]

theorem exists_pow_mul_mem_patched_annihilator (hA : IsAnchoredToPlainComplexes 𝔇 p 𝒦) (hAdm : AdmissibleTransitionMaps.Adm 𝔇 V)
    (hfg : ∀ j, ∃ s : Finset (PlainCohomologyLimit 𝔇 V j), ∀ x : PlainCohomologyLimit 𝔇 V j, ∃ coef : PlainCohomologyLimit 𝔇 V j → A,
      x = ∑ y ∈ s, (RingHom.pi fun n => 𝔇.s n) (coef y) • y) (f : ∀ n, 𝔇.H n)
    (hf : ∀ j (v : 𝒦.K j V), algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) f • v = 0) :
    ∃ N : ℕ, ((p : ℕ) : ∀ n, 𝔇.H n) ^ N * f ∈ 𝔇.PatchedCohomologyAnnihilator₂ V := by
  obtain ⟨N, hN⟩ := kill_all 𝔇 p 𝒦 V hA hfg f hf 𝔇.TopDegree
  refine ⟨N, InfiniteResidueFieldVanishing.mem_annihilator_of_smul_eq_zero_le_topDegree 𝔇 V hAdm _ fun j y hy l => ?_⟩
  have h1 : ((p : ℕ) : ∀ n, 𝔇.H n) ^ N * f ∈ (𝔇.PatchedCohomologyLimit V j.val).annihilator := by
    rw [IntegralDuality.LimitAnnihilatorEquality.ann_eq, Submodule.mem_annihilator]
    intro x hx
    exact congrArg Subtype.val (hN j.val (Nat.lt_succ_iff.1 j.2) ⟨x, hx⟩)
  exact congrFun (Submodule.mem_annihilator.1 h1 y hy) l

end
end PatchedNakayamaKilling
end ChangeOfWeight
end
end
section

namespace ChangeOfWeight.ModuleFiniteGeneration
open KilledUltraproductFinite CompatibleFamilyCombination AdmissibleTransitionMaps ArtinReesFiltration AdmissibleShortExact AnnihilatorRelations InfiniteResidueFieldVanishing

theorem fgM {A : Type} [CommRing A] [IsNoetherianRing A] {Δ Tp : Type} [Monoid Δ] [One Tp]
    {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U) [IsAdicComplete 𝔇.I A] (hA : Finite (A ⧸ 𝔇.I))
    (M : ProfiniteCoefficientModule A Δ) (hfg : Module.Finite A M.X) (hF : ∀ k, M.F k = (𝔇.I ^ k • ⊤ : Submodule A M.X))
    (j : ℕ) : LimitFinitelyGenerated 𝔇 M j := by
  obtain ⟨X, act, F, anti, stab, fin⟩ := M
  have := hfg
  obtain rfl : F = fun k => (𝔇.I ^ k • ⊤ : Submodule A X) := funext hF
  exact AllDegreesFiniteGeneration.fgAll 𝔇 hA ⊥ X act (fun a ha v => by rw [(Submodule.mem_bot A).1 ha, zero_smul]) j

end ChangeOfWeight.ModuleFiniteGeneration

namespace ChangeOfWeight

theorem annihilator_condition_holds : ChangeOfWeight.T.AnnihilatorFiniteInternal := by
  intro A _ _ _ _ Δ Tp _ _ U 𝔇 M hfg hF hI
  have hC : IsAdicComplete 𝔇.I A := by rw [hI]; infer_instance
  have hM : AdmissibleTransitionMaps.Adm 𝔇 M := AdmissibleShortExact.adm_of 𝔇 M fun l v hv => by rw [hF l]; exact hv
  by_cases hA : Finite (A ⧸ 𝔇.I)
  swap
  · have hT := InfiniteResidueFieldVanishing.patched_annihilator_eq_top_of_infinite_residue 𝔇 hI hA M
    refine ⟨?_, fun k => ⟨1, fun _ => ⊤, fun n => ?_, fun f _ => ?_⟩⟩
    · have : Subsingleton ((∀ n, 𝔇.H n) ⧸ 𝔇.PatchedCohomologyAnnihilator₂ M) := by
        rw [hT]; exact Ideal.Quotient.subsingleton_iff.2 rfl
      exact InfiniteResidueFieldVanishing.finite_of_subsingleton _
    · have : Subsingleton (𝔇.H n ⧸ (⊤ : Ideal (𝔇.H n))) := Ideal.Quotient.subsingleton_iff.2 rfl
      exact ⟨inferInstance, Finite.card_le_one_iff_subsingleton.2 inferInstance⟩
    · rw [hT]; exact Submodule.mem_sup_left Submodule.mem_top
  have hfinA : ∀ l, Finite (A ⧸ 𝔇.I ^ l) := fun l =>
    Ideal.finite_quotient_pow (IsNoetherian.noetherian _) l
  have hfg' : ∀ j : Fin (𝔇.TopDegree + 1), AdmissibleTransitionMaps.LimitFinitelyGenerated 𝔇 M j.val := fun j => ModuleFiniteGeneration.fgM 𝔇 hA M hfg hF j.val
  choose r g hg hgy using hfg'
  obtain ⟨q, F, key, hF1⟩ := AnnihilatorFinitenessBase.annFin1 (B := ∀ n, 𝔇.H n) (J := Fin (𝔇.TopDegree + 1))
    (V := fun j l => KilledUltraproductFinite.CohomologyUltraproduct 𝔇 (M.q l) j.val) (Pi.ringHom 𝔇.s) (fun j => AdmissibleTransitionMaps.ultraproductTransition 𝔇 M j.val) r g hg hgy
  have hann : ∀ f, AnnihilatorRelations.KillsCompatibleFamilies (B := ∀ n, 𝔇.H n) (V := fun (j : Fin (𝔇.TopDegree + 1)) l => KilledUltraproductFinite.CohomologyUltraproduct 𝔇 (M.q l) j.val)
      (fun j => AdmissibleTransitionMaps.ultraproductTransition 𝔇 M j.val) f → f ∈ 𝔇.PatchedCohomologyAnnihilator₂ M :=
    fun f h => InfiniteResidueFieldVanishing.mem_annihilator_of_smul_eq_zero_le_topDegree 𝔇 M hM f fun j y hy l => h j y hy l
  refine ⟨?_, fun k => ?_⟩
  · refine InfiniteResidueFieldVanishing.finite_of_gens _ q (fun e => Ideal.Quotient.mk _ (F e)) fun z => ?_
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨a, ha⟩ := hF1 f
    refine ⟨a, ?_⟩
    simp only [RingHom.comp_apply, ← map_mul, ← map_sum]
    exact Ideal.Quotient.eq.2 (hann _ ha)
  · obtain ⟨l0, hl0⟩ := AnnihilatorFinitenessDescent.annFin2 (B := ∀ n, 𝔇.H n) (J := Fin (𝔇.TopDegree + 1))
      (V := fun j l => KilledUltraproductFinite.CohomologyUltraproduct 𝔇 (M.q l) j.val) (Pi.ringHom 𝔇.s) (fun j => AdmissibleTransitionMaps.ultraproductTransition 𝔇 M j.val) 𝔇.I
      hfinA (fun j l a ha v => ScalarMulNaturality.pow_ideal_smul_level_eq_zero 𝔇 hM j.val l a ha v) r g hg key q F hF1 k
    obtain ⟨c, 𝔨, h𝔨, hdet⟩ := TorsionFreeFinitenessDatum.exists_bounded_index_ideal_smul_eq_zero 𝔇 (M.q l0) 𝔇.TopDegree
    refine ⟨c, 𝔨, h𝔨, fun f hf => ?_⟩
    obtain ⟨a, ha, hz⟩ := hl0 f (fun j v => hdet f hf j v)
    have hmem : ∑ e, Pi.ringHom 𝔇.s (a e) * F e ∈
        (IsLocalRing.maximalIdeal A ^ k).map (Pi.ringHom 𝔇.s) :=
      Ideal.sum_mem _ fun e _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (by rw [← hI]; exact ha e))
    have := Submodule.add_mem_sup (hann _ hz) hmem
    rwa [sub_add_cancel] at this

end ChangeOfWeight
end
