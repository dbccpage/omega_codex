import Mathlib
import Gln.Reciprocity.RegularWeight.Statements.ArithmeticCohomology.FormalProperties
section
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.NoetherianCoherence

theorem ker_fg_of_proj {R M P : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
    [Module.Finite R M] [Module.Projective R P] (f : M →ₗ[R] P) (hf : Function.Surjective f) : (LinearMap.ker f).FG := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f (LinearMap.id) hf
  have : LinearMap.ker f = LinearMap.range (LinearMap.id - s ∘ₗ f) := by
    ext x
    constructor
    · intro hx
      refine ⟨x, ?_⟩
      simp [LinearMap.mem_ker.mp hx]
    · rintro ⟨y, rfl⟩
      have h1 : f (s (f y)) = f y := by simpa using LinearMap.congr_fun hs (f y)
      simp [h1]
  rw [this]
  exact Module.Finite.iff_fg.mp inferInstance

theorem free_of_fg {R M : Type} [CommRing R] [IsDomain R] [ValuationRing R] [AddCommGroup M] [Module R M]
    (hM : Submodule.torsion R M = ⊥) (N : Submodule R M) (hN : N.FG) : Module.Free R N := by
  have : Module.Finite R N := Module.Finite.iff_fg.mpr hN
  have ht : Submodule.torsion R N = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have : (x : M) ∈ Submodule.torsion R M := by
      obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).mp hx
      exact (Submodule.mem_torsion_iff _).mpr ⟨a, by rw [← Submodule.coe_smul_of_tower, ha]; rfl⟩
    rw [hM] at this
    simpa using (Submodule.mem_bot R).mp this
  have : Module.Flat R N := (Module.Flat.flat_iff_torsion_eq_bot_of_isBezout).mpr ht
  exact Module.free_of_flat_of_isLocalRing

theorem torsion_pi {R : Type} [CommRing R] [IsDomain R] (m : ℕ) : Submodule.torsion R (Fin m → R) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).mp hx
  have ha0 : (a : R) ≠ 0 := nonZeroDivisors.coe_ne_zero a
  rw [Submodule.mem_bot]
  funext i
  have := congr_fun ha i
  simp only [Submonoid.smul_def, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
  exact (mul_eq_zero.mp this).resolve_left ha0

theorem coh_val (Λ : Type) [CommRing Λ] [IsDomain Λ] [ValuationRing Λ] (m m' : ℕ)
    (A : Matrix (Fin m) (Fin m') Λ) : (LinearMap.ker (Matrix.mulVecLin A)).FG := by
  have hfg : (LinearMap.range (Matrix.mulVecLin A)).FG := by
    rw [LinearMap.range_eq_map]; exact (Module.Finite.iff_fg.mp inferInstance).map _
  have := free_of_fg (torsion_pi m) _ hfg
  have h := ker_fg_of_proj (Matrix.mulVecLin A).rangeRestrict (LinearMap.surjective_rangeRestrict _)
  rwa [LinearMap.ker_rangeRestrict] at h

theorem coh_noeth (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] (m m' : ℕ)
    (A : Matrix (Fin m) (Fin m') Λ) : (LinearMap.ker (Matrix.mulVecLin A)).FG :=
  IsNoetherian.noetherian _

theorem iInf_sup_noeth {Λ M : Type} [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] [AddCommGroup M] [Module Λ M]
    [Module.Finite Λ M] (p : Λ) (hp : p ∈ IsLocalRing.maximalIdeal Λ) (N : Submodule Λ M) :
    ⨅ k : ℕ, (N ⊔ (Ideal.span {p ^ k} : Ideal Λ) • ⊤) = N := by
  have hJ : (Ideal.span {p} : Ideal Λ) ≠ ⊤ := by
    intro h
    exact (IsLocalRing.mem_maximalIdeal p).mp hp (Ideal.span_singleton_eq_top.mp h)
  have hK := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := M ⧸ N) _ hJ
  have hc := congrArg (Submodule.comap N.mkQ) hK
  rw [Submodule.comap_iInf, Submodule.comap_bot, Submodule.ker_mkQ] at hc
  refine Eq.trans ?_ hc
  congr 1
  funext k
  rw [Ideal.span_singleton_pow, ← Submodule.comap_map_mkQ, Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]

theorem iInf_range_sup_pow_smul_of_noetherian (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] (p : Λ)
    (hp : p ∈ IsLocalRing.maximalIdeal Λ) (m m' : ℕ) (A : Matrix (Fin m) (Fin m') Λ) :
    ⨅ k : ℕ, (LinearMap.range (Matrix.mulVecLin A) ⊔ (Ideal.span {p ^ k} : Ideal Λ) • ⊤) =
      LinearMap.range (Matrix.mulVecLin A) :=
  iInf_sup_noeth p hp _

end IntegralDuality.NoetherianCoherence
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.ValuationDomainAdicSeparation
open IntegralDuality.NoetherianCoherence

section
variable {Λ : Type} [CommRing Λ] [IsDomain Λ] [ValuationRing Λ]

def PClosed (p : Λ) (M : Type) [AddCommGroup M] [Module Λ M] : Prop :=
  ∀ N : Submodule Λ M, N.FG → ∀ x : M, (∀ k : ℕ, x ∈ N ⊔ (Ideal.span {p ^ k} : Ideal Λ) • ⊤) → x ∈ N

theorem mem_sup_span {M : Type} [AddCommGroup M] [Module Λ M] (N : Submodule Λ M) (q : Λ) (x : M) :
    x ∈ N ⊔ (Ideal.span {q} : Ideal Λ) • (⊤ : Submodule Λ M) ↔ ∃ n ∈ N, ∃ w : M, x = n + q • w := by
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_sup]
  constructor
  · rintro ⟨n, hn, z, hz, rfl⟩
    obtain ⟨w, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hz
    exact ⟨n, hn, w, rfl⟩
  · rintro ⟨n, hn, w, rfl⟩
    exact ⟨n, hn, q • w, (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨w, trivial, rfl⟩, rfl⟩

theorem eq_zero_of_dvd (p : Λ) (hpu : ¬ IsUnit p) (H : ∀ x : Λ, x ≠ 0 → ∃ k : ℕ, x ∣ p ^ k) (y : Λ)
    (hy : ∀ k : ℕ, p ^ k ∣ y) : y = 0 := by
  by_contra h0
  obtain ⟨j, hj⟩ := H y h0
  obtain ⟨t, ht⟩ := (hy (j + 1)).trans hj
  have hpj : p ^ j ≠ 0 := by
    intro h
    have : (p ^ (j + 1)) ∣ y := hy (j + 1)
    rw [pow_succ] at this
    have hp0 : p = 0 := pow_eq_zero_iff'.mp h |>.1
    apply h0
    obtain ⟨u, hu⟩ := this
    rw [hu, hp0]; simp
  have h1 : p * t = 1 := by
    apply mul_left_cancel₀ hpj
    rw [mul_one, ← mul_assoc, ← pow_succ]
    exact ht.symm
  exact hpu ⟨⟨p, t, h1, (mul_comm t p).trans h1⟩, rfl⟩

theorem torsion_self : Submodule.torsion Λ Λ = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).mp hx
  have ha0 : (a : Λ) ≠ 0 := nonZeroDivisors.coe_ne_zero a
  rw [Submodule.mem_bot]
  simp only [Submonoid.smul_def, smul_eq_mul] at ha
  exact (mul_eq_zero.mp ha).resolve_left ha0

theorem comap_inr_fg {M : Type} [AddCommGroup M] [Module Λ M] (N : Submodule Λ (Λ × M)) (hN : N.FG) :
    (N.comap (LinearMap.inr Λ Λ M)).FG := by
  have : Module.Finite Λ N := Module.Finite.iff_fg.mpr hN
  let g : N →ₗ[Λ] Λ := LinearMap.fst Λ Λ M ∘ₗ N.subtype
  have hfg : (LinearMap.range g).FG := by
    rw [LinearMap.range_eq_map]; exact (Module.Finite.iff_fg.mp inferInstance).map _
  have := free_of_fg torsion_self _ hfg
  have h := ker_fg_of_proj g.rangeRestrict (LinearMap.surjective_rangeRestrict _)
  rw [LinearMap.ker_rangeRestrict] at h
  have heq : N.comap (LinearMap.inr Λ Λ M) = (LinearMap.ker g).map (LinearMap.snd Λ Λ M ∘ₗ N.subtype) := by
    ext y
    simp only [Submodule.mem_comap, LinearMap.coe_inr, Submodule.mem_map, LinearMap.mem_ker]
    constructor
    · intro hy
      exact ⟨⟨(0, y), hy⟩, by simp [g], by simp⟩
    · rintro ⟨n, hn, rfl⟩
      have h0 : (n : Λ × M).1 = 0 := by simpa [g] using hn
      have : ((0 : Λ), (n : Λ × M).2) = (n : Λ × M) := Prod.ext h0.symm rfl
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, LinearMap.snd_apply]
      rw [this]; exact n.2
  rw [heq]
  exact h.map _

theorem step (p : Λ) (hpu : ¬ IsUnit p) (H : ∀ x : Λ, x ≠ 0 → ∃ k : ℕ, x ∣ p ^ k) {M : Type} [AddCommGroup M]
    [Module Λ M] (IH : PClosed p M) : PClosed p (Λ × M) := by
  intro N hN x hx
  have hI : (N.map (LinearMap.fst Λ Λ M)).FG := hN.map _
  obtain ⟨c, hc⟩ := (IsBezout.isPrincipal_of_FG _ hI).principal
  have hdvd : ∀ n ∈ N, c ∣ (n : Λ × M).1 := fun n hn => by
    have : n.1 ∈ N.map (LinearMap.fst Λ Λ M) := ⟨n, hn, rfl⟩
    rw [hc] at this
    exact Ideal.mem_span_singleton.mp this
  obtain ⟨nc, hnc, hnc1⟩ : ∃ nc ∈ N, nc.1 = c := by
    have : c ∈ N.map (LinearMap.fst Λ Λ M) := by rw [hc]; exact Submodule.mem_span_singleton_self c
    obtain ⟨nc, hnc, h⟩ := this
    exact ⟨nc, hnc, h⟩
  have key : ∃ j : ℕ, c ∣ x.1 ∧ ∀ n ∈ N, ∀ (k : ℕ) (w : Λ × M), (n + p ^ (k + j) • w).1 = 0 →
      ∃ n'' ∈ N, n''.1 = 0 ∧ ∃ w' : Λ × M, n + p ^ (k + j) • w = n'' + p ^ k • w' := by
    by_cases hc0 : c = 0
    · refine ⟨0, ?_, ?_⟩
      · rw [hc0, zero_dvd_iff]
        apply eq_zero_of_dvd p hpu H
        intro k
        obtain ⟨n, hn, w, hw⟩ := (mem_sup_span N _ x).mp (hx k)
        have : n.1 = 0 := by simpa [hc0] using hdvd n hn
        exact ⟨w.1, by rw [hw]; simp [this]⟩
      · intro n hn k w _
        exact ⟨n, hn, by simpa [hc0] using hdvd n hn, w, by simp⟩
    · obtain ⟨j, d, hd⟩ := H c hc0
      refine ⟨j, ?_, ?_⟩
      · obtain ⟨n, hn, w, hw⟩ := (mem_sup_span N _ x).mp (hx j)
        rw [hw]
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        exact dvd_add (hdvd n hn) (by rw [hd, mul_assoc]; exact dvd_mul_right _ _)
      · intro n hn k w h0
        refine ⟨n + (p ^ k * w.1 * d) • nc, N.add_mem hn (N.smul_mem _ hnc), ?_, p ^ j • w - (w.1 * d) • nc, ?_⟩
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h0 ⊢
          rw [hnc1]
          rw [pow_add, hd] at h0
          linear_combination h0
        · rw [pow_add]
          module
  obtain ⟨j, ⟨a, ha⟩, hkey⟩ := key
  set x0 := x - a • nc with hyp514
  have hx01 : x0.1 = 0 := by
    simp only [hyp514, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, ha, hnc1]
    ring
  have hsnd : x0.2 ∈ N.comap (LinearMap.inr Λ Λ M) := by
    apply IH _ (comap_inr_fg N hN)
    intro k
    obtain ⟨n, hn, w, hw⟩ := (mem_sup_span N _ x).mp (hx (k + j))
    have hxe : n - a • nc + p ^ (k + j) • w = x0 := by rw [hyp514, hw]; abel
    have h0 : (n - a • nc + p ^ (k + j) • w).1 = 0 := by rw [hxe, hx01]
    obtain ⟨n'', hn'', h''0, w', hw'⟩ := hkey _ (N.sub_mem hn (N.smul_mem _ hnc)) k w h0
    rw [mem_sup_span]
    refine ⟨n''.2, ?_, w'.2, ?_⟩
    · rw [Submodule.mem_comap, LinearMap.inr_apply]
      have : ((0 : Λ), n''.2) = n'' := Prod.ext h''0.symm rfl
      rw [this]
      exact hn''
    · rw [← hxe, hw']
      simp
  have hx0 : x0 ∈ N := by
    have : ((0 : Λ), x0.2) = x0 := Prod.ext hx01.symm rfl
    rw [← this]
    exact hsnd
  have : x = x0 + a • nc := by rw [hyp514]; abel
  rw [this]
  exact N.add_mem hx0 (N.smul_mem _ hnc)

theorem transport (p : Λ) {M M₂ : Type} [AddCommGroup M] [Module Λ M] [AddCommGroup M₂] [Module Λ M₂]
    (e : M ≃ₗ[Λ] M₂) (h : PClosed p M) : PClosed p M₂ := by
  intro N hN x hx
  have := h (N.map e.symm.toLinearMap) (hN.map _) (e.symm x) (fun k => by
    obtain ⟨n, hn, w, hw⟩ := (mem_sup_span N _ x).mp (hx k)
    rw [mem_sup_span]
    exact ⟨e.symm n, ⟨n, hn, rfl⟩, e.symm w, by rw [hw, map_add, map_smul]⟩)
  obtain ⟨y, hy, hyx⟩ := this
  have : y = x := by simpa using congrArg e hyx
  rw [← this]
  exact hy

theorem pi_closed (p : Λ) (hpu : ¬ IsUnit p) (H : ∀ x : Λ, x ≠ 0 → ∃ k : ℕ, x ∣ p ^ k) :
    ∀ m : ℕ, PClosed p (Fin m → Λ)
  | 0 => fun N _ x _ => by rw [Subsingleton.elim x 0]; exact N.zero_mem
  | m + 1 => transport p (Fin.consLinearEquiv Λ (fun _ : Fin (m + 1) => Λ))
      (step p hpu H (M := Fin m → Λ) (pi_closed p hpu H m))

theorem iInf_range_sup_pow_smul_of_valuation (p : Λ) (hpu : ¬ IsUnit p) (H : ∀ x : Λ, x ≠ 0 → ∃ k : ℕ, x ∣ p ^ k) (m m' : ℕ)
    (A : Matrix (Fin m) (Fin m') Λ) :
    ⨅ k : ℕ, (LinearMap.range (Matrix.mulVecLin A) ⊔ (Ideal.span {p ^ k} : Ideal Λ) • ⊤) =
      LinearMap.range (Matrix.mulVecLin A) := by
  have hfg : (LinearMap.range (Matrix.mulVecLin A)).FG := by
    rw [LinearMap.range_eq_map]; exact (Module.Finite.iff_fg.mp inferInstance).map _
  refine le_antisymm (fun x hx => pi_closed p hpu H m _ hfg x (fun k => (Submodule.mem_iInf _).mp hx k))
    (le_iInf fun _ => le_sup_left)

end

end IntegralDuality.ValuationDomainAdicSeparation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality

theorem cohV : ValuationNoetherianCoherent :=
  ⟨fun Λ _ _ _ m m' A => IntegralDuality.NoetherianCoherence.coh_val Λ m m' A, fun Λ _ _ m m' A => IntegralDuality.NoetherianCoherence.coh_noeth Λ m m' A⟩

theorem psepV : ValuationAdicallyClosedSubmodules :=
  ⟨fun _ _ _ _ p _ hpu H m m' A => IntegralDuality.ValuationDomainAdicSeparation.iInf_range_sup_pow_smul_of_valuation p hpu H m m' A,
    fun Λ _ _ _ p hp m m' A => IntegralDuality.NoetherianCoherence.iInf_range_sup_pow_smul_of_noetherian Λ p hp m m' A⟩

end IntegralDuality

end
end
section
open CategoryTheory
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality.StratumCoverKilling
section kil
variable {T : Type} [CommRing T] {A B C : Type} [AddCommGroup A] [Module T A] [AddCommGroup B] [Module T B]
  [AddCommGroup C] [Module T C]
theorem kills_iff (I : Ideal T) : Kills I B ↔ I ≤ Module.annihilator T B :=
  ⟨fun h t ht => Module.mem_annihilator.2 (h t ht), fun h t ht x => Module.mem_annihilator.1 (h ht) x⟩
theorem kills_exact {I J : Ideal T} (f : A →ₗ[T] B) (g : B →ₗ[T] C) (hfg : Function.Exact f g) (hA : Kills J A)
    (hC : Kills I C) : Kills (J * I) B := by
  rw [kills_iff]
  refine Submodule.mul_le.2 fun t ht s hs => Module.mem_annihilator.2 fun b => ?_
  have h1 : g (s • b) = 0 := by rw [map_smul, hC s hs]
  obtain ⟨a, ha⟩ := (hfg (s • b)).1 h1
  rw [mul_smul, ← ha, ← map_smul, hA t ht, map_zero]
theorem kills_inj {I : Ideal T} (f : A →ₗ[T] B) (hf : Function.Injective f) (hB : Kills I B) : Kills I A :=
  fun t ht x => hf (by rw [map_smul, hB t ht, map_zero])
theorem kills_surj {I : Ideal T} (f : A →ₗ[T] B) (hf : Function.Surjective f) (hA : Kills I A) : Kills I B :=
  fun t ht y => by obtain ⟨x, rfl⟩ := hf y; rw [← map_smul, hA t ht, map_zero]
theorem kills_mono {I J : Ideal T} (h : I ≤ J) (hB : Kills J B) : Kills I B := fun t ht => hB t (h ht)
theorem kills_sub [Subsingleton B] (I : Ideal T) : Kills I B := fun _ _ _ => Subsingleton.elim _ _
end kil
section rest
variable {E Γ V : Type} [Field E] [Group Γ] [AddCommGroup V] [Module E V]
theorem stab_mem {σ : Representation E Γ V} {F : Set (Submodule E V)} {γ : Γ} (h : γ ∈ subspaceFamilyStabilizer σ F) {W : Submodule E V}
    (hW : W ∈ F) (v : V) : σ γ v ∈ W ↔ v ∈ W := h W hW v
theorem mem_stabF_iff {σ : Representation E Γ V} {F : Set (Submodule E V)} {γ : Γ} :
    γ ∈ subspaceFamilyStabilizer σ F ↔ ∀ W ∈ F, ∀ v, σ γ v ∈ W ↔ v ∈ W := Iff.rfl
def stabiliserSubrepresentation (σ : Representation E Γ V) (W : Submodule E V) : Representation E (subspaceFamilyStabilizer σ {W}) W where
  toFun γ := (σ γ.1).restrict fun v hv => (stab_mem γ.2 rfl v).2 hv
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
theorem stabiliserSubrepresentation_apply (σ : Representation E Γ V) (W : Submodule E V) (γ : subspaceFamilyStabilizer σ {W}) (v : W) :
    ((stabiliserSubrepresentation σ W γ v : W) : V) = σ γ.1 v := rfl
def submoduleLinesInclusion (σ : Representation E Γ V) (W : Submodule E V) : RepresentationLines (stabiliserSubrepresentation σ W) → RepresentationLines σ :=
  Projectivization.map W.subtype W.injective_subtype
theorem submoduleLinesInclusion_injective (σ : Representation E Γ V) (W : Submodule E V) : Function.Injective (submoduleLinesInclusion σ W) :=
  Projectivization.map_injective _ _
theorem submoduleLinesInclusion_smul (σ : Representation E Γ V) (W : Submodule E V) (γ : subspaceFamilyStabilizer σ {W}) (ℓ : RepresentationLines (stabiliserSubrepresentation σ W)) :
    submoduleLinesInclusion σ W (γ • ℓ) = ((subspaceFamilyStabilizer σ {W}).subtype γ) • submoduleLinesInclusion σ W ℓ := by
  induction ℓ using Projectivization.ind with
  | h v hv => rfl
end rest
section spans
variable {E Γ V : Type} [Field E] [Group Γ] [AddCommGroup V] [Module E V]
theorem sub_submoduleLinesInclusion (σ : Representation E Γ V) (W : Submodule E V) (ℓ : RepresentationLines (stabiliserSubrepresentation σ W)) :
    (submoduleLinesInclusion σ W ℓ).sub = ℓ.sub.map W.subtype := by
  induction ℓ using Projectivization.ind with
  | h v hv =>
    show (Projectivization.map _ _ (Projectivization.mk E v hv)).submodule = (Projectivization.mk E v hv).submodule.map _
    rw [Projectivization.map_mk, Projectivization.submodule_mk, Projectivization.submodule_mk, Submodule.map_span,
      Set.image_singleton]
theorem spn_image_submoduleLinesInclusion (σ : Representation E Γ V) (W : Submodule E V) (A : Set (RepresentationLines (stabiliserSubrepresentation σ W))) :
    spn (submoduleLinesInclusion σ W '' A) = (spn A).map W.subtype := by
  simp only [spn, iSup_image, Submodule.map_iSup, sub_submoduleLinesInclusion]
theorem sub_le_spn_of_mem {σ : Representation E Γ V} {A : Set (RepresentationLines σ)} {ℓ : RepresentationLines σ} (h : ℓ ∈ A) : ℓ.sub ≤ spn A :=
  le_biSup (fun ℓ => ℓ.sub) h
theorem mem_range_submoduleLinesInclusion (σ : Representation E Γ V) (W : Submodule E V) (ℓ : RepresentationLines σ) (h : ℓ.sub ≤ W) :
    ℓ ∈ Set.range (submoduleLinesInclusion σ W) := by
  induction ℓ using Projectivization.ind with
  | h v hv =>
    have hvW : v ∈ W := h (by
      show v ∈ (Projectivization.mk E v hv).submodule
      rw [Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self v)
    refine ⟨Projectivization.mk E (⟨v, hvW⟩ : W) fun e => hv (congrArg Subtype.val e), ?_⟩
    show Projectivization.map _ _ _ = _
    rw [Projectivization.map_mk]; rfl
theorem sub_submoduleLinesInclusion_le (σ : Representation E Γ V) (W : Submodule E V) (ℓ : RepresentationLines (stabiliserSubrepresentation σ W)) : (submoduleLinesInclusion σ W ℓ).sub ≤ W := by
  rw [sub_submoduleLinesInclusion]; exact Submodule.map_subtype_le _ _
theorem sub_ne_bot {σ : Representation E Γ V} (ℓ : RepresentationLines σ) : ℓ.sub ≠ ⊥ := by
  induction ℓ using Projectivization.ind with
  | h v hv =>
    show (Projectivization.mk E v hv).submodule ≠ ⊥
    rw [Projectivization.submodule_mk, Ne, Submodule.span_singleton_eq_bot]; exact hv
variable [FiniteDimensional E V]
theorem lt_mem {σ : Representation E Γ V} (𝒮 : InvariantSubspaceFamily σ) (k : ℕ) (W : Submodule E V) :
    (𝒮.lt k).mem W ↔ 𝒮.mem W ∧ Module.finrank E W < k := by
  show 𝒮.mem W ∧ Module.rank E W < k ↔ _
  rw [← Module.finrank_eq_rank, Nat.cast_lt]
theorem finrank_spn_pos {σ : Representation E Γ V} {A : Set (RepresentationLines σ)} (h : A.Nonempty) : 0 < Module.finrank E (spn A) := by
  obtain ⟨ℓ, hℓ⟩ := h
  refine Nat.pos_of_ne_zero fun e => sub_ne_bot ℓ (le_bot_iff.1 ?_)
  rw [← Submodule.finrank_eq_zero.1 e]; exact sub_le_spn_of_mem hℓ
theorem representationLines_nonempty (σ : Representation E Γ V) (h : 0 < Module.finrank E V) : Nonempty (RepresentationLines σ) := by
  have := Module.nontrivial_of_finrank_pos h
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact ⟨Projectivization.mk E v hv⟩
end spans
section strat
variable {E Γ V : Type} [Field E] [Group Γ] [AddCommGroup V] [Module E V] [FiniteDimensional E V]
def stratumClosureMor (σ : Representation E Γ V) (𝒮 : InvariantSubspaceFamily σ) (k : ℕ) (W : Submodule E V) (hW : 𝒮.mem W)
    (hk : Module.finrank E W = k) :
    Mor (Γ := Γ) (Γ' := subspaceFamilyStabilizer σ {W}) (Y := RepresentationLines σ) (Y' := RepresentationLines (stabiliserSubrepresentation σ W)) InvariantDownwardFamily.all (InvariantSubspaceFamily.prop (stabiliserSubrepresentation σ W)).spanDownwardFamily
      𝒮.spanDownwardFamily (𝒮.lt k).spanDownwardFamily where
  φ := (subspaceFamilyStabilizer σ {W}).subtype
  ψ := submoduleLinesInclusion σ W
  eqv := submoduleLinesInclusion_smul σ W
  hA A _ := by
    show 𝒮.mem (spn _)
    rw [spn_image_submoduleLinesInclusion]; exact 𝒮.down _ _ (Submodule.map_subtype_le _ _) hW
  hB A _ hA' := by
    show (𝒮.lt k).mem (spn _)
    rw [lt_mem, spn_image_submoduleLinesInclusion]
    refine ⟨𝒮.down _ _ (Submodule.map_subtype_le _ _) hW, ?_⟩
    rw [Submodule.finrank_map_subtype_eq, ← hk]
    exact Submodule.finrank_lt hA'
theorem stratumClosureMor_strat (σ : Representation E Γ V) (𝒮 : InvariantSubspaceFamily σ) (k : ℕ) (W : Submodule E V) (hW : 𝒮.mem W)
    (hk : Module.finrank E W = k) (hr : ∀ U, 𝒮.mem U → Module.finrank E U ≤ k) : (stratumClosureMor σ 𝒮 k W hW hk).Strat where
  injG := Subtype.val_injective
  injY := submoduleLinesInclusion_injective σ W
  iffA _ _ := trivial
  iffB A h := by
    intro e
    have h' := (lt_mem 𝒮 k _).1 h
    change 𝒮.mem (spn (submoduleLinesInclusion σ W '' A)) ∧ Module.finrank E (spn (submoduleLinesInclusion σ W '' A)) < k at h'
    rw [spn_image_submoduleLinesInclusion, e, Submodule.map_subtype_top, hk] at h'
    exact lt_irrefl _ h'.2
  sep A γ hne _ hA hsub := by
    have hA' : spn A = ⊤ := not_not.1 hA
    have hle : W.map (σ γ) ≤ W := by
      have e1 : spn ((γ • ·) '' (submoduleLinesInclusion σ W '' A)) = W.map (σ γ) := by
        rw [spn_image_smul, spn_image_submoduleLinesInclusion, hA', Submodule.map_subtype_top]
      rw [← e1]
      refine iSup₂_le fun ℓ hℓ => ?_
      obtain ⟨ℓ', rfl⟩ := hsub hℓ
      exact sub_submoduleLinesInclusion_le σ W ℓ'
    have heq : W.map (σ γ) = W := Submodule.eq_of_le_of_finrank_eq hle
      (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (rep_inj σ γ) W)).symm
    refine ⟨⟨γ, mem_stabF_iff.2 fun W' hW' v => ?_⟩, rfl⟩
    rw [Set.mem_singleton_iff.1 hW']
    constructor
    · intro hv
      rw [← heq] at hv
      obtain ⟨w, hw, e⟩ := hv
      rw [← rep_inj σ γ e]; exact hw
    · intro hv; rw [← heq]; exact ⟨v, hv, rfl⟩
  coh A B hne hA hsub hB := by
    have hA' : spn A = ⊤ := not_not.1 hA
    have hWB : W ≤ spn B := by
      rw [← Submodule.map_subtype_top W, ← hA', ← spn_image_submoduleLinesInclusion]
      exact biSup_mono hsub
    have heq : W = spn B := Submodule.eq_of_le_of_finrank_le hWB (by rw [hk]; exact hr _ hB)
    intro ℓ hℓ
    exact mem_range_submoduleLinesInclusion σ W ℓ (heq ▸ sub_le_spn_of_mem hℓ)
theorem cover (σ : Representation E Γ V) (𝒮 : InvariantSubspaceFamily σ) (k : ℕ) (hr : ∀ U, 𝒮.mem U → Module.finrank E U ≤ k)
    (A : Set (RepresentationLines σ)) (hA : 𝒮.spanDownwardFamily.mem A) (hB : ¬ (𝒮.lt k).spanDownwardFamily.mem A) :
    ∃ (j : {W : Submodule E V // 𝒮.mem W ∧ Module.finrank E W = k}) (γ : Γ),
      (γ • ·) '' A ⊆ Set.range (stratumClosureMor σ 𝒮 k j.1 j.2.1 j.2.2).ψ := by
  have hA' : 𝒮.mem (spn A) := hA
  have hk : Module.finrank E (spn A) = k :=
    le_antisymm (hr _ hA') (not_lt.1 fun h => hB ((lt_mem 𝒮 k _).2 ⟨hA', h⟩))
  refine ⟨⟨spn A, hA', hk⟩, 1, ?_⟩
  rintro _ ⟨ℓ, hℓ, rfl⟩
  show (1 : Γ) • ℓ ∈ _
  rw [one_smul]
  exact mem_range_submoduleLinesInclusion σ _ ℓ (sub_le_spn_of_mem hℓ)
end strat
end IntegralDuality.StratumCoverKilling
end
end
section
open CategoryTheory
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality.FlagStabiliserBoundaryKilling
open IntegralDuality.StratumCoverKilling
section flag
variable {E Γ V T : Type} [Field E] [Group Γ] [AddCommGroup V] [Module E V] [CommRing T]
def FlagAnnihilationHypothesis (σ : Representation E Γ V) (𝒮 : InvariantSubspaceFamily σ) (M : Rep.{0} T Γ) (I : Ideal T) (n : ℕ) : Prop :=
  ∀ F : Finset (Submodule E V), F.Nonempty → (∀ W ∈ F, 𝒮.mem W ∧ W ≠ ⊥) → (∀ W ∈ F, ∀ W' ∈ F, W ≤ W' ∨ W' ≤ W) →
    ∀ j ≤ n, Kills I (groupCohomology (Rep.res (subspaceFamilyStabilizer σ F).subtype M) j)
theorem mem_map_sub (W : Submodule E V) (U : Submodule E W) (v : W) : (v : V) ∈ U.map W.subtype ↔ v ∈ U :=
  ⟨fun ⟨y, hy, e⟩ => Subtype.val_injective e ▸ hy, fun h => ⟨v, h, rfl⟩⟩
def flagStabiliserEquiv (σ : Representation E Γ V) (W : Submodule E V) (S : Set (Submodule E W)) :
    subspaceFamilyStabilizer σ (insert W (Submodule.map W.subtype '' S)) ≃* subspaceFamilyStabilizer (stabiliserSubrepresentation σ W) S where
  toFun γ := ⟨⟨γ.1, mem_stabF_iff.2 fun W' hW' v => by
      rw [Set.mem_singleton_iff.1 hW']; exact stab_mem γ.2 (Set.mem_insert _ _) v⟩,
    mem_stabF_iff.2 fun U hU v => by
      have := stab_mem γ.2 (Set.mem_insert_of_mem _ ⟨U, hU, rfl⟩) v.1
      rw [← mem_map_sub W U, ← mem_map_sub W U]; exact this⟩
  invFun δ := ⟨δ.1.1, mem_stabF_iff.2 fun W' hW' v => by
    rcases hW' with h | ⟨U, hU, rfl⟩
    · rw [h]; exact stab_mem δ.1.2 rfl v
    · by_cases hv : v ∈ W
      · have := stab_mem δ.2 hU ⟨v, hv⟩
        rw [← mem_map_sub _ U, ← mem_map_sub _ U] at this; exact this
      · constructor
        · intro h; exact absurd ((stab_mem δ.1.2 rfl v).1 (Submodule.map_subtype_le _ _ h)) hv
        · intro h; exact absurd (Submodule.map_subtype_le _ _ h) hv⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
theorem flag_kill (σ : Representation E Γ V) (W : Submodule E V) (S : Set (Submodule E W)) (M : Rep.{0} T Γ)
    (I : Ideal T) (j : ℕ)
    (h : Kills I (groupCohomology (Rep.res (subspaceFamilyStabilizer σ (insert W (Submodule.map W.subtype '' S))).subtype M) j)) :
    Kills I (groupCohomology (Rep.res (subspaceFamilyStabilizer (stabiliserSubrepresentation σ W) S).subtype (Rep.res (subspaceFamilyStabilizer σ {W}).subtype M)) j) := by
  let e := groupCohomology.mapIso (A := Rep.res (subspaceFamilyStabilizer (stabiliserSubrepresentation σ W) S).subtype (Rep.res (subspaceFamilyStabilizer σ {W}).subtype M))
    (B := Rep.res (subspaceFamilyStabilizer σ (insert W (Submodule.map W.subtype '' S))).subtype M) (flagStabiliserEquiv σ W S)
    (LinearEquiv.refl T M.V) (fun g => LinearMap.ext fun v => rfl) j
  exact kills_surj e.toLinearEquiv.toLinearMap e.toLinearEquiv.surjective h
variable {σ : Representation E Γ V} {𝒮 : InvariantSubspaceFamily σ} {M : Rep.{0} T Γ} {I : Ideal T} {n : ℕ}
theorem flag_sub (hF : FlagAnnihilationHypothesis σ 𝒮 M I n) {W : Submodule E V} (hW : 𝒮.mem W) (hW0 : W ≠ ⊥) {n' : ℕ} (hn : n' ≤ n) :
    FlagAnnihilationHypothesis (stabiliserSubrepresentation σ W) (InvariantSubspaceFamily.prop (stabiliserSubrepresentation σ W)) (Rep.res (subspaceFamilyStabilizer σ {W}).subtype M) I n' := by
  intro F' hne hmem hch j hj
  have h := hF (insert W (F'.image (Submodule.map W.subtype))) (Finset.insert_nonempty _ _) ?_ ?_ j (hj.trans hn)
  · have hc : ((insert W (F'.image (Submodule.map W.subtype)) : Finset _) : Set (Submodule E V)) =
        insert W (Submodule.map W.subtype '' (F' : Set _)) := by simp
    rw [hc] at h
    exact flag_kill σ W _ M I j h
  · intro U hU
    rcases Finset.mem_insert.1 hU with rfl | hU
    · exact ⟨hW, hW0⟩
    · obtain ⟨U', hU', rfl⟩ := Finset.mem_image.1 hU
      refine ⟨𝒮.down _ _ (Submodule.map_subtype_le _ _) hW, fun e => (hmem U' hU').2 ?_⟩
      exact Submodule.map_injective_of_injective W.injective_subtype (e.trans (Submodule.map_bot _).symm)
  · intro U hU U2 hU2
    rcases Finset.mem_insert.1 hU with rfl | hU <;> rcases Finset.mem_insert.1 hU2 with rfl | hU2
    · exact Or.inl le_rfl
    · obtain ⟨U2', -, rfl⟩ := Finset.mem_image.1 hU2
      exact Or.inr (Submodule.map_subtype_le _ _)
    · obtain ⟨U', -, rfl⟩ := Finset.mem_image.1 hU
      exact Or.inl (Submodule.map_subtype_le _ _)
    · obtain ⟨U', hU', rfl⟩ := Finset.mem_image.1 hU
      obtain ⟨U2', hU2', rfl⟩ := Finset.mem_image.1 hU2
      exact (hch U' hU' U2' hU2').imp (fun h => Submodule.map_mono h) fun h => Submodule.map_mono h
theorem flag_lt (hF : FlagAnnihilationHypothesis σ 𝒮 M I n) (k : ℕ) : FlagAnnihilationHypothesis σ (𝒮.lt k) M I n :=
  fun F hne hmem hch => hF F hne (fun W hW => ⟨(hmem W hW).1.1, (hmem W hW).2⟩) hch
theorem flag_one (hF : FlagAnnihilationHypothesis σ 𝒮 M I n) {W : Submodule E V} (hW : 𝒮.mem W) (hW0 : W ≠ ⊥) :
    ∀ j ≤ n, Kills I (groupCohomology (Rep.res (subspaceFamilyStabilizer σ {W}).subtype M) j) := fun j hj => by
  have := hF {W} (Finset.singleton_nonempty _) (by simp [hW, hW0]) (by simp) j hj
  rwa [Finset.coe_singleton] at this
end flag
section ind
theorem equivariantCochainCohomology_eq_zero (hE : Elem) {Γ Y T : Type} [Group Γ] [MulAction Γ Y] [CommRing T] (𝒜 ℬ : InvariantDownwardFamily Γ Y) (M : Rep.{0} T Γ)
    (n : ℕ) (h : ∀ y : Fin (n + 1) → Y, ¬ 𝒜.mem (Set.range y)) (x : Hy 𝒜 ℬ M n) : x = 0 := by
  have H := hE.1 Γ Y T 𝒜 ℬ M n
  obtain ⟨f, hf⟩ := H.2.1 x
  have hf0 : f = 0 := Subtype.ext (funext fun y => f.2.2 y (Or.inl (h y)))
  have h2 := (H.2.2.1 f f x x hf hf).2.2 0
  rw [zero_smul, zero_smul] at h2
  refine (H.2.2.1 f 0 x 0 hf h2).1.2 ?_
  rw [hf0, sub_zero]; exact zero_mem _
variable {E : Type} [Field E]
theorem rel_kill (h3 : TripleLongExactSequence) (hC : Cmp) {Γ V T : Type} [Group Γ] [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    [CommRing T] (τ : Representation E Γ V) (M : Rep.{0} T Γ) (I : Ideal T) (a n : ℕ) (hpos : 0 < Module.finrank E V)
    (hH : ∀ j ≤ n, Kills I (groupCohomology M j)) (hB : ∀ j, j + 1 ≤ n → Kills (I ^ a) (Hbd (InvariantSubspaceFamily.prop τ).spanDownwardFamily M j)) :
    Kills (I ^ (a + 1)) (Hrel InvariantDownwardFamily.all (InvariantSubspaceFamily.prop τ).spanDownwardFamily M n) := by
  have hne : Nonempty (RepresentationLines τ) := representationLines_nonempty τ hpos
  have hall : ∀ j ≤ n, Kills I (Hrel (InvariantDownwardFamily.all : InvariantDownwardFamily Γ (RepresentationLines τ)) InvariantDownwardFamily.emp M j) := fun j hj =>
    kills_surj (toBd InvariantDownwardFamily.all M j) (hC Γ (RepresentationLines τ) T InvariantDownwardFamily.all InvariantDownwardFamily.all M hne j).2 (hH j hj)
  obtain ⟨δ, hinj, hex⟩ := h3 Γ (Γ × RepresentationLines τ) T (InvariantDownwardFamily.all : InvariantDownwardFamily Γ (RepresentationLines τ)).fr (InvariantSubspaceFamily.prop τ).spanDownwardFamily.fr M InvariantDownwardFamily.emp.fr
    (fun _ _ => trivial) (fun _ h => (h : False).elim)
  cases n with
  | zero => exact kills_inj _ hinj (kills_mono (Ideal.pow_le_self (by omega)) (hall 0 le_rfl))
  | succ m =>
    have := kills_exact _ _ (hex m).2.2.1 (hB m le_rfl) (hall (m + 1) le_rfl)
    rwa [← pow_succ] at this
theorem bd_main (hE : Elem) (h3 : TripleLongExactSequence) (hI : StrataRestrictionInjective) (hC : Cmp) (r : ℕ) : ∀ (Γ V T : Type) [Group Γ] [AddCommGroup V]
    [Module E V] [FiniteDimensional E V] [CommRing T] (σ : Representation E Γ V) (𝒮 : InvariantSubspaceFamily σ) (M : Rep.{0} T Γ)
    (I : Ideal T) (n : ℕ), (∀ W, 𝒮.mem W → Module.finrank E W ≤ r) → FlagAnnihilationHypothesis σ 𝒮 M I n →
    Kills (I ^ (2 ^ r - 1)) (Hbd 𝒮.spanDownwardFamily M n) := by
  induction r with
  | zero =>
    intro Γ V T _ _ _ _ _ σ 𝒮 M I n hr hF t _ x
    rw [equivariantCochainCohomology_eq_zero hE _ _ M n (fun y hy => ?_) x, smul_zero]
    have h1 := hr _ hy
    have h2 : 0 < Module.finrank E (spn (Prod.snd '' Set.range y)) :=
      finrank_spn_pos ((Set.range_nonempty y).image _)
    omega
  | succ r ih =>
    intro Γ V T _ _ _ _ _ σ 𝒮 M I n hr hF
    have ha := ih Γ V T σ (𝒮.lt (r + 1)) M I n
      (fun W hW => Nat.lt_succ_iff.1 ((lt_mem 𝒮 (r + 1) W).1 hW).2) (flag_lt hF (r + 1))
    have e2 : 2 ^ r - 1 + 1 = 2 ^ r := Nat.sub_add_cancel Nat.one_le_two_pow
    have hb : Kills (I ^ (2 ^ r)) (Hrel 𝒮.spanDownwardFamily (𝒮.lt (r + 1)).spanDownwardFamily M n) := by
      intro t ht x
      refine hI Γ (RepresentationLines σ) T 𝒮.spanDownwardFamily (𝒮.lt (r + 1)).spanDownwardFamily M {W : Submodule E V // 𝒮.mem W ∧ Module.finrank E W = r + 1}
        (fun j => subspaceFamilyStabilizer σ {j.1}) (fun j => RepresentationLines (stabiliserSubrepresentation σ j.1)) (fun j => InvariantDownwardFamily.all) (fun j => (InvariantSubspaceFamily.prop (stabiliserSubrepresentation σ j.1)).spanDownwardFamily)
        (fun j => stratumClosureMor σ 𝒮 (r + 1) j.1 j.2.1 j.2.2) (fun j => stratumClosureMor_strat σ 𝒮 (r + 1) j.1 j.2.1 j.2.2 hr)
        (fun A _ _ hA hB => cover σ 𝒮 (r + 1) hr A hA hB) n (t • x) fun j => ?_
      rw [map_smul]
      have hW0 : j.1 ≠ ⊥ := fun e => by have := j.2.2; rw [e, finrank_bot] at this; omega
      have hk := rel_kill h3 hC (stabiliserSubrepresentation σ j.1) (Rep.res (subspaceFamilyStabilizer σ {j.1}).subtype M) I (2 ^ r - 1) n
        (by rw [j.2.2]; omega) (flag_one hF j.2.1 hW0) fun m hm =>
          ih (subspaceFamilyStabilizer σ {j.1}) j.1 T (stabiliserSubrepresentation σ j.1) (InvariantSubspaceFamily.prop (stabiliserSubrepresentation σ j.1)) (Rep.res (subspaceFamilyStabilizer σ {j.1}).subtype M) I m
            (fun U hU => by have := Submodule.finrank_lt hU; rw [j.2.2] at this; omega)
            (flag_sub hF j.2.1 hW0 (by omega))
      rw [e2] at hk
      exact hk t ht _
    obtain ⟨δ, -, hex⟩ := h3 Γ (Γ × RepresentationLines σ) T 𝒮.spanDownwardFamily.fr (𝒮.lt (r + 1)).spanDownwardFamily.fr M InvariantDownwardFamily.emp.fr (fun _ h => h.1)
      (fun _ h => (h : False).elim)
    have := kills_exact _ _ (hex n).1 hb ha
    rw [← pow_add] at this
    have e3 : 2 ^ r + (2 ^ r - 1) = 2 ^ (r + 1) - 1 := by rw [pow_succ]; omega
    rwa [e3] at this
end ind
end IntegralDuality.FlagStabiliserBoundaryKilling
end
end
section
open CategoryTheory
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
open IntegralDuality.StratumCoverKilling IntegralDuality.FlagStabiliserBoundaryKilling
theorem bdK_of (hE : Elem) (h3 : TripleLongExactSequence) (hL : RelativeLongExactSequence) (hI : StrataRestrictionInjective) (hS : StratumRestrictionSurjective) (hC : Cmp) (hM : MapLaw) : BdK := by
  intro E Γ V T _ _ _ _ _ _ σ 𝒮 M I r n hr hF
  have h1 : Kills (I ^ (2 ^ r)) (Hbd 𝒮.spanDownwardFamily M n) :=
    kills_mono (Ideal.pow_le_pow_right (Nat.sub_le _ _)) (bd_main hE h3 hI hC r Γ V T σ 𝒮 M I n hr hF)
  refine ⟨h1, fun t ht x => ?_⟩
  induction x using Submodule.Quotient.induction_on with
  | H v =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    show toBd 𝒮.spanDownwardFamily M n (t • v) = 0
    rw [map_smul, h1 t ht]
end IntegralDuality
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level)
open AutomorphicCohomology (coefficientModule coefficientCohomology)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace PrimePowerCoefficientShortExact
theorem shortExact_of {T Γ : Type} [CommRing T] [Group Γ] (X : ShortComplex (Rep T Γ)) (hf : Function.Injective X.f.hom)
    (hex : ∀ y, X.g.hom y = 0 → ∃ x, X.f.hom x = y) (hg : Function.Surjective X.g.hom) : X.ShortExact where
  exact := by
    rw [← ShortComplex.exact_map_iff_of_faithful X (forget₂ (Rep T Γ) (ModuleCat T)), ShortComplex.moduleCat_exact_iff]
    exact hex
  mono_f := (Rep.mono_iff_injective _).2 hf
  epi_g := (Rep.epi_iff_surjective _).2 hg
variable {Λ T 𝒢 Γ N N' : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] [Group 𝒢] [Group Γ] [AddCommGroup N] [Module Λ N]
  [AddCommGroup N'] [Module Λ N'] {L : Level Λ 𝒢}
theorem transl_comp (φ : N →ₗ[Λ] N') (t : MonoidAlgebra Λ 𝒢) (f : 𝒢 → N) (g : 𝒢) :
    ArithmeticGroupCohomology.transl N' t (fun y => φ (f y)) g = φ (ArithmeticGroupCohomology.transl N t f g) := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [hs, ht]
  | single h c => simp [ArithmeticGroupCohomology.transl_single]
def fnLin (a : L.Act T) (φ : N →ₗ[Λ] N') : ArithmeticGroupCohomology.Fn a N →ₗ[T] ArithmeticGroupCohomology.Fn a N' where
  toFun F := ⟨fun x => φ (F.val x), fun k g => by
    show φ (F.val _) = _ • φ (F.val _)
    rw [← map_smul]; exact congrArg φ (F.2 k g)⟩
  map_add' F F' := ArithmeticGroupCohomology.Fn.ext fun g => map_add φ _ _
  map_smul' t F := ArithmeticGroupCohomology.Fn.ext fun g => by
    show φ (ArithmeticGroupCohomology.transl N (a.op t) F.val g) = ArithmeticGroupCohomology.transl N' (a.op t) (fun y => φ (F.val y)) g
    exact (transl_comp φ (a.op t) F.val g).symm
theorem fnLin_val (a : L.Act T) (φ : N →ₗ[Λ] N') (F : ArithmeticGroupCohomology.Fn a N) (x : 𝒢) : (fnLin a φ F).val x = φ (F.val x) := rfl
def fnHom (a : L.Act T) (ι : Γ →* 𝒢) (ρ : Representation Λ Γ N) (ρ' : Representation Λ Γ N') (φ : N →ₗ[Λ] N')
    (hφ : ∀ γ x, φ (ρ γ x) = ρ' γ (φ x)) : coefficientModule a ρ ι ⟶ coefficientModule a ρ' ι :=
  Rep.ofHom { toLinearMap := fnLin a φ, isIntertwining' := fun γ => LinearMap.ext fun F => ArithmeticGroupCohomology.Fn.ext fun g => hφ γ _ }
theorem smul_val (a : L.Act T) (s : Λ) (F : ArithmeticGroupCohomology.Fn a N) (x : 𝒢) : (algebraMap Λ T s • F).val x = s • F.val x := by
  rw [algebraMap_smul]; rfl
abbrev pk (p : Λ) (k : ℕ) (N : Type) [AddCommGroup N] [Module Λ N] : Submodule Λ N := (Ideal.span {p ^ k} : Ideal Λ) • ⊤
theorem mem_powSmul_iff {p : Λ} {k : ℕ} {v : N} : v ∈ pk p k N ↔ ∃ w, p ^ k • w = v := by
  rw [pk, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  simp
theorem pk_le_comap (p : Λ) (k : ℕ) (u : N →ₗ[Λ] N) : pk p k N ≤ (pk p k N).comap u := fun v hv => by
  obtain ⟨w, rfl⟩ := mem_powSmul_iff.1 hv
  exact mem_powSmul_iff.2 ⟨u w, by simp⟩
def powQuotientRepresentation (ρ : Representation Λ Γ N) (p : Λ) (k : ℕ) : Representation Λ Γ (N ⧸ pk p k N) where
  toFun γ := (pk p k N).mapQ (pk p k N) (ρ γ) (pk_le_comap p k _)
  map_one' := by ext v; simp
  map_mul' x y := by ext v; simp
theorem powQuotientRepresentation_mk (ρ : Representation Λ Γ N) (p : Λ) (k : ℕ) (γ : Γ) (v : N) :
    powQuotientRepresentation ρ p k γ (Submodule.Quotient.mk v) = Submodule.Quotient.mk (ρ γ v) := rfl
theorem pow_inj {p : Λ} (hp : ∀ v : N, p • v = 0 → v = 0) (k : ℕ) (v : N) (h : p ^ k • v = 0) : v = 0 := by
  induction k generalizing v with
  | zero => simpa using h
  | succ k ih => exact hp v (ih _ (by rw [← mul_smul, ← pow_succ]; exact h))
end PrimePowerCoefficientShortExact

namespace PrimePowerCoefficientShortExact
variable {Λ T 𝒢 Γ N : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] [Group 𝒢] [Group Γ] [AddCommGroup N] [Module Λ N]
  {K : Subgroup 𝒢}
theorem chi_one (k' : (Level.triv Λ K).K) : ((Level.triv Λ K).χ k').val = 1 := rfl
theorem triv_val {a : (Level.triv Λ K).Act T} (F : ArithmeticGroupCohomology.Fn a N) (k' : (Level.triv Λ K).K) (g : 𝒢) :
    F.val (g * k') = F.val g := by
  have := F.2 k' g
  rwa [chi_one, one_smul] at this
theorem sc_apply (M : Rep T Γ) (r : T) (v : M.V) : (r • 𝟙 M).hom v = r • v := rfl
def primePowerCoefficientShortComplex (a : (Level.triv Λ K).Act T) (ρ : Representation Λ Γ N) (ι : Γ →* 𝒢) (p : Λ) (k : ℕ) : ShortComplex (Rep T Γ) :=
  ShortComplex.mk (algebraMap Λ T (p ^ k) • 𝟙 (coefficientModule a ρ ι)) (fnHom a ι ρ (powQuotientRepresentation ρ p k) (pk p k N).mkQ fun γ v => rfl) (by
    apply Rep.hom_ext
    ext F
    refine ArithmeticGroupCohomology.Fn.ext (a := a) (N := N ⧸ pk p k N) fun x => ?_
    show (pk p k N).mkQ ((algebraMap Λ T (p ^ k) • F).val x) = 0
    rw [smul_val, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact mem_powSmul_iff.2 ⟨_, rfl⟩)
theorem ses_f_eq_pow_smul_id (a : (Level.triv Λ K).Act T) (ρ : Representation Λ Γ N) (ι : Γ →* 𝒢) (p : Λ) (k : ℕ) :
    (primePowerCoefficientShortComplex a ρ ι p k).f = algebraMap Λ T (p ^ k) • 𝟙 (coefficientModule a ρ ι) := rfl
theorem primePowerCoefficientShortComplex_shortExact (a : (Level.triv Λ K).Act T) (ρ : Representation Λ Γ N) (ι : Γ →* 𝒢) (p : Λ) (k : ℕ)
    (hp : ∀ v : N, p • v = 0 → v = 0) : (primePowerCoefficientShortComplex a ρ ι p k).ShortExact := by
  refine shortExact_of _ (fun (F F' : ArithmeticGroupCohomology.Fn a N) h => ArithmeticGroupCohomology.Fn.ext (a := a) (N := N) fun x => ?_)
    (fun (F : ArithmeticGroupCohomology.Fn a N) hF => ?_) (fun (G : ArithmeticGroupCohomology.Fn a (N ⧸ pk p k N)) => ?_)
  · have := congrArg (fun H : ArithmeticGroupCohomology.Fn a N => H.val x) h
    change (algebraMap Λ T (p ^ k) • (F : ArithmeticGroupCohomology.Fn a N)).val x = (algebraMap Λ T (p ^ k) • (F' : ArithmeticGroupCohomology.Fn a N)).val x at this
    rw [smul_val, smul_val] at this
    rw [← sub_eq_zero]
    exact pow_inj hp k _ (by rw [smul_sub, this, sub_self])
  · have hm : ∀ x, ∃ w : N, p ^ k • w = F.val x := fun x => by
      have := congrArg (fun H : ArithmeticGroupCohomology.Fn a (N ⧸ pk p k N) => H.val x) hF
      exact mem_powSmul_iff.1 ((Submodule.Quotient.mk_eq_zero _).1 this)
    choose w hw using hm
    refine ⟨⟨w, fun k' g => ?_⟩, ArithmeticGroupCohomology.Fn.ext fun x => ?_⟩
    · show w (g * k') = ((Level.triv Λ K).χ k').val • w g
      rw [chi_one, one_smul, ← sub_eq_zero]
      refine pow_inj hp k _ ?_
      rw [smul_sub, hw, hw, sub_eq_zero]
      exact triv_val F k' g
    · exact (smul_val a (p ^ k) _ x).trans (hw x)
  · have hs := (pk p k N).mkQ_surjective
    refine ⟨⟨fun g => Function.surjInv hs (G.val (QuotientGroup.mk g : 𝒢 ⧸ K).out), fun k' g => ?_⟩,
      ArithmeticGroupCohomology.Fn.ext fun g => ?_⟩
    · show _ = ((Level.triv Λ K).χ k').val • _
      rw [chi_one, one_smul]
      exact congrArg (fun q : 𝒢 ⧸ K => Function.surjInv hs (G.val q.out)) (QuotientGroup.mk_mul_of_mem g k'.2)
    · show (pk p k N).mkQ (Function.surjInv hs (G.val (QuotientGroup.mk g : 𝒢 ⧸ K).out)) = G.val g
      rw [Function.surjInv_eq hs]
      obtain ⟨k', hk⟩ := QuotientGroup.mk_out_eq_mul K g
      rw [hk]
      exact triv_val G k' g
end PrimePowerCoefficientShortExact
end IntegralDuality
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level)
open AutomorphicCohomology (coefficientModule coefficientCohomology)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace PrimePowerDivisibilityTorsion
theorem sep_fp {Λ M : Type} [CommRing Λ] [AddCommGroup M] [Module Λ M] [Module.FinitePresentation Λ M] (p : Λ)
    (hS : FGSubmodulesAdicallyClosed Λ p) (x : M) (hx : ∀ k : ℕ, ∃ y : M, p ^ k • y = x) : x = 0 := by
  obtain ⟨n, m, f, g, hf, hfg⟩ := Module.FinitePresentation.exists_fin' Λ M
  obtain ⟨x₀, rfl⟩ := hf x
  have hA : (LinearMap.toMatrix' g).mulVecLin = g := by
    rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
  have key := hS n m (LinearMap.toMatrix' g)
  rw [hA] at key
  have hmem : x₀ ∈ LinearMap.range g := by
    rw [← key]
    refine Submodule.mem_iInf _ |>.2 fun k => ?_
    obtain ⟨y, hy⟩ := hx k
    obtain ⟨y₀, rfl⟩ := hf y
    have h1 : x₀ - p ^ k • y₀ ∈ LinearMap.range g := (hfg _).1 (by rw [map_sub, map_smul, hy, sub_self])
    have h2 : p ^ k • y₀ ∈ (Ideal.span {p ^ k} : Ideal Λ) • (⊤ : Submodule Λ (Fin n → Λ)) :=
      Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top
    have := Submodule.add_mem_sup h1 h2
    simpa using this
  obtain ⟨z, rfl⟩ := hmem
  exact (hfg _).2 ⟨z, rfl⟩
theorem sep_T {Λ T H : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] [AddCommGroup H] [Module T H] (p : Λ)
    (hS : FGSubmodulesAdicallyClosed Λ p) (hF : Module.FinitePresentation Λ (RestrictScalars Λ T H)) (x : H)
    (hx : ∀ k : ℕ, ∃ y : H, algebraMap Λ T (p ^ k) • y = x) : x = 0 := by
  let e := RestrictScalars.addEquiv Λ T H
  have hk : ∀ k : ℕ, ∃ y : RestrictScalars Λ T H, p ^ k • y = e.symm x := fun k => by
    obtain ⟨y, hy⟩ := hx k
    refine ⟨e.symm y, e.injective ?_⟩
    show RestrictScalars.addEquiv Λ T H (p ^ k • (RestrictScalars.addEquiv Λ T H).symm y) = _
    rw [RestrictScalars.addEquiv_map_smul]
    simpa [e] using hy
  have h : e.symm x = 0 := @sep_fp Λ (RestrictScalars Λ T H) _ _ (RestrictScalars.module Λ T H) hF p hS (e.symm x) hk
  have := congrArg e h
  simpa [e] using this
open PrimePowerCoefficientShortExact
theorem homologyMap_sc {T : Type} [CommRing T] {c : ComplexShape ℕ} (C : HomologicalComplex (ModuleCat T) c) (r : T)
    (i : ℕ) (x : C.homology i) : (HomologicalComplex.homologyMap (r • 𝟙 C) i).hom x = r • x := by
  have h : (HomologicalComplex.shortComplexFunctor (ModuleCat T) c i).map (r • 𝟙 C) = r • 𝟙 _ := by
    ext <;> simp [HomologicalComplex.smul_f_apply] <;> rfl
  have h2 : HomologicalComplex.homologyMap (r • 𝟙 C) i = r • 𝟙 _ := by
    show ShortComplex.homologyMap _ = _
    rw [h, ShortComplex.homologyMap_smul, ShortComplex.homologyMap_id]
    rfl
  rw [h2]
  rfl
section gc
variable {T Γ : Type} [CommRing T] [Group Γ]
theorem cochainsMap_sc (M : Rep T Γ) (r : T) :
    groupCohomology.cochainsMap (MonoidHom.id Γ) (r • 𝟙 M) = r • 𝟙 _ := by
  ext i f x
  simp [HomologicalComplex.smul_f_apply]
  rfl
theorem map_sc (M : Rep T Γ) (r : T) (n : ℕ) (x : groupCohomology M n) :
    (groupCohomology.map (MonoidHom.id Γ) (r • 𝟙 M) n).hom x = r • x := by
  show (HomologicalComplex.homologyMap (groupCohomology.cochainsMap (MonoidHom.id Γ) (r • 𝟙 M)) n).hom x = _
  rw [cochainsMap_sc]
  exact homologyMap_sc _ r n x
variable {Λ 𝒢 N : Type} [CommRing Λ] [Algebra Λ T] [Group 𝒢] [AddCommGroup N] [Module Λ N] {K : Subgroup 𝒢}
  (a : (Level.triv Λ K).Act T) (ρ : Representation Λ Γ N) (ι : Γ →* 𝒢) (p : Λ) (k : ℕ) (hp : ∀ v : N, p • v = 0 → v = 0)
include hp
theorem div_of (j : ℕ) (x : coefficientCohomology a ρ ι j)
    (hx : (groupCohomology.map (MonoidHom.id Γ) (primePowerCoefficientShortComplex a ρ ι p k).g j).hom x = 0) :
    ∃ y : coefficientCohomology a ρ ι j, algebraMap Λ T (p ^ k) • y = x := by
  have := groupCohomology.mapShortComplex₂_exact (primePowerCoefficientShortComplex_shortExact a ρ ι p k hp) j
  rw [ShortComplex.moduleCat_exact_iff] at this
  obtain ⟨y, hy⟩ := this x hx
  exact ⟨y, (map_sc (coefficientModule a ρ ι) _ j y).symm.trans hy⟩
theorem tors_of (m : ℕ) (x : coefficientCohomology a ρ ι (m + 1)) (hx : algebraMap Λ T (p ^ k) • x = 0) :
    ∃ y : coefficientCohomology a (powQuotientRepresentation ρ p k) ι m,
      (groupCohomology.δ (primePowerCoefficientShortComplex_shortExact a ρ ι p k hp) m (m + 1) rfl).hom y = x := by
  have := groupCohomology.mapShortComplex₁_exact (primePowerCoefficientShortComplex_shortExact a ρ ι p k hp) (rfl : m + 1 = m + 1)
  rw [ShortComplex.moduleCat_exact_iff] at this
  exact this x ((map_sc (coefficientModule a ρ ι) _ (m + 1) x).trans hx)
theorem tors_zero (x : coefficientCohomology a ρ ι 0) (hx : algebraMap Λ T (p ^ k) • x = 0) : x = 0 := by
  have hX := primePowerCoefficientShortComplex_shortExact a ρ ι p k hp
  haveI : Mono (show coefficientModule a ρ ι ⟶ coefficientModule a ρ ι from (primePowerCoefficientShortComplex a ρ ι p k).f) := hX.mono_f
  have hi := (ModuleCat.mono_iff_injective (groupCohomology.map (A := coefficientModule a ρ ι) (B := coefficientModule a ρ ι) (MonoidHom.id Γ)
    (primePowerCoefficientShortComplex a ρ ι p k).f 0)).1 (groupCohomology.mono_map_0_of_mono _)
  refine hi ?_
  rw [map_zero]
  exact (map_sc (coefficientModule a ρ ι) _ 0 x).trans hx
end gc
section cs
variable {Γ Y T : Type} [Group Γ] [MulAction Γ Y] [CommRing T]
theorem complexMap_sc (𝒜 ℬ : InvariantDownwardFamily Γ Y) (M : Rep.{0} T Γ) (r : T) :
    (Mor.ofLe (𝒜 := 𝒜) (ℬ := ℬ) (𝒜' := 𝒜) (ℬ' := ℬ) (fun _ h => h) fun _ _ h => h).fr.cx (r • 𝟙 M) = r • 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext y
  show ((((Mor.ofLe (𝒜 := 𝒜) (ℬ := ℬ) (𝒜' := 𝒜) (ℬ' := ℬ) (fun _ h => h) (fun _ _ h => h)).fr.pull (r • 𝟙 M) i f).1 y = r • f.1 y))
  refine (Mor.pull_val (Mor.ofLe (𝒜 := 𝒜) (ℬ := ℬ) (𝒜' := 𝒜) (ℬ' := ℬ) (fun _ h => h) (fun _ _ h => h)).fr (r • 𝟙 M) i f y).trans ?_
  split_ifs with hy
  · rfl
  · rw [f.2.2 y (Or.inl hy), smul_zero]
theorem coefMap_sc (𝒜 ℬ : InvariantDownwardFamily Γ Y) (M : Rep.{0} T Γ) (r : T) (n : ℕ) (x : Hrel 𝒜 ℬ M n) :
    coefMap 𝒜 ℬ (r • 𝟙 M) n x = r • x := by
  show (HomologicalComplex.homologyMap ((Mor.ofLe (𝒜 := 𝒜) (ℬ := ℬ) (𝒜' := 𝒜) (ℬ' := ℬ) (fun _ h => h) (fun _ _ h => h)).fr.cx (r • 𝟙 M)) n).hom x = _
  rw [complexMap_sc]
  exact homologyMap_sc _ r n x
variable {Λ 𝒢 N : Type} [CommRing Λ] [Algebra Λ T] [Group 𝒢] [AddCommGroup N] [Module Λ N] {K : Subgroup 𝒢}
  (a : (Level.triv Λ K).Act T) (ρ : Representation Λ Γ N) (ι : Γ →* 𝒢) (p : Λ) (k : ℕ) (hp : ∀ v : N, p • v = 0 → v = 0)
include hp
theorem div_cs (hL : CoefficientLongExactSequence) (𝒮 : InvariantDownwardFamily Γ Y) (j : ℕ) (x : Hcs 𝒮 (coefficientModule a ρ ι) j)
    (hx : coefMap InvariantDownwardFamily.all 𝒮 (primePowerCoefficientShortComplex a ρ ι p k).g j x = 0) :
    ∃ y : Hcs 𝒮 (coefficientModule a ρ ι) j, algebraMap Λ T (p ^ k) • y = x := by
  obtain ⟨δ, -, hex⟩ := hL Γ Y T InvariantDownwardFamily.all 𝒮 (primePowerCoefficientShortComplex a ρ ι p k) (primePowerCoefficientShortComplex_shortExact a ρ ι p k hp)
  obtain ⟨y, hy⟩ := ((hex j).1 x).1 hx
  exact ⟨y, (coefMap_sc InvariantDownwardFamily.all 𝒮 (coefficientModule a ρ ι) _ j y).symm.trans hy⟩
end cs
end PrimePowerDivisibilityTorsion
end IntegralDuality
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level)
open AutomorphicCohomology (coefficientModule coefficientCohomology)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace TrivialLevelCharacter
theorem triv_character_eq_one {Λ 𝒢 : Type} [CommRing Λ] [Group 𝒢] (K : Subgroup 𝒢) : (Level.triv Λ K).χ = 1 := rfl
end TrivialLevelCharacter
open PrimePowerCoefficientShortExact in
theorem vanP_of (hF : FinTop) (hP : FinPres) (hL : CoefficientLongExactSequence) : TorsionFreeCoefficientVanishing := by
  intro Λ T Γ 𝒢 N Y _ _ _ _ _ _ _ _ K a ρ ι 𝒮 n p I j e hG hfree hfin hS hC hp hK
  have hfp := hP Λ T Γ 𝒢 N Y (Level.triv Λ K) a ρ ι 𝒮 n hG (TrivialLevelCharacter.triv_character_eq_one K)
  refine ⟨fun t ht x => ?_, fun x hx t ht => ?_⟩
  · refine PrimePowerDivisibilityTorsion.sep_T p hS (hfp j hC hfree hfin).2 (t • x) fun k => ?_
    refine PrimePowerDivisibilityTorsion.div_cs a ρ ι p k hp hL 𝒮 j (t • x) ?_
    have e := (coefMap InvariantDownwardFamily.all 𝒮 (primePowerCoefficientShortComplex a ρ ι p k).g j).map_smul t x
    exact e.trans ((hK k (powQuotientRepresentation ρ p k) (fun _ _ => rfl)).1 t ht _)
  · obtain ⟨k, hk⟩ := hx
    rw [← map_pow] at hk
    cases e with
    | zero => rw [PrimePowerDivisibilityTorsion.tors_zero a ρ ι p k hp x hk, smul_zero]
    | succ m =>
      obtain ⟨y, rfl⟩ := PrimePowerDivisibilityTorsion.tors_of a ρ ι p k hp m x hk
      have h : t • y = 0 := (hK k (powQuotientRepresentation ρ p k) (fun _ _ => rfl)).2 t ht y
      have e := (groupCohomology.δ (primePowerCoefficientShortComplex_shortExact a ρ ι p k hp) m (m + 1) rfl).hom.map_smul t y
      exact e.symm.trans ((congrArg _ h).trans (map_zero _))
open PrimePowerCoefficientShortExact in
theorem vanQ_of (hF : FinTop) (hP : FinPres) : CohomologySeparatedness := by
  intro Λ T Γ 𝒢 N Y _ _ _ _ _ _ _ _ K a ρ ι 𝒮 n p I e hG hfree hfin hS hC hp hK t ht x
  have hfp := hP Λ T Γ 𝒢 N Y (Level.triv Λ K) a ρ ι 𝒮 n hG (TrivialLevelCharacter.triv_character_eq_one K)
  refine PrimePowerDivisibilityTorsion.sep_T p hS (hfp e hC hfree hfin).1 (t • x) fun k => ?_
  refine PrimePowerDivisibilityTorsion.div_of a ρ ι p k hp e (t • x) ?_
  rw [map_smul]
  exact hK k (powQuotientRepresentation ρ p k) (fun _ _ => rfl) t ht _
end IntegralDuality
end
end
