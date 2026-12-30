import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.SenTraceBound
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.FrobeniusMaxToCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.DeRhamCoefficients
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.MaxToDeRham
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodData.AbstractPeriodRings
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.SpecialFibre
section

open scoped Matrix Classical

namespace PhiModuleTheory.X
namespace AbstractFamilyCount

section count
variable {F V₁ V₂ M : Type} [Field F] [AddCommGroup V₁] [Module F V₁] [AddCommGroup V₂] [Module F V₂]
  [AddCommGroup M] [Module F M] [FiniteDimensional F V₁] [FiniteDimensional F V₂]

theorem count_family (f : V₁ →ₗ[F] M) (hf : Function.Injective f) (Gd : M → Prop)
    (hG : ∀ v, Gd (f v)) (Rl : V₂ → M → Prop) (ex : ∀ v, ∃ m, Gd m ∧ Rl v m)
    (rzero : Rl 0 0)
    (radd : ∀ v v' m m', Rl v m → Rl v' m' → Rl (v + v') (m + m'))
    (rsmul : ∀ (c : F) v m, Rl v m → Rl (c • v) (c • m))
    (rinj : ∀ v m, Rl v m → m ∈ LinearMap.range f → v = 0) :
    ∃ (κ : Type) (_ : Fintype κ) (y : κ → M), LinearIndependent F y ∧ (∀ k, Gd (y k)) ∧
      Fintype.card κ = Module.finrank F V₁ + Module.finrank F V₂ := by
  classical
  let b₁ := Module.finBasis F V₁
  let b₂ := Module.finBasis F V₂
  choose m hmG hmR using ex
  have hsum : ∀ (s : Finset (Fin (Module.finrank F V₂))) (c : Fin (Module.finrank F V₂) → F),
      Rl (∑ k ∈ s, c k • b₂ k) (∑ k ∈ s, c k • m (b₂ k)) := by
    intro s c
    induction s using Finset.induction_on with
    | empty => simpa using rzero
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact radd _ _ _ _ (rsmul _ _ _ (hmR _)) ih
  have l₁ : LinearIndependent F (f ∘ b₁) :=
    b₁.linearIndependent.map' f (LinearMap.ker_eq_bot.2 hf)
  have key : ∀ c : Fin (Module.finrank F V₂) → F,
      ∑ k, c k • m (b₂ k) ∈ LinearMap.range f → c = 0 := by
    intro c hc
    have h0 := rinj _ _ (hsum Finset.univ c) hc
    have := Fintype.linearIndependent_iff.1 b₂.linearIndependent c h0
    exact funext this
  have l₂ : LinearIndependent F (fun k => m (b₂ k)) := by
    refine Fintype.linearIndependent_iff.2 fun c hc k => ?_
    exact congrFun (key c (by rw [hc]; exact zero_mem _)) k
  have dj : Disjoint (Submodule.span F (Set.range (f ∘ b₁)))
      (Submodule.span F (Set.range fun k => m (b₂ k))) := by
    rw [Submodule.disjoint_def]
    intro x h₁ h₂
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 h₂
    have hr : Submodule.span F (Set.range (f ∘ b₁)) ≤ LinearMap.range f := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact ⟨_, rfl⟩
    rw [key c (hr h₁)]
    simp
  refine ⟨Fin (Module.finrank F V₁) ⊕ Fin (Module.finrank F V₂), inferInstance,
    Sum.elim (f ∘ b₁) fun k => m (b₂ k), l₁.sum_type l₂ dj, ?_, by simp⟩
  rintro (k | k)
  · exact hG _
  · exact hmG _
end count

end AbstractFamilyCount
end PhiModuleTheory.X
end
section

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

open scoped Matrix Classical

namespace PhiModuleTheory.X
open PadicHodge
namespace TwistedActionCalculus
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p}

section dd
theorem componentwiseGalois_apply (g : Γ p) (x : DDr E) (σ : Sg E) : componentwiseGaloisAction E g x σ = σDp g (x σ) := rfl
theorem alg_apply (c : E) (σ : Sg E) : (algebraMap E (DDr E) c) σ = G.fD p (σ c) := rfl
theorem mul_apply (x y : DDr E) (σ : Sg E) : (x * y) σ = x σ * y σ := rfl
theorem dvd_apply {a b : DDr E} (h : a ∣ b) (σ : Sg E) : a σ ∣ b σ := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨c σ, rfl⟩
theorem dvd_of_apply {a b : DDr E} (h : ∀ σ : Sg E, a σ ∣ b σ) : a ∣ b := by
  choose c hc using h
  exact ⟨c, funext hc⟩
theorem componentwiseGalois_algebraMap {g : Γ p} (hg : g ∈ conjugatesFixer E) (c : E) : componentwiseGaloisAction E g (algebraMap E (DDr E) c) = algebraMap E (DDr E) c := by
  refine funext fun σ => ?_
  rw [componentwiseGalois_apply, alg_apply, G.galois_algClosureToBdRPlus, hg σ c]
theorem componentwiseGalois_smul {g : Γ p} (hg : g ∈ conjugatesFixer E) (c : E) (x : DDr E) : componentwiseGaloisAction E g (c • x) = c • componentwiseGaloisAction E g x := by
  rw [Algebra.smul_def, map_mul, componentwiseGalois_algebraMap hg, Algebra.smul_def]
end dd

variable {B : Type} [CommRing B] [Algebra E B] (R : SemistablePeriodData E B) {ι : Type} [Fintype ι] [DecidableEq ι]

theorem ac_add (W : Γ p → Matrix ι ι E) (g : Γ p) (x y : ι → B) :
    R.ac W g (x + y) = R.ac W g x + R.ac W g y := by
  simp only [SemistablePeriodData.ac, ← Matrix.mulVec_add]
  congr 1
  funext i
  simp

theorem ac_sub (W : Γ p → Matrix ι ι E) (g : Γ p) (x y : ι → B) :
    R.ac W g (x - y) = R.ac W g x - R.ac W g y := by
  simp only [SemistablePeriodData.ac, ← Matrix.mulVec_sub]
  congr 1
  funext i
  simp

theorem ac_smul (W : Γ p → Matrix ι ι E) (g : Γ p) (c : E) (x : ι → B) :
    R.ac W g (c • x) = c • R.ac W g x := by
  have : (fun i => R.s g ((c • x) i)) = algebraMap E B c • fun i => R.s g (x i) := by
    funext i
    simp [Algebra.smul_def]
  simp only [SemistablePeriodData.ac, this, Matrix.mulVec_smul]
  funext i
  simp [Algebra.smul_def]

theorem ac_mulVec {W : Γ p → Matrix ι ι E} {g : Γ p} {u : Matrix ι ι B}
    (hu : (W g).map (algebraMap E B) * u.map (R.s g) = u) (y : ι → B) :
    R.ac W g (u *ᵥ y) = u *ᵥ fun i => R.s g (y i) := by
  have : (fun i => R.s g ((u *ᵥ y) i)) = u.map (R.s g) *ᵥ fun i => R.s g (y i) := by
    funext i
    exact RingHom.map_mulVec (R.s g).toRingHom u y i
  rw [SemistablePeriodData.ac, this, Matrix.mulVec_mulVec, hu]

theorem ac_alg (W : Γ p → Matrix ι ι E) (g : Γ p) (a : ι → E) :
    R.ac W g (fun i => algebraMap E B (a i)) = fun i => algebraMap E B ((W g *ᵥ a) i) := by
  funext i
  simp [SemistablePeriodData.ac, Matrix.mulVec, dotProduct, map_sum]

theorem ac_tau {W : Γ p → Matrix ι ι E} {δ : Γ p → E} {τ : B} {g : Γ p} (hτ : R.s g τ = δ g • τ) (v : ι → E) :
    R.ac W g (fun i => v i • τ) = fun i => (twistAux₂ δ W g *ᵥ v) i • τ := by
  funext i
  simp only [SemistablePeriodData.ac, Matrix.mulVec, dotProduct, twistAux₂, Matrix.map_apply, hτ, map_sum, Finset.sum_mul, AlgHom.commutes,
    Matrix.smul_apply, smul_eq_mul, Algebra.smul_def, map_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem ι_ac (hok : R.Ok) (W : Γ p → Matrix ι ι E) {g : Γ p} (hg : g ∈ conjugatesFixer E) (x : ι → B) (i : ι) :
    R.ι (R.ac W g x i) = deRhamTensorAction W g (fun j => R.ι (x j)) i := by
  simp only [SemistablePeriodData.ac, deRhamTensorAction, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, AlgHom.commutes,
    hok.ι_s g hg]

theorem deRhamTensorAction_sub₃ (W : Γ p → Matrix ι ι E) (g : Γ p) (x y : ι → DDr E) :
    deRhamTensorAction W g (x - y) = deRhamTensorAction W g x - deRhamTensorAction W g y := by
  simp only [deRhamTensorAction, ← Matrix.mulVec_sub]
  congr 1
  funext i
  simp

theorem deRhamTensorAction_add₂ (W : Γ p → Matrix ι ι E) (g : Γ p) (x y : ι → DDr E) :
    deRhamTensorAction W g (x + y) = deRhamTensorAction W g x + deRhamTensorAction W g y := by
  simp only [deRhamTensorAction, ← Matrix.mulVec_add]
  congr 1
  funext i
  simp

theorem deRhamTensorAction_mulVec {W : Γ p → Matrix ι ι E} {g : Γ p} {u : Matrix ι ι (DDr E)}
    (hu : (W g).map (algebraMap E (DDr E)) * u.map (componentwiseGaloisAction E g) = u) (y : ι → DDr E) :
    deRhamTensorAction W g (u *ᵥ y) = u *ᵥ fun i => componentwiseGaloisAction E g (y i) := by
  have : (fun i => componentwiseGaloisAction E g ((u *ᵥ y) i)) = u.map (componentwiseGaloisAction E g) *ᵥ fun i => componentwiseGaloisAction E g (y i) := by
    funext i
    exact RingHom.map_mulVec (componentwiseGaloisAction E g) u y i
  rw [deRhamTensorAction, this, Matrix.mulVec_mulVec, hu]

theorem deRhamTensorAction_fixed_smul {W : Γ p → Matrix ι ι E} {g : Γ p} (hg : g ∈ conjugatesFixer E) {a : ι → E} (ha : W g *ᵥ a = a) (l : DDr E) :
    deRhamTensorAction W g (fun i => a i • l) = fun i => a i • componentwiseGaloisAction E g l := by
  funext i
  conv_rhs => rw [← ha]
  simp only [deRhamTensorAction, Matrix.mulVec, dotProduct, Matrix.map_apply, Algebra.smul_def, map_mul, smul_eq_mul,
    componentwiseGalois_algebraMap hg, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem hyp_ι (hok : R.Ok) {W : Γ p → Matrix ι ι E} {g : Γ p} (hg : g ∈ conjugatesFixer E) {u : Matrix ι ι B}
    (hu : (W g).map (algebraMap E B) * u.map (R.s g) = u) :
    (W g).map (algebraMap E (DDr E)) * (u.map R.ι).map (componentwiseGaloisAction E g) = u.map R.ι := by
  conv_rhs => rw [← hu]
  ext i j
  simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul, AlgHom.commutes, hok.ι_s g hg]

theorem nontrivial_B (hok : R.Ok) (hb : PeriodDataBasicProperties R) : Nontrivial B := by
  have hne : Nonempty (Sg E) := by
    haveI := hb.fin
    have : 0 < Nat.card (Sg E) := hb.card ▸ hok.e_pos
    exact (Nat.card_pos_iff.1 this).1
  obtain ⟨σ⟩ := hne
  refine ⟨0, 1, fun h => ?_⟩
  have h1 : (R.ι 0) σ = (R.ι 1) σ := by rw [h]
  rw [map_zero, map_one] at h1
  have h2 : (0 : BdRPlus p) = 1 := h1
  have h3 := congrArg (thD p) h2
  rw [map_zero, map_one] at h3
  exact zero_ne_one h3

theorem key_zero (hok : R.Ok) (hb : PeriodDataBasicProperties R) {H : Subgroup (Γ p)} {W : Γ p → Matrix ι ι E} {u : GL ι B} {k : ℕ}
    (hH : IsOpen (H : Set (Γ p)))
    (hu : ∀ g ∈ H, (W g).map (algebraMap E B) * u.val.map (R.s g) = u.val) (hk : 0 < k)
    {a : ι → E} (ha : a ∈ rInv H W) {X : ι → B} (hX : ∀ i, R.Eig k (X i))
    (h : ∀ g ∈ H, ∀ i, R.ac W g X i - X i + a i • R.cK g = 0) : a = 0 ∧ X = 0 := by
  haveI := nontrivial_B R hok hb
  let v : Matrix ι ι B := (u⁻¹ : GL ι B).val
  have huv : u.val * v = 1 := by
    rw [← Units.val_mul, mul_inv_cancel]; rfl
  have hvu : v * u.val = 1 := by
    rw [← Units.val_mul, inv_mul_cancel]; rfl
  let A₀ : ι → B := fun i => algebraMap E B (a i)
  let A : ι → B := v *ᵥ A₀
  let X' : ι → B := v *ᵥ X
  have eA : u.val *ᵥ A = A₀ := by simp only [A, Matrix.mulVec_mulVec, huv, Matrix.one_mulVec]
  have eX : u.val *ᵥ X' = X := by simp only [X', Matrix.mulVec_mulVec, huv, Matrix.one_mulVec]
  have canc : ∀ y y' : ι → B, u.val *ᵥ y = u.val *ᵥ y' → y = y' := fun y y' e => by
    have := congrArg (v *ᵥ ·) e
    simpa only [Matrix.mulVec_mulVec, hvu, Matrix.one_mulVec] using this
  have hA : ∀ g ∈ H, ∀ i, R.s g (A i) = A i := fun g hg => by
    have e1 := ac_mulVec R (hu g hg) A
    rw [eA, ac_alg, show W g *ᵥ a = a from ha g hg] at e1
    have : (fun i => R.s g (A i)) = A := canc _ _ (by rw [← e1, eA])
    exact fun i => congrFun this i
  have hX' : ∀ g ∈ H, ∀ i, R.s g (X' i) + A i * R.cK g = X' i := fun g hg => by
    have e1 := ac_mulVec R (hu g hg) X'
    rw [eX] at e1
    have : (fun i => R.s g (X' i) + A i * R.cK g) = X' := canc _ _ (by
      rw [eX]
      have e2 : (fun i => R.s g (X' i) + A i * R.cK g) =
          (fun i => R.s g (X' i)) + (R.cK g) • A := by
        funext i
        simp [mul_comm]
      rw [e2, Matrix.mulVec_add, ← e1, Matrix.mulVec_smul, eA]
      funext i
      have := h g hg i
      rw [Algebra.smul_def] at this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, A₀]
      linear_combination this)
    exact fun i => congrFun this i
  have hA0 : A = 0 := funext fun i => hok.noKummer H (A i) (X' i) hH (fun g hg => hA g hg i) fun g hg => hX' g hg i
  have ha0 : a = 0 := by
    funext i
    have : A₀ i = 0 := by rw [← eA, hA0, Matrix.mulVec_zero]; rfl
    exact (map_eq_zero (algebraMap E B)).1 this
  refine ⟨ha0, hb.inv0 ι H W u X k 0 hH hu hk (fun i => by simpa using hX i) fun g hg => ?_⟩
  funext i
  have := h g hg i
  simp only [ha0, Pi.zero_apply, zero_smul, add_zero, sub_eq_zero] at this
  simpa using this

end TwistedActionCalculus
end PhiModuleTheory.X
end
section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false

open scoped Matrix Classical

namespace PhiModuleTheory.X
open PadicHodge TwistedActionCalculus
namespace EigenCoboundaryInjective
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {B : Type} [CommRing B] [Algebra E B] (R : SemistablePeriodData E B)
  {ι : Type} [Fintype ι] [DecidableEq ι]

theorem eig_add {k : ℕ} {x y : B} (hx : R.Eig k x) (hy : R.Eig k y) : R.Eig k (x + y) := by
  unfold SemistablePeriodData.Eig at *
  rw [map_add, hx, hy, smul_add]

theorem eig_sub {k : ℕ} {x y : B} (hx : R.Eig k x) (hy : R.Eig k y) : R.Eig k (x - y) := by
  unfold SemistablePeriodData.Eig at *
  rw [map_sub, hx, hy, smul_sub]

theorem eig_smul {k : ℕ} {x : B} (c : E) (hx : R.Eig k x) : R.Eig k (c • x) := by
  unfold SemistablePeriodData.Eig at *
  rw [map_smul, hx, smul_comm]

theorem eig_ac (hok : R.Ok) {k : ℕ} {x : ι → B} (W : Γ p → Matrix ι ι E) (g : Γ p) (h : ∀ j, R.Eig k (x j)) (i : ι) :
    R.Eig k (R.ac W g x i) := by
  simp only [SemistablePeriodData.Eig, SemistablePeriodData.ac, Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, AlgHom.commutes,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hok.φ_s, h j, map_smul, mul_smul_comm]

variable {R} {H : Subgroup (Γ p)} {W : Γ p → Matrix ι ι E} {ks : Sg E → ℕ} {τ : B} {δ : Γ p → E}

theorem conn_step (hok : R.Ok) (hb : PeriodDataBasicProperties R) (hs : CocycleCountSetting R H W ks τ δ) {x : ι → B}
    (hx : ∀ i, R.Eig (∑ᶠ σ, ks σ) (x i)) {a : ι → E} (ha : a ∈ rInv H W)
    (hke : (∑ᶠ σ, ks σ) ≠ R.e → a = 0) {b₀ : ι → DDr E} (hb₀ : ∀ g ∈ H, deRhamTensorAction W g b₀ = b₀)
    (hdiv : ∀ i, R.ι τ ∣ R.ι (x i) - b₀ i + a i • R.ell) :
    ∃ y, InY R H W τ δ y ∧ Gud R H W (∑ᶠ σ, ks σ) (fun g i => y g i • τ) ∧
      ∀ g ∈ H, ∀ i, y g i • τ = R.ac W g x i - x i + a i • R.cK g := by
  have hE : ∀ g i, R.Eig (∑ᶠ σ, ks σ) (a i • R.cK g) := fun g i => by
    by_cases hk : (∑ᶠ σ, ks σ) = R.e
    · rw [hk]; exact eig_smul R _ (hok.c_φ g)
    · rw [hke hk]
      simp [SemistablePeriodData.Eig]
  obtain ⟨y, hy, hz⟩ := hb.conn ι H W ks τ δ (fun g i => R.ac W g x i - x i + a i • R.cK g)
    (fun i => R.ι (x i) - b₀ i + a i • R.ell) hs.le hs.rp hs.fs hs.del
    (fun g _ i => eig_add R (eig_sub R (eig_ac R hok W g hx i) (hx i)) (hE g i)) hdiv (fun g hg i => by
      have hf := hs.le hg
      have e1 : (fun i => R.ι (x i) - b₀ i + a i • R.ell) =
          (fun i => R.ι (x i)) - b₀ + fun i => a i • R.ell := rfl
      rw [e1, deRhamTensorAction_add₂, deRhamTensorAction_sub₃, hb₀ g hg, deRhamTensorAction_fixed_smul hf (ha g hg), hok.ell_s g]
      simp only [Pi.add_apply, Pi.sub_apply, map_add, map_sub, map_smul, ι_ac R hok W hf x i, smul_add]
      abel)
  exact ⟨y, hy, ⟨x, a, hx, hke, ha, fun g hg i => (hz g hg i).symm⟩, fun g hg i => (hz g hg i).symm⟩

theorem smul_tau_inj (hok : R.Ok) (hb : PeriodDataBasicProperties R) (hs : CocycleCountSetting R H W ks τ δ) {c c' : E} (h : c • τ = c' • τ) : c = c' := by
  haveI := nontrivial_B R hok hb
  have h0 : algebraMap E B (c - c') * τ = 0 := by
    rw [← Algebra.smul_def, sub_smul, h, sub_self]
  have h1 := (mul_right_mem_nonZeroDivisors_eq_zero_iff (hb.nzd ks τ hs.fs).2).1 h0
  exact sub_eq_zero.1 ((map_eq_zero (algebraMap E B)).1 h1)

noncomputable def cob (H : Subgroup (Γ p)) (W : Γ p → Matrix ι ι E) (δ : Γ p → E) : (ι → E) →ₗ[ℚ_[p]] (Γ p → ι → E) where
  toFun v g i := if g ∈ H then (twistAux₂ δ W g *ᵥ v - v) i else 0
  map_add' v v' := by
    funext g i
    by_cases hg : g ∈ H
    · simp only [hg, if_true, Matrix.mulVec_add, Pi.sub_apply, Pi.add_apply]
      abel
    · simp [hg]
  map_smul' c v := by
    funext g i
    by_cases hg : g ∈ H
    · simp only [hg, if_true, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, RingHom.id_apply, smul_sub]
    · simp [hg]

theorem cob_tau (hs : CocycleCountSetting R H W ks τ δ) (v : ι → E) {g : Γ p} (hg : g ∈ H) (i : ι) :
    cob H W δ v g i • τ = R.ac W g (fun j => v j • τ) i - v i • τ := by
  rw [ac_tau R (hs.del.eq g hg) v]
  simp [cob, hg, sub_smul]

theorem eig_tau (hs : CocycleCountSetting R H W ks τ δ) (v : ι → E) (i : ι) : R.Eig (∑ᶠ σ, ks σ) (v i • τ) :=
  eig_smul R _ hs.fs.eig

theorem cob_good (hok : R.Ok) (hb : PeriodDataBasicProperties R) (hs : CocycleCountSetting R H W ks τ δ) (v : ι → E) :
    InY R H W τ δ (cob H W δ v) ∧ Gud R H W (∑ᶠ σ, ks σ) fun g i => cob H W δ v g i • τ := by
  obtain ⟨y, h1, h2, h3⟩ := conn_step hok hb hs (x := fun j => v j • τ) (a := 0) (b₀ := 0)
    (fun i => eig_tau hs v i) (zero_mem _) (fun _ => rfl)
    (fun g _ => by
      simp only [deRhamTensorAction, Pi.zero_apply, map_zero]
      exact Matrix.mulVec_zero _)
    (fun i => by simp [Algebra.smul_def])
  have e : y = cob H W δ v := by
    funext g i
    by_cases hg : g ∈ H
    · refine smul_tau_inj hok hb hs ?_
      rw [h3 g hg i, cob_tau hs v hg i]
      simp
    · rw [h1.1.1 g hg]
      simp [cob, hg]
  exact e ▸ ⟨h1, h2⟩

theorem cob_inj (hok : R.Ok) (hb : PeriodDataBasicProperties R) (hs : CocycleCountSetting R H W ks τ δ) : Function.Injective (cob H W δ) := by
  obtain ⟨u, hu⟩ := hs.triv
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have := (key_zero R hok hb (a := 0) (X := fun j => v j • τ) hs.rp.op hu hs.pos (zero_mem _)
    (fun i => eig_tau hs v i) fun g hg i => by
      have := cob_tau hs v hg i
      rw [hv] at this
      simp only [Pi.zero_apply, zero_smul] at this
      simpa using this.symm).2
  funext i
  exact smul_tau_inj hok hb hs (by simpa using congrFun this i)

end EigenCoboundaryInjective
end PhiModuleTheory.X
end
section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false

open scoped Matrix Classical

namespace PhiModuleTheory.X
open PadicHodge TwistedActionCalculus EigenCoboundaryInjective
namespace KummerPartBasis
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {B : Type} [CommRing B] [Algebra E B] {R : SemistablePeriodData E B}
  {ι : Type} [Fintype ι] [DecidableEq ι] {K : PadicCoeffField p} {ks : Sg E → ℕ}

noncomputable def bz (c : {σ // 0 < ks σ} × ι → K) (i : ι) : DDr E :=
  (fun σ => if h : 0 < ks σ then G.fD p ((c (⟨σ, h⟩, i) : K) : Qp p) else 0 : Sg E → BdRPlus p)

theorem bz_apply_of_pos (c : {σ // 0 < ks σ} × ι → K) (i : ι) {σ : Sg E} (h : 0 < ks σ) :
    bz c i σ = G.fD p ((c (⟨σ, h⟩, i) : K) : Qp p) := dif_pos h

theorem bz_apply_of_not_pos (c : {σ // 0 < ks σ} × ι → K) (i : ι) {σ : Sg E} (h : ¬ 0 < ks σ) : bz c i σ = 0 := dif_neg h

theorem bz_zero_apply (i : ι) : bz (0 : {σ // 0 < ks σ} × ι → K) i = 0 := by
  refine funext fun σ => ?_
  by_cases h : 0 < ks σ
  · rw [bz_apply_of_pos _ _ h]
    simp
    rfl
  · rw [bz_apply_of_not_pos _ _ h]
    rfl

theorem bz_add_apply (c c' : {σ // 0 < ks σ} × ι → K) (i : ι) : bz (c + c') i = bz c i + bz c' i := by
  refine funext fun σ => ?_
  change _ = bz c i σ + bz c' i σ
  by_cases h : 0 < ks σ
  · rw [bz_apply_of_pos _ _ h, bz_apply_of_pos _ _ h, bz_apply_of_pos _ _ h]
    simp
  · rw [bz_apply_of_not_pos _ _ h, bz_apply_of_not_pos _ _ h, bz_apply_of_not_pos _ _ h, add_zero]

theorem bz_smul_apply (q : ℚ_[p]) (c : {σ // 0 < ks σ} × ι → K) (i : ι) :
    bz (q • c) i = algebraMap ℚ_[p] E q • bz c i := by
  refine funext fun σ => ?_
  rw [Algebra.smul_def (algebraMap ℚ_[p] E q) (bz c i)]
  change _ = G.fD p (σ (algebraMap ℚ_[p] E q)) * bz c i σ
  by_cases h : 0 < ks σ
  · rw [bz_apply_of_pos _ _ h, bz_apply_of_pos _ _ h, AlgHom.commutes, ← map_mul]
    exact congrArg (G.fD p) (Algebra.smul_def q ((c (⟨σ, h⟩, i) : K) : Qp p))
  · rw [bz_apply_of_not_pos _ _ h, bz_apply_of_not_pos _ _ h, mul_zero]

theorem sigD_bz_of_mem {H : Subgroup (Γ p)} (hK : K.fixingSubgroup = H) {g : Γ p} (hg : g ∈ H)
    (c : {σ // 0 < ks σ} × ι → K) (i : ι) : componentwiseGaloisAction E g (bz c i) = bz c i := by
  refine funext fun σ => ?_
  rw [componentwiseGalois_apply]
  by_cases h : 0 < ks σ
  · rw [bz_apply_of_pos _ _ h, G.galois_algClosureToBdRPlus]
    congr 1
    rw [← hK] at hg
    exact (IntermediateField.mem_fixingSubgroup_iff K g).1 hg _ (c _).2
  · rw [bz_apply_of_not_pos _ _ h, map_zero]

noncomputable def bo (R : SemistablePeriodData E B) (u : Matrix ι ι B) (c : {σ // 0 < ks σ} × ι → K) : ι → DDr E :=
  u.map R.ι *ᵥ fun i => bz c i

theorem bo_zero_eq_zero (R : SemistablePeriodData E B) (u : Matrix ι ι B) : bo R u (0 : {σ // 0 < ks σ} × ι → K) = 0 := by
  have : (fun i => bz (0 : {σ // 0 < ks σ} × ι → K) i) = 0 := funext bz_zero_apply
  rw [bo, this, Matrix.mulVec_zero]

theorem period_map_add_coefficients (R : SemistablePeriodData E B) (u : Matrix ι ι B) (c c' : {σ // 0 < ks σ} × ι → K) :
    bo R u (c + c') = bo R u c + bo R u c' := by
  have : (fun i => bz (c + c') i) = (fun i => bz c i) + fun i => bz c' i := funext (bz_add_apply c c')
  rw [bo, this, Matrix.mulVec_add]
  rfl

theorem bo_smul_eq_algebraMap_smul (R : SemistablePeriodData E B) (u : Matrix ι ι B) (q : ℚ_[p]) (c : {σ // 0 < ks σ} × ι → K) :
    bo R u (q • c) = algebraMap ℚ_[p] E q • bo R u c := by
  have : (fun i => bz (q • c) i) = algebraMap ℚ_[p] E q • fun i => bz c i := funext (bz_smul_apply q c)
  rw [bo, this, Matrix.mulVec_smul]
  rfl

noncomputable def kummerPartSubmodule (H : Subgroup (Γ p)) (W : Γ p → Matrix ι ι E) (ks : Sg E → ℕ) : Submodule ℚ_[p] (ι → E) :=
  if ∀ σ, ks σ = 1 then (rInv H W).restrictScalars ℚ_[p] else ⊥

variable {H : Subgroup (Γ p)} {W : Γ p → Matrix ι ι E} {τ : B} {δ : Γ p → E}

theorem sum_one (hb : PeriodDataBasicProperties R) (h : ∀ σ, ks σ = 1) : (∑ᶠ σ, ks σ) = R.e := by
  haveI := hb.fin
  letI := Fintype.ofFinite (Sg E)
  rw [finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun σ _ => h σ, ← hb.card, Nat.card_eq_fintype_card]
  simp

theorem kummerPartSubmodule_facts (hok : R.Ok) (hb : PeriodDataBasicProperties R) (hs : CocycleCountSetting R H W ks τ δ) {a : ι → E} (ha : a ∈ kummerPartSubmodule H W ks) :
    a ∈ rInv H W ∧ ((∑ᶠ σ, ks σ) ≠ R.e → a = 0) ∧ ∀ i, R.ι τ ∣ a i • R.ell := by
  unfold kummerPartSubmodule at ha
  split_ifs at ha with h1
  · refine ⟨ha, fun h => absurd (sum_one hb h1) h, fun i => ?_⟩
    rw [Algebra.smul_def]
    refine Dvd.dvd.mul_left (dvd_of_apply fun σ => ?_) _
    have e1 := hs.fs.div σ
    rw [h1 σ, pow_one] at e1
    exact (e1.trans (hok.t_ι σ).symm).dvd.trans (dvd_apply hok.ell_t σ)
  · have : a = 0 := (Submodule.mem_bot _).1 ha
    subst this
    exact ⟨zero_mem _, fun _ => rfl, fun i => by simp⟩

end KummerPartBasis
end PhiModuleTheory.X
end
section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false

open scoped Matrix Classical

namespace PhiModuleTheory.X
open PadicHodge TwistedActionCalculus EigenCoboundaryInjective KummerPartBasis
namespace LowerBoundRelation
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {B : Type} [CommRing B] [Algebra E B] {R : SemistablePeriodData E B}
  {ι : Type} [Fintype ι] [DecidableEq ι] {K : PadicCoeffField p} {ks : Sg E → ℕ}
  {H : Subgroup (Γ p)} {W : Γ p → Matrix ι ι E} {τ : B} {δ : Γ p → E}

def IsCocycleUpToCoboundary (R : SemistablePeriodData E B) (H : Subgroup (Γ p)) (W : Γ p → Matrix ι ι E) (ks : Sg E → ℕ) (τ : B) (u : Matrix ι ι B)
    (K : PadicCoeffField p) (w : ({σ // 0 < ks σ} × ι → K) × kummerPartSubmodule H W ks) (y : Γ p → ι → E) : Prop :=
  ∃ x : ι → B, (∀ i, R.Eig (∑ᶠ σ, ks σ) (x i)) ∧
    (∀ i, R.ι τ ∣ R.ι (x i) - bo R u w.1 i + (w.2 : ι → E) i • R.ell) ∧
    ∀ g ∈ H, ∀ i, y g i • τ = R.ac W g x i - x i + (w.2 : ι → E) i • R.cK g

theorem isCocycleUpToCoboundary_zero (u : Matrix ι ι B) : IsCocycleUpToCoboundary R H W ks τ u K 0 0 := by
  refine ⟨0, fun i => by simp [SemistablePeriodData.Eig], fun i => ?_, fun g _ i => ?_⟩
  · rw [show (0 : ({σ // 0 < ks σ} × ι → K) × kummerPartSubmodule H W ks).1 = 0 from rfl, bo_zero_eq_zero]
    simp
  · have : R.ac W g (0 : ι → B) = 0 := by
      have := ac_sub R W g (0 : ι → B) 0
      simpa using this
    simp [this]

theorem isCocycleUpToCoboundary_add (u : Matrix ι ι B) (w w' : ({σ // 0 < ks σ} × ι → K) × kummerPartSubmodule H W ks) (y y' : Γ p → ι → E)
    (h : IsCocycleUpToCoboundary R H W ks τ u K w y) (h' : IsCocycleUpToCoboundary R H W ks τ u K w' y') : IsCocycleUpToCoboundary R H W ks τ u K (w + w') (y + y') := by
  obtain ⟨x, h1, h2, h3⟩ := h
  obtain ⟨x', h1', h2', h3'⟩ := h'
  refine ⟨x + x', fun i => eig_add R (h1 i) (h1' i), fun i => ?_, fun g hg i => ?_⟩
  · have e : R.ι ((x + x') i) - bo R u (w + w').1 i + ((w + w').2 : ι → E) i • R.ell =
        (R.ι (x i) - bo R u w.1 i + (w.2 : ι → E) i • R.ell) +
          (R.ι (x' i) - bo R u w'.1 i + (w'.2 : ι → E) i • R.ell) := by
      rw [Prod.fst_add, period_map_add_coefficients]
      simp only [Prod.snd_add, Submodule.coe_add, Pi.add_apply, map_add, add_smul]
      abel
    rw [e]
    exact dvd_add (h2 i) (h2' i)
  · simp only [Pi.add_apply, add_smul, h3 g hg i, h3' g hg i, ac_add, Prod.snd_add, Submodule.coe_add]
    abel

theorem isCocycleUpToCoboundary_smul (u : Matrix ι ι B) (q : ℚ_[p]) (w : ({σ // 0 < ks σ} × ι → K) × kummerPartSubmodule H W ks) (y : Γ p → ι → E)
    (h : IsCocycleUpToCoboundary R H W ks τ u K w y) : IsCocycleUpToCoboundary R H W ks τ u K (q • w) (q • y) := by
  obtain ⟨x, h1, h2, h3⟩ := h
  have hq : ∀ a : E, q • a = algebraMap ℚ_[p] E q * a := fun a => Algebra.smul_def q a
  refine ⟨algebraMap ℚ_[p] E q • x, fun i => eig_smul R _ (h1 i), fun i => ?_, fun g hg i => ?_⟩
  · have e : R.ι ((algebraMap ℚ_[p] E q • x) i) - bo R u (q • w).1 i + ((q • w).2 : ι → E) i • R.ell =
        algebraMap ℚ_[p] E q • (R.ι (x i) - bo R u w.1 i + (w.2 : ι → E) i • R.ell) := by
      rw [Prod.smul_fst, bo_smul_eq_algebraMap_smul]
      simp only [Prod.smul_snd, Submodule.coe_smul, Pi.smul_apply, map_smul, hq, smul_add, smul_sub, mul_smul]
    rw [e, Algebra.smul_def]
    exact (h2 i).mul_left _
  · rw [ac_smul]
    simp only [Pi.smul_apply, hq, mul_smul, h3 g hg i, Prod.smul_snd, Submodule.coe_smul, smul_add, smul_sub]

theorem exists_isCocycleUpToCoboundary (hok : R.Ok) (hb : PeriodDataBasicProperties R) (hs : CocycleCountSetting R H W ks τ δ) {u : GL ι B}
    (hu : ∀ g ∈ H, (W g).map (algebraMap E B) * u.val.map (R.s g) = u.val) (hK : K.fixingSubgroup = H)
    (w : ({σ // 0 < ks σ} × ι → K) × kummerPartSubmodule H W ks) :
    ∃ y, (InY R H W τ δ y ∧ Gud R H W (∑ᶠ σ, ks σ) fun g i => y g i • τ) ∧ IsCocycleUpToCoboundary R H W ks τ u.val K w y := by
  obtain ⟨ha, hke, hd⟩ := kummerPartSubmodule_facts hok hb hs w.2.2
  choose x hx1 hx2 using fun i => hs.fs.surj (bo R u.val w.1 i)
  have hdiv := fun i => dvd_add (hx2 i) (hd i)
  obtain ⟨y, y1, y2, y3⟩ := conn_step hok hb hs hx1 ha hke (b₀ := bo R u.val w.1) (fun g hg => by
    rw [bo, deRhamTensorAction_mulVec (hyp_ι R hok (hs.le hg) (hu g hg))]
    congr 1
    funext i
    exact sigD_bz_of_mem hK hg _ _) hdiv
  exact ⟨y, ⟨y1, y2⟩, x, hx1, hdiv, y3⟩

theorem eq_zero_of_isCocycleUpToCoboundary_of_mem_range (hok : R.Ok) (hb : PeriodDataBasicProperties R) (hs : CocycleCountSetting R H W ks τ δ) {u : GL ι B}
    (hu : ∀ g ∈ H, (W g).map (algebraMap E B) * u.val.map (R.s g) = u.val)
    (w : ({σ // 0 < ks σ} × ι → K) × kummerPartSubmodule H W ks) (m : Γ p → ι → E)
    (h : IsCocycleUpToCoboundary R H W ks τ u.val K w m) (hm : m ∈ LinearMap.range (cob H W δ)) : w = 0 := by
  obtain ⟨x, h1, h2, h3⟩ := h
  obtain ⟨v, rfl⟩ := hm
  obtain ⟨ha, -, -⟩ := kummerPartSubmodule_facts hok hb hs w.2.2
  obtain ⟨ha0, hX0⟩ := key_zero R hok hb (X := x - fun j => v j • τ) hs.rp.op hu hs.pos ha
    (fun i => eig_sub R (h1 i) (eig_tau hs v i)) fun g hg i => by
      have e := h3 g hg i
      rw [cob_tau hs v hg i] at e
      rw [ac_sub]
      simp only [Pi.sub_apply]
      linear_combination -e
  have hx : ∀ i, x i = v i • τ := fun i => sub_eq_zero.1 (congrFun hX0 i)
  have hdb : ∀ i, R.ι τ ∣ bo R u.val w.1 i := fun i => by
    have e := h2 i
    rw [ha0, hx i, map_smul, Pi.zero_apply, zero_smul, add_zero] at e
    have e2 : R.ι τ ∣ v i • R.ι τ := by
      rw [Algebra.smul_def]
      exact dvd_mul_left _ _
    have := dvd_sub e2 e
    simpa using this
  let v' : Matrix ι ι B := (u⁻¹ : GL ι B).val
  have hvu : v' * u.val = 1 := by
    rw [← Units.val_mul, inv_mul_cancel]; rfl
  have hUU : v'.map R.ι * u.val.map R.ι = 1 := by
    have := congrArg (fun M : Matrix ι ι B => M.map R.ι.toRingHom) hvu
    simp only [Matrix.map_mul] at this
    simpa using this
  have hz : ∀ i, R.ι τ ∣ bz w.1 i := fun i => by
    have e : (v'.map R.ι *ᵥ bo R u.val w.1) i = bz w.1 i := by
      rw [bo, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
    rw [← e]
    exact Finset.dvd_sum fun j _ => (hdb j).mul_left _
  have hc : w.1 = 0 := by
    funext ⟨⟨σ, hσ⟩, i⟩
    have e1 := dvd_apply (hz i) σ
    rw [bz_apply_of_pos _ _ hσ] at e1
    have e2 : G.xiBdRPlus p ∣ G.fD p ((w.1 (⟨σ, hσ⟩, i) : K) : Qp p) :=
      ((dvd_pow_self _ hσ.ne').trans (hs.fs.div σ).symm.dvd).trans e1
    have e3 := (G.thetaBdR_eq_zero_iff_xi_dvd _).2 e2
    rw [G.thetaBdR_algClosureToBdRPlus] at e3
    exact Subtype.ext (by simpa using e3)
  exact Prod.ext hc (Subtype.ext ha0)

end LowerBoundRelation

open LowerBoundRelation in
theorem lowerBound_of_bas (p : ℕ) [Fact p.Prime] (hb : Bas p) : CocycleLowerBound p := by
  intro E B _ _ R hok ι _ _ H W ks τ δ hs
  have hbr := hb E B R hok
  haveI := hok.fd
  obtain ⟨K, hKfd, hK⟩ := (PadicHodge.trans p).fixed H hs.rp.op
  obtain ⟨u, hu⟩ := hs.triv
  haveI := hbr.fin
  letI := Fintype.ofFinite {σ : Sg E // 0 < ks σ}
  obtain ⟨κ, hκ, y, h1, h2, h3⟩ := AbstractFamilyCount.count_family (cob H W δ) (cob_inj hok hbr hs)
    (fun y => InY R H W τ δ y ∧ Gud R H W (∑ᶠ σ, ks σ) fun g i => y g i • τ) (cob_good hok hbr hs)
    (IsCocycleUpToCoboundary R H W ks τ u.val K) (exists_isCocycleUpToCoboundary hok hbr hs hu hK) (isCocycleUpToCoboundary_zero _) (isCocycleUpToCoboundary_add _) (isCocycleUpToCoboundary_smul _)
    (eq_zero_of_isCocycleUpToCoboundary_of_mem_range hok hbr hs hu)
  refine ⟨κ, hκ, y, h1, h2, ?_⟩
  have hind : Module.finrank ℚ_[p] K = H.index := by
    rw [← hK]
    exact IntermediateField.finrank_eq_fixingSubgroup_index _ K
  have d1 : Module.finrank ℚ_[p] (ι → E) = R.e * Fintype.card ι := by
    simp [Module.finrank_pi_fintype, hok.rank, mul_comm]
  have d2 : Module.finrank ℚ_[p] ({σ : Sg E // 0 < ks σ} × ι → K) =
      H.index * Fintype.card ι * Nat.card {σ // 0 < ks σ} := by
    simp [Module.finrank_pi_fintype, hind, Nat.card_eq_fintype_card]
    ring
  rw [h3, d1, Module.finrank_prod, d2, ← add_assoc]
  by_cases hh : ∀ σ, ks σ = 1
  · have e : KummerPartBasis.kummerPartSubmodule H W ks = (rInv H W).restrictScalars ℚ_[p] := if_pos hh
    rw [if_pos hh, e, ← hok.rank, Module.finrank_mul_finrank]
    congr 1
  · have e : KummerPartBasis.kummerPartSubmodule H W ks = ⊥ := if_neg hh
    rw [if_neg hh, e]
    simp

end PhiModuleTheory.X
end
section

open scoped Classical

namespace PhiModuleTheory.X.PeriodCoefficientExtension
open PadicHodge PadicHodge.G PadicHodge.W PadicHodge.Z
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ext_E {E : PadicCoeffField p} {T : Type} [CommRing T] (f g : E →+* T)
    (h : ∀ a : OE E, f (toE E a) = g (toE E a)) (x : E) : f x = g x := by
  obtain ⟨k, a, ha⟩ := exists_OE_coe_eq_pow_mul x
  have h1 := h a
  rw [show toE E a = p ^ k * x from Subtype.ext ha, map_mul, map_mul, map_pow, map_pow, map_natCast,
    map_natCast] at h1
  have hu : IsUnit ((p : T) ^ k) := by
    have : IsUnit ((p : E) ^ k) := (IsUnit.mk0 _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)).pow k
    simpa using this.map f
  exact hu.mul_left_cancel h1

theorem isUnit_prime_periodRing (A : Type) [CommRing A] [Algebra ℤ_[p] A] : IsUnit (p : BmaxPlusWithCoefficients p A) := isUnit_p_bmaxPlusWithCoefficients
def coefficientFieldToPeriodRing (E : PadicCoeffField p) : E →+* BmaxPlusWithCoefficients p (OE E) :=
  (exists_extend_integers_of_isUnit_p E ((rB p (OE E)).comp (aR p (OE E))) (isUnit_prime_periodRing _)).choose
theorem jB_toE {E : PadicCoeffField p} (a : OE E) : coefficientFieldToPeriodRing E (toE E a) = rB p _ (aR p _ a) :=
  (exists_extend_integers_of_isUnit_p E ((rB p (OE E)).comp (aR p (OE E))) (isUnit_prime_periodRing _)).choose_spec a
@[reducible] def algB (E : PadicCoeffField p) : Algebra E (BmaxPlusWithCoefficients p (OE E)) := (coefficientFieldToPeriodRing E).toAlgebra
attribute [local instance] algB
theorem alg_a {E : PadicCoeffField p} (a : OE E) : algebraMap E (BmaxPlusWithCoefficients p (OE E)) (toE E a) = rB p _ (aR p _ a) := jB_toE a
theorem mor_E {E : PadicCoeffField p} (m : Mor p (OE E) (OE E)) (h : ∀ a, m.x a = a) (x : E) :
    m.B (algebraMap E _ x) = algebraMap E _ x :=
  ext_E (m.B.comp (algebraMap E _)) (algebraMap E _) (fun a => by
    simp only [RingHom.comp_apply, alg_a, Mor.morphism_map_toBmax, Mor.morphism_map_coeff, h]) x
def coeffFixingAlgHom {E : PadicCoeffField p} (m : Mor p (OE E) (OE E)) (h : ∀ a, m.x a = a) :
    BmaxPlusWithCoefficients p (OE E) →ₐ[E] BmaxPlusWithCoefficients p (OE E) :=
  { m.B with commutes' := mor_E m h }
theorem coeffFixingAlgHom_apply {E : PadicCoeffField p} (m : Mor p (OE E) (OE E)) (h : ∀ a, m.x a = a) (x) : coeffFixingAlgHom m h x = m.B x := rfl

section
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]
def psE (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] : BdRPlusWithCoefficients p (OE E) ≃+* DDr E :=
  RingEquiv.ofBijective (RingHom.pi fun σ : Sg E => (piD σ : BdRPlusWithCoefficients p (OE E) →+* BdRPlus p) :
    BdRPlusWithCoefficients p (OE E) →+* (Sg E → BdRPlus p)) deRhamProj_bijective
theorem deRhamSplitting_apply (y : BdRPlusWithCoefficients p (OE E)) (σ : Sg E) : (psE E y : Sg E → BdRPlus p) σ = piD σ y := rfl
theorem deRhamTensor_ext {x y : DDr E} (h : ∀ σ : Sg E, (x : Sg E → BdRPlus p) σ = (y : Sg E → BdRPlus p) σ) : x = y :=
  funext h
theorem alg_D (x : E) (σ : Sg E) : (algebraMap E (DDr E) x : Sg E → BdRPlus p) σ = fD p (σ x) := rfl
theorem deRhamSplitting_coeff (a : OE E) : psE E (coeffAinfToBdRPlus p _ (aR p _ a)) = algebraMap E (DDr E) (toE E a) :=
  deRhamTensor_ext fun σ => by rw [deRhamSplitting_apply, deRhamProj_coeff, alg_D]
theorem deRhamSplitting_galois {g : Γ p} (hg : g ∈ conjugatesFixer E) (y) : psE E (gD _ g y) = componentwiseGaloisAction E g (psE E y) :=
  deRhamTensor_ext fun σ => by
    have e : (g : Qp p →ₐ[ℚ_[p]] Qp p).comp σ = σ := AlgHom.ext fun a => hg σ a
    have := deRhamProj_galois g σ y
    rw [e] at this
    exact this
theorem deRhamSplitting_bdRPlus (b : BdRPlus p) (σ : Sg E) : (psE E (jD p _ b) : Sg E → BdRPlus p) σ = b := deRhamProj_inclusion σ b
theorem sig_apply (g : Γ p) (x : DDr E) (σ : Sg E) :
    (componentwiseGaloisAction E g x : Sg E → BdRPlus p) σ = σDp g ((x : Sg E → BdRPlus p) σ) := rfl
end
end
end PhiModuleTheory.X.PeriodCoefficientExtension
end
section

open scoped Classical

namespace PhiModuleTheory.X.PeriodAlgebraElements
open PadicHodge PadicHodge.G PadicHodge.W PadicHodge.Z PhiModuleTheory.X.PeriodCoefficientExtension
noncomputable section
variable {p : ℕ} [Fact p.Prime]
attribute [local instance] algB

theorem coeffChange_acris {A A' : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing A'] [Algebra ℤ_[p] A']
    (x : A →ₐ[ℤ_[p]] A') (y) : (mx x).M (cM p A y) = cM p A' y := by
  refine compMap_comp _ _ _ _ _ _ _ _ _ (fun z => Subtype.ext ?_) _
  exact RingHom.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers (p : Ainf p))
    (j := (mx x).P.comp (iP p A)) (k := iP p A') (RingHom.ext fun _ => by
      simp [iP_algebraMap, Mor.P_alg, Mor.morphism_map_ainf, mx])) z.1
theorem kummerLogElement_eq_baseChange (A : Type) [CommRing A] [Algebra ℤ_[p] A] (g : Γ p) :
    kummerLogElement A g = (mx (Algebra.ofId ℤ_[p] A)).B (cK g) := by
  rw [cK, Mor.B_alg, coeffChange_acris]; rfl

section
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]
variable (E) in
def iE : BmaxPlusWithCoefficients p (OE E) →ₐ[E] DDr E :=
  { (psE E).toRingHom.comp (io (integers_isCoefficientRing E)) with
    commutes' := fun x => ext_E (((psE E).toRingHom.comp (io (integers_isCoefficientRing E))).comp (algebraMap E _))
      (algebraMap E (DDr E)) (fun a => by
        simp only [RingHom.comp_apply, alg_a, io_rB_eq_rD]
        exact deRhamSplitting_coeff a) x }
theorem iE_eq_psE_iota (x) : iE E x = psE E (iota p _ x) := by rw [← coe_bmaxToDeRham_eq_iota (integers_isCoefficientRing E)]; rfl
theorem iE_apply_eq_piD (x) (σ : Sg E) : (iE E x : Sg E → BdRPlus p) σ = piD σ (io (integers_isCoefficientRing E) x) := rfl
theorem periodToDeRhamTensor_injective : Function.Injective (iE E) := fun x y h =>
  bmaxToDeRham_injective (integers_isCoefficientRing E) ((psE E).injective h)
theorem iE_galois_eq_sigD {g : Γ p} (hg : g ∈ conjugatesFixer E) (x) : iE E ((mσ _ g).B x) = componentwiseGaloisAction E g (iE E x) := by
  rw [iE_eq_psE_iota, iE_eq_psE_iota, (drs _ (integers_isCoefficientRing E)).iota_σ, deRhamSplitting_galois hg]
theorem associated_iE_tB_xB (σ : Sg E) : Associated ((iE E (tB p _) : Sg E → BdRPlus p) σ) (xiBdRPlus p) := by
  have := (associated_io_tB_xiD (integers_isCoefficientRing E)).map (piD σ).toMonoidHom
  rw [iE_apply_eq_piD]
  simpa [deRhamProj_xi] using this
theorem iE_cKA_apply (g : Γ p) (σ : Sg E) : (iE E (kummerLogElement _ g) : Sg E → BdRPlus p) σ = ιp (cK g) := by
  rw [iE_apply_eq_piD, kummerLogElement_eq_baseChange, coe_bmaxToDeRham_eq_iota (integers_isCoefficientRing E), (nat (p := p)).iota_x _ _ _ coef_padicInt₂ (integers_isCoefficientRing E), ← coe_bmaxToDeRham_eq_iota coef_padicInt₂,
    ← jD_iota_eq_io, xD_jD_eq_jD, deRhamProj_inclusion]
theorem dvd_D {x y : DDr E} (h : ∀ σ : Sg E, (x : Sg E → BdRPlus p) σ ∣ (y : Sg E → BdRPlus p) σ) : x ∣ y := by
  choose c hc using h
  exact ⟨(c : Sg E → BdRPlus p), funext hc⟩
theorem ex_l : ∃ l : DDr E, (∀ g, componentwiseGaloisAction E g l = l + iE E (kummerLogElement _ g)) ∧ iE E (tB p _) ∣ l := by
  obtain ⟨l, l1, l2⟩ := ex_ell (p := p)
  refine ⟨((fun _ => l : Sg E → BdRPlus p) : DDr E), fun g => funext fun σ => ?_, dvd_D fun σ => ?_⟩
  · refine (l2 g).trans ?_
    rw [← iE_cKA_apply g σ]; rfl
  · refine (associated_iE_tB_xB σ).dvd.trans ?_
    simpa [sL, TruncatedLogSeries] using l1 0
end

theorem alg_z (E : PadicCoeffField p) (z : ℤ_[p]) : algebraMap E (BmaxPlusWithCoefficients p (OE E)) (algebraMap ℚ_[p] E z) = zB p _ z := by
  have h := alg_a (algebraMap ℤ_[p] (OE E) z)
  rw [aR_alg] at h
  exact h
end
end PhiModuleTheory.X.PeriodAlgebraElements
end
section

open scoped Classical

namespace PhiModuleTheory.X.PeriodEigenFundamentalSequence
open PadicHodge PadicHodge.G PadicHodge.W PadicHodge.Z PhiModuleTheory.X.PeriodCoefficientExtension PhiModuleTheory.X.PeriodAlgebraElements
noncomputable section
variable {p : ℕ} [Fact p.Prime]
attribute [local instance] algB

theorem mπ_x (A : Type) [CommRing A] [Algebra ℤ_[p] A] (a : A) : (mπ p A).x a = a := by
  unfold mπ; split_ifs <;> rfl

section
variable (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E]
def coeffPeriodData (e : ℕ) (ϖ : OE E) : SemistablePeriodData E (BmaxPlusWithCoefficients p (OE E)) where
  e := e
  ϖ := toE E ϖ
  s g := coeffFixingAlgHom (mσ _ g) fun _ => rfl
  φ := coeffFixingAlgHom (mφ p _) fun _ => rfl
  π := coeffFixingAlgHom (mπ p _) (mπ_x _)
  ι := iE E
  t := tB p _
  cK := kummerLogElement _
  ell := (ex_l (E := E)).choose
end

section
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {e : ℕ} {ϖ : OE E}
omit [FiniteDimensional ℚ_[p] E] in
theorem periodRing_smul_eq_algebraMap_mul (a : E) (x : BmaxPlusWithCoefficients p (OE E)) : a • x = algebraMap E _ a * x := Algebra.smul_def _ _
theorem eig_iff {k : ℕ} {x} : (coeffPeriodData E e ϖ).Eig k x ↔ PhiModuleTheory.I.Eig ϖ k x := by
  change (mφ p _).B x = (toE E ϖ ^ k) • x ↔ (mφ p _).B x = _
  rw [periodRing_smul_eq_algebraMap_mul, map_pow, alg_a]
theorem fs_of (h1 : PhiModuleTheory.I.FSd p) (hr : PhiModuleTheory.I.IsRootOfPrimeExtension p E e ϖ) (ks : Sg E → ℕ) (h : 0 < ∑ᶠ σ, ks σ) :
    ∃ τ, (coeffPeriodData E e ϖ).Fsq ks τ := by
  rw [finsum_eq_sum_of_fintype] at h
  obtain ⟨τ, a1, a2, a3, a4⟩ := h1 E e ϖ hr ks h
  have hD : ∀ x y, iE E x ∣ iE E y ↔ iota p (OE E) x ∣ iota p (OE E) y := fun x y => by
    rw [iE_eq_psE_iota, iE_eq_psE_iota]
    exact map_dvd_iff (psE E)
  refine ⟨τ, ?_, fun σ => ?_, fun b => ?_, fun x hx hd => ?_⟩
  · rw [finsum_eq_sum_of_fintype]; exact eig_iff.2 a1
  · change Associated ((iE E τ : Sg E → BdRPlus p) σ) _
    rw [iE_apply_eq_piD, coe_bmaxToDeRham_eq_iota]
    have := a2.map (piD σ).toMonoidHom
    have e1 : piD σ (∑ σ', eS E σ' * xiD p (OE E) ^ ks σ') = xiBdRPlus p ^ ks σ := by
      simp [map_sum, deRhamProj_embeddingIdempotent, deRhamProj_xi]
    exact e1 ▸ this
  · obtain ⟨x, b1, b2⟩ := a3 ((psE E).symm b)
    rw [finsum_eq_sum_of_fintype]
    refine ⟨x, eig_iff.2 b1, ?_⟩
    have := map_dvd (psE E) b2
    rw [map_sub, RingEquiv.apply_symm_apply] at this
    change iE E τ ∣ iE E x - b
    rwa [iE_eq_psE_iota, iE_eq_psE_iota]
  · rw [finsum_eq_sum_of_fintype] at hx
    obtain ⟨a, c, hc⟩ := a4 x (eig_iff.1 hx) ((hD _ _).1 hd)
    have hu : IsUnit ((p : E) ^ c) :=
      (IsUnit.mk0 _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)).pow c
    obtain ⟨u, hu⟩ := hu
    refine ⟨u⁻¹.val * toE E a, ?_⟩
    have hv : algebraMap E (BmaxPlusWithCoefficients p (OE E)) u.val * algebraMap E _ u⁻¹.val = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have hp : algebraMap E (BmaxPlusWithCoefficients p (OE E)) u.val = (p : BmaxPlusWithCoefficients p (OE E)) ^ c := by
      rw [hu, map_pow, map_natCast]
    rw [periodRing_smul_eq_algebraMap_mul, map_mul, alg_a]
    linear_combination (algebraMap E (BmaxPlusWithCoefficients p (OE E)) u⁻¹.val) * hc - x * hv +
      x * (algebraMap E (BmaxPlusWithCoefficients p (OE E)) u⁻¹.val) * hp
end
end
end PhiModuleTheory.X.PeriodEigenFundamentalSequence
end
section

open scoped Classical

namespace PhiModuleTheory.X.FrobeniusEigenvectorLift
open PadicHodge PadicHodge.G PadicHodge.W PadicHodge.Z PhiModuleTheory.X.PeriodCoefficientExtension PhiModuleTheory.X.PeriodAlgebraElements PhiModuleTheory.X.AbstractPeriodRings
noncomputable section
variable {p : ℕ} [Fact p.Prime]
attribute [local instance] algB

section
variable {E : PadicCoeffField p}

theorem red_D [FiniteDimensional ℚ_[p] E] : IsReduced (BdRPlusWithCoefficients p (OE E)) := by
  obtain ⟨_, _, _⟩ := (bdRPlusProperties_of_max_deRham (p := p) max drs).dom
  refine ⟨fun x ⟨n, hn⟩ => deRhamProj_ext fun σ => ?_⟩
  have := congrArg (piD σ) hn
  rw [map_pow, map_zero] at this
  rw [map_zero]
  exact IsReduced.eq_zero _ ⟨n, this⟩

theorem xi_nu [FiniteDimensional ℚ_[p] E] : ¬ IsUnit (xiD p (OE E)) := fun h => by
  have := h.map (piD (E.val : Sg E))
  rw [deRhamProj_xi] at this
  exact prime_xB.not_isUnit this

theorem jp (n : ℕ) : coefficientFieldToPeriodRing E (n : E) = (n : BmaxPlusWithCoefficients p (OE E)) := map_natCast _ _

theorem uniformizer_pow_eq_prime {e : ℕ} {ϖ : OE E} (h : ϖ ^ e = (p : OE E)) : coefficientFieldToPeriodRing E (toE E ϖ) ^ e = (p : BmaxPlusWithCoefficients p (OE E)) := by
  rw [jB_toE, ← map_pow, ← map_pow, h, map_natCast, map_natCast]

theorem fix_φ (a : E) : (mφ p (OE E)).B (coefficientFieldToPeriodRing E a) = coefficientFieldToPeriodRing E a := mor_E (mφ p _) (fun _ => rfl) a

theorem fix_σ (g : Γ p) (a : E) : (mσ (OE E) g).B (coefficientFieldToPeriodRing E a) = coefficientFieldToPeriodRing E a := mor_E (mσ _ g) (fun _ => rfl) a

theorem p_ne : (p : E) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero

theorem lift_E [FiniteDimensional ℚ_[p] E] (k : ℕ) (y : BdRPlusWithCoefficients p (OE E)) : ∃ x, (mφ p _).B x = (p : BmaxPlusWithCoefficients p (OE E)) ^ k * x ∧
    xiD p _ ^ k ∣ io (integers_isCoefficientRing E) x - y := by
  have hF := fs _ (integers_isCoefficientRing E)
  have hD := drs _ (integers_isCoefficientRing E)
  obtain ⟨c, hc⟩ := hF.fs1 k
  obtain ⟨c', r, d, hd⟩ : ∃ c' r d, (p : BdRPlusWithCoefficients p (OE E)) ^ c' * y =
      (p : BdRPlusWithCoefficients p (OE E)) ^ 0 * coeffAinfToBdRPlus p _ r + xiD p _ ^ k * d := by
    obtain ⟨c', h⟩ := hD.bdd k y
    exact ⟨c', h⟩
  obtain ⟨x, -, x1, ⟨f, hf⟩⟩ := hc r
  rw [← coe_bmaxToDeRham_eq_iota (integers_isCoefficientRing E)] at hf
  have hq : io (integers_isCoefficientRing E) (coefficientFieldToPeriodRing E (((p : E) ^ c')⁻¹)) * (p : BdRPlusWithCoefficients p (OE E)) ^ c' = 1 := by
    have := congrArg (io (integers_isCoefficientRing E)) (j_inv (j := coefficientFieldToPeriodRing E) (pow_ne_zero c' (p_ne (E := E))))
    rw [map_mul, map_one, map_pow, map_pow, jp, map_natCast, mul_comm] at this
    exact this
  refine ⟨coefficientFieldToPeriodRing E (((p : E) ^ c')⁻¹) * x, ?_, ?_⟩
  · rw [map_mul, fix_φ, x1]; ring
  · refine ⟨io (integers_isCoefficientRing E) (coefficientFieldToPeriodRing E (((p : E) ^ c')⁻¹)) * (f - d), ?_⟩
    rw [map_mul]
    set q := io (integers_isCoefficientRing E) (coefficientFieldToPeriodRing E (((p : E) ^ c')⁻¹))
    rw [pow_zero, one_mul] at hd
    linear_combination q * hf - q * hd + y * hq

theorem ax [FiniteDimensional ℚ_[p] E] {e : ℕ} {ϖ : OE E} (hr : PhiModuleTheory.I.IsRootOfPrimeExtension p E e ϖ) :
    Ax (coefficientFieldToPeriodRing E) (io (integers_isCoefficientRing E)) (mφ p (OE E)).B (tB p _) (toE E ϖ) (xiD p _) e where
  e_pos := hr.1
  w_ne h := by
    have := congrArg (toE E) hr.2.1
    rw [map_pow, map_natCast, h, zero_pow hr.1.ne'] at this
    exact p_ne this.symm
  fix := fix_φ
  tMemNonZeroDivisors := ((max (p := p)) _ (integers_isCoefficientRing E)).t_nzd
  t_φ := by rw [uniformizer_pow_eq_prime hr.2.1]; exact ((max (p := p)) _ (integers_isCoefficientRing E)).t_phi
  t_ι := associated_io_tB_xiD (integers_isCoefficientRing E)
  xi_mem_nonZeroDivisors := (drs _ (integers_isCoefficientRing E)).nzd
  ξ_nu := xi_nu
  red := red_D
  inj := bmaxToDeRham_injective (integers_isCoefficientRing E)
  fs4 x h := (fs _ (integers_isCoefficientRing E)).fs4 x fun m => by rw [← coe_bmaxToDeRham_eq_iota (integers_isCoefficientRing E)]; exact h m
  fs2 k x hx hd := by
    rw [pow_mul, uniformizer_pow_eq_prime hr.2.1] at hx
    obtain ⟨a, c, hc⟩ := (fs _ (integers_isCoefficientRing E)).fs2 k x hx (by rw [← coe_bmaxToDeRham_eq_iota (integers_isCoefficientRing E)]; exact hd)
    refine ⟨((p : E) ^ c)⁻¹ * toE E a, ?_⟩
    have hi := j_inv (j := coefficientFieldToPeriodRing E) (pow_ne_zero c (p_ne (E := E)))
    rw [map_mul, jB_toE]
    rw [map_pow, jp] at hi
    linear_combination coefficientFieldToPeriodRing E ((p : E) ^ c)⁻¹ * hc - x * hi
  lift k y := by
    obtain ⟨x, h1, h2⟩ := lift_E k y
    exact ⟨x, by rw [pow_mul, uniformizer_pow_eq_prime hr.2.1, h1], h2⟩
end
end
end PhiModuleTheory.X.FrobeniusEigenvectorLift
end
section

open scoped Classical

namespace PhiModuleTheory.X.EmbeddingIdempotentSum
open PadicHodge PadicHodge.G PadicHodge.W PadicHodge.Z PhiModuleTheory.X.PeriodCoefficientExtension PhiModuleTheory.X.PeriodAlgebraElements PhiModuleTheory.X.AbstractPeriodRings PhiModuleTheory.X.FrobeniusEigenvectorLift
noncomputable section
variable {p : ℕ} [Fact p.Prime]
attribute [local instance] algB

section
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

theorem card_S (S : Fintype (Sg E)) {e : ℕ} (h : Module.finrank ℚ_[p] E = e) : Fintype.card (Sg E) = e := by
  rw [← h]
  convert AlgHom.card ℚ_[p] E (Qp p)

theorem prod_idempotent_xi_pow_eq_sum (ks : Sg E → ℕ) : ∏ σ, (eS E σ * xiD p _ + (1 - eS E σ)) ^ ks σ =
    ∑ σ, eS E σ * xiD p (OE E) ^ ks σ := by
  refine deRhamProj_ext fun τ => ?_
  rw [map_prod, map_sum, Finset.prod_eq_single τ, Finset.sum_eq_single τ]
  · simp [deRhamProj_embeddingIdempotent, deRhamProj_xi]
  · intro σ _ h
    simp [deRhamProj_embeddingIdempotent, h.symm]
  · simp
  · intro σ _ h
    simp [deRhamProj_embeddingIdempotent, deRhamProj_xi, h.symm]
  · simp

theorem sum_idempotent_mul_xi : ∑ σ, eS E σ * xiD p (OE E) ^ 1 = xiD p (OE E) := by
  refine deRhamProj_ext fun τ => ?_
  rw [map_sum, Finset.sum_eq_single τ]
  · simp [deRhamProj_embeddingIdempotent, deRhamProj_xi]
  · intro σ _ h
    simp [deRhamProj_embeddingIdempotent, h.symm]
  · simp

theorem associated_prod_pow_sum_idempotent_xi {ts : Sg E → BmaxPlusWithCoefficients p (OE E)}
    (h : ∀ σ, Associated (iota p _ (ts σ)) (eS E σ * xiD p _ + (1 - eS E σ))) (ks : Sg E → ℕ) :
    Associated (io (integers_isCoefficientRing E) (∏ σ, ts σ ^ ks σ)) (∑ σ, eS E σ * xiD p _ ^ ks σ) := by
  rw [← prod_idempotent_xi_pow_eq_sum, map_prod]
  refine Associated.prod _ _ _ fun σ _ => ?_
  rw [map_pow, coe_bmaxToDeRham_eq_iota]
  exact (h σ).pow_pow
end
end

theorem _root_.PhiModuleTheory.I.fundamental_sequence_divisor_of_lubinTate (p : ℕ) [Fact p.Prime] (h : PhiModuleTheory.I.LubinTatePeriodExists p) : PhiModuleTheory.I.FSd p := by
  intro E _ e ϖ hr ks _
  choose ts t1 t2 using h E e ϖ hr
  have R := ax hr
  have hs : ∀ σ, (mφ p (OE E)).B (ts σ) = coefficientFieldToPeriodRing E (toE E ϖ) * ts σ := fun σ => by
    have := t1 σ
    rw [PhiModuleTheory.I.Eig, pow_one] at this
    rw [jB_toE]; exact this
  have hT : Associated (io (integers_isCoefficientRing E) (∏ σ, ts σ)) (xiD p _) := by
    have h0 := associated_prod_pow_sum_idempotent_xi t2 fun _ => 1
    have h1 := sum_idempotent_mul_xi (E := E)
    simp only [pow_one] at h0 h1
    rwa [h1] at h0
  obtain ⟨a1, a2⟩ := fs_abs R hs (card_S _ hr.2.2.2) hT ks
  refine ⟨∏ σ, ts σ ^ ks σ, ?_, ?_, fun b => ?_, fun x hx hd => ?_⟩
  · have := eig_prod hs ks
    rw [jB_toE] at this
    exact this
  · rw [← coe_bmaxToDeRham_eq_iota (integers_isCoefficientRing E)]
    exact associated_prod_pow_sum_idempotent_xi t2 ks
  · obtain ⟨x, b1, b2⟩ := a1 b
    rw [jB_toE] at b1
    refine ⟨x, b1, ?_⟩
    rw [← coe_bmaxToDeRham_eq_iota (integers_isCoefficientRing E)]
    exact b2
  · rw [← coe_bmaxToDeRham_eq_iota (integers_isCoefficientRing E)] at hd
    obtain ⟨a, ha⟩ := a2 x (by rw [jB_toE]; exact hx) hd
    obtain ⟨c, b, hb⟩ := exists_OE_coe_eq_pow_mul a
    refine ⟨b, c, ?_⟩
    rw [ha, ← jB_toE, show toE E b = p ^ c * a from Subtype.ext hb, map_mul, map_pow, jp]
    ring
end PhiModuleTheory.X.EmbeddingIdempotentSum
end
section

open scoped Classical Matrix

namespace PhiModuleTheory.X.FrobeniusDiagonalMatrix
open PadicHodge PadicHodge.G PadicHodge.W PadicHodge.Z PhiModuleTheory.X.PeriodCoefficientExtension PhiModuleTheory.X.PeriodAlgebraElements PhiModuleTheory.X.AbstractPeriodRings PhiModuleTheory.X.FrobeniusEigenvectorLift PhiModuleTheory.X.FrobeniusLatticeDivision
noncomputable section
variable {p : ℕ} [Fact p.Prime]
attribute [local instance] algB

theorem matrix_map_smul_ringHom₅ {S T ι κ : Type} [CommRing S] [CommRing T] (f : S →+* T) (a : S) (M : Matrix ι κ S) :
    (a • M).map f = f a • M.map f := by
  ext; simp

section
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n : ℕ}

theorem io_zB₂ (z : ℤ_[p]) : io (integers_isCoefficientRing E) (zB p _ z) = jD p _ (aD p (algebraMap _ _ z)) := by
  rw [jD_aD_eq_rD_iR]
  exact io_rB_eq_rD _ _

theorem map_galois_eq_cyclotomic_pow_smul (g : Γ p) (ρm : Matrix (Fin n) (Fin n) ℤ_[p]) (G : Matrix (Fin n) (Fin n) (BdRPlus p)) (c h : ℕ)
    (P : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E))) (γ : GL (Fin n) (BdRPlusWithCoefficients p (OE E)))
    (hG : ρm.map (fun a => aD p (algebraMap ℤ_[p] (Ainf p) a)) * G.map (σDp g) =
      algClosureToBdRPlus p (epsL g : Qp p) ^ h • G)
    (hP : P.map (io (integers_isCoefficientRing E)) = io (integers_isCoefficientRing E) (tB p _) ^ c • (G.map (jD p _) * γ.val)) :
    (ρm.map (zB p (OE E)) * P.map (mσ _ g).B).map (io (integers_isCoefficientRing E)) =
      io (integers_isCoefficientRing E) (zB p _ (chi g)) ^ (c + h) •
        (P.map (io (integers_isCoefficientRing E)) * (γ⁻¹).val * γ.val.map (gD _ g)) := by
  have e1 : jD p (OE E) (algClosureToBdRPlus p (epsL g : Qp p)) = io (integers_isCoefficientRing E) (zB p _ (chi g)) := by
    rw [io_zB₂, ← algClosureToBdRPlus_padicInt, ← cyclotomicCharacter_val_eq_algebraMap, coe_algClosureToBdRPlus]
  have e2 : gD _ g (io (integers_isCoefficientRing E) (tB p _)) =
      io (integers_isCoefficientRing E) (zB p _ (chi g)) * io (integers_isCoefficientRing E) (tB p _) := by
    have := (drs _ (integers_isCoefficientRing E)).iota_σ g (tB p _)
    rw [← coe_bmaxToDeRham_eq_iota (integers_isCoefficientRing E)] at this
    rw [← this, ((max (p := p)) _ (integers_isCoefficientRing E)).t_σ, map_mul]
    rfl
  have e3 : (ρm.map (zB p (OE E))).map (io (integers_isCoefficientRing E)) =
      (ρm.map (fun a => aD p (algebraMap ℤ_[p] (Ainf p) a))).map (jD p _) := by
    ext a b
    simp only [Matrix.map_apply, io_zB₂]
  have e4 : (P.map (mσ _ g).B).map (io (integers_isCoefficientRing E)) = (P.map (io (integers_isCoefficientRing E))).map (gD _ g) := by
    ext a b
    simp only [Matrix.map_apply]
    rw [coe_bmaxToDeRham_eq_iota]
    exact (drs _ (integers_isCoefficientRing E)).iota_σ g _
  have e5 : (G.map (jD p (OE E))).map (gD _ g) = (G.map (σDp g)).map (jD p _) := by
    ext a b
    simp only [Matrix.map_apply, jσ]
  have e6 : G.map (jD p (OE E)) * γ.val * (γ⁻¹).val = G.map (jD p _) := by
    rw [Matrix.mul_assoc, show γ.val * (γ⁻¹).val = 1 from γ.mul_inv, Matrix.mul_one]
  rw [Matrix.map_mul, e3, e4, hP, matrix_map_smul_ringHom₅, Matrix.map_mul, e5, map_pow, e2, Matrix.mul_smul,
    ← Matrix.mul_assoc, ← Matrix.map_mul, hG, matrix_map_smul_ringHom₅, map_pow, e1]
  simp only [Matrix.smul_mul, smul_smul, e6]
  congr 1
  ring

omit [FiniteDimensional ℚ_[p] E] in
theorem zB_eq_jB_algebraMap (z : ℤ_[p]) : zB p (OE E) z = coefficientFieldToPeriodRing E (algebraMap ℚ_[p] E z) := (alg_z E z).symm

omit [FiniteDimensional ℚ_[p] E] in
theorem X_φ (g : Γ p) (ρm : Matrix (Fin n) (Fin n) ℤ_[p]) (P : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E)))
    (d : Fin n → E) (hφ : P.map (mφ p _).B = P * Matrix.diagonal fun i => coefficientFieldToPeriodRing E (d i)) :
    (ρm.map (zB p (OE E)) * P.map (mσ _ g).B).map (mφ p _).B =
      (ρm.map (zB p (OE E)) * P.map (mσ _ g).B) * Matrix.diagonal fun i => coefficientFieldToPeriodRing E (d i) := by
  have e1 : (ρm.map (zB p (OE E))).map (mφ p _).B = ρm.map (zB p (OE E)) := by
    ext a b
    simp only [Matrix.map_apply, zB_eq_jB_algebraMap, fix_φ]
  have e2 : (P.map (mσ _ g).B).map (mφ p _).B = (P.map (mφ p _).B).map (mσ _ g).B := by
    ext a b
    simp only [Matrix.map_apply, σB_φB]
  have e3 : (Matrix.diagonal fun i => coefficientFieldToPeriodRing E (d i)).map (mσ (OE E) g).B =
      Matrix.diagonal fun i => coefficientFieldToPeriodRing E (d i) := by
    ext a b
    by_cases h : a = b
    · subst h; simp [fix_σ]
    · simp [Matrix.diagonal_apply_ne _ h]
  rw [Matrix.map_mul, e1, e2, hφ, Matrix.map_mul, e3, Matrix.mul_assoc]
end
end

theorem _root_.PhiModuleTheory.I.curveClassification_of_latticeModification (p : ℕ) [Fact p.Prime] (h0 : PhiModuleTheory.I.LatticeModificationClassification p) : PhiModuleTheory.I.CurveClassificationOutput p := by
  rintro n H ρ - - ⟨h, c, P₀, Q₀, hPQ0, hg⟩
  obtain ⟨E, e, ϖ, k, N, c', P, Q, γ, hr, hPQ, hφ, hι⟩ := h0 n c P₀ Q₀ hPQ0
  have : FiniteDimensional ℚ_[p] E := Module.finite_of_finrank_pos (by rw [hr.2.2.2]; exact hr.1)
  have R := ax hr
  rw [← coe_bmaxToDeRham_eq_iota (integers_isCoefficientRing E)] at hι
  have hφ' : P.map (mφ p (OE E)).B = P * Matrix.diagonal fun i => coefficientFieldToPeriodRing E (toE E ϖ) ^ k i := by
    simpa only [jB_toE] using hφ
  have hφ2 : P.map (mφ p (OE E)).B = P * Matrix.diagonal fun i => coefficientFieldToPeriodRing E (toE E ϖ ^ k i) := by
    simpa only [map_pow] using hφ'
  have main : ∀ g : Γ p, ∃ C : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E)), g ∈ H →
      (ρ g).val.map (fun a => rB p _ (iR p _ (algebraMap ℤ_[p] (Ainf p) a))) * P.map (mσ _ g).B =
        rB p (OE E) (iR p _ (algebraMap ℤ_[p] _
          (cyclotomicCharacter (Qp p) p g.toRingEquiv).val)) ^ (c' + h) • (P * C) ∧
      γ.val * C.map (iota p _) = γ.val.map (gD _ g) ∧
      ∀ a b, (-(k a : ℤ) < -(k b : ℤ) → C a b = 0) ∧
        (-(k b : ℤ) ≤ -(k a : ℤ) → PhiModuleTheory.I.Eig ϖ (-(k a : ℤ) - -(k b : ℤ)).toNat (C a b)) := by
    intro g
    by_cases hgH : g ∈ H
    swap
    · exact ⟨0, fun h => absurd h hgH⟩
    have hcz : algebraMap ℚ_[p] E (chi g : ℤ_[p]) ≠ 0 := by
      refine (map_ne_zero _).2 fun h1 => ?_
      exact (cyclotomicCharacter (Qp p) p g.toRingEquiv).ne_zero (PadicInt.coe_eq_zero.1 h1)
    set cz := algebraMap ℚ_[p] E (chi g : ℤ_[p]) with hcz'
    have hX := X_φ g (ρ g).val P _ hφ2
    have hXι := map_galois_eq_cyclotomic_pow_smul g (ρ g).val P₀ c' h P γ (hg g hgH) hι
    have hQP := comm_of (pow_mem R.tMemNonZeroDivisors N) hPQ
    have hM : (Q * ((ρ g).val.map (zB p (OE E)) * P.map (mσ _ g).B)).map (io (integers_isCoefficientRing E)) =
        io (integers_isCoefficientRing E) (tB p _) ^ N • (io (integers_isCoefficientRing E) (zB p _ (chi g)) ^ (c' + h) •
          ((γ⁻¹).val * γ.val.map (gD _ g))) := by
      have e1 : Q.map (io (integers_isCoefficientRing E)) * P.map (io (integers_isCoefficientRing E)) =
          io (integers_isCoefficientRing E) (tB p _) ^ N • (1 : Matrix (Fin n) (Fin n) _) := by
        rw [← Matrix.map_mul, hQP, matrix_map_smul_ringHom₅, map_pow, Matrix.map_one _ (map_zero _) (map_one _)]
      rw [Matrix.map_mul, hXι, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e1,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, smul_comm]
    have hX' : ((ρ g).val.map (zB p (OE E)) * P.map (mσ _ g).B).map (mφ p (OE E)).B =
        ((ρ g).val.map (zB p (OE E)) * P.map (mσ _ g).B) *
          Matrix.diagonal fun i => coefficientFieldToPeriodRing E (toE E ϖ) ^ k i := by
      simpa only [map_pow] using hX
    obtain ⟨D1, d1, d2, d3⟩ := div_lat R hPQ hφ' hX' hM
    have hu : zB p (OE E) (chi g) ^ (c' + h) * coefficientFieldToPeriodRing E cz⁻¹ ^ (c' + h) = 1 := by
      rw [zB_eq_jB_algebraMap, ← mul_pow, j_inv hcz, one_pow]
    refine ⟨coefficientFieldToPeriodRing E cz⁻¹ ^ (c' + h) • D1, fun _ => ⟨?_, ?_, fun a b => ⟨fun hh => ?_, fun hh => ?_⟩⟩⟩
    · change (ρ g).val.map (zB p (OE E)) * P.map (mσ _ g).B =
        zB p (OE E) (chi g) ^ (c' + h) • (P * (coefficientFieldToPeriodRing E cz⁻¹ ^ (c' + h) • D1))
      rw [Matrix.mul_smul, smul_smul, hu, one_smul]
      exact d1
    · have e1 : io (integers_isCoefficientRing E) (coefficientFieldToPeriodRing E cz⁻¹ ^ (c' + h)) * io (integers_isCoefficientRing E) (zB p (OE E) (chi g)) ^ (c' + h) = 1 := by
        rw [← map_pow (io (integers_isCoefficientRing E)), ← map_mul, mul_comm, hu, map_one]
      rw [← coe_bmaxToDeRham_eq_iota (integers_isCoefficientRing E), matrix_map_smul_ringHom₅, d2, smul_smul, e1, one_smul, ← Matrix.mul_assoc,
        show γ.val * (γ⁻¹).val = 1 from γ.mul_inv, Matrix.one_mul]
    · rw [Matrix.smul_apply, (d3 a b).2 (by omega), smul_zero]
    · have e1 : (-(k a : ℤ) - -(k b : ℤ)).toNat = k b - k a := by omega
      rw [e1]
      change (mφ p (OE E)).B ((coefficientFieldToPeriodRing E cz⁻¹ ^ (c' + h) • D1) a b) = _
      rw [Matrix.smul_apply, smul_eq_mul, map_mul, (d3 a b).1 (by omega), ← jB_toE,
        map_pow (mφ p (OE E)).B, fix_φ]
      ring
  choose C hC using main
  exact ⟨E, e, ϖ, fun i => -(k i : ℤ), c' + h, N, P, Q, C, γ, hr, hPQ, fun g hg => hC g hg⟩
end PhiModuleTheory.X.FrobeniusDiagonalMatrix
end
