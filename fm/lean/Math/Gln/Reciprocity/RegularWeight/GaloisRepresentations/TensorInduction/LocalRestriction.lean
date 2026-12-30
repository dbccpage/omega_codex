import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.TransportAtP
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.UniformiserEmbeddings
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.DisjointTowers
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.LocalToGlobal
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.EigenvaluesOfPowers
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.Defs
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.AwayFromP
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.SeparationClauses
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SteinbergBlocks.StableEigenlines
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace SemistableCompatibility
namespace ConjugateRestrictionWeights
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F

variable {p : ℕ} [Fact p.Prime]

theorem type_and_pure_of_restrict_conj (hL : PadicHodge.T.HodgeTateDeRhamProperties p) {n : ℕ} {H H' : Subgroup (PadicHodge.Γ p)} (hH' : IsOpen (H' : Set (PadicHodge.Γ p)))
    (hle : H' ≤ H) {ρ ρ' : PadicHodge.LRep p n} (X : GL (Fin n) (PadicHodge.Qp p)) (hρ : ∀ g ∈ H', ρ' g = X * ρ g * X⁻¹) :
    (PadicHodge.SSt H ρ → PadicHodge.SSt H' ρ') ∧ (PadicHodge.DeR H ρ → PadicHodge.DeR H' ρ') ∧
    (PadicHodge.DeR H ρ → ∀ M, PadicHodge.HasHT H ρ 1 M → PadicHodge.HasHT H' ρ' 1 M) ∧
    (∀ J, TyL J H ρ → TyL J H' ρ') ∧ (∀ (ι : PadicHodge.Qp p ≃+* ℂ) w, IsWeilDelignePure ι w H ρ → IsWeilDelignePure ι w H' ρ') := by
  have R := hL.res n H H' ρ ρ' X 1 hH' (fun g hg => by simpa using hle hg) (fun g hg => by simpa using hρ g hg)
  refine ⟨R.2.1, R.2.2.1, fun hd M hM => ?_, fun J ⟨r, hr⟩ => ⟨r, by simpa using R.2.2.2.2 r _ hr⟩,
    fun ι w ⟨r, N, hr, hp⟩ => ⟨r, N, by simpa using R.2.2.2.2 r N hr, fun g hg f hf hd => hp g (hle hg) f hf hd⟩⟩
  have h := (R.2.2.2.1 (hL.hodgeTateOfDeRham n H ρ hd)).2 1 M
  rw [mul_one] at h
  exact h.1 hM

theorem hom_one {n : ℕ} {H : Subgroup G} {Z : Rep n (Ol p)} (hZ : IsHom H Z) : Z 1 = 1 := by
  have := hZ 1 (one_mem H) 1 (one_mem H)
  rw [mul_one] at this
  exact (mul_eq_left.1 this.symm)

theorem hom_inv {n : ℕ} {H : Subgroup G} {Z : Rep n (Ol p)} (hZ : IsHom H Z) {m : G} (hm : m ∈ H) :
    Z m⁻¹ = (Z m)⁻¹ := by
  have := hZ m⁻¹ (inv_mem hm) m hm
  rw [inv_mul_cancel, hom_one hZ] at this
  exact eq_inv_of_mul_eq_one_left this.symm

theorem genericFibre_conjRep_mul {n : ℕ} {H : Subgroup G} {Z : Rep n (Ol p)} (hZ : IsHom H Z) {σ m g : G} (hm : m ∈ H)
    (hx : σ⁻¹ * g * σ ∈ H) : gen (cjR (σ * m) Z) g = (gen Z m)⁻¹ * gen (cjR σ Z) g * gen Z m := by
  have e : (σ * m)⁻¹ * g * (σ * m) = m⁻¹ * (σ⁻¹ * g * σ) * m := by group
  simp only [cjR, gen, e]
  rw [hZ _ (mul_mem (inv_mem hm) hx) _ hm, hZ _ (inv_mem hm) _ hx, hom_inv hZ hm]
  simp [map_mul, map_inv]

theorem comp_mul (j : Qb →+* Ql p) (σ m : G) :
    j.comp ((σ * m : G) : Qb →+* Qb) = (j.comp (σ : Qb →+* Qb)).comp (m : Qb →+* Qb) := by
  ext x; rfl

theorem symPowerProductWeights₂_congr {s : ℕ} {aθ : (Qb →+* Ql p) → ℤ} {a b : Fin s → (Qb →+* Ql p) → ℤ} {k : Fin s → ℕ}
    {j j' : Qb →+* Ql p} (h0 : aθ j = aθ j') (h : ∀ t, a t j = a t j' ∧ b t j = b t j') :
    symPowerProductWeights₂ aθ a b k j = symPowerProductWeights₂ aθ a b k j' := by
  simp only [symPowerProductWeights₂, h0, fun t => (h t).1, fun t => (h t).2]

end ConjugateRestrictionWeights
end SemistableCompatibility
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace SemistableCompatibility
namespace ProductBaseChange
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F NormalClosureGalois ConjugateRestrictionWeights

variable {p : ℕ} [Fact p.Prime]

theorem nzUp {m : ℕ} {K L' : Fld} (fL' : FiniteDimensional ℚ L') {P : Ideal Zb} {Y : Rep m (Ol p)} :
    InertiaImageInfinite (K ⊔ L') P Y ↔ InertiaImageInfinite K P Y := by
  constructor
  · intro h N fN
    obtain ⟨g, hg, hY⟩ := h N fN
    exact ⟨g, ⟨⟨hg.1.1, (memSup.1 hg.1.2).1⟩, hg.2⟩, hY⟩
  · intro h N fN
    obtain ⟨g, hg, hY⟩ := h (L' ⊔ N) inferInstance
    exact ⟨g, ⟨⟨hg.1.1, memSup.2 ⟨hg.1.2, (memSup.1 hg.2).1⟩⟩, (memSup.1 hg.2).2⟩, hY⟩

theorem conj_mem_inertia_inv_smul₃ (s g : G) {P : Ideal Zb} (h : g ∈ Ine P) : s⁻¹ * g * s ∈ Ine (s⁻¹ • P) := by
  have h' : ∀ x : Zb, g • x - x ∈ P := h
  show ∀ x : Zb, (s⁻¹ * g * s) • x - x ∈ s⁻¹ • P
  intro x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, smul_sub, ← mul_smul, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel, one_mul, mul_smul]
  exact h' _

theorem nzConj1 {m : ℕ} {M : Fld} {Y : Rep m (Ol p)} (hY : IsHom (Gal M) Y) {h : G} (hh : h ∈ Gal M)
    {Q : Ideal Zb} (hn : InertiaImageInfinite M Q Y) : InertiaImageInfinite M (h⁻¹ • Q) Y := by
  intro N fN
  have := fN
  obtain ⟨g, hg, hYg⟩ := hn (normalClosureRat N) (finiteDimensional_normalClosureRat N)
  refine ⟨h⁻¹ * g * h, Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2 ⟨conj_mem_inertia_inv_smul₃ h g hg.1.1, ?_⟩, ?_⟩, ?_⟩
  · exact mul_mem (mul_mem (inv_mem hh) hg.1.2) hh
  · have := conj_mem_gal_normalClosureRat N h⁻¹ g hg.2
    rw [inv_inv] at this
    exact Gal_anti (le_normalClosureRat N) this
  · intro e
    apply hYg
    rw [hY _ (mul_mem (inv_mem hh) hg.1.2) _ hh, hY _ (inv_mem hh) _ hg.1.2, hom_inv hY hh] at e
    have e2 := congrArg (fun x => Y h * x * (Y h)⁻¹) e
    simpa [mul_assoc] using e2

theorem nzConj {m : ℕ} {M : Fld} {Y : Rep m (Ol p)} (hY : IsHom (Gal M) Y) {h : G} (hh : h ∈ Gal M)
    {Q : Ideal Zb} : InertiaImageInfinite M (h⁻¹ • Q) Y ↔ InertiaImageInfinite M Q Y := by
  refine ⟨fun hn => ?_, nzConj1 hY hh⟩
  have := nzConj1 hY (inv_mem hh) hn
  rwa [inv_inv, smul_inv_smul] at this

theorem monodromyType_sup_smul {s : ℕ} {M L' : Fld} (fL' : FiniteDimensional ℚ L') {Y : Fin s → Rep 2 (Ol p)}
    (hY : ∀ t, IsHom (Gal M) (Y t)) {h : G} (hh : h ∈ Gal M) (Q : Ideal Zb) (k : Fin s → ℕ) (D : ℕ) :
    symPowerProductJordanType (M ⊔ L') (h⁻¹ • Q) Y k D = symPowerProductJordanType M Q Y k D := by
  have e : ∀ t, InertiaImageInfinite (M ⊔ L') (h⁻¹ • Q) (Y t) ↔ InertiaImageInfinite M Q (Y t) := fun t =>
    (nzUp fL').trans (nzConj (hY t) hh)
  unfold symPowerProductJordanType
  simp only [e]

theorem hasJordanType_of_le {m : ℕ} {L L' : Fld} (fL' : FiniteDimensional ℚ L') (hle : L ≤ L') {P : Ideal Zb}
    {r : Rep m (Ol p)} {β : Multiset ℕ} (h : HasJordanType L P r β) : HasJordanType L' P r β := by
  have e : L ⊔ L' = L' := sup_eq_right.2 hle
  have nz : InertiaImageInfinite L' P r ↔ InertiaImageInfinite L P r := by rw [← e]; exact nzUp fL'
  refine ⟨fun hn => ?_, fun hn => h.2 (fun h' => hn (nz.2 h'))⟩
  obtain ⟨N, fN, hN⟩ := h.1 (nz.1 hn)
  exact ⟨N, fN, fun g hg => hN g ⟨⟨hg.1.1, Gal_anti hle hg.1.2⟩, hg.2⟩⟩

theorem tr_conj {n : ℕ} (u b : GL (Fin n) (Ql p)) :
    ((u⁻¹ * b * u : GL (Fin n) (Ql p)) : Matrix (Fin n) (Fin n) (Ql p)).trace =
      (b : Matrix (Fin n) (Fin n) (Ql p)).trace := by
  rw [Units.val_mul, Matrix.trace_mul_comm, Units.val_mul, ← mul_assoc, Units.mul_inv, one_mul]

theorem tau_conjRep_mul {M : Fld} {A : Rep 2 (Ol p)} (hA : IsHom (Gal M) A) {σ m x : G} (hm : m ∈ Gal M)
    (hx : σ⁻¹ * x * σ ∈ Gal M) : tau (cjR (σ * m) A) x = tau (cjR σ A) x := by
  have hx' : σ⁻¹ * x⁻¹ * σ ∈ Gal M := by
    have := inv_mem hx; simpa [mul_assoc] using this
  simp only [tau]
  rw [genericFibre_conjRep_mul hA hm hx, genericFibre_conjRep_mul hA hm hx', tr_conj, tr_conj]

theorem sepUp {M M'' L' : Fld} (fL' : FiniteDimensional ℚ L') {A A' : Rep 2 (Ol p)} (hA : IsHom (Gal M) A)
    (hA' : IsHom (Gal M) A') {σ σ' m m' : G} (hm : m ∈ Gal M) (hm' : m' ∈ Gal M)
    (hn : ∀ x ∈ Gal M'', σ⁻¹ * x * σ ∈ Gal M) (hn' : ∀ x ∈ Gal M'', σ'⁻¹ * x * σ' ∈ Gal M)
    (hs : Sep M'' (cjR σ A) (cjR σ' A')) : Sep (M'' ⊔ L') (cjR (σ * m) A) (cjR (σ' * m') A') := by
  intro N fN
  obtain ⟨h, hh, h1, h2⟩ := hs (L' ⊔ N) inferInstance
  have hh' : h ∈ Gal (M'' ⊔ L' ⊔ N) := by rwa [sup_assoc]
  have hM : h ∈ Gal M'' := (memSup.1 hh).1
  refine ⟨h, hh', ?_, ?_⟩
  · rw [tau_conjRep_mul hA hm (hn h hM)]; exact h1
  · rw [tau_conjRep_mul hA hm (hn h hM), tau_conjRep_mul hA' hm' (hn' h hM)]; exact h2

theorem polEUp {n : ℕ} {K K' : Fld} (hle : Gal K' ≤ Gal K) {e : ℤ} {ε : ℤˣ} {r : Rep n (Ol p)}
    (h : HasPairingOfSign K e ε r) : HasPairingOfSign K' e ε r := fun c hc => by
  obtain ⟨X, h1, h2, h3⟩ := h c hc
  exact ⟨X, h1, h2, fun g hg => h3 g (hle hg)⟩

theorem polSUp {n : ℕ} {K K' : Fld} (hle : Gal K' ≤ Gal K) {e : ℤ} {r : Rep n (Ol p)}
    (h : IsSymmetricallyPolarised K e r) : IsSymmetricallyPolarised K' e r := fun c hc => by
  obtain ⟨J, h1, h2, h3⟩ := h c hc
  exact ⟨J, h1, h2, fun g hg => h3 g (hle hg)⟩

theorem unrUp {n : ℕ} {K K' : Fld} (hle : Gal K' ≤ Gal K) {r : Rep n (Ol p)} (h : AutomorphyLifting.UnrAe K r) :
    AutomorphyLifting.UnrAe K' r := by
  obtain ⟨B, hB⟩ := h
  exact ⟨B, fun P hP ho g hg => hB P hP ho g (Subgroup.mem_inf.2 ⟨hg.1, hle hg.2⟩)⟩

theorem muUp {K K' : Fld} (hle : K ≤ K') (h : ContainsTwoPRootsOfUnity p K) : ContainsTwoPRootsOfUnity p K' := fun z hz => hle (h z hz)

theorem isProduct_of_subgroup_le {s D : ℕ} {H H' : Subgroup G} (hle : H' ≤ H) {θ : G → (Ol p)ˣ} {Y : Fin s → Rep 2 (Ol p)}
    {k : Fin s → ℕ} {e : Fin D ≃ ∀ t, Fin (k t + 1)} {Z : Rep D (Ol p)} (h : IsPrd H θ Y k e Z) :
    IsPrd H' θ Y k e Z := fun g hg => h g (hle hg)

end ProductBaseChange
end SemistableCompatibility
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace SemistableCompatibility
namespace LocalGroupBaseChange
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F ConjugateRestrictionWeights

variable {p : ℕ} [Fact p.Prime]

theorem localSubgroup_le_of_le {j : Qb →+* Ql p} {K K' : Fld} (h : K ≤ K') (P : Ideal Zb) :
    PadicHodge.localGaloisComap j K' P ≤ PadicHodge.localGaloisComap j K P :=
  Subgroup.comap_mono (inf_le_inf_left _ (Gal_anti h))

theorem isOpen_localSubgroup₂ {j : Qb →+* Ql p} {K : Fld} (fK : FiniteDimensional ℚ K) {P : Ideal Zb} (hj : PadicHodge.Ind j P) :
    IsOpen (PadicHodge.localGaloisComap j K P : Set (PadicHodge.Γ p)) := NonPolarizableAndCovers.GenericFibreOfIntegralRep.isOpen_localSubgroup₃ hj

theorem deRhamWeights_of_le (hL : PadicHodge.T.HodgeTateDeRhamProperties p) {n : ℕ} {K K' : Fld} (fK' : FiniteDimensional ℚ K') (hle : K ≤ K')
    {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)} (h : DrW K μ r) : DrW K' μ r := fun P hP hp => by
  obtain ⟨⟨-, hPm, hpP, hrep⟩, hj⟩ := h P hP hp
  refine ⟨⟨fK', hPm, hpP, hrep.mono (inf_le_inf_left _ (Gal_anti hle))⟩, fun j hj' => ?_⟩
  have R := type_and_pure_of_restrict_conj hL (isOpen_localSubgroup₂ fK' hj') (localSubgroup_le_of_le hle P) (ρ := PadicHodge.localPullbackRep j r) (ρ' := PadicHodge.localPullbackRep j r) 1
    (fun g _ => by simp)
  exact ⟨R.2.1 (hj j hj').1, R.2.2.1 (hj j hj').1 _ (hj j hj').2⟩

theorem pure_pullback_of_le (hL : PadicHodge.T.HodgeTateDeRhamProperties p) {K K' : Fld} (fK' : FiniteDimensional ℚ K') {ι : Ql p ≃+* ℂ} {w : ℤ}
    {Y : Rep 2 (Ol p)} {P : Ideal Zb} {j : Qb →+* Ql p} (hj : PadicHodge.Ind j P)
    (h : ∃ H ≤ PadicHodge.localGaloisComap j K P, IsOpen (H : Set (PadicHodge.Γ p)) ∧ IsWeilDelignePure ι w H (PadicHodge.localPullbackRep j Y)) :
    ∃ H ≤ PadicHodge.localGaloisComap j K' P, IsOpen (H : Set (PadicHodge.Γ p)) ∧ IsWeilDelignePure ι w H (PadicHodge.localPullbackRep j Y) := by
  obtain ⟨H, -, hH, hp⟩ := h
  have op : IsOpen ((H ⊓ PadicHodge.localGaloisComap j K' P : Subgroup (PadicHodge.Γ p)) : Set (PadicHodge.Γ p)) := by
    rw [Subgroup.coe_inf]; exact hH.inter (isOpen_localSubgroup₂ fK' hj)
  exact ⟨H ⊓ PadicHodge.localGaloisComap j K' P, inf_le_right, op,
    (type_and_pure_of_restrict_conj hL op inf_le_left (ρ := PadicHodge.localPullbackRep j Y) (ρ' := PadicHodge.localPullbackRep j Y) 1 (fun g _ => by simp)).2.2.2.2 ι w hp⟩

theorem local_properties_over_p_of_le (hL : PadicHodge.T.HodgeTateDeRhamProperties p) {n D : ℕ} {L L' M : Fld} (fL' : FiniteDimensional ℚ L') (hle : L ≤ L')
    {P : Ideal Zb} {j : Qb →+* Ql p} (hj : PadicHodge.Ind j P) {ι : Ql p ≃+* ℂ} {r : Rep n (Ol p)} {Z : Rep D (Ol p)}
    (hZ : IsHom (Gal M) Z) {σ σ' : Fin (2 * n) → G} (hm : ∀ i, (σ i)⁻¹ * σ' i ∈ Gal M)
    (hx : ∀ i, ∀ g ∈ loc L' P, (σ i)⁻¹ * g * σ i ∈ Gal M) (wZ : ℤ) (W : (Qb →+* Ql p) → Multiset ℤ)
    (hW : ∀ i, W (j.comp (σ' i : Qb →+* Qb)) = W (j.comp (σ i : Qb →+* Qb))) :
    (∃ (J : Matrix (Fin n) (Fin n) ℤ) (JX : Fin (2 * n) → Matrix (Fin D) (Fin D) ℤ),
      PadicHodge.SSt (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j r) ∧ PadicHodge.IsIntegralRepOn (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j r) ∧
      TyL J (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j r) ∧ (∀ d, 2 * D * rkJ J d = ∑ i, rkJ (JX i) d) ∧
      ∀ i, PadicHodge.SSt (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j (cjR (σ i) Z)) ∧
        PadicHodge.IsIntegralRepOn (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j (cjR (σ i) Z)) ∧ TyL (JX i) (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j (cjR (σ i) Z)) ∧
        IsWeilDelignePure ι wZ (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j (cjR (σ i) Z)) ∧
        PadicHodge.DeR (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j (cjR (σ i) Z)) ∧
        PadicHodge.HasHT (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j (cjR (σ i) Z)) 1 (W (j.comp (σ i : Qb →+* Qb)))) →
    (∃ (J : Matrix (Fin n) (Fin n) ℤ) (JX : Fin (2 * n) → Matrix (Fin D) (Fin D) ℤ),
      PadicHodge.SSt (PadicHodge.localGaloisComap j L' P) (PadicHodge.localPullbackRep j r) ∧ PadicHodge.IsIntegralRepOn (PadicHodge.localGaloisComap j L' P) (PadicHodge.localPullbackRep j r) ∧
      TyL J (PadicHodge.localGaloisComap j L' P) (PadicHodge.localPullbackRep j r) ∧ (∀ d, 2 * D * rkJ J d = ∑ i, rkJ (JX i) d) ∧
      ∀ i, PadicHodge.SSt (PadicHodge.localGaloisComap j L' P) (PadicHodge.localPullbackRep j (cjR (σ' i) Z)) ∧
        PadicHodge.IsIntegralRepOn (PadicHodge.localGaloisComap j L' P) (PadicHodge.localPullbackRep j (cjR (σ' i) Z)) ∧
        TyL (JX i) (PadicHodge.localGaloisComap j L' P) (PadicHodge.localPullbackRep j (cjR (σ' i) Z)) ∧
        IsWeilDelignePure ι wZ (PadicHodge.localGaloisComap j L' P) (PadicHodge.localPullbackRep j (cjR (σ' i) Z)) ∧
        PadicHodge.DeR (PadicHodge.localGaloisComap j L' P) (PadicHodge.localPullbackRep j (cjR (σ' i) Z)) ∧
        PadicHodge.HasHT (PadicHodge.localGaloisComap j L' P) (PadicHodge.localPullbackRep j (cjR (σ' i) Z)) 1 (W (j.comp (σ' i : Qb →+* Qb)))) := by
  rintro ⟨J, JX, h1, -, h3, h4, h5⟩
  have hH := localSubgroup_le_of_le (j := j) hle P
  have op := isOpen_localSubgroup₂ fL' hj
  have R0 := type_and_pure_of_restrict_conj hL op hH (ρ := PadicHodge.localPullbackRep j r) (ρ' := PadicHodge.localPullbackRep j r) 1 (fun g _ => by simp)
  refine ⟨J, JX, R0.1 h1, PadicHodge.integral_pullback₅ _ _, R0.2.2.2.1 J h3, h4, fun i => ?_⟩
  obtain ⟨a1, -, a3, a4, a5, a6⟩ := h5 i
  obtain ⟨m, hm', e⟩ : ∃ m, m ∈ Gal M ∧ σ' i = σ i * m := ⟨_, hm i, by group⟩
  have Ri := type_and_pure_of_restrict_conj hL op hH (ρ := PadicHodge.localPullbackRep j (cjR (σ i) Z)) (ρ' := PadicHodge.localPullbackRep j (cjR (σ' i) Z)) (gen Z m)⁻¹
    (fun γ hγ => by
      show gen (cjR (σ' i) Z) (PadicHodge.res j γ) = (gen Z m)⁻¹ * gen (cjR (σ i) Z) (PadicHodge.res j γ) * (gen Z m)⁻¹⁻¹
      rw [inv_inv, e]
      exact genericFibre_conjRep_mul hZ hm' (hx i _ (Subgroup.mem_comap.1 hγ)))
  refine ⟨Ri.1 a1, PadicHodge.integral_pullback₅ _ _, Ri.2.2.2.1 _ a3, Ri.2.2.2.2 ι _ a4, Ri.2.1 a5, ?_⟩
  rw [hW i]
  exact Ri.2.2.1 a5 _ a6

end LocalGroupBaseChange
end SemistableCompatibility
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility
namespace GoodBaseChangeData
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.F.BlockFamilyCore DeRhamReciprocity.F.InducedTensorStatements₂ NormalClosureGalois ConjugateRestrictionWeights ProductBaseChange LocalGroupBaseChange

variable {p n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K Y : Fld} {e : ℤ} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)} {b : Prop}

structure Good (d : St4 ι K Y e μ r b) (L' : Fld) (σM' : Fin (2 * n) → G) (σ₂' : Fin d.d₂ → G)
    (σ'' : Fin d.c → G) : Prop where
  tw : FieldTower₃ d.L L'
  fL : Fd L'
  le : d.L ≤ L'
  lift : ∀ g ∈ Gal d.L, ∃ h ∈ Gal L', eps p h = eps p g ∧ h⁻¹ * g ∈ Gal (d.M'' ⊔ d.M') ∧ r h = r g
  spl : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → PolarisedDeformation.Spl L' Q
  cM : ∀ i, σM' i ∈ Gal L' ∧ (d.σM i)⁻¹ * σM' i ∈ Gal (d.M'' ⊔ d.M')
  c₂ : ∀ y, σ₂' y ∈ Gal L' ∧ (d.σ₂ y)⁻¹ * σ₂' y ∈ Gal (d.M'' ⊔ d.M')
  c' : ∀ z, σ'' z ∈ Gal L' ∧ eps p (σ'' z) = eps p (d.σ' z) ∧ (d.σ' z)⁻¹ * σ'' z ∈ Gal (d.M'' ⊔ d.M')
  extL : Ext K L' Y
  extM : Ext K (d.M' ⊔ L') Y
  law : PadicHodge.T.HodgeTateDeRhamProperties p
  twW : FieldTower₃ L' (d.M' ⊔ L')
  big : ∀ t, HasBigAdjointImage (d.M'' ⊔ L') (d.Yb t)

variable {d : St4 ι K Y e μ r b} {L' : Fld} {σM' : Fin (2 * n) → G} {σ₂' : Fin d.d₂ → G} {σ'' : Fin d.c → G}

theorem finiteDimensional_rat_of_good (H : Good d L' σM' σ₂' σ'') : FiniteDimensional ℚ L' := H.fL.1.fd

theorem gal_compositum_le_gal_topField (d : St4 ι K Y e μ r b) : Gal (d.M'' ⊔ d.M') ≤ Gal d.M'' := Gal_anti le_sup_left
theorem gal_compositum_le_gal_characterField (d : St4 ι K Y e μ r b) : Gal (d.M'' ⊔ d.M') ≤ Gal d.M' := Gal_anti le_sup_right
theorem gM''M (d : St4 ι K Y e μ r b) : Gal d.M'' ≤ Gal d.M := Gal_anti d.le.2
theorem gal_middleField_le_gal_baseField (d : St4 ι K Y e μ r b) : Gal d.M ≤ Gal d.L := Gal_anti d.le.1
theorem gL'L (H : Good d L' σM' σ₂' σ'') : Gal L' ≤ Gal d.L := Gal_anti H.le

theorem towerData_base_le_characterField (d : St4 ι K Y e μ r b) : d.L ≤ d.M' := (DeRhamReciprocity.F.AlgebraicCharacterPurity.TwistedCharacterConjugation.le_and_cmField_of_tower d.secondTower d.fdL).1

theorem conj_mem_gal_of_mem_gal (d : St4 ι K Y e μ r b) {g x : G} (hg : g ∈ Gal d.L) (hx : x ∈ Gal d.M'') : g⁻¹ * x * g ∈ Gal d.M'' := by
  have := d.gal.2 g⁻¹ (inv_mem hg) x hx
  rwa [inv_inv] at this

theorem prodCong (H : Good d L' σM' σ₂' σ'') (x : Fin (2 * n) × Fin d.d₂) :
    (productCosetRepresentatives d.σM d.σ₂ x)⁻¹ * productCosetRepresentatives σM' σ₂' x ∈ Gal d.M'' := by
  obtain ⟨i, y⟩ := x
  have a := gal_compositum_le_gal_topField d (H.cM i).2
  have b := gal_compositum_le_gal_topField d (H.c₂ y).2
  have c := conj_mem_gal_of_mem_gal d (gal_middleField_le_gal_baseField d (d.secondCosetRepresentatives.1 y)) a
  simp only [productCosetRepresentatives]
  have e : (d.σM i * d.σ₂ y)⁻¹ * (σM' i * σ₂' y) =
      ((d.σ₂ y)⁻¹ * ((d.σM i)⁻¹ * σM' i) * d.σ₂ y) * ((d.σ₂ y)⁻¹ * σ₂' y) := by group
  rw [e]; exact mul_mem c b

theorem prodMem (H : Good d L' σM' σ₂' σ'') (x : Fin (2 * n) × Fin d.d₂) : productCosetRepresentatives σM' σ₂' x ∈ Gal L' :=
  mul_mem (H.cM x.1).1 (H.c₂ x.2).1

theorem prod_representative_mem_gal (d : St4 ι K Y e μ r b) (x : Fin (2 * n) × Fin d.d₂) : productCosetRepresentatives d.σM d.σ₂ x ∈ Gal d.L :=
  mul_mem (d.representativesTower.1 x.1) (gal_middleField_le_gal_baseField d (d.secondCosetRepresentatives.1 x.2))

theorem cosetRepresentatives_middle_sup (H : Good d L' σM' σ₂' σ'') : IsCosetRepresentativeSystem L' (d.M ⊔ L') σM' := by
  have := rpsUp d.representativesTower ((gal_compositum_le_gal_topField d).trans (gM''M d)) (gal_middleField_le_gal_baseField d) (fun i => (H.cM i).1) (fun i => (H.cM i).2)
  rwa [sup_eq_right.2 H.le] at this

theorem rps₂' (H : Good d L' σM' σ₂' σ'') : IsCosetRepresentativeSystem (d.M ⊔ L') (d.M'' ⊔ L') σ₂' :=
  rpsUp d.secondCosetRepresentatives (gal_compositum_le_gal_topField d) (gM''M d) (fun i => (H.c₂ i).1) (fun i => (H.c₂ i).2)

theorem reps'' (H : Good d L' σM' σ₂' σ'') : ∀ g ∈ Gal L', ∃! i, (σ'' i)⁻¹ * g ∈ Gal (d.M' ⊔ L') := by
  have R : IsCosetRepresentativeSystem d.L d.M' d.σ' := ⟨fun i => (d.mem' i).1, d.reps'⟩
  have := rpsUp R (gal_compositum_le_gal_characterField d) (Gal_anti (towerData_base_le_characterField d)) (fun i => (H.c' i).1) (fun i => (H.c' i).2.2)
  rw [sup_eq_right.2 H.le] at this
  exact this.2

theorem sep' (H : Good d L' σM' σ₂' σ'') (x x' : Fin (2 * n) × Fin d.d₂) (t t' : Fin d.s)
    (h : t ≠ t' ∨ (productCosetRepresentatives σM' σ₂' x)⁻¹ * productCosetRepresentatives σM' σ₂' x' ∉ Gal (d.M ⊔ L')) :
    Sep (d.M'' ⊔ L') (cjR (productCosetRepresentatives σM' σ₂' x) (d.Yb t)) (cjR (productCosetRepresentatives σM' σ₂' x') (d.Yb t')) := by
  have c1 := prodCong H x
  have c2 := prodCong H x'
  have e1 : productCosetRepresentatives σM' σ₂' x = productCosetRepresentatives d.σM d.σ₂ x * ((productCosetRepresentatives d.σM d.σ₂ x)⁻¹ * productCosetRepresentatives σM' σ₂' x) := by group
  have e2 : productCosetRepresentatives σM' σ₂' x' = productCosetRepresentatives d.σM d.σ₂ x' * ((productCosetRepresentatives d.σM d.σ₂ x')⁻¹ * productCosetRepresentatives σM' σ₂' x') := by group
  have hold : t ≠ t' ∨ (productCosetRepresentatives d.σM d.σ₂ x)⁻¹ * productCosetRepresentatives d.σM d.σ₂ x' ∉ Gal d.M := by
    rcases h with h | h
    · exact Or.inl h
    · refine Or.inr fun hm => h (memSup.2 ⟨?_, mul_mem (inv_mem (prodMem H x)) (prodMem H x')⟩)
      have e : (productCosetRepresentatives σM' σ₂' x)⁻¹ * productCosetRepresentatives σM' σ₂' x' = ((productCosetRepresentatives d.σM d.σ₂ x)⁻¹ * productCosetRepresentatives σM' σ₂' x)⁻¹ *
          ((productCosetRepresentatives d.σM d.σ₂ x)⁻¹ * productCosetRepresentatives d.σM d.σ₂ x') * ((productCosetRepresentatives d.σM d.σ₂ x')⁻¹ * productCosetRepresentatives σM' σ₂' x') := by group
      rw [e]
      exact mul_mem (mul_mem (inv_mem (gM''M d c1)) hm) (gM''M d c2)
  rw [e1, e2]
  have := finiteDimensional_rat_of_good H
  exact sepUp this (d.rep t).1 (d.rep t').1 (gM''M d c1) (gM''M d c2)
    (fun y hy => gM''M d (conj_mem_gal_of_mem_gal d (prod_representative_mem_gal d x) hy)) (fun y hy => gM''M d (conj_mem_gal_of_mem_gal d (prod_representative_mem_gal d x') hy))
    (d.sep x x' t t' hold)

theorem finiteDimensional_topField_sup (H : Good d L' σM' σ₂' σ'') : Fd (d.M'' ⊔ L') := (tower_sup₂ d.fdL d.fdM (d.le.1.trans d.le.2) H.tw).2
theorem fdMc (H : Good d L' σM' σ₂' σ'') : Fd (d.M' ⊔ L') := (tower_sup₂ d.fdL d.fd' (towerData_base_le_characterField d) H.tw).2

theorem hom'' (d : St4 ι K Y e μ r b) (t : Fin d.s) : IsHom (Gal d.M'') (d.Yb t) :=
  fun a ha c hc => (d.rep t).1 a (gM''M d ha) c (gM''M d hc)

theorem exists_jordanType_baseChange (H : Good d L' σM' σ₂' σ'') : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∃ β : Multiset ℕ,
    HasJordanType L' P r β ∧ d.c • β = ∑ x, symPowerProductJordanType (d.M'' ⊔ L') ((productCosetRepresentatives σM' σ₂' x)⁻¹ • P) d.Yb d.k d.D := by
  intro P hP hp
  obtain ⟨β, hβ, hc⟩ := d.jt P hP hp
  refine ⟨β, hasJordanType_of_le (finiteDimensional_rat_of_good H) H.le hβ, ?_⟩
  rw [hc]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e : (productCosetRepresentatives σM' σ₂' x)⁻¹ • P =
      ((productCosetRepresentatives d.σM d.σ₂ x)⁻¹ * productCosetRepresentatives σM' σ₂' x)⁻¹ • ((productCosetRepresentatives d.σM d.σ₂ x)⁻¹ • P) := by
    rw [smul_smul]; congr 1; group
  rw [e, monodromyType_sup_smul (finiteDimensional_rat_of_good H) (hom'' d) (prodCong H x)]

theorem symPowerProductWeights₂_inv (d : St4 ι K Y e μ r b) {aθ : (Qb →+* Ql p) → ℤ}
    (haθ : ∀ j, ∀ g ∈ Gal d.M'', aθ (j.comp (g : Qb →+* Qb)) = aθ j) {σ σ' : G} (h : σ⁻¹ * σ' ∈ Gal d.M'')
    (j : Qb →+* Ql p) : symPowerProductWeights₂ aθ d.a d.b' d.k (j.comp (σ' : Qb →+* Qb)) = symPowerProductWeights₂ aθ d.a d.b' d.k (j.comp (σ : Qb →+* Qb)) := by
  obtain ⟨m, hm, rfl⟩ : ∃ m, m ∈ Gal d.M'' ∧ σ' = σ * m := ⟨_, h, by group⟩
  rw [comp_mul]
  exact symPowerProductWeights₂_congr (haθ _ _ hm) (fun t => (d.wtY t _).2 _ (gM''M d hm))

theorem mem_decomposition_of_baseChange (H : Good d L' σM' σ₂' σ'') {P : Ideal Zb} {g : G} (hg : g ∈ loc L' P) : g ∈ loc d.L P :=
  Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1, gL'L H (Subgroup.mem_inf.1 hg).2⟩

theorem local_properties_over_p_baseChange (H : Good d L' σM' σ₂' σ'') : ∀ (P : Ideal Zb) (j : Qb →+* Ql p), P.IsMaximal → (p : Zb) ∈ P →
    PadicHodge.Ind j P →
    ∃ (J : Matrix (Fin n) (Fin n) ℤ) (JX : Fin (2 * n) → Matrix (Fin d.D) (Fin d.D) ℤ),
      PadicHodge.SSt (PadicHodge.localGaloisComap j L' P) (PadicHodge.localPullbackRep j r) ∧ PadicHodge.IsIntegralRepOn (PadicHodge.localGaloisComap j L' P) (PadicHodge.localPullbackRep j r) ∧
      TyL J (PadicHodge.localGaloisComap j L' P) (PadicHodge.localPullbackRep j r) ∧ (∀ d', 2 * d.D * rkJ J d' = ∑ i, rkJ (JX i) d') ∧
      ∀ i, PadicHodge.SSt (PadicHodge.localGaloisComap j L' P) (PadicHodge.localPullbackRep j (cjR (σM' i) d.Z₀)) ∧
        PadicHodge.IsIntegralRepOn (PadicHodge.localGaloisComap j L' P) (PadicHodge.localPullbackRep j (cjR (σM' i) d.Z₀)) ∧
        TyL (JX i) (PadicHodge.localGaloisComap j L' P) (PadicHodge.localPullbackRep j (cjR (σM' i) d.Z₀)) ∧
        IsWeilDelignePure ι (∑ t, (d.k t : ℤ) * d.w t) (PadicHodge.localGaloisComap j L' P) (PadicHodge.localPullbackRep j (cjR (σM' i) d.Z₀)) ∧
        PadicHodge.DeR (PadicHodge.localGaloisComap j L' P) (PadicHodge.localPullbackRep j (cjR (σM' i) d.Z₀)) ∧
        PadicHodge.HasHT (PadicHodge.localGaloisComap j L' P) (PadicHodge.localPullbackRep j (cjR (σM' i) d.Z₀)) 1
          (symPowerProductWeights₂ 0 d.a d.b' d.k (j.comp (σM' i : Qb →+* Qb))) := by
  intro P j hP hp hj
  refine local_properties_over_p_of_le H.law (finiteDimensional_rat_of_good H) H.le hj d.rep₀.1 (σ := d.σM) (σ' := σM')
    (fun i => gM''M d (gal_compositum_le_gal_topField d (H.cM i).2)) (fun i g hg => gM''M d (conj_mem_gal_of_mem_gal d (d.representativesTower.1 i)
      ((d.spl P hP hp).2 (mem_decomposition_of_baseChange H hg)).1)) _ (symPowerProductWeights₂ 0 d.a d.b' d.k)
    (fun i => symPowerProductWeights₂_inv d (fun _ _ _ => rfl) (gal_compositum_le_gal_topField d (H.cM i).2) j) (d.atp P j hP hp hj)

theorem spl' (H : Good d L' σM' σ₂' σ'') : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P →
    PolarisedDeformation.Spl L' P ∧ loc L' P ≤ Gal (d.M'' ⊔ L') ⊓ Gal (d.M' ⊔ L') := fun P hP hp =>
  ⟨H.spl P hP hp, fun g hg => by
    have h2 := (d.spl P hP hp).2 (mem_decomposition_of_baseChange H hg)
    have hL := (Subgroup.mem_inf.1 hg).2
    exact Subgroup.mem_inf.2 ⟨memSup.2 ⟨(Subgroup.mem_inf.1 h2).1, hL⟩, memSup.2 ⟨(Subgroup.mem_inf.1 h2).2, hL⟩⟩⟩

theorem pure' (H : Good d L' σM' σ₂' σ'') : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P →
    (∀ t, IsPureOfWeightAt ι (d.M'' ⊔ L') P (d.Yb t) (d.w t)) ∧
    ∀ t t', InertiaImageInfinite (d.M'' ⊔ L') P (d.Yb t) → InertiaImageInfinite (d.M'' ⊔ L') P (d.Yb t') → t = t' := by
  intro P hP hp
  have := d.fdM.1.fd
  have := (finiteDimensional_topField_sup H).1.fd
  exact ⟨fun t => DeRhamReciprocity.F.PurityUnderExtension.isPureOfWeightAt_restrict hP hp ((d.rep t).mono (gM''M d)) ((d.pure P hP hp).1 t),
    fun t t' h1 h2 => (d.pure P hP hp).2 t t' ((nzUp (finiteDimensional_rat_of_good H)).1 h1) ((nzUp (finiteDimensional_rat_of_good H)).1 h2)⟩

end GoodBaseChangeData
end SemistableCompatibility
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility
namespace BaseChangedTensorData
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.F.BlockFamilyCore DeRhamReciprocity.F.InducedTensorStatements₂ NormalClosureGalois ConjugateRestrictionWeights ProductBaseChange LocalGroupBaseChange GoodBaseChangeData

variable {p n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K Y : Fld} {e : ℤ} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)} {b : Prop}

def baseChangedTowerData (d : St4 ι K Y e μ r b) (L' : Fld) (σM' : Fin (2 * n) → G) (σ₂' : Fin d.d₂ → G) (σ'' : Fin d.c → G)
    [NumberField L'] [NumberField ↥(d.M'' ⊔ L')] [NumberField ↥(d.M' ⊔ L')]
    (πY' : Fin d.s → Cusp ↥(d.M'' ⊔ L') (Fin 2)) (H : Good d L' σM' σ₂' σ'')
    (haut : ∀ t, Aut (d.M'' ⊔ L') ι (d.w t) (fun j => {d.a t j, d.b' t j}) (d.Yb t) (πY' t)) :
    St4 ι K Y e μ r b where
  L := L'
  M := d.M ⊔ L'
  M'' := d.M'' ⊔ L'
  M' := d.M' ⊔ L'
  D := d.D
  d₂ := d.d₂
  c := d.c
  hd := d.hd
  hc := d.hc
  σM := σM'
  σ₂ := σ₂'
  σ' := σ''
  s := d.s
  Yb := d.Yb
  πY := πY'
  w := d.w
  a := d.a
  b' := d.b'
  ε := d.ε
  k := d.k
  eZ := d.eZ
  Z₀ := d.Z₀
  fdL := H.fL
  fdM := finiteDimensional_topField_sup H
  le := ⟨le_sup_right, sup_le_sup_right d.le.2 _⟩
  galM := galUp d.galM H.le
  galM' := galoisOver_realSubfield_sup d.galM' H.le H.fL
  gal := galUp d.gal H.le
  gal' := galoisOver_realSubfield_sup d.gal' H.le H.fL
  representativesTower := cosetRepresentatives_middle_sup H
  secondCosetRepresentatives := rps₂' H
  cyc := cycUp (fun g hg => let ⟨h, h1, h2, h3, _⟩ := H.lift g hg; ⟨h, h1, h2, h3⟩) (gal_compositum_le_gal_topField d) (gL'L H) d.cyc
  rep t := (d.rep t).mono (Gal_anti le_sup_left)
  aut := haut
  big := H.big
  sep := sep' H
  pos := d.pos
  wtY t j := ⟨(d.wtY t j).1, fun g hg => (d.wtY t j).2 g (Gal_anti le_sup_left hg)⟩
  weightAux t := DeRhamReciprocity.F.ChainGaloisWeightsUp.weightCondition_mono d.fdM (finiteDimensional_topField_sup H) le_sup_left (d.weightAux t)
  regZ := d.regZ
  odd := d.odd
  pol t := polEUp (Gal_anti le_sup_left) (d.pol t)
  sgn := d.sgn
  pure := pure' H
  drY t := deRhamWeights_of_le H.law (finiteDimensional_topField_sup H).1.fd le_sup_left (d.drY t)
  puY t P j hP hp hj := pure_pullback_of_le H.law (finiteDimensional_topField_sup H).1.fd hj (d.puY t P j hP hp hj)
  baseProduct := isProduct_of_subgroup_le (Gal_anti le_sup_left) d.baseProduct
  rep₀ := d.rep₀.mono (Gal_anti le_sup_left)
  atp := local_properties_over_p_baseChange H
  spl := spl' H
  emb P hP hp := by
    obtain ⟨S, h1, h2, h3⟩ := d.emb P hP hp
    exact ⟨S, h1, h2, fun j hj j' hj' g hg => h3 j hj j' hj' g (gL'L H hg)⟩
  fd' := fdMc H
  secondTower := H.twW
  galW := galoisOver_realSubfield_sup d.galW H.le H.fL
  mem' i := ⟨(H.c' i).1, (H.c' i).2.1.trans (d.mem' i).2⟩
  reps' := reps'' H
  extL := H.extL
  extM := H.extM
  irr' := irrUp H.lift (Gal_anti (towerData_base_le_characterField d)) (gal_compositum_le_gal_characterField d) d.irr'
  irr'' := irrUp H.lift (Gal_anti (d.le.1.trans d.le.2)) (gal_compositum_le_gal_topField d) d.irr''
  mu := muUp H.le d.mu
  repr := d.repr.mono (gL'L H)
  unr := unrUp (gL'L H) d.unr
  dr := deRhamWeights_of_le H.law (finiteDimensional_rat_of_good H) H.le d.dr
  weightsAdmissible := DeRhamReciprocity.F.ChainGaloisWeightsUp.weightCondition_mono d.fdL H.fL H.le d.weightsAdmissible
  polarisedCondition hb := polSUp (gL'L H) (d.polarisedCondition hb)
  jt := exists_jordanType_baseChange H

end BaseChangedTensorData
end SemistableCompatibility
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility
namespace BaseChangedWeightChoice
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.F.BlockFamilyCore DeRhamReciprocity.F.InducedTensorStatements₂ NormalClosureGalois ConjugateRestrictionWeights ProductBaseChange LocalGroupBaseChange GoodBaseChangeData BaseChangedTensorData

variable {p n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K Y : Fld} {e : ℤ} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)} {b : Prop}

theorem invEq {X : Fld} {f : (Qb →+* Ql p) → ℤ} (hf : ∀ j, ∀ g ∈ Gal X, f (j.comp (g : Qb →+* Qb)) = f j)
    {σ σ' : G} (h : σ⁻¹ * σ' ∈ Gal X) (j : Qb →+* Ql p) :
    f (j.comp (σ' : Qb →+* Qb)) = f (j.comp (σ : Qb →+* Qb)) := by
  obtain ⟨m, hm, rfl⟩ : ∃ m, m ∈ Gal X ∧ σ' = σ * m := ⟨_, h, by group⟩
  rw [comp_mul]
  exact hf _ _ hm

def mkWt (d : St4 ι K Y e μ r b) (dv : Ideal Zb → ℕ) (w : CharacterWeightData d dv) (L' : Fld) (σM' : Fin (2 * n) → G)
    (σ₂' : Fin d.d₂ → G) (σ'' : Fin d.c → G) [NumberField L'] [NumberField ↥(d.M'' ⊔ L')]
    [NumberField ↥(d.M' ⊔ L')] (πY' : Fin d.s → Cusp ↥(d.M'' ⊔ L') (Fin 2)) (H : Good d L' σM' σ₂' σ'')
    (haut : ∀ t, Aut (d.M'' ⊔ L') ι (d.w t) (fun j => {d.a t j, d.b' t j}) (d.Yb t) (πY' t)) :
    CharacterWeightData (baseChangedTowerData d L' σM' σ₂' σ'' πY' H haut) dv :=
  have hθ : ∀ (j : Qb →+* Ql p) x, w.aθ (j.comp (productCosetRepresentatives σM' σ₂' x : Qb →+* Qb)) = w.aθ (j.comp (productCosetRepresentatives d.σM d.σ₂ x : Qb →+* Qb)) :=
    fun j x => invEq w.inv (prodCong H x) j
  have ha' : ∀ (j : Qb →+* Ql p) z, w.a' (j.comp (σ'' z : Qb →+* Qb)) = w.a' (j.comp (d.σ' z : Qb →+* Qb)) :=
    fun j z => invEq w.inv' (gal_compositum_le_gal_characterField d (H.c' z).2.2) j
  have hP0 : ∀ (j : Qb →+* Ql p) i, symPowerProductWeights₂ 0 d.a d.b' d.k (j.comp (σM' i : Qb →+* Qb)) =
      symPowerProductWeights₂ 0 d.a d.b' d.k (j.comp (d.σM i : Qb →+* Qb)) := fun j i => symPowerProductWeights₂_inv d (fun _ _ _ => rfl) (gal_compositum_le_gal_topField d (H.cM i).2) j
  have hPθ : ∀ (j : Qb →+* Ql p) x, symPowerProductWeights₂ w.aθ d.a d.b' d.k (j.comp (productCosetRepresentatives σM' σ₂' x : Qb →+* Qb)) =
      symPowerProductWeights₂ w.aθ d.a d.b' d.k (j.comp (productCosetRepresentatives d.σM d.σ₂ x : Qb →+* Qb)) := fun j x => symPowerProductWeights₂_inv d w.inv (prodCong H x) j
  have hg : ∀ (P : Ideal Zb) (m G : ℕ) (j : Qb →+* Ql p), combinedWeightsAt μ σM' d.a d.b' d.k (w.u P) m G j = combinedWeightsAt μ d.σM d.a d.b' d.k (w.u P) m G j := by
    intro P m G j; simp only [combinedWeightsAt, hP0]
  { G := w.G
    wθ := w.wθ
    aθ := w.aθ
    a' := w.a'
    ν := w.ν
    u := w.u
    even := w.even
    inv := fun j g hg => w.inv j g (memSup.1 hg).1
    inv' := fun j g hg => w.inv' j g (memSup.1 hg).1
    weightsAdmissible := DeRhamReciprocity.F.ChainGaloisWeightsUp.weightCondition_mono d.fdM (finiteDimensional_topField_sup H) le_sup_left w.weightsAdmissible
    weight_admissible := DeRhamReciprocity.F.ChainGaloisWeightsUp.weightCondition_mono d.fd' (fdMc H) le_sup_left w.weight_admissible
    hw := w.hw
    ch := fun g hg s hs s' hs' h1 h2 => w.ch g (gL'L H hg) s (gL'L H hs) s' (gL'L H hs') (memSup.1 h1).1
      (fun t ht => h2 t (memSup.2 ⟨ht, mul_mem (inv_mem (mul_mem (pow_mem hg t) hs)) hs'⟩))
    nu := fun j => (w.nu j).trans (Multiset.map_congr rfl fun z _ => (ha' j z).symm)
    wt := fun j => ⟨(w.wt j).1.trans (Finset.sum_congr rfl fun x _ => (hPθ j x).symm), (w.wt j).2⟩
    grd := fun P hP hp => by
      obtain ⟨δ₁, δ₂, hinv, hdv, hmain, j₁, j₂, hj₁, hj₂, c1, c2⟩ := w.grd P hP hp
      refine ⟨δ₁, δ₂, fun j g hg' => hinv j g (gL'L H hg'), hdv, fun j hj => ⟨fun i => ?_, ?_⟩, j₁, j₂, hj₁, hj₂,
        fun x hx y hy => c1 x ((congrArg (x ∈ ·) (hg P _ _ j₁)).mp hx) y ((congrArg (y ∈ ·) (hg P _ _ j₁)).mp hy),
        fun x hx y hy => c2 x ((congrArg (x ∈ ·) (hg P _ _ j₂)).mp hx) y ((congrArg (y ∈ ·) (hg P _ _ j₂)).mp hy)⟩
      · exact (Multiset.map_congr rfl fun y _ => hθ j (i, y)).trans ((hmain j hj).1 i)
      · have eν : multisetSumset (∑ i, (symPowerProductWeights₂ 0 d.a d.b' d.k (j.comp (d.σM i : Qb →+* Qb))).map (· + w.u P i))
            (grid (2 * d.D * n) w.G (δ₁ j) (δ₂ j)) =
            multisetSumset (∑ i, (symPowerProductWeights₂ 0 d.a d.b' d.k (j.comp (σM' i : Qb →+* Qb))).map (· + w.u P i))
            (grid (2 * d.D * n) w.G (δ₁ j) (δ₂ j)) := by simp only [hP0]
        exact (hmain j hj).2.trans eν
    clθ := fun P hP hp i => by
      obtain ⟨S, j₁, j₂, h1, h2, h3, h4, c1, c2⟩ := w.clθ P hP hp i
      exact ⟨S, j₁, j₂, h1, h2, h3, h4,
        fun x hx y hy => lt_of_eq_of_lt (hθ j₁ (i, x)) (lt_of_lt_of_eq (c1 x hx y hy) (hθ j₁ (i, y)).symm),
        fun x hx y hy => lt_of_eq_of_lt (hθ j₂ (i, y)) (lt_of_lt_of_eq (c2 x hx y hy) (hθ j₂ (i, x)).symm)⟩
    clη := fun P hP hp => by
      obtain ⟨S, j₁, j₂, h1, h2, h3, h4, c1, c2⟩ := w.clη P hP hp
      exact ⟨S, j₁, j₂, h1, h2, h3, h4,
        fun x hx y hy => lt_of_eq_of_lt (ha' j₁ x) (lt_of_lt_of_eq (c1 x hx y hy) (ha' j₁ y).symm),
        fun x hx y hy => lt_of_eq_of_lt (ha' j₂ y) (lt_of_lt_of_eq (c2 x hx y hy) (ha' j₂ x).symm)⟩ }

end BaseChangedWeightChoice
end SemistableCompatibility
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.F.BlockFamilyCore DeRhamReciprocity.F.InducedTensorStatements₂

theorem decompositionTowerExists_of_local_laws (hFl : PolarisedDeformation.K.Fl) (hFr : FrattiniAvoidFieldKeepsJointImage) (hJ0 : JointDensityDichotomy) (hJ1 : JointDensityByDimension) (hIB : T.IrrBigB)
    (hLaw : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.HodgeTateDeRhamProperties p) : T.DecompositionTowerExists := by
  intro _ hBc p n _ ι K Y e μ r b d dv w N _ avY fN
  have := avY.fin
  have fM'' := d.fdM.1.fd
  have fM' := d.fd'.1.fd
  have := d.nM''
  have hLE : d.L ≤ Y ⊔ d.M'' ⊔ d.M' := (d.le.1.trans d.le.2).trans (le_sup_right.trans le_sup_left)
  obtain ⟨L', tw, fL', hLL', dj, lift, hloc⟩ := DisjointTowerBaseChange.towerX hFl hFr p n (E := Y ⊔ d.M'' ⊔ d.M')
    (Nf := d.M'' ⊔ d.M') d.fdL d.repr inferInstance hLE inferInstance fN
  have lift' : ∀ g ∈ Gal d.L, ∃ h ∈ Gal L', eps p h = eps p g ∧ h⁻¹ * g ∈ Gal (d.M'' ⊔ d.M') :=
    fun g hg => let ⟨h, a, b, c, _⟩ := lift g hg; ⟨h, a, b, c⟩
  obtain ⟨σM', hσM⟩ := NormalClosureGalois.pick lift' d.σM d.representativesTower.1
  obtain ⟨σ₂', hσ₂⟩ := NormalClosureGalois.pick lift' d.σ₂ (fun y => GoodBaseChangeData.gal_middleField_le_gal_baseField d (d.secondCosetRepresentatives.1 y))
  obtain ⟨σ'', hσ'⟩ := NormalClosureGalois.pick lift' d.σ' (fun z => (d.mem' z).1)
  obtain ⟨tM'', finiteDimensional_topField_sup⟩ := NormalClosureGalois.tower_sup₂ d.fdL d.fdM (d.le.1.trans d.le.2) tw
  obtain ⟨tM', fdMc⟩ := NormalClosureGalois.tower_sup₂ d.fdL d.fd' (GoodBaseChangeData.towerData_base_le_characterField d) tw
  have := fL'.1.fd
  have := finiteDimensional_topField_sup.1.fd
  have := fdMc.1.fd
  have nL : NumberField L' := {}
  have nM₂ : NumberField ↥(d.M'' ⊔ L') := {}
  have nM₃ : NumberField ↥(d.M' ⊔ L') := {}
  have rep'' : ∀ t, IsRep (Gal d.M'') (d.Yb t) := fun t => (d.rep t).mono (GoodBaseChangeData.gM''M d)
  have big : ∀ t, HasBigAdjointImage (d.M'' ⊔ L') (d.Yb t) := fun t =>
    ((hJ1 hJ0 p 2 2 d.M'' (d.Yb t) (d.Yb t) fM'' (rep'' t) (rep'' t) (d.big t)).2.2.2 (d.M'' ⊔ L')
      le_sup_left inferInstance).2
  choose πY' hπ using fun t => hBc p 2 ι d.M'' (d.M'' ⊔ L') (d.w t) (fun j => {d.a t j, d.b' t j}) (d.Yb t)
    (d.πY t) two_pos d.fdM finiteDimensional_topField_sup le_sup_left (d.aut t) (hIB p _ _ (big t))
  have H : GoodBaseChangeData.Good d L' σM' σ₂' σ'' :=
    { tw := tw
      fL := fL'
      le := hLL'
      lift := lift
      spl := fun Q hQ hp => (hloc Q hQ hp).1
      cM := fun i => ⟨(hσM i).1, (hσM i).2.2⟩
      c₂ := fun y => ⟨(hσ₂ y).1, (hσ₂ y).2.2⟩
      c' := hσ'
      extL := NormalClosureGalois.extUp d.extL tw fL' dj (le_sup_left.trans le_sup_left)
      extM := NormalClosureGalois.extSup d.extM tM' fdMc dj (le_sup_left.trans le_sup_left) le_sup_right (GoodBaseChangeData.towerData_base_le_characterField d)
      law := hLaw p
      twW := by
        have := hFl.2.2.2.1 d.L d.M' L' d.fdL d.secondTower tw
        rwa [sup_comm] at this
      big := big }
  refine ⟨BaseChangedTensorData.baseChangedTowerData d L' σM' σ₂' σ'' πY' H (fun t => (hπ t).1),
    BaseChangedWeightChoice.mkWt d dv w L' σM' σ₂' σ'' πY' H (fun t => (hπ t).1), rfl, rfl, rfl, hLL', le_sup_left, le_sup_left,
    rfl, tw, tM'', tM', fun t => ⟨rfl, rfl, rfl, rfl, rfl⟩, HEq.rfl,
    fun i => GoodBaseChangeData.gM''M d (GoodBaseChangeData.gal_compositum_le_gal_topField d (hσM i).2.2), fun y => GoodBaseChangeData.gal_compositum_le_gal_topField d (hσ₂ y).2.2, ?_,
    rfl, rfl, rfl, rfl, rfl, fun P hP hp => (hloc P hP hp).2⟩
  intro z z' hz
  obtain rfl : z' = z := Fin.ext hz
  exact GoodBaseChangeData.gal_compositum_le_gal_characterField d (hσ' z').2.2

end SemistableCompatibility
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility
namespace IrreducibleDeRham
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.F.InducedFromCosetRepresentatives

theorem irreducible_tensor_of_nodup_weights (hI : RegularReciprocity.IrrFil) (hB : BrG) (p n c : ℕ) [Fact p.Prime] (L M' : Fld) (σ' : Fin c → G)
    (θ' : G → (Ol p)ˣ) (a' : (Qb →+* Ql p) → ℤ) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) (W : Rep c (Ol p)) (hn : 0 < n)
    (hL : Fd L) (hM' : Fd M') (hgal : GalOver L M') (hσ : ∀ i, σ' i ∈ CyclotomicTowerGalois p L)
    (hu : ∀ g ∈ Gal L, ∃! i, (σ' i)⁻¹ * g ∈ Gal M') (hr : IsRep (Gal L) r) (hur : AutomorphyLifting.UnrAe L r)
    (hdr : DrW L μ r) (hreg : DworkFamily.IsRegularHodgeTate n μ) (hirr : IsIrreducibleOnCyclotomicTower M' r) (hθ : IsRep (Gal M') (c1 θ'))
    (hθu : AutomorphyLifting.UnrAe M' (c1 θ')) (hθp : IsPotCrystallineWithWeights M' (fun j => {a' j}) (c1 θ')) (hind : TensorProductLifting.IsInd L M' σ' θ' W)
    (hW : IsRep (Gal L) W)
    (hnd : ∀ j, (multisetSumset (μ j) (Finset.univ.val.map fun i => a' (j.comp (σ' i : Qb →+* Qb)))).Nodup) :
    IsIrreducibleOnCyclotomicTower L (tn r W) := by
  have hc : 0 < c := pos_of_existsUnique_coset hu
  have fL : FiniteDimensional ℚ L := hL.1.fd
  have fM : FiniteDimensional ℚ M' := hM'.1.fd
  have hm : ∀ i, σ' i ∈ Gal L := fun i => (hσ i).1
  have hrM : IsRep (Gal M') r := AutomorphyLiftingStatement.IsRep.mono hr (Gal_anti hgal.1)
  have hT : IsRep (Gal L) (tn r W) := PolarisedDeformation.mt1.isRep_tensor₂ hr hW
  obtain ⟨hIsRepresentativesOverEll, hIsLargeUnramifiedPrime, -, -, -, -, -, -, -, hTens⟩ := (hB p n L fL).1 r
  obtain ⟨-, -, -, -, hIrrM, -, -, -, -, -⟩ := (hB p n M' fM).1 r
  obtain ⟨-, -, -, -, -, -, -, -, hStableUnderIsoAndLimits, -⟩ := (hB p 1 M' fM).1 (c1 θ')
  obtain ⟨hRepW, -⟩ := (hB p c L fL).1 W
  obtain ⟨-, -, -, -, hIrrT, -⟩ := (hB p (n * c) L fL).1 (tn r W)
  have stab := ((((hB p n L fL).2.2.2.1 M').1).1 hgal).2
  have geoL : RegularReciprocity.Geo .dR L μ (gen r) :=
    ⟨hIsRepresentativesOverEll.1 hr, hIsLargeUnramifiedPrime.1 hur, fun P hP hp => ⟨trivial, fun j hj => (hdr P hP hp).2 j hj⟩, fun j => (hreg j).2⟩
  have geoM : RegularReciprocity.Geo .dR M' (fun j => {a' j}) (gen (c1 θ')) := by
    have h := (hStableUnderIsoAndLimits (fun j => {a' j})).1 ⟨hθ, hθu, hθp, fun j => by simp⟩
    exact ⟨h.rep, h.unr, fun P hP hp => ⟨trivial, (h.loc P hP hp).2⟩, h.card⟩
  let j0 : Qb →+* Ql p := (IsAlgClosed.lift : Qb →ₐ[ℚ] Ql p).toRingHom
  have hsum : ∑ i, (fun j => ({a' j} : Multiset ℤ)) (j0.comp (σ' i : Qb →+* Qb)) =
      Finset.univ.val.map fun i => a' (j0.comp (σ' i : Qb →+* Qb)) := by
    rw [Finset.sum_eq_multiset_sum]
    have h := Multiset.sum_map_singleton (Finset.univ.val.map fun i => a' (j0.comp (σ' i : Qb →+* Qb)))
    rw [Multiset.map_map] at h
    exact h
  have hres := hI p n c L M' σ' (gen r) (gen (c1 θ')) (gen W) (gen (tn r W)) μ (fun j => {a' j}) fM hgal.1 stab
    (fun i => (hσ i).2) hn geoL ((hIrrM hn hrM).1 hirr) geoM (hRepW.1 hW) (isInd_of hm hu hind) (hTens c W)
    ⟨j0, by rw [hsum]; exact hnd j0⟩
  exact (hIrrT (Nat.mul_pos hn hc) hT).2 hres

end IrreducibleDeRham
end SemistableCompatibility

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace SemistableCompatibility
namespace InducedBlockDiagonal
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F

theorem cosetRep_inv_mul_mul_mem_iff {I : Type} {L M : Fld} {σ : I → G} (hR : IsCosetRepresentativeSystem L M σ) (hg : GalOver L M) {h : G} (hh : h ∈ Gal M)
    (x x' : I) : (σ x)⁻¹ * h * σ x' ∈ Gal M ↔ x = x' := by
  have hc : (σ x)⁻¹ * h * σ x ∈ Gal M := by
    have := hg.2 (σ x)⁻¹ (inv_mem (hR.1 x)) h hh
    simpa [inv_inv] using this
  constructor
  · intro hx
    have h2 : (σ x)⁻¹ * σ x' ∈ Gal M := by
      have := mul_mem (inv_mem hc) hx
      simpa [mul_assoc] using this
    obtain ⟨i, -, hu⟩ := hR.2 (σ x') (hR.1 x')
    exact (hu x h2).trans (hu x' (by simp [one_mem])).symm
  · rintro rfl; exact hc

theorem ind_block {A I : Type} [CommRing A] [Fintype I] {N d : ℕ} {L M : Fld} {σ : I → G}
    {e : Fin N ≃ I × Fin d} {Z : Rep d A} {B : Rep N A} (hR : IsCosetRepresentativeSystem L M σ) (hg : GalOver L M)
    (hB : IsInducedInBasis L M σ e Z B) {h : G} (hh : h ∈ Gal M) (s t : Fin N) :
    (B h).val s t = if (e s).1 = (e t).1 then (Z ((σ (e s).1)⁻¹ * h * σ (e s).1)).val (e s).2 (e t).2 else 0 := by
  have hL : h ∈ Gal L := Gal_anti hg.1 hh
  rw [hB h hL s t]
  by_cases hx : (e s).1 = (e t).1
  · rw [if_pos ((cosetRep_inv_mul_mul_mem_iff hR hg hh _ _).2 hx), if_pos hx, hx]
  · rw [if_neg (fun h' => hx ((cosetRep_inv_mul_mul_mem_iff hR hg hh _ _).1 h')), if_neg hx]

theorem ind_diag {A : Type} [CommRing A] {c : ℕ} {L M : Fld} {σ : Fin c → G} {θ : G → Aˣ} {W : Rep c A}
    (hR : IsCosetRepresentativeSystem L M σ) (hg : GalOver L M) (hW : TensorProductLifting.IsInd L M σ θ W) {h : G} (hh : h ∈ Gal M) :
    (W h).val = Matrix.diagonal fun z => (θ ((σ z)⁻¹ * h * σ z) : A) := by
  have hL : h ∈ Gal L := Gal_anti hg.1 hh
  ext s t
  rw [hW h hL s t, Matrix.diagonal_apply]
  by_cases hx : s = t
  · subst hx; rw [if_pos ((cosetRep_inv_mul_mul_mem_iff hR hg hh _ _).2 rfl), if_pos rfl]
  · rw [if_neg (fun h' => hx ((cosetRep_inv_mul_mul_mem_iff hR hg hh _ _).1 h')), if_neg hx]

theorem val_eq_smul_of_isPrd {p s D : ℕ} [Fact p.Prime] {H H₀ : Subgroup G} {θ : G → (Ol p)ˣ} {Y : Fin s → Rep 2 (Ol p)}
    {k : Fin s → ℕ} {e : Fin D ≃ ∀ t, Fin (k t + 1)} {Z Z₀ : Rep D (Ol p)} (hZ : IsPrd H θ Y k e Z)
    (hZ₀ : IsPrd H₀ (fun _ => 1) Y k e Z₀) (le : H ≤ H₀) {h : G} (hh : h ∈ H) :
    (Z h).val = (θ h : Ol p) • (Z₀ h).val := by
  ext u v
  rw [hZ h hh u v, Matrix.smul_apply, hZ₀ h (le hh) u v]
  simp

section bdiag
variable {R : Type} [CommRing R] {I : Type} {N D : ℕ}

def bdiag (e : Fin N ≃ I × Fin D) (f : I → Matrix (Fin D) (Fin D) R) : Matrix (Fin N) (Fin N) R :=
  fun s t => if (e s).1 = (e t).1 then f (e s).1 (e s).2 (e t).2 else 0

theorem bd_eq (e : Fin N ≃ I × Fin D) (f : I → Matrix (Fin D) (Fin D) R) :
    bdiag e f = (Matrix.blockDiagonal f).submatrix (e.trans (Equiv.prodComm _ _)) (e.trans (Equiv.prodComm _ _)) := by
  ext s t
  simp only [bdiag, Matrix.submatrix_apply, Equiv.trans_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
    Matrix.blockDiagonal_apply]

theorem bd_mul [Fintype I] (e : Fin N ≃ I × Fin D) (f g : I → Matrix (Fin D) (Fin D) R) :
    bdiag e f * bdiag e g = bdiag e (fun x => f x * g x) := by
  rw [bd_eq, bd_eq, bd_eq, Matrix.submatrix_mul_equiv, Matrix.blockDiagonal_mul]

theorem bd_one [Fintype I] (e : Fin N ≃ I × Fin D) : bdiag e (fun _ => (1 : Matrix (Fin D) (Fin D) R)) = 1 := by
  rw [bd_eq, show (fun _ : I => (1 : Matrix (Fin D) (Fin D) R)) = 1 from rfl, Matrix.blockDiagonal_one,
    Matrix.submatrix_one_equiv]

theorem bd_map {R' : Type} [CommRing R'] (φ : R →+* R') (e : Fin N ≃ I × Fin D)
    (f : I → Matrix (Fin D) (Fin D) R) : (bdiag e f).map φ = bdiag e (fun x => (f x).map φ) := by
  ext s t
  simp only [bdiag, Matrix.map_apply]
  split_ifs <;> simp

def blockDiagUnit [Fintype I] (e : Fin N ≃ I × Fin D) (f : I → GL (Fin D) R) : GL (Fin N) R :=
  ⟨bdiag e fun x => (f x).val, bdiag e fun x => (f x)⁻¹.val, by rw [bd_mul]; simp only [Units.mul_inv]; exact bd_one e,
    by rw [bd_mul]; simp only [Units.inv_mul]; exact bd_one e⟩

end bdiag

end InducedBlockDiagonal
end SemistableCompatibility

end
end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace SemistableCompatibility
namespace RepresentativeMatching
open DeRhamReciprocity DeRhamReciprocity.F

theorem cosetRep_unique {I : Type} {L M : Fld} {σ : I → G} (hR : IsCosetRepresentativeSystem L M σ) {g : G} (hg : g ∈ Gal L) {x x' : I}
    (hx : (σ x)⁻¹ * g ∈ Gal M) (hx' : (σ x')⁻¹ * g ∈ Gal M) : x = x' := by
  obtain ⟨i, -, hu⟩ := hR.2 g hg
  exact (hu x hx).trans (hu x' hx').symm

theorem match1 {I : Type} [Fintype I] {L M : Fld} {σ₀ σ : I → G} (hR : IsCosetRepresentativeSystem L M σ₀)
    (hc : ∀ x, (σ₀ x)⁻¹ * σ x ∈ Gal M) (hle : Gal M ≤ Gal L) {τ : G} (hτ : τ ∈ Gal L) :
    ∃ φ : I ≃ I, ∀ x, (σ₀ (φ x))⁻¹ * (τ * σ x) ∈ Gal M := by
  have hσ : ∀ x, σ x ∈ Gal L := fun x => by
    have := mul_mem (hR.1 x) (hle (hc x))
    rwa [← mul_assoc, mul_inv_cancel, one_mul] at this
  have ex : ∀ x, ∃ y, (σ₀ y)⁻¹ * (τ * σ x) ∈ Gal M := fun x => by
    obtain ⟨y, hy, -⟩ := hR.2 (τ * σ x) (mul_mem hτ (hσ x))
    exact ⟨y, hy⟩
  choose f hf using ex
  have inj : Function.Injective f := by
    intro x x' hxx
    have h1 := hf x
    have h2 := hf x'
    rw [hxx] at h1
    have h3 : (τ * σ x)⁻¹ * (τ * σ x') ∈ Gal M := by
      have := mul_mem (inv_mem h1) h2
      simpa [mul_assoc] using this
    have h4 : (σ x)⁻¹ * σ x' ∈ Gal M := by simpa [mul_assoc] using h3
    have h5 : (σ₀ x)⁻¹ * σ₀ x' ∈ Gal M := by
      have := mul_mem (mul_mem (hc x) h4) (inv_mem (hc x'))
      simpa [mul_assoc] using this
    exact cosetRep_unique hR (hR.1 x') h5 (by simp [one_mem])
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 inj), hf⟩

theorem match2 {a b : ℕ} {L M M'' : Fld} {σM₀ σM : Fin a → G} {σ₂₀ σ₂ : Fin b → G} (hR1 : IsCosetRepresentativeSystem L M σM₀)
    (hR2 : IsCosetRepresentativeSystem M M'' σ₂₀) (hLM : L ≤ M) (hMM : M ≤ M'') (hc1 : ∀ i, (σM₀ i)⁻¹ * σM i ∈ Gal M)
    (hc2 : ∀ y, (σ₂₀ y)⁻¹ * σ₂ y ∈ Gal M'') {τ : G} (hτ : τ ∈ Gal L) :
    ∃ κ : Fin a × Fin b ≃ Fin a × Fin b, ∀ x, (productCosetRepresentatives σM₀ σ₂₀ (κ x))⁻¹ * (τ * productCosetRepresentatives σM σ₂ x) ∈ Gal M'' := by
  have gML : Gal M ≤ Gal L := Gal_anti hLM
  have gMM : Gal M'' ≤ Gal M := Gal_anti hMM
  have hσM : ∀ i, σM i ∈ Gal L := fun i => by
    have := mul_mem (hR1.1 i) (gML (hc1 i))
    rwa [← mul_assoc, mul_inv_cancel, one_mul] at this
  have hσ₂ : ∀ y, σ₂ y ∈ Gal M := fun y => by
    have := mul_mem (hR2.1 y) (gMM (hc2 y))
    rwa [← mul_assoc, mul_inv_cancel, one_mul] at this
  have hmem : ∀ x : Fin a × Fin b, τ * productCosetRepresentatives σM σ₂ x ∈ Gal L := fun x =>
    mul_mem hτ (mul_mem (hσM x.1) (gML (hσ₂ x.2)))
  have eOne : ∀ x, ∃ i, (σM₀ i)⁻¹ * (τ * productCosetRepresentatives σM σ₂ x) ∈ Gal M := fun x => by
    obtain ⟨i, hi, -⟩ := hR1.2 _ (hmem x); exact ⟨i, hi⟩
  choose π hπ using eOne
  have e2 : ∀ x, ∃ y, (σ₂₀ y)⁻¹ * ((σM₀ (π x))⁻¹ * (τ * productCosetRepresentatives σM σ₂ x)) ∈ Gal M'' := fun x => by
    obtain ⟨y, hy, -⟩ := hR2.2 _ (hπ x); exact ⟨y, hy⟩
  choose ψ hψ using e2
  let κ : Fin a × Fin b → Fin a × Fin b := fun x => (π x, ψ x)
  have key : ∀ x, (productCosetRepresentatives σM₀ σ₂₀ (κ x))⁻¹ * (τ * productCosetRepresentatives σM σ₂ x) ∈ Gal M'' := fun x => by
    have := hψ x
    simpa [productCosetRepresentatives, κ, mul_assoc] using this
  have inj : Function.Injective κ := by
    rintro ⟨i, y⟩ ⟨i', y'⟩ hxx
    simp only [κ, Prod.mk.injEq] at hxx
    obtain ⟨hp, hq⟩ := hxx
    have h1 := hπ (i, y)
    have h2 := hπ (i', y')
    rw [hp] at h1
    have h3 : (σM i * σ₂ y)⁻¹ * (σM i' * σ₂ y') ∈ Gal M := by
      have := mul_mem (inv_mem h1) h2
      simpa [productCosetRepresentatives, mul_assoc] using this
    have h4 : (σM i)⁻¹ * σM i' ∈ Gal M := by
      have := mul_mem (mul_mem (hσ₂ y) h3) (inv_mem (hσ₂ y'))
      simpa [mul_assoc] using this
    have h5 : (σM₀ i)⁻¹ * σM₀ i' ∈ Gal M := by
      have := mul_mem (mul_mem (hc1 i) h4) (inv_mem (hc1 i'))
      simpa [mul_assoc] using this
    have hii : i = i' := cosetRep_unique hR1 (hR1.1 i') h5 (by simp [one_mem])
    subst hii
    have g1 := hψ (i, y)
    have g2 := hψ (i, y')
    rw [hp, hq] at g1
    have g3 : (σ₂ y)⁻¹ * σ₂ y' ∈ Gal M'' := by
      have := mul_mem (inv_mem g1) g2
      simpa [productCosetRepresentatives, mul_assoc] using this
    have g4 : (σ₂₀ y)⁻¹ * σ₂₀ y' ∈ Gal M'' := by
      have := mul_mem (mul_mem (hc2 y) g3) (inv_mem (hc2 y'))
      simpa [mul_assoc] using this
    have hyy : y = y' := cosetRep_unique hR2 (hR2.1 y') g4 (by simp [one_mem])
    rw [hyy]
  exact ⟨Equiv.ofBijective κ (Finite.injective_iff_bijective.1 inj), key⟩

end RepresentativeMatching
end SemistableCompatibility

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge

noncomputable section
namespace SemistableCompatibility
namespace PullbackCompositeEmbedding
variable {p : ℕ} [Fact p.Prime]

theorem res_comp (γ g : Γ p) (j : Qb →+* Ql p) :
    res ((γ : Qp p →+* Qp p).comp j) g = res j (γ⁻¹ * g * γ) := by
  have h := NonPolarizableAndCovers.GenericFibreOfIntegralRep.res_conj γ (γ⁻¹ * g * γ) j
  rw [show γ * (γ⁻¹ * g * γ) * γ⁻¹ = g by group] at h
  exact h

theorem pull_comp {N : ℕ} (γ : Γ p) (j : Qb →+* Ql p) (X : Rep N (Ol p)) :
    localPullbackRep ((γ : Qp p →+* Qp p).comp j) X = inL γ (localPullbackRep j X) := by
  funext g
  simp only [localPullbackRep, inL, res_comp]

theorem mem_localSubgroup_comp_iff_conj {K : Fld} {P : Ideal Zb} (γ g : Γ p) (j : Qb →+* Ql p) :
    g ∈ localGaloisComap ((γ : Qp p →+* Qp p).comp j) K P ↔ γ⁻¹ * g * γ ∈ localGaloisComap j K P := by
  simp only [localGaloisComap, Subgroup.mem_comap, res_comp]

theorem ind_comp (γ : Γ p) {j : Qb →+* Ql p} {P : Ideal Zb} (hj : Ind j P) :
    Ind ((γ : Qp p →+* Qp p).comp j) P := NonPolarizableAndCovers.GenericFibreOfIntegralRep.ind_conj γ hj

theorem ht_all (hL : T.HodgeTateDeRhamProperties p) {K : Fld} [FiniteDimensional ℚ K] {P : Ideal Zb} {N : ℕ} {ρ : Rep N (Ol p)}
    {M : LocalLiftingRing.HodgeTateWeightFamily p} (hd : ∀ j, Ind j P → DeR (localGaloisComap j K P) (localPullbackRep j ρ) ∧ HasHT (localGaloisComap j K P) (localPullbackRep j ρ) 1 (M j))
    {j : Qb →+* Ql p} (hj : Ind j P) (γ : Γ p) :
    HasHT (localGaloisComap j K P) (localPullbackRep j ρ) γ (M ((γ : Qp p →+* Qp p).comp j)) := by
  have hj' := ind_comp γ hj
  have o : IsOpen (localGaloisComap ((γ : Qp p →+* Qp p).comp j) K P : Set (Γ p)) := NonPolarizableAndCovers.GenericFibreOfIntegralRep.isOpen_localSubgroup₃ hj'
  have hres := hL.res N (localGaloisComap j K P) (localGaloisComap ((γ : Qp p →+* Qp p).comp j) K P) (localPullbackRep j ρ)
    (localPullbackRep ((γ : Qp p →+* Qp p).comp j) ρ) 1 γ o (fun g hg => (mem_localSubgroup_comp_iff_conj γ g j).1 hg)
    (fun g _ => by rw [pull_comp]; simp [inL])
  have hHT := (hres.2.2.2.1 (hL.hodgeTateOfDeRham _ _ _ (hd j hj).1)).2 1 (M ((γ : Qp p →+* Qp p).comp j))
  rw [one_mul] at hHT
  exact hHT.2 (hd _ hj').2

def IsLocallyConnectedSemistablePure (ι : Ql p ≃+* ℂ) {N : ℕ} (j : Qb →+* Ql p) (B R : Rep N (Ol p)) : Prop :=
  ∃ (J : Matrix (Fin N) (Fin N) ℤ) (H : Subgroup (Γ p)) (w : ℤ), SSt H (localPullbackRep j B) ∧ TyL J H (localPullbackRep j B) ∧
    IsWeilDelignePure ι w H (localPullbackRep j B) ∧ OrbitConnected J (localPullbackRep j B) (localPullbackRep j R)

theorem goal_comp (hL : T.HodgeTateDeRhamProperties p) (hR3 : T.RelationConjugationSumLaws p) (hPu : T.PurityLaws p) {ι : Ql p ≃+* ℂ} {N : ℕ} {j : Qb →+* Ql p}
    {B R : Rep N (Ol p)} (γ : Γ p) (h : IsLocallyConnectedSemistablePure ι j B R) : IsLocallyConnectedSemistablePure ι ((γ : Qp p →+* Qp p).comp j) B R := by
  obtain ⟨J, H, w, hs, ht, hp, hr⟩ := h
  let H' : Subgroup (Γ p) := H.comap (MulAut.conj γ⁻¹).toMonoidHom
  have hmem : ∀ g, g ∈ H' ↔ γ⁻¹ * g * γ ∈ H := fun g => by
    simp [H', MulAut.conj_apply]
  have o : IsOpen (H' : Set (Γ p)) := by
    have : (H' : Set (Γ p)) = (fun g => γ⁻¹ * g * γ) ⁻¹' (H : Set (Γ p)) := by
      ext g; exact hmem g
    rw [this]
    exact hs.1.1.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  have hc : ∀ g ∈ H', γ⁻¹ * g * γ ∈ H := fun g hg => (hmem g).1 hg
  have he : ∀ g ∈ H', localPullbackRep ((γ : Qp p →+* Qp p).comp j) B g = 1 * localPullbackRep j B (γ⁻¹ * g * γ) * 1⁻¹ :=
    fun g _ => by rw [pull_comp]; simp [inL]
  have hres := hL.res N H H' (localPullbackRep j B) _ 1 γ o hc he
  refine ⟨J, H', w, hres.2.1 hs, ?_, (hPu.res ι w N H H' (localPullbackRep j B) _ 1 γ o hc he).1 hp, ?_⟩
  · rw [pull_comp]; exact hR3.typeSubgroupTransport N J H H' (localPullbackRep j B) γ o hc ht
  · rw [pull_comp, pull_comp]; exact hR3.inn N J _ _ γ hr

end PullbackCompositeEmbedding
end SemistableCompatibility

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge
open PolarisedDeformation (multisetSumset)

noncomputable section
namespace SemistableCompatibility
namespace LocalCharacterClusters
variable {p : ℕ} [Fact p.Prime]

def LocalRelationConclusion (p : ℕ) [Fact p.Prime] (n D a c : ℕ) (I : Type) [Fintype I] (H : Subgroup (Γ p)) (r : LRep p n)
    (X : I → LRep p D) (J : Matrix (Fin n) (Fin n) ℤ) (μ : Γ p → Multiset ℤ) (ν : I → Γ p → Multiset ℤ)
    (u : I → ℤ) (G₀ : ℕ) : Prop :=
  ∀ G ≥ G₀, Even G → ∀ (I₂ I₃ : Type) [Fintype I₂] [Fintype I₃] (H' : Subgroup (Γ p))
    (θ : I → I₂ → Γ p → (Qp p)ˣ) (aθ : I → I₂ → Γ p → ℤ) (η : I₃ → Γ p → (Qp p)ˣ) (aη : I₃ → Γ p → ℤ)
    (δ₁ δ₂ : Γ p → ℤ) (δc₁ δc₂ : Γ p → (Qp p)ˣ) (e : Fin (n * c) ≃ (I × I₂) × Fin D) (e₃ : Fin c ≃ I₃)
    (B : LRep p (n * c)) (R : LRep p (n * c)),
    H' ≤ H → IsOpen (H' : Set (Γ p)) → (∀ i, CrystallineCharacterClusters H' (θ i) (aθ i)) → CrystallineCharacterClusters H' η aη →
    (∀ γ, ∀ s ∈ H', δ₁ (γ * s) = δ₁ γ ∧ δ₂ (γ * s) = δ₂ γ) →
    (Crys H' (ch1 δc₁) ∧ IsIntegralRepOn H' (ch1 δc₁) ∧ ∀ γ, HasHT H' (ch1 δc₁) γ {δ₁ γ}) →
    (Crys H' (ch1 δc₂) ∧ IsIntegralRepOn H' (ch1 δc₂) ∧ ∀ γ, HasHT H' (ch1 δc₂) γ {δ₂ γ}) →
    (∀ i γ, Finset.univ.val.map (fun y => aθ i y γ) =
      (multisetSumset (μ γ) (grid (a * n) G (δ₁ γ) (δ₂ γ))).map (· + u i)) →
    (∀ γ, Finset.univ.val.map (fun z => aη z γ) =
      multisetSumset (∑ i, (ν i γ).map (· + u i)) (grid (a * n) G (δ₁ γ) (δ₂ γ))) →
    (∀ γ, (multisetSumset (μ γ) (Finset.univ.val.map fun z => aη z γ)).Nodup) →
    (∃ γ₁ γ₂, (∀ x ∈ multisetSumset (multisetSumset (μ γ₁) (∑ i, (ν i γ₁).map (· + u i))) (grid (a * n) G 0 0),
        ∀ y ∈ multisetSumset (multisetSumset (μ γ₁) (∑ i, (ν i γ₁).map (· + u i))) (grid (a * n) G 0 0), x + δ₁ γ₁ < y + δ₂ γ₁) ∧
      ∀ x ∈ multisetSumset (multisetSumset (μ γ₂) (∑ i, (ν i γ₂).map (· + u i))) (grid (a * n) G 0 0),
        ∀ y ∈ multisetSumset (multisetSumset (μ γ₂) (∑ i, (ν i γ₂).map (· + u i))) (grid (a * n) G 0 0), y + δ₂ γ₂ < x + δ₁ γ₂) →
    (∀ g ∈ H', ∀ s t, (B g).val s t = if (e s).1 = (e t).1 then
      (θ (e s).1.1 (e s).1.2 g : Qp p) * (X (e s).1.1 g).val (e s).2 (e t).2 else 0) →
    IsTensorOn H' r (dgL fun z => η (e₃ z)) R → OrbitConnected (reindexedKronecker₂ J 1) B R

theorem exists_localRelationConclusion (h : T.LocRel2 p) {n D a c : ℕ} {I : Type} [Fintype I] {H : Subgroup (Γ p)} {r : LRep p n}
    {X : I → LRep p D} {J : Matrix (Fin n) (Fin n) ℤ} {JX : I → Matrix (Fin D) (Fin D) ℤ} {μ : Γ p → Multiset ℤ}
    {ν : I → Γ p → Multiset ℤ} (u : I → ℤ) (h1 : SSt H r) (h2 : IsIntegralRepOn H r) (h3 : TyL J H r)
    (h4 : ∀ γ, HasHT H r γ (μ γ))
    (h5 : ∀ i, SSt H (X i) ∧ IsIntegralRepOn H (X i) ∧ TyL (JX i) H (X i) ∧ ∀ γ, HasHT H (X i) γ (ν i γ)) (h6 : 0 < a * n)
    (h7 : ∀ k, a * rkJ J k = ∑ i, rkJ (JX i) k) : ∃ G₀, LocalRelationConclusion p n D a c I H r X J μ ν u G₀ :=
  h n D a c I H r X J JX μ ν u h1 h2 h3 h4 h5 h6 h7

theorem localChar_crystalline_conj (hL : T.HodgeTateDeRhamProperties p) {L' M : Fld} [FiniteDimensional ℚ L'] {P : Ideal Zb} (hP : P.IsMaximal)
    (hp : (p : Zb) ∈ P) {s : G} (hs : s ∈ Gal L') (hgo : GalOver L' M) (hspl : loc L' P ≤ Gal M)
    {θ : G → (Ol p)ˣ} {a : (Qb →+* Ql p) → ℤ}
    (hcris : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → PadicHodge.D.cris 1 p M Q (PolarisedDeformation.c1 θ))
    (hdr : DeRhamReciprocity.IsPotCrystallineWithWeights M (fun j => {a j}) (PolarisedDeformation.c1 θ)) {j : Qb →+* Ql p} (hj : Ind j P) :
    Crys (localGaloisComap j L' P) (localPullbackRep j (DeRhamReciprocity.F.cjR s (PolarisedDeformation.c1 θ))) ∧
      ∀ γ, HasHT (localGaloisComap j L' P) (localPullbackRep j (DeRhamReciprocity.F.cjR s (PolarisedDeformation.c1 θ))) γ {a (((γ : Qp p →+* Qp p).comp j).comp (s : Qb →+* Qb))} := by
  have hQ : (s⁻¹ • P).IsMaximal := SemistableCompatibility.RestrictionConjugate.max_inv s hP
  have hq : (p : Zb) ∈ s⁻¹ • P := SemistableCompatibility.RestrictionConjugate.nat_mem_inv s p hp
  have hPQ : s • s⁻¹ • P = P := smul_inv_smul _ _
  have hAt : LocalLiftingRing.At p L' (s • s⁻¹ • P) := by rw [hPQ]; exact ⟨inferInstance, hP, hp⟩
  have hle : ∀ g ∈ loc L' (s • s⁻¹ • P), s⁻¹ * g * s ∈ loc M (s⁻¹ • P) := by
    intro g hg
    rw [hPQ] at hg
    refine Subgroup.mem_inf.2 ⟨DeRhamReciprocity.N.InducedRepProperties.InducedDeRham.dec_conj s g _ (by rw [hPQ]; exact (Subgroup.mem_inf.1 hg).1), ?_⟩
    have := hgo.2 s⁻¹ (inv_mem hs) g (hspl hg)
    simpa using this
  have mv := PadicHodge.move hL hAt hle (PolarisedDeformation.c1 θ)
  have hc := mv.1 (hcris _ hQ hq)
  have hd := mv.2 (fun j => {a j}) (hdr _ hQ hq).2
  rw [hPQ] at hc hd
  refine ⟨hc.2 j hj, fun γ => ?_⟩
  exact PullbackCompositeEmbedding.ht_all hL (fun j hj => hd.2 j hj) hj γ

def lchar (j : Qb →+* Ql p) (s : G) (θ : G → (Ol p)ˣ) : Γ p → (Qp p)ˣ :=
  fun γ => Units.map (algebraMap (Ol p) (Ql p)).toMonoidHom (θ (s⁻¹ * res j γ * s))

theorem ch1_lchar (j : Qb →+* Ql p) (s : G) (θ : G → (Ol p)ˣ) :
    ch1 (lchar j s θ) = localPullbackRep j (DeRhamReciprocity.F.cjR s (PolarisedDeformation.c1 θ)) := by
  funext γ
  apply Units.ext
  ext a b
  simp [ch1, dgL, localPullbackRep, gen, DeRhamReciprocity.F.cjR, PolarisedDeformation.c1, TensorProductLifting.dg, lchar, Matrix.diagonal_apply]
  split_ifs <;> simp

theorem restr (hL : T.HodgeTateDeRhamProperties p) {H H' : Subgroup (Γ p)} (le : H' ≤ H) (o : IsOpen (H' : Set (Γ p))) {n : ℕ}
    {ρ : LRep p n} : (Crys H ρ → Crys H' ρ) ∧ (SSt H ρ → SSt H' ρ) ∧ (DeR H ρ → DeR H' ρ) ∧
      (DeR H ρ → ∀ γ M, HasHT H ρ γ M → HasHT H' ρ γ M) ∧ (IsIntegralRepOn H ρ → IsIntegralRepOn H' ρ) := by
  have h := hL.res n H H' ρ ρ 1 1 o (fun g hg => by simpa using le hg) (fun g _ => by simp)
  refine ⟨h.1, h.2.1, h.2.2.1, fun hd γ M hM => ?_, fun hi g hg => hi g (le hg)⟩
  have := (h.2.2.2.1 (hL.hodgeTateOfDeRham _ _ _ hd)).2 γ M
  rw [mul_one] at this
  exact this.1 hM

theorem charClusters_of_separated (hL : T.HodgeTateDeRhamProperties p) {I : Type} [Fintype I] {H H' : Subgroup (Γ p)} (le : H' ≤ H)
    (o : IsOpen (H' : Set (Γ p))) (θ : I → Γ p → (Qp p)ˣ) (a : I → Γ p → ℤ)
    (hc : ∀ y, Crys H (ch1 (θ y)) ∧ IsIntegralRepOn H (ch1 (θ y)) ∧ ∀ γ, HasHT H (ch1 (θ y)) γ {a y γ})
    (cl : ∃ (S : Finset I) (γ₁ γ₂ : Γ p), S.Nonempty ∧ Sᶜ.Nonempty ∧ (∀ x ∈ S, ∀ y ∉ S, a x γ₁ < a y γ₁) ∧
      ∀ x ∈ S, ∀ y ∉ S, a y γ₂ < a x γ₂) : CrystallineCharacterClusters H' θ a := by
  refine ⟨fun y => ?_, cl⟩
  obtain ⟨c, i, h⟩ := hc y
  have R := restr hL le o (ρ := ch1 (θ y))
  have hd := hL.cris_dR _ _ _ c
  exact ⟨R.1 c, R.2.2.2.2 i, fun γ => R.2.2.2.1 hd γ _ (h γ)⟩

end LocalCharacterClusters
end SemistableCompatibility

end
end
