import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.Defs
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CompactSupports.ClosureProperties
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.KernelTower
section

open ChangeOfWeight Filter

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace TowerChangeOfVariable
section alg
variable {S : Type} [CommRing S] (z : Ideal S) [hz : z.IsPrime]

theorem mul_notMem_of_notMem {b c : S} (hb : b ∉ z) (hc : c ∉ z) : b * c ∉ z := fun h => (hz.mem_or_mem h).elim hb hc

theorem zeroAt_equiv {N N' : Type} [AddCommGroup N] [Module S N] [AddCommGroup N'] [Module S N'] (e : N ≃ₗ[S] N')
    (h : ZeroAt z N') : ZeroAt z N := fun x => by
  obtain ⟨b, hb, hx⟩ := h (e x)
  exact ⟨b, hb, e.injective (by rw [map_smul, hx, map_zero])⟩

theorem zeroAt_mid {N N' N'' : Type} [AddCommGroup N] [Module S N] [AddCommGroup N'] [Module S N'] [AddCommGroup N'']
    [Module S N''] (f : N →ₗ[S] N') (g : N' →ₗ[S] N'') (hfg : LinearMap.range f = LinearMap.ker g)
    (h : ZeroAt z N) (h'' : ZeroAt z N'') : ZeroAt z N' := fun x => by
  obtain ⟨b, hb, hx⟩ := h'' (g x)
  have : b • x ∈ LinearMap.range f := by rw [hfg, LinearMap.mem_ker, map_smul, hx]
  obtain ⟨y, hy⟩ := this
  obtain ⟨c, hc, hy'⟩ := h y
  exact ⟨c * b, mul_notMem_of_notMem z hc hb, by rw [mul_smul, ← hy, ← map_smul, hy', map_zero]⟩

theorem mem_of_kill {N : Type} [AddCommGroup N] [Module S N] (h : ¬ ZeroAt z N) (b : S) (hb : ∀ x : N, b • x = 0) : b ∈ z := by
  by_contra hn
  exact h fun x => ⟨b, hn, hb x⟩

theorem wang_mul (N N' N'' : ℕ → Type) [∀ q, AddCommGroup (N q)] [∀ q, Module S (N q)] [∀ q, AddCommGroup (N' q)]
    [∀ q, Module S (N' q)] [∀ q, AddCommGroup (N'' q)] [∀ q, Module S (N'' q)] (x ε : S) (W' : Wang N N' x)
    (W'' : Wang N N'' (ε * x)) (q : ℕ) (h : ZeroAt z (N'' q)) : ZeroAt z (N' q) := fun y => by
  obtain ⟨a', d', i', H'⟩ := W'.ex
  obtain ⟨a'', d'', i'', H''⟩ := W''.ex
  have h1 : x • a' q y = 0 := ((H' q).1 _).1 ⟨y, rfl⟩
  obtain ⟨y'', hy⟩ := ((H'' q).1 (a' q y)).2 (by rw [mul_smul, h1, smul_zero])
  obtain ⟨b, hb, hy'⟩ := h y''
  have h2 : a' q (b • y) = 0 := by rw [map_smul, ← hy, ← map_smul, hy', map_zero]
  cases q with
  | zero => exact ⟨b, hb, i' (by rw [h2, map_zero])⟩
  | succ j =>
    have : b • y ∈ LinearMap.range (d' j) := by rw [(H' j).2.2]; exact h2
    obtain ⟨t, ht⟩ := this
    obtain ⟨c, hc, hd⟩ := h (d'' j t)
    obtain ⟨w, hw⟩ := ((H'' j).2.1 (c • t)).1 (by rw [map_smul, hd])
    have h3 : d' j (c • t) = 0 := ((H' j).2.1 _).2 ⟨ε • w, by rw [hw, smul_smul, mul_comm]⟩
    exact ⟨c * b, mul_notMem_of_notMem z hc hb, by rw [mul_smul, ← ht, ← map_smul, h3]⟩
end alg

section tw
variable {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ}
def KillsTerms (T : ComplexTower₂ R) (b : ∀ n, R n) : Prop := ∀ n i j (x : (T.X n i).X j), b n • x = 0

theorem KillsTerms.cone {T : ComplexTower₂ R} {b : ∀ n, R n} (h : KillsTerms T b) (θ : ∀ n, R n) : KillsTerms (T.cone θ) b := fun n i j x => by
  obtain ⟨x, y⟩ := x
  refine Prod.ext (h n i j x) ?_
  cases j with
  | zero => rfl
  | succ k => exact h n i k y

theorem KillsTerms.killsCohomology_of_killsTerms {T : ComplexTower₂ R} {b : ∀ n, R n} (h : KillsTerms T b) (j : ℕ) : T.KillsCohomology₂ U j b := fun i =>
  Eventually.of_forall fun n x => by
    induction x using Submodule.Quotient.induction_on with
    | H v =>
      have : b n • v = 0 := Subtype.ext (h n i j v.1)
      exact (Submodule.Quotient.mk_smul _ (b n) v).symm.trans (by rw [this]; rfl)

theorem kil_mul_add_mul {T : ComplexTower₂ R} {j : ℕ} {b b' : ∀ n, R n} (h : T.KillsCohomology₂ U j b) (h' : T.KillsCohomology₂ U j b') (c c' : ∀ n, R n) :
    T.KillsCohomology₂ U j (c * b + c' * b') := fun i => by
  filter_upwards [h i, h' i] with n h1 h2 x
  rw [Pi.add_apply, Pi.mul_apply, Pi.mul_apply, add_smul, mul_smul, mul_smul, h1, h2, smul_zero, smul_zero, add_zero]

theorem zeroAt_top (hL : T.TwLaw) {T : ComplexTower₂ R} {D j : ℕ} (h : T.Top U D) (hj : D < j) (z : Ideal (∀ n, R n)) [hz : z.IsPrime] :
    ZeroAt z (T.L U j) := fun x =>
  ⟨1, fun h1 => hz.ne_top ((Ideal.eq_top_iff_one _).2 h1), (hL R U).2.2.2.1 T j 1 (fun i => by
    filter_upwards [h i j hj] with n hn y
    exact Subsingleton.elim _ _) x⟩

theorem var (hL : T.TwLaw) (hD : T.TwDep) (hN : T.NakayamaUniform) (hV : T.PowerSeriesConeNonvanishing) (hC : T.ConesCommute) (A : Type) [CommRing A]
    [IsNoetherianRing A] (α : A →+* ∀ n, R n) (R₀ R₀' : ∀ n, Subring (R n)) (T T₁ T₂ : ComplexTower₂ R)
    (X Y Y' u u' c c' C C' ε θ₁ θ₂ : ∀ n, R n) (p e q : ℕ) (z : Ideal (∀ n, R n)) [hz : z.IsPrime]
    (e₁ : θ₁ = X - u * (1 + Y)) (e₂ : θ₂ = X * C - u * c * (1 + Y'))
    (P₂ : Nonempty (ComplexTower₂.Pow U R₀ T T₂ Y)) (P₁ : Nonempty (ComplexTower₂.Pow U R₀' T T₁ Y')) (bT : T.Bdd U) (b₁ : T₁.Bdd U) (b₂ : T₂.Bdd U)
    (hp : (p : ∀ n, R n) ∉ z) (hY : Y ∈ z) (hY' : Y' ∈ z) (hu : u * u' = (p : ∀ n, R n) ^ e) (hc : c * c' = 1)
    (s₀ : ∀ b : ∀ n, R n, ∃ b₀ b₁ : ∀ n, R n, (∀ n, b₀ n ∈ R₀ n) ∧ b = b₀ + Y * b₁)
    (s₀' : ∀ b : ∀ n, R n, ∃ b₀ b₁ : ∀ n, R n, (∀ n, b₀ n ∈ R₀' n) ∧ b = b₀ + Y' * b₁)
    (m₀ : ∀ n, X n ∈ R₀ n ∧ Y' n ∈ R₀ n ∧ u n ∈ R₀ n ∧ C n ∈ R₀ n ∧ C' n ∈ R₀ n ∧ c n ∈ R₀ n)
    (m₀' : ∀ n, X n ∈ R₀' n ∧ Y n ∈ R₀' n ∧ u n ∈ R₀' n ∧ C n ∈ R₀' n ∧ c' n ∈ R₀' n)
    (hCc : C - c ∈ z) (hCC : ∀ n i j (x : (T.X n i).X j), (C * C') n • x = x)
    (f₁ : ∀ j, IsFiniteUpToPower α p ((T₁.cone θ₁).L U j)) (f₂ : ∀ j, IsFiniteUpToPower α p ((T₂.cone θ₂).L U j))
    (h : ¬ ZeroAt z ((T₁.cone θ₁).L U q)) : ¬ ZeroAt z ((T₂.cone (ε * θ₂)).L U q) := by
  have hLc := (hL R U).2.2.2.2.1
  have kT : KillsTerms T (C * C' - 1) := fun n i j x => by
    rw [Pi.sub_apply, sub_smul, hCC, Pi.one_apply, one_smul, sub_self]
  have t₁ : ∀ n, θ₁ n ∈ R₀' n := fun n => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := m₀' n
    rw [e₁]; exact sub_mem h1 (mul_mem h3 (add_mem (one_mem _) h2))
  have t₂ : ∀ n, θ₂ n ∈ R₀ n := fun n => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m₀ n
    rw [e₂]; exact sub_mem (mul_mem h1 h4) (mul_mem (mul_mem h3 h6) (add_mem (one_mem _) h2))
  have A1 := (hV hL hD hN R U A α R₀' (T.cone θ₁) (T₁.cone θ₁) Y' (C * (1 + Y) * c' - 1) (-(u * c)) (-(u' * c')) θ₂ p e q z
    ((hC R U).2 R₀' T T₁ Y' θ₁ t₁ P₁) ((hLc T θ₁).1 bT) ((hLc T₁ θ₁).1 b₁)
    (fun n => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := m₀' n
      exact sub_mem (mul_mem (mul_mem h4 (add_mem (one_mem _) h2)) h5) (one_mem _)) hp hY'
    (by
      have : C * (1 + Y) * c' - 1 = c' * (C - c) + (C * c') * Y := by linear_combination hc
      rw [this]; exact add_mem (z.mul_mem_left _ hCc) (z.mul_mem_left _ hY))
    (by linear_combination (u * u') * hc + hu) s₀'
    (fun j => by
      have k := (hLc T θ₁).2.2.2.2.1 j
      have : θ₂ - -(u * c) * (Y' - (C * (1 + Y) * c' - 1)) = C * θ₁ + 0 * θ₁ := by
        rw [e₁, e₂]; linear_combination (-(u * C * (1 + Y))) * hc
      rw [this]; exact kil_mul_add_mul k k _ _) f₁).2
  have n1 : ¬ ZeroAt z (((T.cone θ₁).cone θ₂).L U (q + 1)) := fun h' => h (A1.1 h')
  obtain ⟨sw⟩ := (hC R U).1 T θ₁ θ₂ (q + 1)
  have n2 : ¬ ZeroAt z (((T.cone θ₂).cone θ₁).L U (q + 1)) := fun h' => n1 (zeroAt_equiv z sw h')
  have hz1 : C * C' - 1 ∈ z :=
    mem_of_kill z n2 _ ((hL R U).2.2.2.1 _ _ _ (((kT.cone θ₂).cone θ₁).killsCohomology_of_killsTerms (q + 1)))
  have A2 := (hV hL hD hN R U A α R₀ (T.cone θ₂) (T₂.cone θ₂) Y (c * (1 + Y') * C' - 1) (-u) (-u') θ₁ p e q z
    ((hC R U).2 R₀ T T₂ Y θ₂ t₂ P₂) ((hLc T θ₂).1 bT) ((hLc T₂ θ₂).1 b₂)
    (fun n => by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m₀ n
      exact sub_mem (mul_mem (mul_mem h6 (add_mem (one_mem _) h2)) h5) (one_mem _)) hp hY
    (by
      have : c * (1 + Y') * C' - 1 = (C * C' - 1) + (-C') * (C - c) + (c * C') * Y' := by ring
      rw [this]; exact add_mem (add_mem hz1 (z.mul_mem_left _ hCc)) (z.mul_mem_left _ hY'))
    (by linear_combination hu) s₀
    (fun j => by
      have k := (hLc T θ₂).2.2.2.2.1 j
      have : θ₁ - -u * (Y - (c * (1 + Y') * C' - 1)) = C' * θ₂ + (-X) * (C * C' - 1) := by
        rw [e₁, e₂]; ring
      rw [this]; exact kil_mul_add_mul k ((kT.cone θ₂).killsCohomology_of_killsTerms j) _ _) f₂).2
  intro h'
  exact n2 (A2.2 (wang_mul z _ _ _ θ₂ ε ((hLc T₂ θ₂).2.2.2.2.2.2.2 b₂) ((hLc T₂ (ε * θ₂)).2.2.2.2.2.2.2 b₂) q h'))
end tw
end TowerChangeOfVariable
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory
noncomputable section
namespace Classicality
namespace TowerSubgroupRestriction
variable {A Γ 𝒢 σ : Type} [CommRing A] [Group Γ] [Group 𝒢] {U : Ultrafilter ℕ} {R : ℕ → Type}
  [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ)
set_option maxHeartbeats 2000000 in
theorem sub_tw (H : Subgroup Γ) (M : ProfiniteCoefficientModule A P.Δ) : (𝒳.tw P M).sub H = (𝒳.sub H).tw (P.sub H) M := by
  rfl
end TowerSubgroupRestriction
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace NilpotentModuloElement
open TowerChangeOfVariable
theorem isTopologicallyNilpotentOn_mono {A Δ : Type} [CommRing A] [Monoid Δ] {I J : Ideal A} (h : I ≤ J) {M : ProfiniteCoefficientModule A Δ} (hM : IsTopologicallyNilpotentOn J M) : IsTopologicallyNilpotentOn I M :=
  fun i => (hM i).imp fun k hk => (Submodule.smul_mono_left (Ideal.pow_right_mono h k)).trans hk

theorem isTopologicallyNilpotentOn_filteredQuotientSMul {A Δ : Type} [CommRing A] [Monoid Δ] {I : Ideal A} {M : ProfiniteCoefficientModule A Δ} (hM : IsTopologicallyNilpotentOn I M) (x : A) :
    IsTopologicallyNilpotentOn I (filteredQuotientSMul M x) := fun i => (hM i).imp fun k hk => by
  refine Submodule.smul_le.2 fun r hr y _ => ?_
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact ⟨r • y, hk (Submodule.smul_mem_smul hr Submodule.mem_top), rfl⟩

section
variable {A Γ 𝒢 σ Y₀ : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y₀] {U : Ultrafilter ℕ} {R : ℕ → Type}
  [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ)

theorem zero_mod (hO : T.TwOf) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y₀) (D : ℕ) (hB : 𝒳.HasBoundedCohomology P 𝒜 ℬ D) (M : ProfiniteCoefficientModule A P.Δ) (x : A)
    (θ : ∀ n, MvPolynomial σ (R n)) (hN : IsTopologicallyNilpotentOn 𝒳.I M) (hR : IsContinuouslyRegular M x) (z : Ideal (∀ n, MvPolynomial σ (R n))) [z.IsPrime]
    (h : ∀ q, ZeroAt z (((𝒳.cy P 𝒜 ℬ M).cone θ).L U q)) (q : ℕ) : ZeroAt z (((𝒳.cy P 𝒜 ℬ (filteredQuotientSMul M x)).cone θ).L U q) := by
  obtain ⟨δ, hδ⟩ := (hO A Γ 𝒢 σ Y₀ U R 𝒳 P 𝒜 ℬ D hB).2.2 M x θ hN hR (fun i => Submodule.le_comap_map _ _)
  exact zeroAt_mid z _ (δ q) (hδ q).2.1 (h q) (h (q + 1))
end
end NilpotentModuloElement

open TowerChangeOfVariable NilpotentModuloElement TowerSubgroupRestriction in
theorem twoConeDegreeWindow_holds : T.TwoConeDegreeWindow := by
  intro hO hLes hL hD hF hNak hFM hI hIv hN hV hC A Γ 𝒢 σ Y₀ _ _ _ _ _ _ _ _ U R _ 𝒳 P r d D k h e p ν M a ϖ s Y Y' v w l l'
    R₀ R₀' z hz hν hB hB' hk hpe he hm hIm hNM hFil hRY hRs hp hht hs hY hY' P₂ P₁ s₀ s₀' mem hne
  have hϖ : ϖ ∈ IsLocalRing.maximalIdeal A := hm _ (by simp)
  have hYm : Y ∈ IsLocalRing.maximalIdeal A := hm _ (by simp)
  have hl : ∀ x ∈ l, x ∈ IsLocalRing.maximalIdeal A := fun x hx => hm _ (by simp [hx])
  have hu : IsUnit (1 + Y) := by
    have := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (-Y) (neg_mem hYm)
    rwa [sub_neg_eq_add] at this
  have eu : ϖ ^ h * ((v * hu.unit : Aˣ) : A) = ϖ ^ h * v * (1 + Y) := by
    rw [Units.val_mul, IsUnit.unit_spec, mul_assoc]
  have hNI := isTopologicallyNilpotentOn_mono hIm hNM
  have hN₁ := isTopologicallyNilpotentOn_filteredQuotientSMul hNI Y'
  have f₁ := (hFM hO hLes hL hF hNak hD A Γ 𝒢 σ Y₀ U R 𝒳 P _ _ D hB (filteredQuotientSMul M Y') a ϖ (v * hu.unit) w k h e p l hk hpe he hϖ hl
    hIm (isTopologicallyNilpotentOn_filteredQuotientSMul hNM Y') hFil).1
  have f₁' := (hFM hO hLes hL hF hNak hD A ν.ker 𝒢 σ Y₀ U R (𝒳.sub ν.ker) (P.sub ν.ker) _ _ D hB' (filteredQuotientSMul M Y') a ϖ (v * hu.unit)
    w k h e p l hk hpe he hϖ hl hIm (isTopologicallyNilpotentOn_filteredQuotientSMul hNM Y') hFil).1
  rw [eu] at f₁ f₁'
  have O := (hO A Γ 𝒢 σ Y₀ U R 𝒳 P _ _ D hB).1
  have O' := (hO A ν.ker 𝒢 σ Y₀ U R (𝒳.sub ν.ker) (P.sub ν.ker) _ _ D hB').1 (filteredQuotientSMul M Y') hN₁
  have hne₁ : ∃ q, ¬ ZeroAt z (((𝒳.cy (Y := Y₀) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (filteredQuotientSMul M Y')).cone
      (𝒳.th a (ϖ ^ h * v * (1 + Y)))).L U q) := by
    by_contra hn
    obtain ⟨q, hq⟩ := hne
    exact hq (zero_mod 𝒳 P hO _ _ D hB _ s _ (isTopologicallyNilpotentOn_filteredQuotientSMul hN₁ Y) hRs z
      (zero_mod 𝒳 P hO _ _ D hB _ Y _ hN₁ hRY z fun q => by_contra fun h' => hn ⟨q, h'⟩) q)
  obtain ⟨c, hc⟩ := hI hLes hL hIv (fun n => MvPolynomial σ (R n)) U Γ Y₀ A r d D p ν (𝒳.tw P (filteredQuotientSMul M Y'))
    (𝒳.th a (ϖ ^ h * v * (1 + Y))) (𝒳.al σ) z hν hp hht (O _ hN₁).2.2.2.1
    (by rw [sub_tw 𝒳 P]; exact O'.1) (by rw [sub_tw 𝒳 P]; exact O'.2.1) (by rw [sub_tw 𝒳 P]; exact f₁') hne₁
  by_cases hdr : d ≤ r
  swap
  · exact ⟨0, by omega, fun q _ hq => by omega⟩
  refine ⟨c, ?_, fun q h1 h2 C C' c₀ ε mC hCc hCC f₂ => ?_⟩
  · by_contra hlt
    exact hc (c + r - d) (by omega) (by omega)
      (zeroAt_top hL (((hL _ U).2.2.2.2.1 _ _).2.2.1 D (O _ hN₁).2.1) (by omega) z)
  refine var hL hD hN hV hC A (𝒳.al σ) R₀ R₀' (𝒳.cy (Y := Y₀) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M) _ _ (fun _ => MvPolynomial.X a)
    (𝒳.al σ Y) (𝒳.al σ Y') (𝒳.al σ (ϖ ^ h * v)) (𝒳.al σ (ϖ ^ (e * h - h) * w ^ h * (v⁻¹ : Aˣ))) (𝒳.al σ c₀) (𝒳.al σ (c₀⁻¹ : Aˣ))
    C C' (𝒳.al σ ε) (𝒳.th a (ϖ ^ h * v * (1 + Y))) _ p h q z ?_ ?_ P₂ P₁ (O _ hNI).1 (O _ hN₁).1 (O _ (isTopologicallyNilpotentOn_filteredQuotientSMul hNI Y)).1
    hp hY hY' ?_ ?_ s₀ s₀' (fun n => ?_) (fun n => ?_) hCc hCC f₁ f₂ (hc q h1 h2)
  · rw [PrimeToPFunctor.th, map_mul _ _ (1 + Y), map_add, map_one]
  · rw [map_mul _ _ (1 + Y'), map_mul _ _ (c₀ : A), map_add, map_one]
  · rw [← map_mul, ← map_natCast (𝒳.al σ), ← map_pow, hpe]
    congr 1
    have : e * h = h + (e * h - h) := by have := Nat.le_mul_of_pos_left h he; omega
    have h3 : (v : A) * (v⁻¹ : Aˣ) = 1 := v.mul_inv
    rw [mul_pow, ← pow_mul]
    conv_rhs => rw [this, pow_add]
    linear_combination (ϖ ^ h * ϖ ^ (e * h - h) * w ^ h) * h3
  · rw [← map_mul, c₀.mul_inv, map_one]
  · obtain ⟨m1, m2, m3, m4, m5, m6⟩ := mem n
    obtain ⟨k1, k2, k3, k4⟩ := mC n
    refine ⟨m1.1, m2, ?_, k1.1, k2.1, k3.1⟩
    rw [map_mul, map_pow]; exact mul_mem (pow_mem m4.1 h) m5.1
  · obtain ⟨m1, m2, m3, m4, m5, m6⟩ := mem n
    obtain ⟨k1, k2, k3, k4⟩ := mC n
    refine ⟨m1.2, m3, ?_, k1.2, k4.2⟩
    rw [map_mul, map_pow]; exact mul_mem (pow_mem m4.2 h) m5.2
end Classicality

end
end
section

open ChangeOfWeight CategoryTheory

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace PolynomialModuleCoefficients
section
variable {R σ M M' : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
def CommutingEndPolynomialModule (u : σ → Module.End R M) (h : ∀ a b, Commute (u a) (u b)) : Type := M
variable {u : σ → Module.End R M} {h : ∀ a b, Commute (u a) (u b)} {u' : σ → Module.End R M'}
  {h' : ∀ a b, Commute (u' a) (u' b)}
instance : AddCommGroup (CommutingEndPolynomialModule u h) := inferInstanceAs (AddCommGroup M)
instance : Module (MvPolynomial σ R) (CommutingEndPolynomialModule u h) := Module.compHom M (evC (R := R) u h).toRingHom
theorem smulDef (c : MvPolynomial σ R) (v : CommutingEndPolynomialModule u h) : c • v = (evC (R := R) u h c : Module.End R M) v := rfl
theorem commutingEnd_X_smul (a : σ) (v : CommutingEndPolynomialModule u h) : (MvPolynomial.X a : MvPolynomial σ R) • v = u a v := by
  rw [smulDef, evalCommuting_X]
theorem commutingEnd_C_smul (c : R) (v : CommutingEndPolynomialModule u h) : (MvPolynomial.C c : MvPolynomial σ R) • v = (c • (show M from v) : M) := by
  rw [smulDef, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl
theorem evOne (hu : ∀ a v, u a v = v) (c : MvPolynomial σ R) (v : M) :
    (evC (R := R) u h c : Module.End R M) v = MvPolynomial.eval (fun _ => (1 : R)) c • v := by
  induction c using MvPolynomial.induction_on generalizing v with
  | C r => simp [← MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp [hp, hq, add_smul]
  | mul_X p a hp => simp [evalCommuting_X, hp, hu]
theorem evLin (φ : M →ₗ[R] M') (hφ : ∀ a v, φ (u a v) = u' a (φ v)) (c : MvPolynomial σ R) (v : M) :
    φ ((evC (R := R) u h c : Module.End R M) v) = (evC (R := R) u' h' c : Module.End R M') (φ v) := by
  induction c using MvPolynomial.induction_on generalizing v with
  | C r => simp [← MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp [hp, hq]
  | mul_X p a hp => simp [evalCommuting_X, hp, hφ]
def polLin (φ : M →ₗ[R] M') (hφ : ∀ a v, φ (u a v) = u' a (φ v)) : CommutingEndPolynomialModule u h →ₗ[MvPolynomial σ R] CommutingEndPolynomialModule u' h' where
  toFun := φ
  map_add' := φ.map_add
  map_smul' c v := evLin (h := h) (h' := h') φ hφ c v
end

section
variable {R Γ X : Type} [CommRing R] [Group Γ] [MulAction Γ X] (N : Rep.{0} R Γ)
variable (X) in
def actF : Γ →* Module.End R (X → N.V) where
  toFun γ :=
    { toFun := fun f y => N.ρ γ (f (γ⁻¹ • y))
      map_add' := fun f f' => funext fun y => map_add _ _ _
      map_smul' := fun c f => funext fun y => (N.ρ γ).map_smul c _ }
  map_one' := LinearMap.ext fun f => funext fun y => by simp
  map_mul' a b := LinearMap.ext fun f => funext fun y => by simp [mul_smul]
theorem functionAction_apply (γ : Γ) (f : X → N.V) (y : X) : actF X N γ f y = N.ρ γ (f (γ⁻¹ • y)) := rfl
theorem functionAction_eq_self_iff (γ : Γ) (f : X → N.V) : actF X N γ f = f ↔ ∀ y, f (γ • y) = N.ρ γ (f y) := by
  constructor
  · intro h y
    rw [← congrFun h (γ • y), functionAction_apply, inv_smul_smul]
  · intro h
    funext y
    rw [functionAction_apply, ← h, smul_inv_smul]
theorem functionAction_mul (a b : Γ) (f : X → N.V) : actF X N a (actF X N b f) = actF X N (a * b) f := by
  rw [map_mul]; rfl
variable (X) in
def InvariantFunctions (H : Subgroup Γ) : Submodule R (X → N.V) where
  carrier := {f | ∀ γ ∈ H, actF X N γ f = f}
  add_mem' := fun {a b} ha hb γ hγ => by rw [map_add, ha γ hγ, hb γ hγ]
  zero_mem' := fun γ _ => map_zero _
  smul_mem' := fun c f hf γ hγ => by rw [map_smul, hf γ hγ]
variable {N}
def Cmt (H : Subgroup Γ) : Prop := ∀ a b : Γ, (b * a)⁻¹ * (a * b) ∈ H
theorem functionAction_comm_of_invariant {H : Subgroup Γ} (hH : Cmt H) (a b : Γ) {f : X → N.V} (hf : f ∈ InvariantFunctions X N H) :
    actF X N a (actF X N b f) = actF X N b (actF X N a f) := by
  rw [functionAction_mul, functionAction_mul, ← mul_inv_cancel_left (b * a) (a * b), ← functionAction_mul, hf _ (hH a b)]
variable (X N) in
def invariantFunctionAction {H : Subgroup Γ} (hH : Cmt H) (a : Γ) : Module.End R (InvariantFunctions X N H) :=
  (actF X N a).restrict fun f hf γ hγ => by rw [functionAction_comm_of_invariant hH γ a hf, hf γ hγ]
theorem invariantFunctionAction_val {H : Subgroup Γ} (hH : Cmt H) (a : Γ) (f : InvariantFunctions X N H) : (invariantFunctionAction X N hH a f).1 = actF X N a f.1 := rfl
theorem invariantFunctionAction_commute {H : Subgroup Γ} (hH : Cmt H) (a b : Γ) : Commute (invariantFunctionAction X N hH a) (invariantFunctionAction X N hH b) :=
  LinearMap.ext fun f => Subtype.ext (functionAction_comm_of_invariant hH a b f.2)
theorem subOnto {H : Subgroup Γ} (hH : Cmt H) (g : Γ) (c : X → ℤ) (hc : ∀ γ ∈ H, ∀ y, c (γ • y) = c y)
    (hg : ∀ y, c (g⁻¹ • y) + 1 = c y) (f : InvariantFunctions X N H) : ∃ k : InvariantFunctions X N H, k - invariantFunctionAction X N hH g k = f := by
  let ψ : Equiv.Perm (InvariantFunctions X N H) :=
    { toFun := fun w => f + invariantFunctionAction X N hH g w
      invFun := fun w => invariantFunctionAction X N hH g⁻¹ (w - f)
      left_inv := fun w => Subtype.ext (by simp [invariantFunctionAction_val, functionAction_mul])
      right_inv := fun w => Subtype.ext (by
        show f.1 + actF X N g (actF X N g⁻¹ (w - f).1) = w.1
        rw [functionAction_mul]; simp) }
  have hs : ∀ m : ℤ, (ψ ^ (m + 1)) 0 = f + invariantFunctionAction X N hH g ((ψ ^ m) 0) := fun m => by
    rw [add_comm m 1, zpow_one_add]; rfl
  refine ⟨⟨fun y => ((ψ ^ c y) 0).1 y, fun γ hγ => funext fun y => ?_⟩, Subtype.ext (funext fun y => ?_)⟩
  · rw [functionAction_apply, hc _ (inv_mem hγ), ← functionAction_apply, ((ψ ^ c y) 0).2 γ hγ]
  · show ((ψ ^ c y) 0).1 y - N.ρ g (((ψ ^ c (g⁻¹ • y)) 0).1 (g⁻¹ • y)) = f.1 y
    rw [← hg y, hs]
    exact add_sub_cancel_right _ _
def invariantCoefficientMap (H : Subgroup Γ) {N' : Rep.{0} R Γ} (u : N' ⟶ N) : InvariantFunctions X N' H →ₗ[R] InvariantFunctions X N H where
  toFun f := ⟨fun y => u.hom (f.1 y), fun γ hγ => funext fun y => by
    rw [functionAction_apply, ← Rep.hom_comm_apply, ← functionAction_apply, f.2 γ hγ]⟩
  map_add' f f' := Subtype.ext (funext fun y => map_add u.hom _ _)
  map_smul' c f := Subtype.ext (funext fun y => map_smul u.hom c _)
theorem invariantCoefficientMap_action {H : Subgroup Γ} (hH : Cmt H) {N' : Rep.{0} R Γ} (u : N' ⟶ N) (a : Γ) (f : InvariantFunctions X N' H) :
    invariantCoefficientMap H u (invariantFunctionAction X N' hH a f) = invariantFunctionAction X N hH a (invariantCoefficientMap H u f) :=
  Subtype.ext (funext fun y => Rep.hom_comm_apply u a _)
theorem invariantCoefficientMap_surjective (H : Subgroup Γ) {N' : Rep.{0} R Γ} (u : N' ⟶ N) (hu : Function.Surjective u.hom) (a : X → Γ)
    (ha : ∀ γ y, a (γ • y) = γ * a y) : Function.Surjective (invariantCoefficientMap (X := X) H u) := by
  intro f
  let q : Γ → Γ := fun x => (Quotient.mk (QuotientGroup.rightRel H) x).out
  have q1 : ∀ x, x * (q x)⁻¹ ∈ H := fun x => QuotientGroup.rightRel_apply.1 (Quotient.exact (Quotient.out_eq _))
  have q2 : ∀ γ ∈ H, ∀ x, q (γ * x) = q x := fun γ hγ x =>
    congrArg Quotient.out (Quotient.sound (QuotientGroup.rightRel_apply.2 (by simpa using hγ)))
  obtain ⟨s, hs⟩ := hu.hasRightInverse
  refine ⟨⟨fun y => N'.ρ (a y * (q (a y))⁻¹) (s (f.1 ((a y * (q (a y))⁻¹)⁻¹ • y))), fun γ hγ => (functionAction_eq_self_iff _ _ _).2 fun y => ?_⟩,
    Subtype.ext (funext fun y => ?_)⟩
  · rw [ha, q2 γ hγ, mul_assoc, mul_inv_rev γ, mul_smul, inv_smul_smul, map_mul]; rfl
  · show u.hom (N'.ρ _ _) = _
    rw [Rep.hom_comm_apply, hs, ← functionAction_apply, f.2 _ (q1 _)]
end
end PolynomialModuleCoefficients
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory Classicality.PolynomialModuleCoefficients

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace CohomologyMapBijective
section
variable {S : Type} [CommRing S] {C C' : NonnegCochainComplex S}
theorem cohomologyMap_bijective_of_cycles (f : NonnegCochainMap C C') (j : ℕ) (h1 : ∀ z, C.d j z = 0 → f.f j z ∈ C'.B j → z ∈ C.B j)
    (h2 : ∀ z', C'.d j z' = 0 → ∃ z, C.d j z = 0 ∧ f.f j z = z') : Function.Bijective (hm f j) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    induction x using Submodule.Quotient.induction_on with
    | H v => exact (Submodule.Quotient.mk_eq_zero _).2 (h1 v.1 v.2 ((Submodule.Quotient.mk_eq_zero ((C'.B j).submoduleOf (LinearMap.ker (C'.d j)))).1 hx))
  · intro x
    induction x using Submodule.Quotient.induction_on with
    | H v =>
      obtain ⟨z, hz, e⟩ := h2 v.1 v.2
      exact ⟨Submodule.Quotient.mk ⟨z, hz⟩, congrArg Submodule.Quotient.mk (Subtype.ext e)⟩
theorem cohomologyMap_bijective_of_degreewise (f : NonnegCochainMap C C') (h : ∀ j, Function.Bijective (f.f j)) (j : ℕ) : Function.Bijective (hm f j) := by
  refine cohomologyMap_bijective_of_cycles f j (fun z _ hz => ?_) fun z' hz' => ?_
  · cases j with
    | zero => exact (h 0).1 ((show f.f 0 z = 0 from hz).trans (map_zero _).symm)
    | succ k =>
      obtain ⟨b', hb⟩ := hz
      obtain ⟨b, rfl⟩ := (h k).2 b'
      exact ⟨b, (h (k + 1)).1 (by rw [f.comm, hb])⟩
  · obtain ⟨z, rfl⟩ := (h j).2 z'
    exact ⟨z, (h (j + 1)).1 (by rw [f.comm, hz', map_zero]), rfl⟩
theorem cohomologyMap_smul (f : NonnegCochainMap C C) (g : NonnegCochainMap C C) (b : S) (j : ℕ) (h : ∀ v, f.f j v = b • g.f j v) (x : ComplexCohomology C j) :
    hm f j x = b • hm g j x := by
  induction x using Submodule.Quotient.induction_on with
  | H v => exact congrArg Submodule.Quotient.mk (Subtype.ext (h v))
end

section
variable {R Γ Z σ : Type} [CommRing R] [Group Γ] [MulAction Γ Z] (N : Rep.{0} R Γ)
theorem alternatingSum_functionAction (k : ℕ) (γ : Γ) (f : (Fin k → Z) → N.V) :
    IntegralDuality.alternatingFaceSum k (actF _ N γ f) = actF _ N γ (IntegralDuality.alternatingFaceSum k f) := funext fun y => by
  simp only [IntegralDuality.alternatingFaceSum, functionAction_apply, map_sum, map_zsmul]; rfl
variable (Z) in
def dI (H : Subgroup Γ) (k : ℕ) : InvariantFunctions (Fin (k + 1) → Z) N H →ₗ[R] InvariantFunctions (Fin (k + 2) → Z) N H where
  toFun f := ⟨IntegralDuality.alternatingFaceSum (k + 1) f.1, fun γ hγ => by rw [← alternatingSum_functionAction, f.2 γ hγ]⟩
  map_add' f g := Subtype.ext (funext fun y => by simp [IntegralDuality.alternatingFaceSum, Finset.sum_add_distrib])
  map_smul' c f := Subtype.ext (funext fun y => by simp [IntegralDuality.alternatingFaceSum, Finset.smul_sum, smul_comm c])
variable (Z) in
def invariantFunctionComplex {H : Subgroup Γ} (hH : Cmt H) (g : σ → Γ) : NonnegCochainComplex (MvPolynomial σ R) where
  X k := CommutingEndPolynomialModule (fun l => invariantFunctionAction (Fin (k + 1) → Z) N hH (g l)) fun a b => invariantFunctionAction_commute hH _ _
  d k := polLin (dI Z N H k) fun a v => Subtype.ext (alternatingSum_functionAction N _ _ _)
  dd k v := Subtype.ext (IntegralDuality.alternatingFaceSum_alternatingFaceSum _ _)
variable (Z) {N} in
def invariantComplexCoeffMap {H : Subgroup Γ} (hH : Cmt H) (g : σ → Γ) {N' : Rep.{0} R Γ} (u : N' ⟶ N) : NonnegCochainMap (invariantFunctionComplex Z N' hH g) (invariantFunctionComplex Z N hH g) where
  f k := polLin (h := fun a b => invariantFunctionAction_commute hH (g a) (g b)) (h' := fun a b => invariantFunctionAction_commute hH (g a) (g b))
    (invariantCoefficientMap (X := Fin (k + 1) → Z) H u) fun a v => invariantCoefficientMap_action hH u _ v
  comm k v := Subtype.ext (funext fun y => by
    show u.hom (IntegralDuality.alternatingFaceSum _ _ y) = IntegralDuality.alternatingFaceSum _ (fun y => u.hom (v.1 y)) y
    simp only [IntegralDuality.alternatingFaceSum, map_sum, map_zsmul])
variable (Z) in
def invariantComplexInclusion {H H' : Subgroup Γ} (hH : Cmt H) (hH' : Cmt H') (g : σ → Γ) (le : H ≤ H') : NonnegCochainMap (invariantFunctionComplex Z N hH' g) (invariantFunctionComplex Z N hH g) where
  f k := polLin (h := fun a b => invariantFunctionAction_commute hH' (g a) (g b)) (h' := fun a b => invariantFunctionAction_commute hH (g a) (g b))
    (Submodule.inclusion (show InvariantFunctions (Fin (k + 1) → Z) N H' ≤ InvariantFunctions (Fin (k + 1) → Z) N H from
      fun f hf γ hγ => hf γ (le hγ))) fun a v => rfl
  comm k v := rfl
end

section
variable {R Γ Y σ : Type} [CommRing R] [Group Γ] [MulAction Γ Y] (N : Rep.{0} R Γ)
theorem allMem (A : Set (Γ × Y)) : (IntegralDuality.InvariantDownwardFamily.all : IntegralDuality.InvariantDownwardFamily Γ Y).fr.mem A := trivial
theorem dVal (k : ℕ) (f : (cyC (IntegralDuality.InvariantDownwardFamily.all : IntegralDuality.InvariantDownwardFamily Γ Y) IntegralDuality.InvariantDownwardFamily.emp N).X k) :
    ((cyC (IntegralDuality.InvariantDownwardFamily.all : IntegralDuality.InvariantDownwardFamily Γ Y) IntegralDuality.InvariantDownwardFamily.emp N).d k f).1 = IntegralDuality.alternatingFaceSum (k + 1) f.1 := funext fun y => if_pos (allMem _)
theorem mapVal {N' : Rep.{0} R Γ} (u : N' ⟶ N) (k : ℕ) (f : (cyC (IntegralDuality.InvariantDownwardFamily.all : IntegralDuality.InvariantDownwardFamily Γ Y) IntegralDuality.InvariantDownwardFamily.emp N').X k) (y) :
    ((coefficientChangeMap (IntegralDuality.InvariantDownwardFamily.all : IntegralDuality.InvariantDownwardFamily Γ Y) IntegralDuality.InvariantDownwardFamily.emp u).f k f).1 y = u.hom (f.1 y) := if_pos (allMem _)
def mkC {k : ℕ} (f : (Fin (k + 1) → Γ × Y) → N.V) (h : ∀ (γ : Γ) y, f (γ • y) = N.ρ γ (f y)) :
    (cyC (IntegralDuality.InvariantDownwardFamily.all : IntegralDuality.InvariantDownwardFamily Γ Y) IntegralDuality.InvariantDownwardFamily.emp N).X k := ⟨f, h, fun y hy => (hy.elim (fun a => a trivial) id).elim⟩
variable (Y) in
def freeModelCochainMap {H : Subgroup Γ} (hH : Cmt H) (g : σ → Γ) (ht : ∀ γ, γ ∈ H) :
    NonnegCochainMap (invariantFunctionComplex (Γ × Y) N hH g) (complexRestrictScalars (MvPolynomial.eval fun _ => (1 : R)) (cyC (IntegralDuality.InvariantDownwardFamily.all : IntegralDuality.InvariantDownwardFamily Γ Y) IntegralDuality.InvariantDownwardFamily.emp N)) where
  f k :=
    { toFun := fun f => mkC N f.1 fun γ => (functionAction_eq_self_iff N _ _).1 (f.2 γ (ht γ))
      map_add' := fun f f' => rfl
      map_smul' := fun c f => by
        have e := congrArg Subtype.val
          (evOne (h := fun a b => invariantFunctionAction_commute hH (g a) (g b)) (fun a v => Subtype.ext (v.2 _ (ht _))) c f)
        exact Subtype.ext e }
  comm k v := Subtype.ext (Eq.symm (Eq.trans (dVal N k _) rfl))
theorem freeModelCochainMap_bijective {H : Subgroup Γ} (hH : Cmt H) (g : σ → Γ) (ht : ∀ γ, γ ∈ H) (k : ℕ) :
    Function.Bijective ((freeModelCochainMap Y N hH g ht).f k) :=
  ⟨fun a b e => by
    have e' := congrArg Subtype.val e
    exact Subtype.ext e',
   fun f => ⟨⟨f.1, fun γ _ => (functionAction_eq_self_iff N _ _).2 (f.2.1 γ)⟩, rfl⟩⟩
variable (Y) in
def restrictSubgroupCochainMap {H K : Subgroup Γ} (hH : Cmt H) (g : σ → Γ) (hK : K ≤ H) :
    NonnegCochainMap (complexRestrictScalars MvPolynomial.C (invariantFunctionComplex (Γ × Y) N hH g)) (cyC (IntegralDuality.InvariantDownwardFamily.all : IntegralDuality.InvariantDownwardFamily K Y) IntegralDuality.InvariantDownwardFamily.emp (Rep.res K.subtype N)) where
  f k :=
    { toFun := fun f => mkC (Rep.res K.subtype N) (fun y => f.1 fun i => ((y i).1, (y i).2)) fun γ y =>
        (functionAction_eq_self_iff N _ _).1 (f.2 γ (hK γ.2)) fun i => ((y i).1, (y i).2)
      map_add' := fun f f' => rfl
      map_smul' := fun c f => Subtype.ext (funext fun y => congrFun (congrArg Subtype.val
        (commutingEnd_C_smul (h := fun a b => invariantFunctionAction_commute hH (g a) (g b)) c f)) _) }
  comm k v := Subtype.ext (Eq.symm (Eq.trans (dVal (Rep.res K.subtype N) k _) rfl))
theorem restrictSubgroupCochainMap_cohomology_bijective {H K : Subgroup Γ} (hH : Cmt H) (g : σ → Γ) (hK : K ≤ H) (hK' : H ≤ K) (π : Γ → K) (h1 : ∀ γ : K, π γ = γ)
    (h2 : ∀ (γ : K) x, π (γ * x) = γ * π x) (k : ℕ) : Function.Bijective (hm (restrictSubgroupCochainMap Y N hH g hK) k) := by
  let ext : ∀ k, (cyC (IntegralDuality.InvariantDownwardFamily.all : IntegralDuality.InvariantDownwardFamily K Y) IntegralDuality.InvariantDownwardFamily.emp (Rep.res K.subtype N)).X k → InvariantFunctions (Fin (k + 1) → Γ × Y) N H :=
    fun k f => ⟨fun y => f.1 fun i => (π (y i).1, (y i).2), fun γ hγ => (functionAction_eq_self_iff N _ _).2 fun y => by
      refine Eq.trans ?_ (f.2.1 ⟨γ, hK' hγ⟩ fun i => (π (y i).1, (y i).2))
      exact congrArg f.1 (funext fun i => Prod.ext (h2 ⟨γ, hK' hγ⟩ _) rfl)⟩
  have ed : ∀ k f, dI (Γ × Y) N H k (ext k f) = ext (k + 1) ((cyC _ _ _).d k f) := fun k f =>
    Subtype.ext (funext fun y => (congrFun (dVal (Rep.res K.subtype N) k f) fun i => (π (y i).1, (y i).2)).symm)
  let v : Γ × Y → Γ × Y := fun x => (π x.1, x.2)
  have hv : ∀ γ ∈ H, ∀ x, v (γ • x) = γ • v x := fun γ hγ x => Prod.ext (congrArg Subtype.val (h2 ⟨γ, hK' hγ⟩ x.1)) rfl
  refine cohomologyMap_bijective_of_cycles _ k (fun z hz hb => ?_) fun z' hz' => ⟨ext k z', ?_, ?_⟩
  · have hz' : IntegralDuality.ConeContraction.dd ℤ (k + 1) z.1 = 0 := congrArg Subtype.val hz
    have hom := IntegralDuality.ConeContraction.hom (Λ := ℤ) id v k z.1
    have p0 : IntegralDuality.ConeContraction.pr ℤ id v (k + 1) (0 : (Fin (k + 2) → Γ × Y) → N.V) = 0 := by
      funext x; simp [IntegralDuality.ConeContraction.pr]
    rw [hz', p0, add_zero] at hom
    have e1 : IntegralDuality.ConeContraction.pullbackEntries v z.1 = (ext k ((restrictSubgroupCochainMap Y N hH g hK).f k z)).1 := rfl
    have e2 : IntegralDuality.ConeContraction.pullbackEntries id z.1 = z.1 := rfl
    rw [e1, e2] at hom
    cases k with
    | zero =>
      have hb' : (restrictSubgroupCochainMap Y N hH g hK).f 0 z = 0 := hb
      rw [hb', IntegralDuality.ConeContraction.prismOperator_degree_zero, IntegralDuality.ConeContraction.tupleCoboundary_zero] at hom
      exact Subtype.ext (sub_eq_zero.1 hom).symm
    | succ m =>
      obtain ⟨b, hb⟩ := hb
      rw [← hb, ← ed] at hom
      let P : InvariantFunctions (Fin (m + 1) → Γ × Y) N H := ⟨IntegralDuality.ConeContraction.pr ℤ id v (m + 1) z.1, fun γ hγ => (functionAction_eq_self_iff N _ _).2 fun y => by
        simp only [IntegralDuality.ConeContraction.pr, map_sum, map_zsmul]
        refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
        rw [← (functionAction_eq_self_iff N _ _).1 (z.2 γ hγ)]
        refine congrArg z.1 (funext fun j => ?_)
        simp only [Pi.smul_apply]
        split_ifs
        · rfl
        · exact hv γ hγ _⟩
      refine ⟨(ext m b - P : InvariantFunctions (Fin (m + 1) → Γ × Y) N H), ?_⟩
      show dI (Γ × Y) N H m (ext m b - P) = z
      rw [map_sub]
      refine Subtype.ext ?_
      show (dI (Γ × Y) N H m (ext m b)).1 - IntegralDuality.ConeContraction.dd ℤ (m + 1) (IntegralDuality.ConeContraction.pr ℤ id v (m + 1) z.1) = z.1
      rw [← hom]; exact sub_sub_cancel _ _
  · show dI (Γ × Y) N H k (ext k z') = 0
    rw [ed, hz']; rfl
  · exact Subtype.ext (funext fun y => congrArg z'.1 (funext fun i => Prod.ext (h1 _) rfl))
end
end CohomologyMapBijective
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory Classicality.PolynomialModuleCoefficients Classicality.CohomologyMapBijective

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace SubgroupFiltrationTowers
section
variable {Γ : Type} [Group Γ] {r : ℕ} (ν : Γ →* Multiplicative (Fin r → ℤ))
def TailVanishingSubgroup (j : ℕ) : Subgroup Γ where
  carrier := {γ | ∀ l : Fin r, j ≤ l → (ν γ).toAdd l = 0}
  one_mem' l _ := by simp
  mul_mem' {a b} ha hb l hl := by simp [ha l hl, hb l hl]
  inv_mem' {a} ha l hl := by simp [ha l hl]
theorem cmt (j : ℕ) : Cmt (TailVanishingSubgroup ν j) := fun a b l _ => by simp; ring
theorem subgroupFiltration_le_succ (j : ℕ) : TailVanishingSubgroup ν j ≤ TailVanishingSubgroup ν (j + 1) := fun γ h l hl => h l (by omega)
theorem mem_subgroupFiltration_top (γ : Γ) : γ ∈ TailVanishingSubgroup ν r := fun l hl => absurd l.2 (by omega)
theorem kerLe : ν.ker ≤ TailVanishingSubgroup ν 0 := fun γ h l _ => by rw [MonoidHom.mem_ker.1 h]; rfl
theorem leKer : TailVanishingSubgroup ν 0 ≤ ν.ker := fun γ h => MonoidHom.mem_ker.2 (funext fun l => h l (Nat.zero_le _))
theorem retr (hν : Function.Surjective ν) : ∃ π : Γ → ν.ker, (∀ γ : ν.ker, π γ = γ) ∧ ∀ (γ : ν.ker) x, π (γ * x) = γ * π x := by
  obtain ⟨s, hs⟩ := hν.hasRightInverse
  refine ⟨fun x => ⟨x * (s (ν x))⁻¹ * s 1, MonoidHom.mem_ker.2 (by simp [hs _])⟩, fun γ => Subtype.ext ?_,
    fun γ x => Subtype.ext ?_⟩
  · simp [MonoidHom.mem_ker.1 γ.2]
  · simp [MonoidHom.mem_ker.1 γ.2, mul_assoc]
variable {ν} {g : Fin r → Γ} (hg : ∀ l, ν (g l) = Multiplicative.ofAdd (Pi.single l 1))
include hg
theorem gMem (l : Fin r) : g l ∈ TailVanishingSubgroup ν (l + 1) := fun l' hl => by
  rw [hg, toAdd_ofAdd, Pi.single_eq_of_ne]
  rintro rfl; omega
theorem invSucc {R X : Type} [CommRing R] [MulAction Γ X] (N : Rep.{0} R Γ) (l : Fin r) (f : X → N.V)
    (h : f ∈ InvariantFunctions X N (TailVanishingSubgroup ν l)) (h' : actF X N (g l) f = f) : f ∈ InvariantFunctions X N (TailVanishingSubgroup ν (l + 1)) := by
  intro γ hγ
  let St : Subgroup Γ :=
    { carrier := {γ | actF X N γ f = f}
      one_mem' := by simp
      mul_mem' := fun {a b} (ha : _ = _) (hb : _ = _) => by
        show _ = _
        rw [← functionAction_mul, hb, ha]
      inv_mem' := fun {a} (ha : _ = _) => by
        show _ = _
        conv_lhs => rw [← ha, functionAction_mul]
        simp }
  have h1 : γ * (g l ^ (ν γ).toAdd l)⁻¹ ∈ St := h _ fun l' hl => by
    by_cases e : l' = l
    · subst e; simp [hg]
    · have := hγ l' (by have := Fin.val_ne_of_ne e; omega)
      simp [hg, this, Pi.single_eq_of_ne e]
  have h2 : g l ^ (ν γ).toAdd l ∈ St := zpow_mem (show g l ∈ St from h') _
  have h3 := mul_mem h1 h2
  rw [inv_mul_cancel_right] at h3
  exact h3
end

section
variable {R : ℕ → Type} [∀ n, CommRing (R n)] (U : Ultrafilter ℕ)
def mulH (T : ComplexTower₂ R) (b : ∀ n, R n) : T.Hom T where
  σ := id
  mono := monotone_id
  f n i := mulC _ (b n)
  comm n _ _ h j v := by simp [mulC]
theorem proShortExact_of_termwise {T₁ T₂ T₃ : ComplexTower₂ R} (ff : ∀ n i, NonnegCochainMap (T₁.X n i) (T₂.X n i)) (gg : ∀ n i, NonnegCochainMap (T₂.X n i) (T₃.X n i)) (cf cg)
    (h0 : ∀ n i j v, (gg n i).f j ((ff n i).f j v) = 0) (h1 : ∀ n i j, Function.Surjective ((gg n i).f j))
    (h2 : ∀ n i j v, (gg n i).f j v = 0 → ∃ w, (ff n i).f j w = v) (h3 : ∀ n i j, Function.Injective ((ff n i).f j)) :
    ComplexTower₂.Ses U (⟨id, monotone_id, ff, cf⟩ : T₁.Hom T₂) (⟨id, monotone_id, gg, cg⟩ : T₂.Hom T₃) ∧
      (T₂.Bdd U → T₃.Bdd U → T₁.Bdd U) := by
  have s : ComplexTower₂.Ses U (⟨id, monotone_id, ff, cf⟩ : T₁.Hom T₂) (⟨id, monotone_id, gg, cg⟩ : T₂.Hom T₃) :=
    { cf := tendsto_id
      cg := tendsto_id
      zero := fun i => Eventually.of_forall fun n => h0 n i
      surj := fun i => Eventually.of_forall fun n => h1 n i
      mid := fun i => ⟨i, le_rfl, Eventually.of_forall fun n j v hv => by
        obtain ⟨w, hw⟩ := h2 n i j v hv
        exact ⟨w, hw.trans (T₂.tr_id n i j v).symm⟩⟩
      inj := fun i => ⟨i, le_rfl, Eventually.of_forall fun n j v hv =>
        (T₁.tr_id n i j v).trans (h3 n i j (hv.trans (map_zero _).symm))⟩ }
  exact ⟨s, StrictTowerBoundedness.strictBdd R U _ _ _ _ _ s rfl rfl (fun i => Eventually.of_forall fun n => h3 n i)
    fun i => Eventually.of_forall fun n => h2 n i⟩
theorem wangOf (les : T.TowerLongExactSequence) (law : T.TwLaw) {T₁ T₂ : ComplexTower₂ R} (f : T₁.Hom T₂) (x θ : ∀ n, R n) (s : ComplexTower₂.Ses U f (mulH T₂ x))
    (b1 : T₁.Bdd U) (b2 : T₂.Bdd U) (o1 : T₁.Onto U) (o2 : T₂.Onto U) :
    Wang (fun q => (T₂.cone θ).L U q) (fun q => (T₁.cone θ).L U q) x := by
  obtain ⟨-, l2, -, -, l5, l6, -⟩ := law R U
  obtain ⟨δ, h0, h⟩ := les R U _ _ _ _ _ (l6 _ _ _ _ _ θ s) ((l5 T₁ θ).1 b1) ((l5 T₂ θ).1 b2) ((l5 T₂ θ).1 b2)
    ((l5 T₁ θ).2.1 o1) ((l5 T₂ θ).2.1 o2) ((l5 T₂ θ).2.1 o2)
  have e : ∀ j v, ((mulH T₂ x).cone θ).lm U j v = x • v := l2 _ _ x fun i => ⟨le_rfl, Eventually.of_forall fun n j v =>
    cohomologyMap_smul _ _ _ j (fun w => by
      refine Eq.trans ?_ (congrArg (x n • ·) ((T₂.cone θ).tr_id n i j w).symm)
      obtain ⟨a, b⟩ := w
      refine Prod.ext rfl ?_
      cases j with
      | zero => rfl
      | succ k => rfl) v⟩
  refine ⟨f.cone θ |>.lm U, δ, h0, fun q => ⟨fun v => ?_, fun v => ?_, (h q).2.2⟩⟩
  · rw [(h q).1, LinearMap.mem_ker, e]
  · rw [← LinearMap.mem_ker, ← (h q).2.1]
    exact ⟨fun ⟨w, hw⟩ => ⟨w, by rw [← hw, e]⟩, fun ⟨w, hw⟩ => ⟨w, by rw [hw, e]⟩⟩

variable {Γ : Type} [Group Γ] (Y : Type) [MulAction Γ Y] {r : ℕ} (ν : Γ →* Multiplicative (Fin r → ℤ)) (g : Fin r → Γ)
  (𝒩 : RepTower R Γ)
def twJ (j : ℕ) : ComplexTower₂ fun n => MvPolynomial (Fin r) (R n) where
  X n i := invariantFunctionComplex (Γ × Y) (𝒩.N n i) (cmt ν j) g
  tr n _ _ h := invariantComplexCoeffMap (Γ × Y) (cmt ν j) g (𝒩.tr n h)
  tr_id n i k v := Subtype.ext (funext fun y => 𝒩.tr_id n i _)
  tr_tr n _ _ _ h h' k v := Subtype.ext (funext fun y => 𝒩.tr_tr n h h' _)
theorem invariantTower_onto_of_eventually_surjective (h : ∀ i i' (h : i ≤ i'), ∀ᶠ n in (U : Filter ℕ), Function.Surjective (𝒩.tr n h).hom) (j : ℕ) :
    (twJ Y ν g 𝒩 j).Onto U := fun i i' hi => by
  filter_upwards [h i i' hi] with n hn k
  exact invariantCoefficientMap_surjective (X := Fin (k + 1) → Γ × Y) (TailVanishingSubgroup ν j) _ hn (fun y => (y 0).1) fun _ _ => rfl
def invariantTowerInclusion (j : ℕ) : (twJ Y ν g 𝒩 (j + 1)).Hom (twJ Y ν g 𝒩 j) where
  σ := id
  mono := monotone_id
  f n i := invariantComplexInclusion (Γ × Y) (𝒩.N n i) (cmt ν j) (cmt ν (j + 1)) g (subgroupFiltration_le_succ ν j)
  comm n _ _ h k v := rfl
theorem mulVal (j : ℕ) (l : Fin r) (n i k : ℕ) (v : ((twJ Y ν g 𝒩 j).X n i).X k) :
    ((1 - MvPolynomial.X l : MvPolynomial (Fin r) (R n)) • v).1 = v.1 - actF _ (𝒩.N n i) (g l) v.1 := by
  rw [sub_smul, one_smul]
  exact congrArg (fun w => v.1 - w.1) (commutingEnd_X_smul (h := fun a b => invariantFunctionAction_commute (cmt ν j) (g a) (g b)) l v)
theorem shortExact_filtration_tower (hg : ∀ l, ν (g l) = Multiplicative.ofAdd (Pi.single l 1)) (l : Fin r) :
    ComplexTower₂.Ses U (invariantTowerInclusion Y ν g 𝒩 l) (mulH (twJ Y ν g 𝒩 l) fun n => 1 - MvPolynomial.X l) ∧
      ((twJ Y ν g 𝒩 l).Bdd U → (twJ Y ν g 𝒩 l).Bdd U → (twJ Y ν g 𝒩 (l + 1)).Bdd U) := by
  refine proShortExact_of_termwise U _ _ _ _ (fun n i k v => Subtype.ext ?_) (fun n i k v => ?_) (fun n i k v hv => ?_) fun n i k a b e => ?_
  · exact (mulVal Y ν g 𝒩 l l n i k _).trans (sub_eq_zero.2 (v.2 _ (gMem hg l)).symm)
  · obtain ⟨w, hw⟩ := subOnto (X := Fin (k + 1) → Γ × Y) (cmt ν l) (g l) (fun y => (ν (y 0).1).toAdd l)
      (fun γ hγ y => by simp [hγ l le_rfl]) (fun y => by simp [hg]) v
    exact ⟨w, Subtype.ext ((mulVal Y ν g 𝒩 l l n i k w).trans (congrArg Subtype.val hw))⟩
  · have := (mulVal Y ν g 𝒩 l l n i k v).symm.trans (congrArg Subtype.val hv)
    exact ⟨⟨v.1, invSucc hg _ l _ v.2 (sub_eq_zero.1 this).symm⟩, rfl⟩
  · have e' := congrArg Subtype.val e
    exact Subtype.ext e'
def invariantTowerToFreeModel : (twJ Y ν g 𝒩 r).Hom ((𝒩.cy (Y := Y) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp).res fun n => MvPolynomial.eval fun _ => (1 : R n)) where
  σ := id
  mono := monotone_id
  f n i := freeModelCochainMap Y (𝒩.N n i) (cmt ν r) g (mem_subgroupFiltration_top ν)
  comm n _ _ h k v := Subtype.ext (funext fun y => Eq.symm (Eq.trans (mapVal _ (𝒩.tr n h) k _ y) rfl))
theorem qis_topT : (invariantTowerToFreeModel Y ν g 𝒩).IsEventualQuasiIso U :=
  ⟨rfl, fun i => Eventually.of_forall fun n => cohomologyMap_bijective_of_degreewise _ (freeModelCochainMap_bijective _ _ g (mem_subgroupFiltration_top ν))⟩
def invariantTowerToKernelTower : ((twJ Y ν g 𝒩 0).res fun n => MvPolynomial.C).Hom ((𝒩.sub ν.ker).cy (Y := Y) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp) where
  σ := id
  mono := monotone_id
  f n i := restrictSubgroupCochainMap Y (𝒩.N n i) (cmt ν 0) g (kerLe ν)
  comm n _ _ h k v := Subtype.ext (funext fun y => Eq.symm (Eq.trans (mapVal _ ((𝒩.sub ν.ker).tr n h) k _ y) rfl))
theorem qis_botT_of_surjective (hν : Function.Surjective ν) : (invariantTowerToKernelTower Y ν g 𝒩).IsEventualQuasiIso U := by
  obtain ⟨π, h1, h2⟩ := retr ν hν
  exact ⟨rfl, fun i => Eventually.of_forall fun n => restrictSubgroupCochainMap_cohomology_bijective _ _ g (kerLe ν) (leKer ν) π h1 h2⟩
end
end SubgroupFiltrationTowers
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace FiltrationTowerFiniteness
theorem zeroIff {T T' M M' : Type} [CommRing T] [CommRing T'] [AddCommGroup M] [Module T M] [AddCommGroup M'] [Module T' M']
    (ev : T' →+* T) (hev : Function.Surjective ev) (z : Ideal T) (e : M' →+ M) (he : Function.Bijective e)
    (hs : ∀ b x, e (b • x) = ev b • e x) : ZeroAt (z.comap ev) M' ↔ ZeroAt z M := by
  constructor
  · intro h x
    obtain ⟨y, rfl⟩ := he.2 x
    obtain ⟨b, hb, h0⟩ := h y
    exact ⟨ev b, hb, by rw [← hs, h0, map_zero]⟩
  · intro h y
    obtain ⟨b, hb, h0⟩ := h (e y)
    obtain ⟨b', rfl⟩ := hev b
    exact ⟨b', hb, he.1 (by rw [hs, h0, map_zero])⟩
theorem finOf {A T T' M M' M₀ : Type} [CommRing A] [CommRing T] [CommRing T'] [AddCommGroup M] [Module T M] [AddCommGroup M']
    [Module T' M'] [AddCommGroup M₀] [Module T M₀] (α : A →+* T) (cc : T →+* T') (p : ℕ) (f : M →ₗ[T] M₀)
    (hf : Function.Bijective f) (e : M ≃+ M') (hs : ∀ b x, e (b • x) = cc b • e x) (h : IsFiniteUpToPower α p M₀) : IsFiniteUpToPower (cc.comp α) p M' := by
  obtain ⟨c, r, y, hy⟩ := h
  choose y' hy' using fun k => hf.2 (y k)
  refine ⟨c, r, fun k => e (y' k), fun x => ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨a, ha⟩ := hy (f x)
  refine ⟨a, ?_⟩
  have : (p : T) ^ c • x = ∑ k, α (a k) • y' k := hf.1 (by simp only [map_smul, map_sum, hy', ha])
  have h2 := congrArg e this
  rw [hs, map_sum, map_pow, map_natCast] at h2
  rw [h2]
  exact Finset.sum_congr rfl fun k _ => hs _ _
end FiltrationTowerFiniteness

open SubgroupFiltrationTowers FiltrationTowerFiniteness in
theorem intTw_holds : Classicality.T.IntTw := by
  intro les law intv R _ U Γ Y A _ _ _ _ _ r d D p ν 𝒩 θ α z _ hν hp hd hon hb ht hfin hne
  choose g hg using fun l : Fin r => hν (Multiplicative.ofAdd (Pi.single l 1))
  let ev : (∀ n, MvPolynomial (Fin r) (R n)) →+* ∀ n, R n :=
    RingHom.pi fun n => (MvPolynomial.eval fun _ => (1 : R n)).comp (Pi.evalRingHom _ n)
  let cc : (∀ n, R n) →+* ∀ n, MvPolynomial (Fin r) (R n) :=
    RingHom.pi fun n => MvPolynomial.C.comp (Pi.evalRingHom _ n)
  have evc : ∀ b, ev (cc b) = b := fun b => funext fun n => MvPolynomial.eval_C _
  obtain ⟨-, -, l3, -, -, -, l7⟩ := law R U
  obtain ⟨-, -, m3, m4, m5, -, m7⟩ := law (fun n => MvPolynomial (Fin r) (R n)) U
  obtain ⟨-, q2, q3, -, q5⟩ := l3 _ _ _ (qis_botT_of_surjective U Y ν g 𝒩 hν)
  obtain ⟨r1, r2, -, -, r5⟩ := m7 R (fun n => MvPolynomial.C) (twJ Y ν g 𝒩 0)
  have bd : ∀ j ≤ r, (twJ Y ν g 𝒩 j).Bdd U := fun j => by
    induction j with
    | zero => exact fun _ => r1.2 (q2.2 hb)
    | succ j ih => exact fun hj => (shortExact_filtration_tower U Y ν g 𝒩 hg ⟨j, hj⟩).2 (ih (by omega)) (ih (by omega))
  have zz : ∀ q, ZeroAt (z.comap ev) (((twJ Y ν g 𝒩 r).cone (cc θ)).L U q) ↔
      ZeroAt z (((𝒩.cy (Y := Y) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp).cone θ).L U q) := fun q => by
    have h1 := (m3 _ _ _ ((m3 _ _ _ (qis_topT U Y ν g 𝒩)).2.2.2.2 (cc θ))).1 q
    have h2 := (l7 _ (fun n => MvPolynomial.eval fun _ : Fin r => (1 : R n))
      (𝒩.cy (Y := Y) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp)).2.2.2.2 (cc θ) q
    have e0 : (fun n => (MvPolynomial.eval fun _ : Fin r => (1 : R n)) (cc θ n)) = θ := evc θ
    rw [e0] at h2
    obtain ⟨e, he⟩ := h2
    exact zeroIff ev (fun b => ⟨cc b, evc b⟩) z
      (e.toAddMonoidHom.comp (((invariantTowerToFreeModel Y ν g 𝒩).cone (cc θ)).lm U q).toAddMonoidHom) (e.bijective.comp h1) fun b x => by
        show e (((invariantTowerToFreeModel Y ν g 𝒩).cone (cc θ)).lm U q (b • x)) = _
        rw [map_smul, he]; rfl
  have key := intv A _ (cc.comp α) p (z.comap ev) (by rw [Ideal.mem_comap, map_natCast]; exact hp) r d
    (fun j q => ((twJ Y ν g 𝒩 j).cone (cc θ)).L U q)
    (fun j => if h : j < r then fun n => 1 - MvPolynomial.X ⟨j, h⟩ else 0) (D + 1)
    (fun q => by
      obtain ⟨e, he⟩ := r5 θ q
      exact finOf α cc p _ ((l3 _ _ _ (q5 θ)).1 q) e he (hfin q))
    (fun q hq => by
      have t := (m5 (twJ Y ν g 𝒩 0) (cc θ)).2.2.1 D ((r2 D).2 ((q3 D).2 ht))
      have k : ((twJ Y ν g 𝒩 0).cone (cc θ)).KillsCohomology₂ U q 1 := fun i => by
        filter_upwards [t i q hq] with n hn x
        exact Subsingleton.elim _ _
      exact subsingleton_of_forall_eq 0 fun x => (one_smul _ x).symm.trans (m4 _ q 1 k x))
    (by
      have : (z.comap ev).comap (cc.comp α) = z.comap α := Ideal.ext fun a => by
        simp only [Ideal.mem_comap, RingHom.comp_apply, evc]
      rw [this]; exact hd)
    (fun j hj => by
      simp only [dif_pos hj]
      refine ⟨?_, wangOf U les law (invariantTowerInclusion Y ν g 𝒩 j) _ (cc θ) (shortExact_filtration_tower U Y ν g 𝒩 hg ⟨j, hj⟩).1 (bd _ hj) (bd _ hj.le)
        (invariantTower_onto_of_eventually_surjective U Y ν g 𝒩 hon _) (invariantTower_onto_of_eventually_surjective U Y ν g 𝒩 hon _)⟩
      have : ev (fun n => 1 - MvPolynomial.X ⟨j, hj⟩) = 0 := funext fun n => by
        show MvPolynomial.eval (fun _ => (1 : R n)) (1 - MvPolynomial.X (⟨j, hj⟩ : Fin r)) = 0
        simp
      rw [Ideal.mem_comap, this]; exact z.zero_mem)
    (hne.imp fun q h h' => h ((zz q).1 h'))
  exact key.imp fun c hc q h1 h2 h' => hc q h1 h2 ((zz q).2 h')
end Classicality
end
end
