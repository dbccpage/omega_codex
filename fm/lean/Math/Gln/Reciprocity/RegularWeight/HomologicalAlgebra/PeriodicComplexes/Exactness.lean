import Gln.Reciprocity.RegularWeight.Families.Patching.TaylorWilesLevel
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.PeriodicComplexes.Coinvariants
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.PeriodicComplexes.CoinducedRetract
import Mathlib.Tactic.Ring
section

open NormFunctor (ratioNormIdeal diamondAugmentationIdeal diamondEliminationIdeal)

noncomputable section
namespace ChangeOfWeight.DimensionShifting₂

theorem reduced (hInv : T.FreeCoefficientInvariantsAreNorms) {A R 𝕋 ι W K Δ Tp Gp : Type} [CommRing A] [IsLocalRing A] [CommRing R] [CommRing 𝕋]
    [Fintype ι] [Group W] [Fintype W] [MulAction W ι] [MulSemiringAction W R] [Monoid K] [Monoid Δ] [One Tp] [Group Gp]
    [DecidableEq ι] {κ : K →* Δ} {a : A →+* 𝕋} {α : 𝕋 →+* R} {l n : ℕ} {δ : ι → Rˣ}
    (L : FunctorialTaylorWilesLevel A R 𝕋 ι W K Δ Tp Gp κ a α (l ^ n) δ) {P : ι → R} {𝔞 𝔫 𝔟 : Ideal A} {ϖ : A} {v r b c : ℕ}
    (hl : l.Prime) (htr : L.tr ≤ 𝔞) (hδ : ∀ i, (δ i : R) ^ l ^ n = 1)
    (hP1 : ∀ X : FiniteCoefficientModule A K, (∀ x ∈ 𝔞, ∀ u : X.X, x • u = 0) → ∀ i j (u : (L.C₁ X).X j), (1 + P i) ^ l ^ n • u = u)
    (hPw : ∀ (w : W) i, w • P i = P (w • i))
    (hN : ratioNormIdeal (l ^ n) δ ≤ diamondEliminationIdeal δ P) (hfin : Finite (A ⧸ 𝔟)) (h𝔞𝔟 : 𝔞 ≤ 𝔟) (h𝔟m : 𝔟 ≤ IsLocalRing.maximalIdeal A)
    (h𝔫m : 𝔫 ≤ IsLocalRing.maximalIdeal A)
    (hFilt : Nonempty (NormFunctor.Filt (𝔫.map (Ideal.Quotient.mk 𝔟)) (Ideal.Quotient.mk 𝔟 ϖ) v r b)) (hc : c + r * v ≤ b)
    (hP : ∀ i, P i ∈ 𝔫.map (α.comp a)) {X Y Z : FiniteCoefficientModule A K} (f : FiniteCoefficientModule.Hom X Y) (g : FiniteCoefficientModule.Hom Y Z)
    (hs : FiniteCoefficientModule.IsShortExact₂ f g) (hY𝔟 : ∀ x ∈ 𝔟, ∀ u : Y.X, x • u = 0) (hYϖ : ∀ u : Y.X, ϖ ^ c • u = 0)
    (hZ : ∀ x ∈ 𝔫, ∀ z : Z.X, x • z = 0) (j : ℕ) (u : (L.C₁ Y).X j)
    (hu : L.InE P ((L.map₁ g).f j (L.nrm Y j u))) :
    ∃ u', L.InE P (L.nrm Y j u - (L.map₁ f).f j (L.nrm X j u')) := by
  obtain ⟨u₀, h0⟩ := exists_pr_sub_map_eq_zero_of_norm L hP f g hs (fun x hx => hY𝔟 x (h𝔞𝔟 (htr hx))) hZ j u hu
  have h𝔫Y : ∀ x ∈ 𝔫, ∀ y : Y.X, x • y ∈ LinearMap.range f.1 := by
    intro x hx y
    rw [hs.2.2, LinearMap.mem_ker, map_smul, hZ x hx]
  obtain ⟨y', hy'⟩ := stepB hInv L hl hδ hPw hN hfin h𝔟m (htr.trans h𝔞𝔟) h𝔫m hFilt hc hP f hs.1 hYϖ h𝔫Y
    (coverMap Y 𝔟 hY𝔟) (coverMap_surj Y 𝔟 hY𝔟) (cover_fr Y 𝔟) (cover_kill Y 𝔟)
    (hP1 _ (fun x hx => cover_kill Y 𝔟 x (h𝔞𝔟 hx))) j _ h0
  refine ⟨u₀ + y', ?_⟩
  have e : L.nrm Y j u - (L.map₁ f).f j (L.nrm X j (u₀ + y')) =
      L.nrm Y j (u - (L.map₁ f).f j u₀) - (L.map₁ f).f j (L.nrm X j y') := by
    rw [map_add, map_add, map_sub, nrm_nat]; abel
  rw [e]; exact hy'

end ChangeOfWeight.DimensionShifting₂
end
end
section

noncomputable section
namespace ChangeOfWeight.DimensionShifting₂

variable {A K : Type} [CommRing A] [Monoid K]

def rangeSupIdealSmul {X Y : FiniteCoefficientModule A K} (f : FiniteCoefficientModule.Hom X Y) (𝔫 : Ideal A) : Submodule A Y.X := LinearMap.range f.1 ⊔ 𝔫 • ⊤

theorem rangeSupIdealSmul_stable {X Y : FiniteCoefficientModule A K} (f : FiniteCoefficientModule.Hom X Y) (𝔫 : Ideal A) :
    ∀ d, ∀ u ∈ rangeSupIdealSmul f 𝔫, Y.act d u ∈ rangeSupIdealSmul f 𝔫 := by
  intro d u hu
  obtain ⟨y, ⟨x, rfl⟩, m, hm, rfl⟩ := Submodule.mem_sup.1 hu
  rw [map_add, ← f.2]
  exact add_mem (Submodule.mem_sup_left ⟨_, rfl⟩) (Submodule.mem_sup_right (smul_stable Y 𝔫 d m hm))

theorem range_stable {X Y : FiniteCoefficientModule A K} (f : FiniteCoefficientModule.Hom X Y) : ∀ d, ∀ u ∈ LinearMap.range f.1, Y.act d u ∈ LinearMap.range f.1 := by
  rintro d _ ⟨x, rfl⟩
  exact ⟨X.act d x, f.2 d x⟩

def codRestrictHom {X Y : FiniteCoefficientModule A K} (f : FiniteCoefficientModule.Hom X Y) (S : Submodule A Y.X) (hS : ∀ d, ∀ u ∈ S, Y.act d u ∈ S)
    (h : ∀ x, f.1 x ∈ S) : FiniteCoefficientModule.Hom X (Y.sub S hS) :=
  ⟨LinearMap.codRestrict S f.1 h, fun d x => by apply Subtype.ext; exact f.2 d x⟩

theorem cor_comp {X Y : FiniteCoefficientModule A K} (f : FiniteCoefficientModule.Hom X Y) (S : Submodule A Y.X) (hS : ∀ d, ∀ u ∈ S, Y.act d u ∈ S)
    (h : ∀ x, f.1 x ∈ S) : (Y.incl S hS).1.comp (codRestrictHom f S hS h).1 = f.1 := by
  ext x; rfl

theorem ses_codRestrictHom_quoHom {X Y : FiniteCoefficientModule A K} (f : FiniteCoefficientModule.Hom X Y) (hf : Function.Injective f.1) (S : Submodule A Y.X)
    (hS : ∀ d, ∀ u ∈ S, Y.act d u ∈ S) (h : ∀ x, f.1 x ∈ S) :
    FiniteCoefficientModule.IsShortExact₂ (codRestrictHom f S hS h) (quoHom (Y.sub S hS) _ (range_stable (codRestrictHom f S hS h))) :=
  ⟨fun x y e => hf (congrArg Subtype.val e), Submodule.mkQ_surjective _, by
    show LinearMap.range (codRestrictHom f S hS h).1 = LinearMap.ker (Submodule.mkQ _)
    rw [Submodule.ker_mkQ]⟩

theorem sub_kill (Y : FiniteCoefficientModule A K) (S : Submodule A Y.X) (hS : ∀ d, ∀ u ∈ S, Y.act d u ∈ S) (x : A)
    (h : ∀ u : Y.X, x • u = 0) : ∀ u : (Y.sub S hS).X, x • u = 0 :=
  fun u => Subtype.ext (h u.1)

theorem smul_quot_rangeSupIdealSmul_eq_zero {X Y : FiniteCoefficientModule A K} (f : FiniteCoefficientModule.Hom X Y) (𝔫 : Ideal A) :
    ∀ x ∈ 𝔫, ∀ z : (quotMod Y (rangeSupIdealSmul f 𝔫) (rangeSupIdealSmul_stable f 𝔫)).X, x • z = 0 := by
  intro x hx
  show ∀ z : Y.X ⧸ rangeSupIdealSmul f 𝔫, x • z = 0
  intro z
  induction z using Submodule.Quotient.induction_on with | H y => ?_
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact Submodule.mem_sup_right (Submodule.smul_mem_smul hx trivial)

theorem pow_smul_quot_range_eq_zero {X Y : FiniteCoefficientModule A K} (f : FiniteCoefficientModule.Hom X Y) (𝔫 : Ideal A) (k : ℕ)
    (hk : ∀ x ∈ 𝔫 ^ (k + 1), ∀ y : Y.X, x • y ∈ LinearMap.range f.1)
    (h : ∀ x, f.1 x ∈ rangeSupIdealSmul f 𝔫) :
    ∀ x ∈ 𝔫 ^ k, ∀ z : (quotMod (Y.sub (rangeSupIdealSmul f 𝔫) (rangeSupIdealSmul_stable f 𝔫)) _
      (range_stable (codRestrictHom f _ (rangeSupIdealSmul_stable f 𝔫) h))).X, x • z = 0 := by
  intro x hx
  show ∀ z : (Y.sub (rangeSupIdealSmul f 𝔫) (rangeSupIdealSmul_stable f 𝔫)).X ⧸ LinearMap.range (codRestrictHom f _ (rangeSupIdealSmul_stable f 𝔫) h).1, x • z = 0
  intro z
  induction z using Submodule.Quotient.induction_on with | H y => ?_
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  have hy : x • y.1 ∈ LinearMap.range f.1 := by
    obtain ⟨_, ⟨x', rfl⟩, m, hm, e⟩ := Submodule.mem_sup.1 y.2
    rw [← e, smul_add]
    refine add_mem ⟨x • x', map_smul _ _ _⟩ ?_
    refine Submodule.smul_induction_on hm (fun r hr n _ => ?_) (fun p q hp hq => ?_)
    · rw [smul_smul]
      exact hk _ (by rw [pow_succ]; exact Ideal.mul_mem_mul hx hr) n
    · rw [smul_add]; exact add_mem hp hq
  obtain ⟨x'', hx''⟩ := hy
  exact ⟨x'', Subtype.ext hx''⟩

end ChangeOfWeight.DimensionShifting₂
end
end
section

open NormFunctor (ratioNormIdeal diamondAugmentationIdeal diamondEliminationIdeal)

noncomputable section
namespace ChangeOfWeight.DimensionShifting₂

theorem chain (hEex : T.Eex) (hInv : T.FreeCoefficientInvariantsAreNorms) {A R 𝕋 ι W K Δ Tp Gp : Type} [CommRing A] [IsLocalRing A] [CommRing R]
    [CommRing 𝕋] [Fintype ι] [Group W] [Fintype W] [MulAction W ι] [MulSemiringAction W R] [Monoid K] [Monoid Δ]
    [One Tp] [Group Gp] [DecidableEq ι] {κ : K →* Δ} {a : A →+* 𝕋} {α : 𝕋 →+* R} {l n : ℕ} {δ : ι → Rˣ}
    (L : FunctorialTaylorWilesLevel A R 𝕋 ι W K Δ Tp Gp κ a α (l ^ n) δ) {P : ι → R} {𝔞 𝔫 𝔟 : Ideal A} {ϖ : A} {v r b c : ℕ}
    (hl : l.Prime) (htr : L.tr ≤ 𝔞) (hδ : ∀ i, (δ i : R) ^ l ^ n = 1) (hPC : L.ActsThroughNilpotentCoefficients P)
    (hP1 : ∀ X : FiniteCoefficientModule A K, (∀ x ∈ 𝔞, ∀ u : X.X, x • u = 0) → ∀ i j (u : (L.C₁ X).X j), (1 + P i) ^ l ^ n • u = u)
    (hPw : ∀ (w : W) i, w • P i = P (w • i))
    (hN : ratioNormIdeal (l ^ n) δ ≤ diamondEliminationIdeal δ P) (hfin : Finite (A ⧸ 𝔟)) (h𝔞𝔟 : 𝔞 ≤ 𝔟) (h𝔟m : 𝔟 ≤ IsLocalRing.maximalIdeal A)
    (h𝔫m : 𝔫 ≤ IsLocalRing.maximalIdeal A)
    (hFilt : Nonempty (NormFunctor.Filt (𝔫.map (Ideal.Quotient.mk 𝔟)) (Ideal.Quotient.mk 𝔟 ϖ) v r b)) (hc : c + r * v ≤ b)
    (hP : ∀ i, P i ∈ 𝔫.map (α.comp a)) (k : ℕ) :
    ∀ {X Y Z : FiniteCoefficientModule A K} (f : FiniteCoefficientModule.Hom X Y) (g : FiniteCoefficientModule.Hom Y Z), FiniteCoefficientModule.IsShortExact₂ f g → (∀ x ∈ 𝔟, ∀ u : Y.X, x • u = 0) →
      (∀ u : Y.X, ϖ ^ c • u = 0) → (∀ x ∈ 𝔫 ^ k, ∀ z : Z.X, x • z = 0) → ∀ j (u : (L.C₁ Y).X j),
      L.InE P ((L.map₁ g).f j (L.nrm Y j u)) → ∃ u', L.InE P (L.nrm Y j u - (L.map₁ f).f j (L.nrm X j u')) := by
  induction k with
  | zero =>
    intro X Y Z f g hs hY𝔟 hYϖ hZ j u hu
    refine reduced hInv L hl htr hδ hP1 hPw hN hfin h𝔞𝔟 h𝔟m h𝔫m hFilt hc hP f g hs hY𝔟 hYϖ ?_ j u hu
    intro x _ z
    have hz : z = 0 := by simpa using hZ 1 (by simp) z
    rw [hz, smul_zero]
  | succ k ih =>
    intro X Y Z f g hs hY𝔟 hYϖ hZ j u hu
    have hS := rangeSupIdealSmul_stable f 𝔫
    have hfS : ∀ x, f.1 x ∈ rangeSupIdealSmul f 𝔫 := fun x => Submodule.mem_sup_left ⟨x, rfl⟩
    have hY𝔞 : ∀ x ∈ 𝔞, ∀ w : Y.X, x • w = 0 := fun x hx => hY𝔟 x (h𝔞𝔟 hx)
    have hk' : ∀ x ∈ 𝔫 ^ (k + 1), ∀ y : Y.X, x • y ∈ LinearMap.range f.1 := by
      intro x hx y
      rw [hs.2.2, LinearMap.mem_ker, map_smul, hZ x hx]
    obtain ⟨x₀, hx₀⟩ := (hEex A R 𝕋 ι W K Δ Tp Gp κ a α l n δ L P 𝔞 hl htr hδ hPC hP1 f g hs hY𝔞 j).2 _ hu
    have s1 := ses_incl_quoHom Y _ hS
    have hE1 := (hEex A R 𝕋 ι W K Δ Tp Gp κ a α l n δ L P 𝔞 hl htr hδ hPC hP1 _ _ s1 hY𝔞 j).1
    have hq0 : ∀ x, (L.map₁ (quoHom Y _ hS)).f j ((L.map₁ f).f j x) = 0 := by
      intro x
      rw [← L.comp₁]
      exact map_zero' L _ (LinearMap.ext fun x' => (Submodule.Quotient.mk_eq_zero _).2 (hfS x')) j x
    have hqu : L.InE P ((L.map₁ (quoHom Y _ hS)).f j (L.nrm Y j u)) := by
      have e : L.nrm Y j u = (L.nrm Y j u - (L.map₁ f).f j x₀) + (L.map₁ f).f j x₀ := by abel
      rw [e, map_add, hq0, add_zero]
      exact map_ideal _ _ hx₀
    obtain ⟨y₁, hy₁⟩ := reduced hInv L hl htr hδ hP1 hPw hN hfin h𝔞𝔟 h𝔟m h𝔫m hFilt hc hP _ _ s1 hY𝔟 hYϖ
      (smul_quot_rangeSupIdealSmul_eq_zero f 𝔫) j u hqu
    have hfc : ∀ x, (L.map₁ (Y.incl _ hS)).f j ((L.map₁ (codRestrictHom f _ hS hfS)).f j x) = (L.map₁ f).f j x := by
      intro x
      rw [← L.comp₁]
      exact map_congr L _ _ (cor_comp f _ hS hfS) j x
    have h2 : L.InE P (L.nrm _ j y₁ - (L.map₁ (codRestrictHom f _ hS hfS)).f j x₀) := by
      refine hE1 _ ?_
      rw [map_sub, hfc]
      have e : (L.map₁ (Y.incl _ hS)).f j (L.nrm _ j y₁) - (L.map₁ f).f j x₀ =
          (L.nrm Y j u - (L.map₁ f).f j x₀) - (L.nrm Y j u - (L.map₁ (Y.incl _ hS)).f j (L.nrm _ j y₁)) := by abel
      rw [e]
      unfold FunctorialTaylorWilesLevel.InE at *
      exact sub_mem hx₀ hy₁
    have s2 := ses_codRestrictHom_quoHom f hs.1 _ hS hfS
    have hq2 : ∀ x, (L.map₁ (quoHom _ _ (range_stable (codRestrictHom f _ hS hfS)))).f j
        ((L.map₁ (codRestrictHom f _ hS hfS)).f j x) = 0 := by
      intro x
      rw [← L.comp₁]
      exact map_zero' L _ (LinearMap.ext fun x' => (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self _ x')) j x
    have hu2 : L.InE P ((L.map₁ (quoHom _ _ (range_stable (codRestrictHom f _ hS hfS)))).f j (L.nrm _ j y₁)) := by
      have e : L.nrm _ j y₁ = (L.nrm _ j y₁ - (L.map₁ (codRestrictHom f _ hS hfS)).f j x₀) + (L.map₁ (codRestrictHom f _ hS hfS)).f j x₀ := by
        abel
      rw [e, map_add, hq2, add_zero]
      exact map_ideal _ _ h2
    obtain ⟨u', hu'⟩ := ih (codRestrictHom f _ hS hfS) _ s2 (fun x hx => sub_kill Y _ hS x (hY𝔟 x hx))
      (sub_kill Y _ hS _ hYϖ) (pow_smul_quot_range_eq_zero f 𝔫 k hk' hfS) j y₁ hu2
    refine ⟨u', ?_⟩
    have e : L.nrm Y j u - (L.map₁ f).f j (L.nrm X j u') =
        (L.nrm Y j u - (L.map₁ (Y.incl _ hS)).f j (L.nrm _ j y₁)) +
          (L.map₁ (Y.incl _ hS)).f j (L.nrm _ j y₁ - (L.map₁ (codRestrictHom f _ hS hfS)).f j (L.nrm X j u')) := by
      rw [map_sub, hfc]; abel
    rw [e]
    unfold FunctorialTaylorWilesLevel.InE at *
    exact add_mem hy₁ (map_ideal _ _ hu')

end ChangeOfWeight.DimensionShifting₂
end
end
section

noncomputable section
namespace ChangeOfWeight

theorem DimensionShifting₂.filt_nil {A : Type} [CommRing A] {𝔫 𝔟 : Ideal A} {ϖ : A} {v r b : ℕ}
    (Φ : NormFunctor.Filt (𝔫.map (Ideal.Quotient.mk 𝔟)) (Ideal.Quotient.mk 𝔟 ϖ) v r b) : ∀ x ∈ 𝔫 ^ r, x ∈ 𝔟 := by
  have key : ∀ i, i ≤ r → (𝔫.map (Ideal.Quotient.mk 𝔟)) ^ i ≤ Φ.F i := by
    intro i
    induction i with
    | zero => intro _; rw [pow_zero, Φ.top, Ideal.one_eq_top]
    | succ i ih =>
      intro hi
      rw [pow_succ]
      refine (Ideal.mul_mono_left (ih (by omega))).trans ?_
      rw [Φ.step i (by omega), Ideal.sup_mul]
      refine sup_le Ideal.mul_le_left ?_
      rw [Ideal.span_singleton_mul_le_iff]
      exact fun z hz => Φ.mul i (by omega) z hz
  intro x hx
  have h1 : Ideal.Quotient.mk 𝔟 x ∈ (𝔫.map (Ideal.Quotient.mk 𝔟)) ^ r := by
    rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hx
  have h2 := key r le_rfl h1
  rw [Φ.bot, Ideal.mem_bot] at h2
  exact Ideal.Quotient.eq_zero_iff_mem.1 h2

theorem dexHolds : T.Dex := by
  intro A R 𝕋 ι W K Δ Tp Gp _ _ _ _ _ _ _ _ _ _ _ _ _ _ κ a α l n δ L P 𝔞 𝔫 𝔟 ϖ v r b c hl hEex hInv htr hδ hPC
    hP1 hPw hN hfin h𝔞𝔟 h𝔟m h𝔫m hFilt hc hP X Y Z f g hs hY𝔟 hYϖ j u hu
  obtain ⟨Φ⟩ := hFilt
  refine DimensionShifting₂.chain hEex hInv L hl htr hδ hPC hP1 hPw hN hfin h𝔞𝔟 h𝔟m h𝔫m ⟨Φ⟩ hc hP r f g hs hY𝔟 hYϖ ?_ j u hu
  intro x hx z
  obtain ⟨y, rfl⟩ := hs.2.1 z
  rw [← map_smul, hY𝔟 x (DimensionShifting₂.filt_nil Φ x hx) y, map_zero]

end ChangeOfWeight
end
end
section

namespace ChangeOfWeight.CommutingOperatorCoinvariants

section
variable {A R 𝕋 ι W K Δ Tp Gp : Type} [CommRing A] [CommRing R] [CommRing 𝕋] [Fintype ι] [Group W] [Fintype W]
  [MulAction W ι] [MulSemiringAction W R] [Monoid K] [Monoid Δ] [One Tp] [Group Gp] [DecidableEq ι] {κ : K →* Δ} {a : A →+* 𝕋}
  {α : 𝕋 →+* R} {M : ℕ} {δ : ι → Rˣ} (L : FunctorialTaylorWilesLevel A R 𝕋 ι W K Δ Tp Gp κ a α M δ)

theorem map_zero_hom {X Y : FiniteCoefficientModule A K} (h : FiniteCoefficientModule.Hom X Y) (hz : h.1 = 0) (j : ℕ) (v : (L.C₁ X).X j) :
    (L.map₁ h).f j v = 0 := by
  have key : ∀ p q : FiniteCoefficientModule.Hom X Y, p.1 = q.1 → (L.map₁ p).f j v = (L.map₁ q).f j v := by
    intro p q hpq
    rw [Subtype.ext hpq]
  have e := L.add₁ h h j v
  rw [key ⟨h.1 + h.1, fun d v => by simp [h.2]⟩ h (by show h.1 + h.1 = h.1; rw [hz, add_zero])] at e
  simpa using e

theorem smul_kill {X : FiniteCoefficientModule A K} (x : A) (hx : ∀ v : X.X, x • v = 0) (j : ℕ) (v : (L.C₁ X).X j) :
    α (a x) • v = 0 := by
  rw [← L.smul₁ X x j v]
  exact map_zero_hom L _ (LinearMap.ext fun v => by simp [hx]) j v

theorem pcoef_kill {h : ℕ} {η : Fin h → A} {c : ι → Fin h → R} {P : ι → R}
    (hP : ∀ i, P i = ∑ b, c i b * α (a (η b))) {X : FiniteCoefficientModule A K}
    (hX : ∀ v : X.X, ∀ x ∈ Ideal.span (Set.range η), x • v = 0) (i : ι) (j : ℕ) (v : (L.C₁ X).X j) :
    P i • v = 0 := by
  rw [hP, Finset.sum_smul]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [mul_smul, smul_kill L (η b) (fun u => hX u _ (Ideal.subset_span ⟨b, rfl⟩)) j v, smul_zero]

end

section
variable {R : Type} [CommRing R] {V : Type} [AddCommGroup V] [Module R V]

theorem pow_fix {y : R} {v : V} (hy : y • v = v) (k : ℕ) : y ^ k • v = v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_smul, hy, ih]

theorem act_rel (d u : R) (m : ℕ) (v : V) (hu : u ^ (m + 1) • v = v) :
    (d * u ^ m - 1) • (u • v) = (d - u) • v := by
  rw [sub_smul, sub_smul, one_smul, smul_smul, mul_assoc, ← pow_succ, mul_smul, hu]

theorem sub_smul_pow_smul_eq (d u : R) (m : ℕ) (v : V) (hu : u ^ (m + 1) • v = v) :
    (d - u) • (u ^ m • v) = (d * u ^ m - 1) • v := by
  rw [sub_smul, sub_smul, one_smul, smul_smul, smul_smul, ← pow_succ', hu]

variable {ι : Type} [Fintype ι]

theorem elim_iff (δ P : ι → R) (m : ℕ) (hu : ∀ i (v : V), (1 + P i) ^ (m + 1) • v = v) (v : V) :
    v ∈ (Ideal.span (Set.range fun i => δ i - 1 - P i) • ⊤ : Submodule R V) ↔
      memAugmentationSpan (fun i => δ i * (1 + P i) ^ m) Finset.univ v := by
  constructor
  · intro hv
    refine Submodule.smul_induction_on hv (fun r hr y _ => ?_) (fun x y hx hy => memAugmentationSpan_add hx hy)
    obtain ⟨c, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hr
    refine ⟨fun i => (1 + P i) • c i • y, ?_⟩
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [act_rel _ _ m _ (hu i _), sub_add_eq_sub_sub, smul_smul]
    congr 1
    ring
  · rintro ⟨b, rfl⟩
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [← sub_smul_pow_smul_eq _ _ m _ (hu i _), sub_add_eq_sub_sub]
    exact Submodule.smul_mem_smul (Ideal.subset_span ⟨i, rfl⟩) trivial

end
end ChangeOfWeight.CommutingOperatorCoinvariants
end
section

namespace ChangeOfWeight.CommutingOperatorCoinvariants

section
variable {A : Type} [CommRing A] {K : Type} [Monoid K]

def stableQuotientModule (X : FiniteCoefficientModule A K) (N : Submodule A X.X) (hN : ∀ d, ∀ v ∈ N, X.act d v ∈ N) : FiniteCoefficientModule A K where
  X := X.X ⧸ N
  fin := by have := X.fin; exact Finite.of_surjective _ (Submodule.mkQ_surjective N)
  act := { toFun := fun d => Submodule.mapQ N N (X.act d) fun v hv => hN d v hv
           map_one' := by ext v; simp
           map_mul' := fun d d' => by ext v; simp }

def stableQuotientProj (X : FiniteCoefficientModule A K) (N : Submodule A X.X) (hN : ∀ d, ∀ v ∈ N, X.act d v ∈ N) :
    FiniteCoefficientModule.Hom X (stableQuotientModule X N hN) := ⟨N.mkQ, fun _ _ => rfl⟩

theorem ses_incl_stableQuotientProj (X : FiniteCoefficientModule A K) (N : Submodule A X.X) (hN : ∀ d, ∀ v ∈ N, X.act d v ∈ N) :
    FiniteCoefficientModule.IsShortExact₂ (X.incl N hN) (stableQuotientProj X N hN) := by
  refine ⟨Subtype.val_injective, Submodule.mkQ_surjective N, ?_⟩
  show LinearMap.range N.subtype = LinearMap.ker N.mkQ
  rw [Submodule.range_subtype, Submodule.ker_mkQ]

theorem smul_top_stable (X : FiniteCoefficientModule A K) (I : Ideal A) :
    ∀ d, ∀ v ∈ (I • ⊤ : Submodule A X.X), X.act d v ∈ (I • ⊤ : Submodule A X.X) := by
  intro d v hv
  refine Submodule.smul_induction_on hv (fun r hr m _ => ?_) (fun x y hx hy => ?_)
  · rw [LinearMap.map_smul]
    exact Submodule.smul_mem_smul hr trivial
  · rw [map_add]
    exact add_mem hx hy

theorem kill_sub_pow (X : FiniteCoefficientModule A K) (I : Ideal A) (k : ℕ)
    (hX : ∀ v : X.X, ∀ x ∈ I ^ (k + 1), x • v = 0) :
    ∀ v ∈ (I ^ k • ⊤ : Submodule A X.X), ∀ x ∈ I, x • v = 0 := by
  intro v hv x hx
  refine Submodule.smul_induction_on hv (fun r hr m _ => ?_) (fun y z hy hz => ?_)
  · rw [smul_smul]
    exact hX m _ (by rw [pow_succ']; exact Ideal.mul_mem_mul hx hr)
  · rw [smul_add, hy, hz, add_zero]

theorem sub_kill (X : FiniteCoefficientModule A K) (I : Ideal A) (k : ℕ) (hX : ∀ v : X.X, ∀ x ∈ I ^ (k + 1), x • v = 0) :
    ∀ v : (I ^ k • ⊤ : Submodule A X.X), ∀ x ∈ I, x • v = 0 :=
  fun v x hx => Subtype.ext (kill_sub_pow X I k hX v.1 v.2 x hx)

theorem quo_kill (X : FiniteCoefficientModule A K) (N : Submodule A X.X) (x : A) (hx : ∀ v : X.X, x • v ∈ N) :
    ∀ v : X.X ⧸ N, x • v = 0 := by
  intro v
  induction v using Submodule.Quotient.induction_on with
  | _ v =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact hx v

end

section
variable {A R 𝕋 ι W K Δ Tp Gp : Type} [CommRing A] [CommRing R] [CommRing 𝕋] [Fintype ι] [Group W] [Fintype W]
  [MulAction W ι] [MulSemiringAction W R] [Monoid K] [Monoid Δ] [One Tp] [Group Gp] [DecidableEq ι] {κ : K →* Δ} {a : A →+* 𝕋}
  {α : 𝕋 →+* R} {M : ℕ} {δ : ι → Rˣ} (L : FunctorialTaylorWilesLevel A R 𝕋 ι W K Δ Tp Gp κ a α M δ)

theorem base_good [NeZero M] {h : ℕ} {η : Fin h → A} {c : ι → Fin h → R} {P : ι → R}
    (hP : ∀ i, P i = ∑ b, c i b * α (a (η b))) (m : ℕ) {X : FiniteCoefficientModule A K}
    (hX : ∀ v : X.X, ∀ x ∈ Ideal.span (Set.range η), x • v = 0) (j : ℕ) :
    firstHomologyVanishesAll (fun i => (δ i : R) * (1 + P i) ^ m) M ((L.C₁ X).X j) := by
  obtain ⟨Y, _, i, r, hri, hi, hr⟩ := L.coind X j
  refine coind_good _ (fun k => (δ k : R)) i r hri hi hr fun k v => ?_
  have h1 : (1 + P k) • v = v := by rw [add_smul, one_smul, pcoef_kill L hP hX k j v, add_zero]
  rw [mul_smul, pow_fix h1]

theorem mul_one_add_pow_pow_smul_eq_self {P : ι → R} {m : ℕ} (hδ : ∀ i, (δ i : R) ^ M = 1) {V : Type} [AddCommGroup V]
    [Module R V] (hu : ∀ i (v : V), (1 + P i) ^ M • v = v) (i : ι) (v : V) :
    (fun i => (δ i : R) * (1 + P i) ^ m) i ^ M • v = v := by
  show ((δ i : R) * (1 + P i) ^ m) ^ M • v = v
  rw [mul_pow, hδ, one_mul, ← pow_mul, mul_comm, pow_mul, pow_fix (hu i v)]

end
end ChangeOfWeight.CommutingOperatorCoinvariants
end
section

namespace ChangeOfWeight.CommutingOperatorCoinvariants

section
variable {A R 𝕋 ι W K Δ Tp Gp : Type} [CommRing A] [CommRing R] [CommRing 𝕋] [Fintype ι] [Group W] [Fintype W]
  [MulAction W ι] [MulSemiringAction W R] [Monoid K] [Monoid Δ] [One Tp] [Group Gp] [DecidableEq ι] {κ : K →* Δ} {a : A →+* 𝕋}
  {α : 𝕋 →+* R} {M : ℕ} {δ : ι → Rˣ} (L : FunctorialTaylorWilesLevel A R 𝕋 ι W K Δ Tp Gp κ a α M δ)

theorem all_good [NeZero M] {h : ℕ} {η : Fin h → A} {c : ι → Fin h → R} {P : ι → R}
    (hP : ∀ i, P i = ∑ b, c i b * α (a (η b))) (m : ℕ) (hδ : ∀ i, (δ i : R) ^ M = 1) (𝔞 : Ideal A) (htr : L.tr ≤ 𝔞)
    (hu : ∀ X : FiniteCoefficientModule A K, (∀ x ∈ 𝔞, ∀ v : X.X, x • v = 0) → ∀ i j (v : (L.C₁ X).X j), (1 + P i) ^ M • v = v)
    (k : ℕ) : ∀ X : FiniteCoefficientModule A K, (∀ x ∈ 𝔞, ∀ v : X.X, x • v = 0) →
      (∀ v : X.X, ∀ x ∈ Ideal.span (Set.range η) ^ k, x • v = 0) → ∀ j,
      firstHomologyVanishesAll (fun i => (δ i : R) * (1 + P i) ^ m) M ((L.C₁ X).X j) := by
  induction k with
  | zero =>
    intro X _ hX j
    refine base_good L hP m (fun v x _ => ?_) j
    have : v = 0 := by
      rw [← one_smul A v]
      exact hX v 1 (by simp)
    rw [this, smul_zero]
  | succ k ih =>
    intro X h𝔞 hX j
    have hN := smul_top_stable X (Ideal.span (Set.range η) ^ k)
    obtain ⟨hf, hg, hfg⟩ := L.exact₁ _ _ (ses_incl_stableQuotientProj X _ hN) (fun x hx v => h𝔞 x (htr hx) v) j
    refine good_ext ((L.map₁ (X.incl _ hN)).f j) ((L.map₁ (stableQuotientProj X _ hN)).f j) hf hg
      (fun x => by rw [← LinearMap.mem_ker, ← hfg]; exact LinearMap.mem_range_self _ x)
      (fun y hy => by rw [← LinearMap.mem_ker, ← hfg] at hy; exact hy)
      (mul_one_add_pow_pow_smul_eq_self hδ (hu X h𝔞 · j)) ?_ ?_
    · exact base_good L hP m (X := X.sub _ hN) (sub_kill X _ k hX) j
    · refine ih (stableQuotientModule X _ hN) (fun x hx => quo_kill X _ x fun v => by rw [h𝔞 x hx v]; exact zero_mem _)
        (fun v x hx => quo_kill X _ x (fun _ => Submodule.smul_mem_smul hx Submodule.mem_top) v) j

end
end ChangeOfWeight.CommutingOperatorCoinvariants
end
section

open NormFunctor (diamondEliminationIdeal)

namespace ChangeOfWeight

theorem eexHolds : T.Eex := by
  intro A R 𝕋 ι W K Δ Tp Gp _ _ _ _ _ _ _ _ _ _ _ _ _ κ a α l n δ L P 𝔞 hl htr hδ hPC hu X Y Z f g hses hY j
  have : NeZero (l ^ n) := ⟨pow_ne_zero _ hl.ne_zero⟩
  obtain ⟨h, η, c, hP, hnil⟩ := hPC
  obtain ⟨hf, hg, hfg⟩ := L.exact₁ f g hses (fun x hx v => hY x (htr hx) v) j
  have hgf : ∀ x, (L.map₁ g).f j ((L.map₁ f).f j x) = 0 := fun x => by
    rw [← LinearMap.mem_ker, ← hfg]
    exact LinearMap.mem_range_self _ x
  have hex : ∀ y, (L.map₁ g).f j y = 0 → ∃ x, (L.map₁ f).f j x = y := fun y hy => by
    rw [← LinearMap.mem_ker, ← hfg] at hy
    exact hy
  have hZ : ∀ x ∈ 𝔞, ∀ v : Z.X, x • v = 0 := by
    intro x hx v
    obtain ⟨y, rfl⟩ := hses.2.1 v
    rw [← map_smul, hY x hx y, map_zero]
  have hX : ∀ x ∈ 𝔞, ∀ v : X.X, x • v = 0 := by
    intro x hx v
    apply hses.1
    rw [map_smul, hY x hx, map_zero]
  have hm : l ^ n - 1 + 1 = l ^ n := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ hl.ne_zero))
  have hu' : ∀ X' : FiniteCoefficientModule A K, (∀ x ∈ 𝔞, ∀ v : X'.X, x • v = 0) → ∀ i j (v : (L.C₁ X').X j),
      (1 + P i) ^ (l ^ n - 1 + 1) • v = v := by
    rw [hm]
    exact hu
  have eY := fun v => CommutingOperatorCoinvariants.elim_iff (V := (L.C₁ Y).X j) (fun i => (δ i : R)) P (l ^ n - 1) (hu' Y hY · j) v
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · obtain ⟨k, hk⟩ := hnil Z
    have hG := CommutingOperatorCoinvariants.all_good L hP (l ^ n - 1) hδ 𝔞 htr hu k Z hZ hk j
    have hinj := CommutingOperatorCoinvariants.inj_all _ _ hf hg hgf hex (CommutingOperatorCoinvariants.mul_one_add_pow_pow_smul_eq_self hδ (hu Y hY · j)) hG Finset.univ v
    exact (CommutingOperatorCoinvariants.elim_iff (V := (L.C₁ X).X j) (fun i => (δ i : R)) P (l ^ n - 1) (hu' X hX · j) v).2
      (hinj ((eY _).1 hv))
  · have hv' := (CommutingOperatorCoinvariants.elim_iff (V := (L.C₁ Z).X j) (fun i => (δ i : R)) P (l ^ n - 1) (hu' Z hZ · j) _).1 hv
    obtain ⟨w, hw, hgw⟩ := CommutingOperatorCoinvariants.memAugmentationSpan_lift _ hg hv'
    obtain ⟨u, hu2⟩ := hex (v - w) (by rw [map_sub, hgw, sub_self])
    refine ⟨u, (eY _).2 ?_⟩
    rw [hu2, sub_sub_cancel]
    exact hw

end ChangeOfWeight
end
