import Gln.Reciprocity.RegularWeight.Families.Classicality.StrictMapsAndIsogenies
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.CoefficientFunctor
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.KernelTower
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.MultiplicationCone
import Gln.Reciprocity.RegularWeight.Families.Classicality.SupportPoints
section

open ChangeOfWeight

noncomputable section
namespace Classicality
namespace IsogenyOfKilledKernel
variable {T : Type} [CommRing T] (b : T)
variable {M N P Q : Type} [AddCommGroup M] [Module T M] [AddCommGroup N] [Module T N] [AddCommGroup P] [Module T P]
  [AddCommGroup Q] [Module T Q]

def psiOf (g : M →ₗ[T] N) (a c : ℕ) (ha : ∀ x, g x = 0 → b ^ a • x = 0) (hc : ∀ y, ∃ x, g x = b ^ c • y) :
    N →ₗ[T] M where
  toFun y := b ^ a • (hc y).choose
  map_add' y y' := by
    have h1 := (hc y).choose_spec
    have h2 := (hc y').choose_spec
    have h3 := (hc (y + y')).choose_spec
    have : g ((hc (y + y')).choose - (hc y).choose - (hc y').choose) = 0 := by
      rw [map_sub, map_sub, h1, h2, h3, smul_add]; abel
    have h4 := ha _ this
    rw [smul_sub, smul_sub, sub_sub, sub_eq_zero] at h4
    rw [h4]
  map_smul' r y := by
    have h1 := (hc y).choose_spec
    have h3 := (hc (r • y)).choose_spec
    have : g ((hc (r • y)).choose - r • (hc y).choose) = 0 := by
      rw [map_sub, map_smul, h1, h3, smul_comm, sub_self]
    have h4 := ha _ this
    rw [smul_sub, sub_eq_zero] at h4
    rw [h4, RingHom.id_apply, smul_comm]

theorem isogOf (g : M →ₗ[T] N) (a c : ℕ) (ha : ∀ x, g x = 0 → b ^ a • x = 0) (hc : ∀ y, ∃ x, g x = b ^ c • y) :
    Isog b M N := by
  refine ⟨a + c, g, psiOf b g a c ha hc, fun x => ?_, fun y => ?_⟩
  · have h1 := (hc (g x)).choose_spec
    have : g ((hc (g x)).choose - b ^ c • x) = 0 := by rw [map_sub, map_smul, h1, sub_self]
    have h4 := ha _ this
    rw [smul_sub, sub_eq_zero] at h4
    show b ^ a • (hc (g x)).choose = _
    rw [h4, smul_smul, pow_add]
  · show g (b ^ a • (hc y).choose) = _
    rw [map_smul, (hc y).choose_spec, smul_smul, pow_add]

theorem isogSymm (h : Isog b M N) : Isog b N M := by
  obtain ⟨e, φ, ψ, h1, h2⟩ := h
  exact ⟨e, ψ, φ, h2, h1⟩

theorem isogRefl : Isog b M M := ⟨0, LinearMap.id, LinearMap.id, fun x => by simp, fun y => by simp⟩

theorem isogTrans (h : Isog b M N) (h' : Isog b N P) : Isog b M P := by
  obtain ⟨e, φ, ψ, h1, h2⟩ := h
  obtain ⟨e', φ', ψ', h1', h2'⟩ := h'
  refine ⟨e + e', φ' ∘ₗ φ, ψ ∘ₗ ψ', fun x => ?_, fun y => ?_⟩
  · simp only [LinearMap.comp_apply, h1', map_smul, h1, smul_smul, pow_add, mul_comm]
  · simp only [LinearMap.comp_apply, h2, map_smul, h2', smul_smul, pow_add]

theorem isogMul (h : Isog b M N) (b' : T) : Isog (b * b') M N := by
  obtain ⟨e, φ, ψ, h1, h2⟩ := h
  refine ⟨e, φ, b' ^ e • ψ, fun x => ?_, fun y => ?_⟩
  · simp only [LinearMap.smul_apply, h1, smul_smul, mul_pow, mul_comm]
  · simp only [LinearMap.smul_apply, map_smul, h2, smul_smul, mul_pow, mul_comm]

theorem isogOfLin (e : M ≃ₗ[T] N) : Isog b M N :=
  ⟨0, e.toLinearMap, e.symm.toLinearMap, fun x => by simp, fun y => by simp⟩

theorem pow_smul_eq_zero_of_isogenous (h : Isog b M N) (e : ℕ) (hN : ∀ y : N, b ^ e • y = 0) : ∃ e' : ℕ, ∀ x : M, b ^ e' • x = 0 := by
  obtain ⟨k, φ, ψ, h1, -⟩ := h
  refine ⟨k + e, fun x => ?_⟩
  rw [pow_add, mul_comm, ← smul_smul, ← h1, ← map_smul, hN, map_zero]

theorem pow_smul_ker_eq_zero_of_exact (u : P →ₗ[T] M) (v : M →ₗ[T] N) (h : LinearMap.range u = LinearMap.ker v) (a : ℕ)
    (hP : ∀ z : P, b ^ a • z = 0) : ∀ x, v x = 0 → b ^ a • x = 0 := fun x hx => by
  have : x ∈ LinearMap.ker v := hx
  rw [← h] at this
  obtain ⟨z, rfl⟩ := this
  rw [← map_smul, hP, map_zero]

theorem exists_eq_pow_smul_of_exact (v : M →ₗ[T] N) (w : N →ₗ[T] P) (h : LinearMap.range v = LinearMap.ker w) (c : ℕ)
    (hP : ∀ z : P, b ^ c • z = 0) : ∀ y, ∃ x, v x = b ^ c • y := fun y => by
  have : b ^ c • y ∈ LinearMap.ker w := by rw [LinearMap.mem_ker, map_smul, hP]
  rw [← h] at this
  exact this

theorem pow_add_smul_eq_zero_of_exact (v : M →ₗ[T] N) (w : N →ₗ[T] P) (h : LinearMap.range v = LinearMap.ker w) (a c : ℕ)
    (hM : ∀ z : M, b ^ a • z = 0) (hP : ∀ z : P, b ^ c • z = 0) : ∀ y : N, b ^ (a + c) • y = 0 := fun y => by
  obtain ⟨x, hx⟩ := exists_eq_pow_smul_of_exact b v w h c hP y
  rw [pow_add, ← smul_smul, ← hx, ← map_smul, hM, map_zero]

theorem pow_smul_eq_zero_of_injective (v : M →ₗ[T] N) (hv : Function.Injective v) (c : ℕ) (hN : ∀ z : N, b ^ c • z = 0) :
    ∀ x : M, b ^ c • x = 0 := fun x => hv (by rw [map_smul, hN, map_zero])

theorem injKer (v : M →ₗ[T] N) (hv : Function.Injective v) : ∀ x, v x = 0 → b ^ 0 • x = 0 := fun x hx => by
  rw [pow_zero, one_smul]; exact hv (by rw [hx, map_zero])
end IsogenyOfKilledKernel
end Classicality
end
end
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace ConeFiniteExactness

section fin
variable {S : Type} [CommRing S] {C₁ C₂ C₃ : NonnegCochainComplex S} (f : NonnegCochainMap C₁ C₂) (g : NonnegCochainMap C₂ C₃)
  (hs : ∀ j, Function.Injective (f.f j) ∧ Function.Surjective (g.f j) ∧ LinearMap.range (f.f j) = LinearMap.ker (g.f j))
include hs

theorem finMid (j : ℕ) [Finite (C₁.H j)] [Finite (C₃.H j)] :
    Finite (C₂.H j) ∧ Nat.card (C₂.H j) ≤ Nat.card (C₁.H j) * Nat.card (C₃.H j) := by
  obtain ⟨δ, h, -⟩ := ChangeOfWeight.snake_lemma_holds S
  exact MultiplicationConeFiniteness.finExt (g.hmap j) (f.hmap j) ((h C₁ C₂ C₃ f g hs).2 j).1

theorem finRight (j : ℕ) [Finite (C₂.H j)] [Finite (C₁.H (j + 1))] :
    Finite (C₃.H j) ∧ Nat.card (C₃.H j) ≤ Nat.card (C₂.H j) * Nat.card (C₁.H (j + 1)) := by
  obtain ⟨δ, h, -⟩ := ChangeOfWeight.snake_lemma_holds S
  exact MultiplicationConeFiniteness.finExt (δ f g j) (g.hmap j) ((h C₁ C₂ C₃ f g hs).2 j).2.1

theorem finLeft0 [Finite (C₂.H 0)] : Finite (C₁.H 0) ∧ Nat.card (C₁.H 0) ≤ Nat.card (C₂.H 0) := by
  obtain ⟨δ, h, -⟩ := ChangeOfWeight.snake_lemma_holds S
  have hi := (h C₁ C₂ C₃ f g hs).1
  exact ⟨Finite.of_injective _ hi, Nat.card_le_card_of_injective _ hi⟩

theorem finLeft (j : ℕ) [Finite (C₃.H j)] [Finite (C₂.H (j + 1))] :
    Finite (C₁.H (j + 1)) ∧ Nat.card (C₁.H (j + 1)) ≤ Nat.card (C₃.H j) * Nat.card (C₂.H (j + 1)) := by
  obtain ⟨δ, h, -⟩ := ChangeOfWeight.snake_lemma_holds S
  exact MultiplicationConeFiniteness.finExt (f.hmap (j + 1)) (δ f g j) ((h C₁ C₂ C₃ f g hs).2 j).2.2

theorem subMid (j : ℕ) [s1 : Subsingleton (C₁.H j)] [s3 : Subsingleton (C₃.H j)] : Subsingleton (C₂.H j) := by
  obtain ⟨δ, h, -⟩ := ChangeOfWeight.snake_lemma_holds S
  have e := ((h C₁ C₂ C₃ f g hs).2 j).1
  have key : ∀ z : C₂.H j, z = 0 := fun z => by
    have hz : z ∈ LinearMap.ker (g.hmap j) := LinearMap.mem_ker.mpr (Subsingleton.elim _ _)
    rw [← e] at hz
    obtain ⟨w, rfl⟩ := hz
    rw [Subsingleton.elim w 0, map_zero]
  exact ⟨fun x y => by rw [key x, key y]⟩
end fin

section cone
variable {S : Type} [CommRing S] {C C' C'' : NonnegCochainComplex S} {φ : NonnegCochainMap C C} {φ' : NonnegCochainMap C' C'} {φ'' : NonnegCochainMap C'' C''}

theorem coneInj (f : NonnegCochainMap C C') (hf : ∀ j v, f.f j (φ.f j v) = φ'.f j (f.f j v)) (hi : ∀ j, Function.Injective (f.f j))
    (j : ℕ) : Function.Injective ((NonnegCochainMap.coneMap f hf).f j) := by
  intro v v' h
  obtain ⟨a, b⟩ := v
  obtain ⟨a', b'⟩ := v'
  have h1 : f.f j a = f.f j a' := congrArg Prod.fst h
  have h2 : f.shF j b = f.shF j b' := congrArg Prod.snd h
  refine Prod.ext (hi j h1) ?_
  cases j with
  | zero => exact Subsingleton.elim (α := PUnit) _ _
  | succ k => exact hi k h2

theorem coneKer (f : NonnegCochainMap C C') (hf : ∀ j v, f.f j (φ.f j v) = φ'.f j (f.f j v)) (g : NonnegCochainMap C' C'')
    (hg : ∀ j v, g.f j (φ'.f j v) = φ''.f j (g.f j v)) (he : ∀ j, LinearMap.range (f.f j) = LinearMap.ker (g.f j))
    (j : ℕ) (v : (C'.cone φ').X j) (hv : (NonnegCochainMap.coneMap g hg).f j v = 0) : ∃ w, (NonnegCochainMap.coneMap f hf).f j w = v := by
  obtain ⟨a, b⟩ := v
  have h1 : g.f j a = 0 := congrArg Prod.fst hv
  have h2 : g.shF j b = 0 := congrArg Prod.snd hv
  have ha : a ∈ LinearMap.range (f.f j) := by rw [he j]; exact h1
  obtain ⟨w₁, hw₁⟩ := ha
  cases j with
  | zero => exact ⟨(w₁, PUnit.unit), Prod.ext hw₁ (Subsingleton.elim (α := PUnit) _ _)⟩
  | succ k =>
    have hb : b ∈ LinearMap.range (f.f k) := by rw [he k]; exact h2
    obtain ⟨w₂, hw₂⟩ := hb
    exact ⟨(w₁, w₂), Prod.ext hw₁ hw₂⟩
end cone

end ConeFiniteExactness
end Classicality
end
end
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace ConeLongExactSequence
variable {R : ℕ → Type} [∀ n, CommRing (R n)] (U : Ultrafilter ℕ) {T₁ T₂ T₃ : ComplexTower₂ R} (f : StrictTowerHom T₁ T₂) (g : StrictTowerHom T₂ T₃)

theorem towerSes_of_strictShortExact (h : StrictShortExact U f g) : ComplexTower₂.Ses U f.hom g.hom where
  cf := tendsto_id
  cg := tendsto_id
  zero i := (h i).mono fun n hn j v => by
    have : (f.f n i).f j v ∈ LinearMap.ker ((g.f n i).f j) := by rw [← (hn j).2.2]; exact ⟨v, rfl⟩
    exact this
  surj i := (h i).mono fun n hn j => (hn j).2.1
  mid i := ⟨i, le_refl i, (h i).mono fun n hn j v hv => by
    have : v ∈ LinearMap.range ((f.f n i).f j) := by rw [(hn j).2.2]; exact hv
    obtain ⟨w, hw⟩ := this
    exact ⟨w, hw.trans (T₂.tr_id n i j v).symm⟩⟩
  inj i := ⟨i, le_refl i, (h i).mono fun n hn j v hv => by
    rw [(hn j).1 (hv.trans (map_zero _).symm)]; exact map_zero _⟩

theorem bddMid (h : StrictShortExact U f g) (h1 : T₁.Bdd U) (h3 : T₃.Bdd U) : T₂.Bdd U := by
  intro i j
  obtain ⟨c1, e1⟩ := h1 i j
  obtain ⟨c3, e3⟩ := h3 i j
  refine ⟨c1 * c3, ?_⟩
  filter_upwards [h i, e1, e3] with n hn b1 b3
  haveI : Finite ((T₁.X n i).H j) := b1.1
  haveI : Finite ((T₃.X n i).H j) := b3.1
  have := ConeFiniteExactness.finMid (f.f n i) (g.f n i) hn j
  exact ⟨this.1, this.2.trans (Nat.mul_le_mul b1.2 b3.2)⟩

theorem bddRight (h : StrictShortExact U f g) (h1 : T₁.Bdd U) (h2 : T₂.Bdd U) : T₃.Bdd U := by
  intro i j
  obtain ⟨c1, e1⟩ := h1 i (j + 1)
  obtain ⟨c2, e2⟩ := h2 i j
  refine ⟨c2 * c1, ?_⟩
  filter_upwards [h i, e1, e2] with n hn b1 b2
  haveI : Finite ((T₁.X n i).H (j + 1)) := b1.1
  haveI : Finite ((T₂.X n i).H j) := b2.1
  have := ConeFiniteExactness.finRight (f.f n i) (g.f n i) hn j
  exact ⟨this.1, this.2.trans (Nat.mul_le_mul b2.2 b1.2)⟩

theorem bddLeft (h : StrictShortExact U f g) (h2 : T₂.Bdd U) (h3 : T₃.Bdd U) : T₁.Bdd U := by
  intro i j
  cases j with
  | zero =>
    obtain ⟨c2, e2⟩ := h2 i 0
    refine ⟨c2, ?_⟩
    filter_upwards [h i, e2] with n hn b2
    haveI : Finite ((T₂.X n i).H 0) := b2.1
    have := ConeFiniteExactness.finLeft0 (f.f n i) (g.f n i) hn
    exact ⟨this.1, this.2.trans b2.2⟩
  | succ k =>
    obtain ⟨c2, e2⟩ := h2 i (k + 1)
    obtain ⟨c3, e3⟩ := h3 i k
    refine ⟨c3 * c2, ?_⟩
    filter_upwards [h i, e2, e3] with n hn b2 b3
    haveI : Finite ((T₂.X n i).H (k + 1)) := b2.1
    haveI : Finite ((T₃.X n i).H k) := b3.1
    have := ConeFiniteExactness.finLeft (f.f n i) (g.f n i) hn k
    exact ⟨this.1, this.2.trans (Nat.mul_le_mul b3.2 b2.2)⟩

theorem topMid (h : StrictShortExact U f g) (D : ℕ) (h1 : T₁.Top U D) (h3 : T₃.Top U D) : T₂.Top U D := by
  intro i j hj
  filter_upwards [h i, h1 i j hj, h3 i j hj] with n hn s1 s3
  haveI : Subsingleton ((T₁.X n i).H j) := s1
  haveI : Subsingleton ((T₃.X n i).H j) := s3
  exact ConeFiniteExactness.subMid (f.f n i) (g.f n i) hn j

theorem cone_long_exact (hW : T.TwLaw) (h : StrictShortExact U f g) (h1 : T₁.Bdd U) (h2 : T₂.Bdd U) (h3 : T₃.Bdd U) (θ : ∀ n, R n) :
    ∃ δ : ∀ j, (T₃.cone θ).L U j →ₗ[∀ n, R n] (T₁.cone θ).L U (j + 1), Function.Injective ((f.hom.cone θ).lm U 0) ∧
      ∀ j, LinearMap.range ((f.hom.cone θ).lm U j) = LinearMap.ker ((g.hom.cone θ).lm U j) ∧
        LinearMap.range ((g.hom.cone θ).lm U j) = LinearMap.ker (δ j) ∧
        LinearMap.range (δ j) = LinearMap.ker ((f.hom.cone θ).lm U (j + 1)) := by
  have hC : ∀ T : ComplexTower₂ R, T.Bdd U → (T.cone θ).Bdd U := fun T hT => ((hW R U).2.2.2.2.1 T θ).1 hT
  refine StrictLongExactSequence.lesStrict R U _ _ _ _ _ ((hW R U).2.2.2.2.2.1 _ _ _ _ _ θ (towerSes_of_strictShortExact U f g h)) rfl rfl ?_ ?_
    (hC _ h1) (hC _ h2) (hC _ h3)
  · intro i
    filter_upwards [h i] with n hn j
    exact ConeFiniteExactness.coneInj (φ := mulC _ (θ n)) (φ' := mulC _ (θ n)) (f.f n i) (fun _ _ => by simp [mulC])
      (fun j => (hn j).1) j
  · intro i
    filter_upwards [h i] with n hn j v hv
    exact ConeFiniteExactness.coneKer (φ := mulC _ (θ n)) (φ' := mulC _ (θ n)) (φ'' := mulC _ (θ n)) (f.f n i)
      (fun _ _ => by simp [mulC]) (g.f n i) (fun _ _ => by simp [mulC]) (fun j => (hn j).2.2) j v hv
end ConeLongExactSequence
end Classicality
end
end
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace NegligibleTowerTransfer
open IsogenyOfKilledKernel
variable {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ} {θ b : ∀ n, R n} {T₁ T₂ T₃ : ComplexTower₂ R}

theorem relTrans {k l : ℕ} (h : ConeIsogenousShift U θ b T₁ T₂ k) (h' : ConeIsogenousShift U θ b T₂ T₃ l) : ConeIsogenousShift U θ b T₁ T₃ (k + l) := by
  refine ⟨fun q => ?_, fun q hq => ?_⟩
  · have e : q + (k + l) = (q + l) + k := by omega
    rw [e]
    exact isogTrans b (h.1 (q + l)) (h'.1 q)
  · by_cases hk : q < k
    · exact h.2 q hk
    · obtain ⟨q', rfl⟩ : ∃ q', q = q' + k := ⟨q - k, by omega⟩
      obtain ⟨e, he⟩ := h'.2 q' (by omega)
      exact pow_smul_eq_zero_of_isogenous b (h.1 q') e he

theorem negOfRel {k : ℕ} (h : ConeIsogenousShift U θ b T₁ T₂ k) (h2 : ConeCohomologyPowerTorsion U θ b T₂) : ConeCohomologyPowerTorsion U θ b T₁ := by
  intro q
  by_cases hk : q < k
  · exact h.2 q hk
  · obtain ⟨q', rfl⟩ : ∃ q', q = q' + k := ⟨q - k, by omega⟩
    obtain ⟨e, he⟩ := h2 q'
    exact pow_smul_eq_zero_of_isogenous b (h.1 q') e he

theorem relSymm (h : ConeIsogenousShift U θ b T₁ T₂ 0) : ConeIsogenousShift U θ b T₂ T₁ 0 :=
  ⟨fun q => isogSymm b (h.1 q), fun q hq => absurd hq (Nat.not_lt_zero q)⟩

theorem relMul {k : ℕ} (h : ConeIsogenousShift U θ b T₁ T₂ k) (b' : ∀ n, R n) : ConeIsogenousShift U θ (b * b') T₁ T₂ k := by
  refine ⟨fun q => isogMul b (h.1 q) b', fun q hq => ?_⟩
  obtain ⟨e, he⟩ := h.2 q hq
  exact ⟨e, fun x => by rw [mul_pow, mul_comm, ← smul_smul, he, smul_zero]⟩

theorem relRefl : ConeIsogenousShift U θ b T₁ T₁ 0 := ⟨fun q => isogRefl b, fun q hq => absurd hq (Nat.not_lt_zero q)⟩

theorem negMul (h : ConeCohomologyPowerTorsion U θ b T₁) (b' : ∀ n, R n) : ConeCohomologyPowerTorsion U θ (b * b') T₁ := fun q => by
  obtain ⟨e, he⟩ := h q
  exact ⟨e, fun x => by rw [mul_pow, mul_comm, ← smul_smul, he, smul_zero]⟩

theorem negPow (b' : ∀ n, R n) (e : ℕ) (hb : b ^ e = b') (h : ConeCohomologyPowerTorsion U θ b' T₁) : ConeCohomologyPowerTorsion U θ b T₁ := fun q => by
  obtain ⟨k, hk⟩ := h q
  exact ⟨e * k, fun x => by rw [pow_mul, hb, hk]⟩

variable (hW : T.TwLaw)
include hW

theorem negligible_of_cone_killed (h : ∀ j, ∃ e : ℕ, (T₁.cone θ).KillsCohomology₂ U j (b ^ e)) : ConeCohomologyPowerTorsion U θ b T₁ := fun q => by
  obtain ⟨e, he⟩ := h q
  exact ⟨e, (hW R U).2.2.2.1 _ q _ he⟩

theorem negligible_of_killed_by_pow (h : ∀ j, ∃ e : ℕ, T₁.KillsCohomology₂ U j (b ^ e)) : ConeCohomologyPowerTorsion U θ b T₁ := by
  refine negligible_of_cone_killed hW fun q => ?_
  have hc := (hW R U).2.2.2.2.1 T₁ θ
  cases q with
  | zero =>
    obtain ⟨e, he⟩ := h 0
    exact ⟨e, hc.2.2.2.2.2.1 _ he⟩
  | succ k =>
    obtain ⟨e, he⟩ := h k
    obtain ⟨e', he'⟩ := h (k + 1)
    refine ⟨e + e', ?_⟩
    rw [pow_add]
    exact hc.2.2.2.2.2.2.1 k _ _ he he'

theorem related_zero_of_quasiIso {T T' : ComplexTower₂ R} (f : StrictTowerHom T T') (hq : f.hom.IsEventualQuasiIso U) : ConeIsogenousShift U θ b T T' 0 := by
  have hc := ((hW R U).2.2.1 T T' f.hom hq).2.2.2.2 θ
  refine ⟨fun q => isogOfLin b (LinearEquiv.ofBijective _ (((hW R U).2.2.1 _ _ _ hc).1 q)), fun q hq => ?_⟩
  exact absurd hq (Nat.not_lt_zero q)
end NegligibleTowerTransfer
end Classicality
end
end
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace ShortExactNegligible
open IsogenyOfKilledKernel
variable {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ} (θ b : ∀ n, R n) {T₁ T₂ T₃ : ComplexTower₂ R}

theorem negligible_related_of_shortExact (hW : T.TwLaw) (h : HasStrictShortExact U T₁ T₂ T₃) (h1 : T₁.Bdd U) (h3 : T₃.Bdd U) :
    (ConeCohomologyPowerTorsion U θ b T₁ → ConeIsogenousShift U θ b T₂ T₃ 0) ∧ (ConeCohomologyPowerTorsion U θ b T₃ → ConeIsogenousShift U θ b T₂ T₁ 0) ∧
      (ConeCohomologyPowerTorsion U θ b T₁ → ConeCohomologyPowerTorsion U θ b T₃ → ConeCohomologyPowerTorsion U θ b T₂) ∧ (ConeCohomologyPowerTorsion U θ b T₂ → ConeIsogenousShift U θ b T₁ T₃ 1) := by
  obtain ⟨f, g, hs⟩ := h
  have h2 := ConeLongExactSequence.bddMid U f g hs h1 h3
  obtain ⟨δ, hi, hl⟩ := ConeLongExactSequence.cone_long_exact U f g hW hs h1 h2 h3 θ
  refine ⟨fun n1 => ⟨fun q => ?_, fun q hq => absurd hq (Nat.not_lt_zero q)⟩,
    fun n3 => ⟨fun q => ?_, fun q hq => absurd hq (Nat.not_lt_zero q)⟩, fun n1 n3 q => ?_, fun n2 => ⟨fun q => ?_, ?_⟩⟩
  · obtain ⟨a, ha⟩ := n1 q
    obtain ⟨c, hc⟩ := n1 (q + 1)
    exact isogOf b _ a c (pow_smul_ker_eq_zero_of_exact b _ _ (hl q).1 a ha) (exists_eq_pow_smul_of_exact b _ _ (hl q).2.1 c hc)
  · obtain ⟨c, hc⟩ := n3 q
    have hk : ∃ a : ℕ, ∀ x, (f.hom.cone θ).lm U q x = 0 → b ^ a • x = 0 := by
      cases q with
      | zero => exact ⟨0, injKer b _ hi⟩
      | succ k =>
        obtain ⟨a, ha⟩ := n3 k
        exact ⟨a, pow_smul_ker_eq_zero_of_exact b _ _ (hl k).2.2 a ha⟩
    obtain ⟨a, ha⟩ := hk
    exact isogSymm b (isogOf b ((f.hom.cone θ).lm U q) a c ha (exists_eq_pow_smul_of_exact b _ _ (hl q).1 c hc))
  · obtain ⟨a, ha⟩ := n1 q
    obtain ⟨c, hc⟩ := n3 q
    exact ⟨a + c, pow_add_smul_eq_zero_of_exact b _ _ (hl q).1 a c ha hc⟩
  · obtain ⟨a, ha⟩ := n2 q
    obtain ⟨c, hc⟩ := n2 (q + 1)
    exact isogSymm b (isogOf b (δ q) a c (pow_smul_ker_eq_zero_of_exact b _ _ (hl q).2.1 a ha) (exists_eq_pow_smul_of_exact b _ _ (hl q).2.2 c hc))
  · intro q hq
    obtain rfl : q = 0 := by omega
    obtain ⟨c, hc⟩ := n2 0
    exact ⟨c, pow_smul_eq_zero_of_injective b _ hi c hc⟩
end ShortExactNegligible
end Classicality
end
end
section

open ChangeOfWeight Filter

namespace Classicality
theorem calc_holds (hW : T.TwLaw) : T.Calc := by
  intro R _ U θ b
  refine ⟨fun T₁ T₂ T₃ h => ?_, fun T₁ T₂ T₃ k l h h' => NegligibleTowerTransfer.relTrans h h',
    fun T₁ T₂ k h => ⟨NegligibleTowerTransfer.negOfRel h, fun hk => by subst hk; exact NegligibleTowerTransfer.relSymm h, NegligibleTowerTransfer.relMul h⟩,
    fun T => ⟨NegligibleTowerTransfer.relRefl, NegligibleTowerTransfer.negligible_of_killed_by_pow hW, NegligibleTowerTransfer.negligible_of_cone_killed hW, fun b' h => NegligibleTowerTransfer.negMul h b',
      fun b' e he h => NegligibleTowerTransfer.negPow b' e he h⟩, fun T T' f hq => NegligibleTowerTransfer.related_zero_of_quasiIso hW f hq⟩
  obtain ⟨f, g, hs⟩ := h
  exact ⟨ConeLongExactSequence.bddMid U f g hs, ConeLongExactSequence.bddRight U f g hs, ConeLongExactSequence.bddLeft U f g hs,
    fun D => ConeLongExactSequence.topMid U f g hs D, fun h1 h3 => ShortExactNegligible.negligible_related_of_shortExact θ b hW ⟨f, g, hs⟩ h1 h3⟩
end Classicality

end
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace TowerConeFiniteExactness

section fin
variable {S : Type} [CommRing S] {C₁ C₂ C₃ : NonnegCochainComplex S} (f : NonnegCochainMap C₁ C₂) (g : NonnegCochainMap C₂ C₃)
  (hs : ∀ j, Function.Injective (f.f j) ∧ Function.Surjective (g.f j) ∧ LinearMap.range (f.f j) = LinearMap.ker (g.f j))
include hs

theorem finMid (j : ℕ) [Finite (C₁.H j)] [Finite (C₃.H j)] :
    Finite (C₂.H j) ∧ Nat.card (C₂.H j) ≤ Nat.card (C₁.H j) * Nat.card (C₃.H j) := by
  obtain ⟨δ, h, -⟩ := ChangeOfWeight.snake_lemma_holds S
  exact MultiplicationConeFiniteness.finExt (g.hmap j) (f.hmap j) ((h C₁ C₂ C₃ f g hs).2 j).1

theorem finRight (j : ℕ) [Finite (C₂.H j)] [Finite (C₁.H (j + 1))] :
    Finite (C₃.H j) ∧ Nat.card (C₃.H j) ≤ Nat.card (C₂.H j) * Nat.card (C₁.H (j + 1)) := by
  obtain ⟨δ, h, -⟩ := ChangeOfWeight.snake_lemma_holds S
  exact MultiplicationConeFiniteness.finExt (δ f g j) (g.hmap j) ((h C₁ C₂ C₃ f g hs).2 j).2.1

theorem finLeft0 [Finite (C₂.H 0)] : Finite (C₁.H 0) ∧ Nat.card (C₁.H 0) ≤ Nat.card (C₂.H 0) := by
  obtain ⟨δ, h, -⟩ := ChangeOfWeight.snake_lemma_holds S
  have hi := (h C₁ C₂ C₃ f g hs).1
  exact ⟨Finite.of_injective _ hi, Nat.card_le_card_of_injective _ hi⟩

theorem finLeft (j : ℕ) [Finite (C₃.H j)] [Finite (C₂.H (j + 1))] :
    Finite (C₁.H (j + 1)) ∧ Nat.card (C₁.H (j + 1)) ≤ Nat.card (C₃.H j) * Nat.card (C₂.H (j + 1)) := by
  obtain ⟨δ, h, -⟩ := ChangeOfWeight.snake_lemma_holds S
  exact MultiplicationConeFiniteness.finExt (f.hmap (j + 1)) (δ f g j) ((h C₁ C₂ C₃ f g hs).2 j).2.2

theorem subMid (j : ℕ) [s1 : Subsingleton (C₁.H j)] [s3 : Subsingleton (C₃.H j)] : Subsingleton (C₂.H j) := by
  obtain ⟨δ, h, -⟩ := ChangeOfWeight.snake_lemma_holds S
  have e := ((h C₁ C₂ C₃ f g hs).2 j).1
  have key : ∀ z : C₂.H j, z = 0 := fun z => by
    have hz : z ∈ LinearMap.ker (g.hmap j) := LinearMap.mem_ker.mpr (Subsingleton.elim _ _)
    rw [← e] at hz
    obtain ⟨w, rfl⟩ := hz
    rw [Subsingleton.elim w 0, map_zero]
  exact ⟨fun x y => by rw [key x, key y]⟩
end fin

section cone
variable {S : Type} [CommRing S] {C C' C'' : NonnegCochainComplex S} {φ : NonnegCochainMap C C} {φ' : NonnegCochainMap C' C'} {φ'' : NonnegCochainMap C'' C''}

theorem coneInj (f : NonnegCochainMap C C') (hf : ∀ j v, f.f j (φ.f j v) = φ'.f j (f.f j v)) (hi : ∀ j, Function.Injective (f.f j))
    (j : ℕ) : Function.Injective ((NonnegCochainMap.coneMap f hf).f j) := by
  intro v v' h
  obtain ⟨a, b⟩ := v
  obtain ⟨a', b'⟩ := v'
  have h1 : f.f j a = f.f j a' := congrArg Prod.fst h
  have h2 : f.shF j b = f.shF j b' := congrArg Prod.snd h
  refine Prod.ext (hi j h1) ?_
  cases j with
  | zero => exact Subsingleton.elim (α := PUnit) _ _
  | succ k => exact hi k h2

theorem coneKer (f : NonnegCochainMap C C') (hf : ∀ j v, f.f j (φ.f j v) = φ'.f j (f.f j v)) (g : NonnegCochainMap C' C'')
    (hg : ∀ j v, g.f j (φ'.f j v) = φ''.f j (g.f j v)) (he : ∀ j, LinearMap.range (f.f j) = LinearMap.ker (g.f j))
    (j : ℕ) (v : (C'.cone φ').X j) (hv : (NonnegCochainMap.coneMap g hg).f j v = 0) : ∃ w, (NonnegCochainMap.coneMap f hf).f j w = v := by
  obtain ⟨a, b⟩ := v
  have h1 : g.f j a = 0 := congrArg Prod.fst hv
  have h2 : g.shF j b = 0 := congrArg Prod.snd hv
  have ha : a ∈ LinearMap.range (f.f j) := by rw [he j]; exact h1
  obtain ⟨w₁, hw₁⟩ := ha
  cases j with
  | zero => exact ⟨(w₁, PUnit.unit), Prod.ext hw₁ (Subsingleton.elim (α := PUnit) _ _)⟩
  | succ k =>
    have hb : b ∈ LinearMap.range (f.f k) := by rw [he k]; exact h2
    obtain ⟨w₂, hw₂⟩ := hb
    exact ⟨(w₁, w₂), Prod.ext hw₁ hw₂⟩
end cone

end TowerConeFiniteExactness
end Classicality
end
end
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace LevelShortExact
theorem subOf {α : Type} (h1 : Finite α) (h2 : Nat.card α ≤ 1) : Subsingleton α := by
  have := h1
  exact Finite.card_le_one_iff_subsingleton.1 h2
theorem finOf {α : Type} (h : Subsingleton α) : Finite α ∧ Nat.card α ≤ 1 := by
  have := h
  exact ⟨inferInstance, Finite.card_le_one_iff_subsingleton.2 h⟩
theorem sesLv : DegreewiseTowerProperties.T.ShortExactLevelwiseCalculus := by
  unfold DegreewiseTowerProperties.T.ShortExactLevelwiseCalculus
  intro R _ U T₁ T₂ T₃ hS
  obtain ⟨f, g, h⟩ := hS
  refine ⟨?_, ?_, ?_⟩
  · intro j h1 h3 i
    obtain ⟨c1, e1⟩ := h1 i
    obtain ⟨c3, e3⟩ := h3 i
    refine ⟨c1 * c3, ?_⟩
    filter_upwards [h i, e1, e3] with n hn b1 b3
    have : Finite ((T₁.X n i).H j) := b1.1
    have : Finite ((T₃.X n i).H j) := b3.1
    have := TowerConeFiniteExactness.finMid (f.f n i) (g.f n i) hn j
    exact ⟨this.1, this.2.trans (Nat.mul_le_mul b1.2 b3.2)⟩
  · intro j z1 z3 i
    filter_upwards [h i, z1 i, z3 i] with n hn s1 s3
    have : Subsingleton ((T₁.X n i).H j) := s1
    have : Subsingleton ((T₃.X n i).H j) := s3
    exact TowerConeFiniteExactness.subMid (f.f n i) (g.f n i) hn j
  · intro hA
    have a2 : ∀ i j, ∀ᶠ n in (U : Filter ℕ), Finite ((T₂.X n i).H j) ∧ Nat.card ((T₂.X n i).H j) ≤ 1 :=
      fun i j => (hA i j).mono fun n hn => finOf hn
    refine ⟨fun i => ?_, fun j => ⟨fun h3 i => ?_, fun z3 i => ?_⟩⟩
    · filter_upwards [h i, a2 i 0] with n hn b2
      have : Finite ((T₂.X n i).H 0) := b2.1
      have h0 := TowerConeFiniteExactness.finLeft0 (f.f n i) (g.f n i) hn
      exact subOf (α := ComplexCohomology (T₁.X n i) 0) h0.1 (h0.2.trans b2.2)
    · obtain ⟨c3, e3⟩ := h3 i
      refine ⟨c3 * 1, ?_⟩
      filter_upwards [h i, e3, a2 i (j + 1)] with n hn b3 b2
      have : Finite ((T₃.X n i).H j) := b3.1
      have : Finite ((T₂.X n i).H (j + 1)) := b2.1
      have := TowerConeFiniteExactness.finLeft (f.f n i) (g.f n i) hn j
      exact ⟨this.1, this.2.trans (Nat.mul_le_mul b3.2 b2.2)⟩
    · filter_upwards [h i, z3 i, a2 i (j + 1)] with n hn s3 b2
      have : Subsingleton ((T₃.X n i).H j) := s3
      have : Finite ((T₂.X n i).H (j + 1)) := b2.1
      have h0 := TowerConeFiniteExactness.finLeft (f.f n i) (g.f n i) hn j
      have h' := h0.2.trans (Nat.mul_le_mul (finOf s3).2 b2.2)
      exact subOf (α := ComplexCohomology (T₁.X n i) (j + 1)) h0.1 (h'.trans (le_of_eq (one_mul 1)))
end LevelShortExact
end Classicality
end
end
