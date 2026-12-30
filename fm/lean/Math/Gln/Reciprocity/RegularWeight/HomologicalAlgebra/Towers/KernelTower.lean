import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.Defs
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.CoefficientFunctor
import Gln.Reciprocity.RegularWeight.Families.Patching.FiniteSlopeFunctor
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace KernelTowerReindexing

section
variable {S : Type} [CommRing S]
def kernelComplex₂ {C C' : NonnegCochainComplex S} (g : NonnegCochainMap C C') : NonnegCochainComplex S where
  X j := LinearMap.ker (g.f j)
  d j := (C.d j).restrict (fun v hv => by
    simp only [LinearMap.mem_ker] at hv ⊢
    rw [g.comm, hv, map_zero])
  dd j v := Subtype.ext (C.dd j v.1)
def kerIn {C C' : NonnegCochainComplex S} (g : NonnegCochainMap C C') : NonnegCochainMap (kernelComplex₂ g) C where
  f j := (LinearMap.ker (g.f j)).subtype
  comm j v := rfl
def kerMap {C₁ C₁' C₂ C₂' : NonnegCochainComplex S} (g : NonnegCochainMap C₁ C₂) (g' : NonnegCochainMap C₁' C₂') (a : NonnegCochainMap C₁ C₁') (b : NonnegCochainMap C₂ C₂')
    (h : ∀ j v, g'.f j (a.f j v) = b.f j (g.f j v)) : NonnegCochainMap (kernelComplex₂ g) (kernelComplex₂ g') where
  f j := (a.f j).restrict (fun v hv => by
    simp only [LinearMap.mem_ker] at hv ⊢
    rw [h, hv, map_zero])
  comm j v := Subtype.ext (a.comm j v.1)
end

section
variable {R : ℕ → Type} [∀ n, CommRing (R n)]
def rx (T : ComplexTower₂ R) (σ : ℕ → ℕ) (hσ : Monotone σ) : ComplexTower₂ R where
  X n i := T.X n (σ i)
  tr n _ _ h := T.tr n (hσ h)
  tr_id n i j v := T.tr_id n (σ i) j v
  tr_tr n _ _ _ h h' j v := T.tr_tr n (hσ h) (hσ h') j v
def kernelTower {T₂ T₃ : ComplexTower₂ R} (g : T₂.Hom T₃) : ComplexTower₂ R where
  X n i := kernelComplex₂ (g.f n i)
  tr n _ _ h := kerMap _ _ (T₂.tr n (g.mono h)) (T₃.tr n h) (fun j v => g.comm n h j v)
  tr_id n i j v := Subtype.ext (T₂.tr_id n _ j v.1)
  tr_tr n _ _ _ h h' j v := Subtype.ext (T₂.tr_tr n (g.mono h) (g.mono h') j v.1)
def kernelTowerIncl₂ {T₂ T₃ : ComplexTower₂ R} (g : T₂.Hom T₃) : (kernelTower g).Hom (rx T₂ g.σ g.mono) where
  σ := id
  mono := monotone_id
  f n i := kerIn (g.f n i)
  comm _ _ _ _ _ _ := rfl
def reindexedTowerHom {T₂ T₃ : ComplexTower₂ R} (g : T₂.Hom T₃) : (rx T₂ g.σ g.mono).Hom T₃ where
  σ := id
  mono := monotone_id
  f n i := g.f n i
  comm n _ _ h j v := g.comm n h j v
variable (U : Ultrafilter ℕ)
def reindexLimitMap (T : ComplexTower₂ R) (σ : ℕ → ℕ) (hσ : Monotone σ) (j : ℕ) : T.L U j →ₗ[∀ n, R n] (rx T σ hσ).L U j where
  toFun x := ⟨fun i => x.1 (σ i), fun i i' h => x.2 (σ i) (σ i') (hσ h)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end

namespace T
def StrictTowerLongExact : Prop := ForallRingSeqUltrafilter fun R _ U => ∀ (T₁ T₂ T₃ : ComplexTower₂ R) (f : T₁.Hom T₂) (g : T₂.Hom T₃), ComplexTower₂.Ses U f g →
  f.σ = id → g.σ = id → (∀ i, ∀ᶠ n in (U : Filter ℕ), ∀ j, Function.Injective ((f.f n i).f j)) →
  (∀ i, ∀ᶠ n in (U : Filter ℕ), ∀ j v, (g.f n i).f j v = 0 → ∃ w, (f.f n (g.σ i)).f j w = v) →
  T₁.Bdd U → T₂.Bdd U → T₃.Bdd U →
  ∃ δ : ∀ j, T₃.L U j →ₗ[∀ n, R n] T₁.L U (j + 1), Function.Injective (f.lm U 0) ∧ ∀ j,
    LinearMap.range (f.lm U j) = LinearMap.ker (g.lm U j) ∧ LinearMap.range (g.lm U j) = LinearMap.ker (δ j) ∧
    LinearMap.range (δ j) = LinearMap.ker (f.lm U (j + 1))
def StrictBdd : Prop := ForallRingSeqUltrafilter fun R _ U => ∀ (T₁ T₂ T₃ : ComplexTower₂ R) (f : T₁.Hom T₂) (g : T₂.Hom T₃), ComplexTower₂.Ses U f g →
  f.σ = id → g.σ = id → (∀ i, ∀ᶠ n in (U : Filter ℕ), ∀ j, Function.Injective ((f.f n i).f j)) →
  (∀ i, ∀ᶠ n in (U : Filter ℕ), ∀ j v, (g.f n i).f j v = 0 → ∃ w, (f.f n (g.σ i)).f j w = v) →
  T₂.Bdd U → T₃.Bdd U → T₁.Bdd U
def ReindexLimitBijective : Prop := ForallRingSeqUltrafilter fun R _ U => ∀ (T : ComplexTower₂ R) (σ : ℕ → ℕ) (hσ : Monotone σ), Tendsto σ atTop atTop →
  ∀ j, Function.Bijective (reindexLimitMap U T σ hσ j)
def KerIso : Prop := ForallRingSeqUltrafilter fun R _ U => ∀ (T₁ T₂ T₃ : ComplexTower₂ R) (f : T₁.Hom T₂) (g : T₂.Hom T₃), ComplexTower₂.Ses U f g → ∀ j,
  ∃ e : T₁.L U j ≃ₗ[∀ n, R n] (kernelTower g).L U j, ∀ x, (kernelTowerIncl₂ g).lm U j (e x) = reindexLimitMap U T₂ g.σ g.mono j (f.lm U j x)
end T

end KernelTowerReindexing
end Classicality
end
end
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace ReindexedTowerLimit
open KernelTowerReindexing

section
variable {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ}

theorem upTr (T : ComplexTower₂ R) (j : ℕ) {a b c : ℕ} (h : a ≤ b) (h' : b ≤ c) (z : T.UltraproductCohomology₂ U j c) :
    upH U (fun n => T.tr n h) j (upH U (fun n => T.tr n h') j z) = upH U (fun n => T.tr n (h.trans h')) j z := by
  induction z using Submodule.Quotient.induction_on with
  | H v =>
    refine congrArg Submodule.Quotient.mk (funext fun n => ?_)
    show hm (T.tr n h) j (hm (T.tr n h') j (v n)) = hm (T.tr n (h.trans h')) j (v n)
    rw [cohomologyMap_comp₅]
    exact cohomologyMap_congr₃ _ _ j (fun w => T.tr_tr n h h' j w) _

theorem reindex_transition_eq (T : ComplexTower₂ R) (σ : ℕ → ℕ) (hσ : Monotone σ) (j : ℕ) {a b : ℕ} (h : a ≤ b)
    (z : (rx T σ hσ).UltraproductCohomology₂ U j b) :
    upH U (fun n => (rx T σ hσ).tr n h) j z = upH (T := T) (T' := T) U (fun n => T.tr n (hσ h)) j z := rfl

theorem indep (T : ComplexTower₂ R) (σ : ℕ → ℕ) (hσ : Monotone σ) (j : ℕ) (y : (rx T σ hσ).L U j) {a b b' : ℕ}
    (h : a ≤ σ b) (h' : a ≤ σ b') :
    upH U (fun n => T.tr n h) j (y.1 b) = upH U (fun n => T.tr n h') j (y.1 b') := by
  have e1 : y.1 b = upH U (fun n => T.tr n (hσ (le_max_left b b'))) j (y.1 (max b b')) := (y.2 b (max b b') (le_max_left b b')).symm
  have e2 : y.1 b' = upH U (fun n => T.tr n (hσ (le_max_right b b'))) j (y.1 (max b b')) := (y.2 b' (max b b') (le_max_right b b')).symm
  rw [e1, e2]
  exact (upTr T j h _ _).trans (upTr T j h' _ _).symm

end
end ReindexedTowerLimit

theorem ReindexedTowerLimit.rxBij : KernelTowerReindexing.T.ReindexLimitBijective := by
  intro R _ U T σ hσ hc j
  have hk : ∀ i, ∃ k, i ≤ σ k := fun i => (tendsto_atTop.mp hc i).exists
  choose k hk using hk
  constructor
  · intro x y hxy
    apply Subtype.ext
    funext i
    have e : x.1 (σ (k i)) = y.1 (σ (k i)) := congrArg (fun z => z.1 (k i)) hxy
    rw [← x.2 i (σ (k i)) (hk i), ← y.2 i _ (hk i), e]
  · intro y
    refine ⟨⟨fun i => upH U (fun n => T.tr n (hk i)) j (y.1 (k i)), fun i i' h => ?_⟩, ?_⟩
    · exact (ReindexedTowerLimit.upTr T j h (hk i') _).trans (ReindexedTowerLimit.indep T σ hσ j y _ _)
    · apply Subtype.ext
      funext i
      exact (ReindexedTowerLimit.indep T σ hσ j y (hk (σ i)) (hσ (le_refl i))).trans (y.2 i i (le_refl i))

end Classicality
end
end
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace TowerLimitExactness

section
variable {R : ℕ → Type} [∀ n, CommRing (R n)] (U : Ultrafilter ℕ)

structure UltraproductNaturalFamily (T T' : ComplexTower₂ R) (j j' : ℕ) : Type where
  φ : ∀ i, T.UltraproductCohomology₂ U j i →ₗ[∀ n, R n] T'.UltraproductCohomology₂ U j' i
  nat : ∀ i i' (h : i ≤ i') x, upH U (fun n => T'.tr n h) j' (φ i' x) = φ i (upH U (fun n => T.tr n h) j x)

variable {U}
def UltraproductNaturalFamily.lm {T T' : ComplexTower₂ R} {j j' : ℕ} (a : UltraproductNaturalFamily U T T' j j') : T.L U j →ₗ[∀ n, R n] T'.L U j' where
  toFun x := ⟨fun i => a.φ i (x.1 i), fun i i' h => (a.nat i i' h (x.1 i')).trans (congrArg (a.φ i) (x.2 i i' h))⟩
  map_add' x y := Subtype.ext (funext fun i => map_add (a.φ i) (x.1 i) (y.1 i))
  map_smul' c x := Subtype.ext (funext fun i => (a.φ i).map_smul c (x.1 i))

theorem cohomologyMap_transition_refl (T : ComplexTower₂ R) (n i j : ℕ) (h : i ≤ i) (w : ComplexCohomology (T.X n i) j) : hm (T.tr n h) j w = w := by
  induction w using Submodule.Quotient.induction_on with
  | H v => exact congrArg Submodule.Quotient.mk (Subtype.ext (T.tr_id n i j v.1))

variable (U)
def towerInverseSystem (T : ComplexTower₂ R) (j : ℕ) : ChangeOfWeight.Pk.ModuleInverseSystem (∀ n, R n) ℕᵒᵈ where
  X i := T.UltraproductCohomology₂ U j (OrderDual.ofDual i)
  m _ _ h := upH U (fun n => T.tr n (OrderDual.ofDual_le_ofDual.mpr h)) j
  m_id a v := ChangeOfWeight.Pk.upMap_id _ (Eventually.of_forall fun n w => cohomologyMap_transition_refl T n _ j _ w) v
  m_comp _ _ _ _ _ v := ReindexedTowerLimit.upTr T j _ _ v

variable {U}
def UltraproductNaturalFamily.hom {T T' : ComplexTower₂ R} {j j' : ℕ} (a : UltraproductNaturalFamily U T T' j j') : (towerInverseSystem U T j).Hom (towerInverseSystem U T' j') where
  f i := a.φ (OrderDual.ofDual i)
  comm _ _ h v := (a.nat _ _ (OrderDual.ofDual_le_ofDual.mpr h) v).symm

theorem limExTw {T T' T'' : ComplexTower₂ R} {j j' j'' : ℕ} (a : UltraproductNaturalFamily U T T' j j') (b : UltraproductNaturalFamily U T' T'' j' j'')
    (hfin : ∀ i, Finite (T.UltraproductCohomology₂ U j i)) (hex : ∀ i, LinearMap.range (a.φ i) = LinearMap.ker (b.φ i)) :
    LinearMap.range a.lm = LinearMap.ker b.lm := by
  have key := ChangeOfWeight.limit_exact_holds (∀ n, R n) ℕᵒᵈ ⟨OrderDual.toDual 0⟩
    (fun x y => ⟨OrderDual.toDual (max (OrderDual.ofDual x) (OrderDual.ofDual y)),
      OrderDual.toDual_le.mpr (le_max_left _ _), OrderDual.toDual_le.mpr (le_max_right _ _)⟩)
    (towerInverseSystem U T j) (towerInverseSystem U T' j') (towerInverseSystem U T'' j'') a.hom b.hom (fun i => hfin _) (fun i => hex _)
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    funext i
    exact (SetLike.ext_iff.mp (hex i) (a.φ i (y.1 i))).mp ⟨_, rfl⟩
  · intro hz
    rw [LinearMap.mem_ker] at hz
    have hz' : (⟨z.1, fun p q h => z.2 (OrderDual.ofDual q) (OrderDual.ofDual p)
        (OrderDual.ofDual_le_ofDual.mpr h)⟩ : (towerInverseSystem U T' j').lim) ∈ LinearMap.ker b.hom.lmap := by
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      funext i
      exact congrArg (fun w => w.1 (OrderDual.ofDual i)) hz
    rw [← key] at hz'
    obtain ⟨y, hy⟩ := hz'
    exact ⟨⟨y.1, fun i i' h => y.2 (OrderDual.toDual i') (OrderDual.toDual i) (OrderDual.toDual_le_toDual.mpr h)⟩,
      Subtype.ext (funext fun i => congrArg (fun w => w.1 (OrderDual.toDual i)) hy)⟩
end

end TowerLimitExactness
end Classicality
end
end
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace StrictTowerBoundedness

theorem cardBd {A M N : Type} [AddCommGroup A] [AddCommGroup M] [AddCommGroup N] [Finite A] [Finite N]
    (d : A →+ M) (φ : M →+ N) (h : ∀ x, φ x = 0 ↔ ∃ a, d a = x) :
    Finite M ∧ Nat.card M ≤ Nat.card A * Nat.card N := by
  have hs : Function.Surjective (fun a : A => (⟨d a, (h _).mpr ⟨a, rfl⟩⟩ : φ.ker)) := by
    rintro ⟨x, hx⟩
    obtain ⟨a, rfl⟩ := (h x).mp hx
    exact ⟨a, rfl⟩
  have : Finite φ.ker := Finite.of_surjective _ hs
  have hk : Nat.card φ.ker ≤ Nat.card A := Nat.card_le_card_of_surjective _ hs
  let e := QuotientAddGroup.quotientKerEquivRange φ
  have : Finite (M ⧸ φ.ker) := Finite.of_equiv _ e.symm.toEquiv
  have hq : Nat.card (M ⧸ φ.ker) ≤ Nat.card N := by
    rw [Nat.card_congr e.toEquiv]
    exact Nat.card_le_card_of_injective (fun x : φ.range => (x : N)) Subtype.val_injective
  have hc := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker
  refine ⟨Nat.finite_of_card_ne_zero ?_, ?_⟩
  · rw [hc]
    exact Nat.mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'
  · rw [hc, mul_comm]
    exact Nat.mul_le_mul hk hq

section
variable {S : Type} [CommRing S] {C₁ C₂ C₃ : NonnegCochainComplex S}

theorem shortExact_of_degreewise (f : NonnegCochainMap C₁ C₂) (g : NonnegCochainMap C₂ C₃) (hz : ∀ j v, g.f j (f.f j v) = 0)
    (hsu : ∀ j, Function.Surjective (g.f j)) (hin : ∀ j, Function.Injective (f.f j))
    (hm : ∀ j v, g.f j v = 0 → ∃ w, f.f j w = v) : SnakeConnectingMap.IsDegreewiseShortExact f g := fun j => by
  refine ⟨hin j, hsu j, ?_⟩
  ext v
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  exact ⟨by rintro ⟨w, rfl⟩; exact hz j w, hm j v⟩

theorem levelBd {f : NonnegCochainMap C₁ C₂} {g : NonnegCochainMap C₂ C₃} (hs : SnakeConnectingMap.IsDegreewiseShortExact f g) (j : ℕ) (h3 : Finite (C₃.H j))
    (h2 : Finite (C₂.H (j + 1))) :
    Finite (C₁.H (j + 1)) ∧ Nat.card (C₁.H (j + 1)) ≤ Nat.card (C₃.H j) * Nat.card (C₂.H (j + 1)) :=
  cardBd (SnakeConnectingMap.connectingMapCohomology hs j).toAddMonoidHom (f.hmap (j + 1)).toAddMonoidHom
    (fun x => (SetLike.ext_iff.mp (SnakeConnectingMap.exLeft hs j) x).symm)
end

end StrictTowerBoundedness

theorem StrictTowerBoundedness.strictBdd : KernelTowerReindexing.T.StrictBdd := by
  intro R _ U T₁ T₂ T₃ f g hs hf hg hin hmid b2 b3
  rcases f with ⟨σf, mf, ff, cf⟩
  rcases g with ⟨σg, mg, gg, cg⟩
  dsimp only at hf hg hin hmid
  subst hf hg
  have hses : ∀ i, ∀ᶠ n in (U : Filter ℕ), SnakeConnectingMap.IsDegreewiseShortExact (ff n i) (gg n i) := fun i => by
    filter_upwards [hs.zero i, hs.surj i, hin i, hmid i] with n h1 h2 h3 h4
    exact StrictTowerBoundedness.shortExact_of_degreewise _ _ h1 h2 h3 h4
  intro i j
  cases j with
  | zero =>
    obtain ⟨c, hc⟩ := b2 i 0
    refine ⟨c, ?_⟩
    filter_upwards [hc, hses i] with n h1 h2
    have hi := SnakeConnectingMap.inj0 h2
    have : Finite ((T₂.X n i).H 0) := h1.1
    exact ⟨Finite.of_injective _ hi, (Nat.card_le_card_of_injective _ hi).trans h1.2⟩
  | succ j =>
    obtain ⟨c2, hc2⟩ := b2 i (j + 1)
    obtain ⟨c3, hc3⟩ := b3 i j
    refine ⟨c3 * c2, ?_⟩
    filter_upwards [hc2, hc3, hses i] with n h2 h3 hs'
    obtain ⟨h4, h5⟩ := StrictTowerBoundedness.levelBd hs' j h3.1 h2.1
    exact ⟨h4, h5.trans (Nat.mul_le_mul h3.2 h2.2)⟩
end Classicality
end
end
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace StrictLongExactSequence
open TowerLimitExactness

section
variable {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ}

def chainMapNatFamily {T T' : ComplexTower₂ R} (φ : ∀ n i, NonnegCochainMap (T.X n i) (T'.X n i))
    (hc : ∀ n {i i' : ℕ} (h : i ≤ i') j v, (φ n i).f j ((T.tr n h).f j v) = (T'.tr n h).f j ((φ n i').f j v))
    (j : ℕ) : UltraproductNaturalFamily U T T' j j where
  φ i := upH U (fun n => φ n i) j
  nat i i' h x := by
    induction x using Submodule.Quotient.induction_on with
    | H v =>
      refine congrArg Submodule.Quotient.mk (funext fun n => ?_)
      show hm (T'.tr n h) j (hm (φ n i') j (v n)) = hm (φ n i) j (hm (T.tr n h) j (v n))
      rw [cohomologyMap_comp₅, cohomologyMap_comp₅]
      exact cohomologyMap_congr₃ _ _ j (fun w => (hc n h j w).symm) _

def connectingMapNatFamily {T₁ T₂ T₃ : ComplexTower₂ R} (ff : ∀ n i, NonnegCochainMap (T₁.X n i) (T₂.X n i)) (gg : ∀ n i, NonnegCochainMap (T₂.X n i) (T₃.X n i))
    (cf : ∀ n {i i' : ℕ} (h : i ≤ i') j v, (ff n i).f j ((T₁.tr n h).f j v) = (T₂.tr n h).f j ((ff n i').f j v))
    (cg : ∀ n {i i' : ℕ} (h : i ≤ i') j v, (gg n i).f j ((T₂.tr n h).f j v) = (T₃.tr n h).f j ((gg n i').f j v))
    (hses : ∀ i, ∀ᶠ n in (U : Filter ℕ), SnakeConnectingMap.IsDegreewiseShortExact (ff n i) (gg n i)) (j : ℕ) : UltraproductNaturalFamily U T₃ T₁ j (j + 1) where
  φ i := ChangeOfWeight.Pk.upMap U (fun n => SnakeConnectingMap.connectingMapOrZero (ff n i) (gg n i) j)
  nat i i' h x := by
    induction x using Submodule.Quotient.induction_on with
    | H v =>
      show (Submodule.Quotient.mk (fun n => hm (T₁.tr n h) (j + 1) (SnakeConnectingMap.connectingMapOrZero (ff n i') (gg n i') j (v n))) :
        T₁.UltraproductCohomology₂ U (j + 1) i) = Submodule.Quotient.mk (fun n => SnakeConnectingMap.connectingMapOrZero (ff n i) (gg n i) j (hm (T₃.tr n h) j (v n)))
      refine (ChangeOfWeight.Pk.up_mk_eq _ _).mpr ?_
      filter_upwards [hses i, hses i'] with n h1 h2
      rw [SnakeConnectingMap.connectingMapOrZero_eq h1, SnakeConnectingMap.connectingMapOrZero_eq h2]
      exact (SnakeConnectingMap.connectingMap_naturality h2 h1 (T₁.tr n h) (T₂.tr n h) (T₃.tr n h) (fun j v => (cf n h j v).symm)
        (fun j v => (cg n h j v).symm) j (v n)).symm
end

end StrictLongExactSequence

theorem StrictLongExactSequence.lesStrict : KernelTowerReindexing.T.StrictTowerLongExact := by
  intro R _ U T₁ T₂ T₃ f g hs hf hg hin hmid b1 b2 b3
  rcases f with ⟨σf, mf, ff, cf⟩
  rcases g with ⟨σg, mg, gg, cg⟩
  dsimp only at hf hg hin hmid
  subst hf hg
  have hses : ∀ i, ∀ᶠ n in (U : Filter ℕ), SnakeConnectingMap.IsDegreewiseShortExact (ff n i) (gg n i) := fun i => by
    filter_upwards [hs.zero i, hs.surj i, hin i, hmid i] with n h1 h2 h3 h4
    exact StrictTowerBoundedness.shortExact_of_degreewise _ _ h1 h2 h3 h4
  have fin : ∀ (T : ComplexTower₂ R), T.Bdd U → ∀ j i, Finite (T.UltraproductCohomology₂ U j i) := fun T b j i => by
    obtain ⟨c, hc⟩ := b i j
    exact ChangeOfWeight.Pk.up_fin c hc
  let fN := fun j => StrictLongExactSequence.chainMapNatFamily (U := U) ff cf j
  let gN := fun j => StrictLongExactSequence.chainMapNatFamily (U := U) gg cg j
  let dN := fun j => StrictLongExactSequence.connectingMapNatFamily (U := U) ff gg cf cg hses j
  refine ⟨fun j => (dN j).lm, ?_, fun j => ⟨?_, ?_, ?_⟩⟩
  · intro x y hxy
    apply Subtype.ext
    funext i
    have e := congrArg (fun z => z.1 i) hxy
    exact ChangeOfWeight.Pk.up_inj _ (by filter_upwards [hses i] with n h; exact SnakeConnectingMap.inj0 h) e
  · exact TowerLimitExactness.limExTw (fN j) (gN j) (fin T₁ b1 j)
      (fun i => ChangeOfWeight.Pk.up_exact _ _ (by filter_upwards [hses i] with n h; exact SnakeConnectingMap.exMid h j))
  · exact TowerLimitExactness.limExTw (gN j) (dN j) (fin T₂ b2 j)
      (fun i => ChangeOfWeight.Pk.up_exact _ _ (by filter_upwards [hses i] with n h; rw [SnakeConnectingMap.connectingMapOrZero_eq h]; exact SnakeConnectingMap.exRight h j))
  · exact TowerLimitExactness.limExTw (dN j) (fN (j + 1)) (fin T₃ b3 j)
      (fun i => ChangeOfWeight.Pk.up_exact _ _ (by filter_upwards [hses i] with n h; rw [SnakeConnectingMap.connectingMapOrZero_eq h]; exact SnakeConnectingMap.exLeft h j))

end Classicality
end
end
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace TowerLongExactAssembly
open KernelTowerReindexing

section
variable {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ}

theorem shortExact_kernel_tower {T₁ T₂ T₃ : ComplexTower₂ R} {f : T₁.Hom T₂} {g : T₂.Hom T₃} (hs : ComplexTower₂.Ses U f g) :
    ComplexTower₂.Ses U (kernelTowerIncl₂ g) (reindexedTowerHom g) where
  cf := tendsto_id
  cg := tendsto_id
  zero _ := Eventually.of_forall fun _ _ v => v.2
  surj i := hs.surj i
  mid i := ⟨i, le_refl i, Eventually.of_forall fun n j v hv => ⟨⟨v, hv⟩, (T₂.tr_id n (g.σ i) j v).symm⟩⟩
  inj i := ⟨i, le_refl i, Eventually.of_forall fun n j v hv => by
    have hv0 : v = 0 := Subtype.ext hv
    rw [hv0, map_zero]⟩

theorem memIff {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module (∀ n, R n) M] [Module (∀ n, R n) N]
    {P : Type} [AddCommGroup P] [Module (∀ n, R n) P] {a : M →ₗ[∀ n, R n] N} {b : N →ₗ[∀ n, R n] P}
    (h : LinearMap.range a = LinearMap.ker b) (y : N) : (∃ x, a x = y) ↔ b y = 0 :=
  SetLike.ext_iff.mp h y

end
end TowerLongExactAssembly

namespace TowerLongExactAssembly
theorem tower_longExact_of_strict (h1 : KernelTowerReindexing.T.StrictTowerLongExact) (h2 : KernelTowerReindexing.T.StrictBdd) (h3 : KernelTowerReindexing.T.ReindexLimitBijective)
    (h4 : KernelTowerReindexing.T.KerIso) : Classicality.T.TowerLongExactSequence := by
  intro R _ U T₁ T₂ T₃ f g hs _ b2 b3 _ _ _
  have hk := shortExact_kernel_tower hs
  have hinj : ∀ i, ∀ᶠ n in (U : Filter ℕ), ∀ j, Function.Injective (((KernelTowerReindexing.kernelTowerIncl₂ g).f n i).f j) :=
    fun _ => Eventually.of_forall fun _ _ _ _ h => Subtype.ext h
  have hmid : ∀ i, ∀ᶠ n in (U : Filter ℕ), ∀ j v, ((KernelTowerReindexing.reindexedTowerHom g).f n i).f j v = 0 →
      ∃ w, ((KernelTowerReindexing.kernelTowerIncl₂ g).f n ((KernelTowerReindexing.reindexedTowerHom g).σ i)).f j w = v :=
    fun _ => Eventually.of_forall fun _ _ v hv => ⟨⟨v, hv⟩, rfl⟩
  have b2' : (KernelTowerReindexing.rx T₂ g.σ g.mono).Bdd U := fun i j => b2 (g.σ i) j
  have bk := h2 R U _ _ _ (KernelTowerReindexing.kernelTowerIncl₂ g) (KernelTowerReindexing.reindexedTowerHom g) hk rfl rfl hinj hmid b2' b3
  obtain ⟨δ', i0, hex⟩ := h1 R U _ _ _ (KernelTowerReindexing.kernelTowerIncl₂ g) (KernelTowerReindexing.reindexedTowerHom g) hk rfl rfl hinj hmid bk b2' b3
  have hr := h3 R U T₂ g.σ g.mono hs.cg
  choose e he using h4 R U T₁ T₂ T₃ f g hs
  have hg : ∀ j x, g.lm U j x = (KernelTowerReindexing.reindexedTowerHom g).lm U j (KernelTowerReindexing.reindexLimitMap U T₂ g.σ g.mono j x) := fun _ _ => rfl
  refine ⟨fun j => ((e (j + 1)).symm : _ →ₗ[∀ n, R n] _).comp (δ' j), ?_, fun j => ⟨?_, ?_, ?_⟩⟩
  · intro x y hxy
    apply (e 0).injective
    apply i0
    rw [he, he, hxy]
  · ext z
    rw [LinearMap.mem_range, LinearMap.mem_ker, hg, ← memIff (hex j).1]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨e j y, he j y⟩
    · rintro ⟨w, hw⟩
      refine ⟨(e j).symm w, (hr j).1 ?_⟩
      rw [← he, LinearEquiv.apply_symm_apply, hw]
  · ext z
    rw [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.map_eq_zero_iff, ← memIff (hex j).2.1]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨_, (hg j y).symm⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨y, rfl⟩ := (hr j).2 w
      exact ⟨y, hg j y⟩
  · ext y
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    have hy : f.lm U (j + 1) y = 0 ↔ (KernelTowerReindexing.kernelTowerIncl₂ g).lm U (j + 1) (e (j + 1) y) = 0 := by
      rw [he, ← map_zero (KernelTowerReindexing.reindexLimitMap U T₂ g.σ g.mono (j + 1))]
      exact (hr (j + 1)).1.eq_iff.symm
    rw [hy, ← memIff (hex j).2.2]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, by simp⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, by simp [hz]⟩
end TowerLongExactAssembly
end Classicality
end
end
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace KernelTowerInverseMap
open KernelTowerReindexing

section
variable {S : Type} [CommRing S]
def zC (C C' : NonnegCochainComplex S) : NonnegCochainMap C C' where
  f _ := 0
  comm _ _ := by simp
end

section
variable {R : ℕ → Type} [∀ n, CommRing (R n)] {T₁ T₂ T₃ : ComplexTower₂ R} (f : T₁.Hom T₂) (g : T₂.Hom T₃)

def CompEqZeroAt (n i : ℕ) : Prop := ∀ j v, (g.f n i).f j ((f.f n (g.σ i)).f j v) = 0

def coF (n i : ℕ) (h : CompEqZeroAt f g n i) : NonnegCochainMap (T₁.X n (f.σ (g.σ i))) ((kernelTower g).X n i) where
  f j := LinearMap.codRestrict (LinearMap.ker ((g.f n i).f j)) ((f.f n (g.σ i)).f j) (fun v => h j v)
  comm j v := Subtype.ext ((f.f n (g.σ i)).comm j v)

open Classical in
def phN (n i : ℕ) : NonnegCochainMap (T₁.X n (f.σ (g.σ i))) ((kernelTower g).X n i) :=
  if h : CompEqZeroAt f g n i then coF f g n i h else zC _ _

def KernelInImageAfterTransition (n a m : ℕ) (h : a ≤ g.σ m) : Prop :=
  ∀ j v, (g.f n m).f j v = 0 → ∃ w, (f.f n a).f j w = (T₂.tr n h).f j v
def KernelDiesAfterTransition (n i a : ℕ) (h : i ≤ f.σ a) : Prop := ∀ j v, (f.f n a).f j v = 0 → (T₁.tr n h).f j v = 0

variable {f}
theorem liftEq {n i a : ℕ} {h : i ≤ f.σ a} (hi : KernelDiesAfterTransition f n i a h) (j : ℕ) {w w' : (T₁.X n (f.σ a)).X j}
    (e : (f.f n a).f j w = (f.f n a).f j w') : (T₁.tr n h).f j w = (T₁.tr n h).f j w' := by
  have h0 := hi j (w - w') (by rw [map_sub, e, sub_self])
  rwa [map_sub, sub_eq_zero] at h0

variable {g}
def psL {n i a m : ℕ} {ha : a ≤ g.σ m} {hb : i ≤ f.σ a} (hm : KernelInImageAfterTransition f g n a m ha) (hi : KernelDiesAfterTransition f n i a hb) (j : ℕ) :
    ((kernelTower g).X n m).X j →ₗ[R n] (T₁.X n i).X j where
  toFun v := (T₁.tr n hb).f j (hm j v.1 v.2).choose
  map_add' v w := by
    have e1 := (hm j (v + w).1 (v + w).2).choose_spec
    have e2 := (hm j v.1 v.2).choose_spec
    have e3 := (hm j w.1 w.2).choose_spec
    rw [← map_add]
    apply liftEq hi j
    rw [map_add, e1, e2, e3]
    exact map_add _ v.1 w.1
  map_smul' c v := by
    have e1 := (hm j (c • v).1 (c • v).2).choose_spec
    have e2 := (hm j v.1 v.2).choose_spec
    rw [RingHom.id_apply, ← map_smul]
    apply liftEq hi j
    rw [map_smul, e1, e2]
    exact map_smul _ c v.1

theorem kernelLift_spec {n i a m : ℕ} {ha : a ≤ g.σ m} {hb : i ≤ f.σ a} (hm : KernelInImageAfterTransition f g n a m ha) (hi : KernelDiesAfterTransition f n i a hb)
    (j : ℕ) (v : ((kernelTower g).X n m).X j) (w : (T₁.X n (f.σ a)).X j) (hw : (f.f n a).f j w = (T₂.tr n ha).f j v.1) :
    psL hm hi j v = (T₁.tr n hb).f j w :=
  liftEq hi j ((hm j v.1 v.2).choose_spec.trans hw.symm)

def psC {n i a m : ℕ} {ha : a ≤ g.σ m} {hb : i ≤ f.σ a} (hm : KernelInImageAfterTransition f g n a m ha) (hi : KernelDiesAfterTransition f n i a hb) :
    NonnegCochainMap ((kernelTower g).X n m) (T₁.X n i) where
  f j := psL hm hi j
  comm j v := by
    rw [kernelLift_spec hm hi (j + 1) _ (T₁.X n (f.σ a) |>.d j (hm j v.1 v.2).choose)]
    · exact (T₁.tr n hb).comm j _
    · rw [(f.f n a).comm, (hm j v.1 v.2).choose_spec]
      exact ((T₂.tr n ha).comm j v.1).symm

variable (f g)
open Classical in
def psN (n i a m : ℕ) (ha : a ≤ g.σ m) (hb : i ≤ f.σ a) : NonnegCochainMap ((kernelTower g).X n m) (T₁.X n i) :=
  if h : KernelInImageAfterTransition f g n a m ha ∧ KernelDiesAfterTransition f n i a hb then psC h.1 h.2 else zC _ _
end

end KernelTowerInverseMap
end Classicality
end
end
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace TowerProIsomorphism
open ReindexedTowerLimit

section
variable {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ}

theorem proIso (T T' : ComplexTower₂ R) (j : ℕ) (τ s : ℕ → ℕ) (hτ : Monotone τ)
    (Φ : ∀ i, T.UltraproductCohomology₂ U j (τ i) →ₗ[∀ n, R n] T'.UltraproductCohomology₂ U j i)
    (nat : ∀ i i' (h : i ≤ i') x, upH U (fun n => T'.tr n h) j (Φ i' x) = Φ i (upH U (fun n => T.tr n (hτ h)) j x))
    (Ψ : ∀ i, T'.UltraproductCohomology₂ U j (s i) →ₗ[∀ n, R n] T.UltraproductCohomology₂ U j i)
    (hτs : ∀ i, i ≤ τ (s i)) (hsτ : ∀ i, i ≤ s (τ i))
    (h1 : ∀ i x, Ψ i (Φ (s i) x) = upH U (fun n => T.tr n (hτs i)) j x)
    (h2 : ∀ i y, Φ i (Ψ (τ i) y) = upH U (fun n => T'.tr n (hsτ i)) j y) :
    ∃ E : T.L U j →ₗ[∀ n, R n] T'.L U j, Function.Bijective E ∧ ∀ x i, (E x).1 i = Φ i (x.1 (τ i)) := by
  let E : T.L U j →ₗ[∀ n, R n] T'.L U j :=
    { toFun := fun x => ⟨fun i => Φ i (x.1 (τ i)), fun i i' h => (nat i i' h _).trans (congrArg (Φ i) (x.2 _ _ (hτ h)))⟩
      map_add' := fun x y => Subtype.ext (funext fun i => map_add (Φ i) (x.1 (τ i)) (y.1 (τ i)))
      map_smul' := fun c x => Subtype.ext (funext fun i => (Φ i).map_smul c (x.1 (τ i))) }
  refine ⟨E, ⟨fun x y hxy => ?_, fun y => ?_⟩, fun x i => rfl⟩
  · apply Subtype.ext
    funext i
    have ex : x.1 i = Ψ i ((E x).1 (s i)) := ((x.2 i _ (hτs i)).symm.trans (h1 i _).symm)
    have ey : y.1 i = Ψ i ((E y).1 (s i)) := ((y.2 i _ (hτs i)).symm.trans (h1 i _).symm)
    rw [ex, ey, hxy]
  · have hy : ∀ k m (h : k ≤ m), y.1 k = Φ k (upH U (fun n => T.tr n (hτ h)) j (Ψ (τ m) (y.1 (s (τ m))))) := by
      intro k m h
      rw [← nat, h2, ← y.2 k m h, y.2 m _ (hsτ m)]
    have hx : ∀ k m (h : s k ≤ m), Ψ k (y.1 (s k)) =
        upH U (fun n => T.tr n ((hτs k).trans (hτ h))) j (Ψ (τ m) (y.1 (s (τ m)))) := by
      intro k m h
      rw [hy (s k) m h, h1, upTr]
    refine ⟨⟨fun i => Ψ i (y.1 (s i)), fun i i' h => ?_⟩, ?_⟩
    · show upH U (fun n => T.tr n h) j (Ψ i' (y.1 (s i'))) = Ψ i (y.1 (s i))
      rw [hx i' (max (s i) (s i')) (le_max_right _ _), hx i (max (s i) (s i')) (le_max_left _ _), upTr]
    · apply Subtype.ext
      funext i
      show Φ i (Ψ (τ i) (y.1 (s (τ i)))) = y.1 i
      rw [h2]
      exact y.2 i _ (hsτ i)
end

end TowerProIsomorphism
end Classicality
end
end
