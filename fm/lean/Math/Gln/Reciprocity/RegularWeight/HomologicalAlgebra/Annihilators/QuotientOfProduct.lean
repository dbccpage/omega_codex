import Mathlib.LinearAlgebra.Quotient.Pi
import Mathlib.RingTheory.Ideal.Operations
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.Defs
import Mathlib.CategoryTheory.CofilteredSystem
import Mathlib.CategoryTheory.Functor.OfSequence
import Gln.Reciprocity.RegularWeight.Families.Patching.FiniteSlopeFunctor
section

noncomputable section
namespace IntegralDuality.PiQuotientSMulTop
variable {A B X : Type} [CommRing A] [AddCommGroup B] [Module A B] [AddCommGroup X] [Module A X] {d : ℕ}

theorem smul_pi (𝔞 : Ideal A) :
    (𝔞 • ⊤ : Submodule A (Fin d → B)) = Submodule.pi Set.univ fun _ => (𝔞 • ⊤ : Submodule A B) := by
  refine le_antisymm (Submodule.smul_le.2 fun r hr v _ k _ => Submodule.smul_mem_smul hr trivial) fun v hv => ?_
  have hs : ∀ k, ((𝔞 • ⊤ : Submodule A B).map (LinearMap.single A (fun _ : Fin d => B) k)) ≤ 𝔞 • ⊤ := fun k => by
    rw [Submodule.map_smul'']; exact Submodule.smul_mono le_rfl le_top
  rw [← Finset.univ_sum_single v]
  exact Submodule.sum_mem _ fun k _ => hs k ⟨v k, hv k (Set.mem_univ k), rfl⟩

def quotPiE (eV : X ≃ₗ[A] (Fin d → B)) (𝔞 : Ideal A) :
    (X ⧸ (𝔞 • ⊤ : Submodule A X)) ≃ₗ[A] (Fin d → B ⧸ (𝔞 • ⊤ : Submodule A B)) :=
  (Submodule.Quotient.equiv _ _ eV (by
    rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range])).trans
    ((Submodule.quotEquivOfEq _ _ (smul_pi 𝔞)).trans (Submodule.quotientPi _))

theorem quotPiE_mk (eV : X ≃ₗ[A] (Fin d → B)) (𝔞 : Ideal A) (x : X) (k : Fin d) :
    quotPiE eV 𝔞 (Submodule.Quotient.mk x) k = Submodule.Quotient.mk (eV x k) := rfl
end IntegralDuality.PiQuotientSMulTop
end
end
section

open ChangeOfWeight

noncomputable section
namespace IntegralDuality
namespace AcyclicIffBijective
section
variable {S : Type} [CommRing S] {C₁ C₂ C₃ : NonnegCochainComplex S} (f : NonnegCochainMap C₁ C₂) (g : NonnegCochainMap C₂ C₃)
  (hs : ∀ j, Function.Injective (f.f j) ∧ Function.Surjective (g.f j) ∧ LinearMap.range (f.f j) = LinearMap.ker (g.f j))

theorem mk_zero {C : NonnegCochainComplex S} {j : ℕ} (x : LinearMap.ker (C.d j)) :
    (Submodule.Quotient.mk x : C.H j) = 0 ↔ (x : C.X j) ∈ C.B j := by
  rw [Submodule.Quotient.mk_eq_zero]; rfl

theorem d_B {C : NonnegCochainComplex S} {j : ℕ} (w : C.X j) (hw : w ∈ C.B j) : C.d j w = 0 := by
  cases j with
  | zero => rw [(Submodule.mem_bot S).1 hw, map_zero]
  | succ j => obtain ⟨v, rfl⟩ := hw; exact C.dd j v

theorem g_B {j : ℕ} (w : C₂.X j) (hw : w ∈ C₂.B j) : g.f j w ∈ C₃.B j := by
  cases j with
  | zero => rw [(Submodule.mem_bot S).1 hw, map_zero]; exact Submodule.zero_mem _
  | succ j => obtain ⟨v, rfl⟩ := hw; exact ⟨g.f j v, (g.comm j v).symm⟩

include hs in
theorem mem_ker {j : ℕ} (y : C₂.X j) (h : g.f j y = 0) : ∃ u, f.f j u = y := by
  have : y ∈ LinearMap.range (f.f j) := by rw [(hs j).2.2]; exact h
  exact this

include hs in
theorem lift {j : ℕ} (y : C₂.X j) (hy : g.f j y ∈ C₃.B j) : ∃ u, ∃ w ∈ C₂.B j, y = f.f j u + w := by
  cases j with
  | zero =>
    obtain ⟨u, hu⟩ := mem_ker f g hs y ((Submodule.mem_bot S).1 hy)
    exact ⟨u, 0, Submodule.zero_mem _, by rw [hu, add_zero]⟩
  | succ j =>
    obtain ⟨z, hz⟩ := hy
    obtain ⟨w, rfl⟩ := (hs j).2.1 z
    obtain ⟨u, hu⟩ := mem_ker f g hs (y - C₂.d j w) (by rw [map_sub, g.comm, hz, sub_self])
    exact ⟨u, C₂.d j w, ⟨w, rfl⟩, by rw [hu, sub_add_cancel]⟩

include hs in
theorem bij_of_acyc (h3 : ∀ j, Subsingleton (C₃.H j)) (j : ℕ) : Function.Bijective (f.hmap j) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro q hq
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      rw [mk_zero]
      have hx : (f.cocycleMap₃ j x : C₂.X j) ∈ C₂.B j := (mk_zero _).1 hq
      cases j with
      | zero =>
        have : f.f 0 x = 0 := (Submodule.mem_bot S).1 hx
        have : (x : C₁.X 0) = 0 := (hs 0).1 (by rw [this, map_zero])
        rw [this]; exact Submodule.zero_mem _
      | succ j =>
        obtain ⟨y, hy⟩ := hx
        have hc : g.f j y ∈ LinearMap.ker (C₃.d j) := by
          rw [LinearMap.mem_ker, ← g.comm, hy]
          have : f.f (j + 1) x ∈ LinearMap.ker (g.f (j + 1)) := by rw [← (hs _).2.2]; exact ⟨_, rfl⟩
          exact this
        have h0 : (Submodule.Quotient.mk ⟨_, hc⟩ : C₃.H j) = 0 := (h3 j).elim _ _
        obtain ⟨u, w, hw, rfl⟩ := lift f g hs y ((mk_zero _).1 h0)
        refine ⟨u, (hs (j + 1)).1 ?_⟩
        rw [f.comm, ← add_zero (C₂.d j (f.f j u)), ← d_B w hw, ← map_add]
        exact hy
  · intro q
    induction q using Submodule.Quotient.induction_on with
    | H y =>
      have hc : g.f j y ∈ LinearMap.ker (C₃.d j) := by
        rw [LinearMap.mem_ker, ← g.comm, LinearMap.mem_ker.1 y.2, map_zero]
      have h0 : (Submodule.Quotient.mk ⟨_, hc⟩ : C₃.H j) = 0 := (h3 j).elim _ _
      obtain ⟨u, w, hw, hu⟩ := lift f g hs y.1 ((mk_zero _).1 h0)
      have hdu : C₁.d j u = 0 := (hs (j + 1)).1 (by
        rw [f.comm, map_zero]
        have : f.f j u = y.1 - w := by rw [hu, add_sub_cancel_right]
        rw [this, map_sub, LinearMap.mem_ker.1 y.2, d_B w hw, sub_zero])
      refine ⟨Submodule.Quotient.mk ⟨u, LinearMap.mem_ker.2 hdu⟩, ?_⟩
      show Submodule.Quotient.mk (f.cocycleMap₃ j ⟨u, LinearMap.mem_ker.2 hdu⟩) = Submodule.Quotient.mk y
      rw [Submodule.Quotient.eq]
      show f.f j u - y.1 ∈ C₂.B j
      rw [hu, sub_add_cancel_left]
      exact Submodule.neg_mem _ hw

include hs in
theorem acyc_of_bij (hb : ∀ j, Function.Bijective (f.hmap j)) (j : ℕ) : Subsingleton (C₃.H j) := by
  suffices H : ∀ q : C₃.H j, q = 0 from ⟨fun a b => (H a).trans (H b).symm⟩
  intro q
  induction q using Submodule.Quotient.induction_on with
  | H z =>
    rw [mk_zero]
    obtain ⟨y, hy⟩ := (hs j).2.1 z.1
    obtain ⟨x, hx⟩ := mem_ker f g hs (C₂.d j y) (by rw [g.comm, hy, LinearMap.mem_ker.1 z.2])
    have hdx : C₁.d (j + 1) x = 0 := (hs (j + 2)).1 (by rw [f.comm, hx, C₂.dd, map_zero])
    have hx0 : (Submodule.Quotient.mk ⟨x, hdx⟩ : C₁.H (j + 1)) = 0 := by
      refine (injective_iff_map_eq_zero _).1 (hb (j + 1)).1 _ ?_
      show Submodule.Quotient.mk (f.cocycleMap₃ (j + 1) ⟨x, hdx⟩) = 0
      rw [mk_zero]; exact ⟨y, hx.symm⟩
    obtain ⟨x', hx'⟩ := (mk_zero _).1 hx0
    have hc : y - f.f j x' ∈ LinearMap.ker (C₂.d j) := by
      rw [LinearMap.mem_ker, map_sub, ← f.comm, hx']; exact sub_eq_zero.2 hx.symm
    obtain ⟨q, hq⟩ := (hb j).2 (Submodule.Quotient.mk ⟨_, hc⟩)
    induction q using Submodule.Quotient.induction_on with
    | H u =>
      have : (f.f j u.1 - (y - f.f j x')) ∈ C₂.B j := by
        have := (Submodule.Quotient.eq _).1 hq
        exact this
      have hg := g_B g _ this
      have e : g.f j (f.f j u.1 - (y - f.f j x')) = - z.1 := by
        have h1 : ∀ v, g.f j (f.f j v) = 0 := fun v => by
          have : f.f j v ∈ LinearMap.ker (g.f j) := by rw [← (hs j).2.2]; exact ⟨v, rfl⟩
          exact this
        rw [map_sub, map_sub, h1, h1, hy]; abel
      rw [e] at hg
      simpa using Submodule.neg_mem _ hg
end
end AcyclicIffBijective
end IntegralDuality
end
end
section

open CategoryTheory

namespace IntegralDuality
namespace ReductionSequenceMaps

section
variable {X : ℕ → Type} (t : ∀ k, X (k + 1) → X k)

def dnR (r : ℕ) : ∀ i, X (r + i) → X r
  | 0 => id
  | i + 1 => fun x => dnR r i (t (r + i) x)

abbrev sequenceFunctor : ℕᵒᵖ ⥤ Type := Functor.ofOpSequence (X := X) fun k => TypeCat.ofHom (t k)

theorem sequenceFunctor_map_succ (k : ℕ) (x : X (k + 1)) :
    (sequenceFunctor t).map (homOfLE (Nat.le_add_right k 1)).op x = t k x := by
  rw [Functor.ofOpSequence_map_homOfLE_succ]; rfl

theorem sequenceFunctor_map_eq {a b : ℕ} (f g : Opposite.op b ⟶ Opposite.op a) (x : X b) :
    (sequenceFunctor t).map f x = (sequenceFunctor t).map g x := by
  rw [Subsingleton.elim f g]

theorem sequenceFunctor_map_comp {a b c : ℕᵒᵖ} (f : a ⟶ b) (g : b ⟶ c) (x : (sequenceFunctor t).obj a) :
    (sequenceFunctor t).map g ((sequenceFunctor t).map f x) = (sequenceFunctor t).map (f ≫ g) x := by
  rw [Functor.map_comp]; rfl

theorem sequenceFunctor_map_eq_iteratedTransition (r i : ℕ) (h : r ≤ r + i) (x : X (r + i)) :
    (sequenceFunctor t).map (homOfLE h).op x = dnR t r i x := by
  induction i with
  | zero => rw [sequenceFunctor_map_eq t _ (𝟙 _), CategoryTheory.Functor.map_id]; rfl
  | succ i ih =>
    refine (sequenceFunctor_map_eq t _ ((homOfLE (Nat.le_add_right (r + i) 1)).op ≫ (homOfLE (Nat.le_add_right r i)).op) x).trans ?_
    refine (sequenceFunctor_map_comp t _ _ x).symm.trans ?_
    exact (congrArg _ (sequenceFunctor_map_succ t (r + i) x)).trans (ih _ _)

def predicateSubfunctor (r : ℕ) (Q : X r → Prop) : ℕᵒᵖ ⥤ Type where
  obj k := {x : X k.unop // ∀ h : r ≤ k.unop, Q ((sequenceFunctor t).map (homOfLE h).op x)}
  map {a b} f := TypeCat.ofHom fun x => ⟨(sequenceFunctor t).map f x.1, fun h => by
    have := x.2 (h.trans (leOfHom f.unop))
    exact (congrArg Q ((sequenceFunctor_map_comp t f _ x.1).trans (sequenceFunctor_map_eq t _ _ x.1))).mpr this⟩
  map_id a := by
    ext x
    show (sequenceFunctor t).map (𝟙 a) x.1 = x.1
    rw [CategoryTheory.Functor.map_id]; rfl
  map_comp f g := by
    ext x
    show (sequenceFunctor t).map (f ≫ g) x.1 = (sequenceFunctor t).map g ((sequenceFunctor t).map f x.1)
    exact (sequenceFunctor_map_comp t f g x.1).symm

theorem bad_sec [∀ k, Finite (X k)] [∀ k, Nonempty (X k)] (r : ℕ) (Q : X r → Prop)
    (h : ∀ i, ∃ x : X (r + i), Q (dnR t r i x)) :
    ∃ z : ∀ k, X k, (∀ k, t k (z (k + 1)) = z k) ∧ Q (z r) := by
  have : ∀ k, Finite ((predicateSubfunctor t r Q).obj k) := fun k => Subtype.finite
  have : ∀ k, Nonempty ((predicateSubfunctor t r Q).obj k) := fun k => by
    obtain ⟨k⟩ := k
    by_cases hk : r ≤ k
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
      obtain ⟨x, hx⟩ := h i
      exact ⟨⟨x, fun h' => by rwa [sequenceFunctor_map_eq_iteratedTransition]⟩⟩
    · exact ⟨⟨Classical.arbitrary _, fun h' => absurd h' hk⟩⟩
  obtain ⟨s, hs⟩ := nonempty_sections_of_finite_inverse_system (predicateSubfunctor t r Q)
  refine ⟨fun k => (s (Opposite.op k)).1, fun k => ?_, ?_⟩
  · have := congrArg Subtype.val (hs (homOfLE (Nat.le_add_right k 1)).op)
    exact (sequenceFunctor_map_succ t k _).symm.trans this
  · have := (s (Opposite.op r)).2 le_rfl
    rwa [sequenceFunctor_map_eq t _ (𝟙 _), CategoryTheory.Functor.map_id] at this
end

theorem iteratedTransition_naturality {Y Z : ℕ → Type} (tY : ∀ k, Y (k + 1) → Y k) (tZ : ∀ k, Z (k + 1) → Z k) (Θ : ∀ k, Y k → Z k)
    (r i : ℕ) (h : ∀ k, r ≤ k → k < r + i → ∀ y, Θ k (tY k y) = tZ k (Θ (k + 1) y)) :
    ∀ y : Y (r + i), Θ r (dnR tY r i y) = dnR tZ r i (Θ (r + i) y) := by
  induction i with
  | zero => intro y; rfl
  | succ i ih =>
    intro y
    show Θ r (dnR tY r i (tY (r + i) y)) = dnR tZ r i (tZ (r + i) (Θ (r + i + 1) y))
    rw [ih (fun k h1 h2 => h k h1 (by omega)), h (r + i) (by omega) (by omega)]

theorem eq_iteratedTransition_of_compatible {Z : ℕ → Type} {O : Type} (tZ : ∀ k, Z (k + 1) → Z k) (g : ∀ k, O → Z k)
    (h : ∀ k x, g k x = tZ k (g (k + 1) x)) (r i : ℕ) (x : O) : g r x = dnR tZ r i (g (r + i) x) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [ih]
    exact congrArg (dnR tZ r i) (h (r + i) x)

theorem iteratedTransition_pi {H : ℕ → ℕ → Type} (t : ∀ n k, H n (k + 1) → H n k) (r i : ℕ) (y : ∀ n, H n (r + i)) :
    dnR (X := fun k => ∀ n, H n k) (fun k x n => t n k (x n)) r i y = fun n => dnR (t n) r i (y n) := by
  induction i with
  | zero => rfl
  | succ i ih => exact ih _

end ReductionSequenceMaps
end IntegralDuality
end
section

open Filter

noncomputable section
namespace IntegralDuality
namespace UltraproductAnnihilatorLift
open ChangeOfWeight

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
  (𝔇 : PatchedFunctor A Δ Tp U) (M : ProfiniteCoefficientModule A Δ) (j : ℕ)

abbrev CohomologyUltraproduct₂ (k : ℕ) : Type := UPr U 𝔇.H fun n => (𝔇.D n (M.q k)).H j
def tU (k : ℕ) : CohomologyUltraproduct₂ 𝔇 M j (k + 1) → CohomologyUltraproduct₂ 𝔇 M j k := ChangeOfWeight.upMap U fun n => (𝔇.map n (M.tr k)).hmap j
def tN (n k : ℕ) : (𝔇.D n (M.q (k + 1))).H j → (𝔇.D n (M.q k)).H j := (𝔇.map n (M.tr k)).hmap j
abbrev dN (n r i : ℕ) : (𝔇.D n (M.q (r + i))).H j → (𝔇.D n (M.q r)).H j :=
  ReductionSequenceMaps.dnR (X := fun k => (𝔇.D n (M.q k)).H j) (tN 𝔇 M j n) r i

theorem exists_smul_iteratedTransition_eq_zero (u : ∀ n, 𝔇.H n) (hann : u ∈ (𝔇.PatchedCohomologyLimit M j).annihilator) (r : ℕ) :
    ∃ i, ∀ x : CohomologyUltraproduct₂ 𝔇 M j (r + i), u • ReductionSequenceMaps.dnR (tU 𝔇 M j) r i x = 0 := by
  by_contra hc
  push Not at hc
  have : ∀ k, Finite (CohomologyUltraproduct₂ 𝔇 M j k) := fun k => AdicFiniteQuotient.finite_finiteCohomologyUltraproduct 𝔇 (M.q k) j
  obtain ⟨z, hz, hr⟩ := ReductionSequenceMaps.bad_sec (tU 𝔇 M j) r (fun y => u • y ≠ 0) hc
  have hmem : z ∈ 𝔇.PatchedCohomologyLimit M j := fun k => hz k
  exact hr (congrFun (Submodule.mem_annihilator.1 hann z hmem) r)

theorem iteratedTransition_quotient_mk (r i : ℕ) (y : ∀ n, (𝔇.D n (M.q (r + i))).H j) :
    ReductionSequenceMaps.dnR (tU 𝔇 M j) r i (Submodule.Quotient.mk y) =
      (Submodule.Quotient.mk (fun n => dN 𝔇 M j n r i (y n)) : CohomologyUltraproduct₂ 𝔇 M j r) := by
  refine (ReductionSequenceMaps.iteratedTransition_naturality (fun k (x : ∀ n, (𝔇.D n (M.q (k + 1))).H j) n => tN 𝔇 M j n k (x n)) (tU 𝔇 M j)
    (fun k => Submodule.Quotient.mk) r i (fun k _ _ y => rfl) y).symm.trans ?_
  rw [ReductionSequenceMaps.iteratedTransition_pi (H := fun n k => (𝔇.D n (M.q k)).H j) (fun n => tN 𝔇 M j n)]

theorem up_kill (u : ∀ n, 𝔇.H n) (r i : ℕ)
    (h : ∀ x : CohomologyUltraproduct₂ 𝔇 M j (r + i), u • ReductionSequenceMaps.dnR (tU 𝔇 M j) r i x = 0) :
    ∀ᶠ n in (U : Filter ℕ), ∀ y, u n • dN 𝔇 M j n r i y = 0 := by
  classical
  by_contra hc
  have hc' : ∀ᶠ n in (U : Filter ℕ), ∃ y, u n • dN 𝔇 M j n r i y ≠ 0 := by
    have := Ultrafilter.eventually_not.2 hc
    filter_upwards [this] with n hn
    push Not at hn
    exact hn
  let y : ∀ n, (𝔇.D n (M.q (r + i))).H j := fun n =>
    if hn : ∃ y, u n • dN 𝔇 M j n r i y ≠ 0 then hn.choose else 0
  have h0 := h (Submodule.Quotient.mk y)
  rw [iteratedTransition_quotient_mk, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h0
  have h0' : ∀ᶠ n in (U : Filter ℕ), u n • dN 𝔇 M j n r i (y n) = 0 := h0
  obtain ⟨n, hn1, hn2⟩ := (h0'.and hc').exists
  simp only [y, dif_pos hn2] at hn1
  exact hn2.choose_spec hn1
end

end UltraproductAnnihilatorLift
end IntegralDuality
end
end
