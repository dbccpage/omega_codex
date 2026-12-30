import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Functor.FiniteTestLift
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.FirstTest.GradedModule

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Prime.Lift

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Finset GenericFibreTheory.Rational
open GaussianFoundations.Laurent (OpField)
open Grand.Lift (Carrier)
open Grand.Limit (Divisors)
open FormsAsCovers.Summit.Far.Lift (numbers huge huge_pos Lifts Support)
open Language.Thick (coh)

variable {G B S K R L P : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} [NeZero r] {𝔸 : Axes 𝒜 r}
  {A : Rich 𝔸} [OpField K] [Algebra ℚ K] [Ring R] [Algebra ℚ R] [BigLength R] [Ring L] [BigLength L] {D : Support A} {e ν : ℝ}

def Pencil.IsClose {X Z : Ops (Far.Lift.Sym A) (Spaces R)} {M} (p : Pencil D X M) (π : Z ⟶ X) (e : ℝ) : Prop :=
  len (M.obj (low D)) ≤ rank (π.f ≫ p.fst) + e ∧ len (M.obj (high D)) ≤ rank (π.f ≫ p.snd) + e ∧ rank (Z.e .row) ≤ rank (π.f ≫ p.snd) + e

theorem Pencil.IsClose.abs_le {X Z : Ops (Far.Lift.Sym A) (Spaces R)} {M} {p : Pencil D X M} {π : Z ⟶ X} (l : p.IsClose π e) {t : 𝔸.Mod R → ℝ} {F} (h : D.IsTest t) (has : D.Has F)
    (reg : ∀ n ∈ Icc 1 (numbers r).N, Transport.Frame.irreg F (n • D.h) ≤ e) (v : M ≅ coh 0 F) : |D.length t Z - ((Far.Lift.charge D.h F).re + t F)| ≤ huge r * e := by
  have := (GrMod.isIso_iff v.hom).1 inferInstance
  have key {a} {π : Z.obj ⟶ M.obj a} (l : len (M.obj a) ≤ rank π + e) : len (cokernel (π ≫ v.hom.app a)) ≤ e := by
    linarith [len_cokernel (π ≫ v.hom.app a), rank_comp_mono π (v.hom.app a), len_congr (asIso (v.hom.app a))]
  refine Support.Near.abs_le ⟨(π.f ≫ p.fst) ≫ v.hom.app _, (π.f ≫ p.snd) ≫ v.hom.app _, has, reg, ?_, fun x => ?_, fun f m => ?_, ⟨key l.1, key l.2.1⟩, ?_⟩ h
  · simp only [Category.assoc, reassoc_of% π.comm]; simp [p.row]
  · simp only [Category.assoc, reassoc_of% π.comm]; simp [p.sec, v.hom.comm]
  · have := p.inverts _ m
    have k : fraction D M f ≫ M.act _ (low D + f.1.u.g) f.1.u.x = M.act _ _ (f.1.s f.2).x := by
      rw [← cancel_epi (M.act (low D - f.1.u.g) _ f.1.u.x), p.inverts.fraction_assoc m, M.act_comp (by simpa [f.1.deg] using (f.1.s f.2).mem), M.act_comp (by simpa using f.1.u.mem)]
      exact congrArg _ (Subring.mem_center_iff.1 (f.1.s f.2).cen.2 _)
    simp only [Category.assoc, reassoc_of% π.comm, p.frac, p.inl_fst_assoc, ← v.hom.comm, reassoc_of% k]
  rw [rank_comp_mono _ (v.hom.app _)]; exact l.2.2

variable {τ : Probe 𝔸 A} (V : Carrier K R) (pos : 0 < (moduleLength R V.V).toReal)

include pos

theorem Probe.size_le_len (X) : τ.size V X ≤ len X.obj :=
  (div_le_iff₀' pos).2 ((div_le_iff₀' huge_pos).2 (((τ.isTest R).length_le _).trans_eq (congrArg _ (len_onSpaces V X.obj))))

theorem Probe.Weighs.close {g Q} (w : τ.Weighs (K := K) g Q ν e) {X Z : Ops (Far.Lift.Sym A) (Spaces Kᵐᵒᵖ)} {N} {p : Pencil τ.D X N} {π : Z ⟶ X} (l : p.IsClose π e)
    (i : N ≅ moved τ.f g (coh 0 Q)) : |τ.size V Z - ν / huge r| ≤ e := by
  obtain ⟨j⟩ := nonempty_coh_onCx_iso V τ.f g Q
  have scale {U W} {x} (f : X.obj ⟶ W) {y : U ⟶ U} (k : x = rank ((onSpaces V).map y)) (l : rank y ≤ rank (π.f ≫ f) + e) :
      x ≤ rank ((onSpaces V).map π.f ≫ (onSpaces V).map f) + (moduleLength R V.V).toReal * e := by rw [k, ← Functor.map_comp, rank_onSpaces, rank_onSpaces, ← mul_add]; gcongr
  have key := Pencil.IsClose.abs_le (p := p.map (onSpaces V)) (π := (onOps _ (onSpaces V)).map π) ⟨scale p.fst (y := 𝟙 (N.obj (low τ.D))) (by simp) (by simpa using l.1),
    scale p.snd (y := 𝟙 (N.obj (high τ.D))) (by simp) (by simpa using l.2.1), scale p.snd rfl l.2.2⟩ (τ.isTest R) (w.has V) (w.irreg_le V) ((GrMod.mapCoefficientsFunctor 𝒜 (onSpaces V)).mapIso i ≪≫ j.symm)
  have h := huge_pos (r := r)
  rw [w.eq V pos, ← mul_assoc, ← div_le_iff₀' (by positivity), ← abs_of_pos (mul_pos h pos), ← abs_div, sub_div] at key
  refine (congrArg _ (congrArg₂ _ (div_div ..) ?_)).trans_le key
  field_simp

set_option maxHeartbeats 800000 in
theorem Fits.isoError_le [Divisors P] {X : Summit.Model P r} {H} {z W h a : Deg H} (k : Fits X z W h) {t : Generic.Test (X.self.all.axes H)} {ε : ℝ}
    (test : ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], k.support.IsTest (R := R) (ε * t ·)) {T : Halves (X.self.all.deg H)} (true : T.IsTrue) (pW : 0 ≤ W.1)
    (scale : ∀ {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] (V : Carrier K R) {E}, 0 < (moduleLength R V.V).toReal → Generic.IsAway X.self z E → Large.Nil ((X.self.all.cox H).form W) E.obj →
      t ((Summit.Near.Second.wildTensorOnComplex V (Root.odd X H).axes 0).obj E) = (moduleLength R V.V).toReal * t E) {Λ : _ ⥤ Spaces L} (l : Lifts Λ ((k.probe (Root.odd X H) test).size V)) {b : ℕ}
    {Q : (X.self.all.axes H).Mod Kᵐᵒᵖ} (has : (Generic.kind X.self z (b • W)).Has h Q) (reg : ∀ n ∈ Icc 1 (numbers r).N, Transport.Frame.irreg Q (n • h + a) ≤ e) {Y Z}
    {p : Pencil k.support Y (T.part (coh 0 Q) a)} {π : Z ⟶ Y} (close : p.IsClose π e) (onto : len Y.obj ≤ rank π.f + 2 * e) : isoError (Λ.map π) ≤ 6 * e := by
  have eq := true.odd_eq_axes_ring
  obtain ⟨od, ev, x, y, u, v⟩ := T
  subst eq
  have w := k.weighs (f := Root.odd X H) test pW (First.has_tw k.ample has a) (fun n m => (Transport.Frame.irreg_tw ..).trans_le (reg n m)) fun V => scale V
  obtain ⟨i⟩ := Halves.exists_iso (𝔸 := X.self.all.axes H) ⟨_, ev, x, y, u, v⟩ (coh 0 Q) a
  have : IsIso (movedHom (Root.odd X H).axes 0 (First.cohTw Q a).inv) := (GrMod.isIso_iff _).2 fun _ => (GrMod.isIso_iff (First.cohTw Q a).inv).1 inferInstance _
  replace i := i ≪≫ asIso (movedHom (Root.odd X H).axes 0 (First.cohTw Q a).inv)
  have e0 : 0 ≤ e := by linarith only [close.1, rank_le_tgt (π.f ≫ p.fst)]
  have := epi_of_epi_fac p.inl_fst; have := epi_of_epi_fac p.inr_snd
  have first := abs_le.1 (w.close V pos close i)
  have second := abs_le.1 (w.close V pos (p := p) (π := 𝟙 _) ⟨by simpa [rank_of_epi], by simpa [rank_of_epi],
    le_add_of_le_of_nonneg (by simpa [p.row] using rank_comp_le_left p.snd p.inr) e0⟩ i)
  have third := (Probe.size_le_len (τ := k.probe (Root.odd X H) test) V pos (cokernel π)).trans_eq ((len_congr (PreservesCokernel.iso (Ops.forget _ _) π)).trans (len_cokernel π.f))
  rw [isoError_eq, l.rank, l.len, l.len]; linarith only [first.2, second.1, third, onto]

end FormsAsCovers.Summit.Prime.Lift
