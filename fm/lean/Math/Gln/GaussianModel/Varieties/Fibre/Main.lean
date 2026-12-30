import Gln.GaussianModel.Varieties.Fibre.Residues

noncomputable section
namespace GaussianVarieties.Fibre
open Weil GaussianCohomology Setting Ground

variable [Ground] [RamanujanBound.IsHard (GaussianFoundations.Laurent.lin R)] [GaussianFoundations.Laurent.AlgClosed R]

theorem perms_eq_zero (X : Factor) (i : ℕ) {m : ℕ} (c : Equiv.Perm (Fin m) → ℝ) (h : perms (scaled germs) (Λ.mult (Λ.ω (S := X.blocks) (base X).var germs () ^ i)) c = 0) :
    perms (X := X) (ordinary R) (CorrespondenceSpace.mult (ClassSpace.logLine ((base X).e.system ()).deg ^ i)) c = 0 := by
  obtain rfl | _ := eq_zero_or_neZero m
  · exact perms_zero h
  obtain ⟨S⟩ := nonempty_scalars X m
  obtain ⟨s, count, spans⟩ := Generic.exists_special (P := X) (m := m) germs ((curve.blocks false).var S.A) ((X.power m).var S.A)
  obtain ⟨v, giant, ⟨f⟩⟩ := Integral.exists_giant_family S.A S.pos count (MeasureTheory.ae_all_iff.2 fun a : ℚ => MeasureTheory.ae_all_iff.2 fun b : ℚ =>
    Integral.ae_order (Pascal.admissible_primeIntervalProduct (a := a) (b := b))) (U := fun _ _ => True) (by simp)
  refine perms_of_giant ((curve.blocks false).var S.A) (f.good (((X.power m).var S.A).prod ((X.power m).var S.A)) Sum.isLeft Generic.moving S.suits)
    (fun _ x => germs_const ▸ onOps_const 1 x) S.general (spans _ _ (Integral.subset_tame s)) Nat.hyperfilter_le_atTop (fun t => ?_) h
  obtain ⟨-, order, remote, r, lt, h⟩ := giant t
  change Fibre.IsLargePrimePlace _ ((f.root t).place S.A (f.q t) _)
  rw [show f.q t = 1 by simpa using (f.modulus t).symm]
  exact isLargePrimePlace_place _ _ h lt S.pos remote order

end GaussianVarieties.Fibre
