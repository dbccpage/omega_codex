import Gln.GaussianModel.Ramanujan.Cycles.Hypersurface.SubvarietyDegree
import Gln.GaussianModel.Ramanujan.Cycles.Hypersurface.Dominant
import Gln.GaussianModel.Ramanujan.Cycles.Hypersurface.SpecialFibre
import Gln.GaussianModel.Ramanujan.Cycles.Hypersurface.ContractionExactness
import Gln.GaussianModel.Ramanujan.Cycles.Hypersurface.Special
import Gln.GaussianModel.Ramanujan.Variety.Dimension.GeneralPosition

noncomputable section
namespace RamanujanBound.Variety
open Test
variable {k : Type} [Field k] [IsAlgClosed k] {X V : Variety k} [V.Projective] [V.Integral] {Γ M : Type} [Group Γ] [AddCommGroup M]
  [Module ℂ M] {C : X.Covering Γ} {D : V.Covering Γ} [D.Smooth] {ρ : Representation ℂ Γ M} {N : Set M}

theorem Covering.Averages.lefschetz (H : C.Averages ρ N) (f : D.Hom C) [f.Linear] (B : V.Params) {ω : V.G} (free : V.Generated ω)
    (L : V.System (Option Unit)) (dominant : (B.sum (.single L)).Dominant f.toMap) (pencil : ω - L.deg ∈ V.generic.cone)
    (regular : B.Regular) (integral : (V.cut B.ideal).Integral)
    {z : V.Point} (hz : z ∈ D.Z) (le : B.ideal ≤ z.ideal) (transverse : ∀ y, z ≤ y → B.Transverse y)
    (smooth : (V.cut z.ideal).SmoothAlong ⊥) (small : 2 * z.dim + Fintype.card B.τ < V.dim)
    (generate : ∀ y, z ≤ y → ∀ a ∈ z.ideal, ∃ b ∉ y.ideal, b * a ∈ Ideal.span (V.deg ω ∩ z.ideal : Set V.A))
    {φ : D.Test ρ} (h : B.theta (chern ω φ) = 0) : D.against ρ z φ ∈ N := by
  obtain ⟨w, hw, m, special⟩ := Params.exists_special le small generate
  obtain ⟨T, rfl⟩ := free.exists_system V.dim.lt_succ_self
  obtain ⟨c, hc, n⟩ := pencil
  obtain ⟨S, deg, e, zero, i, n⟩ : ∃ S : V.System (Option (Fin V.dim.succ ⊕ Option Unit)), S.deg = T.deg ∧ S.val none = w ∧
      ∑ i, S.val (some (.inr i)) * L.val i = 0 ∧ ∃ i, S.val (some (.inr i)) ∉ V.generic.ideal := by
    refine ⟨⟨T.deg, (·.elim w (Sum.elim T.val (·.elim (c * L.val ()) fun _ => -(c * L.val none)))), ?_,
      T.irr_le.trans (Ideal.radical_mono (Ideal.span_mono (Set.range_subset_iff.2 fun i => ⟨some (.inl i), rfl⟩)))⟩, rfl, rfl, by simp; ring, ?_⟩
    · rintro (_ | _ | _ | _)
      exacts [hw, T.mem _, V.mul_mem hc (L.mem _), neg_mem (V.mul_mem hc (L.mem _))]
    obtain ⟨_ | _, n'⟩ := L.exists_val_notMem V.generic
    exacts [⟨some (), neg_mem_iff.not.2 (V.generic.isPrime.mul_notMem n n')⟩, ⟨none, V.generic.isPrime.mul_notMem n n'⟩]
  subst e
  let E := D.comap S.hyperMap
  let π : E.Hom D := D.hom _
  have : E.Smooth := ⟨S.smoothAlong_hyper Smooth.out⟩
  obtain ⟨i, _, e, ideal⟩ := S.exists_lift m
  have pt y : π.pt (i.pt y) = (V.cutMap z.ideal).pt y := by rw [← e, Map.pt_comp S.hyperMap]
  let j : (D.comap (V.cutMap z.ideal)).Hom E := ⟨i, fun {y} => by rw [π.mem_Z, pt]; exact (D.hom _).mem_Z,
    fun _ _ => (congrArg₂ D.move (pt _) (pt _)).symm⟩
  have gen : generic _ ∈ (D.comap (V.cutMap z.ideal)).Z := (D.hom _).mem_Z.2 (by simpa using hz)
  have : IsDomain (V.cut z.ideal).A := Ideal.Quotient.isDomain _
  rw [against, LinearMap.comp_apply, ← show π.comp j = D.hom _ from Hom.ext congr(($e).ring) congr(($e).deg), Hom.pull_comp,
    j.degreeOn_pull (.of_comp (f := S.hyperMap) (g := i) ((congrArg Map.Embeds e).mpr (Map.embeds_cut _))) gen]
  refine H _ E (f.comp π) (S.params B) (dominant.hyper S zero n)
    (S.regular_params (regular.snoc fun b n m => special z le_rfl b n (Ideal.mem_sup_left m))) _ (j.mem_Z.1 gen) (fun y hy => ?_) _ ?_
  · have l : z ≤ π.pt y := π.le_pt.2 (le_sup_left.trans (ideal.ge.trans hy))
    obtain ⟨_, Q⟩ := ((Smooth.out (C := D)).regular.mono (zeros_anti hz)).isLocalCompleteIntersection_of_regularAlong smooth.regular _ l
    obtain ⟨_, Q⟩ := (transverse _ l).exists_equations le l Q
    obtain ⟨_, Q⟩ := Q.next (w := S.form none) l m (B.ofList_forms ▸ special _ l)
    exact ⟨_, ideal ▸ S.equations_params (ideal.ge.trans hy) Q⟩
  rw [Params.theta_sum, Params.theta_comm, Params.theta_single, ← B.pull_theta π]
  simpa only [Fintype.card_option (α := Fin _ ⊕ _), Nat.add_sub_cancel] using S.chern_pow_hyper (η := π.pull (B.theta φ))
    (by rw [← π.pull_chern, ← B.theta_chern, deg, h, map_zero])

end RamanujanBound.Variety
