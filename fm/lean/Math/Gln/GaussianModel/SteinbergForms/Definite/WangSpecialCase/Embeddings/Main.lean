import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Model.Main
import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Modules.Main
import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.ClassCount.Main
import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Embeddings.RealAutomorphismInvariance
import Gln.GaussianModel.SteinbergForms.Definite.FarClasses.Classes

noncomputable section
namespace SteinbergForms.Definite.Wang
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter MeasureTheory Minors Descent

variable [Datum] {e : LeafGroup → ℝ} {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E : Lin} [Tensor E] [Complete E] [IsRich E]
  {𝔰 : Scope C E} {S : O.Stretch} {𝒱 : Ultrafilter ℕ} {𝓜 : SteinbergForms.Model 𝔰} {𝔊 : GroundField S 𝒱} {X : SteinbergForms.Variety 𝔊.K 𝔾 Lam.Point} {U : Wide}

theorem Turns.rank_le (Q : Turns U) (τ : SteinbergForms.Model.IsLimitOfLamination 𝓜 𝔊 X) (apt : IsApt C X) (respects : ∀ i, Respects τ (Q.h i)) (test : IsTest U e) (zero : ∫ u, e u = 0)
    {B : Basis 𝓜 e} {ρ} (rep : B.Represents (Far.toSym 𝔰 U) ρ) {u : Q.ι → Far.pairs U C} (eq : ∀ i, (u i).1 = (1, Q.h i)) :
    (∑ i, ρ (u i)).rank ≤ n ^ 2 * Module.finrank ℝ (Q.steinberg e) := by
  obtain ⟨s, addr, r, pos, c, acts, rel⟩ := Q.exists_relation test zero
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have int := test.isFinite.integrable
  have sym (i) : (Far.toSym 𝔰 U (u i)).1 = (1, Q.h i) := by simp [eq]
  refine FrameExtension.rank_le (τ := τ) (t := (s · |>.h)) apt int rep (fun i => by rw [sym]; rfl) (fun i => ?_) acts ?_
  · obtain ⟨_, h⟩ := addr i
    rw [h]; exact FrameExtension.moves τ (Q.mem i) (sym i) rfl (respects i _ _ (sym i) rfl)
  rw [FrameExtension.translates_eq τ s test]
  intro _ _ _ _ _ _ V _ a adic Y v b
  obtain ⟨small, w, emb⟩ := FrameExtension.exists_whole X
  let : MulAction 𝔾 ((FrameExtension.whole 𝔾).Points Lam.Point) := OpenHom.instMulActionCarrierPoints _
  exact (sum_crossing _).trans (rel.obeys ⟨FrameExtension.whole 𝔾, X, apt.frames, small, apt.roomy, a.comp w⟩ (by rwa [SteinbergForms.Variety.Ext.comp_emb, emb])
    Function.surjective_id int b)

end SteinbergForms.Definite.Wang
