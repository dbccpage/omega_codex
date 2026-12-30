import Gln.GaussianModel.RankTwo.SignComparison.Cuts.StrongLimit
import Gln.GaussianModel.RankTwo.SignComparison.Cuts.Scaling.Main
import Gln.GaussianModel.RankTwo.Descent.FarNearClasses

noncomputable section
namespace RankTwoForms.Same
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Planes Points Descent Surf Filter
open scoped RealInnerProductSpace
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {φ : Lattices.Lat → ℝ} {E : Coeff S} {v : E.surf.Prim}

theorem Cuts.eventually_nef {B : Shallow S} {η} {e : E.Hom B.coeff} (h : NearAt φ B η) (hv : ∀ X, ⟪X, v⟫ = ⟪e.prim X, η⟫) :
    ∀ᶠ a : ℝ in atTop, Nef ((fun _ => a, v) : E.surf.SystemClass₂) ∧ Nef ((fun _ => a, -v) : E.surf.SystemClass₂) := (Descent.IsNear.nef (S := S) |B.ξ| h.isType).mono fun a n => by
  have down {D v} (n : Nef ((fun _ => a, D) : B.coeff.surf.SystemClass₂)) (k : ∀ X, ⟪X, v⟫ = ⟪e.prim X, D⟫) : Nef ((fun _ => a, v) : E.surf.SystemClass₂) :=
    e.ground.change.nef_of_dot n fun β => by simp only [dot]; rw [real_inner_comm β.2, k, real_inner_comm]; rfl
  replace n := n _ _ _ _ le_rfl h
  exact ⟨down n.1 hv, down n.2 (by simpa using hv)⟩

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Y : Coordinate W} {R : S.Realises Y} {F : Far W} {f : SitedFieldEmbedding S.const.lin F.K}
  {good : F.IsGood R f} {e : E.Hom (huge good 0).coeff}

theorem Halves.hasKnives {η} (h : Halves φ e η) (n : NearAt φ _ η) (hv : ∀ X, ⟪X, v⟫ = ⟪e.prim X, η⟫) : HasKnives v := by
  obtain ⟨b, b0, nef⟩ := ((eventually_gt_atTop 0).and (eventually_forall_ge_atTop.2 (Cuts.eventually_nef n hv))).exists
  have w0 : 0 < (20 * b)⁻¹ := by positivity
  have eq (a : ℝ) (v : E.surf.Prim) : (20 * b)⁻¹ • ((fun _ => 20 * b * a, v) : E.surf.SystemClass₂) = (fun _ => a, (20 * b)⁻¹ • v) := Prod.ext (funext fun _ => by simp; field) rfl
  refine Cuts.hasKnives_of_lines w0 (fun a l => h.hasLines n hv (eq a v ▸ (nef _ (by nlinarith)).1.smul w0.le)) ?_
  rw [← neg_smul]
  refine h.hasLines n hv ?_
  rw [neg_smul, ← smul_neg, ← eq]
  exact (nef _ (by linarith)).2.smul w0.le

end RankTwoForms.Same
