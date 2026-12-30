import Gln.GaussianModel.RankTwo.Descent.DirectImage.Closure.TermTransport
import Gln.GaussianModel.RankTwo.Descent.Classes.Specialisation

noncomputable section
namespace RankTwoForms.Descent.Presented.IsModel
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology
variable {Ω k k' : Lin} [Tensor Ω] [Complete Ω] [Tensor k] [Complete k] [IsRich k] [Tensor k'] [Complete k'] [IsRich k'] {S : GenericSurface Ω}
  {f : SitedFieldEmbedding S.const.lin k} {f' : SitedFieldEmbedding S.const.lin k'} {Y : Presented k S} {P : k.Sub Unit → Ω.Sub Unit → ℝ → Prop} {d : ℝ} {X : ℕ → Sys (Fun k)}

theorem map (h : Y.IsModel f P d X) (x : Galois.Point k k') (c : x.comp f.toPoint = f'.toPoint) {Y' : Presented k' S} {P'}
    (s : Y.sites ⊆ Y'.sites) (w : Y'.source = x Y.source) (u : Y'.unit = Y.unit) (t : ∀ J A δ, On Y'.sitesᶜ A → P J A δ → P' (x J) A δ) :
    Y'.IsModel f' P' d fun n => Fun.sys x (X n) := by
  classical
  have p : (S.surf.map f).IsPoint (S.surf.map f') x := ⟨_, _, _, S.surf, f, f', S.surf.isChange f, S.surf.isChange f', c⟩
  obtain ⟨C, η, pos, shares⟩ := h.copies
  choose C' new using fun n => (C n).exists_point s w (h.le n) c u t
  refine ⟨p.rational h.rational h.le, (Finset.sum_le_sum fun i _ => p.deg_le h.rational h.le i).trans h.deg,
    fun n => Image.kernel_le_iff.2 ((Fun.point x).mono (h.le n)), C', (η <| · / 3), fun _ _ => pos _ (by positivity), fun a a0 a1 e e0 𝒱 v => ?_⟩
  refine (shares a a0 a1 _ (lt_min e0 one_half_pos) (𝒱.image fun p => (p.1, p.2.1, p.2.2 / 3)) (Finset.forall_mem_image.2 fun p m => ?_)).mono
    fun n => new n _ _ _ _ fun p m => ⟨(v p m).1, Finset.mem_image_of_mem _ m⟩
  obtain ⟨p0, z, z1, l, b⟩ := v p m
  exact ⟨by positivity, z, z1, by nlinarith [sq_nonneg z], b⟩

theorem basis (h : Y.IsModel f P d X) {Y' : Presented k S} {P' R} (s : Y.sites ⊆ Y'.sites) (o : On Y'.sites R) (i : GraphIso R ⊥ Y.source ⊥ Y'.source)
    (u : Y'.unit = Y.unit) (t : ∀ J A δ, On Y'.sitesᶜ A → P J A δ → P' (R.relImage J) A δ) :
    ∃ X', Y'.IsModel f P' d X' ∧ (family S f).Covers X X' ∧ (family S f).Covers X' X := by
  obtain ⟨C, η, pos, shares⟩ := h.copies
  choose X' C' le turns new using fun n => (C n).exists_basis (f := f) (h.le n) s o i u t
  rw [← (S.surf.map f).const_eq] at turns
  obtain ⟨r, deg⟩ := Image.turns_rational (V := (S.surf.map f).V) (X := X) (Y := X') turns h.rational
  refine ⟨X', ⟨r, (Finset.sum_congr rfl fun i _ => congrFun deg i).trans_le h.deg, le, C', η, pos, fun a a0 a1 e e0 𝒱 v => (shares a a0 a1 e e0 𝒱 v).mono fun n => new n _ _ _⟩, ?_⟩
  exact ⟨Varieties.covers_of_zero (.of_forall fun n => Image.turns_covers (turns n)),
    Varieties.covers_of_zero (.of_forall fun n => Image.turns_covers (Image.turns_symm (turns n)))⟩

end RankTwoForms.Descent.Presented.IsModel
