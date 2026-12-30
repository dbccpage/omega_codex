import Gln.GaussianModel.SteinbergForms.Variety.Extension.RescaledLimits
import Gln.GaussianModel.SteinbergForms.Variety.Similarity.LimitAxioms
import Gln.GaussianModel.SteinbergForms.Variety.Similarity.ExactRankLimits

noncomputable section

namespace SteinbergForms

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Cell Filter Topology Finset SteinbergForms.Frame

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {I P₀ ι A : Type} [Fintype ι] [MulAction G P₀] {E : I → Lin} [∀ i, Tensor (E i)]
  [∀ i, Complete (E i)] {P : I → Type} [∀ i, MulAction G (P i)] {𝒰 : Ultrafilter I} {t : I → Width} {S₀ : Variety Ω G P₀}
  {S : ∀ i, Variety (E i) G (P i)} {pt : ∀ i, P₀ → P i} {all : Prop}

variable (𝒰 S t) in
def Variety.limits : Set (Frame (FieldUltraproduct 𝒰 E) G (∀ i, P i)) := {U | ∃ T : ∀ i, _, (∀ i, T i ∈ (S i).frames) ∧ IsLim t T U}

variable (l : ∀ i, (S i).LimitOf S₀ (pt i) all)
include l

theorem Frame.IsLim.D_eq {T T'} {U U' : Frame (FieldUltraproduct 𝒰 E) G (∀ i, P i)} (h : IsLim t T U) (h' : IsLim t T' U') (m : ∀ i, T i ∈ (S i).frames)
    (m' : ∀ i, T' i ∈ (S i).frames) (d : Disjoint U.sites U'.sites) {ψ : Cell G} (w : S₀.bound • ψ.peak ≤ U.width) (w' : S₀.bound • ψ.peak ≤ U'.width) :
    U.D U' ψ = ulim 𝒰 fun i => (T i).D (T' i) (t i • ψ) := by
  wlog s : ψ.supp ⊆ S₀.nhd generalizing ψ T' U' with H
  · obtain ⟨n, φ, g, k, e⟩ := ψ.exists_sup_translate S₀.nhd_mem
    have := h.hasLim_space; have := h'.hasLim_space; have := h.hasLim_D h'
    rw [← e]
    refine sup_induction (p := fun ψ => U.D U' ψ = ulim 𝒰 fun i => (T i).D (T' i) (t i • ψ)) (by simp [h.space, h'.space])
      (fun _ a _ b => by simp only [scale_sup, D_sup d, D_sup (h.disjoint h' d _), a, b, ultralimit_inf]) fun j _ => ?_
    have b := smul_le_smul_of_nonneg_left (k j).2 S₀.bound_pos.le
    simpa only [D_translate_right, scale_translate]
      using H (h'.translate (g j)) (fun i => (S i).translate_mem (m' i) _) d (b.trans w) (b.trans w') (k j).1
  have := h.hasLim_space; have := h'.hasLim_space; have := h.hasLim_D h'; have := h.hasLim_box h'
  refine (h.le_D h' ψ).antisymm' (excess_eq_zero₂.1 ((exc_nonneg ..).antisymm' (le_of_forall_gt_imp_ge_of_dense fun ε p => ?_)))
  have q := mul_pos U.rk_pos U'.rk_pos
  obtain ⟨n, A, B, k, H⟩ := S₀.boxed U.width U'.width ψ _ (div_pos p q)
  choose x H using fun i => (l i).boxes H (t i) (h.pos i) _ _ (h.fits (m i) ((l i).nhd_eq ▸ s) ((l i).bound_eq ▸ w))
    (h'.fits (m' i) ((l i).nhd_eq ▸ s) ((l i).bound_eq ▸ w')) (h.disjoint h' d i) (h.width i) (h'.width i)
  have l := le_of_tendsto_of_tendsto' (tendsto_exc_ultralimit 𝒰 _ _) (((tendsto_rk_ultralimit 𝒰 _).mul (tendsto_rk_ultralimit 𝒰 _)).const_mul _) H
  simp only [ultralimit_inf, ultralimit_finsetInf, ← h.space, ← h'.space, ← h.box h', div_mul_cancel₀ _ q.ne'] at l
  exact (excess_mono₃ (le_inf (D_le ..) (Finset.le_inf fun j _ => D_le_box _ _ _ (k j))) le_rfl).trans l

namespace Variety

variable {R : Frames (FieldUltraproduct 𝒰 E) G (∀ i, P i)} (p : ∀ i, (t i).Pos)
include p

theorem exists_mirror_of_limits (b : R.bound = S₀.bound) (n : R.nhd = S₀.nhd) (s : R.frames ⊆ limits 𝒰 t S) {U : ι → _} (u : R.IsFamily U) :
    ∃ M : R.Mirror S U, ∀ x, M.IsMirrorPoint x x := by
  choose T m h using fun k => s (u.mem k)
  exact ⟨{
    filter := 𝒰, scale := t, frame i k := T k i, Parallel X Y := HasLim X ∧ Y = ulim 𝒰 X
    bound_eq i := b.trans (l i).bound_eq.symm, nhd_eq i := n.trans (l i).nhd_eq.symm, pos := p, mem i k := m k i, width i k := (h k).width i
    sites i _ _ n := (h _).disjoint (h _) (u.sites n) i, top := ⟨inferInstance, by simp⟩, space k := ⟨(h k).hasLim_space, (h k).space⟩
    D n w w' := ⟨(h _).hasLim_D (h _) _, (h _).D_eq l (h _) (m _) (m _) (u.sites n) (b ▸ w) (b ▸ w')⟩
    inf := fun ⟨_, x⟩ ⟨_, y⟩ => ⟨inferInstance, by rw [x, y, ultralimit_inf]⟩
    map f _ _ := fun ⟨_, x⟩ => ⟨inferInstance, by rw [x, ultralimit_map₂]⟩
    comap f _ _ := fun ⟨_, x⟩ => ⟨inferInstance, by rw [x, ultralimit_comap]⟩
    tendsto_rk_inf {κ _ X _} := fun ⟨_, x⟩ => by
      have := fun k => (h k).hasLim_space
      refine .div ?_ (tendsto_finsetProd _ fun k _ => (h k).tendsto_unit) (prod_pos fun _ _ => unit_pos _).ne'
      simpa [x, joint, (h _).space] using tendsto_rk_ultralimit 𝒰 fun i => X i ⊓ (joint (T · i)).pow κ },
    fun x k ψ => ⟨(h k).hasLim_K .., (h k).K ..⟩⟩

theorem limitOf_of_limits (b : R.bound = S₀.bound) (n : R.nhd = S₀.nhd) (s : R.frames ⊆ limits 𝒰 t S) : R.LimitOf S₀ (fun x i => pt i x) all :=
  ⟨fun u => have ⟨_, q⟩ := exists_mirror_of_limits l p b n s u; Frames.Mirror.Points.trans ⟨fun x => ⟨x, q x⟩, fun _ x => ⟨x, q x⟩, fun _ => q _⟩ l⟩

theorem exists_of_limits {s} (h : s ⊆ limits 𝒰 t S) (e : ∀ {w : Width}, w.Pos → ∃ U ∈ s, U.width = w) (a : ∀ {U}, U ∈ s → ∀ g, U.translate g ∈ s)
    (b : ∀ {U}, U ∈ s → ∀ g, U.move g ∈ s) : ∃ S' : Variety (FieldUltraproduct 𝒰 E) G (∀ i, P i), S'.bound = S₀.bound ∧ S'.nhd = S₀.nhd ∧ S'.frames = s :=
  ⟨(limitOf_of_limits (R := ⟨s, _, _⟩) l p rfl rfl h).variety
    (fun u y => have ⟨M, q⟩ := exists_mirror_of_limits l p rfl rfl h u; ⟨_, _, _, _, _, _, _, M, y, q y⟩) e a b, rfl, rfl, rfl⟩

end Variety

end SteinbergForms
