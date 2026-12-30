import Gln.GaussianModel.SteinbergRankThree.Surface.Extension.Ultralimit
import Gln.GaussianModel.SteinbergRankThree.Surface.Extension.Basic
import Gln.GaussianModel.SteinbergRankThree.Surface.Copies
noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Maass.Divisor Filter Topology Finset SteinbergRankThree.Frame

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {G : HaarGroup} {P P' I : Type} [MulAction G P] [MulAction G P']
  {𝒰 : Ultrafilter I} {t : I → ℝ} {S : Surface Ω G P} {R : Set Site}

namespace Surface

variable (S) in
def Boxed : Prop := ∀ (w w' : ℝ) (ψ : Profile G), ∀ ε > 0, ∃ (n : ℕ) (A B : Fin n → Profile G), (∀ j, InGraphs ψ (A j) (B j)) ∧
  ∀ t > (0 : ℝ), ∀ T T', S.Fits T (t • ψ) → S.Fits T' (t • ψ) → Disjoint T.sites T'.sites → T.width = t * w → T'.width = t * w' → ∃ x : Fin n → P,
    exc (T.space ⊓ T'.space ⊓ univ.inf fun j => T.box T' (x j) (t • A j) (t • B j)) (T.D T' (t • ψ)) ≤ ε * (rk T.space * rk T'.space)

theorem Boxed.full [IsRich Ω] (b : S.Boxed) : S.full.Boxed := by
  intro w w' ψ ε p
  obtain ⟨n, A, B, k, H⟩ := b w w' ψ ε p
  refine ⟨n, A, B, k, fun t q U U' f f' d e e' => ?_⟩
  obtain ⟨T, T', f, f', d, h⟩ := S.exists_original_pair f f' d
  have u : U.width = T.width := (h.copy 0).width; have u' : U'.width = T'.width := (h.copy 1).width
  refine (H t q T T' f f' d (u ▸ e) (u' ▸ e')).imp fun x l => ?_
  simp only [rk_space, u, u', mul_mul_mul_comm (unit _), mul_left_comm ε] at l ⊢
  rw [← div_le_iff₀' (mul_pos (unit_pos _) (unit_pos _))] at l ⊢
  have := h.excess_eq_of_same (X := T.space ⊓ T'.space ⊓ univ.inf fun j => T.box T' (x j) (t • A j) (t • B j)) (X' := T.D T' (t • ψ))
    (Y := U.space ⊓ U'.space ⊓ univ.inf fun j => U.box U' (x j) (t • A j) (t • B j)) (Y' := U.D U' (t • ψ)) (by same_expr) (by same_expr)
    (by rw [joint_pair, Lin.Sub.pow_unit]; exact inf_le_left) (by rw [joint_pair, Lin.Sub.pow_unit]; exact inf_le_left)
  rw [Fin.prod_univ_two, Fin.prod_univ_two] at this
  exact this.trans_le l

theorem Ext.boxed {S' : Surface Ω' G P'} (e : S.Ext S') (h : S'.frames = e.frame '' S.frames) (b : S.Boxed) : S'.Boxed := by
  intro w w' ψ ε p
  obtain ⟨n, A, B, k, H⟩ := b w w' ψ ε p
  refine ⟨n, A, B, k, fun t q U U' f f' d u u' => ?_⟩
  obtain ⟨T, m, rfl⟩ := h.le f.mem; obtain ⟨T', m', rfl⟩ := h.le f'.mem
  rw [e.disjoint m m'] at d
  obtain ⟨x, l⟩ := H t q T T' ((e.fits_iff m).1 f) ((e.fits_iff m').1 f') d (e.width_eq m ▸ u) (e.width_eq m' ▸ u')
  exact ⟨fun j => e.pt (x j), by
    simpa only [e.box_eq m m', e.space_eq m, e.space_eq m', e.D_eq m m' d, ← Hom.map_finsetInf, ← Hom.map_inf, Emb.excess_hom_eq, Emb.rk_eq]⟩

theorem Boxed.D_eq (b : S.Boxed) {T T' : I → Frame Ω G P} {U U' : Frame (FieldUltrapower 𝒰 Ω) G (I → P)} (h : IsLim t T U) (h' : IsLim t T' U')
    (d : Disjoint U.sites U'.sites) {ψ : Profile G} (f : ∀ i, S.Fits (T i) (t i • ψ)) (f' : ∀ i, S.Fits (T' i) (t i • ψ)) :
    U.D U' ψ = ulim 𝒰 fun i => (T i).D (T' i) (t i • ψ) := by
  have := h.hasLim_space; have := h'.hasLim_space; have := h.hasLim_D h'; have := h.hasLim_box h'
  refine (h.le_D h' ψ).antisymm' (excess_eq_zero₂.1 ((exc_nonneg ..).antisymm' (le_of_forall_gt_imp_ge_of_dense fun ε p => ?_)))
  have q := mul_pos U.rk_pos U'.rk_pos
  obtain ⟨n, A, B, k, H⟩ := b U.width U'.width ψ _ (div_pos p q)
  choose x H using fun i => H (t i) (h.pos i) _ _ (f i) (f' i) (h.disjoint h' d i) (h.width i) (h'.width i)
  have l := le_of_tendsto_of_tendsto' (tendsto_exc_ultralimit 𝒰 _ _) (((tendsto_rk_ultralimit 𝒰 _).mul (tendsto_rk_ultralimit 𝒰 _)).const_mul _) H
  simp only [ultralimit_inf, ultralimit_finsetInf, ← h.space, ← h'.space, ← h.box h', div_mul_cancel₀ _ q.ne'] at l
  exact (excess_mono₃ (le_inf (D_le ..) (Finset.le_inf fun j _ => D_le_box _ _ _ (k j))) le_rfl).trans l

variable [IsRich Ω]

theorem _root_.SteinbergRankThree.Frame.exists_copy_on (T : Frame Ω G P) (r : R.Infinite) : ∃ U, T.IsCopy U ∧ rk U.space = 1 ∧ U.sites ⊆ R := by
  obtain ⟨U, c, e, -⟩ := IsCopy.exists_rk T one_pos le_rfl Set.countable_empty
  obtain ⟨f, i⟩ := Set.countable_iff_exists_injOn.1 U.countable
  obtain ⟨g, h⟩ := Site.exists_extend U.countable ((Subtype.val_injective.comp (r.natEmbedding R).injective).comp_injOn i)
  exact ⟨U.move g, c.trans (.move ..), by simpa, Set.image_subset_iff.2 fun s m => by simp [h s m]⟩

variable (𝒰) in
theorem exists_limit (b : S.Boxed) (f : S.IsFull) (p : ∀ i, 0 < t i) : ∃ S' : Surface (FieldUltrapower 𝒰 Ω) G (I → P), S'.bound = S.bound ∧ S'.nhd = S.nhd ∧
    S'.frames = {U | ∃ T, (∀ i, T i ∈ S.frames) ∧ IsLim t T U} := by
  have := (S.exists_frame one_pos).nonempty
  set s : Set (Frame (FieldUltrapower 𝒰 Ω) G (I → P)) := {U | ∃ T, (∀ i, T i ∈ S.frames) ∧ IsLim t T U}
  choose! T m h using fun U (m : U ∈ s) => m
  refine Limits.exists_surface ⟨s, T, m _, h _, fun f f' d => b.D_eq (h _ f.mem) (h _ f'.mem) d
    (fun i => (h _ f.mem).fits (m _ f.mem i) f.small f.wide) fun i => (h _ f'.mem).fits (m _ f'.mem i) f'.small f'.wide⟩ (fun n => ?_)
    (fun ⟨_, m, h⟩ g => ⟨_, fun i => S.translate_mem (m i) g, h.translate g⟩) fun ⟨_, m, h⟩ g => ⟨_, fun i => S.move_mem (m i) g, h.move g⟩
  refine (S.connected n).imp fun c H w q => ?_
  choose T m e z using fun i => H _ (mul_pos (p i) q)
  obtain ⟨R, -, a, r⟩ := (Set.infinite_univ (α := Site)).exists_subset_countable_infinite
  choose V k u o using fun i => (T i).exists_copy_on r
  obtain ⟨U, h, rfl, -⟩ := exists_isLim 𝒰 q (fun i => (k i).width.trans (e i)) a o one_pos (.of_forall fun i => (u i).ge)
  exact ⟨U, ⟨V, fun i => f _ (m i) _ (k i), h⟩, rfl, fun x => by simp [h.K, scale_scale (p _).le, mul_left_comm _ c, (k _).K_eq_bot (z ..)]⟩

end Surface
end SteinbergRankThree
