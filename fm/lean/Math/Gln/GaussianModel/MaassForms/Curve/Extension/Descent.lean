import Gln.GaussianModel.MaassForms.Curve.Extension
import Gln.GaussianModel.MaassForms.Curve.Values

noncomputable section

namespace Maass.Curve

open GaussianFoundations GaussianFoundations.Galois GenericPoints

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P]

theorem obeys_D {C : Curve Ω G P} {T T' : Frame Ω G P} (m : T ∈ C.frames) (m' : T' ∈ C.frames) (d : Disjoint T.sites T'.sites) (ψ) :
    Obeys C.bound C.nhd T T' ψ (T.D T' ψ) := fun E E' l l' => by
  obtain ⟨D, r⟩ := C.compatible m m' d ψ
  specialize r E E' l l'
  have le {X} (l : X ≤ (T.sub E).K 0 ⊓ (T'.sub E').K 0) : exc X (T.D T' ψ) ≤ exc X D := by
    have := ((Frame.le_D _ _).2 fun _ _ => r.le_box).trans ((T.D_sub_le T' E E' ψ).trans inf_le_left)
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; exact sub_le_sub_left (rk_mono (le_inf inf_le_left ((inf_le_inf_right _ l).trans this))) _
  refine ⟨fun b => le_trans ?_ (Frame.D_le_box _ _ b), (le le_rfl).trans r.exc_le, fun a b c d e => (le ?_).trans (r.excess_box_le a b c d e)⟩
  · rw [D_sub m m' d, inf_comm]; simp only [Frame.sub_K, add_zero, le_rfl]
  · exact sup_le (inf_le_inf_right _ (Frame.K_le ..)) (inf_le_inf_left _ (Frame.K_le ..))

theorem Ground.exists_curve {C : Curve Ω G P} (F : C.Ground) :
    ∃ (Q : Type) (_ : MulAction G Q) (_ : Points G Q) (C₀ : Curve F.const.lin G Q) (e : C₀.Ext C), C₀.bound = C.bound ∧ C₀.nhd = C.nhd ∧
      e.emb = F.const.incl ∧ .range e.pt = {y | F.Rational y} ∧ (∀ T ∈ C₀.frames, e.frame T ∈ F.frames) ∧
      ∀ T ∈ F.frames, ∃ T₀ ∈ C₀.frames, T.restrict e.pt e.injective = T₀.map e.emb := by
  let Q : SubMulAction G P := ⟨{y | F.Rational y}, fun g _ h => h.smul g⟩
  have val : Function.Injective Q.subtype := Subtype.val_injective
  have : Nonempty Q := ⟨⟨_, F.rational_base⟩⟩
  have := Points.of_injective _ val
  obtain ⟨C₀, bound, nhd, frames⟩ := C.exists_descent F.const _ val F.frames (fun w => let ⟨T, m, l, o⟩ := F.wide w; ⟨T, ⟨m, o⟩, l⟩)
    (fun T m E => Ground.sub_mem m fun _ n => (Divisor.mem_range_of_push _ _ n).elim fun y e => e ▸ y.2)
    (fun _ => Ground.translate_mem) (fun _ => Ground.move_mem) (fun T m y => y.2 T m)
    fun _ m _ m' d ψ => ⟨_, Ground.const_D m m' d ψ, obeys_D m.1 m'.1 d ψ⟩
  have := (C.unbounded 0).nonempty
  choose! frame m e using fun U => (frames U).1
  exact ⟨Q, _, ‹_›, C₀, ⟨F.const.incl, _, val, frame, fun u => (m _ u).1, e _⟩, bound, nhd, rfl, Subtype.range_val, m,
    fun T m => (Frame.exists_descent _ val fun y => y.2 T m).imp fun U e => ⟨(frames U).2 ⟨T, m, e⟩, e⟩⟩

end Maass.Curve
