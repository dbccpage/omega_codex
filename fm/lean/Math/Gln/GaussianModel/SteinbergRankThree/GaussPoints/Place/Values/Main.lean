import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Place.BaseChange.Main
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Place.Values.SpecialisationExtension

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField

theorem Surface.Var.specialises_smul {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P I : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var)
    {T : I → Frame Ω G P} {ψ : I → Profile G} (m : ∀ i, T i ∈ v.frames) (f : ∀ i, S.Fits (T i) (ψ i)) (g : I → G) (y : P) :
    Specialises (.refl v.const) (fun i => (T i).K (g i • v.pt) (ψ i)) fun i => (T i).K (g i • y) (ψ i) :=
  .of_pi (fun i => by simp only [S.rk_K (f i)]) fun _ p i _ c => by
    simp only [Frame.K_smul]
    exact v.rk_block_inf_le (ψ := fun a => (ψ (i a)).about (g (i a))) (fun a => v.move_mem (m (i a)) (p a))
      (fun a => ⟨S.move_mem (f _).mem _, by rw [Divisor.peak_about]; exact (f _).wide⟩) c y

namespace Gauss.Over
variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ}
  {L M M' : Lin} [Tensor L] [ValuedField L] [Tensor M] [Tensor M'] {j : SitedFieldEmbedding K L} (𝓞 : Over 𝓜 j) {y : 𝓜.P}

def HasPoint (e : SitedFieldEmbedding L M) (y : 𝓜.P) : Prop := ∃ ξ : Galois.Point 𝓞.F M, ξ.Over 𝓞.const e ∧
  ∀ T ψ (g : 𝔾), 𝓜.S.Fits T ψ → ξ (𝓞.old (T.K (g • 𝓜.v.pt) ψ)) = ξ (𝓞.old (T.K (g • y) ψ))

variable {𝓞} in
theorem HasPoint.comp {e : SitedFieldEmbedding L M} (h : 𝓞.HasPoint e y) (e' : SitedFieldEmbedding M M') : 𝓞.HasPoint (e'.comp e) y :=
  let ⟨ξ, o, k⟩ := h
  ⟨e'.toPoint.comp ξ, ⟨fun X => congrArg (fun X => e' X) (o.1 X)⟩, fun T ψ g f => congrArg (fun X => e' X) (k T ψ g f)⟩

variable [PointsExtend]

theorem exists_hasPoint (r : 𝓜.v.Rational y) : ∃ V : ValuedExt L, 𝓞.HasPoint V.emb y := by
  let I := {p : Frame 𝓜.Fn 𝔾 𝓜.P × Profile 𝔾 // 𝓜.S.Fits p.1 p.2} × 𝔾
  have m (i : I) : i.1.1.1 ∈ 𝓜.v.frames := 𝓜.frames_eq.ge i.1.2.mem
  have c (i : I) : 𝓜.v.const (i.1.1.1.K (i.2 • y) i.1.1.2) := by rw [Frame.K_smul]; exact r _ (m i) _
  choose Y e using fun i => 𝓞.const.range_apply.1 (𝓞.const_eq.le (𝓞.const_baseChange (c i)))
  obtain ⟨V, x, o, k⟩ := exists_valued_point 𝓞.const 𝓞.const_eq (𝓞.field_eq ▸ 𝓞.v.field_le_overfield_const) (PointsExtend.out 𝓞.v 𝓞.field_eq)
    (A := fun i : I => 𝓞.old (i.1.1.1.K (i.2 • 𝓜.v.pt) i.1.1.2)) (Y := Y) <| by
      simp only [e, ← 𝓞.pt_eq]
      exact 𝓞.v.specialises_smul (fun i => 𝓞.map_mem (m i)) (fun i => 𝓞.ext.fits i.1.2) (·.2) y
  exact ⟨V, x, o, fun T ψ g f => (k (⟨(T, ψ), f⟩, g)).trans (by rw [← o.1, e])⟩

theorem exists_values_finset (s : Finset {y // 𝓜.v.Rational y}) : ∃ V : ValuedExt L, ∀ y ∈ s, 𝓞.HasPoint V.emb y := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨.refl L, by simp⟩
  | cons y s _ h =>
    obtain ⟨V, h⟩ := h
    obtain ⟨𝓞'⟩ := nonempty_over 𝓜 (V.emb.comp j)
    obtain ⟨V', ξ, o, k⟩ := 𝓞'.exists_hasPoint y.2
    obtain ⟨f, a, b⟩ := 𝓞.exists_map 𝓞' V.emb fun _ => rfl
    exact ⟨V.trans V', (Finset.forall_mem_cons ..).2 ⟨⟨ξ.comp f.toPoint, ⟨fun X => (congrArg (fun X => ξ X) (b X)).trans (o.1 _)⟩,
      by simpa only [Galois.Point.comp_apply, SitedFieldEmbedding.toPoint_apply, a] using k⟩, fun z m => (h z m).comp V'.emb⟩⟩

theorem exists_values : ∃ V : ValuedExt L, ∀ y, 𝓜.v.Rational y → 𝓞.HasPoint V.emb y := by
  classical
  obtain e | ⟨⟨z⟩⟩ := isEmpty_or_nonempty {y // 𝓜.v.Rational y}
  · exact ⟨.refl L, fun y r => e.elim ⟨y, r⟩⟩
  choose V h using fun s => 𝓞.exists_values_finset (insert z s)
  obtain ⟨U, lim⟩ := exists_valued_limit 𝓞.F atTop V
  refine ⟨U, fun y r => ?_⟩
  choose x o k using fun s => h s (if ⟨y, r⟩ ∈ s then ⟨y, r⟩ else z) (by split_ifs <;> simp [*])
  obtain ⟨ξ, e⟩ := lim x
  exact ⟨ξ, ⟨fun X => (e _).1 X (.of_forall fun s => (o s).1 X)⟩, fun T ψ g f => (e _).2 _ ((eventually_ge_atTop {⟨y, r⟩}).mono fun s m => by
    simpa only [Finset.singleton_subset_iff.1 m, ite_true] using k s T ψ g f)⟩

end Gauss.Over
end SteinbergRankThree
