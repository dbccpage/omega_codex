import Gln.GaussianModel.SteinbergRankThree.Frames.ExactModel.Defs
import Gln.GaussianModel.SteinbergRankThree.Frames.SpecialPoints
import Gln.GaussianModel.SteinbergRankThree.Shimura.SpecialPoints.FixedPoints
import Gln.GaussianModel.SteinbergRankThree.Surface.RigidPoints
import Gln.GaussianModel.SteinbergRankThree.Surface.RationalFrames.CauchyConvergence
import Gln.GaussianModel.SteinbergRankThree.Surface.RationalFrames.Symmetries
import Gln.GaussianModel.SteinbergRankThree.Surface.RationalFrames.Generation
import Gln.GaussianModel.SteinbergRankThree.Surface.RationalFrames.Descent
import Gln.GaussianModel.SteinbergRankThree.Surface.RationalFrames.NearlyRationalPoints
noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable [Datum] {Z : Flow} {K Ω : Lin} [Tensor K] [Complete K] [Tensor Ω] [Complete Ω] [IsRich Ω] {W : Weil Z} {σ : Action Z K}
  {P : Type} [MulAction 𝔾 P] {S : Surface Ω 𝔾 P}

namespace NearModel
open Surface
variable {v : S.Var} (N : NearModel W σ v) {F : S.full.Ground}

theorem _root_.SteinbergRankThree.Weil.moves_self (W : Weil Z) (y) : W.Moves (1 : W.pairs) y y := by
  have h := W.moves_one 1 y; rwa [one_smul] at h

omit [IsRich Ω] in
theorem regular : N.Regular := by
  let γ (g : 𝔾) : W.pairs := ⟨(1, g.1), Weil.one_mem_pairs.2 g.2⟩
  have e {ι : Type} [Finite ι] (g) {X : Ω.Sub ι} := N.act_translate (φ := γ g) (g := g) (X := X) rfl
  obtain ⟨x⟩ : Nonempty Special := inferInstance
  refine ⟨fun g _ a => e g a ▸ N.act.mem _ a, fun φ g _ a => ?_, (N.moves 1 (W.moves_self x.point)).points⟩
  rw [← e g a, ← e _ (N.act.mem φ a), ← N.act.mul_apply _ _ a, ← N.act.mul_apply _ _ a, N.scaling_eq]
  exact congrArg (N.act · _) (Subtype.ext (Prod.ext (by simp [γ]) (by simp [γ, mul_assoc])))

theorem special (s : N.Symmetric F) {φ : W.pairs} {y y'} (h : W.Moves φ y y') : F.Rational (N.cm y) ∧
    ∀ T ∈ F.frames, ∀ ψ, (s.sym φ).emb (T.K (N.cm y) ψ) = ((s.sym φ).frame T).K (N.cm y') ((N.scaling φ).app ψ) := by
  obtain ⟨γ, r, r'⟩ := h.exists_rigid N.cm N.separates
  obtain ⟨T, m, -⟩ := F.exists_frame one_pos
  have := (fun _ => inferInstance : ∀ G : HaarGroup, (thin G).NeBot) 𝔾
  refine (s.sym φ).rigid (r.mono S.subset_full) (N.scaling_eq φ ▸ r'.mono S.subset_full) m (.of_forall fun α ε p => ?_)
  obtain ⟨g, C, c, -, -, d⟩ := N.moves φ h _ _ _ _ (s.field_K m α) (s.values m α) (s.act_K φ m α ▸ s.values ((s.sym φ).mem m) _) _ univ_mem ε p
  exact ⟨g, C, s.const_eq.ge c, by rwa [s.sym_emb φ (s.const_eq.ge c)]⟩

theorem exists_model : ∃ 𝓜 : Model W σ, Nonempty (𝓜.ComesFrom N) := by
  obtain ⟨U, o⟩ := N.near.exists_orbit N.regular
  obtain ⟨F, ⟨s⟩⟩ := o.exists_symmetric N.regular
  have gen := s.adjoin_eq N.regular
  have rat (y) := (N.special s (W.moves_self y)).1
  let Q : SubMulAction 𝔾 P := ⟨{x | F.adjoin x ≤ N.field}, fun g x m => (F.adjoin_smul g x).trans_le m⟩
  let cm : CMPoint →[𝔾] Q := ⟨fun y => ⟨N.cm y, ((rat y).adjoin_eq.trans s.const_eq).trans_le N.le⟩, fun g y => Subtype.ext (N.cm.map_smul g y)⟩
  have dense (y) : ∃ᶠ x in S.full.generic, ∃ z : Q, z.1 = x ∧ ∃ g : G, z = (G.toGt g : 𝔾) • cm y :=
    (Ext.ofFull S).tendsto_generic.frequently ((N.dense_G y).mono fun _ ⟨g, e⟩ => ⟨(G.toGt g : 𝔾) • cm y, e.symm, g, rfl⟩)
  obtain ⟨x⟩ : Nonempty Special := inferInstance
  obtain ⟨S₀, h⟩ := F.exists_under (Q := Q) (N := N.field) ((dense x.point).mono fun _ ⟨z, e, _⟩ => e ▸ z.2) s.connected
    (.of_comp cm N.grids.full) fun _ => id
  let v₀ : S₀.Var := ⟨h.ground, ⟨v.pt, gen.le⟩, h.generic s.generic⟩
  have top : v₀.field = ⊤ := h.adjoin_eq_top (N.field.range_incl.trans_le gen.ge)
  let c := N.emb.codRestrict N.field (N.emb.range_le.1 (N.const_eq.ge.trans N.le))
  have image : c.range.image N.field.incl = N.const := by ext; simp [c, N.const_eq]
  have sym (φ : W.pairs) : ∃ f : h.ground.Hom h.ground (SteinbergRankThree.scaling φ.1),
      (∀ {ι : Type} [Finite ι] {X : N.field.lin.Sub ι}, h.ground.const X → N.field.incl (f.emb X) = (s.sym φ).emb (N.field.incl X)) ∧
        ∀ U ∈ S₀.frames, ∃ T ∈ F.frames, T.Under N.field.incl U ∧ ((s.sym φ).frame T).Under N.field.incl (f.frame U) := by
    rw [← N.scaling_eq]; exact h.exists_hom (s.sym φ)
  choose sym emb frame using sym
  obtain ⟨f, e, u⟩ := h.exists_up
  have r : N.field.Rich := ⟨N.rich.packings.mono N.le, N.swaps.mono N.le le_rfl⟩
  refine ⟨{
    Fn := N.field.lin, rich := r.isRich_lin, const := c, act := N.act.toAction, P := Q, S := S₀, v := v₀, frames_eq := rfl, field_eq := top, sym, cm
    swaps := .of_image N.field.incl (N.swaps.mono image.ge N.field.range_incl.le)
    act_const φ X := N.field.incl.eq_iff.1 (by simp [c, N.act_emb])
    const_eq := (congrArg _ (s.const_eq.trans image.symm)).trans (SubField.preimage_image _)
    sym_emb φ X k := N.field.incl.eq_iff.1 (by rw [emb φ k, s.sym_emb φ k, PAction.incl_toAction])
    rational y U n ψ := have ⟨T, m, u⟩ := h.up n; SubField.preimage_apply.2 (u.K _ ψ ▸ rat y T m ψ)
    dense_G y := h.frequently (dense y)
    act_translate {g φ} t _ _ X := ?_, act_K φ n ψ := ?_, act_cm {_ y _} φ n k ψ := ?_ },
    ⟨⟨N.field.incl, N.field.range_incl, fun _ => SitedFieldEmbedding.incl_codRestrict .., N.act.incl_toAction, h.bound_eq, h.nhd_eq,
      f.codRestrict S.full.ground le_top (Set.image_subset_iff.2 fun _ m => F.subset (f.mem m)), fun _ => congr($e _), Q.subtype, rfl, fun _ => rfl,
      fun n => (u _ n).K, fun n => s.values (f.mem n)⟩⟩⟩
  · refine PartialFieldEmb.ext_adjoin ((N.act.toAction φ).toPartialFieldEmb _) (v₀.act g) (fun X k => ?_) (fun ⟨⟨U, n⟩, ψ⟩ => ?_) (top.ge trivial)
    all_goals refine N.field.incl.eq_iff.1 (((N.act.incl_toAction ..).trans (N.act_translate t (N.field.incl_mem _))).trans ?_)
    · exact (v.act_const g (N.const_le (s.const_eq.le k))).trans (congrArg _ (v₀.act_const g k).symm)
    obtain ⟨T, m, u⟩ := h.up n
    refine .trans ?_ (congrArg _ (v₀.act_K g n ψ).symm)
    rw [U.K_smul, u.K, u.K]
    exact v.eq_of_values (v.values_act (s.values m ψ) g) (by simpa only [T.K_smul] using s.values m _)
  · obtain ⟨T, m, a, b⟩ := frame φ _ n
    rw [← N.field.incl.eq_iff, PAction.incl_toAction, a.K, b.K, ← N.scaling_eq]; exact s.act_K φ m ψ
  · obtain ⟨T, m, a, b⟩ := frame φ _ n
    rw [← N.field.incl.eq_iff, PAction.incl_toAction, a.K, b.K, ← N.scaling_eq]
    exact (s.sym_emb φ (rat y T m ψ)).symm.trans ((N.special s k).2 T m ψ)

end NearModel
end SteinbergRankThree
