import Gln.GaussianModel.RankTwo.GenericSurface.FunctionField.GenericValueField

noncomputable section
namespace RankTwoForms.Generic.Model
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Topology SubField

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {Y : Coordinate W} {Ω : Lin} [Tensor Ω] (M : Model Y.toRules Ω) {ι : Type} [Finite ι]

abbrev const : SubField Ω := M.base.adjoin fun x : Anchor × Member => M.letter (some x.1, x.2)

theorem const_letter (g m) : M.const (M.letter (some g, m)) := adjoin_self _ (fun x : Anchor × Member => M.letter (some x.1, x.2)) (g, m)

theorem separable_const : IsSeparable M.const := by
  obtain ⟨u, d⟩ := TopologicalSpace.exists_dense_seq (Cls × G × (Fin 2 → Leg))
  let m (x : Cls × G × (Fin 2 → Leg)) := M.letter (some ⟨1, x.1⟩, ⟨x.2.1, x.2.2⟩)
  have e := adjoin_dense (k := M.base) d (show Continuous m from continuous_prod_of_discrete_left.2 fun e =>
    M.continuous_letter (m := fun x : G × _ => ⟨x.1, x.2⟩) continuous_fst (by dsimp; fun_prop) (some ⟨1, e⟩))
  convert M.separable.sup (.iSup fun n => .single (m (u n)))
  refine .trans (le_antisymm (adjoin_le_adjoin fun x => ?_) (adjoin_le_adjoin fun _ => M.const_letter _ _)) e.symm
  rw [M.letter_some, show x.2 * .translate x.1.g = ⟨x.2.g * x.1.g, x.2.leg⟩ by ext : 1 <;> simp [funext_iff]]
  exact adjoin_self M.base m (x.1.sheet, x.2.g * x.1.g, x.2.leg)

theorem ext (σ σ' : SitedFieldEmbedding Ω Ω) (b : ∀ {ι : Type} [Finite ι] (X : Ω.Sub ι), M.base X → σ X = σ' X) (l : ∀ x, σ (M.letter x) = σ' (M.letter x))
    (X : Ω.Sub ι) : σ X = σ' X := SitedFieldEmbedding.ext_adjoin σ σ' b l (M.generate.ge trivial)

theorem mirror_mirror (x) : M.letter (mirrorOf (mirrorOf x)) = M.letter x := by
  obtain ⟨_ | g, m⟩ := x
  · simp [mirrorOf]
  exact M.letter_eq fun P _ => ((near_swapOn _ _ _).trans (near_swapOn g.g m g.sheet)).mono (add_zero 0).le

theorem tendsto_fixed (h : Y.HasLimits) :
    TendsToType genericLegs (fun _ => M.emb) (fun l (x : Anchor × Member) => Y.member (.ofPoint x.1.g l.1 l.2 x.1.sheet) x.2) fun x => M.letter (some x.1, x.2) := by
  intro α _ p x K k
  have t (x : α → Anchor × Member) := tendsto_far (φ := fun l => rk (blockOf (fun x : Anchor × Member => Y.member (.ofPoint x.1.g l.1 l.2 x.1.sheet) x.2) p x ⊓ M.emb K))
    (M.moving 1 p (fun a => (some (x a).1, (x a).2)) K k)
  refine (t x).sup (tendsto_map'_iff.2 ?_)
  convert (t fun a => ((x a).1.mirror, (x a).2.mirror)).congr' (.of_forall fun l => ?_) using 2
  · exact (M.sameType h isSymmetry_mirror p (fun a => (some (x a).1, (x a).2)) K k).symm
  · simp only [blockOf, Rules.member, Anchor.mirror, Y.val_eq (near_swapOn _ _ _)]; rfl

include M in
theorem exists_members [Complete Ω] (h : Y.HasLimits) : ∃ S : Members Ω, Nonempty (S.Realises Y) := by
  obtain ⟨ρ, a, b⟩ := M.exists_act h
  obtain ⟨σ, c, d⟩ := M.exists_mirror h
  let S : Members Ω :=
    { const := M.const
      packings := M.packings.mono (le_adjoin ..)
      swaps := M.swaps.mono (le_adjoin ..) le_rfl
      separable := M.separable_const
      act := ρ
      const_act u _ := ((ρ u).toPartialFieldEmb _).mem_of_adjoin (fun _ x => by simpa [a u x] using adjoin_const x) fun _ => by simp [b, actOn, const_letter]
      act_translate g _ := SitedFieldEmbedding.ext_adjoin _ (.id Ω) (fun _ => a _) fun x => (b ..).trans (M.letter_congr fun P => by
        rw [problem_actOn]; simp [Letter.problem])
      mirror := σ
      mirror_mirror := M.ext (σ.comp σ) (.id Ω) (fun _ x => by simp [c x]) (by simp [d, mirror_mirror])
      mirror_act u := M.ext (σ.comp (ρ u)) ((ρ u.mirror).comp σ) (fun _ x => by simp [c x, a _ x]) fun x => by
        simp [b, d, actOn, mirrorOf, Function.comp_def, Anchor.mirror, mul_assoc, ← dil_mul_fricke (u.leg 1 / u.leg 0), ← dil_inv (u.leg 0 / u.leg 1)]; abel_nf
      const_mirror := (σ.toPartialFieldEmb _).mem_of_adjoin (fun _ x => by simpa [c x] using adjoin_const x) fun _ => by simp [d, mirrorOf, const_letter]
      coord := M.letter (none, 1)
      fixed g e := M.letter (some ⟨g, e⟩, 1)
      sites := Y.sites
      countable := Y.countable
      on_coord := M.on _
      on_fixed _ _ := M.on _
      rk_coord := M.rk_letter _
      rk_fixed _ _ := M.rk_letter _
      const_fixed _ _ := M.const_letter _ _
      mirror_coord := by simp [d, mirrorOf]
      mirror_fixedOn := by simp [d, mirrorOf, Anchor.mirror] }
  have v (g : Anchor) (m) : S.value g.g m g.sheet = M.letter (some g, m) := by simp [S, Members.value, b, actOn, mul_assoc]
  have l : S.letter = M.letter := funext fun | (none, m) => by simp [S, Members.letter, Members.member, b, actOn] | (some g, m) => v g m
  exact ⟨S, ⟨{ M with
    sites_eq := rfl
    const_eq := by simp only [v]; rfl
    generate := l ▸ M.generate
    act_base := a
    mirror_base := c
    fixed := by simpa only [v] using M.tendsto_fixed h
    moving := l ▸ M.moving }⟩⟩

end RankTwoForms.Generic.Model
