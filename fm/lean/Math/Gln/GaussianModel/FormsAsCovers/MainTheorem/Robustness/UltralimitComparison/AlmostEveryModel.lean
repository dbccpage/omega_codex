import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.FibredModel
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.SkodaMonomials
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.FibredCompositum

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Bridge
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Blur.True Filter Model.Over Diagonal.True Counted
open Grand.Variety (emb Consts late excess ideal Serves)
open scoped Grand.Volume Pointwise
variable {P P' ι : Type} {d : ℕ} [Meets d P] [Divisors P'] {W : Counted P} {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n}
  {V : Submodule ℚ (Grand.Test (Fin n) ℝ)} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A₀ : Set (Op (Sht (matrices L) n))}
  {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A₀} {h : W.Has 𝓖.factor} {γ : Grand.Test (Fin n) ℝ} (E : h.Embedding M γ)
local notation "𝕊" => Op (Sht (matrices L) n)

variable (M) in
theorem pad_graded : ∀ᶠ i in late, ∀ t, ∀ s ∈ M.X.tower.pad t i, ∃ v a, M.x v * emb 𝕊 M.X.F a = s := by
  obtain ⟨R, 𝓢, dim, e, ι, H, -, -, Θ, J, U, B, idx, -, -, -, -, -, scalars, pad, narrow, -⟩ := M.made
  refine (narrow 0).mono fun i ⟨g, T, _, sub, _⟩ t s m => ?_
  have z : Pos t := not_not.1 fun k => (M.X.tower.empty k i).subset m
  obtain ⟨C, le, -, eq⟩ := H.exists_pad B Θ z (idx i)
  obtain ⟨c, mc, b, mb, rfl⟩ := ((pad t i).trans eq).subset m
  obtain ⟨v, -, rfl⟩ := (M.scalars (z ()).le).subset (scalars ▸ le mc)
  obtain ⟨p, -, e⟩ := sub ⟨b, mb, rfl⟩
  exact ⟨v + ι p.1, g⁻¹ • p.2, by rw [← inv_smul_eq_iff.2 e, smul_mul', (M.scalar _).2, map_smul, AddChar.map_add_eq_mul, mul_assoc]⟩

theorem _root_.FormsAsCovers.Summit.Source.Fibres.exists_has (H : W.Fibres 𝓖 ι) (i) :
    ∃ h : W.Has 𝓖.factor, h.hom = .ofFEmb (H.emb i) ∧ ∀ ψ, ∀ j ≠ H.index i, h.exp ψ j = 0 :=
  Eq.subst (motive := fun p : Σ 𝓕 : Powers.Factor, SitedFieldEmbedding 𝓕.F W.Ω => ∃ h : W.Has p.1, h.hom = .ofFEmb p.2 ∧ ∀ ψ, ∀ j ≠ H.index i, h.exp ψ j = 0) (H.eq i)
    ⟨W.has _, rfl, fun _ _ ne => Pi.single_eq_of_ne (M := fun j => (W.𝓕 j).E) ne _⟩

set_option maxHeartbeats 800000 in
theorem pad_hull [Fintype ι] {H : W.Fibres 𝓖 ι} {C A} (S : Split H C A) {o : ι} (same : h.hom = .ofFEmb (H.emb o)) (inj : Function.Injective (S.π <| h.exp <| E.exp ·))
    {N : Set M.X.F} (fin : N.Finite) (graded : ∀ s ∈ N, ∃ v a, M.x v * emb 𝕊 M.X.F a = s) {Λ : ℝ} (pos : 0 < Λ) :
    excess (Legs 𝓖) Λ N ∅ ≤ excess S.B Λ (E.hom '' N) ∅ := by
  obtain ⟨φ, old, new⟩ := h.exists_hom M (S.σ.comp (S.π.comp (h.exp.comp E.exp))) ((Function.LeftInverse.injective S.inv).comp inj)
  replace old (a) : φ (emb 𝕊 _ a) = H.f o a := (old a).trans (by rw [same]; rfl)
  let _ : Consts (Legs 𝓖) W.F := ⟨(H.f o).comp (emb _ 𝕊)⟩
  have : Serves (Legs 𝓖) W.F := Swaps.serves (.id _) (S.product.swaps o)
  obtain ⟨K, _, _, c, _, pair, top, rest⟩ := S.product.exists_rest o
  have key := excess_descends (k := Legs 𝓖) (Ω := Legs 𝓖) (L := S.B) (s := .range (H.f o) ∪ .range S.product.z) (N := insert 0 (φ '' N)) le_rfl
    (Set.range_subset_iff.2 (S.product.legs o)) ?_ (Set.range_subset_iff.2 fun _ => .inl ⟨_, rfl⟩) (fun T f sub t => ?_) (under_of_span (Set.insert_subset (zero_mem _)
      (Set.image_subset_iff.2 fun s m => Submodule.subset_span ?_))) ((fin.image _).insert 0) pos (.inl rfl)
  · refine ((Change.same φ fun a => (congrArg φ (M.adjoins.tower a).symm).trans (old _)).excess N fin Λ pos).ge.trans <|
      (Variety.excess_le_of_span ((Set.subset_insert ..).trans Submodule.subset_span) (by simp)).trans <| key.trans ?_
    rw [mul_zero, add_zero]
    refine Variety.excess_le_of_span (Set.insert_subset (zero_mem _) (Set.image_subset_iff.2 fun s m => ?_)) (by simp)
    obtain ⟨v, a, rfl⟩ := graded s m
    obtain ⟨u, e⟩ := S.x_mem (ψ := S.σ (S.π (h.exp (E.exp v))) - h.exp (E.exp v)) (by rw [map_sub, S.inv, sub_self])
    refine Set.mem_of_eq_of_mem (x := φ _) ?_ (Submodule.smul_mem _ (MulOpposite.op u) (Submodule.subset_span (Set.mem_image_of_mem E.hom m)))
    rw [Variety.smul_eq, MulOpposite.unop_op, e, map_mul, map_mul, old, new, E.hom_x, E.hom_emb, same,
      ← (IsScalar.commute ⟨W.x.val_isUnit _, (W.scalars.scalar · _)⟩ _).eq, ← mul_assoc, ← AddChar.map_add_eq_mul, sub_add_cancel]; rfl
  · rintro g _ (⟨a, rfl⟩ | ⟨ψ, rfl⟩); exacts [.inl ⟨g • a, map_smul ..⟩, .inr ⟨ψ, (W.scalars.scalar ..).symm⟩]
  · have this (a : T) : ∃ s : ℕ → 𝕊, S.Δ a = .mk late (H.f o <| s ·) := by
      obtain ⟨s, e⟩ := field_le (isSub_range (UltraPower.map late (H.f o)).toRingHom) le_rfl <| map_mem_field S.Δ (by
        rintro _ (⟨a, rfl⟩ | ⟨ψ, rfl⟩) <;> apply subset_field
        · exact ⟨.diag late a, (UltraPower.map_diag ..).trans (S.old _).symm⟩
        choose w e using fun q => range_mono (W.k.range_incl.trans_le (H.const o)) ⟨algebraMap ℚ W.K q, rfl⟩
        refine ⟨.mk late fun ω => emb _ 𝕊 (w (Summit.Line.chi ω ψ)), .trans ((UltraPower.map_mk ..).trans (congrArg _ (funext fun ω => ?_))) (S.product.Δ_scalar ψ).symm⟩
        rw [OpHom.ofFEmb_comp] at e
        exact (congrArg (emb _ W.F) (e _)).trans (W.scalars.adjoins.1 _)) (sub a.2)
      obtain ⟨s, rfl⟩ := UltraPower.mk_surjective late s
      exact ⟨s, e.symm.trans (UltraPower.map_mk ..)⟩
    choose s eq using this
    have := f.fintype
    obtain ⟨u, e⟩ := rest.ge (subset_field _ (S.product.base_mem o t))
    obtain ⟨b, rank, le⟩ := pair.exists_shadow (isAmenable 𝓖 H.two) (.refl _) u s.uncurry
    simp only [QuaternionForms.move_eq_self (.refl _) (OpField.lies _) fun _ _ => rfl, e] at le
    refine ⟨b, by rw [rank, ← c.rank_map, e, OpHom.rank_map], fun a m => ?_⟩
    rw [← S.Δ.rank_map, ← S.Δ.rank_map (a * emb S.B _ _), map_mul, map_mul, eq ⟨a, m⟩, S.fixed ⟨t, rfl⟩, S.fixed (a := emb (Legs 𝓖) W.F b) (S.product.legs o b)]
    simpa only [map_mul (H.f o), Blur.ModuleRanks.Models.mk_mul] using! le_of_tendsto_of_tendsto' (UltraPower.tendsto_rank late _) (UltraPower.tendsto_rank late _)
      fun ω => ((H.f o).rank_map _).trans_le (le (⟨a, m⟩, ω))
  obtain ⟨v, a, rfl⟩ := graded s m
  exact Set.mem_of_eq_of_mem (map_mul φ ..) (Subring.mul_mem _ (subset_field _ (.inr ⟨_, (new v).symm⟩)) (subset_field _ (.inl ⟨_, (old a).symm⟩)))

end FormsAsCovers.Summit.Robustness.Bridge
