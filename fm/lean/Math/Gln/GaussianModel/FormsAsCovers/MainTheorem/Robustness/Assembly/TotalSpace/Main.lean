import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.TotalSpace.AlignedAtlasData
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.TotalSpace.Hypotheses

noncomputable section
namespace FormsAsCovers.Summit.Total
open Filter Topology Set Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Period NumberField Robustness
open GaussianFoundations GaussianFoundations.Galois
open scoped GaussianFoundations.Laurent
open FormsAsCovers.Cover.Model (Special)
open Robustness.Whole (Data trueFactor)
open FormsAsCovers.Blur.True (thetas)
open scoped Pointwise Grand.Volume

variable {L : Lin} [World L] [Arith L] {n o : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (Graph.base n)} {S : Surface L n}

set_option maxHeartbeats 1600000 in
theorem isBlurred (c : Polytopes.Ready L n) {T : Total c.𝓖 𝓗 S} (full : T.IsFull) (C) (E : Source.Has.Embedding (W := T.source) (𝓖 := c.𝓖) (T.source.has (some true)) c.M (c.Θ.γ 0)) :
    Whole.IsAveragedEmbedding (W := T.counted) c full.fibres (T.place · |>.1.chain) C E.hom E.exp :=
  ⟨E.hom_emb, E.hom_x, E.exp_eq, Far.Halves.val_exps c T E, (Far.Halves.eventually_half_cover_condition (P' := T.P × ℝ) (ι := Unit) c T full C E true).mono fun _ h => h.mono
    fun _ h good R _ _ _ k f a b c d => (h good R k f a b c d).imp fun _ => .imp_right fun h => h.1.imp fun _ h j => (h.2.2 j).1.trans (add_zero _)⟩

variable {T : Total 𝓖 𝓗 S} (full : T.IsFull)

omit [NeZero (2 * frank n - 2)] in
variable {full} in
theorem IsInnerBase.own {A : T.counted.Atlas} {turn : (Unit → Special n) → T.P → T.P} {R : Far.ModelWithoutLines o 𝓖 A.model turn (T.place · |>.1.det)} (h : IsInnerBase full R.toFooted) :
    (∀ f, R.seeded.line.IsInner fun p => (T.place p.1).1.det.G f) ∧ ∀ (i) (t : ℝ), R.seeded.line.IsInner (t • R.seeded.line.along.υ i) :=
  ⟨fun f => let ⟨ψ, e⟩ := T.exists_exp full f; ((congrArg R.IsInner (funext e)).mp (h.unit ψ)).line, fun | none => Diagonal.True.Footed.IsInner.snd (R := R.toFooted)⟩

set_option maxHeartbeats 1600000 in
theorem exists_data (gen : Powers.HasGenerators S.F.consts) (large : HasGauge full o) {V : Set (Grand.Test (Fin n) ℝ)} {𝓐 : Set (GaussianFoundations.Laurent.Op (Sht (matrices L) n))}
    (cV : V.Countable) (c𝓐 : 𝓐.Countable) : ∃ Λ : Subgroup (Special n), Countable Λ ∧ ∀ᶠ A₀ in T.counted.aligned,
    ∃ R : Far.ModelWithoutLines o 𝓖 A₀.model (fun (g : Unit → Special n) p => (g ())⁻¹ • p) (T.place · |>.1.det), IsInnerBase full R.toFooted ∧
    ∃ (c : Polytopes.Ready L n) (j : c.M.X.F →ₒ T.source.F) (e : c.V →+ Exponent n), c.𝓖 = 𝓖 ∧ V ⊆ c.V ∧ 𝓐 ⊆ c.A ∧
      (∀ a, j (Variety.emb _ _ a) = full.fibres.f () a) ∧ (∀ v, j (c.M.x v) = T.source.x ((T.source.has (some true)).exp (e v))) ∧
      letI F := trueFactor (W := T.counted) full.fibres (T.place · |>.1.chain) c.Θ Λ R.toFooted (range j)
      ∀ᶠ A in T.counted.aligned, ∃ D : Data A.model.line c, ∀ slack, D.factor slack = F slack A ∧ (⟨D.slow, D.slowFactor slack⟩ : Σ X, Robustness.Factor X) = ⟨_, F slack A₀⟩ := by
  obtain ⟨⟨C⟩, 𝔾, _, le, -, all⟩ := And.intro (Diagonal.True.nonempty_small gen full) (Polytopes.exists_absorbs (n := n) L (empty_subset _) countable_empty)
  obtain ⟨φ₀, -, all⟩ := all 𝓖 (suits full.left (le.trans Blur.True.special_le))
  obtain ⟨c₀, rfl, rfl, -⟩ := all cV c𝓐 ∅
  obtain ⟨θ, sways⟩ := Join.exists_sways (c₀.mem 0)
  have : Countable {ψ : Exponent n | ψ.val ∈ c₀.V} := (Set.Countable.preimage (s := (c₀.V : Set (Grand.Test (Fin n) ℝ))) (f := Exponent.val) c₀.M.countable fun _ _ => Exponent.ext).to_subtype
  obtain ⟨Γ, count, slow⟩ := eventually_slow full gen large C
  obtain ⟨Λ, _, labels⟩ : ∃ Λ : Subgroup (Special n), Countable Λ ∧ Γ ∪ (resGL n ·.toGL) ⁻¹' c₀.𝔾 ⊆ Λ := by
    have := (count.union (Set.Countable.preimage (s := (c₀.𝔾 : Set (GL (Fin n) 𝔸))) c₀.countable Whole.res_injective)).to_subtype
    generalize Γ ∪ _ = s at this ⊢
    exact ⟨.closure s, by simpa only [FreeGroup.closure_eq_range] using! (countable_range (FreeGroup.lift (Subtype.val : s → _))).to_subtype, Subgroup.subset_closure⟩
  refine ⟨Λ, ‹_›, ?_⟩
  filter_upwards [slow, Counted.aligned_le (eventually_countable_forall.2 fun ψ : {ψ : Exponent n | ψ.val ∈ c₀.V} =>
    T.counted.eventually_mem ((Far.Halves.Kept.port (W := T.source) full.fibres ()).exp ψ.1))]
  rintro A₀ ⟨R, eΓ, base, G, slow⟩ has
  rw [← eΓ] at labels
  have := G.count.2
  obtain ⟨c, same, group, rfl, sub, sub', absorbs⟩ := all ((cV.insert θ).union (Set.Countable.image (s := (G.E : Set (Exponent n))) G.count.1 Exponent.val)) c𝓐 G.𝓡
  rw [← group] at labels
  obtain ⟨E⟩ := Source.Has.nonempty_embedding (W := T.source) (𝓖 := c.𝓖) (T.source.has (some true)) c.M T.rank (c.Θ.mem 0)
  refine ⟨R, base, c, E.hom, E.exp, rfl, fun _ m => sub (.inl (.inr m)), sub', E.hom_emb, E.hom_x, Whole.eventually_data (Θ := c₀.Θ) (isTotal full) slow (isBlurred c full C E)
    (subset_union_left.trans labels) (fun _ m => labels (.inr m)) ⟨⟨θ, sub (.inl (.inl rfl))⟩, by rwa [c.eq, same, ← c₀.eq]⟩
    absorbs (fun ψ m => sub (.inr ⟨ψ, m, rfl⟩)) (funext fun i => by rw [c.terms, c₀.terms, c.eq, c₀.eq, same]) fun φ m => ?_⟩
  have term (i) : c₀.Θ.γ i ∈ ↑c₀.V ∩ thetas n := ⟨c₀.terms i ▸ (c₀.γ i).2, c₀.Θ.mem i⟩
  obtain ⟨m, theta⟩ : φ ∈ ↑c₀.V ∩ thetas n := union_subset (range_subset_iff.2 fun x : c.𝔾 × ℕ =>
    mem_inter (c₀.stable ⟨x.1, group.le x.1.2⟩ ⟨_, (term x.2).1⟩) (Polytopes.smul_mem_thetas (Blur.True.absDet_special _ (c.le x.1.2)) (term x.2).2)) c₀.exhausts.le m
  let ψ : Exponent n := ⟨φ - c₀.Θ.γ 0, sub_eq_zero.2 (theta.2.1.trans (term 0).2.2.1.symm), (map_sub Grand.Test.mass ..).trans (sub_eq_zero.2 (theta.2.2.trans (term 0).2.2.2.symm))⟩
  exact ⟨ψ, (slow.mem_iff ψ).2 (Whole.eventually_exponent.2 (has ⟨ψ, c₀.V.sub_mem m (term 0).1⟩)), add_sub_cancel ..⟩

end FormsAsCovers.Summit.Total
