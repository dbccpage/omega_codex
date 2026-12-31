import Gln.GaussianModel.LanglandsGroup.IntermediateStatements
import Gln.GaussianModel.LanglandsGroup.AuxiliaryFactorCopy
import Gln.GaussianModel.LanglandsGroup.Group.Main
import Gln.GaussianModel.LanglandsGroup.HardSubspaces.HardnessEmbedding
import Gln.GaussianModel.LanglandsGroup.HardSubspaces.SmallFieldsHard
import Gln.GaussianModel.LanglandsGroup.Models.Copies
import Gln.GaussianModel.Foundations.Nullstellensatz.Flat.Types

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter
open SteinbergRankThree (SmallField)
open RankTwoForms (finitary IsPart)

variable {L L' : Lin} [World L] [World L'] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {𝔼 𝔽 : SmallField N} {ι : Type} [Finite ι]

namespace Host
variable (H : Host 𝔽)

@[reducible] def shrink (l : 𝔼 ≤ 𝔽) : Host 𝔼 :=
  have c := H.contains
  { H with
    emb := H.emb.restrict l
    contains := ⟨c.onto, c.pos, c.theta, fun x => c.const (l x), fun x => c.mem (l x), fun z _ x => c.act z (l x)⟩
    heights := fun _ _ _ x => H.heights (l x) }

theorem emb_mem_constants {X : L.Sub ι} (x : (𝔽.field ⊓ constants L) X) : (H.emb.range ⊓ constants H.L) (H.emb X) :=
  ⟨⟨X, x.1, rfl⟩, H.contains.const x.1 x.2⟩

theorem isPacking [Nonempty ι] {Φ : L.Sub (ι ⊕ Unit)} (m : 𝔽.field Φ) (p : IsPacking Φ) : IsPacking (H.emb Φ) :=
  (Large.isPacking_iff H.emb.toPartialRankEmbedding m).2 p

theorem hasPackings : (H.emb.range ⊓ constants H.L).HasPackings := fun ι _ _ =>
  have ⟨_, p, m⟩ := 𝔽.packings ι
  ⟨_, H.isPacking m.1 p, H.emb_mem_constants m⟩

theorem swaps : (H.emb.range ⊓ constants H.L).Swaps H.emb.range := by
  rintro g R c f ι _ _ ⟨X, x, rfl⟩ ε e
  obtain ⟨T, m, o, p, d⟩ := 𝔽.swaps g R c f x ε e
  refine ⟨_, H.emb_mem_constants m, H.emb.on m.1 o, H.isPacking m.1 p, ?_⟩
  obtain ⟨T, rfl⟩ := 𝔽.field.exists_incl m.1
  obtain ⟨X, rfl⟩ := 𝔽.field.exists_incl x
  rw [← map_turn, ← SitedFieldEmbedding.map_perm, Emb.dist_eq] at d
  show dist (turn (H.emb.toSitedFieldEmbedding T) (H.emb.toSitedFieldEmbedding X)) (perm g (H.emb.toSitedFieldEmbedding X)) < ε
  rwa [← map_turn, ← SitedFieldEmbedding.map_perm, Emb.dist_eq]

theorem bijective_hom (h : H.N.field = constants H.L ⊔ H.emb.range) : Function.Bijective H.hom := by
  refine ⟨(injective_iff_map_eq_one _).2 fun g e => H.N.faithful g (by rw [← H.contains.pos, e, Z.pos_one]) fun ι _ X x => ?_, H.contains.onto⟩
  have : H.N.field ≤ agree (H.N.act g) ((SitedFieldEmbedding.id _).toPartialFieldEmb ⊤) := h.le.trans <| sup_le
    (fun _ _ _ n => ⟨⟨H.N.act.constants_le n, trivial⟩, H.N.act.const g n⟩) <| PartialFieldEmb.range_le _ |>.2 fun _ _ X x =>
      ⟨⟨H.contains.mem x, trivial⟩, (H.contains.act g x).trans (by rw [e, N.act.one_apply (𝔽.le x)]; rfl)⟩
  exact (this x).2

end Host

theorem exists_family {F : SubField L} (h : IsPart F) :
    ∃ A : Nullstellensatz.Family (fun _ => ℕ) L, (∀ n i, finitary (A n i)) ∧ A.field = F := by
  obtain ⟨s, c, fin, rfl⟩ := SteinbergRankThree.isPart_iff.1 h
  choose A e using fun n => ((c.preimage (sigma_mk_injective (i := n))).insert ⊤).exists_eq_range (Set.insert_nonempty ..)
  have m (n i) : A n i = ⊤ ∨ ⟨n, A n i⟩ ∈ s := (e n).ge ⟨i, rfl⟩
  refine ⟨A, fun n i => ?_, le_antisymm (Nullstellensatz.Family.field_le.2 fun n i => ?_) (iSup₂_le fun X x => SubField.single_le.2 ?_)⟩
  · exact (m n i).elim (· ▸ Class.top _) fun h => have ⟨S, o⟩ := fin _ h; ⟨S, S.finite_toSet, o⟩
  · exact (m n i).elim (· ▸ Class.top _) fun h => SubField.single_le.1 (le_iSup₂_of_le _ h le_rfl)
  · obtain ⟨i, h⟩ := (e X.1).le (.inr x)
    exact h ▸ Nullstellensatz.Family.mem_field (B := A) _ i

variable [KeepsPrimes] [KeepsSteps] [HasSteadyGenerators] [NoNewCovers] [Integers.Large L]

theorem no_new_covers (a : IsAbsolute N) (fin : ∀ t, finitary (Θ.A t)) (hard : Hard (constants L)) :
    ∀ᶠ 𝔽 : SmallField N in atTop, ∀ H : Host 𝔽,
      H.N.field = constants H.L ⊔ H.emb.range ∧ Function.Bijective H.hom ∧ IsMorphism H.N N H.hom := by
  obtain ⟨𝔼, primes, hard⟩ := ((KeepsPrimes.out a fin).and (hard.eventually_small N)).exists
  filter_upwards [eventually_ge_atTop 𝔼, KeepsSteps.out 𝔼 fin, KeepsSteps.bdl 𝔼, NoNewCovers.out a fin] with 𝔽 l steps bdl new H
  let G := H.shrink l
  suffices h : _ from ⟨h, H.bijective_hom h, (primes G).2⟩
  refine new H fun Y M lie => HasSteadyGenerators.out (F₀ := G.emb.range) M lie (fun _ _ _ ⟨X, x, e⟩ => ⟨X, l x, e⟩) G.hasPackings G.swaps
    (hard.map G.emb inf_le_left fun _ _ _ => G.emb_mem_constants) (primes G).1 ?_
  rintro ι _ _ _ ⟨Y', y', rfl⟩ ⟨Y, y, rfl⟩ q a
  replace q : IsSubbundlePair Y' Y := ⟨bdl H y' q.1, bdl H y q.2, (G.emb.le_iff y' y).1 q.3⟩
  exact ⟨_, steps.1 y' y q a, (steps.2 H y' y q a).symm⟩

variable [CountablyMany] [HasNeutralRetraction] [ConstantsDecide]

theorem exists_hasCopy_sameGroup (Θ : Integers.Theta L) (hard : Hard (constants L)) : ∃ k ≤ constants L, IsPart k ∧ Hard k ∧
    ∀ ⦃L' : Lin⦄ [World L'] [Integers.Large L'], HasCopy k L' →
      ∃ (L'' : Lin) (_ : World L'') (_ : Integers.Large L'') (Θ'' : Integers.Theta L''), HasCopy (constants L') L'' ∧ SameGroup Θ Θ'' := by
  obtain ⟨Θ₀, fin, -, same⟩ := exists_finitary Θ
  obtain ⟨Z, N, a⟩ := CountablyMany.exists_absolute Θ₀
  obtain ⟨𝔽, host, new, hard⟩ := ((HasNeutralRetraction.host a fin).and_eventually ((no_new_covers a fin hard).and (hard.eventually_small N))).exists
  obtain ⟨ξ, h⟩ := HasNeutralRetraction.point 𝔽
  refine ⟨ξ.range, ξ.range_le.2 fun _ _ _ x => (h x).1, Worlds.isPart_range 𝔽.isPart ξ, hard.map ξ inf_le_left fun _ _ _ x => ξ.range_self x.1, ?_⟩
  rintro L' _ _ ⟨j, l⟩
  have := (RankTwoForms.merges_constants L').toRich.isRich_lin
  obtain ⟨H, e, k⟩ := host ((constants L').toLin.comp (j.comp ξ fun _ _ _ => ξ.range_self) fun _ _ _ x => l (ξ.range_self x))
  exact ⟨H.L, _, H.large, H.Θ, ⟨e.compPartialFieldEmb (constants L').toLin, fun ι _ _ _ => (@k ι _).1 _⟩,
    (SameGroup.of_sameField same).trans (SameGroup.of_bijective H.absolute a (new H).2.2 (new H).2.1).symm⟩

theorem transfer (Θ : Integers.Theta L) (hard : Hard (constants L)) : ∃ k ≤ constants L, IsPart k ∧ Hard k ∧
    ∀ ⦃L' : Lin⦄ [World L'] [Integers.Large L'] (Θ' : Integers.Theta L'), HasCopy k L' → SameGroup Θ Θ' := by
  obtain ⟨k, l, part, hard, hosts⟩ := exists_hasCopy_sameGroup Θ hard
  refine ⟨k, l, part, hard, fun L' _ _ Θ' ⟨j, m⟩ => ?_⟩
  obtain ⟨L₂, _, _, Θ₂, ⟨e, n⟩, same⟩ := hosts ⟨j, m⟩
  obtain ⟨k', l', -, -, hyp462⟩ := exists_hasCopy_sameGroup Θ' (hard.map j le_rfl m)
  obtain ⟨L₃, _, _, Θ₃, ⟨e', n'⟩, same'⟩ := hyp462 ⟨e.restrict l', fun _ _ _ x => n (l' x)⟩
  obtain ⟨_, N', a'⟩ := CountablyMany.exists_absolute Θ'
  obtain ⟨_, N₂, a₂⟩ := CountablyMany.exists_absolute Θ₂
  obtain ⟨_, N₃, a₃⟩ := CountablyMany.exists_absolute Θ₃
  obtain ⟨_, f⟩ := ConstantsDecide.out e (e.range_le.2 n) a' a₂
  obtain ⟨_, g⟩ := ConstantsDecide.out e' (e'.range_le.2 n') a₂ a₃
  obtain ⟨_, i⟩ := same' a' a₃
  exact same.trans (.of_morphisms a₂ a' f (g.comp i))

theorem theorem1_of_claims : Statement.HardFieldTransfer := fun L _ _ Θ hard => by
  obtain ⟨k, l, part, -, h⟩ := transfer Θ hard
  obtain ⟨A, fin, rfl⟩ := exists_family part
  refine ⟨A, fun n i => ⟨l (A.mem_field n i), fin n i⟩, fun L' _ _ Θ' _ _ _ c => ?_⟩
  obtain ⟨A', neutral, type⟩ := Spectator.exists_copy c
  obtain ⟨j, e⟩ := Nullstellensatz.Family.exists_partialFieldEmb_of_type_eq type
  have : A.field ≤ ((constants L').preimage j.toSitedFieldEmbedding).image A.field.incl := A.field_le.2 fun n i =>
    have ⟨Y, y⟩ := SubField.exists_incl _ (A.mem_field n i)
    ⟨Y, show Neutral (j (A.field.incl Y)) by rw [y, e]; exact neutral n i, y⟩
  refine h Θ' ⟨j, fun _ _ _ x => ?_⟩
  obtain ⟨Y, y, rfl⟩ := this x
  exact y

end LanglandsGroupTheory
