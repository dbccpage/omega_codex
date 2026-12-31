import Gln.GaussianModel.LanglandsGroup.SplitPrimes.Generation
import Gln.GaussianModel.LanglandsGroup.Merit.Main
import Gln.GaussianModel.LanglandsGroup.HardSubspaces.Main
import Gln.GaussianModel.LanglandsGroup.HardSubspaces.HardnessEmbedding

namespace LanglandsGroupTheory.Split
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter Finset

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow} {M : Cover Θ Z} {k : SubField L}

theorem fits_of_isHigh {S : Low M} {P C n η ε} {H : Hard.HardSubspace k C n η} (h : SubspaceFromEquations.IsHigh S P H ε (ε * √(H.R / n))) :
    Fits S P H.Q H.word H.U ε := by
  obtain ⟨t, X, inj, x, near, deg⟩ := h
  refine ⟨fun i => t i, fun i j ne => Nat.pairwise_one_le_dist (inj.ne ne), X, x, near, ?_⟩
  have e i l b : halves H.Q H.word ((i, l), b) = H.Q.map (fun π => H.word (π i) l) (!b) := by
    rw [halves, against, event_eq, Partition.map_apply]; congr 1; ext; simp [Bool.eq_not]
  simp only [latDeg, Fintype.sum_prod_type, e]
  linarith

variable [Integers.Large L]

theorem exists_generator (S : Low M) (lie : Z.Lie) (hard : Hard k) (packs : k.HasPackings) (const : k ≤ constants L) :
    ∃ X : L.Sub Unit, M.field X ∧ (∀ g, Z.pos g = 0 → M.act g X = X → g = 1) ∧ Steady M X ∧
      ∃ (α : Type) (_ : Fintype α) (Y : α → L.Sub Unit), (∀ i, k (Y i)) ∧ ∀ t, ∃ ψ a, Spaced ψ ∧ (∀ i, Central (ψ i)) ∧
        M.act (Z.real t) X = latStep Y (fun i => S.J (ψ i)) a := by
  obtain ⟨P, high⟩ := SubspaceFromEquations.exists_high S
  obtain ⟨C, c, many⟩ := hard.exists_subspace packs
  obtain ⟨ε, pos, gen⟩ := generates S P lie c
  obtain ⟨η, pos, high⟩ := high C ε pos
  obtain ⟨n, ⟨H⟩, high, hn⟩ := ((many η pos).and_eventually (high.and (eventually_gt_atTop 0))).exists
  have mem := spaces_mem (y := H.word) H.Q_mem H.U_mem
  have y i : Neutral (spaces H.Q H.word H.U i) := const (mem i)
  obtain ⟨t, s, gen⟩ := gen (fun π => const (H.Q_mem π)) (const H.U_mem) hn H.R_pos H.wide (fits_of_isHigh (high H const))
  exact ⟨_, step_mem S y s _, gen, steady S y s _, _, inferInstance, _, mem, fun x =>
    ⟨_, _, s.pull (Z.real x), fun i => (central_profiles P i).pull x, act_step S y s _ _⟩⟩

instance : HasSteadyGenerators where
  out {L _ _ Θ F₀ F Z} M lie _ packs _ hard primes steps := by
    obtain ⟨L₁, _, _, φ, M₁, S, O, keeps, enlarges, old⟩ := exists_low M lie primes steps
    obtain ⟨X, mem, gen, steady, α, _, Y, y, step⟩ := exists_generator (k := (F₀ ⊓ constants L).image φ.toFieldEmbedding) S lie
      (hard.map (φ.toFieldEmbedding.toPartialFieldEmb _) le_rfl fun _ _ X m => ⟨X, m, rfl⟩) (packs.image _) (by rintro _ _ _ ⟨X, m, rfl⟩; exact φ.neutral_iff.2 m.2)
    choose Y₀ y₀ e using fun i => SubField.image_apply.1 (y i)
    obtain rfl : (fun i => φ (Y₀ i)) = Y := funext e
    refine ⟨⟨L₁, φ, keeps, M₁, enlarges, X, mem, gen, steady, O.field, fun t => ?_, O.𝒰, O.le_atTop, O.emb, O.range_le, O.extension_mem_subfield, O.const_compatibility⟩⟩
    obtain ⟨ψ, a, s, central, e⟩ := step t
    exact e ▸ O.latStep_mem (fun i => (y₀ i).1) (fun i => (y₀ i).2) (separate S s) (fun i => old _ (s.bump i) (central i)) a

end LanglandsGroupTheory.Split
