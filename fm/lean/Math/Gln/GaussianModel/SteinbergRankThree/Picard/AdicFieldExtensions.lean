import Gln.GaussianModel.SteinbergRankThree.Picard.AdicFields
import Gln.GaussianModel.Foundations.Nullstellensatz.Flat.Main

namespace SteinbergRankThree.Picard
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass RankTwoForms Lin.Sub Filter Topology

variable {I ι α β R : Type} [Finite ι] [Finite α] [Finite β] [Ring R] {𝒰 : Ultrafilter I} {ϖ : R} {idle : Set R}

section
variable {Ω L : Lin} [Ranked Ω] [Ranked L]

theorem ranks_pEmb {P : Class Ω} (e : PartialRankEmbedding P L) {X : Ω.Sub ι} (h : P X) : ranks (e X) = ranks X := funext fun t => by
  have p : P (Lin.Sub.pi fun _ : Fin t.1 => X) := P.pi fun _ => h
  rw [ranks, ranks, ← e.rk_eq (P.map p)]; simp [p, h]

@[simp] theorem ranks_emb (e : Emb Ω L) (X : Ω.Sub ι) : ranks (e X) = ranks X := funext fun t => by
  rw [ranks, ranks, ← e.rk_eq (.map _ _)]; congr 1; simp

theorem Imitable.of_emb (e : Emb Ω L) {graph : R → _} {𝒴 : GaussianFoundations.Class Ω} {𝒴'} (h : Imitable (e <| graph ·) ϖ idle 𝒴')
    (l : ∀ {ι : Type} [Finite ι] {Y : Ω.Sub ι}, 𝒴 Y → 𝒴' (e Y)) : Imitable graph ϖ idle 𝒴 :=
  fun _ _ _ _ _ _ X b _ y => by rw [← ranks_emb e]; simpa [data, -ranks_emb] using h (e X) b (l y)

theorem ranks_lim_mem {T : I → Lin} [∀ i, Ranked (T i)] {P : Families T} (Λ : UltraOn 𝒰 P L) {X : ∀ i, (T i).Sub ι} {b : α → ∀ i, (T i).Sub _}
    {Y : ∀ i, (T i).Sub β} {s} (x : P X) (p : ∀ a, P (b a)) (y : P Y) (h : ∀ i, ranks (data (X i) (b · i) (Y i)) ∈ closure s) :
    ranks (data (Λ.lim X) (Λ.lim <| b ·) (Λ.lim Y)) ∈ closure s := by
  refine isClosed_closure.mem_of_tendsto (b := (𝒰 : Filter I)) (tendsto_pi_nhds.2 fun t => ?_) (.of_forall h)
  have s : P fun i => Lin.Sub.pi (b · i) := P.pi p
  have d : P fun i => data (X i) (b · i) (Y i) := P.prod x (P.prod s y)
  have m : P fun i => Lin.Sub.pi fun _ : Fin t.1 => data (X i) (b · i) (Y i) := P.pi fun _ => d
  have := Λ.tendsto_rk (P.map (f := t.2.2) m)
  rw [Λ.lim_map _ m, Λ.lim_pi fun _ => d] at this
  simpa only [ranks, data, Λ.lim_prod x (P.prod s y), Λ.lim_prod s y, Λ.lim_pi (X := fun i a => b a i) p] using this

end

variable {K F F' : Lin} [Tensor K] [Tensor F] [Tensor F'] {U : Set Site}

theorem exists_lim_off (Λ : SitedUltraproduct 𝒰 (fun _ => F) F') [Λ.Termwise] (u : U.Countable) {Y : F'.Sub ι} (o : On Uᶜ Y) :
    ∃ X : I → F.Sub ι, HasLim X ∧ (∀ i, On Uᶜ (X i)) ∧ Λ.lim X = Y := by
  obtain ⟨X, x, rfl⟩ := Λ.surjective Y
  obtain ⟨T, l, t, o⟩ := On.exists_countable o
  obtain ⟨S, s, h⟩ := id x
  obtain ⟨g, fix, off⟩ := exists_copy t (s.mono (Set.sdiff_subset (t := T))) u Set.disjoint_sdiff_right
  have : HasLim X := ⟨x⟩
  exact ⟨fun i => perm g (X i), inferInstance, fun i => On.mono (On.image (h i) g) (by rintro _ ⟨a, m, rfl⟩; by_cases k : a ∈ T <;> grind),
    (UltraOn.lim_perm Λ g x).trans (On.fixed o fix)⟩

theorem Imitable.flat {graph : R → _} (h : Imitable graph ϖ idle (On Uᶜ)) (u : U.Countable) {j : SitedFieldEmbedding F F'} (flat : FlatExt j) :
    Imitable (j <| graph ·) ϖ idle (On Uᶜ) := fun ι α β _ _ _ X b Y y => by
  obtain ⟨S, s, x⟩ := exists_on X
  choose V v p using fun a => exists_on (graph (b a))
  obtain ⟨T, t, o⟩ := exists_on Y
  have c := (s.union u).union ((Set.countable_iUnion v).union t)
  obtain ⟨R, l, r, n⟩ := Set.Infinite.exists_subset_countable_infinite (s := (S ∪ U ∪ ((⋃ a, V a) ∪ T))ᶜ) fun f =>
    Set.not_countable_univ (Set.union_compl_self _ ▸ c.union f.countable)
  simp only [Set.subset_compl_comm (s := R), Set.union_subset_iff, Set.iUnion_subset_iff] at l
  replace x := On.mono x l.1.1; replace o := On.mono o l.2.2; replace p a := On.mono (p a) (l.2.1 a)
  obtain ⟨I, 𝒰, _, L, _, _, Λ, _, ⟨φ⟩⟩ := FlatTheory.imitation flat r n
  obtain ⟨X', x', e⟩ := Λ.surjective (φ X)
  obtain ⟨Y', y', off, e'⟩ := exists_lim_off Λ u (On.mono (φ.on o y) (Set.union_subset (Set.subset_compl_comm.1 l.1.2) le_rfl))
  have q : On Rᶜ (Lin.Sub.pi fun a => j (graph (b a))) := Class.pi _ fun a => j.on (p a)
  rw [data, ← ranks_pEmb φ.toPartialRankEmbedding (Class.prod _ x (Class.prod _ q o))]
  convert ranks_lim_mem Λ (b := fun a _ => graph (b a)) x' (fun _ => HasLim.out) y'.out fun i => h (X' i) b (off i) using 2
  rw [PHom.map_prod _ x (Class.prod _ q o), PHom.map_prod _ q o, PHom.map_pi _ fun a => j.on (p a), e, e', data]
  congr 3; exact funext fun a => φ.const (p a)

variable [Datum] [ValuedField K] {τ : SitedFieldEmbedding F F'}

theorem Adic.flat {j : SitedFieldEmbedding K F} (h : Adic j) (flat : FlatExt τ) : Adic (τ.comp j) := fun _ _ s l => (h s l).flat (s.mono l) flat

theorem Adic.of_comp {j : SitedFieldEmbedding K F} (h : Adic (τ.comp j)) : Adic j := fun _ _ s l => .of_emb τ.toEmb (h s l) fun o => τ.on o

theorem AdicOver.flat {j : SitedFieldEmbedding (FieldUltrapower 𝒰 K) F} (h : AdicOver 𝒰 j) (flat : FlatExt τ) : AdicOver 𝒰 (τ.comp j) :=
  fun _ _ s l => (h s l).flat (s.mono l) flat

theorem AdicOver.of_comp {j : SitedFieldEmbedding (FieldUltrapower 𝒰 K) F} (h : AdicOver 𝒰 (τ.comp j)) : AdicOver 𝒰 j :=
  fun _ _ s l => .of_emb τ.toEmb (h s l) fun o => τ.on o

variable (𝒰) in
theorem Adic.upow {j : SitedFieldEmbedding K F} (h : Adic j) : AdicOver 𝒰 (j.upow 𝒰) := fun S U s l ι α β _ _ _ X b Y o => by
  obtain ⟨Y, y, off, rfl⟩ := exists_lim_off (FieldUltraproduct.ultra 𝒰 fun _ => F) (s.mono l) o
  obtain ⟨X, x, rfl⟩ := exists_ultralimit_eq X
  have lim (a) : HasLim fun i => (Bop.val (b a i).1).graph := ⟨S, s, fun i => (b a i).2.2⟩
  have near (i) := closure_mono (t := torsionRanks ι β (fun _ => uniformiser K S) {b | ∀ i, (b i).1.On U} b)
    (by exact fun _ ⟨T, X, Y, k, e⟩ => ⟨⟨T.L, T.act.comp (Pi.evalRingHom _ i), T.nilpotent⟩, X, Y, fun a m => k _ (m i), e⟩)
    (h s l (X i) (b · i) (off i))
  convert ranks_lim_mem (FieldUltraproduct.ultra 𝒰 fun _ => F) (b := fun a i => j (Bop.val (b a i).1).graph) x.out (fun _ => HasLim.out) y.out near using 3
  exacts [rfl, funext fun _ => SitedFieldEmbedding.uprod_ultralimit ..]

end SteinbergRankThree.Picard
