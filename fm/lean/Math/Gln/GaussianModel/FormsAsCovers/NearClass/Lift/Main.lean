import Gln.GaussianModel.FormsAsCovers.NearClass.Lift.Limit
import Gln.GaussianModel.AllRanks.Complexes.StabilityConditions

noncomputable section
namespace FormsAsCovers.Near.Lift
open GaussianFoundations.Laurent QuaternionForms Set RamanujanBound RamanujanBound.Axes Grand
open Grand.Lift (Seen Fixed Like home commute_spare across_of_lies)
open GaussianFoundations.TestsBoundedBy (odd)
variable {G B 𝕊 A : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike 𝕊 B] [AddSubgroupClass 𝕊 B] {𝒜 : G → 𝕊} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} [Ring A] {𝔽 : Frame A 𝔸} {K : Type} [OpField K] (𝕍 : Ambient 𝔽 K) (β : 𝔽.nef) (ν : PolyFun G →ₗ[ℝ] ℝ) (ℛ : Set (Arrow 𝕍 × ℝ))

def convolve (P : PolyFun G) : PolyFun G := .mk (fun g => ν (.shift g P)) fun h => (P.exists_iterate h).imp fun n z => funext fun a => by
  simp only [fwdDiff_iter_eq_sum_shift, ← Int.cast_smul_eq_zsmul ℝ, ← map_smul, ← map_sum]
  refine (congrArg ν (PolyFun.ext fun g => ?_)).trans ν.map_zero
  simpa [fwdDiff_iter_eq_sum_shift, add_assoc] using congrFun z (g + a)

@[simp] theorem convolve_apply (P g) : convolve ν P g = ν (.shift g P) := rfl

theorem exists_countable_infinite_subset_odd : ∃ S ⊆ range odd \ {home}, S.Countable ∧ S.Infinite :=
  ((infinite_range_of_injective odd.injective).sdiff (finite_singleton home)).exists_subset_countable_infinite

def homes : Set Site := insert home exists_countable_infinite_subset_odd.choose

theorem countable_odd_index_set : homes.Countable := exists_countable_infinite_subset_odd.choose_spec.2.1.insert _

theorem odd_index_set_subset_range_odd : homes ⊆ range odd := insert_subset ⟨_, rfl⟩ (exists_countable_infinite_subset_odd.choose_spec.1.trans sdiff_subset)

theorem generators_of_fixed {N : Submodule Kᵐᵒᵖ (ℕ → K)} (fg : N.FG) (h : Fixed {home} N) :
    ∃ s : Finset (ℕ → K), .span Kᵐᵒᵖ s = N ∧ ∀ ξ ∈ s, ∀ i, Lies homes (ξ i) := by
  classical
  obtain ⟨s, rfl⟩ := fg
  obtain ⟨T, -, c, o⟩ := (lies_pi (x := fun p : s × ℕ => p.1.1 p.2).2 fun _ => Nominal.lies _).exists_countable
  obtain ⟨⟨f, inj⟩, sub, -, big⟩ := And.intro (countable_iff_exists_injOn.1 (c.insert home)) exists_countable_infinite_subset_odd.choose_spec
  obtain ⟨g, e⟩ := GaussianFoundations.Site.exists_extend (f := fun t => if t = home then home else (big.natEmbedding _ (f t)).1) (c.insert home) fun a p b q e => by
    have ne n : (big.natEmbedding _ n).1 ≠ home := (sub (Subtype.prop _)).2
    dsimp only at e; split_ifs at e with u v
    exacts [u.trans v.symm, (ne _ e.symm).elim, (ne _ e).elim, inj p q ((big.natEmbedding _).injective (Subtype.ext e))]
  have fix : g home = home := (e _ (.inl rfl)).trans (ite_eq_left rfl)
  refine ⟨s.image (g • ·), le_antisymm (Submodule.span_le.2 (Finset.forall_mem_image.2 fun ξ m => h g (by simpa) ξ (Submodule.subset_span m))) fun ξ m => ?_,
    Finset.forall_mem_image.2 fun ξ m i => ((o.apply (⟨ξ, m⟩, i)).image g).mono (image_subset_iff.2 fun t m => ?_)⟩
  · rw [← smul_inv_smul g ξ]
    exact smul_mem_of_span (fun _ m => Submodule.subset_span (Finset.mem_image_of_mem _ m)) (h g⁻¹ (fun _ e => e ▸ Equiv.Perm.inv_eq_iff_eq.2 fix.symm) ξ m)
  · rw [mem_preimage, e t (.inr m)]; split; exacts [.inl rfl, .inr (Subtype.prop _)]

variable {𝕍} in
abbrev Arrow.twist (a : Arrow 𝕍) (g : 𝔽.nef) : Arrow 𝕍 := { a with src := a.src.twist g, tgt := a.tgt.twist g, maps _ := a.maps _ }

structure Lifting where
  K' : Type
  [field : OpField K']
  j : K →ₒ K'
  T : 𝕍.own →+* K'
  like : Like j 𝕍.own.subtype T
  M : Source 𝔽 𝕍.σ 𝕍.S → Source 𝔽 (T.comp 𝕍.toOwnSubring) homes
  chi (N) : (M N).chi = (ν point)⁻¹ • convolve ν N.chi
  seen {N : Source 𝔽 𝕍.σ 𝕍.S} {g k} : Seen (N.sec (β + g)) (.range k) → Seen ((M N).sec g) (.range k)
  maps {N N' : Source 𝔽 𝕍.σ 𝕍.S} {g g'} (x : 𝕍.own) : (∀ a, ∀ ξ ∈ N.sec (a + g), x.1 • ξ ∈ N'.sec (a + g')) → ∀ ξ ∈ (M N).sec g, T x • ξ ∈ (M N').sec g'
  short {a : Arrow 𝕍} {Z} : a.Short Z → ∀ g, (M Z).sec g = (M a.src).sec g ⊓ (each (T a.own)).ker ∧ (M a.tgt).sec g = ((M a.src).sec g).map (each (T a.own))
  acyclic {G' B' 𝕊' : Type} [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike 𝕊' B'] [AddSubgroupClass 𝕊' B'] {𝒜' : G' → 𝕊'} [GradedRing 𝒜'] {r'}
    {𝔹 : Axes 𝒜' r'} {v h} {N : Source 𝔽 𝕍.σ 𝕍.S} : N.ExactFor 𝔹 v h → ∀ g, Acyclic 𝔹 ((T.comp 𝕍.toOwnSubring).comp v) fun k => ((M N).sec (g + k • h) : Set (ℕ → K'))
  rank_map {a : Arrow 𝕍} {g ρ} : (a.twist g, ρ) ∈ ℛ → (Rk (((M a.src).sec g).map (each (T a.own))) ⊥).toReal = ρ / ν point

attribute [instance] Lifting.field
variable {𝕍 β ν ℛ} [Algebra ℚ K]

theorem Ranks.lifting (h : Ranks 𝕍 β ν ℛ) (pos : 0 < ν point) : Nonempty (Lifting 𝕍 β ν ℛ) := by
  obtain ⟨m, o⟩ := Grand.Lift.exists_spare K 𝕍.countable
  have c a b := commute_spare (o a) (𝕍.lies b)
  obtain ⟨S, sub, few, on⟩ := (lies_pi (x := fun p : Σ r, Finset (Fin (r + 1)) × Finset (Fin (r + 1)) =>
    m ((exists_units K (Finset (Fin (p.1 + 1)))).choose p.2.1 p.2.2)).2 fun _ =>
    (o _).mono sdiff_subset).exists_countable
  have l : 𝕍.S ⊆ 𝕍.S ∪ S := subset_union_left
  let 𝕎 : Ambient 𝔽 K := ⟨𝕍.σ, 𝕍.S ∪ S, 𝕍.countable.union few, union_subset 𝕍.subset sub, fun a => (𝕍.lies a).mono (union_subset_union_left _ l), 𝕍.across,
    fun i => (𝕍.scalar i).mono l⟩
  let wide (a : Arrow 𝕍) : Arrow 𝕎 := ⟨a.src.mono l, a.tgt.mono l, a.x, a.lies.mono l, a.comm, a.maps⟩
  obtain ⟨X⟩ := Ranks.lifted (𝕍 := 𝕎) (β := β) (ℛ := Prod.map wide id '' ℛ) (fun R _ _ _ _ E => (h R E).imp fun _ => .imp fun H k i =>
    ⟨⟨(k i).1.1, (k i).1.2⟩, forall_mem_image.2 (k i).2⟩) pos
  let i : 𝕍.own →+* 𝕎.own := Subring.inclusion fun _ m => ⟨m.1, m.2.mono (union_subset_union_left _ l)⟩
  have exact {G' B' 𝕊' : Type} [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike 𝕊' B'] [AddSubgroupClass 𝕊' B'] {𝒜' : G' → 𝕊'} [GradedRing 𝒜'] {r'}
      {𝔹 : Axes 𝒜' r'} {v h} {N : Source 𝔽 𝕍.σ 𝕍.S} (ex : N.ExactFor 𝔹 v h) g :
      Acyclic 𝔹 ((X.T.comp 𝕎.toOwnSubring).comp v) fun k => (X.M ((N.twist (g + k • h)).mono l) : Set (ℕ → X.K')) :=
    let Q := folds 𝔹 (f := 𝕍.σ.comp v) m fun a _ => c a _
    have on U V : Lies 𝕎.S (Q.E U V) := (on.apply ⟨r', U, V⟩).mono subset_union_right
    X.acyclic l N ex (fun a => (o a).mono fun _ => And.right) c ⟨fun U V => ⟨Q.E U V, forall_mem_range.2 fun b => across_of_lies ((on U V).mono 𝕎.subset) (c _ b),
      (on U V).mono subset_union_left⟩, fun _ _ _ _ => Subtype.ext ((Q.mul ..).trans (by split <;> rfl)), Subtype.ext (by simpa using Q.sum),
      fun _ _ _ => Subtype.ext (Q.comm ..)⟩ (fun U V => ⟨⟨_, rfl⟩, on U V⟩) g
  have short {a : Arrow 𝕍} {Z} (s : a.Short Z) g : (wide (a.twist g)).Short ((Z.twist g).mono l) := fun _ => s _
  exact ⟨{
    K' := X.K', j := X.j, T := X.T.comp i
    like := ⟨fun a => X.like.const (i a), fun a b => X.like.smul (i a) (i b), fun a => X.like.lies (i a), fun u v => X.like.rk u (i <| v ·)⟩
    M N := {
      sec g := X.M ((N.twist g).mono l)
      act_mem m := X.maps (𝕎.toOwnSubring _) (fun _ _ => N.act_mem (by simpa using m)) _
      exact := exact ⟨fun i => ⟨_, 𝔸.mem i, rfl⟩, 𝔽.central, 𝕍.scalar, N.exact⟩
      chi := (ν point)⁻¹ • convolve ν N.chi
      generators _ := generators_of_fixed (X.fg _) (X.fixed _)
      rank _ := (X.rank_eq _).trans (div_eq_inv_mul ..)
      seen g := ⟨_, X.seen trivial (N.eventually_seen (β + g)).exists.choose_spec⟩ }
    chi _ := rfl
    seen {N g _} := X.seen (N := (N.twist g).mono l) trivial
    acyclic := exact
    maps x k := X.maps (i x) k
    short s g := ⟨X.ker_eq (short s g), (X.map_eq (short s g)).symm⟩
    rank_map {a g _} m := X.rank_map_eq (a := wide (a.twist g)) ⟨_, m, rfl⟩ }⟩

variable [NeZero r] [FineAxes 𝔸] {s : Scale r}

variable (𝕍) in
theorem IsSlight.lifting (h : IsSlight 𝔽 s ν) (b₀ : s.b₀ = 0) (pos : 0 < ν point) : Nonempty (Lifting 𝕍 (s.b₁.toNat • 𝔽.h) ν ∅) :=
  Ranks.lifting (fun _ _ _ _ _ C => let ⟨_, E, k⟩ := exists_has 𝕍 C; ⟨_, (h.nonempty_range b₀ E).some, fun i => ⟨k i, by simp⟩⟩) pos

end FormsAsCovers.Near.Lift
