import Gln.GaussianModel.Ramanujan.Variety.Dimension.Family.RegularSequences
import Gln.GaussianModel.Ramanujan.Variety.Points.LocalExactness

noncomputable section
namespace RamanujanBound.Variety
open Function RingTheory.Sequence
variable {k k' : Type} [CommRing k] [CommRing k'] {X : Variety k} {Y : Variety k'} {M N : Type} [AddCommGroup M] [Module X.A M] [AddCommGroup N]
  [Module X.A N] {s t : List X.A} {a : X.A}

theorem Point.isWeaklyRegular_iff_seqAt (x : X.Point) : IsWeaklyRegular (x.Stalk M) s ↔ SeqAt x.ideal.primeCompl M ⊥ s :=
  Variety.isWeaklyRegular_iff_seqAt _ (LocalizedModule.mkLinearMap _ M)

theorem regularSeq_iff_seqAt : X.RegularSeq M s ↔ ∀ x ∈ X.zeros (.ofList s), SeqAt x.ideal.primeCompl M ⊥ s :=
  forall₂_congr fun x _ => x.isWeaklyRegular_iff_seqAt

theorem injOn_iff_regAt {S : Set X.Point} : X.InjOn S (LinearMap.lsmul X.A M a) ↔ ∀ x ∈ S, RegAt x.ideal.primeCompl M ⊥ a :=
  injOn_iff.trans (forall₂_congr fun x _ => (regAt_bot (T := x.ideal.primeCompl)).symm)

theorem Point.seqAt_perm [IsNoetherianRing X.A] [Module.Finite X.A M] {x : X.Point} (h : SeqAt x.ideal.primeCompl M ⊥ s) (e : s.Perm t)
    (m : ∀ a ∈ s, a ∈ x.ideal) : SeqAt x.ideal.primeCompl M ⊥ t := by
  rw [← x.isWeaklyRegular_iff_seqAt, ← isWeaklyRegular_map_algebraMap_iff x.Ring] at h ⊢
  exact IsLocalRing.isWeaklyRegular_of_perm_of_subset_maximalIdeal h (e.map _)
    (List.forall_mem_map.2 fun a ha => (IsLocalization.AtPrime.to_map_mem_maximal_iff _ x.ideal a).2 (m a ha))

theorem Point.isWeaklyRegular_iff {x : X.Point} : RingTheory.Sequence.IsWeaklyRegular (x.Stalk M) s ↔ ∀ (i) (h : i < s.length) (m : M),
    s[i] • m ∈ (Ideal.ofList (s.take i) • ⊤ : Submodule X.A M) → ∃ b ∉ x.ideal, b • m ∈ (Ideal.ofList (s.take i) • ⊤ : Submodule X.A M) := by
  simp only [x.isWeaklyRegular_iff_seqAt, seqAt_iff, bot_sup_eq]
  rfl

theorem regularSeq_iff : X.RegularSeq M s ↔ ∀ x ∈ X.zeros (.ofList s), ∀ (i) (h : i < s.length) (m : M),
    s[i] • m ∈ (Ideal.ofList (s.take i) • ⊤ : Submodule X.A M) → ∃ b ∉ x.ideal, b • m ∈ (Ideal.ofList (s.take i) • ⊤ : Submodule X.A M) :=
  forall₂_congr fun _ _ => Point.isWeaklyRegular_iff

theorem regularSeq_cons : X.RegularSeq M (a :: s) ↔
    X.InjOn (X.zeros (.ofList s)) (LinearMap.lsmul X.A M a) ∧ X.RegularSeq (M ⧸ (Ideal.span {a} • ⊤ : Submodule X.A M)) s := by
  simp only [regularSeq_iff_seqAt, injOn_iff_regAt, seqAt_quot, SeqAt, bot_sup_eq, sup_bot_eq, ← forall₂_and, mem_zeros, Ideal.ofList_cons,
    sup_le_iff, Ideal.span_singleton_le_iff_mem]
  refine forall_congr' fun x => ⟨fun h hx => ?_, fun h hx => h hx.2⟩
  by_cases n : a ∈ x.ideal
  exacts [h ⟨n, hx⟩, ⟨fun m hm => ⟨a, n, hm⟩, seqAt_of_mem n (Ideal.mem_span_singleton_self a)⟩]

theorem regularSeq_singleton : X.RegularSeq M [a] ↔ X.InjOn .univ (LinearMap.lsmul X.A M a) := by
  simp only [regularSeq_cons, Ideal.ofList_nil, zeros_bot, and_iff_left_iff_imp]
  exact fun _ _ _ => .nil ..

namespace RegularSeq

theorem of_isWeaklyRegular (h : RingTheory.Sequence.IsWeaklyRegular M s) : X.RegularSeq M s := fun x _ =>
  (isWeaklyRegular_map_algebraMap_iff x.Ring ..).1 (h.of_isLocalizedModule x.Ring x.ideal.primeCompl (LocalizedModule.mkLinearMap _ M))
theorem nil : X.RegularSeq M [] := fun _ _ => .nil ..
theorem of_isoOn {f : M →ₗ[X.A] N} (e : X.IsoOn (X.zeros (.ofList s)) f) : X.RegularSeq M s ↔ X.RegularSeq N s :=
  forall₂_congr fun x hx => ((LinearEquiv.ofBijective _ (e x hx)).restrictScalars X.A).isWeaklyRegular_congr s
theorem of_equiv (h : X.RegularSeq M s) (e : M ≃ₗ[X.A] N) : X.RegularSeq N s := (of_isoOn (f := e.1) (.of_bijective e.bijective)).1 h

theorem append (h : X.RegularSeq M s) (h' : X.RegularSeq (M ⧸ (Ideal.ofList s • ⊤ : Submodule X.A M)) t) : X.RegularSeq M (s ++ t) := by
  simp only [regularSeq_iff_seqAt, seqAt_append, seqAt_quot, Ideal.ofList_append, zeros_sup, bot_sup_eq, sup_bot_eq] at *
  exact fun x hx => ⟨h x hx.1, h' x hx.2⟩

theorem of_append (h : X.RegularSeq M (s ++ t)) : X.RegularSeq (M ⧸ (Ideal.ofList s • ⊤ : Submodule X.A M)) t := by
  simp only [regularSeq_iff_seqAt, seqAt_append, seqAt_quot, Ideal.ofList_append, zeros_sup, bot_sup_eq, sup_bot_eq] at *
  intro x hx
  by_cases l : Ideal.ofList s ≤ x.ideal
  · exact (h x ⟨l, hx⟩).2
  · obtain ⟨b, hb, n⟩ := SetLike.not_le_iff_exists.1 l
    exact seqAt_of_mem n hb

theorem powers (h : X.RegularSeq M s) (e : List.Forall₂ (fun a b => ∃ n : ℕ, b = a ^ n) s t) : X.RegularSeq M t := by
  refine fun x hx => weaklyRegular_powers (h x ?_) e
  clear h
  induction e with
  | nil => exact hx
  | cons e _ ih =>
    obtain ⟨n, rfl⟩ := e
    simp only [mem_zeros, Ideal.ofList_cons, sup_le_iff, Ideal.span_singleton_le_iff_mem] at hx ⊢
    exact ⟨x.isPrime.mem_of_pow_mem n hx.1, ih hx.2⟩

theorem pow (h : X.RegularSeq M s) (n : ℕ) : X.RegularSeq M (s.map (· ^ n)) :=
  h.powers (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun _ _ => ⟨n, rfl⟩))

theorem perm [IsNoetherianRing X.A] [Module.Finite X.A M] (h : X.RegularSeq M s) (e : s.Perm t) : X.RegularSeq M t := by
  rw [regularSeq_iff_seqAt] at h ⊢
  intro x hx
  have m (a) (ha : a ∈ s) : a ∈ x.ideal := hx (Ideal.subset_span (e.subset ha))
  exact Point.seqAt_perm (h x (Ideal.span_le.2 m)) e m

end RegularSeq
end RamanujanBound.Variety
