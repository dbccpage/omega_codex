import Gln.GaussianModel.FormsAsCovers.RankModules.WildModules.Regularity
import Gln.GaussianModel.FormsAsCovers.RankModules.RationalFiltrations.BoundedDepth
import Gln.GaussianModel.FormsAsCovers.RankModules.RationalFiltrations.InvariantSubspaces
import Gln.GaussianModel.FormsAsCovers.RankModules.Galois.Descent

noncomputable section

namespace FormsAsCovers.Summit.Closed

open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples FormsAsCovers.Labels Filter Topology
open GaussianFoundations.Galois (SitedFieldEmbedding)

variable {k L Ω : Lin} [Tensor k] [Complete k] [Products k] [Tensor L] [Complete L] [Products L] [Tensor Ω] [Complete Ω] [Products Ω] {ι : Type}
  (M : Kron k ι) (j : SitedFieldEmbedding k L) {S T U : Set Site} {X : k.Sub Unit} {P : L.Sub Unit}

def rise (X : k.Sub Unit) : ℝ := rk (img M.q X) - M.l * rk (img M.p X)

@[simp] theorem growth_eq_rise : M.growth j (j X) = rise M X := by simp only [Kron.growth, rise, img_map, Emb.rk_eq]

@[simp] theorem tilt_eq_rise : M.tilt j (j X) = rise M X := growth_eq_rise M j

structure IsModuleOn (T : Set Site) (X : k.Sub Unit) : Prop where
  countable : T.Countable
  disjoint : Disjoint (M.sites ∪ M.spare) T
  keeps : ∀ a ∈ off M.ring T, Keeps a X

def IsModule (X : k.Sub Unit) : Prop := ∃ T, IsModuleOn M T X

variable {M j}

theorem IsModuleOn.lies (h : IsModuleOn M T X) : On (M.sites ∪ T) X := Steps.on_of_keeps h.countable h.keeps

theorem keeps_up_iff {a : Op k} : Keeps (up j a) (j X) ↔ Keeps a X := by rw [Keeps, img_up, Emb.le_iff]; rfl

theorem isWild_iff : M.IsWild j (j X) ↔ IsModule M X :=
  ⟨fun ⟨T, c, d, _, h⟩ => ⟨T, c, d, fun a m => keeps_up_iff.1 (h a m)⟩, fun ⟨_, h⟩ => .rational h.countable h.disjoint h.lies h.keeps⟩

theorem exists_move (s : S.Countable) (t : T.Countable) (u : U.Countable) (d : Disjoint (S ∩ T) U) : ∃ g : Laurent.Sym, (∀ x ∈ S, g x = x) ∧ g '' T ⊆ Uᶜ := by
  obtain ⟨g, f, e⟩ := GaussianFoundations.exists_copy s (t.mono (Set.sdiff_subset (t := S))) u Set.disjoint_sdiff_right
  refine ⟨g, f, Set.forall_mem_image.2 fun x m => ?_⟩
  by_cases h : x ∈ S
  exacts [(f x h).symm ▸ d.notMem_of_mem_left ⟨h, m⟩, e.notMem_of_mem_right ⟨x, ⟨m, h⟩, rfl⟩]

theorem keeps_of_copy {a : Op k} {g : Laurent.Sym} (o : On S P) (f : ∀ x ∈ S, g x = x) (h : Keeps (up j (g • a)) P) : Keeps (up j a) P := by
  rwa [← On.fixed o f, map_smul, Keeps, img_smul, Emb.le_iff] at h

theorem keeps_of_on {M : Mod k} (t : T.Countable) (u : U.Countable) (d : Disjoint M.sites T) (h : ∀ a ∈ off M.ring T, Keeps (up j a) P)
    (o : On (M.sites ∪ U) P) : ∀ a ∈ off M.ring U, Keeps (up j a) P := fun a m => by
  obtain ⟨R, r, c, l⟩ := Lies.exists_countable m.2
  obtain ⟨g, f, e⟩ := exists_move (M.countable.union u) c t (by grind)
  exact keeps_of_copy o f (h _ ⟨copy_mem_ring m.1 fun _ m => f _ (.inl m), (l.image g).mono e⟩)

theorem keeps_generated {i : SitedFieldEmbedding L Ω} {P : Ω.Sub Unit} {A : Set (Op L)} (u : U.Countable) (t : T.Countable) (d : Disjoint U T) (o : On (U ∪ T) P)
    (h : ∀ a ∈ A, ∀ g : Laurent.Sym, (∀ x ∈ U, g x = x) → Lies Tᶜ (g • a) → Keeps (up i (g • a)) P) : ∀ a ∈ off (Mod.of u A).ring T, Keeps (up i a) P := by
  rintro a ⟨m, l⟩
  obtain ⟨S, s, all⟩ : ∃ S : Set Site, S.Countable ∧ ∀ g : Laurent.Sym, (∀ x ∈ U, g x = x) → g '' S ⊆ Tᶜ → up i (g • a) ∈ stabiliser P := by
    clear l
    induction m using Subring.closure_induction with
    | mem a m =>
      obtain ⟨S, s, l⟩ := exists_lies a
      refine ⟨S, s, fun g f e => ?_⟩
      have far := (l.image g).mono e
      obtain m | m := m
      · exact h _ m g f far
      refine keeps_of_lies o ((up i).lies_iff.2 (Op.lies_iff.2 (On.mono (On.inter (Op.lies_iff.1 (Lies.image m g)) (Op.lies_iff.1 far)) ?_)))
      rintro _ ⟨⟨x, n, rfl⟩, n'⟩ (m | m)
      exacts [n (g.injective (f _ m) ▸ m), n' m]
    | zero => exact ⟨∅, by simp⟩
    | one => exact ⟨∅, by simp⟩
    | neg _ _ p => simpa using p
    | add _ _ _ _ p q | mul _ _ _ _ p q =>
      obtain ⟨⟨S, s, a⟩, S', s', b⟩ := And.intro p q
      refine ⟨_, s.union s', fun g f e => ?_⟩
      rw [Set.image_union, Set.union_subset_iff] at e
      first | simpa using add_mem (a g f e.1) (b g f e.2) | simpa using mul_mem (a g f e.1) (b g f e.2)
  obtain ⟨R, r, c, l⟩ := Lies.exists_countable l
  obtain ⟨g, f, e⟩ := exists_move (u.union c) s t (by grind)
  exact l.fixed (fun _ m => f _ (.inr m)) ▸ all g (fun _ m => f _ (.inl m)) e

theorem keeps_extend {i : SitedFieldEmbedding L Ω} {P : Ω.Sub Unit} (t : T.Countable) (d : Disjoint M.sites T) (o : On (M.sites ∪ T) P)
    (h : ∀ a ∈ off M.ring T, Keeps (up i (up j a)) P) : ∀ a ∈ off (M.extend j).ring T, Keeps (up i a) P :=
  keeps_generated M.countable t d o <| Set.forall_mem_image.2 fun b m g f far => by
    rw [← map_smul] at far ⊢; exact h _ ⟨copy_mem_ring m f, (up j).lies_iff.1 far⟩

variable (ι) in
theorem exists_shallow {ζ : ℝ} (pos : 0 < ζ) : ∃ c, ∀ {k L : Lin} [Tensor k] [Complete k] [Products k] [Tensor L] [Complete L] [Products L] {j : SitedFieldEmbedding k L}
    {M : Kron k ι} {P}, M.IsWild j P → ∃ Y, IsModule M Y ∧ M.Shallow c ζ Y ∧ rise M Y ≤ M.tilt j P + ζ ∧
      ∀ d ∈ M.ring, Lies (M.sites ∪ M.spare) d → irregularity (up j d) ⊥ P ≤ irregularity d ⊥ Y + ζ := by
  obtain ⟨u, i, -⟩ := Site.exists_new (Prop × ℕ) Set.countable_empty
  obtain ⟨w, iw, new⟩ := Site.exists_new ℕ (Set.countable_range u)
  have dW : Disjoint (Set.range (fun n => u (True, n)) ∪ .range fun n => u (False, n)) (.range w) :=
    Set.disjoint_right.2 (Set.forall_mem_range.2 fun n m => new n (m.elim (fun ⟨_, e⟩ => ⟨_, e⟩) fun ⟨_, e⟩ => ⟨_, e⟩))
  obtain ⟨c, H⟩ := exists_nearShadow ι (Set.countable_range _) (Set.countable_range _) (Set.countable_range w) (Set.infinite_range_of_injective iw)
    (by simp [Set.disjoint_left, i.eq_iff]) dW 2 (e := ζ / 3) (by positivity)
  refine ⟨c, fun {k L} _ _ _ _ _ _ j M P ⟨T, t, apart, o, keeps⟩ => ?_⟩
  have := M.disjoint
  let N := M.enlarge t Set.countable_empty (by clear * - this apart; grind)
  obtain ⟨g, N', copy, a, b⟩ := N.exists_standard_copy i
  obtain ⟨Y, s, X, built, near⟩ := H j N' _ a b (copy.isSub (show N.IsSub j P from ⟨o, fun m => keeps _ ⟨m.1, Lies.mono m.2 (by clear * - apart; grind)⟩⟩))
  obtain ⟨Y, rfl⟩ : ∃ Z, perm g Z = Y := ⟨_, perm_perm_inv ..⟩
  have far : Disjoint (M.sites ∪ M.spare) (g ⁻¹' .range w) := Set.disjoint_left.2 fun x m =>
    dW.notMem_of_mem_left (m.imp (fun m => a (copy.sites.ge ⟨x, .inl m, rfl⟩)) fun m => b (copy.spare.ge ⟨x, .inl m, rfl⟩))
  have mem {a} (m : a ∈ off M.ring (T ∪ g ⁻¹' .range w)) : g • a ∈ off N'.ring (.range w) :=
    ⟨copy.ring.2 ⟨m.1, m.2.mono fun _ n => .inr (n ∘ .inl)⟩, (m.2.image g).mono (Set.forall_mem_image.2 fun _ n => n ∘ .inr)⟩
  refine ⟨Y, ⟨_, t.union ((Set.countable_range w).preimage g.injective), apart.union_right far, fun a m => ?_⟩,
    ⟨perm g⁻¹ X, built.map (perm _).toHom fun _ m => (copy.symm.ring.2 m).1, by rw [← (perm g).dist_eq, perm_perm_inv]; linarith⟩, ?_, fun d m l => ?_⟩
  · simpa only [Keeps, img_smul, Emb.le_iff] using s.keeps _ (mem m)
  · have := (abs_le.1 s.tilt).1
    rw [j.map_perm, copy.tilt, copy.tilt] at this
    change _ ≤ M.tilt j P - M.tilt j (j Y) at this
    rw [tilt_eq_rise] at this; linarith
  obtain ⟨zero, one⟩ := N'.off_zero_one (.range w)
  have top {n} := Built.top (n := n) zero one
  have le := s.le _ (.step zero one (mem ⟨m, l.mono (apart.union_right far).subset_compl_right⟩) top top (.step zero zero zero top top top))
  have rank := (abs_le.1 s.rank).1
  have e : j d.ker = (up j d).ker := (Op.ker_map ..).symm
  simp only [img_zero, bot_sup_eq, img_one, top_inf_eq, pre_bot, Op.ker_smul, j.map_perm, ← Hom.map_inf, Emb.rk_eq, e] at le rank
  simp only [irregularity, excess_bot₂, rk_img]; simp only [excess_eq_rank_sub_rank_inf₂, rk_bot]
  linarith

end FormsAsCovers.Summit.Closed
