import Gln.GaussianModel.SteinbergRankThree.Surface.Frames

noncomputable section

namespace SteinbergRankThree

open GaussianFoundations Maass Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P V : Type} [MulAction G P]

def Frame.edge (T : V → Frame Ω G P) (up : V → V ⊕ P) (v : V) (ψ : Profile G) : Ω.Sub Unit :=
  (⨅ u, (T u).space) ⊓ (up v).elim (fun u => (T u).D (T v) ψ) fun x => (T v).K x ψ

def Frame.monomial (T : V → Frame Ω G P) (up : V → V ⊕ P) (a : V → Profile G) : Ω.Sub Unit := ⨅ v, edge T up v (a v)

namespace Frames

open _root_.SteinbergRankThree.Frame

variable (S : Frames Ω G P)

open Classical in
structure IsForest [Fintype V] (T : V → Frame Ω G P) (up : V → V ⊕ P) (ψ : V → Profile G) : Prop where
  mem (v) : T v ∈ S.frames
  disjoint : Pairwise fun u v => Disjoint (T u).sites (T v).sites
  depth : ∃ d : V → ℕ, ∀ u v, up v = .inl u → d u < d v
  small (v) : tsupport (ψ v) ⊆ S.nhd
  wide (v) : S.bound * ((ψ v).peak + ∑ u with up u = .inl v, (ψ u).peak) ≤ (T v).width

def Monomials : Prop := ∀ ⦃V : Type⦄ [Fintype V] [Nonempty V] ⦃T up ψ⦄, S.IsForest T up ψ → ∀ A B C : Finset (V → Profile G), (∀ c ∈ C, c ≤ ψ) →
  (∀ u : V → G, ∀ a ∈ A, ∀ b ∈ B, ∃ c ∈ C, ∀ v, c v (u v) ≤ (a v ⊔ b v) (u v)) → A.sup (monomial T up) ⊓ B.sup (monomial T up) ≤ C.sup (monomial T up)

def Triangles : Prop := ∀ ⦃T T' T'' ψ φ⦄, S.Fits T ψ → S.Fits T' ψ → S.Fits T' φ → S.Fits T'' φ → Disjoint T.sites T'.sites → Disjoint T.sites T''.sites →
  Disjoint T'.sites T''.sites → ∀ χ : Profile G, (∀ u v, 0 < ψ u → 0 < φ v → ψ u + φ v ≤ χ (v * u)) →
    T.D T'' χ ⊓ T'.space ≤ T.D T' ψ ⊓ T''.space ⊔ T'.D T'' φ ⊓ T.space

variable {S} [Fintype V] [Nonempty V] {T : V → Frame Ω G P} {up : V → V ⊕ P} {ψ : V → Profile G}

omit [Fintype V] [Nonempty V] in
theorem monomial_single [DecidableEq V] (v φ) : monomial T up (Pi.single v φ) = edge T up v φ := by
  refine le_antisymm (iInf_le_of_le v (by simp)) (le_iInf fun u => ?_)
  obtain rfl | n := eq_or_ne u v; simp
  refine inf_le_of_left_le (le_inf le_rfl ?_)
  cases up u <;> simp [n, K_zero, iInf_le fun u => (T u).space]

namespace Monomials

variable (h : S.Monomials) (f : S.IsForest T up ψ)
include h f

theorem edge_inf {v a b} (l : a ≤ ψ v) (k : b ≤ ψ v) : edge T up v (a ⊓ b) = edge T up v a ⊔ edge T up v b := by
  classical
  have anti {a b} (l : a ≤ b) : edge T up v b ≤ edge T up v a := inf_le_inf_left _ (by cases up v; exacts [D_anti _ _ l, K_anti _ _ l])
  refine le_antisymm ?_ (sup_le (anti inf_le_left) (anti inf_le_right))
  have := h f {Pi.single v (a ⊓ b)} {Pi.single v (a ⊓ b)} {Pi.single v a, Pi.single v b}
    (by simp [Pi.single, update_le_iff, l, k, show ∀ φ : Profile G, 0 ≤ φ from fun _ => bot_le]) fun u => by
      simpa using (le_total (a (u v)) (b (u v))).imp (fun l w => by by_cases e : w = v <;> simp [e, l]) fun l w => by by_cases e : w = v <;> simp [e, l]
  simpa only [sup_insert, sup_singleton, monomial_single, inf_idem] using this

open scoped FinsetFamily in
theorem sup_inf_sup [DecidableEq (V → Profile G)] {A B : Finset (V → Profile G)} (a : ∀ c ∈ A, c ≤ ψ) (b : ∀ c ∈ B, c ≤ ψ) :
    A.sup (monomial T up) ⊓ B.sup (monomial T up) = (A ⊻ B).sup (monomial T up) := by
  refine le_antisymm (h f _ _ _ (forall_sups_iff.2 fun x m y n => sup_le (a x m) (b y n)) fun _ _ m _ n => ⟨_, sup_mem_sups m n, fun _ => le_rfl⟩) ?_
  rw [← inf_idem ((A ⊻ B).sup _)]
  exact le_inf (h f _ _ _ a fun _ => forall_sups_iff.2 fun x m _ _ _ _ => ⟨x, m, by simp⟩) (h f _ _ _ b fun _ => forall_sups_iff.2 fun _ _ x m _ _ => ⟨x, m, by simp⟩)

theorem distrib {X Y Z} (m : {X, Y, Z} ⊆ latticeClosure {X | ∃ v, ∃ φ ≤ ψ v, edge T up v φ = X}) : X ⊓ (Y ⊔ Z) = X ⊓ Y ⊔ X ⊓ Z := by
  classical
  replace m := m.trans (latticeClosure_min (t := {X | ∃ A : Finset _, (∀ c ∈ A, c ≤ ψ) ∧ A.sup (monomial T up) = X})
    (by rintro _ ⟨v, φ, l, rfl⟩; exact ⟨{Pi.single v φ}, by simpa using! update_le_iff.2 ⟨l, fun _ _ => bot_le⟩, by simp [monomial_single]⟩)
    ⟨by rintro _ ⟨A, a, rfl⟩ _ ⟨B, b, rfl⟩; exact ⟨A ∪ B, forall_mem_union.2 ⟨a, b⟩, sup_union⟩,
      by rintro _ ⟨A, a, rfl⟩ _ ⟨B, b, rfl⟩; exact ⟨_, forall_sups_iff.2 fun x m y n => sup_le (a x m) (b y n), (h.sup_inf_sup f a b).symm⟩⟩)
  simp only [Set.insert_subset_iff, Set.singleton_subset_iff] at m
  obtain ⟨⟨A, a, rfl⟩, ⟨B, b, rfl⟩, C, c, rfl⟩ := m
  rw [← sup_union, h.sup_inf_sup f a (forall_mem_union.2 ⟨b, c⟩), h.sup_inf_sup f a b, h.sup_inf_sup f a c, sups_union_right, sup_union]

end Monomials

end Frames

end SteinbergRankThree
