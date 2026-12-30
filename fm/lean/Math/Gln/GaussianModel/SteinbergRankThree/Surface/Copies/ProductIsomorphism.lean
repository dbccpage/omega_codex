import Gln.GaussianModel.SteinbergRankThree.Surface.Copies.Basic
import Gln.GaussianModel.SteinbergRankThree.Surface.Copies.CoordinatewiseIsomorphism
noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Maass.Copying Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] {G : HaarGroup} {P I J ι : Type} [MulAction G P] [Finite ι] {δ : ℝ} {R S A : Set Site} {N N' Q : Ω.Sub Unit}
  {X Y : Ω.Sub ι}

namespace Copying

omit [Tensor Ω] in
theorem inf_pow_inf (X : Ω.Sub ι) (N Q : Ω.Sub Unit) : X ⊓ (N ⊓ Q).pow ι = X ⊓ N.pow ι ⊓ Q.pow ι := by
  ext; simp only [Lin.Sub.mem_pow, Lin.Sub.mem_inf, forall_and, and_assoc]

theorem rk_inf_eq_prod {M : I → Ω.Sub Unit} (d : Pairwise fun i j => Indep (M i) (M j)) (s : Finset I) : rk (s.inf M) = ∏ i ∈ s, rk (M i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s n ih => rw [inf_cons, prod_cons, ← ih, Indep.rk_inf (Indep.symm ((Apart _).finsetInf fun i m => d (ne_of_mem_of_not_mem m n)))]

structure Bridge (S A : Set Site) (N N' : Ω.Sub Unit) where
  Q : Ω.Sub Unit
  Q' : Ω.Sub Unit
  Θ : Ω.Sub (Unit ⊕ Unit)
  on_Q : On A Q
  on_Q' : On A Q'
  on_Θ : On (S ∪ A) Θ
  iso : GraphIso Θ ⊥ (N ⊓ Q) ⊥ (N' ⊓ Q')
  ne : N' ⊓ Q' ≠ ⊥

theorem exists_bridge {X X' : J → Ω.Sub Unit} (h : NearIso ⊤ δ N X N' X') (c : S.Countable) (o : On S N ∧ ∀ j, On S (X j))
    (o' : On S N' ∧ ∀ j, On S (X' j)) (a : A.Infinite) (d : Disjoint S A) (n : N' ≠ ⊥) (l : ∀ j, X j ≤ N ∧ X' j ≤ N') :
    ∃ b : Bridge S A N N', ∀ j, miss b.Θ (X j) (X' j) ≤ δ := by
  obtain ⟨Q, Q', Θ, q, q', θ, w⟩ := h.exists_witness c o o' a d
  have n := inf_ne_bot (On.indep o'.1 q' d) n w.ne.2
  refine ⟨⟨Q, Q', Θ, q, q', θ, w.iso, n⟩, fun j => ?_⟩
  rw [miss_eq w.iso, div_le_iff₀ (Copying.rk_pos.2 n), w.rk_eq, ← carry_inf_source w.iso, carry_unit]
  simpa only [Lin.Sub.pow_unit, ← inf_assoc, inf_eq_left.2 (l j).1, inf_eq_left.2 (l j).2] using w.near j

structure Bridge.IsProd [Fintype I] {S A : I → Set Site} {N N' : I → Ω.Sub Unit} (c : Bridge (⋃ i, S i) (⋃ i, A i) (univ.inf N) (univ.inf N'))
    (b : ∀ i, Bridge (S i) (A i) (N i) (N' i)) : Prop where
  Q_eq : c.Q = univ.inf fun i => (b i).Q
  Q'_eq : c.Q' = univ.inf fun i => (b i).Q'
  carry_eq (i) {ι : Type} [Finite ι] {X : Ω.Sub ι} : (∀ j ≠ i, Indep (b j).Θ X) → carry c.Θ X = carry (b i).Θ X ⊓ (univ.inf N' ⊓ c.Q').pow ι
  miss_eq (i) {ι : Type} [Finite ι] {X Y : Ω.Sub ι} : (∀ j ≠ i, Indep (b j).Θ X) → (∀ j ≠ i, Indep (b j).Θ Y) → miss c.Θ X Y = miss (b i).Θ X Y

theorem Bridge.exists_prod [Fintype I] {S A : I → Set Site} {N N' : I → Ω.Sub Unit} (b : ∀ i, Bridge (S i) (A i) (N i) (N' i))
    (d : Pairwise fun i j => Indep (b i).Θ (b j).Θ) : ∃ c, Bridge.IsProd c b := by
  classical
  obtain ⟨Ψ, k, m, e⟩ := exists_iso_prod (fun i => (b i).iso) d univ
  have r (N Q : I → Ω.Sub Unit) : univ.inf (fun i => N i ⊓ Q i) = univ.inf N ⊓ univ.inf Q := Finset.inf_inf
  have n : univ.inf (fun i => N' i ⊓ (b i).Q') ≠ ⊥ := by
    rw [← Copying.rk_pos, rk_inf_eq_prod fun i j n => indep_target (b i).iso (indep_target (b j).iso (d n.symm)).symm]
    exact prod_pos fun i _ => Copying.rk_pos.2 (b i).ne
  refine ⟨⟨univ.inf fun i => (b i).Q, univ.inf fun i => (b i).Q', Ψ, (On _).finsetInf fun i _ => On.mono (b i).on_Q (Set.subset_iUnion ..),
    (On _).finsetInf fun i _ => On.mono (b i).on_Q' (Set.subset_iUnion ..),
    m _ fun i _ => On.mono (b i).on_Θ (Set.union_subset_union (Set.subset_iUnion ..) (Set.subset_iUnion ..)), by rwa [r, r] at k, by rwa [r] at n⟩,
    rfl, rfl, fun i _ _ X x => by dsimp only; rw [← r]; exact e i (mem_univ _) _ X x, fun i ι _ X Y x y => ?_⟩
  rw [Copying.miss_eq k, Copying.miss_eq (b i).iso, e i (mem_univ _) _ X x]
  rw [← insert_erase (mem_univ i), inf_insert] at n ⊢
  have z {ι : Type} [Finite ι] {X : Ω.Sub ι} (x : ∀ j ≠ i, Indep (b j).Θ X) : Indep X ((univ.erase i).inf fun i => N' i ⊓ (b i).Q') :=
    Indep.symm ((Apart _).finsetInf fun j m => indep_target (b j).iso (x j (ne_of_mem_erase m)))
  have t := z fun j n => d n
  have u := indep_target (b i).iso t
  rw [inf_pow_inf _ (_ ⊓ _), inf_pow_inf Y (_ ⊓ _), inf_eq_left.2 (carry_le (X := X) (b i).iso),
    dist_inf_pow (carry_mem (Apart _) t (z x)) ((z y).inf_left ((Apart _).pow u)), u.rk_inf,
    mul_div_mul_right _ _ (Copying.rk_pos.2 (ne_bot_of_le_ne_bot n inf_le_right)).ne']

end Copying

open SteinbergRankThree.Copying

namespace Frame
variable [Fintype I] {T U : I → Frame Ω G P} {E : Set (Key G P)}

abbrev joint (T : I → Frame Ω G P) : Ω.Sub Unit := univ.inf fun i => (T i).space

structure AreCopies (T U : I → Frame Ω G P) (R : Set Site) : Prop where
  copy (i) : (T i).IsCopy (U i)
  left : Pairwise fun i j => Disjoint (T i).sites (T j).sites
  right : Pairwise fun i j => Disjoint (U i).sites (U j).sites
  countable : R.Countable := by exact Set.countable_empty
  off : ∀ i, Disjoint R (T i).sites ∧ Disjoint R (U i).sites := by simp

def Separate (T U : I → Frame Ω G P) : Prop := Pairwise fun i j => Disjoint (T i).sites (U j).sites

structure Matching (T U : I → Frame Ω G P) (R : Set Site) where
  new : I → Set Site
  factor (i) : Bridge ((T i).sites ∪ (U i).sites) (new i) (T i).space (U i).space
  all : Bridge (⋃ i, (T i).sites ∪ (U i).sites) (⋃ i, new i) (joint T) (joint U)
  countable (i) : (new i).Countable
  pairwise : Pairwise fun i j => Disjoint (new i) (new j)
  disjoint : Disjoint (R ∪ ⋃ i, (T i).sites ∪ (U i).sites) (⋃ i, new i)
  prod : all.IsProd factor

def Matching.Near (m : Matching T U R) (E : Set (Key G P)) (δ : ℝ) : Prop := ∀ i, ∀ k ∈ E, miss m.all.Θ ((T i).term k) ((U i).term k) ≤ δ

theorem Matching.Near.mono {m : Matching T U R} {E' δ'} (h : m.Near E δ) (s : E' ⊆ E) (l : δ ≤ δ') : m.Near E' δ' :=
  fun i k e => (h i k (s e)).trans l

theorem AreCopies.exists_near (h : AreCopies T U R) (a : Separate T U)
    (n : ∀ i, NearIso ⊤ δ (T i).space (fun k : E => (T i).term k) (U i).space fun k => (U i).term k) : ∃ m : Matching T U R, m.Near E δ := by
  have c (i) := (T i).countable.union (U i).countable
  obtain ⟨u, v, w⟩ := Site.exists_new (I × ℕ) (h.countable.union (Set.countable_iUnion c))
  obtain ⟨A, s, t, p, d⟩ : ∃ A : I → Set Site, (∀ i, (A i).Countable) ∧ (∀ i, (A i).Infinite) ∧ (Pairwise fun i j => Disjoint (A i) (A j)) ∧
      Disjoint (R ∪ ⋃ i, (T i).sites ∪ (U i).sites) (⋃ i, A i) :=
    ⟨fun i => Set.range fun n => u (i, n), fun _ => Set.countable_range _, fun i => Set.infinite_range_of_injective (v.comp (Prod.mk_right_injective i)),
      fun i j n => Set.disjoint_range_iff.2 (by simp [v.eq_iff, n]),
      Set.disjoint_iUnion_right.2 fun _ => Set.disjoint_right.2 (Set.forall_mem_range.2 fun _ => w _)⟩
  have e (i j) : Disjoint ((T i).sites ∪ (U i).sites) (A j) :=
    Set.disjoint_iUnion_left.1 (Set.disjoint_iUnion_right.1 (Set.disjoint_union_left.1 d).2 j) i
  have k {i j} (n : i ≠ j) : Disjoint ((T i).sites ∪ (U i).sites ∪ A i) ((T j).sites ∪ (U j).sites ∪ A j) := by
    sites [e i j, e j i, p n, a n, a n.symm, h.left n, h.right n]
  choose b near using fun i => exists_bridge (n i) (c i) ⟨On.inl (on_space _), fun _ => On.inl (on_term ..)⟩
    ⟨On.inr (on_space _), fun _ => On.inr (on_term ..)⟩ (t i) (e i i) (space_ne_bot _) (by simp)
  obtain ⟨c, r⟩ := Bridge.exists_prod b fun i j n => On.indep (b i).on_Θ (b j).on_Θ (k n)
  exact ⟨⟨A, b, c, s, p, d, r⟩, fun i x m => (r.miss_eq i (fun j n => On.indep (b j).on_Θ (On.inl (On.inl (on_term ..))) (k n))
    fun j n => On.indep (b j).on_Θ (On.inl (On.inr (on_term ..))) (k n)).trans_le (near i ⟨x, m⟩)⟩

def Matching.good (T U : I → Frame Ω G P) (R : Set Site) : Filter (Matching T U R) where
  sets := {s | ∃ E : Set (Key G P), E.Finite ∧ ∃ δ > 0, ∀ m : Matching T U R, m.Near E δ → m ∈ s}
  univ_sets := ⟨∅, by simp, 1, by simp⟩
  sets_of_superset := fun ⟨E, f, δ, p, h⟩ s => ⟨E, f, δ, p, fun m n => s (h m n)⟩
  inter_sets := fun ⟨_, f, _, p, h⟩ ⟨_, f', _, p', h'⟩ => ⟨_, f.union f', _, lt_min p p', fun m n =>
    ⟨h m (n.mono Set.subset_union_left (min_le_left ..)), h' m (n.mono Set.subset_union_right (min_le_right ..))⟩⟩

theorem AreCopies.neBot (h : AreCopies T U R) (a : Separate T U) : (Matching.good T U R).NeBot :=
  forall_mem_nonempty_iff_neBot.1 fun _ ⟨E, f, _, p, s⟩ =>
    have := f.to_subtype
    (h.exists_near (E := E) a fun i => (h.copy i).nearIso _ p).imp s

end Frame
end SteinbergRankThree
