import Gln.GaussianModel.SteinbergForms.Variety.Copies.Basic
import Gln.GaussianModel.SteinbergRankThree.Surface.Copies.CoordinatewiseIsomorphism
noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology SteinbergRankThree.Copying

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {G : DimGroup} {P I ι κ α : Type} [MulAction G P] [Finite ι] [Finite κ] [Finite α] {R R' : Set Site}
  {T U : I → Frame Ω G P} {A A' B B' : Frame Ω G P} {X Y X' Y' : Ω.Sub ι}

def Copying.stableBy (e : Ω.Map Unit Unit) : Class Ω :=
  let g : Ω.M →+ Ω.M := .mk' (fun x => e (fun _ => x) ()) fun x y => congrFun (map_add e (fun _ => x) fun _ => y) ()
  { Mem X := ∀ x ∈ X, (fun i => g (x i)) ∈ X
    top := by simp
    inf a b x m := ⟨a x m.1, b x m.2⟩
    map {_ _ _ _ f _} a _ := fun ⟨x, m, e⟩ => ⟨_, a x m, e ▸ funext (f.app_natural g x)⟩
    comap {_ _ _ _ f _} a x m := by rw [Lin.Sub.mem_comap, funext (f.app_natural g x)]; exact a _ m }

omit [Tensor Ω] in
theorem Copying.stableBy_iff {e : Ω.Map Unit Unit} : stableBy e X ↔ carry e.graph X ≤ X := by
  refine ⟨fun h y m => ?_, fun h x m => h (mem_carry.2 ⟨x, m, fun _ => by simp⟩)⟩
  obtain ⟨x, m, r⟩ := mem_carry.1 m
  have r (i) : e (fun _ => x i) = fun _ => y i := by simpa using r i
  simpa [r] using h x m

open SteinbergForms.Copying

namespace Frame

inductive Same (T U : I → Frame Ω G P) (R : Set Site) : ∀ {ι : Type} [Finite ι], Ω.Sub ι → Ω.Sub ι → Prop
  | term (i k) : Same T U R ((T i).term k) ((U i).term k)
  | const {ι : Type} [Finite ι] {Z : Ω.Sub ι} : On R Z → Same T U R Z Z
  | inf {ι : Type} [Finite ι] {X Y X' Y' : Ω.Sub ι} : Same T U R X Y → Same T U R X' Y' → Same T U R (X ⊓ X') (Y ⊓ Y')
  | map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X Y : Ω.Sub ι} : Same T U R X Y → Same T U R (X.map f) (Y.map f)
  | comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat κ ι) {X Y : Ω.Sub ι} : Same T U R X Y → Same T U R (X.comap f) (Y.comap f)
  | lim {ι : Type} [Finite ι] {X Y : ℕ → Ω.Sub ι} {X' Y' : Ω.Sub ι} : (∀ n, Same T U R (X n) (Y n)) → Tendsto X atTop (𝓝 X') →
      Tendsto Y atTop (𝓝 Y') → Same T U R X' Y'

def Paired (T U : I → Frame Ω G P) (A B : Frame Ω G P) : Prop := ∃ i, T i = A ∧ U i = B

namespace Same

theorem symm (h : Same T U R X Y) : Same U T R Y X := by
  induction h with
  | term i k => exact term i k
  | const o => exact const o
  | inf _ _ a b => exact a.inf b
  | map f _ a => exact a.map f
  | comap f _ a => exact a.comap f
  | lim _ x y a => exact lim a y x

theorem diag (h : Same T U R X Y) : Same T T R X X := by
  induction h with
  | term i k => exact term i k
  | const o => exact const o
  | inf _ _ a b => exact a.inf b
  | map f _ a => exact a.map f
  | comap f _ a => exact a.comap f
  | lim _ x _ a => exact lim a x x

theorem emb (h : Same T U R X Y) (φ ψ : Emb Ω Ω') {T' U' : I → Frame Ω' G P} (t : ∀ i k, φ ((T i).term k) = (T' i).term k)
    (u : ∀ i k, ψ ((U i).term k) = (U' i).term k) (c : ∀ {ι : Type} [Finite ι] {Z : Ω.Sub ι}, On R Z → ψ Z = φ Z ∧ On R' (φ Z)) :
    Same T' U' R' (φ X) (ψ Y) := by
  induction h with
  | term i k => rw [t, u]; exact term i k
  | const o => rw [(c o).1]; exact const (c o).2
  | inf _ _ a b => simpa using a.inf b
  | map f _ a => simpa using a.map f
  | comap f _ a => simpa using a.comap f
  | lim _ x y a => exact lim a ((φ.continuous.tendsto _).comp x) ((ψ.continuous.tendsto _).comp y)

theorem mono (h : Same T U R X Y) (s : R ⊆ R') : Same T U R' X Y := h.emb (.id Ω) (.id Ω) (by simp) (by simp) fun o => ⟨rfl, On.mono o s⟩

theorem fEmb (h : Same T U R X Y) (j : SitedFieldEmbedding Ω Ω') : Same (fun i => (T i).map j) (fun i => (U i).map j) R (j X) (j Y) :=
  h.emb j.toEmb j.toEmb (by simp) (by simp) fun o => ⟨rfl, j.on o⟩

theorem move (h : Same T U R X Y) {g : Equiv.Perm Site} (f : ∀ s ∈ R, g s = s) : Same T (fun i => (U i).move g) R X (perm g Y) :=
  h.emb (.id Ω) (perm g) (by simp) (by simp) fun o => ⟨On.fixed o f, o⟩

theorem mem (h : Same T U R X Y) {C : Class Ω} (c : C.Closed) (t : ∀ i k, C ((T i).term k)) (r : On R ≤ C) : C X := by
  induction h with
  | term i k => exact t i k
  | const o => exact r o
  | inf _ _ a b => exact C.inf a b
  | map f _ a => exact C.map a
  | comap f _ a => exact C.comap a
  | lim _ x _ a => exact (c _).mem_of_tendsto x (.of_forall a)

theorem on (h : Same T U R X Y) {S : Set Site} (r : R ⊆ S) (t : ∀ i, (T i).sites ⊆ S) : On S X :=
  h.mem (On.closed S) (fun i _ => On.mono (on_term ..) (t i)) fun _ _ _ o => On.mono o r

theorem top : Same T U R (⊤ : Ω.Sub ι) ⊤ := const (On _).top
theorem bot : Same T U R (⊥ : Ω.Sub ι) ⊥ := const (On _).bot
theorem prod {X' Y' : Ω.Sub κ} (h : Same T U R X Y) (k : Same T U R X' Y') : Same T U R (X.prod X') (Y.prod Y') := (h.comap _).inf (k.comap _)

theorem sup (h : Same T U R X Y) (k : Same T U R X' Y') : Same T U R (X ⊔ X') (Y ⊔ Y') := by
  simp only [Lin.Sub.sup_eq_map]; exact (h.prod k).map _

theorem finsetInf {β : Type*} {s : Finset β} {X Y : β → Ω.Sub ι} (h : ∀ a ∈ s, Same T U R (X a) (Y a)) : Same T U R (s.inf X) (s.inf Y) := by
  induction s using Finset.cons_induction with
  | empty => exact top
  | cons a s _ ih => rw [Finset.forall_mem_cons] at h; simpa only [Finset.inf_cons] using h.1.inf (ih h.2)

theorem finsetSup {β : Type*} {s : Finset β} {X Y : β → Ω.Sub ι} (h : ∀ a ∈ s, Same T U R (X a) (Y a)) : Same T U R (s.sup X) (s.sup Y) := by
  induction s using Finset.cons_induction with
  | empty => exact bot
  | cons a s _ ih => rw [Finset.forall_mem_cons] at h; simpa only [Finset.sup_cons] using h.1.sup (ih h.2)

theorem inter {X Y : α → Ω.Sub ι} (h : ∀ a, Same T U R (X a) (Y a)) : Same T U R (.inter X) (.inter Y) := finsetInf fun a _ => h a
theorem pi {X Y : α → Ω.Sub ι} (h : ∀ a, Same T U R (X a) (Y a)) : Same T U R (.pi X) (.pi Y) := inter fun a => (h a).comap _
theorem sigma {ι : α → Type} [∀ a, Finite (ι a)] {X Y : ∀ a, Ω.Sub (ι a)} (h : ∀ a, Same T U R (X a) (Y a)) : Same T U R (.sigma X) (.sigma Y) :=
  inter fun a => (h a).comap _
theorem reindex (h : Same T U R X Y) (e : ι ≃ κ) : Same T U R (X.reindex e) (Y.reindex e) := h.comap _
theorem left (h : Same T U R X Y) : Same T U R (X.left κ) (Y.left κ) := inter fun _ => h.comap _
theorem right (h : Same T U R X Y) : Same T U R (X.right κ) (Y.right κ) := pi fun _ => h
theorem pow {X Y : Ω.Sub Unit} (h : Same T U R X Y) : Same T U R (X.pow κ) (Y.pow κ) := inter fun _ => h.comap _
theorem tens {X' Y' : Ω.Sub κ} (h : Same T U R X Y) (k : Same T U R X' Y') : Same T U R (X.tens X') (Y.tens Y') := h.left.inf k.right
theorem relImage {Θ Ψ : Ω.Sub (ι ⊕ κ)} (h : Same T U R Θ Ψ) (k : Same T U R X Y) : Same T U R (Θ.relImage X) (Ψ.relImage Y) :=
  ((k.comap _).inf h).map _
theorem relPreimage {Θ Ψ : Ω.Sub (κ ⊕ ι)} (h : Same T U R Θ Ψ) (k : Same T U R X Y) : Same T U R (Θ.relPreimage X) (Ψ.relPreimage Y) :=
  ((k.comap _).inf h).map _

theorem isClosed : IsClosed {p : Ω.Sub ι × Ω.Sub ι | Same T U R p.1 p.2} := IsSeqClosed.isClosed fun _ _ h t => lim h t.fst_nhds t.snd_nhds

theorem of_tendsto {β : Type*} {l : Filter β} [l.NeBot] {X Y : β → Ω.Sub ι} (x : Tendsto X l (𝓝 X')) (y : Tendsto Y l (𝓝 Y'))
    (h : ∀ᶠ a in l, Same T U R (X a) (Y a)) : Same T U R X' Y' := (isClosed (T := T) (U := U) (R := R)).mem_of_tendsto (x.prodMk_nhds y) h

theorem space (p : Paired T U A B) : Same T U R A.space B.space := by obtain ⟨i, rfl, rfl⟩ := p; exact term i .space
theorem K (p : Paired T U A B) (x ψ) : Same T U R (A.K x ψ) (B.K x ψ) := by obtain ⟨i, rfl, rfl⟩ := p; exact term i (.K x ψ)
theorem box (p : Paired T U A B) (q : Paired T U A' B') (x ψ φ) : Same T U R (A.box A' x ψ φ) (B.box B' x ψ φ) :=
  ((K p ..).inf (space q)).sup ((space p).inf (K q ..))
theorem spaces (s : Finset I) : Same T U R (s.inf fun i => (T i).space) (s.inf fun i => (U i).space) := finsetInf fun i _ => term i .space

variable [Complete Ω]

theorem iInf {β : Sort*} {X Y : β → Ω.Sub ι} (h : ∀ a, Same T U R (X a) (Y a)) : Same T U R (⨅ a, X a) (⨅ a, Y a) := by
  rw [← iInf_plift_down, ← iInf_plift_down Y]
  exact of_tendsto (tendsto_finsetInf _) (tendsto_finsetInf _) (.of_forall fun _ => finsetInf fun _ _ => h _)

theorem iSup {β : Sort*} {X Y : β → Ω.Sub ι} (h : ∀ a, Same T U R (X a) (Y a)) : Same T U R (⨆ a, X a) (⨆ a, Y a) := by
  rw [← iSup_plift_down, ← iSup_plift_down Y]
  exact of_tendsto (tendsto_finsetSup _) (tendsto_finsetSup _) (.of_forall fun _ => finsetSup fun _ _ => h _)

theorem D (p : Paired T U A B) (q : Paired T U A' B') (ψ) : Same T U R (A.D A' ψ) (B.D B' ψ) :=
  ((space p).inf (space q)).inf (iInf fun _ => iInf fun _ => iInf fun _ => iInf fun _ => box p q ..)

theorem map_inf [IsRich Ω] (h : Same T U R X Y) (d : Pairwise fun i j => Disjoint (T i).sites (T j).sites) [Countable I] (c : R.Countable)
    (o : ∀ i, Disjoint R (T i).sites) (f : Mat ι κ) (s : Finset I) :
    (X ⊓ (s.inf fun i => (T i).space).pow ι).map f = X.map f ⊓ (s.inf fun i => (T i).space).pow κ := by
  have one (i) {X Y : Ω.Sub ι} (h : Same T U R X Y) : (X ⊓ (T i).space.pow ι).map f = X.map f ⊓ (T i).space.pow κ := by
    have t : On (R ∪ ⋃ j : {j // j ≠ i}, (T j).sites)ᶜ (T i).space :=
      On.compl (on_space _) (Set.disjoint_union_left.2 ⟨o i, Set.disjoint_iUnion_left.2 fun j => d j.2⟩)
    obtain ⟨C, -, u, k⟩ := rich_top.exists_isCompl_off (by simp) (c.union (Set.countable_iUnion fun _ => countable _)) t
    have off {ι : Type} [Finite ι] {Z : Ω.Sub ι} (z : On (R ∪ ⋃ j : {j // j ≠ i}, (T j).sites) Z) : stableBy (projAlong k) Z :=
      stableBy_iff.2 (carry_le_self (by simp) (On.indep_compl z (hasMap_projAlong k t u)).symm)
    have s : stableBy (projAlong k) X := by
      refine h.mem (fun _ _ => ?_) (fun j n => ?_) fun _ _ _ z => off (On.inl z)
      · simp only [stableBy_iff, carry]; exact isClosed_le (by fun_prop) (by fun_prop)
      obtain rfl | e := eq_or_ne j i
      · intro x m; change projAlong k x ∈ _; rwa [(projAlong_eq_self k).2 (term_le _ _ m)]
      · exact off (On.inr (On.mono (on_term ..) (Set.subset_iUnion_of_subset ⟨j, e⟩ le_rfl)))
    refine le_antisymm (le_inf (Lin.Sub.map_mono f inf_le_left) ((Lin.Sub.map_mono f (inf_le_inf_right _ le_top)).trans
      ((map_inf_pow (by simp) f).le.trans inf_le_right))) ?_
    rintro _ ⟨⟨x, m, rfl⟩, n⟩
    let g : Ω.M →+ Ω.M := .mk' (fun x => projAlong k (fun _ => x) ()) fun x y => congrFun (map_add (projAlong k) (fun _ => x) fun _ => y) ()
    exact ⟨_, ⟨s x m, Lin.Sub.mem_pow.2 fun _ => projAlong_mem k _⟩,
      funext fun j => (f.app_natural g x j).trans (congrFun ((projAlong_eq_self k).2 (Lin.Sub.mem_pow.1 n j)) ())⟩
  have e {ι : Type} [Finite ι] (X : Ω.Sub ι) (N Q : Ω.Sub Unit) : X ⊓ (N ⊓ Q).pow ι = X ⊓ Q.pow ι ⊓ N.pow ι := by
    ext; simp only [Lin.Sub.mem_pow, Lin.Sub.mem_inf, forall_and]; tauto
  induction s using Finset.cons_induction with
  | empty => exact map_inf_pow (by simp) f
  | cons i s _ ih => rw [Finset.inf_cons, e, e, one i (h.inf (spaces s).pow), ih]

end Same

macro (priority := high) "same_expr" : tactic => `(tactic| repeat' first
  | with_reducible first
    | assumption | exact Same.top | exact Same.bot | apply Same.space | apply Same.K | apply Same.box | apply Same.D | apply Same.inf
    | apply Same.sup | apply Same.map | apply Same.comap | apply Same.prod | apply Same.reindex | apply Same.left | apply Same.right
    | apply Same.pow | apply Same.tens | apply Same.relImage | apply Same.relPreimage | (apply Same.pi; intro) | (apply Same.sigma; intro)
    | (apply Same.inter; intro) | (apply Same.iInf; intro) | (apply Same.iSup; intro) | (apply Same.finsetInf; intro _ _)
    | (apply Same.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2) | apply Same.const
  | (change Paired _ _ _ _; first
    | exact ⟨_, rfl, rfl⟩ | exact ⟨0, rfl, rfl⟩ | exact ⟨1, rfl, rfl⟩ | exact ⟨2, rfl, rfl⟩ | exact ⟨3, rfl, rfl⟩ | exact ⟨none, rfl, rfl⟩
    | exact ⟨some _, rfl, rfl⟩))

end Frame
end SteinbergForms
