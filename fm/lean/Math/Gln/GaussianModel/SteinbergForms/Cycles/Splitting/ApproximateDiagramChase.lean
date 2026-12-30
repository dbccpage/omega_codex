import Gln.GaussianModel.SteinbergForms.Cycles.Paths

noncomputable section
namespace SteinbergForms.Cycle.Split
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {m n k I : Type} [Finite m] [Finite n] [Finite k] {ε δ : ℝ} {U : Set Site}
set_option linter.unusedSectionVars false

def Nearly (ε : ℝ) (p : (m → Ω.M) → Prop) : Prop := ∃ K : Ω.Sub m, exc ⊤ K ≤ ε ∧ ∀ x ∈ K, p x

namespace Nearly
variable {p q : (m → Ω.M) → Prop} {X Y : Ω.Sub m}

theorem of_forall (h : ∀ x, p x) (e : 0 ≤ ε := by rfl) : Nearly ε p := ⟨⊤, by simpa, fun x _ => h x⟩
theorem nonneg : Nearly ε p → 0 ≤ ε | ⟨_, e, _⟩ => (exc_nonneg ..).trans e
theorem mono : Nearly ε p → (∀ x, p x → q x) → Nearly ε q | ⟨K, e, h⟩, l => ⟨K, e, fun x m => l x (h x m)⟩
theorem le : Nearly ε p → ε ≤ δ → Nearly δ p | ⟨K, e, h⟩, l => ⟨K, e.trans l, h⟩

protected theorem and : Nearly ε p → Nearly δ q → Nearly (ε + δ) fun x => p x ∧ q x
  | ⟨K, e, h⟩, ⟨L, d, k⟩ => ⟨K ⊓ L, (excess_inf_le₂ ..).trans (add_le_add e d), fun x m => ⟨h x m.1, k x m.2⟩⟩

theorem comp : Nearly ε p → ∀ f : Ω.Map n m, Nearly ε fun x => p (f x)
  | ⟨K, e, h⟩, f => ⟨f.preimage K, by simpa using (f.excess_preimage_le₄ ⊤ K).trans e, fun _ m => h _ (Lin.Map.mem_preimage.1 m)⟩

theorem sum {p : I → (m → Ω.M) → Prop} {ε : I → ℝ} (s : Finset I) (h : ∀ i ∈ s, Nearly (ε i) (p i)) : Nearly (∑ i ∈ s, ε i) fun x => ∀ i ∈ s, p i x := by
  induction s using Finset.cons_induction with
  | empty => exact of_forall (by simp)
  | cons i s _ ih => simp only [Finset.forall_mem_cons, Finset.sum_cons] at h ⊢; exact h.1.and (ih h.2)

theorem all [Fintype I] {p : I → (m → Ω.M) → Prop} (h : ∀ i, Nearly ε (p i)) : Nearly (Fintype.card I * ε) fun x => ∀ i, p i x := by
  simpa using sum .univ fun i _ => h i

theorem excess_le_of_nearly : Nearly ε p → (∀ x ∈ X, p x → x ∈ Y) → exc X Y ≤ ε
  | ⟨K, e, h⟩, l => ((excess_mono₃ (d := K ⊓ X) (top_inf_eq X).ge fun x m => l x m.2 (h x m.1)).trans (excess_inf_right_le ⊤ K X)).trans e

theorem excess_image_le_of_nearly {Y : Ω.Sub n} {f : Ω.Map m n} (h : Nearly ε p) (l : ∀ x ∈ X, p x → f x ∈ Y) : exc (f.image X) Y ≤ ε :=
  ((excess_mono₃ le_rfl (f.gc.l_u_le Y)).trans (f.excess_image_le₄ ..)).trans (h.excess_le_of_nearly (by simpa using l))

end Nearly

section
variable {A B : Ω.Sub m} {X Y Q R : Ω.Sub Unit}

theorem excess_sup_left₄ (A B : Ω.Sub m) : exc (A ⊔ B) B = exc A B := by simp [exc]

theorem excess_inf_eq_sub₃ {C : Ω.Sub m} (l : B ≤ C) : exc (A ⊓ C) B = exc A B - exc A C := by simp [excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 l]

theorem excess_mul_pow (a : On U A) (b : On U B) (x : On Uᶜ X) (y : On Uᶜ Y) : exc (A ⊓ X.pow m) (B ⊔ Y.pow m) = exc A B * exc X Y := by
  have := exc_pow_sup_inf_pow (X := A) (X' := B) (Q := X ⊔ Y) (Q' := Y) (by sites) (by sites) (by sites) (by sites) le_sup_right
  have l : Y.pow m ≤ (X ⊔ Y).pow m := pow_mono' le_sup_right
  rw [← sup_inf_assoc_of_le B l, excess_eq_rank_sub_rank_inf₂, ← inf_assoc, inf_right_comm, inf_eq_left.2 (sup_le l inf_le_right), ← excess_eq_rank_sub_rank_inf₂,
    inf_pow_sup (by sites) (by sites), sup_left_comm, sup_eq_left.2 (inf_le_right (a := A))] at this
  refine .trans ?_ this
  simp only [exc, sup_comm B, sup_assoc, sup_left_idem]

theorem excess_inf_sup_eq_mul₅ (a : On U Q) (b : On U R) (x : On Uᶜ X) (y : On Uᶜ Y) : exc (Q ⊓ X) (R ⊔ Y) = exc Q R * exc X Y := by
  simpa using excess_mul_pow a b x y

theorem quotRank_inf_sup_eq_mul {R' : Ω.Sub Unit} (a : On U Q) (b : On U R) (c : On U R') (x : On Uᶜ X) (y : On Uᶜ Y) (l : R ≤ R') :
    exc (Q ⊓ X ⊓ (R' ⊔ Y)) (R ⊔ Y) = exc (Q ⊓ R') R * exc X Y := by
  rw [excess_inf_eq_sub₃ (sup_le_sup_right l _), excess_inf_eq_sub₃ l, excess_inf_sup_eq_mul₅ a b x y, excess_inf_sup_eq_mul₅ a c x y, sub_mul]

theorem inf_sup_le (a : On U A) (b : On U B) (x : On Uᶜ X) (y : On Uᶜ Y) :
    A ⊓ X.pow m ⊓ (B ⊔ Y.pow m) ≤ A ⊓ B ⊓ X.pow m ⊔ A ⊓ X.pow m ⊓ Y.pow m := by
  have : A ⊓ (B ⊔ Y.pow m) ≤ A ⊓ B ⊔ Y.pow m := by rw [inf_sup_pow (by sites) (by sites)]; exact inf_le_inf_right _ le_sup_left
  have e := excess_mul_pow (Class.top _) (Class.inf _ a b) x y
  have f := excess_mul_pow (Class.top _) (Class.inf _ a b) x (Class.inf _ x y)
  rw [show exc X (X ⊓ Y) = exc X Y by simp [excess_eq_rank_sub_rank_inf₂], ← e, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, top_inf_eq, sub_right_inj] at f
  have g := eq_of_le_of_rk_le (inf_le_inf_left _ (sup_le_sup_left (pow_mono' inf_le_right) _)) f.ge
  rw [inf_comm (X.pow m), sup_comm, sup_inf_assoc_of_le _ (pow_mono' inf_le_left), pow_inf'] at g
  intro v h
  obtain ⟨p, k, q, l, rfl⟩ := mem_sup.1 (g.ge (mem_inf.2 ⟨h.1.2, this ⟨h.1.1, h.2⟩⟩))
  exact mem_sup.2 ⟨q, l, p, ⟨⟨(add_mem_cancel_right (H := A) l.1.1).1 h.1.1, k.1⟩, k.2⟩, add_comm ..⟩

theorem apply_mem {f : Ω.Map Unit Unit} (i : Indep f.graph Q) {x} (h : x ∈ Q) : f x ∈ Q := by simpa using apply_mem_pow i (x := x) (by simpa)

theorem left_mem {f : Ω.Map n k} (i : Indep f.graph B) {x : n → m → Ω.M} (h : ∀ a, x a ∈ B) (b) : (fun c => f (x · c) b) ∈ B := by
  obtain ⟨z, l, e⟩ := mem_map.1 ((map_tens i .fst).le (x := x.uncurry) (by simpa))
  simp only [mem_tens, Lin.Map.mem_graph, Mat.left_app, Mat.pull_app, funext_iff, Prod.forall, Function.uncurry_apply_pair] at l e
  simpa only [← e, l.1] using l.2 (.inr b)

omit [Tensor Ω] [Complete Ω] in
theorem mem_sup_iff {x} : x ∈ A ⊔ B ↔ ∃ b ∈ B, x - b ∈ A :=
  mem_sup.trans ⟨fun ⟨a, h, b, k, e⟩ => ⟨b, k, by simpa [← e]⟩, fun ⟨b, k, h⟩ => ⟨_, h, b, k, sub_add_cancel ..⟩⟩

omit [Tensor Ω] [Complete Ω] in
theorem mem_of_eq {x y} (h : x ∈ A) (e : y = x) : y ∈ A := e ▸ h

omit [Tensor Ω] [Complete Ω] in
theorem inl {x} (h : x ∈ A) : x ∈ A ⊔ B := le_sup_left (a := A) h

omit [Tensor Ω] [Complete Ω] in
theorem inr {x} (h : x ∈ B) : x ∈ A ⊔ B := le_sup_right (b := B) h

end

def Roomy (C : Class Ω) : Prop := ∀ ⦃m : Type⦄ [Finite m] {X : Ω.Sub m}, C X → ∃ Y, C Y ∧ IsCompl X Y

namespace Roomy
variable {C : Class Ω} (h : Roomy C)
include h

theorem exists_proj {X : Ω.Sub m} (x : C X) : ∃ e : Ω.Map m m, C.HasMap e ∧ (∀ y, e y ∈ X) ∧ ∀ y ∈ X, e y = y :=
  have ⟨_, y, i⟩ := h x; ⟨projAlong i, hasMap_projAlong i x y, by simp, by simp⟩

theorem exists_section {f : Ω.Map m n} {A B} (c : C.HasMap f) (a : C A) (b : C B) :
    ∃ s : Ω.Map n m, C.HasMap s ∧ (∀ y, s y ∈ A) ∧ (∀ y ∈ B, s y = 0) ∧ ∀ y ∈ B ⊔ f.image A, y - f (s y) ∈ B := by
  obtain ⟨X, x, i⟩ := h (C.inf a (c.preimage b))
  obtain ⟨e, k, u, v⟩ := h.exists_proj (C.sup b (c.image a))
  let g : Ω.Map (n ⊕ m) n := e.copair (-f)
  let R : Ω.Sub (n ⊕ m) := (A ⊓ X).comap .snd ⊓ g.preimage B
  have r (y z) : R.Rel y z ↔ (z ∈ A ∧ z ∈ X) ∧ e y - f z ∈ B := by simp [R, g, Lin.Sub.Rel, sub_eq_add_neg]
  have zero {y z} (l : y ∈ B) (h : R.Rel y z) : z = 0 := by
    rw [r, v y (inl l)] at h
    exact mem_bot.1 (i.inf_eq_bot.le ⟨⟨h.1.1, by simpa using sub_mem l h.2⟩, h.1.2⟩)
  let s := Lin.Map.ofGraph R (top_unique fun y _ => by
    obtain ⟨_, o, q⟩ := mem_sup_iff.1 (u y)
    obtain ⟨z, p, rfl⟩ := Lin.Map.mem_image.1 o
    have := projAlong_mem i z
    exact mem_map_fst.2 ⟨z - projAlong i z, (r ..).2 ⟨⟨sub_mem p this.1, by simp⟩, by
      simpa [← sub_add] using add_mem q (Lin.Map.mem_preimage.1 this.2)⟩⟩) (bot_unique fun z h => mem_bot.2 (zero (zero_mem _) (mem_comap_inr.1 h)))
  have key (y) : R.Rel y (s y) := by simpa only [s, Lin.Map.graph_ofGraph] using Lin.Map.rel_graph.2 (rfl (a := s y))
  refine ⟨s, ?_, fun y => ((r ..).1 (key y)).1.1, fun y l => zero l (key y), fun y l => by simpa only [v y l] using ((r ..).1 (key y)).2⟩
  simpa only [Class.HasMap, s, Lin.Map.graph_ofGraph] using C.inf (C.comap (C.inf a x)) ((k.copair c.neg).preimage b)

end Roomy

theorem exists_perm_into {S T : Set Site} (u : ¬U.Countable) (s : S.Countable) (t : T.Countable) (l : S ⊆ U) :
    ∃ g : Equiv.Perm Site, (∀ x ∈ S, g x = x) ∧ g '' T ⊆ U := by
  classical
  have : Infinite ↥(U \ S) := Set.infinite_coe_iff.2 fun h => u ((h.countable.union s).mono (by simp))
  obtain ⟨i, h⟩ := Set.countable_iff_exists_injOn.1 t
  have e := Infinite.natEmbedding ↥(U \ S)
  obtain ⟨g, k⟩ := Site.exists_extend (f := fun x => if x ∈ S then x else e (i x)) (s.union t) fun x a y b q => by
    have := (e (i x)).2.2; have := (e (i y)).2.2
    have : (e (i x)).1 = e (i y) → x ∈ T → y ∈ T → x = y := fun q a b => h a b (e.injective (Subtype.ext q))
    grind
  refine ⟨g, fun x a => by simp [k x (.inl a), a], Set.image_subset_iff.2 fun x a => ?_⟩
  rw [Set.mem_preimage, k x (.inr a)]
  split_ifs with b; exacts [l b, (e _).2.1]

theorem not_countable_compl (c : U.Countable) : ¬Uᶜ.Countable := fun h => Set.not_countable_univ (α := Site) (by simpa using c.union h)

theorem exists_zones [Finite I] {V : I → Set Site} (u : U.Countable) (c : ∀ i, (V i).Countable) (o : ∀ i, Disjoint U (V i))
    (d : Pairwise fun i j => Disjoint (V i) (V j)) :
    ∃ Z : I → Set Site, (∀ i, V i ⊆ Z i ∧ ¬(Z i).Countable ∧ Disjoint U (Z i)) ∧ Pairwise fun i j => Disjoint (Z i) (Z j) := by
  let A := (U ∪ ⋃ i, V i)ᶜ
  have a : ¬A.Countable := not_countable_compl (u.union (Set.countable_iUnion c))
  have : Infinite A := Set.infinite_coe_iff.2 fun h => a h.countable
  obtain ⟨e⟩ : Nonempty (I × A ↪ A) := (Cardinal.le_def ..).1 <| by
    simpa using (Cardinal.mul_le_max_of_aleph0_le_right (a := .mk I) (Cardinal.aleph0_le_mk A)).trans
      (max_le (Cardinal.mk_le_aleph0.trans (Cardinal.aleph0_le_mk A)) le_rfl)
  have k (p) : (e p).1 ∉ U ∧ ∀ i, (e p).1 ∉ V i := by simpa [A, -Subtype.coe_prop] using (e p).2
  have inj {p q} (h : (e p).1 = e q) : p = q := e.injective (Subtype.ext h)
  refine ⟨fun i => V i ∪ .range fun x => (e (i, x)).1, fun i => ⟨by simp, fun h => a ?_, ?_⟩, fun i j n => ?_⟩
  · exact Set.countable_univ_iff.1 ((h.preimage (f := fun x => (e (i, x)).1) fun x y q => congrArg Prod.snd (inj q)).mono fun x _ => .inr ⟨x, rfl⟩)
  · exact (o i).union_right (Set.disjoint_right.2 fun _ ⟨x, q⟩ => q ▸ (k _).1)
  · refine Set.disjoint_left.2 ?_
    rintro _ (h | ⟨x, rfl⟩) (l | ⟨y, q⟩)
    exacts [Set.disjoint_left.1 (d n) h l, (k _).2 i (q ▸ h), (k _).2 j l, n (congrArg Prod.fst (inj q)).symm]

def zone (k : SubField Ω) (U : Set Site) : Class Ω := k.toClass ⊓ On U

theorem zone_mono {k : SubField Ω} {V} (l : U ⊆ V) : zone k U ≤ zone k V := fun _ _ _ h => ⟨h.1, On.mono h.2 l⟩

theorem roomy_zone {k : SubField Ω} (h : k.Rich) (u : ¬U.Countable) : Roomy (zone k U) := fun m _ X x => by
  obtain ⟨Y, y, i⟩ := h.exists_isCompl (le_baseConstantPart x.1)
  obtain ⟨S, l, s, o⟩ := On.exists_countable x.2
  obtain ⟨T, t, p⟩ := exists_on Y
  obtain ⟨g, f, e⟩ := exists_perm_into u s t l
  exact ⟨perm g Y, ⟨k.perm_mem g y, On.mono (On.image p g) e⟩, On.fixed o f ▸ isCompl_hom i (perm g).toHom⟩

variable [IsRich Ω]

theorem roomy_on (u : ¬U.Countable) : Roomy (On (L := Ω) U) := fun _ _ _ x => (roomy_zone rich_top u ⟨trivial, x⟩).imp fun _ h => ⟨h.1.2, h.2⟩

theorem roomy_top : Roomy (⊤ : Class Ω) := fun _ _ _ _ => (rich_top.exists_isCompl auxiliaryOperator_top).imp fun _ h => ⟨trivial, h.2⟩

theorem nearly {X Y : Ω.Sub m} (h : exc X Y ≤ ε) : Nearly ε fun x => x ∈ X → x ∈ Y := by
  obtain ⟨e, -, u, v⟩ := roomy_top.exists_proj (X := X) trivial
  refine ⟨e.preimage Y, ?_, fun x a b => v x b ▸ Lin.Map.mem_preimage.1 a⟩
  rw [excess_of_ge₂ le_top, e.rk_preimage, rk_top, sub_sub_cancel]
  exact (excess_mono₃ (Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 (u x)) le_rfl).trans h

theorem nearly_subset_quotRank (X Y : Ω.Sub m) : Nearly (exc X Y) fun x => x ∈ X → x ∈ Y := nearly le_rfl

theorem Nearly.lift {p : (m → Ω.M) → Prop} (h : Nearly ε p) (f : Ω.Map m n) (A : Ω.Sub m) (B : Ω.Sub n) :
    Nearly ε fun y => ∀ x ∈ A, y - f x ∈ B → ∃ x ∈ A, y - f x ∈ B ∧ p x := by
  obtain ⟨s, -, a, -, b⟩ := roomy_top.exists_section (f := f) (A := A) (B := B) trivial trivial trivial
  exact (h.comp s).mono fun y k x u v => ⟨_, a y, b y (mem_sup_iff.2 ⟨_, Lin.Map.mem_image.2 ⟨x, u, rfl⟩, v⟩), k⟩

end SteinbergForms.Cycle.Split
