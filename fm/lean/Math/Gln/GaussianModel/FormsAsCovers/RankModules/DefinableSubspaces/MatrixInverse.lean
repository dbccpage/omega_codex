import Gln.GaussianModel.FormsAsCovers.RankModules.DefinableSubspaces.Basic

noncomputable section
namespace FormsAsCovers.Labels
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub Filter Topology
open GaussianFoundations.Galois (SitedFieldEmbedding)
open Finset

variable {k L : Lin} [Tensor k] [Complete k] [Products k] [Tensor L] [Complete L] [Products L] {M : Mod k} (φ : Op k →ₒ Op L)
  {ι ι' : Type} [Fintype ι] [Fintype ι'] {A : Set (Op L)} {u u' : Op k} {X : L.Sub Unit}

def form (a : ι → M.ring) (w : ι → L.M) : L.M := ∑ i, φ (a i) (w i)

@[simp] theorem form_zero (w : ι → L.M) : form φ (0 : ι → M.ring) w = 0 := by simp [form]

@[simp] theorem form_neg (a : ι → M.ring) (w) : form φ (-a) w = -form φ a w := by simp [form]

@[simp] theorem form_elim (a : ι → M.ring) (b : ι' → M.ring) (w) :
    form φ (Sum.elim a b) w = form φ a (fun i => w (.inl i)) + form φ b fun i => w (.inr i) := by simp [form]

theorem definable_formula [Nonempty ι] (h : ∀ a ∈ M.ring, φ a ∈ A) {κ : Type} [Fintype κ] (b : ι → M.ring) (c : κ → ι → M.ring)
    {X : κ → L.Sub Unit} (d : ∀ r, Definable A (X r)) {Z : L.Sub Unit}
    (e : ∀ v, (fun _ => v) ∈ Z ↔ ∃ w, (∀ r, (fun _ => form φ (c r) w) ∈ X r) ∧ form φ b w = v) : Definable A Z := by
  classical
  obtain ⟨T, t, l⟩ := exists_lies (fun i => (b i).1, fun r i => (c r i).1)
  obtain ⟨lb, lc⟩ := lies_prod.1 l
  choose S _ s fix using fun r => on_univ (X r)
  obtain ⟨E, mul, one, o⟩ := exists_units k ι ((t.union M.countable).union (Set.countable_iUnion s))
  have keeps r m n : Keeps (φ (E m n)) (X r) :=
    keeps_of_lies ⟨S r, (Set.subset_iUnion S r).trans Set.subset_union_right, s r, fix r⟩ (φ.lies_iff.2 (o m n))
  let row (a : ι → M.ring) (n : ι) := φ (∑ i, a i * E n i)
  have mem a n : row a n ∈ A := h _ (sum_mem fun i _ => mul_mem (a i).2 (M.mem_of_lies ((o n i).mono (by grind))))
  have app a n z : row a n z = form φ a fun i => φ (E n i) z := by simp [row, form]
  have pack (a : ι → M.ring) (l : Lies T fun i => (a i).1) n m (w : ι → L.M) : row a n (∑ i, φ (E i m) (w i)) = φ (E n m) (form φ a w) := by
    rw [form, map_sum, map_sum]
    refine sum_congr rfl fun i _ => ?_
    change (φ _ * φ _) (w i) = (φ _ * φ _) (w i)
    rw [← map_mul, ← map_mul, ← ((l.apply i).apart (o n m) (by grind)).commute.eq, sum_mul]
    simp only [mul_assoc, mul, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  let N := univ.inf fun x : κ × ι => pre (row (c x.1) x.2) (X x.1)
  have inN z : (fun _ => z) ∈ N ↔ ∀ r n, (fun _ => row (c r) n z) ∈ X r := by simp [N]
  suffices Z = univ.sup fun n => img (row b n) N from
    this ▸ definable_sup fun n _ => .img (mem ..) (definable_inf fun x _ => .pre (mem ..) (d _))
  refine le_antisymm (fun v m => ?_) (Finset.sup_le fun n _ v m => ?_)
  · obtain ⟨w, x, y⟩ := (e (v ())).1 m
    have : v = ∑ n, fun _ : Unit => φ (E n n) (v ()) := by
      ext ⟨⟩; simpa using congr(φ $one.symm (v ()))
    rw [this]
    refine sum_mem fun n _ => le_sup (f := fun n => img (row b n) N) (mem_univ n) (mem_img.2 ⟨∑ i, φ (E i n) (w i), ?_, by rw [pack b lb, y]⟩)
    exact (inN _).2 fun r m => by rw [pack _ (lc.apply r)]; exact keeps_iff.1 (keeps r m n) _ (x r)
  · obtain ⟨z, x, y⟩ := mem_img.1 m
    exact (e (v ())).2 ⟨_, fun r => app .. ▸ (inN z).1 x r n, app .. ▸ y⟩

variable (M) in
def Solved (u : Op k) : Prop :=
  ∃ (ι κ : Type) (_ : Fintype ι) (_ : Nonempty ι) (_ : Fintype κ) (a b : ι → M.ring) (c : κ → ι → M.ring),
    (∀ v, ∃ w, (∀ r, form φ (c r) w = 0) ∧ form φ a w = v) ∧ ∀ w, (∀ r, form φ (c r) w = 0) → φ u (form φ a w) = form φ b w

variable {φ}

namespace Solved

theorem of_mem (m : u ∈ M.ring) : Solved M φ u :=
  ⟨Unit, Empty, inferInstance, inferInstance, inferInstance, 1, fun _ => ⟨u, m⟩, nofun, fun v => ⟨fun _ => v, nofun, by simp [form]⟩, by simp [form]⟩

theorem inverse {x : Op k} (m : x ∈ M.ring) (p : u * x ∈ M.ring) (q : x * u ∈ M.ring) (e : u * x * u = u) : Solved M φ u := by
  have e v : φ u (φ x (φ u v)) = φ u v := by simpa using congr(φ $e v)
  refine ⟨Fin 2, Fin 2, inferInstance, inferInstance, inferInstance, ![1, 0], ![0, 1], ![![⟨_, q⟩, -⟨_, m⟩], ![0, ⟨_, p⟩ - 1]],
    fun v => ⟨![v, φ u v], by simp [form, e], by simp [form]⟩, fun w h => ?_⟩
  simp [form, add_neg_eq_zero, sub_eq_zero] at h ⊢
  rw [← e, h.1, h.2]

theorem add : Solved M φ u → Solved M φ u' → Solved M φ (u + u') := by
  rintro ⟨ι, κ, _, _, _, a, b, c, x, y⟩ ⟨ι', κ', _, _, _, a', b', c', x', y'⟩
  refine ⟨ι ⊕ ι', Option (κ ⊕ κ'), inferInstance, inferInstance, inferInstance, Sum.elim a 0, Sum.elim b b',
    (·.elim (Sum.elim a (-a')) (Sum.elim (fun r => Sum.elim (c r) 0) fun r => Sum.elim 0 (c' r))), fun v => ?_, fun w h => ?_⟩
  · obtain ⟨w, h, e⟩ := x v; obtain ⟨w', h', e'⟩ := x' v
    exact ⟨Sum.elim w w', by simp [Option.forall, *]⟩
  · simp [Option.forall, add_neg_eq_zero] at h
    simp [← y _ h.2.1, ← y' _ h.2.2, h.1]

theorem mul : Solved M φ u → Solved M φ u' → Solved M φ (u * u') := by
  rintro ⟨ι, κ, _, _, _, a, b, c, x, y⟩ ⟨ι', κ', _, _, _, a', b', c', x', y'⟩
  refine ⟨ι ⊕ ι', Option (κ ⊕ κ'), inferInstance, inferInstance, inferInstance, Sum.elim 0 a', Sum.elim b 0,
    (·.elim (Sum.elim a (-b')) (Sum.elim (fun r => Sum.elim (c r) 0) fun r => Sum.elim 0 (c' r))), fun v => ?_, fun w h => ?_⟩
  · obtain ⟨w', h', e'⟩ := x' v; obtain ⟨w, h, e⟩ := x (form φ b' w')
    exact ⟨Sum.elim w w', by simp [Option.forall, *]⟩
  · simp [Option.forall, add_neg_eq_zero] at h
    simp [← y _ h.2.1, ← y' _ h.2.2, h.1]

theorem definable (s : Solved M φ u) (h : ∀ a ∈ M.ring, φ a ∈ A) (d : Definable A X) :
    Definable A (img (φ u) X) ∧ Definable A (pre (φ u) X) := by
  obtain ⟨ι, κ, _, _, _, a, b, c, x, y⟩ := s
  have d (r : Option κ) : Definable A (r.elim X fun _ => ⊥) := by cases r; exacts [d, .bot]
  refine ⟨definable_formula φ h b (·.elim a c) d fun v => ?_, definable_formula φ h a (·.elim b c) d fun v => ?_⟩ <;>
    simp only [Option.forall, Option.elim_none, Option.elim_some, Lin.Sub.mem_bot, funext_iff, Pi.zero_apply, forall_const, mem_img, mem_pre]
  · refine ⟨fun ⟨z, m, e⟩ => ?_, fun ⟨w, m, e⟩ => ⟨_, m.1, (y w m.2).trans e⟩⟩
    obtain ⟨w, k, rfl⟩ := x z
    exact ⟨w, ⟨m, k⟩, y w k ▸ e⟩
  · refine ⟨fun m => ?_, fun ⟨w, m, e⟩ => by rw [← e, y w m.2]; exact m.1⟩
    obtain ⟨w, k, rfl⟩ := x v
    exact ⟨w, ⟨y w k ▸ m, k⟩, rfl⟩

end Solved

variable (M φ) in
def solved : Subring (Op k) where
  carrier := {u | Solved M φ u}
  mul_mem' := Solved.mul
  one_mem' := Solved.of_mem (one_mem _)
  add_mem' := Solved.add
  zero_mem' := Solved.of_mem (zero_mem _)
  neg_mem' h := by simpa using (Solved.of_mem (neg_mem (one_mem _))).mul h

end FormsAsCovers.Labels
