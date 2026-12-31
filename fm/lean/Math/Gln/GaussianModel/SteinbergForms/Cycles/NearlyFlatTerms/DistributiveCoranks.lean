import Gln.GaussianModel.SteinbergForms.Cycles.PathPairs

noncomputable section
namespace SteinbergForms.Cycle.Joint
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι ι' κ : Type} [MulAction G P] [Fintype ι] [Fintype ι'] [Fintype κ] {S : Variety Ω G P}
  {F : S.Ground} {U V : Set Site} {Z x E : Ω.Sub Unit} {xs ys zs s : List (Ω.Sub Unit)} {η v : ℝ} {k b : ℕ}
set_option linter.unusedSectionVars false

@[simp] def all : List (Ω.Sub Unit) → Ω.Sub Unit | [] => ⊤ | x :: l => x ⊓ all l

def co (Z : Ω.Sub Unit) (xs : List (Ω.Sub Unit)) : ℝ := exc Z (meets Z xs)

theorem meets_le_iff : meets Z xs ≤ E ↔ ∀ x ∈ xs, Z ⊓ x ≤ E := by induction xs <;> simp [*]
theorem le_meets (m : x ∈ xs) : Z ⊓ x ≤ meets Z xs := meets_le_iff.1 le_rfl x m
theorem co_comm : co Z (xs ++ ys) = co Z (ys ++ xs) := by rw [co, co, meets_append, meets_append, sup_comm]

theorem co_cons : co Z (x :: xs) = co Z xs - co (Z ⊓ x) xs + exc (Z ⊓ x ⊓ meets Z xs) (meets (Z ⊓ x) xs) := by
  rw [excess_of_ge₂ (le_inf (meets_le _) (meets_mono inf_le_left _))]; rw [co, co, co, excess_of_ge₂ (meets_le Z), excess_of_ge₂ (meets_le Z), excess_of_ge₂ (meets_le (Z ⊓ x))]
  rw [meets, pow_unit]; linarith [rk_sup_add_inf (Z ⊓ x) (meets Z xs)]

def Almost (Z : Ω.Sub Unit) (s : List (Ω.Sub Unit)) (η : ℝ) : Prop :=
  ∀ I ⊆ s, ∀ x ∈ s, ∀ J ⊆ s, exc (Z ⊓ all I ⊓ x ⊓ meets (Z ⊓ all I) J) (meets (Z ⊓ all I ⊓ x) J) ≤ 2 ^ I.length * η

theorem almost_of_map (L : Sublattice (Ω.Sub Unit)) (d : ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, a ⊓ (b ⊔ c) = a ⊓ b ⊔ a ⊓ c) (z : ⊥ ∈ L) (Φ : Ω.Sub Unit → Ω.Sub Unit)
    (bot : Φ ⊥ = ⊥) (sup : ∀ a ∈ L, ∀ b ∈ L, Φ (a ⊔ b) = Φ a ⊔ Φ b) (inf : ∀ a ∈ L, ∀ b ∈ L, exc (Φ a ⊓ Φ b) (Φ (a ⊓ b)) ≤ η)
    (h : ∀ x ∈ s, ∃ a ∈ L, Z ⊓ x = Φ a) : Almost Z s η := by
  have pos : 0 ≤ η := (exc_nonneg ..).trans (inf _ z _ z)
  have mono {a b} (p : a ∈ L) (q : b ∈ L) : Φ (a ⊓ b) ≤ Φ a ⊓ Φ b :=
    le_inf (sup_eq_right.1 (by rw [← sup _ (L.inf_mem p q) _ p]; simp)) (sup_eq_right.1 (by rw [← sup _ (L.inf_mem p q) _ q]; simp))
  intro I i x m J j
  obtain ⟨a, p, l, e⟩ : ∃ a ∈ L, Φ a ≤ Z ⊓ all I ⊓ x ∧ exc (Z ⊓ all I ⊓ x) (Φ a) ≤ I.length * η := by
    induction I with
    | nil => exact (h x m).imp fun a h => by simp [h]
    | cons y I r =>
      rw [List.cons_subset] at i; obtain ⟨a, p, l, e⟩ := r i.2; obtain ⟨b, q, f⟩ := h y i.1
      rw [show Z ⊓ all (y :: I) ⊓ x = Z ⊓ all I ⊓ x ⊓ Φ b by rw [← f, all]; ac_rfl]
      refine ⟨_, L.inf_mem p q, (mono p q).trans (inf_le_inf_right _ l), ?_⟩
      grw [excess_triangle₄ _ (Φ a ⊓ Φ b), excess_inf_right_le, e, inf a p b q]; simp [add_mul]
  obtain ⟨b, q, f, g⟩ : ∃ b ∈ L, meets Z J = Φ b ∧ Φ (a ⊓ b) ≤ meets (Z ⊓ all I ⊓ x) J := by
    induction J with
    | nil => exact ⟨⊥, z, by simp [bot]⟩
    | cons y J r =>
      rw [List.cons_subset] at j; obtain ⟨b, q, f, g⟩ := r j.2; obtain ⟨c, t, u⟩ := h y j.1
      simp only [meets, pow_unit]
      refine ⟨_, L.sup_mem t q, by rw [sup _ t _ q, f, u], ?_⟩
      rw [d a p c t b q, sup _ (L.inf_mem p t) _ (L.inf_mem p q)]; exact sup_le_sup ((mono p t).trans (inf_le_inf l (u.ge.trans inf_le_right))) g
  grw [meets_mono (inf_le_left (a := Z) (b := all I)) J, f, excess_triangle₄ _ (Φ a ⊓ Φ b), excess_inf_right_le, e, ← g, inf a p b q, ← add_one_mul]
  gcongr; exact_mod_cast I.length.lt_two_pow_self

theorem almost_of_distributes (h : Distributes {y | y ∈ s.map (Z ⊓ ·)}) : Almost Z s 0 :=
  have ⟨L, m, d⟩ := h.insert_bot
  almost_of_map L d (m (.inl rfl)) id rfl (by simp) (by simp) fun _ k => ⟨_, m (.inr (List.mem_map_of_mem (f := (Z ⊓ ·)) k)), rfl⟩

theorem abs_sum_sub {f g : ℕ → ℝ} (h : ∀ b ≤ k, |f b - g b| ≤ η) :
    |∑ b ∈ .range (k + 1), (-1) ^ b * f b - ∑ b ∈ .range (k + 1), (-1) ^ b * g b| ≤ (k + 1) * η := by
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _ η fun b m => by
    simpa [← mul_sub] using h b (Finset.mem_range_succ_iff.1 m)).trans (by simp))

namespace Almost
variable (h : Almost Z s η)
include h

theorem defect (m : x ∈ s) (j : xs ⊆ s) : exc (Z ⊓ x ⊓ meets Z xs) (meets (Z ⊓ x) xs) ≤ η := by simpa using h [] (by simp) x m xs j

theorem inf (m : x ∈ s) : Almost (Z ⊓ x) s (2 * η) := fun I i y k J j => by
  simpa only [all, ← inf_assoc, List.length_cons, pow_succ, mul_assoc] using h (x :: I) (by simp [*]) y k J j

theorem inf_all (i : xs ⊆ s) : Almost (Z ⊓ all xs) s (2 ^ xs.length * η) := by
  induction xs generalizing Z η with
  | nil => simpa
  | cons x xs r => rw [List.cons_subset] at i; simpa [inf_assoc, pow_succ, mul_assoc] using r (h.inf i.1) i.2

theorem sum (i : xs ⊆ s) (j : ys ⊆ s) (l : k ≤ xs.length) :
    |co Z (xs ++ ys) - ∑ b ∈ .range (k + 1), (-1) ^ b * co (Z ⊓ all (xs.take b)) (xs.drop (min (b + 1) k) ++ ys)| ≤ (2 ^ k - 1) * η := by
  induction k generalizing Z η xs with
  | zero => simp
  | succ k r =>
    obtain _ | ⟨x, xs⟩ := xs; simp at l
    rw [List.cons_subset] at i
    have a := abs_le.1 (r (h.inf i.1) i.2 (by simpa using l)); have b := h.defect i.1 (List.append_subset.2 ⟨i.2, j⟩)
    have c := exc_nonneg (Z ⊓ x ⊓ meets Z (xs ++ ys)) (meets (Z ⊓ x) (xs ++ ys))
    rw [List.cons_append, co_cons, Finset.sum_range_succ' _ (k + 1), abs_le]
    simp only [Nat.add_min_add_right, List.take_succ_cons, List.drop_succ_cons, all, ← inf_assoc, pow_succ, mul_neg_one, neg_mul, Finset.sum_neg_distrib, pow_zero,
      List.take_zero, inf_top_eq, Nat.zero_min, List.drop_zero]
    constructor <;> linarith

theorem sum₂ (i : xs ⊆ s) (j : ys ⊆ s) (m : zs ⊆ s) (l : k ≤ xs.length) (n : k ≤ ys.length) :
    |co Z (xs ++ (ys ++ zs)) - ∑ b ∈ .range (k + 1), (-1) ^ b * ∑ c ∈ .range (k + 1), (-1) ^ c *
      co (Z ⊓ all (xs.take b) ⊓ all (ys.take c)) (xs.drop (min (b + 1) k) ++ (ys.drop (min (c + 1) k) ++ zs))| ≤ (k + 2) * (2 ^ k * 2 ^ k) * |η| := by
  have one : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by simp)
  have e (Z) (xs ys : List (Ω.Sub Unit)) : co Z (xs ++ (ys ++ zs)) = co Z (ys ++ (xs ++ zs)) := by simp only [co, meets_append, sup_left_comm]
  refine (abs_sub_le ..).trans ((add_le_add (h.sum i (List.append_subset.2 ⟨j, m⟩) l) (abs_sum_sub (η := 2 ^ k * (2 ^ k * |η|)) fun b q => ?_)).trans ?_)
  · simp only [e _ (xs.drop _)]
    refine ((h.inf_all (List.Subset.trans (xs.take_subset b) i)).sum j (List.append_subset.2 ⟨List.Subset.trans (xs.drop_subset _) i, m⟩) n).trans ?_
    have := sub_nonneg.2 one
    nth_grw 1 [le_abs_self η]; gcongr <;> simp [q]
  · nlinarith [mul_le_mul_of_nonneg_left (le_abs_self η) (sub_nonneg.2 one), abs_nonneg η, mul_nonneg (abs_nonneg η) (mul_self_nonneg (2 ^ k - 1 : ℝ)),
      mul_nonneg (abs_nonneg η) (zero_le_one.trans one)]

end Almost

structure Lists (Y : Term Ω G P ι Unit) (F : S.Ground) (U : Set Site) (xs : List (Ω.Sub Unit)) : Prop where
  valid : Y.Valid F U
  on : ∀ x ∈ xs, On U x
  rel : Y.rel = meets Y.top xs

variable {Y : Term Ω G P ι Unit} {Y' : Term Ω G P ι' Unit} {T : Stop Ω G P ι} {l : List (Stop Ω G P ι)} {M : Tuple Ω G P κ}

theorem lists (y : Y.Valid F U) : Lists Y F U [Y.rel] := ⟨y, by simpa using y.on_rel, by simpa using y.rel_le⟩

namespace Lists
variable (h : Lists Y F U xs)
include h

theorem mono (s : U ⊆ V) : Lists Y F V xs := ⟨h.valid.mono s, fun x m => On.mono (h.on x m) s, h.rel⟩

theorem null (d : Disjoint U M.sites) (π g) : Y.null M π g = meets (Y.top ⊓ M.space) (xs ++ [Y.edgeDiagonal M π g]) ∧ ∀ x ∈ xs ++ [Y.edgeDiagonal M π g], On (U ∪ M.sites) x := by
  refine ⟨?_, List.forall_mem_append.2 ⟨fun x m => On.inl (h.on x m),
    List.forall_mem_singleton.2 (On.mono (Y.on_path_relations ..) (Set.union_subset_union_left _ h.valid.sites))⟩⟩
  rw [meets_append, ← (meets_inf (On.indep h.valid.on_top M.on_space d) fun x m => On.indep (h.on x m) M.on_space d).2, ← h.rel]
  simp [Term.null, inf_assoc, (Y.diagonalSum_le_inf M π g).trans inf_le_right]

theorem hang (y : (Y.hang T).Valid F (U ∪ T.sites)) (d : Disjoint U T.sites) : Lists (Y.hang T) F (U ∪ T.sites) (xs ++ [Y.edgeDiagonal T.toTuple id 1]) :=
  ⟨y, (h.null d ..).2, by rw [Term.hang_top, pow_unit]; exact (h.null d ..).1⟩

theorem along (s : Y.IsSlim F v) (p : IsPath F v U l) : Lists (Y.along l) F (U ∪ sitesOf l) (xs ++ edges Y.toStop l) := by
  induction l generalizing Y U xs with
  | nil => simpa using h
  | cons T l i => simpa [Set.union_assoc] using i (h.hang (h.valid.hang s p.1 p.2.1) p.2.1) p.1 p.2.2

theorem pairing (k : Lists Y' F V ys) (d : Disjoint U V) (m : Disjoint (U ∪ V) M.sites) (π g π' g') :
    Y.pairing Y' M π g π' g' = co (Y.top ⊓ M.space ⊓ Y'.top) (xs ++ (ys ++ [Y.edgeDiagonal M π g, Y'.edgeDiagonal M π' g'])) / M.unit := by
  obtain ⟨m, n⟩ := Set.disjoint_union_left.1 m
  have i {x : Ω.Sub Unit} (o : On (U ∪ M.sites) x) := On.indep o k.valid.on_top (d.union_left n.symm)
  have j {x : Ω.Sub Unit} (o : On (V ∪ M.sites) x) := On.indep o h.valid.on_top (d.symm.union_left m.symm)
  rw [Term.pairing, (h.null m π g).1, (k.null n π' g').1, (meets_inf (i (Class.inf _ (On.inl h.valid.on_top) (On.inr M.on_space))) fun x q => i ((h.null m π g).2 x q)).2,
    (meets_inf (j (Class.inf _ (On.inl k.valid.on_top) (On.inr M.on_space))) fun x q => j ((k.null n π' g').2 x q)).2,
    show Y'.top ⊓ M.space ⊓ Y.top = Y.top ⊓ M.space ⊓ Y'.top by ac_rfl, co]
  generalize Y.top ⊓ M.space ⊓ Y'.top = Z
  simp only [meets_append, meets, sup_bot_eq]; rw [sup_sup_sup_comm, sup_assoc]

omit h in
theorem part (h : Lists Y F U [x]) (s : Y.IsSlim F v) (p : IsPath F v U l) (i : b ≤ k) (j : k ≤ l.length) :
    (Y.part l k b).top = (Y.along l).top ⊓ all ((x :: edges Y.toStop l).take b) ∧
      Lists (Y.part l k b) F (U ∪ sitesOf l) ((x :: edges Y.toStop l).drop (min (b + 1) k)) := by
  induction b generalizing Y U x l k with
  | zero =>
    obtain _ | k := k
    · simpa [Term.part, Term.after] using h.along s p
    · refine ⟨by simp [Term.part, Term.after, Term.along_top]; rfl, ?_⟩
      simpa [Term.part, Term.after, Term.free] using along (Y := Y.free) (xs := []) ⟨h.valid.free, by simp, rfl⟩ s p
  | succ b r =>
    obtain _ | k := k; omega
    obtain _ | ⟨T, l⟩ := l; simp at j
    have t : (Y.next T).top = Y.top ⊓ x ⊓ T.space := by simp [Term.next, Term.top, h.rel]
    have := r (Y := Y.next T) (x := Y.edgeDiagonal T.toTuple id 1) (k := k) ⟨h.valid.next s p.1 p.2.1, fun x m => (h.null p.2.1 id 1).2 x (List.mem_append_right _ m),
      by simp [Term.next, Term.top, inf_assoc, (Y.diagonalSum_le_inf T.toTuple id 1).trans inf_le_right]⟩ p.1 p.2.2 (by omega) (by simpa using j)
    rw [show Y.part (T :: l) (k + 1) (b + 1) = (Y.next T).part l k b by simp [Term.part, Term.after], Nat.add_min_add_right, sitesOf_cons, ← Set.union_assoc]
    refine this.imp_left (·.trans ?_)
    simp only [Term.along_top, t, pow_unit, spaces_cons, List.take_succ_cons, all, edges, show (Y.next T).toStop = T from rfl]; ac_rfl

end Lists

theorem length_edges : (edges T l).length = l.length := by induction l generalizing T <;> simp [*]

theorem edges_append {l'} : edges T (l ++ l') = edges T l ++ edges (l.getLastD T) l' := by
  induction l generalizing T <;> simp [*, -List.getLastD_eq_getLast?, List.getLastD_cons, List.getLastD_nil]

end SteinbergForms.Cycle.Joint
