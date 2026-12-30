import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Basic
import Gln.GaussianModel.Foundations.Galois.Main

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Ordinary
open Galois Lin.Sub Filter Topology
open Laurent (Op)

variable {K L : Lin} [Tensor K] [Tensor L] {ι κ B : Type} [Finite ι] [Finite κ] [Finite B] {X Y : L.Sub ι}

theorem eq_top_of_on {Z : L.Sub Unit} (o : On ∅ Z) (n : Z ≠ ⊥) : Z = ⊤ := by
  have := (On.indep o o (by simp)).rk_inf
  rw [inf_idem, left_eq_mul₀ (mt rk_eq_zero.1 n)] at this; exact eq_of_le_of_rk_le le_top (by simp [this])

abbrev coord (i : ι) : Mat ι Unit := .pull fun _ => i

theorem exists_pivot (o : On ∅ X) (n : X ≠ ⊥) : ∃ i, X.map (coord i) = ⊤ := by
  by_contra! h
  exact n (bot_unique fun x m => funext fun i => by simpa [funext_iff] using (not_imp_comm.1 (eq_top_of_on ((On ∅).map o)) (h i)).le ⟨x, m, rfl⟩)

theorem rk_pivot {i} (h : X.map (coord i) = ⊤) : rk (X ⊓ ker (coord i)) + 1 = rk X := by simpa [h] using rk_exact (coord i) X

theorem exists_rk_eq (o : On ∅ X) : ∃ n : ℕ, rk X = n := by
  obtain ⟨n, l⟩ := exists_nat_gt (rk X)
  induction n generalizing X with
  | zero => exact (l.not_ge (by simp)).elim
  | succ n ih =>
    obtain rfl | b := eq_or_ne X ⊥; · exact ⟨0, by simp⟩
    obtain ⟨i, h⟩ := exists_pivot o b
    rw [← rk_pivot h] at l ⊢
    obtain ⟨k, e⟩ := ih (X := X ⊓ ker (coord i)) (by in_class) (by simpa using l)
    exact ⟨k + 1, by simp [e]⟩

theorem eq_of_dist_lt_one (x : On ∅ X) (y : On ∅ Y) (h : dist X Y < 1) : X = Y := by
  obtain ⟨m, a⟩ := exists_rk_eq ((On ∅).sup x y); obtain ⟨n, b⟩ := exists_rk_eq ((On ∅).inf x y)
  rw [← dist_le_zero]; rw [dist_eq_rk, a, b] at h ⊢
  rw [sub_lt_iff_lt_add] at h; rw [sub_nonpos]; norm_cast at h ⊢; omega

theorem mem_of_numbers {P Q : Class L} (h : ∀ a : Op L, On ∅ a.graph → P a.graph → Q a.graph) (o : On ∅ X) (p : P X) : Q X := by
  obtain ⟨n, l⟩ := exists_nat_gt (rk X)
  induction n generalizing X with
  | zero => exact (l.not_ge (by simp)).elim
  | succ n ih =>
  replace ih {i} (h : X.map (coord i) = ⊤) : Q (X ⊓ ker (coord i)) := ih (by in_class) (by in_class) (by simpa [← rk_pivot h] using l)
  obtain rfl | b := eq_or_ne X ⊥; · exact Q.bot
  obtain ⟨i, t⟩ := exists_pivot o b
  obtain z | b := eq_or_ne (X ⊓ ker (coord i)) ⊥
  · replace z (x) (m : x ∈ X) (e : x i = 0) : x = 0 := z.le (by simpa [funext_iff, e])
    let f (j : ι) : Mat ι (Unit ⊕ Unit) := .pull (Sum.elim (fun _ => i) fun _ => j)
    have mem (j v) : v ∈ X.map (f j) ↔ ∃ x ∈ X, x i = v (.inl ()) ∧ x j = v (.inr ()) := by simp [f, funext_iff, Unique.forall_iff]
    convert Q.inter fun j => Q.comap (f := f j) (X := X.map (f j)) ?_
    · refine le_antisymm (fun x m => mem_inter.2 fun j => by exact ⟨x, m, rfl⟩) fun x m => ?_
      choose y m a b using fun j => (mem j _).1 (mem_inter.1 m j)
      simp only [f, Mat.pull_app, Sum.elim_inl, Sum.elim_inr] at a b
      convert m i; ext j; rw [← b, sub_eq_zero.1 (z _ (sub_mem (m j) (m i)) (by simp [a]))]
    obtain ⟨a, e⟩ := (Op.exists_graph (Γ := X.map (f j))).2 ⟨by rw [← t]; ext; simp [f],
      bot_unique fun v m => let ⟨x, m, a, b⟩ := (mem j _).1 m; funext fun _ => by simpa [z x m (by simpa using a)] using b.symm⟩
    exact e ▸ h a (e ▸ (On ∅).map o) (e ▸ P.map p)
  obtain ⟨j, s⟩ := exists_pivot (by in_class) b
  convert Q.sup (ih t) (ih (top_unique (s.ge.trans (map_mono _ inf_le_left))))
  rw [inf_comm X (ker (coord j)), ← sup_inf_assoc_of_le _ inf_le_left, ← Lin.Sub.comap_map, s]; simp

variable (L) in
def numbers : Subring (Op L) := FixedPoints.subring (Op L) (Equiv.Perm Site)

theorem mem_numbers {a : Op L} : a ∈ numbers L ↔ On ∅ a.graph := by
  rw [on_iff Set.countable_empty]; exact forall_congr' fun g => by simp [← Op.graph_inj]

theorem isField_numbers : IsField (numbers L) where
  exists_pair_ne := ⟨0, 1, fun h => by simpa [rk_bot] using congrArg (rk ·.1.range) h⟩
  mul_comm a b := Subtype.ext (Op.tensor (Op.apart_iff.2 (On.indep (mem_numbers.1 a.2) (on_univ _) (by simp)))).1
  mul_inv_cancel {a} n := by
    have t : a.1.range = ⊤ := eq_top_of_on ((On ∅).map (mem_numbers.1 a.2)) fun e =>
      n (Subtype.ext (Op.ext fun x => congrFun (e.le ((Op.mem_range (v := fun _ => a.1 x)).2 ⟨x, rfl⟩)) ()))
    have u : IsUnit a.1 := Op.isUnit_iff_bijective.2 ⟨Op.ker_eq_bot.1 (rk_eq_zero.1 (by simp [← Op.rk_range, t])), Op.range_eq_top.1 t⟩
    obtain ⟨b, e⟩ := u.exists_right_inv
    exact ⟨⟨b, fun g => u.mul_left_cancel (by rw [e, ← a.2 g, ← smul_mul', e, smul_one])⟩, Subtype.ext e⟩

def mapNumbers (σ : SitedFieldEmbedding K L) : numbers K →+* numbers L := (Op.mapHom σ.toHom).restrict _ _ (by simp [mem_numbers])

@[simp] theorem graph_mapNumbers (σ : SitedFieldEmbedding K L) (a) : (mapNumbers σ a).1.graph = σ a.1.graph := Op.graph_map ..

def entries (Φ : L.Sub (B ⊕ Unit)) (X : L.Sub ι) : L.Sub (ι × B) := pack (packAlong _ Φ) ((unpack (packAlong ι Φ) X).left B)

variable {Φ : L.Sub (B ⊕ Unit)}

@[simp] theorem map_entries (σ : SitedFieldEmbedding L K) : σ (entries Φ X) = entries (σ Φ) (σ X) := by simp [entries]

omit [Tensor L] in
theorem entries_mem {P : Class L} (h : P Φ) (x : P X) : P (entries Φ X) := P.pack (P.packAlong h) (P.left (P.unpack (P.packAlong h) x))

section
variable (h : IsPacking Φ)
include h

omit [Tensor L] in
theorem unpack_entries (X : L.Sub ι) : unpack (packAlong _ Φ) (entries Φ X) = (unpack (packAlong ι Φ) X).left B :=
  ((h.along _).unpack_pack _).trans (inf_eq_left.2 fun _ m => mem_pow.2 fun p => mem_pow.1 ((h.along ι).unpack_le X (mem_left.1 m p.2)) p.1)

theorem mem_of_entries {P : Class L} (m : P Φ) (x : P (entries Φ X)) : P X := by
  have := h.nonempty
  rw [← (h.along ι).pack_unpack X]; refine P.pack (P.packAlong m) ?_
  convert P.comap (f := .pull Prod.fst) (P.unpack (P.packAlong m) x)
  ext; simp [unpack_entries h]

theorem entries_of_indep (i : Indep X Φ) : entries Φ X = X.left B := by
  have := h.nonempty
  have e := (h.along ι).unpack_pack (X.left B); rw [h.pack_left i] at e
  rw [entries, e]; refine .trans ?_ (((h.along _).pack_inf_base _).trans (h.pack_left ((Apart Φ).left i)))
  congr 1; ext; simp [forall_and]; tauto

omit [Tensor L] in
theorem entries_inf : entries Φ (X ⊓ Y) = entries Φ X ⊓ entries Φ Y := by simp only [entries, (h.along _).unpack_inf, left_inf, (h.along _).pack_inf]

theorem rk_entries : rk (entries Φ X) = Nat.card B * rk X := by rw [← (h.along _).rk_unpack, unpack_entries h, rk_left, (h.along _).rk_unpack]

theorem dist_entries : dist (entries Φ X) (entries Φ Y) = Nat.card B * dist X Y := by simp only [dist_eq_excess_add_excess, excess_eq_rank_sub_rank_inf₂, ← entries_inf h, rk_entries h]; ring

omit [Tensor L] in
theorem entries_comap (f : Mat κ ι) : entries Φ (X.comap f) = (entries Φ X).comap (f.left B) := by
  have e := congrArg (unpack (packAlong κ Φ)) (h.pack_comap f (unpack (packAlong ι Φ) X))
  rw [(h.along _).pack_unpack, (h.along _).unpack_pack] at e
  rw [entries, entries, ← h.pack_comap, ← e]; refine .trans ?_ ((h.along _).pack_inf_base _)
  congr 1; ext; simp [forall_and]; tauto

theorem entries_map (f : Mat ι κ) : entries Φ (X.map f) = (entries Φ X).map (f.left B) := by
  refine (eq_of_le_of_rk_le (map_le_iff.2 ?_) ?_).symm
  · rw [← entries_comap h, ← inf_eq_left, ← entries_inf h, inf_eq_left.2 (map_le_iff.1 le_rfl)]
  have e := rk_entries h (X := X ⊓ ker f)
  rw [entries_inf h, entries_comap h, entries_of_indep h (X := ⊥) (by simp), left_bot] at e
  rw [rk_entries h]; linear_combination e - rk_entries h (X := X) - rk_exact (f.left B) (entries Φ X) + Nat.card B * rk_exact f X

def entriesIn (P : Class L) : Class L :=
  ⟨fun X => P (entries Φ X), by simp [entries_of_indep h], fun x y => by rw [entries_inf h]; exact P.inf x y,
    fun x => by rw [entries_map h]; exact P.map x, fun x => by rw [entries_comap h]; exact P.comap x⟩

theorem closed_entriesIn {P : Class L} (c : P.Closed) : (entriesIn h P).Closed := fun _ _ => (c _).preimage (f := entries Φ) (by unfold entries; fun_prop)

end

theorem le_dist_left {P : Class L} {c : ℝ} (h : ∀ Z, P Z → c ≤ dist X Z) {Y : L.Sub (ι × B)} (y : P Y) : Nat.card B * c ≤ dist (X.left B) Y := by
  classical
  have := Fintype.ofFinite B
  have d {ι : Type} [Finite ι] (X Y : L.Sub ι) : dist X Y = rk X + rk Y - 2 * rk (X ⊓ Y) := by rw [dist_eq_rk]; linarith [rk_sup_add_inf X Y]
  suffices ∀ A : Finset B, (∀ x ∈ Y, ∀ i, ∀ b ∉ A, x (i, b) = 0) → 2 * rk (X.left B ⊓ Y) - rk Y ≤ A.card * (rk X - c) by
    have := this .univ (by simp); rw [d, rk_left, Nat.card_eq_fintype_card, ← Finset.card_univ]; linarith
  intro A z
  induction A using Finset.induction generalizing Y with
  | empty => simp [show Y = ⊥ from bot_unique fun x m => funext fun p => z x m p.1 p.2 (by simp), rk_bot]
  | insert b A n ih =>
    let f : Mat (ι × B) ι := .pull (·, b)
    replace ih := ih (Y := Y ⊓ ker f) (by in_class) fun x m i a k => by
      obtain rfl | e := eq_or_ne a b; exacts [by simpa [f] using congrFun (show f.app x = 0 from m.2) i, z x m.1 i a (by simp [e, k])]
    have l : (X.left B ⊓ Y).map f ≤ X ⊓ Y.map f := le_inf (map_le_iff.2 fun x m => by simpa [f] using mem_left.1 m.1 b) (map_mono _ inf_le_right)
    have e := rk_exact f (X.left B ⊓ Y); rw [inf_assoc] at e
    rw [Finset.card_insert_of_notMem n]; push_cast; linarith [rk_mono l, rk_exact f Y, h _ (P.map (f := f) y), d X (Y.map f)]

theorem mem_of_galois [Complete L] {k : SubField L} (g : k.IsGalois) (r : k.Rich) {P : Class L} {R : Set Site} (n : R.Countable) (c : P.Closed)
    (l : k.toClass ≤ P) (o : On Rᶜ ≤ P) (X : L.Sub ι) : P X := by
  obtain ⟨G, _, _, _, _, _, ρ, -, rfl⟩ := g
  obtain ⟨F, H, _, _, _, _, _, _, -, ρ', x, le, -, -, f, e, -⟩ := ρ.exists_small X
  borelize H
  replace r : ρ'.fixed.Rich := e ▸ r.preimage (by simpa)
  obtain ⟨u, nu⟩ := ρ'.exists_normal f r
  let Q := P.preimage F.incl.toHom
  have q : Q.Closed := c.preimage F.incl.toEmb
  let N : SubField F.lin := ⟨⨅ g, Q.preimage (perm g).toHom, Class.closed_iInf fun _ => q.preimage _, by simp +contextual [← perm_mul]⟩
  obtain ⟨X, rfl⟩ := F.exists_incl x
  suffices N X by simpa [Q] using Class.iInf_apply.1 this 1
  refine (nu.generates f r).ge.trans (sup_le (c := N) (fun _ _ Y y => Class.iInf_apply.2 fun g => l (e.le (ρ'.fixed.perm_mem g y)))
    (Label.field_le.2 fun V => Class.iInf_apply.2 fun k => ?_)) trivial
  replace nu := nu.copy k
  refine (?_ : (u.image (perm k)).In Q) V
  generalize u.image (perm k) = u at nu
  obtain ⟨S, s, ou⟩ := u.exists_on
  obtain ⟨g, d⟩ := Site.exists_disjoint s (s.union n)
  rw [Set.disjoint_union_left] at d
  have sol := (Label.solves_iff d.1).2 ⟨ou, rfl⟩
  rw [← (Label.isMul_iff.1 sol.2).2]
  exact .mul (fun V => l (e.le (nu.cocycle_fixed sol d.1 V))) (fun V => o (F.incl.on (On.compl (ou.copy g V) d.2))) q

end GaussianFoundations.Nullstellensatz.Ordinary
