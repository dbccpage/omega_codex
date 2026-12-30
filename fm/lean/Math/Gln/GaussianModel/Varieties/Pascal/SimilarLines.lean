import Gln.GaussianModel.Foundations.Sites.Independence
import Gln.GaussianModel.Foundations.Sheaves.Defs
import Gln.GaussianModel.Foundations.Galois.Defs
import Gln.GaussianModel.Foundations.Classes.GraphMaps

noncomputable section

namespace GaussianVarieties.Pascal
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Set Function
open GaussianFoundations.Sheaf (box mem_box)

variable {Ω Ω' : Lin} {ι α μ ν : Type} [Finite ι] [Finite α]

section
variable (A B : α → Ω.Sub Unit)

theorem box_eq : box A = (Lin.Sub.pi A).reindex (Equiv.prodPUnit α) := by ext; simp

@[simp] theorem map_box (φ : Lax Ω Ω') : φ (box A) = box fun a => φ (A a) := by simp [box_eq]

theorem box_mem {P : Class Ω} {A : α → Ω.Sub Unit} (h : ∀ a, P (A a)) : P (box A) := P.inter fun a => P.comap (h a)

theorem excess_box_le [Ranked Ω] {A B : α → Ω.Sub Unit} {ε} (h : ∀ a, exc (A a) (B a) ≤ ε) : exc (box A) (box B) ≤ Nat.card α * ε := by
  have := Fintype.ofFinite α
  simpa [box_eq] using Finset.sum_le_sum (s := .univ) fun a _ => h a

theorem dist_box_le [Ranked Ω] {A B : α → Ω.Sub Unit} {ε} (h : ∀ a, dist (A a) (B a) ≤ ε) : dist (box A) (box B) ≤ Nat.card α * ε := by
  have := Fintype.ofFinite α
  simpa [box_eq] using Finset.sum_le_sum (s := .univ) fun a _ => h a

end

variable [Tensor Ω] [Tensor Ω'] {X : Ω.Sub ι} {S T : Set Site} {e e' : Site ↪ Site} {g : Equiv.Perm Site}

def agreeing (e : Site ↪ Site) : Filter (Equiv.Perm Site) := ⨅ S : {S : Set Site // S.Countable}, 𝓟 {g | ∀ s ∈ S.1, g s = e s}

instance : (agreeing e).NeBot :=
  have : Nonempty {S : Set Site // S.Countable} := ⟨∅, by simp⟩
  iInf_neBot_of_directed' (fun S T => ⟨⟨_, S.2.union T.2⟩, by simp +contextual⟩) fun S => principal_neBot_iff.2 (Site.exists_extend S.2 e.injective.injOn)

theorem agrees (e) (c : S.Countable) : ∀ᶠ g : Equiv.Perm Site in agreeing e, ∀ s ∈ S, g s = e s := mem_iInf_of_mem ⟨S, c⟩ (mem_principal_self _)

theorem exists_along (e) : ∃ φ : Emb Ω Ω, ∀ {ι : Type} [Finite ι] (X : Ω.Sub ι), ∀ᶠ g in agreeing e, φ X = perm g X := by
  have (ι : Type) [Finite ι] (X : Ω.Sub ι) : ∃ Y, ∀ᶠ g in agreeing e, Y = perm g X :=
    let ⟨_, c, o⟩ := exists_on X; let ⟨g, h⟩ := (agrees e c).exists
    ⟨perm g X, (agrees e c).mono fun _ k => On.congr o (by simp_all)⟩
  choose f h using this
  refine ⟨⟨.mk' (f _) (fun X Y => ?_) (fun m X => ?_) fun m X => ?_, fun X => ?_⟩, h _⟩
  · obtain ⟨g, a, b, c⟩ := ((h _ X).and ((h _ Y).and (h _ (X ⊓ Y)))).exists; simp [a, b, c]
  · obtain ⟨g, a, b⟩ := ((h _ X).and (h _ (X.map m))).exists; simp [a, b]
  · obtain ⟨g, a, b⟩ := ((h _ X).and (h _ (X.comap m))).exists; simp [a, b]
  · obtain ⟨g, a⟩ := (h _ X).exists; exact (congrArg rk a).trans (by simp)

@[irreducible] def along (e : Site ↪ Site) : Emb Ω Ω := (exists_along e).choose

theorem eventually_along (e) (X : Ω.Sub ι) : ∀ᶠ g in agreeing e, along e X = perm g X := by unfold along; exact (exists_along e).choose_spec X

theorem along_eq (o : On S X) (h : ∀ s ∈ S, g s = e s) : along e X = perm g X := by
  obtain ⟨T, l, c, o⟩ := On.exists_countable o
  obtain ⟨k, a, b⟩ := ((eventually_along e X).and (agrees e c)).exists
  exact a.trans (On.congr o fun s m => (b s m).trans (h s (l m)).symm)

theorem perm_along (o : On S X) (h : ∀ s ∈ S, g (e s) = e' s) : perm g (along e X) = along e' X := by
  obtain ⟨T, l, c, o⟩ := On.exists_countable o
  obtain ⟨k, b⟩ := (agrees e c).exists
  rw [along_eq o b, ← perm_mul, along_eq (g := g * k) o fun s m => (congrArg g (b s m)).trans (h s (l m))]

theorem on_image (o : On S X) : On (e '' S) (along e X) := by
  obtain ⟨T, l, c, o⟩ := On.exists_countable o
  obtain ⟨k, b⟩ := (agrees e c).exists
  exact along_eq o b ▸ On.mono (On.image o k) ((image_congr b).le.trans (image_mono l))

theorem on_along : On (range e) (along e X) := by simpa using on_image (e := e) (on_univ X)

theorem along_along : along e' (along e X) = along (e.trans e') X := by
  obtain ⟨T, c, o⟩ := exists_on X
  obtain ⟨k, b⟩ := (agrees e' (c.image e)).exists
  rw [along_eq (on_image o) b, perm_along o (e' := e.trans e') (by simpa using b)]

theorem along_perm : along g.toEmbedding X = perm g X := along_eq (on_univ X) fun _ _ => rfl

theorem exists_eq_along (o : On (range e) X) : ∃ Y, along e Y = X := by
  obtain ⟨T, l, c, o⟩ := On.exists_countable o
  obtain ⟨g, h⟩ := (agrees e (c.preimage e.injective)).exists
  refine ⟨perm g⁻¹ X, (along_eq ((on_image_perm (g := g)).1 ?_) h).trans (by simp)⟩
  rwa [image_congr h, image_preimage_eq_of_subset l, perm_perm_inv]

@[simp] theorem along_mem {N : SubField Ω} : N (along e X) ↔ N X := by obtain ⟨g, h⟩ := (eventually_along e X).exists; simp [h]

theorem map_along {f : Ω.Sub ι → Ω'.Sub α} (h : ∀ g, f (perm g X) = perm g (f X)) : f (along e X) = along e (f X) := by
  obtain ⟨g, a, b⟩ := ((eventually_along e X).and (eventually_along e (f X))).exists; rw [a, b, h]

@[irreducible] def site : ℝ ≃ Site := (Cardinal.eq.1 (by simp [Site, Cardinal.mk_real])).some

scoped instance instZeroSite : Zero Site := ⟨site 0⟩

@[irreducible] def cell : Option Site × Site ≃ Site := (Cardinal.eq.1 (by simp [Cardinal.mul_eq_self])).some

def part (k : Option Site) : Site ↪ Site := ⟨fun s => cell (k, s), fun _ _ => by simp⟩

@[simp] theorem part_inj {k k' s s'} : part k s = part k' s' ↔ k = k' ∧ s = s' := cell.injective.eq_iff.trans Prod.ext_iff

theorem disjoint_part {k k'} (h : k ≠ k') : Disjoint (range (part k)) (range (part k')) := by simp [disjoint_range_iff, h]

abbrev base : Emb Ω Ω := along (part none)
abbrev leg (k : Site) : Emb Ω Ω := along (part k)

def meet (l : α → Site) (A : α → Ω.Sub Unit) (K : Ω.Sub α) : ℝ := rk ((box fun a => leg (l a) (A a)) ⊓ base K)

section
variable {l : α → Site} {A B : α → Ω.Sub Unit} {K : Ω.Sub α} {ε : ℝ}

theorem meet_eq_along (e : Option Site → Site ↪ Site) (S : Option Site → Set Site) (d : Pairwise fun i j => Disjoint (e i '' S i) (e j '' S j))
    (o : ∀ a, On (S (l a)) (A a)) (k : On (S none) K) : meet l A K = rk ((box fun a => along (e (l a)) (A a)) ⊓ along (e none) K) := by
  obtain ⟨T, c, p, q⟩ := Site.exists_large ((eventually_all.2 fun a => eventually_on (A a)).and (eventually_on K))
  have := c.to_subtype
  obtain ⟨g, h⟩ := Site.exists_perm (α := {x : Option α × T // x.2.1 ∈ S (x.1.map l)}) (u := fun x => part (x.1.1.map l) x.1.2)
    (v := fun x => e (x.1.1.map l) x.1.2) fun x y => by
      by_cases n : x.1.1.map l = y.1.1.map l
      · simp [n]
      · simpa [n] using (d n).ne_of_mem (mem_image_of_mem _ x.2) (mem_image_of_mem _ y.2)
  rw [meet, ← (perm g : Emb Ω Ω).rk_eq, Hom.map_inf, map_box, perm_along (e' := e none) (On.inter q k) fun s m => h ⟨(none, ⟨s, m.1⟩), m.2⟩]
  simp only [fun a => perm_along (g := g) (e := part (l a)) (e' := e (l a)) (On.inter (p a) (o a)) fun s m => h ⟨(some a, ⟨s, m.1⟩), m.2⟩]

@[simp] theorem along_refl : along (.refl _) X = X := (along_perm (g := 1)).trans (perm_one _)

theorem meet_eq (S : Option Site → Set Site) (d : Pairwise fun i j => Disjoint (S i) (S j)) (o : ∀ a, On (S (l a)) (A a)) (k : On (S none) K) :
    meet l A K = rk (box A ⊓ K) := by simpa using meet_eq_along (fun _ => .refl _) S (by simpa using d) o k

theorem meet_along (e : Site → Site ↪ Site) : meet l (fun a => along (e (l a)) (A a)) K = meet l A K := by
  rw [meet_eq_along (A := A) (fun k => k.elim (part none) fun k => (e k).trans (part k)) (fun _ => univ) ?_ (by simp) (by simp)]
  · simp [meet, along_along]
  rintro (_ | i) (_ | j) n <;> simp_all [disjoint_range_iff]

theorem meet_perm (g) : meet l A (perm g K) = meet l A K := by
  rw [meet_eq_along (K := K) (fun k => k.elim (g.toEmbedding.trans (part none)) fun k => part k) (fun _ => univ) ?_ (by simp) (by simp)]
  · simp [meet, ← along_perm, along_along]
  rintro (_ | i) (_ | j) n <;> simp_all [disjoint_range_iff]

theorem meet_leg (l' : α → Site) : meet l (fun a => leg (l' a) (A a)) K = meet (fun a => part (l a) (l' a)) A K := by
  let e (k : Option Site) : Site ↪ Site := k.elim (part none) fun k => (part (cell.symm k).2).trans (part (cell.symm k).1)
  have h k s : cell.symm (part k s) = (k, s) := cell.symm_apply_apply _
  rw [meet_eq_along (A := A) e (fun k => {_s | ∀ j ∈ k, (cell.symm j).1 ≠ none}) ?_ (by simp [h]) (by simp)]
  · simp [meet, along_along, e, h]
  rintro (_ | i) (_ | j) n <;> refine disjoint_image_image fun s a t b => ?_ <;> simp_all [e, eq_comm (a := none)]
  exact fun a b => (n (cell.symm.injective (Prod.ext a b))).elim

theorem meet_one {k} (h : ∀ a, Indep (A a) K) : meet (fun _ => k) A K = rk (box A ⊓ K) := by
  obtain ⟨S, a, b⟩ := Indep.exists_common fun a (_ : Unit) => h a
  refine meet_eq (·.elim Sᶜ fun j => if j = k then S else ∅) ?_ (by simpa) (b ())
  rintro (_ | i) (_ | j) n <;> simp only [Option.elim] <;> (try split_ifs) <;> simp_all [disjoint_compl_left, disjoint_compl_right]

theorem meet_point (x : Point Ω Ω') : meet l (x <| A ·) (x K) = rk (x (box fun a => leg (l a) (A a)) ⊓ x (base K)) := by
  simp only [meet, map_box, map_along (f := (x ·)) (x.map_perm · _)]

theorem meet_le_point (x : Point Ω Ω') : meet l A K ≤ meet l (x <| A ·) (x K) := by
  rw [meet_point, meet, ← x.rk_eq]; exact rk_mono (x.inf_le ..)

theorem meet_emb (φ : SitedFieldEmbedding Ω Ω') : meet l (φ <| A ·) (φ K) = meet l A K := (meet_point φ.toPoint).trans ((congrArg rk (φ.map_inf ..)).symm.trans (φ.rk_eq _))

theorem meet_le_add (h : ∀ a, exc (A a) (B a) ≤ ε) : meet l A K ≤ meet l B K + Nat.card α * ε := by
  grw [meet, rk_le_rk_add_excess _ ((box fun a => leg (l a) (B a)) ⊓ base K), excess_inf_right_le, excess_box_le (by simpa using h)]; rfl

end

def Below (ε : ℝ) (A B : μ → Ω.Sub Unit) : Prop :=
  ∀ ⦃α : Type⦄ [Finite α] (m : α → μ) (k K), meet (fun _ => k) (A <| m ·) K ≤ meet (fun _ => k) (B <| m ·) K + Nat.card α * ε

def Alike (ε : ℝ) (A B : μ → Ω.Sub Unit) : Prop := Below ε A B ∧ Below ε B A

variable {A B C : μ → Ω.Sub Unit} {ε δ : ℝ}

theorem Below.of_off (c : S.Countable) (h : ∀ ⦃α : Type⦄ [Finite α] (m : α → μ) (T K), S ⊆ T → (∀ a, On T (A (m a))) → (∀ a, On T (B (m a))) → On Tᶜ K →
    rk (box (A <| m ·) ⊓ K) ≤ rk (box (B <| m ·) ⊓ K) + Nat.card α * ε) : Below ε A B := fun α _ m k K => by
  obtain ⟨T, c, l, a, b⟩ := Site.exists_large ((Site.eventually_subset c).and
    ((eventually_all.2 fun a => eventually_on (A (m a))).and (eventually_all.2 fun a => eventually_on (B (m a)))))
  obtain ⟨g, o⟩ := exists_on_compl c K
  rw [← meet_perm g, ← meet_perm (K := K) g, meet_one fun i => On.indep_compl (a i) o, meet_one fun i => On.indep_compl (b i) o]; exact h m T _ l a b o

theorem Below.apply (h : Below ε A B) (m : α → μ) (f : Mat ι α) {K} (a : ∀ i, Indep (A (m i)) K) (b : ∀ i, Indep (B (m i)) K) :
    rk (K ⊓ (box (A <| m ·)).comap f) ≤ rk (K ⊓ (box (B <| m ·)).comap f) + Nat.card α * ε := by
  have e (Y : Ω.Sub α) : rk (K ⊓ Y.comap f) = rk (K ⊓ ker f) + rk (Y ⊓ K.map f) := by
    rw [← rk_exact f, map_inf_comap, inf_assoc, inf_eq_right.2 (comap_mono f bot_le), inf_comm Y]
  have := h m (Classical.arbitrary _) (K.map f)
  rw [meet_one fun i => ((Apart _).map (a i).symm).symm, meet_one fun i => ((Apart _).map (b i).symm).symm] at this
  linarith [e (box (A <| m ·)), e (box (B <| m ·))]

theorem Below.along (h : Below ε A B) (e e') : Below ε (along e <| A ·) (along e' <| B ·) := fun _ _ m k K => by
  simpa only [meet_along fun _ => e, meet_along fun _ => e'] using h m k K

theorem meet_le_of_below {l : α → Site} {A B : α → Ω.Sub Unit} (h : ∀ k, Below ε (fun a : {a // l a = k} => A a) (B ·)) (K) :
    meet l A K ≤ meet l B K + Nat.card α * ε := by
  classical
  have := Fintype.ofFinite α
  suffices ∀ s : Finset Site, meet l A K ≤ meet l (fun a => if l a ∈ s then B a else A a) K + (∑ k ∈ s, Nat.card {a // l a = k} : ℕ) * ε by
    simpa [-Nat.cast_sum, Fintype.card_subtype, ← Finset.card_eq_sum_card_image] using this (Finset.univ.image l)
  intro s
  induction s using Finset.induction with
  | empty => simp
  | insert k s n ih =>
    let K' := (box fun a => if l a = k then ⊤ else leg (l a) (if l a ∈ s then B a else A a)) ⊓ base K
    have i (X : Ω.Sub Unit) : Indep (leg k X) K' := On.indep_compl on_along <| Class.inf _ (box_mem fun a => by
      by_cases e : l a = k <;> simp only [e, ↓reduceIte]
      exacts [Class.top _, On.compl on_along (disjoint_part (by simpa using Ne.symm e))]) (On.compl on_along (disjoint_part (by simp)))
    have e (C : α → Ω.Sub Unit) : rk (K' ⊓ (box fun a : {a // l a = k} => leg k (C a)).comap (.pull Subtype.val)) =
        meet l (fun a => if l a = k then C a else if l a ∈ s then B a else A a) K := by
      rw [inf_right_comm, meet]; congr 2; ext x
      simp only [mem_inf, mem_box, Lin.Sub.mem_comap, Mat.pull_app, Subtype.forall, ← forall_and]
      exact forall_congr' fun a => by by_cases e : l a = k <;> simp [e]
    have := ((h k).along (part k) (part k)).apply (·) (.pull Subtype.val) (fun _ => i _) fun _ => i _
    rw [e A, e B, show (fun a => if l a = k then A a else if l a ∈ s then B a else A a) = fun a => if l a ∈ s then B a else A a by grind] at this
    simp only [Finset.sum_insert n, Finset.mem_insert, ite_or, Nat.cast_add]; linarith

namespace Alike

theorem symm (h : Alike ε A B) : Alike ε B A := And.symm h

theorem mono (h : Alike ε A B) (l : ε ≤ δ) : Alike δ A B := by constructor <;> intro α _ m k K <;> grw [← l]; exacts [h.1 m k K, h.2 m k K]

theorem trans (h : Alike ε A B) (h' : Alike δ B C) : Alike (ε + δ) A C :=
  ⟨fun _ _ m k K => by linarith [h.1 m k K, h'.1 m k K], fun _ _ m k K => by linarith [h.2 m k K, h'.2 m k K]⟩

theorem comp (h : Alike ε A B) (f : ν → μ) : Alike ε (A <| f ·) (B <| f ·) := ⟨fun _ _ m => h.1 (f <| m ·), fun _ _ m => h.2 (f <| m ·)⟩

theorem of_dist (h : ∀ m, dist (A m) (B m) ≤ ε) : Alike ε A B :=
  ⟨fun _ _ _ _ _ => meet_le_add fun _ => (excess_le_dist₂ ..).trans (h _), fun _ _ _ _ _ => meet_le_add fun _ => (excess_le_dist₂ ..).trans ((dist_comm ..).trans_le (h _))⟩

@[simp] theorem along_left : Alike ε (along e <| A ·) B ↔ Alike ε A B := by simp only [Alike, Below, meet_along fun _ => e]
@[simp] theorem along_right : Alike ε A (along e <| B ·) ↔ Alike ε A B := by simp only [Alike, Below, meet_along fun _ => e]

theorem legs {l : α → Site} {A B : α → Ω.Sub Unit} (h : ∀ k, Alike ε (fun a : {a // l a = k} => A a) (B ·)) (K) :
    dist (meet l A K) (meet l B K) ≤ Nat.card α * ε :=
  abs_le.2 ⟨by linarith [meet_le_of_below (h · |>.2) K], by linarith [meet_le_of_below (h · |>.1) K]⟩

theorem dist_meet {A B : α → Ω.Sub Unit} (h : Alike ε A B) (l K) : dist (meet l A K) (meet l B K) ≤ Nat.card α * ε := legs (fun _ => h.comp _) K

end Alike

theorem Alike.of_map (u : Ω.Map Unit Unit) (k : rk u.ker ≤ δ) (h : ∀ m, dist (A m) (u.preimage (B m)) ≤ ε) : Alike (ε + δ) A B := by
  obtain ⟨S, c, o⟩ := exists_on u.graph
  have key {α : Type} [Finite α] (m : α → μ) {T K} (l : S ⊆ T) (off : On Tᶜ K) :
      |rk (box (A <| m ·) ⊓ K) - rk (box (B <| m ·) ⊓ K)| ≤ Nat.card α * (ε + δ) := by
    let U : Ω.Map α α := .comp (.ofMat (.pull (·, ()))) ((u.right α).comp (.ofMat (.pull Prod.fst)))
    have e (B : α → Ω.Sub Unit) : U.preimage (box B) = box (u.preimage <| B ·) := by ext; simp [U]
    have size Y : rk (U.preimage Y) - rk Y ∈ Icc 0 (Nat.card α * δ) := by
      have : rk U.ker ≤ Nat.card α * δ := by
        rw [show U.ker = u.ker.pow α by ext; simp [U, funext_iff, Unique.forall_iff], rk_pow]; gcongr
      rw [U.rk_preimage]; constructor
      · linarith [rk_le_card (U.range ⊔ Y), exc.eq_1 U.range Y]
      · linarith [excess_eq_rank_sub_rank_inf₂ U.range Y, rk_mono (inf_le_right : U.range ⊓ Y ≤ Y), U.rk_ker_add_range]
    have le : K ≤ U.preimage K := fun x m => by
      have := map_tens (On.indep_compl (On.mono o l) off) .fst
      obtain ⟨y, a, b⟩ := Lin.Sub.mem_map.1 (this.le (x := fun p => x p.2) (by simpa))
      simp [Lin.Map.mem_graph, funext_iff] at a b; simp_all [U]
    have := (abs_rk_sub_le ..).trans ((dist_inf_inf ..).trans (add_le_add (dist_box_le (h <| m ·)) (dist_self K).le))
    have a := size (box (B <| m ·) ⊓ K); rw [U.preimage_inf] at a; rw [← e] at this
    generalize U.preimage (box (B <| m ·)) = Y at *
    have b := excess_inf_inf Y (U.preimage K) Y K; rw [excess_of_ge₂ le, excess_of_ge₂ (inf_le_inf_left _ le), excess_self₃] at b
    rw [abs_le] at this ⊢
    constructor <;> linarith [this.1, this.2, a.1, a.2, (size K).2, rk_mono (inf_le_inf_left Y le)]
  exact ⟨.of_off c fun _ _ m _ _ l _ _ o => by linarith [(abs_le.1 (key m l o)).2], .of_off c fun _ _ m _ _ l _ _ o => by linarith [(abs_le.1 (key m l o)).1]⟩

def linkError (δ : ℝ) (D Q Q' X Y : Ω.Sub Unit) : ℝ := |rk Q - δ| + |rk Q' - δ| + rk (Q ⊓ D) + rk (Q' ⊓ D) + dist (X ⊓ Q' ⊔ D) (Y ⊓ Q ⊔ D)

theorem Below.of_link {D Q Q' : Ω.Sub Unit} (a : ∀ m, Indep (A m) Q') (b : ∀ m, Indep (B m) Q) (pos : 0 < δ)
    (h : ∀ m, linkError δ D Q Q' (A m) (B m) ≤ ε * δ) : Below ε A B := by
  obtain ⟨S, c, o⟩ := exists_on_family ![D, Q, Q']
  refine .of_off c fun α _ m T K l x y k => ?_
  obtain ⟨d, i, i'⟩ : Indep K D ∧ Indep K Q ∧ Indep K Q' := have i j := (On.indep_compl (On.mono (o j) l) k).symm; ⟨i 0, i 1, i 2⟩
  have super (X Y : Ω.Sub α) : rk (K ⊓ X) + rk (K ⊓ Y) ≤ rk (K ⊓ (X ⊔ Y)) + rk (K ⊓ (X ⊓ Y)) := by
    rw [← rk_sup_add_inf]; gcongr ?_ + ?_ <;> apply rk_mono <;> order
  have lip (X Y : Ω.Sub α) : rk (K ⊓ X) ≤ rk (K ⊓ Y) + exc X Y := by grw [rk_le_rk_add_excess _ (K ⊓ Y), excess_inf_inf]; simp
  have times {A : α → Ω.Sub Unit} {Q} (a : ∀ j, Indep (A j) Q) (i : Indep K Q) : rk (K ⊓ box (A · ⊓ Q)) = rk (box A ⊓ K) * rk Q := by
    rw [← rk_inf_pow (Indep.inf_left (box_mem (P := Apart Q) a) i)]; congr 1; ext; simp [forall_and]; tauto
  have le (A : α → Ω.Sub Unit) (Q) : box (A · ⊓ Q) ≤ Q.pow α := fun _ => by simp +contextual
  have small (Q : Ω.Sub Unit) : rk (Q.pow α ⊓ D.pow α) ≤ Nat.card α * rk (Q ⊓ D) := by
    rw [show Q.pow α ⊓ D.pow α = (Q ⊓ D).pow α by ext; simp [forall_and], rk_pow]
  have e := times (a <| m ·) i'; have e' := times (b <| m ·) i; have u := le (A <| m ·) Q'; have v := le (B <| m ·) Q
  have near := excess_box_le (ε := ε * δ - (|rk Q - δ| + |rk Q' - δ| + rk (Q ⊓ D) + rk (Q' ⊓ D))) fun j =>
    ((excess_mono₃ le_sup_left le_rfl).trans (excess_le_dist₂ ..)).trans (le_sub_iff_add_le'.2 (h (m j)))
  rw [show (box fun j => B (m j) ⊓ Q ⊔ D) = (box fun j => B (m j) ⊓ Q) ⊔ box fun _ => D by simp only [box_eq, pi_sup, reindex_sup]] at near
  generalize (box fun j => A (m j) ⊓ Q') = U, (box fun j => B (m j) ⊓ Q) = V at *
  have h₁ : rk (K ⊓ (U ⊓ D.pow α)) ≤ _ := (rk_mono (by order)).trans (small Q')
  have h₂ : exc (U ⊔ D.pow α) (V ⊔ D.pow α) ≤ _ := (excess_sup_le₂ ..).trans (add_le_add near (excess_eq_zero₂.2 le_sup_right).le)
  have h₃ : exc ((V ⊔ D.pow α) ⊓ Q.pow α) V ≤ Nat.card α * rk (Q ⊓ D) := by
    grw [sup_inf_assoc_of_le _ v, excess_sup_le₂, excess_self₃, excess_le_rk₂, inf_comm, small Q, zero_add]
  have h₄ : rk (K ⊓ (V ⊔ D.pow α ⊔ Q.pow α)) ≤ rk (K ⊓ D.pow α) + rk (K ⊓ Q.pow α) := by
    grw [← rk_sup_le, ← inf_pow_sup d i, pow_sup]; apply rk_mono; order
  have h₅ (Y : Ω.Sub α) (t : ℝ) := abs_le.1 (show |rk Y * t| ≤ Nat.card α * |t| by grw [abs_mul, abs_of_nonneg (rk_nonneg _), rk_le_card])
  exact le_of_mul_le_mul_right (by
    linarith [super U (D.pow α), super (V ⊔ D.pow α) (Q.pow α), lip (U ⊔ D.pow α) (V ⊔ D.pow α), lip ((V ⊔ D.pow α) ⊓ Q.pow α) V,
      (h₅ (box (A <| m ·) ⊓ K) (rk Q' - δ)).1, (h₅ (box (B <| m ·) ⊓ K) (rk Q - δ)).2]) pos

theorem Alike.of_link {D Q Q' : Ω.Sub Unit} {k} (pos : 0 < δ) (h : ∀ m, linkError δ D (base Q) (leg k Q') (base (A m)) (leg k (B m)) ≤ ε * δ) : Alike ε A B :=
  have i {X Y : Ω.Sub Unit} : Indep (base X) (leg k Y) := On.indep on_along on_along (disjoint_part (by simp))
  along_left.1 <| along_right.1 ⟨.of_link (fun _ => i) (fun _ => i.symm) pos h,
    .of_link (D := D) (Q := leg k Q') (Q' := base Q) (fun _ => i.symm) (fun _ => i) pos fun m => (h m).trans_eq' (by rw [linkError, dist_comm, linkError]; ring)⟩

end GaussianVarieties.Pascal
