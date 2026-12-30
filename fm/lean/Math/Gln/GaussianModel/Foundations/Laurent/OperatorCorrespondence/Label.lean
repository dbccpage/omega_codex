import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Homomorphisms
import Gln.GaussianModel.Foundations.Laurent.OperatorsAndLabels.JointLabels
import Gln.GaussianModel.Foundations.Galois.Label.JointLabel

noncomputable section
namespace GaussianFoundations.Laurent.Label
open Lin.Sub Function Op Set
open Galois (SubField SitedFieldEmbedding)
variable {L L' : Lin} [Tensor L] [Complete L] [Products L] [Tensor L'] [Complete L'] [Products L'] {T U : Type*} [MeasurableSpace T] [MeasurableSpace U]

def events (u : Label (Op L) T) : Galois.Label L T where
  event B := (u B).range
  law := u.law
  prob := inferInstance
  union {A B} a b := by
    have l {C} (c : MeasurableSet C) (s : C ⊆ A ∪ B) : (u C).range ≤ (u (A ∪ B)).range := by
      rw [← inter_eq_right.2 s, ← u.mul (a.union b) c]; exact range_mul_le
    refine le_antisymm ?_ (sup_le (l a subset_union_left) (l b subset_union_right))
    rw [u.union a b, add_sub_right_comm, ← mul_one_sub]; exact range_add_le.trans (sup_le_sup_right range_mul_le _)
  rk_eq := u.rank
  junk h := by simp [u.junk h]

variable {u u' : Label (Op L) T} {v : Label (Op L) U} {B : Set T}

theorem events_apply : u.events B = (u B).range := rfl
@[simp] theorem law_events : u.events.law = u.law := rfl
theorem events_compl (b : MeasurableSet B) : u.events Bᶜ = (u B).ker := by rw [events_apply, u.compl b, range_one_sub (u.idem B)]

@[simp] theorem events_inj : u.events = u'.events ↔ u = u' :=
  ⟨fun h => ext fun B b => idem_ext (u.idem B) (u'.idem B) (by simp [← events_apply, h]) (by simp [← events_compl b, h]), congrArg _⟩

theorem events_surjective : Surjective (events (L := L) (T := T)) := fun w => by
  classical
  choose! e i r k using fun B b => exists_proj (w.isCompl (V := B) b)
  have val {A C v} (a : MeasurableSet A) (h : v ∈ w C) : (C ⊆ A → e A (v ()) = v ()) ∧ (C ⊆ Aᶜ → e A (v ()) = 0) :=
    ⟨fun s => (mem_range_idem (i A a)).1 (r A a ▸ w.mono a s h), fun s => mem_ker.1 (k A a ▸ w.mono a.compl s h)⟩
  refine ⟨⟨fun B => if MeasurableSet B then e B else 0, w.law, fun {A B} a b => ?_, fun {A} a => ?_, fun a => by simp [a, ← rk_range, r, w.rk_eq],
    fun a => by simp [a]⟩, Galois.Label.ext fun B b => by simp [events_apply, b, r]⟩
  · suffices w (A ∩ B ∪ A \ B ∪ (Aᶜ ∩ B ∪ Aᶜ \ B)) ≤ (e A * e B - e (A ∩ B)).ker from
      Op.ext fun x => by simpa [a, b, sub_eq_zero] using @this fun _ => x
    simp (disch := measurability) only [w.union, sup_le_iff]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> intro v h <;> rw [mem_ker, Op.sub_apply, Op.mul_apply, sub_eq_zero]
    · rw [(val b h).1 (by simp), (val a h).1 (by simp), (val (a.inter b) h).1 .rfl]
    · rw [(val b h).2 (by grind), (val (a.inter b) h).2 (by grind), map_zero]
    · rw [(val b h).1 (by simp), (val a h).2 (by simp), (val (a.inter b) h).2 (by grind)]
    · rw [(val b h).2 (by grind), (val (a.inter b) h).2 (by grind), map_zero]
  · have j := IsIdempotentElem.one_sub (i A a)
    simpa [a] using idem_ext (i _ a.compl) j (by simp [range_one_sub (i A a), r, k, a]) (by simp [← range_one_sub j, r, k, a])

def equivEvents : Label (Op L) T ≃ Galois.Label L T := .ofBijective events ⟨fun _ _ => events_inj.1, events_surjective⟩

@[simp] theorem events_map {f : T → U} {m} : (u.map f m).events = u.events.map f m := Galois.Label.ext fun B b => by simp [b, events_apply]
@[simp] theorem events_smul (g : Sym) : (g • u).events = u.events.image (perm g) := Galois.Label.ext fun _ _ => by simp [events_apply]
@[simp] theorem events_image (φ : Op L →ₒ Op L') : (u.image φ).events = u.events.image φ.toSitedFieldEmbedding.toEmb := Galois.Label.ext fun _ _ => by simp [events_apply]

theorem events_in {P : Class L} : u.events.In P ↔ ∀ B, P (u B).graph := by
  refine ⟨fun h B => ?_, fun h B => P.map (h B)⟩
  have k : P (u B).ker := by
    by_cases b : MeasurableSet B
    exacts [events_compl (u := u) b ▸ h _, by rw [← range_one_sub (u.idem B)]; simp [u.junk b]]
  convert P.inf (P.comap (f := .snd) (h B)) (P.comap (f := .fst - .snd) k) using 1
  ext v; rw [mem_iff_rel]; simp [events_apply, -Op.mem_range, mem_range_idem (u.idem B), sub_eq_zero]
  exact ⟨fun e => by simp [← e, idem_apply (u.idem B)], fun e => e.2.trans e.1⟩

theorem events_on [MeasurableSpace.CountablyGenerated T] {S : Set Site} : u.events.In (On S) ↔ Lies S u := by
  simp only [events_in, lies_iff, Op.lies_iff]

theorem events_in_range {u : Label (Op L') T} (σ : SitedFieldEmbedding L L') : u.events.In σ.range.toClass ↔ ∃ v : Label (Op L) T, v.image (.ofFEmb σ) = u := by
  refine ⟨fun h => ?_, by rintro ⟨v, rfl⟩ B; simp⟩
  obtain ⟨v, e⟩ := events_surjective.exists.1 (Galois.Label.exists_image σ.toEmb fun B => σ.range_apply.1 (h B))
  exact ⟨v, events_inj.1 (by simpa)⟩

theorem cuts_events {ι : Type} [Finite ι] {X : L.Sub ι} (b : MeasurableSet B) : u.events.Cuts B X ↔ ∀ v ∈ X, (fun i => u B (v i)) ∈ X := by
  simp only [Galois.Label.Cuts, events_compl b]; simp only [events_apply, Lin.Sub.mem_pow, mem_ker, mem_range_idem (u.idem B)]
  exact ⟨fun h v m => h _ (fun _ => idem_apply (u.idem B)) (v - fun i => u B (v i)) (by simp [idem_apply (u.idem B)]) (by simpa),
    fun h x p y q m => by simpa [p, q] using h _ m⟩

@[simp] theorem commute_events : u.events.Commute v.events ↔ u.Commute v := by
  have k {A B} (a : MeasurableSet A) : u.events.Cuts A (v.events B) ↔ v B * u A * v B = u A * v B := by
    simp only [cuts_events a, events_apply, mem_range_idem (v.idem B), DFunLike.ext_iff, Op.mul_apply]
    exact ⟨fun h x => h (fun _ => v B x) (idem_apply (v.idem B)), fun h x e => e ▸ h _⟩
  refine ⟨fun h A B => ?_, fun h B A a => (k a).2 (by rw [← h A B, mul_assoc, idem])⟩
  by_cases a : MeasurableSet A; swap; · simp [u.junk a]
  by_cases b : MeasurableSet B; swap; · simp [v.junk b]
  have := (k a).1 (h Bᶜ A a)
  simp only [v.compl b, mul_sub, sub_mul, one_mul, mul_one, (k a).1 (h B A a)] at this
  exact Eq.symm (by simpa using this)

end GaussianFoundations.Laurent.Label
