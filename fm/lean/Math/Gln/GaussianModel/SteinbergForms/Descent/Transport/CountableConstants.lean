import Gln.GaussianModel.SteinbergForms.Descent.Transport.Defs
import Gln.GaussianModel.MaassForms.RichFields.RichSubfields

noncomputable section

namespace SteinbergForms.Descent
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {k F F' : Lin} [Tensor k] [Tensor F] [Tensor F'] {ι : Type} [Finite ι] {i : SitedFieldEmbedding k F} {Q Q' : Class k} {P P' R S : Set Site} {X : F.Sub ι} {β : Type*}

namespace Transport

variable (β) in
def large : Filter (Set β) := .ofCountableInter {E | ∃ A : Set β, A.Countable ∧ ∀ Z ⊇ A, Z ∈ E}
  (fun s c h => by
    choose! A a k using fun E (m : E ∈ s) => h m
    exact ⟨⋃ E ∈ s, A E, c.biUnion a, fun Z l E m => k E m Z (Set.iUnion₂_subset_iff.1 l E m)⟩)
  fun _ _ ⟨A, c, h⟩ l => ⟨A, c, fun Z m => l (h Z m)⟩

instance : CountableInterFilter (large β) := countableInter_ofCountableInter ..

theorem large_subset {A : Set β} (c : A.Countable) : ∀ᶠ Z in large β, A ⊆ Z := ⟨A, c, fun _ => id⟩
theorem exists_large {p : Set β → Prop} : (∀ᶠ Z in large β, p Z) → ∃ Z : Set β, Z.Countable ∧ p Z := fun ⟨A, c, h⟩ => ⟨A, c, h A le_rfl⟩
theorem large_on (X : F.Sub ι) : ∀ᶠ Z in large Site, On Z X := let ⟨A, c, o⟩ := exists_on X; ⟨A, c, fun _ => On.mono o⟩

def often (l : Filter β) (R : β → Class F) : Class F :=
  ⟨fun X => ∀ᶠ b in l, R b X, .of_forall fun b => (R b).top, fun h k => (h.and k).mono fun b h => (R b).inf h.1 h.2, fun h => h.mono fun b => (R b).map,
    fun h => h.mono fun b => (R b).comap⟩

theorem closed_often (l : Filter β) [CountableInterFilter l] {R : β → Class F} (c : ∀ b, (R b).Closed) : (often l R).Closed := fun _ _ =>
  IsSeqClosed.isClosed fun _ _ h t => (eventually_countable_forall.2 h).mono fun b h => (c b).of_tendsto t (.of_forall h)

theorem exists_perm_into {T : Set Site} (cS : S.Countable) (cT : T.Countable) (p : P.Infinite) (d : Disjoint S T) (e : Disjoint S P) :
    ∃ g : Equiv.Perm Site, (∀ s ∈ S, g s = s) ∧ g '' T ⊆ P := by
  classical
  have := (cS.union cT).to_subtype
  obtain ⟨f, inj⟩ := exists_injective_nat ↑(S ∪ T)
  have n (a) : (p.natEmbedding _ a).1 ∉ S := Set.disjoint_right.1 e (Subtype.prop _)
  obtain ⟨g, h⟩ := Cardinal.extend_function_of_lt (s := S ∪ T) ⟨fun s => if s.1 ∈ S then s.1 else p.natEmbedding _ (f s), fun a b h => by
    dsimp only at h; split_ifs at h with u v v
    exacts [Subtype.ext h, (n _ (h ▸ u)).elim, (n _ (h ▸ v)).elim, inj ((p.natEmbedding _).injective (Subtype.ext h))]⟩
    (Cardinal.mk_le_aleph0.trans_lt Cardinal.aleph0_lt_mk) ⟨.refl _⟩
  exact ⟨g, fun s m => (h ⟨s, .inl m⟩).trans (ite_eq_left m), Set.image_subset_iff.2 fun s m =>
    Set.mem_of_eq_of_mem (s := P) ((h ⟨s, .inr m⟩).trans (ite_eq_right (Set.disjoint_right.1 d m))) (Subtype.prop _)⟩

theorem exists_room (c : S.Countable) : ∃ T : Set Site, T.Countable ∧ T.Infinite ∧ Disjoint S T :=
  let ⟨T, s, c, i⟩ := Set.Infinite.exists_subset_countable_infinite (s := Sᶜ) fun f => Set.not_countable_univ (by simpa using c.union f.countable)
  ⟨T, c, i, Set.subset_compl_iff_disjoint_left.1 s⟩

theorem off_perm {g : Equiv.Perm Site} (f : ∀ s ∈ P, g s = s) (o : On Pᶜ X) : On Pᶜ (perm g X) := by
  simpa only [Set.image_compl_eq g.bijective, Set.EqOn.image_eq_self f] using On.image o g

end Transport

open Transport

theorem plain_le {R : Class F} (c : R.Closed) (p : (On P : Class F) ≤ R) (q : ∀ (ι : Type) [Finite ι] (X : k.Sub ι), Q X → R (i X)) : plain i Q P ≤ R :=
  sInf_le ⟨c, p, q⟩

theorem closed_plain : (plain i Q P).Closed := fun _ _ => IsSeqClosed.isClosed fun _ _ h t _ m => m.1.of_tendsto t (.of_forall (h · _ m))
theorem plain_of_on (o : On P X) : plain i Q P X := fun _ m => m.2.1 o
theorem plain_const {Y : k.Sub ι} (q : Q Y) : plain i Q P (i Y) := fun _ m => m.2.2 _ _ q

theorem plain_mono (q : Q ≤ Q') (p : P ⊆ P') : plain i Q P ≤ plain i Q' P' :=
  plain_le closed_plain (fun _ _ _ o => plain_of_on (On.mono o p)) fun _ _ _ h => plain_const (q h)

theorem plain_perm (x : plain i Q P X) (g : Equiv.Perm Site) (q : ∀ ⦃ι : Type⦄ [Finite ι] ⦃Y : k.Sub ι⦄, Q Y → Q' (perm g Y)) :
    plain i Q' (g '' P) (perm g X) :=
  plain_le (closed_plain.preimage (perm g)) (fun _ _ _ o => plain_of_on (On.image o g))
    (fun _ _ Y h => show plain i Q' _ (perm g (i Y)) from i.map_perm g Y ▸ plain_const (q h)) x

theorem plain_emb (x : plain i Q P X) (f : SitedFieldEmbedding F F') : plain (f.comp i) Q P (f X) :=
  plain_le (closed_plain.preimage f.toEmb) (fun _ _ _ o => plain_of_on (f.on o)) (fun _ _ _ => plain_const (i := f.comp i)) x

theorem plain_on (q : Q ≤ On R) : plain i Q P ≤ On (R ∪ P) := plain_le (On.closed _) (fun _ _ _ => On.inr) fun _ _ _ h => On.inl (i.on (q h))

theorem plain_eventually {l : Filter β} [CountableInterFilter l] {R : β → Class k} (x : plain i Q P X)
    (q : ∀ (ι : Type) [Finite ι] (Y : k.Sub ι), Q Y → ∀ᶠ b in l, R b Y) : ∀ᶠ b in l, plain i (R b) P X :=
  plain_le (closed_often l fun _ => closed_plain) (fun _ _ _ o => .of_forall fun _ => plain_of_on o) (fun _ _ _ h => (q _ _ h).mono fun _ => plain_const) x

theorem plain_large (x : plain i Q P X) : ∀ᶠ Z in large Site, plain i (Q ⊓ On Z) P X :=
  plain_eventually x fun _ _ Y q => (large_on Y).mono fun _ o => ⟨q, o⟩

theorem plain_countable (x : plain i (Q ⊓ On R) P X) : ∃ S ⊆ R, S.Countable ∧ plain i (Q ⊓ On S) P X :=
  let ⟨Z, c, h⟩ := exists_large (plain_large x)
  ⟨R ∩ Z, Set.inter_subset_left, c.mono Set.inter_subset_right, plain_mono (fun _ _ _ h => by exact ⟨h.1.1, On.inter h.1.2 h.2⟩) le_rfl h⟩

theorem plain_off (x : plain i Q P X) (o : On Rᶜ X) (cR : R.Countable) (cS : S.Countable) (p : P ⊆ S) (d : Disjoint R S)
    (q : ∀ g : Equiv.Perm Site, (∀ s ∈ S, g s = s) → ∀ ⦃ι : Type⦄ [Finite ι] ⦃Y : k.Sub ι⦄, Q Y → Q (perm g Y)) : plain i (Q ⊓ On Rᶜ) P X := by
  obtain ⟨Z, cZ, h⟩ := exists_large (plain_large x)
  obtain ⟨T, sub, cT, fix⟩ := o
  obtain ⟨g, e, off⟩ := exists_perm_disjoint (cS.union cT) cZ cR (by sites)
  rw [← fix g fun s m => e s (.inr m), ← Set.EqOn.image_eq_self fun s m => e s (.inl (p m))]
  exact plain_perm h g fun _ _ _ y => ⟨q g (fun s m => e s (.inl m)) y.1, On.mono (On.image y.2 g) off.subset_compl_left⟩

end SteinbergForms.Descent
