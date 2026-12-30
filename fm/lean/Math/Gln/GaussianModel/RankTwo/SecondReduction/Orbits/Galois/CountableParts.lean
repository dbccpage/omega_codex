import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.MergingSites
import Gln.GaussianModel.MaassForms.RichFields.Subfield
import Gln.GaussianModel.Foundations.Classes.Countable
import Gln.GaussianModel.Foundations.Moduli.Integers.Fields

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Filter Lin.Sub Equiv Set

variable {Ω Ω' : Lin} {ι : Type} [Finite ι] {S T V R : Set Site}

theorem exists_perm_into (s : S.Countable) (t : T.Countable) (v : V.Infinite) (d : Disjoint S V) :
    ∃ u : Perm Site, (∀ x ∈ S, u x = x) ∧ u '' T ⊆ S ∪ V := by
  obtain ⟨f, i⟩ := Set.countable_iff_exists_injOn.1 t
  obtain ⟨j, e⟩ := Site.exists_extend t (f := fun s => v.natEmbedding _ (f s)) fun _ a _ b h => i a b ((v.natEmbedding _).injective (Subtype.ext h))
  have e x (m : x ∈ T) : j x ∈ V := by simp [e x m]
  obtain ⟨k, a, b⟩ := Site.exists_glue₂ s (t.mono (sdiff_subset (t := S))) 1 j disjoint_sdiff_right
    (d.mono (by simp) (image_subset_iff.2 fun x m => e x m.1))
  refine ⟨k, a, image_subset_iff.2 fun x m => ?_⟩
  by_cases h : x ∈ S
  exacts [by simp [a x h, h], by simp [b x ⟨m, h⟩, e x m]]

theorem exists_infinite_off (r : R.Countable) : ∃ V : Set Site, V.Countable ∧ V.Infinite ∧ Disjoint R V :=
  have ⟨u, i, n⟩ := Site.exists_new ℕ r
  ⟨range u, countable_range u, infinite_range_of_injective i, disjoint_right.2 (forall_mem_range.2 n)⟩

theorem exists_positions (s : S.Finite) (c : V.Countable) (v : V.Infinite) :
    ∃ G : ℕ → Perm Site, (∀ n, G n '' S ⊆ V) ∧ ∀ g : Perm Site, g '' S ⊆ V → ∃ n, ∀ x ∈ S, G n x = g x := by
  have := s.to_subtype; have := c.to_subtype
  let f (g : {g : Perm Site // g '' S ⊆ V}) (x : S) : V := ⟨g.1 x, g.2 ⟨x, x.2, rfl⟩⟩
  obtain ⟨u, -, l⟩ := exists_perm_into countable_empty s.countable v (empty_disjoint _)
  have : Nonempty (range f) := ⟨_, ⟨u, by simpa using l⟩, rfl⟩
  obtain ⟨e, o⟩ := exists_surjective_nat (range f)
  choose G h using fun n => (e n).2
  exact ⟨(G ·), fun n => (G n).2, fun g l => (o ⟨f ⟨g, l⟩, ⟨g, l⟩, rfl⟩).imp fun n k x m =>
    congrArg Subtype.val (congrFun (show f (G n) = f ⟨g, l⟩ by rw [h, k]) ⟨x, m⟩)⟩

section
variable [Sited Ω] {F N : SubField Ω} {X : Ω.Sub ι}

def finitary : Class Ω where
  Mem X := ∃ S : Set Site, S.Finite ∧ On S X
  top := ⟨∅, finite_empty, Class.top _⟩
  inf := fun ⟨_, s, x⟩ ⟨_, t, y⟩ => ⟨_, s.union t, Class.inf _ (On.inl x) (On.inr y)⟩
  map := fun ⟨_, s, x⟩ => ⟨_, s, Class.map _ x⟩
  comap := fun ⟨_, s, x⟩ => ⟨_, s, Class.comap _ x⟩

theorem finitary_perm (g) : finitary X → finitary (perm g X) := fun ⟨_, s, x⟩ => ⟨_, s.image g, On.image x g⟩

def IsPart (F : SubField Ω) : Prop :=
  ∃ (I : Type) (_ : Countable I) (s : I → Type) (_ : ∀ i, Finite (s i)) (A : ∀ i, Ω.Sub (s i)), (∀ i, finitary (A i)) ∧ F = .gen A

theorem IsPart.gen {I : Type} [Countable I] {s : I → Type} [∀ i, Finite (s i)] {A : ∀ i, Ω.Sub (s i)} (h : ∀ i, finitary (A i)) : IsPart (.gen A) :=
  ⟨I, ‹_›, s, ‹_›, A, h, rfl⟩

theorem IsPart.single (h : finitary X) : IsPart (.single X) := by simpa [SubField.gen] using IsPart.gen fun _ : Unit => h

theorem IsPart.of_separable {α : Type} {A : α → Ω.Sub ι} (s : TopologicalSpace.IsSeparable (Set.range A)) (f : ∀ a, finitary (A a)) :
    IsPart (.gen A) := by
  obtain ⟨D, l, c, d⟩ := s.exists_countable_dense_subset
  have := c.to_subtype
  convert IsPart.gen (A := fun X : D => X.1) fun X => (l X.2).elim fun a e => e ▸ f a using 1
  exact le_antisymm (SubField.gen_le.2 fun a => ((SubField.gen fun X : D => X.1).closed ι).closure_subset_iff.2 (fun X m => SubField.gen_self (fun X : D => X.1) ⟨X, m⟩) (d ⟨a, rfl⟩))
    (SubField.gen_le.2 fun X => (l X.2).elim fun a e => e ▸ SubField.gen_self A a)

theorem IsPart.iSup {J : Type} [Countable J] {F : J → SubField Ω} (h : ∀ j, IsPart (F j)) : IsPart (⨆ j, F j) := by
  choose I _ s _ A f e using h
  simpa only [SubField.gen, iSup_sigma, e] using IsPart.gen fun x : Σ j, I j => f x.1 x.2

theorem IsPart.sup (h : IsPart F) (h' : IsPart N) : IsPart (F ⊔ N) := sup_eq_iSup F N ▸ .iSup (Bool.forall_bool.2 ⟨h', h⟩)

end

theorem exists_copies_dense {I : Type} (S : I → Set Site) (f : ∀ i, (S i).Finite) (r : R.Countable) :
    ∃ G : I → ℕ → Perm Site, (∀ i n, Disjoint R (G i n '' S i)) ∧ ∀ {Ω : Lin} [Sited Ω] {s : I → Type} [∀ i, Finite (s i)] {A : ∀ i, Ω.Sub (s i)},
      (∀ i, On (S i) (A i)) → ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, SubField.gen A X → ∀ ε > 0,
        ∃ g Y, Class.gen (fun p : I × ℕ => perm (G p.1 p.2) (A p.1)) Y ∧ dist (perm g X) Y < ε := by
  obtain ⟨V, c, v, d⟩ := exists_infinite_off r
  choose G l all using fun i => exists_positions (f i) c v
  refine ⟨G, fun i n => d.mono_right (l i n), fun {Ω _ s _ A} o ι _ X x ε pos => ?_⟩
  let D := Class.gen fun p : I × ℕ => perm (G p.1 p.2) (A p.1)
  let P : Class Ω := ⟨fun X => ∃ T : Set Site, T.Countable ∧ ∀ g : Perm Site, g '' T ⊆ V → D (perm g X), ⟨∅, by simp [D.top]⟩,
    fun ⟨_, s, x⟩ ⟨_, t, y⟩ => ⟨_, s.union t, fun g l => by rw [image_union, union_subset_iff] at l; simpa using D.inf (x g l.1) (y g l.2)⟩,
    fun ⟨_, s, x⟩ => ⟨_, s, fun g l => by simpa using D.map (x g l)⟩, fun ⟨_, s, x⟩ => ⟨_, s, fun g l => by simpa using D.comap (x g l)⟩⟩
  have p (h) : P ≤ P.closure.preimage (perm h).toHom := fun _ _ _ ⟨T, t, x⟩ =>
    P.le_closure ⟨_, t.image h, fun g l => by simpa only [perm_mul] using x (g * h) (by rwa [Perm.coe_mul, image_comp])⟩
  have : SubField.gen A ≤ ⟨P.closure, P.closed_closure, fun g _ h => (P.closed_closure.preimage (perm g)).closure_le.2 (p g) h⟩ :=
    SubField.gen_le.2 fun i => P.le_closure ⟨_, (f i).countable, fun g l =>
      have ⟨n, e⟩ := all i g l; On.congr (o i) e ▸ Class.gen_self (fun p : I × ℕ => perm (G p.1 p.2) (A p.1)) (i, n)⟩
  obtain ⟨Y, ⟨T, t, y⟩, e⟩ := Metric.mem_closure_iff.1 (this x) ε pos
  obtain ⟨u, -, l⟩ := exists_perm_into countable_empty t v (empty_disjoint _)
  exact ⟨u, _, y u (by simpa using l), by simpa⟩

theorem IsPart.exists_dense [Sited Ω] {F : SubField Ω} (h : IsPart F) : ∃ D : Class Ω, D.IsCountable ∧ D ≤ F.toClass ∧ D ≤ finitary ∧
    ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, F X → ∀ ε > 0, ∃ g Y, D Y ∧ dist X (perm g Y) < ε := by
  obtain ⟨I, _, s, _, A, f, rfl⟩ := h
  choose S t o using id f
  obtain ⟨G, -, h⟩ := exists_copies_dense S t countable_empty
  refine ⟨_, Class.isCountable_gen fun p : I × ℕ => perm (G p.1 p.2) (A p.1), Class.gen_le.2 fun _ => by simp,
    Class.gen_le.2 fun _ => finitary_perm _ (f _), fun x ε pos => ?_⟩
  obtain ⟨g, Y, y, d⟩ := h o x ε pos
  exact ⟨g⁻¹, Y, y, by rwa [← (perm g).dist_eq, perm_perm_inv]⟩

variable [Tensor Ω] [Tensor Ω'] {k F : SubField Ω} {X : Ω.Sub ι}

structure Merges (k : SubField Ω) : Prop extends k.Rich where
  merge {ι : Type} [Finite ι] {X : Ω.Sub ι} {R : Set Site} : k X → R.Finite → ∃ Θ, k Θ ∧ On Rᶜ Θ ∧ IsPacking Θ ∧ finitary (turn Θ X)

theorem merges_constants (L : Lin) [World L] [HasCopies L] : Merges (GaussianFoundations.Integers.constants L) where
  toRich := .of_hasSwaps (fun ι _ _ => World.exists_packing ι) HasCopies.swaps le_rfl
  merge {_ _ X R} _ r := by
    obtain ⟨t, -, n⟩ := Site.exists_new Unit r.countable
    exact (exists_merge (fun _ : Unit => X) r.countable (n ())).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, _, r.insert _, h.2.2.2 ()⟩

namespace Merges
variable (h : Merges k)
include h

theorem range [Complete Ω] (σ : PartialFieldEmb k Ω') : Merges σ.range where
  toRich := h.toRich.range σ
  merge := by
    rintro _ _ _ R ⟨X, x, rfl⟩ r
    obtain ⟨Θ, t, o, p, S, s, e⟩ := h.merge x r
    refine ⟨_, σ.range_self t, σ.on t o, ?_, S, s, σ.map_turn t x ▸ σ.on (k.turn t x) e⟩
    obtain ⟨Y, rfl⟩ := k.exists_incl t
    exact (SubField.isPacking_of_emb k.incl p).hom σ.toSitedFieldEmbedding.toHom

theorem exists_packing (ι : Type) [Finite ι] [Nonempty ι] : ∃ Φ : Ω.Sub (ι ⊕ Unit), k Φ ∧ finitary Φ ∧ IsPacking Φ := by
  obtain ⟨Φ, p, m⟩ := h.packings ι
  obtain ⟨Θ, t, -, q, f⟩ := h.merge m finite_empty
  exact ⟨_, k.turn t m, f, turnEmb_apply q (X := Φ) ▸ p.hom (turnEmb q).toHom⟩

theorem exists_swap (x : old k X) (s : S.Finite) (o : On S X) (g : Perm Site) {ε : ℝ} (pos : 0 < ε) :
    ∃ Θ, k Θ ∧ finitary Θ ∧ On {x ∈ S | g x = x}ᶜ Θ ∧ IsPacking Θ ∧ dist (turn Θ X) (perm g X) < ε := by
  obtain ⟨Θ, t, u, p, d⟩ := swaps_baseConstants h.swaps g {x ∈ S | g x = x} (s.sep _).countable (fun _ => And.right) x ε pos
  obtain ⟨Ψ, t', u', q, f⟩ := h.merge t (s.union (s.image g))
  refine ⟨_, k.turn t' t, f, Class.turn _ (On.mono u' fun _ a b => a (.inl b.1)) u, turnEmb_apply q (X := Θ) ▸ p.hom (turnEmb q).toHom, ?_⟩
  have := On.image o g
  rwa [← (turnEmb q).dist_eq, map_turn, turnEmb_of_indep q (X := X) (by sites), turnEmb_of_indep q (X := perm g X) (by sites), turnEmb_apply] at d

theorem exists_swaps_one (x : old k X) : finitary X → ∃ N ≤ k, IsPart N ∧ ∀ (g : Perm Site) (R : Set Site), R.Countable → (∀ s ∈ R, g s = s) →
    ∀ ε > 0, ∃ Θ, N Θ ∧ On Rᶜ Θ ∧ IsPacking Θ ∧ dist (turn Θ X) (perm g X) < ε := fun ⟨S, s, o⟩ => by
  obtain ⟨V, c, v, d⟩ := exists_infinite_off s.countable
  obtain ⟨G, -, all⟩ := exists_positions s (s.countable.union c) (v.mono subset_union_right)
  choose Θ t f off p e using fun n : ℕ × ℕ => h.exists_swap x s o (G n.1) (Nat.one_div_pos_of_nat (n := n.2))
  refine ⟨.gen Θ, SubField.gen_le.2 t, .gen f, fun g R r fix ε pos => ?_⟩
  obtain ⟨u, a, b⟩ := exists_perm_into s.countable (s.image g).countable v d
  obtain ⟨⟨n, b⟩, m, l⟩ := And.intro (all (u * g) (by rwa [Perm.coe_mul, image_comp])) (exists_nat_one_div_lt pos)
  have a' x (m : x ∈ S) : u⁻¹ x = x := Perm.inv_eq_iff_eq.2 (a x m).symm
  obtain ⟨w, T, j, -, -, dT, oT⟩ := exists_perm_fresh (s.union (s.image g)).countable r (perm u⁻¹ (Θ (n, m)))
  refine ⟨_, by simp, On.mono (On.inter oT (On.image (On.image (off (n, m)) u⁻¹) w)) ?_, ((p _).perm _).perm _, lt_trans ?_ l⟩
  · rintro y ⟨y₁, _, ⟨z, z₁, rfl⟩, z₂⟩ y₂
    have yS : y ∈ S := (y₁.resolve_right (disjoint_left.1 dT y₂)).elim id fun ⟨_, m, e⟩ => g.injective (e.trans (fix y y₂).symm) ▸ m
    obtain rfl : z = y := u⁻¹.injective (w.injective (by rw [z₂, a' y yS, j y (.inl yS)]))
    exact z₁ ⟨yS, by simp [b z yS, fix z y₂, a z yS]⟩
  · have := e (n, m)
    rwa [← (perm u⁻¹).dist_eq, ← (perm w).dist_eq, map_turn, map_turn, On.fixed o a', On.fixed (On.inl o) j, On.congr o b, perm_mul, perm_inv_perm,
      On.fixed (On.inr (On.image o g)) j] at this

theorem exists_swaps (p : IsPart F) (l : F ≤ old k) : ∃ N ≤ k, IsPart N ∧ N.Swaps F := by
  obtain ⟨D, c, d, f, dense⟩ := p.exists_dense
  have := c.members
  choose N a b s using fun X : D.Members => h.exists_swaps_one (l (d X.2.2)) (f X.2.2)
  refine ⟨⨆ X, N X, iSup_le a, .iSup b, fun g R r fix ι _ X x ε pos => ?_⟩
  obtain ⟨u, Y, y, e⟩ := dense (F.reindex (e := Finite.equivFin ι) x) (ε / 3) (by positivity)
  obtain ⟨Θ, t, o, p, e'⟩ := s ⟨_, Y, y⟩ (u⁻¹ * (g * u)) _ (r.preimage u.injective) (fun _ m => by simp [fix _ m]) (ε / 3) (by positivity)
  refine ⟨_, SubField.perm_mem _ u (SubField.mem_iSup _ t), on_perm.2 o, p.perm u, ?_⟩
  rw [← (perm u).dist_eq, map_turn, perm_mul, perm_perm_inv, perm_mul, ← turnEmb_apply (p.perm u)] at e'
  rw [← turnEmb_apply (p.perm u)]
  generalize turnEmb (p.perm u) = φ at *
  have := dist_triangle4 (φ (X.reindex (Finite.equivFin ι))) (φ (perm u Y)) (perm g (perm u Y)) (perm g (X.reindex (Finite.equivFin ι)))
  rw [Emb.dist_eq, Emb.dist_eq, dist_comm (perm u Y), Lax.map_reindex, Lax.map_reindex] at this
  have b (Z : Ω.Sub ι) : (Z.reindex (Finite.equivFin ι)).comap (.pull (Finite.equivFin ι).symm) = Z := by ext; simp
  rw [← b (φ X), ← b (perm g X)]; exact (dist_comap_le ..).trans_lt (by linarith)

theorem exists_isPart_rich_le (p : IsPart F) (l : F ≤ old k) : ∃ N ≤ k, IsPart N ∧ N.Rich ∧ F ≤ old N := by
  choose Φ m f q using fun n : ℕ => h.exists_packing (Fin (n + 1))
  choose! N a b s using fun F : SubField Ω => h.exists_swaps (F := F)
  let E (n : ℕ) : SubField Ω := n.rec (N F ⊔ .gen Φ) fun _ E => E ⊔ N E
  have good (j) : IsPart (E j) ∧ E j ≤ k := by
    induction j with
    | zero => exact ⟨(b F p l).sup (.gen f), sup_le (a F p l) (SubField.gen_le.2 m)⟩
    | succ j h => exact ⟨h.1.sup (b _ h.1 (h.2.trans le_baseConstantPart)), sup_le h.2 (a _ h.1 (h.2.trans le_baseConstantPart))⟩
  refine ⟨⨆ n, E n, iSup_le fun j => (good j).2, .iSup fun j => (good j).1, ⟨fun ι _ _ => ?_, fun g R r f ι _ X x ε pos => ?_⟩,
    le_baseConstants_of_swaps ((s F p l).mono (le_iSup_of_le 0 le_sup_left) le_rfl)⟩
  · obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.card_pos (α := ι)).ne'
    exact ⟨_, Moduli.SpecZ.isPacking_comap (q n) (Finite.equivFinOfCardEq e).symm, Class.comap _ (SubField.mem_iSup 0 (SubField.sup_right (SubField.gen_self Φ n)))⟩
  obtain ⟨j, Z, z, d⟩ := (SubField.iSup_directed (monotone_nat_of_le_succ (f := E) fun _ => le_sup_left).directed_le).1 x (ε / 3) (by positivity)
  obtain ⟨T, m, o, p, e⟩ := s _ (good j).1 ((good j).2.trans le_baseConstantPart) g R r f z (ε / 3) (by positivity)
  refine ⟨T, SubField.mem_iSup (j + 1) (SubField.sup_right m), o, p, ?_⟩
  linarith [dist_triangle4 (turn T X) (turn T Z) (perm g Z) (perm g X), dist_turn p X Z, (perm g).dist_eq Z X, dist_comm X Z]

end Merges
end RankTwoForms
