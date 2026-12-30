import Gln.GaussianModel.SteinbergForms.Descent.Complexes.Basic
import Gln.GaussianModel.MaassForms.RichFields.Hall.BidiagonalBlock
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

noncomputable section
namespace SteinbergForms.Descent
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {I ι : Type} [DecidableEq I] [Finite ι] {A Z : Set Site} {X : Ω.Sub ι}

def moves (A : Set Site) : Filter (Equiv.Perm Site) :=
  .ofCountableInter {p | ∃ Z : Set Site, Z.Countable ∧ ∀ g : Equiv.Perm Site, (∀ s ∈ Z \ A, g s = s) → Disjoint (g '' A) Z → g ∈ p}
    (fun F c h => by
      choose! Z z e using h
      exact ⟨⋃ p ∈ F, Z (a := p), c.biUnion z, fun g f d p m => e m g (fun s n => f s ⟨Set.mem_biUnion m n.1, n.2⟩)
        (d.mono_right fun _ n => Set.mem_biUnion m n)⟩)
    fun _ _ ⟨Z, z, e⟩ h => ⟨Z, z, fun g f d => h (e g f d)⟩

instance : CountableInterFilter (moves A) := countableInter_ofCountableInter ..

theorem moves_neBot (c : A.Countable) : (moves A).NeBot := forall_mem_nonempty_iff_neBot.1 fun _ ⟨Z, z, h⟩ =>
  let ⟨g, f, d⟩ := GaussianFoundations.exists_copy (S := Z \ A) (z.mono Set.sdiff_subset) c z Set.disjoint_sdiff_left; ⟨g, h g f d.symm⟩

theorem moves_fix (o : On Aᶜ X) : ∀ᶠ g in moves A, perm g X = X :=
  let ⟨Z, l, z, o⟩ := On.exists_countable o; ⟨Z, z, fun _ f _ => On.fixed o fun s m => f s ⟨m, l m⟩⟩

theorem moves_off (c : A.Countable) (X : Ω.Sub ι) : ∀ᶠ g in moves A, On Aᶜ (perm g X) := by
  obtain ⟨Z, z, o⟩ := exists_on X
  refine ⟨Z ∪ A, z.union c, fun g f d => on_perm.2 (On.mono o fun s m n => ?_)⟩
  by_cases a : s ∈ A
  exacts [Set.disjoint_left.1 d ⟨s, a, rfl⟩ (.inr n), a (f s ⟨.inl m, a⟩ ▸ n)]

def Movable (A : Set Site) (P : Class Ω) : Prop := ∀ᶠ g in moves A, ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : Ω.Sub ι⦄, P X → On Aᶜ (perm g X) → P (perm g X)

theorem Movable.top : Movable A (⊤ : Class Ω) := .of_forall fun _ _ _ _ _ _ => trivial

theorem Movable.inf {P Q : Class Ω} (p : Movable A P) (q : Movable A Q) : Movable A (P ⊓ Q) :=
  (p.and q).mono fun _ h _ _ _ x o => ⟨h.1 x.1 o, h.2 x.2 o⟩

theorem Movable.of_fix {P : Class Ω} (z : Z.Countable) (d : Disjoint Z A)
    (h : ∀ g : Equiv.Perm Site, (∀ s ∈ Z, g s = s) → ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : Ω.Sub ι⦄, P X → P (perm g X)) : Movable A P :=
  ⟨Z, z, fun g f _ _ _ _ x _ => h g (fun s m => f s ⟨m, Set.disjoint_left.1 d m⟩) x⟩

theorem Movable.off (z : Z.Countable) : Movable A (On Zᶜ : Class Ω) := ⟨Z, z, fun g f _ _ _ X x o =>
  On.mono (On.inter o (On.image x g)) fun _ ⟨a, s, n, e⟩ m => n (by rwa [g.injective (e.trans (f _ ⟨m, a⟩).symm)])⟩

theorem _root_.GaussianFoundations.Class.turn_mem {Ω : Lin} (P : Class Ω) {Θ : Ω.Sub (Unit ⊕ Unit)} {X : Ω.Sub ι} (t : P Θ) (x : P X) : P (turn Θ X) :=
  P.pack (P.packAlong t) (P.left x)

def turned {Θ : Ω.Sub (Unit ⊕ Unit)} (p : IsPacking Θ) (A : Set Site) : Class Ω where
  Mem X := ∃ Y, On Aᶜ Y ∧ turn Θ Y = X
  top := let ⟨_, e⟩ := Hall.exists_emb p; ⟨⊤, by in_class, by simp [e]⟩
  inf := fun ⟨X, _, x⟩ ⟨Y, _, y⟩ => let ⟨_, e⟩ := Hall.exists_emb p; ⟨X ⊓ Y, by in_class, by simp [← x, ← y, e]⟩
  map {_ _ _ _ f _} := fun ⟨X, _, x⟩ => let ⟨_, e⟩ := Hall.exists_emb p; ⟨X.map f, by in_class, by simp [← x, e]⟩
  comap {_ _ _ _ f _} := fun ⟨X, _, x⟩ => let ⟨_, e⟩ := Hall.exists_emb p; ⟨X.comap f, by in_class, by simp [← x, e]⟩

theorem turned_of_off {Θ : Ω.Sub (Unit ⊕ Unit)} (p : IsPacking Θ) (o : On Aᶜ X) (i : Indep X Θ) : turned p A X := ⟨X, o, p.pack_left i⟩

variable (Ω I) in
structure CoinSiteAssignment where
  (sites spare : I → Set Site)
  μ : I → ℝ
  swap : I → Ω.Sub (Unit ⊕ Unit)
  countable (k) : (sites k ∪ spare k).Countable
  disjoint (k) : Disjoint (sites k) (spare k)
  pairwise : Pairwise fun k l => Disjoint (sites k ∪ spare k) (sites l ∪ spare l)
  μ_pos (k) : 0 < μ k
  μ_le (k) : μ k ≤ 1
  packing (k) : IsPacking (swap k)
  on_swap (k) : On (sites k ∪ spare k) (swap k)

namespace CoinSiteAssignment
variable (C : CoinSiteAssignment Ω I) {k : I} {S J : Finset I}

def all : Set Site := ⋃ k, C.sites k ∪ C.spare k

omit [DecidableEq I] in
theorem subset_all (k) : C.sites k ∪ C.spare k ⊆ C.all := Set.subset_iUnion (fun k => C.sites k ∪ C.spare k) k

omit [DecidableEq I] in
theorem countable_all [Finite I] : C.all.Countable := Set.countable_iUnion C.countable

omit [DecidableEq I] in
theorem countable_sites (k) : (C.sites k).Countable := (C.countable k).mono Set.subset_union_left

def fits (k : I) : Class Ω := On (C.spare k)ᶜ ⊓ turned (C.packing k) (C.sites k)

def cls (S : Finset I) : Class Ω := ⨅ k, C.fits k ⊓ On (if k ∈ S then .univ else (C.sites k)ᶜ)

theorem cls_iff : C.cls S X ↔ ∀ k, C.fits k X ∧ (k ∉ S → On (C.sites k)ᶜ X) :=
  Class.iInf_apply.trans (forall_congr' fun k => and_congr_right fun _ => by split <;> simp [*])

omit [DecidableEq I] in
theorem fits_of_off (o : On (C.sites k ∪ C.spare k)ᶜ X) : C.fits k X :=
  ⟨by sites, turned_of_off _ (by sites) (On.indep_compl (C.on_swap k) o).symm⟩

theorem cls_of_off (o : On C.allᶜ X) : C.cls S X :=
  C.cls_iff.2 fun k => have := C.subset_all k; ⟨C.fits_of_off (by sites), fun _ => by sites⟩

theorem cls_mono : Monotone C.cls := fun _ _ l _ _ _ x => C.cls_iff.2 fun k => (C.cls_iff.1 x k).imp_right fun h n => h (mt (@l k) n)

variable {C} in
theorem off_of_cls (x : C.cls S X) (n : k ∉ S) : On (C.sites k ∪ C.spare k)ᶜ X :=
  Set.compl_union .. ▸ On.inter ((C.cls_iff.1 x k).2 n) (C.cls_iff.1 x k).1.1

theorem moves_cls (k : I) : ∀ᶠ g in moves (C.sites k), ∀ ⦃S⦄ ⦃ι : Type⦄ [Finite ι] ⦃X : Ω.Sub ι⦄, Finite I →
    C.cls (insert k S) X → On (C.sites k)ᶜ (perm g X) → C.cls S (perm g X) := by
  rcases finite_or_infinite I with _ | _
  swap; exact .of_forall fun _ _ _ _ _ _ => (not_finite I).elim
  have fix : ∀ᶠ g in moves (C.sites k), ∀ s ∈ C.all \ C.sites k, g s = s := ⟨_, C.countable_all, fun _ f _ => f⟩
  filter_upwards [fix] with g f S ι _ X _ x o
  have off {Z} (l : Z ⊆ C.all \ C.sites k) {Y : Ω.Sub ι} (y : On Zᶜ Y) : On Zᶜ (perm g Y) :=
    on_perm.2 (On.mono y fun s n m => n (by rwa [← g.injective (f _ (l m))]))
  refine C.cls_iff.2 fun l => ?_
  obtain ⟨⟨t, Y, y, e⟩, a⟩ := C.cls_iff.1 x l
  have := C.subset_all l
  obtain rfl | n := eq_or_ne l k
  · have := off (by sites [C.disjoint l]) t
    exact ⟨C.fits_of_off (Set.compl_union .. ▸ On.inter o this), fun _ => o⟩
  have s : C.sites l ∪ C.spare l ⊆ C.all \ C.sites k := by sites [C.pairwise n]
  refine ⟨⟨off (by sites) t, perm g Y, off (by sites) y, ?_⟩, fun m => off (by sites) (a (by simp [n, m]))⟩
  rw [← e, map_turn, On.fixed (C.on_swap l) fun _ m => f _ (s m)]

@[simps] def map (e : SitedFieldEmbedding Ω Ω') : CoinSiteAssignment Ω' I :=
  { C with swap k := e (C.swap k), packing k := (C.packing k).hom e.toHom, on_swap k := e.on (C.on_swap k) }

omit [DecidableEq I] in
@[simp] theorem map_id : C.map (.id Ω) = C := rfl

omit [DecidableEq I] in
@[simp] theorem all_map (e : SitedFieldEmbedding Ω Ω') : (C.map e).all = C.all := rfl

variable {C} in
theorem cls_map (x : C.cls S X) (e : SitedFieldEmbedding Ω Ω') : (C.map e).cls S (e X) := (cls_iff _).2 fun k =>
  let ⟨⟨t, Y, y, h⟩, a⟩ := C.cls_iff.1 x k; ⟨⟨e.on t, e Y, e.on y, by simp [← h]⟩, fun n => e.on (a n)⟩

@[simps] def copy (g : Equiv.Perm Site) : CoinSiteAssignment Ω I where
  sites k := g '' C.sites k
  spare k := g '' C.spare k
  μ := C.μ
  swap k := perm g (C.swap k)
  countable k := Set.image_union .. ▸ (C.countable k).image g
  disjoint k := (Set.disjoint_image_iff g.injective).2 (C.disjoint k)
  pairwise _ _ n := by simpa only [← Set.image_union, Set.disjoint_image_iff g.injective] using C.pairwise n
  μ_pos := C.μ_pos
  μ_le := C.μ_le
  packing k := (C.packing k).perm g
  on_swap k := Set.image_union .. ▸ On.image (C.on_swap k) g

variable {C} in
theorem cls_copy (x : C.cls S X) (g : Equiv.Perm Site) : (C.copy g).cls S (perm g X) := (cls_iff _).2 fun k =>
  have off {Z} {Y : Ω.Sub ι} (y : On Zᶜ Y) : On (g '' Z)ᶜ (perm g Y) := g.image_compl Z ▸ On.image y g
  let ⟨⟨t, Y, y, h⟩, a⟩ := C.cls_iff.1 x k; ⟨⟨off t, perm g Y, off y, by simp [← h]⟩, fun n => off (a n)⟩

variable (Ω) in
def still : Ω.Sub (Unit ⊕ Unit) := ker (.fst - .snd)

omit [Tensor Ω] in
theorem isPacking_still : IsPacking (still Ω) := by
  have m (x : Unit → Ω.M) : Sum.elim x x ∈ still Ω := by simp [still]
  refine ⟨⟨⊤, le_antisymm (fun _ _ => by simp) fun x _ => ⟨_, m x, by simp⟩⟩, top_unique fun x _ => ⟨_, m x, by simp⟩, ?_, ?_⟩ <;>
    exact le_bot_iff.1 fun x => by simp [still, funext_iff, sub_eq_zero]; grind

@[simps] def drop (J : Finset I) : CoinSiteAssignment Ω I where
  sites k := if k ∈ J then ∅ else C.sites k
  spare k := if k ∈ J then ∅ else C.spare k
  μ := C.μ
  swap k := if k ∈ J then still Ω else C.swap k
  countable k := by split; exacts [by simp, C.countable k]
  disjoint k := by split; exacts [by simp, C.disjoint k]
  pairwise _ _ n := by dsimp only; split_ifs; exacts [by simp, by simp, by simp, C.pairwise n]
  μ_pos := C.μ_pos
  μ_le := C.μ_le
  packing k := by split; exacts [isPacking_still, C.packing k]
  on_swap k := by split; exacts [by unfold still; in_class, C.on_swap k]

theorem cls_drop : (C.drop J).cls S X ↔ ∀ k ∉ J, C.fits k X ∧ (k ∉ S → On (C.sites k)ᶜ X) := (cls_iff _).trans <| forall_congr' fun k => by
  by_cases m : k ∈ J
  · simpa [m] using (C.drop J).fits_of_off (k := k) (X := X) (by simp [m])
  · simp [m, fits]

theorem cls_le_drop (J S) : C.cls S ≤ (C.drop J).cls S := fun _ _ _ x => C.cls_drop.2 fun k _ => C.cls_iff.1 x k

theorem drop_map (e : SitedFieldEmbedding Ω Ω') : (C.drop J).map e = (C.map e).drop J := by
  simp only [map, drop, mk.injEq, true_and]; ext1; split <;> simp [still]

@[simps] def comap {I' : Type} (f : I' ↪ I) : CoinSiteAssignment Ω I' :=
  ⟨fun k => C.sites (f k), fun k => C.spare (f k), fun k => C.μ (f k), fun k => C.swap (f k), fun _ => C.countable _, fun _ => C.disjoint _,
    fun _ _ n => C.pairwise (f.injective.ne n), fun _ => C.μ_pos _, fun _ => C.μ_le _, fun _ => C.packing _, fun _ => C.on_swap _⟩

def Agree (C' : CoinSiteAssignment Ω I) (J : Finset I) : Prop := C.μ = C'.μ ∧ ∀ k ∈ J, C.sites k = C'.sites k ∧ C.spare k = C'.spare k ∧ C.swap k = C'.swap k

def within (P : Class Ω) (S : Finset I) : Class Ω := C.cls S ⊓ P

def unit (S : Finset I) : ℝ := ∏ k ∈ S, C.μ k

omit [DecidableEq I] in
theorem unit_pos (S) : 0 < C.unit S := Finset.prod_pos fun k _ => C.μ_pos k

def size [Fintype I] (G : Cx Ω (Finset I)) : ℝ := ∑ S, G.size S / C.unit S

omit [DecidableEq I] in
theorem size_nonneg [Fintype I] (G) : 0 ≤ C.size G := Finset.sum_nonneg fun S _ => div_nonneg (G.size_nonneg S) (C.unit_pos S).le

end CoinSiteAssignment
end SteinbergForms.Descent
