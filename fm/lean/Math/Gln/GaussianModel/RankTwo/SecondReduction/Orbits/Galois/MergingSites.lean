import Gln.GaussianModel.MaassForms.RemoteFields.Field.FactorExchange
import Gln.GaussianModel.MaassForms.RichFields.SubfieldConstants
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
import Gln.GaussianModel.Foundations.Galois.Quotient

noncomputable section
namespace RankTwoForms.Merge
open GaussianFoundations GaussianFoundations.Galois Maass Filter Lin.Sub Equiv Set

variable {L : Lin} {ι : Type} [Finite ι] {S R : Set Site}

def split : Site ≃ Site × ℕ := (Cardinal.eq.1 (by simp)).some

def block (s : Site) : Site := (split s).1

def first (s : Site) : Site := split.symm (s, 0)

def blocks (g : Perm Site) : Perm Site := split.trans ((g.prodCongr (.refl ℕ)).trans split.symm)

@[simp] theorem block_blocks (g s) : block (blocks g s) = g (block s) := by simp [block, blocks]

theorem blocks_fix {g : Perm Site} {s} (h : g (block s) = block s) : blocks g s = s :=
  split.symm_apply_eq.2 (Prod.ext h rfl)

theorem countable_blocks (c : S.Countable) : (block ⁻¹' S).Countable :=
  ((c.prod (countable_univ (α := ℕ))).preimage split.injective).mono fun s (h : block s ∈ S) => (⟨h, trivial⟩ : split s ∈ S ×ˢ univ)

section
variable [Sited L] {X : L.Sub ι}

theorem exists_first (c : S.Countable) : ∃ g : Perm Site, ∀ s ∈ S, g s = first s :=
  Site.exists_extend c fun _ _ _ _ h => by simpa [first] using h

theorem exists_spread (X : L.Sub ι) : ∃ Y, ∀ {S} {g : Perm Site}, On S X → (∀ s ∈ S, g s = first s) → Y = perm g X := by
  obtain ⟨T, c, o⟩ := exists_on X
  obtain ⟨h, e⟩ := exists_first c
  exact ⟨perm h X, fun o' e' => On.congr (On.inter o o') fun s m => (e s m.1).trans (e' s m.2).symm⟩

def spread : Emb L L where
  toHom := .mk' (fun X => (exists_spread X).choose)
    (fun X Y => by
      obtain ⟨S, c, x, y⟩ := Site.exists_large ((eventually_on X).and (eventually_on Y))
      obtain ⟨g, e⟩ := exists_first c
      rw [(exists_spread X).choose_spec x e, (exists_spread Y).choose_spec y e, (exists_spread _).choose_spec (Class.inf _ x y) e, Hom.map_inf])
    (fun f X => by
      obtain ⟨S, c, x⟩ := exists_on X
      obtain ⟨g, e⟩ := exists_first c
      rw [(exists_spread X).choose_spec x e, (exists_spread _).choose_spec (Class.map _ x) e, Hom.map_map])
    fun f X => by
      obtain ⟨S, c, x⟩ := exists_on X
      obtain ⟨g, e⟩ := exists_first c
      rw [(exists_spread X).choose_spec x e, (exists_spread _).choose_spec (Class.comap _ x) e, Hom.map_comap]
  rk_eq X := by
    obtain ⟨S, c, x⟩ := exists_on X
    obtain ⟨g, e⟩ := exists_first c
    exact (congrArg rk ((exists_spread X).choose_spec x e)).trans ((perm g).rk_eq X)

theorem spread_eq {g : Perm Site} (o : On S X) (e : ∀ s ∈ S, g s = first s) : spread X = perm g X := (exists_spread X).choose_spec o e

theorem exists_eq_spread (X : L.Sub ι) : ∃ g, spread X = perm g X :=
  have ⟨_, c, o⟩ := exists_on X; (exists_first c).imp fun _ => spread_eq o

theorem spread_perm (g) (X : L.Sub ι) : spread (perm g X) = perm (blocks g) (spread X) := by
  obtain ⟨S, c, o⟩ := exists_on X
  obtain ⟨h, e⟩ := exists_first (c.union (c.image g))
  rw [spread_eq (On.inl o) e, spread_eq (On.inr (On.image o g)) e, ← perm_mul, ← perm_mul]
  exact On.congr o fun s m => by simp [e s (.inl m), e _ (.inr ⟨s, m, rfl⟩), blocks, first]

theorem on_blocks : On (block ⁻¹' S) X ↔ ∃ T ⊆ S, T.Countable ∧ ∀ g : Perm Site, (∀ s ∈ T, g s = s) → perm (blocks g) X = X := by
  refine ⟨fun ⟨T, l, c, e⟩ => ⟨_, image_subset_iff.2 l, c.image _, fun g h => e _ fun s m => blocks_fix (h _ ⟨s, m, rfl⟩)⟩, fun ⟨T, l, c, e⟩ => ?_⟩
  obtain ⟨U, u, o⟩ := exists_on X
  obtain ⟨g, f, d⟩ := exists_copy c ((u.image block).mono (sdiff_subset (t := T))) (u.image block) disjoint_sdiff_right
  refine On.mono (On.inter o (on_perm.1 ((e g f).symm ▸ o))) fun s m => l (by_contra fun n => ?_)
  exact disjoint_left.1 d ⟨_, m.2, block_blocks g s⟩ ⟨_, ⟨⟨s, m.1, rfl⟩, n⟩, rfl⟩

theorem perm_blocks_one (X : L.Sub ι) : perm (blocks 1) X = X := On.fixed (on_univ X) fun _ _ => blocks_fix rfl

theorem perm_blocks_mul (g h) (X : L.Sub ι) : perm (blocks (g * h)) X = perm (blocks g) (perm (blocks h) X) :=
  (On.congr (on_univ X) fun _ _ => by simp [blocks, Prod.map]).trans (perm_mul ..)

theorem exists_blocks (X : L.Sub ι) : ∃ T : Set Site, T.Countable ∧ ∀ g : Perm Site, (∀ s ∈ T, g s = s) → perm (blocks g) X = X :=
  ((on_blocks (S := univ)).1 (on_univ X)).imp fun _ => And.right

end

def Merged (L : Lin) : Lin := L

instance [Ranked L] : Ranked (Merged L) := ‹Ranked L›

instance [Sited L] : Sited (Merged L) where
  perm g := perm (L := L) (blocks g)
  perm_one X := perm_blocks_one (L := L) X
  perm_mul g h X := perm_blocks_mul (L := L) g h X
  exists_fixed X := exists_blocks (L := L) X

theorem on_merged [Sited L] {X : L.Sub ι} : On (L := Merged L) S X ↔ On (block ⁻¹' S) X := (on_blocks (L := L) (X := X)).symm

variable [w : World L]

instance : World (Merged L) where
  toDegrees := w.toDegrees
  complete := w.complete
  rk_tens x y := Tensor.rk_tens (L := L) (on_merged.1 x) (on_merged.1 y)
  bdl_perm _ := w.bdl_perm _
  ht_perm _ := w.ht_perm _
  vol_perm _ := w.vol_perm _
  exists_packing := w.exists_packing
  deg_tens D E _ _ _ x y := w.deg_tens D E (on_merged.1 x) (on_merged.1 y)
  slopes_tens D E _ _ _ _ _ x x' y y' := w.slopes_tens D E (on_merged.1 x) (on_merged.1 x') (on_merged.1 y) (on_merged.1 y')

theorem bdl_perm_iff_bdl (g) {X : L.Sub ι} : Bdl (perm g X) ↔ Bdl X := ⟨fun h => by simpa using w.bdl_perm g⁻¹ h, w.bdl_perm g⟩

variable (L) in
def ext : Ext L (Merged L) where
  toEmb := spread (L := L)
  bdl_iff {_ _ X} := have ⟨g, e⟩ := exists_eq_spread X; show Bdl (spread X) ↔ _ from e ▸ bdl_perm_iff_bdl g
  ht_eq {_ _ X} b := have ⟨g, e⟩ := exists_eq_spread X; show ht (spread X) = _ from e ▸ w.ht_perm g b
  div := LinearMap.id
  div_sup _ _ := rfl
  divisorDegree_div _ := rfl
  vol_eq D X := have ⟨g, e⟩ := exists_eq_spread X; show vol D (spread X) = _ from e ▸ w.vol_perm g D X
  map_perm := spread_perm

theorem keeps : (ext L).Keeps := fun ι _ D x a m Y Z _ h => by
  obtain ⟨S, c, y, z⟩ := Site.exists_large ((eventually_on Y).and (eventually_on Z))
  obtain ⟨g, e⟩ := exists_first c
  change Limit.Bound (L := L) D x a (spread Y) (spread Z) m
  rw [spread_eq y e, spread_eq z e]
  intro X b
  obtain ⟨X, rfl⟩ : ∃ X', perm g X' = X := ⟨_, perm_perm_inv g X⟩
  rw [bdl_perm_iff_bdl] at b
  simpa only [deg, w.vol_perm, w.ht_perm g b, Emb.rk_eq, Emb.excess_hom_eq] using h X b

theorem exists_perm_image_subset_block_preimage (r : R.Countable) (c : S.Countable) {t : Site} (n : t ∉ R) :
    ∃ k : Perm Site, (∀ s ∈ block ⁻¹' R, k s = s) ∧ k '' S ⊆ block ⁻¹' insert t R := by
  obtain ⟨f, i⟩ := Set.countable_iff_exists_injOn.1 c
  obtain ⟨j, e⟩ := Site.exists_extend c (f := fun s => split.symm (t, f s)) fun _ a _ b h => i a b (by simpa using h)
  have e s (m : s ∈ S) : block (j s) = t := by simp [e s m, block]
  obtain ⟨k, a, b⟩ := Site.exists_glue₂ (countable_blocks r) (c.mono (sdiff_subset (t := block ⁻¹' R))) 1 j disjoint_sdiff_right
    (disjoint_right.2 (by rintro _ ⟨s, m, rfl⟩; simpa [e s m.1]))
  refine ⟨k, a, image_subset_iff.2 fun s m => ?_⟩
  by_cases h : block s ∈ R
  exacts [by simp [a s h, h], by simp [b s ⟨m, h⟩, e s m]]

end RankTwoForms.Merge

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Filter Lin.Sub Equiv Merge

theorem _root_.GaussianFoundations.Class.turn {L : Lin} {ι : Type} [Finite ι] (P : Class L) {Θ} {X : L.Sub ι} (t : P Θ) (x : P X) : P (turn Θ X) := by
  unfold Galois.turn pack packAlong; in_class

theorem _root_.GaussianFoundations.PHom.map_turn {L L' : Lin} {ι : Type} [Finite ι] {P : Class L} (φ : PHom P L') {Θ} {X : L.Sub ι} (t : P Θ) (x : P X) :
    φ (turn Θ X) = turn (φ Θ) (φ X) := by
  have m (f : ι → Mat ((ι × Unit) ⊕ ι) _) (i) : P (Lin.Sub.comap (f i) Θ) := P.comap t
  have y : P ((X.left Unit).comap (.fst : Mat (_ ⊕ ι) _)) := P.comap (P.left x)
  rw [Galois.turn, pack, packAlong, φ.map_map _ (P.inf (P.inter (m _)) y), φ.map_inf (P.inter (m _)) y, φ.map_inter (m _), φ.map_comap _ (P.left x), φ.map_left x]
  simp only [φ.map_comap _ t]; rfl

theorem exists_merge {L : Lin} [World L] [HasCopies L] {I : Type*} [Countable I] {s : I → Type} [∀ i, Finite (s i)] (X : ∀ i, L.Sub (s i))
    {R : Set Site} (r : R.Countable) {t : Site} (n : t ∉ R) :
    ∃ Θ, Neutral Θ ∧ On Rᶜ Θ ∧ IsPacking Θ ∧ ∀ i, On (insert t R) (turn Θ (X i)) := by
  obtain ⟨S, c, o⟩ := exists_on_family fun i => spread (X i)
  obtain ⟨k, f, l⟩ := exists_perm_image_subset_block_preimage r c n
  cases isEmpty_or_nonempty I
  · exact (Remote.exists_exact_swap 1 r (fun _ _ => rfl) fun _ => (⊤ : L.Sub Unit)).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, isEmptyElim⟩
  obtain ⟨e, onto⟩ := exists_surjective_nat I
  obtain ⟨Θ, nΘ, oΘ, p, h⟩ := Remote.exists_exact_swap k (countable_blocks r) f fun n => spread (X (e n))
  have := (Merge.ext L).neBot_copies keeps fun g R r f _ _ X ε pos => by
    obtain ⟨θ, G, Y, a, b, h⟩ := HasCopies.swaps (L := L) (blocks g) _ (countable_blocks r) (fun _ m => blocks_fix (f _ m)) X ε pos
    exact ⟨θ, G, Y, a, on_merged.2 b, h⟩
  obtain ⟨c, d, x⟩ := (((Merge.ext L).eventually_dom Θ).and (eventually_countable_forall.2 fun i =>
    ((Merge.ext L).eventually_dom (Merge.ext L (X i))).and ((Merge.ext L).eventually_fix (X i)))).exists
  let F : SubField (Merged L) := ⟨c.dom, c.closed, c.dom_perm⟩
  let σ : PartialFieldEmb F L := ⟨c.emb, c.map_perm⟩
  refine ⟨σ Θ, c.neutral d nΘ, σ.on d (on_merged.2 oΘ), ?_, onto.forall.2 fun n => ?_⟩
  · obtain ⟨Y, rfl⟩ := F.exists_incl d
    exact (SubField.isPacking_of_emb F.incl p).hom σ.toSitedFieldEmbedding.toHom
  · have := σ.on (F.turn d (x (e n)).1) (on_merged.2 ((h n).symm ▸ On.mono (On.image (o _) k) l))
    rw [← (x (e n)).2]; exact c.emb.map_turn d (x (e n)).1 ▸ this

end RankTwoForms
