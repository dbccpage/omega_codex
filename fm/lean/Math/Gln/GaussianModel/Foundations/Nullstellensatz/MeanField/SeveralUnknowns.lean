import Gln.GaussianModel.Foundations.Nullstellensatz.Spins.Basic
import Gln.GaussianModel.Foundations.Statement.Nullstellensatz.ClosedSystems

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Mean
open Galois Set Filter Topology Equiv Lin.Sub

variable {K L : Lin} [Tensor K] [Tensor L] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {S T B : Set Site} {X X' : L.Sub ι}

def Reach (B : Set Site) (X X' : L.Sub ι) : Prop := ∀ Z, On Bᶜ Z → X ≤ Z → X' ≤ Z

theorem on_of_le_perm (c : T.Countable) (h : ∀ g : Perm Site, (∀ s ∈ T, g s = s) → X ≤ perm g X) : On T X :=
  (on_iff c).2 fun g f => (h g f).antisymm' (by simpa using (perm g).mono (h g⁻¹ fun s m => g.symm_apply_eq.2 (f s m).symm))

theorem on_compl_perm {g : Perm Site} (o : On Bᶜ X) (f : ∀ s ∈ B, g s = s) : On Bᶜ (perm g X) := by
  have := On.image o g; rwa [g.image_compl, Site.image_of_fix f] at this

theorem exists_hull [Complete K] (j : SitedFieldEmbedding K L) (c : T.Countable) (o : On T X) (l : B ⊆ T) :
    ∃ H, On (T \ B) H ∧ X ≤ j H ∧ ∀ Z, On Bᶜ Z → X ≤ j Z → H ≤ Z := by
  obtain ⟨H, p, h⟩ : ∃ H, IsLeast {Z | On Bᶜ Z ∧ X ≤ j Z} H := ⟨Flag.glb fun Z : {Z // On Bᶜ Z ∧ X ≤ j Z} => Z.1,
    ((On.closed _ _).inter (isClosed_le continuous_const j.continuous)).mem_of_tendsto (Flag.tendsto_finset_inf_glb _) (.of_forall fun _ =>
      ⟨Class.finsetInf (On Bᶜ) fun Z _ => Z.2.1, by simp +contextual⟩), fun Z m => Flag.glb_le Subtype.val ⟨Z, m⟩⟩
  exact ⟨H, On.inter (on_of_le_perm c fun g f => h ⟨on_compl_perm p.1 fun s m => f s (l m), by simpa [On.fixed o f] using (perm g).mono p.2⟩) p.1,
    p.2, fun Z a b => h ⟨a, b⟩⟩

theorem Reach.product [Complete L] (h : Reach B X X') {t : L.Sub ι → L.Sub κ → L.Sub μ} (p : IsProduct Indep t) {A}
    (c : Continuous (t · A)) (e : ∀ g X, perm g (t X A) = t (perm g X) (perm g A)) (o : On T X) (a : On Tᶜ A) (l : B ⊆ T) : Reach B (t X A) (t X' A) := by
  intro Z z le
  obtain ⟨U, lU, cU, a⟩ := On.exists_countable a; obtain ⟨V, lV, cV, z⟩ := On.exists_countable z
  obtain ⟨M, m, k⟩ : ∃ M, IsGreatest {Y | On Uᶜ Y ∧ t Y A ≤ Z} M := ⟨Flag.lub fun Y : {Y // On Uᶜ Y ∧ t Y A ≤ Z} => Y.1,
    ((On.closed _ _).inter (isClosed_le c continuous_const)).mem_of_tendsto (Flag.tendsto_lub _) (.of_forall fun _ =>
      ⟨Class.finsetSup (On Uᶜ) fun Y _ => Y.2.1, (p.finsetSup fun Y _ => (On.indep_compl a Y.2.1).symm).trans_le (Finset.sup_le fun Y _ => Y.2.2)⟩),
    fun Y m => Flag.le_lub Subtype.val ⟨Y, m⟩⟩
  refine (p.mono (h M (On.mono (on_of_le_perm (cU.union cV) fun g f => ?_) (union_subset (lU.trans (compl_subset_compl.2 l)) lV))
    (k ⟨On.mono o (subset_compl_comm.1 lU), le⟩)) le_rfl).trans m.2
  replace f s m : g⁻¹ s = s := g.symm_apply_eq.2 (f s m).symm
  have := (perm g⁻¹).mono m.2
  rw [e, On.fixed (On.inl a) f, On.fixed (On.inr z) f] at this
  simpa using (perm g).mono (k ⟨on_compl_perm m.1 fun s m => f s (.inl m), this⟩)

theorem isProduct_flip : IsProduct Indep fun (X : L.Sub ι) (A : L.Sub κ) => A.tens X := by
  convert (isProduct_tens (L := L) (ι := κ) (κ := ι)).flip using 3; exact indep_comm

theorem tens_unpack_le {Φ : L.Sub (ι ⊕ Unit)} (h : IsPacking Φ) {A : L.Sub κ} {Y} (i : Indep A Φ) (i' : Indep A Y) (f : Mat ι μ) (Z) :
    A.tens ((unpack Φ Y).map f) ≤ Z ↔ A ⊓ Y.pow κ ≤ pack (packAlong κ Φ) (Z.comap (f.right κ)) := by
  have e := h.pack_tens i (unpack Φ Y)
  rw [h.packs.pack_unpack] at e
  rw [tens_map (Indep.symm ((Apart A).unpack i.symm i'.symm)), map_le_iff, ← (h.along κ).gc.le_iff_le, ← e, (h.along κ).unpack_pack, inf_eq_left.2]
  exact fun x m => mem_pow.2 fun p => mem_pow.1 (h.packs.unpack_le Y ((mem_tens.1 m).2 p.1)) p.2

variable {J : Type} {α : J → Type} [∀ a, Finite (α a)] (P : Spins) {X X' X'' : ∀ a, L.Sub (α a)}

theorem on_word (o : ∀ a, On (P.sites {0}) (X a)) : ∀ w, On (P.sites (Iio w.length)) (P.word X w)
  | [] => Class.top _
  | a :: w => Class.tens _ (P.on_mono (on_word o w)) (P.on_mono (P.on_copy (o a) _))

theorem exists_packed {Φ : K.Sub (ι ⊕ Unit)} (h : IsPacking Φ) (o : On (P.sites {0}) Φ) (f : ∀ a, Mat ι (α a)) (w : List J) (Z) :
    ∃ Z', ∀ (E : Extension K) Y U, On (P.sites {0}) Y → On (P.sites (Iio w.length))ᶜ U →
      (P.word (fun a => (unpack (E.j Φ) Y).map (f a)) w ⊓ pow _ U ≤ E.j Z ↔ P.power Y w.length ⊓ U ≤ E.j Z') := by
  induction w with
  | nil => exact ⟨Z, fun E Y U _ _ => by rw [show pow (WordIndex α []) U = U from SetLike.ext fun x => mem_pow.trans (Unique.forall_iff (α := Unit))]; rfl⟩
  | cons a w ih =>
    refine (ih (pack (packAlong _ (P.copy w.length Φ)) (Z.comap ((f a).right _)))).imp fun Z' ih E Y U y u => ?_
    have t := on_word P (fun a => Class.map _ (f := f a) (Class.unpack _ (E.j.on o) y)) w
    have i {κ : Type} [Finite κ] {V : E.Ω.Sub κ} (v : On (P.sites {0}) V) := (On.indep_compl (P.on_copy v w.length)
      (Class.inf _ (P.on_compl t) (Class.pow _ (P.off_mono u)))).symm
    rw [List.length_cons, P.power_succ, inf_assoc, ← ih E Y _ y (Class.inf _ (P.on_compl (P.on_copy y _)) (P.off_mono u))]
    convert tens_unpack_le ((h.hom E.j.toHom).perm _) (i (E.j.on o)) (i y) (f a) (E.j Z) using 2
    · rw [Spins.word, Hom.map_map, Hom.map_unpack]; ext; simp only [Lin.Sub.mem_inf, mem_tens, Lin.Sub.mem_pow, Prod.forall]
      exact ⟨fun h => ⟨fun k => ⟨h.1.1 k, (h.2 · k)⟩, h.1.2⟩, fun h => ⟨⟨(h.1 · |>.1), h.2⟩, fun i k => (h.1 k).2 i⟩⟩
    · ext; simp only [Lin.Sub.mem_inf, Lin.Sub.mem_pow, forall_and]; tauto
    · simp

theorem reach_word [Complete L] {X : ∀ a, K.Sub (α a)} {B : J → Set Site} (l : ∀ a, B a ⊆ P.sites {0}) (o : ∀ a, On (P.sites {0} \ B a) (X a))
    (o' : ∀ a, On (P.sites {0}) (X' a)) (o'' : ∀ a, On (P.sites {0}) (X'' a)) (h : ∀ a, Reach (B a) (X'' a) (X' a)) (w) :
    ∃ R ⊆ P.sites (Iio w.length), On Rᶜ (P.word X w) ∧ Reach R (P.word X'' w) (P.word X' w) := by
  induction w with
  | nil => exact ⟨∅, empty_subset _, Class.top _, fun _ _ => id⟩
  | cons a w ih =>
    obtain ⟨R, r, x, ih⟩ := ih
    have o₀ a := On.mono (o a) sdiff_subset
    have b : P.move (swap 0 w.length) '' B a ⊆ P.sites {w.length} := (image_mono (l a)).trans (by simp only [P.image_move, image_singleton, swap_apply_left]; rfl)
    have k : Reach (P.move (swap 0 w.length) '' B a) (P.copy w.length (X'' a)) (P.copy w.length (X' a)) := fun Z => by
      rw [← perm_perm_inv (P.move (swap 0 w.length)) Z, ← Equiv.image_compl, on_image_perm, Emb.le_iff, Emb.le_iff]; exact h a _
    refine ⟨_, union_subset (r.trans (P.sites_mono (by grind))) (b.trans (P.sites_mono (by grind))), ?_, fun Z z le => ?_⟩
    · rw [compl_union]
      refine On.inter (Class.tens _ x (On.mono (P.on_compl (P.on_copy (o₀ a) _)) (compl_subset_compl.2 r)))
        (Class.tens _ (On.mono (P.on_compl (on_word P o₀ w)) (compl_subset_compl.2 b)) ?_)
      rw [← Equiv.image_compl, on_image_perm]; exact On.mono (o a) inter_subset_right
    refine k.product isProduct_flip (by fun_prop) (by simp)
      (P.on_copy (o'' a) _) (P.on_compl (on_word P o' w)) b Z (On.mono z (compl_subset_compl.2 subset_union_right)) ?_
    exact ih.product isProduct_tens (by fun_prop) (by simp) (on_word P o'' w) (P.on_compl (P.on_copy (o'' a) _)) r Z
      (On.mono z (compl_subset_compl.2 subset_union_left)) le

theorem exists_conj_word {P' : Spins} (l : P.sites {0} ⊆ P'.sites {0}) : ∃ g, ∀ {L : Lin} [Tensor L] {X : ∀ a, L.Sub (α a)},
    (∀ a, On (P.sites {0}) (X a)) → ∀ w, perm g (P.word X w) = P'.word X w := by
  obtain ⟨g, -, e⟩ := (P.copies.mono (empty_subset _) le_rfl).exists_perm (P'.copies.mono (empty_subset _) l) countable_empty (P.countable_sites _)
  refine ⟨g, fun o w => ?_⟩
  induction w with
  | nil => exact Lax.map_top _
  | cons a w ih => exact (perm_tens ..).trans (congrArg₂ _ ih (e _ (On.inr (o a))))

end GaussianFoundations.Nullstellensatz.Mean
