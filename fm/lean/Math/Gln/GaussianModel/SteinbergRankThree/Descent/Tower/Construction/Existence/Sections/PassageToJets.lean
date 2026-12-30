import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Sections.ConditionCount
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Existence.Sections.ConditionCount

namespace RankTwoForms.Hybrid.Factor₃
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Nagata Finset SubsystemClass
variable {A : Multi} {n : ℕ} {α : Type} {K : Fin n → Ground} {O : ∀ j, Origin₃ (K j)} {z : ∀ j, α → Centre (K j) (A.ground j)} {B : Ball} {l : α → ℕ} {R C k m : ℕ}
  {u : ℕ → ℕ} {lam : ∀ j : Fin n, (A.S j).SystemClass₂} {M : ℝ} {S : Fin n → Set Site} (Φ : ∀ j, Factor₃ (O j) (z j) B l R u (lam j) M C k m (S j))

theorem share_le_jets (d : Pairwise fun i j => Disjoint (S i) (S j)) {Y : ℕ → (MultiSurfaceFunctions n A.k).Sub Unit} (c : ∀ᶠ i in 𝒩, (A.var n).const (Y i))
    (le : ∀ i, Y i ≤ source Φ i) (o : ∀ j i, On ((Φ j).probe i)ᶜ (Y i)) :
    ∀ᶠ i in 𝒩, (subsystemClassMk (Y i) (source Φ i) (kernel Φ i)).share ≤ (subsystemClassMk (valueIntersection Φ i ⊓ Y i) (valueIntersection Φ i ⊓ source Φ i) (jets Φ i)).share + n / k := by
  let P (t : Finset (Fin n)) (i) := t.inf fun j => Fun.value A.k j ((Φ j).Q i)
  let H (t : Finset (Fin n)) (i j) := Fun.value A.k j (if j ∈ t then (Φ j).A' i else (Φ j).A i)
  suffices ∀ t, ∀ᶠ i in 𝒩, (subsystemClassMk (Y i) (source Φ i) (kernel Φ i)).share ≤ (subsystemClassMk (P t i ⊓ Y i) (P t i ⊓ source Φ i) (univ.sup (H t i))).share + #t / k by
    simpa only [H, mem_univ, ite_true, card_univ, Fintype.card_fin] using! this univ
  intro t
  induction t using Finset.induction with
  | empty => simp [P, H, kernel]
  | insert j t new h =>
    obtain ⟨σ, slice, other⟩ := A.exists_slice j
    let D (i) := P t i ⊓ (univ.erase j).inf fun j => Fun.value A.k j ((Φ j).N i)
    let E (i) := (univ.erase j).sup (H t i)
    let Good (X : (MultiSurfaceFunctions n A.k).Sub Unit) := A.field n X ∧ σ X = Fun.const _ X ∧ On (S j)ᶜ X
    have inf (X) (x : Good X) (Y) (y : Good Y) : Good (X ⊓ Y) := ⟨Class.inf _ x.1 y.1, by simp [PHom.map_inf _ x.1 y.1, x.2, y.2], Class.inf _ x.2.2 y.2.2⟩
    have sup (X) (x : Good X) (Y) (y : Good Y) : Good (X ⊔ Y) := ⟨Class.sup _ x.1 y.1, by simp [PHom.map_sup _ x.1 y.1, x.2, y.2], Class.sup _ x.2.2 y.2.2⟩
    have top : Good ⊤ := ⟨Class.top _, by simp, Class.top _⟩
    have val {a : Fin n} {X} (ne : a ≠ j) (x : (A.S a).V.field X) (o : On (S a) X) : Good (Fun.value A.k a X) :=
      ⟨Multi.field_value x, other ne x, SitedFieldEmbedding.on _ (On.compl o (d ne.symm))⟩
    have gD {i} (f : Fine Φ i) : Good (D i) := inf _ (inf_induction top inf fun a m => val (ne_of_mem_of_not_mem m new) ((A.S a).V.le ((Φ a).const_Q i)) ((Φ a).on_source i).2.2) _
      (inf_induction top inf fun a m => val (ne_of_mem_erase m) ((A.S a).V.le (f.N a)) ((Φ a).on_source i).1)
    have gE {i} (f : Fine Φ i) : Good (E i) := sup_induction ⟨Class.bot _, by simp, Class.bot _⟩ sup fun a m => by
      simp only [H]; split_ifs
      exacts [val (ne_of_mem_erase m) (Sys.over_sys.1 (f.after a)).2.1 ((Φ a).on_A' i), val (ne_of_mem_erase m) (Sys.over_sys.1 (f.before a)).2.1 ((Φ a).on_source i).2.1]
    have e₁ (i) : P t i ⊓ source Φ i = Fun.value A.k j ((Φ j).N i) ⊓ D i := by rw [source, ← insert_erase (mem_univ j), inf_insert, inf_left_comm]
    have e₂ (i) : univ.sup (H t i) = Fun.value A.k j ((Φ j).A i) ⊔ E i := by rw [← insert_erase (mem_univ j), sup_insert]; simp only [H, new, ite_false, E]
    have e₃ (i) : univ.sup (H (insert j t) i) = Fun.value A.k j ((Φ j).A' i) ⊔ E i := by
      rw [← insert_erase (mem_univ j), sup_insert]
      exact congr($(by simp [H]) ⊔ $(sup_congr rfl fun a m => by simp [H, ne_of_mem_erase m]))
    obtain pos | zero := (hyperfilter ℕ).em fun i => 0 < exc (D i) (E i)
    swap
    · filter_upwards [h, zero, fine Φ] with i h zero f
      rw [share_subsys (P t i ⊓ _), e₁, e₂, excess_inf_sup_of_on_compl₂ (SitedFieldEmbedding.on _ ((Φ j).on_source i).1) (SitedFieldEmbedding.on _ ((Φ j).on_source i).2.1) (gD f).2.2 (gE f).2.2,
        (not_lt.1 zero).antisymm (exc_nonneg ..), mul_zero, div_zero] at h
      exact h.trans (add_le_add (share_nonneg _) (by gcongr; simp))
    have const (X : (MultiSurfaceFunctions n A.k).Sub Unit) : ((A.upow (Fun.tuples n)).S j).V.const (Fun.const _ X) := by rw [Surf.const_eq]; exact ⟨X, trivial, rfl⟩
    have cY : ∀ᶠ i in 𝒩, ∃ X, MultiSurfaceFunctions.const n A.k X = P t i ⊓ Y i := c.mono fun i c => by
      obtain ⟨X, -, e⟩ := A.var_const n ▸ Class.inf _ (Class.finsetInf (s := t) _ fun a _ => A.const_value ((Φ a).const_Q i)) c
      exact ⟨X, e⟩
    have next := (Φ j).survives ((A.diag (Fun.tuples n)).ground j) (fun i => σ (P t i ⊓ Y i)) (fun i => σ (D i)) (fun i => σ (E i)) <| by
      filter_upwards [pos, fine Φ, cY] with i pos f ⟨X, e⟩
      have y : A.field n (P t i ⊓ Y i) := e ▸ Multi.field_const X
      have x := (A.S j).V.le (f.N j)
      have l := σ.mono y (Class.inf _ (Multi.field_value x) (gD f).1) ((inf_le_inf_left _ (le i)).trans (e₁ i).le)
      rw [PHom.map_inf _ (Multi.field_value x) (gD f).1, slice.same x] at l
      refine ⟨by rw [← e, slice.const]; exact const _, (gD f).2.1 ▸ const _, (gE f).2.1 ▸ const _, σ.on y (Class.inf _ ?_ (o j i)), σ.on (gD f).1 (gD f).2.2,
        σ.on (gE f).1 (gE f).2.2, l, by simpa [(gD f).2.1, (gE f).2.1]⟩
      exact Class.finsetInf _ fun a m => SitedFieldEmbedding.on _ (On.compl ((Φ a).on_source i).2.2 ((d (ne_of_mem_of_not_mem m new).symm).mono_left ((Φ j).testSites_subset i)))
    have share {X N H : (MultiSurfaceFunctions n A.k).Sub Unit} (x : A.field n X) (y : A.field n N) (z : A.field n H) : (subsystemClassMk X N H).share = (subsystemClassMk (σ X) (σ N) (σ H)).share := by
      simp only [share_subsys, σ.exc_apply_apply x z, σ.exc_apply_apply y z]
    filter_upwards [h, next, fine Φ, cY] with i h next f ⟨X, e⟩
    have y : A.field n (P t i ⊓ Y i) := e ▸ Multi.field_const X
    have x := (A.S j).V.le (f.N j)
    have q := (A.S j).V.le ((Φ j).const_Q i)
    have a := (Sys.over_sys.1 (f.before j)).2.1
    have b := (Sys.over_sys.1 (f.after j)).2.1
    have v {X : (Fun A.k).Sub Unit} := Multi.field_value (j := j) (Y := X)
    have s := Class.inf _ (v x) (gD f).1
    rw [e₁, e₂, share y s (Class.sup _ (v a) (gE f).1), PHom.map_inf _ (v x) (gD f).1, PHom.map_sup _ (v a) (gE f).1, slice.same x, slice.same a] at h
    rw [e₃, show P (insert j t) i = _ ⊓ P t i from inf_insert, inf_assoc, inf_assoc, e₁, share (Class.inf _ (v q) y) (Class.inf _ (v q) s) (Class.sup _ (v b) (gE f).1),
      PHom.map_inf _ (v q) y, PHom.map_inf _ (v q) s, PHom.map_inf _ (v x) (gD f).1, PHom.map_sup _ (v b) (gE f).1, slice.same x, slice.same b, slice.same q,
      card_insert_of_notMem new, Nat.cast_succ, add_div]
    simp only [Hom.map_inf, inf_assoc, Multi.Hom.ground_emb] at next
    linarith

end RankTwoForms.Hybrid.Factor₃
