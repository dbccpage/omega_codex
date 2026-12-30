import Gln.GaussianModel.MaassForms.Variety.Systems
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
import Gln.GaussianModel.MaassForms.RichFields.Complement

noncomputable section
namespace SteinbergForms.Twigs
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset

variable {Ω : Lin} [Tensor Ω] {ι : Type*} {κ : Type} [Finite κ] {U R : Set Site} {A A' X X' Y : Ω.Sub κ} {N N' Z Z' : Ω.Sub Unit} {k : SubField Ω}
  {V e : ℝ}

theorem exists_perm_into {W : Set Site} (u : U.Countable) (w : W.Countable) (r : (R \ U).Infinite) :
    ∃ g : Equiv.Perm Site, (∀ s ∈ U, g s = s) ∧ g '' W ⊆ U ∪ R := by
  classical
  obtain ⟨c, i⟩ := Set.countable_iff_exists_injOn.1 w
  let n := r.natEmbedding
  obtain ⟨g, e⟩ := Site.exists_extend (u.union w) (f := fun s => if s ∈ U then s else n (c s)) fun a p b q h => by
    by_cases x : a ∈ U <;> by_cases y : b ∈ U <;> simp only [x, y, ↓reduceIte] at h
    exacts [h, ((n _).2.2 (h ▸ x)).elim, ((n _).2.2 (h ▸ y)).elim, i (p.resolve_left x) (q.resolve_left y) (n.injective (Subtype.ext h))]
  refine ⟨g, fun s m => by simp [e s (.inl m), m], Set.image_subset_iff.2 fun s m => ?_⟩
  rw [Set.mem_preimage, e s (.inr m)]
  split
  exacts [.inl ‹_›, .inr (n _).2.1]

omit [Tensor Ω] in
@[simp] theorem pow_unit (Q : Ω.Sub Unit) : Q.pow Unit = Q := by ext; simp

theorem excess_inf_eq_of_le₂ (l : Y ≤ X) : exc Y (A ⊓ X) = exc Y A := by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_comm A, ← inf_assoc, inf_eq_left.2 l]

theorem excess_finsetSup_le₂ (s : Finset ι) (A : ι → Ω.Sub κ) (X) : exc (s.sup A) X ≤ ∑ i ∈ s, exc (A i) X := by
  induction s using Finset.cons_induction with
  | empty => simp [exc]
  | cons i s m h => grw [sup_cons, sum_cons, excess_sup_le₂, h]

theorem excess_inf_left₄ (n : On U N) (z : On Uᶜ Z) (z' : On Uᶜ Z') : exc (N ⊓ Z) (N ⊓ Z') = rk N * exc Z Z' := by
  simpa using exc_inf_pow_eq_rk_mul (On.indep_compl n z) (On.indep_compl n z')

theorem excess_pow₄ (N Z : Ω.Sub Unit) : exc (N.pow κ) (Z.pow κ) = Nat.card κ * exc N Z := by simp only [exc, ← pow_sup, rk_pow, mul_sub]

theorem excess_sup_pow_le_add_mul (a : On Uᶜ A) (a' : On Uᶜ A') (n : On U N) (z : On U Z) (l : Y ≤ N.pow κ) :
    exc Y (A' ⊔ Z.pow κ) ≤ exc Y (A ⊔ Z.pow κ) + exc A A' * exc N Z := by
  have e (A : Ω.Sub κ) : exc Y (A ⊔ Z.pow κ) = exc Y (Z.pow κ ⊔ A ⊓ (N ⊔ Z).pow κ) := by
    rw [← sup_inf_assoc_of_le _ (by gcongr; simp), excess_inf_eq_of_le₂ (l.trans (by gcongr; simp)), sup_comm]
  grw [e, e, excess_triangle₄ Y (Z.pow κ ⊔ A ⊓ (N ⊔ Z).pow κ), exc_pow_sup_inf_pow (by sites) (by sites) (by sites) (by sites) le_sup_right]; rfl

theorem sup_pow_inf_le (a : On Uᶜ A) (n : On U N) (z : On U Z) : (A ⊔ Z.pow κ) ⊓ N.pow κ ≤ A ⊔ (Z ⊓ N).pow κ := by
  have p : (Z ⊓ N).pow κ = Z.pow κ ⊓ N.pow κ := by ext; simp [forall_and]
  have l : A ⊔ (Z ⊓ N).pow κ ≤ (A ⊔ Z.pow κ) ⊓ (A ⊔ N.pow κ) := p ▸ sup_inf_le
  rw [eq_of_le_of_rk_le l]
  · exact inf_le_inf_left _ le_sup_right
  have h := rk_sup_add_inf (A ⊔ Z.pow κ) (A ⊔ N.pow κ)
  rw [← sup_sup_distrib_left, ← pow_sup, rk_sup_pow (by sites), rk_sup_pow (by sites), rk_sup_pow (by sites)] at h
  rw [rk_sup_pow (by sites), eq_sub_of_add_eq' (rk_sup_add_inf Z N)]; linarith

section
variable {μ : Type} [Finite μ] {f : Ω.Map μ κ}

theorem excess_preimage₃ (B A) : exc B (f.preimage A) = exc (f.image B) A := by
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← f.image_inf_preimage, ← f.rk_exact B, ← f.rk_exact (B ⊓ f.preimage A), inf_assoc, inf_eq_right.2 (f.preimage_mono bot_le),
    add_sub_add_left_eq_sub]

theorem image_inf_pow {B} (i : Indep f.graph Z) (j : Indep B Z) : f.image (B ⊓ Z.pow μ) = f.image B ⊓ Z.pow κ := by
  refine (eq_of_le_of_rk_le ?_ ?_).symm
  · rw [Lin.Map.image, relImage, ← map_inf_pow (by sites)]
    exact map_mono _ fun x ⟨⟨a, b⟩, c⟩ => ⟨⟨a, by simp_all⟩, b⟩
  have := f.rk_exact (B ⊓ Z.pow μ)
  rw [inf_right_comm, rk_inf_pow (by sites), rk_inf_pow j, ← f.rk_exact B] at this
  rw [rk_inf_pow (by sites)]; linarith

theorem image_pow_le (i : Indep f.graph Z) : f.image (Z.pow μ) ≤ Z.pow κ := by
  rw [← top_inf_eq (Z.pow μ), image_inf_pow i .top_left]; exact inf_le_right

theorem preimage_sup_pow (i : Indep f.graph Z) (j : Indep A Z) : f.preimage (A ⊔ Z.pow κ) = f.preimage A ⊔ Z.pow μ := by
  refine (eq_of_le_of_rk_le (sup_le (by gcongr; simp) (Lin.Map.image_le_iff.1 (le_sup_of_le_right (image_pow_le i)))) ?_).symm
  have := excess_sup_pow₂ (X := f.range) (by sites) j
  rw [exc, sup_assoc, sup_eq_right.2 (le_sup_right (a := A)), ← exc] at this
  rw [rk_sup_pow (by sites), f.rk_preimage, f.rk_preimage, this]; linarith

end

theorem excess_prod₂ {U : ι → Set Site} {N K : ι → Ω.Sub Unit} (d : Pairwise fun i j => Disjoint (U i) (U j)) (n : ∀ i, On (U i) (N i))
    (o : ∀ i, On (U i) (K i)) (s : Finset ι) : exc (s.inf N) (s.sup K) = ∏ i ∈ s, exc (N i) (K i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s m h =>
    rw [inf_cons, sup_cons, prod_cons, ← h, Maass.excess_inf_sup_of_on_compl₂ (n i) (o i)]
    exacts [Class.finsetInf _ fun j k => On.compl (n j) (d (ne_of_mem_of_not_mem k m).symm),
      Class.finsetSup _ fun j k => On.compl (o j) (d (ne_of_mem_of_not_mem k m).symm)]

def Bounds (k : SubField Ω) (N : Ω.Sub Unit) (X X' : Ω.Sub κ) (V e : ℝ) : Prop := ∀ Y, k Y → Y ≤ N.pow κ → exc Y X' ≤ V * (exc Y X + e)

namespace Bounds

theorem mono (h : Bounds k N X X' V e) (p : 0 ≤ V) {e'} (l : e ≤ e') : Bounds k N X X' V e' := fun Y y n => by grw [h Y y n, l]

protected theorem pow (h : Bounds k N Z Z' V e) (r : k.Rich) (κ : Type) [Finite κ] : Bounds k N (Z.pow κ) (Z'.pow κ) V (Nat.card κ * e) := by
  intro Y y l
  cases isEmpty_or_nonempty κ
  · obtain rfl : Y = ⊥ := rk_eq_zero.1 (le_antisymm (by simpa using rk_le_card Y) (rk_nonneg _))
    simp [exc]
  obtain ⟨Φ, p, c⟩ := r.packings κ
  obtain ⟨U, u, a, b, d, f⟩ := Site.exists_large ((eventually_on Y).and ((eventually_on N).and ((eventually_on Z).and (eventually_on Z'))))
  obtain ⟨g, o⟩ := exists_on_compl u Φ
  replace p := p.perm g; replace c := k.perm_mem g c
  generalize perm g Φ = Φ at *
  have e {Z} (z : On U Z) : exc (pack Φ Y) Z = exc Y (Z.pow κ) / Nat.card κ := by
    rw [← p.excess_pack_eq_div_card (by sites) (by sites), p.packs.pack_pow (by sites), pow_unit]
  have := h (pack Φ Y) (k.pack c y) (by grw [l, p.packs.pack_pow (by sites)])
  have z : (0 : ℝ) < Nat.card κ := Nat.cast_pos.2 Nat.card_pos
  rw [e d, e f, div_le_iff₀ z] at this
  exact this.trans_eq (by field_simp)

protected theorem left (h : Bounds k N X X' V e) (r : k.Rich) (n : Type) [Finite n] : Bounds k N (X.left n) (X'.left n) V (Nat.card n * e) := by
  intro Y y l
  cases isEmpty_or_nonempty n
  · obtain rfl : Y = ⊥ := rk_eq_zero.1 (le_antisymm (by simpa using rk_le_card Y) (rk_nonneg _))
    simp [exc]
  obtain ⟨Φ, p, c⟩ := r.packings n
  obtain ⟨U, u, a, b, d, f⟩ := Site.exists_large ((eventually_on Y).and ((eventually_on N).and ((eventually_on X).and (eventually_on X'))))
  obtain ⟨g, o⟩ := exists_on_compl u Φ
  replace p := p.perm g; replace c := k.perm_mem g c
  generalize perm g Φ = Φ at *
  have e {X} (z : On U X) : exc (pack (packAlong κ Φ) Y) X = exc Y (X.left n) / Nat.card n := by
    rw [div_eq_mul_inv, ← p.rk_base, ← (p.along κ).excess_pack_eq_mul_rank (.base (by sites)) (.base (by sites)), p.pack_left (by sites)]
  have := h (pack (packAlong κ Φ) Y) (k.pack (k.packAlong c) y) (by
    rw [← p.pack_left (Y := N.pow κ) (by sites)]; exact pack_mono (l.trans fun _ => by simp +contextual))
  have z : (0 : ℝ) < Nat.card n := Nat.cast_pos.2 Nat.card_pos
  rw [e d, e f, div_le_iff₀ z] at this
  exact this.trans_eq (by field_simp)

variable [Complete Ω]

theorem mul (h : Bounds k N X X' V e) (r : k.Rich) (u : U.Countable) (n : On U N) (x : On U X) (x' : On U X') (a : k N') (b : k Z) (o : On Uᶜ N')
    (z : On Uᶜ Z) : Bounds k (N ⊓ N') (X ⊔ Z.pow κ) (X' ⊔ Z.pow κ) V (e * exc N' Z) := by
  intro Y y l
  have t : Y ≤ (N' ⊔ Z).pow κ := l.trans (by gcongr; exact inf_le_right.trans le_sup_left)
  by_cases s : N' ≤ Z
  · rw [sup_eq_right.2 s] at t
    simp [excess_eq_zero₂.2 s, excess_eq_zero₂.2 (le_sup_of_le_right t)]
  obtain ⟨S, d, c, w⟩ := On.exists_countable_family (S := Uᶜ) (X := ![N', Z]) (by simp [o, z])
  obtain ⟨W, w', q⟩ := exists_on Y
  obtain ⟨c, i, j⟩ := r.exists_cancel (r.swaps_iff_le_exchangeable.1 r.swaps b) (k.sup a b) (right_lt_sup.2 s) c (w 1) (Class.sup _ (w 0) (w 1)) (u.union w')
  have := h (c.down Y) (i.down b y) (by grw [l, inf_le_left, c.down_off (by sites)])
  have p := c.pos
  rw [c.excess_down_left_eq_div (by sites) (by sites), c.excess_down_left_eq_div (by sites) (by sites), inf_eq_left.2 t, div_le_iff₀ p] at this
  exact this.trans_eq (by rw [exc.eq_1 N']; field_simp)

theorem prod [Fintype ι] {k : ι → SubField Ω} {U : ι → Set Site} {N K K' : ι → Ω.Sub Unit} {V s : ι → ℝ}
    (h : ∀ i, Bounds (k i) (N i) (A ⊔ (K i).pow κ) (A ⊔ (K' i).pow κ) (V i) (e * s i)) (r : ∀ i, (k i).Rich) (u : ∀ i, (U i).Countable)
    (d : Pairwise fun i j => Disjoint (U i) (U j)) (o : ∀ i, On (U i)ᶜ A ∧ On (U i) (N i) ∧ On (U i) (K i) ∧ On (U i) (K' i))
    (m : ∀ i j, j ≠ i → k i (N j) ∧ k i (K j) ∧ k i (K' j)) (b : ∀ i, 0 ≤ V i ∧ exc (N i) (K i) ≤ s i ∧ exc (N i) (K' i) ≤ V i * s i) (p : 0 ≤ e)
    (y : ∀ i, k i Y) (l : Y ≤ (univ.inf N).pow κ) :
    exc Y (A ⊔ (univ.sup K').pow κ) ≤ (∏ i, V i) * (exc Y (A ⊔ (univ.sup K).pow κ) + Fintype.card ι * e * ∏ i, s i) := by
  classical
  suffices ∀ t : Finset ι, exc Y (A ⊔ (univ.sup (t.piecewise K' K)).pow κ) ≤
    (∏ i ∈ t, V i) * (exc Y (A ⊔ (univ.sup K).pow κ) + #t * e * ∏ i, s i) by simpa using this univ
  intro t
  induction t using Finset.induction with
  | empty => simp
  | insert i t n ih =>
    set Z := (univ.erase i).sup (t.piecewise K' K) with hZ
    have on (j) : On (U j) (t.piecewise K' K j) := by by_cases j ∈ t <;> simp [*]
    have split (f : ι → Ω.Sub Unit) : univ.sup f = f i ⊔ (univ.erase i).sup f := by rw [← sup_insert, insert_erase (mem_univ i)]
    have v := (b i).1; have q := (exc_nonneg ..).trans (b i).2.1
    have le : exc ((univ.erase i).inf N) Z ≤ (∏ j ∈ t, V j) * ∏ j ∈ univ.erase i, s j := by
      rw [excess_prod₂ d (fun j => (o j).2.1) on, ← inter_eq_right.2 (subset_erase.2 ⟨subset_univ t, n⟩), ← prod_ite_mem, ← prod_mul_distrib,
        inter_eq_right.2 (subset_erase.2 ⟨subset_univ t, n⟩)]
      gcongr with j
      · simp
      by_cases j ∈ t <;> simp [*]
    obtain ⟨W, w, c, a⟩ := On.exists_countable (On.iInter fun j => (o j).1)
    have off {j} (x : j ∈ univ.erase i) : Disjoint (U i ∪ W) (U j) :=
      (d (ne_of_mem_erase x).symm).union_left (Set.subset_compl_iff_disjoint_right.1 (Set.subset_iInter_iff.1 w j))
    have := (h i).mul (N' := (univ.erase i).inf N) (Z := Z) (r i) ((u i).union c) (On.inl (o i).2.1)
      (Class.sup _ (On.inr a) (Class.pow _ (On.inl (o i).2.2.1))) (Class.sup _ (On.inr a) (Class.pow _ (On.inl (o i).2.2.2)))
      (Class.finsetInf _ fun j x => (m i j (ne_of_mem_erase x)).1)
      (Class.finsetSup _ fun j x => by by_cases y : j ∈ t <;> simp [y, m i j (ne_of_mem_erase x)])
      (Class.finsetInf _ fun j x => On.compl (o j).2.1 (off x)) (Class.finsetSup _ fun j x => On.compl (on j) (off x)) Y (y i)
      (by rwa [← inf_insert, insert_erase (mem_univ i)])
    rw [split, piecewise_eq_of_notMem _ _ _ n, pow_sup, ← sup_assoc] at ih
    rw [split, piecewise_insert_self, pow_sup, ← sup_assoc, sup_congr rfl fun j x => t.piecewise_insert_of_ne K' K (ne_of_mem_erase x)]
    grw [this, ih, le, prod_insert n, card_insert_of_notMem n, ← mul_prod_erase univ s (mem_univ i)]
    exact le_of_eq (by push_cast; ring)

end Bounds
end SteinbergForms.Twigs
