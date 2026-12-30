import Gln.GaussianModel.MaassForms.Classes.Hull.DirectImages

noncomputable section
namespace Maass.Product.Hull
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {ι : Type} {N A B X : Ω.Sub Unit}

section
variable {C : AnyCurve Ω} {v u : C.out.Var} {t t' w : ℝ}

structure Low (v : C.out.Var) (A : Ω.Sub Unit) (t : ℝ) : Prop where
  bdl : v.Subbundle₃ A
  nonneg : 0 ≤ t
  le ⦃B : Ω.Sub Unit⦄ : v.Subbundle₃ B → A ≤ B → v.ht A - v.ht B ≤ t * (rk B - rk A)

theorem ht_inf_le (b : v.Subbundle₃ B) (n : v.const N) : v.ht (B ⊓ N) ≤ v.ht B := by
  obtain ⟨n, z⟩ := v.const_iff.1 n
  linarith [v.ht_sup_inf b n, v.ht_nonneg (Class.sup _ b n)]

namespace Low

theorem of_le (a : v.Subbundle₃ A) (p : 0 ≤ t) (n : v.const N) (l : A ≤ N) (h : ∀ B, v.Subbundle₃ B → A ≤ B → B ≤ N → v.ht A - v.ht B ≤ t * (rk B - rk A)) : Low v A t :=
  ⟨a, p, fun B b k => by grw [← ht_inf_le b n, h (B ⊓ N) (Class.inf _ b (v.const_iff.1 n).1) (le_inf k l) inf_le_right, inf_le_left]⟩

theorem of_const (c : v.const A) : Low v A 0 := ⟨(v.const_iff.1 c).1, le_rfl, fun _ b _ => by simpa [(v.const_iff.1 c).2] using v.ht_nonneg b⟩

variable (h : Low v A t)
include h

theorem mono (l : t ≤ t') : Low v A t' := ⟨h.bdl, h.nonneg.trans l, fun _ b k => (h.le b k).trans (mul_le_mul_of_nonneg_right l (sub_nonneg.2 (rk_mono k)))⟩

theorem perm (g) : Low v (perm g A) t :=
  ⟨by simpa using h.bdl, h.nonneg, fun B b l => by simpa using h.le ((v.subbundle_perm g⁻¹).2 b) (by simpa using (GaussianFoundations.perm g⁻¹).mono l)⟩

theorem ht_le (x : v.Subbundle₃ X) : v.ht (X ⊓ A) ≤ v.ht X + t * exc X A := by
  rw [exc]; linarith [h.le (Class.sup _ x h.bdl) le_sup_right, v.ht_sup_inf x h.bdl]

theorem h0_le (x : v.field X) (p : 0 ≤ w) : v.h0 X w ≤ v.h0 (X ⊓ A) w + (w + t) * exc X A := by
  have b := v.subbundle_step x w; have l := v.step_le x w; have := h.nonneg
  grw [v.h0_eq_step x, ← excess_mono₃ l le_rfl, ← v.h0_mono (Class.inf _ b.1 h.bdl.1) (Class.inf _ x h.bdl.1) (inf_le_inf_right A l)]
  linear_combination h.ht_le b + v.le_ht (Class.inf _ b h.bdl) w - w * excess_eq_rank_sub_rank_inf₂ (v.step X w) A

theorem enlarge (l : v.Le u.toGround) (e : u.pt = v.pt) : Low u A t := by
  have := C.rich
  have a := (Curve.Var.bdl_iff_bdl_of_field l e h.bdl.1).2 h.bdl
  refine ⟨a, h.nonneg, fun B b k => sub_le_iff_le_add.2 (u.ht_le a.1 ((eventually_ge_atTop 0).mono fun w p => ?_).frequently).2⟩
  have p' := add_nonneg p h.nonneg
  have : _ - ∑ _ : Unit, _ * exc B A ≤ _ := (Curve.Var.Hom.ofLe l e).tilt_le (R := fun _ : Unit => A) (a := fun _ => w + t) (w := w) (m := v.h0 A w)
    (fun _ => h.bdl.1) (fun _ => p') (fun X x => by
      rw [Fintype.sum_unique]; linarith [h.h0_le x.1 p, v.le_ht x w, v.h0_mono (Class.inf _ x.1 h.bdl.1) h.bdl.1 inf_le_right w]) b
  rw [Fintype.sum_unique, excess_of_ge₂ k] at this
  rw [Curve.Var.h0_of_le l e h.bdl.1]; linarith

end Low
end

variable {V : Product Ω ι}

theorem Low.slopesLe {i t} (h : Low (V.var i) A t) : SlopesLe 0 ((V.height i).emb A) ⊤ t := slopesLe_zero.2 fun Y b l _ => by
  have e := V.isVar i; have a : V.field A := V.var_field i ▸ h.bdl.1
  obtain ⟨X, x, rfl⟩ := e.surjective Y
  rw [e.ht_eq x, e.ht_eq a, (V.height i).emb.rk_eq x, (V.height i).emb.rk_eq a]
  exact h.le ((e.bdl_iff x).1 b) (((V.height i).emb.le_iff a x).1 l)

theorem Low.sup {i t t'} (h : Low (V.var i) A t) (h' : Low (V.var i) B t') (d : Indep A B) : Low (V.var i) (A ⊔ B) (t + t') := by
  have e := V.isVar i
  have f {X : Ω.Sub Unit} (b : (V.var i).Subbundle₃ X) : V.field X := V.var_field i ▸ b.1
  have b := Class.sup _ h.bdl h'.bdl
  refine ⟨b, add_nonneg h.nonneg h'.nonneg, fun X x l => ?_⟩
  have := (adds_quot_quot ((e.bdl_iff (f h.bdl)).2 h.bdl) ((e.bdl_iff (f h'.bdl)).2 h'.bdl) ((V.height i).emb.toPPoint.indep (f h.bdl) (f h'.bdl) d)).le
    h.slopesLe h'.slopesLe
  rw [← (V.height i).emb.map_sup (f h.bdl) (f h'.bdl)] at this
  rw [← e.ht_eq (f x), ← e.ht_eq (f b), ← (V.height i).emb.rk_eq (f x), ← (V.height i).emb.rk_eq (f b)]
  exact slopesLe_zero.1 this _ ((e.bdl_iff (f x)).2 x) ((V.height i).emb.mono (f b) (f x) l) le_top

variable (V) in
structure Split (A : ι → Ω.Sub Unit) (t : ι → ℝ) : Prop where
  indep : Pairwise fun i j => Indep (A i) (A j)
  mem (i) : V.fieldOn {i} (A i)
  low (i) : Low (V.var i) (A i) (t i)

variable {A : ι → Ω.Sub Unit} {a t : ι → ℝ} {s : Finset ι} {i : ι}

theorem indep_sup (h : Pairwise fun i j => Indep (A i) (A j)) (k : i ∉ s) : Indep (A i) (s.sup A) :=
  (Indep.of_apart (Class.finsetSup _ fun _ m => (h (ne_of_mem_of_not_mem m k)).apart)).symm

theorem const_sup (h : ∀ i, V.fieldOn {i} (A i)) (k : i ∉ s) : V.fieldOn {i}ᶜ (s.sup A) := Class.finsetSup _ fun j m => V.fieldOn_mono (by grind) (h j)

theorem exists_disjoint [Finite ι] (h : Pairwise fun i j => Indep (A i) (A j)) : ∃ R : ι → Set Site, Pairwise (Disjoint on R) ∧ ∀ i, On (R i) (A i) :=
  (Pairwise.exists_mem_filter_of_disjoint (l := fun i => Sites.supports (A i))
    (h.mono fun _ _ ⟨_, o, o'⟩ => disjoint_of_disjoint_of_mem disjoint_compl_right o o')).imp fun _ => And.symm

namespace Split
variable (h : Split V A t)
include h

theorem perm (g) : Split V (fun i => perm g (A i)) t := ⟨h.indep.mono fun _ _ d => d.perm g, fun i => SubField.perm_mem _ g (h.mem i), fun i => (h.low i).perm g⟩

theorem field (s : Finset ι) : V.field (s.sup A) := Class.finsetSup _ fun i _ => field_of_fieldOn (h.mem i)

theorem low_sup [Fintype ι] (i) : Low (V.var i) (Finset.univ.sup A) (t i) := by
  classical
  rw [← Finset.insert_compl_self i, Finset.sup_insert, ← add_zero (t i)]
  exact (h.low i).sup (.of_const (const_sup h.mem (by simp))) (indep_sup h.indep (by simp))

theorem sectionRankOn_le (p : 0 ≤ a) (n : V.const N) (d : ∀ i ∈ s, Indep (A i) N) (y : V.field B) :
    V.sectionRankOn s B a ≤ V.sectionRankOn s (B ⊓ (N ⊔ s.sup A)) a + (∏ i ∈ s, (a i + t i)) * exc B (N ⊔ s.sup A) := by
  classical
  induction s using Finset.induction generalizing N B with
  | empty => simp [excess_eq_rank_sub_rank_inf₂]
  | insert i s k ih =>
    rw [Finset.forall_mem_insert] at d
    obtain ⟨R, -, c, r⟩ := On.exists_countable_family (X := Sum.elim ![A i, N, B] fun j : s => A j) fun _ => on_univ _
    obtain ⟨T, m, w, off⟩ := V.exists_frame i (a i) c
    replace r j := On.compl (r j) off
    obtain ⟨o, _, o'⟩ : (On T.sitesᶜ (A i) ∧ On T.sitesᶜ N) ∧ On T.sitesᶜ B ∧ ∀ j ∈ s, On T.sitesᶜ (A j) :=
      ⟨⟨r (.inl 0), r (.inl 1)⟩, r (.inl 2), fun j m => r (.inr ⟨j, m⟩)⟩
    clear r
    have : On T.sitesᶜ (s.sup A) := Class.finsetSup _ o'
    have := indep_sup h.indep k; have := h.field s; have x := h.mem i; have := d.1; have := o.1; have := o.2; have := T.unit_pos
    have e : (V.var i).Γ T B ⊓ ((V.var i).Γ T (A i) ⊔ N ⊔ s.sup A) = (V.var i).Γ T (B ⊓ (A i ⊔ (N ⊔ s.sup A))) := by
      rw [Γ_inf m y (by inside) ‹_› (by in_class), Γ_sup_const m (by inside) (Class.sup _ (Hull.fieldOn_of_const n) (const_sup h.mem k)) (Indep.sup_right ‹_› ‹_›) o.1 (by in_class),
        ← inf_assoc, inf_of_le_left (b := T.K 0) (by simpa using (V.var i).Γ_le T B), sup_assoc]
    have low := (h.low i).sup (.of_const (Class.sup _ (V.const_le_var i n) (const_sup h.mem k))) (Indep.sup_right ‹_› ‹_›)
    have : 0 ≤ ∏ i ∈ s, (a i + t i) := Finset.prod_nonneg fun i _ => add_nonneg (p i) (h.low i).nonneg
    rw [Finset.sup_insert, sup_left_comm, sectionRankOn_insert k m w y ‹_›, sectionRankOn_insert k m w (by inside) (by in_class), Finset.prod_insert k]
    grw [ih (N := (V.var i).Γ T (A i) ⊔ N) (Class.sup _ (by simpa using V.fieldOn_Γ m x o.1) n) (fun j q => by
      have := o' j q; have := d.2 j q; have : Indep (A j) (A i) := h.indep (by grind)
      clear ih o' d; apart) (V.field_Γ T B), excess_eq_rank_sub_rank_inf₂, e, (V.var i).rk_Γ (V.frames_subset i m) (dom y ‹_›),
      (V.var i).rk_Γ (V.frames_subset i m) (dom (by inside) (by in_class)), w, low.h0_le (X := B) (by simpa) (p i)]
    field_simp; linarith

end Split
end Maass.Product.Hull
