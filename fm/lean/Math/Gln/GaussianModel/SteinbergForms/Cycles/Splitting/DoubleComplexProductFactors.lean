import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.BoundedRankQuotient
import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.SplittingFormula
import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.DoubleComplexSplitting

noncomputable section
namespace SteinbergForms.Cycle.Split
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset
seal Finset.inf Finset.sup

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {ι I J : Type} [Fintype ι] [Fintype I] [DecidableEq I] [Fintype J] [LinearOrder J] {ε δ : ℝ}
  {k : SubField Ω} {U V : Set Site} {Z : ι → Set Site} {w : ι → ℝ}
set_option linter.unusedSectionVars false

def slice (s : Finset (ι × I)) (i : ι) : Finset I := s.preimage (i, ·) (Prod.mk_right_injective i).injOn

@[simp] theorem mem_slice {s : Finset (ι × I)} {i c} : c ∈ slice s i ↔ (i, c) ∈ s := mem_preimage
@[simp] theorem slice_univ (i : ι) : slice (I := I) univ i = univ := by ext; simp
theorem slice_mono {s t : Finset (ι × I)} (l : s ⊆ t) (i) : slice s i ⊆ slice t i := fun _ h => mem_slice.2 (l (mem_slice.1 h))

section
variable (d : Pairwise fun i j => Disjoint (Z i) (Z j))
include d

theorem finsetInf_sup_le {A B : ι → Ω.Sub Unit} (a : ∀ i, On (Z i) (A i)) (b : ∀ i, On (Z i) (B i)) (s : Finset ι) :
    (s.inf fun i => A i ⊔ B i) ≤ s.inf A ⊔ s.sup B := by
  induction s using cons_induction with
  | empty => simp
  | cons i s n ih =>
    have x := Class.finsetInf (s := s) _ fun j m => On.compl (a j) (d (i := i) (by grind))
    have y := Class.finsetSup (s := s) _ fun j m => On.compl (b j) (d (i := i) (by grind))
    have p := a i; have q := b i
    grw [inf_cons, inf_cons, sup_cons, ih, Indep.sup_inf (by sites) (by sites), Indep.inf_sup (by sites) (by sites)]; order

theorem excess_one_factor {A B : ι → Ω.Sub Unit} {i R} (a : ∀ i, On (Z i) (A i)) (b : ∀ i, On (Z i) (B i)) (r : On (Z i) R) (l : B i ≤ R)
    (size : ∀ i, exc (A i) (B i) ≤ w i) (h : exc (A i ⊓ R) (B i) ≤ δ * w i) : exc (univ.inf A ⊓ (R ⊔ univ.sup B)) (univ.sup B) ≤ δ * ∏ i, w i := by
  classical
  rw [← insert_erase (mem_univ i), inf_insert, sup_insert, ← sup_assoc, sup_eq_left.2 l, prod_insert (by simp), ← mul_assoc, quotRank_inf_sup_eq_mul (a i) (b i) r
    (Class.finsetInf _ fun j m => On.compl (a j) (d (by grind))) (Class.finsetSup _ fun j m => On.compl (b j) (d (by grind))) l, quotRank_inf_sup_eq_prod d a b]
  exact mul_le_mul h (prod_le_prod₀ (by simp) fun i _ => size i) (prod_nonneg (by simp)) ((exc_nonneg ..).trans h)

variable [DecidableEq (ι × I)] {A B : ι → Finset I → Ω.Sub Unit} (a : ∀ i s, On (Z i) (A i s)) (b : ∀ i s, On (Z i) (B i s))
include a b

theorem le_cut_pi (s t : Finset (ι × I)) : (univ.inf fun i => A i (slice s i)) ⊓ (univ.sup fun i => cut (A i) (B i) (slice s i) (slice t i)) ≤
    cut (fun s => univ.inf fun i => A i (slice s i)) (fun s => univ.sup fun i => B i (slice s i)) s t := by
  classical
  refine (finsetInf_inf_sup d (a · _) (fun i => class_cut _ (a i) (b i)) subset_rfl).trans (Finset.sup_le fun i m => ?_)
  refine (inf_le_inf (inf_mono (erase_subset i _)) le_sup_left).trans <| (inf_cut (a i) (b i)
    (Class.finsetInf _ fun j m => On.compl (a j _) (d (by grind))) (Class.bot _)).ge.trans <| inf_le_right.trans <|
      sup_le_sup (sup_le (le_sup_of_le m le_rfl) bot_le) (Finset.sup_le fun c l => le_sup_of_le (mem_slice.1 l) (Finset.le_inf fun j _ => ?_))
  by_cases e : j = i
  · exact inf_le_left.trans_eq (by subst e; congr 1; ext; simp)
  · exact inf_le_right.trans (inf_le_of_le (b := j) (by simpa) (le_of_eq (by congr 1; ext; simp [e])))

theorem Regular.pi (h : ∀ i, Regular (A i) (B i) (δ * w i)) (ma : ∀ i s t, s ⊆ t → A i s ≤ A i t ⊔ B i t) (mb : ∀ i, Monotone (B i))
    (size : ∀ i s, exc (A i s) (B i s) ≤ w i) :
    Regular (fun s => univ.inf fun i => A i (slice s i)) (fun s => univ.sup fun i => B i (slice s i)) (δ * ∏ i, w i) := fun s t ⟨i, c⟩ l n => by
  refine (excess_le_of_inf (inf_le_inf_left _ ?_) ((inf_le_inf_right _ inf_le_left).trans (le_cut_pi d a b s t))).trans (excess_one_factor d (a · _)
    (fun i => class_cut _ (a i) (b i)) (class_cut _ (a i) (b i)) (cut_mono (ma i) (mb i) (subset_insert c _))
    (fun i => (excess_mono₃ le_rfl le_sup_left).trans (size i _)) (h i _ _ c (slice_mono l i) (by simpa)))
  refine le_trans (b := univ.sup fun j => cut (A j) (B j) (slice (insert (i, c) s) j) (slice t j)) (sup_le (sup_mono_fun fun _ _ => le_sup_left) <|
    Finset.sup_le fun ⟨j, e⟩ m => le_sup_of_le (mem_univ j) <| le_sup_of_le_right <| le_sup_of_le (mem_slice.2 m) <|
      inf_le_of_le (mem_univ j) (le_of_eq (by congr 1; ext; simp))) (Finset.sup_le fun j m => ?_)
  by_cases e : j = i
  · exact le_sup_of_le_left (le_of_eq (by subst e; congr 1; ext; simp))
  · exact le_sup_of_le_right (le_sup_of_le m (le_of_eq (by congr 1; ext; simp [e])))

end

variable (I J) in
structure Factor (k : SubField Ω) (Z U V : Set Site) (W D : Ω.Sub Unit) (δ w : ℝ) where
  (A N T B B' : Finset I → Finset J → Ω.Sub Unit)
  (X L : Finset I → Ω.Sub Unit)
  E : Ω.Sub Unit
  sites (t : Finset I) : ∃ O ⊆ Z \ U, (∀ a, zone k (Z \ (O ∪ V)) (A t a) ∧ zone k (Z \ (O ∪ V)) (N t a)) ∧ On O (X t) ∧ On O (L t)
  mem (t a) : zone k (Z \ (U ∪ V)) (T t a) ∧ zone k (Z \ (U ∪ V)) (B t a) ∧ On Z (B' t a)
  mem_E : zone k (Z \ (U ∪ V)) E
  mono_A (t) : Monotone (A t)
  mono_top (a) : Monotone fun t => A t a ⊓ X t
  mono_N : Monotone N.uncurry
  mono_X : Monotone X
  mono_L : Monotone L
  mono_B : Monotone B.uncurry
  mono_B' : Monotone B'.uncurry
  mono_T {s t a b} : s ⊆ t → a ⊆ b → T s a ≤ T t b ⊔ B t b
  size (t a) : exc (T t a) (B t a) ≤ w
  regular (a) : Regular (T · a) (B · a) (δ * w) ∧ Regular (T · a ⊓ W) (B' · a) (δ * w)
  le (t a) : T t a ≤ X t ∧ T t a ⊓ W ≤ A t a ∧ B t a ≤ B' t a ∧ B' t a ≤ N t a ⊔ L t
  top : E ≤ T univ ∅
  cocycle {a : Finset J} : a.Nonempty → E ≤ cut (T · a) (B · a) univ univ
  slide : exc (E ⊓ W ⊓ D) (cut (T · ∅ ⊓ W) (B' · ∅) univ univ) ≤ δ * w

set_option maxHeartbeats 600000 in
theorem Factor.formula {W D : ι → Ω.Sub Unit} {R X : Ω.Sub Unit} (f : ∀ i, Factor I J k (Z i) U V (W i) (D i) δ (w i)) (p : Pattern Ω J (univ : Finset ι))
    (rich : k.Rich) (d : Pairwise fun i j => Disjoint (Z i) (Z j)) (z : ∀ i, (Z i).Countable) (u : U.Countable) (v : V.Countable)
    (o : ∀ i, On (Z i ∩ (U ∪ V)) (W i) ∧ On (Z i ∩ (U ∪ V)) (D i)) (r : zone k (U \ V) R) (pos : 0 ≤ δ) (mono : ∀ i a, (f i).T univ ∅ ≤ (f i).T univ a)
    (small : ∀ t : ι → Finset I, p.cx.coh (Cube.sum fun x => univ.inf fun i => (f i).A (t i) (p.face x i))
      (Cube.sum fun x => R ⊔ univ.sup fun i => (f i).N (t i) (p.face x i)) (· < Fintype.card (ι × I)) * ∏ i, exc ((f i).X (t i)) ((f i).L (t i)) ≤ ε) :
    Formula k V X (univ.inf W ⊓ R ⊔ univ.sup (univ.inf W ⊓ D ·)) (univ.inf (f · |>.E))
      (R ⊔ univ.sup fun i => (f i).N univ ∅ ⊔ univ.sup fun c => (f i).X (univ.erase c)) (univ.sup (f · |>.L univ))
      (Fintype.card (ι × I) * (2 ^ Fintype.card (ι × I) * (ε + 2 * Fintype.card p.m * (δ * ∏ i, w i))) + Fintype.card ι * (δ * ∏ i, w i)) := by
  have : LinearOrder (ι × I) := IsWellOrder.linearOrder WellOrderingRel
  choose O sub inner ox ol using fun i => (f i).sites
  have ot (i t a) := On.mono ((f i).mem t a).1.2 Set.sdiff_subset
  have ow (i) := On.mono (o i).1 Set.inter_subset_left
  have size (i t a) := (excess_mono₃ (inf_le_left (b := W i)) ((f i).le t a).2.2.1).trans ((f i).size t a)
  have out {i X} (h : zone k (Z i \ (U ∪ V)) (X : Ω.Sub Unit)) := zone_mono (Set.sdiff_subset_compl ..) h
  have ow' := Class.finsetInf (s := univ) _ fun i _ => On.mono (o i).1 Set.inter_subset_right
  have col : Columns ε Vᶜ k p.cx p.face (fun t a => univ.inf fun i => (f i).A (slice t i) (a i)) (fun t a => R ⊔ univ.sup fun i => (f i).N (slice t i) (a i))
      (fun t => univ.inf fun i => (f i).X (slice t i)) fun t => univ.sup fun i => (f i).L (slice t i) := by
    refine ⟨p.along, fun t => ⟨(V ∪ ⋃ i, O i (slice t i))ᶜ, by simp, not_countable_compl (v.union (Set.countable_iUnion fun i => (z i).mono
      ((sub ..).trans Set.sdiff_subset))), fun a => ?_, ?_⟩, fun _ _ _ l => inf_mono_fun fun i _ => (f i).mono_A _ (l i), fun a s t l => ?_,
      fun a b l => sup_le_sup_left (sup_mono_fun fun i _ => (f i).mono_N (a := (_, _)) (b := (_, _)) ⟨slice_mono l.1 i, l.2 i⟩) _,
      fun _ _ l => inf_mono_fun fun i _ => (f i).mono_X (slice_mono l i), fun _ _ l => sup_mono_fun fun i _ => (f i).mono_L (slice_mono l i), fun t => ?_⟩
    · have l (i) : Z i \ (O i (slice t i) ∪ V) ⊆ (V ∪ ⋃ i, O i (slice t i))ᶜ := by
        rintro s ⟨a, b⟩ (c | ⟨_, ⟨j, rfl⟩, c⟩)
        exacts [b (.inr c), Set.disjoint_left.1 (d (by rintro rfl; exact b (.inl c))) a (sub j _ c).1]
      exact ⟨Class.finsetInf _ fun i _ => zone_mono (l i) (inner ..).1, Class.sup _ (zone_mono (by
        rintro s ⟨a, b⟩ (c | ⟨_, ⟨j, rfl⟩, c⟩); exacts [b c, (sub j _ c).2 a]) r) (Class.finsetSup _ fun i _ => zone_mono (l i) (inner ..).2)⟩
    · rw [compl_compl]
      have l (i) := Set.subset_iUnion (fun i => O i (slice t i)) i
      exact ⟨On.inr (Class.finsetInf _ fun i _ => On.mono (ox ..) (l i)), On.inr (Class.finsetSup _ fun i _ => On.mono (ol ..) (l i))⟩
    · simp only [← inf_inf]; exact inf_mono_fun fun i _ => (f i).mono_top _ (slice_mono l i)
    rw [quotRank_inf_sup_eq_prod d (fun i => On.mono (ox i _) ((sub ..).trans Set.sdiff_subset)) fun i => On.mono (ol i _) ((sub ..).trans Set.sdiff_subset)]
    exact small _
  obtain ⟨q, c, lift, kill, near⟩ := col.exists_formula rich p.deg_eq (V := (U ∪ V)ᶜ) (δ := δ * ∏ i, w i) (W := univ.inf W) (E := univ.inf (f · |>.E))
    (T := fun t a => univ.inf fun i => (f i).T (slice t i) (a i)) (B := fun t a => univ.sup fun i => (f i).B (slice t i) (a i))
    (B' := fun t a => univ.sup fun i => (f i).B' (slice t i) (a i)) (by simp) (not_countable_compl (u.union v))
    (mul_nonneg pos (prod_nonneg fun i _ => (exc_nonneg ..).trans (size i ∅ ∅)))
    (fun _ _ => ⟨Class.finsetInf _ fun i _ => out ((f i).mem ..).1, Class.finsetSup _ fun i _ => out ((f i).mem ..).2.1⟩) (by rwa [compl_compl])
    (fun a b l => sup_mono_fun fun i _ => (f i).mono_B (a := (_, _)) (b := (_, _)) ⟨slice_mono l.1 i, l.2 i⟩)
    (fun a b l => sup_mono_fun fun i _ => (f i).mono_B' (a := (_, _)) (b := (_, _)) ⟨slice_mono l.1 i, l.2 i⟩)
    (fun a b l => (inf_mono_fun fun i _ => (f i).mono_T (slice_mono l.1 i) (l.2 i)).trans
      (finsetInf_sup_le d (ot · _ _) (fun i => On.mono ((f i).mem ..).2.1.2 Set.sdiff_subset) _))
    (fun a => ⟨Regular.pi (A := fun i t => (f i).T t (a i)) (B := fun i t => (f i).B t (a i)) d (ot · · _)
      (fun i _ => On.mono ((f i).mem ..).2.1.2 Set.sdiff_subset) (fun i => ((f i).regular (a i)).1) (fun i _ _ l => (f i).mono_T l subset_rfl)
      (fun i _ _ l => (f i).mono_B (a := (_, _)) (b := (_, _)) ⟨l, le_rfl⟩) fun i _ => (f i).size .., by
      simp only [← inf_inf]
      refine Regular.pi (A := fun i t => (f i).T t (a i) ⊓ W i) (B := fun i t => (f i).B' t (a i)) d
        (fun i _ => Class.inf _ (ot ..) (ow i)) (fun i _ => ((f i).mem ..).2.2) (fun i => ((f i).regular (a i)).2) (fun i s t l => ?_)
        (fun i _ _ l => (f i).mono_B' (a := (_, _)) (b := (_, _)) ⟨l, le_rfl⟩) fun i _ => size ..
      have := ((f i).le t (a i)).2.2.1
      have ind {X} (h : zone k (Z i \ (U ∪ V)) (X : Ω.Sub Unit)) := On.indep h.2 (o i).1 Set.disjoint_sdiff_inter
      grw [(f i).mono_T l subset_rfl, Indep.sup_inf (ind ((f i).mem ..).1) (ind ((f i).mem ..).2.1)]; order⟩)
    (fun t a => ⟨inf_mono_fun fun i _ => ((f i).le ..).1, inf_inf.ge.trans (inf_mono_fun fun i _ => ((f i).le ..).2.1), sup_mono_fun fun i _ => ((f i).le ..).2.2.1,
      Finset.sup_le fun i m => ((f i).le ..).2.2.2.trans (sup_le_sup (le_sup_of_le_right (le_sup_of_le m le_rfl)) (le_sup_of_le m le_rfl))⟩)
    (inf_mono_fun fun i _ => by simpa using (f i).top.trans ((f i).le ..).1) fun x n => by
      obtain ⟨i, h⟩ : ∃ i, (p.face x i).Nonempty := by simpa [nonempty_iff_ne_empty] using (p.face_eq x).not.2 n
      refine .trans ?_ (le_cut_pi d (fun i t => ot i t (p.face x i)) (fun i t => On.mono ((f i).mem t (p.face x i)).2.1.2 Set.sdiff_subset) univ univ)
      simp only [slice_univ]
      exact le_inf (inf_mono_fun fun i _ => (f i).top.trans (mono ..)) (le_sup_of_le (mem_univ i) (inf_le_of_le (mem_univ i) ((f i).cocycle h)))
  have cuts := le_cut_pi d (fun i t => Class.inf _ (ot i t ∅) (ow i)) (fun i t => ((f i).mem t ∅).2.2) univ univ
  simp only [fun i => (p.face_eq _).2 rfl i (mem_univ i), slice_univ] at lift kill near cuts
  simp only [← inf_inf, Pi.inf_def] at near
  set E := univ.inf (f · |>.E)
  have ind {X} (h : On (U ∪ V) (X : Ω.Sub Unit)) : Indep X E := On.indep_compl h (Class.finsetInf _ fun i _ => (out (f i).mem_E).2)
  have od (i) := Class.inf _ ow' (On.mono (o i).2 Set.inter_subset_right)
  have oc (i) := class_cut (s := univ) (t := univ) _ (fun t => Class.inf _ (ot i t ∅) (ow i)) fun t => ((f i).mem t ∅).2.2
  have oe (i) := Class.inf _ (On.mono (f i).mem_E.2 Set.sdiff_subset) (ow i)
  have slide : exc (univ.sup (univ.inf W ⊓ D ·) ⊓ E) (univ.sup fun i => cut ((f i).T · ∅ ⊓ W i) ((f i).B' · ∅) univ univ) ≤ Fintype.card ι * (δ * ∏ i, w i) := by
    rw [finsetSup_inf fun i => ind (od i), ← nsmul_eq_mul]
    refine (excess_finsetSup_le₃ ..).trans (sum_le_card_nsmul _ _ _ fun i m => .trans (excess_mono₃ (fun v h => ?_) le_rfl) (excess_one_factor d oe oc
      (Class.sup _ (oc i) (Class.inf _ (oe i) (On.mono (o i).2 Set.inter_subset_left))) le_sup_left
      (fun i => (excess_mono₃ (inf_le_inf_right _ (f i).top) le_sup_left).trans (size ..)) ?_))
    · exact ⟨mem_finsetInf.2 fun j m => ⟨mem_finsetInf.1 h.2 j m, mem_finsetInf.1 h.1.1 j m⟩,
        inl (inr ⟨⟨mem_finsetInf.1 h.2 i m, mem_finsetInf.1 h.1.1 i m⟩, h.1.2⟩)⟩
    rw [inf_comm, sup_comm, sup_inf_assoc_of_le _ inf_le_left]
    exact (excess_mono₃ (sup_le_sup_left inf_le_left _) le_rfl).trans ((excess_sup_left₄ ..).trans_le (f i).slide)
  have all := (near.and (nearly slide)).lift 1 (univ.sup (univ.inf W ⊓ D ·) ⊓ E) R
  refine ⟨q, c, all.excess_image_le_of_nearly fun y h _ => mem_of (lift y h.1) ?_, all.excess_image_le_of_nearly fun y h p => ?_⟩
  · refine sup_le (sup_le_sup_left (sup_mono_fun fun _ _ => le_sup_left) _) <| le_sup_of_le_right <| Finset.sup_le fun ⟨i, c⟩ _ =>
      le_sup_of_le (mem_univ i) <| le_sup_of_le_right <| le_sup_of_le (mem_univ c) <| inf_le_of_le (mem_univ i) (le_of_eq (by congr 1; ext; simp))
  rw [inf_comm, Indep.sup_inf (ind (Class.inf _ ow' (On.inl (On.mono r.2 Set.sdiff_subset)))) (ind (Class.finsetSup _ fun i _ => od i))] at h
  obtain ⟨x, a, b⟩ := mem_sup_iff.1 h
  obtain ⟨x, a, b, p, s⟩ := p x a b.1.2
  have l : x ∈ univ.inf W := mem_of a.1 (Finset.sup_le fun _ _ => inf_le_left)
  exact mem_of_eq (add_mem (kill R (by rw [compl_compl]; exact On.inl (On.mono r.2 Set.sdiff_subset)) (fun _ _ => le_sup_left) _ b)
    (p a.2 l (cuts ⟨mem_finsetInf.2 fun i m => ⟨(f i).top (mem_finsetInf.1 a.2 i m), mem_finsetInf.1 l i m⟩, s a⟩))) (by simp)

end SteinbergForms.Cycle.Split
