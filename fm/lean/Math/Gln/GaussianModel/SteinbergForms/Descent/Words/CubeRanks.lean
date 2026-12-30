import Gln.GaussianModel.SteinbergForms.Descent.Words.PairingSideData

noncomputable section

namespace SteinbergForms.ModuleWords
open GaussianFoundations Maass Finset
variable {Ω : Lin} [Tensor Ω] {J C H : Type} [DecidableEq J] [Fintype J] [DecidableEq C] [Fintype C] [DecidableEq H] [Fintype H] {s c f : Finset J} {k : J}
  {g : Finset J → Finset J → ℝ} {δ μ : ℝ} {E E' Z Z' : Ω.Sub Unit}
set_option linter.unusedSectionVars false

def delta (f : Finset J → ℝ) (s c : Finset J) : ℝ := ∑ u ∈ c.powerset, (-1) ^ #u * f (s \ u)
def kernel (g : Finset J → Finset J → ℝ) (s c : Finset J) (k : J) : ℝ := g (insert k s) (insert k c) + g s c - g (insert k s) c
def Kernels (g : Finset J → Finset J → ℝ) (δ : ℝ) : Prop := ∀ ⦃s c k⦄, c ⊆ s → k ∉ s → kernel g s c k ≤ δ
def Deltas (g : Finset J → Finset J → ℝ) (δ : ℝ) : Prop := ∀ ⦃s c : Finset J⦄, c ⊆ s → g s c ≤ delta (g · ∅) s c + δ

theorem delta_insert (f : Finset J → ℝ) (l : c ⊆ s) (n : k ∉ s) : delta f (insert k s) (insert k c) = delta f (insert k s) c - delta f s c := by
  simp only [delta, sum_powerset_insert (mt (l ·) n), sub_eq_add_neg, ← sum_neg_distrib]
  exact congrArg _ (sum_congr rfl fun r m => by simp [card_insert_of_notMem (mt (l <| mem_powerset.1 m ·) n), pow_succ, sdiff_insert_of_notMem n])

theorem cut_induction {p : Finset J → Finset J → Prop} (a : ∀ s, p s ∅) (b : ∀ s c k, c ⊆ s → k ∉ s → p s c → p (insert k s) c → p (insert k s) (insert k c))
    (l : c ⊆ s) : p s c := by
  induction c using Finset.induction_on generalizing s with
  | empty => exact a s
  | insert k c n i =>
    have ⟨m, l⟩ := insert_subset_iff.1 l; have e := subset_erase.2 ⟨l, n⟩
    exact insert_erase m ▸ b _ _ _ e (notMem_erase k s) (i e) (i (e.trans (subset_insert ..)))

theorem Kernels.deltas (h : Kernels g δ) (p : 0 ≤ δ) (pos : ∀ ⦃s c k⦄, c ⊆ s → k ∉ s → 0 ≤ kernel g s c k) : Deltas g (2 ^ Fintype.card J * δ) := fun s c l => by
  have := cut_induction (p := fun s c => |g s c - delta (g · ∅) s c| ≤ (2 ^ #c - 1) * δ) (by simp [delta]) (fun s c k l n a b => by
    have x := h l n; have y := pos l n; unfold kernel at x y; rw [abs_le] at *
    rw [delta_insert _ l n, card_insert_of_notMem (mt (l ·) n), pow_succ]; constructor <;> linarith [a.1, a.2, b.1, b.2]) l
  exact sub_le_iff_le_add'.1 ((le_of_abs_le this).trans (by grw [card_le_univ, sub_le_self _ zero_le_one]; simp))

theorem Deltas.kernels (h : Deltas g δ) (p : 0 ≤ δ) (pos : ∀ ⦃s c k⦄, c ⊆ s → k ∉ s → 0 ≤ kernel g s c k) : Kernels g ((Fintype.card J + 2) * δ) := fun s c k l n => by
  have := cut_induction (p := fun s c => delta (g · ∅) s c ≤ g s c + #c * δ) (by simp [delta]) (fun s c k l n _ b => by
    have := pos l n; rw [delta_insert _ l n, card_insert_of_notMem (mt (l ·) n)]; unfold kernel at this; push_cast; linarith [h l]) (l.trans (subset_insert k s))
  grw [card_le_univ] at this; unfold kernel; linarith [h l, h (insert_subset_insert k l), delta_insert (g · ∅) l n]

def RelationsCompatible (E Z : Ω.Sub Unit) : Prop := ∀ ⦃Y : Ω.Sub Unit⦄, Indep E Y → E ⊓ (Z ⊔ Y) ≤ E ⊓ Z ⊔ Y

namespace RelationsCompatible

theorem of_le (l : Z ≤ E) : RelationsCompatible E Z := fun _ _ => by rw [inf_eq_right.2 l]; exact inf_le_right

theorem eq (h : RelationsCompatible E Z) (i : Indep E Z') : E ⊓ (Z ⊔ Z') = E ⊓ Z ⊔ E ⊓ Z' :=
  le_inf_sup.antisymm' ((le_inf (h i) inf_le_left).trans (by rw [sup_inf_assoc_of_le _ inf_le_left, inf_comm Z']))

theorem sup (h : RelationsCompatible E Z) (i : Indep E Z') : RelationsCompatible E (Z ⊔ Z') := fun Y j => by
  rw [sup_assoc, h.eq (i.sup_right j), i.inf_sup j, ← sup_assoc]; exact sup_le_sup le_inf_sup inf_le_right

theorem of_indep (i : Indep E Z) : RelationsCompatible E Z := bot_sup_eq Z ▸ (of_le bot_le).sup i

theorem inf (h : RelationsCompatible E Z) (i : Indep E' E) (j : Indep E' Z) : ∀ ⦃Y : Ω.Sub Unit⦄, Indep E Y → Indep E' Y → E ⊓ E' ⊓ (Z ⊔ Y) = E ⊓ E' ⊓ Z ⊔ E ⊓ E' ⊓ Y :=
  fun Y a b => by simp only [inf_comm E E', inf_assoc]; rw [h.eq a, (i.inf_right j).inf_sup (i.inf_right b)]

end RelationsCompatible

theorem Obj.dim_of_mul {R : Obj Ω} (h : E ⊓ (Z ⊔ R.rel) = E ⊓ Z ⊔ E ⊓ R.rel) : (of E Z * R).dim = exc (E ⊓ R.top) (Z ⊔ R.rel) :=
  dim_mul'.trans <| (excess_mono₃ le_rfl (sup_le_sup_right inf_le_right _)).antisymm' <| quotRank_le_of_inf_le <|
    (inf_le_inf_right _ inf_le_left).trans (h.trans_le (sup_le_sup_left inf_le_right _))

theorem quotRank_inf_eq_mul_rk (i : Indep E E') (j : Indep Z E') : exc (E ⊓ E') Z = exc E Z * rk E' := by
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_right_comm, i.rk_inf, (i.inf_left j).rk_inf, sub_mul]

variable (Ω J) in
structure Cube where
  space : Ω.Sub Unit
  rel : Finset J → Ω.Sub Unit
  x : J → Ω.Sub Unit
  μ : ℝ
  sites : J → Set Site
  pos : 0 < μ
  mono : Monotone rel
  disjoint : Pairwise fun j k => Disjoint (sites j) (sites k)
  on_x (k : J) : On (sites k) (x k)
  rk_x (k : J) : rk (x k) = μ
  off_space (k : J) : On (sites k)ᶜ space
  off_rel {k : J} {s : Finset J} : k ∉ s → On (sites k)ᶜ (rel s)
  relationsCompatible₂ (s : Finset J) : RelationsCompatible space (rel s)

namespace Cube
variable (X : Cube Ω J)

def rank (s c : Finset J) : ℝ := exc X.space (X.rel s ⊔ c.sup X.x) / X.μ ^ #s

theorem off_x {j} (n : j ≠ k) : On (X.sites k)ᶜ (X.x j) := On.compl (X.on_x j) (X.disjoint n.symm)
theorem off_sup (n : k ∉ c) : On (X.sites k)ᶜ (c.sup X.x) := Class.finsetSup _ fun _ m => X.off_x (ne_of_mem_of_not_mem m n)
theorem off_cut (l : c ⊆ s) (n : k ∉ s) : On (X.sites k)ᶜ (X.rel s ⊔ c.sup X.x) := Class.sup _ (X.off_rel n) (X.off_sup (mt (l ·) n))
theorem indep {n : Type} [Finite n] {E : Ω.Sub n} (o : ∀ k ∈ f, On (X.sites k)ᶜ E) : Indep (f.inf X.x) E :=
  (Apart E).finsetInf fun k m => On.indep_compl (X.on_x k) (o k m)

theorem rk_inf (f : Finset J) : rk (f.inf X.x) = X.μ ^ #f := by
  induction f using Finset.induction_on with
  | empty => simp
  | insert k f n i => rw [inf_insert, (X.indep fun _ m => X.off_x (ne_of_mem_of_not_mem m n).symm).symm.rk_inf, i, X.rk_x, card_insert_of_notMem n, pow_succ']

theorem kernel_eq (l : c ⊆ s) (n : k ∉ s) :
    kernel X.rank s c k = exc (X.space ⊓ X.x k ⊓ (X.rel (insert k s) ⊔ c.sup X.x)) (X.rel s ⊔ c.sup X.x) / X.μ ^ (#s + 1) := by
  have i := (On.indep_compl (X.on_x k) (X.off_space k)).symm
  have e := quotRank_inf_eq_mul_rk i (On.indep_compl (X.on_x k) (X.off_cut l n)).symm
  have r : X.rank s c = exc (X.space ⊓ X.x k) (X.rel s ⊔ c.sup X.x) / X.μ ^ (#s + 1) := by rw [e, X.rk_x, pow_succ, mul_div_mul_right _ _ X.pos.ne', rank]
  rw [kernel, r, rank, rank, card_insert_of_notMem n, ← add_div, ← sub_div, exc_eq_exc_sup_add (inf_le_left (b := X.x k)) (X.rel (insert k s) ⊔ c.sup X.x), sup_insert,
    sup_comm (X.x k), ← sup_assoc, excess_congr₃ (c := X.rel (insert k s) ⊔ c.sup X.x ⊔ X.space ⊓ X.x k)]
  · rw [add_sub_add_left_eq_sub]; simp only [excess_eq_rank_sub_rank_inf₂]
    rw [inf_assoc (X.space ⊓ X.x k), inf_eq_right.2 (sup_le_sup_right (X.mono (subset_insert ..)) _)]; ring
  refine (inf_le_inf_left _ (sup_le_sup_left inf_le_right _)).antisymm' (le_inf inf_le_left ?_)
  rw [((X.relationsCompatible₂ _).sup ((Apart _).finsetSup fun k _ => On.indep_compl (X.on_x k) (X.off_space k) : Indep ..).symm).eq i]; exact sup_le_sup_right inf_le_right _

theorem kernel_nonneg ⦃s c k⦄ (l : c ⊆ s) (n : k ∉ s) : 0 ≤ kernel X.rank s c k := X.kernel_eq l n ▸ div_nonneg (exc_nonneg ..) (pow_pos X.pos _).le
theorem kernels (h : Deltas X.rank δ) (p : 0 ≤ δ) : Kernels X.rank ((Fintype.card J + 2) * δ) := h.kernels p X.kernel_nonneg

def obj (f s c : Finset J) : Obj Ω := .of (X.space ⊓ f.inf X.x) (X.rel s ⊔ c.sup X.x)

theorem obj_rel (d : Disjoint f s) (l : c ⊆ s) (i : Indep X.space Z) (o : ∀ k ∈ f, On (X.sites k)ᶜ Z) :
    X.space ⊓ f.inf X.x ⊓ (X.rel s ⊔ c.sup X.x ⊔ Z) = (X.obj f s c).rel ⊔ X.space ⊓ f.inf X.x ⊓ Z :=
  ((X.relationsCompatible₂ s).sup ((Apart _).finsetSup fun k _ => On.indep_compl (X.on_x k) (X.off_space k) : Indep ..).symm).inf (X.indep fun k _ => X.off_space k)
    (X.indep fun _ m => X.off_cut l (disjoint_left.1 d m)) i (X.indep o)

theorem dim_obj (d : Disjoint f s) (l : c ⊆ s) : (X.obj f s c).dim = X.rank s c * X.μ ^ (#s + #f) := by
  rw [obj, Obj.dim_of, quotRank_inf_eq_mul_rk (X.indep fun k _ => X.off_space k).symm (X.indep fun _ m => X.off_cut l (disjoint_left.1 d m)).symm, X.rk_inf, pow_add, ← mul_assoc,
    rank, div_mul_cancel₀ _ (pow_pos X.pos _).ne']

variable (J C) in
structure Face where
  e : C ↪ J
  (f s c : Finset J)
  subset : c ⊆ s
  disjoint : Disjoint f s
  off (k : C) : e k ∉ f ∪ s

variable (z : Face J C) {t u : Finset (C ⊕ H)}

def Face.corner (t : Finset (C ⊕ H)) : Finset J := t.toLeftᶜ.map z.e ∪ z.s
def Face.cuts (t : Finset (C ⊕ H)) : Finset J := t.toLeft.map z.e ∪ z.c

theorem Face.apart (t : Finset (C ⊕ H)) : Disjoint (t.toLeft.map z.e ∪ z.f) (z.corner t) := by
  have := z.off; simp only [mem_union, not_or] at this
  simp only [corner, disjoint_union_left, disjoint_union_right, disjoint_map, disjoint_compl_right, z.disjoint]
  rw [disjoint_right]; simp [disjoint_left, this]

theorem Face.cuts_subset (d : Disjoint t u) : z.cuts u ⊆ z.corner t :=
  union_subset_union (map_subset_map.2 fun k m => by simpa using disjoint_right.1 d (mem_toLeft.1 m)) z.subset

theorem Face.step (g : Finset J → Finset J → ℝ) {k : C} (d : Disjoint t u) (a : .inl k ∉ t) (b : .inl k ∉ u) : ∃ s c, c ⊆ s ∧ z.e k ∉ s ∧
    g (z.corner t) (z.cuts (insert (.inl k) u)) + g (z.corner (insert (.inl k) t)) (z.cuts u) - g (z.corner t) (z.cuts u) = kernel g s c (z.e k) := by
  refine ⟨z.corner (insert (.inl k) t), z.cuts u, z.cuts_subset (disjoint_insert_left.2 ⟨b, d⟩), by simpa [corner] using mt (mem_union_right _) (z.off k), ?_⟩
  rw [kernel, show insert (z.e k) (z.corner (insert (.inl k) t)) = z.corner t by
    rw [corner, ← insert_union, ← map_insert, toLeft_insert_inl, compl_insert, insert_erase (by simpa), corner]]; simp [cuts]

variable (H) in
def mod : Mod Ω (C ⊕ H) :=
  have k : Antitone fun t : Finset (C ⊕ H) => X.space ⊓ (t.toLeft.map z.e ∪ z.f).inf X.x := fun _ _ l =>
    inf_le_inf_left _ (inf_mono (union_subset_union_left (map_subset_map.2 (toLeft_subset_toLeft l))))
  ⟨fun t => X.obj (t.toLeft.map z.e ∪ z.f) (z.corner t) z.c, k, k.inf fun _ _ l =>
    sup_le_sup_right (X.mono (union_subset_union_left (map_subset_map.2 (compl_subset_compl.2 (toLeft_subset_toLeft l))))) _⟩

def unit : ℝ := X.μ ^ (Fintype.card C + (#z.s + #z.f))
theorem unit_pos : 0 < X.unit z := pow_pos X.pos _

variable (C H) in
def coins : Finset (C ⊕ H) := univ.map .inl

theorem mod_dep (t) : X.mod H z t = X.mod H z (t ∩ coins C H) := by
  simp only [mod, Face.corner, show (t ∩ coins C H).toLeft = t.toLeft by ext; simp [coins]]

theorem mod_cut (d : Disjoint t u) (l : u ⊆ coins C H) : (X.mod H z).cut u t = X.obj (t.toLeft.map z.e ∪ z.f) (z.corner t) (z.cuts u) := Obj.ext rfl <| by
  have o (k) := On.indep_compl (X.on_x k) (X.off_space k)
  have s := z.cuts_subset d
  have n {k} (m : k ∈ t.toLeft.map z.e ∪ z.f) : k ∉ u.toLeft.map z.e := fun h => disjoint_left.1 (z.apart t) m (s (mem_union_left _ h))
  change _ ⊔ _ = _ ⊓ _
  rw [Face.cuts, sup_union, sup_comm _ (z.c.sup _), ← sup_assoc, X.obj_rel (z.apart t) (subset_union_right.trans s) (Indep.symm ((Apart _).finsetSup fun k _ => o k))
    fun k m => X.off_sup (n m), isProduct_inf.flip.finsetSup fun k m => (o k).symm.inf_left (X.indep fun j h => X.off_x (ne_of_mem_of_not_mem m (n h)))]
  obtain ⟨u, -, rfl⟩ := subset_map_iff.1 l
  rw [show (u.map .inl : Finset (C ⊕ H)).toLeft = u by ext; simp, sup_map, sup_map]
  exact congrArg _ (sup_congr rfl fun k _ => by simp [mod, obj]; ac_rfl)

theorem dim_face (d : Disjoint t u) : (X.obj (t.toLeft.map z.e ∪ z.f) (z.corner t) (z.cuts u)).dim = X.rank (z.corner t) (z.cuts u) * X.unit z := by
  have k (u : Finset C) := disjoint_union_right.1 (disjoint_left.2 (forall_mem_map.2 fun k (_ : k ∈ u) => z.off k))
  rw [X.dim_obj (z.apart t) (z.cuts_subset d), unit]; congr 2
  rw [Face.corner, card_union_of_disjoint (k _).1, card_union_of_disjoint (k _).2, card_map, card_map, ← t.toLeft.card_compl_add_card]; ring

theorem dim_mod (t) : (X.mod H z t).dim = X.rank (z.corner t) z.c * X.unit z := by
  simpa only [show z.cuts (∅ : Finset (C ⊕ H)) = z.c by ext; simp [Face.cuts]] using! X.dim_face z (disjoint_empty_right t)
theorem rank_le : X.rank s c ≤ X.rank s ∅ := div_le_div_of_nonneg_right (excess_mono₃ le_rfl (by simp)) (pow_pos X.pos _).le

theorem mod_in {K : Class Ω} (a : K X.space) (b : K (X.rel (z.corner t))) (x : ∀ k, (∀ j, z.e j = k → .inl j ∈ t) → K (X.x k)) : (X.mod H z t).In K :=
  .of (K.inf a (K.finsetInf fun k m => x k (by rintro j rfl; simpa using (mem_union.1 m).resolve_right (mt (mem_union_left _) (z.off j)))))
    (K.sup b (K.finsetSup fun k m => x k (by rintro j rfl; exact (z.off j (mem_union_right _ (z.subset m))).elim)))

end Cube

theorem sup_inf_of {α : Type} [Lattice α] {L : Sublattice α} (d : ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, a ⊓ (b ⊔ c) = a ⊓ b ⊔ a ⊓ c) {a b c} (x : a ∈ L) (y : b ∈ L)
    (z : c ∈ L) : a ⊔ b ⊓ c = (a ⊔ b) ⊓ (a ⊔ c) := by
  rw [d _ (L.sup_mem x y) a x c z, inf_comm (a ⊔ b) c, d c z a x b y]; order

theorem exists_finsetInf {α : Type} [Lattice α] [OrderTop α] {A : Set α} {L : Sublattice α} (l : A ⊆ L) (d : ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, a ⊓ (b ⊔ c) = a ⊓ b ⊔ a ⊓ c)
    (s : SupClosed A) : latticeClosure A ⊆ infClosure A := by
  have sub : infClosure A ⊆ L := infClosure_min l L.infClosed
  have k {a} (m : a ∈ L) (h : ∀ b ∈ A, a ⊔ b ∈ infClosure A) : infClosure A ⊆ {b | b ∈ L ∧ a ⊔ b ∈ infClosure A} :=
    infClosure_min (fun b x => ⟨l x, h b x⟩) fun b x c y => ⟨L.inf_mem x.1 y.1, sup_inf_of d m x.1 y.1 ▸ infClosed_infClosure x.2 y.2⟩
  exact latticeClosure_min subset_infClosure ⟨fun a x b y => (k (sub x) (fun c z => sup_comm c a ▸ (k (l z) (fun _ w => subset_infClosure (s z w)) x).2) y).2,
    infClosed_infClosure⟩

set_option maxHeartbeats 800000 in
theorem Cube.lattice (X : Cube Ω J) {A : Finset (Ω.Sub Unit)} {L : Sublattice (Ω.Sub Unit)} (l : ↑A ⊆ (L : Set (Ω.Sub Unit)))
    (d : ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, a ⊓ (b ⊔ c) = a ⊓ b ⊔ a ⊓ c) (sup : SupClosed (A : Set (Ω.Sub Unit))) (o : ∀ a ∈ L, a ≤ X.space ∧ ∀ k, On (X.sites k)ᶜ a)
    (i : ∀ s, Indep X.space (X.rel s)) (p : 0 ≤ δ) : letI g (a s c) := exc X.space (X.rel s ⊔ a ⊔ Finset.sup c X.x) / X.μ ^ #s
      (∀ a ∈ L, ∀ b ∈ L, ∀ s, g (a ⊓ b) s ∅ + g (a ⊔ b) s ∅ ≤ g a s ∅ + g b s ∅) → (∀ a ∈ A, Deltas (g a) δ) →
        ∀ a ∈ latticeClosure ↑A, Kernels (g a) ((Fintype.card J + 2) ^ (#A + 1) * δ) := by
  classical
  set g := fun (a s) (c : Finset J) => exc X.space (X.rel s ⊔ a ⊔ c.sup X.x) / X.μ ^ #s
  change (∀ a ∈ L, ∀ b ∈ L, ∀ s, g (a ⊓ b) s ∅ + g (a ⊔ b) s ∅ ≤ g a s ∅ + g b s ∅) → (∀ a ∈ A, Deltas (g a) δ) → ∀ a ∈ _, Kernels (g a) _
  intro base sums a m
  let Y {a} (m : a ∈ L) : Cube Ω J :=
    { X with rel := (X.rel · ⊔ a), mono := X.mono.sup monotone_const, off_rel := fun n => Class.sup _ (X.off_rel n) ((o a m).2 _)
             relationsCompatible₂ := fun s => sup_comm a _ ▸ (RelationsCompatible.of_le (o a m).1).sup (i s) }
  have meet {a b ε} (x : a ∈ L) (y : b ∈ L) (e : 0 ≤ ε) (ha : Kernels (g a) ε) (hb : Kernels (g b) ε) (h : Kernels (g (a ⊔ b)) ε) :
      Kernels (g (a ⊓ b)) ((Fintype.card J + 2) * ε) := by
    have r {a} (m : a ∈ L) (s) (c : Finset J) : X.space ⊓ (X.rel s ⊔ a ⊔ c.sup X.x) = X.space ⊓ (X.rel s ⊔ c.sup X.x) ⊔ a := by
      rw [sup_right_comm, inf_sup_assoc_of_le _ (o a m).1]
    have key {s c k} (l : c ⊆ s) (n : k ∉ s) : kernel (g (a ⊓ b)) s c k ≤ kernel (g a) s c k + kernel (g b) s c k + (g (a ⊓ b) s c + g (a ⊔ b) s c - g a s c - g b s c) := by
      let R (a) := X.space ⊓ (X.rel s ⊔ a ⊔ c.sup X.x)
      have mono : Monotone R := fun _ _ l => by dsimp only [R]; gcongr
      have i {a} (m : a ∈ L) : Indep (R a) (X.x k) := (On.indep_compl (X.on_x k) (Class.inf _ (X.off_space k) ((Y m).off_cut l n))).symm
      have e : g (a ⊓ b) s c + g (a ⊔ b) s c - g a s c - g b s c = exc (R a ⊓ R b ⊓ X.x k) (R (a ⊓ b)) / X.μ ^ (#s + 1) := by
        rw [quotRank_inf_eq_mul_rk ((i x).inf_left (i y)) (i (L.inf_mem x y)), X.rk_x, pow_succ, mul_div_mul_right _ _ X.pos.ne', excess_of_ge₂ (mono.map_inf_le ..),
          eq_sub_of_add_eq' (rk_sup_add_inf (R a) (R b)), show R a ⊔ R b = R (a ⊔ b) by simp only [R, r x, r y, r (L.sup_mem x y), ← sup_sup_distrib_left]]
        simp only [g, excess_eq_rank_sub_rank_inf₂, R]; ring
      rw [e, show kernel (g a) s c k = _ from (Y x).kernel_eq l n, show kernel (g b) s c k = _ from (Y y).kernel_eq l n]
      refine ((Y (L.inf_mem x y)).kernel_eq l n).trans_le ?_
      simp only [Y, ← add_div]; refine div_le_div_of_nonneg_right ((excess_triangle₄ _ (R a ⊓ R b ⊓ X.x k) _).trans (add_le_add ?_ (excess_mono₃ le_rfl inf_le_right)))
        (pow_pos X.pos _).le
      refine (quotRank_le_of_inf_le (b := (X.rel s ⊔ a ⊔ c.sup X.x) ⊓ (X.rel s ⊔ b ⊔ c.sup X.x)) fun _ h => ⟨⟨⟨h.1.1.1, h.2.1⟩, h.1.1.1, h.2.2⟩, h.1.1.2⟩).trans
        ((excess_inf_le₂ ..).trans ?_)
      gcongr <;> simp
    intro s c k l n
    have := cut_induction (p := fun s c => g (a ⊓ b) s c + g (a ⊔ b) s c - g a s c - g b s c ≤ #c * ε) (fun s => by simp; linarith [base a x b y s])
      (fun s c k l n _ z => by
        have p := key l n; have q := h l n; unfold kernel at p q; rw [card_insert_of_notMem (mt (l ·) n)]; push_cast; linarith) l
    grw [card_le_univ] at this; linarith [key l n, ha l n, hb l n]
  have one : (1 : ℝ) ≤ Fintype.card J + 2 := by norm_cast; omega
  have low {a} (m : a ∈ A) (n) : Kernels (g a) ((Fintype.card J + 2) ^ (n + 1) * δ) := fun s c k x y =>
    ((Y (l m)).kernels (sums a m) p x y).trans (mul_le_mul_of_nonneg_right (le_self_pow₀ one (by simp)) p)
  obtain ⟨t, n, sub, rfl⟩ := exists_finsetInf l d sup m
  have (f : Ω.Sub Unit → Ω.Sub Unit) (h : ∀ a ∈ t, f a ∈ A) : t.inf' n f ∈ L ∧ (∀ b ∈ L, b ⊔ t.inf' n f = t.inf' n (b ⊔ f ·)) ∧
      Kernels (g (t.inf' n f)) ((Fintype.card J + 2) ^ (#t + 1) * δ) := by
    clear sub m
    induction n using Nonempty.cons_induction generalizing f with
    | singleton a => exact have m := h a (mem_singleton_self a); ⟨l m, fun _ _ => rfl, low m _⟩
    | cons a t z n i =>
      rw [forall_mem_cons] at h
      have ⟨x, y, z⟩ := i f h.2
      simp only [inf'_cons n, card_cons]; rw [pow_succ', mul_assoc]
      exact ⟨L.inf_mem (l h.1) x, fun b m => y b m ▸ sup_inf_of d m (l h.1) x,
        meet (l h.1) x (by positivity) (low h.1 _) z (y _ (l h.1) ▸ (i _ fun b m => sup h.1 (h.2 b m)).2.2)⟩
  exact fun s c k x y => ((this id sub).2.2 x y).trans (by gcongr; exact sub)

end SteinbergForms.ModuleWords
