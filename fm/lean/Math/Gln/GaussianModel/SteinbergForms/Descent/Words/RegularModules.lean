import Gln.GaussianModel.SteinbergForms.Descent.Words.WordComplex

noncomputable section

namespace SteinbergForms.ModuleWords
open GaussianFoundations Lin.Sub Finset
variable {Ω : Lin} {I n : Type} [DecidableEq I] [Finite n] {ι κ : Type*} {A : Set Site}
set_option linter.unusedSectionVars false

@[simp] theorem pow_unit (X : Ω.Sub Unit) : X.pow Unit = X := by ext; simp
@[gcongr] theorem pow_mono {X Y : Ω.Sub Unit} (l : X ≤ Y) : X.pow n ≤ Y.pow n := fun _ m => mem_pow.2 fun i => l (mem_pow.1 m i)

section
variable {α : Type*} [Lattice α] [OrderBot α] [RankLattice α] {a b c : α}

theorem exc_eq_exc_sup_add (l : b ≤ a) (c) : exc a c = exc a (c ⊔ b) + exc b c := by
  simp only [exc, sup_comm c b, ← sup_assoc, sup_eq_left.2 l]; ring

theorem quotRank_le_of_inf_le (l : a ⊓ b ≤ c) : exc a c ≤ exc a b := by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; gcongr 2; exact le_inf inf_le_left l
theorem excess_congr₃ (e : a ⊓ b = a ⊓ c) : exc a b = exc a c := by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, e]

end

namespace Obj
variable {X Y Z : Obj Ω}

instance : CommMagma (Obj Ω) where
  mul X Y := ⟨X.top ⊓ Y.top, X.rel ⊓ Y.top ⊔ X.top ⊓ Y.rel, sup_le (inf_le_inf_right _ X.le) (inf_le_inf_left _ Y.le)⟩
  mul_comm _ _ := Obj.ext (inf_comm ..) ((sup_comm ..).trans (congrArg₂ _ (inf_comm ..) (inf_comm ..)))

@[simp] theorem mul_top : (X * Y).top = X.top ⊓ Y.top := rfl
theorem mul_rel : (X * Y).rel = X.rel ⊓ Y.top ⊔ X.top ⊓ Y.rel := rfl

theorem mul_rel' : (X * Y).rel = X.top ⊓ Y.top ⊓ (X.rel ⊔ Y.rel) := by
  rw [inf_right_comm, inf_comm X.top, sup_inf_assoc_of_le _ X.le, sup_comm, sup_inf_assoc_of_le _ (inf_le_left.trans Y.le), mul_rel, sup_comm, inf_comm]

@[simps] def of (E Z : Ω.Sub Unit) : Obj Ω := ⟨E, E ⊓ Z, inf_le_left⟩

structure In (X : Obj Ω) (C : Class Ω) : Prop where
  top : C X.top
  rel : C X.rel

theorem In.mul {C} (x : X.In C) (y : Y.In C) : (X * Y).In C := ⟨C.inf x.top y.top, C.sup (C.inf x.rel y.top) (C.inf x.top y.rel)⟩
theorem In.of {C : Class Ω} {E Z} (e : C E) (z : C Z) : (of E Z).In C := ⟨e, C.inf e z⟩
theorem In.mono {C D} (x : X.In C) (l : C ≤ D) : X.In D := ⟨l x.top, l x.rel⟩

variable [Tensor Ω]

theorem In.on {B} (x : X.In (On A)) (l : A ⊆ B) : X.In (On B) := ⟨On.mono x.top l, On.mono x.rel l⟩
@[simp] theorem dim_nonneg : 0 ≤ X.dim := exc_nonneg ..
@[simp] theorem dim_of (E Z : Ω.Sub Unit) : (of E Z).dim = exc E Z := excess_congr₃ (inf_left_idem ..)
theorem dim_mul' : (X * Y).dim = exc (X.top ⊓ Y.top) (X.rel ⊔ Y.rel) := by rw [dim, mul_rel']; exact dim_of ..

theorem _root_.SteinbergForms.ModuleWords.exc_inf_pow_eq_mul_dim {X B : Ω.Sub n} (x : On A X) (b : On A B) (l : B ≤ X) (y : Y.In (On Aᶜ)) :
    exc (X ⊓ Y.top.pow n) (B ⊓ Y.top.pow n ⊔ X ⊓ Y.rel.pow n) = exc X B * Y.dim := by
  rw [excess_of_ge₂ (sup_le (inf_le_inf_right _ l) (inf_le_inf_left _ (pow_mono Y.le))), sup_comm, isProduct_inf_pow.rk_sup (On.indep_compl b y.top)
    (On.indep_compl b y.rel) (On.indep_compl x y.rel) l Y.le, rk_inf_pow (On.indep_compl x y.top), dim, excess_of_ge₂ l, excess_of_ge₂ Y.le]; ring

theorem dim_mul (x : X.In (On A)) (y : Y.In (On Aᶜ)) : (X * Y).dim = X.dim * Y.dim := by simpa [dim, mul_rel] using exc_inf_pow_eq_mul_dim x.top x.rel X.le y

end Obj

variable (Ω I) in
@[ext] structure Mod where
  obj : Finset I → Obj Ω
  top_anti : Antitone fun t => (obj t).top
  rel_anti : Antitone fun t => (obj t).rel

namespace Mod

instance : CoeFun (Mod Ω I) fun _ => Finset I → Obj Ω := ⟨obj⟩

variable (U V : Mod Ω I) {t c : Finset I} {k : I}

instance instMul : Mul (Mod Ω I) := ⟨fun U V => ⟨fun t => U t * V t, U.top_anti.inf V.top_anti, (U.rel_anti.inf V.top_anti).sup (U.top_anti.inf V.rel_anti)⟩⟩
@[simp] theorem mul_apply : (U * V) t = U t * V t := rfl
@[simps] def const (X : Obj Ω) : Mod Ω I := ⟨fun _ => X, antitone_const, antitone_const⟩

theorem top_le : (U (insert k t)).top ≤ (U t).top := U.top_anti (subset_insert ..)

def cut (c : Finset I) : Mod Ω I :=
  ⟨fun t => ⟨(U t).top, (U t).rel ⊔ c.sup fun k => (U (insert k t)).top, sup_le (U t).le (Finset.sup_le fun _ _ => U.top_le)⟩, U.top_anti,
    fun _ _ l => sup_le_sup (U.rel_anti l) (sup_mono_fun fun _ _ => U.top_anti (insert_subset_insert _ l))⟩

@[simp] theorem cut_top : (U.cut c t).top = (U t).top := rfl
theorem cut_rel : (U.cut c t).rel = (U t).rel ⊔ c.sup fun k => (U (insert k t)).top := rfl
@[simp] theorem cut_empty : U.cut ∅ = U := by ext : 3 <;> simp [cut_rel]
theorem cut_cut (e) : (U.cut e).cut c = U.cut (e ∪ c) := by ext : 3 <;> simp [cut_rel, sup_union, sup_assoc]
theorem cut_insert : (U.cut (insert k c) t).rel = (U.cut c t).rel ⊔ (U (insert k t)).top := by simp only [cut_rel, sup_insert]; ac_rfl

variable {U} in
theorem cut_in {C} (h : ∀ t, (U t).In C) : (U.cut c t).In C := ⟨(h t).top, C.sup (h t).rel (C.finsetSup fun _ _ => (h _).top)⟩

variable [Tensor Ω]

variable {U} in
theorem cut_mul {R : Obj Ω} (h : ∀ t, (U t).In (On A)) (o : On Aᶜ R.top) : (U * const R : Mod Ω I).cut c t = U.cut c t * R := Obj.ext rfl <| by
  have z (x) := On.indep_compl (h x).top o
  simp only [cut_rel, Obj.mul_rel, mul_apply, const_obj, Obj.mul_top, cut_top]
  rw [(On.indep_compl (h t).rel o).sup_inf (isProduct_inf.indep_finsetSup fun _ _ => z _), isProduct_inf.finsetSup fun _ _ => z _, sup_right_comm]

theorem excess_kernel : exc ((U (insert k t)).top ⊓ (U.cut c t).rel) (U.cut c (insert k t)).rel =
    (U.cut (insert k c) t).dim + (U.cut c (insert k t)).dim - (U.cut c t).dim := by
  have l : _ ≤ (U (insert k t)).top := (U.cut c (insert k t)).le
  rw [excess_of_ge₂ (le_inf l (show _ ≤ (U.cut c t).rel from (U.cut c).rel_anti (subset_insert ..)))]
  simp only [Obj.dim, cut_top, excess_of_ge₂ l, cut_insert]
  linarith [exc_eq_exc_sup_add (U.top_le (k := k) (t := t)) (U.cut c t).rel, excess_eq_rank_sub_rank_inf₂ (U (insert k t)).top (U.cut c t).rel]

def alt (t c : Finset I) : ℝ := ∑ r ∈ c.powerset, (-1) ^ #r * (U (t ∪ r)).dim

theorem alt_insert (n : k ∉ c) : U.alt t (insert k c) = U.alt t c - U.alt (insert k t) c := by
  simp only [alt, sum_powerset_insert n, sub_eq_add_neg, ← sum_neg_distrib]
  exact congrArg _ (sum_congr rfl fun r m => by simp [card_insert_of_notMem (mt (mem_powerset.1 m ·) n), pow_succ])

variable {U} in
theorem excess_le_sum_powerset {X K : Ω.Sub n} {B : Finset I → Ω.Sub n} (x : On A X) (b : ∀ r, On A (B r) ∧ B r ≤ X) (o : ∀ t, (U t).In (On Aᶜ))
    (l : X ⊓ (U t).rel.pow n ≤ K) (h : ∀ r ⊆ c, B r ⊓ (U (t ∪ r)).top.pow n ≤ K) :
    exc (X ⊓ (U t).top.pow n) K ≤ ∑ r ∈ c.powerset, exc X (B r) * (U.cut (c \ r) (t ∪ r)).dim := by
  induction c using Finset.induction_on generalizing U t B K with
  | empty => simpa [← exc_inf_pow_eq_mul_dim x (b ∅).1 (b ∅).2 (o t)] using excess_mono₃ le_rfl (sup_le (by simpa using h ∅) l)
  | insert k c z ih =>
    rw [exc_eq_exc_sup_add (inf_le_inf_left X (pow_mono (U.top_le (k := k)))), sum_powerset_insert z]
    refine add_le_add ((ih (U := U.cut {k}) b (fun _ => cut_in o) ?_ fun r s => le_sup_of_le_left (h r (s.trans (subset_insert ..)))).trans_eq
      (sum_congr rfl fun r m => ?_)) ((ih (B := fun r => B (insert k r)) (fun _ => b _) o
        (le_trans (inf_le_inf_left _ (pow_mono (U.rel_anti (subset_insert ..)))) l) fun r s => ?_).trans_eq (sum_congr rfl fun r m => ?_))
    · rw [cut_rel, sup_singleton, inf_pow_sup (On.indep_compl x (o t).rel) (On.indep_compl x (o _).top)]; gcongr
    · rw [cut_cut, insert_sdiff_of_notMem _ (mt (mem_powerset.1 m ·) z), insert_eq]
    · simpa using h _ (insert_subset_insert k s)
    · simp [sdiff_insert_of_notMem z]

end Mod

variable [Tensor Ω] {u v η : ι → ℝ} {U V : ι → Mod Ω I} {s T t c : Finset I} {d e : ℕ} {k : I}

variable (u U s T d) in
structure Regular : Prop where
  step {t c : Finset I} {k : I} : s ⊆ t → insert k (t ∪ c) ⊆ T → Disjoint t c → k ∉ t → k ∉ c →
    Small u fun i => ((U i).cut (insert k c) t).dim + ((U i).cut c (insert k t)).dim - ((U i).cut c t).dim
  vanish {t c : Finset I} : s ⊆ t → t ∪ c ⊆ T → Disjoint t c → d < #c → Small u fun i => ((U i).cut c t).dim

theorem Regular.of_alt (h : ∀ {t c}, s ⊆ t → t ∪ c ⊆ T → Disjoint t c → Small u fun i => ((U i).cut c t).dim - (U i).alt t c)
    (z : ∀ {t c}, s ⊆ t → t ∪ c ⊆ T → Disjoint t c → d < #c → Small u fun i => ((U i).cut c t).dim) : Regular u U s T d := by
  have key {t c} (a : s ⊆ t) (b : t ∪ c ⊆ T) (n : Disjoint t c) : Small u fun i => (U i).alt t c - ((U i).cut c t).dim := by
    induction c using Finset.induction_on with
    | empty => exact .of_nonpos (by simp [Mod.alt])
    | insert k c z ih =>
      exact ((ih (by grind) (by simp_all)).add (h (t := insert k t) (c := c) (by grind) (by grind) (by simp_all))).mono fun i => by
        linarith [(U i).alt_insert (t := t) z, (exc_nonneg ..).trans_eq ((U i).excess_kernel (t := t) (c := c) (k := k))]
  exact ⟨fun {t c k} a b n x y => (((h (c := insert k c) a (by simpa using b) (by simp [*])).add
    (h (t := insert k t) (c := c) (by grind) (by simpa using b) (by simp [*]))).add (key a (by grind) n)).mono fun i => by
      linarith [(U i).alt_insert (t := t) y], z⟩

namespace Regular
variable (h : Regular u U s T d)
include h

theorem comp (p : κ → ι) : Regular (fun i => u (p i)) (fun i => U (p i)) s T d :=
  ⟨fun a b c d e => (h.step a b c d e).comp p, fun a b c d => (h.vanish a b c d).comp p⟩

theorem cast (e : ∀ i, u i = v i := by intro; ring) : Regular v U s T d := funext e ▸ h

theorem mono {s' T'} (a : s ⊆ s') (b : T' ⊆ T) : Regular u U s' T' d :=
  ⟨fun x y => h.step (a.trans x) (y.trans b), fun x y => h.vanish (a.trans x) (y.trans b)⟩

theorem near (a : s ⊆ t) (b : insert k (t ∪ c) ⊆ T) (n : Disjoint t c) (x : k ∉ t) (y : k ∉ c) :
    Near u (fun i => ((U i).cut (insert k c) t).dim + ((U i).cut c (insert k t)).dim) fun i => ((U i).cut c t).dim :=
  ⟨h.step a b n x y, .of_nonpos fun i => sub_nonpos.2 (sub_nonneg.1 ((exc_nonneg ..).trans_eq (U i).excess_kernel))⟩

theorem kernel (a : s ⊆ t) (b : insert k (t ∪ c) ⊆ T) (n : Disjoint t c) (x : k ∉ t) (y : k ∉ c) :
    Under u (fun i => (U i (insert k t)).top ⊓ ((U i).cut c t).rel) fun i => ((U i).cut c (insert k t)).rel := by
  simpa only [Under, Mod.excess_kernel] using h.step a b n x y

theorem alt (a : s ⊆ t) (b : t ∪ c ⊆ T) (n : Disjoint t c) : Near u (fun i => ((U i).cut c t).dim) fun i => (U i).alt t c := by
  induction c using Finset.induction_on generalizing t with
  | empty => exact .of_eq (by simp [Mod.alt])
  | insert k c z ih =>
    have ⟨x, n⟩ := disjoint_insert_right.1 n
    exact (((h.near a (by simpa using b) n x z).add (ih a (by grind) n)).sub (ih (t := insert k t) (by grind) (by simpa using b) (by simp [*]))).congr
      fun i => by rw [Mod.alt_insert _ z]; ring

theorem pieces (a : s ⊆ t) (b : t ∪ c ⊆ T) (n : Disjoint t c) (w : Finset I) :
    Near u (fun i => ∑ r ∈ c.powerset, if w ∩ c ⊆ r then ((U i).cut (c \ r) (t ∪ r)).dim else 0) fun i => (U i (t ∪ w ∩ c)).dim := by
  induction c using Finset.induction_on generalizing t with
  | empty => exact .of_eq (by simp)
  | insert k c z ih =>
    have ⟨x, n⟩ := disjoint_insert_right.1 n
    have f {r} (m : r ∈ c.powerset) : k ∉ r := mt (mem_powerset.1 m ·) z
    simp only [sum_powerset_insert z, ← sum_add_distrib]
    by_cases p : k ∈ w
    · refine .trans (.sum fun r m => .of_eq fun i => ?_) (by simpa [p] using ih (t := insert k t) (by grind) (by simpa using b) (by simp [*]))
      simp [p, insert_subset_iff, f m, subset_insert_iff_of_notMem, z, sdiff_insert_of_notMem z]
    refine .trans (.sum fun r m => ?_) (by simpa [p] using ih a (by grind) n)
    have := mem_powerset.1 m
    simp only [inter_insert_of_notMem p, subset_insert_iff_of_notMem (mt mem_of_mem_inter_left p)]; split
    · simpa [insert_sdiff_of_notMem _ (f m), sdiff_insert_of_notMem z] using h.near (t := t ∪ r) (c := c \ r) (k := k) (by grind) (by grind)
        (disjoint_union_left.2 ⟨n.mono_right sdiff_subset, disjoint_sdiff⟩) (by simp [x, f m]) (by simp [z])
    · exact .of_eq (by simp)

end Regular

theorem Mod.dim_cut_le (U : Mod Ω I) : (U.cut c t).dim ≤ (U t).dim := excess_mono₃ le_rfl le_sup_left

theorem Regular.mul {A : ι → Set Site} (h : Regular (fun i => η i * u i) (fun i => U i) s T d) (k : Regular (fun i => η i * v i) V s T e)
    (o : ∀ i t, (U i t).In (On (A i))) (o' : ∀ i t, (V i t).In (On (A i)ᶜ)) (bu : ∀ t, Small u fun i => (U i t).dim)
    (bv : ∀ t, Small v fun i => (V i t).dim) : Regular (fun i => η i * (u i * v i)) (fun i => U i * V i) s T (d + e) := by
  have key (i t c) : ((U i * V i).cut c t).dim ≤ ∑ r ∈ c.powerset, ((U i).cut r t).dim * ((V i).cut (c \ r) (t ∪ r)).dim := by
    refine le_of_eq_of_le (by rw [pow_unit]; rfl) ((V i).excess_le_sum_powerset (K := ((U i * V i).cut c t).rel) (o i t).top
      (fun r => ⟨(Mod.cut_in (o i)).rel, ((U i).cut r t).le⟩) (o' i) (by rw [pow_unit]; exact le_sup_right.trans le_sup_left) fun r l => ?_)
    have z (x) := On.indep_compl (o i x).top (o' i (t ∪ r)).top
    rw [pow_unit, Mod.cut_rel, (On.indep_compl (o i t).rel (o' i _).top).sup_inf (isProduct_inf.indep_finsetSup fun _ _ => z _),
      isProduct_inf.finsetSup fun _ _ => z _]
    exact sup_le_sup (le_sup_of_le_left (inf_le_inf_left _ ((V i).top_anti subset_union_left)))
      (Finset.sup_le fun x m => le_sup_of_le (l m) (inf_le_inf_left _ ((V i).top_anti (show insert x t ⊆ t ∪ r by grind))))
  have cu (r t) : Small u fun i => ((U i).cut r t).dim := (bu t).mono fun _ => Mod.dim_cut_le _
  have cv (r t) : Small v fun i => ((V i).cut r t).dim := (bv t).mono fun _ => Mod.dim_cut_le _
  refine .of_alt (fun {t c} a b n => ?_) fun {t c} a b n l => .mono (.sum fun r m => ?_) (key · t c)
  · have x := Near.sum (s := c.powerset) fun r m => ((h.alt (c := r) a (by grind) (n.mono_right (mem_powerset.1 m))).mul (cv (c \ r) (t ∪ r))
      (by simp)).cast (v := fun i => η i * (u i * v i))
    have y := Near.sum (s := c.powerset) fun w _ => (((k.pieces a b n w).mul' (bu (t ∪ w)) (by simp)).const_mul ((-1) ^ #w)).cast
      (v := fun i => η i * (u i * v i))
    refine (x.add y).le.mono fun i => ?_
    have e : ∑ r ∈ c.powerset, (U i).alt t r * ((V i).cut (c \ r) (t ∪ r)).dim = ∑ w ∈ c.powerset, (-1) ^ #w *
        ((U i (t ∪ w)).dim * ∑ r ∈ c.powerset, if w ∩ c ⊆ r then ((V i).cut (c \ r) (t ∪ r)).dim else 0) := by
      simp only [Mod.alt, ← sum_filter, sum_mul, mul_sum, mul_assoc]
      exact sum_comm' (by simp only [mem_filter, mem_powerset, subset_iff, Finset.mem_inter]; grind)
    have f : (U i * V i).alt t c = ∑ w ∈ c.powerset, (-1) ^ #w * ((U i (t ∪ w)).dim * (V i (t ∪ w ∩ c)).dim) :=
      sum_congr rfl fun w m => by rw [inter_eq_left.2 (mem_powerset.1 m), ← Obj.dim_mul (o i _) (o' i _)]; rfl
    linarith [key i t c]
  rw [mem_powerset] at m
  obtain p | p := lt_or_ge d #r
  · exact ((h.vanish a (by grind) (n.mono_right m) p).mul (cv _ _) (by simp)).cast
  exact ((cu _ _).mul' (k.vanish (t := t ∪ r) (c := c \ r) (by grind) (by grind) (disjoint_union_left.2 ⟨n.mono_right sdiff_subset, disjoint_sdiff⟩)
    (by rw [card_sdiff_of_subset m]; omega)) (by simp)).cast

end SteinbergForms.ModuleWords
