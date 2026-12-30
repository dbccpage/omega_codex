import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.Kunneth
import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.ThinLeaves
import Gln.GaussianModel.SteinbergRankThree.Lamination.ExactSequences.RegularModules.Koszul

noncomputable section
namespace SteinbergForms.Cycle.Split
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset

variable {Ω : Lin} {m n I J ι τ E : Type} [AddCommGroup E] {ε δ : ℝ} {U : Set Site}

theorem Along.apply_mem {d : Mat m n} {R} (h : Along d R) {B : Ω.Sub Unit} {v : m → Ω.M} {y} (k : ∀ x, R x y → (fun _ => v x) ∈ B) :
    (fun _ => d.app v y) ∈ B := by simpa [d.app_pi] using h B.group (fun x _ => v x) y k

theorem Along.mono {d : Mat m n} {R R' : m → n → Prop} (h : Along d R) (l : ∀ x y, R x y → R' x y) : Along d R' :=
  fun H v y k => h H v y fun x r => k x (l x y r)

section
variable [Fintype m] [Fintype n] {A B : m → Ω.Sub Unit}

theorem mask_mem (p) {v} (h : v ∈ Cube.sum A) : (mask p).app v ∈ Cube.sum A := by
  classical exact Cube.mem_sum.2 fun x => by by_cases e : p x <;> simp [mask_app, e, Cube.mem_sum.1 h]

theorem Cx.isSub_sum {X : Cx m} {R} (h : Along X.d R) (l : ∀ x y, R x y → A x ≤ A y) : X.IsSub (Cube.sum A) :=
  ⟨fun k => Cube.mem_sum.2 fun y => Along.apply_mem h fun x r => l x y r (Cube.mem_sum.1 k x), fun _ _ => mask_mem _⟩

theorem class_sum (C : Class Ω) (h : ∀ x, C (A x)) : C (Cube.sum A) := C.inter fun x => C.comap (h x)
theorem sum_mono (h : ∀ x, A x ≤ B x) : Cube.sum A ≤ Cube.sum B := fun _ k => Cube.mem_sum.2 fun x => h x (Cube.mem_sum.1 k x)
theorem sum_inf : Cube.sum (fun x => A x ⊓ B x) = Cube.sum A ⊓ Cube.sum B := by ext; simp [forall_and]
theorem sum_const (X : Ω.Sub Unit) : Cube.sum (fun _ : m => X) = X.pow m := rfl

theorem sum_sup : Cube.sum (fun x => A x ⊔ B x) = Cube.sum A ⊔ Cube.sum B := by
  refine le_antisymm (fun v h => ?_) (sup_le (sum_mono fun _ => le_sup_left) (sum_mono fun _ => le_sup_right))
  choose b p q using fun x => mem_sup_iff.1 (Cube.mem_sum.1 h x)
  exact mem_sup_iff.2 ⟨(b · ()), Cube.mem_sum.2 p, Cube.mem_sum.2 q⟩

theorem excess_sum_le [Tensor Ω] [Complete Ω] [IsRich Ω] : exc (Cube.sum A) (Cube.sum B) ≤ ∑ x, exc (A x) (B x) :=
  (Nearly.sum univ fun x _ => (nearly_subset_quotRank (A x) (B x)).comp (.ofMat (.pull fun _ => x))).excess_le_of_nearly (by simp +contextual)

end

section
variable [LinearOrder I]

theorem cube_app (v : Finset I → E) (s) : (Cube.d I).app v s = ∑ c ∈ s, (-1 : ℤ) ^ #(s.filter (· < c)) • v (s.erase c) := by simp [Cube.d]

theorem cube_along' : Along (Cube.d I) fun s t => ∃ c ∈ t, t.erase c = s :=
  fun _ v s h => cube_app v s ▸ sum_mem fun c k => zsmul_mem (h _ ⟨c, k, rfl⟩) _

variable (I) in
@[simps deg] def cube : Cx (Finset I) where
  d := Cube.d I
  deg := card
  sq {E} _ v := by
    have (v : Finset I → E) : (Cube.d I).app v = SteinbergRankThree.Lam.kos (R := ℤ) 1 v := by rw [Cube.d, Mat.of_app]; rfl
    rw [this, this, SteinbergRankThree.Lam.kos_kos (by simp)]
  along := Along.mono cube_along' fun _ _ ⟨_, k, e⟩ => e ▸ (card_erase_add_one k).symm

theorem cube_along : Along (cube I).d (· ⊆ ·) := Along.mono cube_along' fun _ _ ⟨_, _, e⟩ => e ▸ erase_subset ..

theorem isSub_cube [Fintype I] {A : Finset I → Ω.Sub Unit} (h : Monotone A) : (cube I).IsSub (Cube.sum A) := Cx.isSub_sum cube_along fun _ _ l => h l

theorem cube_map [LinearOrder J] (e : J ↪o I) (v : Finset I → E) (s : Finset J) :
    (cube I).d.app v (s.map e.toEmbedding) = (cube J).d.app (fun s => v (s.map e.toEmbedding)) s := by
  simp [cube, cube_app, filter_map, Function.comp_def, map_erase]

def lower (c : I) : Mat (Finset I) (Finset I) := .of fun v s => if c ∈ s then 0 else (-1 : ℤ) ^ #(s.filter (· < c)) • v (insert c s)

theorem lower_along (c : I) : Along (lower c) fun s t => c ∉ t ∧ s = insert c t := fun H v s h => by
  rw [lower, Mat.of_app]; split_ifs with k; exacts [zero_mem _, zsmul_mem (h _ ⟨k, rfl⟩) _]

theorem lower_d (c : I) (v : Finset I → E) : (cube I).d.app ((lower c).app v) + (lower c).app ((cube I).d.app v) = v := by
  ext s
  simp only [cube, Pi.add_apply, lower, Mat.of_app, cube_app]
  by_cases h : c ∈ s
  · rw [sum_eq_single_of_mem c h fun i _ n => by simp [h, n.symm]]
    simp [h, filter_erase, smul_smul, ← mul_pow]
  rw [ite_eq_right h, sum_insert h, smul_add, add_left_comm, smul_sum, ← sum_add_distrib, sum_eq_zero fun i k => ?_]
  · simp [h, filter_insert, smul_smul, ← mul_pow]
  have n : c ≠ i := by grind
  rw [erase_insert_of_ne n, ite_eq_right (by simp [h]), smul_smul, smul_smul, ← add_smul, filter_insert, filter_erase]
  rcases n.lt_or_gt with l | l
  · simp [l, l.not_gt, h, pow_succ, mul_comm]
  · rw [ite_eq_right l.not_gt, ← card_erase_add_one (s := s.filter (· < c)) (a := i) (by simp [*]), pow_succ]; simp [mul_comm]

theorem coh_cube [Tensor Ω] [Fintype I] (A B : Finset I → Ω.Sub Unit) (k) : (cube I).coh (Cube.sum A) (Cube.sum B) (· = k) = Cube.coh A B k := by
  unfold Cx.coh Cube.coh Cube.part; congr 2; ext v
  simp only [Lin.Sub.mem_inf, Cube.mem_sum, Cx.mem_only, funext_iff, Cx.degreeProjection_app, cube_deg, ← forall_and]
  exact forall_congr' fun s => by split_ifs <;> simp +contextual [funext_iff, eq_comm]

structure Cx.Cubical (X : Cx m) (f : m → Finset I × τ) [Preorder τ] : Prop where
  along : Along X.d fun x y => f x ≤ f y
  lower (c) : ∃ l : Mat m m, (Along l fun x y => c ∉ (f y).1 ∧ f x = (insert c (f y).1, (f y).2)) ∧
    ∀ {E : Type} [AddCommGroup E] (v : m → E), X.d.app (l.app v) + l.app (X.d.app v) = v

theorem cubical_cube : (cube I).Cubical (·, ()) :=
  ⟨Along.mono cube_along fun _ _ l => ⟨l, le_rfl⟩, fun c => ⟨_, Along.mono (lower_along c) (by simp), lower_d c⟩⟩

variable [Preorder τ]

theorem cubical_prod {X : Cx m} {f : m → τ} (h : Along X.d fun x y => f x ≤ f y) : ((cube I).prod X).Cubical fun p => (p.1, f p.2) := by
  refine ⟨Along.mono (Cx.prod_along _ _ cube_along h) (by simp +contextual [or_imp]), fun c => ⟨(lower c).left m, fun H v p k => ?_, fun v => ?_⟩⟩
  · rw [Mat.left_app]; exact lower_along c H _ _ fun s e => k _ (by simpa)
  ext ⟨s, x⟩
  rw [← congrFun (lower_d c fun s => v (s, x)) s]
  by_cases k : c ∈ s <;> simp [Cx.prod_d, lower, k, app_fun_smul, pow_succ, smul_smul, mul_comm]
  abel

variable [Tensor Ω] [Complete Ω] [IsRich Ω] [Fintype m]

theorem Cx.Cubical.coh_cut {X : Cx m} {f : m → Finset I × τ} (h : X.Cubical f) {A : I → Finset I → τ → Ω.Sub Unit} {K : Finset I → Finset I → τ → Ω.Sub Unit}
    (mono : ∀ t, Monotone (K t).uncurry) (step : ∀ c t s a, K (insert c t) s a = K t s a ⊔ A c (s.erase c) a) (e : 0 ≤ ε)
    (reg : ∀ c t s a, c ∉ t → c ∉ s → exc (A c s a ⊓ K t (insert c s) a) (K t s a) ≤ ε) (t) :
    X.coh (Cube.sum fun x => K t (f x).1 (f x).2) (Cube.sum fun x => K ∅ (f x).1 (f x).2) ≤ #t * (Fintype.card m * ε) := by
  have sub (t) : X.IsSub (Cube.sum fun x => K t (f x).1 (f x).2) := Cx.isSub_sum h.along fun _ _ l => mono t l
  induction t using Finset.induction with
  | empty => exact X.coh_le_quotRank.trans (by simp)
  | insert c t n ih =>
    have l (s a) : K ∅ s a ≤ K t s a := t.induction le_rfl fun c t _ l => step c t s a ▸ le_sup_of_le_left l
    rw [card_insert_of_notMem n, Nat.cast_succ, add_one_mul, add_comm]
    refine (X.coh_middle (sum_mono fun _ => l ..) (le_sup_of_le_right (sum_mono (by simp [step]))) (sub _)).trans (add_le_add ?_ ih)
    obtain ⟨r, along, d⟩ := h.lower c
    have key := nearly <| (excess_sum_le (A := fun x => if c ∈ (f x).1 then ⊥ else K t (f x).1 (f x).2 ⊔ A c (f x).1 (f x).2 ⊓ K t (insert c (f x).1) (f x).2)
      (B := fun x => K t (f x).1 (f x).2)).trans (sum_le_card_nsmul _ _ ε fun x _ => by
        split_ifs with k; exacts [(excess_eq_zero₂.2 bot_le).trans_le e, by rw [sup_comm, excess_sup_left₄]; exact reg _ _ _ _ n k])
    rw [nsmul_eq_mul] at key
    refine X.coh_le ((key.comp (.ofMat (r.comp X.d))).lift 1 (Cube.sum fun x => A c ((f x).1.erase c) (f x).2)
      (Cube.sum fun x => K t (f x).1 (f x).2)) fun v a _ z p => ?_
    simp only [step, sum_sup] at a
    obtain ⟨u, a, b⟩ := mem_sup_iff.1 a
    obtain ⟨w, a, b, p⟩ := p u a b
    have dw : X.d.app w ∈ Cube.sum fun x => K t (f x).1 (f x).2 := by simpa [-Cube.mem_sum] using sub_mem z ((sub t).d b)
    have rw' : r.app w ∈ Cube.sum fun x => K (insert c t) (f x).1 (f x).2 := Cube.mem_sum.2 fun y => Along.apply_mem along fun x k =>
      step .. ▸ inr (by simpa [k] using Cube.mem_sum.1 a x)
    have eq := eq_sub_of_add_eq' (d w)
    refine ⟨_, rw', ?_⟩
    convert add_mem b (p (Cube.mem_sum.2 fun y => ?_)) using 1
    · simp [eq]
    simp only [Lin.Map.ofMat_apply, Mat.comp_app]
    split_ifs with k
    · exact Along.apply_mem along fun x e => (e.1 k).elim
    rw [← sup_inf_assoc_of_le _ (show K t (f y).1 (f y).2 ≤ K t (insert c (f y).1) (f y).2 from mono t (b := (insert c _, _)) ⟨subset_insert .., le_rfl⟩)]
    refine ⟨?_, Along.apply_mem along fun x e => by simpa [e] using Cube.mem_sum.1 dw x⟩
    simpa [eq, step, k] using Cube.mem_sum.1 (sub_mem (sum_mono (by simp [step]) a) ((sub (insert c t)).d rw')) y

end

theorem exists_split {S T : Set Site} (s : S.Countable) (t : T.Countable) (d : Disjoint S T) : ∃ U, S ⊆ U ∧ T ⊆ Uᶜ ∧ ¬U.Countable ∧ ¬Uᶜ.Countable := by
  obtain ⟨Z, h, k⟩ := exists_zones (V := ![S, T]) Set.countable_empty (by simp [Fin.forall_fin_two, *]) (by simp) (by simp [Pairwise, Fin.forall_fin_two, d, d.symm])
  have l := (k zero_ne_one).subset_compl_left
  exact ⟨Z 0, (h 0).1, (h 1).1.trans l, (h 0).2.1, fun c => (h 1).2.1 (c.mono l)⟩

variable [Tensor Ω] [Complete Ω] [IsRich Ω] [Fintype J] [LinearOrder J]

variable (Ω J) in
structure Pattern (s : Finset ι) where
  m : Type
  [fintype : Fintype m]
  cx : Cx m
  face : m → ι → Finset J
  base : m
  along : Along cx.d fun x y => face x ≤ face y
  deg_eq (x) : cx.deg x = 0 ↔ x = base
  face_eq (x) : (∀ i ∈ s, face x i = ∅) ↔ x = base
  coh_le {Z : ι → Set Site} {A B : ι → Finset J → Ω.Sub Unit} {c : ι → ℝ} {ε : ℝ} {d D : ℕ} : d * #s ≤ D → (∀ i, (Z i).Countable) →
    Pairwise (fun i j => Disjoint (Z i) (Z j)) →
    (∀ i t, On (Z i) (A i t) ∧ On (Z i) (B i t)) → (∀ i, Monotone (A i) ∧ Monotone (B i)) →
      (∀ i, (cube J).coh (Cube.sum (A i)) (Cube.sum (B i)) (· < D) ≤ c i ∧ (cube J).coh (Cube.sum (A i)) (Cube.sum (B i)) (· < d) ≤ ε * c i) →
        letI h := cx.coh (Cube.sum fun x => s.inf fun i => A i (face x i)) (Cube.sum fun x => s.sup fun i => B i (face x i)) (· < D)
        h ≤ ∏ i ∈ s, c i ∧ cx.coh (Cube.sum fun x => s.inf fun i => A i (face x i)) (Cube.sum fun x => s.sup fun i => B i (face x i)) (· < d * #s) ≤
          #s * ε * ∏ i ∈ s, c i

attribute [instance] Pattern.fintype

instance (s : Finset ι) : Nonempty (Pattern Ω J s) := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact ⟨Unit, ⟨0, 0, by simp, by simp [Along]⟩, ⊥, (), by simp [Along], by simp, by simp, fun _ _ _ _ _ _ =>
      ⟨(Cx.coh_le_quotRank _).trans ((excess_le_rk₂ ..).trans (rk_le_one _)), by simp⟩⟩
  | insert i s n ih =>
    obtain ⟨X⟩ := ih
    let f (p : Finset J × X.m) := Function.update (X.face p.2) i p.1
    have old (p) (j) (h : j ∈ s) : f p j = X.face p.2 j := Function.update_of_ne (ne_of_mem_of_not_mem h n) ..
    have new (p) : f p i = p.1 := Function.update_self ..
    have along : Along ((cube J).prod X.cx).d fun p q => f p ≤ f q := Along.mono (Cx.prod_along _ _ cube_along X.along) <| by
      rintro p q (h | h) <;> simp [f, update_le_update_iff, h]
      exact fun j _ => h.2 j
    refine ⟨_, (cube J).prod X.cx, f, (∅, X.base), along, by simp [X.deg_eq], by simp +contextual [new, old, X.face_eq], ?_⟩
    intro Z A B c ε d D le z dis o mono h
    rw [card_insert_of_notMem n, mul_add_one, add_comm _ d] at le
    obtain ⟨total, low⟩ := X.coh_le (le_of_add_le_right le) z dis o mono h
    obtain ⟨U, p, q, u, u'⟩ := exists_split (z i) (s.countable_toSet.biUnion fun j _ => z j) (by simpa using fun j k => dis (by grind))
    have sa := Cx.isSub_sum (A := fun x => (insert i s).inf fun j => A j (f x j)) along fun _ _ l => inf_mono_fun fun j _ => (mono j).1 (l j)
    have sb := Cx.isSub_sum (A := fun x => (insert i s).sup fun j => B j (f x j)) along fun _ _ l => sup_mono_fun fun j _ => (mono j).2 (l j)
    have ea : (Cube.sum fun x => (insert i s).inf fun j => A j (f x j)) = (Cube.sum (A i)).tens (Cube.sum fun x => s.inf fun j => A j (X.face x j)) := by
      ext; simp +contextual [new, old, forall_and, forall_comm (α := X.m) (β := Finset J)]
    have eb : (Cube.sum fun x => (insert i s).sup fun j => B j (f x j)) =
        (Cube.sum (B i)).left _ ⊔ (Cube.sum fun x => s.sup fun j => B j (X.face x j)).right _ := by
      simp only [sup_insert, new, sum_sup, fun x => sup_congr rfl fun j h => congrArg (B j) (old x j h)]
      congr 1 <;> ext <;> simp [forall_comm (α := X.m) (β := Finset J)]
    rw [ea] at sa ⊢; rw [eb] at sb ⊢
    rw [Set.iUnion₂_subset_iff] at q
    obtain ⟨a, b⟩ := (cube J).coh_prod X.cx (isSub_cube (mono i).1) (isSub_cube (mono i).2)
      (Cx.isSub_sum X.along fun _ _ l => inf_mono_fun fun j _ => (mono j).1 (l j)) (Cx.isSub_sum X.along fun _ _ l => sup_mono_fun fun j _ => (mono j).2 (l j))
      sa sb u u' (class_sum _ fun t => On.mono (o i t).1 p) (class_sum _ fun t => On.mono (o i t).2 p)
      (class_sum _ fun _ => Class.finsetInf _ fun j k => On.mono (o j _).1 (q j k)) (class_sum _ fun _ => Class.finsetSup _ fun j k => On.mono (o j _).2 (q j k))
      d (d * #s) D
    have x := (Cx.coh_nonneg _).trans (h i).1
    rw [prod_insert n, card_insert_of_notMem n, mul_add_one, add_comm _ d]
    refine ⟨a.trans (mul_le_mul (h i).1 total (by simp) x), (b le).trans ((add_le_add (mul_le_mul (h i).2 total (by simp) ((Cx.coh_nonneg _).trans (h i).2))
      (mul_le_mul (h i).1 low (by simp) x)).trans_eq (by push_cast; ring))⟩

end SteinbergForms.Cycle.Split
