import Gln.GaussianModel.SteinbergForms.Descent.Words.ModuleWords

noncomputable section

namespace SteinbergForms.ModuleWords
open GaussianFoundations Finset
variable {Ω : Lin} [Tensor Ω] {I Θ : Type} [Fintype I] [DecidableEq I] [Fintype Θ] {ι : Type*}
set_option linter.unusedSectionVars false

structure Exact (X Y Z : Obj Ω) : Prop where
  top : X.top ≤ Y.top
  rel : X.rel ≤ Y.rel
  top_eq : Z.top = Y.top
  rel_eq : Z.rel = Y.rel ⊔ X.top

theorem Exact.excess_eq_of_exact {X Y Z : Obj Ω} (h : Exact X Y Z) : exc (X.top ⊓ Y.rel) X.rel = Z.dim + X.dim - Y.dim := by
  rw [excess_of_ge₂ (le_inf X.le h.rel), Obj.dim, Obj.dim, Obj.dim, excess_of_ge₂ X.le, h.top_eq, h.rel_eq]
  linarith [exc_eq_exc_sup_add h.top Y.rel, GaussianFoundations.excess_eq_rank_sub_rank_inf₂ X.top Y.rel]

theorem Exact.mul {X Y Z R : Obj Ω} (h : Exact X Y Z) (i : Indep Y.rel R.top) (j : Indep X.top R.top) : Exact (X * R) (Y * R) (Z * R) :=
  ⟨inf_le_inf_right _ h.top, sup_le_sup (inf_le_inf_right _ h.rel) (inf_le_inf_right _ h.top), congr($h.top_eq ⊓ _),
    by rw [Obj.mul_rel, h.rel_eq, h.top_eq, i.sup_inf j, sup_right_comm]; rfl⟩

theorem Exact.mod {X Y Z : Mod Ω I} {t} (h : Exact (X t) (Y t) (Z t)) (ρ) : Exact (X.mod ρ t) (Y.mod ρ t) (Z.mod ρ t) :=
  ⟨h.top, sup_le_sup h.rel (inf_le_inf_right _ h.top), h.top_eq, by rw [Mod.mod_rel, h.rel_eq, h.top_eq, sup_right_comm]; rfl⟩

variable {π : LetterRoles I} {B : ℝ} {η u v : ι → ℝ} {C : ι → Class Ω} {R : ι → Obj Ω} {tail : Θ → List I}

theorem near_exact {K : ∀ i, SecondFactorBundle π B (η i) (C i)} {X Y Z : ι → Mod Ω I} (x : ∀ i, (K i).Tame (u i) (X i)) (y : ∀ i, (K i).Tame (u i) (Y i))
    (z : ∀ i, (K i).Fits (u i) (Z i)) (e : ∀ i t, Exact (X i t) (Y i t) (Z i t)) (l : ∀ i, (Z i ∅).dim + (X i ∅).dim - (Y i ∅).dim ≤ η i * u i)
    (r : (stem K).IsRegular v R) : letI f (V : ι → Mod Ω I) (i) := ((V i * (K i).N).mod (K i).ρ {π.j} * R i).dim
      Near (fun i => η i * (u i * ((K i).unit * v i))) (fun i => f Z i + f X i) (f Y) := by
  have k (i t) : Exact ((K i).module (X i) (R i) t) ((K i).module (Y i) (R i) t) ((K i).module (Z i) (R i) t) :=
    (e i t).mul (On.indep_compl ((y i).lies t).rel (r.twigs i t).top) (On.indep_compl ((x i).lies t).top (r.twigs i t).top)
  have h := (splits_module x r).flat (j := π.j) (t := ∅) (c := ∅) (t' := ∅) (c' := ∅) (regular_module x r ∅) (by simp [π.j_mem])
    (by simpa using π.spare_subset) π.many (splits_module y r) le_rfl (by simp) (by simp) (by simp) (by simp)
    (by simpa using (mem_sdiff.1 (π.subset (mem_insert_self ..))).2) (by simp) (by simp)
  simp only [Mod.cut_empty, insert_empty_eq] at h
  simp only [← mod_module (x · |>.toFits) r.1, ← mod_module (y · |>.toFits) r.1, ← mod_module z r.1]
  refine ⟨Small.mono (h (Small.mono ((Small.of_le l).mul (r.small_colouredForest ∅) (by simp)).cast fun i => ?_)) fun i => ((k i _).mod _).excess_eq_of_exact.ge,
    .of_nonpos fun i => sub_nonpos.2 (sub_nonneg.1 ((exc_nonneg ..).trans_eq ((k i _).mod _).excess_eq_of_exact))⟩
  rw [(k i ∅).excess_eq_of_exact, dim_module (x · |>.toFits) r.1, dim_module (y · |>.toFits) r.1, dim_module z r.1]; linarith

structure Stage (π : LetterRoles I) (tail : Θ → List I) (B η : ℝ) (C : Class Ω) extends K : SecondFactorBundle π B η C where
  flat : Fin (π.d + 1) → Mod Ω I
  wild : Fin (π.d + 1) → Mod Ω I
  (uf uw : Fin (π.d + 1) → ℝ)
  flat_spec (a : Fin (π.d + 1)) : K.Fits (uf a) (flat a) ∧ K.Solves (uf a) (flat a)
  wild_spec (a : Fin (π.d + 1)) : K.Fits (uw a) (wild a) ∧ K.Solves (uw a) (wild a) ∧ ∀ t, (wild a t).In C
  dim_eq (a : Fin (π.d + 1)) (t : Finset I) : (flat a t).dim / uf a = (wild a t).dim / uw a
  defect (a : Fin (π.d + 1)) : ∀ f l n, π.Rainbow f → f.Sublist l → l.Nodup → homol 0 (flat a) (pattern l f) n ≤ η * uf a
  Z : Type
  [fintype : Fintype Z]
  split : Z → Mod Ω I
  us : Z → ℝ
  (twist order : Z → ℕ)
  tame (z : Z) : K.Tame (us z) (split z)
  order_le (z : Z) : order z ≤ 2 * π.d
  exact (z : Z) : ∀ o, order z = o + 1 → ∃ x y, (order x = o ∧ order y = o ∧ twist x = twist z ∧ twist y = twist z + 1) ∧ us x = us z ∧ us y = us z ∧
    (∀ t, Exact (split x t) (split y t) (split z t)) ∧ (split z ∅).dim + (split x ∅).dim - (split y ∅).dim ≤ η * us z
  empty : ∀ o, π.d < o → o ≤ 2 * π.d → ∃ z, order z = o ∧ twist z = 0 ∧ (split z {π.j}).dim ≤ η * us z
  p : Fin (π.d + 1) → Θ → Z → ℝ
  P : ℕ → ℝ
  p_spec (a : Fin (π.d + 1)) (θ : Θ) : (∀ z, 0 ≤ p a θ z) ∧ ∑ z, p a θ z ≤ 1
  P_spec : 0 < P 0 ∧ ∀ o, |P o| ≤ B
  sum_eq (a : Fin (π.d + 1)) (f : ℕ → ℕ → ℝ) : ∑ θ, (-1) ^ (tail θ).length * ∑ z, p a θ z * f (order z) (twist z) = ∑ o ∈ range (π.d + 1), P o * f o a
  dim_wild (a : Fin (π.d + 1)) (θ : Θ) : ∀ w ∈ words π.letters (π.j :: tail θ) [],
    |(wild a w.toFinset).dim / uw a - ∑ z, p a θ z * ((split z w.toFinset).dim / us z)| ≤ η
  coker_wild (a : Fin (π.d + 1)) (θ : Θ) (n : ℕ) (R : Obj Ω) : R.In C → R.In (On privᶜ) → letI W := words π.letters (π.j :: tail θ) []
    letI f (V) := size (K.module V R) W - rank q (K.module V R) (deg W n) W
    f (wild a) / uw a ≤ ∑ z, p a θ z * (f (split z) / us z) + η * ∑ w : Word I, (N w.1.toFinset * R).dim
  limit : ℕ → Obj Ω
  ul : ℕ → ℝ
  limit_spec : 0 < ul 0 ∧ On priv (limit 0).top ∧ On (priv ∪ mark) (limit 0).rel ∧ (limit 0).In C ∧ (limit 0).dim ≤ B * (ul 0 * unit)
  merge (z : Z) (R : Obj Ω) (X : Ω.Sub Unit) : order z = 0 → On (priv ∪ mark)ᶜ R.top → On privᶜ R.rel → On (priv ∪ mark)ᶜ X → X ≤ R.rel →
    |((split z * N).mod ρ {π.j} * R).dim / us z - (limit (twist z) * R).dim / ul (twist z)| ≤ η * unit * exc R.top X

attribute [instance] Stage.fintype

namespace Stage
variable (S : ∀ i, Stage π tail B (η i) (C i))

abbrev stem : Stem Ω I η := ModuleWords.stem fun i => (S i).K
def value (R : ι → Obj Ω) (i) (z : (S i).Z) : ℝ := (((S i).split z * (S i).N).mod (S i).ρ {π.j} * R i).dim / (S i).us z
def twists (R : ι → Obj Ω) (i : ι) (m : ℕ) : ℝ := ((S i).limit m * R i).dim / (S i).ul m

def euler (R : ι → Obj Ω) (i : ι) (a : Fin (π.d + 1)) : ℝ := (∑ n ∈ range (π.length + 1), (-1) ^ n * homol (S i).q ((S i).module ((S i).wild a) (R i)) π.all n) / (S i).uw a

variable {S}

theorem near_value (r : (stem S).IsRegular v R) : Near (fun p : Σ i, (S i).Z => η p.1 * ((S p.1).unit * v p.1)) (fun p => value S R p.1 p.2)
    fun p => (fwdDiff 1)^[(S p.1).order p.2] (twists S R p.1) ((S p.1).twist p.2) := by
  obtain ⟨X, x, b⟩ := r.bound
  obtain ⟨c, c0, one⟩ := (Small.of_le fun i => le_refl (η i * (S i).unit)).mul b (by simp)
  let T := Σ i, {p : (S i).Z × (S i).Z × (S i).Z // (S i).us p.1 = (S i).us p.2.2 ∧ (S i).us p.2.1 = (S i).us p.2.2 ∧
    (∀ t, Exact ((S i).split p.1 t) ((S i).split p.2.1 t) ((S i).split p.2.2 t)) ∧
      ((S i).split p.2.2 ∅).dim + ((S i).split p.1 ∅).dim - ((S i).split p.2.1 ∅).dim ≤ η i * (S i).us p.2.2}
  have k := near_exact (ι := T) (K := fun p => (S p.1).K) (u := fun p => (S p.1).us p.2.1.2.2) (X := fun p => (S p.1).split p.2.1.1)
    (Y := fun p => (S p.1).split p.2.1.2.1) (fun p => p.2.2.1 ▸ (S p.1).tame _) (fun p => p.2.2.2.1 ▸ (S p.1).tame _) (fun p => ((S p.1).tame _).toFits)
    (·.2.2.2.2.1) (·.2.2.2.2.2) (r.comp Sigma.fst)
  obtain ⟨e, e0, two⟩ := (Near.div (v := fun p : T => η p.1 * (S p.1).unit * v p.1) (u := fun p => (S p.1).us p.2.1.2.2) k.cast fun p => ((S p.1).tame _).pos).abs
  have key (i o) : ∀ z, (S i).order z = o → |value S R i z - (fwdDiff 1)^[o] (twists S R i) ((S i).twist z)| ≤ (2 ^ o * (c + e) - e) * |η i * (S i).unit * v i| := by
    induction o with
    | zero => exact fun z h => (((S i).merge z _ _ h (r.top i) (r.rel i) (x i).1 (x i).2).trans (one i)).trans_eq (by simp)
    | succ o ih =>
      intro z h
      obtain ⟨x, y, ⟨a, b, c, d⟩, h⟩ := (S i).exact z o h
      have s := abs_le.1 (two ⟨i, (x, y, z), h⟩); have a := abs_le.1 (ih x a); have b := abs_le.1 (ih y b)
      simp only [value, c, d, h.1, h.2.1, add_div] at a b s ⊢
      rw [Function.iterate_succ_apply', fwdDiff, abs_le, pow_succ]; constructor <;> linarith [a.1, a.2, b.1, b.2, s.1, s.2]
  refine .of_abs ⟨2 ^ (2 * π.d) * (c + e), by positivity, fun p => (key p.1 _ p.2 rfl).trans ?_⟩
  rw [mul_assoc (η p.1)]; grw [(S p.1).order_le, sub_le_self _ e0]; simp

variable (inj : tail.Injective) (all : Set.range tail = {t | t.Sublist π.l})
include inj all

set_option maxHeartbeats 800000 in
theorem near_euler (r : (stem S).IsRegular v R) (mem : ∀ i, (R i).In (C i)) (a) :
    Small (fun i => η i * ((S i).unit * v i)) (fun i => homol (S i).q ((S i).module ((S i).wild a) (R i)) π.all (π.length + 1) / (S i).uw a) ∧
      Near (fun i => η i * ((S i).unit * v i)) (-euler S R · a) fun i => ∑ o ∈ range (π.d + 1), (S i).P o * (fwdDiff 1)^[o] (twists S R i) a := by
  classical
  set g := fun i => η i * ((S i).unit * v i)
  have f (i) := ((S i).wild_spec a).1
  let W (θ) := words π.letters (π.j :: tail θ) []
  let U (i) := (S i).module ((S i).wild a) (R i)
  let M (θ i) (f : Mod Ω I → ℝ) := ∑ z, (S i).p a θ z * (f ((S i).module ((S i).split z) (R i)) / (S i).us z)
  have sizes (θ) {G} (l : G ⊆ W θ) : Near g (fun i => size (U i) G / (S i).uw a) fun i => M θ i (size · G) := by
    refine (Near.sum (s := {w : Word I | w.1 ∈ G}) fun w m => (Near.of_abs (.of_le fun i => (S i).dim_wild a θ w (l (mem_filter.1 m).2))).mul
      (r.small_colouredForest w.1.toFinset) (by simp)).congr fun i => ?_
    have e (z t) : ((S i).module ((S i).split z) (R i) t).dim = _ * ((S i).N t * R i).dim := Obj.dim_mul (((S i).tame z).lies t) (r.twigs i t)
    simp only [M, U, size_eq, dim_module f r.1, e, sum_div, sum_mul, mul_sum]; rw [sum_comm]; congr! 2; ring; congr! 1; ring
  let s (n i) := ∑ θ, M θ i (size · (deg (W θ) n))
  let k (n i) := ∑ θ, M θ i (rank (S i).q · (deg (W θ) n) (W θ))
  have t (i n) := sum_tails (S := π.letters) π.nodup_cons (fun k m => π.off_letters k (.tail _ m)) inj all (S i).q (U i) n
  have one (n) : Near g (fun i => size (U i) (deg π.all n) / (S i).uw a) (s n) :=
    (Near.sum (s := univ) fun θ _ => sizes θ (G := deg (W θ) n) fun _ => And.left).congr fun i => by rw [← sum_div, (t i n).1]
  have two (n) : Small g fun i => k n i - rank (S i).q (U i) (deg π.all n) π.all / (S i).uw a := by
    have b := (Small.of_le fun i => le_refl (η i)).mul (.sum (s := univ) fun (w : Word I) _ => r.small_colouredForest w.1.toFinset) fun _ => sum_nonneg (by simp)
    refine (Small.sum (s := univ) fun θ _ => (sizes θ .rfl).ge.add b).mono fun i => ?_
    refine (sub_le_sub_left (div_le_div_of_nonneg_right (t i n).2 (f i).pos.le) _).trans ?_
    rw [sum_div, ← sum_sub_distrib]; refine sum_le_sum fun θ _ => ?_
    have := (S i).coker_wild a θ n (R i) (mem i) (r.off i)
    simp only [sub_div, mul_sub, sum_sub_distrib] at this; simp only [M, U, W]; linarith
  let Δ (i) (z : (S i).Z) := (fwdDiff 1)^[(S i).order z] (twists S R i) ((S i).twist z)
  have three (n) (l : n ≤ π.length + 1) : Near g (fun i => s n i - k n i - k (n + 1) i)
      fun i => ∑ θ, if n = (tail θ).length + 1 then ∑ z, (S i).p a θ z * Δ i z else 0 := by
    simp only [s, k, ← sum_sub_distrib]; refine .sum fun θ _ => ?_
    have h := Near.div (v := fun p : Σ i, (S i).Z => g p.1) (u := fun p => (S p.1).us p.2) ((homol_tame (K := fun p : Σ i, (S i).Z => (S p.1).K)
      (fun p => (S p.1).tame p.2) (r.comp Sigma.fst) (all.le ⟨θ, rfl⟩) l).cast fun _ => by simp only [g]; ring) fun p => ((S p.1).tame _).pos
    refine ((Near.mean (u := g) (f := fun i z => homol (S i).q ((S i).module ((S i).split z) (R i)) (W θ) n / (S i).us z)
      (g := fun i z => if n = (tail θ).length + 1 then Δ i z else 0) (h.trans ?_) fun i => ((S i).p_spec a θ).1).weaken fun i => ?_).congr fun i => ?_
    · split; exacts [near_value r, .of_eq (by simp)]
    · rw [abs_mul, abs_of_nonneg (sum_nonneg fun z _ => ((S i).p_spec a θ).1 z)]; exact mul_le_of_le_one_left (abs_nonneg _) ((S i).p_spec a θ).2
    · simp [homol, M, sub_div, mul_sub]
  have len (θ) : (tail θ).length < π.length := by have := π.short 0; have := List.Sublist.length_le (all.le ⟨θ, rfl⟩); simp at *; omega
  have gap := (three _ le_rfl).le
  simp only [Nat.add_right_cancel_iff, (len _).ne', if_false, sum_const_zero, sub_zero] at gap
  refine ⟨(((one (π.length + 1)).le.add gap).add ((two (π.length + 1)).add (two (π.length + 1 + 1)))).mono fun i => by simp only [homol, sub_div]; linarith, ?_⟩
  have low := Small.div (v := g) ((neg_homol f (fun i => ((S i).wild_spec a).2.1) r.1 (π.length + 1)).cast fun _ => by simp only [g]; ring) (f · |>.pos)
  have four : Near g (k (π.length + 1)) fun i => rank (S i).q (U i) (deg π.all (π.length + 1)) π.all / (S i).uw a :=
    ⟨two _, (((one (π.length + 1)).le.add gap).add (low.add (two (π.length + 1 + 1)))).mono fun i => by simp only [homol, sub_div, neg_div]; linarith⟩
  refine (((Near.sum (s := range (π.length + 1)) fun n _ => (one n).const_mul ((-1) ^ n)).add (four.const_mul ((-1) ^ π.length))).add
    (.sum (s := range (π.length + 1)) fun n m => (three n (mem_range.1 m).le).const_mul ((-1) ^ n))).symm.congr fun i => ?_
  have x (m) : ∑ n ∈ range (m + 1), (-1) ^ n * (s n i - k n i - k (n + 1) i) = ∑ n ∈ range (m + 1), (-1) ^ n * s n i - (-1) ^ m * k (m + 1) i := by
    induction m with
    | zero => simp [k, M]
    | succ m h => rw [sum_range_succ, h, sum_range_succ _ (m + 1)]; ring
  have y : ∑ n ∈ range (π.length + 1), (-1) ^ n * ∑ θ, (if n = (tail θ).length + 1 then ∑ z, (S i).p a θ z * Δ i z else 0) =
      -∑ θ, (-1) ^ (tail θ).length * ∑ z, (S i).p a θ z * Δ i z := by
    simp only [mul_sum (univ : Finset Θ)]; rw [sum_comm]; simp [len, pow_succ]
  rw [x, y, ← (S i).sum_eq a fun o m => (fwdDiff 1)^[o] (twists S R i) m, euler, sum_homol]; simp only [sub_div, sum_div, mul_div_assoc]; ring

set_option maxHeartbeats 800000 in
theorem exists_side : ∃ A : (stem S).Side C (Fin (π.d + 1) × Fin (π.length + 2)), (∀ a i, A.flat a i = (S i).piece ((S i).flat a.1) a.2 ∧
    A.uf a i = (S i).uf a.1 * (S i).unit / Nat.card (Word I) ∧ A.wild a i = (S i).piece ((S i).wild a.1) a.2 ∧
      A.uw a i = (S i).uw a.1 * (S i).unit / Nat.card (Word I)) ∧ ∀ i, A.limit i = (S i).limit 0 ∧ A.ul i = (S i).ul 0 * (S i).unit / (S i).P 0 ^ (π.d + 1) := by
  classical
  have : Nonempty (Word I) := ⟨[], .nil⟩
  have w : (0 : ℝ) < Nat.card (Word I) := Nat.cast_pos.2 Nat.card_pos
  have bP (o) : Bounded fun i => (S i).P o := Small.of_le_mul (B := B) fun i => by simpa using (S i).P_spec.2 o
  obtain ⟨c, bc, inv⟩ := exists_inverse (κ := {p : (ι → ℝ) × (ι → Obj Ω) // (stem S).IsRegular p.1 p.2 ∧ ∀ i, (p.2 i).In (C i)}) (d := π.d)
    (u := fun r i => η i * ((S i).unit * r.1.1 i)) (f := fun r => twists S r.1.2) (g := fun r i a => -euler S r.1.2 i (.ofNat _ a)) bP
    (fun r a l => by simpa only [Fin.val_ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_of_le l)] using (near_euler inj all r.2.1 r.2.2 (.ofNat _ a)).2) fun ⟨(v, R), r, _⟩ o a b => by
      choose z x y h using fun i => (S i).empty o a b
      have f (i) := ((S i).tame (z i)).toFits
      have n := (near_value r).symm.comp fun i => ⟨i, z i⟩
      simp only [x, y] at n
      refine n.trans ⟨.mono (.div (v := fun i => η i * ((S i).unit * v i)) ((Small.of_le h).mul (r.small_colouredForest {π.j}) (by simp)).cast (f · |>.pos)) fun i => ?_,
        .of_nonpos fun i => sub_nonpos.2 (div_nonneg Obj.dim_nonneg (f i).pos.le)⟩
      rw [sub_zero, value, ← mod_module f r.1, ← dim_module f r.1]; exact div_le_div_of_nonneg_right (excess_mono₃ le_rfl le_sup_left) (f i).pos.le
  have unit : (stem S).IsRoot (fun _ => 1) fun _ => ⟨⊤, ⊥, le_top⟩ := ⟨fun _ => Class.top _, fun _ => Class.bot _, fun _ => ⊥, by simp, .of_le (by simp)⟩
  have spec {u : ι → ℝ} {V : ι → Mod Ω I} (f : ∀ i, (S i).Fits (u i) (V i)) (b) : (∀ i, 0 < u i * (S i).unit / Nat.card (Word I) ∧ (stem S).Holds i ((S i).piece (V i) b)) ∧
      Small (fun i => u i * (S i).unit / Nat.card (Word I)) fun i => ((S i).piece (V i) b).dim := by
    refine ⟨fun i => ⟨div_pos (mul_pos (f i).pos (S i).unit_pos) w, ?_⟩, Small.cast (((small_size (U := fun i => (S i).module (V i) ⟨⊤, ⊥, le_top⟩)
      (small_module f unit) (deg π.all b)).mul (.of_le fun _ => le_refl (Nat.card (Word I) : ℝ)⁻¹) (by simp)).mono fun i => ?_)⟩
    · have p := On.mono (S i).on_Φ Set.sdiff_subset
      have := packed_mem (K := On ((S i).priv ∪ (S i).mark)) (s := π.above b) (t := deg π.all b) (F := .univ) (On.inl p)
        fun w _ => ⟨(f i).on _, fun a _ => On.inl ((S i).on_q a)⟩
      exact ⟨Class.pack _ p (src_mem (f i).on_top), Class.inf _ this.1 this.2⟩
    have := dim_piece f unit i b
    rw [Obj.dim_mul', inf_top_eq, sup_bot_eq] at this
    exact this.trans_le (div_le_div_of_nonneg_right (sub_le_self _ (exc_nonneg ..)) w.le)
  have partner {u : ι → ℝ} {V : ι → Mod Ω I} (f : ∀ i, (S i).Fits (u i) (V i)) (s : ∀ i, (S i).Solves (u i) (V i)) (D : ι → Class Ω)
      (gap : ∀ {v R}, (stem S).IsRegular v R → (∀ i, (R i).In (D i)) →
        Small (fun i => η i * (u i * ((S i).unit * v i))) fun i => homol (S i).q ((S i).module (V i) (R i)) π.all (π.length + 1)) (b b' : ℕ)
      (e : b < π.length ∧ b' = b ∨ b = π.length ∧ b' = π.length + 1 ∨ b = π.length + 1 ∧ b' = π.length) :
      (stem S).Same D ⟨1, fun _ i => u i * (S i).unit / Nat.card (Word I), fun x i => (S i).piece (V i) (![b, b'] x)⟩ ((stem S).free (fun (w : Word I) i =>
        (if w.1 ∈ deg π.all (min b π.length) then if b < π.length then 2 else 1 else 0) * ((V i w.1.toFinset).dim / u i)) (·.1.toFinset)) := fun v R r m => by
    have h := Near.div (v := fun i => η i * v i) (g := fun _ => 0) (Near.cast ⟨by simpa only [sub_zero] using gap r m,
      by simpa only [zero_sub] using neg_homol f s r.1 _⟩) fun i => mul_pos (f i).pos (S i).unit_pos
    refine (h.const_mul (if b < π.length then 0 else 1)).congr fun i => ?_
    have (G) (c : ℝ) : ∑ w : Word I, (if w.1 ∈ G then c else 0) * ((V i w.1.toFinset).dim / u i) * (((S i).N w.1.toFinset * R i).dim / (S i).unit) =
        c * size ((S i).module (V i) (R i)) G / (u i * (S i).unit) := by
      simp only [size_eq, sum_filter, mul_sum, sum_div, dim_module f r.1]; congr! 1; split <;> ring
    simp only [Comb.on, Stem.free, ← (S i).dep, this, Fin.sum_univ_two, dim_piece f r.1, div_div_div_cancel_right₀ w.ne']
    obtain ⟨l, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := e
    · simp [LetterRoles.above, l, l.le]; ring
    all_goals simp [LetterRoles.above, rank_deg, homol]; ring
  let sign (b : ℕ) : ℝ := if b ≤ π.length then -(-1) ^ b else 0
  refine ⟨⟨fun a i => c a.1 i * sign a.2, fun a i => (S i).uf a.1 * (S i).unit / Nat.card (Word I), fun a i => (S i).uw a.1 * (S i).unit / Nat.card (Word I),
    fun a i => (S i).piece ((S i).flat a.1) a.2, fun a i => (S i).piece ((S i).wild a.1) a.2, fun i => (S i).ul 0 * (S i).unit / (S i).P 0 ^ (π.d + 1),
    fun i => (S i).limit 0, fun a => (bc a.1).mul (bounded_const _), fun i => (S i).mem.2.1,
    fun a => spec (fun i => ((S i).flat_spec a.1).1) a.2, fun a => (spec (fun i => ((S i).wild_spec a.1).1) a.2).imp_left fun h i => ⟨(h i).1, (h i).2, ?_⟩,
    ⟨fun i => ?_, ?_⟩, fun ⟨a, b⟩ => ?_, fun v R r m => ?_⟩, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
  · have := packed_mem (s := π.above a.2) (t := deg π.all a.2) (F := .univ) (U := (S i).wild a.1 * (S i).N) (S i).mem.1
      fun w _ => ⟨(((S i).wild_spec a.1).2.2 _).mul ((S i).mem.2.1 _), fun a _ => (S i).mem.2.2 a⟩
    exact .of this.1 this.2
  · have ⟨a, b, c, d, _⟩ := (S i).limit_spec
    exact ⟨div_pos (mul_pos a (S i).unit_pos) (pow_pos (S i).P_spec.1 _), ⟨b, c⟩, d⟩
  · have p (i) := pow_pos (S i).P_spec.1 (π.d + 1)
    have h := (Small.of_le_mul fun i => (S i).limit_spec.2.2.2.2).mul (Small.mono ((bP 0).pow (π.d + 1)) fun _ => le_abs_self _) (p · |>.le)
    exact ((h.mul (.of_le fun i => le_refl ((S i).P 0 ^ (π.d + 1))⁻¹) fun i => (inv_pos.2 (p i)).le).mono fun i => (mul_inv_cancel_right₀ (p i).ne' _).ge).cast
  · obtain ⟨b', e⟩ : ∃ b' : Fin (π.length + 2), b < π.length ∧ b'.1 = b ∨ b = π.length ∧ b' = π.length + 1 ∨ b = π.length + 1 ∧ b' = π.length := by
      by_cases l : b < π.length
      exacts [⟨b, .inl ⟨l, rfl⟩⟩, ⟨⟨2 * π.length + 1 - b, by omega⟩, by dsimp only; omega⟩]
    have f (i) := (S i).flat_spec a; have g (i) := (S i).wild_spec a
    have x := partner (f · |>.1) (f · |>.2) (fun _ => ⊤) (fun r _ => homol_flat (f · |>.1) (f · |>.2) (fun f h l n x y => .of_le (S · |>.defect a f l n h x y)) r) b b' e
    have y := partner (g · |>.1) (g · |>.2.1) C (fun r m => ((near_euler inj all r m a).1.small_mul_of_small_div (g · |>.1.pos)).cast) b b' e
    simp only [← Stage.dim_eq] at y
    refine ⟨(a, b'), fun w i => (if w.1 ∈ deg π.all (min b π.length) then if b < π.length then 2 else 1 else 0) * (((S i).flat a w.1.toFinset).dim / (S i).uf a),
      fun w => (bounded_const _).mul (Small.of_le_mul (B := B) fun i => ?_), by convert x using 2 <;> ext1 x <;> fin_cases x <;> rfl,
      by convert y using 2 <;> ext1 x <;> fin_cases x <;> rfl⟩
    rw [abs_of_nonneg (div_nonneg Obj.dim_nonneg (f i).1.pos.le), mul_one, div_le_iff₀ (f i).1.pos]; exact (f i).1.bound _
  refine (Near.div (v := fun i => η i * v i) (inv ⟨(v, R), r, m⟩).cast (S · |>.unit_pos)).congr fun i => congrArg₂ _ ?_ ?_
  · simp [Comb.on, twists, div_div_eq_mul_div]; ring
  simp only [Comb.on, Fintype.sum_prod_type, sum_div]; refine sum_congr rfl fun a _ => ?_
  rw [Fin.sum_univ_eq_sum_range fun b => c a i * sign b * (((S i).piece ((S i).wild a) b * R i).dim / ((S i).uw a * (S i).unit / Nat.card (Word I)))]
  simp only [dim_piece (fun i => ((S i).wild_spec a).1) r.1, div_div_div_cancel_right₀ w.ne', euler, sum_homol, Fin.ofNat_val_eq_self]
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_congr rfl (g := fun b => -c a i / ((S i).uw a * (S i).unit) *
    ((-1) ^ b * size ((S i).module ((S i).wild a) (R i)) (deg π.all b))) fun b m => by simp [sign, LetterRoles.above, mem_range.1 m, (mem_range.1 m).le]; ring, ← mul_sum]
  simp [sign, LetterRoles.above, rank_deg]; ring

end Stage
end SteinbergForms.ModuleWords
