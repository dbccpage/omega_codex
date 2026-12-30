import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Ideals.SumsOfPowers
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Ideals.TermOrders
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.PowersOfIdealSum
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.PermutationInvariance

noncomputable section
namespace SteinbergRankThree.Gauss.Fibre
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Hodge Finset
open scoped ENNReal NNReal

variable {F : Lin} [Tensor F] {V : Hodge.Variety F} {B : Fibre V.const} {a : Letters F} {f g u u' : B.Arc → ℝ≥0∞}

structure Blocks (n : ℕ) (Y Z : systems V.const) (I J : B.κ.Sub Unit) where
  (S T : Set Site)
  (N A : F.Sub Unit)
  g : ℕ → Equiv.Perm Site
  countable : S.Countable ∧ T.Countable
  pairwise : Pairwise fun a b => Disjoint (g a '' T) (g b '' T)
  off (i : ℕ) : Disjoint S (g i '' T)
  base : On S N ∧ On S A
  letter : On T Y.1.source ∧ On T Y.1.kernel
  ideals : On T I ∧ On T J
  const : V.const N
  pos : 0 < exc N A
  source : Z.1.source = N ⊓ (range n).inf fun i => perm (g i) Y.1.source
  kernel : Z.1.kernel = A ⊔ (range n).sup fun i => perm (g i) Y.1.kernel

namespace Blocks
variable {n : ℕ} {Y Z : systems V.const} {I J : B.κ.Sub Unit}

theorem nonempty (d : Y ^ n ∣ Z) (I J : B.κ.Sub Unit) : Nonempty (Blocks n Y Z I J) := by
  obtain ⟨P, rfl⟩ := d
  obtain ⟨T, t, x, y⟩ := Sys.exists_sites Y.1.source Y.1.kernel
  obtain ⟨U, u, i, j⟩ := Sys.exists_sites I J
  obtain ⟨l⟩ := Layout.nonempty P.1 (t.union u)
  have o := Sys.over_sys.1 (l.sys_eq.symm ▸ P.2)
  obtain ⟨p, s, k⟩ := (sys_eq_iff (N' := (Y ^ n * P).1.source) (A' := (Y ^ n * P).1.kernel)).1
    ((l.sys_source (On.inl x) (On.inl y) n).trans (by simp [mul_comm]))
  have e (a) : (p * l.g a) '' (T ∪ U) = p '' (l.g a '' (T ∪ U)) := Set.image_comp p (l.g a) _
  exact ⟨p '' l.S, T ∪ U, perm p l.N, perm p l.A, (p * l.g ·), ⟨l.countable.image p, l.countable'⟩,
    fun a b n => by simpa only [e, Set.disjoint_image_iff p.injective] using l.copies.pairwise n,
    fun a => by simpa only [e, Set.disjoint_image_iff p.injective] using l.copies.shared a, ⟨On.image l.on_N p, On.image l.on_A p⟩, ⟨On.inl x, On.inl y⟩,
    ⟨On.inr i, On.inr j⟩, V.const.perm_mem p o.1, by simpa using o.2.2, by rw [← s]; simp [Layout.source, perm_mul], by rw [← k]; simp [Layout.kernel, perm_mul]⟩

variable (b : Blocks n Y Z I J) (C : ℕ → B.κ.Sub Unit)

def word (m := n) : B.κ.Sub Unit := B.c b.N ⊓ (range m).inf fun i => perm (b.g i) (C i)

theorem word_spec {C : ℕ → B.κ.Sub Unit} (o : ∀ i, On b.T (C i)) (l : ∀ i, C i ≤ B.c Y.1.source) : b.word C ≤ B.c Z.1.source ∧ ∀ (w : B.Arc) (t : ℕ → ℝ),
    1 - ∑ i ∈ range n, (1 - w.cdf Y.1.source Y.1.kernel (C i) (t i)) ≤ w.cdf Z.1.source Z.1.kernel (b.word C) (∑ i ∈ range n, t i) ∧
      ∀ x < ∑ i ∈ range n, t i, w.cdf Z.1.source Z.1.kernel (b.word C) x ≤ ∑ i ∈ range n, w.cdf Y.1.source Y.1.kernel (C i) (t i) := by
  let N (m) := b.N ⊓ (range m).inf fun i => perm (b.g i) Y.1.source
  let A (m) := b.A ⊔ (range m).sup fun i => perm (b.g i) Y.1.kernel
  suffices ∀ m, b.word C m ≤ B.c (N m) ∧ ∀ (w : B.Arc) (t : ℕ → ℝ),
      1 - ∑ i ∈ range m, (1 - w.cdf Y.1.source Y.1.kernel (C i) (t i)) ≤ w.cdf (N m) (A m) (b.word C m) (∑ i ∈ range m, t i) ∧
        ∀ x < ∑ i ∈ range m, t i, w.cdf (N m) (A m) (b.word C m) x ≤ ∑ i ∈ range m, w.cdf Y.1.source Y.1.kernel (C i) (t i) by
    rw [b.source, b.kernel]; exact this n
  intro m
  induction m with
  | zero => simpa [N, A, word] using fun w : B.Arc => And.intro (w.cdf_top b.const b.pos le_rfl).ge fun x l => (w.cdf_neg (A := b.A) (t := x) b.const le_rfl l).le
  | succ m h =>
    have e : N (m + 1) = N m ⊓ perm (b.g m) Y.1.source ∧ A (m + 1) = A m ⊔ perm (b.g m) Y.1.kernel ∧ b.word C (m + 1) = b.word C m ⊓ perm (b.g m) (C m) := by
      simp only [N, A, word, range_add_one, inf_insert, sup_insert]; refine ⟨?_, ?_, ?_⟩ <;> ac_rfl
    have k (i) := V.const.perm_mem (b.g i) Y.2.1
    have c : V.const (N m) := V.const.inf b.const (Class.finsetInf _ fun i _ => k i)
    have old {L : Lin} [Sited L] {X : L.Sub Unit} (o : On b.T X) (i) (l : i ∈ range m) : On (b.g m '' b.T)ᶜ (perm (b.g i) X) :=
      On.compl (On.image o _) (b.pairwise (mem_range.1 l).ne')
    have new {L : Lin} [Sited L] {X : L.Sub Unit} (o : On b.T X) : On (b.g m '' b.T)ᶜᶜ (perm (b.g m) X) := by rw [compl_compl]; exact On.image o _
    have oN : On _ (N m) := Class.inf _ (On.compl b.base.1 (b.off m).symm) (Class.finsetInf _ (old b.letter.1))
    have oA : On _ (A m) := Class.sup _ (On.compl b.base.2 (b.off m).symm) (Class.finsetSup _ (old b.letter.2))
    have oI : On _ (b.word C m) := Class.inf _ (On.compl (B.c.on b.const b.base.1) (b.off m).symm) (Class.finsetInf _ fun i => old (o i) i)
    simp only [e, sum_range_succ]
    have le := ((perm (b.g m)).mono (l m)).trans (B.c.map_perm _ Y.2.1).ge
    refine ⟨(inf_le_inf h.1 le).trans (B.c.map_inf_of_indep c (k m) ⟨_, oN, new b.letter.1⟩).ge, fun w t => ⟨?_, fun x lt => ?_⟩⟩
    · grw [← w.le_cdf_mul c h.1 (k m) oN oA oI (new b.letter.1) (new b.letter.2) le (new (o m)), w.cdf_perm]; linarith [(h.2 w t).1]
    · grw [← sub_add_cancel x (t m), w.cdf_mul_le c h.1 (k m) oN oA oI (new b.letter.1) (new b.letter.2) le (new (o m)), w.cdf_perm,
        (h.2 w t).2 _ (by linarith)]

def many (q : ℕ) (C D : B.κ.Sub Unit) : B.κ.Sub Unit := {t ∈ (range n).powerset | q ≤ #t}.sup fun t => b.word fun i => if i ∈ t then C else D

theorem le_many {q t C D} (s : t ⊆ range n) (c : q ≤ #t) : (b.word fun i => if i ∈ t then C else D) ≤ b.many q C D :=
  le_sup_of_le (b := t) (by simp [s, c]) le_rfl

end Blocks

variable {K L I J : ℝ → ℝ → B.κ.Sub Unit}

theorem Above.sup (x : B.Above a u K) (y : B.Above a u L) : B.Above a u (K ⊔ L) := by
  refine ⟨fun δ p s => sup_le (x.le δ p s) (y.le δ p s), fun w c l => ?_⟩
  refine squeeze_zero' (.of_forall (·.2.2.cdf_nonneg)) ?_ (((x.above w c l).add (y.above w c l)).trans_eq (by rw [add_zero]))
  exact (eventually_mem_nhdsWithin.prod_inl _).mono fun p z => p.2.2.cdf_sup_le (a.power _ _).2.1 (x.le _ z _) (y.le _ z _)

theorem Above.finsetSup {α : Type} {s : Finset α} {K : α → ℝ → ℝ → B.κ.Sub Unit} (h : ∀ i ∈ s, B.Above a u (K i)) : B.Above a u (s.sup K) :=
  sup_induction ⟨by simp, fun _ _ _ => by simpa [Arc.cdf] using tendsto_const_nhds⟩ (fun _ x _ => x.sup) h

theorem Above.block (k : B.Above a f K) {w : B.Arc} {c n : ℝ} (p : 0 < n) (l : c < 0 ∨ .ofReal c < f w) : Tendsto (fun p : ℝ × ℝ × B.Arc =>
    p.2.2.cdf (a.power V.const (p.2.1 / n)).1.source (a.power V.const (p.2.1 / n)).1.kernel (K p.1 (p.2.1 / n)) (p.2.1 / n * c))
      (𝓝[>] 0 ×ˢ atTop ×ˢ w.near) (𝓝 0) := by
  obtain l | l := l
  · refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_mem_nhdsWithin.prod_mk ((eventually_gt_atTop 0).prod_inl _)] with x z
    exact x.2.2.cdf_neg (a.power _ _).2.1 (k.le _ z.1 _) (mul_neg_of_pos_of_neg (div_pos z.2 p) l)
  · exact ((k.above w c l).comp (tendsto_id.prodMap ((tendsto_id.atTop_div_const p).prodMap tendsto_id)) :)

theorem Above.many {q : ℕ} (p : 0 < q) (k : B.Above a f K) (k' : B.Above a g L) (l : ∀ w, 6 * u w ≤ f w + 5 * min (f w) (g w))
    (b : ∀ δ r, Blocks (6 * q) (a.power V.const (r / (6 * q))) (a.power V.const r) (I δ r) (J δ r))
    (o : ∀ δ r, On (b δ r).T (K δ (r / (6 * q))) ∧ On (b δ r).T (L δ (r / (6 * q)))) :
    B.Above a u fun δ r => (b δ r).many q (K δ (r / (6 * q))) (L δ (r / (6 * q))) := by
  convert Above.finsetSup (a := a) (u := u) (s := {t ∈ (range (6 * q)).powerset | q ≤ #t})
    (K := fun t δ r => (b δ r).word fun i => if i ∈ t then K δ (r / (6 * q)) else L δ (r / (6 * q))) fun t m => ?_
  · simp [Blocks.many, Finset.sup_apply]
  have spec (δ z r) := (b δ r).word_spec (C := fun i => if i ∈ t then K δ (r / (6 * q)) else L δ (r / (6 * q)))
    (fun i => by split_ifs <;> simp [o]) fun i => by split_ifs; exacts [k.le δ z _, k'.le δ z _]
  refine ⟨fun δ z r => (spec δ z r).1, fun w c lt => ?_⟩
  obtain ⟨e, -, ce, lt⟩ := ENNReal.lt_iff_exists_real_btwn.1 lt
  obtain ⟨x, i, j⟩ := Term.exists_add_lt (c := 6 * e) (lt_of_lt_of_le (by simpa [ENNReal.mul_lt_mul_iff_right] using lt) (l w))
  replace j : (6 * e - x) / 5 < 0 ∨ .ofReal ((6 * e - x) / 5) < min (f w) (g w) := j.imp (fun _ => by linarith) fun j => by
    rw [ENNReal.ofReal_div_of_pos (by simp), ENNReal.ofReal_ofNat]; exact ENNReal.div_lt_of_lt_mul' j
  obtain ⟨sub, card⟩ := mem_filter.1 m
  obtain ⟨s, st, card⟩ := exists_subset_card_eq card
  have n : (0 : ℝ) < 6 * q := by positivity
  refine squeeze_zero' (.of_forall (·.2.2.cdf_nonneg)) ((eventually_mem_nhdsWithin.prod_mk ((eventually_gt_atTop 0).prod_inl _)).mono fun y z =>
    ((spec y.1 z.1 y.2.1).2 y.2.2 fun i => y.2.1 / (6 * q) * if i ∈ s then x else (6 * e - x) / 5).2 _ ?_)
      ((tendsto_finsetSum (a := fun _ => 0) _ fun a _ => ?_).trans_eq (by simp))
  · refine (mul_lt_mul_of_pos_left (ENNReal.ofReal_lt_ofReal_iff'.1 ce).1 z.2).trans_eq ?_
    have (i) (y : ℝ) : (if i ∈ s then x else y) = y + if i ∈ s then x - y else 0 := by split_ifs <;> ring
    simp only [this]
    simp [← mul_sum, sum_add_distrib, inter_eq_right.2 (st.trans (mem_powerset.1 sub)), card]; field_simp; ring
  · rw [lt_min_iff, or_and_left] at j
    split_ifs with h₁ h₂ h₂
    exacts [k.block n i, k.block n j.1, (h₁ (st h₂)).elim, k'.block n j.2]

theorem Ideals.sup {I J} (i : B.Ideals a f I) (j : B.Ideals a g J) : B.Ideals a (f ⊓ g) (I ⊔ J) :=
  ⟨fun s => sup_le (i.le s) (j.le s), fun w c l => (min_lt_iff.1 l).elim
    (fun l => (i.under w c l).squeeze tendsto_const_nhds (fun p => p.2.cdf_mono le_sup_left le_rfl) fun p => p.2.cdf_le_one)
    fun l => (j.under w c l).squeeze tendsto_const_nhds (fun p => p.2.cdf_mono le_sup_right le_rfl) fun p => p.2.cdf_le_one⟩

variable [Complete F] [DecidableEq (B.Arc → ℝ≥0∞)]

theorem mults_split {s} (fin : a.Finite V) (W : Whole V) (rf : B.Reached a f) (rg : B.Reached a g) (m : u ∈ s) (m' : u' ∈ s)
    (l : ∀ w, 6 * u w ≤ f w + 5 * min (f w) (g w)) (l' : ∀ w, 6 * u' w ≤ g w + 5 * min (f w) (g w)) : B.mults a s ≤ B.mults a (insert (f ⊓ g) s) := by
  classical
  by_cases new : f ⊓ g ∈ s
  · rw [insert_eq_of_mem new]
  obtain ⟨K, k⟩ := rf; obtain ⟨L, k'⟩ := rg
  refine multOf_le fun I ε e i => le_of_forall_pos_le_add fun η z => ?_
  obtain ⟨d, d0, small⟩ := exists_pos_mul_lt z ((16 / ε + 1) * (a.cls V ⬝ a.cls V))
  obtain ⟨q, q0, ε', e', split⟩ := B.colengths_split (half_pos e) d0
  have n0 : (0 : ℝ) < 6 * q := by positivity
  have b (δ r) : Blocks (6 * q) (a.power V.const (r / (6 * q))) (a.power V.const r) (K δ (r / (6 * q))) (L δ (r / (6 * q))) := (Blocks.nonempty (by
    rw [Letters.power, Finsupp.prod, ← prod_pow]
    refine prod_dvd_prod_of_dvd _ _ fun X _ => pow_mul (asSystem _ X) .. ▸ pow_dvd_pow _ ?_
    rw [div_mul_eq_mul_div, ← Nat.cast_ofNat (R := ℝ), ← Nat.cast_mul, Nat.floor_div_natCast]; exact Nat.div_mul_le_self ..) ..).some
  have G := k.many q0 k'.toAbove l b fun δ r => (b δ r).ideals
  have G' := k'.many (u := u') q0 k.toAbove (by simpa only [min_comm] using l') b fun δ r => (b δ r).ideals.symm
  obtain ⟨δ, ⟨h, h'⟩, p⟩ := (((G.potential_le (i u m) (by simp) d0).and (G'.potential_le (i u' m') (by simp) d0)).and eventually_mem_nhdsWithin).exists
  let J (r) := (b δ r).word fun _ => K δ (r / (6 * q)) ⊔ L δ (r / (6 * q))
  have j : B.Ideals a (f ⊓ g) J := by
    have spec (r) := (b δ r).word_spec (fun _ => Class.sup _ (b δ r).ideals.1 (b δ r).ideals.2) fun _ => sup_le (k.le δ p _) (k'.le δ p _)
    refine ⟨fun r => (spec r).1, fun w c l => ?_⟩
    have t := (((k.ideals δ p).sup (k'.ideals δ p)).under w c l).comp ((tendsto_id.atTop_div_const n0).prodMap tendsto_id)
    refine Tendsto.squeeze ?_ tendsto_const_nhds
      (fun x => ((spec x.1).2 x.2 fun _ => x.1 / (6 * q) * c).1.trans (x.2.cdf_mono le_rfl (le_of_eq (by simp; field_simp)))) (·.2.cdf_le_one)
    exact ((tendsto_finsetSum _ fun _ _ => t.const_sub 1).const_sub 1).trans_eq (by simp)
  refine le_trans (scaleMean_le (bounded_sum fin) (bounded_sum fin) ?_) (add_le_add_left (le_multOf (I := Function.update I (f ⊓ g) J) fin
    ((forall_mem_insert ..).2 ⟨by simpa, fun h m => by simpa [ne_of_mem_of_not_mem m new] using i h m⟩) (lt_min (half_pos e) e')) η)
  filter_upwards [h, h', eventually_gt_atTop 0] with r h h' r0
  have x := finite_source fin r
  have mem {u} (m : u ∈ s) := mem_image_of_mem (fun i => (I i r, ε)) m
  grw [sumColength, colengths_absorb x W r0 (by positivity) (half_lt_self e) (G.le δ p r) ((i u m).le r) h (mem m),
    colengths_absorb x W r0 (by positivity) (half_lt_self e) (G'.le δ p r) ((i u' m').le r) h' (mem_insert_of_mem (mem m')),
    split (b δ r).countable.1 (b δ r).countable.2 (b δ r).pairwise (b δ r).off (b δ r).base.1 (b δ r).base.2 (b δ r).letter.1 (b δ r).letter.2
      (b δ r).ideals.1 (b δ r).ideals.2 (b δ r).const (a.power _ _).2.1 (k.le δ p _) (k'.le δ p _) (b δ r).source (b δ r).kernel x
      (fun t s c => ⟨(b δ r).le_many s c, (b δ r).le_many s c⟩) (mem_insert_of_mem (mem_insert_self ..)) (mem_insert_self ..),
    Sys.sys_source, sub_half, fin.volume_power r, add_assoc, add_assoc, add_div]
  refine add_le_add (div_le_div_of_nonneg_right (colengths_anti x ?_) (sq_nonneg r)) (le_of_eq_of_le (by field_simp; ring) small.le)
  simp only [forall_mem_image, forall_mem_insert]
  exact ⟨⟨_, mem_insert_self .., by simp [J, Blocks.word]⟩, fun h m => ⟨_, mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem m))),
    by simp [ne_of_mem_of_not_mem m new, e.le]⟩⟩

end SteinbergRankThree.Gauss.Fibre
