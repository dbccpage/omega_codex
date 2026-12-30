import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Translates.CoreProducts

noncomputable section
namespace SteinbergForms.Canonical.Folding.Based
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Topology Finset Filling Filling.FilledFibreForms PairedFactors
open SteinbergRankThree (Bop)
open Filling.Divisor (std deg)

variable [SteinbergRankThree.Datum] {n m : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {X : Target Y} {β : Type} {S : Set Site} {lo hi : Fin 2 → ℝ} {B θ e : ℝ}
set_option linter.unusedSectionVars false

theorem col_le {f : β → _} [Finite β] {w v u : Fin 2 → ℝ} {p : ℕ} (h : ∀ c, Form Y w (f c)) (pθ : 0 ≤ θ) (l : v ≤ u) (far : ∀ k, (n : ℝ) * (u k - v k) < p * v k) (s) :
    col Y θ w u f s ≤ (n * n) ^ p * col Y θ w v f s := by
  obtain ⟨S, c, o⟩ := Y.exists_sites (⟨_, h · |>.int.mem⟩)
  have one (k) (v : Fin 2 → ℝ) (d : ℝ) (p : 0 ≤ d) (l : n * d ≤ v k) : col Y θ w (v + Pi.single k d) f s ≤ n * col Y θ w v f s := by
    obtain ⟨x, form, e⟩ := exists_coords Y k (w := Pi.single k d) (Pi.single_nonneg.2 p) pθ c
    have all := (len_eq_zero (below le_rfl)).1 ((e (v + Pi.single k d) univ).trans (by simp [dif_top Y p (l.trans (le_add_of_nonneg_right p))]))
    refine (len_mono_left all _ (below (sup_le (Finset.sup_le fun i _ => (form i).1.mult_le) (twist_le _ pθ)))).trans ?_
    grw [ideal, len_sup_of_le (Z := ideal ..) le_sup_right, len_finsetSup_le _ _ _ fun i _ => below (form i).1.mult_le]
    refine (sum_le_card_nsmul _ _ (col Y θ w v f s) fun i _ => ?_).trans (by simp)
    rw [mult_eq rfl]; exact len_push _ ((form i).1.stable h (fun c => (form i).2.1.commute (o c)) rfl s) (below le_rfl)
  have pos (k) := (mul_nonneg n.cast_nonneg (sub_nonneg.2 (l k))).trans_lt (far k)
  have pp : (0 : ℝ) < p := p.cast_nonneg.lt_of_ne fun e => by simpa [← e] using pos 0
  let d (k) := (u k - v k) / p
  have pd (k) : 0 ≤ d k := div_nonneg (sub_nonneg.2 (l k)) pp.le
  have key (j : ℕ) : col Y θ w (v + j • d) f s ≤ (n * n) ^ j * col Y θ w v f s := by
    induction j with
    | zero => simp
    | succ j ih =>
      have wide (k) : n * d k ≤ (v + j • d) k := le_add_of_le_of_nonneg (by rw [mul_div, div_le_iff₀' pp]; exact (far k).le) (nsmul_nonneg (pd k) j)
      grw [show v + (j + 1) • d = v + j • d + Pi.single 0 (d 0) + Pi.single 1 (d 1) by ext k; fin_cases k <;> simp <;> ring, one 1 _ _ (pd 1) (by simpa using wide 1),
        one 0 _ _ (pd 0) (wide 0), ih]
      exact le_of_eq (by ring)
  convert key p; ext; simp [d, mul_div_cancel₀ _ pp.ne']

variable (X β m S B θ e) in
structure Pool (w : β → Fin 2 → ℝ) where
  F : β → Y.Pt → Bop K
  U : β → Set Site
  countable (c) : (U c).Countable
  off (c) : Disjoint (Y.sites ∪ S) (U c)
  apart : Pairwise fun c d => Disjoint (U c) (U d)
  slider (c) : Slider X m (U c) (w c) B θ e (F c)

def skew (k : Fin 2) (W κ : ℝ) (j : Fin 2) : ℝ := if j = k then W - κ else κ

variable (X) in
def AnyMembersGenerate : Prop := ∃ m, ∀ W₀, ∃ B ≥ 0, ∀ (β : Type) [Fintype β] (k) (lo hi : Fin 2 → ℝ) {W θ e}, W ∈ Set.Ioc 0 W₀ → (∀ j, 0 < lo j) → n * W ≤ lo k → 0 < θ → 0 < e →
  ∀ᶠ κ in 𝓝[>] 0, ∀ S : Set Site, S.Countable → ∃ P : Pool m X β S B θ e fun _ => skew k W κ, ∀ s, #s = n → ∀ v ∈ Set.Icc lo hi, col Y θ (skew k W κ) v P.F s ≤ θ * e

namespace Pool
variable [DecidableEq β] {w : β → Fin 2 → ℝ} (P : Pool m X β S B θ e w) {s t : Finset β}

theorem comm : Pairwise fun c d => Commute (P.F c) (P.F d) := fun c d ne => (off_of_on (P.slider c).lies (P.apart ne.symm)).commute (P.slider d).lies

def prod (t : Finset β) := t.noncommProd P.F (P.comm.set_pairwise _)

theorem prod_sdiff (l : s ⊆ t) : P.prod (t \ s) * P.prod s = P.prod t :=
  (noncommProd_union_of_disjoint sdiff_disjoint P.F (P.comm.set_pairwise _)).symm.trans (congrArg P.prod (sdiff_union_of_subset l))

theorem slides (pθ : 0 ≤ θ) (pe : 0 ≤ e) (t) : Nonempty (Slider X (m ^ #t) (⋃ c ∈ t, P.U c) (∑ c ∈ t, w c) (#t * B) θ ((m + 2) ^ #t * e) (P.prod t)) := by
  induction t using Finset.induction with
  | empty => exact ⟨(Slider.one pθ).mono pθ le_rfl le_rfl (by simp) fun _ => by simpa⟩
  | insert c t new ih =>
    obtain ⟨h⟩ := (P.slider c).mul ih.some pθ (t.countable_toSet.biUnion fun c _ => P.countable c) (Set.disjoint_iUnion₂_right.2 fun d m => P.apart fun e => new (e ▸ m))
    rw [prod, noncommProd_insert_of_notMem _ _ _ _ new, sum_insert new, card_insert_of_notMem new, pow_succ', pow_succ']
    refine ⟨h.mono pθ (by simp) le_rfl (by push_cast; linarith) (sub_le_sub_right (smul_le_smul_of_nonneg_right ?_ zero_le_one) _)⟩
    linarith [le_mul_of_one_le_left pe (one_le_pow₀ (n := #t) (show 1 ≤ (m + 2 : ℝ) by linarith [m.cast_nonneg (α := ℝ)]))]

theorem form (pθ : 0 ≤ θ) (pe : 0 ≤ e) (t) : Form Y (∑ c ∈ t, w c) (P.prod t) :=
  let ⟨h⟩ := P.slides pθ pe t; ⟨h.integral, (off_of_on h.lies (Set.disjoint_iUnion₂_right.2 fun c _ => P.off c)).left⟩

theorem gens_le [Fintype β] (pθ : 0 < θ) (pe : 0 ≤ e) {v I} (Q : Finset β → Prop) (start : Q ∅) (step : ∀ t, Q t → mult Y (∑ c ∈ t, w c) v (P.prod t) ≤ I ∨
    ∃ (u : _) (x : Fin n → β), col Y θ u (v - ∑ c ∈ t, w c) (P.F <| x ·) univ ≤ θ * e ∧ ∀ a, w (x a) = u ∧ x a ∉ t ∧ Q (insert (x a) t)) :
    gens (twist θ (lat (Y.frame (std n v)))) I ≤ (n + 1) ^ Fintype.card β * e := by
  have form := P.form pθ.le pe
  have key (d) : ∀ t, #tᶜ = d → Q t → len (mult Y (∑ c ∈ t, w c) v (P.prod t)) (I ⊔ twist θ (whole Y v)) ≤ θ * ((n + 1) ^ d * e) := by
    induction d using Nat.strong_induction_on with | _ d ih
    intro t card q
    obtain l | ⟨u, x, gen, next⟩ := step t q
    · rw [len_of_le (le_sup_of_le_left l)]; positivity
    have less (a) : #(insert (x a) t)ᶜ + 1 = d := by rw [compl_insert, card_erase_add_one (mem_compl.2 (next a).2.1), card]
    obtain _ | d := d
    · exact nomatch less 0
    let M (a) := mult Y (∑ c ∈ insert (x a) t, w c) v (P.prod (insert (x a) t))
    have within {N I} (l : N ≤ whole Y v) : N ≲ I ⊔ twist θ (whole Y v) := l.trans_within ⟨θ, le_sup_right⟩
    have push := len_push _ (N' := univ.sup M ⊔ twist θ (whole Y v)) (((form t).act_ideal (θ := θ) (w' := u) (f := (P.F <| x ·))
      (fun a => by simpa [prod, (next a).1] using form {x a}) (sub_add_cancel v _) univ).trans (sup_le_sup_right (sup_mono_fun fun a _ => by
        simp only [M, prod, noncommProd_insert_of_notMem' _ _ _ _ (next a).2.1, sum_insert (next a).2.1, (next a).1, add_comm u, le_rfl]) _)) (below le_rfl)
    rw [← mult, ← col] at push
    grw [len_triangle _ (univ.sup M ⊔ twist θ (whole Y v)) _ (within (form t).mult_le) (within (sup_le (Finset.sup_le fun _ _ => (form _).mult_le) (twist_le _ pθ.le))), push, gen,
      len_sup_of_le le_sup_right, len_finsetSup_le _ M _ fun _ _ => within (form _).mult_le, sum_le_sum fun a _ => ih d d.lt_add_one _ (by simpa using less a) (next a).2.2]
    simp [pow_succ]; linarith [le_mul_of_one_le_left (mul_nonneg pθ.le pe) (one_le_pow₀ (n := d) (show 1 ≤ (n + 1 : ℝ) by simp))]
  have := key (Fintype.card β) ∅ (by simp) start
  rw [mult_eq (u := v) (by simp), prod, noncommProd_empty, Y.act_self (Y.gauss.lattice_le_sub _), whole, Y.gauss_lattice] at this
  exact le_of_mul_le_mul_left ((le_len_sup_twist _ _ pθ.le).trans this) pθ

end Pool

set_option maxHeartbeats 600000 in
theorem AnyMembersGenerate.arrays (h : AnyMembersGenerate X) (s : Scales) : Arrays X s := by
  obtain ⟨m, h⟩ := h
  have pn := NeZero.pos n
  obtain ⟨N, many, ⟨name⟩⟩ : ∃ N, n ≤ N ∧ Nonempty (Fin N ≃ (Fin 2 → Fin n)) := ⟨_, Nat.le_self_pow two_ne_zero n, ⟨finFunctionFinEquiv.symm⟩⟩
  have : NeZero N := ⟨by omega⟩
  have one : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (by omega)
  refine ⟨N, by omega, fun k pk ε pε => ?_⟩
  obtain ⟨r, long⟩ := exists_nat_gt (n / min ε 1)
  have pr : (0 : ℝ) < r := long.trans' (by positivity)
  let lv (t : ℝ) (j) := s.scale j * t
  have mono {a b} (l : a ≤ b) : lv a ≤ lv b := fun j => mul_le_mul_of_nonneg_left l (s.pos j).le
  have sub (a b) : lv a - lv b = lv (a - b) := funext fun _ => (mul_sub ..).symm
  obtain ⟨m', few, ⟨j⟩⟩ : ∃ m', m ^ (2 * r) ≤ m' ∧ Nonempty ((Fin 2 × Fin r → Fin N) ↪ Fin (m' + 1)) :=
    ⟨_ + Fintype.card (Fin 2 × Fin r → Fin N), Nat.le_add_right .., Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; omega)⟩
  obtain ⟨B, pB, h⟩ := h (max (lv k 0 / r) (lv k 1 / r))
  refine ⟨m', fun η pη S count => ?_⟩
  have pθ := mul_pos pη pk
  have pv := mul_pos pη (Y.rk_frame_pos (D := std n (lv k)) fun j => by simpa using mul_pos (s.pos j) pk)
  have lim (c : ℝ) : Tendsto (c * ·) (𝓝[>] 0) (𝓝 0) := ((continuous_const_mul c).tendsto' _ _ (mul_zero _)).mono_left nhdsWithin_le_nhds
  obtain ⟨e, pe, slides, unit, tiny⟩ := (eventually_mem_nhdsWithin.and (((lim ((m + 2) ^ (2 * r))).eventually
    (eventually_slides X (B := ↑(2 * r) * B) s m' k ((n + 1) * N * k) (by positivity) pθ pv)).and
    (((lim ((m + 2) ^ Fintype.card (Fin 2 × Fin n × Fin r × Fin N))).eventually_le_const pη).and ((lim ((n + 1) ^ Fintype.card (Fin 2 × Fin n × Fin r × Fin N))).eventually_le_const pv)))).exists
  rw [Set.mem_Ioi] at pe
  have pW (j) : 0 < lv k j / r := div_pos (mul_pos (s.pos j) pk) pr
  obtain ⟨κ, h⟩ := (eventually_all.2 fun j => Eventually.and (Ioc_mem_nhdsGT (pW j)) (h (Fin n × Fin r × Fin N) j (lv (min ε 1 * k)) (lv (max (k + ε * k) ((n + 1) * N * k))) ⟨pW j, by fin_cases j <;> simp⟩
    (fun j => mul_pos (s.pos j) (by positivity)) (by
      rw [div_lt_iff₀ (by positivity)] at long; rw [mul_div, div_le_iff₀ pr]; have := s.pos j; simp only [lv]; linear_combination s.scale j * k * long) pθ pe)).exists
  let w (j) := skew j (lv k j / r) κ
  have pw (j) : 0 ≤ w j := fun i => by simp only [w, skew]; split; exacts [sub_nonneg.2 (h j).1.2, (h j).1.1.le]
  have total (c : ℕ) : (c * r) • (w 0 + w 1) = lv (c * k) := by ext i; fin_cases i <;> simp [w, skew, lv] <;> field_simp
  obtain ⟨P, gen⟩ : ∃ P : Pool m X (Fin 2 × Fin n × Fin r × Fin N) S B (η * k) e (w ·.1), ∀ j (x : Fin n ↪ Fin n × Fin r × Fin N), ∀ v ∈ Set.Icc (lv (min ε 1 * k)) (lv (max (k + ε * k) ((n + 1) * N * k))),
      col Y (η * k) (w j) v (fun a => P.F (j, x a)) univ ≤ η * k * e := by
    obtain ⟨P, a⟩ := (h 0).2 S count
    obtain ⟨Q, b⟩ := (h 1).2 _ (count.union (Set.countable_iUnion P.countable))
    have d := Q.off
    simp only [← Set.union_assoc, Set.disjoint_union_left (s := _ ∪ _), Set.disjoint_iUnion_left] at d
    refine ⟨⟨fun c => ![P.F, Q.F] c.1 c.2, fun c => ![P.U, Q.U] c.1 c.2, by simp [P.countable, Q.countable], Prod.forall.2 (Fin.forall_fin_two.2 ⟨P.off, (d · |>.1)⟩), ?_,
      fun | (0, c) => P.slider c | (1, c) => Q.slider c⟩, Fin.forall_fin_two.2 ⟨fun x v m => ?_, fun x v m => ?_⟩⟩
    · rintro ⟨i, x⟩ ⟨j, y⟩ ne
      fin_cases i <;> fin_cases j
      exacts [P.apart (by simpa using ne), (d y).2 x, ((d x).2 y).symm, Q.apart (by simpa using ne)]
    · exact le_of_eq_of_le (by rw [col, col, ideal, ideal, sup_map]; rfl) (a (univ.map x) (by simp) v m)
    · exact le_of_eq_of_le (by rw [col, col, ideal, ideal, sup_map]; rfl) (b (univ.map x) (by simp) v m)
  have form := P.form pθ.le pe.le
  have each (t) := (P.slides pθ.le pe.le t).some
  have image {u w v} (e : v - w = u) (F) : mult Y w v F ≤ (Y.act (std n u) (std n v) F).act (ball 0) := e ▸ act_mono _ ((Y.gauss_lattice _).trans_le (lat_le_ball _))
  have up {ι α : Type} {_ : Finite ι} [Fintype α] {M} {N : α → K.Mod ι} (a) (l : M ≤ N a) : M ≤ univ.sup N := le_sup_of_le (mem_univ a) l
  let rows (h : Fin 2 → Fin n) : Finset (Fin 2 × Fin n × Fin r × Fin N) := {c | c.2.1 = h c.1}
  have wide (h) : ∑ c ∈ rows h, w c.1 = lv (N * k) := by
    rw [← total, sum_filter, ← sum_congr rfl fun (c : Fin 2 × Fin n × Fin r × Fin N) _ => Pi.single_apply (h c.1) (w c.1) c.2.1]
    simp [Fintype.sum_prod_type, ← mul_sum]; ring
  let pick (h : Fin 2 → Fin n) (a : Fin 2 × Fin r → Fin N) : Fin 2 × Fin r ↪ Fin 2 × Fin n × Fin r × Fin N := ⟨fun z => (z.1, h z.1, z.2, a z), fun _ _ e => congr((($e).1, ($e).2.2.1))⟩
  have value (h a z) : pick h a z = (z.1, h z.1, z.2, a z) := rfl
  have weight (h a) : ∑ c ∈ univ.map (pick h a), w c.1 = lv k := by simpa [value, Fintype.sum_prod_type, mul_add] using total 1
  have inside (h a) : univ.map (pick h a) ⊆ rows h := forall_mem_map.2 fun _ _ => mem_filter.2 ⟨mem_univ _, rfl⟩
  have all (t : Finset _) : ⋃ c ∈ t, P.U c ⊆ ⋃ c, P.U c := Set.iUnion₂_subset_iUnion ..
  refine ⟨_, Set.countable_iUnion P.countable, Set.disjoint_iUnion_right.2 fun c => (P.off c).mono_left Set.subset_union_right, fun h =>
    ⟨fun a => P.prod (univ.map (pick (name h) (Function.invFun j a))), fun a => P.prod (rows (name h) \ univ.map (pick (name h) (Function.invFun j a))), P.prod (rows (name h)),
      fun a => ⟨widen (form _).int (weight ..).le, widen (w := lv _) (form _).int (by rw [sum_sdiff_eq_sub (inside ..), wide, weight, sub])⟩,
      fun a => ⟨_, all _, fun y => ⟨(each _).lies y, ((each _).lies y).mono (Set.subset_sdiff.2 ⟨all _, ?_⟩)⟩, ?_⟩, fun a => P.prod_sdiff (inside ..), (each _).unit.trans' ?_, ?_⟩, ?_⟩
  · exact Set.disjoint_iUnion₂_left.2 fun c x => Set.disjoint_iUnion₂_right.2 fun d y => P.apart fun e => (mem_sdiff.1 x).2 (e ▸ y)
  · refine slides few (Set.disjoint_iUnion₂_right.2 fun c _ => (P.off c).mono_left Set.subset_union_left) ?_
    rw [show deg (level s n k) = lv k from Filling.Divisor.deg_std _]
    simpa only [weight, card_map, card_univ, Fintype.card_prod, Fintype.card_fin] using each (univ.map (pick (name h) (Function.invFun j a)))
  · refine mul_le_mul_of_nonneg_right (sub_le_sub_left (unit.trans' ?_) _) pθ.le
    gcongr; exacts [by linarith only [m.cast_nonneg (α := ℝ)], card_le_univ _]
  · refine (P.gens_le (v := lv (k + ε * k)) pθ pe.le (fun t => ∃ a Z, t = Finset.map (pick (name h) a) Z) ⟨0, ∅, rfl⟩ ?_).trans tiny
    rintro _ ⟨a, Z, rfl⟩
    obtain rfl | ne := eq_or_ne Z univ
    · exact .inl (up (j a) (by rw [Function.leftInverse_invFun j.injective a]; exact image (u := lv _) (by rw [weight, sub, add_sub_cancel_left]) _))
    obtain ⟨z, new⟩ := not_forall.1 (mt eq_univ_of_forall ne)
    let x : Fin n ↪ Fin n × Fin r × Fin N := ⟨fun i => (name h z.1, z.2, i.castLE many), fun _ _ e => by simpa using e⟩
    refine .inr ⟨_, _, gen z.1 x _ ⟨?_, (sub_le_self _ (sum_nonneg fun _ _ => pw _)).trans (mono le_sup_left)⟩, fun i => ⟨rfl, fun m => ?_, Function.update a z (i.castLE many), insert z Z, ?_⟩⟩
    · grw [sum_le_sum_of_subset_of_nonneg (map_subset_map.2 (subset_univ Z)) fun c _ _ => pw c.1, weight, sub]
      exact mono (by grw [min_le_left]; simp)
    · obtain ⟨y, m, e⟩ := Finset.mem_map.1 m
      exact new ((show y = z from congr((($e).1, ($e).2.2.1))) ▸ m)
    rw [Finset.map_insert, map_eq_image, map_eq_image]
    exact congrArg₂ _ (by rw [value, Function.update_self]; rfl) (image_congr fun y m => by simp [value, show y ≠ z from fun e => new (e ▸ m)])
  refine (P.gens_le (v := lv ((n + 1) * N * k)) pθ pe.le (fun _ => True) trivial fun t _ => ?_).trans tiny
  by_cases! full : ∀ i, ∃ a, ∀ y, (i, a, y) ∈ t
  · choose a mem using full
    obtain ⟨h, rfl⟩ := name.surjective a
    have l : rows (name h) ⊆ t := by rintro ⟨i, a, y⟩ m; obtain rfl : a = name h i := (mem_filter.1 m).2; exact mem ..
    rw [← P.prod_sdiff (sdiff_subset (t := rows (name h))), ← sum_sdiff (sdiff_subset (t := rows (name h))), Finset.sdiff_sdiff_eq_self l]
    exact .inl (((form _).mult_mul_le (form _)).trans (up h (image (u := lv _) (by rw [wide, sub]; congr 1; ring) _)))
  obtain ⟨i, full⟩ := full
  choose y out using full
  refine .inr ⟨_, _, gen i ⟨fun a => (a, y a), fun _ _ => congrArg Prod.fst⟩ _ ⟨?_, (sub_le_self _ (sum_nonneg fun _ _ => pw _)).trans (mono le_sup_right)⟩, fun a => ⟨rfl, out a, trivial⟩⟩
  grw [sum_le_sum_of_subset_of_nonneg (subset_univ t) fun c _ _ => pw c.1, show ∑ c : Fin 2 × Fin n × Fin r × Fin N, w c.1 = _ from .trans (by simp only [Fintype.sum_prod_type]; ext; simp; ring) (total (n * N)), sub]
  exact mono (by grw [min_le_right]; push_cast; linear_combination k * one)

end SteinbergForms.Canonical.Folding.Based
