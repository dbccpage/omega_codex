import Gln.GaussianModel.SteinbergForms.HodgeMetric.FiniteDegreeVote.Sections
import Gln.GaussianModel.SteinbergForms.HodgeMetric.RationalSections.GeneralSubmodules
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Main

noncomputable section

namespace SteinbergForms.Cover.Rational
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Lin.Sub Filling HodgeMetricFramesVote
open SteinbergRankThree (Bop)
open Filling.Divisor (deg)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply)

variable {K : Lin} [Tensor K] [ValuedField K] {J ι α β γ : Type} [Fintype J] [Fintype ι] [Finite α] [Finite β] [Finite γ] {δ : ℝ}

omit [Fintype J] in
theorem excess_finsetInf_le₉ (X : K.Sub α) (s : Finset J) (Z : J → K.Sub α) : exc X (s.inf Z) ≤ ∑ j ∈ s, exc X (Z j) := by
  induction s using Finset.cons_induction with
  | empty => simp [excess_eq_rank_sub_rank_inf₂]
  | cons a s _ ih => grw [Finset.inf_cons, Finset.sum_cons, excess_inf_le₂, ih]

theorem exists_solutions (F : K.Sub α) (V : K.Sub β) (Γ X : K.Sub γ) (b : J → K.Map α γ) (c : K.Map β γ) (f : J → K.Map β γ) (hb : ∀ j z, b j z ∈ X)
    (hf : ∀ j, (f j).image V ≤ X) : ∃ Z ≤ F, exc F Z ≤ Fintype.card J * exc X (Γ ⊔ c.image V) + exc X Γ ∧
      ∀ z ∈ Z, ∃ x : J → _, (∀ j, b j z - c (x j) ∈ Γ) ∧ ∑ j, f j (x j) ∈ Γ := by
  let p (j : J) : K.Map (α ⊕ J × β) β := .ofMat (.pull fun i => .inr (j, i))
  let S : K.Sub (α ⊕ J × β) := F.comap .fst ⊓ inter fun j => (p j).preimage V ⊓ ((b j).comp (.ofMat .fst) - c.comp (p j)).preimage Γ
  refine ⟨(S ⊓ (∑ j, (f j).comp (p j)).preimage Γ).map .fst, map_le_iff.2 (inf_le_of_left_le inf_le_left), (excess_triangle₄ _ (S.map .fst) _).trans (add_le_add ?_ ?_), fun _ mem => ?_⟩
  · calc _ ≤ exc F (F ⊓ Finset.univ.inf fun j => (b j).preimage (Γ ⊔ c.image V)) := excess_mono₃ le_rfl fun z m => by
          have this (j) : ∃ x ∈ V, b j z - c x ∈ Γ := by
            obtain ⟨u, g, _, k, e⟩ := Lin.Sub.mem_sup.1 (Lin.Map.mem_preimage.1 (Finset.inf_le (f := fun j => (b j).preimage _) (Finset.mem_univ j) m.2))
            obtain ⟨x, v, rfl⟩ := Lin.Map.mem_image.1 k
            exact ⟨x, v, by simpa [← e]⟩
          choose x h using this
          exact mem_map_fst.2 ⟨fun q => x q.1 q.2, by simpa [Lin.Sub.Rel, S, p, Function.comp_def, h] using m.1⟩
      _ ≤ ∑ j, exc F ((b j).preimage (Γ ⊔ c.image V)) := by rw [inf_comm, excess_inf_right_of_le₃ le_rfl]; exact excess_finsetInf_le₉ ..
      _ ≤ ∑ _j : J, exc X (Γ ⊔ c.image V) := Finset.sum_le_sum fun j _ => by
          rw [FilledFibreForms.excess_preimage₄]; exact excess_mono₃ (Lin.Map.image_le_iff.2 fun z _ => Lin.Map.mem_preimage.2 (hb j z)) le_rfl
      _ = _ := by simp
  · rw [inf_comm]; grw [excess_map_le₃, excess_inf_right_of_le₃ le_rfl, FilledFibreForms.excess_preimage₄]
    refine excess_mono₃ (Lin.Map.image_le_iff.2 fun z m => Lin.Map.mem_preimage.2 ?_) le_rfl
    simpa using sum_mem (t := .univ) fun j _ => hf j (Lin.Map.mem_image.2 ⟨_, Lin.Map.mem_preimage.1 (mem_inter.1 m.2 j).1, rfl⟩)
  · obtain ⟨z, m, rfl⟩ := Lin.Sub.mem_map.1 mem
    exact ⟨(p · z), fun j => by simpa using (mem_inter.1 m.1.2 j).2, by simpa using m.2⟩

omit [ValuedField K] in
theorem right_mem_left {R : K.Sub ι} {f : K.Map α β} {S} (r : On Sᶜ R) (o : On S f.graph) {x} (m : x ∈ R.left α) : f.right ι x ∈ R.left β := by
  have h : R.tens (f.graph.map .fst) = _ := tens_map (by sites) _
  obtain ⟨z, k, rfl⟩ := Lin.Sub.mem_map.1 (h.le (x := x) (by simpa [tens] using m))
  refine mem_left.2 fun b => ?_
  convert mem_left.1 k.1 (.inr b) with i
  simpa [Function.comp_def] using congrFun (f.mem_graph.1 (mem_right.1 k.2 i)) b

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {D E F W : Filling.Divisor n} {A : Y.Pt → K.Sub Unit} {U : Set Site} {R : K.Sub ι}

def out {P : Type} (w : Weight P) (Z : P → K.Sub Unit) (a : P → Bop K) : ℝ := w fun y => exc (Bop.val (a y)).range (Z y)

theorem sections_pow {Γ : K.Sub (Fin (Y.dim D))} (h : Sections Y D A (Γ.right Unit)) : Sections Y D (fun y => (A y).pow ι) (Γ.right ι) := by
  classical
  obtain ⟨le, Φ, l, s⟩ := h
  let Ψ : Formula Y Y.sites ι := ⟨ι × Φ.κ, ι × Φ.μ, .of fun m i => if m.1 = i then Φ.f m.2 () else 0, .of fun m k => if m.1 = k.1 then Φ.h m.2 k.2 else 0,
    by simp [ite_mem, Φ.f_mem], by simp [ite_mem, Φ.h_mem]⟩
  have e {V N : Type} [AddCommGroup N] {p : _ → V → N} (z : ∀ v, p 0 v = 0) (x) : Ψ.Holds p x ↔ ∀ i, Φ.Holds p fun _ => x i := by
    simp only [Formula.Holds, Ψ, Classical.skolem, (Equiv.curry ι Φ.κ V).exists_congr_left]
    simp [apply_ite p, ite_apply, z, Fintype.sum_prod_type]
  have m {z} (m : z ∈ Γ.right ι) (i) : (fun q : Unit × _ => z (i, q.2)) ∈ Γ.right Unit := mem_right.2 fun _ => mem_right.1 m i
  exact ⟨fun z k => mem_right.2 fun i => mem_right.1 (le (m k i)) (), Ψ,
    fun y x k => mem_pow.2 fun i => l y (Φ.mem_sub.2 ((e (by simp) x).1 (Ψ.mem_sub.1 k) i)),
    s.mono fun E s => s.mono fun F s z k => (e (by simp) _).2 fun i => s _ (m k i)⟩

variable (Y R) in
def multiples (E D : Filling.Divisor n) (d : Y.Pt → Bop K) := ((Y.act E D d).right ι).image (R.left _)

theorem multiples_mul_le {d a} (r : On (Y.sites ∪ U)ᶜ R) (h : Y.Acts E D d) (k : Y.Acts F E a) (o : ∀ y, (a y).On U) : multiples Y R F D (d * a) ≤ multiples Y R E D d :=
  Lin.Map.image_le_iff.2 fun _ m => Lin.Map.mem_preimage.2 (Lin.Map.mem_image.2 ⟨_, right_mem_left r (k.on o) m, by simp [h.act_mul k]⟩)

theorem exists_count {Γ : K.Sub (Fin (Y.dim D))} (h : Sections Y D A (Γ.right Unit)) (r : On (Y.sites ∪ U)ᶜ R) (u : Disjoint Y.sites U) {c} {f : J → _}
    (mc : c ∈ Y.forms W) (mf : ∀ j, f j ∈ Y.forms W) (oc : ∀ y, (c y).On U) (of : ∀ j y, (f j y).On U) {b : J → ι → Bop K} (ob : ∀ j i, (b j i).On Y.sitesᶜ)
    (mb : ∀ j x, (fun i => Bop.val (b j i) x ()) ∈ R) {k : ℕ} (pos : 0 < k) (ample : ∀ l ≤ k, (D - l • W).Ample) (p : 0 < δ) :
    ∃ l < k, ∃ e ∈ Y.forms (D - l • W), ∃ x : J → ι → Y.ring, (∀ j i, out Y.gauss.mean A (c ^ l * ((fun _ => b j i) * e - c * (x j i).1)) ≤ δ) ∧
      (∀ i, out Y.gauss.mean A (c ^ l * ∑ j, f j * (x j i).1) ≤ δ) ∧
        rk (Y.frame (D - l • W)) * (1 - Y.gauss.rank e) ≤ (1 + Fintype.card J / k) * exc (R.tens (Y.frame D)) (Γ.right ι) + δ := by
  classical
  have off {a : Y.Pt → Bop K} (o : ∀ y, (a y).On U) : Off Y.sites a := fun y => (o y).mono u.subset_compl_left
  have step {a} (l : ℕ) (m : a ∈ Y.forms W) (o : ∀ y, (a y).On U) : Y.Acts (D - (l + 1) • W) (D - l • W) a := .of_mem m (off o) (by rw [succ_nsmul]; abel)
  have acts (l : ℕ) : Y.Acts (D - l • W) D (c ^ l) := by
    induction l with
    | zero => exact .one (by simp)
    | succ l ih => exact pow_succ c l ▸ ih.mul (step l mc oc)
  let m (l : ℕ) := exc (multiples Y R (D - l • W) D (c ^ l)) (Γ.right ι)
  have anti (l) := pow_succ c l ▸ multiples_mul_le r (acts l) (step l mc oc) oc
  have top (l) : m l ≤ exc (R.tens (Y.frame D)) (Γ.right ι) := (antitone_nat_of_succ_le (f := m) (fun l => excess_mono₃ (anti l) le_rfl) l.zero_le).trans <|
    excess_mono₃ (Lin.Map.image_le_iff.2 fun _ k => Lin.Map.mem_preimage.2 ⟨right_mem_left r ((acts 0).on fun _ => Class.HasMap.one) k,
      mem_right.2 fun i => by simpa only [Lin.Map.right_apply] using (acts 0).image_le ⊤ (Lin.Map.mem_image.2 ⟨_, trivial, rfl⟩)⟩) le_rfl
  obtain ⟨l, lt, small⟩ := Finset.exists_le_of_sum_le (f := fun l => m l - m (l + 1)) (g := fun _ => exc (R.tens (Y.frame D)) (Γ.right ι) / k)
    (Finset.nonempty_range_iff.2 pos.ne') (by
      rw [Finset.sum_range_sub', Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]
      exact (sub_le_self _ (exc_nonneg ..)).trans (top 0))
  rw [Finset.mem_range] at lt
  have ab (j i) := (acts l).mul (.const (ob j i))
  have af (j) := (acts l).mul (step l (mf j) (of j))
  obtain ⟨Z, le, rank, sol⟩ := exists_solutions (Y.frame (D - l • W)) (R.left _) (Γ.right ι) (multiples Y R (D - l • W) D (c ^ l))
    (fun j => .tuple fun i => Y.act _ D (c ^ l * fun _ => b j i)) ((Y.act (D - (l + 1) • W) D (c ^ (l + 1))).right ι) (fun j => (Y.act _ D (c ^ l * f j)).right ι)
    (fun j z => Lin.Map.mem_image.2 ⟨fun q => Bop.val (b j q.1) (fun _ => Y.act _ (D - l • W) 1 z q.2) (), mem_left.2 fun p => mb j fun _ => Y.act _ (D - l • W) 1 z p, by
      simp [(acts l).act_mul (.const (ob j _)), Y.act_const _ (ob j _), diag_apply]⟩) fun j => multiples_mul_le r (acts l) (step l (mf j) (of j)) (of j)
  obtain ⟨x, mx, near, big⟩ := (sections_pow (ι := Option J × ι) h).solve (κ := Option (J × ι)) (E := (Option.elim · (D - l • W) fun _ => D - (l + 1) • W))
    (g := .of fun q s => q.1.elim (s.elim 0 fun s => if s.2 = q.2 then c ^ l * f s.1 else 0) fun j =>
      s.elim (c ^ l * fun _ => b j q.2) fun s => if s = (j, q.2) then -c ^ (l + 1) else 0) (j := none) (X := Z)
    (Option.forall.2 ⟨ample _ lt.le, fun _ => ample _ lt⟩) (by
      have a {E a} (h : Y.Acts E D a) : Acts Y (D - E) a := ⟨h.1, h.2⟩
      have z (D) : Acts Y D 0 := ⟨zero_mem _, .zero⟩
      rintro ⟨_ | j, i⟩ (_ | s) <;> dsimp only [Matrix.of_apply, Option.elim] <;> try split
      exacts [z _, a (af _), z _, a (ab ..), a (acts _).neg, z _]) le (fun (z : Fin (Y.dim (D - l • W)) → K.M) m => by
      obtain ⟨x, h, k⟩ := sol z m
      refine ⟨Option.rec z fun s p => x s.1 (s.2, p), rfl, mem_right.2 fun q => ?_⟩
      obtain ⟨_ | j, i⟩ := q
      · convert mem_right.1 k i using 2 with p
        refine (Fintype.sum_option _).trans (show Y.act (D - l • W) D 0 z p + ∑ s : J × ι,
          Y.act (D - (l + 1) • W) D (if s.2 = i then c ^ l * f s.1 else 0) (fun p => x s.1 (s.2, p)) p = _ from ?_)
        simp [apply_ite (Y.act _ D), DFunLike.ite_apply, ite_apply, Fintype.sum_prod_type]
      · convert mem_right.1 (h j) i using 2 with p
        refine (Fintype.sum_option _).trans (show Y.act (D - l • W) D (c ^ l * fun _ => b j i) z p + ∑ s : J × ι,
          Y.act (D - (l + 1) • W) D (if s = (j, i) then -c ^ (l + 1) else 0) (fun p => x s.1 (s.2, p)) p = _ from ?_)
        simp [apply_ite (Y.act _ D), DFunLike.ite_apply, ite_apply, (acts _).act_neg, ← sub_eq_add_neg]) p
  have row {a : Option J × ι → Y.Pt → Bop K} (l : (Y.gauss.mean fun y => exc (col a y).range ((A y).pow _)) ≤ δ) (q) : out Y.gauss.mean A (a q) ≤ δ := by
    refine (Y.gauss.mean.mono fun y => le_trans (excess_mono₃ (fun _ m => ?_) (map_le_iff.2 fun x m => ?_)) (excess_map_le₃ (.pull fun _ => q) _ _)).trans l
    · obtain ⟨x, -, rfl⟩ := Lin.Map.mem_image.1 m
      exact Lin.Sub.mem_map.2 ⟨_, Lin.Map.mem_image.2 ⟨x, trivial, rfl⟩, by ext; simp⟩
    · simpa [Function.comp_def] using mem_pow.1 m q
  refine ⟨l, lt, x none, mx none, fun j i => ⟨_, _, mx (j, i)⟩, fun j i => ?_, fun i => ?_, ?_⟩
  · convert row near (j, i); simp [Matrix.mulVec, dotProduct, pow_succ, mul_add, mul_assoc, sub_eq_add_neg]
  · convert row near (none, i); simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc, Fintype.sum_prod_type]
  · have e : exc (multiples Y R (D - l • W) D (c ^ l)) (Γ.right ι ⊔ multiples Y R (D - (l + 1) • W) D (c ^ (l + 1))) = m l - m (l + 1) := by
      simp only [m, exc, sup_comm (Γ.right ι), ← sup_assoc, sup_eq_left.2 (anti l)]; ring
    rw [excess_of_ge₂ le, ← multiples, e] at rank
    replace rank := rank.trans (add_le_add (mul_le_mul_of_nonneg_left small (by simp)) (top l))
    change rk Z ≤ rk (Y.frame (D - l • W)) * Y.gauss.rank (x none) + δ at big
    linear_combination rank + big

end SteinbergForms.Cover.Rational
