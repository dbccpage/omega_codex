import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Sections.IdealCompletion
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Sections.Defs
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Balls.Lemmas
import Gln.GaussianModel.RankTwo.Multipliers.Nagata.NefProperty

noncomputable section
namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Nagata Finset SubsystemClass
variable {A₀ A : Multi} {n q : ℕ} {u : ℕ → ℕ} {B : Ball} {s s' : Finset (Fin n)} {a b : Fin q} {l l' : ℕ} {j : Fin n}

def Multi.pointAt (A : Multi) (j : Fin n) (a : Fin q) : Centre (A.ground j) ((A.upow (nestedTupleUltrafilter n q)).ground j) := (A.point j).push ((A.centre n q a).ground j)

theorem Multi.toHom_pointAt (A : Multi) (j : Fin n) (a : Fin q) : (A.pointAt j a).toHom = (A.diag _).ground j := congr(($(A.centre_diag (n := n) a)).ground j)

theorem dot_pointAt {O : Origin (A.ground j)} (h : O.Small B) (ne : a ≠ b) : Surf.dot (O.divisor (A.pointAt j a) B) (O.divisor (A.pointAt j b) B) = 0 := by
  induction q with
  | zero => exact a.elim0
  | succ q ih =>
    let w := ((A.upow (nestedTupleUltrafilter n q)).point j).push ((A.step n q).ground j)
    have old (a : Fin q) : O.divisor (A.pointAt j a.castSucc) B = w.cl (O.divisor (A.pointAt j a) B) := by
      simp only [Multi.pointAt, h.proper.divisor_push, A.centre_castSucc]
      exact Ground.Hom.cl_comp w.toHom ((A.centre n q a).ground j) _
    have new : O.divisor (A.pointAt j (.last q)) B = (O.map ((A.diag (nestedTupleUltrafilter n q)).ground j)).divisor w B := by
      rw [← Origin.divisor_restrict]
      exact congrArg (O.divisor · B) (Centre.ext_value fun _ _ X => (congr(($(A.centre_last (n := n) (q := q))).emb (Fun.value A.k j X))).trans
        (congrArg ((A.step n q).emb ·) (MultiSurfaceFunctions.map_value _ j X)))
    have last (a : Fin q) := ((h.map ((A.diag (nestedTupleUltrafilter n q)).ground j)).isGeneric w).orthogonal (O.divisor (A.pointAt j a) B)
    simp only [← old, ← new] at last
    induction a using Fin.lastCases <;> induction b using Fin.lastCases
    · exact (ne rfl).elim
    · rw [Surf.dot_comm, last]
    · exact last _
    · simpa [old] using ih fun e => ne (congrArg _ e)

theorem among_zero {Ω : Lin} [Tensor Ω] (m : Multiset (SubsystemClass Ω)) (r) : among m 0 = full (among m r).whole := by
  unfold among; simp [Layout.among, Layout.words]

theorem prod_le_prod_subsystemClassMk {Ω : Lin} [Tensor Ω] {α : Type} {X Y : α → SubsystemClass Ω} (h : ∀ a, X a ≤ Y a) (t : Finset α) : ∏ a ∈ t, X a ≤ ∏ a ∈ t, Y a :=
  prod_hom_rel (r := (· ≤ ·)) le_rfl fun a _ _ l => SubsystemClass.mul_le_mul (h a) l

theorem divisor_add_le_of_mul {Ω : Lin} [Tensor Ω] [Complete Ω] {ι : Type} [Fintype ι] [Nonempty ι] {𝓕 : Varieties (fun _ : ℕ => Ω) ι} {K K' X P} (k : IsIdeal 𝓕 K)
    (k' : IsIdeal 𝓕 K') (x : IsPart 𝓕 X) (r : 𝓕.Rational P) (l : ∀ i, K i * full (P i) ≤ K' i) : divisor 𝓕 (K' + X) ≤ divisor 𝓕 (X + K) := by
  have f := isIdeal_full r
  refine (divisor_anti ((k.mul f).add x).1 (k'.add x).1 (.of_forall fun i => SubsystemClass.add_le_add (l i) (le_refl (X i)))).trans ?_
  grw [divisor_mul_add_le k f x, divisor_add_le f x, divisor_full r, add_zero, show K + X = X + K from funext fun i => SubsystemClass.add_comm (K i) (X i)]

namespace Origins
variable (O : Origins A)

def idealAt (u : ℕ → ℕ) (B : Ball) (s : Finset (Fin n)) (a : Fin q) (l : ℕ) := (A.centre n q a).parts fun i => O.ham s B (l * u i)

def crowd (u : ℕ → ℕ) (B : Ball) (s : Fin q → Finset (Fin n)) (l : Fin q → ℕ) := ∏ a, O.idealAt u B (s a) a (l a)

@[simp] theorem idealAt_zero : O.idealAt u B s a 0 = 1 := funext fun _ => by simp [idealAt, Multi.Hom.parts, ham]

theorem idealAt_singleton [NeZero n] : O.idealAt u B {j} a l = fun i => (Fun.value _ j).subsystemMap ((O.of j).ham (A.pointAt j a) B (l * u i)) := funext fun i => by
  obtain ⟨C, N, D, e⟩ := ((O.of j).ham (A.point j) B (l * u i)).exists_rep
  simp only [idealAt, Multi.Hom.parts, O.hamming_singleton j B (l * u i), Multi.pointAt, Origin.hamming_push, ← e, SitedFieldEmbedding.subsystemMap_subsys, MultiSurfaceFunctions.map_value, Multi.Hom.ground_emb]

theorem crowd_map [NeZero n] (g : A.Hom A₀) (s : Fin q → Finset (Fin n)) (l) : (g.upow _).parts (O.crowd u B s l) = (O.map g).crowd u B s l := funext fun i => by
  simp only [Multi.Hom.parts, crowd, Finset.prod_apply, map_prod, idealAt]
  refine prod_congr rfl fun a _ => ?_
  rw [O.hamming_map g]
  obtain ⟨C, N, D, e⟩ := (O.ham (s a) B (l a * u i)).exists_rep
  simp only [← e, SitedFieldEmbedding.subsystemMap_subsys, MultiSurfaceFunctions.map_map, ← Multi.Hom.comp_emb, A.centre_comp_ultrapower]

theorem crowd_mul_le (s : Fin q → Finset (Fin n)) (l l' i) : (O.crowd u B s l * O.crowd u B s l') i ≤ O.crowd u B s (l + l') i := by
  simp only [crowd, ← prod_mul_distrib, Finset.prod_apply]
  refine prod_le_prod_subsystemClassMk (fun a => (map_mul ..).ge.trans (SitedFieldEmbedding.subsystemMap_mono _ ((among_mul_le ..).trans ?_))) _
  simp only [ham, Pi.add_apply, add_mul, add_smul]
  exact among_anti _ (by rw [Nat.cast_add, mul_add]; exact Nat.ceil_add_le ..)

theorem exists_mul_le [NeZero n] {B' : Fin n → Ball} (sub : s' ⊆ s) (m : ∀ j, (B' j).members = B.members) (r : B.radius ≤ ∑ j ∈ s', (B' j).radius) (i) :
    (∏ j ∈ s', O.idealAt u (B' j) {j} a l) i * full (O.idealAt u B (s \ s') a l i).whole ≤ O.idealAt u B s a l i := by
  have (t : Finset (Fin n)) (k) : ∏ j ∈ t, O.ham {j} (B' j) k ≤ among (k • t.val.map (O.vanishing B.members)) (∑ j ∈ t, ⌈(B' j).radius * k⌉₊) := by
    induction t using Finset.cons_induction with
    | empty => simp
    | cons j t _ h =>
      grw [prod_cons, h, ham, among_mul_le, sum_cons, m, ← smul_add, ← Multiset.map_add, singleton_val, Multiset.singleton_add, cons_val]
  simp only [Finset.prod_apply, idealAt, Multi.Hom.parts, SitedFieldEmbedding.whole_subsystemMap, ← SitedFieldEmbedding.subsystemMap_full, ← map_prod, ← map_mul]
  refine SitedFieldEmbedding.subsystemMap_mono _ ?_
  grw [this, ham, ← among_zero, among_mul_le, ← smul_add, ← Multiset.map_add, sdiff_val, add_tsub_cancel_of_le (val_le_iff.2 sub)]
  exact among_anti _ (by grw [r, sum_mul]; exact le_sum_of_subadditive _ (by simp) Nat.ceil_add_le ..)

namespace Small
variable [NeZero n] {O} (h : O.Small B) (pos : ∀ i, 0 < u i) (top : Tendsto u 𝒩 atTop)
local notation "𝓕" => Multi.scaled (A.upow (nestedTupleUltrafilter n q)) u n
include h pos top

theorem isIdeal_at (ne : s.Nonempty) (a : Fin q) (l) : IsIdeal 𝓕 (O.idealAt u B s a l) := by
  obtain rfl | p := l.eq_zero_or_pos
  · simpa using isIdeal_one
  exact (A.centre n q a).carriesParts.isIdeal (h.isIdeal_hamming₂ ne pos top p)

theorem rational_at (s : Finset (Fin n)) (a : Fin q) (l) : (𝓕).Rational fun i => (O.idealAt u B s a l i).whole := by
  obtain rfl | ne := s.eq_empty_or_nonempty
  exacts [Varieties.Rational.one.congr (.of_forall (by simp [idealAt, Multi.Hom.parts, ham])), (h.isIdeal_at pos top ne a l).whole]

theorem divisor_at (ne : s.Nonempty) (a : Fin q) (l) : divisor 𝓕 (O.idealAt u B s a l) = (l : ℝ) • (A.centre n q a).ns (O.ball u s B) := by
  obtain rfl | p := l.eq_zero_or_pos
  · simp
  exact ((A.centre n q a).carriesParts.divisor (h.isIdeal_hamming₂ ne pos top p).1).trans (by rw [h.divisor_hamming ne pos top p, map_smul])

theorem contains (ne : s.Nonempty) (a : Fin q) (l R) :
    Contains u R (O.idealAt u B s a l) (fun j t i => (O.of j).ham (A.pointAt j a) (rung B R t) (l * u i)) s := fun s' sub t e X x => by
  have k : IsIdeal 𝓕 (∏ j ∈ s', O.idealAt u (rung B R (t j)) {j} a l) := .prod fun j m => isIdeal_at (fun i => (h i).mono <| le_ballAtStep_of_le <|
    Nat.le_of_succ_le_succ ((single_le_sum (f := (t · + 1)) (by simp) m).trans e.le)) pos top (by simp) ..
  have r := h.rational_at pos top (s \ s') a l
  have f := isIdeal_full r
  have le := localShare_anti (k.mul f) (h.isIdeal_at pos top ne a l) (.of_forall (O.exists_mul_le sub (fun _ => rfl) (by
    simp only [rung_radius, ← mul_sum, ← sum_div]; norm_cast; rw [e, div_self (by positivity), mul_one]))) x
  grw [le, ← mul_one X, localShare_mul_mul k f x isIdeal_one.1, localShare_le_divisor f isIdeal_one.1, divisor_full r]
  simp only [idealAt_singleton, add_zero, mul_one, le_rfl]

theorem coprime_at (m : j ∈ s) (m' : j ∈ s') (ne : a ≠ b) (p : 0 < l) (p' : 0 < l') : divisor 𝓕 (O.idealAt u B s a l + O.idealAt u B s' b l') = 0 := by
  have ideal {s : Finset (Fin n)} (m : j ∈ s) := h.isIdeal_at (q := q) pos top ⟨j, m⟩
  have one := ideal (mem_singleton_self j)
  have key {s : Finset (Fin n)} (m : j ∈ s) (a l) {X} (x : IsPart 𝓕 X) : divisor 𝓕 (O.idealAt u B s a l + X) ≤ divisor 𝓕 (X + O.idealAt u B {j} a l) :=
    divisor_add_le_of_mul (one a l) (ideal m a l) x (h.rational_at pos top (s \ {j}) a l) fun i => by
      have := O.exists_mul_le (u := u) (a := a) (l := l) (B := B) (B' := fun _ => B) (singleton_subset_iff.2 m) (fun _ => rfl) (by simp) i
      rwa [prod_singleton] at this
  refine le_antisymm (((key m a l (ideal m' b l').1).trans (key m' b l' (one a l).1)).trans_eq ?_) (divisor_nonneg ((ideal m a l).add (ideal m' b l').1).1)
  have x := (Hybrid.isIdeal_hamming_of_small (h j) (A.pointAt j a) top p).1.add (Hybrid.isIdeal_hamming_of_small (h j) (A.pointAt j b) top p').1
  have z := divisor_ham_add_ham_eq_zero_of_orthogonal (h j) (h j) ((A.toHom_pointAt j a).trans (A.toHom_pointAt j b).symm) top p p' (dot_pointAt (h j) ne)
  have := Multi.divisor_value_eq_zero (A := A.upow (nestedTupleUltrafilter n q)) (j := j) (u := u) x z
  simp only [Pi.add_apply, SitedFieldEmbedding.subsystemMap_add] at this
  rwa [idealAt_singleton, idealAt_singleton, Pi.add_def]

theorem localShare_at (j : Fin n) (a : Fin q) (p : 0 < l) : localShare 𝓕 (O.idealAt u B {j} a l) (O.idealAt u B {j} a l) ≤ 0 := by
  have k := Hybrid.isIdeal_hamming_of_small (h j) (A.pointAt j a) top p
  have := localShare_le_of_error (h j) (A.pointAt j a) top p ⟨k.isOver, _, (rational_pow top ((O.of j).fixed_prod B.members)).pow l,
    .of_forall fun i => by simp [pow_mul']⟩ ((h j).error_hamming_one (A.pointAt j a) (u := l • u) (top.const_mul_atTop' p) le_rfl).le
  rw [idealAt_singleton]
  simpa using Multi.localShare_value_le (A := A.upow (nestedTupleUltrafilter n q)) k k.1 (by positivity) this

theorem isIdeal_crowd {s : Fin q → Finset (Fin n)} (m : ∀ a, j ∈ s a) (l) : IsIdeal 𝓕 (O.crowd u B s l) := .prod fun a _ => h.isIdeal_at pos top ⟨j, m a⟩ ..

theorem divisor_crowd {s : Fin q → Finset (Fin n)} (m : ∀ a, j ∈ s a) (l) : divisor 𝓕 (O.crowd u B s l) = ∑ a, (l a : ℝ) • O.ballAt u B s a :=
  (divisor_prod fun a _ => h.isIdeal_at pos top ⟨j, m a⟩ ..).trans (sum_congr rfl fun a _ => h.divisor_at pos top ⟨j, m a⟩ ..)

end Small
end Origins
end RankTwoForms.Hybrid
