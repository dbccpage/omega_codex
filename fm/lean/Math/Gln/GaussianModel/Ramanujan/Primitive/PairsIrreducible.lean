import Mathlib
import Gln.GaussianModel.Ramanujan.Lattice.Rational

noncomputable section

namespace RamanujanBound.Primitive

open Submodule Module Polynomial

variable (F : Local) {k : Type} [Field k] [IsAlgClosed k] [Algebra F.𝔽 k] {s a i : ℕ}

theorem add_pow_q (x y : k) : (x + y) ^ F.q = x ^ F.q + y ^ F.q := by
  have := F.charP_closed k
  rw [F.q_eq, add_pow_char_pow]

variable (k) in
def frobScalar : k →+* k := .mk' (powMonoidHom F.q) (add_pow_q F)

@[simp] theorem frobScalar_apply (x : k) : frobScalar F k x = x ^ F.q := rfl

def frobVec : (Fin s → k) →ₛₗ[frobScalar F k] Fin s → k where
  toFun v := v ^ F.q
  map_add' _ _ := funext fun _ => add_pow_q ..
  map_smul' _ _ := funext fun _ => mul_pow ..

def orbitSpan (P : Submodule k (Fin s → k)) (v : Fin s → k) (i : ℕ) : Submodule k (Fin s → k) :=
  P ⊔ ⨆ j < i, k ∙ (frobVec F)^[j] v

variable {F} {P Q : Submodule k (Fin s → k)} {e v x : Fin s → k}

theorem orbitSpan_le : orbitSpan F P v i ≤ Q ↔ P ≤ Q ∧ ∀ j < i, (frobVec F)^[j] v ∈ Q := by simp [orbitSpan]

theorem le_orbitSpan : P ≤ orbitSpan F P v i := le_sup_left

theorem mem_orbitSpan {j} (h : j < i) : (frobVec F)^[j] v ∈ orbitSpan F P v i := (orbitSpan_le.1 le_rfl).2 j h

theorem orbitSpan_mono {j} (h : i ≤ j) : orbitSpan F P v i ≤ orbitSpan F P v j :=
  orbitSpan_le.2 ⟨le_orbitSpan, fun _ l => mem_orbitSpan (l.trans_le h)⟩

theorem frob_orbitSpan {E : Set (Fin s → k)} (fix : ∀ e ∈ E, frobVec F e = e) :
    orbitSpan F (span k E) v i ≤ (orbitSpan F (span k E) v (i + 1)).comap (frobVec F) :=
  orbitSpan_le.2 ⟨span_le.2 fun e m => by simpa [fix e m] using le_orbitSpan (subset_span m),
    fun j l => by simpa only [mem_comap, Function.iterate_succ_apply'] using mem_orbitSpan (Nat.succ_lt_succ l)⟩

theorem exists_orbitSpan {L L' : Submodule k (Fin s → k)} (step : L' ≤ L ⊔ k ∙ x) (frob : L ≤ L'.comap (frobVec F)) :
    ∃ (E : Finset (Fin s → k)) (v : Fin s → k) (i : ℕ), (∀ e ∈ E, frobVec F e = e) ∧ E.card + i ≤ finrank k L ∧
      L ≤ orbitSpan F (span k E) v i ∧ L' ≤ orbitSpan F (span k E) v (i + 1) := by
  induction L using WellFoundedLT.induction generalizing L' x with | _ L ih =>
  by_cases h : L ≤ L.comap (frobVec F)
  · obtain ⟨V, e⟩ := Local.exists_subspace (F := F) h
    obtain ⟨E, sub, c, sp, -⟩ := exists_finset_span_eq_linearIndepOn k ((algebraMap F.𝔽 k ∘ ·) '' (V : Set (Fin s → F.𝔽)))
    rw [e] at c sp
    refine ⟨E, x, 0, fun _ m => ?_, c.le, sp.ge.trans le_orbitSpan,
      step.trans (sup_le (sp.ge.trans le_orbitSpan) ((span_singleton_le_iff_mem ..).2 (mem_orbitSpan (j := 0) one_pos)))⟩
    obtain ⟨u, -, rfl⟩ := sub m
    ext; simp [frobVec, ← map_pow]
  obtain ⟨y, m, out⟩ := SetLike.not_le_iff_exists.1 h
  have step : L' ≤ L ⊔ k ∙ frobVec F y := step.trans <| sup_le le_sup_left <| (span_singleton_le_iff_mem ..).2 <| by
    simpa [span_insert, sup_comm] using mem_span_insert_exchange (K := k) (s := L) (x := frobVec F y) (y := x)
      (by simpa [span_insert, sup_comm] using step (frob m)) (by simpa using out)
  have lt : L ⊓ L.comap (frobVec F) < L := inf_lt_left.2 h
  obtain ⟨E, v, i, fix, c, -, le⟩ := ih _ lt (L' := L) (x := y) (fun z mz => by
    obtain ⟨l, ml, w, mw, e⟩ := mem_sup.1 (step (frob mz))
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 mw
    obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (Nat.zero_lt_of_lt F.one_lt_q)
    refine mem_sup.2 ⟨z - c • y, mem_inf.2 ⟨sub_mem mz (L.smul_mem c m), ?_⟩, c • y, mem_span_singleton.2 ⟨c, rfl⟩, by simp⟩
    rwa [mem_comap, map_sub, map_smulₛₗ, ← e, show frobScalar F k c = c ^ F.q from rfl, add_sub_cancel_right]) inf_le_right
  have := finrank_lt_finrank_of_lt lt
  exact ⟨E, v, i + 1, fix, by omega, le, step.trans <|
    sup_le (le.trans (orbitSpan_mono (by omega))) ((span_singleton_le_iff_mem ..).2 (frob_orbitSpan fix (le m)))⟩

theorem exists_arc (fix : frobVec F e = e) (m : x ∈ orbitSpan F (k ∙ e ⊔ P) v i) :
    ∃ c : Fin s → k[X], (fun l => (c l).eval 0) = x ∧ ∀ t ≠ 0, (fun l => (c l).eval t) ∈ orbitSpan F P (e + t • v) (i + 1) := by
  let ev (t : k) := (leval t).compLeft (Fin s)
  suffices orbitSpan F (k ∙ e ⊔ P) v i ≤ (⨅ t ≠ 0, (orbitSpan F P (e + t • v) (i + 1)).comap (ev t)).map (ev 0) by
    obtain ⟨c, h, e⟩ := this m
    exact ⟨c, e, fun t n => (mem_iInf _).1 ((mem_iInf _).1 h t) n⟩
  have ev_apply (t c) : ev t c = fun l => (c l).eval t := rfl
  simp only [orbitSpan_le, sup_le_iff, span_singleton_le_iff_mem]
  simp only [SetLike.le_def, Submodule.mem_map, mem_iInf, mem_comap, ev_apply]
  refine ⟨⟨⟨fun l => C (e l) + X * C (v l), fun t _ => ?_, by simp⟩,
    fun x m => ⟨fun l => C (x l), fun t _ => by simpa using le_orbitSpan m, by simp⟩⟩, fun j l => ?_⟩
  · simp only [eval_add, eval_mul, eval_C, eval_X]
    exact mem_orbitSpan (j := 0) i.succ_pos
  obtain ⟨r, hr⟩ : ∃ r, F.q = r + 2 := ⟨F.q - 2, by have := F.one_lt_q; omega⟩
  have iter (j) (v : Fin s → k) : (frobVec F)^[j] v = v ^ F.q ^ j := congrFun (pow_iterate ..) v
  refine ⟨fun l => (C (v l) - X ^ (r + 1) * C (v l ^ F.q)) ^ F.q ^ j, fun t n => (smul_mem_iff _ (pow_ne_zero (F.q ^ j) n)).1 ?_,
    by ext; simp [iter]⟩
  convert sub_mem (mem_orbitSpan (F := F) (P := P) (v := e + t • v) (l.trans i.lt_succ_self)) (mem_orbitSpan (Nat.succ_lt_succ l)) using 1
  rw [Function.iterate_succ_apply, ← iterate_map_sub, map_add, fix, iter]
  ext l
  simp only [Pi.smul_apply, smul_eq_mul, eval_pow, ← mul_pow, Pi.pow_apply]
  congr 1; simp [show frobVec F (t • v) = (t • v) ^ F.q from rfl, hr]; ring

variable {κ : Type} (I J : κ → Prop) [DecidablePred I]

variable (F k s a) in
def columns : Set (Fin s × κ → k) := {g | ∃ (L L' : Submodule k (Fin s → k)) (x : Fin s → k), finrank k L ≤ a ∧ L ⊔ k ∙ x = L' ∧
  L ≤ L'.comap (frobVec F) ∧ ∀ j, J j → (fun l => g (l, j)) ∈ if I j then L else L'}

variable (F) in
def adapted (P : Submodule k (Fin s → k)) (i : ℕ) : Set (Fin s × κ → k) :=
  {g | ∃ v, ∀ j, J j → (fun l => g (l, j)) ∈ orbitSpan F P v (i + if I j then 0 else 1)}

variable {I J}

open MvPolynomial (vanishingIdeal)

theorem vanishingIdeal_adapted {E : Finset (Fin s → k)} (fix : ∀ e ∈ E, frobVec F e = e) (h : E.card + i ≤ a) :
    vanishingIdeal k (adapted F I J (⊥ : Submodule k (Fin s → k)) a) ≤ vanishingIdeal k (adapted F I J (span k (E : Set (Fin s → k))) i) := by
  classical
  induction E using Finset.induction generalizing i with
  | empty =>
    rw [Finset.coe_empty, span_empty]
    exact fun f z g ⟨v, m⟩ => z g ⟨v, fun j l => orbitSpan_mono (by omega) (m j l)⟩
  | insert e E new ih =>
    rw [Finset.forall_mem_insert] at fix
    rw [Finset.coe_insert, span_insert]
    refine (ih (i := i + 1) fix.2 (by rw [Finset.card_insert_of_notMem new] at h; omega)).trans fun f z g ⟨v, m⟩ => ?_
    have (j : κ) : ∃ c : Fin s → k[X], (fun l => (c l).eval 0) = (fun l => g (l, j)) ∧
        (J j → ∀ t ≠ 0, (fun l => (c l).eval t) ∈ orbitSpan F (span k E) (e + t • v) (i + 1 + if I j then 0 else 1)) := by
      by_cases l : J j
      · simpa only [l, true_imp_iff, add_right_comm i 1] using exists_arc fix.1 (m j l)
      · exact ⟨fun l => C (g (l, j)), by simp [l]⟩
    choose c zero arc using this
    have ev (t : k) : (MvPolynomial.aeval (fun p : Fin s × κ => c p.2 p.1) f).eval t = MvPolynomial.aeval (fun p => (c p.2 p.1).eval t) f :=
      MvPolynomial.comp_aeval_apply _ (Polynomial.aeval t) f
    have := eq_zero_of_infinite_isRoot _ <| (Set.finite_singleton (0 : k)).infinite_compl.mono
      fun t n => (ev t).trans (z _ ⟨e + t • v, fun j l => arc j l t n⟩)
    rw [show g = fun p => (c p.2 p.1).eval 0 from funext fun p => (congrFun (zero p.2) p.1).symm, ← ev, this, eval_zero]

theorem orbitSpan_bot : orbitSpan F ⊥ v i = span k (.range fun l : Fin i => (frobVec F)^[l] v) :=
  eq_of_forall_ge_iff fun Q => by simp [orbitSpan_le, span_le, Set.range_subset_iff, Fin.forall_iff]

theorem isPrime_adapted : (vanishingIdeal k (adapted F I J (⊥ : Submodule k (Fin s → k)) a)).IsPrime := by
  classical
  let N (j : κ) := a + if I j then 0 else 1
  let φ (p : Fin s × κ) : MvPolynomial (Fin s ⊕ (Σ j, Fin (N j)) ⊕ Fin s × κ) k :=
    if J p.2 then ∑ l : Fin (N p.2), .X (.inr (.inl ⟨p.2, l⟩)) * .X (.inl p.1) ^ F.q ^ l.1 else .X (.inr (.inr p))
  have mem (v x : Fin s → k) (N) : x ∈ orbitSpan F ⊥ v N ↔ ∃ c : Fin N → k, ∀ i, ∑ l, c l * v i ^ F.q ^ l.1 = x i := by
    simp [orbitSpan_bot, mem_span_range_iff_exists_fun, funext_iff, frobVec]
  have range : adapted F I J (⊥ : Submodule k (Fin s → k)) a = .range fun y p => MvPolynomial.aeval y (φ p) := by
    ext g
    simp only [adapted, mem, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, h⟩
      choose! c h using h
      refine ⟨Sum.elim v (Sum.elim (fun l => c l.1 l.2) g), funext fun p => ?_⟩
      by_cases l : J p.2
      · simpa [φ, l] using h _ l p.1
      · simp [φ, l]
    · rintro ⟨y, rfl⟩
      exact ⟨fun i => y (.inl i), fun j l => ⟨fun l => y (.inr (.inl ⟨j, l⟩)), fun i => by simp [φ, l, N]⟩⟩
  convert RingHom.ker_isPrime (MvPolynomial.aeval (R := k) φ)
  ext f
  simp only [range, MvPolynomial.mem_vanishingIdeal_iff, Set.forall_mem_range, ← MvPolynomial.comp_aeval_apply, RingHom.mem_ker]
  exact MvPolynomial.funext_iff (q := 0) |>.symm

theorem isPrime_columns : (vanishingIdeal k (columns F k s a I J)).IsPrime := by
  suffices vanishingIdeal k (columns F k s a I J) = vanishingIdeal k (adapted F I J (⊥ : Submodule k (Fin s → k)) a) from this ▸ isPrime_adapted
  refine le_antisymm (MvPolynomial.vanishingIdeal_anti_mono ?_) ?_
  · rintro g ⟨v, m⟩
    refine ⟨orbitSpan F ⊥ v a, orbitSpan F ⊥ v (a + 1), (frobVec F)^[a] v, ?_, by simp only [orbitSpan, Nat.iSup_lt_succ, sup_assoc],
      by simpa using frob_orbitSpan (F := F) (E := ∅) (v := v) (i := a) (by simp), fun j l => ?_⟩
    · rw [orbitSpan_bot]; exact (finrank_range_le_card _).trans (Fintype.card_fin _).le
    · split_ifs with h <;> simpa [h] using m j l
  rintro f z g ⟨L, L', x, d, step, frob, m⟩
  obtain ⟨E, v, i, fix, c, lo, hi⟩ := exists_orbitSpan step.ge frob
  refine vanishingIdeal_adapted fix (c.trans d) z g ⟨v, fun j l => ?_⟩
  have := m j l
  split_ifs at this ⊢
  exacts [lo this, hi this]

end RamanujanBound.Primitive
