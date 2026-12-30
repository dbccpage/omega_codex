import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.Module.RegularSequences

noncomputable section

namespace SteinbergForms.Scalar.Cox

open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Lam Submodule Function Filter
open SteinbergRankThree (Bop)
open scoped ENNReal Finset Pointwise

variable {K : Lin} [Tensor K] [ValuedField K] {M Λ I : Type} [AddCommGroup M] [Module (Bop K)ᵐᵒᵖ M] [AddCommGroup Λ] [PartialOrder Λ]
  (C : Cox K M Λ) (N : Mod K M Λ) (ρ : I → ℕ) (v : I → Λ) (x : I → ℕ → C.R) (b : Finset I)

def _root_.SteinbergForms.Scalar.Mod.Grows (u : Λ) (D : ℕ) : Prop := ∀ w ∈ N.dom, ∃ c ≥ (0 : ℝ), ∀ n : ℕ, (n + 1) * N.size (w + n • u) ≤ c * (n + 1) ^ D

def Spans (u : Λ) (q : Set C.R) (w : Λ) : Prop := ∀ ⦃Z⦄, Full Z → N.B w ≤ Z → (∀ a ∈ q, N.A (w - u) ≤ comap (C.act a) Z) → N.A w ≤ Z

def twice (s : Finset I) : Mod K M Λ := C.cuts N (v ·.1) (uncurry x) (s ×ˢ .range 2)

def Onto (w : Λ) : Prop := ∀ i ∈ b, ∀ w' ≥ w, C.Spans N (v i) (x i '' Set.Iio (ρ i)) (w' + v i)

variable {C N ρ v x b} {N' : Mod K M Λ} {u w w' : Λ} {a : C.R} {P : Set C.R} {D : ℕ}

theorem Spans.mono {q q'} (h : C.Spans N u q w) (l : q ⊆ q') : C.Spans N u q' w := fun _ f b k => h f b fun a m => k a (l m)

theorem Onto.mono (h : C.Onto N ρ v x b w) (e : N'.A = N.A) (l : N.B ≤ N'.B) (k : w ≤ w') : C.Onto N' ρ v x b w' :=
  fun i m u p _ f z => e ▸ h i m u (k.trans p) f ((l _).trans z)

theorem le_cut : N.B ≤ (C.cut N u a).B := fun _ => le_sup_left.trans (le_hull _)

theorem IsMod.size_anti (h : C.IsMod N) (e : N'.A = N.A) (l : N.B ≤ N'.B) (w) : N'.size w ≤ N.size w :=
  ENNReal.toReal_mono (dim_map_ne_top (h.finite w) _) (quot_mono (e.le w) (l w))

theorem twice_mono {s t} (l : s ⊆ t) : (C.twice N v x s).B ≤ (C.twice N v x t).B :=
  fun _ => hull_mono (sup_le_sup_left (biSup_mono fun _ m => Finset.product_subset_product_left l m) _)

theorem twice_insert [DecidableEq I] {i s} (n : i ∉ s) : C.twice N v x (insert i s) = C.cut (C.cut (C.twice N v x s) (v i) (x i 0)) (v i) (x i 1) := by
  rw [twice, show insert i s ×ˢ Finset.range 2 = insert (i, 1) (insert (i, 0) (s ×ˢ .range 2)) by ext ⟨_, _⟩; grind, cuts_cons (by simp [n]),
    cuts_cons (by simp [n])]; rfl

theorem Regular.pair [DecidableEq I] {e i s} (r : C.Regular N (v ·.1) (uncurry x) (e ×ˢ .range 2)) (l : s ⊆ e) (m : i ∈ e) (n : i ∉ s) :
    C.Reg (C.twice N v x s) (v i) (x i 0) ∧ C.Reg (C.cut (C.twice N v x s) (v i) (x i 0)) (v i) (x i 1) := by
  have k := r (insert (i, 0) (s ×ˢ .range 2)) (by intro; grind) (i, 1) (by simpa) (by simpa)
  rw [cuts_cons (by simp [n])] at k
  exact ⟨r _ (Finset.product_subset_product_left l) (i, 0) (by simpa) (by simpa), k⟩

variable [IsOrderedAddMonoid Λ] [C.Ample]

theorem Free.le_of_grows (f : C.Free P u) (h : C.Good N) (g : N.Grows u 0) (m : w ∈ N.dom) : N.A w ≤ N.B w := by
  obtain ⟨c, -, k⟩ := g w m
  refine h.full w ((h.ofReal_size w).symm.trans (ENNReal.ofReal_eq_zero.2 (not_lt.1 fun p => ?_)))
  obtain ⟨n, l⟩ := exists_lt_nsmul p c
  have := k n
  grw [← f.size_le h m n] at this; rw [nsmul_eq_mul] at l; linarith

theorem Reg.grows (r : C.Reg N u a) (f : C.Free P u) (h : C.Good N) (g : N.Grows u (D + 1)) : (C.cut N u a).Grows u D := fun w m => by
  obtain ⟨c, p, k⟩ := g w (h.upper (sub_le_self _ f.nonneg) m)
  refine ⟨c * 2 ^ D, by positivity, fun n => ?_⟩
  have k := k (n + n)
  rw [pow_succ', mul_left_comm, mul_le_mul_iff_right₀ (by positivity)] at k
  grw [r.mul_size_le f h (sub_add_eq_add_sub w u _ ▸ h.add_mem m (nsmul_nonneg f.nonneg n)), add_assoc, ← add_nsmul, k, mul_assoc, ← mul_pow]
  gcongr; push_cast; linarith

theorem Free.exists_spans (f : C.Free P u) (h : C.Good N) (h' : C.Good N') (g : N.Grows u D) :
    ∃ q : Finset C.R, #q ≤ D ∧ (∀ a ∈ q, a ∈ P ∧ C.Reg N' u a) ∧ ∀ w, w - D • u ∈ N.dom → C.Spans N u q w := by
  classical
  induction D generalizing N with
  | zero => exact ⟨∅, le_rfl, by simp, fun w m _ _ l _ => (f.le_of_grows h g (by simpa using m)).trans l⟩
  | succ D ih =>
    obtain ⟨a, p, -, r⟩ := f.exists_reg (S := {N, N'}) (by simp) (by simp [*])
    obtain ⟨q, c, k, s⟩ := ih ((r N (by simp)).good h) ((r N (by simp)).grows f h g)
    exact ⟨insert a q, by grw [Finset.card_insert_le, c], by simp_all, fun w m Z z l t => s w (by simpa [cut, succ_nsmul, sub_sub] using m) z
      (hull_le z (sup_le l (map_le_iff_le_comap.2 (t a (by simp))))) fun b m => t b (by simp_all)⟩

theorem Free.exists_onto {P : Submonoid C.R} (f : C.Free P u) (h : C.Good N) (h' : C.Good N') (g : N.Grows u D) (n : ℕ) :
    ∃ q : ℕ → C.R, (∀ c, q c ∈ P ∧ C.Reg N' (n • u) (q c)) ∧ ∀ w, w - D • u ∈ N.dom → C.Spans N (n • u) (q '' Set.Iio (D ^ n)) (w + n • u) := by
  classical
  obtain ⟨t, c, r, s⟩ := f.exists_spans h h' g
  obtain ⟨q, c, r, s⟩ : ∃ q : Finset C.R, #q ≤ D ^ n ∧ (∀ a ∈ q, a ∈ P ∧ C.Reg N' (n • u) a) ∧
      ∀ w, w - D • u ∈ N.dom → C.Spans N (n • u) q (w + n • u) := by
    induction n with
    | zero =>
      simp only [zero_nsmul, add_zero]
      exact ⟨{1}, le_rfl, by simpa using ⟨C.one, fun _ s m => by simp [h'.unit m]⟩, fun w _ Z _ _ k s m => by
        simpa [h.unit m] using @k 1 (by simp) s (by simpa)⟩
    | succ n ih =>
      obtain ⟨q, d, k, z⟩ := ih
      rw [succ_nsmul]
      refine ⟨q * t, by grw [Finset.card_mul_le, c, d, pow_succ], Finset.forall_mem_image₂.2 fun a i b j => ⟨P.mul_mem (k a i).1 (r b j).1,
        C.mul (k a i).2.1 (r b j).2.1, fun m s p e => (k a i).2.inj m s p ((r b j).2.inj (h'.add_mem m (nsmul_nonneg f.nonneg n)) _
          (h'.top (k a i).2.1 p) (by rwa [add_assoc, act_comm, ← act_mul]))⟩, fun w m Z full l e => s _ ?_ full l fun b j => ?_⟩
      · rw [← sub_add_eq_add_sub, ← succ_nsmul]; exact h.add_mem m (nsmul_nonneg f.nonneg _)
      rw [← add_assoc, add_sub_cancel_right]
      exact z w m (full.comap _) (fun _ p => l (add_assoc w .. ▸ h.bot (r b j).2.1 p)) fun a i s p => by
        simpa [C.act_comm b] using @e _ (Finset.mul_mem_mul i j) s (by simpa using p)
  obtain ⟨a, p, -, k⟩ := (show C.Free P (n • u) by clear * - f; induction n; exacts [by simpa using .zero P, succ_nsmul u _ ▸ .add ‹_› f]).exists_reg
    (S := {N'}) (by simp) (by simpa)
  exact ⟨fun c => if l : c < #q then q.equivFin.symm ⟨c, l⟩ else a, fun c => by dsimp only; split; exacts [r _ (by simp), ⟨p, k _ rfl⟩],
    fun w m => (s w m).mono fun b i => ⟨q.equivFin ⟨b, i⟩, (Fin.is_lt _).trans_le c, by simp⟩⟩

variable [LinearOrder I] [Fintype I]

omit [C.Ample] in
theorem Regular.coh_le_split {e} (r : C.Regular N (v ·.1) (uncurry x) (e ×ˢ .range 2)) (h : C.Good N) (d : ∀ i c, C.Deg (v i) (x i c))
    (two : ∀ i ∈ e, ρ i = 2) (m : w - ∑ i ∈ e, v i ∈ N.dom) {t} (l : t ⊆ e) :
    letI y := t.piecewise 0 fun i c => C.act (x i c); letI W (s : Finset I) := w + ∑ i ∈ s, v i - ∑ i ∈ t \ s, v i
    letI A s := N.A (W s); letI B s := (C.twice N v x (s ∩ t)).B (W s)
    (Stable y A ∧ Stable y B) ∧ ∀ k, C.coh N ρ v x w k ≤ multiCubeCohomologyDim (t.piecewise 1 ρ) y A B k := by
  let W (t s : Finset I) := w + ∑ i ∈ s, v i - ∑ i ∈ t \ s, v i
  let y (t : Finset I) := t.piecewise 0 fun i c => C.act (x i c)
  have up {t s j} (a : j ∉ s) (b : j ∉ t) : W t (insert j s) = W t s + v j := by
    simp only [W, Finset.sum_insert a, Finset.sdiff_insert_of_notMem b]; abel
  have good {t} (l : t ⊆ e) (s) : C.Good (C.twice N v x (s ∩ t)) := r.good h (Finset.product_subset_product_left (by grind))
  have st {t} (l : t ⊆ e) : Stable (y t) (fun s => N.A (W t s)) ∧ Stable (y t) fun s => (C.twice N v x (s ∩ t)).B (W t s) := by
    have c (i c j d) (_ : i ≠ j) : Commute (y t i c) (y t j d) := by simp only [y, Finset.piecewise]; split_ifs <;> simp [(Commute.all ..).map]
    constructor <;> refine ⟨c, fun {s j z} c n k => ?_⟩ <;> by_cases o : j ∈ t <;> simp only [y, Finset.piecewise, o, ite_true, ite_false]
    exacts [zero_mem _, up n o ▸ h.top (d j c) k, zero_mem _, by rw [up n o, Finset.insert_inter_of_notMem o]; exact (good l s).bot (d j c) k]
  refine ⟨st l, fun k => ?_⟩
  change _ ≤ multiCubeCohomologyDim _ (y t) (fun s => N.A (W t s)) (fun s => (C.twice N v x (s ∩ t)).B (W t s)) k
  induction t using Finset.induction with
  | empty => simp [y, W, twice, h.cuts_empty, coh]
  | insert i t n ih =>
    obtain ⟨ie, le⟩ := Finset.insert_subset_iff.1 l
    have yi (c) : y t i c = C.act (x i c) := by simp [y, n]
    have reg (s) := r.pair (s := s ∩ t) (by grind) ie (by simp [n])
    have dom {s} (o : i ∉ s) : W t s - v i ∈ (C.twice N v x (s ∩ t)).dom := by
      refine h.upper ?_ m
      simp only [W, Finset.sum_product, ← Fintype.sum_ite_mem e, ← Fintype.sum_ite_mem s, ← Fintype.sum_ite_mem (t \ s), ← Fintype.sum_ite_mem (s ∩ t)]
      rw [← Fintype.sum_ite_eq' i v]
      simp only [sub_eq_add_neg, add_assoc, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      gcongr w + ∑ j, ?_ with j
      have p := C.nonneg (d j 0); have := @le j
      clear * - p this o n ie
      by_cases a : j = i <;> by_cases b : j ∈ s <;> by_cases c : j ∈ t <;> by_cases d : j ∈ e <;> simp_all [two_nsmul, _root_.neg_le_self]
    have dom' {s} (o : i ∉ s) := (good le s).upper (sub_le_self _ (C.nonneg (d i 0))) (dom o)
    obtain ⟨a, b, c⟩ := multiCubeCohomologyDim_pair (ρ := t.piecewise 1 ρ) (st le).1 (st le).2 (i := i) (by simp [n, two i ie]) fun s o => by
      rw [yi, up o n, Finset.insert_inter_of_notMem n]; exact (reg s).1.inj (dom' o)
    have ey : update (y t) i 0 = y (insert i t) := (Finset.piecewise_insert ..).symm
    simp only [ey, yi] at a b c
    have b' := b.hull
    have inside {s} (o : i ∈ s) : W (insert i t) s = W t s ∧ W t (s.erase i) = W t s - v i :=
      ⟨by simp [W, Finset.insert_sdiff_of_mem _ o], eq_sub_of_add_eq (by rw [← up (by simp) n, Finset.insert_erase o])⟩
    have outside {s} (o : i ∉ s) : W (insert i t) s = W t s - v i := by simp [W, Finset.insert_sdiff_of_notMem _ o, n]; abel
    refine (ih le).trans ((c k).trans ((multiCubeCohomologyDim_hull a b k).trans_le ?_))
    rw [Finset.piecewise_insert t 1 ρ]
    refine le_of_eq <| multiCubeCohomologyDim_of_almost (f := fun s => if i ∈ s then 1 else C.act (x i 0)) (st l).1 (st l).2 a b' (fun s => ?_) (fun s c j o z _ => ?_) k
    swap
    · convert zero_mem _
      by_cases q : j ∈ insert i t
      · simp [y, Finset.piecewise_eq_of_mem _ _ _ q]
      · by_cases p : i ∈ s <;> simp [y, Finset.piecewise_eq_of_notMem _ _ _ q, p, show i ≠ j by grind, C.act_comm (x i 0)]
      all_goals infer_instance
    split_ifs with o
    · simp only [inside o, Finset.inter_insert_of_mem o, twice_insert (show i ∉ s ∩ t by simp [n])]
      exact ⟨fun z p => ⟨p, by simp only [cut, hull_sup]; rfl⟩, fun z p => le_hull _ (mem_sup_right ⟨z, p, rfl⟩)⟩
    simp only [outside o, up o n, Finset.inter_insert_of_notMem o, Finset.insert_inter_of_notMem n, (hull_le ((good le s).full _) le_rfl).antisymm (le_hull _)]
    have g := good le s; have r := reg s; have p := dom o
    obtain ⟨w, e⟩ : ∃ w, W t s = w + v i := ⟨_, (sub_add_cancel ..).symm⟩
    simp only [e, add_sub_cancel_right] at p ⊢
    refine ⟨fun z q => ⟨⟨h.top (d i 0) q, mem_sup_right ⟨_, h.top (d i 1) q, C.act_comm ..⟩⟩, r.1.inj p z q, fun q => g.bot (d i 0) q⟩, fun z q => ?_⟩
    simpa [cut] using! r.2.inj (w := w + v i) (by simpa [cut] using p) z q.1 (le_hull _ (by simpa using! q.2))

variable (C v b) in
def regulars : Filter (I → ℕ → C.R) :=
  𝓟 {x | ∀ i c, C.Deg (v i) (x i c)} ⊓ ⨅ N : {N // C.Good N}, 𝓟 {x | C.Regular N (v ·.1) (uncurry x) (bᶜ ×ˢ .range 2)}

omit [IsOrderedAddMonoid Λ] [C.Ample] in
theorem eventually_deg : ∀ᶠ x in C.regulars v b, ∀ i c, C.Deg (v i) (x i c) := mem_inf_of_left (mem_principal_self _)

omit [IsOrderedAddMonoid Λ] [C.Ample] in
theorem Good.eventually (h : C.Good N) : ∀ᶠ x in C.regulars v b, C.Regular N (v ·.1) (uncurry x) (bᶜ ×ˢ .range 2) :=
  mem_inf_of_right (mem_iInf_of_mem ⟨N, h⟩ (mem_principal_self _))

theorem exists_of_eventually {p : (I → ℕ → C.R) → Prop} (k : ∀ᶠ x in C.regulars v b, p x) {P : I → Set C.R} (f : ∀ i, C.Free (P i) (v i)) (h : C.Good N)
    (d : ∀ i ∈ b, ∀ c, x i c ∈ P i ∧ C.Reg N (v i) (x i c)) : ∃ y, p y ∧ (∀ i ∈ b, y i = x i) ∧ ∀ i c, y i c ∈ P i ∧ C.Reg N (v i) (y i c) := by
  rw [regulars, inf_comm, eventually_inf_principal, (hasBasis_iInf_principal_finite _).eventually_iff] at k
  obtain ⟨S, c, k⟩ := k
  obtain ⟨z, q, r⟩ := exists_regular (J := I × ℕ) (f ·.1) ((c.image (·.1)).insert N).countable (by grind) (bᶜ ×ˢ .range 2)
  let y (i c) := if i ∈ b then x i c else z (i, c % 2)
  have reg (i c) : y i c ∈ P i ∧ C.Reg N (v i) (y i c) := by
    simp only [y]; split
    exacts [d i ‹_› c, ⟨(q (i, _)).1, h.cuts_empty _ z ▸ r N (by simp) ∅ (by simp) (i, c % 2) (by simp [*]; omega) (by simp)⟩]
  refine ⟨y, k (Set.mem_iInter₂.2 fun N m u l j o n => ?_) fun i c => (reg i c).2.1, by simp +contextual [y], reg⟩
  have e : ∀ j ∈ bᶜ ×ˢ .range 2, uncurry y j = z j := by simp +contextual [-Order.lt_two_iff, y, Nat.mod_eq_of_lt]
  simpa +contextual only [cuts, e j o, fun j m => e j (l m)] using r N (.inr ⟨N, m, rfl⟩) u l j o n

variable (free : ∀ i, C.Free (⊤ : Submonoid C.R) (v i))
include free

omit [C.Ample] [LinearOrder I] [Fintype I] in
theorem free_sum (s) : C.Free (⊤ : Submonoid C.R) (∑ i ∈ s, v i) := Finset.sum_induction _ _ (fun _ _ => .add) (.zero _) fun i _ => free i

omit [Fintype I] in
theorem Regular.sum_size_le {e} (r : C.Regular N (v ·.1) (uncurry x) (e ×ˢ .range 2)) (h : C.Good N) {t u} (l : t ∪ u ⊆ e) (d : Disjoint t u)
    (m : w ∈ N.dom) : ∑ s ∈ t.powerset, (C.twice N v x (s ∪ u)).size (w + 2 • ∑ i ∈ s ∪ u, v i) ≤ (C.twice N v x u).size (w + 2 • ∑ i ∈ t ∪ u, v i) := by
  induction t using Finset.induction generalizing w with
  | empty => simp
  | insert i t n ih =>
    rw [Finset.disjoint_insert_left] at d
    have e (s) (l : s ⊆ t) : w + 2 • ∑ j ∈ insert i s ∪ u, v j = w + 2 • v i + 2 • ∑ j ∈ s ∪ u, v j := by
      rw [Finset.insert_union, Finset.sum_insert (by grind)]; abel
    grw [Finset.sum_powerset_insert n, ← Finset.sum_add_distrib, e t le_rfl, ← ih (by grind) d.2 (h.add_mem m (nsmul_nonneg (free i).nonneg 2))]
    refine Finset.sum_le_sum fun s k => ?_
    rw [Finset.mem_powerset] at k
    obtain ⟨a, b⟩ := r.pair (s := s ∪ u) (i := i) (by grind) (by grind) (by grind)
    have g : C.Good (C.twice N v x (s ∪ u)) := r.good h (Finset.product_subset_product_left (by grind))
    have p : w + 2 • ∑ j ∈ s ∪ u, v j ∈ (C.twice N v x (s ∪ u)).dom := by simpa [-Finset.union_product, twice, cuts, Finset.sum_product, Finset.smul_sum]
    rw [e s k, Finset.insert_union, twice_insert (by grind), add_right_comm w, two_nsmul (v i), ← add_assoc]
    generalize w + 2 • ∑ j ∈ s ∪ u, v j = w at p
    have z : 0 ≤ (C.cut (C.twice N v x (s ∪ u)) (v i) (x i 0)).size (w + v i) := ENNReal.toReal_nonneg
    linarith [a.size_cut g.1 p, a.size_cut g.1 (g.add_mem p (free i).nonneg), b.size_cut (a.good g).1 (w := w + v i) (by simpa [cut] using p)]

variable (one : #b ≤ 1) (two : ∀ i ∉ b, ρ i = 2) (pos : 1 ≤ ρ)
include one two pos

theorem Good.coh_le (h : C.Good N) (m : w ∈ N.dom) : ∀ᶠ x in C.regulars v b, C.Onto N ρ v x b w → ∀ p : Finset ℤ,
    ∑ k ∈ p, C.coh N ρ v x (w + ∑ i ∈ bᶜ, v i) k ≤
      .ofReal ((∏ i ∈ b, ρ i : ℕ) * ∑ s ∈ bᶜ.powerset with (#s : ℤ) ∈ p, (C.twice N v x s).size (w + 2 • ∑ i ∈ s, v i)) := by
  filter_upwards [eventually_deg, h.eventually] with x d r o p
  obtain ⟨⟨a, c⟩, le⟩ := r.coh_le_split (ρ := ρ) (w := w + ∑ i ∈ bᶜ, v i) h d (by simpa) (by simpa) le_rfl
  have e (s : Finset I) : w + ∑ i ∈ bᶜ, v i + ∑ i ∈ s, v i - ∑ i ∈ bᶜ \ s, v i = w + (∑ i ∈ s ∩ bᶜ, v i + ∑ i ∈ s, v i) := by
    rw [← Finset.sum_inter_add_sum_sdiff bᶜ s, Finset.inter_comm]; abel
  simp only [e] at a c le
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun _ _ => by exact ENNReal.toReal_nonneg, Finset.mul_sum,
    ← Finset.sum_fiberwise_eq_sum_filter]
  refine Finset.sum_le_sum fun k _ => (le k).trans (le_trans (b := ∑ s ∈ bᶜ.powerset with #s = k, (∏ i ∈ sᶜ, bᶜ.piecewise 1 ρ i : ℕ) *
    quot (N.A (w + (∑ i ∈ s ∩ bᶜ, v i + ∑ i ∈ s, v i))) ((C.twice N v x (s ∩ bᶜ)).B (w + (∑ i ∈ s ∩ bᶜ, v i + ∑ i ∈ s, v i)))) ?_ <|
      Finset.sum_le_sum fun s l => ?_)
  swap
  · have l := Finset.mem_powerset.1 (Finset.mem_filter.1 l).1
    rw [Finset.inter_eq_left.2 l, two_nsmul, twice, (r.good h (Finset.product_subset_product_left l)).ofReal_size]
    refine mul_le_mul_left (Nat.cast_le.2 ?_) _
    simpa [Finset.prod_piecewise] using Finset.prod_le_prod_of_subset_of_one_le (Finset.inter_subset_right (s₁ := sᶜ) (s₂ := b)) fun i _ _ => pos i
  obtain rfl | ne := b.eq_empty_or_nonempty
  · exact (multiCubeCohomologyDim_le ..).trans (by rw [Finset.compl_empty, Finset.powerset_univ])
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 (one.antisymm ne.card_pos)
  refine (multiCubeCohomologyDim_le_of_onto a c i (fun s m => ?_) k).trans (Finset.sum_le_sum_of_subset (by intro; simp +contextual))
  have e : w + (∑ i ∈ s ∩ {i}ᶜ, v i + ∑ i ∈ s, v i) = w + (∑ i ∈ s.erase i ∩ {i}ᶜ, v i + ∑ i ∈ s.erase i, v i) + v i := by
    rw [← Finset.sum_erase_add s v m, show s.erase i ∩ {i}ᶜ = s ∩ {i}ᶜ by ext; simp +contextual]; abel
  rw [e]
  refine almost_iff_le.2 (o i (by simp) _ (le_add_of_nonneg_right (add_nonneg (free_sum free _).nonneg (free_sum free _).nonneg)) (full_fullHull _)
    (fun _ m => le_hull _ (mem_sup_left (le_hull _ (mem_sup_left m)))) (Set.forall_mem_image.2 fun c l z m => le_hull _ (mem_sup_right ?_)))
  exact mem_iSup_of_mem c (mem_iSup_of_mem (by simpa) ⟨z, by rwa [add_sub_cancel_right] at m, by simp⟩)

theorem Good.higher_le (h : C.Good N) (m : w ∈ N.dom) (n : I → ℕ) : ∀ᶠ x in C.regulars v b, C.Onto N ρ v x b w → ∀ p : Finset ℤ, 0 ∉ p →
    ∑ k ∈ p, C.coh N ρ v x (w + ∑ i ∈ bᶜ, v i) k ≤
      .ofReal ((∏ i ∈ b, ρ i : ℕ) * ∑ j ∈ bᶜ, N.size (w + 2 • ∑ i ∈ bᶜ, v i + n j • v j + n j • v j) / (n j + 1) ^ 2) := by
  filter_upwards [h.coh_le free one two pos m, h.eventually] with x l r o p z
  refine (l o p).trans ?_
  gcongr .ofReal (_ * ?_)
  let f (s) := (C.twice N v x s).size (w + 2 • ∑ i ∈ s, v i)
  calc _ ≤ ∑ s ∈ (bᶜ.sigma fun j => (bᶜ.erase j).powerset).image (fun a => a.2 ∪ {a.1}), f s :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun s k => ?_) fun _ _ _ => ENNReal.toReal_nonneg
    _ ≤ _ := (Finset.sum_image_le_of_nonneg fun _ _ => ENNReal.toReal_nonneg).trans ((Finset.sum_sigma ..).trans_le (Finset.sum_le_sum fun j k => ?_))
  · rw [Finset.mem_filter, Finset.mem_powerset] at k
    obtain ⟨j, i⟩ : s.Nonempty := Finset.nonempty_iff_ne_empty.2 (by rintro rfl; exact z k.2)
    exact Finset.mem_image.2 ⟨⟨j, s.erase j⟩, Finset.mem_sigma.2 ⟨k.1 i, Finset.mem_powerset.2 (Finset.erase_subset_erase j k.1)⟩, by simp [i]⟩
  have e : bᶜ.erase j ∪ {j} = bᶜ := by rw [Finset.union_singleton, Finset.insert_erase k]
  refine (r.sum_size_le free h e.le (by simp) m).trans ?_
  obtain ⟨a, c⟩ := r.pair (Finset.empty_subset _) k (by simp)
  have t := twice_insert (C := C) (N := N) (v := v) (x := x) (Finset.notMem_empty j)
  rw [show C.twice N v x ∅ = N from h.cuts_empty ..] at a c t
  have d : w + 2 • ∑ i ∈ bᶜ, v i - v j - v j ∈ N.dom := by
    convert h.add_mem m (nsmul_nonneg (free_sum free (bᶜ.erase j)).nonneg 2) using 1; rw [← Finset.sum_erase_add _ v k]; abel
  rw [e, show C.twice N v x {j} = _ from t, le_div_iff₀' (by positivity), sq, mul_assoc]
  grw [c.mul_size_le (free j) (a.good h) d, a.mul_size_le (free j) h (h.upper ?_ d)]
  grw [sub_le_self _ (free j).nonneg, ← nsmul_nonneg (free j).nonneg (n j), add_zero]

theorem Good.total_le (h : C.Good N) (m : w ∈ N.dom) : ∀ᶠ x in C.regulars v b, C.Onto N ρ v x b w → ∀ p : Finset ℤ,
    ∑ k ∈ p, C.coh N ρ v x (w + ∑ i ∈ bᶜ, v i) k ≤ .ofReal ((∏ i ∈ b, ρ i : ℕ) * N.size (w + 2 • ∑ i ∈ bᶜ, v i)) := by
  filter_upwards [h.coh_le free one two pos m, h.eventually] with x l r o p
  refine (l o p).trans ?_
  gcongr
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) fun _ _ _ => ENNReal.toReal_nonneg).trans
    (by simpa [show C.twice N v x ∅ = N from h.cuts_empty ..] using! r.sum_size_le free h (t := bᶜ) (u := ∅) (by simp) (by simp) m)

theorem Good.total_le_of_grows (h : C.Good N) (g : N.Grows (∑ i ∈ bᶜ, v i) D) (m : w ∈ N.dom) : ∀ᶠ x in C.regulars v b, C.Onto N ρ v x b w →
    ∀ p : Finset ℤ, ∑ k ∈ p, C.coh N ρ v x w k ≤ D * .ofReal ((∏ i ∈ b, ρ i : ℕ) * N.size (w + (D + 1) • ∑ i ∈ bᶜ, v i)) := by
  have f := free_sum free bᶜ
  induction D generalizing N w with
  | zero => exact .of_forall fun x _ p => (Finset.sum_eq_zero fun k _ =>
      multiCubeCohomologyDim_eq_zero fun s _ => .of_le (f.le_of_grows h g (h.add_mem m (free_sum free s).nonneg))).trans_le bot_le
  | succ D ih =>
    obtain ⟨a, r⟩ := f.reg h
    filter_upwards [ih (w := w + ∑ i ∈ bᶜ, v i) (r.good h) (r.grows f h g) (by simpa [cut]), h.total_le free one two pos m, eventually_deg] with x ih t d o p
    have ih := ih (o.mono rfl le_cut (le_add_of_nonneg_right f.nonneg)) (p.image (· - 1))
    rw [Finset.sum_image (by simp [Set.InjOn]), add_assoc, ← succ_nsmul'] at ih
    grw [h.size_anti (N' := C.cut N _ a) rfl le_cut] at ih
    grw [Finset.sum_le_sum fun k _ => (r.coh_le h m ρ d k).1, Finset.sum_add_distrib, ih, t o, f.size_le h (h.add_mem m (nsmul_nonneg f.nonneg 2)) D,
      add_assoc w, ← add_nsmul, add_comm 2 D, Nat.cast_succ, add_one_mul, add_comm]

end SteinbergForms.Scalar.Cox
