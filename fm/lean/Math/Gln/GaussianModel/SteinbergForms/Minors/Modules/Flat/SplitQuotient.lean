import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.Algebra.DimensionInduction

noncomputable section
namespace SteinbergForms.Minors.Modules.Flat
open GaussianFoundations Lin.Sub Maass Filter Finset SteinbergRankThree.Picard.Modules SteinbergRankThree.Picard.Modules.Flat

variable {Ω : Lin} {h l J p : ℕ} {o : ℕ → Ops Ω h l J} {b c : Fin J} {k k₀ : Fin J → ℕ} {M W : Elements Ω J} {w : Finset (Fin h) → UltrafilterGermRing Ω}
  {𝒢 : AddSubgroup (UltrafilterGermRing Ω)} {q : UltrafilterGermRing Ω}

variable (o c k₀ M W 𝒢 q) in
structure Lifts : Prop where
  own (a i) : Commute q (own o a i) ∧ ∀ y ∈ 𝒢, own o a i * y ∈ 𝒢
  leaf {b : Fin J} (s) : b ≠ c → Commute q (comb o b s 0) ∧ ∀ y ∈ 𝒢, comb o b s 0 * y ∈ 𝒢
  spans {e : Deg J} {y} : e.Fit h c k₀ → y ∈ M.T e → ∃ z ∈ M.T e, z ∈ 𝒢 ∧ y - z ∈ M.B e
  kills {e : Deg J} {y} (s) : e.Fit h c k₀ → y ∈ M.T e → y ∈ 𝒢 → y ∈ W.B e → q * (comb o c s 0 * y) ∈ M.B (e.up c)
  lifts {e : Deg J} {y} : e.Fit h c k₀ → y ∈ M.T (e.up c) → q * y ∈ M.T (e.up c) ∧ y - q * y ∈ W.B (e.up c)

theorem comb_comm (n : b ≠ c) (s s' d d') : Commute (comb o b s d) (comb o c s' d') :=
  commute_comb o (fun j => (commute_comb o (fun i => (Commute.map (f := el) <| funext fun k => DFunLike.ext _ _ ((o k).leaf_comm d' j d i · n.symm))) s).symm) s'

theorem kos_of_commute (e : ∀ a i, Commute q (own o a i)) (f I) : kos (own o) (fun I => q * f I) I = q * kos (own o) f I :=
  kos_mul (T := ⊤) (x := fun _ => q) (fun a i y _ => (e a i).symm.left_comm y) (fun _ => trivial) I

variable [Tensor Ω] {X : ℕ → Pieces Ω J} {μ : ℕ → ℝ}

theorem Lifts.cut (r : Lifts o c k₀ (graded μ X) W 𝒢 q) (reg : (graded μ X).Regular o k₀) (top : W.T = (graded μ X).T)
    (le : (graded μ X).B ≤ W.B) (b s) :
    Lifts o c (k₀ + Pi.single b 1) ((graded μ X).cut b (comb o b s)) (W.cut b (comb o b s)) 𝒢 q where
  own := r.own
  leaf := r.leaf
  spans f m := have ⟨z, t, g, e⟩ := r.spans f.base m; ⟨z, t, g, AddSubgroup.mem_sup_right e⟩
  lifts f m := (r.lifts f.base m).imp_right AddSubgroup.mem_sup_right
  kills {e y} s' f t g z := by
    have ne : b ≠ c := by grind [f.eq_one, f.idle]
    obtain ⟨w, m, z⟩ := f.mem_cut.1 z
    obtain ⟨v, m, i, near⟩ := r.spans f.down (top ▸ m)
    have top := reg.comb_top s b f.auxiliary_le f.down.le m; have bot := reg.comb_bot s b f.auxiliary_le f.down.le near
    simp only [tsub_add_cancel_of_le (le_of_add_le_right f.le), Pi.sub_apply, f.eq_one, Pi.single_eq_same, Nat.sub_self] at top bot
    refine f.mem_cut_up.2 ⟨q * (comb o c s' 0 * v), (r.lifts f.down (f.down.idle ▸ reg.comb_top s' c f.auxiliary_le f.down.le m)).1, ?_⟩
    rw [← (r.leaf s ne).1.left_comm, (comb_comm ne ..).left_comm, ← mul_sub, ← mul_sub]
    exact r.kills s' f.base (sub_mem t top) (sub_mem g ((r.leaf s ne).2 _ i)) (by simpa [mul_sub] using add_mem z (le _ bot))

theorem Lifts.exchange {s} (r : Lifts o c k₀ (graded μ X) W 𝒢 q) (reg : (graded μ X).Regular o k₀) (le : (graded μ X).B ≤ W.B)
    (inj : (graded μ X).Injective h k₀ b (comb o b s)) (lo : k₀ ≤ k) (hi : k ≤ 1) (kb : k b = 0) (kc : k c = 0) (ne : b ≠ c) (s')
    (t : ∀ I, w I ∈ (graded μ X).T (#I, k)) (z : ∀ I, comb o b s 0 * kos (Flat.own o) w I ∈ W.B (#I, k + Pi.single b 1)) :
    ∃ y, (∀ I, y I ∈ (graded μ X).T (#I, k + Pi.single c 1)) ∧ ∀ I, comb o c s' 0 * w I - kos (Flat.own o) y I ∈ W.B (#I, k + Pi.single c 1) := by
  have n (I : Finset (Fin h)) := card_finset_fin_le I
  have f (I : Finset (Fin h)) : Deg.Fit h c k₀ (#I, k) := ⟨⟨n I, hi, kc⟩, lo⟩
  have f' (I : Finset (Fin h)) : Deg.Fit h c k₀ (#I, k + Pi.single b 1) :=
    ⟨⟨n I, fun i => by have := hi i; by_cases e : i = b <;> simpa [e, kb] using this, by simp [kc, ne]⟩, le_add_right lo⟩
  choose v m g near using fun I => r.spans (f I) (t I)
  have lift (I) := r.lifts (f I) (kc ▸ reg.comb_top s' c (n I) lo (m I) :)
  have own := reg.own (k := k + Pi.single c 1) (le_add_right lo)
  obtain ⟨y, top, e⟩ := own.2 _ (lift · |>.1) fun I => inj _ (n I) _ (le_add_right lo) _ (kos_mem own.1.top (lift · |>.1) I) <| by
    have bot := le _ (reg.comb_bot s b (n I) lo (kos_mem (f := w - v) (reg.own lo).1.bot near I))
    rw [kos_of_commute (r.own · · |>.1), kos_of_commute fun a i => (commute_own_comb o a i c s' 0).symm, Pi.add_apply, kb, Pi.single_eq_of_ne ne, add_zero,
      ← (r.leaf s ne).1.left_comm, (comb_comm ne ..).left_comm, add_right_comm]
    exact r.kills s' (f' I) (kb ▸ reg.comb_top s b (n I) lo (kos_mem (reg.own lo).1.top m I) :)
      ((r.leaf s ne).2 _ (kos_mem (T := fun _ => 𝒢) (fun i _ => (r.own _ i).2 _) g I)) (by simpa [kb, mul_sub] using sub_mem (z I) bot)
  exact ⟨y, top, fun I => by
    simpa [kc, mul_sub] using add_mem (add_mem (le _ (reg.comb_bot s' c (n I) lo (near I))) (lift I).2) (le _ (e I))⟩

variable [Complete Ω] [IsRich Ω] [IsAddTorsionFree Ω.M]

theorem resolves (S : Finset (Fin J)) (hi : k ≤ 1) (kc : k c = 0) (lo : k₀ ≤ k) (more : ∀ i ∈ S, k₀ i = 0 ∧ k i = 1) (x : Coherent o X μ k₀)
    (g : Grows h #S μ k₀ X) (top : W.T = (graded μ X).T) (le : (graded μ X).B ≤ W.B) (r : ∀ c, ∃ 𝒢 q, Lifts o c k₀ (graded μ X) W 𝒢 q)
    (n : ∀ k ≥ k₀, k ≤ 1 → IsNet (own o) (W.T ⟨·, k⟩) (W.B ⟨·, k⟩)) : Resolves (own o) (W.T ⟨·, k⟩) (W.B ⟨·, k⟩) := by
  have up {k₀ k : Fin J → ℕ} {i} (lo : k₀ ≤ k) (p : k₀ i = 0) (q : k i = 1) : k₀ + Pi.single i 1 ≤ k := fun j => by
    by_cases e : j = i <;> simp [e, p, q, lo j]
  choose 𝒢 q r using r
  induction S using cons_induction generalizing k₀ X W with
  | empty => exact fun f t _ => ⟨0, by simp, fun I => by simpa using le _ (x.le_of_grows g c (card_finset_fin_le I) lo (top ▸ t I))⟩
  | cons i S new ih =>
    rw [card_cons] at g
    obtain ⟨⟨i0, i1⟩, rest⟩ := (forall_mem_cons ..).1 more
    obtain ⟨s, u, g⟩ := ((x.slow_injective i).and (x.slow_grows g i)).exists
    obtain ⟨s', inj⟩ := (x.slow_injective c).exists
    intro f t z
    obtain ⟨y, ty, e⟩ := ih (W := W.cut i (comb o i s)) (up lo i0 i1) (fun j m => by simp [rest j m, ne_of_mem_of_not_mem m new]) (x.cut u) g top
      (by rw [graded_cut]; exact fun e => sup_le_sup (by rw [top]) (le e)) (fun _ p q => by
        obtain ⟨k, lo, rfl⟩ := exists_below p
        simpa [Deg.down] using (n k lo (le_of_add_le_left q)).cut (x := fun _ => _) (n _ (le_add_right lo) q) fun a j y _ => (commute_own_comb o a j i s (k i)).left_comm y)
      (fun c => by simpa only [graded_cut] using (r c).cut x.regular top le i s) f t fun I => AddSubgroup.mem_sup_right (z I)
    have ic : i ≠ c := by grind only
    obtain ⟨k, lo', rfl⟩ := exists_below (up lo i0 i1)
    have ki : k i = 0 := by simpa using i1
    have hi' := le_of_add_le_left hi
    replace kc : k c = 0 := (Nat.add_eq_zero_iff.1 kc).1
    simp only [Elements.cut_B, mem_cut, Deg.down, add_tsub_cancel_right, i1] at e
    choose w tw e using e
    rw [top] at tw
    obtain ⟨y', ty', e'⟩ := (r c).exchange x.regular le u lo' hi' ki kc ic s' tw ((n _ lo hi).comb_kos ty z e)
    obtain ⟨y', ty', e'⟩ := (r i).exchange x.regular le inj lo' hi' kc ki ic.symm s tw <|
      (n _ (le_add_right lo') (up hi' kc rfl)).comb_kos (f := 0) (y := -y') (by simpa [top]) (by simp) fun I => by simpa using neg_mem (e' I)
    exact ⟨y + y', fun I => add_mem (ty I) (top ▸ ty' I), fun I => by simpa [← sub_sub] using add_mem (e I) (e' I)⟩

variable (o X μ p) in
structure Standard : Prop where
  pos (n) : 0 < μ n
  acts (D) : ∀ᶠ n in hyperfilter ℕ, (o n).Acts (X n) D
  size {a} : a ≤ h → ∃ C : ℝ, ∀ k, ∀ᶠ n in hyperfilter ℕ, (X n).rank (a, k) ≤ C * (1 + ∑ c, (k c : ℝ)) ^ p * μ n
  own (k : Fin J → ℕ) : ∀ᶠ n in hyperfilter ℕ, Exact (o n).own (fun a => (X n).top (a, k)) (fun a => (X n).bot (a, k)) 0
  leaf {a} (k : Fin J → ℕ) (c) : a ≤ h → ∀ᶠ n in hyperfilter ℕ,
    Exact (fun d => (o n).leaf c (k c + d)) (fun d => (X n).top (a, k + Pi.single c d)) (fun d => (X n).bot (a, k + Pi.single c d)) 0

omit [IsAddTorsionFree Ω.M] in
theorem Standard.regular (x : Standard p o X μ) : (graded μ X).Regular o 0 := by
  have exact {h} {t : ℕ → ℕ → Fin h → Ω.Map Unit Unit} {N Z : ℕ → _} (e : ∀ᶠ n in hyperfilter ℕ, Exact (t n) (N n) (Z n) 0) :=
    (almost_exact_iff (t := t) (N := N) (Z := Z) (.of_forall x.pos)).1 fun ε p => e.mono fun n ⟨R, l, e⟩ => ⟨R, l.trans (mul_pos p (x.pos n)).le, e⟩
  refine ⟨fun {k} _ => ⟨isNet_own_graded (x.acts (univ.sup k)) fun c => le_sup (mem_univ c), exact (x.own k)⟩, fun {a k} c b _ => ?_⟩
  have m (d j) : ∀ᶠ n in hyperfilter ℕ, (X n).Maps ((o n).leaf c (k c + d) j) (a, k + Pi.single c d) (a, k + Pi.single c (d + 1)) := by
    obtain ⟨D, l⟩ := Finite.exists_le (k + Pi.single c d)
    filter_upwards [x.acts (D + 1)] with n x
    simpa [Pi.single_add, add_assoc] using x.leaf j b (fun c => (l c).trans D.le_succ) (Nat.lt_succ_of_le (l c))
  refine ⟨⟨fun j _ => el_mul_mem_tops ((m _ j).mono fun _ => (·.1)), fun j _ => el_mul_mem_bots ((m _ j).mono fun _ => (·.2)), fun i j => ?_⟩, exact (x.leaf k c b)⟩
  simp only [Flat.leaf, ← mul_assoc, ← map_mul]
  exact el_mul_eq_of_mem_tops ((x.acts 0).mono fun _ x _ m => by simpa [add_assoc] using x.leaf_comm c i j m)

structure Splits (o : Ops Ω h l J) (X : Pieces Ω J) (Z : Deg J → Ω.Sub Unit) (c : Fin J) (ε : ℝ) (C : Ω.Sub Unit) (q : Ω.Map Unit Unit) : Prop where
  own (a i) : Commute q (o.own a i) ∧ (o.own a i).image C ≤ C
  leaf {b : Fin J} (j) : b ≠ c → Commute q (o.leaf b 0 j) ∧ (o.leaf b 0 j).image C ≤ C
  spans {e : Deg J} : e.IsNarrowCorner h c → exc (X.top e) (X.top e ⊓ C ⊔ X.bot e) ≤ ε
  kills {e : Deg J} (j) : e.IsNarrowCorner h c → exc ((q * o.leaf c 0 j).image (X.top e ⊓ C ⊓ Z e)) (X.bot (e.up c)) ≤ ε
  lifts {e : Deg J} : e.IsNarrowCorner h c → q.image (X.top (e.up c)) ≤ X.top (e.up c) ∧ exc ((1 - q).image (X.top (e.up c))) (Z (e.up c)) ≤ ε

omit [IsAddTorsionFree Ω.M] in
theorem mul_mem_of_tiny {t : ℕ → Ω.Map Unit Unit} {A B Z : ℕ → Ω.Sub Unit} {y} (k : Tiny μ fun n => exc ((t n).image (A n ⊓ B n)) (Z n))
    (a : y ∈ exactlyInSubgroup A) (b : y ∈ nearlyInSubgroup μ B) : el t * y ∈ nearlyInSubgroup μ Z :=
  el_mul_mem_bots (X := fun n => A n ⊓ B n ⊓ (t n).preimage (Z n)) (.of_forall fun _ => Lin.Map.image_le_iff.2 inf_le_right) <|
    mem_bots_of_el_mul_mem (t := 1) (Y := B) (k.of_le fun n => by simpa using excess_inf_preimage_le (t n) (le_refl (A n ⊓ B n)) (Z n)) a (by simpa)

theorem Standard.exact {o : ℕ → Ops Ω h l (p + 2)} {X} {Z : ℕ → Deg (p + 2) → Ω.Sub Unit} (x : Standard p o X μ) (le : ∀ n, (X n).bot ≤ Z n)
    (acts : ∀ n, ∀ a < h, ∀ k i, ((o n).own a i).image (Z n (a, k)) ≤ Z n (a + 1, k)) {ε} (tiny : Tiny μ ε)
    (splits : ∀ n c, ∃ C q, Splits (o n) (X n) (Z n) c (ε n) C q) : letI k : Fin (p + 2) → ℕ := Function.update 1 0 0
    Almost μ fun n => Exact (o n).own (fun a => (X n).top (a, k)) fun a => Z n (a, k) := by
  have coherent : Coherent o X μ 0 := ⟨.of_forall x.pos, x.regular, fun k b => let ⟨_, l⟩ := x.size b; ⟨_, l k⟩⟩
  refine (almost_exact_iff coherent.pos).2 <| resolves (W := graded μ fun n => ⟨(X n).top, Z n⟩) (c := 0) {0}ᶜ (by simp) (by simp) zero_le
    (by simp +contextual) coherent (fun a b => ?_) rfl (fun e => bots_le_bots_of_le (le · e)) (fun c => ?_) fun k lo _ =>
      { (x.regular.own lo).1 with bot := fun i l => el_mul_mem_bots (.of_forall fun n => acts n _ l k i) }
  · obtain ⟨C, l⟩ := x.size b
    refine ⟨|C|, abs_nonneg C, fun k _ => ?_⟩
    grw [le_of_tendsto (coherent.tendsto k b) ((l k).mono fun n => (div_le_iff₀ (x.pos n)).2), ← le_abs_self]
    simp [card_compl, pow_succ]; linarith
  choose C q s using (splits · c)
  refine ⟨exactlyInSubgroup C, el q, fun a i => ⟨.map (f := el) (funext fun n => ((s n).own a i).1), fun _ => el_mul_mem_tops (.of_forall fun n => ((s n).own a i).2)⟩,
    fun t ne => ⟨commute_comb o (fun j => .map (f := el) (funext fun n => ((s n).leaf j ne).1)) t, fun y m => ?_⟩,
    fun {e y} f m => ?_, fun {e y} t f m g z => ?_, fun f m => ⟨el_mul_mem_tops (.of_forall fun n => ((s n).lifts f.1).1) m, ?_⟩⟩
  · simp only [comb_eq, sum_mul, mul_assoc]
    exact sum_mem fun j _ => el_mul_mem_tops (.of_forall fun _ => image_intCast ..) (el_mul_mem_tops (.of_forall fun n => ((s n).leaf j ne).2) m)
  · have := (tiny_iff_le (Z := fun n => Lin.Map.image ((1 : ℕ → _) n) ((X n).top e ⊓ C n) ⊔ (X n).bot e)).1
      (tiny.of_le fun n => by simpa using (s n).spans f.1) m
    rw [bots_image_sup_eq, mem_cut] at this
    exact this.imp fun z h => ⟨tops_le_tops_of_le₂ (fun _ => inf_le_left) h.1, tops_le_tops_of_le₂ (fun _ => inf_le_right) h.1, by simpa using! h.2⟩
  · have both : y ∈ exactlyInSubgroup fun n => (X n).top e ⊓ C n := by
      obtain ⟨y, rfl⟩ := ultraproduct_el_surjective y
      exact mem_exactlyInSubgroup.2 (((mem_exactlyInSubgroup.1 m).and (mem_exactlyInSubgroup.1 g)).mono fun _ h v => ⟨h.1 v, h.2 v⟩)
    simp only [comb_eq, sum_mul, mul_sum, mul_assoc, ← (scalar_comm _ (el q)).left_comm]
    exact sum_mem fun j _ => el_mul_mem_bots (.of_forall fun _ => image_intCast ..) <| mul_assoc (el q) _ y ▸
      mul_mem_of_tiny (tiny.of_le fun n => (s n).kills j f.1) both z
  rw [← one_sub_mul]
  exact mul_mem_of_tiny (t := 1 - q) (tiny.of_le fun n => by simpa using ((s n).lifts f.1).2) m (tops_le_bots_self m)

end SteinbergForms.Minors.Modules.Flat
