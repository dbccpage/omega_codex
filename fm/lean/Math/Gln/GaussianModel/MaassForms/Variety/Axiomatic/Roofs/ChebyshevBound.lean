import Gln.GaussianModel.MaassForms.Variety.Axiomatic.Roofs.IndependentSums
import Gln.GaussianModel.MaassForms.Variety.Roof.LargeNumbers

namespace Maass.Varieties.Printed.Roofs
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Finset Filter Maass.Roofs
noncomputable section

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k F : SubField Ω} {U V W X X' : Sys Ω} {j j' : ℕ} {η : ℕ → ℝ} {δ δ' w w' : ℝ}

structure IteratedProductSystems (k F : SubField Ω) (V X W : Sys Ω) (j : ℕ) (η : ℕ → ℝ) where
  S : ℕ → Set Site
  J : Fin j → Ω.Sub Unit
  (N A M B U G : ℕ → Ω.Sub Unit)
  countable (i) : (S i).Countable
  mono (i) : S i ⊆ S (i + 1)
  knife : Knife k V J
  lies (i) : k (N i) ∧ F (A i)
  whole (i) : sys (N i) (A i) = X * W ^ i
  copy (i) : sys (M i) (B i) = W
  next (i) : N (i + 1) = N i ⊓ M i ∧ A (i + 1) = A i ⊔ B i ∧ (G i ⊔ U i) ⊓ M i ≤ G (i + 1)
  near (i) : On (S i) (N i) ∧ On (S i) (A i) ∧ On (S i) (U i) ∧ On (S i) (G i) ∧ ∀ l, On (S i) (J l)
  far (i) : On (S i)ᶜ (M i) ∧ On (S i)ᶜ (B i) ∧ On (S (i + 1)) (M i) ∧ On (S (i + 1)) (B i)
  cut (i) : Maass.IsCut k J (η i * exc (N i) (A i)) (U i) (N i) (A i)
  indep (i) : exc (U i) (A i ⊔ G i) = exc (U i) (A i)

def IteratedProductSystems.part (s : IteratedProductSystems k F V X W j η) (i : ℕ) : Sys Ω := sys (s.U i) (s.A i)

def IteratedProductSystems.share (s : IteratedProductSystems k F V X W j η) (i : ℕ) : ℝ := (s.part i).rank / (X * W ^ i).rank

omit [Complete Ω] in
theorem exists_row (W : Sys Ω) {S : Set Site} (c : S.Countable) : ∃ (T : ℕ → Set Site) (M B : ℕ → Ω.Sub Unit), ∀ i, (T i).Countable ∧ T (i + 1) ⊆ T i ∧
    Disjoint S (T i) ∧ sys (M i) (B i) = W ∧ On (T i) (M i) ∧ On (T i) (B i) ∧ On (T (i + 1))ᶜ (M i) ∧ On (T (i + 1))ᶜ (B i) := by
  obtain ⟨M, B, R, r, -, m, b, rfl⟩ := W.exists_off c
  obtain ⟨g, p, d⟩ := exists_copies ℕ Set.countable_empty r c (by simp)
  refine ⟨fun i => ⋃ l ≥ i, g l '' R, fun i => perm (g i) M, fun i => perm (g i) B, fun i => ?_⟩
  have l : g i '' R ⊆ ⋃ l ≥ i, g l '' R := Set.subset_iUnion₂ (s := fun l _ => g l '' R) i le_rfl
  have o : Disjoint (⋃ l ≥ i + 1, g l '' R) (g i '' R) := Set.disjoint_iUnion₂_left.2 fun l h => p.pairwise (by omega)
  exact ⟨Set.countable_iUnion fun _ => Set.countable_iUnion fun _ => r.image _, Set.iUnion₂_mono' fun l h => ⟨l, by omega, le_rfl⟩,
    Set.disjoint_iUnion₂_right.2 fun l _ => d l, sys_perm .., On.mono (On.image m _) l, On.mono (On.image b _) l,
    On.compl (On.image m _) o, On.compl (On.image b _) o⟩

theorem exists_chain_sum_share_eq_rank_div {C : ℕ → Sys Ω} (r : k.Rich) (sw : k.Swaps F) (le : k ≤ F) (v : k V.source) (x : X.Over k F) (o : W.Over k F)
    (cut : ∀ i, Sys.IsCut k V j (η i) (C i) (X * W ^ i)) : ∃ s : IteratedProductSystems k F V X W j fun i => ∑ l ∈ range (i + 1), η l, s.part 0 = C 0 ∧
      ∀ i, ∃ Y, Sys.IsCut k V j (∑ l ∈ range (i + 1), η l) Y (X * W ^ i) ∧ (C i).rank ≤ Y.rank ∧
        ∑ l ∈ range (i + 1), s.share l = Y.rank / (X * W ^ i).rank := by
  obtain ⟨N₀, A₀, rfl⟩ := X.exists_rep
  obtain ⟨J, b, free⟩ := exists_knife (Fin j) r v ![N₀, A₀]
  obtain ⟨S, c, on, oa, oj⟩ := Site.exists_large ((eventually_on N₀).and ((eventually_on A₀).and (eventually_all.2 fun l => eventually_on (J l))))
  obtain ⟨T, M, B, h⟩ := exists_row W c
  choose ct anti d copy om ob om' ob' using h
  obtain ⟨N, n0, ns⟩ : ∃ N : ℕ → _, N 0 = N₀ ∧ ∀ i, N (i + 1) = N i ⊓ M i := ⟨Nat.rec N₀ fun i N => N ⊓ M i, rfl, fun _ => rfl⟩
  obtain ⟨A, a0, as⟩ : ∃ A : ℕ → _, A 0 = A₀ ∧ ∀ i, A (i + 1) = A i ⊔ B i := ⟨Nat.rec A₀ fun i A => A ⊔ B i, rfl, fun _ => rfl⟩
  have blade (i l) : On (T i)ᶜ (J l) := On.compl (oj l) (d i).symm
  have this (i) : sys (N i) (A i) = sys N₀ A₀ * W ^ i ∧ On (T i)ᶜ (N i) ∧ On (T i)ᶜ (A i) ∧ ∀ l, Indep (N i) (J l) ∧ Indep (A i) (J l) := by
    induction i with
    | zero => rw [n0, a0]; exact ⟨by simp, On.compl on (d 0).symm, On.compl oa (d 0).symm, fun l => ⟨free 0 l, free 1 l⟩⟩
    | succ i h =>
      obtain ⟨e, n, a, f⟩ := h
      have l := Set.compl_subset_compl.2 (anti i)
      rw [ns, as]
      exact ⟨by rw [pow_succ, ← mul_assoc, ← e, ← copy i, mul_comm, sys_mul (om i) (ob i) n a, inf_comm, sup_comm], Class.inf _ (On.mono n l) (om' i),
        Class.sup _ (On.mono a l) (ob' i), fun l => ⟨(f l).1.inf_left (On.indep_compl (om i) (blade i l)), (f l).2.sup_left (On.indep_compl (ob i) (blade i l))⟩⟩
  choose whole on oa free using this
  choose kn fa pos using fun i => Sys.over_sys.1 (whole i ▸ x.mul (o.pow i))
  choose E ce se oe using fun i => exists_cut_off (whole i ▸ cut i) b (ct i) (on i) (oa i) fun l => ⟨blade i l, free i l⟩
  obtain ⟨G, g0, gs⟩ : ∃ G : ℕ → Ω.Sub Unit, G 0 = ⊥ ∧ ∀ i, G (i + 1) = (G i ⊔ E i) ⊓ M i := ⟨Nat.rec ⊥ fun i G => (G ⊔ E i) ⊓ M i, rfl, fun _ => rfl⟩
  have times (i) {Y} (y : On (T i)ᶜ Y) : exc (Y ⊓ M i) (A i ⊔ B i) = exc Y (A i) * exc (M i) (B i) := by
    rw [inf_comm, sup_comm, excess_inf_sup_of_on_compl₂ (om i) (ob i) y (oa i), mul_comm]
  have this (i) : On (T i)ᶜ (G i) ∧ Maass.IsCut k J ((∑ l ∈ range i, η l) * exc (N i) (A i)) (G i) (N i) (A i) := by
    induction i with
    | zero => rw [g0]; exact ⟨Class.bot _, Class.bot _, bot_le, fun l => (free 0 l).1, fun l => (free 0 l).2, ⊥, fun _ => Class.bot _, by simp [exc]⟩
    | succ i h =>
      have y := Class.sup _ h.1 (oe i)
      rw [gs, ns, as, times i (on i), sum_range_succ, ← mul_assoc, add_mul]
      exact ⟨Class.inf _ (On.mono y (Set.compl_subset_compl.2 (anti i))) (om' i), (h.2.sup (ce i)).mul (kn i) (Sys.over_sys.1 (copy i ▸ o)).1
        (On.indep_compl (Class.prod _ (om i) (ob i)) (Class.prod _ y (Class.prod _ (on i) (oa i)))).symm
        (fun l => On.indep_compl (om i) (blade i l)) fun l => On.indep_compl (ob i) (blade i l)⟩
  choose og cg using this
  have cy (i) : Maass.IsCut k J ((∑ l ∈ range (i + 1), η l) * exc (N i) (A i)) (G i ⊔ E i) (N i) (A i) := by
    rw [sum_range_succ, add_mul]; exact (cg i).sup (ce i)
  have this (i) : ∃ U, k U ∧ U ≤ G i ⊔ E i ∧ On (T i)ᶜ U ∧ exc U (A i ⊔ G i) = exc U (A i) ∧ exc U (A i) = exc (G i ⊔ E i) (A i ⊔ G i) ∧ (i = 0 → U = E 0) := by
    obtain rfl | z := eq_or_ne i 0
    · exact ⟨E 0, (ce 0).const, le_sup_right, oe 0, by simp [g0]⟩
    obtain ⟨U, u, o, bot, top, e⟩ := exists_compl_off r (r.swaps_iff_le_exchangeable.1 sw (Class.sup _ (fa i) (le (cg i).const))) (cy i).const (ct i)
      (Class.sup _ (oa i) (og i)) (Class.sup _ (og i) (oe i))
    have a : exc U (A i ⊔ G i) = rk U := by rw [excess_eq_rank_sub_rank_inf₂, inf_comm, bot, rk_bot, sub_zero]
    have b : exc U (A i) = rk U := (excess_le_rk₂ ..).antisymm (a.ge.trans (excess_mono₃ le_rfl le_sup_left))
    exact ⟨U, u, top ▸ le_sup_right, o, a.trans b.symm, b.trans e, (absurd · z)⟩
  choose U ku lu ou indep rank first using this
  obtain ⟨R, -, cr, big⟩ := On.exists_countable_family (ι := fun _ => Unit) (X := fun p : ℕ × Fin 6 => ![N, A, U, G, M, B] p.2 p.1) fun _ => on_univ _
  have both (i) {Y : Ω.Sub Unit} (a : On R Y) (b : On (T i)ᶜ Y) : On ((R ∪ S) ∩ (T i)ᶜ) Y := On.inter (On.inl a) b
  have away (i) : T i ⊆ ((R ∪ S) ∩ (T i)ᶜ)ᶜ := fun _ a b => b.2 a
  refine ⟨⟨fun i => (R ∪ S) ∩ (T i)ᶜ, J, N, A, M, B, U, G, fun _ => (cr.union c).mono Set.inter_subset_left,
    fun i => Set.inter_subset_inter_right _ (Set.compl_subset_compl.2 (anti i)), b, fun i => ⟨kn i, fa i⟩, whole, copy,
    fun i => ⟨ns i, as i, gs i ▸ inf_le_inf_right _ (sup_le le_sup_left (lu i))⟩,
    fun i => ⟨both i (big (i, 0)) (on i), both i (big (i, 1)) (oa i), both i (big (i, 2)) (ou i), both i (big (i, 3)) (og i), fun l => On.inter (On.inr (oj l)) (blade i l)⟩,
    fun i => ⟨On.mono (om i) (away i), On.mono (ob i) (away i), both _ (big (i, 4)) (om' i), both _ (big (i, 5)) (ob' i)⟩,
    fun i => (cy i).sub (ku i) (lu i), indep⟩, by simp [IteratedProductSystems.part, first, se], fun i => ⟨_, whole i ▸ (cy i).sys b (by simp), ?_, ?_⟩⟩
  · simpa [← se] using excess_mono₃ le_sup_right le_rfl
  simp only [IteratedProductSystems.share, IteratedProductSystems.part, ← whole, Sys.rank_sys, rank, Hulls.exc_sup_eq_sub_of_le le_sup_left]
  induction i with
  | zero => simp [g0, exc]
  | succ i h =>
    rw [sum_range_succ, h, sub_div, add_comm, sub_add, sub_eq_self, sub_eq_zero, gs, ns, as, times i (on i), times i (Class.sup _ (og i) (oe i)),
      mul_div_mul_right _ _ (Sys.over_sys.1 (copy i ▸ o)).2.2.ne']

def Has (k F : SubField Ω) (V : Sys Ω) (j : ℕ) (δ w : ℝ) (U X : Sys Ω) : Prop := ∃ C, Sys.IsCut k V j δ C X ∧ IsSum k F U C ∧ w * X.rank ≤ C.rank

theorem Has.mono (h : Has k F V j δ w U X) (e : δ ≤ δ') (l : w' ≤ w) : Has k F V j δ' w' U X :=
  h.imp fun _ h => ⟨h.1.mono e, h.2.1, (mul_le_mul_of_nonneg_right l X.rank_nonneg).trans h.2.2⟩

theorem has_zero (r : k.Rich) (v : k V.source) (F j U X) : Has k F V j 0 0 U X := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  obtain ⟨J, b, i⟩ := exists_knife (Fin j) r v ![N, A]
  exact ⟨_, ⟨J, ⊥, N, A, b, ⟨Class.bot _, bot_le, i 0, i 1, ⊥, fun _ => Class.bot _, by simp [exc]⟩, rfl, rfl⟩, .bot, by simp⟩

theorem has_one (x : X.Over k F) : Has k F V 0 0 1 1 X :=
  ⟨X, ⟨![], _, _, _, ⟨nofun, nofun, nofun⟩, ⟨x.source, le_rfl, nofun, nofun, ![], by simp⟩, X.sys_source, X.sys_source⟩, .one ⟨x.1, x.2⟩, by simp⟩

theorem IteratedProductSystems.step (s : IteratedProductSystems k F V X W j η) {p w : ℕ → ℝ} {L n : ℕ} (r : k.Rich) (v : k V.source) (x : k X'.source) (o : k W.source) (ln : L ≤ n)
    (h : ∀ i ≤ L, η i ≤ δ ∧ 0 ≤ p i ∧ p i ≤ s.share i)
    (rest : ∀ i ≤ L, ∃ U', Has k F V j' δ (w i) U' (X' * W ^ (n - i)) ∧ (U = U' ∨ U = s.part i * U')) :
    Has k F V (j + j') (2 * (L + 1) * δ) (∑ i ∈ range (L + 1), p i * w i) U (X * X' * W ^ n) := by
  obtain ⟨S, J, N, A, M, B, E, G, cs, mono, b, lies, whole, copy, next, near, far, cut, indep⟩ := s
  simp only [IteratedProductSystems.share, IteratedProductSystems.part, ← whole, Sys.rank_sys] at h rest
  obtain ⟨J', b', off⟩ : ∃ J' : Fin j' → _, Knife k V J' ∧ ∀ i l, On (S i)ᶜ (J' l) := by
    obtain ⟨J', b', -⟩ := exists_knife (Fin j') r v J
    obtain ⟨g, -, o⟩ := exists_perm_off_family (ι := fun _ => Unit) (κ := fun _ => Unit) (Set.countable_iUnion cs) (X := fun _ : Unit => (⊥ : Ω.Sub Unit))
      (fun _ => Class.bot _) J'
    exact ⟨fun l => perm g (J' l), ⟨fun l => by simpa [b'.copy] using sys_perm g ⊤ (J' l), by simp [b'.rk_eq], fun l m n => (b'.indep l m n).perm g⟩,
      fun i l => On.mono (o l) (Set.compl_subset_compl.2 (Set.subset_iUnion S i))⟩
  have all (i) (l : i ≤ L) {N' A'} (a : On (S i)ᶜ N') (b : On (S i)ᶜ A') (e : sys N' A' = X' * W ^ (n - i)) : sys (N i ⊓ N') (A i ⊔ A') = X * X' * W ^ n := by
    rw [← sys_mul (near i).1 (near i).2.1 a b, whole, e, mul_mul_mul_comm, pow_mul_pow_sub _ (by omega)]
  generalize X * X' * W ^ n = Y at *
  let P (i m : ℕ) (H : Ω.Sub Unit) : Prop := ∀ N' A', On (S i)ᶜ N' → On (S i)ᶜ A' → (∀ l, Indep N' (J' l) ∧ Indep A' (J' l)) → sys N' A' = X' * W ^ (n - i) →
    ∃ D ≤ H, Maass.IsCut k (Sum.elim J J') (2 * m * δ * Y.rank) D (N i ⊓ N') (A i ⊔ A') ∧ IsSum k F U (sys D (A i ⊔ A')) ∧
      (∑ l ∈ range m, p l * w l) * Y.rank ≤ exc D (A i ⊔ A')
  have add (i) (l : i ≤ L) (q : P i i (G i)) : P i (i + 1) (G i ⊔ E i) := fun N' A' n' a' free e => by
    obtain ⟨D, le, c, sum, share⟩ := q N' A' n' a' free e
    obtain ⟨U', ⟨C, c', sum', share'⟩, u⟩ := rest i l
    obtain ⟨small, p0, hp⟩ := h i l
    obtain ⟨on, oa, oe, og, oj⟩ := near i
    rw [← e] at c' share'
    obtain ⟨C, cc, rfl, oc⟩ := exists_cut_off c' b' (cs i) n' a' fun l => ⟨off i l, free l⟩
    have rank : Y.rank = exc (N i) (A i) * exc N' A' := by rw [← all i l n' a' e, Sys.rank_sys, excess_inf_sup_of_on_compl₂ on oa n' a']
    have both := ((cut i).mono (mul_le_mul_of_nonneg_right small (exc_nonneg ..))).append cc (lies i).1
      (Sys.source_mem_sys.1 (e ▸ Sys.source_mem_mul x (Cut.source_pow o _))) ⟨oe, on, oa, oj⟩ ⟨oc, n', a', off i⟩
    refine ⟨_, sup_le_sup le inf_le_left, (c.sup both).mono (le_of_eq (by rw [rank]; push_cast; ring)), ?_⟩
    have apart : exc (E i ⊓ C) (A i ⊔ A' ⊔ D) = exc (E i ⊓ C) (A i ⊔ A') := (excess_mono₃ le_rfl le_sup_left).antisymm <| by
      rw [excess_inf_sup_of_on_compl₂ oe oa oc a', ← indep, ← excess_inf_sup_of_on_compl₂ oe (Class.sup _ oa og) oc a', sup_right_comm (A i) (G i)]
      exact excess_mono₃ le_rfl (sup_le_sup_left le _)
    refine ⟨sum.sup ?_ apart, ?_⟩
    · rw [← sys_mul oe oa oc a']
      obtain rfl | rfl := u
      exacts [(sum'.mul_left _).of_mul (lies_sys.2 ⟨(cut i).const, (lies i).2⟩), sum'.mul_left _]
    rw [sup_comm D, Hulls.excess_sup_eq_add₅, apart, excess_inf_sup_of_on_compl₂ oe oa oc a', sum_range_succ, add_mul]
    simp only [Sys.rank_sys] at share'
    refine add_le_add share ?_
    rw [rank, mul_mul_mul_comm]
    exact mul_le_mul_of_nonneg (mul_le_of_le_div₀ (exc_nonneg ..) (exc_nonneg ..) hp) share' (mul_nonneg p0 (exc_nonneg ..)) (exc_nonneg ..)
  have main (i) (l : i ≤ L) : P i i (G i) := by
    induction i with
    | zero =>
      intro N' A' n' a' free _
      obtain ⟨on, oa, -, -, oj⟩ := near 0
      exact ⟨⊥, bot_le, ⟨Class.bot _, bot_le,
        Sum.rec (fun l => ((cut 0).source l).inf_left (On.indep_compl (oj l) n').symm) fun l => (On.indep_compl on (off 0 l)).inf_left (free l).1,
        Sum.rec (fun l => ((cut 0).kernel l).sup_left (On.indep_compl (oj l) a').symm) fun l => (On.indep_compl oa (off 0 l)).sup_left (free l).2,
        ⊥, fun _ => Class.bot _, by simp [exc]⟩, .bot, by simp⟩
    | succ i q =>
      intro N' A' n' a' free e
      obtain ⟨m, o, m', o'⟩ := far i
      have sub := Set.compl_subset_compl.2 (mono i)
      obtain ⟨D, le, c, q⟩ := add i (by omega) (q (by omega)) (M i ⊓ N') (B i ⊔ A') (Class.inf _ m (On.mono n' sub)) (Class.sup _ o (On.mono a' sub))
        (fun l => ⟨(On.indep_compl m' (off _ l)).inf_left (free l).1, (On.indep_compl o' (off _ l)).sup_left (free l).2⟩)
        (by rw [← sys_mul m' o' n' a', copy, e, mul_left_comm, ← pow_succ']; congr 2; omega)
      rw [(next i).1, (next i).2.1, inf_assoc, sup_assoc]
      exact ⟨D, (le_inf le (c.le.trans (inf_le_right.trans inf_le_left))).trans (next i).2.2, c, q⟩
  obtain ⟨R, cr, o⟩ := Site.exists_large (eventually_all.2 fun l => eventually_on (J' l))
  obtain ⟨N', A', T, -, d, n', a', e⟩ := (X' * W ^ (n - L)).exists_off ((cs L).union cr)
  obtain ⟨d, d'⟩ := Set.disjoint_union_left.1 d
  obtain ⟨D, -, c, sum, share⟩ := add L le_rfl (main L le_rfl) N' A' (On.compl n' d) (On.compl a' d)
    (fun l => ⟨(On.indep_compl (o l) (On.compl n' d')).symm, (On.indep_compl (o l) (On.compl a' d')).symm⟩) e
  obtain rfl := all L le_rfl (On.compl n' d) (On.compl a' d) e
  rw [Sys.rank_sys, Nat.cast_succ] at c
  have i (l m) := On.indep_compl ((near 0).2.2.2.2 l) (off 0 m)
  refine ⟨_, c.sys ⟨Sum.rec b.copy b'.copy, Sum.rec b.rk_eq b'.rk_eq, ?_⟩ (by simp), sum, by simpa using share⟩
  rintro (l | l) (m | m) n
  exacts [b.indep l m (by simpa using n), i l m, (i m l).symm, b'.indep l m (by simpa using n)]

theorem IteratedProductSystems.has_pow (s : IteratedProductSystems k F V X W j η) {p : ℕ → ℝ} {L a n m : ℕ} {q θ c : ℝ} (r : k.Rich) (v : k V.source) (x : X.Over k F) (o : W.Over k F) (d0 : 0 ≤ δ) (q0 : 0 ≤ q)
    (p0 : ∀ i, 0 ≤ p i) (t0 : 0 ≤ θ) (total : ∑ i ∈ range (L + 1), p i = 1 - θ) (mean : ∑ i ∈ range (L + 1), p i * i ≤ c)
    (h : ∀ i ≤ L, η i ≤ δ ∧ q * p i ≤ s.share i) (hn : a * c < n) (hm : m < a * p 0) : Has k F V (a * j) ((2 * (L + 1)) ^ a * δ)
      (q ^ a * (1 - a * θ - a * L * c / (n - a * c) ^ 2 - a / (a * p 0 - m) ^ 2)) (s.part 0 ^ m) (X ^ a * W ^ n) := by
  refine law_of_large_numbers_draws (fun a n m w => Has k F V (a * j) ((2 * (L + 1)) ^ a * δ) (q ^ a * w) (s.part 0 ^ m) (X ^ a * W ^ n)) p0 t0 total mean
    (fun h l => h.mono le_rfl (by gcongr)) (fun _ _ _ => (has_zero r v ..).mono (by positivity) (by simp))
    (fun n => by simpa using (has_one (o.pow n)).mono d0 le_rfl) ?_ hn hm
  intro a n m m' l w le ln e first rest
  rw [Nat.succ_mul a, add_comm (a * j), pow_succ' X]
  refine (s.step (δ := (2 * (L + 1)) ^ a * δ) (p := fun i => q * p i) (w := fun i => q ^ a * w i) r v (x.pow a).source o.source ln (fun i l =>
    ⟨(h i (l.trans le)).1.trans (le_mul_of_one_le_left d0 (one_le_pow₀ (by linarith [L.cast_nonneg (α := ℝ)]))), mul_nonneg q0 (p0 i), (h i (l.trans le)).2⟩)
    fun | 0, _ => ⟨_, first, e.imp (congrArg _) fun e => by rw [e, pow_succ']⟩ | i + 1, l => ⟨_, rest i l, .inl rfl⟩).mono ?_ ?_
  · rw [pow_succ', mul_assoc _ (_ ^ a)]; gcongr
  · rw [mul_sum]; exact sum_le_sum fun _ _ => le_of_eq (by ring)

end
end Maass.Varieties.Printed.Roofs
