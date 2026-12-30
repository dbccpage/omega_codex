import Gln.GaussianModel.MaassForms.RichFields.Hall
import Gln.GaussianModel.MaassForms.RichFields.UltraproductRepresentatives
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
import Gln.GaussianModel.Foundations.Sites.Words

namespace RankTwoForms.Binomial
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv Finset Filter Topology

variable {Ω : Lin} [Tensor Ω] {T : Set Site} {Q Z Z' G : Ω.Sub Unit} {α : Type}

def Hall (T : Set Site) (Q : Ω.Sub Unit) : Prop := ∀ Z, On Tᶜ Z → rk (Z ⊓ Q) ≤ rk Z * rk Q

structure Flat (T : Set Site) (Q Z : Ω.Sub Unit) : Prop where
  hall : Hall T Q
  off : On Tᶜ Z
  le : rk Z * rk Q ≤ rk (Z ⊓ Q)

theorem Flat.lattice (h : Flat T Q Z) (h' : Flat T Q Z') : Flat T Q (Z ⊔ Z') ∧ Flat T Q (Z ⊓ Z') ∧ (Z ⊔ Z') ⊓ Q = Z ⊓ Q ⊔ Z' ⊓ Q := by
  have o := Class.sup _ h.off h'.off
  have o' := Class.inf _ h.off h'.off
  have l : Z ⊓ Q ⊔ Z' ⊓ Q ≤ (Z ⊔ Z') ⊓ Q := sup_le (by gcongr; simp) (by gcongr; simp)
  have a := rk_sup_add_inf (Z ⊓ Q) (Z' ⊓ Q)
  rw [← inf_inf_distrib_right] at a
  have b := congrArg (· * rk Q) (rk_sup_add_inf Z Z')
  refine ⟨⟨h.hall, o, ?_⟩, ⟨h.hall, o', ?_⟩, (eq_of_le_of_rk_le l ?_).symm⟩ <;> linarith [h.le, h'.le, h.hall _ o, h.hall _ o', rk_mono l]

theorem Flat.split (h : Flat T Q Z) (i : Indep Z G) (c : IsCompl Q G) : Z ≤ Z ⊓ Q ⊔ Z ⊓ G := by
  refine (eq_of_le_of_rk_le (sup_le inf_le_left inf_le_left) ?_).ge
  have a := rk_sup_add_inf (Z ⊓ Q) (Z ⊓ G)
  have b := rk_sup_add_inf Q G
  simp [← inf_inf_distrib_left, c.inf_eq_bot, c.sup_eq_top, i.rk_inf] at a b
  nlinarith [h.le, rk_nonneg Z]

structure Setup (Ω : Lin) [Tensor Ω] (α : Type) where
  T : ℕ → Set Site
  Q : α → ℕ → Ω.Sub Unit
  g : ℕ → Ω.Sub Unit
  hall (a i) : Hall (T i) (Q a i)
  off {i j} : j ≠ i → On (T i)ᶜ (g j) ∧ Indep (g j) (g i) ∧ ∀ a, Indep (g j) (Q a i)

namespace Setup
variable (S : Setup Ω α) {i j : ℕ} {I J : Finset ℕ} {a b : α} {β : Type}

def Good (i : ℕ) (Z : Ω.Sub Unit) : Prop := Indep Z (S.g i) ∧ ∀ a, Flat (S.T i) (S.Q a i) Z

def Commutes (X : ℕ → Ω.Sub Unit) : Prop := ∀ {i j}, j ≠ i → S.Good i (X j)

def Splits (a : α) : Prop := ∀ i, IsCompl (S.Q a i) (S.g i)

def word (a b : α) (J : Finset ℕ) : Ω.Sub Unit := J.inf S.g ⊓ ((J.inf (S.Q a) ⊔ J.sup (S.Q b)) ⊓ (J.inf (S.Q b) ⊔ J.sup (S.Q a)))

theorem word_comm (a b J) : S.word a b J = S.word b a J := congrArg (_ ⊓ ·) (inf_comm ..)

theorem commutes : S.Commutes S.g := fun n => have ⟨o, g, q⟩ := S.off n; ⟨g, fun a => ⟨S.hall a _, o, (q a).rk_inf.ge⟩⟩

variable {S}

theorem Good.sup (h : S.Good i Z) (h' : S.Good i Z') : S.Good i (Z ⊔ Z') := ⟨h.1.sup_left h'.1, fun a => ((h.2 a).lattice (h'.2 a)).1⟩

theorem Good.inf (h : S.Good i Z) (h' : S.Good i Z') : S.Good i (Z ⊓ Z') := ⟨h.1.inf_left h'.1, fun a => ((h.2 a).lattice (h'.2 a)).2.1⟩

theorem Good.top : S.Good i ⊤ := ⟨by simp, fun a => ⟨S.hall a i, by simp, by simp⟩⟩

theorem Good.split (h : S.Good i Z) (c : S.Splits a) : Z ≤ Z ⊓ S.Q a i ⊔ Z ⊓ S.g i := (h.2 a).split h.1 (c i)

theorem good_sup {s : Finset β} {X : β → Ω.Sub Unit} (h : ∀ j ∈ s, S.Good i (X j)) : S.Good i (s.sup X) ∧ ∀ a, s.sup X ⊓ S.Q a i = s.sup (X · ⊓ S.Q a i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨⟨by simp, fun a => ⟨S.hall a i, by simp, by simp⟩⟩, by simp⟩
  | cons j s n ih =>
    simp only [forall_mem_cons, sup_cons] at h ⊢
    have ⟨g, e⟩ := ih h.2
    exact ⟨h.1.sup g, fun a => e a ▸ ((h.1.2 a).lattice (g.2 a)).2.2⟩

variable {X : ℕ → Ω.Sub Unit}

theorem Commutes.inf (h : S.Commutes X) (n : i ∉ J) : S.Good i (J.inf X) :=
  Finset.inf_induction .top (fun _ x _ y => x.inf y) fun _ m => h (ne_of_mem_of_not_mem m n)

theorem Commutes.sup (h : S.Commutes X) (n : i ∉ J) : S.Good i (J.sup X) := (good_sup fun _ m => h (ne_of_mem_of_not_mem m n)).1

theorem le_sup_inf (h : ∀ i ∈ I, S.Good i Z) (c : S.Splits a) : Z ≤ I.sup (S.Q a) ⊔ Z ⊓ I.inf S.g := by
  induction I using Finset.cons_induction with
  | empty => simp
  | cons i I n ih =>
    simp only [forall_mem_cons, sup_cons, inf_cons] at h ⊢
    exact (ih h.2).trans (sup_le (by order) (((h.1.inf (Commutes.inf S.commutes n)).split c).trans (by order)))

theorem disjoint (p : S.Commutes (S.Q a)) (c : S.Splits a) (I : Finset ℕ) : I.inf S.g ⊓ I.sup (S.Q a) = ⊥ := by
  have r : rk (I.sup (S.Q a)) + rk (I.inf S.g) ≤ 1 := by
    induction I using Finset.cons_induction with
    | empty => simp
    | cons i I n ih =>
      have b := rk_sup_add_inf (S.Q a i) (S.g i)
      simp [(c i).inf_eq_bot, (c i).sup_eq_top] at b
      rw [sup_cons, inf_cons, (Commutes.inf S.commutes n).1.symm.rk_inf, sup_comm]
      nlinarith [rk_sup_add_inf (I.sup (S.Q a)) (S.Q a i), ((p.sup n).2 a).le, rk_nonneg (S.g i), rk_nonneg (I.sup (S.Q a))]
  have t := le_sup_inf (S := S) (I := I) (fun _ _ => .top) c
  have := rk_sup_add_inf (I.sup (S.Q a)) (I.inf S.g)
  simp only [top_inf_eq, top_le_iff] at t
  simp [t] at this
  rw [inf_comm, ← rk_eq_zero]
  linarith [rk_nonneg (I.sup (S.Q a) ⊓ I.inf S.g)]

variable (p : S.Commutes (S.Q a)) (q : S.Commutes (S.Q b))
include p q

theorem good_word (n : i ∉ J) : S.Good i (S.word a b J) := (Commutes.inf S.commutes n).inf (((p.inf n).sup (q.sup n)).inf ((q.inf n).sup (p.sup n)))

theorem word_inf_le (n : i ∉ J) : S.word a b J ⊓ S.Q a i ⊔ S.word a b J ⊓ S.Q b i ≤ (insert i J).inf (S.Q a) ⊔ (insert i J).sup (S.Q b) := by
  rw [inf_insert, sup_insert]
  refine sup_le (le_trans (inf_le_inf_right _ (inf_le_right.trans inf_le_left)) ?_) (by order)
  rw [(((p.inf n).2 a).lattice ((q.sup n).2 a)).2.2]
  order

variable (split : S.Splits b)
include split

theorem inf_le_words (I : Finset ℕ) : I.inf (S.Q a) ≤ I.powerset.sup fun J => (I \ J).inf (S.Q b) ⊓ S.word a b J := by
  induction I using Finset.induction with
  | empty => simp [word]
  | insert i I n ih =>
    have good (J) (m : J ∈ I.powerset) : S.Good i ((I \ J).inf (S.Q b) ⊓ S.word a b J) := (q.inf (by simp [n])).inf (good_word p q (by grind))
    rw [inf_insert, inf_comm]
    refine (inf_le_inf_right _ ih).trans (((good_sup good).2 a).le.trans (Finset.sup_le fun J m => ?_))
    have nj : i ∉ J := by grind
    refine le_trans ?_ (sup_le (le_sup (b := J) (by grind)) (le_sup (b := insert i J) (by grind)))
    rw [insert_sdiff_of_notMem _ nj, inf_insert, show insert i I \ insert i J = I \ J by grind]
    have s := (good J m).split split
    have w := word_inf_le p q nj
    generalize (I \ J).inf (S.Q b) = B at s
    have l : S.word a b J ≤ J.inf S.g := inf_le_left
    have w' := word_inf_le q p nj
    rw [word_comm, sup_comm] at w'
    have h : S.word a b J ⊓ S.g i ⊓ (S.word a b J ⊓ S.Q a i ⊔ S.word a b J ⊓ S.Q b i) ≤ S.word a b (insert i J) :=
      inf_le_inf (by rw [inf_insert]; order) (le_inf w w')
    generalize S.word a b J = U at s h
    calc B ⊓ U ⊓ S.Q a i ≤ (B ⊓ U ⊓ S.Q b i ⊔ B ⊓ U ⊓ S.g i) ⊓ (U ⊓ S.Q a i ⊔ U ⊓ S.Q b i) := by order
      _ ≤ _ := by rw [sup_inf_assoc_of_le _ (by order)]; exact sup_le_sup (by order) (le_inf (by order) (le_trans (by order) h))

theorem atLeast_le {k r s : ℕ} (l : r + s ≤ k + 1) (I : Finset ℕ) : atLeast I (S.Q a) k ≤ atLeast I (S.Q b) r ⊔ {J ∈ I.powerset | s ≤ #J}.sup (S.word a b) := by
  refine atLeast_le_iff.2 fun t m e => (inf_le_words p q split t).trans (Finset.sup_le fun J j => ?_)
  rw [mem_powerset] at j
  by_cases h : s ≤ #J
  · exact inf_le_right.trans (le_sup_of_le_right (le_sup (by simp [h, j.trans m])))
  · exact inf_le_left.trans (le_sup_of_le_left (inf_le_atLeast (sdiff_subset.trans m) (by rw [card_sdiff_of_subset j]; omega)))

theorem excess_words_le {c} (w : S.Splits c) (s) (I : Finset ℕ) : exc ({J ∈ I.powerset | s ≤ #J}.sup (S.word a b)) (I.sup (S.Q c)) ≤ exc (atLeast I (S.Q a) s) (I.sup (S.Q b)) := by
  have : {J ∈ I.powerset | s ≤ #J}.sup (S.word a b) ≤ I.sup (S.Q c) ⊔ (atLeast I (S.Q a) s ⊔ I.sup (S.Q b)) ⊓ I.inf S.g := Finset.sup_le fun J j => by
    simp only [mem_filter, mem_powerset] at j
    refine (le_sup_inf (I := I \ J) (fun i m => good_word p q (mem_sdiff.1 m).2) w).trans (sup_le_sup (sup_mono sdiff_subset) (le_inf ?_ ?_))
    · exact inf_le_left.trans (inf_le_right.trans (inf_le_left.trans (sup_le_sup (inf_le_atLeast j.1 j.2) (sup_mono j.1))))
    · exact (inf_le_inf_right _ inf_le_left).trans (by rw [← inf_union, union_sdiff_of_subset j.1])
  refine (excess_mono₃ this le_rfl).trans ((excess_sup_le₂ ..).trans ?_)
  rw [excess_self₃, zero_add]
  refine (excess_le_rk₂ ..).trans (le_trans ?_ ((excess_mono₃ (inf_le_left (b := I.inf S.g)) le_rfl).trans (by simpa using excess_sup_le₂ (atLeast I (S.Q a) s) (I.sup (S.Q b)) (I.sup (S.Q b)))))
  simp [excess_eq_rank_sub_rank_inf₂, inf_assoc, disjoint q split]

end Setup

variable [Complete Ω] {k : SubField Ω} [Finite α] {R : Set Site} {y ε : ℝ}

theorem Hall.hall_ultrapowerDiagonal (h : Hall T Q) : Hall T (udiag (hyperfilter ℕ) Ω Q) := fun Z o => by
  obtain ⟨X, _, x, rfl⟩ := exists_ultralimit_on o
  rw [show rk (Maass.udiag (hyperfilter ℕ) Ω Q) = rk Q by simp]
  refine le_of_tendsto_of_tendsto' (b := hyperfilter ℕ) ?_ ((tendsto_rk_ultralimit _ X).mul_const _) fun n => h _ (x n)
  simpa using tendsto_rk_ultralimit (hyperfilter ℕ) fun n => X n ⊓ Q

theorem exists_compl {Q : α → Ω.Sub Unit} (r : k.Rich) (t : T.Countable) (c : R.Countable) (h : ∀ a, Hall T (Q a)) (o : ∀ a, old k (Q a)) (e : ∀ a, rk (Q a) = y)
    (y0 : 0 ≤ y) (y1 : y ≤ 1) : ∃ g, k.upow (hyperfilter ℕ) g ∧ On (T ∪ Rᶜ) g ∧ ∀ a, IsCompl (udiag (hyperfilter ℕ) Ω (Q a)) g := by
  have (n : ℕ) : ∃ G, k G ∧ On (T ∪ Rᶜ) G ∧ rk G = 1 - y ∧ ∀ a, rk (Q a ⊓ G) ≤ 2 * (1 / (n + 1)) := by
    obtain ⟨U, G, P, m, g, d, H, n⟩ := exists_isHall (N := ⊤) (r := 1 - y) (ε := 1 / (n + 1)) r t c k.top (by simp) (by linarith) (by simpa) (by positivity) o
    refine ⟨G, m, On.mono H.on_sites (by grind), g, fun a => ?_⟩
    obtain ⟨-, J, j, l⟩ := n a
    have := H.near (X := ⊤) (by simp) j (Q a)
    have s := h a _ (hallSub_off (N := ⊤) (r := 1 - y) (X := ⊤) (J := Q a) (by simp))
    simp [hallRank, excess_eq_rank_sub_rank_inf₂, g, e, inf_comm G] at this s l ⊢
    linarith
  choose G m s g l using this
  refine ⟨ulim _ G, ⟨G, inferInstance, m, rfl⟩, on_ultralimit (.of_forall s), fun a => ?_⟩
  have z : rk (udiag (hyperfilter ℕ) Ω (Q a) ⊓ ulim _ G) = 0 := tendsto_nhds_unique (by simpa using tendsto_rk_ultralimit (hyperfilter ℕ) fun n => Q a ⊓ G n)
    (squeeze_zero (fun _ => rk_nonneg _) (l · a) (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)).mono_left Nat.hyperfilter_le_atTop))
  have w : rk (ulim (hyperfilter ℕ) G) = 1 - y := tendsto_nhds_unique (tendsto_rk_ultralimit _ G) (by simp [g])
  have := rk_sup_add_inf (udiag (hyperfilter ℕ) Ω (Q a)) (ulim _ G)
  exact .of_eq (rk_eq_zero.1 z) (eq_of_le_of_rk_le le_top (by rw [z, w] at this; simp [e] at this; simp [this]))

theorem exists_rest {T : ℕ → Set Site} {Q : α → ℕ → Ω.Sub Unit} {a b c : α} {q r s : ℕ} {η : ℝ} (rich : k.Rich) (t : ∀ i, (T i).Countable) (u : R.Countable)
    (d : Pairwise fun i j => Disjoint (T i) (T j)) (d' : ∀ i, Disjoint R (T i)) (o : ∀ x i, old k (Q x i)) (off : ∀ x i j, j ≠ i → On (T i)ᶜ (Q x j))
    (flat : ∀ x i j, j ≠ i → Flat (T i) (Q x i) (Q a j) ∧ Flat (T i) (Q x i) (Q b j)) (ma : ∀ i, k (Q a i) ∧ On Rᶜ (Q a i)) (mb : ∀ i, k (Q b i) ∧ On Rᶜ (Q b i))
    (w : ∀ i, rk (Q c i) = rk (Q b i)) (l : r + s ≤ q + 1) (e : 0 < ε) {I : Finset ℕ}
    (h : exc (atLeast I (Q a) s) (I.sup (Q b)) ≤ η ∨ (∀ i, rk (Q a i) = rk (Q b i)) ∧ exc (atLeast I (Q b) s) (I.sup (Q a)) ≤ η) :
    ∃ U, k U ∧ On Rᶜ U ∧ exc (atLeast I (Q a) q) (atLeast I (Q b) r ⊔ U) < ε ∧ exc U (I.sup (Q c)) < η + ε := by
  have hall (x i) := (flat x i (i + 1) (by simp)).1.hall
  obtain ⟨V, v, on⟩ := exists_on_family fun p : α × ℕ => Q p.1 p.2
  obtain ⟨V, v, on, rv, tv⟩ : ∃ V : Set Site, V.Countable ∧ (∀ x i, On V (Q x i)) ∧ R ⊆ V ∧ ∀ i, T i ⊆ V :=
    ⟨V ∪ (R ∪ ⋃ i, T i), v.union (u.union (Set.countable_iUnion t)), fun x i => On.inl (on (x, i)), by grind, fun i _ m => .inr (.inr (Set.mem_iUnion_of_mem i m))⟩
  choose g m og compl using fun i => exists_compl (Q := fun x : {x // rk (Q x i) = rk (Q b i)} => Q x i) rich (t i) v (hall · i) (o · i) (·.2) (rk_nonneg _)
    (by simpa using rk_mono (le_top (a := Q b i)))
  obtain ⟨W, cw, ow⟩ := exists_on_family g
  obtain ⟨p, cp, -⟩ := exists_copies ℕ v (cw.mono (Set.sdiff_subset (t := V))) v Set.disjoint_sdiff_right
  have site (i) : On (T i ∪ p i '' (W \ V)) (perm (p i) (g i)) := On.copy (On.mono (On.inter (og i) (ow i)) (by grind)) fun s m => cp.fix i s (tv i m)
  have new := cp.shared
  let σ := udiag (hyperfilter ℕ) Ω
  have ind {i j} (n : j ≠ i) (x) : Indep (perm (p i) (g i)) (σ (Q x j)) :=
    On.indep (site i) (σ.on_iff.2 (On.inter (on x j) (off x i j n))) (by have := new i; generalize p i '' _ = X at this; grind)
  let S : Setup _ α := ⟨T, fun x i => σ (Q x i), fun i => perm (p i) (g i), fun x i => (hall x i).hall_ultrapowerDiagonal, fun {i j} n =>
    have : Disjoint (T j ∪ p j '' (W \ V)) (T i ∪ p i '' (W \ V)) := Set.disjoint_union_left.2 ⟨Set.disjoint_union_right.2 ⟨d n, (new i).mono_left (tv j)⟩,
      Set.disjoint_union_right.2 ⟨((new j).mono_left (tv i)).symm, cp.pairwise n⟩⟩
    ⟨On.compl (site j) (this.symm.mono_left Set.subset_union_left), On.indep (site j) (site i) this, ind n.symm⟩⟩
  have comm {y} (h : ∀ x i j, j ≠ i → Flat (T i) (Q x i) (Q y j)) : S.Commutes (S.Q y) := fun {i j} n =>
    ⟨(ind n y).symm, fun x => ⟨S.hall x i, σ.on_iff.2 (off y i j n), by simpa [S, ← Hom.map_inf] using (h x i j n).le⟩⟩
  have split {x} (h : ∀ i, rk (Q x i) = rk (Q b i)) : S.Splits x := fun i => by
    have f := On.fixed (σ.on_iff.2 (on x i)) (cp.fix i)
    have c : IsCompl (σ (Q x i)) (g i) := compl i ⟨x, h i⟩
    exact .of_eq (by simpa [f] using congrArg (perm (p i) ·) c.inf_eq_bot) (by simpa [f] using congrArg (perm (p i) ·) c.sup_eq_top)
  have pa : S.Commutes (S.Q a) := comm fun x i j n => (flat x i j n).1
  have pb : S.Commutes (S.Q b) := comm fun x i j n => (flat x i j n).2
  have le := Setup.atLeast_le pa pb (split fun _ => rfl) l I
  have eq (x y) : exc (atLeast I (S.Q x) s) (I.sup (S.Q y)) = exc (atLeast I (Q x) s) (I.sup (Q y)) := by
    rw [← σ.excess_hom_eq, Hom.map_atLeast, Hom.map_finsetSup]
  have small : exc ({J ∈ I.powerset | s ≤ #J}.sup (S.word a b)) (I.sup (S.Q c)) ≤ η := by
    obtain h | ⟨r, h⟩ := h
    · exact (Setup.excess_words_le pa pb (split fun _ => rfl) (split w) s I).trans (eq a b ▸ h)
    · rw [funext (S.word_comm a b)]; exact (Setup.excess_words_le pb pa (split r) (split w) s I).trans (eq b a ▸ h)
  have mem : ((k.upow (hyperfilter ℕ)).toClass ⊓ On Rᶜ) ({J ∈ I.powerset | s ≤ #J}.sup (S.word a b)) := by
    have up {X : Ω.Sub Unit} (h : k X ∧ On Rᶜ X) : ((k.upow (hyperfilter ℕ)).toClass ⊓ On Rᶜ) (σ X) := ⟨⟨_, inferInstance, fun _ => h.1, rfl⟩, σ.on_iff.2 h.2⟩
    refine Class.finsetSup _ fun J _ => Class.inf _ (Class.finsetInf _ fun i _ => ⟨SubField.perm_mem _ _ (m i),
      On.compl (site i) (Set.disjoint_union_right.2 ⟨d' i, (new i).mono_left rv⟩)⟩) (Class.inf _ ?_ ?_) <;>
      exact Class.sup _ (Class.finsetInf _ fun i _ => up (by simp [*])) (Class.finsetSup _ fun i _ => up (by simp [*]))
  obtain ⟨U, _, ku, ou, eu⟩ := exists_ultralimit_mem_on mem.1 mem.2
  rw [← eu] at le small
  have x := (tendsto_exc_ultralimit (hyperfilter ℕ) (fun _ => atLeast I (Q a) q) fun n => atLeast I (Q b) r ⊔ U n).eventually_lt_const (u := ε) <| by
    rw [ultralimit_sup]
    exact (excess_eq_zero₂.2 (show σ (atLeast I (Q a) q) ≤ σ (atLeast I (Q b) r) ⊔ ulim _ U by rwa [Hom.map_atLeast, Hom.map_atLeast])).trans_lt e
  have y := (tendsto_exc_ultralimit (hyperfilter ℕ) U fun _ => I.sup (Q c)).eventually_lt_const (u := η + ε) <|
    lt_add_of_le_of_pos (show exc _ (σ (I.sup (Q c))) ≤ η by rw [Hom.map_finsetSup]; exact small) e
  obtain ⟨n, h⟩ := (x.and y).exists
  exact ⟨U n, ku n, ou n, h⟩

end RankTwoForms.Binomial
