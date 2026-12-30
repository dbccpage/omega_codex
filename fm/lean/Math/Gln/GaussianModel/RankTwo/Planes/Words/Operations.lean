import Gln.GaussianModel.RankTwo.Planes.Words.Diagonal
import Gln.GaussianModel.RankTwo.Planes.Words.ReducedPermutations
import Gln.GaussianModel.MaassForms.RichFields.MixtureHeight

noncomputable section
namespace RankTwoForms.Planes.Letters.Word
open GaussianFoundations Maass Lin.Sub Finset MeasureTheory
open scoped BigOperators
variable {τ : Scale} {L K : Lin} [World L] {W : AllFields τ L} {T T' H : Type} [Fintype T] [Fintype T'] [Fintype H] {S J S' J' R : Set Site}
  {V : L.Div} {A A' l l' h h' : ℝ}

def move (g : Equiv.Perm Site) (x : Word L T S J) : Word L T (g '' S) (g '' J) where
  sub := perm g x.sub
  low V := redPerm V g (x.low V)
  count := x.count
  defect := x.defect
  on := Set.image_union .. ▸ on_image_perm.2 x.on
  bdl := (subbundle_perm_iff _).2 x.bdl
  on_low V := Set.image_union .. ▸ redOn_perm g (x.on_low V)
  dist_le V := by rw [← redPerm_red, PartialRankEmbedding.dist_eq _ (redOn_univ (x.on_low V)) (On.redOn (on_univ _))]; exact x.dist_le V

theorem Size.move {x : Word L T S J} (s : x.Size W l) (g) : (x.move g).Size W l := ⟨(ht_perm _ x.bdl).trans_le s.1, s.2⟩

theorem Close.move {x y : Word L T S J} (k : x.Close y V h) (g) : (x.move g).Close (y.move g) V h := by
  refine ⟨k.1, fun X o => ?_⟩
  choose Y o e using fun t => exists_redPerm (g.image_compl J ▸ o t)
  have (x : Word L T S J) : sols ((x.move g).low V) X = sols (x.low V) Y := by
    have a := redOn_univ (x.on_low V)
    have b := redOn_univ (Diagonal.mem_class o)
    rw [sols, sols, ← (redPerm V g).rk_eq (Class.inf _ a b), PHom.map_inf _ a b, diag, diag, PHom.map_inter _ fun t => Class.comap _ (redOn_univ (o t))]
    simp only [PHom.map_comap _ _ (redOn_univ (o _)), ← e]; rfl
  rw [this, this]; exact k.2 Y o

theorem pack_pi {Φ : K.Sub (T' ⊕ Unit)} (p : IsPacking Φ) (Y : T → K.Sub T') : pack (packAlong T Φ) (.pi Y) = diag fun t => pack Φ (Y t) :=
  (p.along T).pack_eq fun _ _ m => by simp only [Lin.Sub.mem_pi, Diagonal.mem_iff, p.packs.mem_pack_iff (mem_packAlong.1 m _)]

theorem tens_inf_diag (I : K.Sub T) (C : K.Sub T') (Z) : I.tens C ⊓ diag Z = I.left T' ⊓ .pi fun t => C ⊓ diag fun t' => Z (t, t') := by
  ext; simp [Diagonal.mem_iff, forall_and, and_assoc]

theorem rk_tens_comm [Ranked K] (I : K.Sub T) (C : K.Sub T') (Z) : rk (I.tens C ⊓ diag Z) = rk (C.tens I ⊓ diag fun t => Z t.swap) := by
  rw [← rk_reindex (.prodComm T T')]; congr 1; ext; simp [Diagonal.mem_iff]; grind

theorem sols_tens_comm [Ranked K] (I : K.Sub T) (C : K.Sub T') (Z) : sols (I.tens C) Z = sols (C.tens I) fun t => Z t.swap := by
  rw [sols, rk_tens_comm]; simp [sols, mul_comm]

theorem Close.sols_tens [Nonempty T'] {x y : Word L T S J} (k : x.Close y V h) (c : (S ∪ J).Countable) {C : (Red V).Sub T'} (o : RedOn V Jᶜ C) {Z}
    (z : ∀ t, RedOn V Jᶜ (Z t)) : |sols ((x.low V).tens C) Z - sols ((y.low V).tens C) Z| ≤ h := by
  have m (t) := Class.inf _ o (Diagonal.mem_class fun t' => z (t, t'))
  obtain ⟨R, r, a⟩ := redOn_countable m
  obtain ⟨Φ, p, n, n', f⟩ := exists_fresh_packing L T' (c.union r)
  have q := isPacking_red (V := V) p ⟨n, n'⟩
  have (x : Word L T S J) : sols ((x.low V).tens C) Z = sols (x.low V) fun t => pack (red V Φ) (C ⊓ diag fun t' => Z (t, t')) := by
    have b := redOn_mono (x.on_low V) (Set.subset_union_left (t := R))
    rw [sols, sols, tens_inf_diag, ← pack_pi q]
    nth_rw 2 [← pack_left_red p ⟨n, n'⟩ f b]
    rw [← (q.along T).pack_inf, rk_pack_red p ⟨n, n'⟩ f (Class.inf _ (Class.left _ b) (Class.pi _ fun t => redOn_mono (a t) (by simp)))]
    simp [div_div, mul_comm]
  rw [this, this]; exact k.2 _ fun t => Class.pack _ (On.redOn (On.mono f (by grind))) (m t)

section
variable (d : Disjoint (S ∪ J) (S' ∪ J')) {x x' : Word L T S J} {y y' : Word L T' S' J'}

def mul (x : Word L T S J) (y : Word L T' S' J') : Word L (T × T') (S ∪ S') (J ∪ J') where
  sub := x.sub.tens y.sub
  low V := (x.low V).tens (y.low V)
  count := x.count + y.count
  defect V := x.defect V + y.defect V
  on := Class.tens _ (On.mono x.on (by grind)) (On.mono y.on (by grind))
  bdl := Class.tens _ x.bdl y.bdl
  on_low V := Class.tens _ (redOn_mono (x.on_low V) (by grind)) (redOn_mono (y.on_low V) (by grind))
  dist_le V := by
    rw [red_tens (On.indep x.on y.on d), tens, tens]
    grw [dist_inf_inf, dist_left, dist_right, x.dist_le, y.dist_le]; exact le_of_eq (by simp; ring)

theorem Bounded.mul (a : x.Bounded A) (b : y.Bounded A') : (mul d x y).Bounded (A + A') :=
  ⟨(abs_add_le ..).trans (add_le_add a.1 b.1), fun V => add_le_add (a.2 V) (b.2 V)⟩

theorem Size.mul (a : x.Size W l) (b : y.Size W l') : (mul d x y).Size W (l + l') := by
  refine ⟨(ht_tens x.bdl y.bdl (On.indep x.on y.on d)).trans_le ?_, fun F V m p => ?_⟩
  · have := ht_nonneg x.bdl
    have := ht_nonneg y.bdl
    grw [Flag.rk_le_top x.sub, Flag.rk_le_top y.sub, rk_top, rk_top, a.1, b.1]; exact le_of_eq (by simp; ring)
  · simpa only [Word.mul, mul_add, sum_add_distrib] using add_le_add (a.2 F V m p) (b.2 F V m p)

theorem Close.mul [Nonempty T] [Nonempty T'] (a : x.Close x' V h) (b : y.Close y' V h') (c : (S ∪ J).Countable) (c' : (S' ∪ J').Countable) :
    (mul d x y).Close (mul d x' y') V (h + h') := by
  refine ⟨le_of_eq_of_le (by simp only [Word.mul]; ring_nf) ((abs_add_le ..).trans (add_le_add a.1 b.1)), fun Z z =>
    (abs_sub_le _ (sols ((x'.low V).tens (y.low V)) Z) _).trans (add_le_add ?_ ?_)⟩
  · exact a.sols_tens c (redOn_mono (y.on_low V) (by grind)) fun t => redOn_mono (z t) (by grind)
  · rw [Word.mul, sols_tens_comm, sols_tens_comm (x'.low V)]
    exact b.sols_tens c' (redOn_mono (x'.on_low V) (by grind)) fun t => redOn_mono (z _) (by grind)

end

variable [Nonempty H]

def join (x : H → Word L T S J) : Word L (H × T) S J where
  sub := .pi fun a => (x a).sub
  low V := .pi fun a => (x a).low V
  count := 𝔼 a, (x a).count
  defect V := 𝔼 a, (x a).defect V
  on := Class.pi _ fun a => (x a).on
  bdl := Class.pi _ fun a => (x a).bdl
  on_low V := Class.pi _ fun a => (x a).on_low V
  dist_le V := by
    grw [Lax.map_pi, GaussianFoundations.dist_pi, sum_le_sum fun a _ => (x a).dist_le V, ← mul_sum, ← Fintype.card_mul_expect]; exact le_of_eq (by push_cast [Fintype.card_prod]; ring)

omit [Nonempty H] in
theorem sols_pi [Ranked K] (I : H → K.Sub T) (Z) : sols (.pi I) Z = 𝔼 a, sols (I a) fun t => Z (a, t) := by
  rw [sols, show .pi I ⊓ diag Z = .pi fun a => I a ⊓ diag fun t => Z (a, t) by ext; simp [Diagonal.mem_iff, forall_and], rk_pi]
  simp [sols, Fintype.expect_eq_sum_div_card, ← sum_div, div_div, mul_comm]

variable {x y : H → Word L T S J}

theorem abs_expect_sub_le {f g : H → ℝ} (l : ∀ a, |f a - g a| ≤ h) : |𝔼 a, f a - 𝔼 a, g a| ≤ h := by
  rw [← expect_sub_distrib]; exact (abs_expect_le ..).trans (expect_le univ_nonempty fun a _ => l a)

theorem Bounded.join (b : ∀ a, (x a).Bounded A) : (join x).Bounded A :=
  ⟨(abs_expect_le ..).trans (expect_le univ_nonempty fun a _ => (b a).1), fun V => expect_le univ_nonempty fun a _ => (b a).2 V⟩

theorem Size.join (b : ∀ a, (x a).Size W l) : (join x).Size W l := by
  refine ⟨(ht_pi fun a => (x a).bdl).trans_le ((sum_le_sum fun a _ => (b a).1).trans (by simp [mul_assoc])), fun F V m p => ?_⟩
  simp only [Word.join, mul_expect, ← expect_sum_comm]; exact expect_le univ_nonempty fun a _ => (b a).2 F V m p

theorem Close.join (k : ∀ a, (x a).Close (y a) V h) : (join x).Close (join y) V h := by
  simp only [Close, Word.join, ← expect_add_distrib, sols_pi]
  exact ⟨abs_expect_sub_le fun a => (k a).1, fun X o => abs_expect_sub_le fun a => (k a).2 _ fun _ => o _⟩

variable [Nonempty T]

variable (W T H) in
theorem exists_mean (c : S.Countable ∧ J.Countable) (d : Disjoint S J) : ∃ J' : Set Site, J'.Countable ∧ Disjoint S J' ∧
    ∃ m : (H → Word L T S J) → Word L T S J', ∀ x, (∀ Z, (∀ t, On S (Z t)) → sols (m x).sub Z = 𝔼 a, sols (x a).sub Z) ∧
      (∀ A, (∀ a, (x a).Bounded A) → (m x).Bounded A) ∧ (∀ l, (∀ a, (x a).Size W l) → (m x).Size W l) ∧
      ∀ y V h (π : Equiv.Perm H), (∀ a, (x a).Close (y (π a)) V h) → (m x).Close (m y) V h := by
  obtain ⟨Φ, p, n, n', f⟩ := exists_fresh_packing L H (c.1.union c.2)
  obtain ⟨R, s, r, o⟩ := On.exists_countable_family fun _ : Unit => f
  replace o := o ()
  have o' : On Rᶜᶜ Φ := by simpa
  have N : Neutral Φ := ⟨n, n'⟩
  let e := Equiv.prodComm H T
  have on (x : H → Word L T S J) := Class.reindex _ (e := e) (join x).on
  have low (x : H → Word L T S J) (V) := Class.reindex _ (e := e) ((join x).on_low V)
  have key {K : Lin} [Ranked K] (I : H → K.Sub T) (Z) : rk ((Lin.Sub.pi I).reindex e ⊓ (diag Z).left H) / Nat.card H / Fintype.card T = 𝔼 a, sols (I a) Z := by
    refine Eq.trans ?_ (sols_pi I fun t => Z t.2)
    rw [sols, ← rk_reindex e, div_div]; congr 1
    · congr 1; ext; simp [Diagonal.mem_iff, e]
    · simp
  refine ⟨J ∪ R, c.2.union r, by grind, fun x => {
    sub := pack (packAlong T Φ) ((join x).sub.reindex e)
    low V := pack (packAlong T (red V Φ)) (((join x).low V).reindex e)
    count := (join x).count
    defect := (join x).defect
    on := Class.pack _ (Class.packAlong _ (On.mono o (by grind))) (On.mono (on x) (by grind))
    bdl := Class.pack _ (Class.packAlong _ n) (Class.reindex _ (join x).bdl)
    on_low V := Class.pack _ (Class.packAlong _ (On.redOn (On.mono o (by grind)))) (redOn_mono (low x V) (by grind))
    dist_le V := ?_ }, fun x => ⟨fun Z z => ?_, fun _ b => Bounded.join b, fun l b => ⟨?_, (Size.join b).2⟩, fun y V h π k => ⟨?_, fun Z z => ?_⟩⟩⟩
  · have a := low x V
    have b := On.redOn (V := V) (on x)
    have := (join x).dist_le V
    rw [← dist_reindex _ _ e, ← Lax.map_reindex, dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂] at this
    rw [red_pack p N f (on x), dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, ← ((isPacking_red p N).along T).pack_inf, rk_pack_red p N f a, rk_pack_red p N f b,
      rk_pack_red p N f (Class.inf _ a b)]
    push_cast [Fintype.card_prod, Nat.card_eq_fintype_card] at this ⊢; field_simp; linarith
  · have z := On.inl (T := J) (Diagonal.mem_class z)
    rw [sols, ← p.pack_left (On.indep_compl z f), ← (p.along T).pack_inf, p.rk_packAlong (On.indep_compl (Class.inf _ (on x) (Class.left _ z)) f)]
    exact key ..
  · rw [p.ht_packAlong N (Class.reindex _ (join x).bdl) (On.indep_compl (on x) f), ht_reindex _ (join x).bdl]
    grw [(Size.join b).1]; simp [mul_assoc]
  · simpa only [join, Fintype.expect_equiv π (fun a => (y (π a)).count) (fun a => (y a).count) fun _ => rfl,
      Fintype.expect_equiv π (fun a => (y (π a)).defect V) (fun a => (y a).defect V) fun _ => rfl] using (Close.join k).1
  · have a : RedOn V Rᶜ (diag Z) := redOn_mono (Diagonal.mem_class z) (by grind)
    have (x : H → Word L T S J) : sols (pack (packAlong T (red V Φ)) (((join x).low V).reindex e)) Z = 𝔼 a, sols ((x a).low V) Z := by
      rw [sols, ← pack_left_red p N o' a, ← ((isPacking_red p N).along T).pack_inf,
        rk_pack_red p N o' (Class.inf _ (redOn_mono (low x V) (Set.subset_compl_comm.1 s)) (Class.left _ a))]
      exact key ..
    rw [this, this, ← Fintype.expect_equiv π (fun a => sols ((y (π a)).low V) Z) (fun a => sols ((y a).low V) Z) fun _ => rfl]
    exact abs_expect_sub_le fun a => (k a).2 _ fun t => redOn_mono (z t) (by grind)

omit [Nonempty T] in
theorem sols_top [Ranked K] (I : K.Sub T) : (sols I fun _ => ⊤) = rk I / Fintype.card T := by rw [sols, Diagonal.top_eq, inf_top_eq]

variable (W T) in
theorem exists_pad (c : S.Countable ∧ J.Countable) (d : Disjoint S J) : ∃ J' : Set Site, J'.Countable ∧ Disjoint S J' ∧
    ∃ p : Word L T S J → Bool → Word L T S J', ∀ x, (p x true).sub = x.sub ∧ rk (p x false).sub = Fintype.card T - rk x.sub ∧ ∀ b,
      (∀ A, x.Bounded A → (p x b).Bounded A) ∧ (∀ l, x.Size W l → (p x b).Size W l) ∧ ∀ y V h, x.Close y V h → (p x b).Close (p y b) V h := by
  have : IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  obtain ⟨u, U, w, n, c', s, o⟩ := exists_neutral_label (L := L) (volume.restrict (Set.Ioc (0 : ℝ) 1)) c.1
  let f {K : Lin} [Ranked K] (X : K.Sub T) := (u (Set.Ioi (rk X / Fintype.card T))).pow T
  have rf {K : Lin} [Ranked K] (X : K.Sub T) : rk (f X) = Fintype.card T - rk X := by
    have a : rk X / Fintype.card T ≤ 1 := div_le_one_of_le₀ (by simpa using Flag.rk_le_top X) (by positivity)
    have b : 0 ≤ rk X / Fintype.card T := div_nonneg (rk_nonneg _) (by positivity)
    simp [f, u.rk_eq, w, Set.inter_comm (Set.Ioi _), Set.Ioc_inter_Ioi, a, b]; field_simp
  have df {V : L.Div} (X Y : (Red V).Sub T) : dist (red V (f X)) (red V (f Y)) ≤ |rk X - rk Y| := by
    wlog l : rk Y ≤ rk X generalizing X Y
    · rw [dist_comm, abs_sub_comm]; exact this _ _ (le_of_not_ge l)
    have : f X ≤ f Y := by simp only [f]; gcongr; exact u.mono measurableSet_Ioi (by gcongr)
    grw [Spec.dist_le, GaussianFoundations.dist_of_le this, rf, rf, ← le_abs_self]; linarith
  refine ⟨J ∪ U, c.2.union c', d.union_right s, fun x b => {
    sub := cond b x.sub (f x.sub)
    low V := cond b (x.low V) (red V (f (x.low V)))
    count := x.count
    defect := x.defect
    on := by cases b; exacts [On.inr (On.inr (Class.pow _ (o _))), On.mono x.on (by grind)]
    bdl := by cases b; exacts [Class.pow _ (n _).1, x.bdl]
    on_low V := by cases b; exacts [On.redOn (On.inr (On.inr (Class.pow _ (o _)))), redOn_mono (x.on_low V) (by grind)]
    dist_le V := ?_ }, fun x => ⟨rfl, rf _, fun b => ⟨fun _ => id, fun l k => ⟨le_trans ?_ k.1, k.2⟩, fun y V h k => ⟨k.1, fun Z z => ?_⟩⟩⟩⟩ <;> cases b
  · exact le_of_eq_of_le (by simp [f]) (((df ..).trans (abs_rk_sub_le ..)).trans (x.dist_le V))
  · exact x.dist_le V
  · exact (Neutral.pow (n _)).2.trans_le (ht_nonneg x.bdl)
  · rfl
  · refine le_trans ?_ (k.2 _ fun _ => Class.top _)
    simp only [sols, Diagonal.top_eq, inf_top_eq, ← sub_div, abs_div, cond]; gcongr ?_ / _
    grw [abs_rk_sub_le, dist_inf_inf, df]; simp
  · exact k.2 _ fun t => redOn_mono (z t) (by grind)

end RankTwoForms.Planes.Letters.Word
