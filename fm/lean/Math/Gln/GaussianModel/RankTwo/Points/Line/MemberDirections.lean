import Gln.GaussianModel.RankTwo.Points.Line.RegularDirections
import Gln.GaussianModel.RankTwo.GenericSurface.Entropy.Weights

noncomputable section
namespace RankTwoForms.Points.Line
open GaussianFoundations Maass Lattices Planes Filter Topology Real Finset
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} (Y : Rules W) {α : Type} {w s h γ : ℝ} {l : Leg × Leg} {B : G} {z : Qbar} {m : Member}

theorem limitEx_nonneg (P) : 0 ≤ limitEx Y P := le_ciInf fun _ => Y.ex_nonneg _

theorem limitEx_le (P) : limitEx Y P ≤ Y.ex P := ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => Y.ex_nonneg _⟩ P.α

theorem eventually_size (B) (s w : Leg) : ∃ C, ∀ᶠ ζ : ℕ in atTop, Problem.Size ⟨B, s, w, ζ⟩ (s * log ζ + C) := by
  have b : 0 < size B := two_pos.trans_le (two_le_size B)
  refine ⟨s * log (2 + size B / fldRoot (s / w)) + w * log (2 + column B 0 * fldRoot (s / w)), ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ)] with ζ l
  refine Problem.Bound.size ⟨1, size B * ζ, ⟨one_ne_zero, isIntegral_one, by simpa using isIntegral_natCast _, fun 𝔭 k p _ _ =>
    ⟨1, fun m => p.ne_one (by simp [(Ideal.eq_top_iff_one _).2 m]), by simpa [Ring.choose_natCast] using isIntegral_natCast _⟩⟩, fun σ v _ i => ?_, ?_⟩
  · grw [map_one, one_mul, norm_add_le, ← column_add]; simp
    nlinarith [abs_le_column B 0 i v, abs_le_column B 1 i v, column_nonneg B 1]
  · dsimp only
    rw [← add_assoc, ← mul_add, ← log_mul (by positivity) (by positivity)]; gcongr _ * log ?_ + _
    rw [mul_div_right_comm]; linarith

theorem exists_part (B z) {s w : Leg} (o : (w : ℝ) ≤ s) (p : 0 < h) (g : 0 < γ) : ∃ U ≥ 0, ∀ᶠ ζ : ℕ in atTop, let V := (h * w) • part W z U ζ
    Modulus W V ∧ Congruent W V h ⟨B, s, w, z⟩ ⟨B, s, w, ζ⟩ ∧ Y.defect V ⟨B, s, w, z⟩ ≤ γ := by
  have q := w.pos
  obtain ⟨U, c, u⟩ := ((congruent_part W z o p.le B).and (eventually_ge_atTop 0)).exists
  obtain ⟨l, k⟩ := Problem.exists_size ⟨B, s, w, z⟩
  refine ⟨U, u, ?_⟩
  filter_upwards [c, modulus_part W z u, (((tendsto_divisorDegree_part W z U).const_mul_atTop (mul_pos p q)).atTop_mul_const g).eventually_ge_atTop (Y.C * l)] with ζ c m big
  have m := m.smul (mul_pos p q)
  exact ⟨m, c, le_of_mul_le_mul_left ((Y.mul_defect_le m k).trans (by simpa)) m.pos⟩

theorem tendsto_limitEx (B z) {s w : Leg} (o : (w : ℝ) ≤ s) : Tendsto (fun ζ : ℕ => Y.ex ⟨B, s, w, ζ⟩) atTop (𝓝 (limitEx Y ⟨B, s, w, z⟩)) := by
  refine tendsto_order.2 ⟨fun _ l => .of_forall fun ζ => l.trans_le (limitEx_le Y ⟨B, s, w, ζ⟩), fun a l => ?_⟩
  obtain ⟨y, l⟩ := exists_lt_of_ciInf_lt l
  obtain ⟨h, p, l⟩ := exists_pos_mul_lt (sub_pos.2 l) (Y.C + 1)
  obtain ⟨U, -, k⟩ := exists_part Y B y o p p
  filter_upwards [k] with ζ ⟨m, c, d⟩
  linarith [Y.local_le m c, Y.defect_nonneg ((h * w) • part W y U ζ) ⟨B, s, w, ζ⟩]

theorem Fits.second (f : Fits l w s m) : 0 < m.scale 1 * l.2 := f.pos.trans_le f.least

theorem Fits.legs (f : Fits l w s m) : ((m.leg 1 * l.2 : Leg) : ℝ) ≤ (m.leg 0 * l.1 : Leg) := by simpa using f.ordered

theorem Fits.le (f : Fits l w s m) : w ≤ s := f.least.trans (f.ordered.trans f.greatest)

theorem fits_one (o : (l.2 : ℝ) ≤ l.1) : Fits l l.2 l.1 1 := ⟨l.2.pos, by simp, by simpa using o, by simp⟩

theorem Fits.near (f : Fits l w s m) (B) (ζ : ℕ) : Near 0 (m.problem (onLine B l ζ)) (m.problem (direction B l ζ)) := by
  simpa [Member.problem, mul_assoc, onLine] using Near.upper_nat (B := m.g * B) (α := 0) f.legs ζ

theorem member_onLine (f : Fits l w s m) (B) (ζ : ℕ) : Y.member (onLine B l ζ) m = Y.member (direction B l ζ) m := Y.val_eq (f.near B ζ)

theorem tendsto_ex (f : Fits l w s m) (B z) :
    Tendsto (fun ζ => Y.ex (m.problem (onLine B l ζ))) atTop (𝓝 (limitEx Y (m.problem (direction B l z)))) :=
  (tendsto_limitEx Y _ z f.legs).congr fun ζ => (Y.ex_eq (f.near B ζ)).symm

theorem regular_member (f : Fits l w s m) (p : 0 < h) (e : Y.ex (m.problem (direction B l z)) ≤ limitEx Y (m.problem (direction B l z)) + h) :
    Regular W (fun z => Y.member (direction B l z) m) (h * w) (4 * Y.C ^ 2 * √h) z := by
  have q := f.second
  have c := Y.one_le
  refine .mono (δ := 3 * Y.C * √h + √h) ?_ (mul_pos p f.pos) (mul_le_mul_of_nonneg_left f.least p.le) (by rw [← add_one_mul]; gcongr; nlinarith)
  obtain ⟨U, u, k⟩ := exists_part Y (m.g * B) z f.legs (mul_pos two_pos p) p
  simp only [Leg.coe_mul, Member.coe_leg] at k
  filter_upwards [k, distAt_meet_le W z u (mul_pos (mul_pos two_pos p) q) (sqrt_pos.2 p)] with ζ ⟨v, k, d⟩ a
  rw [← mul_assoc]
  refine (a ..).trans (add_le_add_left (le_of_sq_le_sq ((Y.dist_congruent v k).trans ?_) (by positivity)) _)
  have e : Y.ex ⟨m.g * B, m.leg 0 * l.1, m.leg 1 * l.2, z⟩ ≤ _ := e.trans (add_le_add_left (limitEx_le Y ⟨m.g * B, m.leg 0 * l.1, m.leg 1 * l.2, ζ⟩) h)
  rw [mul_pow, sq_sqrt p.le]
  linarith [Y.local_le v k, mul_le_mul_of_nonneg_right (show 4 * Y.C + 3 ≤ 9 * Y.C ^ 2 by nlinarith) p.le]

theorem card_ex_le {s w : Leg} (o : (w : ℝ) ≤ s) (p : 0 < h) {T : Finset Qbar} (bad : ∀ z ∈ T, limitEx Y ⟨B, s, w, z⟩ + h ≤ Y.ex ⟨B, s, w, z⟩) :
    #T ≤ 4 * Y.C ^ 2 * (s / w / h ^ 2) := by
  have c := Y.C_pos
  have q := w.pos
  set t := h / (2 * Y.C)
  have t0 : 0 < t := by positivity
  have half : Y.C * t = h / 2 := by unfold t; field_simp
  obtain ⟨U, k, d, u⟩ := ((T.eventually_all.2 fun z _ => congruent_part W z o t0.le B).and ((pairwise_part W (Set.injOn_id (T : Set Qbar))).and (eventually_ge_atTop 0))).exists
  obtain ⟨C, size⟩ := eventually_size B s w
  have := le_of_tendsto_of_tendsto (tendsto_finsetSum T fun z _ => ((tendsto_part W z u).const_mul (t * w)).mul
    ((tendsto_limitEx Y B z o).const_sub (Y.ex ⟨B, s, w, z⟩ - h / 2))) (((tendsto_log.const_div_atTop C).const_add (s : ℝ)).const_mul Y.C) <| by
    filter_upwards [T.eventually_all.2 k, d, size, T.eventually_all.2 fun z _ => modulus_part W z u, tendsto_log.eventually_gt_atTop 0] with ζ k d size m l
    have m z i := (m z i).smul (mul_pos t0 q)
    grw [add_div' _ _ _ l.ne', ← mul_div_assoc, ← Y.sum_defect T _ size m (d.imp fun _ _ => smul_inf_smul (by positivity)), sum_div]
    refine sum_le_sum fun z i => ?_
    rw [← mul_div_assoc, div_mul_eq_mul_div, ← smul_eq_mul (t * w), ← map_smul]
    have := (m z i).pos
    gcongr; linarith [Y.local_le (m z i) (k z i).symm, Y.defect_nonneg ((t * w) • part W z U ζ) ⟨B, s, w, z⟩]
  grw [← card_nsmul_le_sum T _ (t * w * 1 * (h / 2)) fun z i => by gcongr; linarith [bad z i]] at this
  simp only [t, nsmul_eq_mul] at this; field_simp at this ⊢; linarith

theorem exists_ex_le (f : Fits l w s m) (B) (p : 0 < h) : ∃ T : Finset Qbar, #T ≤ 4 * Y.C ^ 2 * (s / w / h ^ 2) ∧
    ∀ z ∉ T, Y.ex (m.problem (direction B l z)) ≤ limitEx Y (m.problem (direction B l z)) + h :=
  exists_finset fun _ b => (card_ex_le Y (B := m.g * B) f.legs p fun z i => le_of_not_ge (b z i)).trans <| by
    simp only [Leg.coe_mul, Member.coe_leg]
    gcongr _ * (?_ / _); exact div_le_div₀ (f.pos.le.trans f.le) f.greatest f.pos f.least

theorem isRational_member (f : Fits l w s m) (B) : IsRational W w s (4 * Y.C ^ 2) fun z => Y.member (direction B l z) m := by
  refine ⟨f.pos, f.le, by positivity, fun p _ => (exists_ex_le Y f B p).imp fun T h => ⟨h.1, fun z m => regular_member Y f p (h.2 z m)⟩, fun p => ?_⟩
  obtain ⟨C, size⟩ := eventually_size (m.g * B) (m.leg 0 * l.1) (m.leg 1 * l.2)
  simp only [Leg.coe_mul, Member.coe_leg] at size
  filter_upwards [size, eventually_le_log (Y.C * C) p] with ζ size k
  refine ⟨Y.member _ m, Y.bdl _, (dist_self _).trans_le p.le, (Y.ht_le size).trans ?_⟩
  have : Y.C * (m.scale 0 * l.1) ≤ 4 * Y.C ^ 2 * s := mul_le_mul (by nlinarith [Y.one_le]) f.greatest (f.second.le.trans f.ordered) (by positivity)
  linarith [mul_le_mul_of_nonneg_right this (log_natCast_nonneg ζ)]

variable {m : α → Member} {p : α → Equiv.Perm Site}

theorem isRational_block [Finite α] (q : 0 < w) (o : w ≤ s) (f : ∀ a, Fits l w s (m a)) (B p) :
    IsRational W w s (Nat.card α * (4 * Y.C ^ 2)) fun z => blockOf (Y.member (direction B l z)) p m := by
  have := Fintype.ofFinite α
  simpa using IsRational.sigma q o fun a => (isRational_member Y (f a) B).perm (p a)

theorem exists_regular (α : Type) [Finite α] : ∃ C > 0, ∀ {l w s h} {m : α → Member}, 0 < w → w ≤ s → (∀ a, Fits l w s (m a)) → 0 < h → h ≤ 1 → ∀ B p K,
    ∃ T : Finset Qbar, #T ≤ C * (s / w / h ^ 2) ∧ ∀ z ∉ T, (∀ a, Y.ex ((m a).problem (direction B l z)) ≤ limitEx Y ((m a).problem (direction B l z)) + h) ∧
      |rk (blockOf (Y.member (direction B l z)) p m ⊓ K) - limitRk fun z => blockOf (Y.member (direction B l z)) p m ⊓ K| ≤ C * √h := by
  classical
  have := Fintype.ofFinite α
  refine ⟨Nat.card α * (4 * Y.C ^ 2) + (9 * (Nat.card α * (4 * Y.C ^ 2)) + 8), by positivity, fun q o f k i B p K => ?_⟩
  obtain ⟨T, c, r⟩ := ((isRational_block Y q o f B p).inf_const K).exists_regular k i
  choose S d e using fun a => exists_ex_le Y (f a) B k
  refine ⟨univ.biUnion S ∪ T, ?_, fun z m => ?_⟩
  · grw [card_union_le, card_biUnion_le]; push_cast; grw [d, c]; simp; linarith
  · simp only [notMem_union, mem_biUnion, mem_univ, true_and, not_exists] at m
    exact ⟨fun a => e a z (m.1 a), (r z m.2).2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (sqrt_nonneg _))⟩

theorem on_compl_sup {T : α → Set Site} {X : α → L.Sub Unit} (d : Pairwise fun a b => Disjoint (T a) (T b)) (o : ∀ a, On (T a) (X a)) {S : Finset α} {a} (n : a ∉ S) :
    On (T a)ᶜ (S.sup X) := Class.finsetSup _ fun b m => On.compl (o b) (d (ne_of_mem_of_not_mem m n).symm)

theorem corank_sup {T : α → Set Site} {X : α → L.Sub Unit} (d : Pairwise fun a b => Disjoint (T a) (T b)) (o : ∀ a, On (T a) (X a)) {q} (r : ∀ a, 1 - rk (X a) = q)
    (S : Finset α) : 1 - rk (S.sup X) = q ^ #S := by
  induction S using Finset.cons_induction with
  | empty => simp [rk_bot]
  | cons a S n h => rw [sup_cons, (On.indep_compl (o a) (on_compl_sup d o n)).rk_sup, h, r, card_cons]; ring

theorem corank_product [Fintype α] (d : Pairwise fun a b => Disjoint (p a '' Y.sites) (p b '' Y.sites)) (P) : 1 - rk (product Y p m P) = 1 / 2 ^ Fintype.card α :=
  (corank_sup d (fun _ => On.image (Y.on _) _) (q := 1 / 2) (by norm_num [Y.rk_val]) _).trans (by simp)

theorem regular_product [Fintype α] (d : Pairwise fun a b => Disjoint (p a '' Y.sites) (p b '' Y.sites)) (q : 0 < w) (f : ∀ a, Fits l w s (m a)) (k : 0 < h)
    (e : ∀ a, Y.ex ((m a).problem (direction B l z)) ≤ limitEx Y ((m a).problem (direction B l z)) + h) :
    Regular W (fun z => product Y p m (direction B l z)) (h * w) (Fintype.card α * (8 * Y.C ^ 2) * √h / 2 ^ Fintype.card α) z := by
  filter_upwards [eventually_all.2 fun a => regular_member Y (f a) k (e a), posDiv_meet W z (mul_pos two_pos (mul_pos k q))] with ζ r v
  have o (z a) : On (p a '' Y.sites) (perm (p a) (Y.member (direction B l z) (m a))) := On.image (Y.on _) _
  unfold product Fintype.card
  induction (univ : Finset α) using Finset.cons_induction with
  | empty => simp [distAt_self v]
  | cons a S n i =>
    grw [sup_cons, sup_cons, distAt_triangle v _ (perm (p a) (Y.member (direction B l ζ) (m a)) ⊔ S.sup fun a => perm (p a) (Y.member (direction B l z) (m a))),
      distAt_sup_of_on v (o z a) (o ζ a) (on_compl_sup d (o z) n), sup_comm, sup_comm (perm _ _),
      distAt_sup_of_on v (on_compl_sup d (o z) n) (on_compl_sup d (o ζ) n) (by rw [compl_compl]; exact o ζ a),
      corank_sup d (o z) (q := 1 / 2) (by norm_num [Rules.member, Y.rk_val]), distAt_perm, r, Emb.rk_eq, show rk (Y.member _ _) = _ from Y.rk_val _, i]
    simp only [card_cons, one_div_pow]; push_cast; apply le_of_eq; ring

end RankTwoForms.Points.Line
