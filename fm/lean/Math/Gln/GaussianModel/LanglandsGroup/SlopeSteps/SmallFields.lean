import Gln.GaussianModel.LanglandsGroup.SlopeSteps.Basic
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Curve.CountableClosure
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.NeutralAutomorphism

namespace LanglandsGroupTheory.Steps
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Filter Topology
open SteinbergRankThree (SmallField)
open SteinbergRankThree.Constants.Small (turnEmb bundle_neutralAut_iff ht_turn)
open RankTwoForms (finitary)

variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ] {X Y' Y : L.Sub ι} {a b ε : ℝ}

theorem exists_lt_ht (Y : L.Sub ι) (e : 0 < ε) : ∃ δ > 0, ∀ X, dist X Y < δ → Bdl X → ht Y - ε < ht X := by
  obtain ⟨δ, p, h⟩ := Metric.isOpen_iff.1 (Degrees.closed (L := L) (ι := ι) (ht Y - ε)).isOpen_compl Y fun h => by linarith [h.2]
  exact ⟨δ, p, fun X d x => not_le.1 fun l => h d ⟨x, l⟩⟩

theorem excess_step_le₄ (h : IsSubbundlePair Y' Y) (x : Bdl X) (l' : Y' ≤ X) (l : X ≤ Y) (a b : ℝ) :
    (a - b) * exc X (step Y' Y b) ≤ ht X - ht (step Y' Y a) + a * (rk X - rk (step Y' Y a)) := by
  have t := bundle_step h b
  have h₁ := slopesLe_zero.1 (slopesLe_step h b) _ (Bdl.sup x t) le_sup_right (sup_le l (step_le h b))
  have h₂ := le_h0 h (Bdl.inf x t) (le_inf l' (le_step h b)) (inf_le_left.trans l) (-a)
  rw [h0_step h] at h₂
  rw [← exc] at h₁
  linear_combination h₁ + h₂ + ht_sup_add_inf x t + a * excess_eq_rank_sub_rank_inf₂ X (step Y' Y b)

theorem near_step (h : IsSubbundlePair Y' Y) (a : ℝ) (e : 0 < ε) : ∃ δ > 0, ∀ X, Bdl X → exc Y' X < δ → exc X Y < δ →
    |rk X - rk (step Y' Y a)| < δ → ht X < ht (step Y' Y a) + δ → dist X (step Y' Y a) < ε := by
  obtain ⟨b, near, (l : b < a)⟩ := ((Metric.tendsto_nhds.1 ((tendsto_step h a).mono_left (nhdsWithin_mono a Set.Iio_subset_Iic_self)) (ε / 8)
    (by positivity)).and self_mem_nhdsWithin).exists
  have gap := sub_pos.2 l
  have η : 0 < (a - b) * ε / 24 := by positivity
  obtain ⟨r', p', low⟩ := exists_lt_ht Y' η
  obtain ⟨r, p, high⟩ := exists_lt_ht Y η
  obtain ⟨t, t0, small⟩ := exists_pos_mul_lt η (1 + 2 * |a|)
  refine ⟨min (min r' r) (min t (ε / 8)), by positivity, fun X x u v k c => ?_⟩
  rw [← sub_lt_iff_lt_add'] at c
  simp only [lt_min_iff] at u v k c
  have s := Bdl.sup x h.1
  have h₁ := excess_step_le₄ h (Bdl.inf s h.2) (le_inf le_sup_right h.3) inf_le_right a b
  have h₂ := low (X ⊓ Y') (by rw [dist_of_le inf_le_right, inf_comm, ← excess_eq_rank_sub_rank_inf₂]; exact u.1.1) (Bdl.inf x h.1)
  have h₃ := high (X ⊔ Y' ⊔ Y) (by rw [sup_assoc, sup_eq_right.2 h.3, dist_comm, dist_of_le le_sup_right]; exact v.1.2) (Bdl.sup s h.2)
  have h₄ := ht_sup_add_inf s h.2
  have h₅ : exc X ((X ⊔ Y') ⊓ Y) ≤ exc X Y := (excess_inf_le₂ ..).trans (by rw [excess_eq_zero₂.2 le_sup_left, zero_add])
  have h₆ : exc ((X ⊔ Y') ⊓ Y) X ≤ exc Y' X := (excess_mono₃ inf_le_left le_rfl).trans ((excess_sup_le₂ ..).trans (by simp))
  generalize (X ⊔ Y') ⊓ Y = X' at *
  generalize step Y' Y a = S at *
  generalize step Y' Y b = T at *
  have h₇ : a * (rk X' - rk S) ≤ |a| * (2 * t) := (le_abs_self _).trans <| (abs_mul ..).trans_le <| mul_le_mul_of_nonneg_left
    (abs_le.2 (by constructor <;> linarith [rk_le_rk_add_excess X X', rk_le_rk_add_excess X' X, abs_lt.1 k.2.1, u.2.1, v.2.1])) (abs_nonneg a)
  have h₈ : exc X' T ≤ ε / 8 := le_of_mul_le_mul_left (by linarith [ht_sup_add_inf x h.1, c.2.1]) gap
  rw [dist_eq_two_mul_excess]
  linarith [excess_triangle₄ X X' S, excess_triangle₄ X' T S, excess_le_dist₂ T S, abs_lt.1 k.2.2, v.2.2]

variable [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z}

section
variable {P : SmallField N → L.Sub ι → Prop} (copy : ∀ 𝔽 g A, P 𝔽 A → P 𝔽 (perm g A)) (h : ∀ A, N.field A → finitary A → ∀ᶠ 𝔽 in atTop, P 𝔽 A)
include copy h

theorem eventually_dense (𝔼 : SmallField N) : ∀ᶠ 𝔽 in atTop, ∀ A, 𝔼.field A → ∀ ε > 0, ∃ A', P 𝔽 A' ∧ dist A A' < ε := by
  obtain ⟨D, count, le, fin, dense⟩ := 𝔼.isPart.exists_dense
  filter_upwards [(eventually_countable_ball (count ι)).2 fun A a => h A (𝔼.le (le a)) (fin a)] with 𝔽 all A a ε e
  obtain ⟨g, A', a', d⟩ := dense a ε e
  exact ⟨_, copy _ g _ (all A' a'), d⟩

theorem frequently_dense : ∃ᶠ 𝔽 in atTop, ∀ A, 𝔽.field A → ∀ ε > 0, ∃ A', P 𝔽 A' ∧ dist A A' < ε := by
  choose next spec using fun 𝔼 => eventually_atTop.1 ((eventually_ge_atTop 𝔼).and (eventually_dense copy h 𝔼))
  refine frequently_atTop.2 fun 𝔼 => ?_
  let 𝔽 (n : ℕ) : SmallField N := n.rec 𝔼 fun _ => next
  have m : Monotone 𝔽 := monotone_nat_of_le_succ fun n => (spec _ _ le_rfl).1
  have up n : 𝔽 n ≤ .ofChain m := le_iSup (fun n => (𝔽 n).field) n
  refine ⟨.ofChain m, up 0, fun A a ε e => ?_⟩
  obtain ⟨n, B, b, d⟩ := (SmallField.eventually_near m a (half_pos e)).exists
  obtain ⟨A', p, d'⟩ := (spec _ _ (up (n + 1))).2 B b _ (half_pos e)
  exact ⟨A', p, by linarith [dist_triangle A B A']⟩

end

omit [Integers.Large L] in
theorem turn_eq {T} (p : IsPacking T) (i : Indep X T) : turn T X = X := (Maass.turnEmb_apply p).symm.trans (Maass.turnEmb_of_indep p i)

theorem exists_turn {R : Set Site} (r : R.Finite) {α : Type} [Countable α] (X : α → L.Sub ι) :
    ∃ T, Neutral T ∧ On Rᶜ T ∧ IsPacking T ∧ ∀ i, finitary (turn T (X i)) := by
  obtain ⟨t, -, new⟩ := Site.exists_new Unit r.countable
  obtain ⟨T, n, away, p, on⟩ := RankTwoForms.exists_merge X r.countable (new ())
  exact ⟨T, n, away, p, fun i => ⟨_, r.insert _, on i⟩⟩

theorem exists_turn_indep {B : L.Sub κ} {S : L.Sub ι} (fin : finitary B) (i : Indep S B) {α : Type} [Countable α] (X : α → L.Sub ι) :
    ∃ T, Neutral T ∧ IsPacking T ∧ turn T B = B ∧ Indep (turn T S) (turn T B) ∧ ∀ i, finitary (turn T (X i)) := by
  obtain ⟨R, r, o⟩ := fin
  obtain ⟨U, u, off⟩ := i
  replace o := On.inter o off
  obtain ⟨T, n, away, p, fin⟩ := exists_turn (r.inter_of_left Uᶜ) X
  have fix := turn_eq p (On.indep_compl o away)
  exact ⟨T, n, p, fix, fix.symm ▸ (On.indep_compl o (Class.turn _ away (On.mono u fun _ a b => b.2 a))).symm, fin⟩

theorem eventually_mem (m : N.field X) : finitary X → ∀ᶠ 𝔽 : SmallField N in atTop, 𝔽.field X :=
  fun ⟨_, s, o⟩ => SmallField.eventually_mem m s o

variable (N) in
theorem frequently_hasSteps : ∃ᶠ 𝔽 : SmallField N in atTop, 𝔽.field.toClass.HasSteps := by
  let Q (q : ℚ × ℚ × ℚ) (F : SubField L) (A : L.Sub (Unit ⊕ Unit)) :=
    ∃ X, F X ∧ Bdl X ∧ exc (A.map .fst) X < q.1 ∧ exc X (A.map .snd) < q.1 ∧ |rk X - q.2.1| < q.1 ∧ ht X < q.2.2
  have copy {q F A} g : Q q F A → Q q F (perm g A) := fun ⟨X, x, b, h⟩ =>
    ⟨perm g X, F.perm_mem g x, by simpa, by simpa only [← Hom.map_map, Emb.excess_hom_eq, Emb.rk_eq, ht_perm g b] using h⟩
  refine (frequently_dense (P := fun (𝔽 : SmallField N) A => ∀ q, Q q N.field A → Q q 𝔽.field A)
    (fun 𝔽 g A h q k => copy g (h q (by simpa [← perm_mul] using copy g⁻¹ k))) ?_).mono fun 𝔽 dense => ?_
  · rintro A - ⟨R, r, o⟩
    refine eventually_countable_forall.2 fun q => eventually_imp_distrib_left.2 fun ⟨X, x, b, h⟩ => ?_
    obtain ⟨T, n, away, p, fin⟩ := exists_turn r fun _ : Unit => X
    have fix (f : Mat (Unit ⊕ Unit) Unit) : turnEmb p (A.map f) = A.map f := turn_eq p (On.indep_compl (Class.map _ o) away)
    filter_upwards [eventually_mem (N.act.turn_mem n x) (fin ())] with 𝔽 m
    refine ⟨turnEmb p X, m, (bundle_neutralAut_iff p n).2 b, ?_⟩
    rw [← fix .fst, ← fix .snd, Emb.excess_hom_eq, Emb.excess_hom_eq, Emb.rk_eq, show ht (turnEmb p X) = _ from ht_turn p n b]
    exact h
  refine Class.Ample.hasSteps (Q := (𝔽.field ⊓ constants L).toClass) ⟨SubField.copious _, fun ι _ _ => ?_⟩ (fun _ _ _ h => h.2) (fun _ _ _ h => h.1)
    𝔽.field.copious fun Y' Y y' y h a => ?_
  · obtain ⟨Φ, h⟩ := 𝔽.packings ι
    exact ⟨Φ, by tauto⟩
  refine (𝔽.field.closed _).closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_)
  obtain ⟨δ, p, near⟩ := near_step h a e
  obtain ⟨t, t0, small⟩ := exists_rat_btwn (half_pos p)
  obtain ⟨r, rank⟩ := exists_rat_near (rk (step Y' Y a)) t0
  obtain ⟨c, lo, hi⟩ := exists_rat_btwn (lt_add_of_pos_right (ht (step Y' Y a)) p)
  obtain ⟨A, all, d⟩ := dense _ (𝔽.field.toClass.prod y' y) t t0
  have d₁ := (dist_map_le .fst _ _).trans_lt d; have d₂ := (dist_map_le .snd _ _).trans_lt d
  simp only [Lin.Sub.map_fst_prod, Lin.Sub.map_snd_prod, dist_eq_excess_add_excess] at d₁ d₂
  obtain ⟨X, x, b, u, v, k, l⟩ := all (t, r, c) ⟨_, hasSteps N h (𝔽.le y') (𝔽.le y) a, bundle_step h a,
    (excess_mono₃ le_rfl (le_step h a)).trans_lt (by linarith [exc_nonneg Y' (A.map .fst)]),
    (excess_mono₃ (step_le h a) le_rfl).trans_lt (by linarith [exc_nonneg (A.map .snd) Y]), rank, lo⟩
  refine ⟨X, x, dist_comm X _ ▸ near X b ?_ ?_ ?_ (l.trans hi)⟩
  · linarith [excess_triangle₄ Y' (A.map .fst) X, exc_nonneg (A.map .fst) Y']
  · linarith [excess_triangle₄ X (A.map .snd) Y, exc_nonneg Y (A.map .snd)]
  · rw [abs_lt] at *; constructor <;> linarith

end LanglandsGroupTheory.Steps
