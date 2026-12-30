import Gln.GaussianModel.MaassForms.Variety.Hull.Minimiser
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Hulls Finset

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {N A A' M B K K' X Y P J : Ω.Sub Unit} {Λ t : ℝ} {R S : Set Site}

theorem excess_inf_eq_mul_rk₂ (n : On S N) (a : On S A) (m : On Sᶜ M) : exc (N ⊓ M) A = exc N A * rk M := by
  simpa using excess_inf_sup_of_on_compl₂ n a m (Class.bot _)

theorem kernel_inf_sup (n : On S N) (a : On S A) (m : On Sᶜ M) (b : On Sᶜ B) : N ⊓ M ⊓ (A ⊔ B) = N ⊓ A ⊓ M ⊔ N ⊓ (M ⊓ B) := by
  refine (eq_of_le_of_rk_le (sup_le (le_inf (by gcongr; simp) (le_sup_of_le_left (by order))) (le_inf (by gcongr; simp) (le_sup_of_le_right (by order)))) ?_).symm
  have e := excess_inf_sup_of_on_compl₂ n a m b
  have s := rk_sup_add_inf (N ⊓ A ⊓ M) (N ⊓ (M ⊓ B))
  have u := Class.inf _ n a
  have v := Class.inf _ m b
  rw [show N ⊓ A ⊓ M ⊓ (N ⊓ (M ⊓ B)) = N ⊓ A ⊓ (M ⊓ B) by ext; simp; tauto, (On.indep_compl u v).rk_inf, (On.indep_compl u m).rk_inf,
    (On.indep_compl n v).rk_inf] at s
  simp only [excess_eq_rank_sub_rank_inf₂, (On.indep_compl n m).rk_inf] at e
  linarith

theorem excess_kernel_inf_sup (n : On S N) (a : On S A) (a' : On S A') (m : On Sᶜ M) (b : On Sᶜ B) :
    exc (N ⊓ M ⊓ (A ⊔ B)) (A' ⊔ B) = exc (N ⊓ A) A' * exc M B := by
  have l : N ⊓ (M ⊓ B) ≤ A' ⊔ B := by order
  rw [kernel_inf_sup n a m b, excess_sup_eq_add₅, excess_eq_zero₂.2 l, sup_eq_left.2 l, zero_add, excess_inf_sup_of_on_compl₂ (Class.inf _ n a) a' m b]

theorem Hulls.dist_inf_eq (N A A' : Ω.Sub Unit) : dist (N ⊓ A) (N ⊓ A') = exc (N ⊓ A) A' + exc (N ⊓ A') A := by
  rw [dist_eq_excess_add_excess, excess_inf_right_of_le₂ inf_le_left, excess_inf_right_of_le₂ inf_le_left]

theorem dist_kernel_inf_sup (n : On S N) (a : On S A) (a' : On S A') (m : On Sᶜ M) (b : On Sᶜ B) :
    dist (N ⊓ M ⊓ (A ⊔ B)) (N ⊓ M ⊓ (A' ⊔ B)) = dist (N ⊓ A) (N ⊓ A') * exc M B := by
  rw [dist_inf_eq, dist_inf_eq, excess_kernel_inf_sup n a a' m b, excess_kernel_inf_sup n a' a m b, add_mul]

theorem unnormalisedHull_inf_sup_le (l : 0 ≤ Λ) (kn : k N) (km : k M) (c : k K) (c' : k K') (n : On S N) (a : On S A) (o : On S K) (m : On Sᶜ M) (b : On Sᶜ B)
    (o' : On Sᶜ K') : rawHull k Λ (N ⊓ M) (A ⊔ B) ≤ exc N K * exc M K' + Λ * (exc K A * exc M B + exc N A * exc K' B) := by
  grw [rawHull_le l (k.inf (k.inf kn km) (k.sup c c')), excess_self_inf₃, excess_inf_sup_of_on_compl₂ n o m o', kernel_inf_sup n o m o', excess_sup_le₂,
    ← excess_inf_sup_of_on_compl₂ o a m b, ← excess_inf_sup_of_on_compl₂ n a o' b]
  gcongr <;> exact inf_le_right

variable [Complete Ω]

theorem exists_spectator (h : k.Rich) (c : S.Countable) (km : k M) (m : On Sᶜ M) (x : k K) :
    ∃ K' : Ω.Sub Unit, k K' ∧ (∀ R ⊆ S, On Rᶜ K → On Rᶜ K') ∧ ∀ Z, On S Z → rk (K' ⊓ Z) * rk M = rk (K ⊓ M ⊓ Z) := by
  obtain rfl | z := eq_bot_or_bot_lt M
  · exact ⟨K, x, by simp [rk_bot]⟩
  obtain ⟨T, s, t, o⟩ := On.exists_countable m
  obtain ⟨U, u, p⟩ := exists_on K
  obtain ⟨e, i, d⟩ := h.exists_cancel (Class.bot _) km z t (Class.bot _) o (c.union u)
  refine ⟨e.down K, i.down k.bot x, fun _ _ _ => by sites, fun Z q => ?_⟩
  have r := e.pos
  rw [← e.down_inf_off (by sites) (by simp [pow_unit]), e.rk_down (by sites)]
  simp only [pow_unit, excess_bot₂, rk_bot, sub_zero] at r ⊢
  rw [div_mul_cancel₀ _ r.ne', inf_right_comm]

theorem unnormalisedHull_inf_const (h : k.Rich) (l : 0 ≤ Λ) (kn : k N) (km : k M) (n : On S N) (a : On S A) (m : On Sᶜ M) :
    rawHull k Λ (N ⊓ M) A = rawHull k Λ N A * rk M := by
  apply le_antisymm
  · have i := isMinimiser kn l A
    have o := on_minimiser (k := k) l n a
    refine (rawHull_le l (k.inf km i.mem)).trans_eq ?_
    rw [excess_inf_right_of_le₂ inf_le_right, inf_comm M, excess_inf_eq_mul_rk₂ n o m, excess_inf_eq_mul_rk₂ o a m, i.eq]; ring
  refine le_unnormalisedHull_of_le (k.inf kn km) l fun K x i => ?_
  obtain ⟨T, s, c, o⟩ := On.exists_countable_family (S := S) (X := ![N, A]) (by simp [n, a])
  obtain ⟨K', x', -, e⟩ := exists_spectator h c km (by sites) x
  have p := e N (o 0)
  have q := e A (o 1)
  have r := e ⊤ (Class.top _)
  simp only [inf_eq_left.2 (i.trans inf_le_right), inf_top_eq] at p q r
  refine (mul_le_mul_of_nonneg_right (rawHull_le l x') (rk_nonneg _)).trans_eq ?_
  rw [inf_eq_left.2 (i.trans inf_le_left)] at p
  rw [excess_of_ge₂ i, (On.indep_compl n m).rk_inf, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_comm N]
  linear_combination Λ * r - p - Λ * q

theorem IsMinimiser.inf_const (i : IsMinimiser k Λ N A K) (h : k.Rich) (km : k M) (n : On S N) (a : On S A) (o : On S K) (m : On Sᶜ M) :
    IsMinimiser k Λ (N ⊓ M) A (K ⊓ M) := ⟨i.nonneg, k.inf i.source km, k.inf i.mem km, inf_le_inf_right _ i.le, by
  rw [unnormalisedHull_inf_const h i.nonneg i.source km n a m, excess_inf_eq_mul_rk₂ o a m, inf_comm K, excess_inf_right_of_le₂ inf_le_right, excess_inf_eq_mul_rk₂ n o m, i.eq]; ring⟩

theorem le_unnormalisedHull_inf_sup (h : k.Rich) (l : 0 ≤ Λ) (kn : k N) (km : k M) (n : On S N) (a : On S A) (m : On Sᶜ M) (b : On Sᶜ B) :
    rawHull k Λ N A * exc M B ≤ rawHull k Λ (N ⊓ M) (A ⊔ B) := by
  have full {t K A'} (i : IsMinimiser k t N A K) (p : t ≤ Λ) (o : On S K) (a' : On S A') (le : A ≤ A') :
      t * exc K A' * exc M B ≤ rawHull k Λ (K ⊓ M) (A' ⊔ B) := by
    have d := mul_exc_sub_unnormalisedHull_anti (k.inf i.mem km) i.nonneg (le_sup_left : A' ≤ A' ⊔ B)
    rw [unnormalisedHull_inf_const h i.nonneg i.mem km o a' m, i.unnormalisedHull_self i.nonneg le_rfl le, excess_inf_sup_of_on_compl₂ o a' m b, excess_inf_eq_mul_rk₂ o a' m] at d
    exact le_trans (by linarith) (unnormalisedHull_mono i.nonneg p le_rfl le_rfl)
  have lim := ((tendsto_const_div_atTop_nhds_zero_nat Λ).mul_const (exc N A * exc M B)).const_add (rawHull k Λ (N ⊓ M) (A ⊔ B))
  rw [zero_mul, add_zero] at lim
  refine ge_of_tendsto lim ((Filter.eventually_gt_atTop 0).mono fun j p => ?_)
  have e : j * (Λ / j) = Λ := by field_simp
  have z : 0 ≤ Λ / j := by positivity
  generalize Λ / j = δ at e z
  let K (i : ℕ) := minimiser k (i * δ) N A
  have min (i : ℕ) : IsMinimiser k (i * δ) N A (K i) := isMinimiser kn (by positivity) A
  have o (i) : On S (K i) := on_minimiser (by positivity) n a
  have le (i) : K (i + 1) ≤ K i := minimiser_mono kn kn (by positivity) (by gcongr; simp) le_rfl le_rfl
  have zero : K 0 = N := minimiser_of_le_one kn (by simp) (by simp)
  have u := unnormalisedHull_le_layers min j
  have v := sum_unnormalisedHull_pieces (K := fun i => K i ⊓ M) (m := j) (fun i _ => k.inf (min _).mem km) l (fun i _ => inf_le_inf_right _ (le i)) (A ⊔ B)
  have w : (∑ i ∈ range j, i * δ * (exc (K i) A - exc (K (i + 1)) A)) * exc M B ≤ ∑ i ∈ range j, rawHull k Λ (K i ⊓ M) (A ⊔ B ⊔ K (i + 1) ⊓ M) := by
    rw [sum_mul]
    refine sum_le_sum fun i r => ?_
    rw [← exc_sup_eq_sub_of_le (le i)]
    exact (full (min i) (by rw [← e]; gcongr; exact (mem_range.1 r).le) (o i) (Class.sup _ a (o _)) le_sup_left).trans
      (unnormalisedHull_mono l le_rfl le_rfl (by rw [sup_right_comm A _ B]; exact sup_le_sup_left inf_le_left _))
  have f := full (min j) e.le (o j) a le_rfl
  simp only [e, zero] at u v f
  nlinarith [mul_le_mul_of_nonneg_right u (exc_nonneg M B), mul_nonneg z (mul_nonneg (exc_nonneg (K j) A) (exc_nonneg M B))]

theorem unnormalisedHull_inf_sup_const (h : k.Rich) (l : 0 ≤ Λ) (kn : k N) (km : k M) (kb : k B) (n : On S N) (a : On S A) (m : On Sᶜ M) (b : On Sᶜ B) :
    rawHull k Λ (N ⊓ M) (A ⊔ B) = rawHull k Λ N A * exc M B := by
  have i := isMinimiser kn l A
  exact ((unnormalisedHull_inf_sup_le l kn km i.mem kb n a (on_minimiser l n a) m b b).trans_eq (by rw [i.eq, excess_self₃]; ring)).antisymm
    (le_unnormalisedHull_inf_sup h l kn km n a m b)

structure IsPetridis (k : SubField Ω) (R : Set Site) (t : ℝ) (N P J X : Ω.Sub Unit) : Prop where
  countable : R.Countable
  on_factor : On R P
  mem : k X
  le : X ≤ N
  off : On Rᶜ X
  min {Y : Ω.Sub Unit} : k Y → Y ≤ N → On Rᶜ Y → exc (X ⊓ P) J - t * rk X ≤ exc (Y ⊓ P) J - t * rk Y

theorem exists_isPetridis (k : SubField Ω) (l : 0 ≤ t) (c : R.Countable) (o : On R P) (N J : Ω.Sub Unit) : ∃ X, IsPetridis k R t N P J X ∧
    (∀ U, On U N → On (U ∪ R) J → On U X) ∧ ∀ Y, k Y → Y ≤ N → On Rᶜ Y → Y ⊓ P ≤ J → Y ≤ X := by
  have sup {X Y : Ω.Sub Unit} (x : On Rᶜ X) (y : On Rᶜ Y) := (On.indep_compl o x).symm.sup_inf (On.indep_compl o y).symm
  have s : Supermodular (fun X => k X ∧ X ≤ N ∧ On Rᶜ X) fun X => t * rk X - exc (X ⊓ P) J :=
    { nonempty := ⟨⊥, k.bot, bot_le, Class.bot _⟩
      sup x y := ⟨k.sup x.1 y.1, sup_le x.2.1 y.2.1, Class.sup _ x.2.2 y.2.2⟩
      inf x y := ⟨k.inf x.1 y.1, inf_le_left.trans x.2.1, Class.inf _ x.2.2 y.2.2⟩
      add_le {X Y} x y := by
        have := excess_submodular₄ (X ⊓ P) J (Y ⊓ P) J
        rw [← sup x.2.2 y.2.2, ← inf_inf_distrib_right, sup_idem, inf_idem] at this
        linear_combination this - t * rk_sup_add_inf X Y
      closed _ := ((k.closed Unit).inter ((isClosed_le continuous_id continuous_const).inter (On.closed _ Unit))).inter 
        (isClosed_le continuous_const (by fun_prop : Continuous fun X => t * rk X - exc (X ⊓ P) J))
      bounded := ⟨t, fun X _ => by nlinarith [rk_le_one X, exc_nonneg (X ⊓ P) J]⟩ }
  have g := s.greatest
  refine ⟨_, ⟨c, o, g.mem.1, g.mem.2.1, g.mem.2.2, fun a b d => by linarith [g.le ⟨a, b, d⟩]⟩, fun U n j => ?_, fun Y a b d e => ?_⟩
  · obtain ⟨T, u, d, q⟩ := On.exists_countable_family (S := U ∪ R) (X := ![N, J]) (by simp [On.inl n, j])
    refine On.mono (On.inter g.mem.2.2 (s.on_greatestMax (d.union c) fun g f X x => ?_)) (by sites)
    have n : perm g N = N := On.fixed (On.inl (q 0)) f
    have j : perm g J = J := On.fixed (On.inl (q 1)) f
    refine ⟨⟨k.perm_mem g x.1, by rw [← n]; simp [x.2.1], ?_⟩, ?_⟩
    · rw [← Site.image_of_fix (S := R) fun s m => f s (.inr m), ← g.image_compl]; exact On.image x.2.2 g
    · conv_rhs => rw [← j, ← On.fixed (On.inr o) f, ← Hom.map_inf, Emb.excess_hom_eq, Emb.rk_eq]
  · refine le_sup_left.trans (g.of_le (s.sup ⟨a, b, d⟩ g.mem) ?_).le_greatestMax
    grw [sup d g.mem.2.2, excess_sup_le₂, excess_eq_zero₂.2 e, zero_add]
    gcongr; exact le_sup_right

theorem IsPetridis.exc_le_petridis (p : IsPetridis k R t N P J X) (h : k.Rich) (sub : R ⊆ S) (x : On S X) (j : On S J) (km : k M) (m : On Sᶜ M)
    (y : k Y) (i : On Rᶜ Y) : exc (X ⊓ M ⊓ P) (J ⊔ Y ⊓ P) ≤ t * exc (X ⊓ M) Y := by
  have d := p.off
  have o := On.mono p.on_factor sub
  wlog l : Y ≤ X ⊓ M generalizing Y
  · have := this (Y := X ⊓ M ⊓ Y) (k.inf (k.inf p.mem km) y) (by sites) inf_le_left
    rw [excess_self_inf₃] at this
    exact le_trans (by gcongr; exact inf_le_right) this
  obtain ⟨T, s, c, q⟩ := On.exists_countable_family (S := S) (X := ![X, J]) (by simp [x, j])
  obtain ⟨K, z, off, e⟩ := exists_spectator h (c.union p.countable) km (by sites) y
  simp only [inf_eq_left.2 (l.trans inf_le_right)] at e
  have x' : On (T ∪ R) X := On.inl (q 0)
  have r := p.min (k.inf z p.mem) (inf_le_right.trans p.le) (Class.inf _ (off R Set.subset_union_right i) d)
  have e₁ := e X x'
  have e₂ := e (X ⊓ P) (Class.inf _ x' (On.inr p.on_factor))
  have e₃ := e (X ⊓ P ⊓ J) (Class.inf _ (Class.inf _ x' (On.inr p.on_factor)) (On.inl (q 1)))
  simp only [← inf_assoc, inf_eq_left.2 (l.trans inf_le_left)] at e₁ e₂ e₃
  rw [exc_sup_eq_sub_of_le (inf_le_inf_right P l), inf_right_comm X, excess_inf_eq_mul_rk₂ (Class.inf _ x o) j m, excess_of_ge₂ l, (On.indep_compl x m).rk_inf, excess_eq_rank_sub_rank_inf₂ (Y ⊓ P),
    ← e₁, ← e₂, ← e₃]
  rw [excess_eq_rank_sub_rank_inf₂ (K ⊓ X ⊓ P)] at r
  linarith [mul_le_mul_of_nonneg_right r (rk_nonneg M)]

end Maass
