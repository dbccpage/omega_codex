import Gln.GaussianModel.Varieties.Pascal.OrdinaryPrimes

noncomputable section

namespace GaussianVarieties.Pascal
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Integers GaussianFoundations.Motives.Fields Filter Topology RankTwoForms.Planes Real
open Maass (Scale AllFields)
open GaussianFoundations.Motives (Qbar GalQ)
open GaussianFoundations.Sheaf (box)

def conj (σ : GalQ) (m : Mark) : Mark := (m.1.map σ, m.2)

@[simp] theorem conj_one (m) : conj 1 m = m := by obtain ⟨_ | _, _⟩ := m <;> rfl

theorem conj_mul (σ φ m) : conj (σ * φ) m = conj σ (conj φ m) := by obtain ⟨_ | _, _⟩ := m <;> rfl

theorem eventually_mem_layer (x : Qbar) : ∀ᶠ n in atTop, x ∈ layer n := let ⟨n, m⟩ := exists_mem_layer x; (eventually_ge_atTop n).mono fun _ l => layer_mono l m

theorem coe_res {n} (σ : GalQ) (x : layer n) : GalQ.res (layer n) σ x = σ x := AlgEquiv.restrictNormalHom_apply ..

theorem eventually_conj_eq (m : Mark) : ∀ᶠ n in atTop, ∀ σ φ, GalQ.res (layer n) σ = GalQ.res (layer n) φ → conj σ m = conj φ m := by
  obtain ⟨_ | x, t⟩ := m
  · simp [conj]
  exact (eventually_mem_layer x).mono fun n m σ φ e => congrArg (some ·, t) ((coe_res σ ⟨x, m⟩).symm.trans (e ▸ coe_res φ ⟨x, m⟩))

theorem finite_conj {α : Type} [Finite α] (m : α → Mark) : (Set.range fun σ a => conj σ (m a)).Finite :=
  let ⟨n, h⟩ := (eventually_all.2 fun a => eventually_conj_eq (m a)).exists
  (Set.finite_range fun g a => conj (GalQ.res_surjective (layer n) g).choose (m a)).subset <| Set.range_subset_iff.2 fun σ =>
    ⟨GalQ.res _ σ, funext fun a => h a _ _ (GalQ.res_surjective ..).choose_spec⟩

theorem eventually_conj {I : Type*} {f : Filter I} {P : I → Mark → Prop} (h : ∀ m, ∀ᶠ i in f, P i m) (m) : ∀ᶠ i in f, ∀ σ, P i (conj σ m) := by
  simpa using (finite_conj fun _ : Unit => m).eventually_all.2 fun k _ => h (k ())

theorem exists_frob {n p : ℕ} {𝔭 : Ideles.Place (layer n)} (prime : p.Prime) (m : (p : NumberField.RingOfIntegers _) ∈ 𝔭.asIdeal) : ∃ φ, IsFrob p 𝔭 (GalQ.res (layer n) φ) := by
  have := Fact.mk prime; have := 𝔭.asIdeal.finiteQuotientOfFreeOfNeBot 𝔭.ne_bot
  obtain ⟨φ, h⟩ := (GalQ.res_surjective (layer n)).exists.1 (IsArithFrobAt.exists_of_isInvariant ℤ Gal(layer n/ℚ) 𝔭.asIdeal)
  have under : .span {(p : ℤ)} = 𝔭.asIdeal.under ℤ := Ideal.IsMaximal.eq_of_le inferInstance Ideal.IsPrime.ne_top' (by simpa)
  exact ⟨φ, m, fun x => by have := h x; rwa [← under, Int.card_ideal_quot] at this⟩

theorem eventually_res (n) : ∀ᶠ σ in 𝓝 1, GalQ.res (layer n) σ = 1 :=
  eventually_of_mem ((layer n).fixingSubgroup_isOpen.mem_nhds (by simp)) fun _ => (GalQ.res_eq_one _).2

variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {α ι : Type} [Finite α] [Finite ι] (l : α → Site) (ξ : Site → ℝ) (m : α → Mark) {ε : ℝ} {K : L.Sub α}

def thick : Filter (ℝ × Nat.Primes × L.Div × GalQ) := (𝓝[>] 0).curry <| atTop.bind fun n =>
  cofinite.comap Prod.fst ⊓ 𝓟 {x | ∃ 𝔭, IsFrob x.1 𝔭 (GalQ.res (layer n) x.2.2) ∧ x.2.1 = W.splitting.part n 𝔭}

theorem eventually_thick {P : _ → Prop} : (∀ᶠ x in thick W, P x) ↔
    ∀ᶠ h in 𝓝[>] 0, ∀ᶠ n in atTop, ∀ᶠ p : Nat.Primes in cofinite, ∀ 𝔭 φ, IsFrob p 𝔭 (GalQ.res (layer n) φ) → P (h, p, W.splitting.part n 𝔭, φ) := by
  simp only [thick, eventually_curry_iff, eventually_bind, eventually_inf_principal, eventually_comap]
  congr! 6; aesop (erase AllFields.splitting_part)

def depth (x : ℝ × Nat.Primes × L.Div × GalQ) (t : ℝ) : L.Div := (x.1 * exp t * log x.2.1) • x.2.2.1

theorem log_prime_pos (p : Nat.Primes) : 0 < log p := log_pos (mod_cast p.2.one_lt)

theorem thick_pos : ∀ᶠ x in thick W, ∀ t, PosDiv (depth x t) := (eventually_thick W).2 <| eventually_mem_nhdsWithin.mono fun h (pos : 0 < h) =>
  .of_forall fun _ => .of_forall fun p _ _ f t => (part_localRing W f.mem).smul (mul_pos (mul_pos pos (exp_pos t)) (log_prime_pos p))

theorem eventually_raises_pow (x : Qbar) : ∀ᶠ n in atTop, ∀ᶠ p : Nat.Primes in cofinite, ∀ 𝔭 φ, IsFrob p 𝔭 (GalQ.res (layer n) φ) →
    ∀ j, Raises (localRing 𝔭) p j ((φ ^ j) x) x := (eventually_mem_layer x).mono fun n m => by
  filter_upwards [eventually_all.2 fun g : Gal(layer n/ℚ) => eventually_raises (g ⟨x, m⟩)] with p h 𝔭 φ f j
  induction j with
  | zero => exact ⟨(h 1 𝔭 _ f).1, 0, by simp⟩
  | succ j ih => exact .trans (by simpa only [coe_res, pow_succ', AlgEquiv.mul_apply] using h (GalQ.res _ (φ ^ j)) 𝔭 _ f) ih

theorem eventually_rel (m : Mark) : ∀ᶠ n in atTop, ∀ᶠ p : Nat.Primes in cofinite, ∀ 𝔭 φ, IsFrob p 𝔭 (GalQ.res (layer n) φ) →
    ∀ j, Option.Rel (Raises (localRing 𝔭) p j) (conj (φ ^ j) m).1 m.1 := by
  obtain ⟨_ | x, t⟩ := m
  · simp [conj]
  simpa [conj, -AlgEquiv.coe_pow] using eventually_raises_pow x

theorem thick_congruent (ξ : ℝ) (pos : 0 < ε) (m : Mark) : ∀ᶠ x in thick W, ∀ (j : ℕ) t k,
    dist (red (depth x t) (leg k (line W (ξ + t) (conj (x.2.2.2 ^ j) m)))) (red (depth x t) (leg k (line W (ξ + (t + j * log x.2.1)) m))) ≤ ε := by
  refine (thick_pos W).mp ((eventually_thick W).2 ?_)
  filter_upwards [Ioc_mem_nhdsGT (mul_pos (half_pos pos) (exp_pos ξ))] with h ⟨h0, small⟩
  refine (eventually_rel m).mono fun n r => r.mono fun p r 𝔭 φ f div j t k => ?_
  obtain ⟨g, a, b⟩ := ((eventually_along (part k) (line W (ξ + t) (conj (φ ^ j) m))).and (eventually_along _ (line W (ξ + (t + j * log p)) m))).exists
  rw [← distAt_eq (div t), a, b, distAt_perm]
  refine le_trans (le_of_eq ?_) (((part_localRing W f.mem).distAt_le _ _ (r 𝔭 φ f j) (div_pos h0 (exp_pos ξ)) (ξ + t) m.2).trans (by grw [small]; simp [field]))
  simp [depth, exp_add, add_assoc, conj, ← mul_assoc]

abbrev moved (t : ℝ) (σ : GalQ) (a : α) : L.Sub Unit := line W (ξ (l a) + t) (conj σ (m a))

theorem bundle_along {e} {X : L.Sub ι} (b : Bdl X) : Bdl (along e X) ∧ ht (along e X) = ht X := by
  obtain ⟨g, h⟩ := (eventually_along e X).exists; rw [h]; exact ⟨Invariant.bdl_perm g b, Invariant.ht_perm g b⟩

theorem ht_moved_le : ∃ C, ∀ t σ, ht (box fun a => leg (l a) (moved W l ξ m t σ a)) ≤ C * exp t := by
  have := Fintype.ofFinite α
  obtain ⟨C, h⟩ := (eventually_all.2 fun a => eventually_conj (ht_line_le (W := W)) (m a)).exists
  refine ⟨∑ a, C * exp (ξ (l a)), fun t σ => ?_⟩
  have b a := bundle_along (e := part (l a)) (bundle_line (W := W) (ξ (l a) + t) (conj σ (m a)))
  rw [box_eq, ht_reindex _ (Class.pi _ (b · |>.1)), ht_pi (b · |>.1), Finset.sum_mul]
  gcongr with a; rw [(b a).2, mul_assoc, ← exp_add]; exact h ..

theorem thick_loss (k : Neutral K) (pos : 0 < ε) : ∀ᶠ x in thick W, ∀ t σ, loss (red (depth x t)) l (moved W l ξ m t σ) K ≤ ε := by
  obtain ⟨C, ht⟩ := ht_moved_le W l ξ m
  refine (thick_pos W).mp ((eventually_thick W).2 (eventually_mem_nhdsWithin.mono fun h (h0 : 0 < h) => .of_forall fun n => ?_))
  have deg : 0 < Module.finrank ℚ (layer n) := Module.finrank_pos
  have lim : Tendsto (fun p : Nat.Primes => log p) cofinite atTop :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp (Nat.cofinite_eq_atTop ▸ Subtype.val_injective.tendsto_cofinite)
  filter_upwards [(lim.const_mul_atTop (r := h * ε / Module.finrank ℚ (layer n)) (by positivity)).eventually_ge_atTop C] with p large 𝔭 φ f div t σ
  replace k : Neutral (base K) := (along_mem (N := constants L)).2 k
  have := distAt_liouville (X := box fun a => leg (l a) (moved W l ξ m t σ a)) (div t).1 (box_mem fun _ => (bundle_along (bundle_line ..)).1) k.1
  have size : C * exp t ≤ ddeg (depth (h, p, W.splitting.part n 𝔭, φ) t) * ε := by
    grw [depth, map_smul, smul_eq_mul, large, ← le_divisorDegree_part]; exact le_of_eq (by ring)
  rw [loss_eq_dist, ← distAt_eq (div t)]; exact le_of_mul_le_mul_left (by linarith [ht t σ, k.2]) (div t).2

theorem thick_meet (k : Neutral K) (pos : 0 < ε) : ∀ᶠ x in thick W, ∀ (j : ℕ) t σ, letI A := moved W l ξ m (t + j * log x.2.1) σ
    loss (red (depth x t)) l A K + meet l A K ≤ meet l (moved W l ξ m t (x.2.2.2 ^ j * σ)) K + ε := by
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt pos (Nat.card α + 1)
  filter_upwards [thick_loss W l ξ m k d, eventually_all.2 fun a => eventually_conj (thick_congruent W (ξ (l a)) d) (m a)] with x a b j t σ
  have := (abs_le.1 ((abs_rk_sub_le _ _).trans ((dist_inf_inf _ _ _ _).trans (add_le_add (dist_box_le fun a => b a σ j t (l a)) (dist_self (red (depth x t) (base K))).le)))).1
  specialize a t (x.2.2.2 ^ j * σ)
  simp only [loss, map_box, moved, conj_mul] at a ⊢; linarith

variable [Sheaves L] [Places L] [Large L]

theorem meet_moved (k : Neutral K) (t σ) : meet l (moved W l ξ m t σ) K = meet l (fun a => line W (ξ (l a)) (m a)) K := by
  let f σ := meet l (fun a => line W (ξ (l a)) (conj σ (m a))) K
  have scale t σ : meet l (moved W l ξ m t σ) K = f σ := tendsto_nhds_unique (tendsto_finiteLine W l (ξ · + t) _ k) <| by
    simpa [Function.comp_def, exp_add, mul_assoc] using (tendsto_finiteLine W l ξ (conj σ <| m ·) k).comp (tendsto_id.const_mul_atTop (exp_pos t))
  have fin : (Set.range f).Finite := by simpa only [← Set.range_comp'] using (finite_conj m).image fun m => meet l (fun a => line W (ξ (l a)) (m a)) K
  have : ∀ᶠ x in thick W, ∀ a ∈ Set.range f, ∀ b ∈ Set.range f, b < a → ∀ σ, f σ < f (x.2.2.2 * σ) + (a - b) :=
    fin.eventually_all.2 fun a _ => fin.eventually_all.2 fun b _ => eventually_imp_distrib_left.2 fun p => (thick_meet W l ξ m k (half_pos (sub_pos.2 p))).mono fun x h σ => by
      specialize h 1 0 σ; simp only [scale, pow_one, Nat.cast_one, one_mul] at h; linarith [loss_nonneg (red (depth x 0)) l (moved W l ξ m (0 + log x.2.1) σ) K]
  obtain ⟨_, h⟩ := ((eventually_thick W).1 this).exists
  obtain ⟨n, h, same⟩ := (h.and (eventually_all.2 fun a => eventually_conj_eq (m a))).exists
  let H : Subgroup GalQ := ⟨⟨⟨{φ | ∀ σ, f (φ * σ) = f σ}, by simp +contextual [mul_assoc]⟩, by simp⟩, fun {φ} h σ => by simpa using (h (φ⁻¹ * σ)).symm⟩
  have ker φ (e : GalQ.res (layer n) φ = 1) : φ ∈ H := fun σ => by simp only [f, fun a => same a (φ * σ) σ (by simpa)]
  suffices H = ⊤ by simpa [scale, f] using this.ge (Subgroup.mem_top σ) 1
  obtain ⟨θ, s⟩ := W.splitting.exists_selects
  refine eq_top_of_frobenius ((eventually_res n).mono ker) (Motives.eventually_primes_iff.1 ?_)
  filter_upwards [h, s.above n] with p h above
  obtain ⟨v, 𝔭, frob, -⟩ := above.exists
  refine ⟨_, fun σ => ?_, s.isFrobenius (p, v)⟩
  generalize Flow.snd GalQ (θ.cls (p, v)) = φ at frob
  have le σ : f σ ≤ f (φ * σ) := le_of_not_gt fun l => by simpa using h 𝔭 φ frob _ ⟨σ, rfl⟩ _ ⟨_, rfl⟩ l σ
  have mono : Monotone fun j => f (φ ^ j * σ) := monotone_nat_of_le_succ fun j => by simpa only [pow_succ', mul_assoc] using le _
  exact (le σ).antisymm' (by simpa using (mono (orderOf_pos (GalQ.res (layer n) φ))).trans_eq (ker _ (by simp) σ))

theorem tendsto_loss (k : Neutral K) :
    Tendsto (fun x : PrimePlace L => loss (val x.2) l (fun a => line W (ξ (l a)) (m a)) K) (likely W.splitting.toPrimeDivisors) (𝓝 0) := by
  let X := box fun a => leg (l a) (line W (ξ (l a)) (m a))
  let f v := loss (val v) l (fun a => line W (ξ (l a)) (m a)) K
  have e v : f v = (dist X (base K) - dist (val v X) (val v (base K))) / 2 := loss_eq_dist ..
  have c : Continuous f := by rw [funext e]; fun_prop
  have bound v : ‖f v‖ ≤ dist X (base K) / 2 := by rw [norm_of_nonneg (loss_nonneg ..)]; exact (e v).trans_le (by gcongr; simp)
  have int V := (integrable_order V).mul_bdd c.aestronglyMeasurable (.of_forall bound)
  have z V v : 0 ≤ order V v * f v := mul_nonneg (order_nonneg ..) (loss_nonneg ..)
  refine tendsto_likely (f := (f ·.2)) (fun _ => .of_bound c.aestronglyMeasurable _ (.of_forall bound)) (fun _ => loss_nonneg ..) <| tendsto_order.2
    ⟨fun _ n => .of_forall fun _ => n.trans_le (MeasureTheory.integral_nonneg fun _ => loss_nonneg ..), fun ε pos => ?_⟩
  obtain ⟨h, small, (h0 : 0 < h)⟩ := (((eventually_thick W).1 (thick_meet W l ξ m k (half_pos pos))).and eventually_mem_nhdsWithin).exists
  obtain ⟨n, small⟩ := small.exists
  filter_upwards [small] with p small
  obtain ⟨T, mem⟩ := (Ideal.finite_factors (I := .span {(p.1 : NumberField.RingOfIntegers (layer n))}) (by simpa using p.2.ne_zero)).exists_finset
  simp only [Set.mem_ofPred, Ideal.dvd_span_singleton] at mem
  have one 𝔭 (over' : 𝔭 ∈ T) : ∫ v, order (W.splitting.part n 𝔭) v * f v ≤ ddeg (W.splitting.part n 𝔭) * (ε / 2) := by
    obtain ⟨φ, frob⟩ := exists_frob p.2 ((mem _).1 over')
    have div := (part_localRing W frob.mem).1
    have pos (j : ℕ) : 0 < h * exp (-(j * log p)) * log p := mul_pos (by positivity) (log_prime_pos p)
    have := ge_of_tendsto' (b := ddeg (W.splitting.part n 𝔭) * (dist X (base K) - ε)) ((tendsto_distAt div.1 X (base K)).comp (tendsto_nhdsWithin_iff.2 ⟨by
      simpa using ((tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const (log_prime_pos p))).const_mul h).mul_const (log p), .of_forall pos⟩)) fun j => by
        have := small 𝔭 φ frob j (-(j * log p)) 1
        simp only [meet_moved W l ξ m k, loss_eq_dist, depth, ← distAt_eq (div.smul (pos j))] at this
        simp only [moved, neg_add_cancel, add_zero, conj_one] at this
        exact mul_le_mul_of_nonneg_left (by linarith) div.2.le
    have eq v : order (W.splitting.part n 𝔭) v * dist (val v X) (val v (base K)) = order (W.splitting.part n 𝔭) v * dist X (base K) - 2 * (order (W.splitting.part n 𝔭) v * f v) := by
      rw [e]; ring
    simp only [eq, MeasureTheory.integral_sub ((integrable_order _).mul_const _) ((int _).const_mul _), MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul,
      integral_order div.1] at this
    linarith
  grw [integral_placesOver, MeasureTheory.integral_mono_ae (int _) (MeasureTheory.integrable_finsetSum T fun 𝔭 _ => int (W.splitting.part n 𝔭)),
    MeasureTheory.integral_finsetSum _ fun _ _ => int _, Finset.sum_le_sum one, ← Finset.sum_mul, ← map_sum, W.splitting.sum_part T mem, W.splitting.divisorDegree_div]
  · linarith
  filter_upwards [(MeasureTheory.ae_withDensity_iff (measurable_order _).ennreal_ofReal).1 (W.splitting.ae_exists mem)] with v above
  obtain e | pos := (order_nonneg (W.splitting.div p) v).eq_or_lt
  · rw [← e, zero_mul]; exact Finset.sum_nonneg fun _ _ => z ..
  obtain ⟨𝔭, e⟩ := above (ENNReal.ofReal_pos.2 pos).ne'
  rw [e]; exact Finset.single_le_sum (fun 𝔭 _ => z (W.splitting.part n 𝔭) v) 𝔭.2

def lines (m : ℝ × Mark) : L.Sub Unit := leg (site m.1) (line W m.1 m.2)

abbrev field : SubField L := invariants (constants L) (lines W)

abbrev shifted (t : ℝ) (σ : GalQ) (m : ℝ × Mark) : L.Sub Unit := lines W (m.1 + t, conj σ m.2)

@[simp] theorem cell_part (k s) : cell.symm (part k s) = (k, s) := cell.symm_apply_apply _

def scaleOf (k : Site) : ℝ := site.symm (cell.symm k).2

@[simp] theorem scaleOf_part (k ξ) : scaleOf (part k (site ξ)) = ξ := by simp [scaleOf]

theorem meet_shifted (m : α → ℝ × Mark) (t σ K) : letI l' a := part (l a) (site (m a).1)
    meet l (shifted W t σ <| m ·) K = meet l' (moved W l' scaleOf (m · |>.2) t σ) K := by
  rw [← meet_along fun _ => (shuffle (site.permCongr (.subRight t)) 1).toEmbedding]
  unfold moved; simp [along_perm, lines, meet_leg]

theorem sameType_shifted (t σ) : SameType ((SitedFieldEmbedding.id L).toPartialFieldEmb (constants L)) (lines W) (shifted W t σ) := fun α _ l m K k => by
  have e t σ := (meet_shifted W l m t σ K).trans (meet_moved W _ _ _ k t σ)
  simpa [shifted] using (e t σ).trans (e 0 1).symm

def carry (t σ) : Carry ((SitedFieldEmbedding.id L).toPartialFieldEmb (constants L)) (lines W) (shifted W t σ) := (sameType_shifted W t σ).nonempty.some

abbrev translate (t : ℝ) (σ : GalQ) : PartialFieldEmb (field W) L := (carry W t σ).inv

variable {W} {X : L.Sub ι} (x : field W X)

theorem translate_neutral (t σ) (h : Neutral X) : translate W t σ X = X := (carry W t σ).inv_const h

include x

theorem translate_mem (t σ) : field W (translate W t σ X) := (carry W t σ).inv_mem (fun _ _ _ => id) (fun _ => ⟨_, rfl⟩) x

theorem translate_translate (t σ s φ) : translate W t σ (translate W s φ X) = translate W (s + t) (σ * φ) X := eq_of_forall_dist_le fun ε p => by
  obtain ⟨α, _, l, m, K, k, d⟩ := exists_eval x (half_pos p)
  have a := ((carry W t σ).dist_eval (translate_mem x s φ) l (fun a => ((m a).1 + s, conj φ (m a).2)) k).trans ((carry W s φ).dist_eval x l m k)
  have b := (carry W (s + t) (σ * φ)).dist_eval x l m k
  rw [show (shifted W (s + t) (σ * φ) <| m ·) = fun a => shifted W t σ ((m a).1 + s, conj φ (m a).2) by simp only [shifted, add_assoc, conj_mul]] at b
  rw [← base.dist_eq]; exact (dist_triangle_right ..).trans ((add_le_add a.le b.le).trans (by linarith))

theorem translate_zero : translate W 0 1 X = X := ((translate W 0 1).eq_iff (translate_mem x _ _) x).1 (by rw [translate_translate x, add_zero, mul_one])

theorem exists_approx (pos : 0 < ε) : ∃ (α : Type) (_ : Finite α) (l : α → Site) (ξ : _) (m : _) (K : _), Neutral K ∧ ∀ t σ, dist (base (translate W t σ X)) (eval l (moved W l ξ m t σ) K) < ε := by
  obtain ⟨α, _, l, m, K, k, d⟩ := exists_eval x pos
  exact ⟨α, ‹_›, _, _, _, K, k, fun t σ => (dist_eval_le (fun K => dist_le_zero.2 (meet_shifted W l m t σ K)) _ K).trans_lt
    (by simpa using ((carry W t σ).dist_eval x l m k).trans_lt d)⟩

theorem tendsto_translate : Tendsto (fun z : ℝ × GalQ => translate W z.1 z.2 X) (𝓝 0 ×ˢ 𝓝 1) (𝓝 X) := Metric.tendsto_nhds.2 fun ε pos => by
  obtain ⟨α, _, l, ξ, m, K, -, near⟩ := exists_approx x (div_pos pos three_pos)
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (div_pos pos three_pos) (72 * Nat.card α)
  have d' := lt_min d one_pos
  filter_upwards [(Metric.tendsto_nhds.1 (continuous_exp.tendsto' 0 1 exp_zero) _ d').prod_mk (eventually_all.2 fun a =>
    let ⟨n, h⟩ := (eventually_conj_eq (m a)).exists; (eventually_res n).mono (q := (conj · (m a) = conj 1 (m a))) fun σ e => h σ 1 (by simpa))] with ⟨t, σ⟩ ⟨close, fix⟩
  have like j : Alike (12 * δ) (line W (ξ j + t)) (line W (ξ j + 0)) :=
    (alike_frames _ _ (SitedFieldEmbedding.id L).toPoint (fun _ _ _ _ _ _ _ => rfl) (by simp [Levels.scale_width, exp_pos]) ⟨d', by simp⟩
      (by rw [Levels.scale_width _ (exp_pos _), Levels.scale_width _ (exp_pos _), ← exp_sub, add_sub_add_left_eq_sub, sub_zero]; exact close.le)).mono (by simp)
  have a := dist_eval_le (Alike.lines l m fun j => (like j).comp _) (translate W t σ X) K
  have b := near t σ; have c := near 0 1
  unfold moved at b c; simp only [translate_zero x, conj_one] at c fix; simp only [fix] at b
  rw [← base.dist_eq]; exact (dist_triangle_right ..).trans_lt ((add_le_add a c.le).trans_lt (by linarith))

theorem exists_bdl_near_translate_ht_le (pos : 0 < ε) : ∃ C, ∀ t σ, ∃ Y, Bdl Y ∧ dist Y (translate W t σ X) ≤ ε ∧ ht Y ≤ C * exp t := by
  obtain ⟨α, _, l, ξ, m, K, k, near⟩ := exists_approx x pos
  replace k : Neutral (base K) := (along_mem (N := constants L)).2 k
  refine (ht_moved_le W l ξ m).imp fun C h t σ => ?_
  obtain ⟨g, e⟩ := (eventually_along (part none) (translate W t σ X)).exists
  have b : Bdl (box fun a => leg (l a) (moved W l ξ m t σ a)) := box_mem fun _ => (bundle_along (bundle_line ..)).1
  refine ⟨_, Invariant.bdl_perm g⁻¹ (Class.relImage _ k.1 b), ?_, ?_⟩
  · rw [← (perm g).dist_eq, perm_perm_inv, ← e, dist_comm]; exact (near t σ).le
  grw [Invariant.ht_perm _ (Class.relImage _ k.1 b), ht_relImage_le k.1 b, k.2, h, add_zero]

theorem thick_translate (pos : 0 < ε) : ∀ᶠ y in thick W, ∀ t σ, distAt (depth y t) (translate W t (y.2.2.2 * σ) X) (translate W (t + log y.2.1) σ X) ≤ ε := by
  obtain ⟨α, _, l, ξ, m, K, k, near⟩ := exists_approx x (div_pos pos three_pos)
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (div_pos pos three_pos) (Nat.card α + 4)
  have both {K} (k : Neutral K) := (thick_loss W l ξ m k d).and (thick_meet W l ξ m k d)
  have k₁ := Neutral.map (f := .fst) k; have k₂ := Neutral.comap (f := .inl) k
  filter_upwards [thick_pos W, both k₁, both k₂, eventually_all.2 fun a => eventually_conj (thick_congruent W (ξ (l a)) d) (m a)] with y div a b c t σ
  replace a := a.imp_right (· 1); replace b := b.imp_right (· 1); replace c i σ := c i σ 1
  simp only [meet_moved W l ξ m k₁, meet_moved W l ξ m k₂, ← conj_mul, pow_one, Nat.cast_one, one_mul] at a b c
  have := Exact.dist_eval_eval (k := constants L) (x := red (depth y t)) (fun _ _ _ _ f _ => red_map f) l _ _ k (c · σ t _)
  obtain ⟨g, e, e'⟩ := ((eventually_along (part none) (translate W t (y.2.2.2 * σ) X)).and (eventually_along _ (translate W (t + log y.2.1) σ X))).exists
  rw [← distAt_perm (g := g), ← e, ← e', distAt_eq (div t)]
  refine (dist_triangle4_right _ _ _ _).trans ((add_le_add_three (((red _).dist_le _ _).trans (near ..).le) (((red _).dist_le _ _).trans (near ..).le) this).trans ?_)
  linarith [a.1 t (y.2.2.2 * σ), b.1 t (y.2.2.2 * σ), a.2 t σ, b.2 t σ]

end GaussianVarieties.Pascal
