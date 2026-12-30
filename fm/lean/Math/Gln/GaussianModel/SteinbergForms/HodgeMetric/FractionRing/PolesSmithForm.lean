import Gln.GaussianModel.SteinbergForms.HodgeMetric.FractionRing.FormValuations
import Gln.GaussianModel.SteinbergForms.HodgeMetric.FractionRing.SiegelOreCondition
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Flags.Defs

noncomputable section
namespace SteinbergForms.Cover.Levels
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub Filling
open SteinbergRankThree (Bop)
open Filling.Divisor (poles)
open Flags (share)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {ι κ μ Γ : Type} [Finite ι] [Fintype κ] [Fintype μ] [Group Γ] {Y : Fibre n K}
  (T : Y.Toric Γ) (k : Fin 2) {ε Θ γ x : ℝ} {D E : Filling.Divisor n} {a y : Y.Pt → Bop K}

abbrev toward (Θ : ℝ) : Y.Vertex := T.ray 1 k (pole n k) Θ

theorem height_poles {b} (h : ∀ k, b • Wall.pole n k = .pole n k) (r w) : (T.vertex b r).height (poles n w) = ∑ k, w k * r k (pole n k) := by
  rw [Divisor.poles_apply, map_sum]; exact Finset.sum_congr rfl fun k _ => by rw [← h, T.height_single]

@[simp] theorem height_gauss (w) : Y.gauss.height (poles n w) = 0 := by simp [Divisor.poles_apply, Flags.height_single _ _ (w _), Flags.ht, Y.gauss_height]

@[simp] theorem height_toward (Θ w) : (toward T k Θ).height (poles n w) = w k * Θ := by rw [height_poles T (by simp)]; fin_cases k <;> simp

theorem gauss_le (p : 0 ≤ Θ) (D) : Y.gauss.lattice D ≤ (toward T k Θ).lattice D := T.vertex_zero ▸ (Flags.le_of_le T 1 (by simpa)).lattice D

theorem toward_le (p : 0 ≤ Θ) (D) : (toward T k Θ).lattice D ≤ twist (-(Divisor.deg D k * Θ)) (Y.gauss.lattice D) := by
  convert Flags.lattice_le_twist T (b := 1) (b' := 1) (r' := 0) (r := Pi.single k (Pi.single (pole n k) Θ)) (Pi.single k Θ) (fun j i => ?_) D using 2
  · fin_cases k <;> simp
  · rw [T.vertex_zero]
  · rw [Flags.ht_basis]; obtain rfl | h := eq_or_ne j k <;> simp [*, Pi.single_apply]; split <;> simp [p]

theorem ae_gauss (p : 0 ≤ Θ) (h : (toward T k Θ).Integral D a) : ∀ᶠ y in Y.gauss.mean.ae, (a y).lattice ≤ ball (-(Y.gauss.height D + Divisor.deg D k * Θ)) := by
  have : ⨆ i, (Pi.single (pole n k) Θ : _ → ℝ) i = Θ :=
    le_antisymm (ciSup_le fun i => by rw [Pi.single_apply]; split <;> simp [p]) (Finite.le_ciSup_of_le (pole n k) (by simp))
  filter_upwards [Y.gauss.ae_le h.le, T.ae_weight 1 (Pi.single k (Pi.single (pole n k) Θ)) Y.gauss.toList D] with y (l : _ ≤ _) e
  rw [← Bop.deep_iff, Bop.Deep, neg_neg]
  rw [e, Fintype.sum_eq_single k (by simp +contextual [Y.gauss_height])] at l
  simpa [Y.gauss_height, this] using l

variable (Y) in
theorem exists_parts (m : ℕ) (p : 0 ≤ Divisor.deg D k) : ∃ S : Finset _,
    (∀ C ∈ S, C ≤ D ∧ Y.gauss.height C = Y.gauss.height D ∧ Divisor.deg C k = (1 - 1 / n) ^ m * Divisor.deg D k) ∧
      Y.gauss.lattice D ≤ S.sup fun C => (Y.act C D 1).act (Y.gauss.lattice C) := by
  classical
  induction m generalizing D with
  | zero => exact ⟨{D}, by simp [Y.act_self (Y.gauss.lattice_le_sub _)]⟩
  | succ m ih =>
    have q : 0 ≤ Divisor.deg D k / n := by positivity
    have nn (i : Fin n) := (Finsupp.single_nonneg (i := Wall.coord k i)).2 q
    choose S h l using fun i : Fin n => ih (D := D - .single (.coord k i) (Divisor.deg D k / n)) (by simpa using div_le_self p (Nat.one_le_cast.2 (NeZero.pos n)))
    refine ⟨Finset.univ.biUnion S, fun C m => ?_, ?_⟩
    · obtain ⟨i, -, m⟩ := Finset.mem_biUnion.1 m
      obtain ⟨a, b, c⟩ := h i C m
      exact ⟨a.trans (sub_le_self _ (nn i)), by rw [b, map_sub, Flags.height_single]; simp [Flags.ht, Y.gauss_height], by rw [c]; simp; ring⟩
    refine (Y.graded.lattice_eq (k := k) (fun _ => rfl) (fun _ => q) (by simp [mul_div_cancel₀, NeZero.ne])).trans_le (Finset.sup_le fun i _ => ?_)
    rw [Y.gauss.lattice_inf_part (nn i) (sub_add_cancel ..), Flags.height_single, Flags.ht, Y.gauss_height, mul_zero, neg_zero, twist_zero, act_le_iff]
    refine (l i).trans (Finset.sup_le fun C m => act_le_iff.1 (Finset.le_sup_of_le (Finset.mem_biUnion.2 ⟨i, by simp, m⟩) ?_))
    rw [← act_comp, ← (Frames.Acts.one (sub_le_self _ (nn i))).act_mul (.one (h i C m).1), mul_one]

theorem exists_test {F M} (ha : Y.Acts E (poles n F) a) (hy : Y.Acts E (poles n F) y) (b : M ≲ Y.gauss.lattice E) (l : (Y.act E (poles n F) a).act M ≤ ball 0)
    (nn : 0 ≤ F k) (p : 0 < Θ) (g : 0 < γ) (pos : 0 < x) : ∃ c ∈ Y.forms E, (∀ᶠ y in Y.gauss.mean.ae, ((a * c) y).lattice ≤ ball (-1)) ∧
      gens ((Y.act E (poles n F) y).act M) (sub (Y.part _ (.single (.pole n k) x)) ⊔ ball (γ * Θ)) ≤
        rk (Y.frame (poles n F)) * share (toward T k Θ) ((x - F k + 3 * γ) * Θ) (y * c) := by
  have one : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (NeZero.pos n)
  obtain ⟨m, small⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 - 1 / n : ℝ)) (sub_nonneg.2 (div_le_self zero_le_one one))
    (sub_lt_self _ (by positivity))).mul_const (F k * Θ)).eventually_le_const (u := 1) (by simp)).exists
  obtain ⟨S, h, le⟩ := exists_parts Y k (D := poles n F) m (by simpa)
  replace b := b.trans_le (gauss_le T k p.le E)
  obtain ⟨c, mc, z, i, e, r⟩ := exists_source (toward T k Θ) ha hy (h · · |>.1) b
    (((le_inf (ha.act_le_sub _) l).trans (Y.gauss_lattice _).ge).trans (le.trans (Finset.sup_mono_fun fun C _ => act_mono _ (gauss_le T k p.le C))))
    ((x - F k + 2 * γ) * Θ) ((x - F k + 3 * γ) * Θ)
  refine ⟨c, mc, ?_, le_trans (gens_anti _ ?_) (gens_le_share _ ((b.act _).trans ((toward T k Θ).act_within hy)) (by nlinarith) r)⟩
  · filter_upwards [Y.gauss.ae_le e, eventually_all.2 fun C => ae_gauss T k p.le (i C)] with y (e : _ = _) i
    rw [e, ← Bop.deep_iff, Finset.sum_apply]
    exact .sum fun C _ => (Bop.deep_iff.2 (i C)).mono (by simpa [(h C C.2).2, mul_assoc] using small)
  obtain ⟨N, l, q⟩ := (((tendsto_const_div_atTop_nhds_zero_nat (n * x)).eventually_le_const g).and (eventually_gt_atTop 0)).exists
  have := T.lattice_ray_le 1 k (pole n k) (δ := x / N) p.le (by positivity) N (poles n F)
  rw [add_mul, mul_div_cancel₀ _ (by positivity), one_smul, T.vertex_zero, Y.gauss_lattice, ← mul_div_assoc] at this
  grw [level, height_toward, this, lat_le_ball, Hom.map_sup, twist_sub, twist_ball, twist_ball]
  exact sup_le_sup_left (ball_le_ball (by nlinarith)) _

theorem eventually_rk_le (A : K.Sub (κ × ι)) (Q : κ → μ → K.Sub ι) (j : κ) (e : 0 < ε) : ∀ᶠ θ in atTop, ∀ (M : K.Mod (κ × ι)) X, M ≲ ball 0 →
    M.map (.pull (j, ·)) = lat X → rk X ≤ rk ((A ⊓ .pi fun k => inter (Q k)).map (.pull (j, ·))) + exc (span M) A +
      ∑ p : κ × μ, gens (M.map (.pull (p.1, ·))) (sub (Q p.1 p.2) ⊔ ball θ) + ε := by
  let N : Option (κ × μ) → K.Mod (κ × ι) := Option.elim' (sub A) fun p => (sub (Q p.1 p.2) ⊔ ball 0).comap (.pull (p.1, ·))
  have c : core (Finset.univ.inf N) = A ⊓ .pi fun k => inter (Q k) := by ext; simp [Option.forall, N]
  filter_upwards [tendsto_neg_atTop_atBot.eventually ((tendsto_lead_atBot ((Finset.univ.inf N).map (.pull (j, ·)))).eventually_le_const (lt_add_of_pos_right _ e))]
    with θ l M X b eq
  have a := Flags.gens_le_sum .univ (twist θ <| N ·) b ((twist θ ((Finset.univ.inf N).map (.pull (j, ·)))).comap (.pull (j, ·)))
  have d : gens M (sub A) ≤ exc (span M) A := le_of_tendsto (tendsto_gens ..) (eventually_mem_nhdsWithin.mono fun t (p : 0 < t) =>
    (div_le_iff₀' p).2 (FilledFibreForms.length_le_excess p.le le_sup_right (inf_le_right.trans le_sup_left)))
  rw [gens_of_le (Y := _ ⊓ _) (inf_le_right.trans (map_le_iff.1 (by simp))), ← gens_map, eq, gens_lat, Fintype.sum_option] at a
  grw [inf_le_left (b := sub X)] at a
  rw [lead, neg_neg, Hom.map_map core, c] at l
  generalize twist θ ((Finset.univ.inf N).map (.pull (j, ·))) = Z at a l
  simp [N, ← gens_map] at a; linarith

theorem part_inf {x : Fin 2 → ℝ} (p : 0 ≤ x) (D) : (inter fun k => Y.part D (.single (.pole n k) (x k))) ≤ Y.part D (poles n x) := by
  let e (k) : Fin 2 → Fin n → NNReal := Pi.single k (Pi.single (pole n k) (x k).toNNReal)
  have := Y.graded.distrib D {e 0} (e 1)
  rw [Finset.sup_singleton, Finset.sup_singleton, show e 0 ⊔ e 1 = e 0 + e 1 by funext k; fin_cases k <;> simp [e], Divisor.mono_add] at this
  simp only [e, Divisor.mono_single, Real.coe_toNNReal _ (p _)] at this
  rw [Divisor.poles_apply, Fin.sum_univ_two, ← this]
  exact fun z m => ⟨mem_inter.1 m 0, mem_inter.1 m 1⟩

theorem exists_low {y : μ → κ → Y.Pt → Bop K} {P : κ → Filling.Divisor n} (h : ∀ m k, Y.Acts E D (y m k)) (le : ∀ k, P k ≤ D) (j) :
    ∃ (c : μ → Y.forms E) (z : ∀ k, Y.forms (P k)), (∀ k, (z k).1 =ᶠ[Y.large] ∑ m, y m k * (c m).1) ∧
      rk (((Finset.univ.sup fun m => (Lin.Map.tuple fun k => Y.act E D (y m k)).range) ⊓ .pi fun k => (Y.act (P k) D 1).range).map (.pull (j, ·))) ≤
        rk (Y.frame (P j)) * Y.gauss.rank (z j).1 := by
  classical
  set Z := ((Finset.univ.sup fun m => (Lin.Map.tuple fun k => Y.act E D (y m k)).range) ⊓ .pi fun k => (Y.act (P k) D 1).range).map (.pull (j, ·))
  obtain ⟨x, m, z, r⟩ := Y.exists_row (J := μ ⊕ κ) (M := κ) (E := P j) (D := Sum.elim (fun _ => E) P) (F := fun _ => D) (r := Pi.single (.inr j) 1)
    (c := fun k => Sum.elim (-y · k) (Pi.single k 1)) (Z := Y.frame (P j) ⊓ (Y.act (P j) D 1).preimage Z)
    (fun i => by obtain rfl | e := eq_or_ne i (.inr j); exacts [by simpa using .one le_rfl, by simpa [e] using .zero])
    (fun k => Sum.rec (h · k |>.neg) fun i => by obtain rfl | e := eq_or_ne i k; exacts [by simpa using .one (le _), by simpa [e] using .zero]) fun z ⟨a, b⟩ => by
      obtain ⟨u, ⟨s, p⟩, e⟩ := mem_map.1 (Lin.Map.mem_preimage.1 b)
      obtain ⟨c, mc, rfl⟩ := FilledFibreForms.exists_sum_eq s
      choose c _ ec using fun m => Lin.Map.mem_image.1 (mc m)
      choose w _ ew using fun k => Lin.Map.mem_image.1 (mem_pi.1 p k)
      obtain ⟨w, rfl, ew'⟩ : ∃ w' : ∀ k, Fin (Y.dim (P k)) → K.M, w' j = z ∧ ∀ k, Y.act (P k) D 1 (w' k) = Y.act (P k) D 1 (w k) :=
        ⟨Function.update w j z, by simp, fun k => by obtain rfl | ne := eq_or_ne k j; exacts [by rw [Function.update_self, ← e, ew, Mat.pull_app], by simp [ne]]⟩
      refine ⟨Sum.rec c w, ?_, fun k => ?_⟩
      · rw [Fintype.sum_eq_single (.inr j) fun i ne => by rw [Pi.single_eq_of_ne ne, Frames.act_zero]; rfl, Pi.single_eq_same]
        obtain ⟨z, -, e⟩ := Lin.Map.mem_image.1 a
        exact show Y.act (P j) (P j) 1 (w j) = w j from e ▸ congr($((Frames.Acts.one (Y := Y.toFrames) (le_refl (P j))).comp_one) z)
      rw [Fintype.sum_sum_type]
      change ∑ m, Y.act E D (-y m k) (c m) + ∑ i, Y.act (P i) D ((Pi.single k 1 : κ → _) i) (w i) = 0
      rw [Fintype.sum_eq_single k fun i ne => by simp [ne], Pi.single_eq_same, ew', ew]
      ext; simp [(h _ _).act_neg, ← ec]
  refine ⟨fun i => ⟨_, m (.inl i)⟩, fun k => ⟨_, m (.inr k)⟩, fun k => (z k).mono fun _ e => .symm (by simpa [Pi.single_apply, neg_add_eq_zero, ite_apply] using e), ?_⟩
  refine le_trans (le_trans (rk_mono fun z m => ?_) ((Y.act (P j) D 1).rk_image_le _)) (r.trans_eq (by simp [Pi.single_apply]))
  obtain ⟨u, ⟨-, p⟩, rfl⟩ := mem_map.1 m
  obtain ⟨w, a, e⟩ := Lin.Map.mem_image.1 ((Frames.Acts.one (le j)).image_frame.ge (mem_pi.1 p j))
  exact Lin.Map.mem_image.2 ⟨w, ⟨a, Lin.Map.mem_preimage.2 (by simpa only [e, Mat.pull_app] using m)⟩, by simp [e]⟩

end SteinbergForms.Cover.Levels
