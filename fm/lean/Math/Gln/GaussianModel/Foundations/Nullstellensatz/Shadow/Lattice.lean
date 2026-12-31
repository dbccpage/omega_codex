import Gln.GaussianModel.Foundations.Flag.Main

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open _root_.GaussianFoundations.Flag Filter Topology Set

variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
  {P Q : α → Prop} {d d' : α → ℝ} {a b a' b' c s t v : ℝ} {X Y Z : α} {y z C E E' : Flag α}

namespace Shadow

theorem meanOn_sub_le (h : ∀ s, rk (y s ⊓ Y) - rk (y s ⊓ X) ≤ rk (z s ⊓ Y) - rk (z s ⊓ X)) :
    y.meanOn Y - y.meanOn X ≤ z.meanOn Y - z.meanOn X :=
  ((y.integrates_meanOn Y).sub (y.integrates_meanOn X)).le ((z.integrates_meanOn Y).sub (z.integrates_meanOn X)) fun s => by linarith [h s]

theorem meanOn_sub_mono (h : y ≤ z) (l : X ≤ Y) : y.meanOn Y - y.meanOn X ≤ z.meanOn Y - z.meanOn X :=
  meanOn_sub_le fun s => by linarith [rectangle (h s) l]

theorem le_meanOn_sub (l : X ≤ Y) (h : Y ≤ y s) : s * (rk Y - rk X) ≤ y.meanOn Y - y.meanOn X := by
  rw [mul_sub, ← meanOn_const, ← meanOn_const]
  refine meanOn_sub_le fun t => ?_
  rw [const_apply]; split_ifs with k
  · have := h.trans (y.antitone k); simp [this, l.trans this]
  · simpa using rk_mono (inf_le_inf_left _ l)

theorem meanOn_sub_le_mul (l : X ≤ Y) (h : ∀ t > s, y t ⊓ Y ≤ X) : y.meanOn Y - y.meanOn X ≤ s * (rk Y - rk X) := by
  rw [mul_sub, ← meanOn_const, ← meanOn_const]
  refine meanOn_sub_le fun t => ?_
  rw [const_apply]; split_ifs with k
  · linarith [rectangle (le_top (a := y t)) l]
  · simpa using rk_mono (le_inf inf_le_left (h t (not_le.1 k)))

theorem meanOn_add_le (y : Flag α) (X Y : α) : y.meanOn X + y.meanOn Y ≤ y.meanOn (X ⊔ Y) + y.meanOn (X ⊓ Y) :=
  ((y.integrates_meanOn X).add (y.integrates_meanOn Y)).le ((y.integrates_meanOn _).add (y.integrates_meanOn _)) fun s => by
    have e := rk_sup_add_inf (y s ⊓ X) (y s ⊓ Y)
    rw [← inf_inf_distrib_left] at e
    have : rk (y s ⊓ X ⊔ y s ⊓ Y) ≤ rk (y s ⊓ (X ⊔ Y)) := rk_mono le_inf_sup
    split_ifs <;> linarith [rk_sup_add_inf X Y]

theorem in_comp {φ : ℝ → ℝ} (H : y.In P) (bot : P ⊥) (top : P ⊤) (h : Score φ) : (y.comp φ h).In P := fun t => by
  rw [comp_eq_on, Flag.on]; split_ifs; exacts [bot, H _, top]

theorem le_of_second_order {D r : ℝ → ℝ} (h : ∀ s t, s ≤ t → D s - D t ≤ (t - s) * (r s - r t)) (l : s ≤ t) : D s ≤ D t := by
  have (n : ℕ) : ∀ s t, s ≤ t → D s - D t ≤ (t - s) * (r s - r t) * 2⁻¹ ^ n := by
    induction n with
    | zero => simpa using h
    | succ n ih => intro s t l; linear_combination ih s ((s + t) / 2) (by linarith) + ih ((s + t) / 2) t (by linarith)
  simpa using ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _) (this · s t l)

theorem exists_max [CompleteSpace α] (hP : IsLat P) (cl : IsClosed {X | P X}) (c : Continuous d) (bd : ∀ X, P X → d X ≤ b)
    (h : ∀ X Y, P X → P Y → d X + d Y ≤ d (X ⊔ Y) + d (X ⊓ Y)) : ∃ X, P X ∧ ∀ Z, P Z → d Z ≤ d X := by
  obtain ⟨M, m⟩ := Real.exists_isLUB (s := d '' {X | P X}) ⟨_, ⊥, hP.bot, rfl⟩ ⟨b, forall_mem_image.2 bd⟩
  have le Z (p : P Z) : d Z ≤ M := m.1 ⟨Z, p, rfl⟩
  choose Z p near using fun k : ℕ => exists_mem_image.1 ((lt_isLUB_iff m).1 (sub_lt_self M (b := 2⁻¹ ^ k) (by positivity)))
  let A (n : ℕ) : ℕ → α := n.rec Z fun _ A k => Z k ⊔ A (k + 1)
  have a n : ∀ k, P (A n k) ∧ A n k ≤ A (n + 1) k ∧ M - 2 * 2⁻¹ ^ k ≤ d (A n k) := by
    induction n with
    | zero => exact fun k => ⟨p k, le_sup_left, (near k).le.trans' (by linarith [show (0 : ℝ) ≤ 2⁻¹ ^ k by positivity])⟩
    | succ n ih =>
      intro k; obtain ⟨q, l, e⟩ := ih (k + 1)
      refine ⟨hP.sup (p k) q, sup_le_sup_left l _, show _ ≤ d (Z k ⊔ A n (k + 1)) from ?_⟩
      linear_combination h _ _ (p k) q + le _ (hP.inf (p k) q) + (near k).le + e
  choose U u using fun k => exists_tendsto (.inl (monotone_nat_of_le_succ (f := (A · k)) fun n => (a n k).2.1))
  obtain ⟨X, x⟩ := exists_tendsto (.inr (antitone_nat_of_succ_le (f := U) fun k =>
    le_of_tendsto_of_tendsto' (u _) ((u k).comp (tendsto_add_atTop_nat 1)) fun _ => le_sup_right))
  refine ⟨X, cl.mem_of_tendsto x (.of_forall fun k => cl.mem_of_tendsto (u k) (.of_forall fun n => (a n k).1)), fun Z p => (le Z p).trans ?_⟩
  simpa using le_of_tendsto_of_tendsto' (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)).const_mul 2).const_sub M)
    ((c.tendsto _).comp x) fun k => ge_of_tendsto' ((c.tendsto _).comp (u k)) fun n => (a n k).2.2

end Shadow
open Shadow

structure Supermodular (d : α → ℝ) (a b : ℝ) : Prop where
  bot : d ⊥ = 0
  add_le (X Y : α) : d X + d Y ≤ d (X ⊔ Y) + d (X ⊓ Y)
  ge {X Y : α} : X ≤ Y → a * (rk Y - rk X) ≤ d Y - d X
  le {X Y : α} : X ≤ Y → d Y - d X ≤ b * (rk Y - rk X)

theorem supermodular_meanOn (h : C.LawSupportedIn (Icc a b)) : Supermodular C.meanOn a b :=
  have h := lawSupportedIn_Icc_iff.1 h
  ⟨by simp, meanOn_add_le C, fun l => le_meanOn_sub l (by simp [h.1]), fun l => meanOn_sub_le_mul l fun t k => by simp [h.2 t k]⟩

theorem Supermodular.continuous (h : Supermodular d a b) : Continuous d :=
  (LipschitzWith.of_le_add_mul' (|a| + |b|) fun X Y => by
    have p := h.le (inf_le_left (a := X) (b := Y)); have q := h.ge (inf_le_left (a := Y) (b := X))
    rw [← excess_eq_rank_sub_rank_inf₂] at p q; rw [inf_comm] at q; rw [dist_eq_excess_add_excess]
    nlinarith [exc_nonneg X Y, exc_nonneg Y X, le_abs_self b, neg_abs_le a, abs_nonneg a, abs_nonneg b]).continuous

structure IsShadow (P : α → Prop) (d : α → ℝ) (E : Flag α) : Prop where
  mem : E.In P
  le {Z : α} : P Z → d Z ≤ E.meanOn Z
  eq (t : ℝ) : d (E t) = E.meanOn (E t)
  mean : E.mean = d ⊤

theorem Supermodular.le_of_max (h : Supermodular d a b) (l : ∀ X Y, X ≤ Y → d Y - d X ≤ d' Y - d' X) (k : s < t)
    (x : d (X ⊓ Y) - t * rk (X ⊓ Y) ≤ d X - t * rk X) (y : d' (X ⊔ Y) - s * rk (X ⊔ Y) ≤ d' Y - s * rk Y) : X ≤ Y :=
  inf_eq_left.1 <| eq_of_le_of_rk_le inf_le_left <| le_of_mul_le_mul_left
    (by linear_combination x + y + h.add_le X Y + l Y (X ⊔ Y) le_sup_right + s * rk_sup_add_inf X Y) (sub_pos.2 k)

theorem Supermodular.eq_top (h : Supermodular d a b) (k : t < a) (x : d ⊤ - t * rk (⊤ : α) ≤ d X - t * rk X) : X = ⊤ :=
  eq_of_le_of_rk_le le_top <| le_of_mul_le_mul_left (by linear_combination x + h.ge (le_top (a := X))) (sub_pos.2 k)

theorem Supermodular.eq_bot (h : Supermodular d a b) (k : b < t) (x : d ⊥ - t * rk (⊥ : α) ≤ d X - t * rk X) : X = ⊥ :=
  .symm <| eq_of_le_of_rk_le bot_le <| le_of_mul_le_mul_left (by linear_combination x + h.le (bot_le (a := X))) (sub_pos.2 k)

theorem Supermodular.lawSupportedIn_of_maximizer (h : Supermodular d a b) (hP : IsLat P) (m : ∀ t Z, P Z → d Z - t * rk Z ≤ d (E t) - t * rk (E t)) :
    E.LawSupportedIn (Icc a b) :=
  lawSupportedIn_Icc_iff.2 ⟨tendsto_nhds_unique (E.tendsto_lt a) (tendsto_const_nhds.congr'
    (eventually_nhdsWithin_of_forall fun t k => (h.eq_top k (m t _ hP.top)).symm)), fun t k => h.eq_bot k (m t _ hP.bot)⟩

theorem Supermodular.isShadow (h : Supermodular d a b) (hP : IsLat P) (p : E.In P)
    (m : ∀ t Z, P Z → d Z - t * rk Z ≤ d (E t) - t * rk (E t)) : IsShadow P d E := by
  obtain ⟨top, bot⟩ := lawSupportedIn_Icc_iff.1 (h.lawSupportedIn_of_maximizer hP m)
  have le {Z} (z : P Z) : d Z ≤ E.meanOn Z := by
    have := le_of_second_order (D := fun s => d (E s ⊓ Z) - E.meanOn (E s ⊓ Z)) (r := fun s => rk (E s ⊓ Z)) (fun s t l => by
      have k := h.add_le (E t) (E s ⊓ Z); have r := rk_sup_add_inf (E t) (E s ⊓ Z)
      rw [← inf_assoc, inf_eq_left.2 (E.antitone l)] at k r
      linear_combination k + m t _ (hP.sup (p t) (hP.inf (p s) z)) + t * r +
        le_meanOn_sub (y := E) (inf_le_inf_right Z (E.antitone l)) inf_le_left) (le_max_left a (b + 1))
    simpa [top, bot (max a (b + 1)) (by simp), h.bot] using this
  have eq t : d (E t) = E.meanOn (E t) := (le (p t)).antisymm <| by
    have := le_of_second_order (D := fun s => E.meanOn (E s) - d (E s)) (r := fun s => rk (E s)) (fun s t l => by
      linear_combination m s _ (p t) + meanOn_sub_le_mul (y := E) (s := t) (E.antitone l) fun _ k => inf_le_of_left_le (E.antitone k.le))
      (le_max_left t (b + 1))
    simpa [bot (max t (b + 1)) (by simp), h.bot] using this
  exact ⟨p, le, eq, by simpa [top] using (eq a).symm⟩

theorem Supermodular.exists_shadow [CompleteSpace α] (h : Supermodular d a b) (hP : IsLat P) (cl : IsClosed {X | P X}) :
    ∃ E, IsShadow P d E := by
  have c := h.continuous
  choose Y p m using fun t : ℝ => exists_max (d := fun X => d X - t * rk X) (b := |b - t| * rk (⊤ : α)) hP cl (by fun_prop)
    (fun X _ => le_trans (by linear_combination h.le (bot_le (a := X)) + h.bot - b * rk_bot (α := α))
      (mul_le_mul (le_abs_self (b - t)) (rk_le_top X) (rk_nonneg _) (abs_nonneg _)))
    fun X Y _ _ => by linear_combination h.add_le X Y + t * rk_sup_add_inf X Y
  have k : Tame Y := .of_bounded (antitone_iff_forall_lt.2 fun s t l =>
    h.le_of_max (fun _ _ _ => le_rfl) l (m t _ (hP.inf (p t) (p s))) (m s _ (hP.sup (p t) (p s))))
    (h.eq_top (sub_one_lt a) (m _ _ hP.top)) (h.eq_bot (lt_add_one b) (m _ _ hP.bot))
  refine ⟨reg Y k, h.isShadow hP ((near_reg k).isIn cl p) fun t Z z => ?_⟩
  exact (isClosed_le (f := fun x : ℝ × α => d Z - x.1 * rk Z) (g := fun x => d x.2 - x.1 * rk x.2) (by fun_prop) (by fun_prop)).mem_of_tendsto
    ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds (tendsto_reg k t)) (.of_forall (m · Z z))

namespace IsShadow
variable (h : IsShadow P d E)
include h

theorem max (t : ℝ) (z : P Z) : d Z - t * rk Z ≤ d (E t) - t * rk (E t) := by
  linear_combination h.le z - h.eq t + le_meanOn_sub (y := E) (inf_le_left (a := E t) (b := Z)) le_rfl +
    meanOn_sub_le_mul (y := E) (s := t) (inf_le_right (a := E t) (b := Z)) fun _ k => inf_le_inf_right _ (E.antitone k.le)

theorem lawSupportedIn_of_supermodular (hP : IsLat P) (k : Supermodular d a b) : E.LawSupportedIn (Icc a b) := k.lawSupportedIn_of_maximizer hP fun t _ => h.max t

theorem mono (h' : IsShadow P d' E') (hP : IsLat P) (k : Supermodular d a b) (l : ∀ X Y, X ≤ Y → d Y - d X ≤ d' Y - d' X) : E ≤ E' :=
  le_of_lt_steps fun s t m => k.le_of_max l m (h.max t (hP.inf (h.mem t) (h'.mem s))) (h'.max s (hP.sup (h.mem t) (h'.mem s)))

theorem integral_le (i : Integrates (fun t => d (z t) - if t ≤ 0 then d ⊤ else 0) v) (m : z.In P) : v ≤ pair E z :=
  i.le (E.integrates_pair z) fun t => by rw [h.mean]; exact sub_le_sub_right (h.le (m t)) _

theorem integral_eq (i : Integrates (fun t => d (z t) - if t ≤ 0 then d ⊤ else 0) v) (m : z.In fun Z => d Z = E.meanOn Z) : v = pair E z :=
  i.unique (E.integrates_pair z) fun t => by rw [h.mean, m t]

theorem unique (h' : IsShadow P d E') : E = E' := by
  have {E E'} (h : IsShadow P d E) (h' : IsShadow P d E') : pair E E ≤ pair E' E :=
    h'.integral_le (by simpa only [h.eq, h.mean] using E.integrates_pair E) h.mem
  exact eq_of_le_pair (by linarith [this h h', this h' h, Flag.pair_comm E E', pair_self E, pair_self E'])

theorem restrict (l : ∀ Z, Q Z → P Z) (m : E.In Q) : IsShadow Q d E := ⟨m, fun z => h.le (l _ z), h.eq, h.mean⟩

theorem shift (c : ℝ) : IsShadow P (fun Z => d Z + c * rk Z) (E.shift c) :=
  have e Z : (E.shift c).meanOn Z = E.meanOn Z + c * rk Z := by simpa using E.pair_shift_left (ind Z) c
  ⟨h.mem.shift c, fun z => by simpa [e] using h.le z, by simp [e, h.eq], by simp [h.mean, mul_comm]⟩

theorem smul (hP : IsLat P) (bot : d ⊥ = 0) (k : 0 ≤ c) : IsShadow P (fun Z => c * d Z) (c • E) :=
  have e Z : (c • E).meanOn Z = c * E.meanOn Z := by simpa using E.pair_smul_left (ind Z) k
  ⟨h.mem.smul hP c, fun z => by rw [e]; gcongr; exact h.le z,
    fun t => by rw [e]; congr 1; exact in_comp (P := fun Z => d Z = E.meanOn Z) h.eq (by simpa) (by simp [h.mean]) _ t,
    by rw [E.mean_smul k, h.mean]⟩

theorem map {f : Flag.Map α β} (e : f.IsEmb) {P' : β → Prop} {d' : β → ℝ} (p : ∀ Y, P' Y ↔ ∃ X, P X ∧ f X = Y) (k : ∀ X, d' (f X) = d X) :
    IsShadow P' d' (E.map f) :=
  ⟨fun t => (p _).2 ⟨_, h.mem t, rfl⟩, fun z => by obtain ⟨X, x, rfl⟩ := (p _).1 z; rw [k, e.meanOn]; exact h.le x,
    by simp [k, e.meanOn, h.eq], by rw [e.mean, h.mean, ← k, f.top]⟩

end IsShadow

theorem IsShadow.of_map {f : Flag.Map α β} (e : f.IsEmb) {P' : β → Prop} {d' : β → ℝ} (h : IsShadow P' d' (E.map f))
    (p : ∀ X, P' (f X) ↔ P X) (k : ∀ X, d' (f X) = d X) : IsShadow P d E :=
  ⟨fun t => (p _).1 (h.mem t), fun z => by simpa [k, e.meanOn] using h.le ((p _).2 z), by simpa [k, e.meanOn] using h.eq,
    by rw [← e.mean, h.mean, ← k, f.top]⟩

def shadowOf (P : α → Prop) (d : α → ℝ) : Flag α := Classical.epsilon (IsShadow P d)

theorem Supermodular.isShadowOf [CompleteSpace α] (h : Supermodular d a b) (hP : IsLat P) (cl : IsClosed {X | P X}) :
    IsShadow P d (shadowOf P d) := Classical.epsilon_spec (h.exists_shadow hP cl)

theorem IsShadow.shadowOf_eq (h : IsShadow P d E) : shadowOf P d = E := IsShadow.unique (Classical.epsilon_spec (p := IsShadow P d) ⟨E, h⟩) h

namespace IsShadow
variable {C' : Flag α} {φ : ℝ → ℝ} (h : IsShadow P C.meanOn E)
include h

theorem mean_eq : E.mean = C.mean := by simp [h.mean]

theorem pair_le (m : z.In P) : pair C z ≤ pair E z := h.integral_le (by simpa using C.integrates_pair z) m

theorem pair_comp (k : Score φ) : pair C (E.comp φ k) = pair E (E.comp φ k) :=
  h.integral_eq (by simpa using C.integrates_pair _) (in_comp (P := fun Z => C.meanOn Z = E.meanOn Z) h.eq (by simp) (by simp [h.mean]) k)

theorem pair_self : pair C E = ‖E‖ ^ 2 := by simpa using h.pair_comp .id

theorem nearest (m : z.In P) : d2 C E ^ 2 + d2 E z ^ 2 ≤ d2 C z ^ 2 := by simp only [d2_sq]; linarith [h.pair_le m, h.pair_self]

theorem flag_mono (h' : IsShadow P C'.meanOn E') (hP : IsLat P) (k : C.LawSupportedIn (Icc a b)) (l : C ≤ C') : E ≤ E' :=
  h.mono h' hP (supermodular_meanOn k) fun _ _ => meanOn_sub_mono l

theorem flag_shift (c : ℝ) : IsShadow P (C.shift c).meanOn (E.shift c) := by
  convert h.shift c with Z; simpa using C.pair_shift_left (ind Z) c

theorem flag_smul (hP : IsLat P) (k : 0 ≤ c) : IsShadow P (c • C).meanOn (c • E) := by
  convert h.smul hP (by simp) k with Z; simpa using C.pair_smul_left (ind Z) k

theorem dist_le [CompleteSpace α] (h' : IsShadow P C'.meanOn E') (hP : IsLat P) (cl : IsClosed {X | P X}) (k : C.LawSupportedIn (Icc a b))
    (k' : C'.LawSupportedIn (Icc a' b')) : dist E E' ≤ dist C C' := by
  have m : (C ⊓ C').LawSupportedIn (Icc (min a a') b) := by
    rw [lawSupportedIn_Icc_iff] at *
    exact ⟨top_unique (le_inf (k.1 ▸ C.antitone (min_le_left ..)) (k'.1 ▸ C'.antitone (min_le_right ..))), fun t l => by simp [k.2 t l]⟩
  have s := (supermodular_meanOn m).isShadowOf hP cl
  rw [dist_eq_inf, dist_eq_inf, h.mean_eq, h'.mean_eq, ← s.mean_eq]
  linarith [mean_mono (le_inf (s.flag_mono h hP m inf_le_left) (s.flag_mono h' hP m inf_le_right))]

end IsShadow

theorem IsShadow.eq_of_pair (h : IsShadow P C.meanOn E) (m : E'.In P) (le : ∀ z : Flag α, z.In P → pair C z ≤ pair E' z)
    (eq : pair C E' = pair E' E') : E' = E :=
  eq_of_le_pair (by linarith [le E h.mem, h.pair_le m, h.pair_self, Flag.pair_comm E E', Flag.pair_self E'])

theorem IsShadow.dist_half (h : IsShadow P (ind X).meanOn E) (z : P Z) : dist X (E 2⁻¹) ≤ dist X Z := by
  have := h.max 2⁻¹ z
  simp only [meanOn_ind, dist_eq_rk] at *
  linarith [rk_sup_add_inf X Z, rk_sup_add_inf X (E 2⁻¹)]

variable {J : Type*} {F : Finset J} {w lo hi : J → ℝ} {D : J → Flag α}

def mix (F : Finset J) (w : J → ℝ) (C : J → Flag α) (Z : α) : ℝ := ∑ j ∈ F, w j * (C j).meanOn Z

structure Terms (F : Finset J) (w : J → ℝ) (C : J → Flag α) (a b : J → ℝ) : Prop where
  nonneg : ∀ j ∈ F, 0 ≤ w j
  scoresIn : ∀ j ∈ F, (C j).LawSupportedIn (Icc (a j) (b j))

theorem Terms.supermodular (h : Terms F w D lo hi) : Supermodular (mix F w D) (∑ j ∈ F, w j * lo j) (∑ j ∈ F, w j * hi j) := by
  refine ⟨by simp [mix], fun X Y => ?_, fun l => ?_, fun l => ?_⟩
  all_goals
    simp only [mix, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j m => ?_
    have p := h.nonneg j m; have k := supermodular_meanOn (h.scoresIn j m)
  · linear_combination w j * k.add_le X Y
  · linear_combination w j * k.ge l
  · linear_combination w j * k.le l

theorem Terms.map (h : Terms F w D lo hi) (f : Flag.Map α β) : Terms F w (fun j => (D j).map f) lo hi :=
  ⟨h.nonneg, fun j m => (h.scoresIn j m).map f⟩

theorem Terms.subset {F' : Finset J} (h : Terms F w D lo hi) (l : F' ⊆ F) : Terms F' w D lo hi :=
  ⟨fun j m => h.nonneg j (l m), fun j m => h.scoresIn j (l m)⟩

theorem integrates_mix (F : Finset J) (w : J → ℝ) (C : J → Flag α) (z : Flag α) :
    Integrates (fun t => mix F w C (z t) - if t ≤ 0 then mix F w C ⊤ else 0) (∑ j ∈ F, w j * pair z (C j)) :=
  (Integrates.sum F fun j => ((C j).integrates_pair z).mul (w j)).congr (fun t => by split_ifs <;> simp [mix, mul_sub]) (by simp [Flag.pair_comm z])

end GaussianFoundations.Nullstellensatz
