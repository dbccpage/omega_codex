import Gln.GaussianModel.SteinbergForms.Cycles.Rounding.Persistence

noncomputable section

namespace SteinbergForms.Round
open CategoryTheory Cx Filter Topology Theory Set
open scoped NNReal

abbrev Above (w γ : List ℝ≥0) : Prop := List.SublistForall₂ (· ≥ ·) w γ

variable {u v w γ : List ℝ≥0} {a b β : ℝ≥0}

theorem Above.rfl : Above γ γ := refl γ
theorem Above.trans (h : Above u v) (k : Above v w) : Above u w := _root_.trans h k
theorem Above.append (h : Above v w) : ∀ u, Above (u ++ v) (u ++ w) := List.rec h fun _ _ => .cons le_rfl
theorem Above.sub (l : b ≤ β) : ∀ γ : List ℝ≥0, Above (γ.map (· - b)) (γ.map (· - β)) := List.rec .nil fun _ _ => .cons (tsub_le_tsub_left l _)
theorem above_sub : Above γ (γ.map (· - β)) := by simpa using Above.sub (b := 0) β.2 γ

theorem Above.map (h : Above w γ) (β) : Above (w.map (· - β)) (γ.map (· - β)) :=
  h.rec .nil (fun l _ => .cons (tsub_le_tsub_right l _)) fun _ => .cons_right

theorem Above.pos (h : Above w γ) (p : ∀ a ∈ γ, 0 < a) : ∀ a ∈ w, 0 < a := by
  induction h <;> simp_all; exact p.1.trans_le ‹_›

variable {σ : Type} {𝔅 : Bundles σ} [𝔅.Perfect] {F : Cx 𝔅} {t t' δ ε : ℝ} {j j' : ℤ}

namespace Theory
variable (K : Theory 𝔅)

def lowTheories (γ : List ℝ≥0) (j : ℤ) (t : ℝ) : Set (Theory 𝔅) := {L | ∃ w, Above w γ ∧ ∃ i > j, ∃ s ≥ t, (K.IteratedDerivative w).tw i s = L}

def Spanned (γ : List ℝ≥0) : Prop := ∀ j t F, ∀ ε > 0, ∃ p : Part F, p ∈ core (K.lowTheories γ j t) univ ∧ ((K.IteratedDerivative γ).tw j t).ρ (toMappingCone p.b) ≤ ε

def slack (γ : List ℝ≥0) (t : ℝ) (β : ℝ≥0) : Set (Theory 𝔅) := K.lowTheories (γ.map (· - β)) 0 (t - β)

def slow (γ : List ℝ≥0) (a : ℝ≥0) (δ : ℝ) : Set (Part F) := strict (K.slack γ 0) fun β => Covered a (K.IteratedDerivative γ) (δ + β)

def presented (γ : List ℝ≥0) (a : ℝ≥0) (F : Cx 𝔅) : Set (Part F) := {p | Hull (K.lowTheories γ (-1) 0) (K.slow γ a 0) p}

variable {K}

theorem lowComplexes_subset_of_above (h : Above w γ) (l : j ≤ j') (u : t ≤ t') : K.lowTheories w j' t' ⊆ K.lowTheories γ j t :=
  fun _ ⟨v, a, i, b, s, c, e⟩ => ⟨v, a.trans h, i, l.trans_lt b, s, u.trans c, e⟩

theorem kills_core_lowComplexes {T : Set (Part F)} (h : Above w γ) (l : j < j') (u : t ≤ t') : Kills (core (K.lowTheories γ j t) T) ((K.IteratedDerivative w).tw j' t') :=
  kills_core ⟨w, h, j', l, t', u, rfl⟩

theorem slack_mono : Monotone (K.slack γ t) := fun _ _ l => lowComplexes_subset_of_above (.sub l γ) le_rfl (by gcongr)
theorem closed_slow : Closed (K.slow (F := F) γ a δ) := closed_strict slack_mono (fun _ _ l => covered_anti (by gcongr)) fun _ => closed_covered _

variable [tame : K.Tame]

@[simp] theorem lowComplexes_tw_eq_add : (K.tw j t).lowTheories γ j' t' = K.lowTheories γ (j + j') (t + t') := Set.ext fun _ =>
  ⟨fun ⟨v, a, i, b, s, c, e⟩ => ⟨v, a, j + i, by omega, t + s, by linarith, by simpa using e⟩,
    fun ⟨v, a, i, b, s, c, e⟩ => ⟨v, a, i - j, by omega, s - t, by linarith, by simpa using e⟩⟩

theorem Spanned.tw (h : K.Spanned γ) (j t) : (K.tw j t).Spanned γ := fun i s => by simpa using h (j + i) (t + s)

theorem kills_next {T : Set (Part F)} (h : Above w γ) (l : j + 1 < j') (u : t < t') (a) : Kills (core (K.lowTheories γ j t) T) ((K.IteratedDerivative (a :: w)).tw j' t') := by
  rw [iteratedDerivative_cons, ← tw_D]
  refine kills_D ((eventually_η 1 (sub_pos.2 u)).mono fun i v => ?_) a
  constructor <;> rw [tw_tw] <;> exact kills_core_lowComplexes h (by omega) (by linarith)

variable (K) in
theorem exists_slack (γ F) (z : 0 < ε) (pos : ∀ a ∈ γ, 0 < a) :
    ∃ β > 0, (∀ a ∈ γ, β < a) ∧ ∀ {G} (f : F ⟶ G), (K.IteratedDerivative γ).ρ f ≤ ((K.IteratedDerivative (γ.map (· - β))).tw 0 (-β)).ρ f + ε := by
  obtain ⟨n, d⟩ := tame.out
  obtain ⟨m, s⟩ := d.exists_small F (reach n + 2 + γ.length * (reach n + 1))
  obtain ⟨C, b⟩ : ∃ C, ∀ w : List ℝ≥0, w.length ≤ γ.length → (∀ a ∈ w, a ≤ γ.sum + 1) → (K.IteratedDerivative w).Small F (reach n + 2) C :=
    have := s.nonneg
    ⟨(cost n + (γ.sum + 1 : ℝ≥0)) ^ γ.length * m, fun w l u j x t y => (d.small_dim_iteratedDerivative u (s.mono (by gcongr)) j x t y).trans <| by
      gcongr; exact_mod_cast le_add_self.trans le_add_self⟩
  have o a (m : a ∈ γ) : a ≤ γ.sum + 1 := (List.le_sum_of_mem m).trans le_self_add
  have key (β : ℝ≥0) {G} (f : F ⟶ G) (v u : List ℝ≥0) (l : (u ++ v).length ≤ γ.length) (o : ∀ a ∈ u ++ v, a ≤ γ.sum + 1) :
      (K.IteratedDerivative (u ++ v)).ρ f ≤ (K.IteratedDerivative (u ++ v.map (· - β))).ρ f + v.length * (β * C) := by
    induction v generalizing u with
    | nil => simp
    | cons a v i =>
      have c := b (u ++ v) (by grind) (by grind)
      have := c.nonneg; have : a - β ≤ a := tsub_le_self
      have i := i (u ++ [a - β]) (by grind) (by have := this.trans (o a (by simp)); grind)
      grw [(K.tri_iteratedDerivative_append_cons this u v).snd.ρ_le, Theory.h, smul_ρ, show ρ _ (𝟙 F) ≤ C from c.h, tsub_tsub_le]
      simp at i ⊢; linarith
  obtain ⟨i, l, u⟩ := ((eventually_η (γ.length * C + cost n * C) z).and
    (γ.finite_toSet.eventually_all.2 fun a m => eventually_η 1 (NNReal.coe_pos.2 (pos a m)))).exists
  have p := η_pos i
  refine ⟨(η i).toNNReal, by simpa, by simpa [Real.toNNReal_lt_iff_lt_coe p.le] using u, fun f => ?_⟩
  have x := key (η i).toNNReal f γ [] le_rfl o
  have y := ((d.dim_iteratedDerivative _).lipschitz (b (γ.map (· - (η i).toNNReal)) (by simp) (List.forall_mem_map.2 fun a m => tsub_le_self.trans (o a m))) i).1 f
  simp [p.le] at x ⊢; linarith

section
variable (h : ∀ w : List ℝ≥0, w.length = γ.length → (∀ a ∈ w, 0 < a) → K.Spanned w) (all : ∀ a ∈ γ, 0 < a) (pos : 0 < a)
include h all pos

theorem exists_hall (F : Cx 𝔅) (i : ℕ) (l : t + η i + δ < 0) (z : 0 ≤ δ) : ∃ S : Set (Part F), Closed S ∧ S ⊆ K.slow γ a δ ∧
    (∃ s : Sec 𝔅 (η i) (shape a i), ∀ u ≥ 0, Slow S (((K.IteratedDerivative γ).tw 0 t).tw 0 u) s) ∧
      ∀ ε > 0, ∀ᶠ p in along S, ∃ s : Sec 𝔅 (η i) (shape a i), ((K.IteratedDerivative γ).tw 0 t).nullity (toMappingCone p.b) s ≤ ε := by
  have p := η_pos i
  obtain ⟨S, c, low, ⟨s, k⟩, fast⟩ := hall (K := (K.IteratedDerivative γ).tw 0 t) (Γ := K.slack γ t) slack_mono
    (fun β j x u y => ⟨γ, above_sub, j, x, t + -β + u, by linarith, by simp⟩) (fun F ε z => by
      obtain ⟨β, x, l, y⟩ := (K.tw 0 t).exists_slack γ F (half_pos z) all
      obtain ⟨p, m, u⟩ := h (γ.map (· - β)) (by simp) (by simpa) 0 (t - β) F _ (half_pos z)
      exact ⟨p, ⟨β, x, m⟩, by have := y (toMappingCone p.b); simp [← sub_eq_add_neg] at this; linarith⟩)
    F p.le (a := (2 ^ i) ^ 2) (b := (2 ^ i) ^ 2 + ⌊(a : ℝ) * 2 ^ i⌋₊) (N := shape a i) (by simp [shape]; field_simp)
  have o := c.covered (K := K.IteratedDerivative γ) (t := t) pos (fun u l => by simpa using k (u - t) (by linarith)) fun j x u y p m =>
    have ⟨β, _, m⟩ := low m; (kills_core_lowComplexes above_sub x (by linarith [β.coe_nonneg]) p m).mono core_subset
  refine ⟨S, c, fun q m => ?_, ⟨s, k⟩, fast⟩
  obtain ⟨β, x, m⟩ := low m
  obtain ⟨b, x, y, u⟩ : ∃ b > 0, b ≤ β ∧ (b : ℝ) ≤ -(t + η i + δ) :=
    ⟨min β (-(t + η i + δ)).toNNReal, lt_min x (Real.toNNReal_pos.2 (by linarith)), inf_le_left, (Real.le_toNNReal_iff_coe_le (by linarith)).1 inf_le_right⟩
  exact ⟨b, x, core_mono (lowComplexes_subset_of_above (.sub y γ) le_rfl (by gcongr; linarith)) (o.trans (covered_anti (by linarith))) m⟩

theorem exists_uniform (i : ℕ) {p : Part F} (m : p ∈ K.slow γ a (η i)) (z : 0 < ε) : ∃ q ∈ K.slow γ a 0, p ≤ q ∧
    ∀ᶠ v : Stage 𝔅 in stages.1, ∀ k : ℕ, k * η v.1 = η i → ((K.IteratedDerivative γ).tw 0 (-η i)).corank q.b ((v.sec a).pow k) ≤ ε := by
  have := (closed_slow (K := K) (F := F) (γ := γ) (a := a) (δ := η i)).neBot
  have y := η_pos i
  obtain ⟨θ, z, u⟩ := exists_pos_mul_lt z (2 * Real.exp a + 1)
  obtain ⟨q, ⟨⟨β, b, n⟩, l⟩, m, top⟩ := ((along_ge m).and (closed_slow.largest ((K.IteratedDerivative γ).tw 0 (-η i)) z)).exists
  refine ⟨q, ⟨β, b, core_mono le_rfl (covered_anti (by linarith)) n⟩, l, eventually_stages ?_⟩
  replace b := NNReal.coe_pos.2 b
  filter_upwards [eventually_ge_atTop i, eventually_η 1 b, core_subset n _ ⟨le_rfl, by linarith⟩] with j l v cover
  obtain ⟨k, e⟩ := exists_mul_η l
  obtain ⟨S, c, sub, ⟨s, slow⟩, fast⟩ := exists_hall h all pos F j (t := -(η i + β)) (by linarith) y.le
  obtain ⟨δ, d, cover⟩ := cover θ z
  obtain ⟨κ, o, small⟩ := exists_pos_mul_lt z (k : ℝ)
  have := c.neBot; have := η_pos j
  obtain ⟨r, ⟨n, -⟩, ⟨x, fast⟩, slow⟩ := ((along_ge c.zero).and ((fast δ d).and
    ((finite_Iio k).eventually_all.2 fun n _ => slow (β + n * η j) (by positivity) κ o))).exists
  replace cover := cover _ x fast
  filter_upwards [s.eventually_generic_beats] with x g k' e'
  obtain rfl : k = k' := Nat.cast_injective (mul_right_cancel₀ this.ne' (e.trans e'.symm))
  replace g : (Stage.sec ⟨j, x⟩ a).Beats s := by unfold Stage.sec; apply g
  generalize Stage.sec ⟨j, x⟩ a = x at g
  have A := ((K.IteratedDerivative γ).tw 0 (-η i)).corank_pow r.b x (one_le_shape ..) o.le k fun n l => by
    grw [g.corank, ← slow n l]; simp only [tw_tw]; apply le_of_eq; congr 2; ring
  have B := ((K.IteratedDerivative γ).tw 0 (-η i)).nullity_comp (lift 0 (𝟙 _)) (r.join q).b (x.pow k)
  have C := Part.rank_le (r.le_join q).1 ((K.IteratedDerivative γ).tw 0 (-η i)) (x.pow k)
  have E := mul_le_mul_of_nonneg_right (shape_pow_le a (e ▸ η_le i)) z.le
  grw [mul_right_comm, small.le] at A
  simp only [nullity] at B
  grw [top _ (closed_slow.join (sub n) m)] at B
  have D := r.ρ_join q (K.IteratedDerivative γ)
  simp [corank, e] at A B C D ⊢; linarith [Part.ρ_le (r.le_join q).2 (K.IteratedDerivative γ)]

theorem vanishes_presented_in_derivative {p : Part F} (m : p ∈ K.slow γ a 0) : VanishesInParts p (K.presented γ a F) (((K.IteratedDerivative γ).tw 1 0).D a) := fun ε z => by
  obtain ⟨β, b, m⟩ := m
  obtain ⟨C, d⟩ := ((K.IteratedDerivative γ).tw 1 0).D_le a p.X
  obtain ⟨i, l, v⟩ := ((eventually_η C (half_pos z)).and (eventually_η 2 (NNReal.coe_pos.2 b))).exists
  have y := η_pos i
  obtain ⟨θ, z, u⟩ := exists_pos_mul_lt (mul_pos y (half_pos z)) (Real.exp a + 2)
  obtain ⟨q, m, f, s, x⟩ := kills_core_lowComplexes (t' := -η i) above_sub one_pos (by linarith) p m θ z
  obtain ⟨r, m, ⟨g, t⟩, k⟩ := exists_uniform h all pos i
    ⟨β / 2, half_pos b, core_mono (slack_mono (half_le_self b.le)) (covered_anti (by push_cast; linarith)) m⟩ z
  obtain ⟨e, n, c⟩ := h γ rfl all (-1) 0 (cone r.b) θ z
  have rel : (K.IteratedDerivative γ).ρ (inl (r.cocycle e)) ≤ (K.IteratedDerivative γ).ρ r.b + θ := by
    obtain ⟨i, o⟩ := r.cone_attach e
    have := ((K.IteratedDerivative γ).tw (-1) 0).ghost (exact_snd r.b) (𝟙 _) (shiftMap (inl (r.cocycle e)) 1)
    grw [show snd (cofibre r.b) ≫ shiftMap (inl (r.cocycle e)) 1 = toMappingCone e.b ≫ i.inv ≫ snd _ by rw [← reassoc_of% o]; ext1; blocks [], le_left _ (toMappingCone _), c] at this
    simpa [ρ_shiftMap] using this
  refine ⟨_, (Hull.of m).attach n, (f ≫ g) ≫ inl _, by rw [Category.assoc, r.inl_attach, Category.assoc, t, s],
    (d i _ _ (ε / 2) (k.mono fun v k n o => ?_)).trans (by linarith)⟩
  have A := ((K.IteratedDerivative γ).tw 0 (-η i)).rank_le_left (inl (r.cocycle e)) (r.attach e).b ((v.sec a).pow n)
  rw [r.inl_attach] at A
  have B := k n o
  simp only [tw_tw, add_zero, zero_add, add_neg_cancel]
  grw [nullity, ← rank_nonneg, le_left, x, NNReal.coe_pow, shape_pow_le a (o ▸ η_le i)]
  simp [corank, o] at B ⊢; linarith

theorem presented_low (l : 0 < t) : K.presented γ a F ⊆ core (K.lowTheories (a :: γ) 0 t) univ := by
  refine subset_core (subset_univ _) ?_
  rintro _ ⟨w, o, j, z, t, u, rfl⟩
  replace l := l.trans_le u
  have sub {β} (b : 0 < β) : core (K.slack γ 0 β) (Covered a (K.IteratedDerivative γ) (0 + β)) ⊆ K.presented γ a F := fun _ m => .of ⟨β, b, m⟩
  have old {w} (o : Above w γ) : Kills (K.presented γ a F) ((K.IteratedDerivative w).tw j t) := kills_hull (fun _ => kills_core_lowComplexes o (by omega) l.le) fun p ⟨β, b, m⟩ =>
    (kills_core_lowComplexes (o.trans above_sub) z (by linarith [β.coe_nonneg]) p m).mono (sub b)
  obtain _ | @⟨b, _, w, _, k, o⟩ | o := o
  · exact old .nil
  swap; exact old o
  suffices Kills (K.presented γ a F) ((K.IteratedDerivative (a :: w)).tw j t) from fun p m => ((K.tri_iteratedDerivative_append_cons k [] w).snd.tw j t).vanishesInParts_of_mid this ((old o).smul _ p m)
  obtain z | rfl : 1 < j ∨ j = 1 := by omega
  · exact kills_hull (fun _ => kills_next o (by omega) l a) fun p ⟨β, b, m⟩ =>
      (kills_next (Above.trans o above_sub) (by omega) (by linarith [β.coe_nonneg]) a p m).mono (sub b)
  let P w := Kills (K.presented γ a F) ((K.IteratedDerivative (a :: w)).tw 1 t)
  have start : P γ := kills_hull (fun _ => kills_next .rfl (by omega) l a) fun p ⟨β, b, m⟩ ε z => by
    have y := NNReal.coe_pos.2 b
    obtain ⟨⟨q, m⟩, f, θ, z, s, late⟩ := System.Low.exists_step_comp_le_of_vanishing (Φ := system (core (K.slack γ 0 β) _)) (K := ((K.IteratedDerivative γ).tw 1 0).D a) (fun j x u v => by
      simpa [slack] using (kills_next (K := K) (T := Covered (F := F) a (K.IteratedDerivative γ) β) (j := 0) (t := 0 - β) (j' := 1 + j) (t' := -(β / 2) + u) (above_sub (γ := γ) (β := β)) (by omega) (by linarith) a).bound)
      (half_pos y) l.le ⟨p, m⟩ z
    obtain ⟨r, n, g, e, u⟩ := vanishes_presented_in_derivative h all pos ⟨β, b, m⟩ θ z
    exact ⟨r, n, f ≫ g, by simpa [e], by simpa using late g u⟩
  have drop (u c v) (o : Above (u ++ c :: v) γ) (k : P (u ++ c :: v)) : P (u ++ v) :=
    kills_hull (fun _ => kills_next ((Above.append (.cons_right Above.rfl) u).trans o) (by omega) l a) fun p ⟨β, b, m⟩ => by
      have n : c - (c - β) ≠ 0 := (tsub_pos_of_lt (tsub_lt_self (o.pos all c (by simp)) b)).ne'
      have x : Above (u ++ (c - β) :: v) ((u ++ c :: v).map (· - β)) := u.rec (.cons le_rfl above_sub) fun _ _ => .cons tsub_le_self
      have y := (kills_next (K := K) (j := 0) (j' := 2) (x.trans (o.map β)) (by omega) (show 0 - β < t by linarith [β.coe_nonneg]) a).smul (c - (c - β))⁻¹ p m
      simpa [n, presented] using (((K.tri_iteratedDerivative_append_cons (tsub_le_self (a := c) (b := β)) (a :: u) v).trd.tw 1 t).smul (c - (c - β))⁻¹).vanishesInParts_of_mid (k.smul _) (p := p)
        (by simpa using y.mono (sub b))
  have key {w v} (o : Above w v) : ∀ u, Above (u ++ v) γ → P (u ++ v) → P (u ++ w) := by
    induction v generalizing w with
    | nil => cases o; exact fun _ _ => id
    | cons c v i =>
      intro u x k
      have y := (Above.append (.cons_right Above.rfl) u).trans x
      obtain _ | @⟨b, _, w, _, e, o⟩ | o := o
      · exact i .nil u y (drop u c v x k)
      swap; exact i o u y (drop u c v x k)
      have : P (u ++ b :: v) := fun p m => ((K.tri_iteratedDerivative_append_cons e (a :: u) v).snd.tw 1 t).vanishesInParts_of_mid k ((drop u c v x k).smul _ p m)
      simpa using i o (u ++ [b]) (by simpa using (Above.append (.cons e Above.rfl) u).trans x) (by simpa)
  exact key o [] .rfl start

end

theorem Spanned.all (h : K.Spanned []) (all : ∀ a ∈ γ, 0 < a) : K.Spanned γ := by
  induction e : γ.length generalizing γ with
  | zero => rwa [List.length_eq_zero_iff.1 e]
  | succ n i =>
    obtain _ | ⟨a, γ⟩ := γ; cases e
    obtain ⟨pos, all⟩ := List.forall_mem_cons.1 all
    replace i (w : List ℝ≥0) (l : w.length = γ.length) p := @i w p (by simpa [l] using e)
    intro j t F ε z
    obtain ⟨n, d⟩ := Tame.out (K := (K.IteratedDerivative (a :: γ)).tw j t)
    obtain ⟨m, b⟩ := d.exists_small F (reach n + 2)
    obtain ⟨k, l⟩ := (eventually_η (cost n * m) (half_pos z)).exists
    have y := η_pos k
    have i' w l p := (i w l p).tw j (t - η k / 2)
    obtain ⟨p, m, u⟩ := spans_D (K := (K.IteratedDerivative γ).tw j (t + -η k)) (a := a) (Γ := K.lowTheories (a :: γ) j t) (fun Q ε z => by
      obtain ⟨e, m, u⟩ := i γ rfl all (j + -1) (t + -η k) Q ε z
      refine ⟨e, subset_core (subset_univ _) ?_ m, by simpa⟩
      rintro _ ⟨w, _ | ⟨-, o⟩ | o, r, x, s, v, rfl⟩
      exacts [kills_core_lowComplexes .nil (by omega) (by linarith), kills_next o (by omega) (by linarith) _, kills_core_lowComplexes o (by omega) (by linarith)]) (fun Q r s l ε z => by
      obtain ⟨S, c, sub, -, fast⟩ := exists_hall i' all pos Q r (t := s - η k / 2) (by linarith) le_rfl
      have := c.neBot
      obtain ⟨e, ⟨m, -⟩, x, u⟩ := ((along_ge c.zero).and (fast ε z)).exists
      exact ⟨e, by simpa using presented_low i' all pos (half_pos y) (Hull.of (sub m)), x, by convert u using 2; simp; congr 1; ring⟩) F (half_pos z)
    have := (d.lipschitz b k).1 (toMappingCone p.b)
    exact ⟨p, m, by simp at this u ⊢; linarith⟩

end Theory
end SteinbergForms.Round
