import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Cover.Lattice
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Nodes.FibreOnBand

namespace FormsAsCovers.Summit.Near

open FormsAsCovers.Tests FormsAsCovers.Tests.Sheaves FormsAsCovers.Tests.Space Filter Topology Fibres Finset
open Grand.Limit (Divisors units)
open FormsAsCovers.Near.Copy (whole)

variable {P κ : Type} [Divisors P] {d : ℕ} [NeZero d] {fast V : P → ℝ}

structure IsFlatPart (Z z V D : P → ℝ) : Prop extends Period.IsPart (whole P) D z where
  flat : (whole P).FlatOn {p | 0 < V p ∧ 0 < Z p} D

omit [Divisors P] in
theorem zero_of_below {u z : P → ℝ} (h : Below u z) {p} (l : z p ≤ 0) : u p = 0 :=
  have ⟨_, n, le⟩ := h; abs_nonpos_iff.1 ((le p).trans (mul_nonpos_of_nonneg_of_nonpos n l))

namespace IsLeg

variable {Z z W D : P → ℝ} {𝓛 : Submodule ℚ ((P → ℝ) × ℝ)} {J J' : (P → ℝ) × ℝ} {ℓ : ℝ} (h : IsLeg fast Z z V 𝓛 ℓ)
include h

theorem mono (w : W ∈ (whole P).Div) (le : W ≤ V) : IsLeg fast Z z W 𝓛 ℓ :=
  { h with band := w, meet := h.meet.imp fun _ k => ⟨k.1, fun p a b => (min_le_min_right _ (le p)).trans (k.2 p (a.trans_le (le p)) b)⟩ }

variable (part : IsFlatPart Z z V D)
include part

theorem res_node : ∀ᶠ T in (whole P).rich, ∀ ⦃a t M⦄, T.IsTest (T.LiesOn Z) a t → T.LiesOn V M → T.LiesOn z M → T.res D t M = 0 := by
  filter_upwards [h.meetOn, eventually_inf h.band h.special, eventually_div part.div,
    eventually_null (cls_eq_zero.1 (cls_flat (D := V ⊓ Z) (part.flat.mono fun p => (lt_min_iff (a := V p)).1) part.div)) (inf_div h.band h.special)] with T meet inf div null a t M k x y
  replace k := k.mono (Q' := T.LiesOn (V ⊓ Z)) fun _ m => m.mono fun _ _ => min_le_right ..
  have m := inf M x (meet M x y)
  rw [(thick_liesOn _).res_eq_op ⟨div, part.nonneg⟩ k.1 m, null k m]

theorem res_near (m : J ∈ 𝓛) (m' : J' ∈ 𝓛) (small : |J'.2 - J.2| ≤ 1) (le : ∀ p, 0 < z p → 0 < V p → J.1 p ≤ D p ∧ D p ≤ J'.1 p) :
    ∀ᶠ T in (whole P).rich, ∀ ⦃C a t M v⦄, IsFlatDivisorConstantCost T fast 1 C → T.IsTest (T.LiesOn Z) a t → T.LiesOn V M → (∀ J ∈ 𝓛, 0 ≤ J.1 → T.res J.1 t M = J.2 * v) →
      |T.res D t M - J.2 * v| ≤ C * a * T.mass M * |J'.2 - J.2| := by
  replace le p (q : 0 < V p) : J.1 p ≤ D p ∧ D p ≤ J'.1 p := (lt_or_ge 0 (z p)).elim (le p · q) fun l => by
    simp [zero_of_below (h.below m) l, zero_of_below (h.below m') l, zero_of_below part.below l]
  obtain ⟨I, i, neg, pos⟩ : ∃ I ∈ 𝓛, 0 ≤ I.1 ∧ 0 ≤ (J + I).1 :=
    have ⟨_, _, i⟩ := h.inf m (zero_mem _); ⟨_, neg_mem i, neg_nonneg.2 inf_le_right, le_add_neg_iff_le.2 inf_le_left⟩
  have k := sub_mem m' m
  have s := add_mem m i
  let E := (D - J.1) ⊓ (J' - J).1 ⊔ 0
  have e : E ∈ (whole P).Div := sup_div (inf_div (sub_mem part.div (h.div m)) (h.div k)) (zero_mem _)
  have eq p (q : 0 < V p) : E p = D p - J.1 p := by simp [E, le p q]
  have below : Below E z := (h.below k).mono fun p => by simp only [E, Pi.sup_apply, Pi.inf_apply, Pi.zero_apply]; grind
  have flat : (whole P).FlatOn {p | 0 < (V ⊓ Z) p} E := by
    obtain ⟨⟨⟨u, a, x⟩, v, b, y⟩, ⟨u', a', x'⟩, v', b', y'⟩ := And.intro part.flat (h.flat m)
    refine ⟨⟨_, add_mem a b', fun p q => ?_⟩, _, add_mem b a', fun p q => ?_⟩ <;> replace q := (lt_min_iff (a := V p)).1 q
    · simp [eq p q.1, ← x q, ← y' q.2, sub_eq_add_neg]
    · simp [eq p q.1, ← y q, ← x' q.2, sub_eq_neg_add]
  filter_upwards [h.meetOn, eventually_inf h.band h.special, eventually_div part.div, eventually_div e, eventually_div (h.div i), eventually_div (h.div s),
    eventually_res_le h.band (inf_div h.band h.special) e le_sup_right flat (h.div k) (sup_le_sup_right inf_le_right 0)
      (fun p q => sub_nonneg.2 ((le p q).1.trans (le p q).2)) (h.below k) (dominates_unit (h.unit k)) small,
    eventually_res_congr h.band (add_mem part.div (h.div i)) (add_mem (h.div s) e) (add_nonneg part.nonneg neg) (add_nonneg pos le_sup_right)
      fun p q => by simp only [Pi.add_apply, eq p q, Prod.fst_add]; ring] with T meet inf d₁ d₂ d₃ d₄ bound congr C a t M v c test on value
  have x : T.Eff D ∧ Below D z := ⟨⟨d₁, part.nonneg⟩, part.below⟩
  have := congr (test.1.mono fun N n => meet N n.1 (n.2.of_isBelow (x.2.add (h.below i)))) on
  rw [meet.res_add test.1 on x ⟨⟨d₃, neg⟩, h.below i⟩, meet.res_add test.1 on ⟨⟨d₄, pos⟩, h.below s⟩ ⟨⟨d₂, le_sup_right⟩, below⟩, value _ i neg, value _ s pos,
    Prod.snd_add] at this
  exact le_of_eq_of_le (congrArg _ (by linarith))
    (bound (fun N a b => inf N a (meet N a b)) c (test.mono fun _ m => m.mono fun _ _ => min_le_right ..) on)

end IsLeg

variable {s : Finset κ} {Z z D : κ → P → ℝ} {𝓛 : κ → Submodule ℚ ((P → ℝ) × ℝ)} {ℓ : κ → ℝ} {ι : Type} {δ : ℝ}

structure Sandwich (s : Finset κ) (V : P → ℝ) (z D : κ → P → ℝ) (𝓛 : κ → Submodule ℚ ((P → ℝ) × ℝ)) (δ : ℝ) where
  ι : Type
  [fintype : Fintype ι]
  W : ι → P → ℝ
  div (i) : W i ∈ (whole P).Div
  cover : ∃ c ≥ 0, ∀ 𝔭 ∈ s, ∀ p, 0 < z 𝔭 p → c * z 𝔭 p < V p → ∃ i, V p ≤ W i p
  (J J' : ι → κ → (P → ℝ) × ℝ)
  mem (i) {𝔭} : 𝔭 ∈ s → J i 𝔭 ∈ 𝓛 𝔭 ∧ J' i 𝔭 ∈ 𝓛 𝔭 ∧ |(J' i 𝔭).2 - (J i 𝔭).2| ≤ δ
  le (i) {𝔭} : 𝔭 ∈ s → ∀ p, 0 < z 𝔭 p → 0 < V p → 0 < W i p → (J i 𝔭).1 p ≤ D 𝔭 p ∧ D 𝔭 p ≤ (J' i 𝔭).1 p

attribute [instance] Sandwich.fintype

variable (h : ∀ 𝔭 ∈ s, IsLeg fast (Z 𝔭) (z 𝔭) V (𝓛 𝔭) (ℓ 𝔭)) (part : ∀ 𝔭 ∈ s, IsFlatPart (Z 𝔭) (z 𝔭) V (D 𝔭)) (concave : -V ∈ (whole P).Convex)
  (apart : ∀ ⦃𝔭 𝔮 p⦄, 0 < z 𝔭 p → 0 < z 𝔮 p → 𝔭 = 𝔮)
include h part concave apart

theorem Sandwich.res_le (S : Sandwich s V z D 𝓛 δ) (pos : 0 ≤ δ) (small : δ ≤ 1) : ∀ᶠ T in (whole P).rich, ∀ ⦃C b⦄ ⦃a : κ → ℝ⦄ ⦃t v : κ → T.Ob → ℝ⦄, IsFlatDivisorConstantCost T fast 1 C → 0 ≤ b →
    (∀ 𝔭 ∈ s, T.IsTest (T.LiesOn (Z 𝔭)) (a 𝔭) (t 𝔭)) → (∀ 𝔭 ∈ s, ∀ M, T.LiesOn V M → ∀ J ∈ 𝓛 𝔭, 0 ≤ J.1 → T.res J.1 (t 𝔭) M = J.2 * v 𝔭 M) →
    (∀ i M, T.LiesOn V M → |∑ 𝔭 ∈ s, (S.J i 𝔭).2 * v 𝔭 M| ≤ b * T.mass M) →
      ∀ M, T.LiesOn V M → |∑ 𝔭 ∈ s, T.res (D 𝔭) (t 𝔭) M| ≤ (b + (∑ 𝔭 ∈ s, C * a 𝔭) * δ) * T.cost 1 ^ 2 * T.mass M := by
  obtain ⟨c, hc, cover⟩ := S.cover
  let F : S.ι ⊕ s → P → ℝ := Sum.elim S.W (c • z ·)
  have div : ∀ i, F i ∈ (whole P).Div := Sum.rec S.div fun 𝔭 => Submodule.smul_mem _ c ((h 𝔭 𝔭.2).div (h 𝔭 𝔭.2).mem)
  have band := (whole P).Div.neg_mem_iff.1 (Space.mem_div concave)
  have away {U 𝔭} (m : 𝔭 ∈ s) (u : U ∈ (whole P).Div) (l : ∀ p, 0 < z 𝔭 p → U p ≤ 0) := eventually_away u (part 𝔭 m).div (part 𝔭 m).nonneg
    fun p q => l p (not_le.1 fun n => q.ne' (zero_of_below (part 𝔭 m).below n))
  have rest 𝔭 (m : 𝔭 ∈ s) := away (U := V - ∑ i, F i ⊔ 0) m (sub_mem band (sum_mem fun i _ => sup_div (div i) (zero_mem _))) fun p q => by
    obtain ⟨i, l⟩ : ∃ i, V p ≤ F i p := (le_or_gt (V p) (c * z 𝔭 p)).elim (⟨.inr ⟨𝔭, m⟩, ·⟩) fun l => have ⟨i, l⟩ := cover 𝔭 m p q l; ⟨.inl i, l⟩
    exact sub_nonpos.2 ((le_max_of_le_left l).trans (single_le_sum (f := (F · ⊔ 0)) (fun _ _ => le_sup_right) (mem_univ i) p))
  have node (𝔮 : s) 𝔭 (m : 𝔭 ∈ s) : ∀ᶠ T in (whole P).rich, ∀ ⦃a t M⦄, T.IsTest (T.LiesOn (Z 𝔭)) a t → T.LiesOn V M → T.LiesOn (c • z 𝔮) M → T.res (D 𝔭) t M = 0 := by
    obtain rfl | ne := eq_or_ne 𝔭 𝔮
    · exact ((h _ m).res_node (part _ m)).mono fun T k a t M test x y => k test x y.of_smul
    · exact (away m (div (.inr 𝔮)) fun p q => mul_nonpos_of_nonneg_of_nonpos hc (not_lt.1 (mt (apart q) ne))).mono fun T k a t M test _ y => k test.1 y
  filter_upwards [s.eventually_all.2 rest, eventually_all.2 fun 𝔮 => s.eventually_all.2 (node 𝔮), eventually_cut concave F div,
    eventually_all.2 fun i => eventually_inf band (S.div i), s.eventually_all.2 fun 𝔭 m => (h 𝔭 m).meetOn.and (eventually_div (part 𝔭 m).div),
    eventually_all.2 fun i => s.eventually_all.2 fun 𝔭 m => ((h 𝔭 m).mono (inf_div band (S.div i)) inf_le_left).res_near
      ⟨(part 𝔭 m).1, (part 𝔭 m).flat.mono fun p q => ⟨(lt_min_iff.1 q.1).1, q.2⟩⟩ (S.mem i m).1 (S.mem i m).2.1 ((S.mem i m).2.2.trans small)
        fun p x y => S.le i m p x (lt_min_iff.1 y).1 (lt_min_iff.1 y).2] with T rest node cut inf meet near C b a t v costs hb test value le M on
  have : 0 ≤ ∑ 𝔭 ∈ s, C * a 𝔭 := sum_nonneg fun 𝔭 m => mul_nonneg costs.nonneg (test 𝔭 m).2
  refine (cut (t := fun M => ∑ 𝔭 ∈ s, T.res (D 𝔭) (t 𝔭) M) (by positivity) (fun A B C e x y w => ?_) fun i M x y => ?_).le on
  · exact (sum_congr rfl fun 𝔭 m => (thick_liesOn V).additive_res ⟨(meet 𝔭 m).2, (part 𝔭 m).nonneg⟩
      ((test 𝔭 m).1.mono fun N n => (meet 𝔭 m).1 N n.1 (n.2.of_isBelow (part 𝔭 m).below)) e x y w).trans sum_add_distrib
  have := T.mass_nonneg M
  obtain _ | i | 𝔮 := i
  · rw [sum_eq_zero fun 𝔭 m => rest 𝔭 m (test 𝔭 m).1 y, abs_zero]; positivity
  · have (𝔭 : κ) (m : 𝔭 ∈ s) : |T.res (D 𝔭) (t 𝔭) M - (S.J i 𝔭).2 * v 𝔭 M| ≤ C * a 𝔭 * T.mass M * δ := by
      have := costs.nonneg; have := (test 𝔭 m).2
      grw [near i 𝔭 m costs (test 𝔭 m) (inf i M x y) (value 𝔭 m M x), (S.mem i m).2.2]
    have := (abs_sum_le_sum_abs ..).trans (sum_le_sum this)
    rw [sum_sub_distrib, ← sum_mul, ← sum_mul] at this
    linarith [(abs_sub_abs_le_abs_sub ..).trans this, le i M x]
  · rw [sum_eq_zero fun 𝔭 m => node 𝔮 𝔭 m (test 𝔭 m) x y, abs_zero]; positivity

theorem res_squeezed (S : ∀ k : ℕ, Sandwich s V z D 𝓛 (1 / (k + 1))) : ∀ᶠ T in theories P d, ∀ ⦃b⦄ ⦃t v : κ → T.Ob → ℝ⦄, 0 ≤ b →
    (∀ 𝔭 ∈ s, ∃ a, T.IsTest (T.LiesOn (Z 𝔭)) a (t 𝔭)) → (∀ 𝔭 ∈ s, ∀ M, T.LiesOn V M → ∀ J ∈ 𝓛 𝔭, 0 ≤ J.1 → T.res J.1 (t 𝔭) M = J.2 * v 𝔭 M) →
    (∀ k i M, T.LiesOn V M → |∑ 𝔭 ∈ s, ((S k).J i 𝔭).2 * v 𝔭 M| ≤ b * T.mass M) → fast ∈ T.Div →
      ∀ M, T.LiesOn V M → |∑ 𝔭 ∈ s, T.res (D 𝔭) (t 𝔭) M| ≤ b * T.cost 1 ^ 2 * T.mass M := by
  filter_upwards [eventually_summands, eventually_theories_of_rich <| eventually_countable_forall.2 fun k => (S k).res_le h part concave apart (by positivity)
    (div_le_one_of_le₀ (by simp) (by positivity))] with T sum bound b t v hb test value le div M on
  choose! a test using test
  obtain ⟨C, c⟩ := exists_isFlatDivisorConstantCost sum div 1
  simpa using ge_of_tendsto' ((((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _).const_add b).mul_const _).mul_const _)
    fun k => bound k c hb test value (le k) M on

end FormsAsCovers.Summit.Near
