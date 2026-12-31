import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Balls.HammingClassLimit
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Ideals.LocalProportions

namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Filter Topology SubsystemClass Finset
variable {Ω : Lin} [Tensor Ω] {ι : Type} [Fintype ι] {V : Variety Ω ι} {S T : Multiset (SubsystemClass Ω)} {u : ℕ → ℕ} {β γ ε : ℝ} {l : ℕ}

local notation "𝒩" => (Ultrafilter.toFilter (hyperfilter ℕ))

theorem exists_stair (h : ∀ X ∈ S + T, X.Over V.const V.field) : ∃ (F : ℕ × ℕ → _) (N A : _), Antitone F ∧
    (∀ p, subsystemClassMk (F p) N A = among S p.1 * among T p.2) ∧ ∀ r, among (S + T) r = subsystemClassMk ((HasAntidiagonal.antidiagonal r).sup F) N A := by
  obtain ⟨α, _, X, L, s, t, d, rfl, rfl, e, m⟩ := exists_layout S T
  refine ⟨fun p => L.words s p.1 ⊓ L.words t p.2, _, _, fun _ _ l => inf_le_inf (L.words_anti _ l.1) (L.words_anti _ l.2),
    fun p => by rw [L.among_eq, L.among_eq]; exact (L.among_mul d ..).symm, fun r => ?_⟩
  rw [e, L.among_eq, ← L.words_union (fun a => (over_subsystemClassMk.1 (L.eq a ▸ h _ (m a))).2.1) d]

theorem hamming_full_mul_le (P : Sys Ω) (S r q s) : (full P * among S r).hamming q s ≤ full (P ^ q) * among (q • S) (s * r) := by
  obtain ⟨N, A, rfl⟩ := P.exists_rep
  have e (q : ℕ) : among (q • {subsystemClassMk ⊥ N A}) 0 = full (sys N A ^ q) := by
    have w : (among (q • {subsystemClassMk ⊥ N A}) 0).whole = sys N A ^ q := by simp [Multiset.nsmul_singleton]
    obtain ⟨α, _, X, L, s, -, -, e, -⟩ := exists_layout (q • {subsystemClassMk ⊥ N A}) 0
    rw [← w, ← e, L.among_eq]; simp [Layout.among, Layout.words]
  have mono {X Y : SubsystemClass Ω} (l : X ≤ Y) : X.hamming q s ≤ Y.hamming q s := by
    obtain ⟨C, C', N, A, U, c, -, ⟨x, y, n, a⟩, le, rfl, rfl⟩ := exists_off_of_le l Set.countable_empty
    obtain ⟨g, p, -⟩ := exists_copies ℕ Set.countable_empty c c (Set.empty_disjoint _)
    rw [SubsystemClass.hamming_eq p x n a, SubsystemClass.hamming_eq p y n a]
    exact subsystemClassMk_le (inf_le_inf_left _ (atLeast_mono subset_rfl (by simp [le]) _))
  refine (mono (le_trans (by rw [e, pow_one]) (among_mul_le (1 • {subsystemClassMk ⊥ N A}) S 0 r))).trans ((hamming_among_le (1 • {subsystemClassMk ⊥ N A} + S) _ q s).trans ?_)
  rw [zero_add, one_smul, smul_add, ← e]
  obtain ⟨α, _, X, L, v, w, d, a, b, c, -⟩ := exists_layout (q • {subsystemClassMk ⊥ N A}) (q • S)
  rw [c, ← a, ← b, L.among_eq, L.among_eq, L.among_eq, L.among_mul d]
  refine subsystemClassMk_le ?_
  simp only [Layout.words, atLeast_zero, inf_top_eq, inf_union, ← inf_assoc]
  refine inf_le_inf_left _ (atLeast_le_iff.2 fun t l n => (em (t ⊆ w)).elim (inf_le_atLeast · n.ge) fun no => ?_)
  obtain ⟨i, m, no⟩ := not_subset.1 no
  obtain ⟨g, z, -⟩ := subsystem_eq_iff.1 ((L.eq i).trans (Multiset.mem_singleton.1 (Multiset.mem_of_mem_nsmul
    (a ▸ Multiset.mem_map_of_mem X ((mem_union.1 (l m)).resolve_right no))))).symm
  exact (inf_le m).trans (by simp [← z])

namespace Seed

theorem of_share (h : ∀ X ∈ S, X.Over V.const V.field ∧ (V.family.Rational fun _ => X.whole) ∧ 3 * β < X.share) (ne : S ≠ 0) (p : 0 < β) : Seed V S β :=
  have ⟨X, x⟩ := Multiset.exists_mem_of_ne_zero ne
  ⟨fun X x => (h X x).1, Multiset.prod_induction (fun P => V.family.Rational fun _ => P) _ (fun _ _ => .mul) .one (by simpa using fun X x => (h X x).2.1), p,
    tendsto_share_around (fun X x => (h X x).1) x (by positivity) (h X x).2.2⟩

variable (h : Seed V S β)
include h

theorem mono (p : 0 < γ) (l : γ ≤ β) : Seed V S γ := ⟨h.1, h.2, p, h.tendsto_share (by linarith)⟩

variable [Complete Ω] [Nonempty ι] (top : Tendsto u 𝒩 atTop)
include top

theorem isPart_mul (p : 0 < l) (γ) : IsPart (V.family.scale u) fun i => around S γ (l * u i) := by simpa only [around_smul] using (h.smul p).isPart top (γ * l)

theorem isIdeal_mul (p : 0 < l) (le : γ ≤ 3 * β) : IsIdeal (V.family.scale u) fun i => around S γ (l * u i) := by
  simpa only [around_smul] using (h.smul p).isIdeal (γ := γ * l) top (by grw [le, mul_assoc])

variable (pos : ∀ i, 0 < u i) (big : ∃ Z, (V.family.Rational fun _ => Z) ∧ 0 < (NS.cls (V.family.scale u) fun i => Z ^ u i).vol)
include pos big

theorem tendsto : Tendsto (fun m : ℕ => (m : ℝ)⁻¹ • NS.cls (V.family.scale u) fun i => (around S β m).sub ^ u i) atTop (𝓝 (NS.cls _ fun i => (around S β (u i)).sub)) :=
  big.elim fun _ z => h.tendsto_terms top pos z.1 z.2

theorem cls_mul (p : 0 < l) : (NS.cls (V.family.scale u) fun i => (around S β (l * u i)).sub) = (l : ℝ) • NS.cls _ fun i => (around S β (u i)).sub := by
  have := (h.smul p).tendsto top pos big
  simp only [around_smul] at this
  refine tendsto_nhds_unique this ((((h.tendsto top pos big).comp (tendsto_id.const_mul_atTop' p)).const_smul (l : ℝ)).congr fun m => ?_)
  simp only [Function.comp, id, Nat.cast_mul, mul_inv, mul_smul]
  exact smul_inv_smul₀ (by positivity) _

theorem exact : Exact V u fun i => (around S β (u i)).sub := by
  refine .of_mem (h.isIdeal top h.le).sub (isClosed_closure.mem_of_tendsto (b := 𝓝[<] (1 : ℝ)) (f := fun t => t ^ 2 • NS.cls _ fun i => (around S β (u i)).sub)
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) ?_)
  filter_upwards [Ioo_mem_nhdsLT one_pos] with t m
  exact mem_closure_of_tendsto ((h.tendsto top pos big).const_smul _) (h.exists_exact top m.1 m.2 (le_mul_of_one_le_right h.pos.le (by simp [sq_nonneg])))

theorem exists_gt (e : 0 < ε) : ∃ γ ∈ Set.Ioc β (3 * β),
    (NS.cls (V.family.scale u) fun i => (around S β (u i)).sub) ≤ (NS.cls _ fun i => (around S γ (u i)).sub) + ε • NS.H _ := by
  set c := NS.cls (V.family.scale u) fun i => (around S β (u i)).sub
  have : ContinuousAt (fun t : ℝ => ‖c - t ^ 2 • c‖) 1 := by fun_prop
  obtain ⟨t, near, t0, t1⟩ := ((eventually_nhdsWithin_of_eventually_nhds (this.eventually_lt_const (u := ε) (by simpa))).and (Ioo_mem_nhdsLT one_pos)).exists
  refine ⟨β * (1 + (1 - t) ^ 2), ⟨lt_mul_right h.pos (by nlinarith), (mul_le_mul_of_nonneg_left (by nlinarith) h.pos.le).trans_eq (mul_comm β 3)⟩, ?_⟩
  grw [← le_of_tendsto ((h.tendsto top pos big).const_smul _) (h.terms_le top t0 t1 le_rfl)]
  exact sub_le_iff_le_add'.1 (NS.norm_le_iff.1 near.le).2

theorem line_sup_le (e : 0 < ε) : ∃ σ > 0, ∀ᶠ m : ℕ in atTop, ∀ {P C J N D}, (V.family.Rational fun _ => P) → subsystemClassMk C N D = full P * around S β m →
    V.const J → J ≤ N → exc J D ≤ σ * exc N D → N ≤ C ⊔ J ⊔ D → (NS.cls (V.family.scale u) fun i => sys (C ⊔ J) D ^ u i) ≤
      (NS.cls _ fun i => P ^ u i) + (m : ℝ) • ((NS.cls _ fun i => (around S β (u i)).sub) + ε • NS.H _) := by
  have b := h.pos
  obtain ⟨l, l1, near⟩ := ((eventually_gt_atTop 1).and (((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const
    (NS.cls (V.family.scale u) fun i => (around S β (u i)).sub)).norm.eventually_lt_const (u := ε) (by simpa))).exists
  have l0 := one_pos.trans l1
  have lt : 0 < 1 - (l : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ (mod_cast l1))
  have h' := h.mono (γ := (1 - (l : ℝ)⁻¹) * β) (by positivity) (mul_le_of_le_one_left b.le (by simp))
  have le : (NS.cls (V.family.scale u) fun i => (around S ((1 - (l : ℝ)⁻¹) * β) (u i)).sub) ≤ (NS.cls _ fun i => (around S β (u i)).sub) + ε • NS.H _ := by
    have x := h'.isIdeal_mul top l0 h'.le; have y := h.isIdeal top le_rfl; have z := h.isIdeal_mul top l.succ_pos h.le
    have sub (i) : around S ((1 - (l : ℝ)⁻¹) * β) (l * u i) * around S (3 * β) (u i) ≤ around S β (l.succ * u i) := (among_mul_le ..).trans <| by
      rw [← add_smul, ← Nat.succ_mul]
      exact among_anti _ (le_trans (Nat.ceil_mono (by push_cast; field_simp; linarith [(u i).cast_nonneg (α := ℝ)])) (Nat.ceil_add_le ..))
    have := divisor_anti (x.mul y).1 z.1 (.of_forall sub)
    simp only [(x.mul y).divisor_eq, z.divisor_eq, Pi.mul_apply, whole_eq_of_le (sub _), sub_le_sub_iff_left, SubsystemClass.sub_mul] at this
    rw [NS.cls_fun_mul x.sub y.sub, h'.cls_mul top pos big l0, h.cls_mul top pos big l.succ_pos] at this
    grw [← (NS.norm_le_iff.1 near.le).2, (le_inv_smul_iff_of_pos (by positivity)).2 ((le_add_of_nonneg_right (NS.cls_nonneg _)).trans this)]
    exact le_of_eq (by match_scalars; field_simp)
  refine ⟨(l : ℝ)⁻¹ / 2, by positivity, (eventually_gt_atTop 0).mono fun m m0 P C J N D p eq j sub small gen => ?_⟩
  have o := over_around h.1
  have x : (subsystemClassMk C N D).Over V.const V.field := eq ▸ (over_full.2 (Powers.isOver p)).mul (o ..)
  obtain ⟨c, cn, w⟩ := over_subsystemClassMk.1 x
  have y := over_subsystemClassMk.2 ⟨j, sub, w⟩
  have all : exc (C ⊔ J) D = exc N D := by simp only [exc, le_antisymm (sup_le_sup_right (sup_le cn sub) D) (sup_le gen le_sup_right)]
  have r : V.family.Rational fun _ => sys N D := by simpa only [← whole_subsystemClassMk C, eq, whole_mul, whole_full, whole_around] using! p.mul (h.fixed.pow m)
  replace r := (r.of_share (K := fun _ => sys (C ⊔ J) D) one_pos (.of_forall fun _ => ⟨⟨_, _, _, V.const.sup c j, sup_le cn sub, rfl, rfl⟩, by simp [all]⟩)).1
  have z := (h'.isIdeal_mul top m0 h'.le).sub
  grw [← le, ← h'.cls_mul top pos big m0, ← NS.cls_mul (rational_line p u) z]
  refine NS.mk_mono (Covers.cls_le (fun δ d0 => ?_) ((rational_line p u).mul z) (rational_line r u))
  replace small : (subsystemClassMk J N D).share < (l : ℝ)⁻¹ := by
    rw [share_subsys]; exact ((div_le_iff₀ w.2.2).2 small).trans_lt (half_lt_self (by positivity))
  have large : 1 - (l : ℝ)⁻¹ < (subsystemClassMk C N D).share := by
    have := (one_le_div w.2.2).2 (all.ge.trans (excess_sup_le₂ C J D))
    simp only [share_subsys, add_div] at *; linarith
  have t := ((tendsto_binTail_one (share_nonneg _) x.share_le_one large (.of_forall fun q => (Nat.ceil_lt_add_one (a := (1 - (l : ℝ)⁻¹) * q) (by positivity)).le)).const_sub 1).add
    (tendsto_binTail_zero (share_nonneg _) y.share_le_one small (.of_forall fun q => Nat.le_ceil ((l : ℝ)⁻¹ * q)))
  filter_upwards [top.eventually (t.eventually_lt_const (u := δ) (by simpa))] with i t
  have := Blocks.covers_of_le (x.hamming (u i) ⌈(1 - (l : ℝ)⁻¹) * u i⌉₊) ((over_full.2 ((Powers.isOver p).pow (u i))).mul (o ((1 - (l : ℝ)⁻¹) * β) (m * u i))) <|
    eq ▸ (hamming_full_mul_le ..).trans <| SubsystemClass.mul_le_mul le_rfl <| by
      rw [← mul_nsmul]
      refine among_anti _ (Nat.ceil_le.2 ?_)
      push_cast; grw [← Nat.le_ceil, ← Nat.le_ceil]; linarith
  rw [SubsystemClass.sub_mul, sub_full, x.share_hamming] at this
  refine (this.trans (covers_sup_pow x y all (Nat.le_of_lt_succ ?_))).mono t.le
  have a := Nat.ceil_lt_add_one (a := (1 - (l : ℝ)⁻¹) * u i) (by positivity)
  exact (Nat.cast_lt (α := ℝ)).1 (by push_cast; linarith [Nat.ceil_lt_add_one (a := (l : ℝ)⁻¹ * u i) (by positivity)])

end Seed

variable [Complete Ω] [Nonempty ι] (top : Tendsto u 𝒩 atTop) (l0 : 0 < l) (b : 0 < β)
  (h : ∀ X ∈ S, X.Over V.const V.field ∧ (V.family.Rational fun _ => X.whole) ∧ 3 * β < X.share)
  (one : ∀ X ∈ S, ∀ γ ∈ Set.Ioc 0 β, localShare (V.family.scale u) (fun i => around {X} γ (l * u i)) (fun i => around {X} γ (l * u i)) ≤ 0) (ne : S ≠ 0)
include top l0 b h one ne

theorem localShare_around {δ : ℝ} (le : γ ≤ β) (lt : γ < δ) : localShare (V.family.scale u) (fun i => around S γ (l * u i)) (fun i => around S δ (l * u i)) ≤ 0 := by
  induction S using Multiset.induction generalizing γ δ with
  | empty => cases ne rfl
  | cons X S ih =>
  have z := Seed.of_share h ne b
  rw [Multiset.forall_mem_cons] at h one
  have x : Seed V {X} β := .of_share (by simpa using h.1) (by simp) b
  have zero {T} (t : Seed V T β) {γ} (n : γ ≤ 0) (δ) : localShare (V.family.scale u) (fun i => around T γ (l * u i)) (fun i => around T δ (l * u i)) ≤ 0 := by
    have i := t.isIdeal_mul top l0 (n.trans (by positivity))
    refine (localShare_le_divisor i (t.isPart_mul top l0 _)).trans_eq (i.divisor_eq.trans (sub_eq_zero.2 (congrArg _ (funext fun i => ?_))))
    obtain ⟨α, _, X, L, s, -, -, e, -⟩ := exists_layout ((l * u i) • T) 0
    rw [around, Nat.ceil_eq_zero.2 (mul_nonpos_of_nonpos_of_nonneg n (by positivity)), ← e, L.among_eq]; simp [Layout.words]
  have single {γ δ} (le : γ ≤ β) (lt : γ ≤ δ) : localShare (V.family.scale u) (fun i => around {X} γ (l * u i)) (fun i => around {X} δ (l * u i)) ≤ 0 :=
    (le_or_gt γ 0).elim (zero x · _) fun p => (localShare_mono (x.isIdeal_mul top l0 (le.trans x.le)) (x.isPart_mul top l0 _) (x.isPart_mul top l0 _)
      (.of_forall fun _ => around_anti lt)).trans (one.1 _ ⟨p, le⟩)
  obtain rfl | ne := eq_or_ne S 0
  · exact single le lt.le
  have y := Seed.of_share h.2 ne b
  rw [← Multiset.singleton_add] at z ⊢
  obtain ⟨η, e0, e1⟩ := exists_between (sub_pos.2 lt)
  choose F N A anti prod sum using fun i => exists_stair (V := V) (S := (l * u i) • {X}) (T := (l * u i) • S) fun Y m =>
    z.1 Y (Multiset.mem_of_mem_nsmul (n := l * u i) (by rwa [smul_add]))
  let C (a : ℕ) i := F i (⌈a * η * ↑(l * u i)⌉₊, ⌈(δ - (a + 1) * η) * ↑(l * u i)⌉₊)
  have eq (a) : (fun i => subsystemClassMk (C a i) (N i) (A i)) = (fun i => around {X} (a * η) (l * u i)) * fun i => around S (δ - (a + 1) * η) (l * u i) := funext fun i => prod i _
  have part (a) : IsPart (V.family.scale u) fun i => subsystemClassMk (C a i) (N i) (A i) := eq a ▸ (x.isPart_mul top l0 _).mul (y.isPart_mul top l0 _)
  have r : (V.family.scale u).Rational fun i => sys (N i) (A i) := by simpa using (part 0).whole
  have c (a) := (part a).isOver.mono fun i h => (over_subsystemClassMk.1 h).imp_right And.left
  have k := z.isIdeal_mul top l0 (le.trans z.le)
  refine (localShare_mono k (z.isPart_mul top l0 _) (isPart_subsystemClassMk r (((eventually_all_finset _).2 fun a _ => c a).mono fun i c =>
    ⟨Class.finsetSup _ fun a m => (c a m).1, Finset.sup_le fun a m => (c a m).2⟩)) (.of_forall fun i => ?_)).trans
    ((localShare_finsetSup_le (s := Iic ⌈δ / η⌉₊) k r fun a _ => c a).trans (sum_nonpos fun a _ => ?_))
  · rw [around, smul_add, sum]
    have k0 : (0 : ℝ) < ↑(l * u i) ∨ l * u i = 0 := by norm_cast; omega
    refine subsystemClassMk_le (Finset.sup_le fun p m => le_sup_of_le (mem_Iic.2 (min_le_right ⌊p.1 / (η * ↑(l * u i))⌋₊ _)) (anti i ?_))
    obtain k0 | k0 := k0.symm
    · simp [k0, Prod.le_def]
    have tot : δ * ↑(l * u i) ≤ p.1 + p.2 := mod_cast Nat.ceil_le.1 (HasAntidiagonal.mem_antidiagonal.1 m).ge
    generalize ((l * u i : ℕ) : ℝ) = w at k0 tot
    refine ⟨Nat.ceil_le.2 ?_, Nat.ceil_le.2 ?_⟩
    · grw [min_le_left, Nat.floor_le (by positivity)]; exact le_of_eq (by field_simp)
    obtain e | e := min_choice ⌊p.1 / (η * w)⌋₊ ⌈δ / η⌉₊ <;> rw [e]
    · linarith [(div_lt_iff₀ (mul_pos e0 k0)).1 (Nat.lt_floor_add_one (p.1 / (η * w)))]
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith [(div_le_iff₀ e0).1 (Nat.le_ceil (δ / η))]) k0.le).trans p.2.cast_nonneg
  obtain ⟨θ, hi, lo, p⟩ : ∃ θ, (θ ≤ a * η ∧ θ ≤ β) ∧ γ - θ ≤ β ∧ (γ - θ ≤ 0 ∨ γ - θ < δ - (a + 1) * η) := by
    have : 0 ≤ a * η := by positivity
    exact ⟨min γ (a * η), by clear * - this le e1 b; grind⟩
  have i := x.isIdeal_mul top l0 (hi.2.trans x.le); have j := y.isIdeal_mul top l0 (lo.trans y.le)
  refine (localShare_anti (i.mul j) k (.of_forall fun _ => (among_mul_le ..).trans ?_) (part a)).trans (eq a ▸ (localShare_mul_mul i j (x.isPart_mul top l0 _)
    (y.isPart_mul top l0 _)).trans (add_nonpos (single hi.2 hi.1) (p.elim (zero y · _) (ih h.2 one.2 ne lo))))
  rw [← smul_add]
  exact among_anti _ (le_trans (by simp [← add_mul]) (Nat.ceil_add_le ..))

theorem localShare_around_self (pos : ∀ i, 0 < u i) (big : ∃ Z, (V.family.Rational fun _ => Z) ∧ 0 < (NS.cls (V.family.scale u) fun i => Z ^ u i).vol) :
    localShare (V.family.scale u) (fun i => around S β (l * u i)) (fun i => around S β (l * u i)) = 0 := by
  have z := Seed.of_share h ne b
  have x := z.isIdeal_mul top l0 z.le
  refine le_antisymm (NS.le_of_forall_le_add (NS.H _) fun ε e => ?_) (localShare_nonneg x x.1)
  obtain ⟨γ, ⟨lo, hi⟩, near⟩ := (z.smul l0).exists_gt top pos big e
  obtain ⟨γ, rfl⟩ : ∃ δ, δ * l = γ := ⟨γ / l, by field_simp⟩
  field_simp at lo hi
  have y := z.isIdeal_mul (γ := γ) top l0 (by linarith)
  have a := localShare_triangle x y x.1
  have c := localShare_around top l0 b h one ne le_rfl lo
  simp only [around_smul] at near
  simp only [localShare, x.divisor_eq, y.divisor_eq, whole_around, divisor_add_comm (fun i => around S γ (l * u i))] at a c ⊢
  class_combination a + c + c + near

end RankTwoForms.Hybrid
