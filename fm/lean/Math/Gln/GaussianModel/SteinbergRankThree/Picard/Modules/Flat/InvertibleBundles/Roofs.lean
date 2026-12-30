import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.InvertibleBundles.Defs
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.InvertibleBundles.WidthAdditivity

namespace SteinbergRankThree.Picard.Modules.Inverse

open GaussianFoundations GaussianFoundations.Galois Maass Hodge Variety Family Pads Filter Topology Finset

def multiples : Filter ℕ where
  sets := {T | ∃ N > 0, ∀ m > 0, N * m ∈ T}
  univ_sets := ⟨1, by simp⟩
  sets_of_superset h s := h.imp fun _ h => ⟨h.1, fun m p => s (h.2 m p)⟩
  inter_sets := fun ⟨N, p, h⟩ ⟨M, q, k⟩ => ⟨N * M, by positivity, fun m z =>
    ⟨mul_assoc N M m ▸ h _ (by positivity), by rw [mul_comm N, mul_assoc]; exact k _ (by positivity)⟩⟩

theorem multiples_le : multiples ≤ atTop := fun _ h => let ⟨N, h⟩ := mem_atTop_sets.1 h
  ⟨N + 1, N.succ_pos, fun _ p => h _ (N.le_succ.trans (Nat.le_mul_of_pos_right _ p))⟩

theorem multiples_mul {Q : ℕ → Prop} {N} (p : 0 < N) : (∀ᶠ m in multiples, Q (N * m)) → ∀ᶠ m in multiples, Q m :=
  fun ⟨M, q, h⟩ => ⟨N * M, by positivity, fun m z => (mul_assoc N M m).symm ▸ h m z⟩

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} {w b η γ δ Λ : ℝ} {j k t : ℕ}

theorem eventually_of_family (V : Variety Ω) {Q : ℕ → Prop} (z : 0 < w)
    (h : ∀ (𝓕 : Family V) (m : ℕ → ℕ), (∀ n, 𝓕.unit n = w * m n) → ∀ᶠ n in 𝓕.𝒰, Q (m n)) : ∀ᶠ m in multiples, Q m := by
  refine multiples_le (by_contra fun c => ?_)
  choose m l c using frequently_atTop'.1 (not_eventually.1 c)
  exact c _ (h (ofUnit V (w * m ·) (fun n => by have := (l n).pos; positivity)
    ((tendsto_natCast_atTop_iff.2 (tendsto_atTop_mono (l · |>.le) tendsto_id)).const_mul_atTop z)) m fun _ => rfl).exists.choose_spec

variable [Complete Ω] {X Z q : Sys Ω}

theorem exists_isRoof_cls_mem_nhds {U} (x : V.Finite X) (z : V.Finite Z) (l : V.cls X ≤ V.cls Z) (t : Timelike (V.cls Z)) (o : U ∈ 𝓝 (V.cls Z)) :
    ∃ m > 0, ∃ R, V.IsRoof R (X ^ m) (Z ^ m) ∧ ((m : ℕ) : ℝ)⁻¹ • V.cls R ∈ U := by
  obtain ⟨ρ, p, s⟩ := Metric.mem_nhds_iff.1 o
  obtain ⟨C, c, h⟩ := t.exists_norm_le
  obtain ⟨ε, e, small⟩ := ((Continuous.tendsto (f := fun ε => C * (2 * ε ^ 2 + (V.cls Z ⬝ V.cls Z) * ε)) (by fun_prop) 0).eventually_lt_const
    (u := ρ ^ 2) (by simp [p])).exists_gt
  obtain ⟨m, m0, R, r, d⟩ := exists_isRoof_pow_riemann x z l z t.1 e
  refine ⟨m, m0, R, r, s (mem_ball_iff_norm.2 (lt_of_pow_lt_pow_left₀ 2 p.le ((h _).trans_lt (small.trans_le' ?_))))⟩
  have up : V.cls Z ≤ (m : ℝ)⁻¹ • V.cls R := (le_inv_smul_iff_of_pos (by positivity)).2
    (cls_pow z m ▸ cls_le_of_covers r.finite (by simpa using r.right.covers V.polarised_const_rich (z.over.pow m) r.finite.over))
  have lo := (nef_cls Z).dot_le up
  have hi := ((nef_cls R).smul (inv_nonneg.2 m.cast_nonneg)).dot_le up
  rw [← inv_mul_le_iff₀ (by positivity), ← dot_smul] at d
  generalize (m : ℝ)⁻¹ • V.cls R = a at *
  have := t.1
  rw [sub_eq_add_neg (2 * _), ← mul_neg]
  gcongr <;> simp only [dot_sub, sub_dot] <;> linarith

theorem exists_isRoof_of_near_cls {ξ : V.Cl} {U} (t : Timelike ξ) (o : U ∈ 𝓝 ξ) : ∃ U' ∈ 𝓝 ξ, ∀ ⦃X Z⦄ ⦃w : ℝ⦄, 0 < w → V.Finite X → V.Finite Z →
    w⁻¹ • V.cls X ∈ U' → w⁻¹ • V.cls Z ∈ U' → ∃ m > 0, ∃ R, V.IsRoof R (X ^ m) (Z ^ m) ∧ (w * (m : ℕ))⁻¹ • V.cls R ∈ U := by
  obtain ⟨M, o, p⟩ := ((((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1).smul_const ξ).eventually_mem
    (s := interior U) (by simpa)).and (eventually_gt_atTop 0) |>.exists
  have : ∀ᶠ a : V.Cl × V.Cl in 𝓝 (ξ, ξ), Timelike a.2 ∧ Timelike ((M + 1 : ℝ) • a.2 - (M : ℝ) • a.1) ∧ (1 + (M : ℝ)⁻¹) • a.2 ∈ interior U :=
    (continuousAt_snd.eventually t.eventually).and (((Continuous.tendsto' (by fun_prop) _ _ (by module)).eventually t.eventually).and
      (ContinuousAt.eventually_mem (by fun_prop) (isOpen_interior.mem_nhds o)))
  rw [nhds_prod_eq] at this
  refine (mem_prod_self_iff.1 this).imp fun U' ⟨o, h⟩ => ⟨o, fun X Z w w0 x z a b => ?_⟩
  obtain ⟨t, l, o⟩ := h (Set.mk_mem_prod a b)
  obtain ⟨m, m0, R, r, e⟩ := exists_isRoof_cls_mem_nhds (U := ((w * M)⁻¹ • ·) ⁻¹' U) (x.pow M) (z.pow (M + 1))
    (by simpa [cls_pow x, cls_pow z, smul_comm _ w⁻¹, w0] using l.nonneg)
    ((nef_cls _).timelike (by simpa [cls_pow z, w0, M.cast_add_one_pos] using t.1))
    ((continuous_const_smul _).tendsto' _ _ (by simp only [cls_pow z, smul_smul]; push_cast; congr 1; field_simp) (mem_interior_iff_mem_nhds.1 o))
  exact ⟨M * m, by positivity, R, ⟨r.finite, pow_mul X M m ▸ r.left, by
    exact ((incl_pow z (Nat.mul_le_mul_right m M.le_succ)).trans (pow_mul Z _ m ▸ r.right) le_rfl).mono (by linarith)⟩, by
      rw [Set.mem_preimage, smul_smul] at e; convert e using 2; push_cast; ring⟩

theorem pow_incl (h : Sys.Incl V.const 0 X Z) : ∀ m : ℕ, Sys.Incl V.const 0 (X ^ m) (Z ^ m)
  | 0 => by simpa using .refl ..
  | m + 1 => by simpa [pow_succ] using (pow_incl h m).mul h le_rfl

theorem eventually_full {B} {ξ : V.Cl} (b : IsBundle B ξ) (l : 0 ≤ ξ ⬝ ξ) (e : 0 < η) (d : 0 < δ) : ∀ᶠ n in atTop, ∀ᶠ t : ℕ in multiples,
    ∀ᶠ p in V.pads (η * t), ∀ u : ℕ → ℝ, u n = t → ξ ⬝ ξ - δ ≤ (p.1 * B u n).hull V.const (p.2 * t ^ 2 * (ξ ⬝ ξ)) / (p.2 * t ^ 2) := by
  filter_upwards [b.near (((continuous_id.hodgeDot continuous_id).tendsto ξ).eventually_const_lt (sub_lt_self _ d))] with n h
  obtain ⟨N, ⟨X, _, x, -, big, -, h⟩, z⟩ := (h.and (eventually_gt_atTop 0)).exists
  refine multiples_mul z (eventually_of_family V (Nat.cast_pos.2 z) fun 𝓕 m unit => ?_)
  obtain ⟨pure, vol⟩ := pure_fixed (Nat.cast_pos.2 z) unit x
  filter_upwards [eventually_lt_term (c := ξ ⬝ ξ - δ) pure.rational.over.sourced e l (by
    simpa [pure.hull_eq l, vol, d, sq, mul_assoc] using big)] with i k
  simp only [Nat.cast_mul, ← unit]
  filter_upwards [k, 𝓕.pad_over e i] with p k ⟨o, z⟩ u e
  refine k.le.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  simpa [mul_comm p.1] using (h u _ (e.trans (unit i))).1.covers V.polarised_const_rich (x.over.pow _) (b.finite u n).over _ o.top _ (by positivity)

variable [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var) [v.Pointed]

def HasFewFunctions₂ (γ w : ℝ) (X : Sys Ω) : Prop :=
  ∀ᶠ p in v.variety.pads (γ ^ 2 / 2 * w), (p.1 * X).hull v.variety.const (p.2 * w ^ 2 * (3 / 2)) ≤ p.2 * w ^ 2 * (1 + 5 * γ)

def Cert (k : ℕ) (q : Sys Ω) (w : ℕ) (Z : Sys Ω) : Prop := ∃ R : Sys Ω, R.Over v.variety.const v.variety.field ∧ ∀ r ∈ Ioc 0 k,
  Sys.Incl v.variety.const (r : ℝ)⁻¹ (q ^ w) R ∧ Sys.Incl v.variety.const (r : ℝ)⁻¹ Z R ∧
    ∀ s ∈ Ioc 0 k, HasFewFunctions₂ v (r : ℝ)⁻¹ (w + w / s) (R * q ^ ⌈(w / s : ℝ)⌉₊)

variable {v} {𝓕 : Family v.variety} {N R : ℕ → Sys Ω}

theorem Cert.mono (h : Cert v k q t Z) (l : j ≤ k) : Cert v j q t Z := h.imp (by grind)

theorem Even.eventually_hasFewFunctions (n : Even 𝓕 N 1) (r : 𝓕.Rational R) (b0 : 0 < b) (γ0 : 0 < γ) (γ1 : γ ≤ 1)
    (full : (1 - γ ^ 2 / 8) ^ 2 * b ^ 2 ≤ 𝓕.hull R ((1 - γ ^ 2 / 8) ^ 2 * b ^ 2)) (le : 𝓕.inter N R ≤ (1 + γ ^ 2 / 8) * b) :
    ∀ᶠ n in 𝓕.𝒰, HasFewFunctions₂ v γ (b * 𝓕.unit n) (R n) := by
  have s : γ ^ 2 ≤ 1 := pow_le_one₀ γ0.le γ1
  have w : 0 < γ ^ 2 / 2 * b := by positivity
  rw [← mul_pow] at full
  filter_upwards [eventually_term_le n.rational (by simpa using n.vol_eq) r (mul_pos (by linarith) b0) γ0 γ1 w full (by nlinarith)
    ((pads_stack 𝓕 _).mono fun _ h => (even_of_stack h).good n w), r.over] with i h r
  rw [HasFewFunctions₂, ← mul_assoc]
  filter_upwards [h, 𝓕.pad_over w i] with p h o
  have z := mul_pos o.2 (pow_pos (𝓕.unit_pos i) 2)
  have lo : 3 / 4 ≤ (1 - γ ^ 2 / 8) ^ 2 := by nlinarith
  have hi : (1 - γ ^ 2 / 8) ^ 2 ≤ 1 := by nlinarith
  have := ((isHull_term (i := (i, p)) r.source o).mono (Λ := 3 / 2 * b ^ 2) (by positivity) (by linear_combination 2 * b ^ 2 * lo)).trans h
  grw [mul_pow, hi, Family.term, div_le_iff₀ z] at this
  convert this using 1 <;> ring_nf

theorem hull_le_sq_of_few (r : 𝓕.Over R) (b0 : 0 < b) (full : b ^ 2 ≤ 𝓕.hull R (b ^ 2))
    (h : ∀ k : ℕ, 0 < k → ∀ᶠ n in 𝓕.𝒰, HasFewFunctions₂ v (k : ℝ)⁻¹ (b * 𝓕.unit n) (R n)) (l : 0 ≤ Λ) : 𝓕.hull R Λ ≤ b ^ 2 := by
  have p : 0 ≤ 3 / 2 * b ^ 2 := by positivity
  have : 𝓕.hull R (3 / 2 * b ^ 2) ≤ (1 + 5 * 0) * b ^ 2 := by
    refine ge_of_tendsto (((tendsto_inv_atTop_nhds_zero_nat.const_mul 5).const_add 1).mul_const _) ((eventually_gt_atTop 0).mono fun k z => ?_)
    have w : 0 < (k : ℝ)⁻¹ ^ 2 / 2 * b := by positivity
    refine (hull_le_hullAt r.sourced w p).trans (hullAt_le_of_eventually r.sourced w p ((h k z).mono fun n h => ?_))
    rw [HasFewFunctions₂, ← mul_assoc] at h
    filter_upwards [h, 𝓕.pad_over w n] with p h o
    rw [Family.term, div_le_iff₀ (mul_pos o.2 (pow_pos (𝓕.unit_pos n) 2))]
    convert h using 1 <;> ring_nf
  obtain a | a := le_total Λ (3 / 2 * b ^ 2)
  · linarith [hull_mono r l a]
  · linarith [r.isHull.concaveOn.right_le_of_le_left'' (x := b ^ 2) (sq_nonneg b) l (by nlinarith) a (by linarith)]

variable (v) in
theorem eventually_hasFewFunctions_pow (γ0 : 0 < γ) (γ1 : γ ≤ 1) : ∀ᶠ ξ in 𝓝 v.H, ∀ ⦃X⦄ ⦃w : ℝ⦄, 0 < w → v.variety.Finite X → w⁻¹ • v.variety.cls X = ξ →
    ∀ᶠ m : ℕ in multiples, HasFewFunctions₂ v γ (w * m) (X ^ m) := by
  have s : γ ^ 2 ≤ 1 := pow_le_one₀ γ0.le γ1
  have one : v.H ⬝ v.H = 1 := by simp
  filter_upwards [((continuous_id.hodgeDot continuous_id).tendsto' v.H 1 one).eventually_const_le (u := (1 - γ ^ 2 / 8) ^ 2) (by nlinarith [pow_pos γ0 2]),
    ((continuous_const.hodgeDot continuous_id).tendsto' v.H 1 one).eventually_le_const (u := 1 + γ ^ 2 / 8) (by simp [γ0])]
  rintro _ lo hi X w z x rfl
  refine eventually_of_family v.variety z fun 𝓕 m unit => ?_
  obtain ⟨T⟩ := nonempty_thinning v z
  obtain ⟨pure, vol⟩ := pure_fixed z unit x
  have n : Even 𝓕 (fun n => T.q n ^ m n) 1 := inv_mul_cancel₀ z.ne' ▸ T.even (tendsto_const_nhds.congr fun n => by grind [𝓕.unit_pos n])
  simpa only [one_mul, unit] using n.eventually_hasFewFunctions pure.rational one_pos γ0 γ1
    (by rw [pure.hull_eq (by positivity), vol]; simpa [sq w, mul_assoc] using lo)
    (by simpa [inter_fixed z unit one (T.tendsto.mono_left 𝓕.le_atTop) (T.stack · |>.finite) n.rational (by simpa using n.vol_eq) x] using hi)

namespace Thinning

variable (T : Thinning v 1)

theorem even_ceil (𝓕 : Family v.variety) (z : 0 ≤ b) : Even 𝓕 (fun n => T.q n ^ ⌈b * 𝓕.unit n⌉₊) b := by
  simpa using T.even ((tendsto_nat_ceil_mul_div_atTop z).comp 𝓕.large)

theorem eventually_roofs_of_isBundle {B} (b : IsBundle B ((j : ℝ) • v.H)) (j0 : 0 < j) (k) :
    ∀ᶠ n in atTop, ∀ᶠ t : ℕ in multiples, ∀ u : ℕ → ℝ, u n = t → Cert v k (T.q n) (j * t) (B u n) := by
  obtain ⟨ρ, p, few⟩ := Metric.eventually_nhds_iff_ball.1 ((eventually_all_finset (Ioc 0 k)).2 fun r m =>
    eventually_hasFewFunctions_pow v (γ := (r : ℝ)⁻¹) (by simp_all) r.cast_inv_le_one)
  obtain ⟨U, o, roof⟩ := exists_isRoof_of_near_cls v.tower.timelike_H (Metric.ball_mem_nhds _ p)
  have t := one_smul ℝ v.H ▸ T.tendsto
  filter_upwards [b.near ((continuous_const_smul (j : ℝ)⁻¹).tendsto' _ _ (inv_smul_smul₀ (by positivity) _) o), t.eventually_mem o,
    t.eventually_mem (Metric.ball_mem_nhds _ p)] with n h near ball
  obtain ⟨N, ⟨_, Y, -, y, -, mem, incl⟩, N0⟩ := (h.and (eventually_gt_atTop 0)).exists
  have f := (T.stack n).finite
  obtain ⟨m, m0, R, r, mem⟩ := roof (w := (j * N : ℕ)) (by positivity) y (f.pow (j * N))
    (by rwa [Nat.cast_mul, mul_inv, mul_smul]) (by rwa [cls_pow f, inv_smul_smul₀ (by positivity)])
  have (a) (i : a ∈ Ioc 0 k) (s) (s0 : s ∈ Ioc 0 k) : ∀ᶠ l : ℕ in multiples,
      letI w : ℕ := j * (N * (m * l)); HasFewFunctions₂ v (a : ℝ)⁻¹ (w + w / s) (R ^ l * T.q n ^ ⌈(w / s : ℝ)⌉₊) := by
    replace s0 := (mem_Ioc.1 s0).1
    refine multiples_mul s0 ((few _ (convex_ball _ _ mem ball (by positivity : 0 ≤ (s / (s + 1) : ℝ)) (by positivity : 0 ≤ (1 / (s + 1) : ℝ)) (by field_simp))
      a i (w := j * N * m * (s + 1)) (by positivity) ((r.finite.pow s).mul (f.pow (j * N * m))) ?_).mono fun l h => ?_)
    · rw [cls_mul (r.finite.pow _) (f.pow _), cls_pow r.finite, cls_pow f]
      match_scalars <;> field_simp
    · rw [show ((j * (N * (m * (s * l))) : ℕ) / s : ℝ) = (j * N * m * l : ℕ) by push_cast; field_simp, Nat.ceil_natCast, pow_mul, pow_mul _ _ l, ← mul_pow]
      convert h using 1; push_cast; ring
  simp only [← eventually_all_finset] at this
  refine multiples_mul N0 (multiples_mul m0 (this.mono fun l h u e => ⟨R ^ l, r.finite.over.pow l, fun a i => ⟨?_, ?_, h a i⟩⟩))
  · simpa only [pow_mul] using (pow_incl r.right l).mono (by positivity)
  · exact ((incl u (m * l) (mod_cast e)).2.trans (pow_mul Y m l ▸ pow_incl r.left l) le_rfl).mono (by simp)

theorem eventually_stack_roofs_of_isRoof {m : ℕ → ℕ} {A i} (h : Roofs 𝓕 (fun n => T.q n ^ m n) A i γ) (unit : ∀ n, 𝓕.unit n = m n) (A0 : 0 < A) (le : i ≤ A)
    (near : (1 - γ) * A ≤ i) (γ0 : 0 < γ) (γ1 : 16 * γ ≤ (k : ℝ)⁻¹ ^ 2) :
    ∀ᶠ n in 𝓕.𝒰, ∀ Z, Stack v Z (A * 𝓕.unit n) 1 → Cert v k (T.q n) (A * m n) Z := eventually_forall_of_seq fun L l => by
  have e : Even 𝓕 (fun n => T.q n ^ m n) 1 := by simpa [unit] using T.even_ceil 𝓕 zero_le_one
  obtain ⟨R, Y, σ, r, y, f, sub, big, degree⟩ := h L l
  replace l := even_of_stack l
  have incl := f.incl.trans (incl_mul R (e.rational.over.pow (A - i)))
  have r' := r.mul (e.rational.pow (A - i))
  have small {a} (m : a ∈ Ioc 0 k) : 16 * γ ≤ (a : ℝ)⁻¹ ^ 2 := by obtain ⟨_, _⟩ := mem_Ioc.1 m; exact γ1.trans (by gcongr)
  have (a) (x : a ∈ Ioc 0 k) (s) (_ : s ∈ Ioc 0 k) := have q := T.even_ceil 𝓕 (b := A / s) (by positivity)
    e.eventually_hasFewFunctions (b := A + A / s) (γ := (a : ℝ)⁻¹) (r'.mul q.rational) (by positivity) (by simp_all) a.cast_inv_le_one
      (le_trans (by
        have : (a : ℝ)⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) a.cast_inv_le_one
        rw [(l.mul q).hull_eq (by positivity) (by positivity)]
        exact le_min (mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [small x])) le_rfl)
        (((incl.covers l.rational.over r'.over).mul_right q.rational.over).hull_le (r'.mul q.rational).over (l.mul q).rational.over (by positivity))) (by
        rw [inter_mul e.rational r' q.rational, inter_mul e.rational r (e.pow _).rational, q.inter_eq e (by positivity),
          (e.pow _).inter_eq e (by positivity), Nat.cast_sub le]
        have : (0 : ℝ) ≤ (a : ℝ)⁻¹ ^ 2 * (A / s) := by positivity
        linear_combination degree + near + (A / 8 : ℝ) * small x + this / 8)
  simp only [← eventually_all_finset] at this
  filter_upwards [this, r.over, r'.over, y, incl γ γ0, sub.sub, sub.share.eventually_const_le (u := 1 - 2 * γ) (by linarith)] with n few r r' y incl sub share
  refine ⟨_, r', fun a x => ?_⟩
  have s := (small x).trans (pow_le_of_le_one (by positivity) a.cast_inv_le_one two_ne_zero)
  refine ⟨?_, incl.mono (by linarith), fun s z => by convert few a x s z using 1 <;> simp only [Pi.mul_apply, unit, Nat.cast_mul] <;> ring_nf⟩
  have : Sys.Incl v.variety.const (2 * γ) (Y n * (T.q n ^ m n) ^ i) (R n) := by
    obtain ⟨C, N, A, -, l, e, e'⟩ := sub
    rw [le_div_iff₀ r.pos] at share
    simp only [Pi.mul_apply, Pi.pow_apply] at e share
    simp only [← e, ← e', Sys.rank_sys] at share ⊢
    exact Sys.incl_sys l (by have := exc_nonneg N A; rw [dist_self]; positivity) (by linarith)
  rw [pow_mul', ← pow_mul_pow_sub _ le]
  exact (((Sys.incl_mul v.variety.polarised_const_rich v.variety.swaps _ y).trans (mul_comm (Y n) _ ▸ this) le_rfl).mono (by linarith)).mul_right _

theorem eventually_roofs_thin_products (k0 : 0 < k) {N : ℕ → ℕ} (p : ∀ n, 0 < N n) : ∀ᶠ n in hyperfilter ℕ, ∃ m : ℕ+, ∀ j ∈ Ioc 0 k,
    ∀ Z, Stack v Z (j * (N n * m : ℕ)) 1 → Cert v k (T.q n) (j * (N n * m)) Z := by
  let 𝓕 := ofUnit v.variety (fun n => (N n * (n + 1) : ℕ)) (fun n => by have := p n; positivity)
    (tendsto_natCast_atTop_iff.2 (tendsto_atTop_mono (fun n => n.le_succ.trans (Nat.le_mul_of_pos_left _ (p n))) tendsto_id))
  have unit (n) : 𝓕.unit n = (N n * (n + 1) : ℕ) := rfl
  have e := T.even_ceil 𝓕 zero_le_one
  simp only [one_mul, unit, Nat.ceil_natCast] at e
  have γ0 : 0 < (k : ℝ)⁻¹ ^ 2 / 16 := by positivity
  obtain ⟨a, ⟨A, i, A0, le, near, h⟩, a0⟩ := ((e.frequently_roofs γ0
    (by linarith [pow_le_one₀ (n := 2) (by positivity) (k.cast_inv_le_one (α := ℝ))])).and_eventually slow_pos).exists
  obtain ⟨f, t, h⟩ := h
  obtain ⟨b, b0, large, small⟩ := (slow_pos.and (slow_tendsto.and (slow_le ((Nat.tendsto_div_const_atTop k0.ne').comp t)))).exists
  have (j) (m : j ∈ Ioc 0 k) := have j0 := (mem_Ioc.1 m).1
    have z (n) : 0 < b n * j := mul_pos (b0 n) j0
    T.eventually_stack_roofs_of_isRoof (𝓕 := (𝓕.scale a).scale (b · * j)) (k := k) (m := fun n => N n * (n + 1) * a n * (b n * j))
      (by simpa only [← pow_mul] using h (b · * j) z (large.atTop_mul_const' j0) (small.mono fun n l =>
        (Nat.mul_le_mul l (mem_Ioc.1 m).2).trans (Nat.div_mul_le_self ..)) |> Set.mem_ofPred.1)
      (fun n => by rw [unit_scale _ z, unit_scale _ a0, unit]; norm_cast) A0 le near γ0 (by linarith)
  filter_upwards [(eventually_all_finset _).2 this] with n h
  refine ⟨⟨A * (n + 1) * a n * b n, by have := a0 n; have := b0 n; positivity⟩, fun j m => ?_⟩
  have := h j m
  rw [unit_scale _ fun n => mul_pos (b0 n) (mem_Ioc.1 m).1, unit_scale _ a0, unit] at this
  convert this using 3 <;> simp only [PNat.mk_coe] <;> push_cast <;> ring

end Thinning

end SteinbergRankThree.Picard.Modules.Inverse
