import Gln.GaussianModel.FormsAsCovers.SheafTests.GlobalAtlas.Defs
import Gln.GaussianModel.FormsAsCovers.SheafTests.FlatCoordinates.EntryTimes
import Gln.GaussianModel.FormsAsCovers.SheafTests.SumOverPatches

noncomputable section
namespace FormsAsCovers.Tests.Global
open Grand Grand.𝔸 Grand.Limit FormsAsCovers.Tube NumberField Filter Topology Space
open scoped Matrix.Norms.Operator
open MvPolynomial (X)
variable {n N : ℕ} {P : Type} [Divisors P] {S : Set P} {c : P → Chain n} {τ : P → ℝ → ℝ}

def columns (a : Matrix (Fin n) (Fin n) ℝ) : Flat.Label n := fun i j => a j i

theorem columns_one : columns 1 = Flat.std (n := n) := by ext; simp [columns, Flat.std, Matrix.one_apply, Pi.single_apply]
@[simp] theorem frame_columns (g : GL (Fin n) ℝ) : Flat.frame (columns g.1) = g := (dite_eq_left g.isUnit).trans (Units.ext rfl)

theorem exists_absorb {f : ℕ → P → ℝ} {M : ℝ} {m : ℕ} (h : ∀ l, IsConvex (f l)) (s : ∀ l : ℕ, SizeLE (f l) (M * (l + 1) ^ m)) :
    ∃ H : P → ℝ, ∀ l : ℕ, IsConvex fun p => (l + 1) ^ (m + 2) * H p - f l p := by
  have sum : Summable fun l : ℕ => M * ((l + 1 : ℝ) ^ 2)⁻¹ :=
    .mul_left M (by simpa using (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two))
  have le (l : ℕ) : SizeLE (fun p => ((l + 1 : ℝ) ^ (m + 2))⁻¹ * f l p) (M * ((l + 1 : ℝ) ^ 2)⁻¹) := fun p => by
    grw [norm_mul, s l p, Real.norm_of_nonneg (by positivity), pow_add]; apply le_of_eq; field_simp
  refine ⟨fun p => ∑' l : ℕ, ((l + 1 : ℝ) ^ (m + 2))⁻¹ * f l p, fun l => ?_⟩
  have := (IsConvex.tsum (T := {j // j ∉ ({l} : Finset ℕ)}) (fun j => (h j).const_mul (by positivity)) (fun j => le j) (sum.subtype _)).const_mul
    (by positivity : 0 ≤ (l + 1 : ℝ) ^ (m + 2))
  convert this using 2 with p
  beta_reduce
  rw [← ((sum.mul_right (majorant p)).of_norm_bounded (le · p)).sum_add_tsum_subtype_compl {l}, Finset.sum_singleton, mul_add,
    mul_inv_cancel_left₀ (by positivity), add_sub_cancel_left]

structure IsSide (P : Type) [Divisors P] (side : Chain n → (Fin n → ℤ) → ℝ) : Prop where
  change (γ) {t} : t ≠ 0 → ∃ t' ≠ 0, ∀ c x y, Stays (look c x) → y.1 = x.1 * intCastGL ℝ γ → side (look c y) t = side (look c x) t'
  flat {c : P → Chain n} {t t'} : Flat.IsUnits c → t ≠ 0 → t' ≠ 0 → ∀ᶠ ε in 𝓝[>] 0, ∀ Z g, Flat.Near c ε Z g → ∀ C,
    (∀ p ∈ Z, |side (Flat.seen (c p) (g p)) t - side (Flat.seen (c p) (g p)) t'| ≤ C * duration (Flat.seen (c p) (g p))) →
    Flat.FlatAt Z fun p => side (Flat.seen (c p) (g p)) t - side (Flat.seen (c p) (g p)) t'

theorem isSide_left : IsSide P (age (n := n)) :=
  ⟨fun γ t z => ⟨γ.1.mulVec t, fun e => z (by simpa using congrArg γ⁻¹.1.mulVec e), fun _ _ _ s e => (change_basis s e).2.2.1 t⟩,
    fun U a b => (U.flat_age a b).mono fun _ h Z g k _ _ => h Z g k⟩

theorem isSide_right : IsSide P fun c : Chain n => age c.mirror :=
  ⟨fun γ t z => ⟨Matrix.vecMul t γ⁻¹.1, fun e => z (by simpa using congrArg (Matrix.vecMul · γ.1) e), fun _ _ _ s e => (change_basis s e).2.2.2 t⟩,
    fun U a b => U.flat_coage a b⟩

theorem IsSide.flatOn {side t t'} (h : IsSide P side) (U : Flat.IsUnits c) (a : t ≠ 0) (b : t' ≠ 0) : ∃ ε > 0, ∀ (W : Set S) (g : S → GL (Fin n) ℝ) u,
    (∀ p ∈ W, dist (columns (g p).1) Flat.std ≤ ε ∧ Stays (look (c p) (g p, 1)) ∧ |u p| ≤ duration (look (c p) (g p, 1)) ∧
      side (look (c p) (g p, 1)) t - side (look (c p) (g p, 1)) t' = u p) → (space S).FlatOn W u := by
  obtain ⟨ε, k, pos⟩ := ((h.flat U a b).and self_mem_nhdsWithin).exists
  refine ⟨ε, pos, fun W g u s => ?_⟩
  obtain ⟨g', e⟩ : ∃ g' : P → Flat.Label n, ∀ p : S, g' p = columns (g p).1 := ⟨_, Subtype.val_injective.extend_apply (fun p => columns (g p).1) 0⟩
  obtain ⟨⟨v, a, x⟩, w, b, y⟩ := k (Subtype.val '' W) g' ⟨by rintro _ ⟨p, m, rfl⟩; simp [e, s p m], by rintro _ ⟨p, m, rfl⟩; simp [e, seen_eq, s p m]⟩ 1
    (by rintro _ ⟨p, m, rfl⟩; simp [e, seen_eq, s p m])
  exact ⟨⟨_, ⟨v, a, rfl⟩, fun p m => by simp [← x ⟨p, m, rfl⟩, e, seen_eq, s p m]⟩, _, ⟨w, b, rfl⟩, fun p m => by
    simp only [Function.comp, ← y ⟨p, m, rfl⟩, e, seen_eq, frame_columns, s p m, Pi.neg_apply]⟩

theorem isUnits_look (U : Flat.IsUnits c) (x) : Flat.IsUnits fun p => look (c p) x := U.smul (adelic x)⁻¹

theorem isUnits_view [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] (U : Flat.IsUnits c) (h) : Flat.IsUnits fun p => view (c p) h :=
  U.smul (h * ratGL (coords n).mat)⁻¹

namespace Charts
variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero N] (K : Charts S c τ N) {i j : frames n} {p : S} {f : Lattices n N → ℝ}

def point (h : frames n) (p : S) : Lattices n N := span N (move h.1 ((K.patch h).label p))

def core (h : frames n) : Set (Lattices n N) := {z | ∃ g : GL (Fin n) ℝ, span N (h.1 * (g, 1)) = z ∧ ‖g.1 - 1‖ ≤ K.δ}

theorem of_core (q : 0 < (K.patch j).e p) (m : K.point j p ∈ K.core i) :
    (K.patch i).e p = duration (look (view (c p) 1) (move j.1 ((K.patch j).label p))) - (view (c p) 1).zp N ∧ K.point i p = K.point j p := by
  obtain ⟨g, e, l⟩ := m
  obtain ⟨s, a, d⟩ := same_tube (x := move j.1 ((K.patch j).label p)) e.symm ((K.isChart j).stays q) ((K.isChart j).accurate q)
  obtain ⟨x, y⟩ := (K.isChart i).core l s a (by linarith [(K.isChart j).le q])
  exact ⟨by linarith, by rw [← e, point, move, x]⟩

theorem point_eq (q : 0 < (K.patch i).e p) (q' : 0 < (K.patch j).e p) (d : |spot (K.point i p) - spot (K.point j p)| < Real.log 2) :
    K.point i p = K.point j p :=
  span_unique ((K.isChart i).stays q) ((K.isChart j).stays q') ((K.isChart i).accurate q) ((K.isChart j).accurate q')
    (by simpa [← view_toGL] using q.trans_le ((K.isChart i).le q)) d

variable [NeZero n]

theorem side_null {side t t'} {u v : S → ℝ} (h : IsSide P side) (z : t ≠ 0) (z' : t' ≠ 0) (du : u ∈ (space S).Div) (dv : v ∈ (space S).Div)
    (pu : ∀ p, 0 ≤ u p) (pv : ∀ p, 0 ≤ v p)
    (eu : ∀ p : S, 0 < (K.patch i).e p → u p = min ((K.patch i).e p) (side (look (view (c p) 1) (move i.1 ((K.patch i).label p))) t))
    (ev : ∀ p : S, 0 < (K.patch j).e p → v p = min ((K.patch j).e p) (side (look (view (c p) 1) (move j.1 ((K.patch j).label p))) t')) :
    X u - X v ∈ (space S).null ({p | K.point i p = K.point j p}.indicator (((K.patch i).e - u) ⊓ ((K.patch j).e - v))) := by
  set D := {p | K.point i p = K.point j p}.indicator (((K.patch i).e - u) ⊓ ((K.patch j).e - v))
  have on {p} (q : 0 < D p) : K.point i p = K.point j p ∧ u p < (K.patch i).e p ∧ v p < (K.patch j).e p := by simpa using indicator_pos.1 q
  have near (h) {p} (q : 0 < (K.patch h).e p) := ((K.isChart h).near q).trans K.small
  refine (K.patch i).isLabel.null .const (fun p q => ?_) fun x => ?_
  · exact (Set.indicator_of_mem (indicator_pos.1 q).1 _).trans_le ((min_le_left ..).trans (sub_le_self _ (pu p)))
  have mat : Continuous fun y : Flat.Label n => (Matrix.of y).transpose := Continuous.matrix_transpose continuous_id
  obtain far | l := lt_or_ge 20⁻¹ ‖(Matrix.of x).transpose - 1‖
  · refine ⟨_, (mat.sub continuous_const).norm.continuousAt.eventually_const_lt far, null_empty fun p q => ?_⟩
    have e := (pu p).trans_lt (on (indicator_pos.1 q).2).2.1
    have := near i e
    rw [(K.isChart i).frame e] at this
    exact this.not_gt (indicator_pos.1 q).1
  obtain ⟨A, hA⟩ : IsUnit (Matrix.of x).transpose := by
    simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one (x := 1 - (Matrix.of x).transpose) (by rw [norm_sub_rev]; linarith)
  set k := j.1.1⁻¹ * i.1.1 with hk
  obtain ⟨γ, hγ⟩ : ∃ γ, ∀ γ', ‖(k * A * intCastGL ℝ γ').1 - 1‖ ≤ 5⁻¹ → γ' = γ :=
    (em (∃ γ, ‖(k * A * intCastGL ℝ γ).1 - 1‖ ≤ 5⁻¹)).elim (·.imp fun _ a _ b => eq_of_near b a) fun no => ⟨1, fun γ l => (no ⟨γ, l⟩).elim⟩
  obtain ⟨s, zs, change⟩ := h.change γ z'
  obtain ⟨ε, pos, flat⟩ := h.flatOn (S := S) (c := fun p => look (view (c p) 1) (i.1 * (A, 1))) (isUnits_look (isUnits_view K.units 1) _) z zs
  have e₁ : ∀ᶠ y in 𝓝 x, dist (columns (A⁻¹.1 * (Matrix.of y).transpose)) Flat.std ≤ ε :=
    (Continuous.dist (f := fun y : Flat.Label n => columns (A⁻¹.1 * (Matrix.of y).transpose)) (continuous_const.matrix_mul mat).matrix_transpose
      continuous_const).continuousAt.eventually_le_const (by simpa only [← hA, A.inv_mul, columns_one, dist_self])
  have e₂ : ∀ᶠ y in 𝓝 x, ‖k.1‖ * ‖(Matrix.of y).transpose - A.1‖ * (2 * ‖k⁻¹.1‖ * 2) ≤ 20⁻¹ :=
    (((mat.sub continuous_const).norm.const_mul _).mul_const _).continuousAt.eventually_le_const (by simp [hA])
  refine ⟨_, e₁.and e₂, ?_⟩
  rw [Space.mem_null, map_sub, mk_X, mk_X, ← cls_sub du dv]
  refine cls_flat (flat _ (fun p => A⁻¹ * Flat.frame ((K.patch i).label p)) _ fun p q => ?_) (sub_mem du dv)
  obtain ⟨⟨e₁, e₂⟩, q⟩ := indicator_pos.1 q
  obtain ⟨eq, lu, lv⟩ := on q
  have a := (pu p).trans_lt lu
  have b := (pv p).trans_lt lv
  have st := (K.isChart i).stays a
  rw [← (K.isChart i).frame a] at e₁ e₂
  rw [look_look, show i.1 * (A, 1) * (A⁻¹ * Flat.frame ((K.patch i).label p), 1) = move i.1 ((K.patch i).label p) by simp [move, mul_assoc]]
  refine ⟨e₁, st, ?_, ?_⟩
  · have := (same_tube (x := move i.1 ((K.patch i).label p)) (y := move j.1 ((K.patch j).label p)) eq st ((K.isChart i).accurate a)).2.2
    rw [Pi.sub_apply, abs_le]
    constructor <;> linarith [pu p, pv p, (K.isChart i).le a, (K.isChart j).le b, (view (c p) 1).fibreWeight_nonneg N]
  obtain ⟨γ', e, -⟩ := span_eq.1 eq
  have min {a b c : ℝ} (e : a = min b c) (l : a < b) : a = c := by clear * - e l; grind
  suffices z : γ' = γ by
    rw [z] at e
    rw [Pi.sub_apply, min (eu p a) lu, min (ev p b) lv, change _ _ _ st e]
  apply hγ
  have x := near i a
  have y := near j b
  simp only [move, Prod.fst_mul] at e
  generalize Flat.frame ((K.patch i).label p) = g, Flat.frame ((K.patch j).label p) = g' at x y e e₂
  obtain rfl : g' = k * g * intCastGL ℝ γ' := by simpa [hk, mul_assoc, eq_inv_mul_iff_mul_eq] using e
  have bd := norm_mul_le_of_le (norm_mul_le_of_le ((le_max_right ..).trans (size_le (x.trans (by norm_num)))) (le_refl ‖k⁻¹.1‖))
    ((le_max_left ..).trans (size_le (y.trans (by norm_num))))
  rw [← Units.val_mul, ← Units.val_mul, ← mul_inv_rev, inv_mul_cancel_left] at bd
  rw [show (k * A * intCastGL ℝ γ').1 - 1 = (k * g * intCastGL ℝ γ').1 - 1 - k.1 * (g.1 - A.1) * intCastGL ℝ γ' by simp [mul_sub, sub_mul]]
  exact (norm_sub_le_of_le y ((norm_mul_le_of_le (norm_mul_le ..) bd).trans e₂)).trans (by norm_num)

def atlas : Atlas (space S) (frank n) (Flat.Label n) (frames n) (Lattices n N) where
  patch := K.patch
  point := K.point
  core := K.core
  le q m := ⟨((K.isChart _).le q).trans (K.of_core q m).1.ge, (K.of_core q m).2⟩
  left i j r s := K.side_null isSide_left (by simp) (by simp) ((K.patch i).left.div r) ((K.patch j).left.div s) ((K.patch i).left.nonneg r)
    ((K.patch j).left.nonneg s) (fun _ q => (K.isChart i).a q r) fun _ q => (K.isChart j).a q s
  right i j r s := K.side_null isSide_right (by simp) (by simp) ((K.patch i).right.div r) ((K.patch j).right.div s) ((K.patch i).right.nonneg r)
    ((K.patch j).right.nonneg s) (fun _ q => (K.isChart i).b q r) fun _ q => (K.isChart j).b q s

theorem smooth (h : ∀ x ∈ frames n, ∃ C, ∀ g g' : GL (Fin n) ℝ, (g, 1) ∈ frames n → (g', 1) ∈ frames n → ‖g.1 - 1‖ ≤ 2⁻¹ → ‖g'.1 - 1‖ ≤ 2⁻¹ →
    f (span N (x * (g, 1))) ≤ f (span N (x * (g', 1))) + C * ‖g.1 - g'.1‖) : f ∈ K.atlas.smooth := fun i => by
  obtain ⟨C, h⟩ := h i i.2
  have k := K.isChart i
  have half := K.small.trans (by norm_num : (20⁻¹ : ℝ) ≤ 2⁻¹)
  obtain ⟨w, l, e⟩ := (LipschitzOnWith.of_le_add_mul' (f := fun y => f (span N (move i.1 y))) (s := (K.patch i).label '' {p | 0 < (K.patch i).e p}) (|C| * n) <| by
    rintro _ ⟨p, a, rfl⟩ _ ⟨q, b, rfl⟩
    refine (h _ _ (k.linear a) (k.linear b) ((k.near a).trans half) ((k.near b).trans half)).trans (add_le_add le_rfl ?_)
    rw [mul_assoc, k.frame a, k.frame b]
    exact mul_le_mul (le_abs_self C) (norm_le dist_nonneg fun r s =>
      (dist_le_pi_dist _ _ r).trans (dist_le_pi_dist ((K.patch i).label p) ((K.patch i).label q) s)) (norm_nonneg _) (abs_nonneg C)).extend_real
  exact ⟨.mk w l.locallyLipschitz, fun p q => (e ⟨p, q, rfl⟩).symm⟩

theorem exists_bumps : ∃ B : K.atlas.Net, ((∃ H m, B.Bounded H m) ∧ ∀ l, ∃ δ > 0, ∃ h, B.bump l = bump δ h) ∧
    ∃ M : ℕ, ∀ x ∈ frames n, ∃ l : ℕ, l + 1 ≤ (2 * size x.1) ^ M ∧ B.bump l (span N x) = 1 := by
  have pos := half_pos K.pos
  obtain ⟨h, M, le, near⟩ := exists_net (fun h : frames n => h.1.1) (fun h => (mark N h.1).2) (o := 1) rfl pos
  have e (x : Frame n) (g) : span N (x * (g, 1)) = ((((mark N x).1 * g, (mark N x).2) : Marked n N) : Lattices n N) := by
    obtain ⟨_, _⟩ := x; simp [span, mark]
  have one (x) (m : x ∈ frames n) : ∃ l : ℕ, l + 1 ≤ (2 * size x.1) ^ M ∧ bump (K.δ / 2) (mark N (h l)) (span N x) = 1 :=
    (near ⟨x, m⟩).imp fun l k => ⟨k.1, bump_eq pos k.2.1 k.2.2⟩
  refine ⟨⟨h, fun l => bump (K.δ / 2) (mark N (h l)), fun l => K.smooth fun x _ => ?_, fun _ _ => bump_mem, fun l z ne => ?_, fun i => ?_⟩,
    ⟨?_, fun _ => ⟨_, pos, _, rfl⟩⟩, M, one⟩
  · exact (bump_lipschitz pos (mark N (h l)) (mark N x)).imp fun C k g g' _ _ a _ => by simpa only [e] using k g g' a
  · exact (bump_ne pos ne).imp fun g k => ⟨(e ..).trans k.1, by linarith [k.2]⟩
  · refine ⟨⌈(2 * (size i.1.1 * 2)) ^ M⌉₊, fun p q => (one _ (mul_mem i.2 ((K.isChart i).linear q))).imp fun l k =>
      ⟨Nat.lt_ceil.2 ((lt_add_one _).trans_le (k.1.trans ?_)), k.2⟩⟩
    have := size_pos i.1.1; have := size_pos (i.1 * (Flat.frame ((K.patch i).label p), 1)).1
    gcongr
    exact size_mul.trans (by gcongr; exact size_le (by linarith [(K.isChart i).near q, K.small]))
  obtain ⟨C, p, m, b⟩ := K.bounded
  choose H cv s b using b
  obtain ⟨H', k⟩ := exists_absorb (M := C) (m := m) (fun l => cv (h l)) fun l q => (s (h l) q).trans (by
    have := majorant_pos q; have := size_pos (h l).1.1; grw [le l])
  exact ⟨H' ∘ Subtype.val, m + 2, fun l => ⟨fun i w x => ((b _).left i w x).mono ⟨_, k l, rfl⟩, fun i w x => ((b _).right i w x).mono ⟨_, k l, rfl⟩⟩⟩

def net : K.atlas.Net := K.exists_bumps.choose

theorem net_bounded : ∃ H m, K.net.Bounded H m := K.exists_bumps.choose_spec.1.1
theorem net_bump (l) : ∃ δ > 0, ∃ h, K.net.bump l = bump δ h := K.exists_bumps.choose_spec.1.2 l

theorem net_decays : ∃ M : ℕ, ∀ (f : Lattices n N → ℝ) (d : ℕ) (C : ℝ), 0 < C →
    (∀ z, f z ≠ 0 → ∃ x ∈ frames n, span N x = z ∧ (2 * size x.1) ^ (M * d) * |f z| ≤ C) → K.net.Decays f d C :=
  K.exists_bumps.choose_spec.2.imp fun M one f d C pos h => ⟨pos, fun l z out => by
    by_cases ne : f z = 0
    · rw [ne, abs_zero]; positivity
    obtain ⟨x, m, rfl, le⟩ := h z ne
    obtain ⟨j, a, b⟩ := one x m
    grw [le_div_iff₀' (by positivity), ← le, pow_mul, ← a, not_lt.1 (out j · b)]⟩

end Charts
end FormsAsCovers.Tests.Global
