import Gln.GaussianModel.FormsAsCovers.SheafTests.HeckeRecurrence.LocalComparison
import Gln.GaussianModel.FormsAsCovers.SheafTests.GlobalAtlas.LatticeAtlas

noncomputable section
namespace FormsAsCovers.Tests.Hecke
open Grand Grand.𝔸 Grand.Limit FormsAsCovers.Tube Global NumberField Filter Topology Space
open scoped Matrix.Norms.Operator Matrix
variable {n N d : ℕ} {P J : Type} [Divisors P] {Ω : Set P} {ρ ε : ℝ}

attribute [local irreducible] look view duration age

structure In (N : ℕ) (c : Chain n) (x : Frame n) : Prop where
  stays : Stays (look c x)
  accurate : Accurate (look c x) N

def Related (c c' : Chain n) (x y : Frame n) (d : ℕ) (ρ ε : ℝ) : Prop :=
  ρ * duration (look c' y) ≤ duration (look c x) + ε ∧ ∃ A B : Matrix (Fin n) (Fin n) ℤ,
    x.1.1 * A.map Int.cast = (d : ℝ) • y.1.1 ∧ y.1.1 * B.map Int.cast = (d : ℝ) • x.1.1 ∧ ∀ v ≠ 0,
      (age (look c' y) v < duration (look c' y) → A *ᵥ v ≠ 0 ∧ |age (look c x) (A *ᵥ v) - ρ * age (look c' y) v| ≤ ε) ∧
      (age (look c' y).mirror v < duration (look c' y) → v ᵥ* B ≠ 0 ∧ |age (look c x).mirror (v ᵥ* B) - ρ * age (look c' y).mirror v| ≤ ε)

theorem cast_mul {R : Type} [CommRing R] (A B : Matrix (Fin n) (Fin n) ℤ) : (A * B).map (Int.cast : ℤ → R) = A.map (Int.cast : ℤ → R) * B.map (Int.cast : ℤ → R) :=
  Matrix.map_mul (f := Int.castRingHom R)

theorem Related.change {c c' : Chain n} {x x' y : Frame n} {γ} (h : Related c c' x y d ρ ε) (s : Stays (look c x)) (e : x'.1 = x.1 * intCastGL ℝ γ) :
    Related c c' x' y d ρ ε := by
  obtain ⟨l, A, B, a, b, h⟩ := h
  obtain ⟨-, e₁, e₂, e₃⟩ := change_basis s e
  have g : (intCastGL ℝ γ).1 = γ.1.map Int.cast := rfl
  refine ⟨e₁ ▸ l, γ⁻¹.1 * A, B * γ.1, ?_, ?_, fun v z => ⟨fun l => ?_, fun l => ?_⟩⟩
  · rw [e, Units.val_mul, mul_assoc, g, ← cast_mul, γ.mul_inv_cancel_left, a]
  · rw [cast_mul, ← mul_assoc, b, e, smul_mul_assoc]; rfl
  · have k : γ.1 *ᵥ (γ⁻¹.1 * A) *ᵥ v = A *ᵥ v := by rw [Matrix.mulVec_mulVec, γ.mul_inv_cancel_left]
    rw [e₂, k]; exact ((h v z).1 l).imp_left (mt fun o => by rw [← k, o, Matrix.mulVec_zero])
  · have k : v ᵥ* (B * γ.1) ᵥ* γ⁻¹.1 = v ᵥ* B := by rw [Matrix.vecMul_vecMul, γ.mul_inv_cancel_right]
    rw [e₃, k]; exact ((h v z).2 l).imp_left (mt fun o => by rw [← k, o, Matrix.zero_vecMul])

theorem exists_ratio {X : Type} [TopologicalSpace X] {a b : X → Matrix (Fin n) (Fin n) ℝ} (ca : Continuous a) (cb : Continuous b) {x} (z : (a x).det ≠ 0) :
    ∃ A : Matrix (Fin n) (Fin n) ℤ, ∀ᶠ y in 𝓝 x, ∀ B : Matrix (Fin n) (Fin n) ℤ, a y * B.map Int.cast = b y → B = A := by
  have c : ContinuousAt (fun y => (a y)⁻¹ * b y) x :=
    ((continuousAt_matrix_inv _ (by simpa using continuousAt_inv₀ z)).comp ca.continuousAt).mul cb.continuousAt
  let Q (A : Matrix (Fin n) (Fin n) ℤ) := ∀ i j, dist (A i j : ℝ) (((a x)⁻¹ * b x) i j) < 1 / 2
  refine ⟨Classical.epsilon Q, ?_⟩
  filter_upwards [ca.matrix_det.continuousAt.eventually_ne z, eventually_all.2 fun i => eventually_all.2 fun j =>
    Metric.tendsto_nhds.1 ((continuous_id.matrix_elem i j).continuousAt.comp c) (1 / 2) (by simp)] with y z l B e
  have q : Q B := fun i j => by simpa only [Function.comp, id, ← e, Matrix.nonsing_inv_mul_cancel_left _ _ z.isUnit, Matrix.map_apply] using l i j
  ext i j
  have := (dist_triangle_right ..).trans_lt (add_lt_add (q i j) (Classical.epsilon_spec ⟨B, q⟩ i j))
  rw [add_halves, Real.dist_eq] at this
  exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 (mod_cast this))

def basis (h : Frame n) (y : Flat.Label n) : Matrix (Fin n) (Fin n) ℝ := h.1.1 * (Matrix.of y).transpose

theorem continuous_basis (h : Frame n) : Continuous (basis h) := continuous_const.matrix_mul (Continuous.matrix_transpose continuous_id)

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero N] [NeZero n]

section
variable {c c' : P → Chain n} {τ τ' : P → ℝ → ℝ} (K : Charts Ω c τ N) (K' : Charts Ω c' τ' N) {h h' : frames n} {p : Ω}

def here (h : frames n) (p : Ω) : Frame n := move h ((K.patch h).label p)

omit [NeZero N] [NeZero n] in
theorem basis_eq (q : 0 < (K.patch h).e p) : basis h ((K.patch h).label p) = (here K h p).1.1 := by rw [basis, ← (K.isChart h).frame q]; rfl

omit [NeZero N] [NeZero n] in
theorem flatNear {side} (hs : IsSide P side) {t} (z : t ≠ 0) (t' : Matrix (Fin n) (Fin n) ℤ → Matrix (Fin n) (Fin n) ℤ → Fin n → ℤ) {U : Set Ω} {u V : Ω → ℝ}
    {O O'} {C : ℝ} (pos : 0 ≤ C) (o : ∀ x ∈ O, (basis h.1 x).det ≠ 0) (o' : ∀ x ∈ O', (basis h'.1 x).det ≠ 0)
    (k : ∀ p ∈ U, 0 < (K.patch h).e p ∧ 0 < (K'.patch h').e p ∧ ∃ A B, (here K h p).1.1 * A.map Int.cast = (d : ℝ) • (here K' h' p).1.1 ∧
      (here K' h' p).1.1 * B.map Int.cast = (d : ℝ) • (here K h p).1.1 ∧ t' A B ≠ 0 ∧ let s := look (view (c p) 1) (here K h p)
      |side s t - side s (t' A B)| ≤ 3 * duration s ∧ |u p - (side s t - side s (t' A B))| ≤ C * V p) :
    (space Ω).FlatNear V (fun p => ((K.patch h).label p, (K'.patch h').label p)) (O ×ˢ O') U u := fun x m => by
  have c₁ := (continuous_basis h.1).comp (continuous_fst (Y := Flat.Label n))
  have c₂ := (continuous_basis h'.1).comp (continuous_snd (X := Flat.Label n))
  obtain ⟨A, a⟩ := exists_ratio c₁ (c₂.const_smul (d : ℝ)) (o _ m.1)
  obtain ⟨B, b⟩ := exists_ratio c₂ (c₁.const_smul (d : ℝ)) (o' _ m.2)
  obtain ⟨G, hG⟩ := (Matrix.isUnit_iff_isUnit_det (Matrix.of x.1).transpose).2 
    (right_ne_zero_of_mul ((Matrix.det_mul _ _).symm.trans_ne (o _ m.1))).isUnit
  obtain ⟨s, zs, es⟩ : ∃ s ≠ 0, t' A B ≠ 0 → t' A B = s := (eq_or_ne (t' A B) 0).elim (fun e => ⟨t, z, absurd e⟩) fun e => ⟨_, e, fun _ => rfl⟩
  have un := isUnits_look (isUnits_view K.units 1) (h.1 * ((G, 1) : Frame n))
  obtain ⟨ε, pε, flat⟩ := (eventually_mem_nhdsWithin.and (hs.flat un z zs)).exists
  have e : ∀ᶠ y in 𝓝 x, dist (columns (G⁻¹.1 * (Matrix.of y.1).transpose)) Flat.std ≤ ε :=
    (Continuous.dist (f := fun y : Flat.Label n × Flat.Label n => columns (G⁻¹.1 * (Matrix.of y.1).transpose))
      (continuous_const.matrix_mul (Continuous.matrix_transpose continuous_fst)).matrix_transpose continuous_const).continuousAt.eventually_le_const
      (by simpa only [← hG, G.inv_mul, columns_one, dist_self])
  obtain ⟨Z, nZ, hZ⟩ := (a.and (b.and e)).exists_mem
  refine ⟨Z, nZ, ?_⟩
  generalize hW : {p ∈ U | ((K.patch h).label p, (K'.patch h').label p) ∈ Z} = W
  obtain ⟨g, eg⟩ : ∃ g : P → Flat.Label n, ∀ p : Ω, g p = columns (G⁻¹ * Flat.frame ((K.patch h).label p)).1 := 
    ⟨_, Subtype.val_injective.extend_apply (fun p => columns (G⁻¹ * Flat.frame ((K.patch h).label p)).1) 0⟩
  have sn (p : Ω) : Flat.seen (look (view (c p) 1) (h.1 * (G, 1))) (g p) = look (view (c p) 1) (here K h p) := by
    rw [eg, seen_eq, frame_columns, look_look]; simp [here, move, mul_assoc]
  have on (p) (m : p ∈ W) : dist (g p) Flat.std ≤ ε ∧ let c := look (view (c p) 1) (here K h p)
      Stays c ∧ |side c t - side c s| ≤ 3 * duration c ∧ |u p - (side c t - side c s)| ≤ C * V p := by
    subst hW
    obtain ⟨m, a, b, e⟩ := And.intro m.1 (hZ _ m.2)
    obtain ⟨q, q', A', B', a', b', z, l⟩ := k p m
    simp only [Function.comp, Pi.smul_apply, basis_eq K q, basis_eq K' q'] at a b
    rw [a _ a', b _ b'] at z l
    exact ⟨by rwa [eg, Units.val_mul, (K.isChart h).frame q], (K.isChart h).stays q, es z ▸ l⟩
  obtain ⟨⟨v, a, x⟩, w, b, y⟩ := flat (Subtype.val '' W) g ⟨by rintro _ ⟨p, m, rfl⟩; exact (on p m).1, by rintro _ ⟨p, m, rfl⟩; exact sn p ▸ (on p m).2.1⟩ (3 : ℝ)
    (by rintro _ ⟨p, m, rfl⟩; exact sn p ▸ (on p m).2.2.1)
  exact ⟨fun p => side (look (view (c p) 1) (here K h p)) t - side (look (view (c p) 1) (here K h p)) s,
    ⟨⟨_, ⟨v, a, rfl⟩, fun p m => by simp only [Function.comp, ← x ⟨p, m, rfl⟩, sn]⟩, _, ⟨w, b, rfl⟩, fun p m => by
      simp only [Function.comp, ← y ⟨p, m, rfl⟩, sn, Pi.neg_apply]⟩, C, pos, fun p m => (on p m).2.2.2⟩

structure IsBump (f : Lattices n N → ℝ) (σ : ℝ) : Prop where
  smooth : f ∈ K.atlas.smooth
  spot {z} : f z ≠ 0 → |spot z - σ| ≤ 1 / 4
  compact : ∃ R, ∀ z, f z ≠ 0 → ∃ x ∈ frames n, span N x = z ∧ size x.1 ≤ R

theorem IsBump.exists_sum {K : Charts Ω c τ N} {f σ} (h : IsBump K f σ) :
    ∀ᶠ m in atTop, K.net.part m * f = 0 ∧ ∀ z, ∑ l : Fin m, (K.net.part l * f) z = f z := by
  obtain ⟨R, r⟩ := h.compact
  obtain ⟨M, b⟩ := K.exists_bumps.choose_spec.2
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ((2 * R) ^ M)] with m l
  have (z) (o : f z ≠ 0) : ∃ j < m, K.net.bump j z = 1 := by
    obtain ⟨x, k, rfl, s⟩ := r z o
    have := one_le_size x.1
    exact (b x k).imp fun j => .imp_left fun a => by grw [s, l] at a; exact mod_cast a
  refine ⟨funext fun z => ?_, fun z => ?_⟩ <;> obtain o | o := eq_or_ne (f z) 0
  any_goals simp [o]; done
  all_goals obtain ⟨j, l, e⟩ := this z o
  · simp [K.net.part_eq_zero l e]
  · simp only [Pi.mul_apply]
    rw [← Finset.sum_mul, ← Finset.sum_range (K.net.part · z), ← Finset.sum_apply, K.net.sum_part, Pi.sub_apply, K.net.prod_eq_zero l e]; simp

end

variable [Fintype J] {c : J → P → Chain n} {τ : J → P → ℝ → ℝ} (K : ∀ u, Charts Ω (c u) (τ u) N) {f : J → Lattices n N → ℝ} {σ r : J → ℝ}

def Agree (c : J → Chain n) (f : J → Lattices n N → ℝ) (σ r : J → ℝ) (d : ℕ) (R ε : ℝ) : Prop :=
  ∀ β, ∀ x ∈ frames n, ‖x.1⁻¹.1‖ ≤ R → In N (c β) x → ε < duration (look (c β) x) → |spot (span N x) - σ β| < 1 / 3 →
    ∃ y : J → Frame n, ∑ α, r α ^ (frank n - 1) * f α (span N (y α)) = 0 ∧
      ∀ α, In N (c α) (y α) ∧ |spot (span N (y α)) - σ α| < 1 / 3 ∧ Related (c α) (c β) (y α) x d (r α / r β) ε

set_option maxHeartbeats 800000 in
theorem exists_slight (b : ∀ u, IsBump (K u) (f u) (σ u)) (pos : ∀ u, 0 < r u) : ∃ R, ∀ {S V D : Ω → ℝ} {C : ℝ} {d}, 0 ≤ C → S ∈ (space Ω).Div →
    V ∈ (space Ω).Div → 0 ≤ V → D ∈ (space Ω).Div → (∀ u, ∃ a, (K u).atlas.Admits (f u).support S a) →
    (∀ p : Ω, 0 < S p → 0 < D p → (∀ u, (c u p).zp N = 0) ∧ (∀ u z, f u z ≠ 0 → ∀ h, 0 < ((K u).patch h).e p → (K u).point h p = z → z ∈ (K u).core h → D p ≤ C * τ u p (spot z)) ∧
      Agree (fun u => view (c u p) 1) f σ r d R (C * V p)) →
    ∀ᶠ T in (space Ω).rich, T.Keeps S V → ∀ a a' χ, T.IsTest (T.LiesOn S) a χ → T.IsTest (T.LiesOn S) a' (∑ u, (K u).net.test T (f u) S χ) →
      T.Slight S V D (∑ u, (K u).net.test T (f u) S χ) := by
  obtain ⟨m, hm⟩ := (eventually_all.2 fun u => eventually_forall_ge_atTop.2 (b u).exists_sum).exists
  let h (α : J × Fin m) := (K α.1).net.chart α.2
  let π (α : J × Fin m) := (K α.1).patch (h α)
  let w (α : J × Fin m) := (K α.1).atlas.weight (h α) ((K α.1).net.part α.2 * f α.1)
  let x (α : J × Fin m) := here (K α.1) (h α)
  let O (α : J × Fin m) := (fun y => |(basis (h α).1 y).det|) ⁻¹' .Ioo (Real.exp (-σ α.1 - 1 / 3)) (Real.exp (-σ α.1 + 1 / 3))
  obtain ⟨R, hR⟩ := Finite.exists_le fun α => 2 * ‖(h α).1.1⁻¹.1‖
  obtain ⟨L, hL⟩ := Finite.exists_le fun α : J × J => r α.2 / r α.1
  refine ⟨R, fun {S V D C d} pC s dV pV dD adm k => ?_⟩
  have hw {α p} (q : 0 < (π α).e p) : w α ((π α).label p) = ((K α.1).net.part α.2 * f α.1) (span N (x α p)) :=
    Atlas.weight_eq (A := (K α.1).atlas) ((K α.1).net.part_smooth _ (b _).smooth) q
  have det {α p} (q : 0 < (π α).e p) : |(basis (h α).1 ((π α).label p)).det| = Real.exp (-spot (span N (x α p))) := by
    rw [basis_eq _ q, spot_span, neg_neg, Real.exp_log (abs_pos.2 (Matrix.GeneralLinearGroup.det_ne_zero _))]
  have hO {α p} (q : 0 < (π α).e p) (o : (π α).label p ∈ O α) : |spot (span N (x α p)) - σ α.1| < 1 / 3 := by
    simp only [O, Set.mem_preimage, det q, Set.mem_Ioo, Real.exp_lt_exp] at o; grind
  have le {α p} (s : 0 < S p) (d : 0 < D p) (q : 0 < (π α).e p) : (π α).e p ≤ duration (look (view (c α.1 p) 1) (x α p)) :=
    (((K α.1).isChart (h α)).le q).trans_eq (by rw [view_zParameter, (k p s d).1, sub_zero]; rfl)
  have core {α p y} (s : 0 < S p) (d : 0 < D p) (i : In N (view (c α.1 p) 1) y) (z : ((K α.1).net.part α.2 * f α.1) (span N y) ≠ 0) :
      (π α).e p = duration (look (view (c α.1 p) 1) y) := by
    obtain ⟨g, e, l⟩ := (K α.1).net.part_core _ _ z
    obtain ⟨a, b, e⟩ := same_tube e.symm i.1 i.2
    rw [← e]
    simpa [(k p s d).1] using (((K _).isChart (h α)).core l a b (by simpa [(k p s d).1] using a.duration_pos)).2
  have inn {α p} (q : 0 < (π α).e p) : In N (view (c α.1 p) 1) (x α p) := ⟨((K _).isChart _).stays q, ((K _).isChart _).accurate q⟩
  set A := (2 * |L| + 1) * (C + 1)
  have pe {β p} (l : A * V p < (π β).e p) : 0 < (π β).e p := (mul_nonneg (by positivity) (pV p)).trans_lt l
  have key {β p} (s : 0 < S p) (hd : 0 < D p) (l : A * V p < (π β).e p) (o : (π β).label p ∈ O β) :
      ∑ α with 0 < (π α).e p, r α.1 ^ (frank n - 1) * w α ((π α).label p) = 0 ∧ ∀ α, 0 < (π α).e p → |spot (span N (x α p)) - σ α.1| < 1 / 3 →
        Related (view (c α.1 p) 1) (view (c β.1 p) 1) (x α p) (x β p) d (r α.1 / r β.1) (C * V p) := by
    have q := pe l
    obtain ⟨y, sum, hy⟩ := (k p s hd).2.2 β.1 (x β p) (mul_mem (h β).2 (((K _).isChart _).linear q)) (by
      have := (le_max_right ..).trans (size_le ((((K β.1).isChart (h β)).near q).trans ((K _).small.trans (by norm_num))))
      simp only [x, here, move, Prod.fst_mul, mul_inv_rev, Units.val_mul]
      grw [norm_mul_le, this]; exact hR β) (inn q)
      ((mul_le_mul_of_nonneg_right (by simp only [A]; nlinarith [abs_nonneg L]) (pV p)).trans_lt (l.trans_le (le s hd q))) (hO q o)
    have eq {α} (q : 0 < (π α).e p) (o : |spot (span N (x α p)) - σ α.1| < 1 / 3) : span N (y α.1) = span N (x α p) :=
      span_unique (hy _).1.1 (inn q).1 (hy _).1.2 (inn q).2 (by simpa [← view_toGL, (k p s hd).1] using (hy α.1).1.1.duration_pos)
        (by have := (hy α.1).2.1; have := Real.log_two_gt_d9; grind)
    refine ⟨?_, fun α q o => (hy α.1).2.2.change (hy _).1.1 (span_eq.1 (eq q o)).choose_spec.1⟩
    refine Eq.trans ?_ sum
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← (hm u m le_rfl).2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have in' (z : ((K u).net.part j * f u) (span N (y u)) ≠ 0) : 0 < (π (u, j)).e p ∧ span N (x (u, j) p) = span N (y u) := by
      refine ⟨core (α := (u, j)) s hd (hy u).1 z ▸ (hy u).1.1.duration_pos, ?_⟩
      obtain ⟨g, e, l⟩ := (K u).net.part_core _ _ z
      obtain ⟨a, b, -⟩ := same_tube e.symm (hy u).1.1 (hy u).1.2
      rw [← e, ← (((K u).isChart (h (u, j))).core l a b (by simpa [(k p s hd).1] using a.duration_pos)).1]; rfl
    split <;> rename_i q
    · rw [hw q]
      by_cases z : ((K u).net.part j * f u) (span N (x (u, j) p)) = 0
      · exact congrArg _ (by_contra fun e => e (by rw [(in' (z ▸ Ne.symm e)).2]))
      · rw [← eq q (((b u).spot (right_ne_zero_of_mul z)).trans_lt (by norm_num))]
    · rw [of_not_not fun z => q (in' z).1, mul_zero]
  have big {α β p} (s : 0 < S p) (hd : 0 < D p) (l : A * V p < (π β).e p) {E}
      (h : r α / r β.1 * duration (look (view (c β.1 p) 1) (x β p)) ≤ E + C * V p) : C * V p ≤ E ∧ (π β).e p ≤ A * E := by
    have q := pe l; have := pos α; have := pos β.1; have v : 0 ≤ V p := pV p; have a := abs_nonneg L
    grw [← le s hd q] at h
    have : (π β).e p ≤ |L| * (E + C * V p) := by
      grw [← h, ← le_abs_self, ← hL (α, β.1)]; exact le_of_eq (by field_simp)
    simp only [A] at l ⊢
    have x : C * V p ≤ E := by by_contra! h; nlinarith [mul_nonneg a v, mul_nonneg pC v, mul_le_mul_of_nonneg_left h.le a]
    have y := (mul_nonneg pC v).trans x
    exact ⟨x, by nlinarith [mul_le_mul_of_nonneg_left x a, mul_nonneg a (mul_nonneg pC y), mul_nonneg pC y]⟩
  have inv (α) (y) (o : y ∈ O α) : (basis (h α).1 y).det ≠ 0 := abs_pos.1 ((Real.exp_pos _).trans o.1)
  have op (α) : IsOpen (O α) := isOpen_Ioo.preimage (continuous_basis _).matrix_det.abs
  have flat {α β side} (hs : IsSide P side) (nn : ∀ c v, Stays c → 0 ≤ side c v) {t} (z : t ≠ 0) (t₂) (t' : _ → _ → _) {a a' : Ω → ℝ} (pa : ∀ p, 0 ≤ a p) (pa' : ∀ p, 0 ≤ a' p)
      (ea : ∀ p, 0 < (π α).e p → a p = min ((π α).e p) (side (look (view (c α.1 p) 1) (x α p)) t))
      (ea' : ∀ p, 0 < (π β).e p → a' p = min ((π β).e p) (side (look (view (c β.1 p) 1) (x β p)) t₂))
      (rel : ∀ {c c' x y ρ ε}, Related c c' x y d ρ ε → side (look c' y) t₂ < duration (look c' y) → ∃ A B : Matrix (Fin n) (Fin n) ℤ,
        x.1.1 * A.map Int.cast = (d : ℝ) • y.1.1 ∧ y.1.1 * B.map Int.cast = (d : ℝ) • x.1.1 ∧ t' A B ≠ 0 ∧ |side (look c x) (t' A B) - ρ * side (look c' y) t₂| ≤ ε) :
      (space Ω).FlatNear V (fun p => ((π α).label p, (π β).label p)) (O α ×ˢ O β)
        {p | (0 < S p ∧ 0 < D p ∧ A * V p < (π β).e p) ∧ a p < (π α).e p ∧ a' p < (π β).e p} (a - (r α.1 / r β.1) • a') := fun y my => by
    obtain ⟨W, n, f⟩ := flatNear (d := d) (V := V) (u := a - (r α.1 / r β.1) • a') (K α.1) (K β.1) hs z t' pC (inv α) (inv β)
      (U := {p | ((0 < S p ∧ 0 < D p ∧ A * V p < (π β).e p) ∧ a p < (π α).e p ∧ a' p < (π β).e p) ∧ (π α).label p ∈ O α ∧ (π β).label p ∈ O β})
      (fun p ⟨⟨⟨s, hd, l⟩, l₁, l₂⟩, o, o'⟩ => by
        have q := (pa p).trans_lt l₁
        have h := (key s hd l o').2 α q (hO q o)
        have e₁ : side (look (view (c α.1 p) 1) (x α p)) t = a p := by have := ea p q; grind
        have e₂ : side (look (view (c β.1 p) 1) (x β p)) t₂ = a' p := by have := ea' p (pe l); grind
        have l₃ := l₂.trans_le (le s hd (pe l))
        obtain ⟨A, B, u, v, z, e⟩ := rel h (e₂ ▸ l₃)
        refine ⟨q, pe l, A, B, u, v, z, ?_⟩
        have := mul_le_mul_of_nonneg_left l₃.le (div_pos (pos α.1) (pos β.1)).le
        have := nn _ (t' A B) (inn q).1; have := (big s hd l h.1).1; have := h.1; have := le s hd q; have := pa p
        rw [e₂, abs_le] at e
        change |side (look _ (x α p)) t - side (look _ (x α p)) _| ≤ 3 * duration (look _ (x α p)) ∧
          |a p - _ * a' p - (side (look _ (x α p)) t - side (look _ (x α p)) _)| ≤ _
        rw [e₁, abs_le, abs_le]
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [e.1, e.2]) y my
    exact ⟨_, inter_mem n (((op α).prod (op β)).mem_nhds my), f.mono fun p m => ⟨⟨m.1, m.2.2⟩, m.2.1⟩⟩
  have can : CancelsNear π w (r ·.1) S V D A O := by
    refine ⟨by simp only [A]; nlinarith [abs_nonneg L], fun _ => (pos _).ne', op, fun α => ?_, fun α p s hd q z => ?_, fun β p s hd l o => ⟨(key s hd l o).1, fun α q z => ?_⟩,
      fun α β i j => flat isSide_left (fun _ v s => s.age_nonneg v) (by simp) _ (fun A _ => A *ᵥ (coords n).vec (Pi.single j 1)) ((π α).left.nonneg i) ((π β).left.nonneg j)
        (fun _ q => ((K _).isChart _).a q i) (fun _ q => ((K _).isChart _).a q j) fun ⟨_, A, B, a, b, h⟩ l => ⟨A, B, a, b, (h _ (by simp)).1 l⟩,
      fun α β i j => flat isSide_right (fun _ v s => s.mirror.age_nonneg v) (by simp) _ (fun _ B => (coords n).covec (Pi.single j 1) ᵥ* B) ((π α).right.nonneg i)
        ((π β).right.nonneg j) (fun _ q => ((K _).isChart _).b q i) (fun _ q => ((K _).isChart _).b q j) fun ⟨_, A, B, a, b, h⟩ l => ⟨A, B, a, b, (h _ (by simp)).2 l⟩⟩
    · refine ⟨(fun y => |(basis (h α).1 y).det|) ⁻¹' .Icc (Real.exp (-σ α.1 - 1 / 4)) (Real.exp (-σ α.1 + 1 / 4)),
        Set.preimage_mono (Set.Icc_subset_Ioo (by simp; norm_num) (by simp; norm_num)), isClosed_Icc.preimage (continuous_basis _).matrix_det.abs, fun p q z => ?_⟩
      have := (b α.1).spot (right_ne_zero_of_mul (hw q ▸ z))
      simp only [Set.mem_preimage, det q, Set.mem_Icc, Real.exp_le_exp]; grind
    · rw [hw q] at z
      have := (k p s hd).2.1 α.1 _ (right_ne_zero_of_mul z) _ q rfl ((K α.1).net.part_core _ _ z)
      have e : (π α).e p + (π α).main p = τ α.1 p (spot (span N (x α p))) := by rw [((K _).isChart _).main q, core s hd (inn q) z]; exact add_sub_cancel ..
      exact e ▸ this.trans (mul_le_mul_of_nonneg_right (by simp only [A]; nlinarith [abs_nonneg L]) (pos_of_mul_pos_right (hd.trans_le this) pC).le)
    · rw [hw q] at z
      exact core s hd (inn q) z ▸ (big s hd l ((key s hd l o).2 α q (((b _).spot (right_ne_zero_of_mul z)).trans_lt (by norm_num))).1).2
  obtain ⟨κ, _, g, can⟩ := can.exists_cancels pV
  choose a adm using adm
  filter_upwards [can.slight s dV pV dD, eventually_all.2 fun u => (K u).net.isFar (adm u) (b u).smooth le_rfl,
    eventually_all.2 fun u => eventually_countable_forall.2 fun l : {l // m ≤ l} =>
      ((K u).patch ((K u).net.chart l)).vanishes (w := (K u).atlas.weight ((K u).net.chart l) ((K u).net.part l * f u)) s s le_rfl fun p _ q z =>
        (z ((Atlas.weight_eq (A := (K u).atlas) ((K u).net.part_smooth _ (b u).smooth) q).trans (congrFun (hm u l l.2).1 _))).elim] with T sl far van kp a a' χ t t'
  have e (M) (on : T.LiesOn S M) : (∑ u, (K u).net.test T (f u) S χ) M = (∑ α : J × Fin m, (K α.1).net.term T (f α.1) S χ α.2) M := by
    simp only [Finset.sum_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => (tsum_eq_sum (s := .range m) fun l h => ?_).trans (Finset.sum_range _)
    exact van u ⟨l, by simpa using h⟩ a χ _ (t.mono fun _ m => m.mono fun _ _ => inf_le_left) (far u l a χ t) M on on
  exact (sl kp a a' χ _ t (fun α => far α.1 α.2 a χ t) ⟨fun A B C h x y z => by simpa only [e, x, y, z] using t'.1 h x y z, t'.2, fun m => e _ m ▸ t'.le m⟩).congr
    fun M on _ => e M on

end FormsAsCovers.Tests.Hecke
