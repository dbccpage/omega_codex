import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.AnnulusSections
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests

noncomputable section
namespace SteinbergForms.Filling.Stokes
open GaussianFoundations Maass RankTwoForms ValuedField Lin.Sub Finset Matrix Filter Topology
variable [SteinbergRankThree.Datum] {n : ℕ} {K : Fin 2 → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {Y : ∀ i, Fibre n (K i)} (A : Annulus Y)
  {H : Matrix (Fin 2) (Fin 2) ℝ} {w : ℝ}

theorem act_map_le (a : A.Matrix) (i) : (A.map a i).act (ball 0) ≤ ball 0 := by
  have sum {α ι κ : Type} [Finite ι] [Finite κ] (s : Finset α) (f : α → (K i).Map ι κ) (h : ∀ j, (f j).act (ball 0) ≤ ball 0) :
      (∑ j ∈ s, f j).act (ball 0) ≤ ball 0 :=
    sum_induction f (·.act (ball 0) ≤ ball 0) (fun _ _ x y => (act_add_le ..).trans (sup_le x y)) (by simp) fun _ _ => h _
  refine sum _ _ fun u => sum _ _ fun v => ?_
  have p : (a.target u - a.source v).Primitive := fun l m => by
    classical exact (mem_union.1 (Finsupp.support_sub m)).elim (a.target_primitive u l) (a.source_primitive v l)
  simp only [act_comp, act_ofMat]
  exact map_le_ball _ ((act_mono _ (map_ball_le ..)).trans ((Y i).act_le (A.res_mem i p (a.mem u v)) (A.off_res _ _)))

omit [SteinbergRankThree.Datum] in
theorem tendsto_len_atTop {K : Lin} [Tensor K] [ValuedField K] {ι : Type} [Finite ι] {M : K.Mod ι} (l : M ≤ ball 0) :
    Tendsto (fun θ => len M (ball θ) / θ) atTop (𝓝 (rk (ValuedField.span M))) := by
  simpa only [rkMod, inf_of_le_left l] using tendsto_rkMod_atTop M

theorem tendsto_len (a : A.Matrix) (i) : Tendsto (fun θ => A.len a i θ / θ) atTop (𝓝 (rk (A.map a i).range / (Y i).unit)) := by
  simpa [Annulus.len, div_right_comm _ (Y i).unit] using (tendsto_len_atTop (act_map_le A a i)).div_const (Y i).unit

theorem le_len (a : A.Matrix) (i θ) : 0 ≤ A.len a i θ := div_nonneg (len_nonneg ..) (Y i).unit_pos.le

theorem eventually_gap (a : A.Matrix) (i) {ε : ℝ} (p : 0 < ε) : ∀ᶠ θ in atTop, ∀ L ≥ (1 : ℝ), A.len a i (L * θ) ≤ L * A.len a i θ + ε * (L * θ) := by
  obtain ⟨t, h⟩ := Metric.cauchySeq_iff.1 (tendsto_len A a i).cauchySeq ε p
  filter_upwards [eventually_ge_atTop t, eventually_gt_atTop 0] with θ l q L k
  have := (le_abs_self _).trans (h (L * θ) (by nlinarith) θ l).le
  field_simp at this; linarith

variable {A} in
structure AnnulusSectionReading.Good (X : AnnulusSectionReading A.toRing H w) (s : Set A.Matrix) (κ C : ℝ) (E : A.Matrix → ℝ → ℝ) : Prop where
  pos : 0 < κ
  side (i) : Side A.toRing X.value (⋃ a ∈ s, a.divisors) (κ * C) (fun β : BaseWeightSlopes w => β.lo i) (·.hi i) (X.read i)
  cut_eq {β γ : BaseWeightSlopes w} {t} : 0 ≤ t → H *ᵥ γ.hi = H *ᵥ β.hi + t → γ.lo = β.lo - t → ∀ a ∈ s, ∀ D ∈ a.divisors, X.cut β t D = X.T γ D
  fibre {β : BaseWeightSlopes w} {i} {θ ε : ℝ} : β.lo i = 0 → 0 < θ → 0 < ε → ∀ a ∈ s,
    |len (a.image X.value (X.read i β)) (ball θ) - κ * β.hi i * A.len a i θ| ≤ κ * θ * (ε * β.hi i + E a ε * θ)

omit [SteinbergRankThree.Datum] in
def BaseWeightSlopes.const {x y : ℝ} (a : 0 ≤ x) (b : x < y) (c : y ≤ w) : BaseWeightSlopes w := ⟨fun _ => x, fun _ => y, fun _ => ⟨a, b, c⟩⟩

namespace AnnulusSectionReading.Good
variable {A} {X : AnnulusSectionReading A.toRing H w} {s : Set A.Matrix} {κ C θ ε η : ℝ} {E : A.Matrix → ℝ → ℝ} (g : X.Good s κ C E) {a : A.Matrix} (m : a ∈ s)
  (p : 0 < θ) (q : 0 < ε)
include g m p q

theorem near (β : BaseWeightSlopes w) (i) : |len (a.image X.value (X.read i β)) (ball θ) - κ * (β.hi i - β.lo i) * A.len a i θ| ≤
    2 * κ * θ * (ε * w + (|E a ε| + C * a.size) * θ) := by
  obtain ⟨x, y, z⟩ := β.mem i
  have := g.pos
  have f (γ : BaseWeightSlopes w) (e : γ.lo i = 0) := abs_le.1 ((g.fibre e p q a m).trans (show _ ≤ κ * θ * (ε * w + |E a ε| * θ) by
    gcongr; exacts [(γ.mem i).2.2, le_abs_self _]))
  have d : a.divisors ⊆ ⋃ a ∈ s, a.divisors := Set.subset_biUnion_of_mem m
  have c := mul_nonneg (mul_nonneg (g.side i).nonneg (sq_nonneg θ)) a.size_nonneg
  obtain e | l := x.eq_or_lt
  · have := f β e.symm
    rw [← e, abs_le]; constructor <;> linarith
  let α : BaseWeightSlopes w := .const le_rfl l (y.le.trans z)
  let γ : BaseWeightSlopes w := .const le_rfl (l.trans y) z
  have u := f α rfl; have v := f γ rfl
  rw [show α.hi i = β.lo i from rfl] at u; rw [show γ.hi i = β.hi i from rfl] at v
  have := (g.side i).len_le d p.le (α := α) (β := β) (γ := γ) rfl rfl rfl
  have := (g.side i).le_len d p.le (α := α) (β := β) (γ := γ) rfl rfl rfl fun β => (β.mem i).2.1.le
  rw [abs_le]; constructor <;> linarith

theorem near_quotient {γ γ' : BaseWeightSlopes w} {i} (e : γ.lo i = γ'.lo i) (l : a.image X.value (X.read i γ') ≤ a.image X.value (X.read i γ)) :
    |len (a.image X.value (X.read i γ)) (a.goal (X.read i γ') ⊔ ball θ) - κ * |γ.hi i - γ'.hi i| * A.len a i θ| ≤
      4 * κ * θ * (ε * w + (|E a ε| + C * a.size) * θ) := by
  have d : a.divisors ⊆ ⋃ a ∈ s, a.divisors := Set.subset_biUnion_of_mem m
  have c := mul_nonneg (g.side i).nonneg (sq_nonneg θ)
  have := mul_nonneg c a.size_nonneg
  obtain ⟨x, y, z⟩ := γ'.mem i
  have : 0 ≤ κ * θ * (ε * w + |E a ε| * θ) := by have := g.pos; have := x.trans (y.le.trans z); positivity
  have f (β) := abs_le.1 (g.near m p q β i)
  obtain k | k := lt_or_ge (γ'.hi i) (γ.hi i)
  · let β : BaseWeightSlopes w := .const (x.trans y.le) k (γ.mem i).2.2
    have u := f β
    have := abs_le.1 ((g.side i).len_quotient d p.le (β := β) e rfl rfl fun β => (β.mem i).2.1.le)
    rw [show β.hi i - β.lo i = γ.hi i - γ'.hi i from rfl] at u
    rw [abs_of_pos (sub_pos.2 k), abs_le]; constructor <;> linarith
  have u := a.len_goal_le c ((g.side i).sup_bounded {γ}) fun D m => (g.side i).inside (γ := γ') p.le (by simp [e, k]) D (d m)
  have := (g.side i).goal_le a γ; have := (g.side i).image_le a γ
  have v := f γ
  rw [sup_singleton] at u; rw [e] at v
  rw [abs_of_nonpos (sub_nonpos.2 k), abs_le]; constructor
  · linarith [f γ', len_mono_left l (ball θ), len_nonneg (a.image X.value (X.read i γ)) (a.goal (X.read i γ') ⊔ ball θ)]
  · linarith [len_mono_left this (a.goal (X.read i γ') ⊔ ball θ), mul_nonneg (mul_nonneg g.pos.le (sub_nonneg.2 k)) (le_len A a i θ)]

theorem strict {J L : ℕ} {d : ℝ} (pos : 0 < d) (e : w = (J + 1) * d) (i) (α : ℕ → BaseWeightSlopes w) {β : ℕ → ℕ → BaseWeightSlopes w}
    (k : ∀ k < L, ∀ j < J, (j + 1) * d < (β j k).lo i ∧ (β j k).hi i < (j + 2) * d)
    (gap : A.len a i (L * θ) ≤ L * A.len a i θ + ε * (L * θ)) (h₁ : 3 * ε * w ≤ η * (L * θ)) (h₂ : E a ε + C * a.size ≤ η)
    (h₃ : E a ε + (11 * J + 1) * C * a.size ≤ η * L) :
    ∑ j ∈ range J, ∑ k ∈ range L, excess θ X.value (X.read i) a (twist (-(k * θ)) (a.image X.value (X.read i (α j)))) (β j k) ≤
      3 * η * κ * (L * θ) ^ 2 := by
  have := g.pos
  have : 0 < w := e ▸ by positivity
  let γ : BaseWeightSlopes w := .const le_rfl this le_rfl
  refine ((g.side i).strict (Set.subset_biUnion_of_mem m) p.le pos (fun β => ⟨(β.mem i).1, (β.mem i).2.1.le, e ▸ (β.mem i).2.2⟩)
    (fun _ _ x y z => ⟨.const x y (e ▸ z), rfl, rfl⟩) (γ := γ) rfl e L α k).trans ?_
  have u := (abs_le.1 (g.fibre (β := γ) (i := i) rfl p q a m)).1
  obtain rfl | l := eq_or_ne L 0
  · simp [len_of_le ((g.side i).image_le_ball a γ)]
  have v := (abs_le.1 (g.fibre (β := γ) (i := i) (θ := L * θ) rfl (by positivity) q a m)).2
  rw [show γ.hi i = w from rfl] at u v
  linear_combination v + (L : ℝ) * u + κ * w * gap + κ * (L * θ) * h₁ + κ * (L * θ) ^ 2 * h₂ + κ * L * θ ^ 2 * h₃

end AnnulusSectionReading.Good

omit [SteinbergRankThree.Datum] in
theorem exists_shifts (G : Matrix (Fin 2) (Fin 2) ℝ) : ∃ d > (0 : ℝ), ∀ Θ > (0 : ℝ), ∀ J > (0 : ℕ), ∀ {α : Type} (s : α → Fin 2 → ℝ),
    (∀ x i, s x i ∈ Set.Icc 0 Θ) → ∃ (o : ℕ → BaseWeightSlopes ((J + 1) * (d * Θ))) (β : ℕ → α → BaseWeightSlopes ((J + 1) * (d * Θ))), ∀ j x,
      (β j x).lo = (o j).lo - s x ∧ (β j x).hi = (o j).hi + G *ᵥ s x ∧ ∀ i,
        (j < J → (j + 1) * (d * Θ) < (β j x).lo i ∧ (β j x).hi i < (j + 2) * (d * Θ)) := by
  obtain ⟨c, b⟩ := Finite.exists_le fun i => ∑ j, |G i j|
  have z : 0 ≤ c := (b 0).trans' (by positivity)
  refine ⟨2 * c + 4, by positivity, fun Θ p J q α s m => ?_⟩
  have g (x i) : |(G *ᵥ s x) i| ≤ c * Θ := by
    grw [← b i, sum_mul, mulVec, dotProduct, abs_sum_le_sum_abs]
    gcongr with j; grw [abs_mul, abs_of_nonneg (m x j).1, (m x j).2]
  simp only [abs_le] at g
  let t (j : ℕ) : ℝ := ((j % J : ℕ) + 1) * ((2 * c + 4) * Θ)
  have u (j) : 0 ≤ t j ∧ t j ≤ J * ((2 * c + 4) * Θ) := ⟨by positivity, by unfold t; gcongr; exact_mod_cast Nat.mod_lt j q⟩
  have := mul_nonneg z p.le
  refine ⟨fun j => .const (x := t j + 2 * Θ) (y := t j + 2 * Θ + (c + 1) * Θ) (by linarith [u j]) (by linarith) (by linarith [u j]),
    fun j x => ⟨fun i => t j + 2 * Θ - s x i, fun i => t j + 2 * Θ + (c + 1) * Θ + (G *ᵥ s x) i, fun i => ?_⟩, fun j x => ⟨rfl, rfl, fun i l => ?_⟩⟩
  on_goal 2 => simp only [t, Nat.mod_eq_of_lt l]
  all_goals obtain ⟨_, _⟩ := m x i; have := g x i; have := u j; refine ⟨?_, ?_⟩ <;> (try constructor) <;> (try dsimp only) <;> linarith

theorem stokes_of_readings {G : Matrix (Fin 2) (Fin 2) ℝ} (inv : H * G = 1) (sym : G 1 0 = G 0 1) (ne : G 0 1 ≠ 0) {C : ℝ} {E : A.Matrix → ℝ → ℝ}
    (h : ∀ w > 0, ∀ s : Set A.Matrix, s.Finite → ∃ (X : AnnulusSectionReading A.toRing H w) (κ : ℝ), X.Good s κ C E) : A.Stokes := by
  obtain ⟨d, d0, shifts⟩ := exists_shifts G
  intro r fin ε e0
  lift r to Finset A.Matrix using fin
  let η := ε * |G 0 1| / (12 * (#r + 1))
  let ε₁ := η / (6 * d)
  have η0 : 0 < η := by positivity
  have big {x : ℝ} (p : 0 < x) (y : ℝ) : ∀ᶠ J : ℕ in atTop, y ≤ x * J := (tendsto_natCast_atTop_atTop.const_mul_atTop p).eventually_ge_atTop y
  filter_upwards [eventually_gt_atTop 0, r.eventually_all.2 fun a _ => eventually_all.2 fun i => eventually_gap A a i (ε := ε₁) (by positivity)]
    with θ p gap s fin δ' δ0
  obtain ⟨δ, δ0, small⟩ := exists_between (lt_min δ0 (show 0 < ε * θ / 4 by positivity))
  rw [lt_min_iff] at small
  replace fin := r.finite_toSet.union fin
  obtain ⟨J, J0, hJ⟩ := ((eventually_gt_atTop 0).and (r.eventually_all.2 fun a _ => big η0 (E a ε₁ + C * a.size))).exists
  let ε₂ := δ * |G 0 1| / (8 * θ * (J + 1) * d)
  obtain ⟨L, L0, hL, hL'⟩ := ((eventually_gt_atTop 0).and ((r.eventually_all.2 fun a _ => big (x := η * J) (by positivity)
    (E a ε₁ + (11 * J + 1) * C * a.size)).and (fin.eventually_all.2 fun a _ => big (x := δ * |G 0 1|) (by positivity) (8 * θ * (|E a ε₂| + C * a.size))))).exists
  obtain ⟨X, κ, g⟩ := h ((J + 1) * (d * (L * θ))) (by positivity) _ fin
  have κ0 := g.pos
  have b : A.Keeps X.value fun _ => ball 0 := (g.side 0).integral
  let t (x : Fin 2 × ℕ × Bool) : Fin 2 → ℝ := Pi.single x.1 ((min x.2.1 L : ℕ) * θ) + cond x.2.2 (Pi.single (1 - x.1) (L * θ)) 0
  have mem (x i) : t x i ∈ Set.Icc 0 (L * θ) := by obtain ⟨q, k, c⟩ := x; fin_cases q <;> fin_cases i <;> cases c <;> simp [t, p]
  obtain ⟨o, β, k⟩ := shifts (L * θ) (by positivity) J J0 t mem
  choose lo hi far using k
  have low (j x) {a} (m : a ∈ ↑r ∪ s) : X.Lowers (o j) a (t x) (β j x) :=
    have e : H *ᵥ (β j x).hi = H *ᵥ (o j).hi + t x := by rw [hi, mulVec_add, mulVec_mulVec, inv, one_mulVec]
    ⟨e, g.cut_eq (fun _ => (mem ..).1) e (lo j x) a m⟩
  have top (j q) {a} (m : a ∈ ↑r ∪ s) (k) (l : k < L) : X.Lowers (o j) a (Pi.single q (k * θ)) (β j (q, k, false)) := by simpa [t, l.le] using low j (q, k, false) m
  have bot (j q) {a} (m : a ∈ ↑r ∪ s) (k) (l : k < L) : X.Lowers (o j) a (Pi.single q (k * θ) + Pi.single (1 - q) (L * θ)) (β j (q, k, true)) := by
    simpa [t, l.le] using low j (q, k, true) m
  let x j a q := ∑ k ∈ range L, excess θ X.value (X.read q) a (twist (-(k * θ)) (a.image X.value (X.read q (o j)))) (β j (q, k, false))
  have x0 (j a) (m : a ∈ r) (q) : 0 ≤ x j a q := sum_nonneg fun k l => sub_nonneg.2 <| len_mono_left (le_inf (by
    rw [(top j q (.inl m) k (mem_range.1 l)).image, X.image_read, twist_twist, ← neg_add_rev, Pi.single_eq_same]
    exact X.view_mono _ _ _ _ (a.image_mono _ fun _ _ => X.cut_le ..)) ((g.side q).image_le ..)) _ (within_ball (inf_le_right.trans ((g.side q).goal_le ..)) _)
  have bound (a) (i : a ∈ r) (q) : ∑ j ∈ range J, x j a q ≤ 3 * (η * J) * κ * (L * θ) ^ 2 :=
    g.strict (.inl i) p (ε := ε₁) (by positivity) (by positivity) rfl q o (fun _ _ _ => far _ _ _) (gap a i q L (by exact_mod_cast L0)) (by
      have : (1 : ℝ) ≤ J := by exact_mod_cast J0
      unfold ε₁; field_simp; linarith) (hJ a i) (hL a i)
  let m := κ * (|G 0 1| * (L * θ))
  have m0 : 0 < m := by positivity
  obtain ⟨j, -, good⟩ := exists_le_of_sum_le (nonempty_range_iff.2 J0.ne') (f := fun j => ∑ a ∈ r ×ˢ univ, x j a.1 a.2) (g := fun _ => ε * θ * (L * m) / 2) (by
    rw [sum_comm]; refine (sum_le_sum fun a m => bound _ (mem_product.1 m).1 _).trans ?_
    simp [η, m]; field_simp; linarith)
  have same (q k) : t (q, k, true) q = t (q, k, false) q := by fin_cases q <;> simp [t]
  have base (q k) : (β j (q, k, false)).lo q = (β j (q, k, true)).lo q := by simp [lo, same]
  have mass (q k) : |(β j (q, k, false)).hi q - (β j (q, k, true)).hi q| = |G 0 1| * (L * θ) := by
    simp only [hi, Pi.add_apply, mulVec, dotProduct]; fin_cases q <;> simp [t, sym, abs_of_pos p]
  have err (a) (i : a ∈ ↑r ∪ s) : 4 * κ * θ * (ε₂ * ((J + 1) * (d * (L * θ))) + (|E a ε₂| + C * a.size) * θ) ≤ δ * m := by
    have : ε₂ * (8 * θ * (J + 1) * d) = δ * |G 0 1| := div_mul_cancel₀ _ (by positivity)
    linear_combination κ * θ / 2 * hL' a i + κ * L * θ / 2 * this
  have near (q k) (l : k < L) (a) (i : a ∈ ↑r ∪ s) : |(X.module (o j) b L p.le).len a q k (k + 1) - m * A.len a q θ| ≤ δ * m := by
    have := g.near_quotient i p (ε := ε₂) (by positivity) (base q k) (by
      rw [(low j _ i).image, (low j _ i).image, same]
      exact X.view_mono _ _ _ _ (a.image_mono _ fun _ _ => X.cut_anti _ (by simp [t, p]) _))
    rw [mass] at this; rw [X.len_step b p.le (top j q i k l) (bot j q i k l)]; exact this.trans (err a i)
  refine ⟨X.module (o j) b L p.le, m, ⟨m0, L0, fun q k D => ?_, fun q k l a i => (near q k l a (.inr i)).trans (by gcongr; exact small.1.le)⟩, fun q a i => ?_⟩
  · exact ((twist θ).map_sup ..).trans_le (sup_le_sup (X.twist_cut_le _ p.le (fun i => by by_cases e : i = q <;> simp [e, add_mul, p.le]) _) (twist_le _ p.le))
  have := (single_le_sum (f := fun a : _ × _ => x j a.1 a.2) (fun _ m => x0 _ _ (mem_product.1 m).1 _) (a := (a, q)) (by simpa)).trans good
  refine (X.len_total b p.le (top j q (.inl i)) (bot j q (.inl i))).trans ((sum_le_sum fun (k : ℕ) l => show _ ≤
    excess θ X.value (X.read q) a (twist (-(k * θ)) (a.image X.value (X.read q (o j)))) (β j (q, k, false)) +
      ((X.module (o j) b L p.le).len a q k (k + 1) + ε * θ * m / 2) from ?_).trans ?_)
  · have f (c) := abs_le.1 (g.near (.inl i) p (ε := ε₂) (by positivity) (β j (q, k, c)) q)
    have u := f false
    rw [base] at u; unfold excess
    linarith [f true, err a (.inl i), abs_le.1 (near q k (mem_range.1 l) a (.inl i)), mul_lt_mul_of_pos_right small.2 m0,
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans (mass q k).le) (mul_nonneg κ0.le (le_len A a q θ))]
  · rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, show (X.module (o j) b L p.le).steps = L from rfl]; linarith

end SteinbergForms.Filling.Stokes
