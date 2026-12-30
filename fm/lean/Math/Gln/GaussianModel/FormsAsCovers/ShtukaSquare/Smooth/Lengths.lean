import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Fibre

noncomputable section
namespace FormsAsCovers.Blur.Image
open GaussianFoundations.Laurent
variable {R : Type} [OpField R] {𝒮 : ℝ × ℝ → AddSubgroup R} {𝔞 𝔞' 𝔟 𝔟' 𝔠 : Gens R} {D E : ℝ × ℝ}

@[simp] theorem Gens.mul_one (𝔞 : Gens R) : 𝔞.mul {(0, 1)} = 𝔞 := by simp [Gens.mul]
@[simp] theorem Gens.one_mul (𝔞 : Gens R) : Gens.mul {(0, 1)} 𝔞 = 𝔞 := by simp [Gens.mul]
theorem Gens.mul_assoc (𝔞 𝔟 𝔠 : Gens R) : (𝔞.mul 𝔟).mul 𝔠 = 𝔞.mul (𝔟.mul 𝔠) := Set.image2_assoc fun _ _ _ => by simp only [add_assoc, _root_.mul_assoc]

namespace Space₂
variable (N : Space₂ 𝒮)

theorem ideal_mul (X) (𝔞 𝔟 : Gens R) (D) : N.ideal X (𝔞.mul 𝔟) D = N.ideal (N.ideal X 𝔟) 𝔞 D := by
  simp only [ideal, Gens.mul, iSup_image2, Submodule.map_iSup, ← Submodule.map_comp, sub_sub]
  refine biSup_congr fun p _ => biSup_congr fun q _ => ?_; congr 1; ext; simp [mul_smul]

theorem ideal_mul_comm {s : R} (c : ∀ p ∈ 𝔞, Commute s p.2) (X E D) :
    N.ideal X (𝔞.mul {(E, s)}) (E + D) = (N.ideal X 𝔞 D).map (DistribSMul.toLinearMap N.Λ N.Amb s) := by
  simp only [ideal_mul, ideal.eq_1 _ _ 𝔞, ideal_singleton, Submodule.map_iSup, ← Submodule.map_comp, add_sub_assoc, add_sub_cancel_left]
  refine biSup_congr fun p m => ?_; rw [add_sub_cancel]; congr 1; ext; simp [← mul_smul, (c p m).eq]

theorem excess_scalar {s : R} (m : s ∈ 𝒮 E) (c : ∀ f, Commute s f) (𝔞 𝔟 : Gens R) (D) : N.excess (𝔞.mul {(E, s)}) 𝔟 (E + D) ≤ N.excess 𝔞 𝔟 D := by
  refine (N.G.anti_right (N.isSub_Γ.ideal_mul_le (𝔟 := {(E, s)}) (Set.singleton_subset_iff.2 m))).trans ?_
  simpa only [N.ideal_mul_comm fun p _ => c p.2, excess] using N.G.map_le ..

end Space₂
end FormsAsCovers.Blur.Image

namespace FormsAsCovers.Blur.Diagonal
open Grand GaussianFoundations GaussianFoundations.Laurent Filter Topology Image Square
open Gens (all)
open scoped ENNReal

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {S : Square L n} {A A' : Set (Label n)} {𝔞 𝔟 𝔠 𝔠' : Gens S.R} {D D' E F F' : ℝ × ℝ}
  {σ : S.R} {κ ρ : ℝ}

namespace Square

theorem rels_subset : S.rels A ⊆ all S.sec := fun _ h => h.1
theorem rels_mono (h : A' ⊆ A) : S.rels A ⊆ S.rels A' := fun _ k => ⟨k.1, k.2.subset h⟩
theorem mul_mem_rels {p} (h : σ ∈ S.sec E) (k : p ∈ S.rels A) : (E + p.1, σ * p.2) ∈ S.rels A := ⟨S.mul_mem h k.1, k.2.mul_left (S.poly_mem h)⟩

theorem ideal_rels (N : Space₂ S.sec) (X A D) : N.ideal X (S.rels A) D = ⨆ E, ⨆ f ∈ S.eqns A 1 E, (X (D - E)).map (DistribSMul.toLinearMap N.Λ N.Amb f) := iSup_prod

theorem colength_eq : S.colength A D = S.G (S.Γ D) (S.space₂.ideal S.Γ (S.rels A) D) := congrArg (S.G · _) (S.space₂.ideal_unit ..)

theorem excess_mul_le (N : Space₂ S.sec) (a : 𝔞 ⊆ all S.sec) (b : S.rels A ⊆ 𝔟) (h : ∀ p ∈ 𝔞, N.excess 𝔠 (𝔠' ∪ S.rels A) (D - p.1) = 0) :
    N.excess (𝔞.mul 𝔠) 𝔟 D ≤ N.excess (𝔞.mul 𝔠') 𝔟 D := by
  refine (N.excess_le_add _ (𝔞.mul 𝔠') ..).trans (add_le_of_nonpos_right ((N.excess_mono (𝔟' := 𝔞.mul (𝔠' ∪ S.rels A)) subset_rfl ?_).trans ?_))
  · exact Set.image2_union_right.trans_subset (Set.union_subset_union_right _ (Set.image2_subset_iff.2 fun _ x _ y => b (mul_mem_rels (a x) y)))
  · simp only [Space₂.excess, N.ideal_mul, Space₂.ideal.eq_1 _ _ 𝔞, nonpos_iff_eq_zero, N.G.iSup_eq_zero]
    exact fun p m => nonpos_iff_eq_zero.1 ((N.G.anti_right (le_iSup₂_of_le p m le_rfl)).trans ((N.G.map_le ..).trans (h p m).le))

theorem IsPure.injects (h : S.IsPure) (d : S.IsDenom E σ) (A) : S.space₂.Injects (S.rels A) E σ := ⟨d.1, fun _ => mul_mem_rels d.1, h d A⟩

theorem IsPure.mono (h : S.IsPure) (A) : Monotone (S.colength A) := fun D D' l => by
  have d := IsDenom.theta (S := S) (sub_nonneg.2 l)
  rw [← h d, sub_add_cancel, colength_eq]; exact S.G.mono_left (S.space₂.isSub_Γ.ideal_le (Set.singleton_subset_iff.2 d.1))

variable (S) in
def Steps (A : Set (Label n)) (F F' D₀ : ℝ × ℝ) : Prop := ∃ E σ, S.IsDenom E σ ∧ ∀ 𝔞 ⊆ all S.sec, ∀ 𝔟 ⊇ S.rels A, ∀ D, (∀ p ∈ 𝔞, p.1 + D₀ ≤ D) →
  S.space₂.excess (Gens.mul 𝔞 {(E, σ)}) 𝔟 (E + (F + D)) ≤ S.space₂.excess 𝔞 𝔟 (F' + D)

variable (S) in
def HasScalarDegreeExchange (A : Set (Label n)) (F F' W D₀ : ℝ × ℝ) : Prop := ∃ (Z : Set S.R) (b : Z → S.R) (E E' : ℝ × ℝ) (σ σ' : S.R), S.IsDenom E σ ∧ S.IsDenom E' σ' ∧
  (∀ f, Commute σ' f) ∧ E + F = E' + F' ∧ (∀ s : Z, s.1 ∈ S.sec F ∧ b s ∈ S.sec F' ∧ (E + F, σ * s - σ' * b s) ∈ S.rels A) ∧
    ∀ D ≥ D₀, S.space₂.excess {(W, S.theta W)} (.of F fun s : Z => s) (W + (F + D)) = 0

theorem exists_canTrade (h : S.HasMonomials) {w : ℝ} (pw : 0 < w) (y : Bool) : ∃ β ∈ 𝓝 (1 : Label n), ∀ᶠ N : ℕ in atTop, ∀ A ⊆ β,
    S.HasScalarDegreeExchange A (bidegree y N 0) (bidegree y (w / 2 * N) ((1 + w) * N)) (bidegree y (w / 2 * N) 0) (bidegree y (w * N + 1) 1) := by
  refine (exists_scalar_identity h (half_pos pw) y).imp fun β k => ⟨k.1, (k.2 1).mono fun N ⟨Z, _, gen, F', le, E, σ, s₀, comm, d, d₀, trade⟩ A sub => ?_⟩
  rw [show N • bidegree y 1 0 = bidegree y N 0 by cases y <;> simp [bidegree]] at d₀ trade
  choose ms b mb eq using fun s : Z => trade s s.2
  have p : 0 ≤ w * N := by positivity
  have θ := IsDenom.theta (S := S) (D := bidegree y (w / 2 * N) ((1 + w) * N) - F') (sub_nonneg.2 (le.trans (by cases y <;> simp [bidegree] <;> linarith)))
  generalize bidegree y (w / 2 * N) ((1 + w) * N) = F'' at θ
  have deg : F'' - F' + E + bidegree y N 0 = E + bidegree y N 0 - F' + F'' := by abel
  replace mb (s) : S.theta (F'' - F') * b s ∈ S.sec F'' := by simpa using S.mul_mem θ.1 (mb s)
  refine ⟨Z, _, _, _, _, _, θ.mul d, d₀, comm, deg, fun s => ⟨ms s, mb s, sub_mem (S.mul_mem (θ.mul d).1 (ms s)) (deg ▸ S.mul_mem d₀.1 (mb s)), ?_⟩, ?_⟩
  · simpa only [mul_sub, mul_assoc, (S.theta_comm _ s₀).left_comm] using ((eq s).subset sub).mul_left (S.poly_mem θ.1)
  rintro ⟨a, c⟩ l
  rw [Space₂.excess, Space₂.ideal_singleton, add_sub_cancel_left, add_left_comm, Space₂.ideal_of, iSup_subtype]
  cases y <;> simp [bidegree] at l
  exacts [by simpa [bidegree, add_comm, im] using gen c a (by linarith) (by linarith), by simpa [bidegree, add_comm, im] using gen a c (by linarith) (by linarith)]

theorem HasScalarDegreeExchange.steps {W D₀} (pos : 0 ≤ W) : S.HasScalarDegreeExchange A F F' W D₀ → S.Steps A F (F' + W) D₀ := by
  rintro ⟨Z, b, E, E', σ, σ', d, d', comm, deg, eq, gen⟩
  refine ⟨_, _, d.mul (.theta pos), fun 𝔞 a 𝔟 sub D room => (excess_mul_le _ (𝔠' := {(E', σ')}) a sub fun p m => ?_).trans ?_⟩
  · replace gen := gen _ (le_sub_iff_add_le'.2 (room p m))
    rw [Space₂.excess, Space₂.ideal_singleton, add_sub_cancel_left, add_left_comm, Space₂.ideal_of] at gen
    rw [add_sub_assoc, add_sub_assoc, Space₂.excess, Space₂.ideal_singleton, add_sub_cancel_left, Space₂.ideal_union, add_add_add_comm]
    refine nonpos_iff_eq_zero.1 ((S.G.mono (im_mul ..).le ?_).trans ((S.G.map_le ..).trans gen.le))
    refine Submodule.map_le_iff_le_comap.2 (iSup_le fun s => Submodule.map_le_iff_le_comap.2 fun ξ k => Submodule.mem_sup.2 ⟨σ' • b s • ξ,
      S.space₂.smul_mem_ideal (p := (E', σ')) rfl ?_, _, S.space₂.smul_mem_ideal (ξ := ξ) (eq s).2.2 (by simpa using k), by simp [sub_smul, mul_smul]⟩)
    simpa only [deg, add_assoc, add_sub_cancel_left] using S.smul_mem (eq s).2.1 k
  · rw [add_add_add_comm, deg, add_assoc, add_assoc F']; exact S.space₂.excess_scalar d'.1 comm ..

theorem exists_steps (h : S.HasMonomials) {w : ℝ} (pw : 0 < w) (y : Bool) : ∃ β ∈ 𝓝 (1 : Label n), ∀ᶠ N : ℕ in atTop, ∀ A ⊆ β,
    S.Steps A (bidegree y N 0) (bidegree y (w * N) ((1 + w) * N)) (bidegree y (w * N + 1) 1) := (exists_canTrade h pw y).imp fun _ k => ⟨k.1, k.2.mono fun N h A sub => by
  convert (h A sub).steps (by cases y <;> simp [bidegree, Prod.le_def] <;> positivity) using 1
  cases y <;> simp [bidegree, ← add_mul]⟩

theorem IsPure.colength_le (pure : S.IsPure) {w N κ : ℝ} (pw : w ∈ Set.Ioo 0 1) (pN : 0 < N) (pκ : 0 < κ) (le : (1 + w) * κ ≤ 1 - w)
    (h : S.Steps A (N, 0) (w * N, (1 + w) * N) (w * N + 1, 1)) {a b t : ℝ} (pa : 0 ≤ a) (pb : 1 ≤ b) (large : w * N + 1 + N ≤ t) :
    S.colength A (a, b) ≤ S.colength A (t, b + a / κ) := by
  obtain ⟨E, σ, d, step⟩ := h
  have p := mul_pos pw.1 pN
  obtain ⟨k, l⟩ := Archimedean.arch a (mul_pos (sub_pos.2 pw.2) pN)
  induction k generalizing a b with
  | zero => exact pure.mono A ⟨l.trans (by rw [zero_smul]; linarith), le_add_of_nonneg_right (by positivity)⟩
  | succ k i =>
    refine (le_or_gt a t).elim (fun l => pure.mono A ⟨l, le_add_of_nonneg_right (by positivity)⟩) fun big => ?_
    replace step := step {(0, 1)} (Set.singleton_subset_iff.2 S.one_mem) _ subset_rfl (a - N, b) (by simp [pb]; linarith)
    rw [Gens.one_mul, pure d, Prod.mk_add_mk, add_sub_cancel, zero_add] at step
    refine step.trans ((i (by linarith) (by nlinarith) (by rw [succ_nsmul] at l; linarith)).trans (pure.mono A ⟨le_rfl, ?_⟩))
    dsimp; field_simp; nlinarith

variable {K : Space₂ S.sec}

theorem IsGeneric.tendsto (h : S.IsGeneric K) (a : 𝔞 ⊆ all S.sec) (b : 𝔟 ⊆ all S.sec) (D : ℝ × ℝ) (c : ℝ) :
    Tendsto (fun b => (S.space₂.excess 𝔞 𝔟 (D.1, b + c)).toReal / b ^ S.d) atTop (𝓝 (K.excess 𝔞 𝔟 D).toReal) := by
  have shift := tendsto_atTop_add_const_right _ c tendsto_id
  have := ((h a b D).comp shift).mul (((tendsto_id.const_div_atTop c).const_add 1).pow S.d)
  rw [add_zero, one_pow, mul_one] at this
  refine this.congr' (((eventually_ne_atTop 0).and (shift.eventually_ne_atTop 0)).mono fun b ⟨x, y⟩ => ?_)
  dsimp at y ⊢; rw [one_add_div x, div_pow]; field_simp

theorem IsGeneric.le (h : S.IsGeneric K) (a : 𝔞 ⊆ all S.sec) (b : 𝔠 ⊆ all S.sec) (c c' : ℝ)
    (le : ∀ b ≥ 1, S.space₂.excess 𝔞 (S.rels A) (D.1, b + c) ≤ S.space₂.excess 𝔠 (S.rels A) (D'.1, b + c')) : K.excess 𝔞 (S.rels A) D ≤ K.excess 𝔠 (S.rels A) D' :=
  (ENNReal.toReal_le_toReal (K.len_ne_top (K.isSub_Γ.ideal_le a)) (K.len_ne_top (K.isSub_Γ.ideal_le b))).1 <|
    le_of_tendsto_of_tendsto (h.tendsto a rels_subset D c) (h.tendsto b rels_subset D' c') <| (eventually_ge_atTop 1).mono fun _ p =>
      div_le_div_of_nonneg_right (ENNReal.toReal_mono (ne_top (S.space₂.isSub_Γ.ideal_le b)) (le _ p)) (by positivity)

variable (S K) in
structure IsSharp (A : Set (Label n)) (ρ κ : ℝ) : Prop where
  nonneg : 0 ≤ ρ
  rank : ∀ᶠ T in atTop, K.excess {(0, 1)} (S.rels A) T = .ofReal ρ
  onto {E : ℝ × ℝ} {σ : S.R} : S.IsDenom E σ → ∀ᶠ T in atTop, K.excess {(0, 1)} ({(E, σ)} ∪ S.rels A) T = 0
  upper : ∀ r > ρ, ∀ᶠ b : ℝ in atTop, ∀ a ≥ 0, S.colength A (a, b) ≤ .ofReal (r * (b + a / κ) ^ S.d)
  lower : ∃ t : ℝ, ∀ a ≥ 0, ∀ b ≥ t, ∀ 𝔞 ⊆ all S.sec, ∀ 𝔟 ⊆ all S.sec, S.rels A ⊆ 𝔟 → ∀ D, (∀ p ∈ 𝔞, p.1 + (t + a, b) ≤ D) →
    ∀ᶠ T in atTop, .ofReal ((b + κ * a) ^ S.d) * K.excess 𝔞 𝔟 T ≤ S.space₂.excess 𝔞 𝔟 D

theorem absorb (h : ∀ᶠ T in atTop, K.excess {(0, 1)} (𝔠 ∪ S.rels A) T = 0) (a : 𝔞 ⊆ all S.sec) (deg : ∀ p ∈ 𝔞, p.1 ≤ D) (b : S.rels A ⊆ 𝔟) :
    ∀ᶠ T in atTop, K.excess 𝔞 𝔟 T ≤ K.excess (𝔞.mul 𝔠) 𝔟 T := by
  obtain ⟨T₀, h⟩ := eventually_atTop.1 h
  refine (eventually_ge_atTop (T₀ + D)).mono fun T l => ?_
  simpa only [Gens.mul_one] using excess_mul_le _ a b fun p m => h (T - p.1) (le_sub_iff_add_le.2 ((add_le_add le_rfl (deg p m)).trans l))

theorem exists_isSharp (generic : S.IsGeneric K) (least : S.IsLeast K) (pure : S.IsPure) (h : S.HasMonomials) (pκ : κ ∈ Set.Ioo 0 1) :
    ∃ β ∈ 𝓝 (1 : Label n), ∀ A ⊆ β, ∃ ρ, S.IsSharp K A ρ κ := by
  obtain ⟨w, pw, one, small⟩ : ∃ w > (0 : ℝ), w < 1 ∧ (1 + w) * κ + w < 1 :=
    ((eventually_lt_nhds one_pos).and ((Continuous.tendsto (by fun_prop) 0).eventually_lt_const (by simpa using pκ.2))).exists_gt
  obtain ⟨β₁, n₁, h₁⟩ := exists_steps h pw true
  obtain ⟨β₂, n₂, h₂⟩ := exists_steps h pw false
  obtain ⟨N, h₁, h₂, pN⟩ := (h₁.and (h₂.and (tendsto_natCast_atTop_atTop.eventually_gt_atTop (0 : ℝ)))).exists
  generalize (N : ℝ) = N at h₁ h₂ pN
  obtain ⟨t₀, large⟩ : ∃ t, w * N + 1 + N ≤ t := ⟨_, le_rfl⟩
  refine ⟨_, inter_mem n₁ n₂, fun A sub => ⟨(K.excess {(0, 1)} (S.rels A) (t₀, 0)).toReal, ?_⟩⟩
  have unit : {(0, 1)} ⊆ all S.sec := Set.singleton_subset_iff.2 S.one_mem
  have trade {a b} (pa pb) := pure.colength_le (a := a) (b := b) ⟨pw, one⟩ pN pκ.1 (by linarith) (h₁ A fun _ m => (sub m).1) pa pb large
  have rank (T : ℝ × ℝ) (l : t₀ ≤ T.1) : K.excess {(0, 1)} (S.rels A) T = K.excess {(0, 1)} (S.rels A) (t₀, 0) :=
    (generic.le unit unit 0 (T.1 / κ) fun b pb => by rw [add_zero]; exact trade (by nlinarith) pb).antisymm (generic.le unit unit 0 0 fun _ _ => pure.mono A ⟨l, le_rfl⟩)
  have onto {E σ} (d : S.IsDenom E σ) (T : ℝ × ℝ) (a : t₀ ≤ T.1) (b : t₀ ≤ T.1 - E.1) : K.excess {(0, 1)} ({(E, σ)} ∪ S.rels A) T = 0 := by
    have m : {(E, σ)} ⊆ all S.sec := Set.singleton_subset_iff.2 d.1
    have x := generic.le (D := T - E) (D' := T) unit m 0 E.2 fun b _ => (pure d A _).ge.trans_eq (congrArg _ (by ext <;> simp [add_comm]))
    rw [rank _ b, ← rank _ a] at x
    refine nonpos_iff_eq_zero.1 (ENNReal.le_of_add_le_add_left (a := K.excess _ (S.rels A) T) (K.len_ne_top (K.isSub_Γ.ideal_le m)) ?_)
    rw [← K.excess_union, add_zero]; exact (K.G.mono_left ((K.isSub_Γ.ideal_le (Set.union_subset m unit)).trans (K.ideal_unit ..).ge)).trans x
  refine ⟨ENNReal.toReal_nonneg, (eventually_ge_atTop (t₀, 0)).mono fun T l => ?_, fun {E σ} d => (eventually_ge_atTop (max t₀ (t₀ + E.1), 0)).mono fun T l =>
    onto d T (le_of_max_le_left l.1) (le_sub_iff_add_le.2 (le_of_max_le_right l.1)), fun r big => ?_, t₀ + (1 + w) * N + (2 * w * N + 1), fun a pa => ?_⟩
  · exact (rank _ l.1).trans (ENNReal.ofReal_toReal (K.len_ne_top (K.isSub_Γ.ideal_le unit))).symm
  · obtain ⟨b₀, bound⟩ := eventually_atTop.1 ((generic unit rels_subset (t₀, 0)).eventually_le_const big)
    filter_upwards [eventually_ge_atTop b₀, eventually_ge_atTop 1] with b x y a pa
    have pκ' := pκ.1
    exact (trade pa y).trans <| (ENNReal.ofReal_toReal (colength_eq.trans_ne (ne_top le_rfl))).ge.trans <|
      ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by positivity)).1 (bound (b + a / κ) (le_add_of_le_of_nonneg x (by positivity))))
  obtain ⟨E, σ, d, step⟩ : S.Steps A (0, N) ((1 + w) * N, w * N) (1, w * N + 1) := h₂ A fun _ m => (sub m).2
  have p := mul_pos pw pN
  have base {b c} (pb : 0 < b) (l : c ∈ Set.Icc 0 b) {𝔞 𝔟 : Gens S.R} (x : 𝔞 ⊆ all S.sec) (y : 𝔟 ⊆ all S.sec) (sub : S.rels A ⊆ 𝔟) {D} (room : ∀ p ∈ 𝔞, p.1 + (t₀, b) ≤ D) :
      ∀ᶠ T in atTop, .ofReal (c ^ S.d) * K.excess 𝔞 𝔟 T ≤ S.space₂.excess 𝔞 𝔟 D := (eventually_ge_atTop D).mono fun T le => by
    have θ := IsDenom.theta (S := S) (sub_nonneg.2 le)
    refine le_trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ l.1 l.2 _)) ?_) (least x y pb fun p m => (room p m).2)
    conv_lhs => rw [← Gens.mul_one 𝔞]
    refine (excess_mul_le K x sub fun p m => onto θ _ ?_ ?_).trans (by simpa using K.excess_scalar θ.1 (S.theta_comm _) 𝔞 𝔟 D) <;>
      (have : p.1.1 + t₀ ≤ D.1 := (room p m).1; dsimp; linarith [le.1])
  obtain ⟨k, l⟩ := Archimedean.arch a (show 0 < (1 + w) * N by positivity)
  replace pa : -((1 + w) * N) ≤ a := by linarith
  induction k generalizing a with intro b large 𝔞 x 𝔟 y sub D room
  | zero =>
    rw [zero_smul] at l
    exact base (b := b) (by linarith) ⟨by nlinarith [pκ.2], by nlinarith [pκ.1]⟩ x y sub fun q m => (room q m).trans' (by simp; linarith)
  | succ k i =>
    obtain neg | pos := le_total a 0
    · exact i a (neg.trans (by positivity)) pa b large 𝔞 x 𝔟 y sub D room
    have room' (q) (m : q ∈ 𝔞) := Prod.le_def.1 (room q m)
    dsimp at room'
    replace step := step 𝔞 x 𝔟 sub (D - ((1 + w) * N, w * N)) fun q m => by constructor <;> dsimp <;> linarith [room' q m]
    replace i := i (a - (1 + w) * N) (by rw [succ_nsmul] at l; linarith) (by linarith) (b + κ * ((1 + w) * N)) (by nlinarith [pκ.1]) _
      (Gens.mul_subset (𝔟 := {(E, σ)}) S.mul_mem x (Set.singleton_subset_iff.2 d.1)) 𝔟 y sub (E + ((0, N) + (D - ((1 + w) * N, w * N)))) <| by
        rintro _ ⟨q, m, _, rfl, rfl⟩; constructor <;> dsimp <;> nlinarith [room' q m]
    filter_upwards [i, absorb (𝔠 := {(E, σ)}) ((eventually_ge_atTop (max t₀ (t₀ + E.1), 0)).mono fun T l => onto d T (le_of_max_le_left l.1)
      (le_sub_iff_add_le.2 (le_of_max_le_right l.1))) x (fun q m => le_sub_iff_add_le.2 (room q m)) sub] with T i le
    exact (mul_le_mul' (le_of_eq (by congr 2; ring)) le).trans (i.trans (step.trans_eq (congrArg _ (add_sub_cancel ..))))

end Square
end FormsAsCovers.Blur.Diagonal
