import Gln.GaussianModel.TensorProducts.Cycles.Peaks
import Gln.GaussianModel.TensorProducts.Cycles.Wall.Patch
import Gln.GaussianModel.TensorProducts.CutsAndConvexity.Rules

noncomputable section
namespace GaussianTensorProducts.Cycle
open Grand Grand.𝔸 Grand.Limit Filter Topology Finset
open GaussianTensorProducts.Window (IsNear admissibleWindowData₂ opens)
open GaussianTensorProducts.Ages (Off)

variable {I P ι : Type} {r : I → ℕ} [Fintype I] [Setting I r P] {R Q δ : ι → ℝ} {𝒯 : Theory R P} {n j : ℕ} {c : ι → P → Chain n} {x U : ι → P → ℝ}
  {ψ : ι → Test (Fin n) ℝ} {i : ι} {p : P} {s s' : ℝ} {u : Fin n → 𝔸}

theorem off_of_level (h : 𝒯.Sharp c) {N} (l : N ∈ 𝒯.levels c i) (m : p ∈ 𝒯.good i) : Off (c i p) N := (h.pos i p m).elim fun _ z => Ages.off z ⟨l.1, l.2 p m⟩

theorem level_of_dvd (h : 𝒯.Sharp c) {N M} (l : N ∈ 𝒯.levels c i) (d : M ∣ N) : M ∈ 𝒯.levels c i :=
  ⟨ne_zero_of_dvd_ne_zero l.1 d, fun _ m => ((off_of_level h l m).of_dvd d).away.2⟩

theorem level_mul (h : 𝒯.Sharp c) {N M} (a : N ∈ 𝒯.levels c i) (b : M ∈ 𝒯.levels c i) : N * M ∈ 𝒯.levels c i :=
  ⟨mul_ne_zero a.1 b.1, fun _ m => ((off_of_level h a m).mul (off_of_level h b m)).away.2⟩

theorem level_two (h : 𝒯.Sharp c) : 2 ∈ 𝒯.levels c i := level_of_dvd h ⟨by simp, h.six i⟩ (by simp)

theorem exists_weight_bound₂ (h : 𝒯.IsCut c Q x) (l : 𝒯.IsLevel c fun i => (ψ i).level) (b : ∀ k, Bounded R fun i => (ψ i).seminorm k) :
    ∃ K : ι → ℝ, Bounded R K ∧ ∀ i, ∀ p ∈ 𝒯.good i, ∀ δ, |ψ i 0| ≤ δ → ∀ y ≤ x i p, ∀ t < y, Entered (c i p) y δ (ψ i) t →
      |(c i p).mass 1 t (ψ i) - heavy (c i p) y δ (ψ i)| ≤ δ + K i * √δ := by
  obtain ⟨K, k, one, clean⟩ := h.clean
  have := l.bounded
  refine ⟨fun i => √((ψ i).level ^ ((n + 2) * 2) * (ψ i).seminorm ((n + 2) * 2)) * (2 * (2 * K i + 1) ^ n), by bounded, fun i p m δ z y le t lt e => ?_⟩
  have := e.abs_sub_le (off_of_level h.sharp (l.mem i) m) ((clean i p m).mono le_rfl le)
    (inv_pos.2 (one_pos.trans_le (one i))) lt ((abs_nonneg _).trans z)
  rw [Real.sqrt_mul' _ ((abs_nonneg _).trans z), div_inv_eq_mul, mul_right_comm] at this
  grind

def tiny (n : ℕ) : ℝ := min (narrow n) (min (admissibleWindowData₂ n).ε (8 * 7 ^ n)⁻¹)

theorem tiny_pos (n) : 0 < tiny n := lt_min (narrow_pos n) (lt_min (admissibleWindowData₂ n).ε_pos (by positivity))

variable (𝒯 n) in
structure Scene where
  c : ι → P → Chain n
  (Q ρ η : ι → ℝ)
  (x top : ι → P → ℝ)
  M : ι → ℕ
  ε : ℕ → ι → ℝ
  m : Fin n → ι → ℕ
  φ : Fin n → ι → Test (Fin n) ℝ
  isCut : 𝒯.IsCut c Q x
  slim : 𝒯.Slim top
  legs (i : ι) : ∀ p ∈ 𝒯.good i, 0 < top i p → Window.Over (c i p) (top i p) ∧ Window.IsCut (c i p) (x i p)
  level : 𝒯.IsLevel c M
  waves : Waves R M ρ ε m φ
  nested : Nested n R η ρ ε
  small (i : ι) : η i * big (R i) ^ 2 ≤ tiny n
  wide (i : ι) : 3 * n + big (R i) ≤ Q i ∧ M i * ρ i + 2 ≤ Q i

namespace Scene
variable (S : Scene 𝒯 n)

theorem η_pos (i) : 0 < S.η i := (mul_pos (one_pos.trans_le (S.nested.one_le i)) (S.nested.pos n i)).trans_le (S.nested.last i)

theorem η_le (i) : S.η i ≤ (admissibleWindowData₂ n).ε ∧ 7 ^ n * S.η i ≤ 1 / 8 ∧ S.η i ≤ 1 / 8 := by
  obtain ⟨-, a, b⟩ := (le_min_iff.1 ((le_mul_of_one_le_right (S.η_pos i).le (one_le_pow₀ (one_le_big _))).trans (S.small i))).imp_right le_min_iff.1
  rw [← one_div, le_div_iff₀ (by positivity)] at b
  have := le_mul_of_one_le_left (S.η_pos i).le (one_le_pow₀ (n := n) (by simp : (1 : ℝ) ≤ 7))
  exact ⟨a, by linarith, by linarith⟩

theorem ε_le_mul (j i) : S.ε j i ≤ S.ρ i * S.ε j i := le_mul_of_one_le_left (S.nested.pos j i).le (S.nested.one_le i)

theorem ε_mono {l} (a : l ≤ j) (b : j ≤ n) (i) : S.ε l i ≤ S.ε j i := by
  induction j, a using Nat.le_induction with
  | base => rfl
  | succ j _ ih => exact (ih (by omega)).trans ((S.ε_le_mul j i).trans ((S.nested.step j i b).trans (mul_le_of_le_one_left (S.nested.pos ..).le (by linarith [S.η_le i]))))

theorem mul_ε_le (b : j ≤ n) (i) : S.ρ i * S.ε j i ≤ S.η i :=
  (mul_le_mul_of_nonneg_left (S.ε_mono b le_rfl i) (zero_le_one.trans (S.nested.one_le i))).trans (S.nested.last i)

theorem ε_le (b : j ≤ n) (i) : S.ε j i ≤ S.η i := (S.ε_le_mul j i).trans (S.mul_ε_le b i)

theorem isBoundedTestFamily_of_confined (h : Confined R S.M S.ρ ψ) : 𝒯.Probes S.c S.Q ψ :=
  have le (i) : ((ψ i).level : ℝ) ≤ S.M i := mod_cast Nat.le_of_dvd (S.level.mem i).1.bot_lt (h.level i)
  ⟨⟨S.level.bounded.of_nonneg (by simp) le, fun i => level_of_dvd S.isCut.sharp (S.level.mem i) (h.level i)⟩, h.seminorm,
    h.tail.imp fun _ => .imp_right fun k i u l => k i u (lt_of_mul_lt_mul_left (by grw [le i] at l; linarith [S.wide i]) (S.M i).cast_nonneg)⟩

def floor (i : ι) : ℝ := |S.waves.peak.choose i|

theorem negligible : Negligible R S.floor := S.waves.peak.choose_spec.1.abs

theorem peak {l} (h : S.floor i < |S.φ l i u|) : IsPeak (S.ρ i) (S.ε (l + 1) i / 8) l u := S.waves.peak.choose_spec.2 l i u ((le_abs_self _).trans_lt h)

theorem zero_le (l i) : |S.φ l i 0| ≤ S.floor i := le_of_not_gt fun h => by
  have : 1 ≤ S.ε (l + 1) i / 8 := by simpa using (S.peak h).high l le_rfl
  linarith [S.ε_le l.2 i, S.η_le i]

theorem atomic (m : p ∈ 𝒯.good i) (l : s < S.x i p) : s ∈ (S.c i p).times 1 := S.isCut.clean.elim fun _ h => (h.2.2 i p m s l).1

theorem exists_near {l : Fin n} (m : p ∈ 𝒯.good i) (T : max s s' ∈ (S.c i p).times 1) (old : ∀ k < l, ∃ u ∈ (S.c i p).group 1 s, IsNear (S.ε (k + 1) i) k u)
    (h : u ∈ (S.c i p).group 1 s') (big : S.floor i < |S.φ l i u|) (k : real u ∈ points (S.c i p) s) :
    ∃ v ∈ (S.c i p).group 1 s, IsNear (2 * (S.ε (l + 1) i / 8)) l v ∧ ∀ k < l, |real v k| ≤ 1 := by
  obtain ⟨v, x, y, z⟩ := k
  have top := S.peak big
  have := (off_of_level S.isCut.sharp (level_two S.isCut.sharp) m).close T ((S.c i p).group_mono 1 (le_max_left s s') x)
    ((S.c i p).group_mono 1 (le_max_right s s') h) (sub_mem z top.int) y
  exact IsPeak.exists_near ⟨z, y ▸ top.le, y ▸ top.high, fun k l => by simpa using add_mem (mem_lattice.1 this.mem k) (top.residue k l)⟩ x (S.nested.pos l i).le
    (fun k lt => (old k lt).imp fun _ => .imp_right (isNear_mono · (S.ε_mono lt l.2.le i)))
    (by grw [S.nested.step l i l.2]; nlinarith [S.η_le i, S.nested.pos (l + 1) i]) (by linarith [S.ε_le l.2 i, S.η_le i])

theorem exists_min_top_sub_le (l : Fin n) : ∃ O, 𝒯.Slim O ∧ ∀ i, ∀ p ∈ 𝒯.good i,
    (0 < O i p → ∃ u ∈ (S.c i p).group 1 (S.x i p - O i p), IsNear (S.ε (l + 1) i) l u ∧ ∀ k < l, |real u k| ≤ 3 / 2) ∧
    ∀ s < S.x i p, (∀ k < l, ∃ u ∈ (S.c i p).group 1 s, IsNear (S.ε (k + 1) i) k u) → ∀ s' < S.x i p, ∀ u ∈ (S.c i p).group 1 s', S.floor i < |S.φ l i u| →
      real u ∈ points (S.c i p) s → min (S.top i p) (S.x i p - s) ≤ O i p := by
  have pos := S.nested.pos (l + 1)
  have le (i) := (S.ε_le l.2 i).trans (S.η_le i).2.2
  obtain ⟨O, slim, h⟩ := S.isCut.exists_detector (k := 1) (fun i => {v | IsNear (2 * (S.ε (l + 1) i / 8)) l (v 0) ∧ ∀ k < l, |real (v 0) k| ≤ 1})
    (N := fun _ => 2) ⟨.const _, fun _ => level_two S.isCut.sharp⟩ ((Bounded.const (2 : ℝ)).mul (S.nested.inv (l + 1))) S.slim fun i v h => Fin.forall_fin_one.2 <|
      have b := isNear_bounds h.1 (by linarith [le i]); ⟨h.1.int, b.1, by linarith [S.wide i, one_le_big (R i), n.cast_nonneg (α := ℝ)]⟩
  refine ⟨O, slim, fun i p m => ⟨fun z => ?_, fun s a old s' b u mem big k => ?_⟩⟩
  · obtain ⟨v, a, b⟩ := (h i p m).2.2 z
    have : Real.exp (-(2 * (S.ε (l + 1) i)⁻¹)) ≤ S.ε (l + 1) i / 2 := by
      rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (half_pos (pos i)) (by grw [← Real.add_one_le_exp]; simp [div_eq_mul_inv])
    exact (b 0).imp fun u => .imp_right fun k => (isNear_of_close a.1 a.2 (k.mono this) (by linarith [le i])).imp_left (isNear_mono · (by linarith [pos i]))
  obtain ⟨w, x, y⟩ := S.exists_near m (S.atomic m (max_lt a b)) old mem big k
  exact (h i p m).2.1 s (fun _ => w) y fun _ => x

def age : ℕ → ι → P → ℝ | 0 => S.top | j + 1 => if h : j < n then fun i p => min (age j i p) ((S.exists_min_top_sub_le ⟨j, h⟩).choose i p) else age j

theorem age_succ (h : j < n) : S.age (j + 1) i p = min (S.age j i p) ((S.exists_min_top_sub_le ⟨j, h⟩).choose i p) := by simp [age, h]

theorem slim_age_of_rank : ∀ j, 𝒯.Slim (S.age j)
  | 0 => S.slim | j + 1 => by rw [age]; split; exacts [(slim_age_of_rank j).min (S.exists_min_top_sub_le _).choose_spec.1, slim_age_of_rank j]

theorem age_anti : Antitone (S.age · i p) := antitone_nat_of_succ_le fun j => by rw [age]; split <;> simp

theorem exists_isNear_mem_group (m : p ∈ 𝒯.good i) (z : 0 < S.age j i p) (le : S.x i p - S.age j i p ≤ s) (l : Fin n) (lt : l < j) :
    ∃ u ∈ (S.c i p).group 1 s, IsNear (S.ε (l + 1) i) l u ∧ ∀ k < l, |real u k| ≤ 3 / 2 :=
  have := (S.age_anti lt).trans ((S.age_succ (i := i) (p := p) l.2).trans_le (min_le_right ..))
  (((S.exists_min_top_sub_le l).choose_spec.2 i p m).1 (z.trans_le this)).imp fun _ => .imp_left ((S.c i p).group_mono 1 ((sub_le_sub_left this _).trans le) ·)

def θ (l : Fin n) (i : ι) (p : P) : ℝ := heavy (S.c i p) (S.x i p) (S.floor i) (S.φ l i)

abbrev AgeCondition (l : Fin n) (i : ι) (p : P) : ℝ → Prop := Entered (S.c i p) (S.x i p) (S.floor i) (S.φ l i)

theorem off (m : p ∈ 𝒯.good i) (l) : Off (S.c i p) (S.φ l i).level := off_of_level S.isCut.sharp ((S.isBoundedTestFamily_of_confined (S.waves.confined l)).level.mem i) m

theorem le_age (m : p ∈ 𝒯.good i) (lt : s < S.x i p) (top : S.x i p - s ≤ S.top i p) (h : ∀ l : Fin n, l < j → S.θ l i p ≠ 0 ∧ S.AgeCondition l i p s) (le : j ≤ n) :
    S.x i p - s ≤ S.age j i p := by
  induction j with
  | zero => exact top
  | succ j ih =>
    have ih := ih (fun l k => h l (by omega)) (by omega)
    obtain ⟨z, e⟩ := h ⟨j, le⟩ j.lt_succ_self
    obtain ⟨s', a, u, b, d⟩ := exists_lt_abs_of_heavy_ne_zero (S.off m _) z
    rw [S.age_succ le]
    exact le_min ih ((le_min top le_rfl).trans (((S.exists_min_top_sub_le ⟨j, le⟩).choose_spec.2 i p m).2 s lt
      (fun k l => (S.exists_isNear_mem_group m (j := j) (by linarith) (by linarith) k l).imp fun _ => .imp_right And.left) s' a u b d (e _ a _ b d)))

def depth (j : ℕ) (i : ι) (p : P) : ℝ := (admissibleWindowData₂ n).depth (S.c i p) (S.x i p) (S.top i p) j

theorem slim_lattice_depth (j) : 𝒯.Slim (S.depth j) := S.isCut.isCuttingDivisor_depth (fun i => le_of_add_le_of_nonneg_right (S.wide i).1 (by simp)) S.slim j

theorem depth_mono (m : p ∈ 𝒯.good i) : Monotone (S.depth · i p) :=
  (admissibleWindowData₂ n).depth_mono (off_of_level S.isCut.sharp (S.level.mem i) m).sharp (fun _ => S.atomic m) (S.slim.nonneg i p m)

@[simp] theorem depth_top : S.depth n = S.top := funext₂ fun _ _ => (admissibleWindowData₂ n).depth_of_le le_rfl

theorem depth_le (m : p ∈ 𝒯.good i) (le : j ≤ n) : S.depth j i p ≤ S.top i p := by simpa using S.depth_mono m le

def E (j : ℕ) (i : ι) (p : P) : ℝ := min (S.age j i p) (S.depth j i p)

theorem slim_E_of_rank (j) : 𝒯.Slim (S.E j) := (S.slim_age_of_rank j).min (S.slim_lattice_depth j)

theorem exists_deep (m : p ∈ 𝒯.good i) (le : j ≤ n) (z : 0 < S.E j i p) : ∃ t, (admissibleWindowData₂ n).Deep (S.c i p) (S.x i p) (S.top i p) (S.ε j i) j t ∧
    ∀ l : Fin n, l < j → t l ∈ (S.c i p).group 1 (S.x i p - S.age j i p) ∧ IsNear (S.ε (l + 1) i) l (t l) ∧ ∀ k < l, |real (t l) k| ≤ 3 / 2 := by
  obtain ⟨a, b⟩ := lt_min_iff.1 z
  choose! t h using S.exists_isNear_mem_group m a le_rfl
  have k := S.legs i p m (b.trans_le (S.depth_le m le))
  exact ⟨t, ⟨k.1, k.2, fun l lt => ⟨isNear_mono (h l lt).2.1 (S.ε_mono lt le i), _, sub_lt_self _ a, (h l lt).1⟩, le, (S.nested.pos ..).le,
    (S.ε_le le i).trans (S.η_le i).1, b⟩, h⟩

theorem ageCondition_of_deep {t} (d : (admissibleWindowData₂ n).Deep (S.c i p) (S.x i p) (S.top i p) (S.ε j i) j t) (h : ∀ l : Fin n, l < j → real (t l) ∈ points (S.c i p) s) {l : Fin n}
    (lt : l < j) : S.AgeCondition l i p s := fun _ a u b big => by
  have k := S.peak big
  refine (AddSubgroup.closure_le _).2 (Set.image_subset_iff.2 h) ((admissibleWindowData₂ n).mem_span d a ⟨u, b, rfl, k.int⟩ ?_ fun e le => ?_)
  · nlinarith [k.le, d.nonneg, S.mul_ε_le d.rank i, S.η_le i]
  have := k.high e (lt.le.trans le)
  simp only [show e ≠ l by omega, ↓reduceIte, sub_zero] at this
  linarith [S.ε_le l.2 i, S.η_le i]

theorem old (m : p ∈ 𝒯.good i) (le : j ≤ n) (z : 0 < S.E j i p) {l : Fin n} (lt : l < j) (k : S.x i p - S.E j i p ≤ s) : S.AgeCondition l i p s :=
  let ⟨_, d, h⟩ := S.exists_deep m le z
  (S.ageCondition_of_deep d (fun l k => ⟨_, (h l k).1, rfl, (h l k).2.1.int⟩) lt).mono ((sub_le_sub_left (min_le_left ..) _).trans k)

theorem mem_iff_opens {t} (d : (admissibleWindowData₂ n).Deep (S.c i p) (S.x i p) (S.top i p) (S.ε j i) j t) {l : Fin n} (lt : l < j) :
    real (t l) ∈ points (S.c i p) (S.x i p - s) ↔ s ≤ opens (S.c i p) (S.x i p) (t l) :=
  let ⟨a, _, _, b⟩ := d.patch l lt
  (FormsAsCovers.Tube.mem_points_iff (isNear_bounds a (by linarith [S.ε_le d.rank i, S.η_le i])).1 ⟨_, b, rfl, a.int⟩).trans le_sub_comm

theorem layer (le : j ≤ n) : 𝒯.Layer S.c S.Q (S.ε j) S.x S.top j (S.E j) where
  isCut := S.isCut
  wide i := (S.wide i).1
  small i := by grw [S.ε_le le i]; exact (S.small i).trans (min_le_left ..)
  slim := S.slim_E_of_rank j
  held i p m z := ⟨min_le_right .., (S.exists_deep m le z).imp fun _ ⟨d, h⟩ => ⟨d, fun l k =>
    ⟨min_le_of_left_le ((S.mem_iff_opens d k).1 ⟨_, (h l k).1, rfl, (h l k).2.1.int⟩), (h l k).2.2⟩⟩⟩

theorem exists_mass (l) : ∃ δ : ι → ℝ, Negligible R δ ∧ ∀ i, ∀ p ∈ 𝒯.good i, ∀ t < S.x i p, S.AgeCondition l i p t → |(S.c i p).mass 1 t (S.φ l i) - S.θ l i p| ≤ δ i :=
  have k := S.isBoundedTestFamily_of_confined (S.waves.confined l)
  let ⟨_, b, h⟩ := exists_weight_bound₂ S.isCut k.level k.seminorm
  ⟨_, S.negligible.add (b.mul_negligible S.negligible.sqrt), fun i p m t lt e => h i p m _ (S.zero_le l i) _ le_rfl t lt e⟩

theorem null_before (le : j ≤ n) {l : Fin n} (lt : l < j) : 𝒯.Label (S.E j) (fun i p => S.θ l i p) ∧
    𝒯.Null fun i => cut (S.E j i) * (dv (fun p => (S.c i p).before 1 (S.x i p) (S.φ l i)) - lab (fun p => S.θ l i p) * dv (S.x i)) :=
  let ⟨_, d, h⟩ := S.exists_mass l
  S.isCut.null_before (S.isBoundedTestFamily_of_confined (S.waves.confined l)) (.const 1) (d.max S.negligible) (S.slim_E_of_rank j) fun i p m z =>
    have e := S.old m le z lt le_rfl
    ⟨_, sub_lt_self _ z, by simp, le_max_of_le_left ((abs_sub_comm ..).trans_le (h i p m _ (sub_lt_self _ z) e)),
      fun _ a _ b k => nsmul_mem (e _ a _ b (max_lt_iff.1 k).2) _⟩

def w (j : ℕ) (i : ι) (p : P) : ℂ := ∏ l : Fin n with l.1 < j, (S.θ l i p : ℂ)

theorem w_succ (h : j < n) : S.w (j + 1) i = fun p => S.w j i p * S.θ ⟨j, h⟩ i p := funext fun p => by
  rw [w, show ({l : Fin n | l.1 < j + 1} : Finset _) = insert ⟨j, h⟩ ({l : Fin n | l.1 < j} : Finset _) by grind, prod_insert (by simp), mul_comm, w]

theorem w_ne_zero : S.w j i p ≠ 0 ↔ ∀ l : Fin n, l < j → S.θ l i p ≠ 0 := by simp [w, prod_ne_zero_iff]

theorem label (le : j ≤ n) : 𝒯.Label (S.E j) (S.w j) := .prod (S.slim_E_of_rank j) fun _ m => (S.null_before le (mem_filter.1 m).2).1

theorem wall (le : j ≤ n) : 𝒯.Null fun i => cut (S.E j i) * lab (S.w j i) * cut (fun p => min (S.E j i p) (max (2 * (S.depth j i p / 2) - S.E j i p) 0)) *
    theta (dv (S.x i)) (dv (S.x i) - dv (S.E j i)) j := by
  refine (S.layer le).null_wall ((S.slim_lattice_depth j).div_const (.const _) fun _ => zero_le_two) (S.label le).lives fun i p m k z lt => ⟨le_of_eq (by unfold depth; ring), ?_⟩
  obtain ⟨t, d, h⟩ := S.exists_deep m le z
  refine ⟨t, d.patch, ?_⟩
  by_contra! no
  obtain ⟨e, a, b, old⟩ := ((gt_mem_nhds lt).and (eventually_all.2 fun l => eventually_all.2 fun k => gt_mem_nhds (no l k))).exists_gt
  have mem (l) (k) := (S.mem_iff_opens d k).2 (old l k).le
  have := S.le_age m (sub_lt_self _ (z.trans a)) (by linarith [S.depth_le m le]) (fun l lt => ⟨S.w_ne_zero.1 k.1 l lt, S.ageCondition_of_deep d mem lt⟩) le
  exact a.not_ge (le_min (by linarith) (by linarith))

end Scene
end GaussianTensorProducts.Cycle
