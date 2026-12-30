import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.DoubleCounting.LineCodimension
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.Tensor
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.Twists
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.ThetaFunctions.Determinant
namespace SteinbergRankThree.Isogeny.Sheaf.Square
open GaussianFoundations Lin.Sub Filter Module Matrix
open scoped UpperHalfPlane
variable {K : Lin} [Ranked K] [Scalars K] [Complete K] {ν ι α β : Type} [Fintype ν] [Fintype ι] [Fintype α] [Fintype β]

section
variable {τ : ℍ}

theorem exists_far (τ : ℍ) (n : ℕ) (a : α → β → ℂ) : ∃ y : Fin n → ℂ, Apart τ y ∧ ∀ j u v, a u v - y j ∉ periods τ := by
  simpa using exists_apart τ (Fin n) (Set.countable_iUnion fun u => Set.countable_iUnion fun v =>
    (countable_periods τ).preimage (sub_right_injective (b := a u v)))

theorem apart_halves {a : α → ℂ} (h : Apart τ a) : Apart τ fun q : α × Fin 2 × Fin 2 => (a q.1 + period τ (q.2.1.1, q.2.2.1)) / 2 := by
  rintro ⟨i, p⟩ ⟨j, q⟩ n ⟨w, e⟩
  have e : period τ (w + w - ((p.1.1, p.2.1) : ℤ × ℤ) + ((q.1.1, q.2.1) : ℤ × ℤ)) = a i - a j := by rw [map_add, map_sub, map_add, e]; ring
  obtain rfl : i = j := by_contra fun n => h n ⟨_, e⟩
  have := period_injective τ (e.trans (by simp : _ = period τ 0))
  simp [Prod.ext_iff] at this n; omega

end

variable {τ : Bool → ℍ} {V : ι → Twist τ ν} {U : Subsheaf K ν ι} {f : Bool} {s t : ν → ℤ} {x : Point ν} {n : ℤ} {S S' : FunctionSpace K (Fin 2 → ℂ) ι}

theorem ray_slope (e : ℤ) (z w) : x + ray f t z + ray f (s + e • t) w = x + ray f s w + ray f t (z + e * w) := by
  simp only [add_assoc, ray, ← Pi.single_add]; congr 2; ext; simp; ring

variable (V f s t x n S) in
structure OnSurface : Prop where
  column (y) : ∀ φ ∈ S, (φ ![y, ·]) ∈ full K V f t (x + ray f s y) n 0
  line (e : ℤ) (z) : ∀ φ ∈ S, (fun w => φ ![w, z + e * w]) ∈ full K V f (s + e • t) (x + ray f t z) (n * (1 + e ^ 2)) (n * e * z)

theorem OnSurface.mono (h : OnSurface V f s t x n S) (l : S' ≤ S) : OnSurface V f s t x n S' :=
  ⟨fun y φ m => h.column y φ (l m), fun e z φ m => h.line e z φ (l m)⟩

theorem posDef_two {a b e : ℤ} (ha : |e| < a) (hb : |e| < b) : !![a, e; e, b].PosDef := by
  refine .of_dotProduct_mulVec_pos (by ext i j; fin_cases i <;> fin_cases j <;> rfl) fun v n => ?_
  have : 0 < v 0 ^ 2 + v 1 ^ 2 := by
    obtain h | h := Fin.exists_fin_two.1 (Function.ne_iff.1 n) <;> rw [Pi.zero_apply] at h <;> positivity
  simp [dotProduct, mulVec]
  obtain ⟨k, l⟩ | ⟨k, l⟩ := abs_cases e <;> rw [k] at ha hb <;>
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 0 + v 1), sq_nonneg (v 0 - v 1)]

variable (K V f s t) in
theorem exists_surface : ∃ C : ℝ, ∀ᶠ n : ℤ in atTop, ∀ x, ∃ S : FunctionSpace K (Fin 2 → ℂ) ι, IsSpace S ∧ OnSurface V f s t x n S ∧
    dim S = Fintype.card ι * n ^ 2 + n * (∑ i, ((V i).deg f s : ℝ) + ∑ i, ((V i).deg f t : ℝ)) + C := by
  let e (i) := s ⬝ᵥ (V i).M f *ᵥ t
  use ∑ i, ((V i).deg f s * (V i).deg f t - e i ^ 2 : ℝ)
  have big (u) := eventually_all.2 fun i => eventually_gt_atTop (|e i| - (V i).deg f u)
  filter_upwards [big s, big t] with n a b x
  let E (i) := ThetaFunctionSpace (τ f) !![(V i).deg f s + n, e i; e i, (V i).deg f t + n] ![(V i).par f s x, (V i).par f t x]
  refine ⟨tensor K E, isSpace_tensor, ⟨fun y φ m => mem_allSections.2 fun i l => ?_, fun u z φ m => mem_allSections.2 fun i l => ?_⟩, ?_⟩
  · convert ThetaFunctionSpace.line (dual_mem_of_tensor m i l) ![y, 0] ![0, 1] using 3
    · simp [dotProduct, mulVec]
    · simp [Twist.par_add_ray, e, Twist.pair_comm _ s t, lineTwist, add_comm]
    · congr; ext j; fin_cases j <;> simp
  · convert ThetaFunctionSpace.line (dual_mem_of_tensor m i l) ![0, z] ![1, u] using 3
    · rw [Twist.deg_add_right, Twist.deg_smul_right, mulVec_smul, dotProduct_smul]; simp [e, dotProduct, mulVec]; ring
    · rw [Twist.par_add_right, Twist.par_smul_right]; simp [Twist.par_add_ray, lineTwist, e, Twist.deg]; ring
    · congr; ext j; fin_cases j <;> simp
  · rw [dim_tensor, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]; simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    congr! 1 with i
    rw [← Int.cast_natCast, finrank_thetaSections_eq_det (posDef_two (by linarith [a i]) (by linarith [b i]))]; simp; ring

variable (V U) in
def Good (z : Point ν) : Prop := rk (U.at z) = rk U ∧ ∀ f s x y n c, x + ray f s y = z → sections V U f s x n c ≤ through y (U.at z)

theorem generic_add {p : Point ν → Prop} (h : ∀ᶠ x in generic (Point ν), p x) (v : α → Point ν) : ∀ᶠ x in generic (Point ν), ∀ a, p (x + v a) :=
  eventually_all.2 fun a => (tendsto_generic (differentiable_id.add_const _) (add_right_surjective (v a))).eventually h

variable (V U f s t) in
theorem generic_good (y z : α → β → ℂ) : ∀ᶠ x in generic (Point ν), ∀ a b, Good V U (x + ray f s (y a b) + ray f t (z a b)) := by
  simp only [add_assoc]; exact eventually_all.2 fun a => generic_add (p := Good V U) ((rk_at U).and (sections_le_through V U)) _

variable (V U f s t x S) in
def Grid (y : α → ℂ) (z : β → ℂ) : Prop := ∀ φ ∈ S, ∀ u v, (∃ j, y j = u) ∨ (∃ j, z j = v) →
  Good V U (x + ray f s u + ray f t v) → φ ![u, v] ∈ U.at (x + ray f s u + ray f t v)

theorem lower (h : Algebraic V U) {k : ℕ} (hs : ∀ i, 0 < (V i).deg f s + k) (ht : ∀ i, 0 < (V i).deg f t + k) (α : Type) [Fintype α] :
    ∃ C : ℝ, ∀ᶠ p : ℕ in atTop, ∀ (y : α ⊕ Fin (2 * p) → ℂ) (z : Fin (2 * p) → ℂ), Apart (τ f) z → ∀ᶠ x in generic (Point ν), ∃ S, IsSpace S ∧
      OnSurface V f s t x (2 * k + 2 * p) S ∧ Grid V U f s t x S y z ∧
      (4 * p ^ 2 + 8 * k * p) * rk U + 2 * p * (degree V U f s + degree V U f t) + C ≤ dim S := by
  obtain ⟨C, e⟩ := exists_surface K V f s t
  set A := ∑ i, ((V i).deg f s : ℝ); set B := ∑ i, ((V i).deg f t : ℝ); set N : ℝ := ↑(Fintype.card ι)
  use 4 * k ^ 2 * N + 2 * k * (A + B) + C - Fintype.card α * (2 * k * (N - rk U) + B - degree V U f t)
  have : Tendsto (fun p : ℕ => (2 * k + 2 * p : ℤ)) atTop atTop := tendsto_atTop_mono (by omega) tendsto_natCast_atTop_atTop
  filter_upwards [this.eventually e] with p e y z ap
  filter_upwards [generic_add h.le_dim fun j => ray f t (z j), generic_add h.le_dim fun j => ray f s (y j),
    generic_good V U f s t (fun a _ => y a) fun _ => z] with x row col good
  obtain ⟨S, hS, on, d⟩ := e x
  have le {s x n c} : sections V U f s x n c ≤ full K V f s x n c := ((le_sections_iff isSpace_sections).1 le_rfl).1
  obtain ⟨S₁, l₁, h₁, d₁, m₁⟩ := cut hS (fun j => IsLocal.pullFun (![·, z j])) (B := fun j => sections V U f s (x + ray f t (z j)) (2 * k + 2 * p) 0)
    (fun _ => isSpace_sections) ((2 * k + 2 * p) * (N - rk U) + A - degree V U f s) fun j => by
      refine ⟨_, isSpace_allSections, le, fun φ m => show (φ ![·, z j]) ∈ _ by simpa [full] using on.line 0 (z j) φ m, ?_⟩
      grw [← row, allSections.dim_of_pos fun i => by have := hs i; omega]; simp [Finset.sum_add_distrib, A, N]; linarith
  have rows {φ} (m : φ ∈ S₁) {u j} (g : Good V U (x + ray f s u + ray f t (z j))) := g.2 _ _ _ _ _ _ (add_right_comm ..) (m₁ j φ m)
  obtain ⟨S₂, l₂, h₂, d₂, m₂⟩ := cut h₁ (fun j => IsLocal.pullFun (![y j, ·])) (B := fun j => sections V U f t (x + ray f s (y j)) (2 * k + 2 * p) 0)
    (fun _ => isSpace_sections) (2 * k * (N - rk U) + B - degree V U f t) fun j => by
      refine ⟨_, isSpace_allSections.inf_through z fun b => U.at (x + ray f s (y j) + ray f t (z b)), le_inf le (le_iInf fun b => (good j b).2 _ _ _ _ _ _ rfl),
        fun φ m => ⟨on.column _ φ (l₁ m), (Submodule.mem_iInf _).2 fun b => rows m (good j b)⟩, ?_⟩
      refine (dim_tensor_through (fun i => Sec.exists_eval ap (by have := ht i; simp; omega) _) _).trans_le ?_
      change dim (full ..) - _ ≤ _
      grw [← col, allSections.dim_of_pos fun i => by have := ht i; omega]; simp [Finset.sum_add_distrib, B, N, (good j _).1]; linarith
  refine ⟨S₂, h₂, on.mono (l₂.trans l₁), ?_, ?_⟩
  · rintro φ m u v (⟨j, rfl⟩ | ⟨j, rfl⟩) g
    exacts [g.2 _ _ _ _ _ _ rfl (m₂ j φ m), rows (l₂ m) g]
  · simp at d d₁ d₂; linarith

theorem upper {k : ℕ} {Y : α → ℂ} {D D' : ℝ} (hk : ∀ i, (V i).deg f (s + (1 : ℤ) • t) < k)
    (up : ∀ᶠ x in generic (Point ν), SectionDimBoundCost V U f (s + (1 : ℤ) • t) (4 * k) Y D x)
    (down : ∀ᶠ x in generic (Point ν), SectionDimBoundCost V U f (s + (-1 : ℤ) • t) (4 * k) Y D' x) (p : ℕ) :
    ∃ y z : Fin (2 * p) → ℂ, Apart (τ f) z ∧ ∀ᶠ x in generic (Point ν), ∀ S, IsSpace S → OnSurface V f s t x (2 * k + 2 * p) S →
      Grid V U f s t x S (Sum.elim Y y) z → dim S ≤ p * (D + 4 * p * rk U) + (p + 2 * k) * D' := by
  obtain ⟨a, ha, -⟩ := exists_apart (τ f) (Fin p) Set.countable_empty
  obtain ⟨y, hy, fy⟩ := exists_far (τ f) (2 * p) fun _ : Unit => Y
  obtain ⟨z, hz, fz⟩ := exists_far (τ f) (2 * p) fun j u => Sum.elim Y y u + a j
  obtain ⟨b, hb, fb⟩ := exists_far (τ f) (p + 2 * k) fun j u => 2 * Y u + a j
  use y, z, hz
  filter_upwards [generic_add up fun j => ray f t (a j), generic_add down fun j => ray f t (b j),
    generic_good V U f s t (fun j => Sum.elim Y (Sum.elim y (z · - a j))) fun j u => a j + (1 : ℤ) * Sum.elim Y (Sum.elim y (z · - a j)) u,
    generic_good V U f s t (fun _ => Y) fun j u => b j + (-1 : ℤ) * Y u] with x up down good good' S hS on grid
  obtain ⟨S₁, l₁, h₁, d₁, m₁⟩ := cut_zero hS (fun j => IsLocal.pullFun fun w => ![w, a j + (1 : ℤ) * w]) (D + 4 * p * rk U) fun j => by
    let w := Sum.elim y (z · - a j)
    have far (u) (l) : Sum.elim Y y u - (z l - a j) ∉ periods (τ f) := by rw [sub_sub_eq_add_sub]; apply fz
    have ap : Apart (τ f) w := by
      rintro (u | u) (v | v) n
      exacts [hy (by simpa using n), far (.inr u) v, sub_mem_comm_iff.not.1 (far (.inr v) u), by simpa [w] using hz (by simpa using n)]
    obtain ⟨A, hA, d, m⟩ := up j _ w (fun u => U.at (x + ray f s (w u) + ray f t (a j + (1 : ℤ) * w u))) ((2 * k + 2 * p) * (1 + 1 ^ 2))
      ((2 * k + 2 * p : ℤ) * (1 : ℤ) * a j) (by simp; ring) ap fun u => Sum.rec (fy · () u) (far (.inl u))
    refine ⟨A, hA, fun φ h => m _ (on.line 1 _ φ h) (fun u => ?_) fun u => grid φ h _ _ ?_ (good j (.inr u)), ?_⟩
    · rw [ray_slope]; exact grid φ h _ _ (.inl ⟨.inl u, rfl⟩) (good j (.inl u))
    · cases u <;> simp [w]
    · rw [Finset.sum_congr rfl fun u _ => show rk (U.at (x + ray f s (w u) + ray f t (a j + (1 : ℤ) * w u))) = _ from (good j (.inr u)).1] at d
      simp at d; linarith
  obtain ⟨S₂, l₂, h₂, d₂, m₂⟩ := cut_zero h₁ (fun j => IsLocal.pullFun fun w => ![w, b j + (-1 : ℤ) * w]) D' fun j => by
    have ap : Apart (τ f) (b j - a ·) := fun u v n => by simpa using ha n.symm
    obtain ⟨A, hA, d, m⟩ := down j _ _ (fun _ => ⊥) ((2 * k + 2 * p) * (1 + (-1) ^ 2)) ((2 * k + 2 * p : ℤ) * (-1 : ℤ) * b j) (by simp; ring)
      (apart_halves ap) fun u q m => fb j q.1 u (by convert add_mem (add_mem m m) (period_mem (q.2.1.1, q.2.2.1)) using 1; ring)
    refine ⟨A, hA, fun φ h => m _ (on.line (-1) _ φ (l₁ h)) (fun u => ?_) fun q => Lin.Sub.mem_bot.2 ?_, by simpa [rk_bot] using d⟩
    · rw [ray_slope]; exact grid φ (l₁ h) _ _ (.inl ⟨.inl u, rfl⟩) (good' j u)
    · exact zero_periodic (on.column _ φ (l₁ h)) (congrFun (m₁ q.1 φ h) _) ⟨-((q.2.1.1, q.2.2.1) : ℤ × ℤ), by rw [map_neg]; push_cast; ring⟩
  have : S₂ = ⊥ := le_bot_iff.1 fun φ h => funext fun v => by
    have m := l₁ (l₂ h)
    have := allSections.eq_zero (on.line 1 (v 1 - v 0) φ m) (apart_halves (hb.add_const (v 0 - v 1)))
      (fun i => by have := hk i; simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; omega) fun q =>
        zero_periodic (on.column _ φ m) (congrFun (m₂ q.1 φ h) _) ⟨(q.2.1.1, q.2.2.1), by push_cast; ring⟩
    exact (congrArg φ (by simp [funext_iff])).trans (congrFun this (v 0))
  simp [this] at d₁ d₂; linarith
