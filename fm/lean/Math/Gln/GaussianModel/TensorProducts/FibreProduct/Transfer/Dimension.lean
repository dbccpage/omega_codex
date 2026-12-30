import Gln.GaussianModel.TensorProducts.FibreProduct.Transfer.PolytopeClasses
import Gln.GaussianModel.TensorProducts.FibreProduct.Defs
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Dimension.Projection

noncomputable section
namespace GaussianTensorProducts.Product.Transfer
open Grand Grand.Toric Grand.Place FormsAsCovers.Graph Filter Topology Finset
open Chow (of)

attribute [local instance] ratField

section
variable {E : Type} [AddCommGroup E] {m : ℕ} {Y : Numbers E m} {x y : Chow E} {D D' : Val E → ℝ} {S : Set (Val E)}

theorem num_nef [NeZero m] (Y : Numbers E m) (h : x ∈ nef E) : 0 ≤ Y.num x := by
  suffices ∀ y ∈ nef E, 0 ≤ Y.num y → 0 ≤ Y.num (x * y) by simpa using this 1 (one_mem _) (by simpa using (Y.graded (k := 0) 0 (NeZero.ne m).symm).ge)
  induction h using Subsemiring.closure_induction with
  | mem x h => obtain ⟨_, p, rfl⟩ := h; exact fun _ n _ => num_nonneg' Y p n
  | zero => simp
  | one => simp
  | add _ _ _ _ a b => intro y n z; rw [add_mul, map_add]; exact add_nonneg (a y n z) (b y n z)
  | mul _ _ _ h a b => intro y n z; rw [mul_assoc]; exact a _ (mul_mem h n) (b y n z)

theorem top_congr (h : LivesOn Y S) (a : IsToric D) (b : IsToric D') (e : ∀ G ∈ S, D G = D' G) (t : ℝ) (x) : top Y (t • of D + x) = top Y (t • of D' + x) := by
  have null {F} (t : IsToric F) (z : 0 ≤ F) (e : ∀ G ∈ S, F G = 0) (x) : Y.num (of F * x) = 0 := by
    induction x using Chow.induction with
    | add x y a b => simp [mul_add, a, b]
    | prod c k P p =>
      simp [tendsto_const_nhds_iff.1 (h (fun _ => t) (fun _ => z) antitone_const (fun G m => by simp [e G m]) (prod_mem (t := univ) fun i _ => of_mem_nef (p i)))]
  obtain ⟨w, eq⟩ := sub_dvd_pow_sub_pow (t • of D + x) (t • of D' + x) m
  have c := a.inf b
  have one := null (a.sub c) (sub_nonneg.2 inf_le_left) (fun G m => by simp [e G m]) w
  have two := null (b.sub c) (sub_nonneg.2 inf_le_right) (fun G m => by simp [e G m]) w
  simp only [Chow.of_sub a c, Chow.of_sub b c, sub_mul, map_sub, sub_eq_zero] at one two
  rw [← sub_eq_zero, top, top, ← map_sub, eq]; simp [sub_mul, one, two]

theorem tendsto_top [NeZero m] {a b : ℕ} (e : m = a + b) (hx : IsFree x) (hy : IsFree y) {C : ℝ} (le : ∀ t : ℕ, 1 ≤ t → top Y ((t : ℝ) • x + y) ≤ C * t ^ a) :
    Tendsto (fun t : ℕ => top Y ((t : ℝ) • x + y) / t ^ a) atTop (𝓝 (m.choose a * Y.num (x ^ a * y ^ b))) := by
  have eq (t : ℕ) : top Y ((t : ℝ) • x + y) = ∑ i ∈ range (m + 1), m.choose i * Y.num (x ^ i * y ^ (m - i)) * t ^ i := by
    simp only [top, add_pow, ← nsmul_eq_mul', smul_pow, smul_mul_assoc, map_sum, map_smul, map_nsmul]
    exact sum_congr rfl fun i _ => by simp only [nsmul_eq_mul, smul_eq_mul]; ring
  simp only [eq] at le ⊢
  rw [show b = m - a by omega]
  exact FormsAsCovers.Powers.tendsto_coeff (a := fun i => m.choose i * Y.num (x ^ i * y ^ (m - i)))
    (fun i _ => mul_nonneg (by simp) (num_nef Y (mul_mem (pow_mem hx.nef _) (pow_mem hy.nef _)))) (by simp [e]) (tendsto_const_nhds (x := C))
    ((eventually_ge_atTop 1).mono fun t l => (div_le_iff₀ (by positivity)).2 (le t l))

end

variable {J : Type} [Fintype J] [DecidableEq J] {r : J → ℕ} [∀ j, NeZero (r j)] {S : Set (Tuple r)} (𝓖 : Geometry S)

instance : NeZero (half r) := ⟨by simp [half]⟩

theorem ruzsa (j) {A B X} : IsFree A → IsFree B → IsFree X → 0 < top (𝓖.own j).numbers A →
    top 𝓖.Y (Chow.map (inj r j) B + X) ≤ top 𝓖.Y (Chow.map (inj r j) A + X) / top (𝓖.own j).numbers A * top (𝓖.own j).numbers (A + B) := by
  rintro ⟨_, a, a0, rfl⟩ ⟨_, b, b0, rfl⟩ ⟨_, x, x0, rfl⟩; exact 𝓖.ruzsa j _ _ _ a b x a0 b0 x0

theorem exists_legs {n} [NeZero n] (s : Single n) : ∃ B A, IsPolytope B ∧ IsFree A ∧ (∀ c : Chain n, B c.val = Real.log 2 * (c.z + c.mirror.z)) ∧
    ∃ c > (0 : ℝ), ∀ t : ℕ, c * t ^ 2 ≤ top s.numbers ((t : ℝ) • of B + A) := by
  obtain ⟨Z, Z', H, z, z', h, e, ne⟩ := s.fibre
  have hA : IsFree (∑ a, of (H a)) := .sum fun a => free_of (h a)
  refine ⟨Z + Z', _, z.add z', hA, fun c => by simp [e, mul_add], _,
    (num_nef _ (mul_mem (mul_mem (of_mem_nef z) (of_mem_nef z')) (prod_mem fun a _ => of_mem_nef (h a)))).lt_of_ne' ne, fun t => ?_⟩
  have x := ((free_of z).nat t).nef
  have y := ((free_of z').nat t).nef
  have zero {w : Chow (Exponent n)} (m : w ∈ nef _) : Place.Under 0 w := ⟨zero_mem _, by simpa⟩
  have := num_nef s.numbers ((((Under.left x y).add (zero hA.nef)).mul ((Under.right x y).add (zero hA.nef))).mul (.prod (s := univ) fun a =>
    (zero (add_mem x y)).add (x' := of (H a)) (y' := ∑ a, of (H a)) ⟨of_mem_nef (h a), by rw [← sum_erase_eq_sub (mem_univ a)]; exact sum_mem fun a _ => of_mem_nef (h a)⟩)).2
  rw [map_sub, sub_nonneg, ← sq, ← pow_add, card_fin, show 2 + 2 * (n - 1) = 2 * n by have := NeZero.pos n; omega] at this
  rw [Chow.of_add z.toric z'.toric, smul_add]
  exact le_trans (le_of_eq (by simp; ring)) this

theorem top_le_pow {E : Type} [AddCommGroup E] {m t : ℕ} (Y : Numbers E m) {x y} (hx : IsFree x) (hy : IsFree y) (l : 1 ≤ t) :
    top Y ((t : ℝ) • x + y) ≤ t ^ m * top Y (x + y) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le l
  rw [← top_smul]
  exact ((((hx.nat _).add hy).le_add (hy.nat k)).top_le Y).trans_eq (congrArg _ (by push_cast; module))

theorem exists_growth (j) {B X} (hB : IsFree B) (hX : IsFree X) : ∃ C, ∀ t : ℕ, 1 ≤ t → top 𝓖.Y ((t : ℝ) • Chow.map (inj r j) B + X) ≤ C * t ^ (2 * r j) := by
  obtain ⟨A, hA, big⟩ : ∃ A, IsFree A ∧ 0 < top (𝓖.own j).numbers A :=
    let ⟨_, _, b, a, _, _, c, l⟩ := exists_legs (𝓖.own j); ⟨_, ((free_of b).nat 1).add a, (l 1).trans_lt' (by simpa)⟩
  refine ⟨top 𝓖.Y (Chow.map (inj r j) A + X) / top (𝓖.own j).numbers A * top (𝓖.own j).numbers (B + A), fun t l => ?_⟩
  have := ((hA.map (inj r j)).add hX).top_nonneg 𝓖.Y
  rw [← map_smul]
  grw [ruzsa 𝓖 j hA (hB.nat t) hX big, add_comm A, top_le_pow _ hB hA l]; rw [mul_comm (_ ^ _), mul_assoc]; rfl

theorem exists_relative (matched : ∀ c ∈ S, Matched c) (j) : ∃ β, IsFree β ∧ ∀ (s : Finset J) ⦃B : ∀ i, Chow (Exponent (r i))⦄, (∀ i, IsFree (B i)) →
    ∃ A, IsFree A ∧ ∃ C ≥ (0 : ℝ), ∀ ⦃X⦄, IsFree X → ∀ t : ℕ, 1 ≤ t → top 𝓖.Y ((t : ℝ) • ∑ i ∈ s, Chow.map (inj r i) (B i) + X) ≤
      C * t ^ (2 * ∑ i ∈ s, (r i - 1)) * top 𝓖.Y ((t : ℝ) • Chow.map (inj r j) ((#s : ℝ) • β) + (A + X)) := by
  choose b A p hA e c c0 low using fun i => exists_legs (𝓖.own i)
  have hb (i) := free_of (p i)
  refine ⟨_, hb j, fun s B hB => ?_⟩
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, .zero, 1, by simp⟩
  | cons i s _ ih =>
    obtain ⟨R, hR, C, C0, ih⟩ := ih
    have v0 := (((hb i).add (hB i)).add (hA i)).top_nonneg (𝓖.own i).numbers
    have := c0 i
    refine ⟨_, ((hA i).map (inj r i)).add hR, C * (top (𝓖.own i).numbers (of (b i) + B i + A i) / c i), by positivity, fun X hX t l => ?_⟩
    have hW := ((((hb j).nat #s).map (inj r j)).nat t).add (hR.add hX)
    have hP := ((hb i).nat t).add (hA i)
    have step := ruzsa 𝓖 i hP ((hB i).nat t) hW ((low i t).trans_lt' (by positivity))
    have pos := ((hP.map (inj r i)).add hW).top_nonneg 𝓖.Y
    have := hP.top_nonneg (𝓖.own i).numbers
    rw [add_right_comm _ (A i), ← smul_add] at step
    grw [top_le_pow _ ((hb i).add (hB i)) (hA i) l, ← low i t] at step
    rw [map_add, map_smul _ _ (of (b i)), Chow.map_of _ (p i).toric, add_assoc, top_congr 𝓖.lives ((p i).toric.comp _) ((p j).toric.comp (inj r j))
      (by rintro _ ⟨x, m, rfl⟩; simp only [val_comp, e, Chain.z, (matched x m).anomaly i j, (matched x m).anomaly' i j]), ← Chow.map_of _ (p j).toric] at step
    rw [sum_cons, sum_cons, card_cons, add_comm (Chow.map _ (B i)), smul_add, add_assoc, ← map_smul]
    grw [ih ((((hB i).nat t).map _).add hX) t l, add_left_comm R, add_left_comm, step]
    rw [show (t : ℝ) • Chow.map (inj r j) (((#s + 1 : ℕ) : ℝ) • of (b j)) + (Chow.map (inj r i) (A i) + R + X) =
      (t : ℝ) • Chow.map (inj r j) (of (b j)) + (Chow.map (inj r i) (A i) + ((t : ℝ) • Chow.map (inj r j) ((#s : ℝ) • of (b j)) + (R + X))) by
        simp only [map_smul]; push_cast; module,
      show (t : ℝ) ^ (2 * frank (r i)) = t ^ (2 * (r i - 1) + 2) from congrArg _ (show 2 * r i = _ by have := NeZero.pos (r i); omega)]
    exact le_of_eq (by field_simp; ring)

variable (r) in
abbrev pairMap (j o : J) : Exponent (r j) × Exponent (r o) →+ Exps r := (inj r j).coprod (inj r o)

theorem exists_upper (matched : ∀ c ∈ S, Matched c) (j) {o} (one : r o = 1) {x X} (hx : IsFree x) (hX : IsFree X) :
    ∃ C, ∀ t : ℕ, 1 ≤ t → top 𝓖.Y ((t : ℝ) • Chow.map (pairMap r j o) x + X) ≤ C * t ^ (2 * r j) := by
  obtain ⟨B, B', hB, hB', le⟩ : ∃ B B', IsFree B ∧ IsFree B' ∧ NestedPolytopeClasses (Chow.map (pairMap r j o) x) (Chow.map (inj r o) B + Chow.map (inj r j) B') := by
    obtain ⟨P, p, -, rfl⟩ := hx
    obtain ⟨s, n, e⟩ := id p
    have b : IsPolytope fun G : Val _ => s.sup' n fun φ => G φ.2 := .fun_finsetSup' n fun _ _ => isPolytope_unit _
    have b' : IsPolytope fun G : Val _ => s.sup' n fun φ => G φ.1 := .fun_finsetSup' n fun _ _ => isPolytope_unit _
    refine ⟨_, _, free_of b, free_of b', _, _, p.comp _, (b.comp (inj r o)).add (b'.comp (inj r j)), fun G => ?_, (Chow.map_of _ p.toric).symm, ?_⟩
    · subst e
      exact sup'_le _ _ fun φ m => ((map_add G _ _).trans (add_comm ..)).trans_le
        (add_le_add (le_sup' (fun φ => G.comp (inj r o) φ.2) m) (le_sup' (fun φ => G.comp (inj r j) φ.1) m))
    rw [Chow.of_add (b.comp _).toric (b'.comp _).toric, Chow.map_of _ b.toric, Chow.map_of _ b'.toric]
  obtain ⟨β, hβ, rel⟩ := exists_relative 𝓖 matched j
  obtain ⟨A, hA, C, C0, rel⟩ := rel {o} (B := Pi.single o B) fun i => by obtain rfl | ne := eq_or_ne i o <;> simp [*, IsFree.zero]
  obtain ⟨C', growth⟩ := exists_growth 𝓖 j (hβ.add hB') (hA.add hX)
  refine ⟨C * C', fun t l => (((le.nat t).add hX.le).top_le _).trans ?_⟩
  rw [mul_assoc]
  grw [← growth t l]
  simpa [one, add_assoc, add_left_comm A] using rel (((hB'.map (inj r j)).nat t).add hX) t l

theorem exists_lower (matched : ∀ c ∈ S, Matched c) (j) : ∃ x X, IsFree x ∧ IsFree X ∧ ∃ C, ∀ t : ℕ, 1 ≤ t →
    1 ≤ C * (top 𝓖.Y ((t : ℝ) • Chow.map (inj r j) x + X) / t ^ (2 * r j)) := by
  obtain ⟨B, hB, big⟩ : ∃ B : ∀ i, Chow (Exponent (r i)), (∀ i, IsFree (B i)) ∧ 0 < top 𝓖.Y (∑ i, Chow.map (inj r i) (B i)) := by
    obtain ⟨s, n, e⟩ := 𝓖.polytope
    have b (i) : IsPolytope fun G : Val _ => s.sup' n fun φ => G (φ i) := .fun_finsetSup' n fun _ _ => isPolytope_unit _
    refine ⟨_, fun i => free_of (b i), 𝓖.big.trans_le (NestedPolytopeClasses.top_le ⟨_, _, 𝓖.polytope, .sum (s := univ) fun i _ => (b i).comp (inj r i), fun G => ?_, rfl, ?_⟩ _)⟩
    · rw [e, Finset.sum_apply]
      refine sup'_le _ _ fun φ m => ?_
      rw [← univ_sum_single φ, map_sum]
      exact sum_le_sum fun i _ => le_sup' (fun φ => G.comp (inj r i) (φ i)) m
    rw [Chow.of_sum fun i _ => ((b i).comp _).toric]; exact sum_congr rfl fun i _ => (Chow.map_of _ (b i).toric).symm
  obtain ⟨β, hβ, rel⟩ := exists_relative 𝓖 matched j
  obtain ⟨A, hA, C, -, rel⟩ := rel (univ.erase j) hB
  refine ⟨_, A, (hβ.nat #(univ.erase j)).add (hB j), hA, C / top 𝓖.Y (∑ i, Chow.map (inj r i) (B i)), fun t l => ?_⟩
  have := rel (((hB j).map (inj r j)).nat t) t l
  have dim : (t : ℝ) ^ (2 * half r) = t ^ (2 * ∑ i ∈ univ.erase j, (r i - 1)) * t ^ (2 * r j) := by
    rw [← pow_add, half, ← sum_erase_add _ _ (mem_univ j)]; have := NeZero.pos (r j); congr 1; omega
  rw [← smul_add, sum_erase_add _ _ (mem_univ j), top_smul, dim, add_comm A, ← add_assoc, ← smul_add, ← map_add, mul_comm C, mul_assoc, mul_assoc] at this
  rw [div_mul_div_comm, one_le_div (by positivity), mul_comm]
  exact le_of_mul_le_mul_left this (by positivity)

end GaussianTensorProducts.Product.Transfer
