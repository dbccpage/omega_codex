import Gln.GaussianModel.TensorProducts.Crossing.Chart
import Gln.GaussianModel.TensorProducts.LocalCalculus.Rules

namespace GaussianTensorProducts.Cross.Chart
open Grand Grand.𝔸 Grand.Limit Real
open Grand.Chain (join)
open scoped Matrix

variable {I P ι : Type} {r : I → ℕ} [Fintype I] [Setting I r P] {R V α β : ι → ℝ} {𝒯 : Theory R P} {n : ℕ} {c : ι → P → Chain n} {U : ι → P → ℝ} (C : Chart 𝒯 c V α U)

theorem flat (bV : Bounded R V) {v : ι → Fin n → ℤ} (ne : ∀ i, v i ≠ 0) (le : ∀ i, ‖(FormsAsCovers.Tube.ι (v i)).ofLp‖ ≤ V i) :
    ∃ y, 𝒯.Good y ∧ 𝒯.Null (fun i => cut (U i) * dv (y i)) ∧ ∀ i, ∀ p ∈ 𝒯.good i, 0 < U i p → y i p = enter (c i p) (act (C.g i p).1 (FormsAsCovers.Tube.ι (v i))) := by
  have bK := C.bounded
  have k := widen C.isCut C.full (Q' := fun i => C.K i * V i + 1) (by bounded)
  let φ (i) (u : Fin n → 𝔸) := max 0 (min (min 1 (C.K i * V i + 1 - ‖real u‖)) (2 - 8 * C.K i * ‖real u - act (C.M i) (FormsAsCovers.Tube.ι (v i))‖))
  have rough : 𝒯.Rough c (fun i => C.K i * V i + 1) φ := by
    refine ⟨fun _ => 1, fun i => 8 * C.K i + 1, ⟨.const _, fun _ => ⟨one_ne_zero, by simp⟩⟩, by bounded, fun i => ?_⟩
    have pos := C.pos i
    refine ⟨fun _ => by simp only [φ]; grind, fun h => by simp only [φ] at h; grind, fun {ε u w} h => ?_⟩
    have a := (abs_norm_sub_norm_le ..).trans h.le
    have b := mul_le_mul_of_nonneg_left ((abs_dist_sub_le (real u) (real w) (act (C.M i) (FormsAsCovers.Tube.ι (v i)))).trans ((dist_eq_norm ..).trans_le h.le)) (abs_nonneg (8 * C.K i))
    rw [← abs_mul, abs_of_pos (a := 8 * _) (by positivity), mul_sub, dist_eq_norm, dist_eq_norm] at b
    refine le_trans (b := 8 * C.K i * ε + ε) ?_ (by nlinarith [add_one_le_exp (8 * C.K i + 1), (abs_nonneg _).trans a])
    simp only [φ]; generalize 8 * C.K i * ε = x, 8 * C.K i * ‖real u - _‖ = y, 8 * C.K i * ‖real w - _‖ = z, C.K i * V i = t at *
    clear * - a b; grind (splits := 20)
  have key (i p) (m : p ∈ 𝒯.good i) (l : 0 < U i p) : ∃ u ∈ (c i p).group 1 (C.x i p - U i p), real u = act (C.g i p).1 (FormsAsCovers.Tube.ι (v i)) ∧
      finite u ∈ lattice _ 1 ∧ real u ≠ 0 ∧ 1 = φ i u ∧ ∀ t < C.x i p, ∀ w ∈ (c i p).group 1 t, finite w ∈ lattice _ 1 → real w ≠ 0 → φ i w ≠ 0 → real w = real u := by
    have f := C.isNearCentreBasis₂ i p m l
    obtain ⟨u, o, e, int⟩ := (C.during i p m l).mem (v i)
    refine ⟨u, o, e, int, fun z => by simpa [← e, z, ne] using f.lower (FormsAsCovers.Tube.ι (v i)), ?_, fun t lt w o int _ z => ?_⟩
    · simp only [φ, e]
      rw [min_eq_left (a := 1) (by nlinarith [f.upper (FormsAsCovers.Tube.ι (v i)), le i, C.pos i]), min_eq_left (by linarith [f.near (le i)])]; simp
    obtain ⟨a, h, -⟩ := (C.during i p m l).exists_eq lt o int
    rw [e, ← h, f.eq (w' := a) (C.pos i).le (le i) (by rw [h]; linarith [(lt_min_iff.1 (not_le.1 (mt max_eq_left z))).2])]
  have null := (k.null_age (θ := fun _ _ => 1) rough (.const 1) C.slim fun i p m l => ⟨_, sub_lt_self _ l, by simp, (key i p m l).imp fun _ => .imp_right And.right⟩).2
  refine ⟨_, k.good.sub (k.good_ages rough), null.neg.congr fun i => by simp [divisor_sub₂, ← mul_neg], fun i p m l => ?_⟩
  obtain ⟨⟨u, o, e, int, z, one, only⟩, ⟨_, _, N, -, h⟩, ⟨q, hq⟩, _, -, -, clean⟩ := And.intro (key i p m l) (And.intro rough (And.intro (k.sharp.pos i p m) k.clean))
  dsimp only
  rw [(h i).ages_eq hq ⟨(N.mem i).1, (N.mem i).2 p m⟩ (clean i p m _ (sub_lt_self _ l)).1 o int only, ← one, ← e, ageOf,
    ite_eq_left ⟨z, FormsAsCovers.Tube.points_mono _ (sub_le_self _ l.le) ⟨u, o, rfl, int⟩⟩]; ring

theorem label (one : ∀ i, 1 ≤ V i) {F} (h : Weights R (𝒯.levels c) β F) (y : ι → GL (Fin n) 𝔸) : 𝒯.Label U fun i p => F i (C.frame i p * y i) := by
  have bK := C.bounded
  obtain ⟨Q, bQ, h⟩ := h.out
  choose N mem le h using h
  refine (widen C.isCut C.full (Q' := fun i => C.K i + 1) (by bounded)).label (k := n) (K := fun i => Q i + Q i * (n * C.K i)) ⟨bQ.of_nonneg (by simp) le, mem⟩ (by bounded) C.slim
    fun i p m l => ?_
  have hQ : 1 ≤ Q i := (le i).trans' (mod_cast Nat.pos_of_ne_zero (mem i).1)
  have hK := C.pos i
  have pos : 0 ≤ Q i * (n * C.K i) := by positivity
  have f := C.isNearCentreBasis₂ i p m l
  have col (j) := (C.during i p m l).mem (Pi.single j 1)
  have norm (j : Fin n) : ‖(FormsAsCovers.Tube.ι (Pi.single j 1)).ofLp‖ = 1 := by simp [Pi.norm_single]
  choose v o e int using col
  refine ⟨((h i).bound _).trans (by simpa), C.x i p - U i p, by nlinarith, v, fun j => ⟨o j, int j, fun z => ?_, ?_⟩, fun q m' l' t lt ε z small close => ?_⟩
  · have := f.lower (FormsAsCovers.Tube.ι (Pi.single j 1)); rw [norm, ← e, z] at this; norm_num at this
  · simpa [e, Pi.norm_single] using f.upper (Pi.single j 1)
  have big : Q i * (n * (ε * C.K i)) ≤ exp (Q i + Q i * (n * C.K i)) * ε / 2 := by nlinarith [two_mul_le_exp (x := Q i + Q i * (n * C.K i))]
  replace small : Q i * (n * (ε * C.K i)) ≤ 1 / 2 := big.trans (by grw [small, ← exp_add, add_neg_cancel, exp_zero])
  have key {q u t j} (m : q ∈ 𝒯.good i) (l : 0 < U i q) (lt : t < C.x i q) (o : u ∈ (c i q).group 1 t) (int : finite u ∈ lattice _ 1) (near : ‖real u - real (v j)‖ ≤ ε) :
      real u = act (C.g i q).1 (Pi.single j 1) ∧ ∀ a, finite u a - (C.k i q).1 a j ∈ multiples (N i) := by
    obtain ⟨w, a, b⟩ := (C.during i q m l).exists_eq lt o int
    have : 1 * (1 * (ε * C.K i)) ≤ 1 / 2 := small.trans' (by gcongr; exact mod_cast j.pos)
    obtain rfl : w = Pi.single j 1 := funext fun s => sub_eq_zero.1 <| Int.abs_lt_one_iff.1 <| by
      have x := (C.isNearCentreBasis₂ i q m l).abs_le hK.le ((norm j).trans_le (one i)) (FormsAsCovers.Tube.ι w) s
      grw [a, norm_sub_le_norm_sub_add_norm_sub _ (real (v j)), near, e] at x
      rify; exact x.trans_lt (by linarith [f.near ((norm j).trans_le (one i))])
    refine ⟨by simp [← a], mem_lattice.1 ?_⟩
    have := b _ ⟨(mem i).1, (mem i).2 q m⟩
    rwa [show FormsAsCovers.Tube.diag (Pi.single j 1) = Pi.single j 1 from funext (by simp [Pi.single_apply]), Matrix.mulVec_single_one] at this
  choose u o' close using close
  have a (j) := key m l (sub_lt_self _ l) (o j) (int j) (j := j) (by simp [z.le])
  have b (j) := key m' l' lt (o' j) (by simpa using add_mem (FormsAsCovers.Tube.integral_of_sub (x := u j - v j) (v := 0) (N := N i) (by simpa using (close j).mem)) (int j)) (close j).le
  refine ((h i).near_join f.lower z.le hK.le (fun s j => (abs_sub_le_act s j).trans (by simpa [(a j).1, (b j).1] using (close j).le))
    (by rw [← one_div, le_div_iff₀' (by positivity)]; linarith) (fun s j => ?_) _).trans (big.trans (half_le_self (by positivity)))
  obtain ⟨x, m, e⟩ := mem_multiples.1 (add_mem (sub_mem ((a j).2 s) ((b j).2 s)) (mem_lattice.1 (close j).mem s))
  rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, Pi.sub_apply] at e
  exact ⟨⟨x, m⟩, Subtype.ext (by push_cast; linear_combination -e)⟩

end GaussianTensorProducts.Cross.Chart
