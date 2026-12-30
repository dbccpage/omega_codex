import Gln.GaussianModel.Foundations.Laurent.OperatorsAndLabels.RankComparison

noncomputable section
namespace GaussianFoundations.Laurent
open Set Function Filter Topology

theorem exists_of_improvements {X : Type*} [PseudoMetricSpace X] [CompleteSpace X] {S : Set X} {f : X → ℝ} (c : ℝ) (cl : IsClosed S)
    (co : Continuous f) (ne : S.Nonempty) (h : ∀ x ∈ S, ∀ ε > 0, f x < ε → ∃ y ∈ S, f y < ε / 2 ∧ dist x y ≤ c * ε) : ∃ x ∈ S, f x ≤ 0 := by
  obtain ⟨x, m⟩ := ne
  choose! y s l d using h
  obtain ⟨ε, p, e⟩ : ∃ ε > 0, f x < ε := ⟨|f x| + 1, by positivity, by grind⟩
  let u (n : ℕ) : X := n.rec x fun n x => y x (ε / 2 ^ n)
  have k (n) : u n ∈ S ∧ f (u n) < ε / 2 ^ n := by
    induction n with
    | zero => exact ⟨m, by simpa [u]⟩
    | succ n k => exact ⟨s _ k.1 _ (by positivity) k.2, (l _ k.1 _ (by positivity) k.2).trans_eq (by ring)⟩
  obtain ⟨w, t⟩ := cauchySeq_tendsto_of_complete <| cauchySeq_of_le_geometric_two (f := u) (C := 2 * c * ε) fun n =>
    (d _ (k n).1 _ (by positivity) (k n).2).trans_eq (by ring)
  exact ⟨w, cl.mem_of_tendsto t (.of_forall fun n => (k n).1), le_of_tendsto_of_tendsto' ((co.tendsto w).comp t)
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)) fun n => (k n).2.le⟩

variable {A R : Type} [Ring A] [OpField R]

theorem exists_extension {K : Type*} [Ring K] [PseudoMetricSpace K] [IsTopologicalRing K] {i : A →+* K} (d : DenseRange i) (f : A →+* R)
    (h : ∀ x y, ‖f (x - y)‖ ≤ dist (i x) (i y)) : ∃ φ : K →+* R, Continuous φ ∧ ∀ x, φ (i x) = f x := by
  let _ := PseudoMetricSpace.induced i inferInstance
  have u : IsUniformInducing i := (Isometry.of_dist_eq (f := i) fun _ _ => rfl).isUniformInducing
  have c : UniformContinuous f := (LipschitzWith.mk_one fun x y => by rw [dist_eq_norm, ← map_sub]; exact h x y).uniformContinuous
  exact ⟨IsDenseInducing.extendRingHom u d c, (uniformContinuous_uniformly_extend u d c).continuous, uniformly_extend_of_ind u d c⟩

theorem exists_swap_of_countable {ι : Type*} [Countable ι] (g : Sym) {T : Set Site} (x : ι → R) (c : T.Countable) (f : ∀ s ∈ T, g s = s) :
    ∃ θ : R, IsUnit θ ∧ Lies Tᶜ θ ∧ ∀ i, θ * x i = g • x i * θ := by
  obtain ⟨e, i⟩ := Countable.exists_injective_nat ι
  obtain ⟨θ, u, l, h⟩ := OpField.swaps g T (extend e x 0) c f
  exact ⟨θ, u, l, fun j => by simpa only [i.extend_apply] using h (e j)⟩

variable [MulSemiringAction Sym A]

variable (A) in
structure PreField where
  rank : A → ℝ
  one : rank 1 = 1
  add_le (x y) : rank (x + y) ≤ rank x + rank y
  mul_le_left (x y) : rank (x * y) ≤ rank x
  mul_le_right (x y) : rank (x * y) ≤ rank y
  add {e f : A} : e * e = e → f * f = f → e * f = 0 → f * e = 0 → rank (e + f) = rank e + rank f
  regular (x) : ∀ ε > 0, ∃ y, y * x * y = y ∧ rank (x - x * y * x) < ε
  lies (x : A) : Lies univ x
  commute {x y : A} : x ⫫ y → Commute x y
  tensor {e f : A} : e * e = e → f * f = f → e ⫫ f → rank (e * f) = rank e * rank f
  exists_fraction : ∃ x, 0 < rank x ∧ rank x < 1
  swaps (g : Sym) (T : Set Site) (x : ℕ → A) : T.Countable → (∀ s ∈ T, g s = s) → ∃ θ : A, IsUnit θ ∧ Lies Tᶜ θ ∧ ∀ n, θ * x n = g • x n * θ

namespace PreField
variable (P : PreField A)

@[simp] theorem zero : P.rank 0 = 0 := by simpa using P.add (e := 0) (f := 0)

@[simp] theorem neg (x) : P.rank (-x) = P.rank x :=
  le_antisymm (by simpa using P.mul_le_left x (-1)) (by simpa using P.mul_le_left (-x) (-1))

theorem nonneg (x) : 0 ≤ P.rank x := by simpa using P.mul_le_left x 0
theorem le_one (x) : P.rank x ≤ 1 := by simpa [P.one] using P.mul_le_left 1 x

theorem le_of_eq {x a b c d e} (h : x = a * b + c * d * e) : P.rank x ≤ P.rank a + P.rank d :=
  h ▸ (P.add_le ..).trans (add_le_add (P.mul_le_left ..) ((P.mul_le_left ..).trans (P.mul_le_right ..)))

@[simp] theorem smul (g : Sym) (x) : P.rank (g • x) = P.rank x := by
  have k (g : Sym) (x) : P.rank (g • x) ≤ P.rank x := by
    obtain ⟨_, ⟨u, rfl⟩, -, e⟩ := P.swaps g ∅ (fun _ => x) countable_empty (by simp)
    simpa [e 0] using (P.mul_le_left (u * x) (u⁻¹).1).trans (P.mul_le_right ..)
  exact (k g x).antisymm (by simpa using k g⁻¹ (g • x))

theorem frobenius (a b c) : P.rank (a * b) + P.rank (b * c) ≤ P.rank b + P.rank (a * b * c) := le_of_forall_pos_le_add fun ε p => by
  obtain ⟨y, o, l⟩ := P.regular (a * b) _ (half_pos p)
  obtain ⟨e, he⟩ : ∃ e, e = b * y * a := ⟨_, rfl⟩
  obtain ⟨z, o', l'⟩ := P.regular ((1 - e) * b * c) _ (half_pos p)
  obtain ⟨f, hf⟩ : ∃ f, f = (1 - e) * b * c * z := ⟨_, rfl⟩
  have i : e * e = e := by rw [he]; linear_combination (norm := noncomm_ring) b * o * a
  have j : f * f = f := by rw [hf]; linear_combination (norm := noncomm_ring) (1 - e) * b * c * o'
  have k : e * f = 0 := by rw [hf]; linear_combination (norm := noncomm_ring) -i * b * c * z
  have h1 := P.add (f := f * (1 - e)) i (by linear_combination (norm := noncomm_ring) (j - f * k) * (1 - e))
    (by simp [← mul_assoc, k]) (by simp [mul_assoc, sub_mul, i])
  have h2 := P.mul_le_left b (y * a + (c - y * a * b * c) * z * (1 - e))
  rw [show b * _ = e + f * (1 - e) by rw [hf, he]; noncomm_ring] at h2
  have h3 : P.rank (a * b) ≤ P.rank (a * e) + P.rank (a * b - a * b * y * (a * b)) := P.le_of_eq (b := b) (c := 1) (e := 1) (by rw [he]; noncomm_ring)
  have h4 : P.rank (b * c) ≤ P.rank ((1 - e) * b * c) + P.rank (a * b * c) := P.le_of_eq (b := 1) (c := b * y) (e := 1) (by rw [he]; noncomm_ring)
  rw [← hf] at l'
  generalize (1 - e) * b * c = w at h4 l'
  have h5 : P.rank w ≤ P.rank (f * (1 - e)) + P.rank (w - f * w) := P.le_of_eq (b := f * w) (c := 1) (e := 1)
    (by linear_combination (norm := noncomm_ring) (f * k - j) * w)
  linarith [P.mul_le_right a e]

theorem mul_of_apart {x x' : A} (h : x ⫫ x') : P.rank (x * x') = P.rank x * P.rank x' := eq_of_forall_dist_le fun ε p => by
  have : Nominal A := ⟨P.lies⟩
  have k {x : A} {z : A × A} (h : x ⫫ z) : ∃ y e, x * y = e ∧ (y, e) ⫫ z ∧ e * e = e ∧ P.rank (x - e * x) < ε / 2 := by
    obtain ⟨y, o, l⟩ := P.regular x _ (half_pos p)
    obtain ⟨g, f, a⟩ := h.exists_copy (y, x * y)
    refine ⟨g • y, g • (x * y), by simp [f], a, by rw [← smul_mul', mul_assoc, ← mul_assoc y, o], ?_⟩
    rwa [← P.smul g, smul_sub, smul_mul', f] at l
  obtain ⟨y, e, he, a, i, l⟩ := k (apart_prod.2 ⟨h, h⟩)
  obtain ⟨a, b⟩ := prod_apart.1 (apart_prod.1 a).1
  obtain ⟨y', e', he', a', i', l'⟩ := k (apart_prod.2 ⟨h.symm, b.symm⟩)
  obtain ⟨c, d⟩ := apart_prod.1 (prod_apart.1 a').2
  have t := P.tensor i i' d.symm
  have h1 := P.mul_le_left (x * x') (y * y')
  rw [(P.commute a.symm).mul_mul_mul_comm, he, he'] at h1
  have h2 : P.rank (x * x') ≤ P.rank (e * x * x') + P.rank (x - e * x) := P.le_of_eq (b := 1) (c := 1) (e := x') (by noncomm_ring)
  have h3 : P.rank (e * x * x') ≤ P.rank (e * e') + P.rank (x' - e' * x') := P.le_of_eq (b := x * x') (c := e * x) (e := 1)
    (by rw [(P.commute c).mul_mul_mul_comm]; noncomm_ring)
  have h4 (x e) : P.rank x ≤ P.rank e + P.rank (x - e * x) := P.le_of_eq (b := x) (c := 1) (e := 1) (by noncomm_ring)
  have h5 := he ▸ P.mul_le_left x y
  have h6 := he' ▸ P.mul_le_left x' y'
  rw [Real.dist_eq, abs_le]
  constructor
  · nlinarith [h4 x e, h4 x' e', P.le_one x, P.le_one e']
  · nlinarith [P.nonneg x, P.nonneg e']

structure Hull where
  carrier : Type
  [field : OpField carrier]
  of : A →+* carrier
  rank_of (x) : ‖of x‖ = P.rank x
  of_smul (g : Sym) (x) : of (g • x) = g • of x
  dense : DenseRange of

class Carrier (K : Type) extends Norm K, Ring K, MetricSpace K, DistribMulAction Sym K where
  dist_eq (x y : K) : dist x y = ‖-x + y‖

local instance Carrier.normed {K : Type} [h : Carrier K] : NormedAddCommGroup K := { h with }

theorem hull_of {K : Type} [Carrier K] [CompleteSpace K] [ContinuousMul K] [ContinuousConstSMul Sym K] (i : A →+* K) (d : DenseRange i)
    (n : ∀ x, ‖i x‖ = P.rank x) (sm : ∀ (g : Sym) x, g • i x = i (g • x)) : Nonempty P.Hull := by
  have : Nominal A := ⟨P.lies⟩
  have seq (x : K) : ∃ u : ℕ → A, Tendsto (fun n => i (u n)) atTop (𝓝 x) := by
    obtain ⟨v, m, t⟩ := mem_closure_iff_seq_limit.1 (d x)
    choose u e using m
    exact ⟨u, by simpa only [e]⟩
  choose u t using seq
  have fresh {γ : Type} [MulAction Sym γ] {x : K} {z : γ} (h : x ⫫ z) : ∃ u : ℕ → A, z ⫫ u ∧ Tendsto (fun n => i (u n)) atTop (𝓝 x) :=
    let ⟨g, f, a⟩ := h.exists_copy (u x); ⟨g • u x, a.symm, by simpa [f, sm] using (t x).const_smul g⟩
  have frob (a b c : K) : ‖a * b‖ + ‖b * c‖ ≤ ‖b‖ + ‖a * b * c‖ :=
    le_of_tendsto_of_tendsto' (((t a).mul (t b)).norm.add ((t b).mul (t c)).norm) ((t b).norm.add (((t a).mul (t b)).mul (t c)).norm)
      fun _ => by simp only [← map_mul, n, P.frobenius]
  have left (a b : K) : ‖a * b‖ ≤ ‖a‖ := le_of_tendsto_of_tendsto' ((t a).mul (t b)).norm (t a).norm fun _ => by simp only [← map_mul, n, P.mul_le_left]
  have right (a b : K) : ‖a * b‖ ≤ ‖b‖ := le_of_tendsto_of_tendsto' ((t a).mul (t b)).norm (t b).norm fun _ => by simp only [← map_mul, n, P.mul_le_right]
  have regular (x : K) : ∃ y, x * y * x = x := by
    obtain ⟨y, -, l⟩ := exists_of_improvements (f := fun y => ‖x - x * y * x‖) 2 isClosed_univ (by fun_prop) univ_nonempty fun y _ ε p l => by
      have k (w a b : K) : ‖a * w * b‖ ≤ ‖w‖ := (left ..).trans (right ..)
      obtain ⟨w, hw⟩ : ∃ w, w = x - x * y * x := ⟨_, rfl⟩
      obtain ⟨v, d⟩ := d.exists_dist_lt w (ε := ε / 8) (by positivity)
      obtain ⟨z, o, r⟩ := P.regular v (ε / 8) (by positivity)
      rw [← n, map_sub, map_mul, map_mul] at r
      rw [dist_eq_norm] at d
      have q := k (i v) (i z) (i z)
      rw [← map_mul, ← map_mul, o] at q
      generalize i v = v, i z = z at r d q
      refine ⟨y + (1 - y * x) * z * (1 - x * y), trivial, ?_, ?_⟩
      · rw [show x - x * (y + (1 - y * x) * z * (1 - x * y)) * x = (v - v * z * v) + (w - v) - 1 * (w - v) * (z * w) - (v * z) * (w - v) * 1 by
          rw [hw]; noncomm_ring]
        grw [norm_sub_le, norm_sub_le, norm_add_le, k, k]; linarith
      · rw [dist_self_add_right]
        grw [k, q]; rw [← hw] at l; linarith [norm_le_insert w v]
    exact ⟨y, (sub_eq_zero.1 (norm_le_zero_iff.1 l)).symm⟩
  have lies (x : K) : Lies univ x := (Nominal.lies (u x)).of fun g e =>
    tendsto_nhds_unique_of_eventuallyEq ((t x).const_smul g) (t x) (.of_forall fun n => (sm ..).trans (congrArg i (congrFun e n)))
  have tensor {x y : K} (h : x ⫫ y) : x * y = y * x ∧ ‖x * y‖ = ‖x‖ * ‖y‖ := by
    obtain ⟨u, a, s⟩ := fresh h
    obtain ⟨v, b, t⟩ := fresh a
    have c (n) : u n ⫫ v n := (b.symm.apply n).symm.apply n
    exact ⟨tendsto_nhds_unique (s.mul t) ((t.mul s).congr fun n => by rw [← map_mul, ← map_mul, P.commute (c n)]),
      tendsto_nhds_unique (s.mul t).norm ((s.norm.mul t.norm).congr fun i => by simp only [← map_mul, n, P.mul_of_apart (c i)])⟩
  have swaps (g : Sym) (T : Set Site) (x : ℕ → K) (c : T.Countable) (f : ∀ s ∈ T, g s = s) : ∃ θ, IsUnit θ ∧ Lies Tᶜ θ ∧ ∀ n, θ * x n = g • x n * θ := by
    obtain ⟨θ, j, l, e⟩ := P.swaps g T (Nat.unpaired fun n => u (x n)) c f
    refine ⟨i θ, j.map i, l.of fun g e => by rw [sm, e], fun n => tendsto_nhds_unique_of_eventuallyEq ((t _).const_mul _)
      (((t _).const_smul g).mul_const _) (.of_forall fun m => ?_)⟩
    simpa [sm] using congrArg i (e (n.pair m))
  have mul (g : Sym) (x y : K) : g • (x * y) = g • x * g • y := by
    refine tendsto_nhds_unique_of_eventuallyEq (((t x).mul (t y)).const_smul g) (((t x).const_smul g).mul ((t y).const_smul g)) (.of_forall fun _ => ?_)
    simp only [← map_mul, sm, smul_mul']
  have one (g : Sym) : g • (1 : K) = 1 := by simpa using sm g 1
  have o : ‖(1 : K)‖ = 1 := by rw [← map_one i, n, P.one]
  obtain ⟨x, h⟩ := P.exists_fraction
  rw [← n] at h
  exact ⟨@Hull.mk _ _ _ P K { ‹Carrier K› with
    smul_one := one, smul_mul := mul, norm_one := o, rank_mul_le_left := left, rank_mul_le_right := right, regular, lies, tensor, swaps
    rank_add {e f} i j k _ := (norm_add_le e f).antisymm (by simpa [mul_add, add_mul, i, j, k] using frob e (e + f) f)
    complete := ‹_›, exists_fraction := ⟨_, h⟩ } i n (fun _ _ => (sm ..).symm) d⟩

open UniformSpace in
theorem nonempty_hull : Nonempty P.Hull := by
  let _ : SeminormedAddCommGroup A := AddGroupSeminorm.toSeminormedAddCommGroup ⟨P.rank, P.zero, P.add_le, P.neg⟩
  have n (x : A) : ‖x‖ = P.rank x := rfl
  have : ContinuousMul A := ⟨LipschitzWith.continuous (K := 2) <| .of_dist_le_mul fun p q => by
    have := P.le_of_eq (show p.1 * p.2 - q.1 * q.2 = (p.1 - q.1) * p.2 + q.1 * (p.2 - q.2) * 1 by noncomm_ring)
    simp only [Prod.dist_eq]; simp only [dist_eq_norm, n]; push_cast; grind⟩
  have : IsTopologicalRing A := {}
  have : UniformContinuousConstSMul Sym A := ⟨fun g => (Isometry.of_dist_eq fun x y => by simp [dist_eq_norm, n, ← smul_sub]).uniformContinuous⟩
  exact @hull_of _ _ _ P (Completion A) { dist_eq := NormedAddCommGroup.dist_eq } (Completion.completeSpace A)
    (inferInstance : ContinuousMul (Completion A)) (inferInstance : ContinuousConstSMul Sym (Completion A)) Completion.coeRingHom
    Completion.denseRange_coe Completion.norm_coe fun g x => (Completion.coe_smul g x).symm

def Completion : Type := P.nonempty_hull.some.carrier

instance instOpFieldCompletion : OpField P.Completion := P.nonempty_hull.some.field

def of : A →+* P.Completion := P.nonempty_hull.some.of

@[simp] theorem rank_of (x) : ‖P.of x‖ = P.rank x := P.nonempty_hull.some.rank_of x
@[simp] theorem of_smul (g : Sym) (x) : P.of (g • x) = g • P.of x := P.nonempty_hull.some.of_smul g x
theorem denseRange_of : DenseRange P.of := P.nonempty_hull.some.dense
theorem of_eq_of {x y} : P.of x = P.of y ↔ P.rank (x - y) = 0 := by rw [← rank_of, map_sub, norm_sub_eq_zero_iff]

end PreField

theorem OpHom.exists_extension {K : Type} [OpField K] {i : A →+* K} (d : DenseRange i) (e : ∀ (g : Sym) x, i (g • x) = g • i x) (f : A →+* R)
    (s : ∀ (g : Sym) x, f (g • x) = g • f x) (h : ∀ x, ‖f x‖ = ‖i x‖) : ∃ φ : K →ₒ R, ∀ x, φ (i x) = f x := by
  obtain ⟨φ, c, k⟩ := Laurent.exists_extension d f fun x y => by rw [h, map_sub, dist_eq_norm]
  exact ⟨⟨φ, fun g x => d.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) (by simp [← e, k, s]),
    fun x => d.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) (by simp [k, h])⟩, k⟩

theorem OpHom.ext_dense {K : Type} [OpField K] {ι : Type*} {i : ι → K} (d : DenseRange i) {φ ψ : K →ₒ R} (h : ∀ x, φ (i x) = ψ (i x)) : φ = ψ :=
  OpHom.ext fun x => d.induction_on x (isClosed_eq φ.continuous ψ.continuous) h

end GaussianFoundations.Laurent
