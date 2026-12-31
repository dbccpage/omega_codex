import Gln.Reciprocity.FontaineMazur.FineMarks.ApproximateSubgroup.SubgroupNoise
import Gln.Reciprocity.FontaineMazur.Traces.Barycentre

noncomputable section

open Function Set Real CatZeroCone EuclideanCone FontaineMazurTheory.Traces
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Fine.Scale

variable {I : Type*} (S : Scale I) (M : I → Model)

structure Marked where
  primes : I → Finset ℕ
  depth : I → ℝ
  weight : ∀ i p, (M i).Place p → ℝ≥0
  total : ℝ
  nonempty : ∀ i, (primes i).Nonempty
  prime : ∀ i, ∀ p ∈ primes i, p.Prime
  pos : ∀ i, 0 < depth i
  near : ∃ C : ℝ, ∀ i, |(M i).integral (primes i) (fun p v => weight i p v) - total| * (S.size i + 1) ≤ C

namespace Marked

variable {S M} (m : S.Marked M) {Ω Ω' A B : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
  [∀ i, Finite (Ω' i)] [∀ i, Nonempty (Ω' i)] [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)]
  [∀ i, AddCommGroup (B i)] [∀ i, Finite (B i)]

structure Choice where
  p : I → ℕ
  v : ∀ i, (M i).Place (p i)
  mem : ∀ i, p i ∈ m.primes i

instance : Nonempty m.Choice := ⟨_, fun _ => Classical.arbitrary _, fun i => (m.nonempty i).choose_spec⟩

def integral (i : I) (f : ∀ p, (M i).Place p → ℝ) : ℝ := (M i).integral (m.primes i) fun p v => m.weight i p v * f p v

def centre (x : ∀ i p, (M i).Place p → (M i).Point (Ω i)) (i : I) : (M i).Point (Ω i) :=
  ((M i).exists_isBarycentre (m.prime i) (m.pos i) fun p v => m.weight i p v • x i p v).choose

def IsLower (Z : ∀ i, (M i).Point (A i)) (K : ∀ i p, (M i).Place p → Set (A i)) : Prop :=
  ∃ x, (S.Short fun i => dist (Z i) (m.centre x i)) ∧
    ∀ c : m.Choice, S.Represents (fun i => x i _ (c.v i)) fun i => K i _ (c.v i)

def IsUpper (Z : ∀ i, (M i).Point (A i)) (K : ∀ i p, (M i).Place p → Set (A i)) : Prop :=
  ∃ x, (S.Short fun i => dist (Z i) (m.centre x i ∔ (M i).neg _)) ∧
    ∀ c : m.Choice, S.Represents (fun i => x i _ (c.v i) ∔ (M i).neg _) fun i => K i _ (c.v i)

section Numbers

variable {f : ∀ i p, (M i).Place p → ℝ} {d : I → ℝ}

theorem exists_worst (f : ∀ i p, (M i).Place p → ℝ) :
    ∃ c : m.Choice, ∀ i, ∀ p ∈ m.primes i, ∀ v, f i p v ≤ f i _ (c.v i) := by
  choose v hv using fun i p => Finite.exists_max (f i p)
  choose p mem hp using fun i => (m.primes i).exists_max_image (fun p => f i p (v i p)) (m.nonempty i)
  exact ⟨⟨p, fun i => v i _, mem⟩, fun i q hq w => (hv i q w).trans (hp i q hq)⟩

theorem exists_integral_le (f : ∀ i p, (M i).Place p → ℝ) :
    ∃ (c : m.Choice) (C : ℝ), 0 ≤ C ∧ ∀ i, m.integral i (f i) ≤ C * max (f i _ (c.v i)) 0 := by
  obtain ⟨c, worst⟩ := m.exists_worst f
  obtain ⟨C, near⟩ := m.near
  refine ⟨c, |m.total + C|, abs_nonneg _, fun i => ?_⟩
  have := (le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_left (S.size_nonneg i))).trans (near i)
  refine ((M i).integral_mono fun p hp v => mul_le_mul_of_nonneg_left
    ((worst i p hp v).trans (le_max_left _ 0)) (NNReal.coe_nonneg _)).trans ?_
  rw [Model.integral_mul_const]
  gcongr
  grind

theorem small_integral (h : ∀ c : m.Choice, S.Small fun i => f i _ (c.v i)) : S.Small fun i => m.integral i (f i) :=
  let ⟨c, C, nonneg, le⟩ := m.exists_integral_le f
  ((S.max_zero' (h c)).const_mul C).mono le

theorem short_integral (nonneg : ∀ i p v, 0 ≤ f i p v) (h : ∀ c : m.Choice, S.Short fun i => f i _ (c.v i)) :
    S.Short fun i => m.integral i (f i) :=
  let ⟨c, C, _, le⟩ := m.exists_integral_le f
  ((h c).const_mul C).mono (fun i => (M i).integral_nonneg fun p _ v => mul_nonneg (NNReal.coe_nonneg _) (nonneg i p v))
    (by simpa only [max_eq_left, nonneg] using le)

theorem small_integral_sub (bounded : S.Bounded fun i => |d i|)
    (h : ∀ c : m.Choice, S.Small fun i => |f i _ (c.v i) - d i|) :
    S.Small fun i => |m.integral i (f i) - m.total * d i| := by
  obtain ⟨C, near⟩ := m.near
  obtain ⟨D, small⟩ := bounded
  obtain ⟨e, small, nonneg, le⟩ := small.exists_nonneg
  have a := m.small_integral (f := fun i p v => f i p v - d i) fun c => (h c).mono fun _ => le_abs_self _
  have b := m.small_integral (f := fun i p v => d i - f i p v) fun c => (h c).mono fun _ => by grind
  refine ((a.max b).add (((S.small_const |D|).add small).const_mul |C|)).mono fun i => ?_
  have t := S.size_nonneg i
  have e0 := nonneg i
  have : |((M i).integral (m.primes i) (fun p v => m.weight i p v) - m.total) * d i| ≤ |C| * (|D| + e i) := by
    grw [abs_mul, ← le_abs_self C, ← near i, mul_assoc]
    gcongr
    nlinarith [le i, le_abs_self D, abs_nonneg D]
  simp only [integral, mul_sub, sub_mul, Model.integral_sub, Model.integral_mul_const] at this ⊢
  grind

end Numbers

section Centre

variable (x x' : ∀ i p, (M i).Place p → (M i).Point (Ω i)) (y : ∀ i p, (M i).Place p → (M i).Point (Ω' i)) (i : I)

theorem isBarycentre : (M i).IsBarycentre (m.primes i) (m.depth i) (fun p v => m.weight i p v • x i p v) (m.centre x i) :=
  ((M i).exists_isBarycentre (m.prime i) (m.pos i) _).choose_spec

@[simp] theorem centre_zero : m.centre (Ω := Ω) (fun _ _ _ => 0) i = 0 :=
  (m.isBarycentre _ i).unique (by simpa using (M i).isBarycentre_zero (m.prime i) (m.pos i))

theorem sum_centre : (M i).sum (m.centre x i) (m.centre y i) = m.centre (fun i p v => (M i).sum (x i p v) (y i p v)) i :=
  ((m.isBarycentre x i).sum (m.isBarycentre y i)).unique
    ((m.isBarycentre (fun i p v => (M i).sum (x i p v) (y i p v)) i).congr fun _ _ _ => (M i).smul_sum ..)

theorem relabel_centre (e : ∀ i, Ω i ≃ Ω' i) :
    (M i).relabel (e i) (m.centre x i) = m.centre (fun i p v => (M i).relabel (e i) (x i p v)) i :=
  ((m.isBarycentre x i).relabel _).unique ((m.isBarycentre _ i).congr fun _ _ _ => ((M i).relabel_smul ..).symm)

theorem mass_centre : (M i).mass (m.centre x i) = m.integral i fun p v => (M i).mass (x i p v) := by
  simp [(m.isBarycentre x i).mass_eq, integral]

theorem test {u : (M i).Point (Ω i)} (h : (M i).HeightLE u 0) : (m.integral i fun p v => ⟪u, x i p v⟫) ≤ ⟪u, m.centre x i⟫ := by
  simpa [integral, EuclideanCone.inner_smul_right] using (m.isBarycentre x i).test h

variable {x x'}

theorem short_centre (h : ∀ c : m.Choice, S.Short fun i => dist (x i _ (c.v i)) (x' i _ (c.v i))) :
    S.Short fun i => dist (m.centre x i) (m.centre x' i) :=
  (m.short_integral (f := fun i p v => dist (x i p v) (x' i p v)) (fun _ _ _ => dist_nonneg) h).of_dist_le fun i => by
    simpa only [integral, EuclideanCone.dist_smul_smul] using (m.isBarycentre x i).dist_le (m.isBarycentre x' i)

theorem bounded_centre (h : ∀ c : m.Choice, S.Bounded fun i => ‖x i _ (c.v i)‖ ^ 2) :
    S.Bounded fun i => ‖m.centre x i‖ ^ 2 := by
  obtain ⟨c, C, _, le⟩ := m.exists_integral_le fun i p v => ‖x i p v‖
  refine ((h c).const_mul (C ^ 2)).mono fun i => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (EuclideanCone.norm_nonneg _) ((m.isBarycentre x i).norm_le_integral.trans
    (by simpa [integral, EuclideanCone.norm_smul, EuclideanCone.norm_nonneg] using le i)) 2

end Centre

variable {x : ∀ i p, (M i).Place p → (M i).Point (A i)} {y : ∀ i p, (M i).Place p → (M i).Point (B i)}
  {Z Z' : ∀ i, (M i).Point (A i)} {W : ∀ i, (M i).Point (B i)} {K K' : ∀ i p, (M i).Place p → Set (A i)}
  {L : ∀ i p, (M i).Place p → Set (B i)} {θ : ∀ i, A i → B i}

theorem arrow (h : ∀ c : m.Choice, S.Arrow θ (fun i => x i _ (c.v i)) fun i => y i _ (c.v i)) :
    S.Arrow θ (m.centre x) (m.centre y) := by
  constructor
  simp only [Points.shearDist_eq, sum_centre, fun x i => m.relabel_centre x i fun i => shearBy (θ i)]
  exact m.short_centre fun c => (h c).short

theorem isLower (hZ : ∀ i, (M i).IsBarycentre (m.primes i) (m.depth i) (fun p v => m.weight i p v • x i p v) (Z i))
    (h : ∀ c : m.Choice, S.Represents (fun i => x i _ (c.v i)) fun i => K i _ (c.v i)) : m.IsLower Z K :=
  ⟨x, short_of_eq fun i => (hZ i).unique (m.isBarycentre x i), h⟩

theorem isUpper (hZ : ∀ i, (M i).IsBarycentre (m.primes i) (m.depth i) (fun p v => m.weight i p v • x i p v) (Z i))
    (h : ∀ c : m.Choice, S.Represents (fun i => x i _ (c.v i) ∔ (M i).neg _) fun i => K i _ (c.v i)) :
    m.IsUpper (fun i => Z i ∔ (M i).neg _) K :=
  ⟨x, short_of_eq fun i => by rw [(hZ i).unique (m.isBarycentre x i)], h⟩

theorem isLower_ofSet [BoundedPrimes A] (h : ∀ c : m.Choice, S.IsApprox fun i => K i _ (c.v i)) :
    m.IsLower (m.centre fun i p v => (M i).ofSet (K i p v)) K := m.isLower (m.isBarycentre _) fun c => (h c).represents

variable (K) in
theorem exists_isLower [BoundedPrimes A] (h : ∀ c : m.Choice, S.IsApprox fun i => K i _ (c.v i)) : ∃ Z, m.IsLower Z K :=
  ⟨_, m.isLower_ofSet h⟩

variable (K) in
theorem exists_isUpper [BoundedPrimes A] (h : ∀ c : m.Choice, S.IsApprox fun i => K i _ (c.v i)) : ∃ Z, m.IsUpper Z K :=
  ⟨_, m.isUpper (m.isBarycentre fun i p v => (M i).info (gaugeOf (K i p v))) fun c => (h c).represents⟩

theorem isLower_zero : m.IsLower (A := A) (fun _ => 0) fun _ _ _ => {0} :=
  ⟨fun _ _ _ => 0, short_of_eq (by simp), fun _ => represents_zero⟩

theorem isUpper_neg : m.IsUpper (fun i => (M i).neg (A i)) fun _ _ _ => univ :=
  ⟨fun _ _ _ => 0, short_of_eq (by simp), fun _ => by simpa using represents_neg⟩

variable {m}

namespace IsLower

theorem approx (h : m.IsLower Z K) (c : m.Choice) : S.IsApprox fun i => K i _ (c.v i) := (h.choose_spec.2 c).approx

theorem near (h : m.IsLower Z K) (s : S.Short fun i => dist (Z i) (Z' i)) : m.IsLower Z' K :=
  h.imp fun _ h => ⟨s.dist_symm.dist_trans h.1, h.2⟩

theorem congr (h : m.IsLower Z K) (le : ∀ c : m.Choice, S.Maps (fun _ a => a) (fun i => K i _ (c.v i)) fun i => K' i _ (c.v i))
    (ge : ∀ c : m.Choice, S.Maps (fun _ a => a) (fun i => K' i _ (c.v i)) fun i => K i _ (c.v i)) : m.IsLower Z K' :=
  h.imp fun _ h => ⟨h.1, fun c => (h.2 c).congr (le c) (ge c)⟩

theorem short : m.IsLower Z K → m.IsLower Z' K → S.Short fun i => dist (Z i) (Z' i)
  | ⟨_, s, h⟩, ⟨_, s', h'⟩ => (s.dist_trans (m.short_centre fun c => (h c).short (h' c))).dist_trans s'.dist_symm

theorem sum : m.IsLower Z K → m.IsLower W L → m.IsLower (fun i => (M i).sum (Z i) (W i)) fun i p v => K i p v ×ˢ L i p v
  | ⟨x, s, h⟩, ⟨y, s', h'⟩ => ⟨fun i p v => (M i).sum (x i p v) (y i p v),
    (s.add s').of_dist_le fun i => by rw [← sum_centre]; exact (M i).dist_sum_le .., fun c => (h c).sum (h' c)⟩

theorem image (h : m.IsLower Z K) {e : ∀ i, A i ≃ B i} (he : S.IsAlmostHom fun i => e i) :
    m.IsLower (fun i => (M i).relabel (e i) (Z i)) fun i p v => e i '' K i p v :=
  let ⟨x, s, h⟩ := h
  ⟨fun i p v => (M i).relabel (e i) (x i p v), by simpa [← relabel_centre] using s, fun c => (h c).image he⟩

theorem arrow (h : m.IsLower Z K) (k : m.IsLower W L) (hθ : S.IsAlmostHom θ)
    (maps : ∀ c : m.Choice, S.Maps θ (fun i => K i _ (c.v i)) fun i => L i _ (c.v i)) : S.Arrow θ Z W :=
  let ⟨_, s, h⟩ := h
  let ⟨_, s', k⟩ := k
  ((m.arrow fun c => (h c).arrow (k c) hθ (maps c)).near_left s.dist_symm).near_right s'.dist_symm

theorem self (h : m.IsLower Z K) : S.Arrow (fun _ a => a) Z Z := h.arrow h isAlmostHom_id fun _ => maps_id

theorem zero (h : m.IsLower Z K) : S.Arrow (fun _ a => a) (fun _ => 0) Z :=
  m.isLower_zero.arrow h isAlmostHom_id fun c => (h.approx c).maps_zero

theorem isCrudeSubgroup (h : m.IsLower Z K) (a : S.Arrow θ Z W) (k : S.IsCrudeSubgroup₂ W) (f : ∀ i, B i →+ A i)
    (inv : ∀ i a, f i (θ i a) = a) : S.IsCrudeSubgroup₂ Z := ⟨h.zero, h.self, a.neg_of_leftInverse k f inv⟩

theorem bounded [S.Moderate A] (h : m.IsLower Z K) : S.Bounded fun i => ‖Z i‖ ^ 2 :=
  let ⟨_, s, h⟩ := h
  s.bounded_norm_sq (m.bounded_centre fun c => (h c).bounded)

theorem mass [S.Moderate A] (h : m.IsLower Z K) {d : I → ℝ}
    (size : ∀ c : m.Choice, S.Small fun i => |log (K i _ (c.v i)).ncard - d i|) :
    S.Small fun i => |(M i).mass (Z i) + m.total * d i| := by
  obtain ⟨x, s, h⟩ := h
  have c : m.Choice := Classical.arbitrary _
  refine (s.small_mass.add (m.small_integral_sub (f := fun i p v => (M i).mass (x i p v)) (d := fun i => -d i)
    (((size c).bounded.add (bounded_log_ncard fun i => K i _ (c.v i))).mono fun i => ?_)
    fun c => ((h c).mass.add (size c)).mono fun i => by grind)).mono fun i => ?_
  · have := log_natCast_nonneg (K i _ (c.v i)).ncard
    grind
  · rw [mass_centre]
    grind

end IsLower

namespace IsUpper

theorem approx (h : m.IsUpper Z K) (c : m.Choice) : S.IsApprox fun i => K i _ (c.v i) := (h.choose_spec.2 c).approx

theorem near (h : m.IsUpper Z K) (s : S.Short fun i => dist (Z i) (Z' i)) : m.IsUpper Z' K :=
  h.imp fun _ h => ⟨s.dist_symm.dist_trans h.1, h.2⟩

theorem congr (h : m.IsUpper Z K) (le : ∀ c : m.Choice, S.Maps (fun _ a => a) (fun i => K i _ (c.v i)) fun i => K' i _ (c.v i))
    (ge : ∀ c : m.Choice, S.Maps (fun _ a => a) (fun i => K' i _ (c.v i)) fun i => K i _ (c.v i)) : m.IsUpper Z K' :=
  h.imp fun _ h => ⟨h.1, fun c => (h.2 c).congr (le c) (ge c)⟩

theorem short : m.IsUpper Z K → m.IsUpper Z' K → S.Short fun i => dist (Z i) (Z' i)
  | ⟨x, s, h⟩, ⟨x', s', h'⟩ => (s.dist_trans (by
    simpa using m.short_centre (x := x) (x' := x') fun c => by simpa using (h c).short (h' c))).dist_trans s'.dist_symm

theorem image (h : m.IsUpper Z K) {e : ∀ i, A i ≃ B i} (he : S.IsAlmostHom fun i => e i) :
    m.IsUpper (fun i => (M i).relabel (e i) (Z i)) fun i p v => e i '' K i p v :=
  let ⟨x, s, h⟩ := h
  ⟨fun i p v => (M i).relabel (e i) (x i p v), s.of_dist_le fun i => by
    rw [← relabel_centre, ← (M i).relabel_neg (e i), ← Points.relabel_coneAdd, Points.dist_relabel],
    fun c => by simpa [Points.relabel_coneAdd] using (h c).image he⟩

theorem arrow (h : m.IsUpper Z K) (k : m.IsUpper W L) (hθ : S.IsAlmostHom θ)
    (maps : ∀ c : m.Choice, S.Maps θ (fun i => K i _ (c.v i)) fun i => L i _ (c.v i)) : S.Arrow θ Z W :=
  let ⟨_, s, h⟩ := h
  let ⟨_, s', k⟩ := k
  (((m.arrow fun c => ⟨by simpa using ((h c).arrow (k c) hθ (maps c)).short⟩).coneAdd (.neg_neg θ)).near_left
    s.dist_symm).near_right s'.dist_symm

theorem self (h : m.IsUpper Z K) : S.Arrow (fun _ a => a) Z Z := h.arrow h isAlmostHom_id fun _ => maps_id

theorem neg (h : m.IsUpper Z K) : S.Arrow (fun _ a => a) Z fun i => (M i).neg _ :=
  h.arrow m.isUpper_neg isAlmostHom_id fun _ => maps_univ

theorem isApproxSubgroupOn_of_isUpper (h : m.IsUpper Z K) {f : ∀ i, B i →+ A i} (a : S.Arrow (fun i b => f i b) W Z) (k : S.IsCrudeSubgroup₂ W) :
    S.IsCrudeSubgroupOn f Z := ⟨k.zero.trans a, h.self, h.neg⟩

theorem isCrudeSubgroup (h : m.IsUpper Z K) {f : ∀ i, B i →+ A i} (a : S.Arrow (fun i b => f i b) W Z) (k : S.IsCrudeSubgroup₂ W)
    (onto : ∀ i, Surjective (f i)) : S.IsCrudeSubgroup₂ Z := (h.isApproxSubgroupOn_of_isUpper a k).isCrudeSubgroup onto

theorem mass [a : S.Moderate A] (h : m.IsUpper Z K) {d : I → ℝ}
    (size : ∀ c : m.Choice, S.Small fun i => |log (Nat.card (A i)) - d i - log (K i _ (c.v i)).ncard|) :
    S.Small fun i => |(M i).mass (Z i) + log (Nat.card (A i)) - m.total * d i| := by
  obtain ⟨x, s, h⟩ := h
  have c : m.Choice := Classical.arbitrary _
  refine (s.small_mass.add (m.small_integral_sub (f := fun i p v => (M i).mass (x i p v)) (d := d)
    (((size c).bounded.add a.bounded).mono fun i => ?_)
    fun c => ((h c).mass.add (size c)).mono fun i => ?_)).mono fun i => ?_
  · have := log_natCast_nonneg (K i _ (c.v i)).ncard
    have := log_natCast_mono (ncard_le_card (K i _ (c.v i)))
    grind
  all_goals simp only [Points.mass_coneAdd, Points.mass_neg, mass_centre]; grind

end IsUpper

end Marked

end FontaineMazurTheory.Fine.Scale
