import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Padding.RoofExistence
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Padding.PetridisApplications
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.RiemannTheorem.GeneratingCut

namespace SteinbergRankThree.Hodge.Pads
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Family

attribute [local irreducible] Family.vol Family.inter Family.hull

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {𝓕 : Family V} {N X : ℕ → Sys Ω} {β δ c v D : ℝ} {A i : ℕ}

def Regular (k : SubField Ω) (L X : Sys Ω) (a c v ε : ℝ) : Prop :=
  ∀ E : Sys Ω, E.IsSub k L → a * L.rank ≤ E.raw k c → (1 - ε) * v * (L.rank * X.rank) ≤ (E * X).raw k v

private theorem regular {B T P X L U R : Sys Ω} {a z t} (h : Petridis.Tame V.const X z (t * X.rank) B) (b : B.IsSub V.const T)
    (x : X.Over V.const V.field) (p : P.Over V.const V.field) (u : U.Over V.const V.field) (r : R.Over V.const V.field)
    (s : (T * P).IsSub V.const R) (s' : (L * U).IsSub V.const R) (t0 : 0 ≤ t) (a0 : 0 ≤ a) (av : a ≤ v) (vc : v ≤ c) (β0 : 0 ≤ β) (β1 : 12 * β ≤ 1)
    (δ0 : 0 ≤ δ) (δ1 : 3 * δ * (t + 1) ≤ β) (h₁ : (1 - 2 * β) * T.rank ≤ B.rank) (h₂ : z ≤ β * (T.rank * X.rank))
    (h₃ : (1 - β) * R.rank ≤ (T * P).rank) (h₄ : (1 - δ) * R.rank ≤ (L * U).rank) (few : R.hull V.const (2 * c) ≤ (1 + δ) * a)
    (full : (1 - 7 * β) * v ≤ (P * X).hull V.const v) : Regular V.const L X ((1 - δ) * a) c v (12 * β) := by
  intro E e big
  have v0 := a0.trans av
  obtain ⟨Q, q, raw⟩ := exists_section V.polarised_const_rich V.swaps u
  have f := rawHull_mul_le₂ h V.polarised_const_rich b.source x.source r.source p.top ((b.mul_right p.source).trans s)
    (((q.mul_left e.source).trans (e.mul_right u.source)).trans s') (mul_nonneg t0 x.pos.le) v0 vc
  have le := s'.rank_le
  rw [mul_right_comm E, raw _ (Sys.source_mem_mul e.source x.source) _ v0, raw _ e.source _ (v0.trans vc), (p.mul x).raw_eq_rank_mul_hull, r.raw_eq_rank_mul_hull] at f
  simp only [Sys.rank_mul] at f h₃ h₄ le
  have := x.pos; have := p.pos; have := r.pos; have u0 := u.pos; have := B.rank_nonneg; have := T.rank_nonneg
  obtain ⟨_, _, _, _⟩ : 0 ≤ 1 - δ ∧ 0 ≤ 1 - 7 * β ∧ 0 ≤ 1 - 10 * β ∧ 0 ≤ 1 - 12 * β := by refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [mul_nonneg δ0 t0]
  have gap : R.rank * R.hull V.const (2 * c) - E.raw V.const c * U.rank ≤ 3 * δ * v * R.rank := by
    linear_combination R.rank * (few + 3 * δ * av + a * δ * δ0) + U.rank * big + (1 - δ) * a * h₄
  exact le_of_mul_le_mul_right (by
    linear_combination f + X.rank * ((t + 1) * gap + P.rank * B.rank * full) + v * (P.rank * h₂ +
      X.rank * (R.rank * δ1 + (1 - 7 * β) * P.rank * h₁ + (1 - 10 * β) * h₃ + (1 - 12 * β) * le + (14 * T.rank * P.rank + 10 * R.rank) * β * β0))) u0

theorem vol_pow_mul (n : 𝓕.Rational N) (one : 𝓕.vol N = 1) (x : 𝓕.Rational X) (j : ℕ) : 𝓕.vol (N ^ j * X) = j ^ 2 + 2 * (j * 𝓕.inter N X) + 𝓕.vol X := by
  rw [vol_mul (n.pow j) x, inter_pow_left n x, Family.vol_pow n, one, mul_one]

theorem sq_le_vol (n : 𝓕.Rational N) (one : 𝓕.vol N = 1) (x : 𝓕.Rational X) (j : ℕ) : j ^ 2 ≤ 𝓕.vol (N ^ j * X) := by
  linear_combination 2 * (j : ℝ) * inter_nonneg n x + vol_nonneg x - vol_pow_mul n one x j

theorem exists_regular (n : 𝓕.Rational N) (one : 𝓕.vol N = 1) (x : 𝓕.Rational X) (pure : ∀ j, 𝓕.Pure (N ^ j) ∧ 𝓕.Pure (N ^ j * X))
    (e : 𝓕.vol (N ^ A * X) = v) (lt : v < D * A ^ 2) (vc : v ≤ c) (β0 : 0 < β) (β1 : 12 * β ≤ 1) (δ0 : 0 < δ) (δ1 : 3 * δ * (D / β ^ 3 + 1) ≤ β)
    (big : 1 ≤ β * A) (near : (1 - β) * A ≤ i) : ∃ O, Riemann.Thin 𝓕 O ∧ ∀ L R Y σ, 𝓕.Over R → 𝓕.Over Y → Factor 𝓕 L R →
      𝓕.HasShare (Y * N ^ i) R σ → 1 - β < σ → 𝓕.hull R (2 * c) < (1 + δ) * A ^ 2 → ∀ᶠ p in 𝓕.late, let κ := p.2.2 * 𝓕.unit p.1 ^ 2
        Regular V.const (p.2.1 * O p.1 * L p.1) (X p.1) ((1 - δ) * (κ * A ^ 2)) (κ * c) (κ * v) (12 * β) := by
  have a0 := pos_of_mul_pos_right (one_pos.trans_le big) β0.le
  have av := (sq_le_vol n one x A).trans e.le
  have v0 := (pow_pos a0 2).trans_le av
  have d0 := pos_of_mul_pos_left (v0.trans lt) (sq_nonneg _)
  obtain ⟨j, lo, hi⟩ : ∃ j : ℕ, β * A ≤ j ∧ j ≤ 2 * β * A := ⟨_, Nat.le_ceil _, by linarith [Nat.ceil_lt_add_one (mul_pos β0 a0).le]⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.cast_le.1 (show (j : ℝ) ≤ i by nlinarith))
  have := inter_nonneg n x
  have vx := vol_nonneg x
  rw [vol_pow_mul n one x] at e
  obtain ⟨O, b, late, highIterateCombination_smul, thin⟩ := Riemann.exists_thin (n.pow j).over ((n.pow j).mul x).over
  have full := (tendsto_hullIn (b.over.mul (n.pow j).over) b.pos (sq_nonneg (β * A))).eventually_const_le (u := (1 - β) * (β * A) ^ 2) (by
    refine lt_of_lt_of_eq ?_ (late.hull_eq (sq_nonneg _)).symm
    rw [(pure j).1.hull_eq (sq_nonneg _), Family.vol_pow n, one, mul_one, min_eq_right (by gcongr)]
    exact mul_lt_of_lt_one_left (by positivity) (by linarith))
  have p : 0 ≤ D / β ^ 3 * (β * A) ^ 2 := by positivity
  have few := (tendsto_hullIn (b.over.mul ((n.pow j).mul x).over) b.pos p).eventually_le_const (u := β * (D / β ^ 3 * (β * A) ^ 2)) (by
    refine ((highIterateCombination_smul.hull_eq p).trans_le ?_).trans_lt (lt.trans_eq (by field))
    grw [(pure j).2.hull_eq p, min_le_left, vol_pow_mul n one x, ← e, show (j : ℝ) ≤ A by nlinarith])
  have many := (tendsto_term ((n.pow k).mul x).over.sourced v0.le).eventually_const_le (u := (1 - 7 * β) * v) (by
    rw [(pure k).2.hull_eq v0.le, vol_pow_mul n one x]
    refine lt_min ?_ (mul_lt_of_lt_one_left v0 (by linarith))
    have : 0 ≤ 1 - 3 * β := by linarith
    grw [← show (1 - 3 * β) * A ≤ k by push_cast at near; linarith]
    linear_combination (v + 9 * β * A ^ 2 + 6 * A * 𝓕.inter N X + 6 * 𝓕.vol X) * β0 - (1 - 6 * β) * e)
  refine ⟨_, thin, fun L R Y σ r y ⟨U, u, s'⟩ s share bound => ?_⟩
  filter_upwards [𝓕.eventually_over_and_pos, many, (tendsto_term (b.over.mul r).sourced (by linarith)).eventually_le_const
    ((b.null.mul_hull r (by linarith)).trans_lt bound), 𝓕.tendsto_fst_ultrafilter.eventually <| full.and <| few.and <|
    b.over.and <| b.pos.and <| n.over.and <| x.over.and <| y.and <| u.and <| r.and <| s.sub.and <| s'.sub.and <| (s.share.eventually_const_le share).and <|
      s'.share.eventually_const_le (sub_lt_self 1 δ0)] with ⟨m, q, κ⟩ ⟨oq, κ0⟩ many bound ⟨full, few, o, z, n, x, y, u, r, s, s', h₃, h₄⟩
  have := 𝓕.unit_pos m
  simp only [Family.term, Pi.mul_apply, Pi.pow_apply] at oq κ0 many bound full few o z n x y u r s s' h₃ h₄ ⊢
  rw [le_div_iff₀ (by positivity)] at full many
  rw [div_le_iff₀ (by positivity)] at few bound
  rw [le_div_iff₀ r.pos] at h₃ h₄
  rw [← mul_assoc (O m).1] at few
  obtain ⟨B, w, b, h₁, h₂, tame⟩ := exists_tame_of_hull (ε := β) (t := D / β ^ 3) (u := (O m).2 * 𝓕.unit m ^ 2 * (β * A) ^ 2) V.polarised_const_rich (o.mul (n.pow j)).top x.top
    (by positivity) (by positivity) (by linarith only [full]) (by rw [mul_left_comm (D / _)]; linarith only [few])
  have qo := oq.mul o
  have qo0 := qo.pos
  have e : (O m).1 * N m ^ j * (q * N m ^ k * Y m) = q * (O m).1 * (Y m * N m ^ (j + k)) := by simp only [pow_add, mul_assoc, mul_comm, mul_left_comm]
  refine regular tame b x ((oq.mul (n.pow k)).mul y) u (qo.mul r) (e ▸ s.mul_left qo.source) ((mul_assoc _ (L m) _).symm ▸ s'.mul_left qo.source)
    (by positivity) (by positivity) (by gcongr) (by gcongr) β0.le β1 δ0.le δ1 h₁ h₂ ?_ ?_ ?_ ?_
  · rw [e, Sys.rank_mul (q * _), Sys.rank_mul (q * _)]; linear_combination (q * (O m).1).rank * h₃
  · rw [mul_assoc _ (L m), Sys.rank_mul (q * _), Sys.rank_mul (q * _)]; linear_combination (q * (O m).1).rank * h₄
  · rw [mul_assoc q, mul_left_comm 2]; linarith only [bound]
  · grw [mul_right_comm _ (Y m), ← Sys.hull_le_mul V.polarised_const_rich ((oq.mul (n.pow k)).mul x).source y (by positivity), mul_assoc q]; linarith only [many]

variable (V) in
theorem eventually_lower (β0 : 0 < β) (β1 : 12 * β ≤ 1) (D : ℝ) : ∀ᶠ γ in 𝓝 (0 : ℝ), ∀ (𝓕 : Family V) N X A i v, EventuallyHasRoof 𝓕 N A i γ → 1 ≤ γ * A →
    (1 - γ) * A ≤ i → (∀ j, 𝓕.Pure (N ^ j) ∧ 𝓕.Pure (N ^ j * X)) → 𝓕.vol (N ^ A * X) = v → v < D * A ^ 2 → ∀ᶠ L in 𝓕.pads (A * 𝓕.unit ·),
      (1 - 14 * β) * v ≤ 𝓕.hull ((fun n => (L n).1) * X) v ∧ (1 - 14 * β) * v ≤ 𝓕.hullIn ((fun n => (L n).1) * X) (fun n => (L n).2) v := by
  have small {f : ℝ → ℝ} {b} (c : Continuous f) (h : f 0 < b) := (c.tendsto 0).eventually_le_const h
  obtain ⟨e, e0, e1, e2, e3⟩ := ((eventually_le_nhds β0).and ((small (f := fun e => 3 * (9 * e) * (D / β ^ 3 + 1)) (b := β) (by fun_prop) (by simpa)).and
    (small (f := fun e => D * e ^ 4) (b := 2) (by fun_prop) (by simp)))).exists_gt
  obtain ⟨δ, δ0, keeps⟩ := exists_keeps V e0 (by linarith)
  filter_upwards [eventually_lt_nhds β0, eventually_lt_nhds (pow_pos e0 6)] with γ γ1 γ2 𝓕 N X A i v ⟨n, one, roof⟩ big near pure vol lt
  have x : 𝓕.Rational X := by simpa using (pure 0).2.rational
  have a0 : (0 : ℝ) < A := A.cast_nonneg.lt_of_ne' fun z => by linarith [z ▸ big]
  have av := (sq_le_vol n one x A).trans vol.le
  have v0 := (pow_pos a0 2).trans_le av
  have vc : v ≤ 2 / e ^ 4 * A ^ 2 := by grw [lt, (le_div_iff₀ (by positivity)).2 e3]
  obtain ⟨O, thin, reg⟩ := exists_regular n one x pure vol lt vc β0 β1 (by positivity) e2 (by grw [← γ1, big]) (by grw [← γ1, near])
  have o := thin.null
  replace keeps (l : ℕ) (m : (l : ℝ)⁻¹ ∈ Set.Ioc 0 δ) := pads_of_eventually (w := (A * 𝓕.unit ·))
    ((((𝓕.large.const_mul_atTop a0).eventually (keeps _ m)).and (thin _ (mul_pos δ0 a0))).mono fun n h => h.1 _ (mul_assoc δ A _ ▸ h.2))
  filter_upwards [roof, 𝓕.pads_over fun n => mul_pos a0 (𝓕.unit_pos n), eventually_countable_forall.2 fun l => eventually_imp_distrib_left.2 (keeps l)]
    with L ⟨g, R, Y, σ, r, y, f, s, share, degree⟩ ⟨l, pos⟩ keeps
  replace reg := reg _ R Y σ r.over y f s (by linarith) (by
    have p : 0 ≤ 2 * (2 / e ^ 4 * A ^ 2) := by positivity
    obtain ⟨K, τ, w, full, le⟩ := exists_layer r.over (sq_nonneg (A * (1 + e))) p
    have : τ < e ^ 5 := by
      obtain rfl | z := w.nonneg.eq_or_lt
      · positivity
      exact lt_of_mul_lt_mul_right (by
        linear_combination w.stable n one r (f.le_hull g r.over) + degree + (A : ℝ) * γ2 +
          τ * le_inter n one (w.rational r z) (le_vol (w.rational r z) (full z))) (mul_pos a0 e0).le
    have t0 := w.nonneg
    have e1 : e ≤ 3 := by linarith
    linear_combination (norm := (apply le_of_eq; field)) le + τ * (isHull_hull w.sourced).le p + 2 * (2 / e ^ 4 * A ^ 2) * this +
      A ^ 2 * e * e1 + (A * (1 + e)) ^ 2 * t0)
  have lx := l.mul x.over
  constructor
  · rw [← o.mul_hull lx v0.le]
    refine le_trans (by nlinarith) (ge_of_tendsto (b := (1 - 12 * β) * v) (tendsto_term (o.over.mul lx).sourced v0.le) ?_)
    filter_upwards [reg, 𝓕.eventually_over_and_pos, 𝓕.tendsto_fst_ultrafilter.eventually ((o.over.mul l).and x.over),
      (tendsto_term (o.over.mul l).sourced (v0.le.trans vc)).eventually_const_le (u := (1 - 9 * e) * A ^ 2) (by
        grw [o.mul_hull l (v0.le.trans vc), ← hull_mono l (sq_nonneg _) (av.trans vc), ← g.le_hull]
        exact mul_lt_of_lt_one_left (by positivity) (by linarith))] with p reg ⟨q, z⟩ ⟨l, x⟩ h
    have := 𝓕.unit_pos p.1
    replace l := q.mul l
    simp only [Family.term, Pi.mul_apply, ← mul_assoc p.2.1, ← mul_assoc (p.2.1 * _)] at l h ⊢
    rw [le_div_iff₀ (by positivity)] at h ⊢
    have l0 := l.pos
    replace reg := reg _ (.refl l.source) (by rw [l.raw_eq_rank_mul_hull]; linear_combination (p.2.1 * O p.1 * (L p.1).1).rank * h)
    rw [(l.mul x).raw_eq_rank_mul_hull, ← Sys.rank_mul] at reg
    exact le_of_mul_le_mul_left (by linarith only [reg]) (l.mul x).pos
  obtain ⟨j, m, reg⟩ := ((tendsto_inv_nat.eventually (Ioc_mem_nhdsGT δ0)).and ((tendsto_nhdsWithin_iff.2
    ⟨by simpa using (tendsto_nhdsWithin_iff.1 tendsto_inv_nat).1.mul_const (A : ℝ),
      (tendsto_nhdsWithin_iff.1 tendsto_inv_nat).2.mono fun _ h => mul_pos h a0⟩).eventually (𝓕.eventually_iff_eventually_pads.1 (reg.and 𝓕.eventually_over_and_pos)))).exists
  refine ge_of_tendsto (tendsto_hullIn lx pos v0.le) ?_
  filter_upwards [reg, keeps j m, o.over, l, x.over, pos] with n reg keeps o l x z
  have u0 := 𝓕.unit_pos n
  have := V.pads_neBot (mul_pos m.1 (mul_pos a0 u0))
  rw [mul_assoc] at reg
  obtain ⟨q, ⟨reg, oq, q0⟩, E, s, full, few⟩ := (reg.and keeps).exists
  replace few := few _ x.top ((L n).2 * 𝓕.unit n ^ 2 * v) (by positivity)
  replace reg := reg E s (by convert full using 2 <;> ring)
  dsimp only [Pi.mul_apply] at reg few oq q0 ⊢
  rw [show q.2 / (L n).2 * ((L n).2 * 𝓕.unit n ^ 2 * v) = q.2 * 𝓕.unit n ^ 2 * v by field] at few
  linear_combination (norm := (apply le_of_eq; field))
    le_of_mul_le_mul_right (reg.trans few) (mul_pos ((oq.mul o).mul l).pos x.pos) / (q.2 * 𝓕.unit n ^ 2) + 2 * v * e1

end SteinbergRankThree.Hodge.Pads
