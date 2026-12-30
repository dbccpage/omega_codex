import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Boxes.Ideal.BogomolovInequality
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Padding.WideVolume

namespace SteinbergRankThree.Hodge.Variety
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Family

attribute [local irreducible] Family.vol Family.inter Family.hull

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {X Y : Sys Ω} {H ν : V.Cl} {η θ ε δ c : ℝ}

def QuotientsGe (ν : V.Cl) (c ε : ℝ) (X : Sys Ω) : Prop := ∀ ⦃Z M A K⦄, V.Finite Z → sys M A = Z * X → V.const K → K ≤ M →
  c * exc M (A ⊔ K) ≤ ν ⬝ V.chern (sys M (A ⊔ K)) + ε * exc M A

omit [Complete Ω] in
variable (V) in
theorem eventually_finite_pad (w : 0 < η) : ∀ᶠ p in V.pads η, V.Finite p.1 ∧ 0 < p.2 :=
  (V.pad_width.choose_spec η w).mono fun _ h => h.imp_left .of_width

theorem IsSharp.quotientsGe (sharp : V.IsSharp) (x : V.Finite X) (y : V.Finite Y) (n : Nef ν) (t : 0 < θ) (d : 0 < δ)
    (h : ∃ᶠ q in V.pads θ, ν ⬝ V.cls q.1 ≤ δ ∧ q.2 * (ν ⬝ ν - δ) ≤ (q.1 * (X * Y)).hull V.const (q.2 * (ν ⬝ ν))) :
    QuotientsGe ν (ν ⬝ (ν - V.cls Y)) (3 * δ) X := fun Z M A K z eq k le => by
  obtain p | p := (exc_nonneg M (A ⊔ K)).eq_or_lt'
  · have := exc_nonneg M A
    simp only [chern, Sys.rank_sys, p, mul_zero, zero_smul, dot_zero]; positivity
  have m := eq ▸ z.mul x
  have f := m.quot k le p
  obtain ⟨q, ⟨small, full⟩, ⟨o, q0⟩, b⟩ := (h.and_eventually ((V.eventually_finite_pad t).and (sharp.eventually_rawHull_le_dot_chern (f.mul y) n t d))).exists
  have l := mul_nonneg q0.le (n.dot_nonneg n)
  have g := (o.mul (f.mul y)).over
  replace b : (q.1 * (sys M (A ⊔ K) * Y)).hull V.const (q.2 * (ν ⬝ ν)) ≤ q.2 * (ν ⬝ V.cls (q.1 * (sys M (A ⊔ K) * Y)) + δ) := by
    have := b _ (.refl g.source)
    rw [g.raw_eq_rank_mul_hull, chern, dot_smul] at this
    exact le_of_mul_le_mul_left (by linarith) g.pos
  have a := Sys.deficit_mul_quot (Sys.over_sys.1 m.over).1 (o.mul y).over l (le_sup_left (a := A) (b := K))
  grw [eq, show Z * X * (q.1 * Y) = q.1 * (X * Y) * Z by ac_rfl, ← Sys.hull_le_mul V.polarised_const_rich (o.mul (x.mul y)).over.source z.over l, ← full,
    mul_left_comm _ q.1, b, cls_mul o (f.mul y), cls_mul f y, dot_add, dot_add, small] at a
  · rw [chern, dot_smul, Sys.rank_sys, dot_sub]
    exact le_of_mul_le_mul_left (by linear_combination a + 2 * q.2 * δ * excess_mono₃ (le_refl M) (le_sup_left (a := A) (b := K))) q0
  all_goals exact exc_nonneg ..

variable (a : V.IsAdditive) (one : H ⬝ H = 1) (t : ∀ η > (0 : ℝ), Tendsto (fun p => V.cls p.1) (V.pads η) (𝓝 (η • H)))
include a one t

open Pads in
theorem frequently_le_hull_pads {v : ℝ} (x : V.Finite X) (w : 0 < η) (sq : (η • H + V.cls X) ⬝ (η • H + V.cls X) = v) (t0 : 0 < θ) (e : 0 < ε) :
    ∃ᶠ m : ℕ in atTop, ∀ᶠ p in V.pads (η * m), ∀ᶠ q in V.pads (θ * m),
      q.2 * m ^ 2 * (v - ε) ≤ (q.1 * (p.1 * X ^ m)).hull V.const (q.2 * m ^ 2 * v) := by
  obtain ⟨β, β0, β1, β2⟩ := ((eventually_le_nhds (show (0 : ℝ) < 1 / 12 by simp)).and
    (((continuous_mul_const (14 * v)).tendsto 0).eventually_lt_const (u := ε) (by simpa))).exists_gt
  obtain ⟨γ, γ0, γ1, wide⟩ := ((eventually_lt_nhds one_pos).and (eventually_lower V β0 (by linarith) (v / η ^ 2 + 1))).exists_gt
  obtain ⟨q, 𝓕, u, A, i, fin, unit, n, big, near, roof⟩ := exists_roofed (T := fun n q => dist (V.cls q) (η • H) < 1 / (n + 1)) a w γ0 γ1 one_pos
    fun n => Metric.tendsto_nhds.1 (t η w) _ (by positivity)
  obtain ⟨k, ⟨r, -⟩, p, pure⟩ := (roof.and (slow_pos.and (eventually_countable_forall.2 fun j =>
    (n.pow j).slow_pure.and ((n.pow j).mul (pure_fixed w unit (x.pow A)).1.rational).slow_pure))).exists
  have a0 := pos_of_mul_pos_right (one_pos.trans_le big) γ0.le
  replace unit (n) : (𝓕.scale k).unit n = η * (u n * k n : ℕ) := by simp only [𝓕.unit_scale p, unit, Nat.cast_mul, mul_assoc]
  generalize 𝓕.scale k = 𝓖 at *
  simp only [← pow_mul] at r
  have cast (n) : ((A * (u n * k n) : ℕ) : ℝ) = A / η * 𝓖.unit n := by push_cast [unit]; field
  refine (tendsto_natCast_atTop_iff.1 ((𝓖.large.const_mul_atTop (div_pos a0 w)).congr fun n => (cast n).symm)).frequently (Eventually.frequently ?_)
  obtain ⟨⟨y, -⟩, vol⟩ := pure_fixed w unit (x.pow A)
  simp only [cast, ← mul_assoc η, ← mul_assoc θ, mul_div_cancel₀ _ w.ne']
  refine eventually_of_pads ?_
  filter_upwards [wide 𝓖 _ (fun n => (X ^ A) ^ (u n * k n)) A i ((A / η) ^ 2 * v) r big near
    (fun j => by simpa only [Pi.mul_def, Pi.pow_def, mul_pow, pow_mul, pow_right_comm _ j] using And.intro (pure j).1.1 (pure j).2.1)
    (by
      rw [vol_pow_mul r.rational r.vol y, vol, inter_fixed w unit one ((tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
        (fun n => (fin n).1.le) tendsto_one_div_add_atTop_nhds_zero_nat)).mono_left 𝓖.le_atTop) (fun n => (fin n).2) r.rational r.vol (x.pow A)]
      simp only [← sq, cls_pow x, add_dot, dot_add, smul_dot, dot_smul, one, dot_comm _ H]
      field)
    (by linear_combination pow_pos a0 2), 𝓖.pads_over fun n => mul_pos a0 (𝓖.unit_pos n)] with L ⟨h, _⟩ ⟨o, _⟩
  have := V.pads_neBot w
  have nef := (isClosed_nef.mem_of_tendsto (t η w) (.of_forall fun _ => nef_cls _)).add (nef_cls X)
  have v0 := sq ▸ nef.dot_nonneg nef
  have z : 0 < θ * (A / η) := by positivity
  filter_upwards [eventually_lt_term (c := (A / η) ^ 2 * (v - ε)) (o.mul y.over).sourced z (by positivity)
    (h.trans_lt' (by linear_combination (A / η) ^ 2 * β2))] with n h
  filter_upwards [h, 𝓖.pad_over z n] with q h ⟨_, z⟩
  rw [pow_mul]
  convert ((lt_div_iff₀ (mul_pos z (𝓖.sq_unit_pos n))).1 h).le using 1
  · ring
  · exact congrArg _ (by ring)

theorem IsSharp.frequently_quotientsGe (sharp : V.IsSharp) (nef : Nef H) (x : V.Finite X) (w : 0 < η) (eq : η • H + V.cls X = ν) (e : 0 < ε) :
    ∃ᶠ m : ℕ in atTop, ∀ᶠ p in V.pads (η * m), QuotientsGe ν (m * η * (ν ⬝ H)) (m * ε) p.1 := by
  obtain ⟨θ, t0, lt⟩ := exists_pos_mul_lt (div_pos e three_pos) (ν ⬝ H)
  refine (frequently_le_hull_pads a one t x w rfl t0 (div_pos e three_pos)).mp ?_
  filter_upwards [eventually_gt_atTop 0] with m m0 h
  have z : 0 < θ * m := by positivity
  have := V.pads_neBot z
  filter_upwards [h, V.eventually_finite_pad (by positivity)] with p h ⟨f, _⟩ Z M A K z' s k le
  have := sharp.quotientsGe (δ := m ^ 2 * (ε / 3)) f (x.pow m) ((eq ▸ (nef.smul w.le).add (nef_cls X) : Nef ν).smul m.cast_nonneg) z (by positivity)
    (((((continuous_const.hodgeDot continuous_id).tendsto _).comp (t _ z)).eventually_le_const (by
      simp only [id, smul_dot, dot_smul]; linear_combination (m : ℝ) ^ 2 * lt)).and (h.mono fun q h => by
        rw [eq] at h
        simp only [smul_dot, dot_smul]
        convert h using 1
        exacts [by ring, congrArg _ (by ring)])).frequently z' s k le
  rw [cls_pow x, ← smul_sub, ← eq_sub_of_add_eq eq] at this
  simp only [smul_dot, dot_smul] at this
  exact le_of_mul_le_mul_left (by linarith) (Nat.cast_pos.2 m0)

end SteinbergRankThree.Hodge.Variety
