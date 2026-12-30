import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Packing.Words
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.FixedSystems.Width
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.Powers.FixedSystem

noncomputable section

namespace SteinbergRankThree.Hodge.Packing
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Hulls Form

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {X : Sys Ω} {t t' v ε : ℝ}

variable (V) in
def Reaches (X : Sys Ω) (t : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ r : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Packs V r (t * n / √(V.cost * r)) (ε * n) ε (X ^ n)

omit [Complete Ω] in
theorem Reaches.mono (h : Reaches V X t) (l : t' ≤ t) : Reaches V X t' :=
  fun ε e => (h ε e).mono fun _ h => h.mono fun _ h => h.mono (by gcongr) le_rfl le_rfl

theorem eventually_share (x : V.Finite X) (vol : V.HasVolume X v) (t0 : 0 < t) (lt : t ^ 2 < v) (e : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ P, V.Narrow P (ε * n) 0 → ∃ G K, V.Narrow G (ε * n) 0 ∧
      Vanishes V (t * n / √(V.cost * r)) 1 (ε * (X ^ n * P * G).rank) (X ^ n * P * G) K ∧
        ∀ᶠ E in lists V.points.generic r, (v - t ^ 2) / (2 * v) * (X ^ n * P * G).rank ≤ (K E).rank := by
  have β := V.hasCostPointCodim_least_bound.pos
  have v0 := (sq_nonneg t).trans_lt lt
  have gap := sub_pos.2 lt
  obtain ⟨γ, γ0, γ1, γ2⟩ : ∃ γ > 0, γ ≤ ε / 2 ∧ γ ≤ (v - t ^ 2) / 2 / (1 + t ^ 2) := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  obtain ⟨δ, δ0, cheap⟩ := V.hasCostPointCodim_least_bound.cheap γ0
  obtain ⟨C, narrow⟩ := Power.exists_narrow_pow x δ0
  obtain ⟨B, width⟩ := V.pad_width
  obtain ⟨η, ⟨vol, small⟩, η0 : 0 < η⟩ := (((vol v v0.le γ γ0).and (nhdsWithin_le_nhds
    (((continuous_const_mul B).tendsto 0).eventually_le_const (u := ε) (by simpa)))).and self_mem_nhdsWithin).exists
  filter_upwards [((Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop β)).atTop_mul_const (div_pos η0 t0)).eventually cheap,
    eventually_gt_atTop 0] with r cheap r0
  filter_upwards [((tendsto_natCast_atTop_atTop.const_mul_atTop t0).atTop_div_const (show 0 < √(V.cost * r) by positivity)).eventually
    (cheap ((C + ε) * √(V.cost * r) / t)), vol, eventually_gt_atTop 0] with n cheap vol n0 P p
  specialize cheap _ (((narrow n).mul p).mono (le_of_eq (by field)) (by simp)) γ γ0
  rw [Function.comp_apply, show √(V.cost * r) * (η / t) * (t * n / √(V.cost * r)) = η * n by field] at cheap
  have w : 0 < η * n := by positivity
  have := V.pads_neBot w
  obtain ⟨q, cheap, vol, width, κ⟩ := (cheap.and (vol.and (width _ w))).exists
  obtain ⟨N, A, rep⟩ := (q.1 * (X ^ n * P)).exists_rep
  have o := (V.width_over width).mul (x.over.pow n)
  obtain ⟨kN, a, -⟩ := Sys.over_sys.1 (rep ▸ mul_assoc q.1 .. ▸ o.mul p.1)
  obtain ⟨Q, A', Y, kQ, z, iN, iA, -, f, -, y, le, u, d, corank⟩ := cheap N A N rep kN le_rfl
  have oQ {F} := Sys.over_const (F := F) kQ z
  have m : sys N A * sys Q ⊥ = sys (N ⊓ Q) A := by
    obtain ⟨⟨S, a, q⟩, T, n, q'⟩ := And.intro iA iN
    rw [sys_mul (S := S ∪ T) (On.inr n) (On.inl a) (by simpa using On.inter q q') (Class.bot _), sup_bot_eq]
  have rank : exc N A * rk Q = (sys (N ⊓ Q) A).rank := by simp [← m]
  have van : Vanishes V (t * n / √(V.cost * r)) 1 (ε * (sys (N ⊓ Q) A).rank) _ _ := Small.vanishes ⟨zero_le_one, V.const.inf kN kQ, a, y, le, A', f, by
    grw [Letters.positiveOrderDefect_eq_defect (by positivity), u, d, rank]
    linarith [mul_le_mul_of_nonneg_right γ1 (sys (N ⊓ Q) A).rank_nonneg]⟩
  refine ⟨q.1 * sys Q ⊥, fun E => sys (meet (N ⊓ Q) Y E) A, ((Polarised.Narrow.of_width width le_rfl).mul
    ⟨oQ, 1, V.width_one, Polarised.one_covers oQ⟩).mono (by linear_combination (n : ℝ) * small) (by simp), ?_⟩
  rw [show X ^ n * P * (q.1 * sys Q ⊥) = sys (N ⊓ Q) A by rw [← m, rep]; ac_rfl]
  refine ⟨van, (eventually_excess_meet_le corank r).mono fun E h => ?_⟩
  have l : 0 ≤ q.2 * n ^ 2 * v := by positivity
  have hull := Sys.hull_le_mul V.polarised_const_rich o.source (p.1.mul oQ) l
  replace o := o.mul (p.1.mul oQ)
  rw [show q.1 * X ^ n * (P * sys Q ⊥) = sys (N ⊓ Q) A by rw [← m, rep]; ac_rfl] at hull o
  have raw := (van.isSub E).cost_raw_le_size_sub_add_mul_rank l
  rw [o.raw_eq_rank_mul_hull, Sys.size_sys, Sys.size_sys, ← excess_of_ge₂ meet_le] at raw
  rw [div_pow, Real.sq_sqrt (by positivity), ← one_add_mul, mul_assoc (1 + γ), rank] at h
  have := o.pos
  generalize sys (N ⊓ Q) A = T at *
  linear_combination (norm := (apply le_of_eq; field))
    ((raw + h + T.rank * hull) / (q.2 * n ^ 2) + T.rank * ((abs_le.1 (min_self v ▸ vol)).1 + (1 + t ^ 2) * γ2)) / v

theorem exists_step (x : V.Finite X) (vol : V.HasVolume X v) (t0 : 0 < t) (lt : t ^ 2 < v) :
    ∃ m : ℕ, 0 < m ∧ ∀ u ≤ t, Reaches V X u → ∀ u' < u + (t - u) / m, Reaches V X u' := by
  have v0 := (sq_nonneg t).trans_lt lt
  have σ0 : 0 < (v - t ^ 2) / (2 * v) := div_pos (sub_pos.2 lt) (by positivity)
  have σ1 : (v - t ^ 2) / (2 * v) ≤ 1 := div_le_one_of_le₀ (by linarith [sq_nonneg t]) (by positivity)
  have share {ε} := eventually_share (ε := ε) x vol t0 lt
  generalize (v - t ^ 2) / (2 * v) = σ at *
  have ρ : 0 ≤ 1 - σ / 2 := by linarith
  obtain ⟨m, half, m0⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one ρ (by linarith)).eventually_lt_const one_half_pos).and (eventually_gt_atTop 0)).exists
  refine ⟨m, m0, fun u le h u' lt ε e => ?_⟩
  obtain ⟨a, tail, a0⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2 * (1 - σ / 2) ^ m) (by positivity) (by linarith)).eventually_le_const
    (half_pos e)).and (eventually_gt_atTop 0)).exists
  obtain ⟨δ, δ0, δ1, δ2⟩ : ∃ δ > 0, δ ≤ ε / 3 ^ (m * a) ∧ δ ≤ ε / 2 / (m * a : ℕ) := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  have δ3 : δ ≤ ε / 2 := δ2.trans (div_le_self (by positivity) (Nat.one_le_cast.2 (mul_pos m0 a0)))
  rw [le_div_iff₀ (by positivity)] at δ1 δ2
  rw [mul_pow, ← pow_mul] at tail
  filter_upwards [h δ δ0, share δ0] with r h share
  have large := Nat.tendsto_div_const_atTop (mul_pos m0 a0).ne'
  filter_upwards [large.eventually h, large.eventually share, eventually_gt_atTop 0, (((tendsto_mod_div_atTop_nhds_zero_nat (mul_pos m0 a0)).const_sub 1).mul_const
    (u + (t - u) / m)).eventually_const_le (u := u') (by simpa)] with n ⟨P, Z, p, z, gen⟩ share n0 near
  obtain ⟨G, K, g, k, share⟩ := share P p
  have split := Nat.div_add_mod' n (m * a)
  generalize n / (m * a) = j, n % (m * a) = i at *
  obtain ⟨W, w, rank⟩ := exists_words (d := (t - u) * j / √(V.cost * r)) (e := δ) ((z.mul_right g.1).mono le_rfl (by simp [mul_assoc]))
    (k.mono (le_of_eq (by ring)) le_rfl) (by have := sub_nonneg.2 le; positivity) δ0.le δ0.le σ1 (m * a) a
  have eq : (X ^ j * P * G) ^ (m * a) = X ^ (j * (m * a)) * (P * G) ^ (m * a) := by rw [mul_assoc, mul_pow, ← pow_mul]
  have pos := ((X ^ j * P * G) ^ (m * a)).rank_nonneg
  rw [eq] at w rank pos
  have : Packs V r _ _ ε (X ^ (j * (m * a))) := ⟨_, W, ((p.mul g).pow _).mono le_rfl (by simp), w.mono le_rfl (mul_le_mul_of_nonneg_right (by linarith) pos), by
    filter_upwards [gen, share] with E gen share
    refine le_trans (mul_le_mul_of_nonneg_right (by rw [zpow_natCast]; linarith) pos) (rank E ?_ share)
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right gen G.rank_nonneg⟩
  replace := this.mul (.zero (x.over.pow i))
  rw [← pow_add, split] at this
  replace split : (j * (m * a) + i : ℝ) = n := mod_cast split
  refine this.mono ?_ ?_ (by simp) <;> push_cast
  · grw [near, show (i : ℝ) = n - j * (m * a) by linarith]
    exact le_of_eq (by field)
  · have : 0 ≤ ε * i := by positivity
    linear_combination 2 * m * a * j * δ3 + ε * split + this

theorem reaches_of_lt (x : V.Finite X) (vol : V.HasVolume X v) (lt : t < √v) : Reaches V X t := by
  have zero : Reaches V X 0 := fun ε e => .of_forall fun _ => .of_forall fun n => (Packs.zero (x.over.pow n)).mono (by simp) (by positivity) e.le
  by_contra no
  have le : ∀ u ∈ {u | Reaches V X u}, u ≤ t := fun u h => le_of_not_ge fun l => no (Reaches.mono h l)
  obtain ⟨t', l, l'⟩ := exists_between lt
  have t0 := (le 0 zero).trans_lt l
  obtain ⟨m, m0, step⟩ := exists_step x vol t0 ((Real.lt_sqrt t0.le).1 l')
  have gap : 0 < (t' - t) / m := div_pos (sub_pos.2 l) (by positivity)
  have all (j : ℕ) : Reaches V X (j * ((t' - t) / m / 2)) := by
    induction j with
    | zero => simpa
    | succ j h =>
      refine step _ ((le _ h).trans l.le) h _ ?_
      nth_grw 2 [le _ h]
      push_cast; linarith
  obtain ⟨j, h⟩ := exists_lt_nsmul (half_pos gap) t
  exact h.not_ge (by simpa using le _ (all j))

theorem reaches (x : V.Finite X) (vol : V.HasVolume X v) : Reaches V X √v := fun ε e => by
  obtain ⟨H, w, width, big⟩ := V.exists_timelike
  have f := Polarised.Finite.of_width width
  obtain ⟨c, c0, lt⟩ := exists_between (Real.sqrt_pos.2 big.1)
  have w0 := V.width_nonneg width
  obtain ⟨θ, θ0, small⟩ := exists_pos_mul_lt (half_pos e) (w + ε / 2)
  filter_upwards [reaches_of_lt x vol (sub_lt_self _ (show 0 < c * (θ / 2) by positivity)) _ (half_pos e),
    reaches_of_lt f (Variety.hasVolume f) lt _ (half_pos e)] with r a b
  filter_upwards [a, (tendsto_nat_floor_mul_atTop θ θ0).eventually b,
    (tendsto_natCast_atTop_atTop.const_mul_atTop θ0).eventually_ge_atTop 2] with n a ⟨P, K, p, b⟩ large
  have : Packs V r (c * ⌊θ * n⌋₊ / √(V.cost * r)) _ (ε / 2) 1 := ⟨_, K,
    (((Polarised.Narrow.of_width width le_rfl).pow ⌊θ * n⌋₊).mul p).mono le_rfl (by simp), by rwa [one_mul]⟩
  refine mul_one (X ^ n) ▸ (a.mul this).mono ?_ ?_ (by simp)
  · rw [← add_div]
    gcongr
    linear_combination c * ((Nat.lt_floor_add_one (θ * n)).le + large / 2)
  · grw [Nat.floor_le (by positivity)]
    linear_combination (n : ℝ) * small.le

theorem _root_.SteinbergRankThree.Hodge.Variety.sharp_packing {h : V.Cl} (x : V.Finite X) (t : Timelike h) (e : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ᶠ s : ℝ in atTop, ∀ n : ℕ, r * V.cost * s ^ 2 ≤ n ^ 2 * (V.cls X ⬝ V.cls X) →
      ∃ P N A Y, V.Finite P ∧ V.cls P ≤ (n : ℝ) • h ∧ sys N A = X ^ n * P ∧ IsNew V.const Y ∧ V.points.defect s A Y ≤ ε * exc N A ∧
        ∀ᶠ E in lists V.points.generic r, exc N (meet N Y E ⊔ A) ≤ ε * exc N A := by
  obtain ⟨δ, δ0, le, cls⟩ : ∃ δ > 0, δ ≤ ε ∧ ∀ (n : ℕ) G, V.Width G (δ * n) → V.cls G ≤ (n : ℝ) • h := by
    obtain ⟨⟨B, b⟩, C, c⟩ := And.intro (Variety.exists_le_norm_smul t) V.exists_norm_cls_le
    obtain ⟨δ, δ0, l⟩ := exists_pos_mul_lt one_pos (|B| * C)
    refine ⟨min δ ε, by positivity, min_le_right .., fun n G w => (b _).trans (smul_le_smul_of_nonneg_right ?_ (Variety.nonneg_of_sq t t.1.le t.1.le))⟩
    grw [le_abs_self B, c G (δ * n) (V.width_mono w (by grw [min_le_left]))]
    linear_combination (n : ℝ) * l.le
  have β := V.hasCostPointCodim_least_bound.pos
  have v0 := Variety.cls_dot_nonneg (V := V) X X
  filter_upwards [reaches x (Variety.hasVolume x) δ δ0, eventually_gt_atTop 0] with r p r0
  obtain ⟨m, p⟩ := eventually_atTop.1 p
  filter_upwards [eventually_gt_atTop (√(V.cls X ⬝ V.cls X) * m / √(V.cost * r))] with s large n mass
  have s0 : 0 < s := large.trans_le' (by positivity)
  replace mass : s ≤ √(V.cls X ⬝ V.cls X) * n / √(V.cost * r) := le_of_sq_le_sq (by
    rw [div_pow, mul_pow, Real.sq_sqrt v0, Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)]; linarith) (by positivity)
  obtain ⟨P, _, ⟨o, G, w, c⟩, ⟨N, A, Y, ⟨-, -, a, y, -, B, b, d⟩, q, rfl⟩, g⟩ :=
    (p n (le_of_not_ge fun l => large.not_ge (mass.trans (by gcongr)))).mono mass le_rfl le
  have f := Polarised.Finite.of_width w
  simp only [← q, Sys.rank_sys, Letters.positiveOrderDefect_eq_defect s0] at d g
  refine ⟨P, N, A, Y, f.of_covers o c, (Variety.cls_le_of_covers f c).trans (cls n G w), q, y, ?_, g.mono fun E g => ?_⟩
  · linarith [V.points.mono s0 le_rfl a b y y (by simp)]
  · rw [sup_comm, exc_sup_eq_sub_of_le meet_le]; linarith

end SteinbergRankThree.Hodge.Packing
