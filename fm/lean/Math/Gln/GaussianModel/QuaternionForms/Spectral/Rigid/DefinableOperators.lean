import Gln.GaussianModel.QuaternionForms.Spectral.Rigid.Complement

noncomputable section
namespace QuaternionForms.Rigid
open GaussianFoundations.Laurent Set Function Filter Topology
open scoped NNReal

variable {k R E K : Type} [OpField k] [NRing R] [VField E] [OpField K] {Φ Ψ : Formula R} {ε s : ℝ} {c : k →ᵣ R}

theorem near_one {e f : K} (h : ‖1 - e‖ ≤ ε / 2) (k : ‖1 - f‖ ≤ ε / 2) : ‖1 - e * f‖ ≤ ε := by
  simpa using (rank_mul_sub_le 1 1 e f).trans (add_le_add h k)

section
variable (σ : R →+* K) {a b : K}

structure Defines (ε : ℝ) (a : K) (Φ : Formula R) : Prop where
  near {u w : K} : Φ.Holds σ u w → ‖w - a * u‖ ≤ ε
  holds (u : K) : ∃ e, ‖1 - e‖ ≤ ε ∧ Φ.Holds σ (u * e) (a * u * e)

def Over (T : Set R) (a : K) : Prop := ∀ y, (∀ r ∈ T, Commute (σ r) y) → Commute a y

variable {σ}

theorem defines_apply (r : R) (p : 0 < ε) : Defines σ ε (σ r) (.one 0 1 r) :=
  ⟨by simp +contextual [Formula.holds_one, p.le], fun _ => ⟨1, by simp [Formula.holds_one, p.le]⟩⟩

theorem Defines.mul (h : Defines σ (ε / 2) a Φ) (k : Defines σ (ε / 2) b Ψ) : Defines σ ε (a * b) (Ψ.comp Φ) := by
  refine ⟨fun {u w} m => ?_, fun u => ?_⟩
  · obtain ⟨x, p, q⟩ := Formula.holds_comp.1 m
    simpa [mul_sub, mul_assoc] using norm_add_le_of_le (h.near q) ((rank_mul_le_right a _).trans (k.near p))
  · obtain ⟨e, l, p⟩ := k.holds u
    obtain ⟨f, m, q⟩ := h.holds (b * u * e)
    exact ⟨_, near_one l m, by simpa only [mul_assoc] using Formula.holds_comp.2 ⟨_, p.mul f, q⟩⟩

theorem Defines.add (h : Defines σ (ε / 2) a Φ) (k : Defines σ (ε / 2) b Ψ) : Defines σ ε (a + b) (Φ.add Ψ) := by
  refine ⟨fun {u w} m => ?_, fun u => ?_⟩
  · obtain ⟨x, y, p, q, rfl⟩ := Formula.holds_add.1 m
    simpa [add_mul, sub_add_sub_comm] using norm_add_le_of_le (h.near p) (k.near q)
  · obtain ⟨e, l, p⟩ := h.holds u
    obtain ⟨f, m, q⟩ := k.holds (u * e)
    exact ⟨_, near_one l m, by simpa only [mul_assoc, add_mul] using Formula.holds_add.2 ⟨_, _, p.mul f, q, rfl⟩⟩

variable (σ) in
def definable : Subring K where
  carrier := {a | ∀ ε > 0, ∃ Φ, Defines σ ε a Φ}
  zero_mem' _ p := ⟨_, map_zero σ ▸ defines_apply 0 p⟩
  one_mem' _ p := ⟨_, map_one σ ▸ defines_apply 1 p⟩
  mul_mem' h k _ p := ⟨_, (h _ (half_pos p)).choose_spec.mul (k _ (half_pos p)).choose_spec⟩
  add_mem' h k _ p := ⟨_, (h _ (half_pos p)).choose_spec.add (k _ (half_pos p)).choose_spec⟩
  neg_mem' h _ p := ⟨_, by simpa using (defines_apply (-1) (half_pos p)).mul (h _ (half_pos p)).choose_spec⟩

theorem apply_mem (r : R) : σ r ∈ definable σ := fun _ p => ⟨_, defines_apply r p⟩

theorem inv_mem (h : a ∈ definable σ) (i : a * b = 1) : b ∈ definable σ := fun ε p => by
  obtain ⟨Φ, h⟩ := h ε p
  refine ⟨Φ.conv, fun m => ?_, fun u => by simpa [← mul_assoc, i] using h.holds (b * u)⟩
  simpa [mul_sub, ← mul_assoc, mul_eq_one_symm i, norm_sub_rev] using (rank_mul_le_right b _).trans (h.near (Formula.holds_conv.1 m))

theorem isClosed_definable : IsClosed (definable σ : Set K) := isClosed_of_closure_subset fun a m ε p => by
  obtain ⟨b, m, d⟩ := Metric.mem_closure_iff.1 m _ (half_pos p)
  obtain ⟨Φ, h⟩ := m _ (half_pos p)
  replace d u : ‖(b - a) * u‖ ≤ ε / 2 := by grw [rank_mul_le_left, ← dist_eq_norm', d]
  refine ⟨Φ, fun {u w} m => by simpa [sub_mul] using norm_add_le_of_le (h.near m) (d u), fun u => ?_⟩
  obtain ⟨y, q⟩ := OpField.regular ((b - a) * u)
  obtain ⟨e, l, k⟩ := h.holds (u * (1 - y * ((b - a) * u)))
  refine ⟨_, near_one (e := 1 - y * ((b - a) * u)) (by grw [sub_sub_cancel, rank_mul_le_right, d]) l, ?_⟩
  convert k using 1
  · rw [mul_assoc]
  · linear_combination (norm := noncomm_ring) q * e

theorem exists_over (h : a ∈ definable σ) : ∃ T : Set R, T.Countable ∧ Over σ T a := by
  choose Φ h using fun n : ℕ => h (1 / (n + 1)) Nat.one_div_pos_of_nat
  refine ⟨⋃ n, (Φ n).coeffs, countable_iUnion fun _ => to_countable _, fun y k => sub_eq_zero.1 (norm_le_zero_iff.1 ?_)⟩
  refine mul_zero (2 : ℝ) ▸ ge_of_tendsto' (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 2) fun n => ?_
  obtain ⟨e, l, m⟩ := (h n).holds 1
  convert norm_sub_le_of_le ((rank_mul_le_right (a * y - y * a) _).trans l) 
    ((h n).near (m.left fun r m => (k r (mem_iUnion_of_mem n m)).eq)) using 1
  · congr 1; noncomm_ring
  · ring

end

theorem exists_bound {ι : Type} (S : Finset ι) (y : ι → E) (p : 0 < ε) : ∃ (e : 𝒪 E) (s : ℝ≥0), ‖(1 - e : E)‖ ≤ ε ∧ ∀ i ∈ S, (-s : ℝ) ≤ v (y i * e) := by
  induction S using Finset.cons_induction generalizing ε with
  | empty => exact ⟨1, 0, by simp [p.le]⟩
  | cons i S _ h =>
    obtain ⟨e, s, l, h⟩ := h (half_pos p)
    obtain ⟨r, a, b⟩ := (((tendsto_rks_atBot (y i * e)).eventually_le_const (half_pos p)).and (eventually_le_atBot (-s : ℝ))).exists
    obtain ⟨f, m, k⟩ := exists_cut r (y i * e)
    refine ⟨e * f, (-r).toNNReal, near_one l (m ▸ a), ?_⟩
    rw [Real.coe_toNNReal _ (by linarith [s.coe_nonneg]), neg_neg]
    simp only [Finset.forall_mem_cons, 𝒪.coe_mul, ← mul_assoc]
    exact ⟨k, fun j m => (le_v_of_le (h j m) b).trans (v_le_mul_right f.v_nonneg _)⟩

variable {a b : E} {σ : R →+* 𝒪 E}

theorem splits_of (q : b * a * b = b) (l : 0 ≤ v (a * b)) (r : 0 ≤ v (b * a)) (i : (-s : ℝ) ≤ v b) (n : rks s a ≤ ‖b‖) : Splits s a b := by
  have q' x : x * b * a * b = x * b := by simpa only [mul_assoc] using congrArg (x * ·) q
  have A := rks_add_of_blocks l r (a := a * b * a) (b := a - a * b * a) (by simp [← mul_assoc, q']) (by simp [mul_sub, ← mul_assoc, q'])
    (by simp [← mul_assoc, q']) (by simp [sub_mul, ← mul_assoc, q']) s
  have B := rks_mul_le_of_right i 0 (a * b * a)
  rw [q', rks_idem (by rw [← mul_assoc, q']) le_rfl, rank_quasi_mul q, zero_sub, neg_neg] at B
  rw [add_sub_cancel] at A
  have : rks s (a - a * b * a) = 0 := le_antisymm (by linarith) (rks_nonneg ..)
  exact ⟨q, l, r, i, le_v_of_rks this, this⟩

variable (σ) in
def gen : R →+* E := (𝒪.incl E).toRingHom.comp σ

@[simp] theorem gen_apply (r) : gen σ r = σ r := rfl

variable [Powers R]

theorem commute_definable_power (h : a ∈ definable (gen σ)) (s) : Commute a (σ (pw s)) :=
  (exists_over h).choose_spec.2 _ fun r _ => (Commute.map (power_mul_comm s r) (gen σ)).symm

variable (P : ∀ s : ℝ≥0, Within s s (σ (pw s) : E))
include P

theorem exists_formula (mem : a ∈ definable (gen σ)) (p : 0 < ε) {u w : 𝒪 E} (q : a * u = w) : ∃ Φ : Formula R,
    (∃ e : 𝒪 E, ‖(1 - e : E)‖ ≤ ε ∧ Φ.Holds σ (u * e) (w * e)) ∧ ∀ u w, Φ.Holds σ u w → ‖w - a * u‖ ≤ ε := by
  obtain ⟨Φ, h⟩ := mem _ (half_pos p)
  obtain ⟨e₀, l, H⟩ := h.holds u
  obtain ⟨e, i, j, -, ⟨z, Z⟩, n⟩ := exists_idem_image e₀
  lift e to 𝒪 E using i
  obtain ⟨y, Y⟩ := H.mul z
  rw [assoc Z.symm, assoc Z.symm, q] at Y
  obtain ⟨f, s, m, B⟩ := exists_bound .univ y (half_pos p)
  have D u w : ((Formula.one 0 1 (pw s)).comp (Φ.comp (.one 0 (pw s) 1))).Holds σ u w ↔ Φ.Holds σ (σ (pw s) * u) (σ (pw s) * w) := by
    simp [Formula.holds_comp, Formula.holds_one]
  refine ⟨_, ⟨e * f, near_one ?_ m, (D ..).2 ⟨fun i => .mk _ (mul_int (P s).le (B i (by simp)) (by simp)), ?_⟩⟩, fun u w k => ?_⟩
  · refine (rank_one_sub j).trans_le ?_; grw [n, ← l, ← norm_sub_norm_le, norm_one]
  · have S (f : Φ.κ → 𝒪 E) : ((∑ i, f i : 𝒪 E) : E) = ∑ i, (f i : E) := map_sum (𝒪.incl E) ..
    have C r x : (σ r : E) * (σ (pw s) * x) = σ (pw s) * (σ r * x) := (commute_definable_power (apply_mem r) s).left_comm x
    simp only [gen_apply] at Y
    simp only [𝒪.ext_iff, S, 𝒪.coe_mul, 𝒪.coe_mk, C, ← Finset.mul_sum]
    simp [← mul_assoc, ← Finset.sum_mul, Y]
  · have := h.near (((D u w).1 k).ringHom (𝒪.incl E).toRingHom)
    simp only [NHom.coe_toRingHom, 𝒪.incl_apply, 𝒪.coe_mul, (commute_definable_power mem s).left_comm, ← mul_sub, rank_unit_mul (P s).unit] at this
    linarith

theorem exists_power (s : ℝ) : ∃ x ∈ definable (gen σ), Within s s x ∧ ∀ y ∈ definable (gen σ), Commute x y := by
  obtain p | p := le_total 0 s
  · exact ⟨_, apply_mem _, P ⟨s, p⟩, fun y m => (commute_definable_power m _).symm⟩
  · have w : Within (-s) (-s) _ := P ⟨-s, neg_nonneg.2 p⟩
    exact ⟨_, inv_mem (apply_mem _) (Ring.mul_inverse_cancel _ w.unit), by simpa using w.inverse,
      fun y m => Ring.inverse_of_isUnit w.unit ▸ .units_inv_left (commute_definable_power m _).symm⟩

variable (T : Transverse c σ)
include T

theorem exists_source (m : a ∈ definable (gen σ)) : ∃ b f, Splits 0 a b ∧ f * f = f ∧ ‖f‖ = rks 0 a ∧ σ (c f) * b = b := by
  obtain ⟨b, h⟩ := exists_splits 0 a
  obtain ⟨Q, hQ⟩ : ∃ Q : 𝒪 E, (Q : E) = b * a := ⟨.mk _ h.right, rfl⟩
  have vb : 0 ≤ v b := by simpa using h.inv
  have i : Q * Q = Q := by ext; simp [hQ, h.idem_right]
  have i' : red Q * red Q = red Q := by rw [← map_mul, i]
  have n : ‖red Q‖ = rks 0 a := by rw [rank_red, hQ, rks_idem h.idem_right le_rfl, h.rank_right]
  obtain ⟨e, j, N, M⟩ := T.exists_complement (P := 1 - Q) 1 fun ε p => by
    obtain ⟨s, A, S⟩ := ((eventually_rks_lt (h.null.trans_lt (half_pos p))).and self_mem_nhdsWithin).exists
    obtain ⟨f, F, V⟩ := exists_cut s (a - a * b * a)
    obtain ⟨x, X, W, -⟩ := exists_power P (-s)
    obtain ⟨Φ, ⟨e, l, H⟩, B⟩ := exists_formula P (mul_mem X m) (half_pos p) (u := (1 - Q) * f) (w := .mk _ (mul_int W.le V (by simp)))
      (by push_cast [hQ, 𝒪.coe_mk]; noncomm_ring)
    refine ⟨Φ.conv, ⟨_, ⟨_, Formula.holds_conv.2 H⟩, ?_⟩, fun u ⟨w, k⟩ => ?_⟩
    · grw [mul_assoc, 𝒪.coe_mul, ← mul_one_sub, rks_le_rank, rank_mul_le_right, one_mul]; exact near_one (F ▸ A.le) l
    · have : (1 - (1 - Q : 𝒪 E) : E) * u = b * (Ring.inverse x * w - Ring.inverse x * (w - x * a * u)) := by
        simp [hQ, mul_sub, mul_assoc, Ring.inverse_mul_cancel_left _ _ W.unit]
      grw [this, rks_int_mul_le vb, rks_sub_le, rks_mul_int_le w.v_nonneg, W.inverse.rks_eq_zero (by simpa using S), rks_le_rank, rank_mul_le_right,
        B _ _ (Formula.holds_conv.1 k)]
      linarith
  obtain ⟨z, Z⟩ := mul_dvd_of_rank (rank_bar.trans M.symm).le
  obtain ⟨y, Y⟩ := dvd_of_rks (y := σ (c (1 - e))) i <| by
    grw [← 𝒪.coe_mul, ← rank_red, ← rank_mul_le_left (red _) (1 - red (1 - Q) * z), hQ, h.rank_right, ← n]
    simp only [map_mul, map_sub, map_one, red_const] at Z ⊢
    exact le_of_eq (congrArg _ (by linear_combination (norm := noncomm_ring) red Q * Z - i' * z))
  rw [mul_assoc] at Y
  set x := σ (c (1 - e)) * y
  replace Y : b * a * x * b = b := by rw [← hQ, ← 𝒪.coe_mul, ← Y, hQ, h.quasi]
  have vx := v_mul_nonneg x.v_nonneg vb
  refine ⟨x * b, 1 - e, splits_of (by simpa only [mul_assoc] using congrArg ((x : E) * ·) Y) ?_ (mul_assoc _ b a ▸ v_mul_nonneg x.v_nonneg h.right)
    (by simpa using vx) ?_, IsIdempotentElem.one_sub j, by rw [rank_one_sub j, N, map_sub, map_one, rank_one_sub i', n]; simp, ?_⟩
  · convert le_v_add h.left (v_mul_nonneg h.rest vx) using 2; linear_combination (norm := noncomm_ring) a * Y
  · grw [← rank_mul_le_right (b * a), ← mul_assoc, Y, h.rank]
  · simp only [x, ← mul_assoc, ← 𝒪.coe_mul, ← map_mul, (IsIdempotentElem.one_sub j).eq]

theorem exists_block (m : a ∈ definable (gen σ)) :
    ∃ b e f, Splits 0 a b ∧ e * e = e ∧ f * f = f ∧ ‖e‖ = ‖b‖ ∧ ‖f‖ = ‖b‖ ∧ b * σ (c e) = b ∧ σ (c f) * b = b := by
  obtain ⟨b, f, h, i, n, F⟩ := exists_source P T m
  have vb : 0 ≤ v b := by simpa using h.inv
  obtain ⟨e, j, N, M⟩ := T.exists_complement (P := .mk _ h.left) 1 fun ε p => by
    obtain ⟨Φ, ⟨e, l, H⟩, B⟩ := exists_formula P m p (u := .mk b vb) (w := .mk _ h.left) rfl
    refine ⟨Φ, ⟨_, ⟨_, H⟩, by grw [𝒪.coe_mul, ← mul_one_sub, rks_le_rank, rank_mul_le_right, one_mul, l]⟩, fun w ⟨u, k⟩ => ?_⟩
    grw [𝒪.coe_mk, show (1 - a * b) * w = (a - a * b * a) * u + (1 - a * b) * (w - a * u) by noncomm_ring, rks_add_le, rks_mul_int_le u.v_nonneg,
      h.null, rks_le_rank, rank_mul_le_right, B _ _ k]
    simp
  rw [rank_red, 𝒪.coe_mk, rks_idem h.idem_left le_rfl] at N
  rw [← red_const, ← map_mul, rank_red] at M
  have J : σ (c e) * σ (c e) = σ (c e) := by simp only [← map_mul, j]
  obtain ⟨y, Y⟩ := dvd_of_rks J ((rank_ringHom ((gen σ).comp c.toRingHom) e).trans M.symm).le
  obtain ⟨z, Z⟩ := exists_mul_of_rank (a := a * b) (b := σ (c e)) (N ▸ M ▸ rks_le_rank ..)
  replace Y : (σ (c e) : E) = σ (c e) * (a * b) * y := congrArg 𝒪.val Y
  replace Y : b * (y * σ (c e) : 𝒪 E) * a * b = b := by
    apply_fun 𝒪.val at J
    push_cast at J ⊢
    linear_combination (norm := noncomm_ring) (b * Z - h.quasi) * (y * σ (c e) * a * b - 1) - b * z * Y * σ (c e) * a * b + b * z * J * a * b
  set x := y * σ (c e)
  have vx := v_mul_nonneg vb x.v_nonneg
  have S : Splits 0 a (b * x) := splits_of (by rw [← mul_assoc, Y]) (mul_assoc a b _ ▸ v_mul_nonneg h.left x.v_nonneg)
    (by convert le_v_add h.right (v_mul_nonneg vx h.rest) using 2; linear_combination (norm := noncomm_ring) Y * a) (by simpa using vx)
    (by grw [← rank_mul_le_left _ (a * b), ← mul_assoc, Y, h.rank])
  exact ⟨_, e, f, S, j, i, by rw [N, S.rank, h.rank_left], by rw [n, S.rank], assoc (congrArg 𝒪.val (assoc J y)) _, by rw [← mul_assoc, F]⟩

theorem exists_splits_zero (m : a ∈ definable (gen σ)) : ∃ b ∈ definable (gen σ), Splits 0 a b ∧ ∃ e f, e * e = e ∧ f * f = f ∧
    ‖e‖ = ‖b‖ ∧ ‖f‖ = ‖b‖ ∧ b * σ (c e) = b ∧ σ (c f) * b = b ∧ σ (c e) * a * b = σ (c e) ∧ b * a * σ (c f) = σ (c f) := by
  obtain ⟨b, e, f, h, i, j, n, n', p, q⟩ := exists_block P T m
  let φ := (gen σ).comp c.toRingHom
  change b * φ e = b at p
  change φ f * b = b at q
  obtain ⟨y, Y⟩ := exists_mul_of_rank (a := φ e) (b := b) (by rw [p, rank_ringHom, n])
  obtain ⟨z, Z⟩ := mul_dvd_of_rank (a := φ f) (b := b) (by rw [q, rank_ringHom, n'])
  replace Y : φ e * a * b = φ e := by rw [Y, p, mul_assoc y, assoc h.quasi]
  replace Z : b * a * φ f = φ f := by rw [Z, q, ← mul_assoc, h.quasi]
  refine ⟨b, ?_, h, e, f, i, j, n, n', p, q, Y, Z⟩
  obtain ⟨u, w, uw, -, -, ue, ew, -⟩ := exists_equivalent j i (n'.trans n.symm)
  apply_fun φ at uw ue ew i
  simp only [map_mul] at uw ue ew i
  have M x : φ x ∈ definable (gen σ) := apply_mem _
  have U : φ u * (φ w * b + (1 - φ e)) = b := by simp [mul_add, mul_sub, ← mul_assoc, uw, ue, q]
  refine U ▸ mul_mem (M u) (inv_mem (add_mem (mul_mem (mul_mem (M e) m) (M u)) (sub_mem (one_mem _) (M e))) ?_)
  rw [add_mul, assoc U, Y]; simp [mul_add, mul_sub, sub_mul, ← mul_assoc, ew, i]

theorem exists_splits_mem (m : a ∈ definable (gen σ)) (s : ℝ) : ∃ b ∈ definable (gen σ), Splits s a b ∧ ∃ e f, e * e = e ∧ f * f = f ∧
    ‖e‖ = ‖b‖ ∧ ‖f‖ = ‖b‖ ∧ b * σ (c e) = b ∧ σ (c f) * b = b ∧ σ (c e) * a * b = σ (c e) ∧ b * a * σ (c f) = σ (c f) := by
  obtain ⟨x, X, W, C⟩ := exists_power P (-s)
  obtain ⟨b, B, h, e, f, i, j, n, n', p, q, y, z⟩ := exists_splits_zero P T (mul_mem m X)
  have : x * b * a = b * (a * x) := by rw [mul_assoc, (C _ (mul_mem B m)).eq, mul_assoc]
  rw [← rank_unit_mul W.unit b] at n n'
  exact ⟨x * b, mul_mem X B, splits_of (by rw [this, (C b B).eq, ← mul_assoc _ b, h.quasi]) (mul_assoc a x b ▸ h.left) (this ▸ h.right)
    (le_v_mul_of_le W.le h.inv (by simp)) (by simp [rank_unit_mul W.unit, h.rank, W.rks_mul_right]), e, f, i, j, n, n', assoc p _,
    by rw [(C b B).eq, ← mul_assoc, q], by simpa only [mul_assoc] using y, by rwa [this]⟩

end QuaternionForms.Rigid
