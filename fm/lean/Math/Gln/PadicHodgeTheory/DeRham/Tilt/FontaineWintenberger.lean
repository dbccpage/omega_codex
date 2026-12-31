import Gln.PadicHodgeTheory.DeRham.Tilt.Basic
import Gln.PadicHodgeTheory.DeRham.Tilt.Untilt

noncomputable section

namespace DeRhamLocal

open Polynomial

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

namespace PurityAux

theorem nrm_add_le' {x y : Flat p} {r : ℝ} (hx : nrm x ≤ r) (hy : nrm y ≤ r) : nrm (x + y) ≤ r :=
  (nrm_add_le x y).trans (max_le hx hy)

theorem nrm_sub_le' {x y : Flat p} {r : ℝ} (hx : nrm x ≤ r) (hy : nrm y ≤ r) : nrm (x - y) ≤ r := by
  rw [sub_eq_add_neg]
  exact nrm_add_le' hx (by rwa [nrm_neg])

theorem nrm_sub_lt {x y : Flat p} {r : ℝ} (hx : nrm x < r) (hy : nrm y < r) : nrm (x - y) < r :=
  (nrm_sub_le' (le_max_left ..) (le_max_right ..)).trans_lt (max_lt hx hy)

theorem nrm_mul_le_left (x y : Flat p) : nrm (x * y) ≤ nrm x := flat_dvd_iff.1 (dvd_mul_right x y)

theorem nrm_mul_le_right (x y : Flat p) : nrm (x * y) ≤ nrm y := flat_dvd_iff.1 (dvd_mul_left y x)

theorem nrm_sub_eq {x y : Flat p} (h : nrm y < nrm x) : nrm (x - y) = nrm x := by
  refine (nrm_sub_le' le_rfl h.le).antisymm (not_lt.1 fun lt => ?_)
  have := (nrm_add_le (x - y) y).trans_lt (max_lt lt h)
  simp at this

end PurityAux

open PurityAux

variable (p) in
def cycTilt : Subring (Flat p) where
  carrier := {x | ∀ η > 0, ∃ y ∈ Subring.closure (Set.range fun n => rt n (epsF p)), nrm (x - y) ≤ η}
  zero_mem' η pos := ⟨0, zero_mem _, by simpa [nrm_zero] using pos.le⟩
  one_mem' η pos := ⟨1, one_mem _, by simpa [nrm_zero] using pos.le⟩
  add_mem' ha hb η pos := by
    obtain ⟨y, hy, h⟩ := ha η pos
    obtain ⟨z, hz, h'⟩ := hb η pos
    exact ⟨y + z, add_mem hy hz, by rw [add_sub_add_comm]; exact nrm_add_le' h h'⟩
  neg_mem' ha η pos := by
    obtain ⟨y, hy, h⟩ := ha η pos
    exact ⟨-y, neg_mem hy, by rwa [← neg_sub', nrm_neg]⟩
  mul_mem' {a b} ha hb η pos := by
    obtain ⟨y, hy, h⟩ := ha η pos
    obtain ⟨z, hz, h'⟩ := hb η pos
    refine ⟨y * z, mul_mem hy hz, ?_⟩
    rw [show a * b - y * z = (a - y) * b + y * (b - z) by ring]
    exact nrm_add_le' ((nrm_mul_le_left ..).trans h) ((nrm_mul_le_right ..).trans h')

theorem mem_cycTilt_of_near {x : Flat p} (h : ∀ η > 0, ∃ y ∈ cycTilt p, nrm (x - y) ≤ η) : x ∈ cycTilt p := by
  intro η pos
  obtain ⟨y, hy, h1⟩ := h η pos
  obtain ⟨z, hz, h2⟩ := hy η pos
  exact ⟨z, hz, by simpa using nrm_add_le' h1 h2⟩

namespace PurityAux

theorem root_eps_mem_cycTilt₃ (n : ℕ) : rt n (epsF p) ∈ cycTilt p := fun η pos =>
  ⟨_, Subring.subset_closure ⟨n, rfl⟩, by simpa [nrm_zero] using pos.le⟩

theorem root_add_pow₆ (n m : ℕ) (x : Flat p) : rt (n + m) x ^ p ^ m = rt n x := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', pow_mul, ← add_assoc, root_succ_pow₃, ih]

theorem root_root (n m : ℕ) (x : Flat p) : rt m (rt n x) = rt (n + m) x := by
  rw [← root_add_pow₆ n m x, map_pow, root_pow₂]

theorem zmod_mem (A : Subring (Flat p)) (c : ZMod p) : ZMod.castHom (dvd_refl p) (Flat p) c ∈ A := by
  obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective c
  rw [map_natCast]
  exact natCast_mem A k

theorem exists_inv_one_sub {s : Flat p} (hs : s ∈ cycTilt p) (lt : nrm s < 1) :
    ∃ v ∈ cycTilt p, (1 - s) * v = 1 := by
  obtain ⟨v, hv⟩ := (flat_isUnit_iff.2
    ((nrm_sub_eq (x := 1) (y := s) (by rwa [nrm_one])).trans nrm_one)).exists_right_inv
  refine ⟨v, mem_cycTilt_of_near fun η pos => ?_, hv⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one pos lt
  refine ⟨∑ i ∈ Finset.range n, s ^ i, sum_mem fun i _ => pow_mem hs i, ?_⟩
  have : v - ∑ i ∈ Finset.range n, s ^ i = v * s ^ n := by
    have := mul_neg_geom_sum s n
    linear_combination (∑ i ∈ Finset.range n, s ^ i) * hv - v * this
  rw [this]
  exact (nrm_mul_le_right ..).trans (by rw [nrm_pow]; exact hn.le)

def ev (N : ℕ) : (ZMod p)[X] →+* Flat p :=
  eval₂RingHom (ZMod.castHom (dvd_refl p) (Flat p)) (rt N (epsF p) - 1)

theorem ev_X (N : ℕ) : ev N X = rt N (epsF p) - 1 := eval₂_X ..

theorem ev_mem (N : ℕ) (F : (ZMod p)[X]) : ev N F ∈ cycTilt p := by
  induction F using Polynomial.induction_on with
  | C a => rw [ev, coe_eval₂RingHom, eval₂_C]; exact zmod_mem _ a
  | add F G hF hG => rw [map_add]; exact add_mem hF hG
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, ev_X]
    exact mul_mem h (sub_mem (root_eps_mem_cycTilt₃ N) (one_mem _))

theorem nrm_ev_X_pos (N : ℕ) : 0 < nrm (ev (p := p) N X) := by
  rw [ev_X, tiltNorm_root_eps_sub_one]
  exact Real.rpow_pos_of_pos q_pos _

theorem nrm_ev_X_lt (N : ℕ) : nrm (ev (p := p) N X) < 1 := by
  rw [ev_X, tiltNorm_root_eps_sub_one]
  have : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have h1 : (0 : ℝ) < p - 1 := by linarith
  have h2 : (0 : ℝ) < p := by linarith
  exact Real.rpow_lt_one q_pos.le q_lt_one (by positivity)

theorem eventually_mem_range {y : Flat p} (h : y ∈ Subring.closure (Set.range fun n => rt n (epsF p))) :
    ∀ᶠ N in Filter.atTop, y ∈ (ev N).range := by
  induction h using Subring.closure_induction with
  | mem x h =>
    obtain ⟨n, rfl⟩ := h
    filter_upwards [Filter.eventually_ge_atTop n] with N hN
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
    exact ⟨(X + 1) ^ p ^ m, by rw [map_pow, map_add, ev_X, map_one, sub_add_cancel, root_add_pow₆]⟩
  | zero => exact .of_forall fun _ => zero_mem _
  | one => exact .of_forall fun _ => one_mem _
  | add x y _ _ hx hy => filter_upwards [hx, hy] with N using add_mem
  | neg x _ hx => filter_upwards [hx] with N using neg_mem
  | mul x y _ _ hx hy => filter_upwards [hx, hy] with N using mul_mem

theorem exists_ev_mul (N : ℕ) {F : (ZMod p)[X]} (ne : F ≠ 0) :
    ∃ i : ℕ, ∃ u ∈ cycTilt p, ∃ v ∈ cycTilt p, u * v = 1 ∧ ev N F = ev N X ^ i * u := by
  obtain ⟨G, e, nd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd F ne 0
  rw [C_0, sub_zero] at e nd
  rw [X_dvd_iff] at nd
  obtain ⟨v, hv, h⟩ := exists_inv_one_sub (ev_mem N (X * -(G.divX * C (G.coeff 0)⁻¹))) (by
    rw [map_mul]
    exact (nrm_mul_le_left ..).trans_lt (nrm_ev_X_lt N))
  refine ⟨_, ev N G, ev_mem N G, ev N (C (G.coeff 0)⁻¹) * v, mul_mem (ev_mem N _) hv, ?_,
    by rw [← map_pow, ← map_mul, ← e]⟩
  rw [← h, ← mul_assoc, ← map_mul, ← map_one (ev N), ← map_sub]
  congr 2
  have h1 : C (G.coeff 0) * C (G.coeff 0)⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ nd, C_1]
  linear_combination h1 - C (G.coeff 0)⁻¹ * G.X_mul_divX_add

theorem exists_ev_eq_mul (N : ℕ) {F G : (ZMod p)[X]} (pos : 0 < nrm (ev N F))
    (le : nrm (ev N G) ≤ nrm (ev N F)) : ∃ y ∈ cycTilt p, ev N G = ev N F * y := by
  by_cases G0 : G = 0
  · exact ⟨0, zero_mem _, by simp [G0]⟩
  have F0 : F ≠ 0 := by
    rintro rfl
    simp [nrm_zero] at pos
  obtain ⟨i, u, hu, v, hv, uv, e⟩ := exists_ev_mul N F0
  obtain ⟨j, u', hu', v', -, uv', e'⟩ := exists_ev_mul N G0
  rw [e, e', nrm_mul, nrm_mul, flat_isUnit_iff.1 (IsUnit.of_mul_eq_one _ uv),
    flat_isUnit_iff.1 (IsUnit.of_mul_eq_one _ uv'), mul_one, mul_one, nrm_pow, nrm_pow,
    pow_le_pow_iff_right_of_lt_one₀ (nrm_ev_X_pos N) (nrm_ev_X_lt N)] at le
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  refine ⟨v * ev N X ^ k * u', mul_mem (mul_mem hv (pow_mem (ev_mem N _) k)) hu', ?_⟩
  rw [e, e']
  linear_combination (-(ev N X ^ i * ev N X ^ k * u')) * uv

end PurityAux

theorem root_mem_cycTilt {x : Flat p} (h : x ∈ cycTilt p) (n : ℕ) : rt n x ∈ cycTilt p := by
  intro η pos
  obtain ⟨y, hy, h⟩ := h _ (pow_pos pos (p ^ n))
  refine ⟨rt n y, ?_, ?_⟩
  · refine (Subring.closure_le (t := (Subring.closure _).comap (rt n))).2 ?_ hy
    rintro _ ⟨m, rfl⟩
    exact Subring.subset_closure ⟨m + n, (root_root m n _).symm⟩
  · rw [← root_pow₂ n (x - y), nrm_pow, map_sub] at h
    exact le_of_pow_le_pow_left₀ (pow_pos (Fact.out : p.Prime).pos n).ne' pos.le h

theorem mem_cycTilt_of_mul {x y : Flat p} (hx : x ∈ cycTilt p) (ne : x ≠ 0) (h : x * y ∈ cycTilt p) :
    y ∈ cycTilt p := by
  refine mem_cycTilt_of_near fun η pos => ?_
  have xpos := nrm_pos ne
  have dpos : 0 < min (nrm x * η) (nrm x / 2) := lt_min (mul_pos xpos pos) (half_pos xpos)
  have dlt : min (nrm x * η) (nrm x / 2) < nrm x := (min_le_right ..).trans_lt (half_lt_self xpos)
  obtain ⟨x', hx', h1⟩ := hx _ dpos
  obtain ⟨z', hz', h2⟩ := h _ dpos
  obtain ⟨N, ⟨F, rfl⟩, G, rfl⟩ := ((eventually_mem_range hx').and (eventually_mem_range hz')).exists
  have e1 : nrm (ev N F) = nrm x := by simpa using nrm_sub_eq (h1.trans_lt dlt)
  have e2 : nrm (ev N G) ≤ nrm x := by
    simpa using nrm_sub_le' (nrm_mul_le_left x y) (h2.trans dlt.le)
  obtain ⟨w, hw, e⟩ := exists_ev_eq_mul N (e1 ▸ xpos) (e1 ▸ e2)
  refine ⟨w, hw, le_of_mul_le_mul_left ?_ xpos⟩
  rw [← nrm_mul, show x * (y - w) = (x * y - ev N G) - (x - ev N F) * w by rw [e]; ring]
  exact (nrm_sub_le' h2 ((nrm_mul_le_left ..).trans h1)).trans (min_le_left ..)

theorem smul_eq_of_mem_cycTilt {g : PadicAbsoluteGaloisGroup₃ p} (hg : g ∈ (chi p).ker) {x : Flat p} (h : x ∈ cycTilt p) :
    g • x = x := by
  rw [← sub_eq_zero, ← nrm_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun η pos => ?_) (nrm_nonneg _)
  obtain ⟨y, hy, h⟩ := h η pos
  have e : flatMap g y = RingHom.id _ y := by
    refine RingHom.eqOn_set_closure ?_ hy
    rintro _ ⟨n, rfl⟩
    change flatMap g (rt n (epsF p)) = rt n (epsF p)
    rw [map_root₂, ← smul_flat_def, smul_epsFlat_eq_iff.2 hg]
  have e' : g • x - x = g • (x - y) - (x - y) := by
    rw [smul_sub, smul_flat_def g y, e]
    simp
  rw [e', zero_add]
  exact nrm_sub_le' (by rwa [nrm_smul]) h

namespace PurityAux

theorem exists_lt_of_prod_lt {s : Multiset (Flat p)} (h : nrm s.prod < 1) : ∃ r ∈ s, nrm r < 1 := by
  induction s using Multiset.induction_on with
  | empty => simp [nrm_one] at h
  | cons r s ih =>
    rcases (nrm_le_one r).eq_or_lt with e | lt
    · rw [Multiset.prod_cons, nrm_mul, e, one_mul] at h
      obtain ⟨t, ht, lt⟩ := ih h
      exact ⟨t, Multiset.mem_cons_of_mem ht, lt⟩
    · exact ⟨r, Multiset.mem_cons_self .., lt⟩

theorem exists_residue (A : Subring (Flat p)) (x : Flat p) : ∃ r, IsIntegral A r ∧ nrm (x - r) < 1 := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff 0 x)
  obtain ⟨F, m, h⟩ := Algebra.IsIntegral.isIntegral (R := ℤ_[p]) a
  let f : ℤ_[p] →+* A :=
    ((ZMod.castHom (dvd_refl p) (Flat p)).codRestrict A (zmod_mem A)).comp PadicInt.toZMod
  have m' := (m.map f).map (algebraMap A (Flat p))
  have e : (PreTilt.coeff 0).comp ((algebraMap A (Flat p)).comp f) =
      (Ideal.Quotient.mk (Ideal.span {(p : PadicAlgClIntegers₃ p)})).comp (algebraMap ℤ_[p] (PadicAlgClIntegers₃ p)) := by
    refine RingHom.ext fun c => ?_
    have hc := PadicInt.sub_zmodRepr_mem c
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hc
    obtain ⟨d, hd⟩ := hc
    have p0 : (p : ModP (PadicAlgClIntegers₃ p) p) = 0 := CharP.cast_eq_zero ..
    rw [sub_eq_iff_eq_add] at hd
    generalize c.zmodRepr = k at hd
    subst hd
    simp only [map_add, map_mul, map_natCast, p0, zero_mul]
  have h0 : PreTilt.coeff 0 (((F.map f).map (algebraMap A (Flat p))).eval x) = 0 := by
    rw [Polynomial.map_map, eval_map, hom_eval₂, e, ← ha, ← hom_eval₂, h, map_zero]
  have lt := (nrm_le_iff_coeff.2 h0).trans_lt (pow_lt_one₀ q_pos.le q_lt_one (by simp))
  rw [(flat_splits m').eval_eq_prod_roots_of_monic m'] at lt
  obtain ⟨_, ht, lt⟩ := exists_lt_of_prod_lt lt
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 ht
  exact ⟨r, ⟨_, m.map f, by rw [← eval_map]; exact (mem_roots m'.ne_zero).1 hr⟩, lt⟩

theorem pow_le_nrm_prod {w : Flat p} (hw : nrm w < 1) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (s : Multiset (Flat p)) (hs : ∀ r ∈ s, δ ≤ nrm (w - r)) (i : ℕ)
    (hi : 1 ≤ nrm ((s.map (X - C ·)).prod.coeff i)) : δ ^ i ≤ nrm (s.map (w - ·)).prod := by
  induction s using Multiset.induction_on generalizing i with
  | empty => simpa [nrm_one] using pow_le_one₀ h0 h1
  | cons r s ih =>
    replace ih := ih fun t ht => hs t (Multiset.mem_cons_of_mem ht)
    rw [Multiset.map_cons, Multiset.prod_cons] at hi ⊢
    generalize (s.map (X - C ·)).prod = G at hi ih
    rw [sub_mul, coeff_sub, coeff_C_mul] at hi
    rw [nrm_mul]
    by_cases h : 1 ≤ nrm (r * G.coeff i)
    · rw [← nrm_neg, neg_sub, nrm_sub_eq (hw.trans_le (h.trans (nrm_mul_le_left ..)))]
      exact (ih i (h.trans (nrm_mul_le_right ..))).trans
        (le_mul_of_one_le_left (nrm_nonneg _) (h.trans (nrm_mul_le_left ..)))
    · have h' : 1 ≤ nrm ((X * G).coeff i) :=
        not_lt.1 fun lt => (nrm_sub_lt lt (not_le.1 h)).not_ge hi
      cases i with
      | zero =>
        rw [coeff_X_mul_zero, nrm_zero] at h'
        exact absurd h' (by norm_num)
      | succ i =>
        rw [coeff_X_mul] at h'
        rw [pow_succ']
        exact mul_le_mul (hs r (Multiset.mem_cons_self ..)) (ih i h') (pow_nonneg h0 i) (nrm_nonneg _)

theorem exists_primitive {w : Flat p} (h : IsAlgebraic (cycTilt p) w) :
    ∃ (P : (cycTilt p)[X]) (i : ℕ), P.coeff i = 1 ∧ aeval w P = 0 := by
  obtain ⟨P, ne, h⟩ := h
  obtain ⟨i, hi, max⟩ := P.support.exists_max_image (fun j => nrm (P.coeff j : Flat p))
    (support_nonempty.2 ne)
  have c0 : P.coeff i ≠ 0 := mem_support_iff.1 hi
  have c0' : (P.coeff i : Flat p) ≠ 0 := fun e => c0 (Subtype.ext e)
  obtain ⟨Q, e⟩ : C (P.coeff i) ∣ P := by
    refine (C_dvd_iff_dvd_coeff _ _).2 fun j => ?_
    by_cases hj : j ∈ P.support
    · obtain ⟨d, hd⟩ := flat_dvd_iff.2 (max j hj)
      exact ⟨⟨d, mem_cycTilt_of_mul (P.coeff i).2 c0' (hd ▸ (P.coeff j).2)⟩, Subtype.ext hd⟩
    · rw [notMem_support_iff.1 hj]
      exact dvd_zero _
  refine ⟨Q, i, mul_left_cancel₀ c0 (by rw [← coeff_C_mul, ← e, mul_one]), ?_⟩
  have := congrArg (aeval w) e
  rw [h, map_mul, aeval_C] at this
  exact (mul_eq_zero.1 this.symm).resolve_left c0'

theorem exists_near_of_isAlgebraic {w : Flat p} (h : IsAlgebraic (cycTilt p) w) (lt : nrm w < 1)
    {η : ℝ} (pos : 0 < η) : ∃ y, IsIntegral (cycTilt p) y ∧ nrm (w - y) ≤ η := by
  obtain ⟨P, i, hi, h⟩ := exists_primitive h
  by_contra! far
  have dpos : 0 < min η 1 := lt_min pos one_pos
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (pow_pos dpos i) lt
  have ile : i ≤ P.natDegree := le_natDegree_of_ne_zero (hi ▸ one_ne_zero)
  have m : (X ^ (n + P.natDegree + 1) + P).Monic :=
    monic_X_pow_add (degree_le_natDegree.trans_lt (by exact_mod_cast (by omega)))
  have m' := m.map (algebraMap (cycTilt p) (Flat p))
  have := pow_le_nrm_prod lt dpos.le (min_le_right ..) _ (fun r hr => (min_le_left ..).trans
    (far r ⟨_, m, by rw [← eval_map]; exact (mem_roots m'.ne_zero).1 hr⟩).le) i (by
      rw [← (flat_splits m').eq_prod_roots_of_monic m', coeff_map, coeff_add, coeff_X_pow,
        if_neg (by omega), hi, zero_add, map_one, nrm_one])
  rw [← (flat_splits m').eval_eq_prod_roots_of_monic m', eval_map_algebraMap, map_add, h, add_zero,
    map_pow, aeval_X, nrm_pow] at this
  exact (this.trans (pow_le_pow_of_le_one (nrm_nonneg w) lt.le (by omega))).not_gt hn

theorem saturated_algebraicClosure :
    Saturated (Subalgebra.algebraicClosure (cycTilt p) (Flat p)).toSubring where
  int _ h :=
    IsIntegral.trans_isAlgebraic (cycTilt p) (S := Subalgebra.algebraicClosure (cycTilt p) (Flat p)) h
  div _ _ hx ne h := IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero ne) hx h
  eps := isAlgebraic_algebraMap (⟨_, root_eps_mem_cycTilt₃ 1⟩ : cycTilt p)

end PurityAux

theorem exists_isIntegral_near (x : Flat p) {η : ℝ} (pos : 0 < η) :
    ∃ y, IsIntegral (cycTilt p) y ∧ nrm (x - y) ≤ η := by
  obtain ⟨r, hr, lt⟩ := exists_residue (cycTilt p) x
  obtain ⟨w, hw, h⟩ := saturated_algebraicClosure.exists_near (x - r) (lt_min pos one_half_pos)
  have wlt : nrm w < 1 := by
    have := nrm_sub_lt lt (h.trans_lt ((min_le_right ..).trans_lt one_half_lt_one))
    rwa [sub_sub_cancel] at this
  obtain ⟨y, hy, h'⟩ := exists_near_of_isAlgebraic hw wlt pos
  refine ⟨r + y, hr.add hy, ?_⟩
  rw [show x - (r + y) = (x - r - w) + (w - y) by ring]
  exact nrm_add_le' (h.trans (min_le_left ..)) h'

end DeRhamLocal
