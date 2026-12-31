import Gln.GaussianModel.Varieties.Heart.Toric.Depth

noncomputable section
namespace GaussianVarieties.Heart
open CategoryTheory RamanujanBound GaussianCohomology Jets Submodule Matrix
variable {R : Type} [Ring R] [Algebra Qbar R] {r c : ℕ} {tw : ℕ → ℤ}

section
variable {A σ : Type} [Ring A] [Fintype σ] [DecidableEq σ] {s : Scale A σ}

def Splits (L : Cx s tw) (c : ℕ) : Prop := ∀ j, ∃ h : ∀ p, Matrix (L.V p) (L.V (p + 1)) A, (∀ p, s.Maps (tw p) (tw (p + 1) + c) (h p)) ∧
  ∀ p, L.d p * h p + h (p + 1) * L.d (p + 1) = s.pow (L.V (p + 1)) j c

omit [Fintype σ] [DecidableEq σ] in
theorem exists_homotopy {V : ℕ → Idx} {n} (d : ∀ p, Matrix (V (p + 1)) (V p) A) (maps : ∀ p, s.Maps 0 1 (d p)) (dd : ∀ p, d (p + 1) * d p = 0) (le : ∀ p, V p → p < n + 2)
    (column : ∀ p {w}, (∀ i, w i ∈ s.deg c) → d (p + 1) *ᵥ w = 0 → ∃ u, (∀ j, u j ∈ s.deg (c - 1)) ∧ d p *ᵥ u = w) (j q) :
    ∃ k : ∀ p, Matrix (V p) (V (p + 1)) A, (∀ p, s.Maps 1 c (k p)) ∧ ∀ p, n + 1 ≤ p + q → d p * k p + k (p + 1) * d (p + 1) = s.pow (V (p + 1)) j c := by
  induction q with
  | zero => exact ⟨0, fun _ _ _ => zero_mem _, fun p l => funext fun i => absurd (le _ i) (by omega)⟩
  | succ q ih =>
    obtain ⟨k, m, e⟩ := ih
    obtain ⟨t, ht⟩ : ∃ t, n - q = t := ⟨_, rfl⟩
    obtain ⟨x, hx⟩ : ∃ x, s.pow (V (t + 1)) j c - k (t + 1) * d (t + 1) = x := ⟨_, rfl⟩
    have deg : s.Maps 1 (1 + c) x := hx ▸ (s.maps_pow j rfl).sub ((m _).mul (maps _).cast)
    have z : d (t + 1) * x = 0 := by rw [← hx, Matrix.mul_sub, ← Scale.pow_comm, ← e _ (by omega), Matrix.add_mul, Matrix.mul_assoc (k _), dd]; simp [Matrix.mul_assoc]
    choose u m' e' using fun i => column t (w := (x · i)) (fun a => by simpa using deg a i) (funext (congrFun₂ z · i))
    refine ⟨Function.update k t (of u)ᵀ, fun p => ?_, fun p l => ?_⟩ <;> obtain rfl | n := eq_or_ne p t
    · simpa [Scale.Maps] using fun a i => m' i a
    · simpa [n] using m p
    · simpa [← eq_sub_iff_add_eq, hx] using show d p * (of u)ᵀ = x from Matrix.ext fun a i => congrFun (e' i) a
    · simpa [n, show p + 1 ≠ t by omega] using e p (by omega)

theorem Splits.exists_right {L : Cx s tw} (split : Splits L c) :
    ∃ (V : Idx) (d : Matrix (L.V 0) V A) (m : _) (z : _), Splits (s := s) (tw := (·.casesOn (tw 0 + c) tw)) ⟨(·.casesOn V L.V), (·.casesOn d L.d), m, z⟩ c := by
  choose h m e using split
  have z j : L.d 0 * (s.pow _ j c - h j 0 * L.d 0) = 0 := by
    rw [Matrix.mul_sub, ← s.pow_comm, ← e j 0, Matrix.add_mul, Matrix.mul_assoc (h j _), L.d_d]; simp [Matrix.mul_assoc]
  refine ⟨⟨σ × L.V 0⟩, of fun a (b : σ × L.V 0) => (s.pow (L.V 0) b.1 c - h b.1 0 * L.d 0) a b.2,
    (·.casesOn (fun a b => (s.maps_pow b.1 rfl).sub ((m _ 0).mul (L.maps 0).cast) a b.2) L.maps), (·.casesOn (Matrix.ext fun a b => congrFun₂ (z b.1) a b.2) L.d_d),
    fun j => ⟨(·.casesOn (of fun b a => if b = (j, a) then 1 else 0) (h j)), (·.casesOn (fun b a => ?_) (m j)), (·.casesOn ?_ (e j))⟩⟩
  · change ite .. ∈ s.deg (tw 0 + c - (tw 0 + c))
    rw [sub_self]; split; exacts [s.one_mem, zero_mem _]
  · exact add_eq_of_eq_sub (Matrix.ext fun a b => (Finset.sum_eq_single (j, b) (fun _ _ n => mul_eq_zero_of_right _ (ite_eq_right n)) (by simp)).trans
      ((congrArg _ (ite_eq_left rfl)).trans (mul_one _)))
end

namespace Graded
variable [Norm R] [Neumann R] {M : Graded R r} {p top : ℤ}

structure Linear (M : Graded R r) (p top : ℤ) : Prop where
  projective : Module.Projective R M.V
  finite (a : ℤ) : Module.Finite R (M.P.deg a)
  zero : ∀ a < p, M.P.deg a = ⊥
  whole : ∀ a ≤ top, ∃ n : ℤ, rdim R (M.P.deg a) = n
  exact : ∀ g, p ≤ g → g < top → Exact M.P g

theorem free_low {ι : Type} {a} (l : a < p) : (free R r ι (-p)).P.deg a = ⊥ := eq_bot_iff.2 fun _ m => funext fun i => line_neg (m i trivial) (by omega)

theorem whole_line (a) : ∃ n : ℕ, rdim R ((freeRankOneAxial R r).deg a) = n := by
  have : Fintype {m : Fin (r + 1) →₀ ℕ | m.degree = a} :=
    Set.Finite.fintype ((Finsupp.finite_of_degree_le a.toNat).subset fun m (h : (m.degree : ℤ) = a) => show m.degree ≤ a.toNat by omega)
  rw [line_deg, Set.image_eq_range]
  exact ⟨this.card, (realModuleDim_congr (Module.Basis.span (ι := {m : Fin (r + 1) →₀ ℕ | m.degree = a}) ((mono R).linearIndependent.comp _ Subtype.val_injective)).equivFun).trans
    (by rw [realModuleDim_pi]; simp)⟩

variable (M p top) in
theorem exists_minimal : ∃ (n : ℕ) (f : free R r (Fin n) (-p) ⟶ M), M.Linear p top →
    (top < p ∨ M.P.deg p = ⊥ → n = 0) ∧ (ker f).Linear (p + 1) top ∧ ∀ a ≤ top, M.P.deg a ≤ ((free R r (Fin n) (-p)).P.deg a).map (lin f) := by
  by_cases h : M.Linear p top
  swap; exact ⟨0, 0, (absurd · h)⟩
  have := h.1; have := h.2
  obtain ⟨n, v, mem, inj, small, span⟩ : ∃ (n : ℕ) (v : Fin n → M.V), (∀ i, v i ∈ M.P.deg p) ∧ LinearIndependent R v ∧ (top < p → n = 0) ∧ (p ≤ top → M.P.deg p ≤ span R (.range v)) := by
    obtain l | l := lt_or_ge top p
    · exact ⟨0, 0, nofun, linearIndependent_empty_type, fun _ => rfl, (absurd · l.not_ge)⟩
    obtain ⟨n, e⟩ := h.whole p l
    lift n to ℕ using by exact_mod_cast e ▸ realModuleDim_nonneg
    let b := Module.Basis.ofEquivFun (nonempty_equiv_of_realDim_eq (R := R) (M := M.P.deg p) (N := Fin n → R) (by simpa)).some
    exact ⟨n, (M.P.deg p).subtype ∘ b, fun i => (b i).2, b.linearIndependent.map' _ (by simp), by omega, fun _ => by rw [Set.range_comp, ← map_span]; simp⟩
  let f := fromFree (a := -p) v (by simpa)
  have F := regular_free (R := R) (r := r) (ι := Fin n) (add_neg_cancel p).ge
  have := F.2
  have onto a (l : a ≤ top) : M.P.deg a ≤ ((free R r (Fin n) (-p)).P.deg a).map (lin f) := (lt_or_ge a p).elim (fun k => by simp [h.zero a k]) fun k =>
    onto_of_exact f ((span (by omega)).trans (span_le.2 (Set.range_subset_iff.2 fun i => ⟨_, single_mem i, fromFree_single ..⟩))) k fun g l _ => h.exact g l (by omega)
  refine ⟨n, f, fun _ => ⟨(·.elim small fun z => by_contra fun k => 
    have := nontrivial_of_ne (1 : R) 0 fun e => by simpa using congr(‖$e‖)
    inj.ne_zero ⟨0, by omega⟩ (z.le (mem _))),
    ⟨F.1, fun a => finite_inf_ker _ (lin f), fun a l => eq_bot_iff.2 ?_, fun a l => ?_, fun g _ _ => ?_⟩, onto⟩⟩
  · obtain l | rfl := (Int.le_of_lt_add_one l).lt_or_eq
    · exact inf_le_left.trans (free_low l).le
    rintro w ⟨m, z⟩
    choose c e using fun i => line_zero (f := w i) (by simpa using m i trivial)
    obtain rfl := funext e
    exact funext fun i => show _ = (0 : Toric R r) by simp [Fintype.linearIndependent_iff.1 inj c ((fromFree_const ..).symm.trans z) i]
  · obtain ⟨k, e⟩ := h.whole a l
    obtain ⟨m, e'⟩ := whole_line (R := R) (r := r) (a + -p)
    have s := realModuleDim_inf_ker_add_map (lin f) ((free R r (Fin n) (-p)).P.deg a)
    rw [← (onto a l).antisymm (map_le_iff_le_comap.2 fun _ => lin_mem f), e] at s
    exact ⟨n * m - k, (eq_sub_of_add_eq (s.trans (Marked.rdim_submodule_pi_eq_sum _))).trans (by simp [← e'])⟩
  · simpa using Exact.ker (g := g - 1) (isHom f) (F.3 _ (by omega)) (h.exact _ (by omega) (by omega)) (onto _ (by omega))

variable (M top)

def syz : ℕ → Graded R r
  | 0 => M
  | p + 1 => ker (exists_minimal (syz p) p top).choose_spec.choose

abbrev rank (p : ℕ) := (exists_minimal (M.syz top p) p top).choose

def cover (p : ℕ) : free R r (Fin (M.rank top p)) (-p) ⟶ M.syz top p := (exists_minimal (M.syz top p) p top).choose_spec.choose

theorem exists_diff (p : ℕ) : ∃ d : Matrix (Fin (M.rank top (p + 1))) (Fin (M.rank top p)) (Toric R r), (toric R r).Maps 0 1 d ∧ ∀ v, v ᵥ* d = lin (M.cover top (p + 1)) v :=
  have ⟨d, m, e⟩ := exists_matrix (M.cover top (p + 1) ≫ fromKer (M.cover top p))
  ⟨d, m.cast, fun v => congr(lin $e v)⟩

variable {M top}

theorem Linear.syz (h : M.Linear 0 top) : ∀ p : ℕ, (M.syz top p).Linear p top
  | 0 => h
  | p + 1 => ((exists_minimal ..).choose_spec.choose_spec (h.syz p)).2.1

theorem Linear.onto (h : M.Linear 0 top) (p : ℕ) {a} (l : a ≤ top) (b) (k : b ≤ a) :
    (M.syz top p).P.deg b ≤ ((free R r _ (-p)).P.deg b).map (lin (M.cover top p)) := ((exists_minimal ..).choose_spec.choose_spec (h.syz p)).2.2 b (k.trans l)

theorem Linear.rank_eq_zero (h : M.Linear 0 top) {p} (l : r + 2 ≤ p) : M.rank top p = 0 := by
  have deep (p) : ∀ a ≤ top, (M.syz top p).Depth 1 p a := by
    induction p with
    | zero => exact fun _ _ => nofun
    | succ p ih => exact fun a l => (ih _ (by omega)).ker depth_free (M.cover top p) (h.onto p l)
  refine ((exists_minimal ..).choose_spec.choose_spec (h.syz p)).1 ((lt_or_ge top p).imp id fun k => eq_bot_iff.2 ?_)
  obtain _ | p := p
  · omega
  refine le_trans (inf_le_inf_right _ ?_) ((((deep p _ k).mono (by omega)).pure le_rfl (M.cover top p) (h.onto p k)).trans (multiples_le.2 fun j _ v m => ?_))
  · exact ((regular_free (add_neg_cancel (p : ℤ)).ge).3 p le_rfl).generated.trans (iSup_le fun j => le_iSup_of_le ⟨j, j.2⟩ (by simp))
  · exact (congrArg _ (((h.syz (p + 1)).zero _ (by omega)).le m)).trans (map_zero _)

theorem Linear.exists_complex_of_regular_interval (h : M.Linear 0 top) (long : (r + 1) * (c + r + 1) + 2 ≤ top)
    (deep : ∀ p ≤ r, ∀ k : ℤ, k ≤ r + 1 → M.Depth (c + r + 1) (r + 1) (-c - p + k * (c + r + 1 : ℕ))) :
    ∃ (L : Cx (toric R r) fun p => -1 - min p (r + 2)) (f : free R r (L.V 0) 0 ⟶ M), Splits L c ∧ (∀ p ≥ r + 2, IsEmpty (L.V p)) ∧
      ∀ a ≤ top, M.P.deg a ≤ ((free R r _ 0).P.deg a).map (lin f) ∧
        (ker f).P.deg a = (rows _ ((freeRankOneAxial R r).deg (a + -1))).map ((L.d 0).vecMulLinear.restrictScalars R) := by
  choose d maps val using M.exists_diff top
  have le {p} (i : Fin (M.rank top p)) : p < r + 2 := not_le.1 fun l => i.pos.ne' (h.rank_eq_zero l)
  have dd p : d (p + 1) * d p = 0 := funext fun i => (val ..).trans <| by
    rw [show d (p + 1) i = _ from (single_one_vecMul ..).symm.trans (val ..)]
    exact (lin_mem (M.cover top (p + 2)) (single_mem (b := p + 2) i)).2
  replace deep (q) (l : q ≤ r) (p) : ∀ k : ℤ, k ≤ r + 1 → (M.syz top p).Depth (c + r + 1) (r + 1) (-c - q + k * (c + r + 1 : ℕ)) := by
    induction p with
    | zero => exact deep q l
    | succ p ih => exact fun k l => .mono (Depth.ker (by convert ih (k - 1) (by omega) using 1; ring) depth_free (M.cover top p) (h.onto p (by push_cast; nlinarith))) (r + 1).le_succ
  have column (p) {w} (m : ∀ i, w i ∈ (freeRankOneAxial R r).deg c) (z : d (p + 1) *ᵥ w = 0) : ∃ u, (∀ j, u j ∈ (freeRankOneAxial R r).deg (c - 1)) ∧ d p *ᵥ u = w := by
    obtain l | l := lt_or_ge r p
    · exact ⟨0, by simp, funext fun i => absurd (le i) (by omega)⟩
    have k : (r + 1) * (c + r : ℕ) - c + p + 1 ≤ top := by push_cast; linarith
    refine exists_column (c := c + r) (maps p) (by simp) m fun v m b => ?_
    replace m : v ∈ (free R r _ (-(p + 1 : ℕ))).P.deg ((r + 1) * (c + r : ℕ) - c + p + 1) := fun i t =>
      (congrArg (freeRankOneAxial R r).deg (by omega)).le (m i t)
    obtain ⟨u, n, e⟩ := multiples_onto (M.cover top (p + 1)) (h.onto _ k _ (by omega)) (Depth.pure (by convert deep (r - p) (by simp) p _ le_rfl using 1; push_cast [l]; ring)
      le_rfl (M.cover top p) (h.onto p k) ⟨multiples_free.ge ⟨(lin_mem (M.cover top (p + 1)) m).1, val p v ▸ b⟩, (lin_mem (M.cover top (p + 1)) m).2⟩)
    obtain ⟨y, -, e⟩ := h.onto (p + 2) k _ le_rfl ⟨sub_mem m (multiples_le_deg n), (map_sub ..).trans (sub_eq_zero.2 e.symm)⟩
    rw [← add_eq_of_eq_sub ((val ..).trans e), add_dotProduct, ← dotProduct_mulVec, z, dotProduct_zero, zero_add]
    refine multiples_le (B := (box ..).comap ((Fintype.linearCombination (Toric R r) w).restrictScalars R)) |>.2 (fun j l v _ => ?_) n
    change ∑ i, _ * w i ∈ box ..
    refine sum_mem fun i _ => (box_eq ..).ge (mem_iSup_of_mem j (mem_iSup_of_mem l ⟨v i * w i, ?_⟩))
    rw [line_pow, ← mul_assoc, ← line_pow]
    exact congrArg (· * w i) (lin_pow (M := free R r _ _) (N := (line R r).twist _) (homMk (.proj i) (· i trivial) fun _ _ => rfl) j v).symm
  refine ⟨⟨fun p => ⟨Fin (M.rank top p)⟩, d, fun p i => have := le i; (maps p).cast (by omega) i, dd⟩, M.cover top 0, fun j => ?_, fun p l => ⟨fun i => (le i).not_ge l⟩,
    fun a l => ⟨h.onto 0 l a le_rfl, ?_⟩⟩
  · obtain ⟨k, m, e⟩ := exists_homotopy (V := fun p => ⟨Fin (M.rank top p)⟩) (n := r) d maps dd (fun _ => le) column j (r + 1)
    exact ⟨k, fun p a i => have := le i; (m p).cast (by dsimp only; omega) a i, fun p => e p (by omega)⟩
  · rw [show (d 0).vecMulLinear.restrictScalars R = lin (M.cover top 1) from LinearMap.ext (val 0)]
    exact (h.onto 1 l a le_rfl).antisymm (map_le_iff_le_comap.2 fun _ => lin_mem (M.cover top 1))

end Graded
end GaussianVarieties.Heart
