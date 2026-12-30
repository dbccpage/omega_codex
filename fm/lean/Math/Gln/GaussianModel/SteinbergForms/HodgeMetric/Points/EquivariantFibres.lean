import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.PairOrbit
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.Approximations

noncomputable section

namespace SteinbergForms.Cover.Points

open NumberField Filter Topology MeasureTheory Set
open Matrix.SpecialLinearGroup (transvection transvection_coe transvection_inv toGL)
open scoped MatrixGroups

variable [Base] {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B] {p : ℕ} [Fact p.Prime] (P : SplitPrime B p)

abbrev Pos := P.G × SL(n, ℚ_[p])

def levi (a b : ℚ_[p]) : Mat ℚ_[p] := .diagonal (Fin.cons a fun _ => b)

def Twin (z z' : Pos P) : Prop :=
  ∃ δ : Bˣ, (∀ (L : Type) [NontriviallyNormedField L] (t : Split B P.Scal L), t.Central (z'.1.1⁻¹ * P.unitAddr δ * z.1.1)) ∧
    ∃ a b, ‖a‖ = ‖b‖ ∧ ((toGL z'.2)⁻¹ * P.unitMat δ * toGL z.2).1 = levi a b

structure Fibres (R : Set (Pos P × Pos P)) : Prop where
  trans : ∃ S ∈ ae (volume : Measure (Pos P)), ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, (x, y) ∈ R → (y, z) ∈ R → (x, z) ∈ R
  left (γ δ) {x y} : (x, y) ∈ R → (P.diag γ * x, P.diag δ * y) ∈ R
  right (g) {x y} : (x, y) ∈ R → (x * (g, 1), y * (g, 1)) ∈ R
  levi {i j : Fin n} (h : i ≠ j) (t) {x y} : i ≠ 0 → j ≠ 0 → (x, y) ∈ R → (x * (1, transvection h t), y * (1, transvection h t)) ∈ R
  closed : IsClosed R
  ne : R ≠ univ

def conj (δ : Bˣ) : Pos P →* Pos P where
  toFun z := (G.conj (P.unitAddr δ) z.1, ⟨(P.unitMat δ * toGL z.2 * (P.unitMat δ)⁻¹).1, (Matrix.det_units_conj ..).trans z.2.2⟩)
  map_one' := Prod.ext (map_one _) (Subtype.ext (by simp only [Prod.snd_one, map_one, mul_one, mul_inv_cancel]; rfl))
  map_mul' x y := Prod.ext (map_mul ..) (Subtype.ext (congrArg Units.val (map_mul ((MulAut.conj (P.unitMat δ)).toMonoidHom.comp toGL) x.2 y.2) :))

@[simp] theorem conj_fst (δ z) : (conj P δ z).1.1 = P.unitAddr δ * z.1.1 * (P.unitAddr δ)⁻¹ := rfl

@[simp] theorem conj_snd (δ z) : toGL (conj P δ z).2 = P.unitMat δ * toGL z.2 * (P.unitMat δ)⁻¹ := Units.ext rfl

variable {P} in
theorem pos_ext {x y : Pos P} (h : x.1.1 = y.1.1) (k : toGL x.2 = toGL y.2) : x = y :=
  Prod.ext (Subtype.ext h) (Matrix.SpecialLinearGroup.toGL_injective k)

theorem conj_conj (δ δ' z) : conj P δ (conj P δ' z) = conj P (δ * δ') z := pos_ext (by simp [mul_assoc]) (by simp [mul_assoc])

@[simp] theorem conj_one (z) : conj P 1 z = z := pos_ext (by simp) (by simp)

@[simp] theorem toGL_toSL (γ) : toGL (P.toSL γ) = P.unitMat γ := Units.ext rfl

theorem val_toG (γ) : (P.toG γ).1 = P.unitAddr γ := rfl

@[fun_prop] theorem continuous_conj (δ) : Continuous (conj P δ) :=
  .prodMk (continuous_induced_rng.2 (show Continuous fun z : Pos P => P.unitAddr δ * z.1.1 * (P.unitAddr δ)⁻¹ by fun_prop))
    (continuous_induced_rng.2 ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).mul continuous_const))

theorem tendsto_ae (e : Pos P ≃ₜ* Pos P) : Tendsto e (ae volume) (ae volume) :=
  Measure.QuasiMeasurePreserving.tendsto_ae ⟨e.continuous.measurable, Measure.absolutelyContinuous_isHaarMeasure ..⟩

theorem tendsto_conj (δ c) : Tendsto (conj P δ · * c) (ae volume) (ae volume) := (measurePreserving_mul_right volume c).quasiMeasurePreserving.tendsto_ae.comp <|
  tendsto_ae P ⟨⟨⟨conj P δ, conj P δ⁻¹, fun _ => by simp [conj_conj], fun _ => by simp [conj_conj]⟩, map_mul _⟩, continuous_conj .., continuous_conj ..⟩

theorem exists_levi {a : Mat ℚ_[p]} {C : ℝ}
    (b : ∀ {i j : Fin n} (h : i ≠ j) (t : ℚ_[p]), i ≠ 0 → j ≠ 0 → ∀ k l, ‖((transvection h t)⁻¹.1 * a * (transvection h t).1) k l‖ ≤ C) :
    ∃ x y, a = levi x y := by
  have c {i j : Fin n} (h : i ≠ j) (u : i ≠ 0) (v : j ≠ 0) : Commute (Matrix.single i j 1) a := by
    ext k l
    by_contra o
    have q := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm o))
    obtain ⟨t, w⟩ := NormedField.exists_lt_norm ℚ_[p] ((C + C) / ‖(a * Matrix.single i j (1 : ℚ_[p])) k l - (Matrix.single i j (1 : ℚ_[p]) * a) k l‖)
    refine ((div_lt_iff₀ q).1 w).not_ge (le_trans (le_of_eq ?_) (norm_sub_le_of_le (b h (t / 2) u v k l) (b h (-(t / 2)) u v k l)))
    have e (t : ℚ_[p]) : (transvection h t).1 = 1 + t • Matrix.single i j (1 : ℚ_[p]) := by simp [transvection_coe]
    simp only [← norm_mul, transvection_inv, e, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    congr 1; ring
  have := Fin.nontrivial_iff_two_le.2 two_le_m
  have d {i j : Fin m} (h : i ≠ j) := c (i := i.succ) (j := j.succ) (by simpa) (by simp) (by simp)
  obtain ⟨o⟩ : Nonempty (Fin m) := inferInstance
  refine ⟨a 0 0, a o.succ o.succ, Matrix.ext fun i j => ?_⟩
  obtain rfl | h := eq_or_ne i j
  · cases i using Fin.cases with
    | zero => simp [levi]
    | succ i => obtain rfl | h := eq_or_ne i o; exacts [by simp [levi], by simpa [levi] using Matrix.diag_eq_of_commute_single (d h)]
  rw [levi, Matrix.diagonal_apply_ne _ h]
  cases i using Fin.cases with
  | succ i => exact (exists_ne i).elim fun _ k => Matrix.row_eq_zero_of_commute_single (d k) h.symm
  | zero =>
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 h.symm
    exact (exists_ne j).elim fun _ k => Matrix.col_eq_zero_of_commute_single (d k.symm) h

variable {P} {R : Set (Pos P × Pos P)} {s : Split B P.Scal ℂ} {δ δ' : Bˣ} {c c' : Pos P}

variable (R s) in
structure Graph (δ : Bˣ) (c : Pos P) : Prop where
  mem (z) : (z, conj P δ z * c) ∈ R
  central : s.Central (c.1.1⁻¹ * P.unitAddr δ)

variable (R s) in
def comps : Set (GL (Fin n) ℚ_[p]) := {h | ∃ δ c, Graph R s δ c ∧ (toGL c.2)⁻¹ * P.unitMat δ = h}

theorem central_unitAddr {L : Type} [NontriviallyNormedField L] {s : Split B P.Scal L} (h : s.Central (P.unitAddr δ)) :
    ∃ a, δ.1 = algebraMap F B a :=
  (Algebra.IsCentral.mem_center_iff F).1 (Subalgebra.mem_center_iff.2 fun b => ((s.factor P.toSL).commute h b).symm)

namespace Fibres

variable (r : Fibres P R)
include r

theorem invariant {L : Type} [NontriviallyNormedField L] (t : Split B P.Scal L) : Orbits.Invariant P.diag (t.factor P.toSL).1 R :=
  ⟨r.closed, r.left, fun _ => r.right _⟩

theorem graph {z} (m : (z, conj P δ z * c) ∈ R) (h : s.Central (c.1.1⁻¹ * P.unitAddr δ)) : Graph R s δ c := by
  refine ⟨fun w => by_contra fun o => ?_, h⟩
  obtain ⟨x, _, ⟨γ, rfl⟩, k⟩ := Orbits.exists_horo (d := P.diag) (s.factor P.toSL).1 (DirectFactor.mixing _ _)
    (r.closed.isOpen_compl.preimage (f := fun z => (z, conj P δ z * c)) (by fun_prop)) ⟨w, o⟩ z
  have := (r.invariant s).right (Orbits.horo x) ((r.invariant s).left γ (MulAut.conjNormal δ γ) m)
  refine k (mem_preimage.2 (mem_of_eq_of_mem (congrArg (Prod.mk _) (pos_ext ?_ (by simp [mul_assoc]))) this))
  have := congr((P.unitAddr δ)⁻¹ * c.1.1 * $((Split.central_iff.1 h (Orbits.horo x)).eq) * (P.unitAddr δ)⁻¹ * c.1.1)
  simpa [mul_assoc, val_toG] using this

theorem mul_mem {h k} : h ∈ comps R s → k ∈ comps R s → h * k ∈ comps R s := by
  rintro ⟨δ, c, g, rfl⟩ ⟨δ', c', g', rfl⟩
  obtain ⟨S, a, l⟩ := r.trans
  obtain ⟨z, u, v, w⟩ := (Eventually.and a ((tendsto_conj P δ' c').eventually (Eventually.and a (tendsto_conj P δ c a)))).exists
  refine ⟨δ * δ', conj P δ c' * c, r.graph (z := z) ?_ (Split.central_iff.2 fun u => ?_), by simp [mul_assoc]⟩
  · simpa only [map_mul, conj_conj, mul_assoc] using l _ u _ v _ w (g'.mem z) (g.mem _)
  · simpa [mul_assoc] using (Split.central_iff.1 g.central u).mul_left (Split.central_iff.1 g'.central u)

theorem conj_mem {i j : Fin n} (d : i ≠ j) (t : ℚ_[p]) (u : i ≠ 0) (v : j ≠ 0) {h} :
    h ∈ comps R s → (toGL (transvection d t))⁻¹ * h * toGL (transvection d t) ∈ comps R s := by
  rintro ⟨δ, c, g, rfl⟩
  let l : Pos P := (1, transvection d t)
  refine ⟨δ, (conj P δ l)⁻¹ * c * l, r.graph (z := l) ?_ (by simpa [l] using g.central), by simp [l, mul_assoc]⟩
  simpa [mul_assoc] using (r.levi d t u v (g.mem 1) : (1 * l, conj P δ 1 * c * l) ∈ R)

theorem exists_compact (s : Split B P.Scal ℂ) : ∃ V : Set (GL (Fin n) ℚ_[p]), IsCompact V ∧ ∀ h ∈ comps R s, ∃ k ∈ V, ∃ a : ℚ_[p], h.1 = a • k.1 := by
  obtain ⟨V, v, co⟩ := IsLattice.cocompact (d := P.diag)
  obtain ⟨T, f, t⟩ := P.pairs s (r.invariant s) r.ne ((isCompact_singleton (x := 1)).prod v)
  refine ⟨_, (((v.image continuous_snd).image Matrix.SpecialLinearGroup.continuous_toGL).inv).mul (f.image P.unitMat).isCompact, ?_⟩
  rintro _ ⟨δ, c, g, rfl⟩
  obtain ⟨γ, k⟩ := co c
  have m : (1, P.diag γ * c) ∈ R := by simpa only [map_one, one_mul] using r.left 1 γ (g.mem 1)
  obtain ⟨δ', d, e⟩ := t (1, P.diag γ * c) ⟨⟨rfl, k⟩, m⟩
  obtain ⟨a, e⟩ := central_unitAddr (s := s) (δ := δ'⁻¹ * γ.1 * δ) <| Split.central_iff.2 fun u => by
    simpa [mul_assoc, val_toG] using (Split.central_iff.1 (e ℂ s fun _ => r.right _ m) u).inv_left.mul_left (Split.central_iff.1 g.central u)
  refine ⟨_, mul_mem_mul (inv_mem_inv.2 ⟨_, ⟨_, k, rfl⟩, rfl⟩) ⟨_, d, rfl⟩, P.emb a, ?_⟩
  rw [Algebra.smul_def, Algebra.commutes, ← P.mat_algebraMap, ← e, ← P.val_unitMat, ← Units.val_mul]
  exact congrArg _ (by simp [mul_assoc])

theorem bounded (s : Split B P.Scal ℂ) : ∃ C : ℝ, ∀ h ∈ comps R s, ∀ i j, ‖h.1 i j‖ ^ n ≤ C * ‖h.1.det‖ := by
  obtain ⟨V, v, e⟩ := r.exists_compact s
  obtain ⟨C, b⟩ := (isCompact_iUnion fun x : Fin n × Fin n => v.image (((Units.continuous_val.matrix_elem x.1 x.2).norm.fun_pow n).div₀
    Units.continuous_val.matrix_det.norm fun q : GL (Fin n) ℚ_[p] => norm_ne_zero_iff.2 q.det_ne_zero)).bddAbove
  refine ⟨C, fun h m i j => ?_⟩
  obtain ⟨k, m, a, e⟩ := e h m
  rw [e, Matrix.det_smul, Matrix.smul_apply, norm_smul, mul_pow, norm_mul, norm_pow, Fintype.card_fin, mul_left_comm]
  gcongr
  exact (div_le_iff₀ (norm_pos_iff.2 k.det_ne_zero)).1 (b (mem_iUnion.2 ⟨(i, j), k, m, rfl⟩))

theorem eq_levi {h} (k : h ∈ comps R s) : ∃ a b, ‖a‖ = ‖b‖ ∧ h.1 = Points.levi a b := by
  obtain ⟨C, c⟩ := r.bounded s
  obtain ⟨a, b, e⟩ := exists_levi (a := h.1) (C := max 1 (C * ‖h.1.det‖)) fun d t u v i j => le_max_iff.2 <| (le_total _ 1).imp_right fun l =>
    (le_self_pow₀ l (Nat.succ_ne_zero m)).trans ((c _ (r.conj_mem d t u v k) i j).trans_eq (by rw [Units.val_mul, Units.val_mul, Matrix.det_units_conj']))
  have w (N : ℕ) : h ^ (N + 1) ∈ comps R s := by
    induction N with
    | zero => simpa
    | succ N i => exact pow_succ h _ ▸ r.mul_mem i k
  have d := norm_pos_iff.2 h.det_ne_zero
  have l (i) : ‖(Fin.cons a fun _ => b : Fin n → ℚ_[p]) i‖ ^ n ≤ ‖h.1.det‖ := not_lt.1 fun o => by
    obtain ⟨N, q⟩ := (((tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div d).2 o)).comp (tendsto_add_atTop_nat 1)).eventually_gt_atTop C).exists
    have := c _ (w N) i i
    rw [Units.val_pow_eq_pow_val, Matrix.det_pow, norm_pow, ← div_le_iff₀ (by positivity)] at this
    nth_rw 1 [e, Points.levi, Matrix.diagonal_pow, Matrix.diagonal_apply_eq, Pi.pow_apply, norm_pow, pow_right_comm, ← div_pow] at this
    exact q.not_ge this
  have q : ‖h.1.det‖ = ‖a‖ * ‖b‖ ^ m := by simp [e, Points.levi]
  have z : m ≠ 0 := by linarith [two_le_m]
  have u := l 0
  have v := l (Fin.succ ⟨0, z.bot_lt⟩)
  simp only [q, Fin.cons_zero, Fin.cons_succ, pow_succ'] at u v d
  exact ⟨a, b, le_antisymm (le_of_pow_le_pow_left₀ z (norm_nonneg _) (le_of_mul_le_mul_left u (pos_of_mul_pos_left d (by positivity))))
    (le_of_mul_le_mul_right v (pos_of_mul_pos_right d (by positivity))), e⟩

theorem twin {z z'} (m : (z, z') ∈ R) : Twin P z z' := by
  let s := realSplit B {P.place} (Classical.arbitrary _)
  obtain ⟨_, -, t⟩ := P.pairs s (r.invariant s) r.ne (isCompact_singleton (x := (z, z')))
  obtain ⟨δ, -, e⟩ := t _ ⟨rfl, m⟩
  have c (L : Type) [NontriviallyNormedField L] (t : Split B P.Scal L) := e L t fun u => (r.invariant t).right u m
  exact ⟨δ, c, r.eq_levi (s := s) ⟨δ, (conj P δ z)⁻¹ * z', r.graph (z := z) (by simpa) (by simpa [mul_assoc] using c ℂ s), by simp [mul_assoc]⟩⟩

end Fibres

theorem Twin.of_eq {g : P.G} {s s'} : Twin P (g, s) (g, s') → ∃ a b, (s'⁻¹ * s).1 = levi a b := by
  rintro ⟨δ, c, a, b, -, e⟩
  let t := realSplit B {P.place} (Classical.arbitrary _)
  obtain ⟨x, q⟩ := central_unitAddr (s := t) (δ := δ) <| by
    exact ((t.factor P.toSL).near_iff (x := (g, 1)) (y := (g, 1))).1 ((t.near_iff P.toSL).2 (c ℂ t)) |>.imp fun z h => by
      rw [mul_inv_cancel, map_one, mul_one] at h; exact h
  have z : P.emb x ≠ 0 := (map_ne_zero _).2 fun o => δ.ne_zero (by simp [q, o])
  rw [← map_inv, Units.val_mul, Units.val_mul, P.val_unitMat, q, P.mat_algebraMap, ← Algebra.commutes, mul_assoc, ← Algebra.smul_def,
    ← eq_inv_smul_iff₀ z] at e
  exact ⟨(P.emb x)⁻¹ * a, (P.emb x)⁻¹ * b, e.trans ((Matrix.diagonal_smul ..).symm.trans (congrArg _ (funext (Fin.cases rfl fun _ => rfl))))⟩

end SteinbergForms.Cover.Points
