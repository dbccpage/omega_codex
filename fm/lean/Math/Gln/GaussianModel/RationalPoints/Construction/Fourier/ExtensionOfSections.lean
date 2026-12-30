import Gln.GaussianModel.RationalPoints.Construction.Fourier.SerreDuality

noncomputable section
namespace GaussianFoundations.Points.Construction.Fourier
open LineBundle Module Herm Filter
variable {k : Type} [Field k] [Ground k] {G X : Type} [Fintype G] [Variety k X] {ξ η : LineBundle (Fin 2 → M k)} {Q N : Herm (Fin 2)}

def Extends (ξ : LineBundle (Fin 2 → M k)) : Prop := ∀ a, (column a ξ).sec ≤ composed (![a, ·]) ξ.sec

theorem Extends.mul (h : Extends ξ) (g : η.Generated) (l : ∀ a, 0 ≤ (column a η).deg ∧ (column a η).deg < (column a ξ).deg) : Extends (η * ξ) := fun a => by
  have le : composed (![a, ·]) η.sec ≤ (column a η).sec := Submodule.map_le_iff_le_comap.2 fun _ m => comp_mem m (![a, ·])
  have s := (isSystem _).pencil (isSystem _) le (fun p => let ⟨f, m, n⟩ := g ![a, p]; ⟨_, ⟨f, m, rfl⟩, n⟩) (l a).2
  have pos : 0 < (column a η).deg + (column a ξ).deg := by have := l a; omega
  rw [map_mul, ← Submodule.eq_of_le_of_finrank_eq ((mul_le_mul_left le _).trans LineBundle.sec_mul_le)
    (Int.ofNat_inj.1 (by rw [s.finrank_eq pos, (isSystem _).finrank_eq (by simpa), deg_mul])), Submodule.mul_le]
  rintro _ ⟨f, m, rfl⟩ _ m'
  obtain ⟨g, n, rfl⟩ := h a m'
  exact ⟨_, mul_mem m n, rfl⟩

variable (k) in
def Onto (Q : Herm (Fin 2)) : Prop := ∀ ξ : LineBundle (Fin 2 → M k), ξ.HasMatrix Q → Extends ξ

theorem diag_nonneg (e : Effective N) (i) : 0 ≤ (N i i).re := by
  induction e with
  | zero => simp
  | add_sq a _ h => simp; nlinarith [mul_self_nonneg (a i).re, mul_self_nonneg (a i).im]

theorem Onto.add (h : Onto k Q) (e : Effective N) (l : (N 1 1).re < (Q 1 1).re) : Onto k (Q + N) := fun ξ m => by
  have n := HasMatrix.of_cls (Pic.L k N).cls_out
  have q := (m.div n).cast (add_sub_cancel_right ..)
  simpa using (h _ q).mul (Pic.generated_L e) fun a => by rw [deg_column n, deg_column q]; have := diag_nonneg e 1; omega

theorem onto_diagonal {m : ℕ} (pos : 0 < m) : Onto k (m • 1) := fun ξ ⟨x, d, e⟩ => by
  let η (j : Fin 2) := Pic.out (m • Pic.quad Pic.Mor.id + x j)
  have l (j) : 2 ≤ (η j).deg := by simp [η, LineBundle.deg, d]; omega
  have c : (ξ / box (η 0) (η 1)).cls = 0 := by
    have (j : Fin 2) : (ofMap (M.row (k := k) (Pi.single j 1))).cls = Pic.quad (Pic.Mor.comp (.apply j) Pic.Mor.id) := Pic.cls_ofMap _ (by simp)
    simp [e, box, η, one_eq, Pic.L_square, Pic.pull_quad, this]; abel
  have b : Extends (box (η 0) (η 1)) := fun a g h => by
    obtain ⟨f, s, n⟩ := generated_of_deg (l 0) a
    rw [column_box] at h
    exact mem_composed.2 ⟨_, mul_mem (comp_mem (Submodule.smul_mem _ (f a)⁻¹ s) fun p : Fin 2 → M k => p 0) (comp_mem h fun p : Fin 2 → M k => p 1), by simp [n]⟩
  simpa using b.mul (Generated.one.of_cls c) fun a => by
    rw [deg_column (.of_cls (c.trans (map_zero _).symm))]; simpa using two_pos.trans_le (l 1)

def Ample (Q : Herm (Fin 2)) : Prop := ∃ m : ℕ, Effective (m • Q - 1)

theorem Ample.one : Ample 1 := ⟨1, by simpa using .zero⟩

theorem Ample.pos (h : Ample Q) (i) : 0 < (Q i i).re := h.elim fun m e => by
  have := diag_nonneg e i; simp at this; exact pos_of_mul_pos_right (one_pos.trans_le this) (by simp)

variable (k) in
theorem Ample.onto (h : Ample Q) (R) : ∀ᶠ n : ℕ in atTop, Onto k (n • Q + R) := by
  obtain ⟨m, e⟩ := h
  refine Eventually.atTop_of_arithmetic (n := m) (by rintro rfl; simpa using diag_nonneg e 0) fun r _ => ?_
  obtain ⟨c, e'⟩ := (eventually_effective (r • Q + R)).exists
  rw [← map_add_atTop_eq_nat c, eventually_map]
  have t (x : ℤ) := tendsto_natCast_atTop_atTop.eventually_gt_atTop x
  filter_upwards [eventually_gt_atTop 0, t ((m • Q - 1) 1 1).re, t ((c • 1 + (r • Q + R)) 1 1).re] with n pos a b
  have (j : ℕ) : Onto k (n • 1 + (c • 1 + (r • Q + R) + j • (m • Q - 1))) := by
    induction j with
    | zero => simpa using (onto_diagonal pos).add e' (b.trans_eq (by simp))
    | succ j h =>
      convert h.add e (a.trans_le (by simpa using diag_nonneg (e'.add (e.nsmul j)) 1)) using 1; module
  convert this (n + c) using 1; module

omit [Ground k] in
theorem exists_coefficients {n : ℕ} {p : X} {θ : Fin n → G → stalk p} (i : LinearIndependent k fun j b => (θ j b).1 p) (f : G → stalk p) :
    ∃ (d : stalk p) (c : Fin n → stalk p), d.1 p ≠ 0 ∧ ∀ q (a : Fin n → k), (∀ b, ∑ j, a j * (θ j b).1 q = (f b).1 q) → ∀ j, (c j).1 q = d.1 q * a j := by
  classical
  let ev (q : X) : stalk p →+* k := (Pi.evalRingHom _ q).comp (stalk p).val.toRingHom
  obtain ⟨B, e⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.1 (LinearMap.range_eq_top.1
    (Submodule.eq_top_of_finrank_eq ((LinearIndependent.rank_matrix (M := (Matrix.of θ).map (ev p)) i).trans (by simp))))
  let B' := B.map (algebraMap k (stalk p))
  have b (q : X) : B'.map (ev q) = B := rfl
  refine ⟨(Matrix.of θ * B').det, Matrix.vecMul f (B' * (Matrix.of θ * B').adjugate), ?_, fun q a h j => ?_⟩
  · change ev p _ ≠ 0; simp [RingHom.map_det, b, e]
  have s : ev q ∘ f = Matrix.vecMul a ((Matrix.of θ).map (ev q)) := funext fun b => (h b).symm
  change ev q _ = ev q _ * _
  rw [RingHom.map_vecMul, s, Matrix.map_mul, ← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.map_det, Matrix.vecMul_vecMul, ← Matrix.mul_assoc]
  simp [Matrix.mul_adjugate, Matrix.vecMul_smul]

theorem Extends.mem_sec (h : Extends ξ) (z : G ↪ M k) {d : ℕ} (e : ∀ a, (column a ξ).deg = d) (pos : 0 < d) (l : d < Fintype.card G) {f : (Fin 2 → M k) → k}
    (col : ∀ a, (fun b => f ![a, b]) ∈ (column a ξ).sec) (row : ∀ b, (fun a => f ![a, z b]) ∈ (row (z b) ξ).sec) : f ∈ ξ.sec := fun p => by
  have r (a : M k) : finrank k (column a ξ).sec = d := by have := (isSystem (column a ξ)).finrank_eq; rw [e] at this; omega
  let B := finBasisOfFinrankEq k _ (r (p 0))
  choose θ m v using fun j => mem_composed.1 (h _ (B j).2)
  choose c s n using fun b => (Fourier.row (z b) ξ).exists_at (p 0)
  let germ (b : G) {g : M k → k} (m : g ∈ (Fourier.row (z b) ξ).sec) : stalk p :=
    ⟨fun q => g (q 0) / c b (q 0), comp_mem_stalk (.apply 0) ((m _).div_mem (s b) (n _ _))⟩
  let Θ (j b) := germ b (comp_mem (m j) (![·, z b]))
  have sum (q : Fin 2 → M k) (a : Fin d → k) (b) : ∑ j, a j * (Θ j b).1 q = (∑ j, a j * θ j ![q 0, z b]) / c b (q 0) := by simp [Θ, germ, Finset.sum_div, mul_div]
  have i : LinearIndependent k fun j b => (Θ j b).1 p := Fintype.linearIndependent_iff.2 fun a q =>
    Fintype.linearIndependent_iff.1 B.linearIndependent a (Subtype.ext (eq_zero_of_values z (by simpa [e]) (∑ j, a j • B j).2 fun b => by
      simpa [sum, n, ← v] using congrFun q b))
  obtain ⟨δ, C, z₁, q₁⟩ := exists_coefficients i fun b => germ b (row b)
  obtain ⟨δ', C', z₂, q₂⟩ := exists_coefficients i 0
  have s : ξ.IsSectionNear p fun q => ∑ j, (C j).1 q * θ j q := by
    simpa only [Finset.sum_fn] using Finset.sum_induction (s := .univ) (fun j q => (C j).1 q * θ j q) (ξ.IsSectionNear p) (fun _ _ => IsSectionNear.add) (ξ.sec.zero_mem p) fun j _ => (m j p).smul (C j).2
  refine (s.smul (inv_mem_stalk δ.2 z₁)).congr ?_
  filter_upwards [near_of_mem_stalk δ.2 z₁, near_of_mem_stalk δ'.2 z₂] with q z₁ z₂
  let u (j) : (column (q 0) ξ).sec := ⟨_, comp_mem (m j) (![q 0, ·])⟩
  have i : LinearIndependent k u := Fintype.linearIndependent_iff.2 fun a e j => by
    simpa [z₂] using (q₂ q a (fun b => by simpa [sum, n, u] using congrArg (·.1 (z b)) e) j).symm.trans (q₂ q 0 (by simp) j)
  obtain ⟨a, e⟩ := (Submodule.mem_span_range_iff_exists_fun k (x := ⟨_, col (q 0)⟩)).1 ((i.span_eq_top_of_card_eq_finrank' (by simp [r])).ge Submodule.mem_top)
  have e (b : M k) : ∑ j, a j * θ j ![q 0, b] = f ![q 0, b] := by simpa [u] using congrArg (·.1 b) e
  have w : ![q 0, q 1] = q := by simp [funext_iff]
  simpa [q₁ q a fun b => by rw [sum, e], mul_assoc, ← Finset.mul_sum, z₁, w] using e (q 1)

end GaussianFoundations.Points.Construction.Fourier
