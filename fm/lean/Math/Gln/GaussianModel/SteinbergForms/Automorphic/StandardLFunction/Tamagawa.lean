import Gln.GaussianModel.Ramanujan.Automorphic.HeckeLatticeSums
import Gln.GaussianModel.Ramanujan.Primitive.LatticeCount
import Gln.GaussianModel.SteinbergRankThree.Statement

noncomputable section
namespace SteinbergForms.Analysis.Standard
open NumberField GaussianFoundations.Ideles Finset
open MeasureTheory hiding integral
open RamanujanBound (qBinom heckeValue)
open RamanujanBound.Lat hiding level diag
open RamanujanBound.Cusp (LatAt)
open RamanujanBound.Statement (maximalCompact heckeMatrix)
open scoped Classical

def moebius (q : ℂ) (j : ℕ) : ℂ := ∏ i ∈ range j, -q ^ i

theorem sum_moebius (q : ℂ) (d k : ℕ) : ∑ j ∈ range (k + 1), moebius q j * qBinom q (d + 1) j = -moebius q (k + 1) * qBinom q d k := by
  induction k with
  | zero => simp [moebius]
  | succ k ih => rw [sum_range_succ, ih, RamanujanBound.qBinom_succ, moebius, moebius, prod_range_succ _ (k + 1)]; ring

theorem sum_heckeValue {m : ℕ} (q : ℕ) (α : Fin (m + 1) → ℂ) :
    ∑ j ∈ range (m + 2), moebius q j * heckeValue q α j = ∏ i, (1 - (√(q : ℝ) : ℝ) ^ m * α i) := by
  have e : (q : ℂ) = (√(q : ℝ) : ℝ) ^ 2 := by rw [← Complex.ofReal_pow]; simp
  simp only [sub_eq_add_neg, ← neg_mul, ← RamanujanBound.sum_esym, heckeValue, ← mul_assoc]
  rw [e]; generalize ((√(q : ℝ) : ℝ) : ℂ) = r
  have k (j) : ∀ d, j + d = m + 1 → moebius (r ^ 2) j * r ^ (j * d) = (-r ^ m) ^ j := by
    induction j with
    | zero => simp [moebius]
    | succ j ih =>
      intro d h
      rw [pow_succ (-r ^ m), ← ih (d + 1) (by omega), moebius, moebius, prod_range_succ, show m = j + d by omega]; ring
  exact sum_congr rfl fun j h => by rw [k j _ (Nat.add_sub_of_le (mem_range_succ_iff.1 h))]

variable {F : Type} [Field F] [NumberField F] {n m j : ℕ} {v : Place F}

theorem sum_down (A B : LatAt n v) :
    ∑ j ∈ range (n + 1), ∑ C ∈ down j B, moebius (pnorm v) j * (if A ≤ C then 1 else 0) = if A = B then 1 else 0 := by
  by_cases l : A ≤ B
  swap
  · rw [ite_eq_right (mt Eq.le l)]
    exact sum_eq_zero fun j _ => sum_eq_zero fun C h => by rw [ite_eq_right fun k => l (k.trans (mem_between.1 h).2.1), mul_zero]
  have s := sup_le l (scale_one_le_self B)
  obtain ⟨d, e⟩ := Int.le.dest (level_mono s)
  have c (j : ℕ) : #{C ∈ down j B | A ≤ C} = qBinom (pnorm v) d j := by
    rw [show {C ∈ down j B | A ≤ C} = between (A ⊔ B.scale 1) B (B.level - j) by ext; simp only [mem_filter, down, mem_between, sup_le_iff]; tauto]
    obtain h | h := lt_or_ge d j
    · rw [between_eq_empty (by omega), RamanujanBound.qBinom_of_lt _ h, card_empty]
    · rw [card_between_eq_qBinom s le_sup_right e.symm (j := d - j) (by omega), RamanujanBound.Cusp.residues_eq, RamanujanBound.qBinom_symm _ (Nat.sub_add_cancel h)]
  simp only [← mul_sum, sum_boole, c, RamanujanBound.cast_qBinom]
  obtain _ | d := d
  · simp [sum_range_succ', moebius, l.antisymm (le_of_le_sup_scale (eq_of_level_le s (by omega)).ge)]
  · have := level_mono (le_sup_right (a := A) (b := B.scale 1))
    rw [level_scale] at this
    rw [sum_moebius, RamanujanBound.qBinom_of_lt _ (by omega), mul_zero, ite_eq_right]
    rintro rfl
    rw [sup_eq_left.2 (scale_one_le_self A)] at e; omega

variable (n v) in
def whole : Subring (Matrix (Fin n) (Fin n) (v.adicCompletion F)) := (v.adicCompletionIntegers F).toSubring.matrix

theorem mem_whole {a} : a ∈ whole n v ↔ ∀ i j, ‖a i j‖ ≤ 1 := forall₂_congr fun _ _ => mem_integers

variable {g : GL (Fin n) (v.adicCompletion F)} {ϖ : (v.adicCompletion F)ˣ} {J : GL (Fin n) (v.adicCompletion F) → ℂ} {α : Fin n → ℂ}

theorem le_std : g • (std _ _ n : LatAt n v) ≤ std _ _ n ↔ g.1 ∈ whole n v :=
  smul_std_le.trans (forall₂_congr fun _ _ => ⟨fun ⟨a, e⟩ => e ▸ a.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩)

theorem mem_compact : g ∈ maximalCompact n v ↔ g.1 ∈ whole n v ∧ g⁻¹.1 ∈ whole n v := by
  rw [← le_std, ← le_std, ← smul_le_smul (g := g) (A := g⁻¹ • _), smul_inv_smul, ← le_antisymm_iff]; exact smul_std_eq.symm

theorem valued_det (h : g ∈ maximalCompact n v) : Valued.v g.det.1 = 1 := by
  obtain ⟨u, e⟩ := det_of_smul_std (smul_std_eq.2 h)
  rw [e]; exact IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.1 u.isUnit

theorem exists_double (u : Valued.v ϖ.1 = WithZero.exp (-1 : ℤ)) (h : g • (std _ _ n : LatAt n v) ∈ down j (std _ _ n)) :
    j ≤ n ∧ ∃ a ∈ maximalCompact n v, ∃ b ∈ maximalCompact n v, g = a * heckeMatrix ϖ j * b := by
  have l : j ≤ n := not_lt.1 fun l => by simp [down_of_lt l] at h
  obtain ⟨a, p, q⟩ := (mem_up_iff_exists l).1 (mem_down.1 h)
  rw [← RamanujanBound.Cusp.heckeMatrix_smul v u, ← mul_smul] at q
  exact ⟨l, a, smul_std_eq.1 p, _, QuotientGroup.eq.1 (RamanujanBound.Cusp.smul_std_eq_iff.1 q), by group⟩

theorem val_heckeMatrix : (heckeMatrix (n := n) ϖ j).1 = .diagonal fun i : Fin n => if i < j then ϖ.1 else 1 :=
  congrArg Matrix.diagonal (funext fun _ => apply_ite Units.val ..)

theorem apply_rep (h : ∀ g, ∀ k ∈ maximalCompact n v, J (g * k) = J g) {A : LatAt n v} (e : g • std _ _ n = A) : J A.rep = J g := by
  simpa using h g _ (QuotientGroup.eq.1 (RamanujanBound.Cusp.smul_std_eq_iff.1 (e.trans rep_smul.symm)))

theorem hecke_eq (h : ∀ g, ∀ k ∈ maximalCompact n v, J (g * k) = J g) (u : Valued.v ϖ.1 = WithZero.exp (-1 : ℤ)) (l : j ≤ n) :
    SteinbergRankThree.Statement.hecke (maximalCompact n v) (heckeMatrix ϖ j) J = ∑ A ∈ down j (std _ _ n : LatAt n v), J A.rep := by
  let e : GL (Fin n) (v.adicCompletion F) ⧸ maximalCompact n v ≃ LatAt n v := ⟨fun x => x.out • std _ _ n, fun A => A.rep,
    fun x => (RamanujanBound.Cusp.smul_std_eq_iff.1 rep_smul).trans x.out_eq, fun A => (RamanujanBound.Cusp.smul_std_eq_iff.2 (Quotient.out_eq _)).trans rep_smul⟩
  rw [← finsum_mem_coe_finset]
  refine finsum_mem_eq_of_bijOn e (e.bijOn fun x => ?_) fun x _ => (apply_rep h rfl).symm
  rw [mem_coe, mem_down, mem_up_iff_exists l, ← RamanujanBound.Cusp.heckeMatrix_smul v u, MulAction.mem_orbit_iff, Subtype.exists]
  refine exists_congr fun k => ?_
  rw [smul_std_eq, ← mul_smul, ← exists_prop]
  exact exists_congr fun _ => RamanujanBound.Cusp.smul_std_eq_iff.trans x.out_eq.congr_right

structure Satake (J : GL (Fin n) (v.adicCompletion F) → ℂ) (α : Fin n → ℂ) : Prop where
  right : ∀ g, ∀ k ∈ maximalCompact n v, J (g * k) = J g
  sum : ∀ j g, ∑ A ∈ down j (std _ _ n : LatAt n v), J (g * A.rep) = heckeValue (pnorm v) α j * J g

namespace Satake
variable (h : Satake J α)
include h

theorem twist (χ : (v.adicCompletion F)ˣ →* ℂ) {z : ℂ} (e : ∀ ϖ : (v.adicCompletion F)ˣ, Valued.v ϖ.1 = WithZero.exp (-1 : ℤ) → χ ϖ = z) (c : ℂ) :
    Satake (fun g => c * χ g.det * J g) (z * α ·) := by
  obtain ⟨ϖ, u⟩ := RamanujanBound.Cusp.exists_uniformiser v
  have o {k} (m : k ∈ maximalCompact n v) : χ k.det = 1 := (mul_eq_right₀ ((Group.isUnit ϖ).map χ).ne_zero).1 <| by
    rw [← map_mul, e ϖ u, e _ (by rw [Units.val_mul, map_mul, valued_det m, u, one_mul])]
  refine ⟨fun g k m => by simp only [map_mul, o m, h.right g k m, mul_one], fun j g => ?_⟩
  have d (A) (m : A ∈ down j (std _ _ n : LatAt n v)) : χ A.rep.det = z ^ j := by
    obtain ⟨l, a, p, b, q, r⟩ := exists_double (g := A.rep) u (by rwa [rep_smul])
    have : (heckeMatrix (n := n) ϖ j).det = ϖ ^ j := Units.ext (by simp [val_heckeMatrix, prod_ite, Fin.card_filter_val_lt, l])
    simp only [r, map_mul, o p, o q, this, map_pow, e ϖ u, one_mul, mul_one]
  have k : RamanujanBound.esym (z * α ·) j = z ^ j * RamanujanBound.esym α j := .trans (sum_congr rfl fun s m => by
    rw [prod_mul_distrib, prod_const, (mem_powersetCard.1 m).2]) (mul_sum ..).symm
  simp +contextual only [map_mul, d]
  rw [← mul_sum, h.sum, heckeValue, heckeValue, k]; ring

theorem sum_up (z : ∀ i, α i ≠ 0) (j) : ∑ A ∈ up j (std _ _ n : LatAt n v), J A.rep = heckeValue (pnorm v) α⁻¹ j * J 1 := by
  have := (isEigen_iff_down (α := α⁻¹) (f := fun A : LatAt n v => J A.rep) (by simpa)).2 (fun j A => by
    rw [inv_inv, RamanujanBound.Cusp.residues_eq, smul_eq_mul, ← h.sum]
    refine (sum_equiv (MulAction.toPerm A.rep) (fun B => ?_) fun B _ => (apply_rep h.right ?_).symm).symm
    · rw [mem_down, mem_down, ← smul_mem_up (g := A.rep), rep_smul]; rfl
    · rw [mul_smul, rep_smul]; rfl) j (std _ _ n)
  rwa [RamanujanBound.Cusp.residues_eq, smul_eq_mul, show (fun A : LatAt n v => J A.rep) _ = _ from apply_rep h.right (one_smul ..)] at this

end Satake

structure Inverts (S : Set (GL (Fin n) (v.adicCompletion F))) (α : Fin n → ℂ) (P : ℂ) : Prop where
  one : 1 ∈ S
  mul : ∀ g ∈ S, ∀ k ∈ maximalCompact n v, g * k ∈ S
  sum : ∃ (X : Type) (T : Finset X) (c : X → ℂ) (x : X → GL (Fin n) (v.adicCompletion F)),
    (∀ g, ∑ i ∈ T, c i * (if g * (x i)⁻¹ ∈ S then 1 else 0) = if g ∈ maximalCompact n v then 1 else 0) ∧
      ∀ J, Satake J α → (∀ g, ∀ k ∈ maximalCompact n v, J (k * g) = J g) → ∑ i ∈ T, c i * J (x i) = P * J 1

theorem inverts_of {α β : Fin (m + 1) → ℂ} (σ : GL (Fin (m + 1)) (v.adicCompletion F) → GL (Fin (m + 1)) (v.adicCompletion F)) (i : σ.Involutive) (a : ∀ g h, σ (g * h) = σ h * σ g)
    (c : ∀ k ∈ maximalCompact _ v, σ k ∈ maximalCompact _ v) (u : Valued.v ϖ.1 = WithZero.exp (-1 : ℤ))
    (e : ∀ J, Satake J α → (∀ g, ∀ k ∈ maximalCompact _ v, J (k * g) = J g) → ∀ j,
      #(down j (std _ _ _ : LatAt (m + 1) v)) • J (σ (heckeMatrix ϖ j)) = heckeValue (pnorm v) β j * J 1) :
    Inverts {g | (σ g).1 ∈ whole _ v} α (∏ i, (1 - (√(pnorm v : ℝ) : ℝ) ^ m * β i)) := by
  refine ⟨(mem_compact.1 (c 1 (one_mem _))).1, fun g p k q => ?_, _, (range (m + 2)).sigma fun j => down j (std _ _ _ : LatAt (m + 1) v),
    (moebius (pnorm v) ·.1), (σ ·.2.rep), fun g => ?_, fun J s l => ?_⟩
  · rw [Set.mem_ofPred_eq, a]; exact (whole _ v).mul_mem (mem_compact.1 (c k q)).1 p
  · have k (A : LatAt (m + 1) v) : (σ (g * (σ A.rep)⁻¹)).1 ∈ whole _ v ↔ σ g • std _ _ _ ≤ A := by
      have := a (g * (σ A.rep)⁻¹) (σ A.rep)
      rw [i, inv_mul_cancel_right] at this
      rw [← le_std, ← smul_le_smul (g := A.rep), rep_smul, ← mul_smul, this]
    simp only [sum_sigma, Set.mem_ofPred_eq, k, sum_down]
    exact if_congr (smul_std_eq.trans ⟨fun h => i g ▸ c _ h, c g⟩) rfl rfl
  · rw [sum_sigma, ← sum_heckeValue, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    simp only [← mul_sum, mul_assoc, ← e J s l]
    refine congrArg _ (sum_eq_card_nsmul fun A h => ?_)
    obtain ⟨-, x, p, y, q, r⟩ := exists_double (g := A.rep) u (by rwa [rep_smul])
    rw [r, a, a, l _ _ (c y q), s.right _ _ (c x p)]

theorem inverts (α : Fin (m + 1) → ℂ) : Inverts {g | g.1 ∈ whole _ v} α (∏ i, (1 - (√(pnorm v : ℝ) : ℝ) ^ m * α i)) := by
  obtain ⟨ϖ, u⟩ := RamanujanBound.Cusp.exists_uniformiser v
  convert inverts_of (α := α) (β := α) (fun g => ⟨g.1.transpose, g⁻¹.1.transpose, by rw [← Matrix.transpose_mul]; simp, by rw [← Matrix.transpose_mul]; simp⟩)
    (fun _ => rfl) (fun _ _ => Units.ext (Matrix.transpose_mul ..))
    (fun k h => mem_compact.2 ((mem_compact.1 h).imp (fun h i j => h j i) fun h i j => h j i)) u fun J s l j => ?_ using 3
  · exact forall_comm
  refine .trans (sum_eq_card_nsmul fun A h => ?_).symm (s.sum j 1)
  obtain ⟨-, x, p, y, q, r⟩ := exists_double (g := A.rep) u (by rwa [rep_smul])
  rw [one_mul, r, s.right _ _ q, l _ _ p]
  exact congrArg J (Units.ext (by simp only [val_heckeMatrix, Matrix.diagonal_transpose]))

theorem inverts_inv {α : Fin (m + 1) → ℂ} (z : ∀ i, α i ≠ 0) :
    Inverts {g | g⁻¹.1 ∈ whole _ v} α (∏ i, (1 - (√(pnorm v : ℝ) : ℝ) ^ m * (α i)⁻¹)) := by
  obtain ⟨ϖ, u⟩ := RamanujanBound.Cusp.exists_uniformiser v
  refine inverts_of (β := α⁻¹) (·⁻¹) inv_inv mul_inv_rev (fun _ => inv_mem) u fun J s l j => ?_
  rw [card_down_eq_qBinom, ← card_up_eq_qBinom (A := (std _ _ _ : LatAt (m + 1) v)), ← s.sum_up z]
  refine (sum_eq_card_nsmul fun A h => ?_).symm
  obtain ⟨-, x, p, y, q, r⟩ := exists_double (g := A.rep⁻¹) (j := j) u (by rwa [mem_down, ← smul_mem_up (g := A.rep), smul_inv_smul, rep_smul])
  rw [← inv_inv A.rep, r, mul_inv_rev, mul_inv_rev, l _ _ (inv_mem q), s.right _ _ (inv_mem p)]

theorem Inverts.integral {S P} (h : Inverts (v := v) S α P) {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G] {ν : Measure G} [ν.IsMulRightInvariant]
    {ι : GL (Fin n) (v.adicCompletion F) →* G} {π : G →* GL (Fin n) (v.adicCompletion F)} (e : ∀ a, π (ι a) = a) {Ψ w : G → ℂ} (s : ∀ g, Satake (fun a => w (g * ι a)) α)
    (c : ∀ g a, π g = 1 → Ψ (g * ι a) = if a ∈ S then Ψ g else 0) (i : ∀ y, Integrable (fun g => Ψ g * w (g * y)) ν) :
    ∫ g, (π ⁻¹' maximalCompact n v).indicator Ψ g * w g ∂ν = P * ∫ g, Ψ g * w g ∂ν := by
  obtain ⟨X, T, z, x, p, q⟩ := h.sum
  obtain ⟨u, k⟩ : ∃ u : G → ℂ, ∀ g a, Ψ (g * ι a) = (if π g * a ∈ S then 1 else 0) * u g :=
    ⟨fun g => Ψ (g * ι (π g)⁻¹), fun g a => by simpa [mul_assoc] using c (g * ι (π g)⁻¹) (π g * a) (by simp [e])⟩
  have o (g) := k g 1
  simp only [map_one, mul_one] at o
  have := q (fun a => ∫ g, Ψ g * w (g * ι a) ∂ν) ⟨fun a b m => by simp only [fun g => (s g).right a b m], fun j a => by
    rw [← integral_finsetSum _ fun _ _ => i _, ← integral_const_mul]
    simp only [← mul_sum, fun g => (s g).sum j a, mul_left_comm]⟩ fun a b m => by
      refine .trans (congrArg _ (funext fun g => ?_)) (integral_mul_right_eq_self _ (ι b))
      rw [map_mul, mul_assoc, k, o g]
      congr 3; exact propext ⟨(h.mul _ · b m), fun l => by simpa using h.mul _ l _ (inv_mem m)⟩
  simp only [map_one, mul_one] at this
  rw [← this, sum_congr rfl fun j _ => by rw [← integral_mul_right_eq_self _ (ι (x j)⁻¹), ← integral_const_mul],
    ← integral_finsetSum _ fun j _ => ((i _).comp_mul_right _).const_mul _]
  congr 1; ext g
  simp only [k, mul_assoc g, ← map_mul, inv_mul_cancel, map_one, mul_one, ← mul_assoc (z _), ← sum_mul, p]
  by_cases m : π g ∈ maximalCompact n v
  · simp [m, o g, show π g ∈ S by simpa using h.mul 1 h.one _ m]
  · simp [m]

end SteinbergForms.Analysis.Standard
