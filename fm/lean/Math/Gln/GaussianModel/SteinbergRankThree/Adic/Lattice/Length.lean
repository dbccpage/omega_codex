import Gln.GaussianModel.SteinbergRankThree.Adic.Lattice.SmithNormalForm
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Topology.Algebra.OpenSubgroup

noncomputable section

namespace SteinbergRankThree
open Half Half.Coef Matrix Real

variable [Datum] {𝕜 : Coef}

namespace Half.Coef

private def idx (d : 𝕜.int) : ℕ := (Ideal.span {d}).toAddSubgroup.index

private theorem idx_mul {a : 𝕜.int} (z : a ≠ 0) (b) : idx (a * b) = idx a * idx b := by
  have e : (Ideal.span {a * b}).toAddSubgroup.comap (.mulLeft a) = (Ideal.span {b}).toAddSubgroup := by
    ext; simp [Ideal.mem_span_singleton, mul_dvd_mul_iff_left z]
  have e' : (AddMonoidHom.mulLeft a).range = (Ideal.span {a}).toAddSubgroup := by ext; simp [Ideal.mem_span_singleton', mul_comm]
  rw [idx, idx, idx, ← e, AddSubgroup.index_comap, e', Nat.mul_comm, AddSubgroup.relIndex_mul_index]
  exact Ideal.span_singleton_le_span_singleton.2 (dvd_mul_right a b)

private theorem idx_ne_zero {a : 𝕜.int} (z : a ≠ 0) : idx a ≠ 0 := by
  have : CompactSpace 𝕜.int := isCompact_iff_compactSpace.1 (𝕜.isCompact_le 1)
  have := (Ideal.span {a}).toAddSubgroup.quotient_finite_of_isOpen <| by
    convert (IsUltrametricDist.isOpen_closedBall (0 : Cl) (r := ‖a.1‖) (by simpa)).preimage (continuous_subtype_val (p := (· ∈ 𝕜.int)))
    ext; simp [Ideal.mem_span_singleton, dvd_iff, ← NNReal.coe_le_coe]
  exact AddSubgroup.index_ne_zero_of_finite

theorem not_isUnit_ell : ¬IsUnit (ℓ : 𝕜.int) := by simpa [isUnit_iff_dvd_one, dvd_iff] using inv_lt_one_of_one_lt₀ one_lt_ell

private theorem ell_ne : (ℓ : 𝕜.int) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero

theorem one_lt_residues (𝕜 : Coef) : (1 : ℝ) < 𝕜.residues := Nat.one_lt_cast.2 <| Nat.one_lt_iff_ne_zero_and_ne_one.2
  ⟨idx_ne_zero ell_ne, by simpa [residues] using not_isUnit_ell⟩

theorem logb_index {d : 𝕜.int} (z : d ≠ 0) : logb 𝕜.residues (Ideal.span {d}).toAddSubgroup.index = -logb ℓ ‖d.1‖ := by
  have : IsDiscreteValuationRing 𝕜.int :=
    ⟨fun e => ell_ne (Ideal.mem_bot.1 (e ▸ not_isUnit_ell : (ℓ : 𝕜.int) ∈ (⊥ : Ideal 𝕜.int)))⟩
  obtain ⟨p, i⟩ := IsDiscreteValuationRing.exists_irreducible 𝕜.int
  let F (d : 𝕜.int) := logb 𝕜.residues (idx d) + logb ℓ ‖d.1‖
  have mul {a b} (x : a ≠ 0) (y : b ≠ 0) : F (a * b) = F a + F b := by
    simp [F, idx_mul x, logb_mul, idx_ne_zero, x, y]; ring
  have pow (u : (𝕜.int)ˣ) (k : ℕ) : F (u * p ^ k) = k * F p := by
    induction k with
    | zero =>
      have : ‖u.1.1‖ = 1 := le_antisymm u.1.2.2 (by simpa [← NNReal.coe_le_coe] using dvd_iff.1 (u.isUnit.dvd (a := 1)))
      simp [F, idx, Ideal.span_singleton_eq_top.2 u.isUnit, this]
    | succ k h => rw [pow_succ, ← mul_assoc, mul (by simp [i.ne_zero]) i.ne_zero, h]; push_cast; ring
  have zero : F p = 0 := by
    obtain ⟨k, u, e⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ell_ne i
    have : F ℓ = 0 := by
      simp [F, show idx (ℓ : 𝕜.int) = 𝕜.residues from rfl, logb_self_eq_one 𝕜.one_lt_residues,
        logb_self_eq_one (Nat.one_lt_cast.2 (Fact.out : ℓ.Prime).one_lt)]
    rw [e, pow, mul_eq_zero, Nat.cast_eq_zero] at this
    exact this.resolve_left fun z => not_isUnit_ell (𝕜 := 𝕜) (by simp [e, z])
  obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible z i
  exact eq_neg_of_add_eq_zero_left ((pow u k).trans (by simp [zero]))

variable {m n : Type} [Fintype n] {y : Matrix m n Cl} {d : n → 𝕜.int} {Z : Submodule 𝕜.int (m → Cl)}

theorem relIndex_smith (h : ∀ x : n → 𝕜.int, (y *ᵥ fun u => x u) ∈ Z ↔ ∀ u, d u ∣ x u) :
    Z.toAddSubgroup.relIndex (𝕜.columns y).toAddSubgroup = ∏ u, (Ideal.span {d u}).toAddSubgroup.index := by
  rw [← AddSubgroup.index_pi]
  convert (Z.toAddSubgroup.index_comap (Fintype.linearCombination 𝕜.int y.col).toAddMonoidHom).symm using 2
  · ext; simp [columns, Submodule.mem_span_range_iff_exists_fun, Fintype.linearCombination_apply]
  · ext; simp [Fintype.linearCombination_apply, sum_smul_col, h, AddSubgroup.mem_pi, Ideal.mem_span_singleton]

theorem ordLen_smith (h : ∀ x : n → 𝕜.int, (y *ᵥ fun u => x u) ∈ Z ↔ ∀ u, d u ∣ x u) (z : ∀ u, d u ≠ 0) :
    ordLen (𝕜.columns y) Z = ∑ u, -logb ℓ ‖(d u).1‖ := by
  rw [ordLen, relIndex_smith h, Nat.cast_prod, logb_prod]
  exacts [Finset.sum_congr rfl fun u _ => logb_index (z u), fun u _ => Nat.cast_ne_zero.2 (idx_ne_zero (z u))]

theorem _root_.SteinbergRankThree.ordLen_diagonal [DecidableEq n] {a b : n → Cl} (ha : ∀ u, a u ∈ 𝕜) (hb : ∀ u, b u ∈ 𝕜) (z : ∀ u, b u ≠ 0) (l : ∀ u, ‖b u‖ ≤ ‖a u‖) :
    ordLen (𝕜.columns (diagonal a)) (𝕜.columns (diagonal b)) = ∑ u, logb ℓ (‖a u‖ / ‖b u‖) := by
  have p u : 0 < ‖a u‖ := (norm_pos_iff.2 (z u)).trans_le (l u)
  rw [ordLen_smith (d := fun u => ⟨b u / a u, mem_int'.2 ⟨div_mem (hb u) (ha u), by simpa using div_le_one_of_le₀ (l u) (p u).le⟩⟩)]
  · simp only [← logb_inv, norm_div, inv_div]
  · refine fun x => (mem_columns_diagonal hb).trans (forall_congr' fun u => ?_)
    simp [mulVec_diagonal, mul_mem (ha u) (x u).2.1, dvd_iff, ← NNReal.coe_le_coe, le_div_iff₀' (p u)]
  · exact fun u e => div_ne_zero (z u) (norm_pos_iff.1 (p u)) congr($e.1)

end Half.Coef

variable {V W : Type*} [AddCommGroup V] [Module 𝕜.int V] [AddCommGroup W] [Module 𝕜.int W] {X Y Z : Submodule 𝕜.int V}

def FiniteMod (Y Z : Submodule 𝕜.int V) : Prop := Z.toAddSubgroup.relIndex Y.toAddSubgroup ≠ 0

theorem FiniteMod.mono_left (h : FiniteMod Y Z) (l : X ≤ Y) : FiniteMod X Z := mt (AddSubgroup.relIndex_eq_zero_of_le_right (by exact l)) h

theorem FiniteMod.mono_right (h : FiniteMod Y Z) (l : Z ≤ X) : FiniteMod Y X := mt (AddSubgroup.relIndex_eq_zero_of_le_left (by exact l)) h

theorem FiniteMod.of_smul {n : Type} [Fintype n] {Y Z : Submodule 𝕜.int (n → Cl)} {r} (b : Y ≤ 𝕜.cube n r) (k : r ∈ 𝕜) {c : 𝕜.int} (z : c ≠ 0)
    (h : ∀ v ∈ Y, c • v ∈ Z) : FiniteMod Y Z := by
  obtain ⟨a, rfl⟩ := exists_columns b k
  obtain ⟨y, d, e, s⟩ := exists_smith a Z
  rw [FiniteMod, ← e, relIndex_smith s]
  refine Finset.prod_ne_zero_iff.2 fun u _ => idx_ne_zero (ne_zero_of_dvd_ne_zero z ((s fun _ => c).1 ?_ u))
  rw [← sum_smul_col]; exact sum_mem fun w _ => h _ (e ▸ col_mem y w)

theorem ordLen_eq_card (Y Z : Submodule 𝕜.int V) : ordLen Y Z = logb 𝕜.residues (Nat.card (Y ⧸ Z.comap Y.subtype)) := rfl

theorem ordLen_nonneg (Y Z : Submodule 𝕜.int V) : 0 ≤ ordLen Y Z := div_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _)

theorem ordLen_of_le (h : Y ≤ Z) : ordLen Y Z = 0 := by rw [ordLen, AddSubgroup.relIndex_eq_one.2 (by exact h)]; simp

@[simp] theorem ordLen_sup (Y Z : Submodule 𝕜.int V) : ordLen (Y ⊔ Z) Z = ordLen Y Z := by simp [ordLen, Submodule.sup_toAddSubgroup]

@[simp] theorem ordLen_inf (Y Z : Submodule 𝕜.int V) : ordLen Y (Y ⊓ Z) = ordLen Y Z := by
  rw [ordLen, ordLen, ← AddSubgroup.inf_relIndex_left _ Z.toAddSubgroup]; rfl

theorem ordLen_map (f : V →ₗ[𝕜.int] W) (Y Z) : ordLen (.map f Y) Z = ordLen Y (.comap f Z) :=
  congrArg (fun k : ℕ => logb 𝕜.residues k) (Z.toAddSubgroup.relIndex_comap f.toAddMonoidHom Y.toAddSubgroup).symm

theorem ordLen_add (l : Z ≤ Y) (l' : Y ≤ X) (f : FiniteMod X Z) : ordLen X Y + ordLen Y Z = ordLen X Z := by
  rw [ordLen, ordLen, add_comm, ← logb_mul (Nat.cast_ne_zero.2 (f.mono_left l')) (Nat.cast_ne_zero.2 (f.mono_right l)), ← Nat.cast_mul,
    AddSubgroup.relIndex_mul_relIndex _ _ _ (by exact l) (by exact l'), ordLen]

theorem ordLen_mono {T} (l : X ≤ Y) (l' : Z ≤ T) (f : FiniteMod Y Z) : ordLen X T ≤ ordLen Y Z :=
  logb_le_logb_of_le 𝕜.one_lt_residues (Nat.cast_pos.2 (Nat.pos_of_ne_zero ((f.mono_left l).mono_right l'))) <| Nat.cast_le.2 <|
    (AddSubgroup.relIndex_le_of_le_left (by exact l') (f.mono_left l)).trans (AddSubgroup.relIndex_le_of_le_right (by exact l) f)

end SteinbergRankThree
