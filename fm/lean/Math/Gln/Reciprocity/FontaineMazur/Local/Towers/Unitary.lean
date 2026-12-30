import Gln.Reciprocity.FontaineMazur.Character.Compact.Main
import Gln.Reciprocity.FontaineMazur.Character.Trace.Operations
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Marks.Defs
import Gln.Reciprocity.FontaineMazur.Cover.SheetGroup

noncomputable section

open Matrix Function FontaineMazurTheory.Character FontaineMazurTheory.Monodromy

namespace FontaineMazurTheory.Local.Unitary

variable {J : Type} [Group J] [CompactGroup J] {S : Subgroup J} {g : J → ℂ} {r : ℕ}

theorem sum_norm_sq {A B : Matrix (Fin r) (Fin r) ℂ} (hA : A * Aᴴ = 1) (hB : B * Bᴴ = 1) :
    ∑ i : Fin r × Fin r, ‖A i.1 i.2 - B i.1 i.2‖ ^ 2 = 2 * (r - (B * Aᴴ).trace.re) := by
  have : ∑ i : Fin r × Fin r, ‖A i.1 i.2 - B i.1 i.2‖ ^ 2 = (A * Aᴴ).trace.re + (B * Bᴴ).trace.re - 2 * (B * Aᴴ).trace.re := by
    simp only [Fintype.sum_prod_type, trace, Matrix.diag, mul_apply, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    congr! 2
    simp [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [this, hA, hB]; simp; ring

structure IsRep (S : Subgroup J) (g : J → ℂ) (U : J → Matrix (Fin r) (Fin r) ℂ) : Prop where
  map_mul : ∀ {x y}, x ∈ S → y ∈ S → U (x * y) = U x * U y
  unitary : ∀ {x}, x ∈ S → U x ∈ unitaryGroup (Fin r) ℂ
  zero : ∀ {x}, x ∉ S → U x = 0
  trace : ∀ x, (U x).trace = g x
  one : g 1 = r
  re_le : ∀ x, (g x).re ≤ r
  dist_le : ∀ x y i k, ‖U x i k - U y i k‖ ^ 2 ≤ 2 * (r - (g (y * x⁻¹)).re)

theorem exists_isRep (isOpen : IsOpen (S : Set J)) (h : IsTrace S g) (cont : Continuous g) :
    ∃ (r : ℕ) (U : J → Matrix (Fin r) (Fin r) ℂ), IsRep S g U := by
  classical
  obtain ⟨r, U, -, inv, tr⟩ := Compact.exists_unitary isOpen h cont
  have unit x : U x * (U x)ᴴ = 1 := by rw [← inv, ← _root_.map_mul, mul_inv_cancel, _root_.map_one]
  have sum (x y : S) := sum_norm_sq (unit x) (unit y)
  simp only [← inv, ← _root_.map_mul, ← tr, Subgroup.coe_mul, Subgroup.coe_inv] at sum
  have le x : (g x).re ≤ r := by
    by_cases m : x ∈ S
    · simpa using (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (sum 1 ⟨x, m⟩).le
    · simp [h.zero x m]
  have entry x i k : ‖U x i k‖ ^ 2 ≤ 2 * r := by
    have : (1 : ℝ) ≤ r := mod_cast i.pos
    exact (pow_le_one₀ (norm_nonneg _) (entry_norm_bound_of_unitary (mem_unitaryGroup_iff.2 (unit x)) i k)).trans (by linarith)
  refine ⟨r, fun x => if m : x ∈ S then U ⟨x, m⟩ else 0, fun a b => ?_, fun m => ?_, fun m => dif_neg m, fun x => ?_,
    by simpa using tr 1, le, fun x y i k => ?_⟩
  · rw [dif_pos a, dif_pos b, dif_pos (mul_mem a b), ← _root_.map_mul]; rfl
  · rw [dif_pos m]; exact mem_unitaryGroup_iff.2 (unit _)
  · split_ifs with m
    exacts [(tr ⟨x, m⟩).symm, by simp [h.zero x m]]
  split_ifs with a b b
  · exact (Finset.single_le_sum (f := fun i : Fin r × Fin r => ‖U ⟨x, a⟩ i.1 i.2 - U ⟨y, b⟩ i.1 i.2‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ (i, k))).trans (sum _ _).le
  · simpa [h.zero _ (mt (S.mul_mem_cancel_right (inv_mem a)).1 b)] using entry _ i k
  · simpa [h.zero _ (mt (S.mul_mem_cancel_left b).1 (mt S.inv_mem_iff.1 a))] using entry _ i k
  · simpa using le _

theorem finiteIndex (isOpen : IsOpen (S : Set J)) : S.FiniteIndex :=
  have := S.quotient_finite_of_isOpen isOpen
  S.finiteIndex_of_finite_quotient

theorem continuous_ind (isOpen : IsOpen (S : Set J)) (cont : Continuous g) : Continuous (ind S g) := by
  have := finiteIndex isOpen
  let := Fintype.ofFinite (J ⧸ S)
  unfold ind; simp only [finsum_eq_sum_of_fintype]; fun_prop

theorem IsRep.le_ind {U : J → Matrix (Fin r) (Fin r) ℂ} (u : IsRep S g U) (isOpen : IsOpen (S : Set J)) (h : IsTrace S g) (y : J) :
    r - (g y).re ≤ (ind S g 1).re - (ind S g y).re := by
  have := finiteIndex isOpen
  obtain ⟨d, x, hx⟩ := exists_isTransversal (le_top (a := S))
  obtain ⟨i, hi, -⟩ := hx.existsUnique 1 trivial
  simp only [hx.ind_eq h.conj, Complex.re_sum, ← Finset.sum_sub_distrib, mul_one, inv_mul_cancel, u.one, Complex.natCast_re]
  rw [← h.conj (x i) (by simpa using hi) y]
  exact Finset.single_le_sum (fun i _ => sub_nonneg.2 (u.re_le ((x i)⁻¹ * y * x i))) (Finset.mem_univ i)

theorem exists_fin {m : Type} [Fintype m] [DecidableEq m] (ρ : J →* Matrix m m ℝ) (orth : ∀ x, ρ x⁻¹ = (ρ x)ᵀ) (cont : Continuous ρ) :
    ∃ (n : ℕ) (ρ' : J →* Matrix (Fin n) (Fin n) ℝ), (∀ x, ρ' x⁻¹ = (ρ' x)ᵀ) ∧ Continuous ρ' ∧
      (∀ x, (ρ' x).trace = (ρ x).trace) ∧ ∀ x, ρ' x = 1 ↔ ρ x = 1 :=
  let e := (reindexAlgEquiv ℝ ℝ (Fintype.equivFin m)).toMulEquiv
  ⟨_, e.toMonoidHom.comp ρ, fun x => congrArg e (orth x), cont.matrix_reindex _ _,
    fun x => (Fintype.equivFin m).symm.sum_comp (ρ x).diag, fun _ => e.map_eq_one_iff⟩

theorem exists_orthogonal (h : IsTrace ⊤ g) (cont : Continuous g) : ∃ (n : ℕ) (ρ : J →* Matrix (Fin n) (Fin n) ℝ),
    (∀ x, ρ x⁻¹ = (ρ x)ᵀ) ∧ Continuous ρ ∧ ∀ x, (ρ x).trace = 2 * (g x).re := by
  obtain ⟨r, U, c, tr⟩ := h.exists_unitary cont
  let Φ : Matrix (Fin r) (Fin r) ℂ →* Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ :=
    { toFun A := fromBlocks (A.map (·.re)) (A.map (-·.im)) (A.map (·.im)) (A.map (·.re))
      map_one' := by ext (i | i) (k | k) <;> by_cases e : i = k <;> simp [Matrix.one_apply, e]
      map_mul' A B := by ext (i | i) (k | k) <;> simp [mul_apply, Finset.sum_add_distrib] <;> ring }
  have cΦ : Continuous Φ := .matrix_fromBlocks (continuous_id.matrix_map (by fun_prop)) (continuous_id.matrix_map (by fun_prop))
    (continuous_id.matrix_map (by fun_prop)) (continuous_id.matrix_map (by fun_prop))
  obtain ⟨n, ρ, orth, cρ, eq, -⟩ := exists_fin (Φ.comp ((Submonoid.subtype _).comp U))
    (fun x => by ext (i | i) (k | k) <;> simp [Φ]) (cΦ.comp c.subtype_val)
  exact ⟨n, ρ, orth, cρ, fun x => by rw [eq, tr]; simp [Φ, Matrix.trace, two_mul]⟩

theorem exists_joint {n : ℕ} {Γ : Type} [Group Γ] [SheetGroup Γ] (ρ : J →* Matrix (Fin n) (Fin n) ℝ) (orth : ∀ x, ρ x⁻¹ = (ρ x)ᵀ)
    (cont : Continuous ρ) (b : J →* Γ) (cb : Continuous b) : ∃ (H : Type) (_ : Group H) (_ : SheetGroup H) (π : J →* H),
      Continuous π ∧ Surjective π ∧ ∀ x, π x = 1 ↔ b x = 1 ∧ ρ x = 1 := by
  obtain ⟨m, R, inv, c, -, ker⟩ := exists_fin (J := J)
    ⟨⟨fun x => fromBlocks (SheetGroup.rep (b x)) 0 0 (ρ x), by simp⟩, by simp [fromBlocks_multiply]⟩
    (by simp [fromBlocks_transpose, orth, SheetGroup.rep_inv])
    ((SheetGroup.continuous_rep.comp cb).matrix_fromBlocks continuous_const continuous_const cont)
  let m : MeasurableSpace (J ⧸ R.ker) := borel _
  have : BorelSpace (J ⧸ R.ker) := ⟨rfl⟩
  refine ⟨J ⧸ R.ker, _, .ofRep (QuotientGroup.lift _ R le_rfl) (QuotientGroup.forall_mk.2 inv)
    ((QuotientGroup.isQuotientMap_mk _).continuous_iff.2 c) ((injective_iff_map_eq_one _).2 <| QuotientGroup.forall_mk.2 fun x e =>
      (QuotientGroup.eq_one_iff x).2 e), QuotientGroup.mk' _, QuotientGroup.continuous_mk, QuotientGroup.mk'_surjective _,
    fun x => (QuotientGroup.eq_one_iff x).trans ((ker x).trans ?_)⟩
  change fromBlocks (SheetGroup.rep (b x)) 0 0 (ρ x) = 1 ↔ _
  rw [← fromBlocks_one]
  exact fromBlocks_inj.trans (by simp [map_eq_one_iff _ SheetGroup.injective_rep])

end FontaineMazurTheory.Local.Unitary
