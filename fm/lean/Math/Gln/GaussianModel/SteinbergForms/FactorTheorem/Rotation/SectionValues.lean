import Gln.GaussianModel.SteinbergForms.FactorTheorem.Rotation.OneMatrixFunctions
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Forms.ZariskiDenseOrbits

namespace SteinbergForms.Rotation
open Maass SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergForms.Lam Filter Function IsUltrametricDist Finset
open Factor.Forms (slashes)
open SteinbergRankThree (ℓ)
open scoped NNReal MatrixGroups

noncomputable section
variable [SteinbergRankThree.Datum] {m R : ℕ} {ι τ Λ Λ' : Type} [CommRing Λ] [Algebra Cl Λ] [CommRing Λ'] [Algebra Cl Λ'] {Y : ι → Fin (m + 1) → Λ} {κ : ι → ℕ}

def row (Y : Fin (m + 1) → Λ) (a : Fin (m + 1) → ℚ_[ℓ]) : Λ := ∑ k, algebraMap _ Cl (a k) • Y k
def Good (Y : ι → Fin (m + 1) → Λ) : Prop := ∀ e, ∀ a ≠ 0, IsUnit (row (Y e) a)

theorem map_row (ψ : Λ →ₐ[Cl] Λ') (Y : Fin (m + 1) → Λ) (a) : ψ (row Y a) = row (fun k => ψ (Y k)) a := by simp only [row, map_sum, map_smul]
theorem row_vec (y : Hs m) (a) : row y.vec a = y.form a := by simp [row, Hs.form_apply, Algebra.smul_def]
theorem Good.last (h : Good Y) (e) : IsUnit (Y e (.last m)) := by simpa [row, Pi.single_apply] using h e (Pi.single (.last m) 1) (by simp)
theorem Good.map (h : Good Y) (ψ : Λ →ₐ[Cl] Λ') : Good fun e k => ψ (Y e k) := fun e a n => map_row ψ .. ▸ (h e a n).map ψ
theorem good_vec (y : ι → Hs m) : Good fun e => (y e).vec := by simp [Good, row_vec]

variable [Fintype ι] {φ : Reg (ι → Hs m) →ₐ[Cl] Λ} {f : Reg (ι → Hs m)}

def Takes (Y : ι → Fin (m + 1) → Λ) (φ : Reg (ι → Hs m) →ₐ[Cl] Λ) : Prop := ∀ e (k : Fin m), φ (co ⟨e, k⟩) * Y e (.last m) = Y e k.castSucc

theorem Good.exists_takes (h : Good Y) : ∃ φ, Takes Y φ := by
  classical
  choose u e using fun e => (h.last e).exists_left_inv
  refine (exists_hom (P := ι → Hs m) (fun v : Σ _ : ι, Fin m => u v.1 * Y v.1 v.2.castSucc) fun q w => ?_).imp fun φ k _ _ => by rw [k, mul_right_comm, e, one_mul]
  obtain ⟨j, _, ⟨a, n, rfl⟩, k⟩ := Set.mem_iUnion.1 w
  obtain rfl : row (Fin.snoc (fun k => .X ⟨j, k⟩) 1) a = q := MvPolynomial.funext fun x => .trans (by
    simp only [row, map_sum, MvPolynomial.smul_eval]; simp [Hs.wall, Fin.sum_univ_castSucc, Algebra.smul_def]) (congrFun k x)
  convert (IsUnit.of_mul_eq_one _ (e j)).mul (h j a (by rintro rfl; simp at n)) using 1
  rw [map_row]; simp [row, Fin.sum_univ_castSucc, mul_add, mul_sum, e]

theorem Takes.unique {ψ} (a : Takes Y φ) (b : Takes Y ψ) (h : Good Y) : φ = ψ := hom_ext fun v => (h.last v.1).mul_right_cancel ((a ..).trans (b ..).symm)

@[irreducible] def value (κ : ι → ℕ) (Y : ι → Fin (m + 1) → Λ) (f : Reg (ι → Hs m)) : Λ :=
  Classical.epsilon fun x => ∀ φ, Takes Y φ → (∏ e, Y e (.last m) ^ κ e) * x = φ f

theorem Takes.value_eq (t : Takes Y φ) (h : Good Y) {x} : value κ Y f = x ↔ (∏ e, Y e (.last m) ^ κ e) * x = φ f := by
  have u : IsUnit (∏ e, Y e (.last m) ^ κ e) := IsUnit.prod_univ_iff.2 fun e => (h.last e).pow _
  have := Classical.epsilon_spec (p := fun x => ∀ φ, Takes Y φ → (∏ e, Y e (.last m) ^ κ e) * x = φ f)
    (Exists.imp (fun _ e _ k => t.unique k h ▸ e.symm) (u.dvd (a := φ f))) φ t
  rw [value, ← this, u.mul_right_inj, eq_comm]

theorem Takes.mul_value (t : Takes Y φ) (h : Good Y) (κ f) : (∏ e, Y e (.last m) ^ κ e) * value κ Y f = φ f := (t.value_eq h).1 rfl

open Classical in
def multiSlashAction (k : ι → ℕ) (h : ι → SL(m + 1, ℚ_[ℓ])) (f : Reg (ι → Hs m)) : Reg (ι → Hs m) :=
  ⟨slashes k h f, Eventually.mono f.2 fun _ a => Factor.Forms.isFn_slashes a k h⟩

open Classical in
def mover (h : ι → SL(m + 1, ℚ_[ℓ])) : Reg (ι → Hs m) →ₐ[Cl] Reg (ι → Hs m) := (Factor.Forms.isFn_smuls (𝕜 := ⊥) h).isReg.pull

theorem multiSlashAction_eq (k h) (f : Reg (ι → Hs m)) : multiSlashAction k h f = multiSlashAction k h 1 * mover h f := by ext; simp [multiSlashAction, slashes, mover]

namespace Good
variable (h : Good Y)
include h

theorem map_value (ψ : Λ →ₐ[Cl] Λ') : ψ (value κ Y f) = value κ (fun e k => ψ (Y e k)) f := by
  obtain ⟨φ, t⟩ := h.exists_takes
  have : Takes (fun e k => ψ (Y e k)) (ψ.comp φ) := fun e k => by simpa using congr(ψ $(t e k))
  exact ((this.value_eq (h.map ψ)).2 (by simpa using congr(ψ $(t.mul_value h κ f)))).symm

theorem value_sub (f g) : value κ Y (f - g) = value κ Y f - value κ Y g :=
  let ⟨_, t⟩ := h.exists_takes; (t.value_eq h).2 (by simp [mul_sub, t.mul_value h])

theorem value_smul {c : ι → Cl} (n : ∀ e, c e ≠ 0) : value κ (fun e k => c e • Y e k) f = (∏ e, (c e)⁻¹ ^ κ e) • value κ Y f := by
  obtain ⟨φ, t⟩ := h.exists_takes
  have : Takes (fun e k => c e • Y e k) φ := fun e k => by simp [t e k]
  refine (this.value_eq fun e a z => ?_).2 ?_
  · convert ((n e).isUnit.map (algebraMap Cl Λ)).mul (h e a z) using 1
    simp only [row, mul_sum, Algebra.smul_def, mul_left_comm]
  · simp only [smul_pow, prod_smul, smul_mul_smul_comm, t.mul_value h, ← prod_mul_distrib]; simp [n]

theorem value_move (k : ι → ℕ) (s : ι → SL(m + 1, ℚ_[ℓ])) :
    value (fun e => (m + 1) * k e) (fun e j => row (Y e) (s e j)) f = value (fun e => (m + 1) * k e) Y (multiSlashAction k s f) := by
  obtain ⟨φ, t⟩ := h.exists_takes
  let F (e a) : Reg (ι → Hs m) := ⟨fun z => (z e).form a, (Hs.isFn_form (𝕜 := ⊥) (isFn_apply e) a).isReg⟩
  have form (e a) : row (Y e) a = φ (F e a) * Y e (.last m) := by
    rw [show F e a = row (Fin.snoc (fun k => co (P := ι → Hs m) ⟨e, k⟩) 1) a by
      ext z; simp [F, row, Hs.form_apply, Fin.sum_univ_castSucc, Hs.coord_eq, Hs.vec_last], map_row]
    simp [row, Fin.sum_univ_castSucc, add_mul, sum_mul, t _ _]
  have : Takes (fun e j => row (Y e) (s e j)) (φ.comp (mover s)) := fun e j => by
    simp only [form, AlgHom.comp_apply, ← mul_assoc, ← map_mul]; refine congrArg (φ · * _) ?_; ext z
    change ((s e).toGL • z e).vec j.castSucc * (z e).factor (s e).toGL = (z e).form ((s e).toGL j.castSucc)
    rw [Hs.vec_smul, mul_comm, mul_inv_cancel_left₀ (Hs.factor_ne_zero _ _)]
  refine (this.value_eq fun e a n => ?_).2 ?_
  · convert h e (Matrix.vecMul a (s e)) fun z => n (Matrix.vecMul_injective_of_isUnit (s e).toGL.isUnit (by simpa using z)) using 1
    simp only [row, Matrix.vecMul, dotProduct, map_sum, map_mul, sum_smul, smul_sum, mul_smul]; exact sum_comm
  simp only [form, mul_pow, prod_mul_distrib, mul_assoc, t.mul_value h, ← map_pow, ← map_prod, ← map_mul, AlgHom.comp_apply]
  refine congrArg φ ?_; ext z
  have n (e) : (z e).form (s e (.last m)) ≠ 0 := Hs.factor_ne_zero (s e).toGL _
  simp [F, mover, multiSlashAction, slashes, outer, Lam.slash, Hs.factor, pow_mul, prod_eq_zero_iff, n]

end Good

theorem value_mem (A : Subalgebra Cl Λ) (y : ∀ e k, Y e k ∈ A) (h : ∀ e, ∀ a ≠ 0, ∃ u ∈ A, row (Y e) a * u = 1) : value κ Y f ∈ A := by
  have : Good fun e k => (⟨_, y e k⟩ : A) := fun e a n => let ⟨u, k, q⟩ := h e a n
    .of_mul_eq_one ⟨u, k⟩ (Subtype.ext ((congrArg (· * u) (map_row A.val ..)).trans q))
  exact (congrArg (· ∈ A) (this.map_value (κ := κ) (f := f) A.val)).mp (Subtype.prop _)

theorem value_vec (y : ι → Hs m) : value κ (fun e => (y e).vec) f = f.1 y :=
  (Takes.value_eq (φ := (Pi.evalAlgHom _ _ y).comp (Reg _).val) (by simp [Takes, Hs.vec_last, Hs.coord_eq]) (good_vec y)).2 (by simp [Hs.vec_last])

open MvPowerSeries (coeff C X)
variable [Fintype τ] {Z : ι → Fin (m + 1) → Cl} {L L' : ι → Fin (m + 1) → τ → Cl}

def lin (c : Cl) (l : τ → Cl) : MvPowerSeries τ Cl := C c + ∑ t, l t • X t

@[simp] theorem constantCoeff_lin (c) (l : τ → Cl) : (lin c l).constantCoeff = c := by simp [lin]

theorem sum_smul_lin (a c : Fin (m + 1) → Cl) (l : _ → τ → Cl) : ∑ k, a k • lin (c k) (l k) = lin (∑ k, a k * c k) fun t => ∑ k, a k * l k t := by
  simp only [lin, smul_add, sum_add_distrib, smul_sum, sum_smul, mul_smul]
  rw [sum_comm]; simp [MvPowerSeries.smul_eq_C_mul]

theorem row_lin (c : Fin (m + 1) → Cl) (l : _ → τ → Cl) (a) : row (fun k => lin (c k) (l k)) a = lin (row c a) fun t => row (l · t) a := sum_smul_lin ..

omit [Fintype ι] in
theorem Good.lin (h : Good Z) (L : ι → _ → τ → Cl) : Good fun e k => lin (Z e k) (L e k) := fun e a n => by
  simpa [MvPowerSeries.isUnit_iff_constantCoeff, row_lin] using h e a n

omit [Fintype τ] in
theorem coeff_mul_fn [DecidableEq τ] (F G : Cl → MvPowerSeries τ Cl) (d) :
    (fun c => coeff d ((F * G) c)) = ∑ p ∈ antidiagonal d, (fun c => coeff p.1 (F c)) * fun c => coeff p.2 (G c) := by ext; simp [MvPowerSeries.coeff_mul]

def graded (T : Finset τ) : Subalgebra Cl (Cl → MvPowerSeries τ Cl) where
  carrier := {G | ∀ d, (fun c => coeff d (G c)) ∈ polys (∑ t ∈ T, d t)}
  add_mem' a b d := add_mem (a d) (b d)
  mul_mem' a b d := by
    classical
    rw [coeff_mul_fn]
    exact sum_mem fun p k => polys_mono (by simp [← mem_antidiagonal.1 k, sum_add_distrib]) (mul_mem_polys (a p.1) (b p.2))
  algebraMap_mem' _ _ := const_mem_polys _

theorem lin_mem_graded {T : Finset τ} {l' : τ → Cl} (o : ∀ t ∉ T, l' t = 0) (z l) : (fun c : Cl => lin z (l + c • l')) ∈ graded T := fun d => by
  classical
  rw [show (fun c : Cl => coeff d (lin z (l + c • l'))) = (fun _ => coeff d (lin z l)) + ∑ t, (l' t * coeff d (X t)) • fun c => c by
    ext c; simp only [lin, map_add, map_sum, map_smul, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, add_mul, sum_add_distrib, add_assoc, mul_rotate c]]
  refine add_mem (const_mem_polys _) (sum_mem fun t _ => ?_)
  by_cases q : t ∈ T; swap; · simp [o t q]
  by_cases e : d = .single t 1; swap; · simp [e, MvPowerSeries.coeff_X]
  exact Submodule.smul_mem _ _ ⟨.X, by simp [e, q, Finsupp.single_apply], by simp⟩

omit [Fintype τ] in
theorem mem_graded {T : Finset τ} {F G} {z} (w : F ∈ graded T) (e : ∀ c, coeff 0 (F c) = z) (n : z ≠ 0) (s : F * G ∈ graded T) : G ∈ graded T := fun d => by
  classical
  induction d using WellFoundedLT.induction with | _ d ih =>
  replace s := s d
  rw [coeff_mul_fn, ← add_sum_erase _ _ (a := (0, d)) (by simp), Submodule.add_mem_iff_left] at s
  · simp only [e] at s; exact (Submodule.smul_mem_iff _ n).1 s
  refine sum_mem fun p k => ?_
  obtain ⟨n, k⟩ := mem_erase.1 k
  obtain rfl := mem_antidiagonal.1 k
  exact polys_mono (by simp [sum_add_distrib]) (mul_mem_polys (w p.1) (ih p.2 (by simpa [Prod.ext_iff, pos_iff_ne_zero] using n)))

theorem Good.mem_polys (h : Good Z) {T : Finset τ} (o : ∀ e k, ∀ t ∉ T, L' e k t = 0) (d : τ →₀ ℕ) :
    (fun c : Cl => coeff d (value κ (fun e k => Rotation.lin (Z e k) (L e k + c • L' e k)) f)) ∈ polys (∑ t ∈ T, d t) := by
  obtain ⟨Y, y, eq⟩ : ∃ Y : ι → Fin (m + 1) → Cl → MvPowerSeries τ Cl, (∀ e k, Y e k ∈ graded T) ∧ ∀ e k c, Y e k c = Rotation.lin (Z e k) (L e k + c • L' e k) :=
    ⟨_, fun e k => lin_mem_graded (o e k) (Z e k) (L e k), fun _ _ _ => rfl⟩
  have ev (e a c) : row (Y e) a c = row (Y e · c) a := map_row (Pi.evalAlgHom Cl (fun _ => MvPowerSeries τ Cl) c) (Y e) a
  simp only [eq] at ev
  have good : Good Y := fun e a n => Pi.isUnit_iff.2 fun c => by rw [ev]; exact h.lin (fun e k => L e k + c • L' e k) e a n
  have val (c) := good.map_value (κ := κ) (f := f) (Pi.evalAlgHom Cl (fun _ => MvPowerSeries τ Cl) c)
  simp only [Pi.evalAlgHom_apply, eq] at val
  simp only [← val]
  refine value_mem (κ := κ) (f := f) (graded T) y (fun e a n => (good e a n).exists_right_inv.imp fun u q => ⟨?_, q⟩) d
  exact mem_graded (F := row (Y e) a) (sum_mem fun k _ => (graded T).smul_mem (y e k) _) (by simp [ev, row_lin]) (h e a n).ne_zero (by rw [q]; exact one_mem _)

theorem coeff_value_le {y : ι → Hs m} {c : ℕ} {B} (v : y ∈ region _ R) (l : ∀ e k t, ‖L e k t‖₊ ≤ ℓ ^ c) (b : ∀ y ∈ region _ R, ‖f.1 y‖₊ ≤ B) (d) :
    ‖coeff d (value κ (fun e k => lin ((y e).vec k) (L e k)) f)‖₊ ≤ B * (ℓ ^ (2 * R + 1 + c)) ^ d.degree := by
  classical
  have pos := ell_pos
  rw [mem_region_pi] at v
  rw [← mul_inv_le_iff₀ (by positivity), ← inv_pow, ← inv_pow]
  refine cauchy_of_sums (fun x s => ?_) d
  let A : Subalgebra Cl (MvPowerSeries τ Cl × Cl) :=
    { carrier := {G | Sums G.1 x G.2}, add_mem' := Sums.add, mul_mem' := Sums.mul, algebraMap_mem' := sums_C }
  let Y (e k) := (lin ((y e).vec k) (L e k), (y e).vec k + ∑ t, L e k t * x t)
  have mem (e k) : Y e k ∈ A := by
    convert add_mem (A.algebraMap_mem ((y e).vec k)) (sum_mem fun t (_ : t ∈ univ) => A.smul_mem (x := (X t, x t)) (sums_X t) (L e k t)) using 1
    ext1 <;> simp [Y, lin, Prod.fst_sum, Prod.snd_sum, MvPowerSeries.algebraMap_apply]
  choose u one p reg eq using fun e => @near_subset_wide _ _ _ _ (v e) (1 + .of fun a b => if b = .last m then ∑ t, L e a t * x t else 0) fun a b => by
    rw [add_sub_cancel_left, Matrix.of_apply]; split
    exacts [nnnorm_sum_le_of_forall_le fun t _ => by grw [nnnorm_mul, l, s]; apply le_of_eq; simp only [inv_pow]; field, by simp]
  replace eq (e k) : (Y e k).2 = u e • (p e).1.vec k := by
    have := congr(Matrix.mulVec $(eq e) (y e).vec k)
    rw [Matrix.smul_mulVec, chart_mulVec, Matrix.add_mulVec, Matrix.one_mulVec] at this
    simpa [Matrix.mulVec, dotProduct, Hs.vec_last] using this.symm
  have ne (e) : u e ≠ 0 := fun k => by simpa [k] using one e
  have fst (e a) : (row (Y e) a).1 = lin ((y e).form a) fun t => row (L e · t) a := by
    rw [← row_vec, ← row_lin]; exact map_row (.fst Cl _ _) (Y e) a
  have snd (e a) : (row (Y e) a).2 = u e * (p e).1.form a := (map_row (.snd Cl (MvPowerSeries τ Cl) Cl) (Y e) a).trans (by
    simp only [AlgHom.snd_apply, eq, ← row_vec, row, smul_eq_mul, mul_sum, mul_left_comm])
  have inv (e a) (n : a ≠ 0) : row (Y e) a * (row (Y e) a)⁻¹ = 1 :=
    Prod.ext (MvPowerSeries.mul_inv_cancel _ (by simpa [fst])) (mul_inv_cancel₀ (by simp [snd, ne, n]))
  have good : Good Y := fun e a n => .of_mul_eq_one _ (inv e a n)
  have : Sums (AlgHom.fst Cl _ _ (value κ Y f)) x (AlgHom.snd Cl _ _ (value κ Y f)) := value_mem A mem fun e a n => ⟨_, ?_, inv e a n⟩
  · rw [good.map_value, good.map_value] at this
    refine ⟨_, this, ?_⟩
    simp only [AlgHom.snd_apply, eq]
    rw [(good_vec _).value_smul ne, value_vec]
    simpa [one] using b _ (mem_region_pi.2 fun e => (mem_region_prod.1 (reg e)).1)
  refine Sums.inv (s := (ℓ : ℝ≥0)⁻¹ ^ (R + c)) (show row (Y e) a ∈ A from sum_mem fun k _ => A.smul_mem (mem e k) _) (by simpa [fst]) s
    (pow_lt_pow_right_of_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ one_lt_ell) (by omega)) fun α => ?_
  rw [fst, constantCoeff_lin, ← le_div_iff₀ (by positivity), lin, map_add, map_sum]
  refine (nnnorm_add_le_max ..).trans (max_le (by rw [MvPowerSeries.coeff_C]; split <;> simp_all) (nnnorm_sum_le_of_forall_le fun t _ => ?_))
  rw [map_smul, MvPowerSeries.coeff_X]; split; swap; · simp
  subst α
  rw [smul_eq_mul, mul_one, Finsupp.degree_single]
  refine nnnorm_sum_le_of_forall_le fun k _ => ?_
  grw [nnnorm_smul, nnnorm_algebraMap', l, nnnorm_le_pi_nnnorm a, (y e).le_height_mul_form, mem_region_iff_height.1 (v e)]
  apply le_of_eq; rw [inv_pow]; field

omit [SteinbergRankThree.Datum] [Algebra Cl Λ] [Fintype τ]

def below (d : τ →₀ ℕ) (I : Ideal Λ) : Ideal (MvPowerSeries τ Λ) where
  carrier := {G | ∀ e ≤ d, coeff e G ∈ I}
  zero_mem' := by simp
  add_mem' a b e l := add_mem (a e l) (b e l)
  smul_mem' c G h e l := by
    classical
    rw [smul_eq_mul, MvPowerSeries.coeff_mul]; exact sum_mem fun p k => I.mul_mem_left _ (h _ ((le_add_self.trans (mem_antidiagonal.1 k).le).trans l))

theorem pow_le_below {T : Finset τ} {d : τ →₀ ℕ} {n} (l : ∑ t ∈ T, d t < n) (I : Ideal Λ) : .span (X '' T) ^ n ≤ below d I := by
  classical
  induction n generalizing d with
  | zero => simp at l
  | succ n ih =>
    rw [pow_succ', ← Ideal.span_eq (_ ^ n), Ideal.span_mul_span, Ideal.span_le]
    rintro _ ⟨_, ⟨t, k, rfl⟩, G, g, rfl⟩ e le
    beta_reduce
    rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul]; split; swap; · simp
    obtain ⟨e, rfl⟩ := exists_add_of_le ‹Finsupp.single t 1 ≤ e›
    have := (sum_le_sum fun t (_ : t ∈ T) => le t).trans_lt l
    simpa using ih (d := e) (by simpa [sum_add_distrib, mem_coe.1 k, add_comm 1, Finsupp.single_apply] using this) g e le_rfl

end
end SteinbergForms.Rotation
