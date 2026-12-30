import Gln.GaussianModel.SteinbergForms.FactorTheorem.Rotation.VanishingOnNet
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Rotation.SectionValues

namespace SteinbergForms.Rotation
open Maass SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergForms.Lam Filter Function IsUltrametricDist Finset
open Length (MatrixEntryIndex₃ up rowAt)
open Factor.Forms (canonicalWeightNorm)
open MvPowerSeries (coeff C X mapAlgHom)
open SteinbergRankThree (ℓ)
open scoped NNReal MatrixGroups Matrix

noncomputable section

theorem eventually_forall {α X : Type*} [Nonempty X] {l : Filter α} {p : α → X → Prop} (h : ∀ x : α → X, ∀ᶠ i in l, p i (x i)) : ∀ᶠ i in l, ∀ x, p i x :=
  (h fun i => Classical.epsilon (¬p i ·)).mono fun i k x => by_contra fun n => Classical.epsilon_spec (p := (¬p i ·)) ⟨x, n⟩ k

variable [SteinbergRankThree.Datum] {σ : Scale} {m R J : ℕ} {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]

theorem exists_inv_of_near {M : MatrixEntryIndex₃ m} (h : M ∈ near (J + 1)) : ∃ B : MatrixEntryIndex₃ m, M * B = 1 ∧ ∀ a b, ‖B a b‖₊ ≤ 1 := by
  have le (v : Fin (m + 1) → Cl) : ‖v‖₊ ≤ ‖M *ᵥ v‖₊ := by
    have : ‖v‖₊ ≤ ‖M *ᵥ v‖₊ ⊔ (ℓ : ℝ≥0)⁻¹ ^ 1 * ‖v‖₊ := pi_nnnorm_le_iff.2 fun a => by
      rw [show v a = (M *ᵥ v) a - ∑ b, (M - 1) a b * v b by simp [sub_mul, Matrix.one_apply, Matrix.mulVec, dotProduct]]
      exact nnnorm_sub_le_of_le (le_sup_of_le_left (nnnorm_le_pi_nnnorm ..)) (le_sup_of_le_right (nnnorm_sum_le_of_forall_le fun b _ =>
        (nnnorm_mul ..).trans_le (mul_le_mul' (near_anti (by omega) h a b) (nnnorm_le_pi_nnnorm ..))))
    exact not_lt.1 fun l => this.not_gt (max_lt l (mul_lt_of_lt_one_left (pos_of_gt l) (by simpa using inv_lt_one_of_one_lt₀ one_lt_ell)))
  obtain ⟨B, e⟩ := (Matrix.mulVec_injective_iff_isUnit (A := M).1 fun u v e => by simpa [Matrix.mulVec_sub, e, sub_eq_zero] using le (u - v)).exists_right_inv
  exact ⟨B, e, fun a b => (nnnorm_le_pi_nnnorm (B · b) a).trans ((le _).trans (pi_nnnorm_le_iff.2 fun c =>
    nnnorm_le_of_near (M := M * B) (J := 0) (e ▸ one_mem_near) c b))⟩

variable (ι τ) in
structure Layout where
  side : ι → Fin 2
  moves : ι → Bool
  parent : ι → Option ι
  block : τ → ι
  fixed {e p} : parent e = some p → moves p = false ∧ side p = side e

namespace Layout
variable (S : Layout ι τ) (z : Fin 2 → Hs m) (k : ι → ℕ) (L : ι → Fin (m + 1) → τ → Cl) (d : τ →₀ ℕ) (f : Reg (ι → Hs m))

structure Fits : Prop where
  last (e t) : L e (.last m) t = 0
  le (e a t) : ‖L e a t‖₊ ≤ 1
  side {e t} (a) : S.side (S.block t) ≠ S.side e → L e a t = 0
  off {e t} (a) : S.block t ≠ e → L e a t = (S.parent e).elim 0 (L · a t)

def each {α : Type*} [One α] (M : Fin 2 → α) (e : ι) : α := if S.moves e then M (S.side e) else 1

def ideal (e : ι) : Ideal (Reg (ι → Hs m)) :=
  .span (.range fun a : Fin m => co (P := ι → Hs m) (Sigma.mk e a) - (S.parent e).elim (algebraMap _ _ (coord (z (S.side e)) a)) (fun p => co (P := ι → Hs m) ⟨p, a⟩))

def base (e a) := lin ((z (S.side e)).vec a) (L e a)

def test (M : Fin 2 → MatrixEntryIndex₃ m) : Cl := coeff d (value (fun e => (m + 1) * k e) (fun e a => ∑ b, S.each M e a b • S.base z L e b) f)

def generic (e : ι) (a : Fin (m + 1)) : MvPowerSeries τ (Localization (denoms z)) := if S.moves e then
  ∑ b, C (algebraMap _ _ (entryPoly (S.side e) a b)) * mapAlgHom (Algebra.ofId Cl _) (S.base z L e b) else mapAlgHom (Algebra.ofId Cl _) (S.base z L e a)

variable {S z k L d f} {M : Fin 2 → MatrixEntryIndex₃ m}

theorem test_eq : S.test z k L d f M =
    coeff d (value (fun e => (m + 1) * k e) (fun e a => lin ((S.each M e *ᵥ (z (S.side e)).vec) a) fun t => ∑ b, S.each M e a b * L e b t) f) := by
  simp only [test, base, sum_smul_lin]; rfl

omit [Fintype ι] [DecidableEq ι] [Fintype τ] in
theorem good_on (h : ∀ j, M j ∈ dom (z j)) : Good fun e => S.each M e *ᵥ (z (S.side e)).vec := fun e a n => by
  have : S.each M e ∈ dom (z (S.side e)) := by unfold each; split; exacts [h _, by simp [dom]]
  simpa [row, Length.rowAt_apply, Algebra.smul_def] using this a n

theorem good (h : ∀ j, M j ∈ dom (z j)) : Good fun e a => ∑ b, S.each M e a b • S.base z L e b := by
  simp only [base, sum_smul_lin]; exact (good_on h).lin _

theorem test_moved (h : ∀ j, M j ∈ dom (z j)) (s) : S.test z k L d f (moved s M) = S.test z k L d (multiSlashAction k (S.each s) f) M := by
  rw [test, test, ← (good h).value_move]; congr! 4 with e a
  rw [show S.each (moved s M) e = up (S.each s e).toGL * S.each M e by unfold each; split <;> simp [moved]]
  simp only [row, Matrix.mul_apply, sum_smul, smul_sum, mul_smul]; exact sum_comm

theorem good_generic : Good (S.generic z L) := fun e a n => by
  unfold generic; split; swap
  · exact ((good_vec fun e => z (S.side e)).lin L).map _ e a n
  rw [MvPowerSeries.isUnit_iff_constantCoeff]
  convert IsLocalization.map_units (M := denoms z) (Localization (denoms z)) ⟨_, Submonoid.subset_closure ⟨S.side e, a, n, rfl⟩⟩ using 1
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ← IsScalarTower.toAlgHom_apply Cl (MvPolynomial _ _)]
  simp only [row, rowPoly, map_sum, LinearMap.map_smul_of_tower, map_smul, MvPowerSeries.coeff_C_mul]
  congr! 3 with k _ b
  rw [Algebra.smul_def, mul_comm]; simp [base, MvPowerSeries.mapAlgHom_apply]

theorem test_of_mul {p} {q : denoms z} (e : coeff d (value (fun e => (m + 1) * k e) (S.generic z L) f) * algebraMap _ _ q.1 = algebraMap _ _ p)
    (h : ∀ j, M j ∈ dom (z j)) : S.test z k L d f M = MvPolynomial.eval (ent M) p / MvPolynomial.eval (ent M) q := by
  obtain ⟨ψ, v⟩ : ∃ ψ : Localization (denoms z) →ₐ[Cl] Cl, ∀ p, ψ (algebraMap _ _ p) = MvPolynomial.eval (ent M) p :=
    ⟨IsLocalization.liftAlgHom (f := MvPolynomial.aeval (ent M)) fun q : denoms z => (eval_denom_ne q.2 h).isUnit, IsLocalization.lift_eq _⟩
  rw [eq_div_iff (eval_denom_ne q.2 h), ← v, ← v, ← e, map_mul]; congr 1
  refine .trans ?_ (congrArg (coeff d) (good_generic.map_value (mapAlgHom ψ))).symm
  rw [test]; congr! 4 with e a
  ext d; unfold generic each; split <;> simp [v, Matrix.one_apply, MvPowerSeries.mapAlgHom_apply]

theorem tame (h : S.Fits L) {D : Fin 2 → ℕ} (a : ∀ j, ∑ e with S.moves e ∧ S.side e = j, (m + 1) * k e ≤ D j)
    (b : ∀ j, ∑ t with S.side (S.block t) = j, d t ≤ D j) (s) : Tame₂ z D fun M => S.test z k L d f (moved s M) := by
  have eq {M} (h) := test_moved (S := S) (z := z) (k := k) (L := L) (d := d) (f := f) (M := M) h s
  generalize multiSlashAction k (S.each s) f = g at eq
  obtain ⟨⟨p, q⟩, e⟩ := IsLocalization.surj (denoms z) (coeff d (value (fun e => (m + 1) * k e) (S.generic z L) g))
  refine ⟨⟨p, q, q.2, fun M h => (eq h).trans (test_of_mul e h)⟩, fun j => ⟨_, a j, fun c n M v => ?_⟩, fun j y B M v => polys_mono (b j) ?_⟩
  · rw [eq v, eq (update_mem_dom v fun a h => by simpa [n] using v j a h), test, test, ← smul_eq_mul, ← map_smul, ← prod_pow_eq_pow_sum, prod_filter]
    convert congrArg (coeff d) ((good (S := S) (L := L) v).value_smul (κ := fun e => (m + 1) * k e) (f := g)
      (c := fun e => if S.moves e ∧ S.side e = j then c else 1) fun e => by split <;> simp [n]) using 4 with e e
    · funext a; unfold each; by_cases x : S.moves e <;> by_cases y : S.side e = j <;> simp [x, y, smul_sum, mul_smul]
    · split <;> simp
  have v' (c : Cl) := update_mem_dom v (chart_mem (z := z j) (y, c • B))
  convert (good_on (S := S) (v' 0)).mem_polys (κ := fun e => (m + 1) * k e) (f := g) (T := {t | S.side (S.block t) = j})
    (L := fun e a t => ∑ b, S.each (update M j (chart (z j) (y, 0))) e a b * L e b t)
    (L' := fun e a t => if S.moves e ∧ S.side e = j then ∑ b, B a b * L e b.castSucc t else 0)
    (fun e a t n => ite_eq_right_iff.2 fun q => by simp [h.side (e := e) (t := t) _ (by simpa [q.2] using n)]) d using 2 with c
  rw [eq (v' c), test_eq]; congr! 5 with e a
  all_goals unfold each; by_cases x : S.moves e <;> by_cases y : S.side e = j <;> simp [x, y, funext_iff, Fin.sum_univ_castSucc, h.last, mul_sum, mul_assoc]

theorem test_le (h : S.Fits L) (v : ∀ j, z j ∈ region (Hs m) R) (w : ∀ j, M j ∈ wide (z j) R) {B} (b : ∀ y ∈ region _ R, ‖f.1 y‖₊ ≤ B) :
    ‖S.test z k L d f M‖₊ ≤ B * (ℓ ^ (2 * R + 1 + (R + R))) ^ d.degree := by
  have this (e) : S.each M e ∈ wide (z (S.side e)) R := by unfold each; split; exacts [w _, near_subset_wide (v _) one_mem_near]
  choose u one p reg eq using this
  have ne (e) : u e ≠ 0 := fun k => by simpa [k] using one e
  simp only [mem_region_prod, mem_region_pi, mem_region_line] at reg
  have q (e a) : ∑ b, chart (z (S.side e)) (p e) a b * (z (S.side e)).vec b = (p e).1.vec a := congrFun (chart_mulVec _) a
  simp only [test, ← eq, Matrix.smul_apply, smul_assoc, ← smul_sum, base, sum_smul_lin, q]
  rw [((good_vec _).lin _).value_smul ne, map_smul, nnnorm_smul]
  refine mul_le_of_le_one_of_le (by simp [one]) (coeff_value_le (mem_region_pi.2 fun e => (reg e).1) (fun e a t => nnnorm_sum_le_of_forall_le fun c _ => ?_) b d)
  have l : (ℓ : ℝ≥0) ^ R ≤ ℓ ^ (R + R) := pow_le_pow_right₀ one_lt_ell.le (by omega)
  grw [nnnorm_mul, h.le, mul_one]
  refine c.lastCases ?_ fun c => by simpa using ((reg e).2 a c).trans l
  simp only [chart, Matrix.of_apply, Fin.snoc_last]
  exact nnnorm_sub_le_of_le (by grw [Hs.vec_le_height, mem_region_iff_height.1 (reg e).1, l]) (nnnorm_sum_le_of_forall_le fun c _ => by
    grw [nnnorm_mul, (reg e).2, Hs.vec_le_height, mem_region_iff_height.1 (v _), pow_add])

variable (m) in
def entries (j : Fin 2) : Ideal (MvPolynomial (Entry m) Cl) := .span (.X '' ({v | v.1 = j} : Finset (Entry m)))

theorem map_ideal_le (h : S.Fits L) {φ} (t : Takes (S.generic z L) φ) (e) : (S.ideal z e).map φ ≤
    .span (X '' ({t | S.block t = e} : Finset τ)) ⊔ if S.moves e then ((entries m (S.side e)).map (algebraMap _ _)).map C else ⊥ := by
  set I : Ideal (MvPowerSeries τ (Localization (denoms z))) := _ ⊔ _
  let π := Ideal.Quotient.mkₐ Cl I
  have zero {G} : π G = 0 ↔ G ∈ I := Ideal.Quotient.eq_zero_iff_mem
  let ρ := π.comp (mapAlgHom (Algebra.ofId Cl _))
  have val (p) (l : S.moves p → p = e) (a) : π (S.generic z L p a) = ρ (S.base z L p a) := by
    unfold generic; split; swap; · rfl
    obtain rfl := l ‹_›
    have this (b) : π (C (algebraMap _ _ (entryPoly (S.side p) a b))) = if a = b then 1 else 0 := by
      rw [entryPoly, map_add, map_add, map_add, zero.2 (Ideal.mem_sup_right _), Matrix.one_apply]
      · split <;> simp
      · rw [ite_eq_left ‹_›]; exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨_, by simp, rfl⟩))
    simp only [map_sum, map_mul, this]; simp [ρ]
  replace val (p) (l : S.moves p → p = e) (a : Fin m) : π (φ (co ⟨p, a⟩)) = algebraMap _ _ (coord (z (S.side p)) a) + ∑ t, L p a.castSucc t • ρ (X t) := by
    simpa [val p l, base, lin, h.last, Hs.vec_last, MvPowerSeries.c_eq_algebraMap, Hs.coord_eq] using congr(π $(t p a))
  rw [Ideal.map_le_iff_le_comap, ideal, Ideal.span_le]
  rintro _ ⟨a, rfl⟩
  have off (t) : L e a.castSucc t • ρ (X t) = (S.parent e).elim 0 (L · a.castSucc t) • ρ (X t) := by
    by_cases q : S.block t = e
    · rw [show ρ (X t) = 0 from zero.2 (Ideal.mem_sup_left (Ideal.subset_span ⟨t, by simpa, by simp [MvPowerSeries.mapAlgHom_apply]⟩)), smul_zero, smul_zero]
    · rw [h.off _ q]
  refine zero.1 ?_
  rw [map_sub, map_sub, val e fun _ => rfl, sub_eq_zero]; simp only [off]
  cases q : S.parent e with
  | none => simp
  | some p => simp [val p (by simp [S.fixed q]), S.fixed q]

theorem flat (h : S.Fits L) (v : ∀ j, z j ∈ region (Hs m) R) {n : ι → ℕ} {η : Fin 2 → ℕ} {g δ} (i : f - g ∈ ⨆ e, S.ideal z e ^ n e)
    (l : ∀ e, ∑ t with S.block t = e, d t + (if S.moves e then η (S.side e) else 0) < n e)
    (b : ∀ M, (∀ j, M j ∈ wide (z j) R) → ‖S.test z k L d g M‖₊ ≤ δ) : Flat R η δ (S.test z k L d f) := by
  obtain ⟨φ, t⟩ := (good_generic (S := S) (z := z) (L := L)).exists_takes
  let I := (⨆ j, entries m j ^ η j).map (algebraMap _ (Localization (denoms z)))
  have : φ (f - g) ∈ below d I := (iSup_le (a := (below d I).comap φ) fun e => ?_) i; swap
  · rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    refine (Ideal.pow_right_mono (map_ideal_le h t e) _).trans ?_
    replace l := l e
    split_ifs at l ⊢
    · refine (Ideal.pow_le_pow_right (m := ∑ t with S.block t = e, d t + 1 + η (S.side e)) (by omega)).trans
        (Ideal.sup_pow_add_le_pow_sup_pow.trans (sup_le (pow_le_below (by omega) _) ?_))
      rw [← Ideal.map_pow, ← Ideal.map_pow, Ideal.map_le_iff_le_comap]
      intro x a c _
      classical
      rw [MvPowerSeries.coeff_C]; split
      exacts [Ideal.map_mono (le_iSup (fun j => entries m j ^ η j) _) a, zero_mem _]
    · rw [sup_bot_eq]; exact pow_le_below l _
  rw [← t.mul_value good_generic fun e => (m + 1) * k e, Ideal.unit_mul_mem_iff_mem _ (IsUnit.prod_univ_iff.2 fun e => (good_generic.last e).pow _)] at this
  obtain ⟨⟨p, q⟩, e⟩ := (IsLocalization.mem_map_algebraMap_iff (denoms z) _).1 (this d le_rfl)
  have ne := eval_denom_ne (M := 1) q.2 (by simp [dom])
  refine ⟨(q.1.eval (ent 1))⁻¹ • p.1, fun c s => ?_, fun M a => ⟨q.1.eval (ent 1) / q.1.eval (ent M), ?_, ?_⟩⟩
  · by_contra! lt
    refine MvPolynomial.mem_support_iff.1 (MvPolynomial.support_smul s) <|
      (iSup_le (a := (below c ⊥).comap MvPolynomial.coeToMvPowerSeries.ringHom) fun j => ?_) p.2 c le_rfl
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, entries, Ideal.map_span, Set.image_image]
    simpa using pow_le_below (Λ := Cl) (lt j) ⊥
  · rw [nnnorm_div, nnnorm_denom (M := M) (N := 1) q.2 fun j => by simpa using nnnorm_rowAt (v j) (a j)]; simpa
  have o (j) := near_subset_dom (v j) (a j)
  have := test_of_mul e o
  rw [test, (good o).value_sub, map_sub, ← test, ← test] at this
  convert b M fun j => near_subset_wide (v j) (a j) using 2
  rw [MvPolynomial.smul_eval]; linear_combination (norm := field) this

end Layout

variable (m) in
theorem exists_null (p : 1 ≤ R) : ∃ C > (0 : ℝ), ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ {σ : Scale} {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] (S : Layout ι τ)
    {z : Fin 2 → Hs m} {w η : Fin 2 → ℝ} {k n : σ → ι → ℕ} {d : σ → τ →₀ ℕ} {f : σ → Reg (ι → Hs m)} {c} (J : ℕ),
    (∀ j, z j ∈ region (Hs m) R) → (∀ j, 0 < w j) → (∀ j, θ ^ J * (C * w j) < η j) → (IsCount fun i => ∑ e, k i e) →
    (∀ᶠ i in σ.𝒰, (∀ j, ∑ e with S.moves e ∧ S.side e = j, (m + 1) * k i e ≤ expo (w j) i) ∧ (∀ j, ∑ t with S.side (S.block t) = j, d i t ≤ expo (w j) i) ∧
      ∀ e, ∑ t with S.block t = e, d i t + (if S.moves e then expo (η (S.side e)) i else 0) < n i e) →
    (∀ R, ∀ᶠ i in σ.𝒰, ∀ y ∈ region _ R, ‖(f i).1 y‖₊ ≤ size c i * canonicalWeightNorm (k i) y) →
    (∀ h : Fin 2 → SL(m + 1, ℚ_[ℓ]), ∃ γ : Fin 2 → SL(m + 1, ℚ_[ℓ]), (∀ j, (γ⁻¹ * h) j ∈ level (2 * R + 1 + J + 1)) ∧ ∃ g : σ → Reg (ι → Hs m), IsNull (fun i => (g i).1) ∧
      ∀ᶠ i in σ.𝒰, mover (S.each γ) (f i - g i) ∈ ⨆ e, S.ideal z e ^ n i e) →
    ∀ {L} {N : Fin 2 → MatrixEntryIndex₃ m} {φ : Reg (ι → Hs m) →ₐ[Cl] _}, S.Fits L → (∀ j, N j *ᵥ (z j).vec = 0 ∧ N j (.last m) = 0) →
      (∀ e (a : Fin m), φ (co ⟨e, a⟩) = lin (coord (z (S.side e)) a) fun t =>
        L e a.castSucc t + if S.moves e ∧ S.block t ≠ e then ∑ b, N (S.side e) a.castSucc b * L e b t else 0) →
      ∀ t, ∀ᶠ i in σ.𝒰, ‖coeff (d i) (φ (f i))‖₊ ≤ size t i := by
  obtain ⟨C, c, θ, o, net⟩ := exists_net m p
  refine ⟨C, c, θ, o, fun {σ ι τ _ _ _} S z w η k n d f c J v pw thick count deg bd dense L N φ fits ker eq t => ?_⟩
  have total : IsCount fun i => (d i).degree := (Factor.Forms.isCount_sum w).mono (deg.mono fun i h => by
    rw [Finsupp.degree_eq_sum, ← sum_fiberwise _ fun t => S.side (S.block t)]; exact sum_le_sum fun j _ => h.2.1 j)
  have main (L : σ → _) (fits : ∀ i, S.Fits (L i)) : ∀ t, Bd₂ (fun i => S.test z (k i) (L i) (d i) (f i)) (fun _ => near (2 * R + 1 + J + 1)) t := by
    obtain ⟨a, ha⟩ := total.pow_le_size (ℓ ^ (2 * R + 1 + (R + R)))
    obtain ⟨b, hb⟩ := count.pow_le_size (ℓ ^ (R * (m + 1)))
    refine net (b := c + b + a) J v pw thick (deg.mono fun i h => S.tame (fits i) h.1 h.2.1) (fun K cK => ?_) fun h => (dense h).imp fun γ => .imp_right ?_
    · obtain ⟨R', maps⟩ := (eventually_all.2 fun e => Factor.Forms.eventually_maps (cK.image (f := (S.each · e)) (by unfold Layout.each; split <;> fun_prop)) R).exists
      filter_upwards [ha, hb, bd R'] with i ha hb bd h mem M e
      grw [S.test_moved fun j => ?_, S.test_le (B := size (c + b) i) (fits i) v e fun y r => ?_, ha, ← size_add]
      · refine (Factor.Forms.nnnorm_slashes ..).trans_le ?_
        rw [size_add]
        exact mul_le_mul' (div_le_of_le_mul₀ zero_le zero_le (bd _ (mem_region_pi.2 fun e => maps e _ ⟨h, mem, rfl⟩ _ (mem_region_pi.1 r e))))
          (((prod_le_prod fun s _ => pow_le_pow_left' (Factor.Forms.canon_le_pow (mem_region_pi.1 r s)) _).trans (prod_pow_eq_pow_sum ..).le).trans hb)
      · obtain ⟨u, one, p, -, e⟩ := e j
        simp +contextual [← e, dom, show u ≠ 0 by rintro rfl; simp at one]
    rintro ⟨g, null, mem⟩ t
    obtain ⟨B, l⟩ := (eventually_all.2 fun e => Factor.Forms.exists_le_of_isFn (isFn_slash (𝕜 := ⊥) isFn_one 1 (S.each γ e).toGL) R).exists
    obtain ⟨b, hb⟩ := count.pow_le_size B
    filter_upwards [ha, hb, deg, mem, null.comp (Factor.Forms.isFn_smuls (𝕜 := ⊥) (S.each γ)) R (t - a - b)] with i ha hb deg mem null
    refine (S.flat (f := multiSlashAction (k i) (S.each γ) (f i)) (g := multiSlashAction (k i) (S.each γ) (g i)) (k := k i) (δ := size t i) (η := fun j => expo (η j) i) (fits i) v ?_ deg.2.2
      fun M e => ?_).imp fun _ => .imp_right fun h M e => by simpa only [S.test_moved fun j => near_subset_dom (v j) (e j)] using h M e
    · rw [multiSlashAction_eq, multiSlashAction_eq _ _ (g i), ← mul_sub, ← map_sub]; exact Ideal.mul_mem_left _ _ mem
    grw [S.test_le (B := size b i * size (t - a - b) i) (fits i) v e fun y r => ?_, ha, ← size_add, ← size_add]
    · simp
    refine (nnnorm_mul ..).trans_le (mul_le_mul' ((nnnorm_prod ..).trans_le (le_trans ?_ hb)) (null y r))
    rw [← prod_pow_eq_pow_sum]
    exact prod_le_prod fun e _ => by simpa [Lam.slash] using pow_le_pow_left' ((l e).2 _ (mem_region_pi.1 r e)) (k i e)
  obtain ⟨j, close⟩ : ∃ n : ℕ, ∀ c : Cl, ‖c‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ n → ∀ j, 1 + c • N j ∈ near (2 * R + 1 + J + 1) := by
    obtain ⟨n, l⟩ := pow_unbounded_of_one_lt ‖fun v : Entry m => N v.1 v.2.1 v.2.2‖₊ one_lt_ell
    refine ⟨2 * R + 1 + J + 1 + n, fun c h j a b => ?_⟩
    grw [add_sub_cancel_left, Matrix.smul_apply, nnnorm_smul, h, pi_nnnorm_le_iff.1 l.le (j, a, b), pow_add]; simp [ell_pos.ne']
  choose B inv int using fun (c : {c : Cl // ‖c‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ j}) e => exists_inv_of_near (M := S.each (1 + c.1 • N) e) (J := 2 * R + 1 + J)
    (by unfold Layout.each; split; exacts [close c c.2 _, one_mem_near])
  have fit (c) : S.Fits fun e a t => if S.block t = e then (B c e *ᵥ (L e · t)) a else L e a t := by
    refine ⟨fun e t => ?_, fun e a t => ?_, fun a n => ?_, fun {e t} a n => ?_⟩
    · have this (b) : B c e (.last m) b = (1 : MatrixEntryIndex₃ m) (.last m) b := by
        rw [← inv c e, Matrix.mul_apply, Layout.each]; split <;> simp [Matrix.one_apply, ker]
      simp [Matrix.mulVec, dotProduct, this, Matrix.one_apply, fits.last]
    · split
      exacts [nnnorm_sum_le_of_forall_le (s := univ) (f := fun b => B c e a b * L e b t) fun b _ => by grw [nnnorm_mul, int, fits.le, mul_one], fits.le ..]
    · rw [ite_eq_right (by rintro rfl; exact n rfl), fits.side a n]
    · rw [ite_eq_right n, fits.off a n]
      cases q : S.parent e with
      | none => rfl
      | some p => simp [show B c p = 1 by simpa [Layout.each, S.fixed q] using inv c p]
  obtain ⟨a, ha⟩ := total.pow_le_size (ℓ ^ j)
  have : Nonempty {c : Cl // ‖c‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ j} := ⟨0, by simp⟩
  filter_upwards [ha, eventually_forall (p := fun i c => ‖S.test z (k i) (fun e a t => if S.block t = e then (B c e *ᵥ (L e · t)) a else L e a t) (d i) (f i)
    (1 + c.1 • N)‖₊ ≤ size (t - a) i) fun c => (main _ (fun i => fit (c i)) (t - a) {1} isCompact_singleton).mono fun i h => by
      convert h 1 rfl _ (close _ (c i).2) using 3; ext1; simp [moved]] with i ha h
  have poly := (good_vec fun e => z (S.side e)).mem_polys (κ := fun e => (m + 1) * k i e) (f := f i) (L := L) (T := univ)
    (L' := fun e a t => if S.moves e ∧ S.block t ≠ e then ∑ b, N (S.side e) a b * L e b t else 0) (by simp) (d i)
  refine le_trans (le_of_eq ?_) ((bernstein (B := size (t - a) i) poly j fun c l => ?_).trans (by grw [← Finsupp.degree_eq_sum, ha, ← size_add]; simp))
  · rw [(Takes.value_eq (φ := φ) (x := φ (f i)) ?_ ((good_vec _).lin _)).2 ?_] <;> simp [Takes, lin, fits.last, ker, Hs.vec_last, eq, Hs.coord_eq]
  convert h ⟨c, l⟩ using 2
  rw [S.test_eq]; congr! 5 with e a
  · unfold Layout.each; split <;> simp [Matrix.add_mulVec, Matrix.smul_mulVec, ker]
  ext t
  by_cases q : S.block t = e
  · have := congr(($(inv ⟨c, l⟩ e) *ᵥ (L e · t)) a)
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec] at this; simpa [q, -Matrix.mulVec_mulVec] using! this.symm
  · unfold Layout.each; by_cases x : S.moves e <;> simp [q, x, add_mul, sum_add_distrib, Matrix.one_apply, mul_sum, mul_assoc]

end
end SteinbergForms.Rotation
