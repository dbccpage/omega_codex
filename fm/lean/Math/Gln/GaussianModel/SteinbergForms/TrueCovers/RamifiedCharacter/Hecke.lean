import Gln.GaussianModel.SteinbergForms.TrueCovers.RamifiedCharacter.FunctionalEquationRatio
import Gln.GaussianModel.SteinbergForms.Definite.Forms.Eigenforms
import Gln.GaussianModel.Ramanujan.BaseChange.HeckePolynomials
import Gln.GaussianModel.Ramanujan.Primitive.Hecke
import Gln.GaussianModel.Ramanujan.Automorphic.Spectrum.CommonEigenvector
import Gln.GaussianModel.RankTwo.Automorphic.Vectors.Spectral.CompactOperators

noncomputable section
namespace SteinbergForms.Actual.Sign
open NumberField GaussianFoundations.Ideles Filter Topology Analysis.Standard Module
open Definite.Forms (auto shift shift_apply)
open RamanujanBound (esym heckeValue)
open RamanujanBound.Lat (down std)
open RamanujanBound.Cusp (LatAt)
open RamanujanBound.Statement (maximalCompact)

theorem exists_common {V ι : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (T : ι → End ℂ V) (comm : ∀ i j, Commute (T i) (T j)) (E : Submodule ℂ V)
    (ne : E ≠ ⊥) (s : ∀ i, ∀ x ∈ E, T i x ∈ E) : ∃ x ∈ E, x ≠ 0 ∧ ∀ i, ∃ c : ℂ, T i x = c • x :=
  let := NormedAddCommGroup.induced V _ _ (finBasis ℂ V).equivFun.injective
  let := NormedSpace.induced ℂ V _ (finBasis ℂ V).equivFun
  Automorphic.Vectors.Spectral.exists_common T comm E ne s

open scoped IsMulCommutative in
theorem mem_adjoin {V ι κ : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (T : ι → End ℂ V) (U : κ → End ℂ V) (tt : ∀ i j, Commute (T i) (T j))
    (ut : ∀ i j, Commute (U i) (T j)) (uu : ∀ i j, Commute (U i) (U j)) {k} {n : ℕ} (pos : n ≠ 0) (order : U k ^ n = 1)
    (h : ∀ x ≠ 0, ∀ y ≠ 0, (∀ i, ∃ c : ℂ, T i x = c • x ∧ T i y = c • y) → (∀ i, ∃ c : ℂ, U i x = c • x) → (∀ i, ∃ c : ℂ, U i y = c • y) →
      ∃ c : ℂ, U k x = c • x ∧ U k y = c • y) : U k ∈ Algebra.adjoin ℂ (.range T) := by
  have := Algebra.isMulCommutative_adjoin ℂ (s := .range T) (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; intros; exact tt i j)
  have comm (i) (a : Algebra.adjoin ℂ (.range T)) : Commute (Sum.elim T U i) a :=
    Algebra.commute_of_mem_adjoin_of_forall_mem_commute a.2 (Set.forall_mem_range.2 (i.rec tt ut))
  have mem (i) : T i ∈ Algebra.adjoin ℂ (.range T) := Algebra.subset_adjoin ⟨i, rfl⟩
  generalize Algebra.adjoin ℂ (.range T) = A at *
  let I (c : ℂ) : Ideal A := ⟨⟨⟨{a | ∀ x ∈ (U k).eigenspace c, a.1 x = 0}, by simp +contextual⟩, by simp⟩, by simp +contextual⟩
  have key {c} {M : Ideal A} (prime : M.IsPrime) (le : I c ≤ M) : ∃ x ≠ 0, U k x = c • x ∧ (∀ i, ∃ c : ℂ, U i x = c • x) ∧
      ∀ i, ∃ c : ℂ, T i x = c • x ∧ ⟨_, mem i⟩ - algebraMap ℂ A c ∈ M := by
    obtain ⟨a, out, min⟩ := (measure fun a : A => finrank ℂ (((U k).eigenspace c).map a.1)).wf.has_min Mᶜ ⟨1, prime.one_notMem⟩
    have keeps {S} (h : Commute (U k) S) := End.mapsTo_genEigenspace_of_comm h c 1
    have all (i j) : Commute (Sum.elim T U i) (Sum.elim T U j) := by rcases i with i | i <;> rcases j with j | j; exacts [tt i j, (ut j i).symm, ut i j, uu i j]
    have stable (i) : ∀ x ∈ ((U k).eigenspace c).map a.1, Sum.elim T U i x ∈ ((U k).eigenspace c).map a.1 := by
      rintro _ ⟨x, j, rfl⟩; exact ⟨_, keeps (all (.inr k) i) j, congr($((comm i a).eq) x).symm⟩
    obtain ⟨x, i, ne, e⟩ := exists_common _ all (((U k).eigenspace c).map a.1) (fun z => out (le fun x i => z.le ⟨x, i, rfl⟩)) stable
    refine ⟨x, ne, End.mem_eigenspace_iff.1 (i.elim fun _ h => h.2 ▸ keeps (comm (.inr k) a) h.1), (e <| .inr ·), fun j => (e (.inl j)).imp fun d e => ⟨e, by_contra fun n => ?_⟩⟩
    refine min _ (prime.mul_notMem n out) ?_
    change finrank ℂ (Submodule.map ((T j - algebraMap ℂ _ d) ∘ₗ a.1) _) < finrank ℂ (Submodule.map a.1 _)
    rw [Submodule.map_comp]; generalize Submodule.map a.1 _ = E at i
    rw [← LinearMap.range_domRestrict, ← ((T j - algebraMap ℂ _ d).domRestrict E).finrank_range_add_finrank_ker, lt_add_iff_pos_right, finrank_pos_iff_exists_ne_zero]
    exact ⟨⟨⟨x, i⟩, sub_eq_zero.2 e⟩, ne_of_apply_ne (·.1.1) ne⟩
  obtain ⟨a, e⟩ := Ideal.exists_forall_sub_mem_ideal (I := fun c : (U k).Eigenvalues => I c) (fun c d ne => Ideal.isCoprime_iff_sup_eq.2 <| by_contra fun n => ne <| by
    obtain ⟨M, max, le⟩ := Ideal.exists_le_maximal _ n
    obtain ⟨x, nx, ex, ux, tx⟩ := key max.isPrime (le_sup_left.trans le)
    obtain ⟨y, ny, ey, uy, ty⟩ := key max.isPrime (le_sup_right.trans le)
    obtain ⟨z, a, b⟩ := h x nx y ny (fun i => by
      obtain ⟨⟨c, a, p⟩, d, b, q⟩ := And.intro (tx i) (ty i)
      obtain rfl : d = c := by_contra fun n => Ideal.notMem_of_isUnit M ((sub_ne_zero.2 n).isUnit.map (algebraMap ℂ A)) (by simpa using sub_mem p q)
      exact ⟨d, a, b⟩) ux uy
    exact Subtype.ext ((smul_left_injective ℂ nx (ex.symm.trans a)).trans (smul_left_injective ℂ ny (b.symm.trans ey)))) (algebraMap ℂ A ·.1)
  refine (congrArg (· ∈ A) (LinearMap.eqLocus_eq_top.1 (top_unique ?_))).mp a.2
  rw [← (End.isSemisimple_of_squarefree_aeval_eq_zero (f := U k) (Polynomial.separable_X_pow_sub_C 1 (Nat.cast_ne_zero.2 pos) one_ne_zero).squarefree
    (by simp [order])).iSup_eigenspace_eq_top]
  refine iSup_le fun c => (eq_or_ne _ ⊥).elim (·.trans_le bot_le) fun n x i => ?_
  exact (sub_eq_zero.1 (e ⟨c, n⟩ x i)).trans (End.mem_eigenspace_iff.1 i).symm

theorem exists_adjoin {V ι κ : Type} [AddCommGroup V] [Module ℂ V] (W : Submodule ℂ V) [FiniteDimensional ℂ W] (T : ι → End ℂ V) (U : κ → End ℂ V) (k) {n : ℕ} (pos : n ≠ 0)
    (t : ∀ i, ∀ x ∈ W, T i x ∈ W) (u : ∀ i, ∀ x ∈ W, U i x ∈ W) (tt : ∀ i j, ∀ x ∈ W, T i (T j x) = T j (T i x)) (ut : ∀ i j, Commute (U i) (T j))
    (uu : ∀ i j, ∀ x ∈ W, (U i * U j) x = (U j * U i) x) (order : ∀ x ∈ W, (U k ^ n) x = x)
    (h : ∀ x ∈ W, ∀ y ∈ W, x ≠ 0 → y ≠ 0 → (∀ i, ∃ c : ℂ, T i x = c • x ∧ T i y = c • y) → (∀ i, ∃ c : ℂ, U i x = c • x) → (∀ i, ∃ c : ℂ, U i y = c • y) →
      ∃ c : ℂ, U k x = c • x ∧ U k y = c • y) : ∃ b ∈ Algebra.adjoin ℂ (.range T), ∀ x ∈ W, b x = U k x := by
  have := mem_adjoin (fun i => (T i).restrict (t i)) (fun i => (U i).restrict (u i)) (k := k) (fun i j => LinearMap.ext fun x => Subtype.ext (tt i j x x.2))
    (fun i j => LinearMap.restrict_commute (ut i j) ..) (fun i j => LinearMap.ext fun x => Subtype.ext (uu i j x x.2)) pos
    ((End.pow_restrict ..).trans (LinearMap.ext fun x => Subtype.ext (order x x.2))) fun x a y b => by
      simpa only [Subtype.ext_iff] using! h x x.2 y y.2 (by simpa) (by simpa)
  refine (Algebra.adjoin_induction (p := fun (a : End ℂ W) _ => ∃ b ∈ Algebra.adjoin ℂ (.range T), ∀ x : W, b x.1 = a x) ?_ (fun c => ⟨_, algebraMap_mem _ c, fun _ => rfl⟩)
    (fun _ _ _ _ ⟨_, a, x⟩ ⟨_, b, y⟩ => ⟨_, add_mem a b, fun φ => congr($(x φ) + $(y φ))⟩)
    (fun _ _ _ _ ⟨p, a, x⟩ ⟨_, b, y⟩ => ⟨_, mul_mem a b, fun φ => (congrArg p (y φ)).trans (x _)⟩) this).imp fun _ => .imp_right fun e x i => e ⟨x, i⟩
  rintro _ ⟨i, rfl⟩; exact ⟨T i, Algebra.subset_adjoin ⟨i, rfl⟩, fun _ => rfl⟩

theorem norm_root_le {n : ℕ} {β : Fin n → ℂ} {B : ℝ} (h : ∀ j ≤ n, ‖esym β j‖ ≤ B) (i) : ‖β i‖ ≤ n * B := by
  have one : 1 ≤ B := by simpa [RamanujanBound.esym_zero] using h 0
  obtain l | l := le_or_gt ‖β i‖ 1
  · exact l.trans (one_le_mul_of_one_le_of_one_le (mod_cast i.pos) one)
  have e := RamanujanBound.sum_esym β (-(β i)⁻¹)
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [norm_pos_iff.1 (one_pos.trans l)]), Finset.sum_range_succ', add_eq_zero_iff_eq_neg] at e
  have := norm_sum_le_of_le (.range n) (f := fun j => (-(β i)⁻¹) ^ (j + 1) * esym β (j + 1)) (n := fun _ => ‖β i‖⁻¹ * B) fun j k =>
    norm_mul_le_of_le (by rw [norm_pow, norm_neg, norm_inv]; exact pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ l.le) j.succ_ne_zero) (h _ (Finset.mem_range.1 k))
  simpa [e, RamanujanBound.esym_zero, mul_left_comm (n : ℝ), le_inv_mul_iff₀ (one_pos.trans l)] using this

theorem qBinom_le {q : ℕ} (h : 2 ≤ q) : ∀ n k, RamanujanBound.qBinom q n k ≤ q ^ ((k + 1) * n)
  | _, 0 => by simpa using Nat.one_le_pow _ _ (by omega)
  | 0, _ + 1 => Nat.zero_le _
  | n + 1, k + 1 => by
    grw [RamanujanBound.qBinom_succ, qBinom_le h n, qBinom_le h n, ← pow_add, Nat.pow_le_pow_right (by omega) (show (k + 1) * n ≤ k + 1 + (k + 1 + 1) * n by nlinarith), ← two_mul]
    exact (Nat.mul_le_mul_right _ h).trans_eq (by ring)

variable [Datum] {v w : Place F} (ι : Statement.Splitting n v D) {φ : auto} {g : AlgebraAdelesˣ}
local notation "K" => v.adicCompletion F

theorem nonempty_frame : Nonempty Analysis.Standard.Frame := by
  have (v) (out : v ∉ (Hasse.finite_over F (NeZero.ne ℓ)).toFinset) : ∃ ι : Statement.Splitting n v D, ∀ x, ‖Alg.coords (part v x)‖ ≤ 1 → mat ι x ∈ whole n v := by
    obtain ⟨ρ⟩ := nonempty_algEquiv D (v := v) (by simpa using out)
    obtain ⟨g, int⟩ := SteinbergForms.exists_conj_integral (((Alg.coords (B := D) (R := v.adicCompletion F)).toHomeomorph.isCompact_preimage.2 (isCompact_closedBall 0 1)).image
      (IsModuleTopology.continuous_of_linearMap ρ.toLinearMap)) <| by
        rintro _ ⟨a, i, rfl⟩ _ ⟨b, j, rfl⟩
        exact ⟨a * b, mem_closedBall_zero_iff.2 ((Alg.norm_coords_mul a b).trans ((mul_le_of_le_one_left (norm_nonneg _) (mem_closedBall_zero_iff.1 i)).trans
          (mem_closedBall_zero_iff.1 j))), map_mul ρ a b⟩
    let σ := ρ.trans (MulSemiringAction.toAlgEquiv _ _ (ConjAct.toConjAct g))
    let ι : Statement.Splitting n v D := ⟨(localExtendByZero v).comp σ.symm.toRingEquiv.toNonUnitalRingHom, fun x => (congrArg (localExtendByZero v) (σ.symm.commutes x)).trans <| by
      simpa [Algebra.smul_def, ← map_mul, adeleAt_mul] using! singleAt_part (v := v) (algebraMap _ _ (adeleAt v x))⟩
    refine ⟨ι, fun x l => ?_⟩
    rw [mat_apply, ((equiv ι).symm_apply_eq (y := σ (part v x))).2 ((part_singleAt _).trans (σ.symm_apply_apply _)).symm]
    exact mem_whole.2 (int _ ⟨_, mem_closedBall_zero_iff.2 l, rfl⟩)
  choose ι h using this
  exact ⟨_, ι, fun d => (Addr.eventually_integral (full (Alg.of _ d))).mono fun v l s => h v s _ (by simpa [full_apply, part] using l (Finset.notMem_empty v))⟩

def move : AlgebraAdelesˣ →* End ℂ auto := shift.comp fullUnits.toMonoidHom

theorem move_apply (g φ x) : (move g φ).1 (fullUnits x) = φ.1 (fullUnits (x * g)) := congrArg φ.1 (map_mul fullUnits x g).symm

def hecke (j : ℕ) : End ℂ auto := ∑ A ∈ down j (std _ _ n : LatAt n v), move (gl ι A.rep)

def Spherical (φ : auto) : Prop := ∀ k ∈ maximalCompact n v, move (gl ι k) φ = φ

theorem commute_hecke (e : mat ι g = 1) (j) : Commute (move g) (hecke ι j) := .sum_right _ _ _ fun _ _ => ((commute_gl ι e _).map move).symm

namespace Spherical
variable {ι} (u : Spherical ι φ)
include u

theorem move_hecke (h j) : move (gl ι h) (hecke ι j φ) = ∑ A ∈ down j (h • std _ _ n : LatAt n v), move (gl ι A.rep) φ := by
  rw [hecke, LinearMap.sum_apply, map_sum]
  refine Finset.sum_equiv (MulAction.toPerm h) (by simp [RamanujanBound.Lat.mem_down]) fun A _ => ?_
  have := QuotientGroup.eq.1 ((RamanujanBound.Cusp.smul_std_eq_iff (h := h * A.rep) (k := (h • A).rep)).1 (by simp only [mul_smul, RamanujanBound.Lat.rep_smul]))
  nth_rw 1 [← u _ this]
  simp only [← End.mul_apply, ← map_mul, ← mul_assoc, mul_inv_cancel, one_mul]; rfl

theorem commute (i : glAt ι g ∈ maximalCompact n v) (j) : move g (hecke ι j φ) = hecke ι j (move g φ) := by
  rw [← inv_mul_cancel_right g (gl ι (glAt ι g)), map_mul move, End.mul_apply, End.mul_apply, u _ i, u.move_hecke,
    (RamanujanBound.Cusp.smul_std_eq_iff (k := 1)).2 (QuotientGroup.eq.2 (by simpa only [mul_one] using inv_mem i)), one_smul, ← LinearMap.sum_apply]
  exact congr($((commute_hecke ι (congrArg Units.val (show glAt ι (g * (gl ι (glAt ι g))⁻¹) = 1 by rw [map_mul, map_inv, glAt_gl, mul_inv_cancel])) j).eq) φ)

theorem comm (i j) : hecke ι i (hecke ι j φ) = hecke ι j (hecke ι i φ) := by
  have this (i j) : hecke ι i (hecke ι j φ) = ∑ A ∈ down i (std _ _ n : LatAt n v), ∑ B ∈ down j (A.rep • std _ _ n : LatAt n v), move (gl ι B.rep) φ :=
    (LinearMap.sum_apply ..).trans (Finset.sum_congr rfl fun _ _ => u.move_hecke _ j)
  ext x
  simp only [this, RamanujanBound.Lat.rep_smul, Submodule.coe_sum, Finset.sum_apply]; exact RamanujanBound.Change.sum_down_comm ..

theorem exists_values (ne : φ ≠ 0) (h : ∀ j, ∃ c : ℂ, hecke ι j φ = c • φ) : ∃ α : Fin n → ℂ, (∀ j, hecke ι j φ = heckeValue (pnorm v) α j • φ) ∧
    ∀ i, ‖α i‖ ≠ 0 ∧ ‖α i‖ ≤ n * pnorm v ^ ((n + 1) * n) ∧ ‖α i‖⁻¹ ≤ n * pnorm v ^ ((n + 1) * n) := by
  choose c h using h
  have : c 0 = 1 := smul_left_injective ℂ ne <| (h 0).symm.trans <| by
    simpa [hecke] using u _ (QuotientGroup.eq.1 ((RamanujanBound.Cusp.smul_std_eq_iff (h := 1) (k := (std _ _ n : LatAt n v).rep)).1 (by rw [one_smul, RamanujanBound.Lat.rep_smul])))
  obtain ⟨α, e⟩ := RamanujanBound.Cusp.Spectrum.exists_esym (n := n) (e := fun j => c j / (√(pnorm v : ℝ) : ℝ) ^ (j * (n - j))) (by simpa)
  have big : 1 ≤ √(pnorm v : ℝ) := Real.one_le_sqrt.2 (mod_cast (one_lt_pnorm v).le)
  obtain ⟨C, b⟩ := φ.2.bounded
  have sup (g) : ‖φ.1 g‖ ≤ ⨆ g, ‖φ.1 g‖ := le_ciSup ⟨C, Set.forall_mem_range.2 b⟩ g
  have pos : 0 < ⨆ g, ‖φ.1 g‖ := have ⟨g, n⟩ := Function.ne_iff.1 (Subtype.coe_ne_coe.2 ne); (norm_pos_iff.2 n).trans_le (sup g)
  have le (j) (l : j ≤ n) : ‖esym α j‖ ≤ pnorm v ^ ((n + 1) * n) := by
    rw [e j l, norm_div, norm_pow, Complex.norm_of_nonneg (by positivity)]
    refine (div_le_self (norm_nonneg _) (one_le_pow₀ big)).trans (le_of_mul_le_mul_right ?_ pos)
    rw [Real.mul_iSup_of_nonneg (norm_nonneg _)]
    refine ciSup_le fun g => ?_
    rw [← norm_mul, ← show (hecke ι j φ).1 g = c j * φ.1 g from congr($(h j).1 g), hecke, LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
    refine (norm_sum_le_of_le _ fun _ _ => sup _).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, RamanujanBound.Lat.card_down_eq_qBinom, RamanujanBound.Cusp.residues_eq]
    gcongr; exact_mod_cast (qBinom_le (one_lt_pnorm v) n j).trans (Nat.pow_le_pow_right (one_lt_pnorm v).pos (by gcongr))
  have one : ‖∏ i, α i‖ = 1 := by
    obtain ⟨z, k⟩ : ∃ z, ∀ g, φ.1 (g * z) = c n * φ.1 g := ⟨_, fun g => by simpa [hecke, move] using congr($(h n).1 g)⟩
    have := (mul_right_surjective z).iSup_comp (‖φ.1 ·‖)
    simp only [k, norm_mul, ← Real.mul_iSup_of_nonneg (norm_nonneg _), mul_eq_right₀ pos.ne'] at this
    rw [← RamanujanBound.esym_top, e _ le_rfl]; simpa
  have nz (i) : α i ≠ 0 := Finset.prod_ne_zero_iff.1 (norm_ne_zero_iff.1 (ne_zero_of_eq_one one)) i (by simp)
  refine ⟨α, fun j => ?_, fun i => ⟨by simp [nz], norm_root_le le i, norm_inv (α i) ▸ norm_root_le (β := α⁻¹) (fun j l => ?_) i⟩⟩
  · obtain l | l := le_or_gt j n
    · rw [h, heckeValue, e j l, mul_div_cancel₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.2 (by positivity)))]
    · simp [hecke, RamanujanBound.Lat.down_of_lt l, RamanujanBound.heckeValue_of_lt l]
  · simpa only [RamanujanBound.esym_compl nz (Nat.add_sub_of_le l), norm_mul, one, one_mul] using le (n - j) (Nat.sub_le ..)

theorem satake {α} (h : ∀ j, hecke ι j φ = heckeValue (pnorm v) α j • φ) (g) : Satake (fun a => φ.1 (fullUnits (g * gl ι a))) α where
  right a k i := by rw [map_mul (gl ι), ← mul_assoc, ← move_apply, u k i]
  sum j a := by
    simpa only [hecke, LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply, move_apply, map_mul (gl ι), mul_assoc] using! congr($(h j).1 (fullUnits (g * gl ι a)))

end Spherical
end SteinbergForms.Actual.Sign
