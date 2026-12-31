import Gln.GaussianModel.TensorProducts.FibreProduct.Transfer.SiegelLemma
import Gln.GaussianModel.TensorProducts.FibreProduct.Transfer.Null
import Gln.GaussianModel.TensorProducts.FibreProduct.Transfer.Dimension
import Gln.GaussianModel.TensorProducts.FibreProduct.Compositum.Main
import Gln.GaussianModel.TensorProducts.FibreProduct.ToricInequalities.Main

namespace GaussianTensorProducts.Product
open Grand FormsAsCovers.Graph Filter Topology Transfer
open Chow (of)

theorem Transfer.livesOn_of_leads {E X : Type} [AddCommGroup E] [Module ℚ E] {n d m a b : ℕ} (two : 2 ≤ n) (one : d = 1) (dim : a = 2 * n) (e : m = a + b)
    {Y : Numbers E m} {Z : Numbers (Exponent n × Exponent d) a} {f R Q C} (hR : IsFree R) (eq : ∀ x, Z.num x = Y.num (Chow.map f x * R ^ b)) (siu_theorem : SiuInequalityTransfer Y Y (.id E))
    (leads : Leads Z Y f) (big : ∃ x, IsFree x ∧ 0 < top Z x) (q : IsPolytope Q) (C0 : 0 ≤ C) (size : ∀ φ, Place.Below Y (m - 1) Q (fun G => |G (f φ)|) (C * cheb φ))
    {v : X → Val E} {p : X → Chain n × Chain d} (hv : ∀ x, (v x).comp f = pairVal (p x)) {S : Set X} (same : ∀ x ∈ S, SameLegs (p x)) (lives : LivesOn Y (v '' S)) :
    LivesOn Y (v '' {x ∈ S | ∀ q : ℕ, 0 < (p x).2.zp q → Obeys (p x).1 (densityTime (p x).2)}) := by
  have obeys {A C} (p : IsPolytope A) (big : 0 < top Z (of A)) (size : ∀ φ, Place.Below Z (a - 1) A (fun G => |G φ|) (C * cheb φ)) :
      LivesOn Z (pairVal '' {p | SameLegs p ∧ Obeys p.1 (densityTime p.2)}) := by
    subst dim
    refine livesOn_obeys two one p big ⟨C, size⟩ fun D t z anti lim x nef => ?_
    have : Chow.map f x ∈ Place.nef E := Subsemiring.closure_le (t := (Place.nef E).comap (Chow.map f).toRingHom).2
      (Set.image_subset_iff.2 fun _ p => ((free_of p).map f).nef) nef
    simpa only [eq, map_mul (Chow.map f), Chow.map_of f (t _), mul_assoc] using lives (fun k => (t k).comp f) (fun k _ => z k _) (fun _ _ l _ => anti l _)
      (Set.forall_mem_image.2 fun x m => lim _ ⟨_, same x m, (hv x).symm⟩) (mul_mem this (pow_mem hR.nef b))
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (show a ≠ 0 by omega)
  obtain rfl : m = a + b + 1 := by omega
  replace siu_theorem := leads.siu_theorem siu_theorem
  obtain ⟨A, hA, pos, K, sized⟩ := (leads.siuInequalityTransfer_self_of_leads siu_theorem).exists_sized big hR eq q
  replace sized (φ) : Place.Below Z a A (fun G => |G φ|) (K * C * cheb φ) := mul_assoc K C _ ▸
    sized (isPolytope_abs φ) (fun _ => abs_nonneg _) (mul_nonneg C0 (add_nonneg (Test.chebNorm_nonneg _) (Test.chebNorm_nonneg _))) (size φ)
  obtain ⟨φ, T, sum, count, le, test⟩ := exists_countable_toric_inequalities two one
  refine (siu_theorem.livesOn (φ := φ) big (obeys hA pos sized) ⟨hA, _, sum.mul_left _, fun _ => sized _⟩ ⟨q, _, sum.mul_left _, fun _ => size _⟩ lives count
    fun x m => ⟨(le x m).1, (le x m).2.1, Set.forall_mem_image.2 fun p h u => (le x m).2.2 p u h.1 h.2⟩).mono ?_
  rintro _ ⟨⟨x, m, rfl⟩, u, h⟩
  rw [hv] at h
  exact ⟨x, ⟨m, fun q pos => test _ u q (same x m) pos h.1 h.2⟩, rfl⟩

variable {J : Type} [Fintype J] [DecidableEq J] {r : J → ℕ} [∀ j, NeZero (r j)]

open GaussianFoundations in
theorem Fibre.livesOn_obeys {L : Lin} [World L] [Arith L] (F : Fibre L r) {j o : J} (two : 2 ≤ r j) (one : r o = 1) {S : Set (Tuple r)} (matched : ∀ c ∈ S, Matched c)
    (lives : LivesOn F.Y (val '' S)) : LivesOn F.Y (val '' {c ∈ S | ∀ q : ℕ, 0 < (c o).zp q → Obeys (c j) (densityTime (c o))}) := by
  obtain ⟨b, e⟩ : ∃ b, 2 * half r = 2 * r j + b := Nat.exists_eq_add_of_le (by rw [half, ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]; omega)
  obtain ⟨x, R, hx, hR, K, low⟩ := exists_lower F.geometry (fun _ => id) j
  obtain ⟨C, C0, size⟩ := F.exists_below
  have lim ⦃x⦄ (h : IsFree x) : Tendsto (fun t : ℕ => top F.Y ((t : ℝ) • Chow.map (pairMap r j o) x + R) / t ^ (2 * r j)) atTop
      (𝓝 ((2 * half r).choose (2 * r j) * top ((times F.Y e hR).comap (pairMap r j o)) x)) := by
    obtain ⟨_, up⟩ := exists_upper F.geometry (fun _ => id) j one h hR
    rw [top.eq_1 _ x, Numbers.comap_num, times_num, map_pow (Chow.map _)]
    exact tendsto_top e (h.map _) hR up
  have hy := hx.map (.inl _ (Exponent (r o)))
  refine livesOn_of_leads (p := fun c : Tuple r => (c j, c o)) two one rfl e hR (fun _ => rfl) (siuInequalityTransfer_of_counts F.counts)
    ⟨R, hR, _, Nat.cast_pos.2 (Nat.choose_pos (by omega)), lim⟩ ⟨_, hy, (hy.top_nonneg _).lt_of_ne' fun zero => ?_⟩ F.polytope C0 (fun φ => ?_)
    (fun c => AddMonoidHom.ext fun φ => by simp) (fun c m => ⟨(matched c m).anomaly j o, (matched c m).anomaly' j o⟩) lives
  · have := (lim hy).const_mul K
    rw [zero, mul_zero, mul_zero, ← AlgHom.comp_apply, ← Chow.map_comp, AddMonoidHom.coprod_comp_inl] at this
    exact one_pos.not_ge (ge_of_tendsto this (eventually_atTop.2 ⟨1, low⟩))
  rw [cheb, mul_add]
  exact ((size j φ.1).add (size o φ.2)).of_le (isPolytope_abs _).toric fun G => (congrArg abs (map_add G _ _)).trans_le (abs_add_le ..)

theorem nonempty_geometry {o : J} (one : r o = 1) (two : ∃ j, 2 ≤ r j) : Nonempty (Geometry {c : Tuple r | Good o c}) := by
  obtain ⟨L, _, _, ⟨F⟩⟩ := exists_fibre two
  have (s : Finset J) : LivesOn F.Y (val '' {c | Matched c ∧ ∀ j ∈ s, 2 ≤ r j → ∀ q : ℕ, 0 < (c o).zp q → Obeys (c j) (densityTime (c o))}) := by
    induction s using Finset.induction with
    | empty => simpa using F.livesOn
    | insert j s _ ih =>
      simp only [Finset.forall_mem_insert]
      by_cases two : 2 ≤ r j
      · exact (F.livesOn_obeys two one (fun _ => And.left) ih).mono (Set.image_mono fun _ h => ⟨h.1.1, fun _ => h.2, h.1.2⟩)
      · simpa [two] using ih
  exact ⟨{ F.geometry with lives := (this .univ).mono (Set.image_mono fun _ h => ⟨h.1, fun two => h.2 _ (Finset.mem_univ _) two _⟩) }⟩

end GaussianTensorProducts.Product
