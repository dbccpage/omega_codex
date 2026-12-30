import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.GaussPoints.Lifts
import Gln.GaussianModel.AllRanks.MirrorAutomorphism.GenericCrossings

noncomputable section
namespace FormsAsCovers.Blur.Gauss
open Grand Grand.Mirror GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Finset 𝔸 Matrix
open Far hiding res
open GaussianFoundations.Motives (Qbar)
open scoped BigOperators Pointwise

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {n : ℕ} {p : Nat.Primes} {ε s C : ℝ} {x : Fin n → ℚ} {σ P : Type} [Fintype σ] [DecidableEq σ]

def integerLift (a : Fin n → ZMod p) : Fin n → ℤ := fun i => (a i).val

@[simp] theorem intCast_ints_apply (a : Fin n → ZMod p) (i) : (integerLift a i : ZMod p) = a i := by simp [integerLift]

theorem res_eq (h : IsLow p x) (α : Fin n → ℤ) : res p α x = (α · : _ → ZMod p) ⬝ᵥ (x ·) := by
  let f : (Fin n → ℤ) →+ ZMod p := .mk' (res p · x) fun _ _ => h.res_add
  refine (congrArg f (pi_eq_sum_univ' α)).trans ?_
  simp only [map_sum, map_zsmul]
  simp [f, res, dotProduct, Pi.single_apply]

theorem res_ints_eq_dotProduct (h : IsLow p x) (a : Fin n → ZMod p) : res p (integerLift a) x = a ⬝ᵥ (x ·) := by simp [res_eq h]

variable [HasField n] (t : FarTest L n) (K : Set (Fin n → 𝔸)) (𝕜 : Residue W p) (g : GL (Fin n) 𝔸)

open Classical in
def genericityDefect (s : ℝ) (a : Fin n → ZMod p) : ℝ :=
  if Set.InjOn (res p (integerLift a)) (address g ⁻¹' K) then min (max (t.value 𝕜.neutral (𝕜.farModel g (integerLift a) s) - genericCount W t) 0) 1 else 1

theorem flaw_mem_Icc (a) : genericityDefect t K 𝕜 g s a ∈ Set.Icc 0 1 := by unfold genericityDefect; split <;> simp

variable {t K} (sub : ∀ s, tsupport (t.label s).1 ⊆ K) (k : IsCompact K)
include sub k

theorem vectors_subset (s) : vectors g (t.label s).1 ⊆ (finite_address g k).toFinset := fun _ m => by simpa using sub s (subset_tsupport _ (mem_vectors.1 m))

theorem genericityDefect_smul (low : ∀ x, address g x ∈ K → IsLow p x) (z : 0 < s) {c : ZMod p} (ne : c ≠ 0) (a) : genericityDefect t K 𝕜 g s (c • a) = genericityDefect t K 𝕜 g s a := by
  have e x (m : address g x ∈ K) : res p (integerLift (c • a)) x = c * res p (integerLift a) x := by simp [res_ints_eq_dotProduct (low x m)]
  simp only [genericityDefect, 𝕜.value_eq_countOn t (vectors_subset g sub k)]
  rw [𝕜.countOn_congr t (mul_pos z (density_pos g)) ne fun x m => e x (by simpa using m)]
  classical
  exact if_congr (forall₄_congr fun x m y k => by rw [e x m, e y k, mul_right_inj' ne]) rfl rfl

variable (W) in
set_option maxHeartbeats 400000 in
theorem exists_card_flaw_lt_le_density (pos : 0 < ε) : ∃ C : ℝ, ∀ᶠ q in cofinite ×ˢ recedingFilter n, finiteGL q.2 ∈ integralGL _ → ∀ (𝕜 : Residue W q.1), ∀ s > 0, ∀ a d,
    #{c : ZMod q.1 | genericityDefect t K 𝕜 q.2 s a + ε < genericityDefect t K 𝕜 q.2 s (a + c • d)} ≤ C * density q.2 := by
  classical
  have k' : IsCompact (K ∪ (K - K)) := k.union (sub_eq_add_neg K K ▸ k.add k.neg)
  obtain ⟨A, many⟩ := Mirror.exists_card_le k'
  obtain ⟨B, B0, top⟩ := ((eventually_ge_atTop (0 : ℝ)).and (eventually_all.2 fun i : t.Slots =>
    ((t.label i).1.continuous.bddAbove_range_of_hasCompactSupport (t.label i).1.hasCompactSupport).elim fun b h => (eventually_ge_atTop b).mono fun B l =>
      show ∀ u, (t.label i).1 u ≤ B from fun u => (h ⟨u, rfl⟩).trans l)).exists
  obtain ⟨H, thin⟩ := Finite.exists_le fun i : t.Slots => 2 * A / t.kind (t.frame i)
  refine ⟨4 * (A * B) * H * t.weight ^ 2 / ε ^ 2 + A, (((eventually_isLow_of_compact k).and (tendsto_prime.eventually (eventually_res_add k'))).prod_mk many).mono ?_⟩
  rintro ⟨p, g⟩ ⟨⟨low, add⟩, many⟩ int 𝕜 s s0 a d
  dsimp only at *
  have r := density_pos g
  rw [div_le_iff₀ r] at many
  set S := (finite_address g k).toFinset
  have few : (#S : ℝ) ≤ A * density g := le_trans (mod_cast card_le_card fun _ => by simp +contextual [S]) many
  have line (c : ZMod p) x (m : x ∈ S) : res p (integerLift (a + c • d)) x = res p (integerLift a) x + c * res p (integerLift d) x := by simp [res_ints_eq_dotProduct (low g x int (by simpa [S] using m))]
  let G (c : ZMod p) := Set.InjOn (fun x => res p (integerLift a) x + c * res p (integerLift d) x) S
  let F (i : t.Slots) := 𝕜.frames.frame (t.kind (t.frame i) * (s * density g))
  have w (i : t.Slots) := (t.kind (t.frame i)).2
  have sc i := 𝕜.frames.scale_width (mul_pos (w i) (mul_pos s0 r))
  have val c : genericityDefect t K 𝕜 g s (a + c • d) =
      if G c then min (max (𝕜.countOn t (s * density g) S (fun x => res p (integerLift a) x + c * res p (integerLift d) x) (orders t g) - genericCount W t) 0) 1 else 1 := by
    refine if_congr (by rw [← (finite_address g k).coe_toFinset]; exact Set.EqOn.injOn_iff (line c)) ?_ rfl
    rw [𝕜.value_eq_countOn t (vectors_subset g sub k), Residue.countOn, Residue.countOn]
    refine congrArg (fun Z => min (max (solCount t.frame (𝕜.neutral t.coeff) Z - genericCount W t) 0) 1) (funext fun i => ?_)
    exact RankTwoForms.Planes.Acts.model_congr _ (fun x m => by rw [line c x m]) fun _ _ => rfl
  have zero := val 0
  rw [zero_smul, add_zero] at zero
  set Z : Finset (ZMod p) := {c | genericityDefect t K 𝕜 g s a + ε < genericityDefect t K 𝕜 g s (a + c • d)}
  have bad c (m : c ∈ Z) : G 0 ∧ (G c → 𝕜.countOn t (s * density g) S (fun x => res p (integerLift a) x + 0 * res p (integerLift d) x) (orders t g) + ε ≤
      𝕜.countOn t (s * density g) S (fun x => res p (integerLift a) x + c * res p (integerLift d) x) (orders t g)) := by
    have l := (mem_filter.1 m).2
    have o : G 0 := by_contra fun n => by rw [zero, ite_eq_right n] at l; linarith [(flaw_mem_Icc (s := s) t K 𝕜 g (a + c • d)).2]
    refine ⟨o, fun h => ?_⟩
    rw [zero, val, ite_eq_left o, ite_eq_left h] at l
    clear * - l pos; grind
  have first := (𝕜.line.restrict (.subtype G)).card_solCount_le t.frame (𝕜.neutral t.coeff) (s := Z.subtype G) (D := s * density g * (A * B)) (h := H / s)
    (K := fun i c => (F i).model ((t.label i).2 / t.kind (t.frame i)) S (fun x => (res p (integerLift a) x + c.1 * res p (integerLift d) x).val) (orders t g i))
    (Set.countable_iUnion fun i => (F i).finite.countable)
    (fun i => (𝕜.exists_member_model (F i) (by have := w i; rw [sc]; positivity) ((t.label i).2 / t.kind (t.frame i)) S (res p (integerLift a)) (res p (integerLift d))
      (orders t g i) (.subtype G) (·.2)).imp fun _ m => m.mono (Set.subset_iUnion (fun i => (F i).sites) i)
        (by have := w i
            rw [sc]
            grw [sum_le_card_nsmul _ _ (B / (t.kind (t.frame i) * density g)) fun x _ => max_le (by rw [orders]; gcongr; exact top ..) (by positivity), nsmul_eq_mul, few]
            exact le_of_eq (by field_simp))
        (by have := w i; rw [sc]; grw [few, ← thin i]; exact le_of_eq (by field_simp)))
    pos fun c m => ⟨⟨0, (bad c (mem_subtype.1 m)).1⟩, (bad c (mem_subtype.1 m)).2 c.2⟩
  have second : #{c ∈ Z | ¬G c} ≤ #(finite_address g k').toFinset := le_trans (card_le_card fun c m => by
    obtain ⟨m, no⟩ := mem_filter.1 m
    simp only [G, Set.InjOn, not_forall] at no
    obtain ⟨x, i, y, j, e, ne⟩ := no
    have ne := mt ((bad c m).1 i j) ne
    simp only [S, Set.Finite.coe_toFinset, Set.mem_preimage] at i j
    have m : address g (x - y) ∈ K ∪ (K - K) := .inr (by rw [map_sub]; exact Set.sub_mem_sub i j)
    have h α := add p le_rfl g int α _ _ m (.inl j)
    rw [sub_add_cancel] at h
    refine mem_image.2 ⟨x - y, by simpa using m, ?_⟩
    have u := h (integerLift a); have v := h (integerLift d)
    clear * - u v ne e; grind) (card_image_le (f := fun z => -res p (integerLift a) z / res p (integerLift d) z))
  rw [card_subtype, ← le_div_iff₀ (by positivity), show weightOf (𝕜.neutral t.coeff) = t.weight by simp [RankTest.weight, weightOf, slotOf, ← Hom.map_map]] at first
  rw [← card_filter_add_card_filter_not (s := Z) G, Nat.cast_add]
  grw [first, second, many]; exact le_of_eq (by field_simp)

end FormsAsCovers.Blur.Gauss
