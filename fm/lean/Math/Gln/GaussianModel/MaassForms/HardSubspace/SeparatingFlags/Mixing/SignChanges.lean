import Gln.GaussianModel.MaassForms.HardSubspace.SeparatingFlags.Mixing.Basic
import Gln.GaussianModel.MaassForms.HardSubspace.SeparatingFlags.Mixing.Smoothing
import Gln.GaussianModel.MaassForms.HardSubspace.SeparatingFlags.Flags.PauliOrbitCentre

noncomputable section
namespace Maass.HardSubspace₂.SeparatingFlags₂.Mixing
open GaussianFoundations GaussianFoundations.Flag Lin.Sub Function MeasureTheory
open Flags (sign Action mem_of_double)
open scoped BigOperators
variable {L : Lin} [Ranked L] {α κ B : Type} [Fintype α] [Fintype κ] [Fintype B] (S : Set α) {X : L.Sub α} {x : α → L.M} (F G : GaussianFoundations.Flag (L.Sub α))

theorem map_eq {g : Mat α α} (h : Unimodular g) : h.map X = X.map g := rfl

theorem repeats_eq : repeats κ X = X.right κ := rfl

theorem isEmb {g : Mat α α} (h : Unimodular g) : (h.map (L := L)).IsEmb :=
  ⟨⟨fun _ => rk_map_eq fun _ _ e => (h _).1 (by simpa)⟩, fun _ _ => SetLike.coe_injective (Set.image_inter (h _).1)⟩

open Classical in
theorem unimodular_sign : Unimodular (.of fun x a => if a ∈ S then -x a else x a) := fun _ _ => Involutive.bijective fun x => by
  ext a; by_cases m : a ∈ S <;> simp [m]

def negate : Map (L.Sub α) (L.Sub α) := (unimodular_sign S).map

open Classical in
theorem mem_negate : x ∈ negate S X ↔ (fun a => if a ∈ S then -x a else x a) ∈ X := by
  refine Set.mem_image_iff_of_inverse (f := Mat.app _) (s := (X : Set (α → L.M))) (g := fun (x : α → L.M) a => if a ∈ S then -x a else x a) ?_ ?_ <;> intro x <;> ext a <;> by_cases m : a ∈ S <;> simp [m]

theorem reflects : Reflects (negate (L := L) S) := ⟨isEmb _, fun X => by ext; simp only [mem_negate]; congr! 2; split_ifs <;> simp⟩

theorem negate_comm (T : Set α) (X : L.Sub α) : negate S (negate T X) = negate T (negate S X) := by
  ext; simp only [mem_negate]; congr! 2; split_ifs <;> rfl

theorem d_map {f : Map (L.Sub α) (L.Sub α)} (h : f.IsEmb) : d (F.map f) (G.map f) = d F G := by rw [d, h.d2, d]

theorem d_repeats [Nonempty κ] : d (F.map (repeats κ)) (G.map (repeats κ)) = d F G := by
  rw [← sq_eq_sq₀ (d_nonneg ..) (d_nonneg ..), d_sq, d_sq, Copies.d2_repeats]; simp [mul_div_mul_left]

theorem displacement_eq {g : Mat (κ × α) (κ × α)} (h : Unimodular g) : displacement F h = d (F.map (repeats κ)) ((F.map (repeats κ)).map h.map) := by
  rw [displacement, Nat.card_eq_fintype_card, d]

theorem d_map_le {f : Map (L.Sub α) (L.Sub α)} (h : f.IsEmb) : d F (F.map f) ≤ 2 * d F G + d G (G.map f) := by
  linarith [d_triangle F G (F.map f), d_triangle G (G.map f) (F.map f), d_map G F h, d_comm F G]

theorem displacement_signs (S : κ → Set α) : displacement F (unimodular_sign {p : κ × α | p.2 ∈ S p.1}) ^ 2 = 𝔼 k, d F (F.map (negate (S k))) ^ 2 := by
  have : joint (F.map (repeats κ)) ((F.map (repeats κ)).map (negate {p | p.2 ∈ S p.1})) = ∑ k, joint F (F.map (negate (S k))) := joint_eq _ _ fun s t => by
    rw [Measure.real, Measure.finsetSum_apply, ENNReal.toReal_sum (by simp)]
    simp only [← measureReal_def, joint_quadrant, ← rk_pi]; congr 1; ext; simp [repeats_eq, mem_negate, forall_and]
  rw [displacement_eq, d_sq, ← negate, d2_sq_eq_integral, this, integral_finsetSum_measure fun _ _ => (memLp_sub ..).integrable_sq]
  simp [Fintype.expect_eq_sum_div_card, d_sq, d2_sq_eq_integral, ← Finset.sum_div]; ring

def odd (c : α → B → Bool) (u : B → Bool) : Set α := {a | sign (c a) u = -1}

theorem mem_negate_odd {c : α → B → Bool} {u} : x ∈ negate (odd c u) X ↔ (fun a => sign (c a) u • x a) ∈ X := by
  rw [mem_negate]; congr! 2 with a
  obtain e | e := mul_self_eq_one_iff.1 (Flags.sign_mul_self (c a) u) <;> simp [odd, e]

def parities (c : α → B → Bool) : Action (Multiplicative (B → Bool)) (L.Sub α) :=
  ⟨fun u => negate (odd c u.toAdd), fun _ => isEmb _, fun _ => by ext; simp [mem_negate_odd],
    fun _ _ _ => by ext; simp only [mem_negate_odd, toAdd_mul, Flags.sign_add, smul_smul, Int.mul_comm]⟩

variable (two : ∀ v : L.M, v + v = 0 → v = 0)
include two

theorem mem_of_pow {n : ℕ} (h : (2 ^ n : ℤ) • x ∈ X) : x ∈ X := by
  induction n with
  | zero => simpa using h
  | succ n ih => exact ih (mem_of_double two (by rwa [← add_smul, ← mul_two]))

theorem indicator_mem (h : x ∈ X) (k : x ∈ negate S X) : S.indicator x ∈ X := mem_of_double two <| by
  convert sub_mem h ((mem_negate S).1 k) using 1; ext a; by_cases m : a ∈ S <;> simp [m]

theorem lowers_proj {w : ℝ} (p : 0 ≤ w) (h : F.map (negate S) ≤ F.shift w) : Lowers (proj S) F w := fun t x m => by
  rw [proj_app]; refine indicator_mem S two (F.step_le (by linarith) m) ?_
  have : F t ≤ negate S (F (t - w)) := by simpa [(reflects S).twice] using (negate S).mono (h t)
  exact this m

theorem mixSet_eq : 2 * mixSet F S = dist F (F.map (negate S)) / Fintype.card α := by
  rw [mixSet, ← mul_div_assoc]; congr 1
  refine (((F.integrates_mean.sub (F.integrates_meanOn _)).sub (F.integrates_meanOn _)).mul 2).unique (integrates_dist ..) fun t => ?_
  have e : F t ⊓ summands S ⊔ F t ⊓ summands Sᶜ = F t ⊓ negate S (F t) := by
    refine le_antisymm (sup_le (fun x m => ⟨m.1, (mem_negate S).2 ?_⟩) fun x m => ⟨m.1, (mem_negate S).2 ?_⟩) fun x m => ?_
    · convert neg_mem (s := F t) m.1 using 2; have := mem_summands.1 m.2; simp_all
    · convert (mem_inf.1 m).1 using 2; have := mem_summands.1 m.2; simp_all
    · have := indicator_mem S two m.1 m.2
      exact mem_sup.2 ⟨_, ⟨this, mem_summands.2 (by simp +contextual)⟩, _, ⟨sub_mem (H := F t) m.1 this, mem_summands.2 (by simp +contextual)⟩, by simp⟩
  have a := rk_sup_add_inf (F t ⊓ summands S) (F t ⊓ summands Sᶜ)
  rw [e, ← inf_inf_distrib_left, ← summands_inter, Set.inter_compl_self, summands_empty, inf_bot_eq, rk_bot] at a
  simp only [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, map_apply, (reflects S).rk_eq, rk_summands, rk_top, ← S.ncard_add_ncard_compl, Nat.cast_add]
  split_ifs <;> linarith

theorem exists_split [Complete L] [DecidableEq B] (c : α → B → Bool) :
    ∃ G : GaussianFoundations.Flag (L.Sub α), (∀ T, G.map (negate (c ⁻¹' T)) = G) ∧ d F G ^ 2 ≤ 𝔼 u, d F (F.map (negate (odd c u))) ^ 2 := by
  classical
  refine ⟨(parities c).centre F, fun T => GaussianFoundations.Flag.ext fun t => ?_, ?_⟩
  · refine (eq_of_le_of_rk_le (α := L.Sub α) (fun x m => ?_) ((reflects _).rk_eq _).le).symm
    have k (u) := mem_negate_odd.1 (((parities c).centre_fixed F t (.ofAdd u)).ge m)
    refine (mem_negate _).2 (mem_of_pow two (n := Fintype.card B) ?_)
    convert sum_mem fun b (_ : b ∈ Finset.univ) => zsmul_mem (sum_mem fun u (_ : u ∈ Finset.univ) => zsmul_mem (k u) (sign u b)) (if b ∈ T then -1 else 1)
    ext a; simp only [Finset.sum_apply, Pi.smul_apply, toAdd_ofAdd, smul_smul, ← Finset.sum_smul, Flags.sign_comm (c a), Flags.sum_sign]
    by_cases m : c a ∈ T <;> simp [m]
  · simp only [d_sq, ← Finset.expect_div]; gcongr ?_ / _
    exact (le_mul_of_one_le_left (sq_nonneg _) one_le_two).trans
      (((parities c).delta_sq_le F).trans_eq (Fintype.expect_equiv Multiplicative.toAdd _ _ fun _ => rfl))

end Maass.HardSubspace₂.SeparatingFlags₂.Mixing
