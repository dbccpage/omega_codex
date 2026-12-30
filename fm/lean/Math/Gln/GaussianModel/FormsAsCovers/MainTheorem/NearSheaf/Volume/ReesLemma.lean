import Gln.GaussianModel.FormsAsCovers.SheafTests.GluingLabels
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Weight

namespace FormsAsCovers.Summit.Near.Volume
open Filter Topology FormsAsCovers.Tests FormsAsCovers.Tests.Space Finset

variable {Ω A Λ : Type} [CommRing A] [Algebra ℝ A] [PseudoMetricSpace Λ] {Y : Space Ω} {S : Set Ω} {e u v r ω ω' G H K : Ω → ℝ} {g : Ω → Λ} {x y : A}

variable (A Y S) in
structure Numbers where
  cl : (Ω → ℝ) →ₗ[ℝ] A
  deg : A →ₗ[ℝ] ℝ
  apart {u v : Ω → ℝ} : u ∈ Y.Div → v ∈ Y.Div → (∀ p ∈ S, u p = 0 ∨ v p = 0) → ∀ x, deg (cl u * (cl v * x)) = 0
  nonneg {u : Ω → ℝ} {x : A} : u ∈ Y.Div → (∀ p ∈ S, 0 ≤ u p) → x ∈ Subsemiring.closure (cl '' Y.Convex) → 0 ≤ deg (cl u * x)

theorem exists_part (lab : Y.IsLabel e g) (F : (Ω → ℝ) →ₗ[ℝ] ℝ) {V : Λ → Set Λ} (mem : ∀ x, V x ∈ 𝓝 x) (a : u ∈ Y.Div) (n : 0 ≤ u) (b : Below u e) (pos : 0 < F u) :
    ∃ x, ∃ v ∈ Y.Div, 0 ≤ v ∧ v ≤ u ∧ (∀ p, 0 < v p → 0 < e p ∧ g p ∈ V x) ∧ 0 < F v := by
  choose φ one φ0 using fun x => Weight.exists_bump x (mem x)
  obtain ⟨⟨K, cpt, all⟩, c, c0, l⟩ := And.intro lab.compact b
  obtain ⟨s, -, cov⟩ := cpt.elim_nhds_subcover (fun x => φ x ⁻¹' Set.Ioi 1) fun x _ => (isOpen_Ioi.preimage (φ x).continuous).mem_nhds (one x)
  have nn (x) : 0 ≤ c • weigh g (φ x) e := fun p => mul_nonneg c0 (mul_nonneg (φ0 x _).1 (lab.nonneg p))
  obtain ⟨G, k, sum⟩ := exists_parts s (fun x => Y.Div.smul_mem c (lab.weigh_div (φ x) lab.div (.of_le lab.nonneg le_rfl))) nn a n fun p => by
    rw [Finset.sum_apply]
    obtain z | z := (show 0 ≤ e p from lab.nonneg p).eq_or_lt'
    · exact (le_of_abs_le (l p)).trans (by simp [weigh, z])
    obtain ⟨x, m, o⟩ := Set.mem_iUnion₂.1 (cov (all p z))
    exact ((le_of_abs_le (l p)).trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left z.le (le_of_lt o)) c0)).trans (single_le_sum (fun x _ => nn x p) m)
  rw [← sum, map_sum] at pos
  obtain ⟨x, -, pos⟩ := exists_lt_of_sum_lt (sum_const_zero.trans_lt pos)
  refine ⟨x, _, (k x).1, (k x).2.1, (k x).2.2.trans inf_le_left, fun p q => ?_, pos⟩
  obtain ⟨r, z⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul (lt_min_iff.1 (q.trans_le ((k x).2.2 p))).2.ne')
  exact ⟨(lab.nonneg p).lt_of_ne' z, (φ0 x _).2 r⟩

theorem abs_div (a : u ∈ Y.Div) : |u| ∈ Y.Div := sup_div a (neg_mem a)

namespace Numbers
variable (ν : Numbers A Y S)

def nef : Subsemiring A := .closure (ν.cl '' Y.Convex)

theorem cl_nef (c : H ∈ Y.Convex) : ν.cl H ∈ ν.nef := Subsemiring.subset_closure ⟨H, c, rfl⟩

theorem mono (a : u ∈ Y.Div) (b : v ∈ Y.Div) (l : ∀ p ∈ S, u p ≤ v p) (n : x ∈ ν.nef) : ν.deg (ν.cl u * x) ≤ ν.deg (ν.cl v * x) := by
  simpa [sub_mul] using ν.nonneg (sub_mem b a) (by simpa) n

theorem le_mul (a : u ∈ Y.Div) (b : v ∈ Y.Div) (c : ℝ) (l : ∀ p ∈ S, u p ≤ c * v p) (n : x ∈ ν.nef) : ν.deg (ν.cl u * x) ≤ c * ν.deg (ν.cl v * x) := by
  simpa using ν.mono a (Y.Div.smul_mem c b) l n

theorem congr_pow (a : r ∈ Y.Div) (b : u ∈ Y.Div) (c : v ∈ Y.Div) (h : ∀ p ∈ S, r p ≠ 0 → u p = v p) (k : ℕ) :
    ν.deg (ν.cl r * ν.cl u ^ k) = ν.deg (ν.cl r * ν.cl v ^ k) := by
  obtain ⟨x, e⟩ := sub_dvd_pow_sub_pow (ν.cl u) (ν.cl v) k
  rw [← sub_eq_zero, ← map_sub, ← mul_sub, e, ← map_sub]
  exact ν.apart a (sub_mem b c) (fun p m => or_iff_not_imp_left.2 fun n => sub_eq_zero.2 (h p m n)) x

theorem exists_sub (a : x ∈ ν.nef) (b : y ∈ ν.nef) (k : ℕ) : ∃ z ∈ ν.nef, x ^ k = y ^ k + (x - y) * z :=
  ⟨∑ i ∈ range k, x ^ i * y ^ (k - 1 - i), sum_mem fun _ _ => mul_mem (pow_mem a _) (pow_mem b _), by linear_combination -geom_sum₂_mul x y k⟩

variable (e ω) in
structure Moves : Prop where
  le (p) : |ω p| ≤ 1
  div {u : Ω → ℝ} : u ∈ Y.Div → Below u e → ω * u ∈ Y.Div
  eq {u v : Ω → ℝ} {x : A} : u ∈ Y.Div → Below u e → v ∈ Y.Div → Below v e → x ∈ ν.nef → ν.deg (ν.cl (ω * u) * (ν.cl v * x)) = ν.deg (ν.cl u * (ν.cl (ω * v) * x))

theorem moves (lab : Y.IsLabel e g) (w : Weight Λ) (le : ∀ x, |w x| ≤ 1) : ν.Moves e fun p => w (g p) := by
  refine ⟨fun _ => le _, lab.weigh_div w, fun {u v x} a a' b b' n => ?_⟩
  let μ (u : Ω → ℝ) : (Λ → ℝ) →ₗ[ℝ] A := ν.cl ∘ₗ .mulRight ℝ u ∘ₗ .funLeft ℝ ℝ g
  let β := ((LinearMap.mul ℝ A).compl₁₂ (μ u) (.mulRight ℝ x ∘ₗ μ v)).compr₂ ν.deg
  let mk {f : Λ → ℝ} (s : Graph.IsSigned f) : Weight Λ := .mk f s.1.choose_spec.locallyLipschitz
  obtain ⟨H, dom⟩ := lab.weighs b b'
  have loc {f f'} (i : Graph.IsSigned f) (j : Graph.IsSigned f') (h : ∀ x, f x = 0 ∨ f' x = 0) : β f f' = 0 :=
    ν.apart (lab.weigh_div (mk i) a a') (lab.weigh_div (mk j) b b') (fun p _ => (h (g p)).imp (mul_eq_zero_of_left · _) (mul_eq_zero_of_left · _)) x
  have bound {f f'} (i : Graph.IsSigned f) (j : Graph.IsSigned f') : |β f f'| ≤ ν.deg (ν.cl |u| * (ν.cl H * x)) := by
    have d := lab.weigh_div (mk i) a a'
    have l (p) : |weigh g (mk i) u p| ≤ |u p| := (abs_mul ..).trans_le (mul_le_of_le_one_left (abs_nonneg _) (i.2 _))
    have k {K} (c : K ∈ Y.Convex) := And.intro (ν.mono d (abs_div a) (fun p _ => le_of_abs_le (l p)) (mul_mem (ν.cl_nef c) n))
      (ν.mono (neg_mem (abs_div a)) d (fun p _ => neg_le_of_abs_le (l p)) (mul_mem (ν.cl_nef c) n))
    have p := k (dom (mk j) j.2).1; have q := k (dom (mk j) j.2).2
    change |ν.deg (ν.cl (weigh g (mk i) u) * (ν.cl (weigh g (mk j) v) * x))| ≤ _
    simp only [map_add, map_sub, map_neg, add_mul, sub_mul, mul_add, mul_sub, neg_mul] at p q
    rw [abs_le]; constructor <;> linarith [p.1, p.2, q.1, q.2]
  obtain ⟨K, cpt, all⟩ := lab.compact
  obtain ⟨f, L, lip, one, eq⟩ := w.exists_lipschitz cpt le
  have := Graph.swap_weight (f := (2⁻¹ : ℝ) • (f + 1)) (β - β.flip) (fun _ => sub_self _)
    ⟨(Graph.Lip.add ⟨L, lip⟩ (.const 1)).const_mul _, fun x => by have := one x; dsimp; grind⟩ (fun i j h => by simp [loc i j h, loc j i fun x => (h x).symm])
    fun i j => (abs_sub _ _).trans (add_le_add (bound i j) (bound j i))
  have same {u} : Below u e → ν.cl ((fun p => w (g p)) * u) = μ u f := fun ⟨c, _, l⟩ => congrArg ν.cl <| funext fun p => by
    obtain z | z := (show 0 ≤ e p from lab.nonneg p).eq_or_lt'
    exacts [by simp [show u p = 0 by simpa [z] using l p], by simp [eq (all p z)]]
  have unit (u) : ν.cl u = μ u 1 := congrArg ν.cl (one_mul u).symm
  rw [same a', same b', unit u, unit v]
  change β f 1 = β 1 f
  simp only [LinearMap.sub_apply, LinearMap.flip_apply, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul] at this
  linarith

namespace Moves
variable {ν} (h : ν.Moves e ω)
include h

theorem below : Below u r → Below (ω * u) r | ⟨c, z, l⟩ => ⟨c, z, fun p => (abs_mul ..).trans_le ((mul_le_of_le_one_left (abs_nonneg _) (h.le p)).trans (l p))⟩

theorem mono (le : r ≤ e) : ν.Moves r ω :=
  have k {u} : Below u r → Below u e := fun ⟨c, z, l⟩ => ⟨c, z, fun p => (l p).trans (mul_le_mul_of_nonneg_left (le p) z)⟩
  ⟨h.le, fun a b => h.div a (k b), fun a b c d => h.eq a (k b) c (k d)⟩

theorem mul (k : ν.Moves e ω') : ν.Moves e (ω * ω') := by
  refine ⟨fun p => (abs_mul ..).trans_le ((mul_le_of_le_one_left (abs_nonneg _) (h.le p)).trans (k.le p)), fun a b => ?_, fun a b c d n => ?_⟩ <;> rw [mul_assoc ω]
  · exact h.div (k.div a b) (k.below b)
  · rw [h.eq (k.div a b) (k.below b) c d n, k.eq a b (h.div c d) (h.below d) n, ← mul_assoc ω', mul_comm ω']

theorem rees (de : e ∈ Y.Div) (ne : 0 ≤ e) (nω : 0 ≤ ω) (cK : K ∈ Y.Convex) (cH : H ∈ Y.Convex) (cv : v ∈ Y.Convex) {k : ℕ}
    (on : ∀ p ∈ S, ω p ≠ 0 → 0 < e p → e p = -K p ∧ H p + v p ≤ 0) (pos : 0 < ν.deg (ν.cl (ω * e) * ν.cl H ^ k)) : 0 < ν.deg (ν.cl (ω * e) * ν.cl K ^ k) := by
  have be := Below.of_le ne le_rfl
  have nn {u x} (d : u ∈ Y.Div) (n : 0 ≤ u) (l : u ≤ e) (m : x ∈ ν.nef) := ν.nonneg (h.div d (.of_le n l)) (fun p _ => mul_nonneg (nω p) (n p)) m
  have cG := add_mem cH cv
  replace pos : 0 < ν.deg (ν.cl (ω * e) * ν.cl (H + v) ^ k) := by
    obtain ⟨y, n, eq⟩ := ν.exists_sub (ν.cl_nef cG) (ν.cl_nef cH) k
    rw [eq, mul_add, map_add, map_add, add_sub_cancel_left]
    exact add_pos_of_pos_of_nonneg pos (nn de ne le_rfl (mul_mem (ν.cl_nef cv) n))
  replace on : ∀ p ∈ S, ω p ≠ 0 → 0 < e p → e p = -K p ∧ (H + v) p ≤ 0 := on
  generalize H + v = G at cG pos on
  obtain ⟨δ, zδ, small⟩ := exists_pos_mul_lt pos (ν.deg (ν.cl |G| * ν.cl G ^ k))
  have cδ := Y.Convex.smul_mem zδ.le cG
  have cL := Y.sup_mem cK cδ
  have dG := abs_div (mem_div cG)
  obtain ⟨r, dr, er⟩ : ∃ r ∈ Y.Div, ∀ p, r p = max (e p - δ * |G p|) 0 := ⟨(e - δ • |G|) ⊔ 0, by divisor, fun _ => rfl⟩
  have nr : 0 ≤ r := fun p => by simp [er]
  have le : r ≤ e := fun p => er p ▸ max_le (sub_le_self _ (by positivity)) (ne p)
  have br := Below.of_le nr le
  have at' {u : Ω → ℝ} (n : 0 ≤ u) (l : u ≤ e) (p) (m : p ∈ S) (z : (ω * u) p ≠ 0) : 0 < u p ∧ e p = -K p ∧ r p = max (e p + δ * G p) 0 :=
    have q := (n p).lt_of_ne' (right_ne_zero_of_mul z); have o := on p m (left_ne_zero_of_mul z) (q.trans_le (l p))
    ⟨q, o.1, by simp [er, abs_of_nonpos o.2]⟩
  obtain ⟨y, n, eq⟩ := ν.exists_sub (ν.cl_nef cK) (ν.cl_nef cL) k
  have e₁ := ν.apart (h.div de be) (add_mem (sub_mem (mem_div cK) (mem_div cL)) dr) (fun p m => or_iff_not_imp_left.2 fun z => by
    have := at' ne le_rfl p m z; dsimp; clear * - this; grind) y
  have e₂ := ν.apart (h.div dr br) (add_mem (mem_div cK) de) (fun p m => or_iff_not_imp_left.2 fun z => by simp [(at' nr le p m z).2.1]) y
  have e₃ := ν.congr_pow (h.div dr br) (mem_div cL) (mem_div cδ) (fun p m z => by have := at' nr le p m z; dsimp; clear * - this; grind) k
  have e₄ := ν.le_mul (sub_mem (h.div de be) (h.div dr br)) dG δ (fun p _ => (mul_sub ..).symm.trans_le
    ((mul_le_of_le_one_left (sub_nonneg.2 (le p)) (le_of_abs_le (h.le p))).trans (by rw [er, Pi.abs_apply]; linarith [le_max_left (e p - δ * |G p|) 0]))) (pow_mem (ν.cl_nef cG) k)
  have e₅ := nn (sub_mem de dr) (sub_nonneg.2 le) (sub_le_self _ nr) (pow_mem (ν.cl_nef cL) k)
  rw [eq]
  simp only [map_add, map_sub, add_mul, sub_mul, mul_add, mul_sub, map_smul, smul_pow, mul_smul_comm, smul_eq_mul] at e₁ e₂ e₃ e₄ e₅ ⊢
  linarith [h.eq de be dr br n, nn dr nr le (mul_mem (ν.cl_nef cK) n), congrArg ν.deg (mul_left_comm (ν.cl e) (ν.cl (ω * r)) y),
    mul_pos (pow_pos zδ k) (show 0 < ν.deg (ν.cl (ω * r) * ν.cl G ^ k) by linarith)]

end Moves
end Numbers
end FormsAsCovers.Summit.Near.Volume
