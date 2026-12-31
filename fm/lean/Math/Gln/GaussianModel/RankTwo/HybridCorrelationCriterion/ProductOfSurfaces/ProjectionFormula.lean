import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.FamilyMaps
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.RuzsaInequality

namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Maass.Cycles Filter Topology

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] [Complete Ω] [Complete Ω'] {ι ι' α : Type} [Fintype ι] [Fintype ι'] [Nonempty ι] [Nonempty ι']
  {𝓕 : Varieties (fun _ : ℕ => Ω) ι} {𝓖 : Varieties (fun _ : ℕ => Ω') ι'} {φ : Sys Ω → Sys Ω'} {r : ι → ι'} {t : Finset α} {m : ℕ}

namespace Split
open scoped Nat
variable {s : Finset ι} {Y Y' Z Z' : 𝓕.Cl} {l : ℕ}

structure Along (s : Finset ι) (Z : 𝓕.Cl) : Prop where
  nef : Nef Z
  zero : ∀ i ∉ s, 𝓕.degree i Z = 0

omit [Complete Ω] [Nonempty ι] in
theorem Along.add (z : Along s Z) (w : Along s Z') : Along s (Z + Z') := ⟨z.nef.add w.nef, fun i n => by simp [z.zero i n, w.zero i n]⟩

omit [Complete Ω] [Nonempty ι] in
theorem Along.smul {c : ℝ} (z : Along s Z) (p : 0 ≤ c) : Along s (c • Z) := ⟨z.nef.smul p, fun i n => by simp [z.zero i n]⟩

omit [Complete Ω] [Nonempty ι] in
theorem Along.sum {Z : α → 𝓕.Cl} (z : ∀ a ∈ t, Along s (Z a)) : Along s (∑ a ∈ t, Z a) := Finset.sum_induction _ _ (fun _ _ => .add) ⟨.zero, by simp⟩ z

theorem along_rulings (𝓕 : Varieties (fun _ : ℕ => Ω) ι) (s) : Along s (∑ i ∈ s, 𝓕.ruling i) := by
  classical exact .sum fun j _ => ⟨by simp, fun i _ => by rw [degree_ruling]; grind⟩

theorem inter_rulings (s : Finset ι) (c) : 𝓕.inter ((∑ i ∈ s, 𝓕.ruling i).toChow ^ s.card * c) = s.card ! * 𝓕.inter ((∏ i ∈ s, (𝓕.ruling i).toChow) * c) := by
  classical
  rw [← nsmul_eq_mul, ← map_nsmul]
  exact inter_congr (by simp [(sum_pow_card s (x := fun i => num 𝓕 (𝓕.ruling i)) (ruling_sq 𝓕)).1, mul_assoc])

theorem inter_of_ne (h : m + l ≠ Fintype.card ι) (Z Y : 𝓕.Cl) : 𝓕.inter (Z.toChow ^ m * Y.toChow ^ l) = 0 := by
  simpa using inter_other (.replicate m Z + .replicate l Y) (by simpa)

theorem inter_of_lt (z : Along s Z) (y : Nef Y) (h : s.card < m) : 𝓕.inter (Z.toChow ^ m * Y.toChow ^ l) = 0 := by
  classical
  obtain e | e := ne_or_eq (m + l) (Fintype.card ι)
  · exact inter_of_ne e ..
  obtain ⟨k, c⟩ := Nat.exists_eq_add_of_lt (show l < sᶜ.card by have := s.card_add_card_compl; omega)
  refine le_antisymm (Degree.le_of_small (fun ε => ε ^ (k + 1) * ((Fintype.card ι)! * ((∏ i ∈ s, (𝓕.degree i Z + ε * 𝓕.degree i Y)) * ∏ i ∈ sᶜ, 𝓕.degree i Y)))
    fun ε p => le_of_mul_le_mul_left ?_ (pow_pos p l)) (((Moving.of z.nef).pow m).mul ((Moving.of y).pow l)).inter_nonneg
  have w := y.smul p.le
  have n := z.nef.add w
  have a := inter_pow_mul_mono z.nef n (le_add_of_nonneg_right w.nonneg) m ((Moving.of w).pow l)
  have b := inter_pow_mul_mono w n (le_add_of_nonneg_left z.nef.nonneg) l ((Moving.of n).pow m)
  rw [← pow_add, add_comm l, e, mul_comm] at b
  have := (a.trans b).trans ((div_le_iff₀' (by positivity)).1 n.vol_le)
  rw [← s.prod_mul_prod_compl, Finset.prod_congr (s₁ := sᶜ) (g := fun i => ε * 𝓕.degree i Y) rfl fun i n => by simp [z.zero i (by simpa using n)]] at this
  simp [smul_pow, Finset.prod_mul_distrib, c] at this
  linear_combination this

theorem exists_lead [DecidableEq ι] (z : Along s Z) (y : Nef Y) : ∃ g : ℝ → ℝ, Continuous g ∧
    g 0 = 𝓕.inter (Z.toChow ^ s.card * Y.toChow ^ sᶜ.card) / (s.card ! * sᶜ.card !) ∧ ∀ ε, 𝓕.vol (Z + ε • Y) = ε ^ sᶜ.card * g ε := by
  let a m := 𝓕.inter (Z.toChow ^ m * Y.toChow ^ (Fintype.card ι - m)) / (m ! * (Fintype.card ι - m)!)
  have e := s.card_add_card_compl
  refine ⟨fun ε => ∑ m ∈ .range (Fintype.card ι + 1), ε ^ (s.card - m) * a m, by fun_prop, ?_, fun ε => ?_⟩
  · refine (Finset.sum_eq_single_of_mem s.card (by simp; omega) fun m _ n => ?_).trans (by simp [a, Finset.card_compl])
    obtain l | l := n.lt_or_gt
    exacts [by rw [zero_pow (by omega), zero_mul], by simp [a, inter_of_lt z y l]]
  rw [Varieties.vol_add, Finset.mul_sum]; congr! 1 with m
  obtain l | l := lt_or_ge s.card m
  · simp [a, smul_pow, inter_of_lt z y l]
  · rw [← mul_assoc, ← pow_add, show sᶜ.card + (s.card - m) = Fintype.card ι - m by omega]; simp [a, smul_pow, mul_div]

theorem exchange [DecidableEq ι] (z : Along s Z) (z' : Along s Z') (y : Nef Y) (y' : Nef Y') : letI f (Z Y : 𝓕.Cl) := 𝓕.inter (Z.toChow ^ s.card * Y.toChow ^ sᶜ.card)
    f Z Y * f Z' Y' ≤ f Z Y' * f Z' Y := by
  have lim {f g : ℝ → ℝ} (h : ∀ ε > 0, ε ^ sᶜ.card * f ε ≤ ε ^ sᶜ.card * g ε) (a : Continuous f) (b : Continuous g) : f 0 ≤ g 0 :=
    sub_nonneg.1 (Degree.le_of_small (g - f) (fun ε e => sub_nonneg.2 (le_of_mul_le_mul_left (h ε e) (by positivity))) rfl (b.sub a))
  refine Degree.le_of_small (fun δ => 𝓕.inter ((Z.toChow + δ • Z'.toChow) ^ s.card * Y'.toChow ^ sᶜ.card) * 𝓕.inter (Z'.toChow ^ s.card * Y.toChow ^ sᶜ.card)) fun δ d => ?_
  have w := z'.smul d.le
  obtain ⟨f, _, f0, ef⟩ := exists_lead z y
  obtain ⟨f', _, f0', ef'⟩ := exists_lead w y'
  obtain ⟨g, _, g0, eg⟩ := exists_lead w y
  obtain ⟨g', _, g0', eg'⟩ := exists_lead (z.add w) y'
  have : f 0 * f' 0 ≤ g' 0 * g 0 := by
    refine lim (f := (f · * f' 0)) (g := (g' 0 * g ·)) (fun ε e => ?_) (by fun_prop) (by fun_prop)
    have := lim (f := (𝓕.vol (Z + ε • Y) * f' ·)) (g := fun γ => g' γ * 𝓕.vol (δ • Z' + ε • Y + γ • Y')) (fun γ c => by
      have := vol_ruzsa z.nef (y.smul e.le) (w.nef.add (y'.smul c.le))
      rw [ef', add_comm _ Z, ← add_assoc, eg', add_right_comm] at this; linear_combination this) (by fun_prop) 
      (.mul ‹_› (.div_const (by simpa using continuous_line 𝓕.inter (δ • Z' + ε • Y).toChow Y' 1 (Fintype.card ι)) _))
    simp only [zero_smul, add_zero, ef, eg] at this; linear_combination this
  rw [f0, f0', g0, g0', div_mul_div_comm, div_mul_div_comm, div_le_div_iff_of_pos_right (by positivity)] at this
  simp [smul_pow] at this
  exact le_of_mul_le_mul_left (by linear_combination this) (pow_pos d s.card)

theorem num_ext {a b : 𝓕.Chow} (h : ∀ Y : 𝓕.Cl, Nef Y → ∀ l : ℕ, 𝓕.inter (a * Y.toChow ^ l) = 𝓕.inter (b * Y.toChow ^ l)) : num 𝓕 a = num 𝓕 b :=
  num_eq.2 (pow_induction h (by simp +contextual [mul_add]) (by simp +contextual))

theorem num_pow (z : Along s Z) : num 𝓕 (Z.toChow ^ s.card) ∈ ℝ ∙ num 𝓕 (∏ i ∈ s, (𝓕.ruling i).toChow) := by
  classical
  refine Submodule.mem_span_singleton.2 ⟨𝓕.inter ((∏ i ∈ sᶜ, (𝓕.ruling i).toChow) * Z.toChow ^ s.card), (map_smul ..).symm.trans (num_ext fun Y y l => ?_)⟩
  have p := along_rulings 𝓕 s
  have q := (along_rulings 𝓕 sᶜ).nef
  rw [smul_mul_assoc, map_smul, smul_eq_mul]
  obtain rfl | n := eq_or_ne l sᶜ.card
  · have := (exchange z p y q).antisymm (exchange z p q y)
    beta_reduce at this
    rw [inter_rulings s, inter_rulings s] at this
    simp only [mul_comm _ ((∑ i ∈ sᶜ, 𝓕.ruling i).toChow ^ sᶜ.card), inter_rulings sᶜ, Finset.prod_compl_mul_prod, inter_prod_ruling] at this
    exact mul_left_cancel₀ (a := (s.card ! * sᶜ.card ! : ℝ)) (by positivity) (by linear_combination -this)
  · have n : s.card + l ≠ Fintype.card ι := by have := s.card_add_card_compl; omega
    have := (inter_rulings s _).symm.trans (inter_of_ne n _ Y)
    rw [inter_of_ne n, (mul_eq_zero.1 this).resolve_left (by positivity), mul_zero]

omit [Complete Ω] [Nonempty ι] in
theorem prod_mem {Z : α → 𝓕.Cl} {M : Submodule ℝ (Num 𝓕)} (z : ∀ a ∈ t, Along s (Z a)) (h : ∀ Z : 𝓕.Cl, Along s Z → num 𝓕 (Z.toChow ^ t.card) ∈ M) :
    num 𝓕 (∏ a ∈ t, (Z a).toChow) ∈ M := by
  rw [polarise, map_sum]
  exact M.sum_mem fun u m => by rw [map_smul, ← Cl.coe_sum]; exact M.smul_mem _ (h _ (.sum fun a n => z a (Finset.mem_powerset.1 m n)))

omit [Complete Ω] [Nonempty ι] in
theorem prod_ext {M : Type} [AddCommGroup M] [Module ℝ M] (F G : 𝓕.Chow →ₗ[ℝ] M) (Z : α → 𝓕.Cl)
    (h : ∀ Z : α → 𝓕.Cl, (∀ a, Nef (Z a)) → F (∏ a ∈ t, (Z a).toChow) = G (∏ a ∈ t, (Z a).toChow)) : F (∏ a ∈ t, (Z a).toChow) = G (∏ a ∈ t, (Z a).toChow) := by
  classical
  induction t using Finset.induction_on generalizing F G with
  | empty => exact h 0 (by simp)
  | insert a t n ih =>
    have key {Y : 𝓕.Cl} (y : Nef Y) := ih (F ∘ₗ .mulLeft ℝ Y.toChow) (G ∘ₗ .mulLeft ℝ Y.toChow) fun W w => by
      have := h (Function.update W a Y) fun b => by rw [Function.update_apply]; split_ifs; exacts [y, w b]
      rwa [Finset.prod_insert n, Function.update_self, Finset.prod_congr (g := fun b => (W b).toChow) rfl fun b m => by rw [Function.update_of_ne (by grind)]] at this
    obtain ⟨Y, Y', y, y', e⟩ := (Z a).exists_sub
    simpa [n, e, sub_mul] using congrArg₂ (· - ·) (key y) (key y')

end Split
open Split

theorem num_prod [DecidableEq ι] {s : Finset ι} {Z : α → 𝓕.Cl} (n : ∀ a ∈ t, Varieties.Nef (Z a)) (z : ∀ a ∈ t, ∀ i ∉ s, 𝓕.degree i (Z a) = 0) (e : t.card = s.card) :
    num 𝓕 (∏ a ∈ t, (Z a : 𝓕.Chow)) = 𝓕.inter ((∏ a ∈ t, (Z a : 𝓕.Chow)) * ∏ i ∈ sᶜ, (𝓕.ruling i : 𝓕.Chow)) • num 𝓕 (∏ i ∈ s, (𝓕.ruling i : 𝓕.Chow)) := by
  obtain ⟨c, h⟩ := Submodule.mem_span_singleton.1 (prod_mem (fun a m => ⟨n a m, z a m⟩) fun _ z => e ▸ num_pow z)
  rw [← num_eq.1 ((map_smul ..).trans h), ← h]
  simp [Finset.prod_mul_prod_compl, inter_prod_ruling]

theorem num_prod_eq_zero {s : Finset ι} {Z : α → 𝓕.Cl} (n : ∀ a ∈ t, Varieties.Nef (Z a)) (z : ∀ a ∈ t, ∀ i ∉ s, 𝓕.degree i (Z a) = 0) (e : s.card < t.card) :
    num 𝓕 (∏ a ∈ t, (Z a : 𝓕.Chow)) = 0 :=
  prod_mem (M := ⊥) (fun a m => ⟨n a m, z a m⟩) fun _ z => (num_ext (b := 0) fun _ y _ => by simp [inter_of_lt z y e]).trans (map_zero _)

omit [Nonempty ι] in
theorem Arrow.exists_along (h : Arrow 𝓕 𝓖 φ id r) {Z : 𝓕.Cl} (n : Nef Z) : ∃ W : 𝓖.Cl, Along (.map ⟨r, h.right⟩ .univ) W ∧ h.chow Z = num 𝓖 W := by
  obtain ⟨X, x, rfl⟩ := n.exists_cls
  exact ⟨_, ⟨.cls _, fun i n => (degree_cls (h.rational x) i).trans (h.other x (by simpa using n))⟩, h.chow_cls x⟩

theorem Arrow.chow_prod (h : Arrow 𝓕 𝓖 φ id r) (Z : α → 𝓕.Cl) (e : t.card = Fintype.card ι) :
    h.chow (∏ a ∈ t, (Z a : 𝓕.Chow)) = 𝓕.inter (∏ a ∈ t, (Z a : 𝓕.Chow)) • num 𝓖 (∏ i, (𝓖.ruling (r i) : 𝓖.Chow)) := by
  classical
  refine prod_ext h.chow.toLinearMap (𝓕.inter.smulRight _) Z fun Z n => ?_
  choose W w q using fun a => Arrow.exists_along h (n a)
  replace q : h.chow (∏ a ∈ t, (Z a).toChow) = num 𝓖 (∏ a ∈ t, (W a).toChow) := by simp [q]
  have := h.inter q
  rw [rest_id, mul_one, rest_eq 𝓖 (.map ⟨r, h.right⟩ .univ)ᶜ (by simp)] at this
  refine q.trans ((num_prod (fun a _ => (w a).nef) (fun a _ => (w a).zero) (by simpa)).trans ?_)
  rw [this, Finset.prod_map]; rfl

set_option linter.unusedSectionVars false in
theorem Arrow.chow_prod_eq_zero (h : Arrow 𝓕 𝓖 φ id r) (Z : α → 𝓕.Cl) (e : Fintype.card ι < t.card) : h.chow (∏ a ∈ t, (Z a : 𝓕.Chow)) = 0 := by
  refine prod_ext h.chow.toLinearMap 0 Z fun Z n => ?_
  choose W w q using fun a => Arrow.exists_along h (n a)
  simpa [q] using num_prod_eq_zero (t := t) (fun a _ => (w a).nef) (fun a _ => (w a).zero) (by simpa)

theorem Arrow.chow_pow (h : Arrow 𝓕 𝓖 φ id r) (Z : 𝓕.Cl) (e : m = Fintype.card ι) :
    h.chow Z ^ m = 𝓕.inter ((Z : 𝓕.Chow) ^ m) • num 𝓖 (∏ i, (𝓖.ruling (r i) : 𝓖.Chow)) := by
  simpa using Arrow.chow_prod h (t := .range m) (fun _ => Z) (by simpa)

theorem Arrow.chow_pow_eq_zero (h : Arrow 𝓕 𝓖 φ id r) (Z : 𝓕.Cl) (e : Fintype.card ι < m) : h.chow Z ^ m = 0 := by
  simpa using Arrow.chow_prod_eq_zero h (t := .range m) (fun _ => Z) (by simpa)

end RankTwoForms.Hybrid
