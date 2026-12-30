import Mathlib

noncomputable section
namespace Automorphic.Reflection
open Finset
open AddMonoidAlgebra (single)
variable {G V V' : Type*} [AddCommGroup G] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']

def act : AddMonoidAlgebra ℂ G →ₐ[ℂ] Module.End ℂ (G → V) := AddMonoidAlgebra.lift ℂ _ G
  { toFun e := LinearMap.funLeft ℂ V (· + e.toAdd)
    map_one' := by ext; simp
    map_mul' _ _ := by ext; simp [add_assoc] }

@[simp] theorem act_single (e : G) (c : ℂ) (l : G → V) (g) : act (single e c) l g = c • l (g + e) := by simp [act]

theorem act_mul (r s) (l : G → V) : act (r * s) l = act r (act s l) := by simp

theorem map_act (φ : V →ₗ[ℂ] V') (r) (l : G → V) (g) : φ (act r l g) = act r (fun g => φ (l g)) g := by
  induction r using AddMonoidAlgebra.induction_linear <;> simp [*]

def poly (e : G) (s d : ℂ) : AddMonoidAlgebra ℂ G := 1 - single e s + single (e + e) d

theorem act_poly (e : G) (s d) (l : G → V) (g) : act (poly e s d) l g = l g - s • l (g + e) + d • l (g + e + e) := by
  simp [poly, add_assoc]

theorem poly_neg (e : G) {s d s' d' : ℂ} (h : d * s' = s) (k : d * d' = 1) : poly (-e) s d = single (-(e + e)) d * poly e s' d' := by
  simp only [poly, mul_add, mul_sub, mul_one, AddMonoidAlgebra.single_mul_single, h, k, neg_add_cancel, ← AddMonoidAlgebra.one_def]
  rw [neg_add, neg_add_cancel_right]; ring

variable (V) in
def Fixes (Z Y : Set G) : Submonoid (AddMonoidAlgebra ℂ G) where
  carrier := {r | ∀ l : G → V, (∀ g ∈ Z, l g = 0) → ∀ g, g ∈ Z ∨ g ∈ Y → act r l g = l g}
  one_mem' := by simp
  mul_mem' h k l z g m := by rw [act_mul, h _ (fun g m => (k l z g (.inl m)).trans (z g m)) g m, k l z g m]

theorem poly_mem {Z Y : Set G} {e} (s d) (h : ∀ g, g ∈ Z ∨ g ∈ Y → g + e ∈ Z) : poly e s d ∈ Fixes V Z Y := fun l z g m => by
  simp [act_poly, z _ (h g m), z _ (h _ (.inl (h g m)))]

theorem single_mem {Z : Set G} {e} (c) (h : ∀ g ∈ Z, g + e ∈ Z) : single e c ∈ Fixes V Z ∅ := fun l z g m => by
  have m := m.resolve_right id
  simp [z _ m, z _ (h g m)]

variable {ι : Type*} [DecidableEq ι] {S P : Finset ι} {deg : (ι → ℤ) →+ ℤ} {v : ι}

def step (w : ι) (y : ℝ) : (ι → ℤ) × ℝ := (Pi.single w 1, y)

def Polys (S : Finset ι) : Submonoid (AddMonoidAlgebra ℂ ((ι → ℤ) × ℝ)) := .closure {r | ∃ w ∈ S, ∃ y s d, r = poly (step w y) s d}

theorem poly_step {w} (m : w ∈ S) (y s d) : poly (step w y) s d ∈ Polys S := Submonoid.subset_closure ⟨w, m, y, s, d, rfl⟩

theorem peel {r} (m : r ∈ Polys S) {l : _ → V} (z : ∀ g : (ι → ℤ) × ℝ, (∃ w ∈ S, 0 < g.1 w) → l g = 0) {g} (p : ∀ w ∈ S, 0 ≤ g.1 w) :
    act r l g = l g := by
  refine (Submonoid.closure_le (S := Fixes V {g : (ι → ℤ) × ℝ | ∃ w ∈ S, 0 < g.1 w} {g})).2 ?_ m l z g (.inr rfl)
  rintro _ ⟨w, m, y, s, d, rfl⟩
  refine poly_mem _ _ ?_
  rintro g (⟨u, n, h⟩ | rfl)
  · exact ⟨u, n, by simp only [step, Prod.fst_add, Pi.add_apply, Pi.single_apply]; split_ifs <;> omega⟩
  · exact ⟨w, m, by have := p w m; simp [step]; omega⟩

theorem peel_deg (pos : ∀ w ∈ P, 0 < deg (Pi.single w 1)) {r} (m : r ∈ Polys P) {l : _ → V} {g}
    (z : ∀ h : (ι → ℤ) × ℝ, deg g.1 < deg h.1 → l h = 0) : act r l g = l g := by
  refine (Submonoid.closure_le (S := Fixes V {h : (ι → ℤ) × ℝ | deg g.1 < deg h.1} {g})).2 ?_ m l z g (.inr rfl)
  rintro _ ⟨w, m, y, s, d, rfl⟩
  have := pos w m
  refine poly_mem _ _ ?_
  rintro h (k | rfl) <;> simp [step] at * <;> omega

theorem least (sub : P ⊆ S) (mem : v ∈ P) (pos : ∀ w ∈ P, 0 < deg (Pi.single w 1)) (some : ∀ k, 0 < deg k → ∃ w ∈ S, 0 < k w)
    {L M : (ι → ℤ) × ℝ → V} {W W' U U'} (hW : W ∈ Polys {v}) (hW' : W' ∈ Polys (S.erase v)) (hU : U ∈ Polys {v}) (hU' : U' ∈ Polys (P.erase v))
    (e : act (W' * W) L = act (U' * U) M) (long : ∀ g, (∃ w ∈ S, 0 < g.1 w) → L g = 0) {d} (short : ∀ g, deg g.1 ≠ d → M g = 0) :
    (∀ y, L (0, y) = 0) ∨ (∀ y, M (0, y) = L (0, y)) ∧ (∀ j ≠ 0, ∀ y, M (Pi.single v j, y) = 0) ∧
      ∀ j y, act W L (Pi.single v j, y) = act U M (Pi.single v j, y) := by
  have mono {S T : Finset ι} (h : S ⊆ T) : Polys S ≤ Polys T := Submonoid.closure_mono fun _ ⟨w, m, k⟩ => ⟨w, h m, k⟩
  have w : W' * W ∈ Polys S := mul_mem (mono (erase_subset ..) hW') (mono (by simpa using sub mem) hW)
  have u : U' * U ∈ Polys P := mul_mem (mono (erase_subset ..) hU') (mono (by simpa) hU)
  have top (g) (h : d ≤ deg g.1) : M g = act (W' * W) L g := by rw [e, peel_deg pos u fun k l => short k (by omega)]
  have keeps {S T : Finset ι} {r} (m : r ∈ Polys T) {l : _ → V} (z : ∀ g : (ι → ℤ) × ℝ, (∃ w ∈ S, 0 < g.1 w) → l g = 0) (g)
      (p : ∃ w ∈ S, 0 < g.1 w) : act r l g = 0 := by
    refine ((Submonoid.closure_le (S := Fixes V {g : (ι → ℤ) × ℝ | ∃ w ∈ S, 0 < g.1 w} ∅)).2 ?_ m l z g (.inl p)).trans (z g p)
    rintro _ ⟨w, m, y, s, d, rfl⟩
    refine poly_mem _ _ ?_
    rintro g (⟨u, n, h⟩ | ⟨⟨⟩⟩)
    exact ⟨u, n, by simp only [step, Prod.fst_add, Pi.add_apply, Pi.single_apply]; split_ifs <;> omega⟩
  have high (g) (p : ∃ w ∈ S, 0 < g.1 w) : M g = 0 := by
    by_cases h : deg g.1 = d
    exacts [(top g h.ge).trans (keeps w long g p), short g h]
  have zero (y) : M (0, y) = L (0, y) := by
    rw [← peel w long (by simp), e, peel (mono sub u) high (by simp)]
  by_cases h : d = 0; swap
  · exact .inl fun y => zero y ▸ short _ (by simpa [eq_comm] using h)
  refine .inr ⟨zero, fun j n y => short _ ?_, fun j y => ?_⟩
  · rw [show Pi.single v j = j • (Pi.single v 1 : ι → ℤ) by simp [← Pi.single_smul], map_zsmul, h]
    exact mul_ne_zero n (pos v mem).ne'
  have := congrFun e (Pi.single v j, y)
  rwa [act_mul, act_mul, peel hW' (keeps hW fun g ⟨w, m, p⟩ => long g ⟨w, mem_of_mem_erase m, p⟩) (by simp +contextual),
    peel hU' (keeps hU fun g ⟨w, m, p⟩ => high g ⟨w, sub (mem_of_mem_erase m), p⟩) (by simp +contextual)] at this

open ComplexConjugate

def factor (e : G) (a ω : ℂ) (r : ℝ) : AddMonoidAlgebra ℂ G := poly e (a * r) (ω * r ^ 2)

def Unitary (a ω : ℂ) : Prop := conj ω * a = conj a ∧ conj ω * ω = 1

theorem Unitary.factor {a ω} (h : Unitary a ω) (e : G) {r : ℝ} (n : r ≠ 0) :
    factor (-e) (conj a) (conj ω) r = single (-(e + e)) (conj ω * r ^ 2) * factor e a ω r⁻¹ := by
  have : (r : ℂ) ≠ 0 := mod_cast n
  apply poly_neg <;> push_cast <;> field_simp
  exacts [h.1, h.2]

theorem relations (sub : P ⊆ S) (mem : v ∈ P) (pos : ∀ w ∈ P, 0 < deg (Pi.single w 1)) (out : ∀ w ∈ S \ P, deg (Pi.single w 1) = 0)
    (some : ∀ k, 0 < deg k → ∃ w ∈ S, 0 < k w) {a ω b η : ι → ℂ} {r y : ι → ℝ} (hr : ∀ w, r w ∈ Set.Ioo 0 1)
    (ua : ∀ w ∈ P, Unitary (a w) (ω w)) (ub : ∀ w ∈ P, Unitary (b w) (η w)) {l L M : (ι → ℤ) × ℝ → V}
    (hL : L = act ((∏ w ∈ P, factor (step w 0) (a w) (ω w) (r w)) * ∏ w ∈ S, factor (-step w (y w)) (conj (b w)) (conj (η w)) (r w)) l)
    (hM : M = act ((∏ w ∈ P, factor (-step w 0) (conj (a w)) (conj (ω w)) (r w)) * ∏ w ∈ S, factor (step w (y w)) (b w) (η w) (r w)) l)
    (long : ∀ g, (∃ w ∈ S, 0 < g.1 w) ∨ g.1 v < 0 → L g = 0) (short : ∀ g h, deg g.1 ≠ deg h.1 → M g = 0 ∨ M h = 0) :
    a v • L 0 = b v • L (0, y v) ∧ ω v • L 0 = η v • L (0, 2 * y v) := by
  obtain ⟨d, short⟩ : ∃ d, ∀ g, deg g.1 ≠ d → M g = 0 := by
    by_cases! h : ∀ g, M g = 0
    exacts [⟨0, fun g _ => h g⟩, h.elim fun h n => ⟨_, fun g k => (short g h k).resolve_right n⟩]
  let W w := factor (step w 0) (a w) (ω w) (r w)⁻¹ * factor (step w (y w)) (b w) (η w) (r w)
  let U w := factor (step w 0) (a w) (ω w) (r w) * factor (step w (y w)) (b w) (η w) (r w)⁻¹
  let C := (∏ w ∈ P, single ((0, -(y w + y w)) : (ι → ℤ) × ℝ) (ω w * conj (η w))) *
    ∏ w ∈ S \ P, factor (-step w (y w)) (conj (b w)) (conj (η w)) (r w)
  have hC : C ∈ Fixes V {g | deg g.1 ≠ d} ∅ := mul_mem (prod_mem fun w _ => single_mem _ (by simp))
    (prod_mem fun w m => poly_mem _ _ (by simp [step, out w m]))
  have hW {w S} (m : w ∈ S) : W w ∈ Polys S := mul_mem (poly_step m _ _ _) (poly_step m _ _ _)
  have hU {w S} (m : w ∈ S) : U w ∈ Polys S := mul_mem (poly_step m _ _ _) (poly_step m _ _ _)
  have key : ∏ w ∈ P, W w * factor (step w 0) (a w) (ω w) (r w) * factor (-step w (y w)) (conj (b w)) (conj (η w)) (r w) =
      ∏ w ∈ P, U w * single ((0, -(y w + y w)) : (ι → ℤ) × ℝ) (ω w * conj (η w)) * factor (-step w 0) (conj (a w)) (conj (ω w)) (r w) *
        factor (step w (y w)) (b w) (η w) (r w) := prod_congr rfl fun w m => by
    have : single (-(step w (y w) + step w (y w))) (conj (η w) * r w ^ 2) =
        single ((0, -(y w + y w)) : (ι → ℤ) × ℝ) (ω w * conj (η w)) * single (-(step w 0 + step w 0)) (conj (ω w) * r w ^ 2) := by
      rw [AddMonoidAlgebra.single_mul_single]; congr 1
      · simp [step]
      · linear_combination -conj (η w) * r w ^ 2 * (ua w m).2
    rw [(ua w m).factor _ (hr w).1.ne', (ub w m).factor _ (hr w).1.ne', this]; simp only [W, U]; ring
  obtain z | ⟨zero, none, e⟩ := least sub mem pos some (L := L) (M := act C M) (hW (mem_singleton_self v))
    (W' := (∏ w ∈ S \ P, factor (step w (y w)) (b w) (η w) (r w)) * ∏ w ∈ P.erase v, W w)
    (mul_mem (prod_mem fun w m => poly_step (by grind) _ _ _) (prod_mem fun w m => hW (by grind))) (hU (mem_singleton_self v))
    (prod_mem fun w (m : w ∈ P.erase v) => hU m) (by
      rw [hL, hM, ← act_mul, ← act_mul, ← act_mul, mul_assoc _ _ (W v), prod_erase_mul _ _ mem, prod_erase_mul _ _ mem]
      refine congrArg (fun r => act r l) ?_
      simp only [← prod_sdiff sub, C]
      simp only [prod_mul_distrib] at key
      linear_combination ((∏ w ∈ S \ P, factor (step w (y w)) (b w) (η w) (r w)) *
        ∏ w ∈ S \ P, factor (-step w (y w)) (conj (b w)) (conj (η w)) (r w)) * key)
    (fun g h => long g (.inl h)) (fun g h => (hC M short g (.inl h)).trans (short g h))
  · simp [← Prod.mk_zero_zero, z]
  have none' (j) (n : j ≠ 0) (y) : L (Pi.single v j, y) = 0 := long _ (n.lt_or_gt.symm.imp (fun h => ⟨v, sub mem, by simpa⟩) (by simp))
  have add (j : ℤ) (x y) : (Pi.single v j, x) + step v y = (Pi.single v (j + 1), x + y) := by simp [step, Pi.single_add]
  have e₁ := e (-1) 0
  have e₂ := e (-2) 0
  simp only [W, U, act_mul, factor, act_poly, add] at e₁ e₂
  simp [none, none', zero] at e₁ e₂
  have n : (r v : ℂ) ≠ 0 := mod_cast (hr v).1.ne'
  have lt := (hr v).2.trans ((one_lt_inv₀ (hr v).1).2 (hr v).2)
  rw [← Prod.mk_zero_zero, two_mul]; constructor
  · apply smul_right_injective V (show (r v : ℂ)⁻¹ - r v ≠ 0 from mod_cast sub_ne_zero.2 lt.ne')
    linear_combination (norm := module) -e₁
  · apply smul_right_injective V (show (r v : ℂ)⁻¹ ^ 2 - r v ^ 2 ≠ 0 from mod_cast sub_ne_zero.2 (pow_lt_pow_left₀ lt (hr v).1.le two_ne_zero).ne')
    linear_combination (norm := module) e₂

end Automorphic.Reflection
