import Gln.Reciprocity.LocalLanglands.Compatibility.Propositions
import Gln.Reciprocity.LocalLanglands.Weights.SymmetricPowerTrace

open NumberField Matrix Complex
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalLanglandsTheory
open WeilDeligneTheory LocalLanglandsCorrespondence
open CharactersWithLocalConditions (Fld Gal)
namespace CircleWeights₂

theorem sum_ap {α β : Type} (M : Multiset α) (f : α → β → ℂ) (g : β) : (M.map f).sum g = (M.map fun a => f a g).sum := by
  induction M using Multiset.induction_on with
  | empty => rfl
  | cons a M ih => simp only [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, ih]

theorem thW_eq_sum_mul_nrm (x : Pt) (M : Multiset (BoundedIrreducibleWeilCharacter x.k x.P × ℤ)) : thW x M =
    ((M.map fun a => (a.1, (a.2 : ℝ) / 2)).map fun a : BoundedIrreducibleWeilCharacter x.k x.P × ℝ => a.1.1 * nrm x.k x.P a.2).sum := by
  rw [Multiset.map_map, thW]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun a _ => ?_)
  show _ = a.1.1 * nrm x.k x.P (((a.2 : ℝ) / 2 : ℝ) : ℂ)
  push_cast; rfl
def exps (x : Pt) (φ : Multiset ((BoundedIrreducibleWeilCharacter x.k x.P × ℕ) × ℝ)) : Multiset (BoundedIrreducibleWeilCharacter x.k x.P × ℝ) :=
  φ.bind fun a => (Finset.range (a.1.2 + 1)).val.map fun i : ℕ => (a.1.1, a.2 + (a.1.2 : ℝ) / 2 - i)
theorem exps_sum {γ : Type} [AddCommMonoid γ] (x : Pt) (φ : Multiset ((BoundedIrreducibleWeilCharacter x.k x.P × ℕ) × ℝ)) (f : BoundedIrreducibleWeilCharacter x.k x.P × ℝ → γ) :
    ((exps x φ).map f).sum = (φ.map fun a => ∑ i ∈ Finset.range (a.1.2 + 1), f (a.1.1, a.2 + (a.1.2 : ℝ) / 2 - i)).sum := by
  rw [exps, Multiset.map_bind, Multiset.sum_bind]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun a _ => ?_)
  rw [Multiset.map_map]; rfl
theorem chP_eq_sum_exps (x : Pt) (φ : Multiset ((BoundedIrreducibleWeilCharacter x.k x.P × ℕ) × ℝ)) :
    chP x φ = ((exps x φ).map fun a => a.1.1 * nrm x.k x.P a.2).sum := by
  rw [exps_sum]
  show (φ.map fun a => a.1.1.1 * seg x a.1.2 a.2).sum = _
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun a _ => ?_)
  rw [seg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  show _ = a.1.1.1 * nrm x.k x.P ((a.2 + (a.1.2 : ℝ) / 2 - i : ℝ) : ℂ)
  push_cast; rfl

theorem seven (C : St_circle) (x : Pt) (F : GQ → SU2 → ℂ) (M : Multiset (BoundedIrreducibleWeilCharacter x.k x.P × ℤ)) (φ : Multiset ((BoundedIrreducibleWeilCharacter x.k x.P × ℕ) × ℝ))
    (hM : IsWt x F M) (hF : ∀ σ ∈ x.W, ∀ b c, F σ (b * c * b⁻¹) = F σ c) (hs : ∀ a ∈ φ, |a.2| < 1 / 2) (e : thW x M = chP x φ) :
    (∀ a ∈ φ, a.2 = 0) ∧ ∀ σ ∈ x.W, ∀ c, F σ c = (φ.map fun a => a.1.1.1 σ * (TotallyRealAndCMFunctoriality.symPowerMatrix a.1.2 c.val).trace).sum := by
  rw [thW_eq_sum_mul_nrm, chP_eq_sum_exps] at e
  have e' : (M.map fun a => (a.1, (a.2 : ℝ) / 2)) = exps x φ := LocalCoefficients.wlf.dec.inj x e
  have z : ∀ a ∈ φ, a.2 = 0 := fun a ha => by
    have m : (a.1.1, a.2 + (a.1.2 : ℝ) / 2 - (0 : ℕ)) ∈ exps x φ :=
      Multiset.mem_bind.2 ⟨a, ha, Multiset.mem_map.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos _), rfl⟩⟩
    rw [← e'] at m
    obtain ⟨b, -, hb⟩ := Multiset.mem_map.1 m
    have h2 : (b.2 : ℝ) / 2 = a.2 + (a.1.2 : ℝ) / 2 - (0 : ℕ) := congrArg Prod.snd hb
    have h3 := abs_lt.1 (hs a ha)
    rw [Nat.cast_zero] at h2
    have l1 : b.2 < (a.1.2 : ℤ) + 1 := by
      have : (b.2 : ℝ) < (a.1.2 : ℝ) + 1 := by linarith [h3.2]
      exact_mod_cast this
    have l2 : (a.1.2 : ℤ) < b.2 + 1 := by
      have : (a.1.2 : ℝ) < (b.2 : ℝ) + 1 := by linarith [h3.1]
      exact_mod_cast this
    have l3 : (b.2 : ℝ) = (a.1.2 : ℝ) := by exact_mod_cast (by omega : b.2 = (a.1.2 : ℤ))
    linarith
  refine ⟨z, fun σ hσ c => ?_⟩
  obtain ⟨b, d, t, hd, rfl⟩ := C.2.1 c
  have ht : ‖t‖ = 1 := (C.1 t).2 ⟨d, hd⟩
  have e2 := congrArg (fun N : Multiset (BoundedIrreducibleWeilCharacter x.k x.P × ℝ) => (N.map fun a => a.1.1 σ * t ^ ⌊2 * a.2⌋).sum) e'
  refine (hF σ hσ b d).trans ((hM σ hσ d t hd).trans (Eq.trans ?_ ((congrArg Multiset.sum (Multiset.map_map _ _ M)).symm.trans
    (e2.trans ((exps_sum x φ _).trans ?_)))))
  · refine congrArg Multiset.sum (Multiset.map_congr rfl fun a _ => ?_)
    show _ = a.1.1 σ * t ^ ⌊2 * ((a.2 : ℝ) / 2)⌋
    rw [show 2 * ((a.2 : ℝ) / 2) = a.2 by ring, Int.floor_intCast]
  · refine congrArg Multiset.sum (Multiset.map_congr rfl fun a ha => ?_)
    rw [tr_conj, tr_diag _ d t hd ht, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    show a.1.1.1 σ * t ^ ⌊2 * (a.2 + (a.1.2 : ℝ) / 2 - i)⌋ = _
    rw [z a ha, show 2 * (0 + (a.1.2 : ℝ) / 2 - i) = (((a.1.2 : ℤ) - 2 * i : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast]

theorem ic (x : Pt) (F : GQ → SU2 → ℂ) (M : Multiset (BoundedIrreducibleWeilCharacter x.k x.P × ℤ)) (n : ℕ) (W : IsWt x F M) (e3 : F 1 1 = n) : IC x n (thW x M) := by
  obtain ⟨n', u, su, hu⟩ := LocalCoefficients.wlf.dec.isCh x (M.map fun a => (a.1, (a.2 : ℝ) / 2))
  replace hu := (thW_eq_sum_mul_nrm x M).trans hu
  suffices e : n' = n by subst e; exact ⟨u, su, hu⟩
  have o := x.W.one_mem
  have d0 := LocalCoefficients.wlf.weil.mul x 1 o 1 o
  rw [mul_one, left_eq_add] at d0
  have e1 : ch u 1 = n' := (dif_pos o).trans ((congrArg Matrix.trace u.map_one).trans (by simp))
  have e2 := W 1 o 1 1 (by rw [Diag, map_one]; exact Matrix.one_fin_two)
  have e4 : thW x M 1 = (M.map fun a => a.1.1 1 * (1 : ℂ) ^ a.2).sum := by
    refine (sum_ap _ _ _).trans (congrArg Multiset.sum (Multiset.map_congr rfl fun a _ => ?_))
    refine congrArg (a.1.1 1 * ·) (?_ : nrm x.k x.P ((a.2 : ℂ) / 2) 1 = 1 ^ a.2)
    rw [nrm, d0, Int.cast_zero, zero_mul, cpow_zero, _root_.one_zpow]
  exact Nat.cast_injective (R := ℂ) (e1.symm.trans ((congrFun hu 1).symm.trans (e4.trans (e2.symm.trans e3))))

variable {D : Datum} {k : Fld} [NumberField k] {n : ℕ} {ρ : D.Z → Mat n}
theorem inW (Br : St_bridge) (h : WeilFacts D) (p x) (σ : WW k (D.prime p x)) : D.MemWeilGroup p x σ ∧ ∀ c, D.H (inc k) (D.loc p x σ c) :=
  h.inW k (inc k) _ p x σ _ ((((Br k).2 D).2 p x (h.max p x).1 _ σ _).2 ⟨rfl, σ.2, rfl⟩)
def res (Br : St_bridge) (h : WeilFacts D) (hρ : D.IsRep (inc k) ρ) (p x) : WW k (D.prime p x) × SU2 →* Mat n where
  toFun g := ρ (D.loc p x g.1 g.2)
  map_one' := (congrArg ρ (h.one p x)).trans hρ.one
  map_mul' a b := (congrArg ρ (h.mul p x a.1 b.1 a.2 b.2 (inW Br h p x a.1).1 (inW Br h p x b.1).1)).trans
    (hρ.mul _ _ ((inW Br h p x a.1).2 _) ((inW Br h p x b.1).2 _))
theorem cls (Br : St_bridge) (h : WeilFacts D) (hρ : D.IsRep (inc k) ρ) (p x) (σ) (hσ : σ ∈ WW k (D.prime p x)) (b c : SU2) :
    (ρ (D.loc p x σ (b * c * b⁻¹))).trace = (ρ (D.loc p x σ c)).trace := by
  show (res Br h hρ p x (⟨σ, hσ⟩, b * c * b⁻¹)).trace = (res Br h hρ p x (⟨σ, hσ⟩, c)).trace
  have e1 : ((⟨σ, hσ⟩, b * c * b⁻¹) : WW k (D.prime p x) × SU2) = (⟨σ, hσ⟩, b * c) * (1, b⁻¹) := Prod.ext (mul_one _).symm rfl
  have e2 : ((⟨σ, hσ⟩, c) : WW k (D.prime p x) × SU2) = (1, b⁻¹) * (⟨σ, hσ⟩, b * c) :=
    Prod.ext (one_mul _).symm (inv_mul_cancel_left b c).symm
  rw [e1, e2, map_mul, map_mul, Matrix.trace_mul_comm]
end CircleWeights₂

theorem s_seven : St_seven := fun C x F M φ hM hF hs e => CircleWeights₂.seven C x F M φ hM hF hs e

theorem s_wt : St_wt := by
  intro C Br D h k _ n ρ p x hP hρ
  obtain ⟨s, d, r, ru, rk, rt⟩ := C.2.2.2 _ n (CircleWeights₂.res Br h hρ p x) (fun g => hρ.unitary _ ((CircleWeights₂.inW Br h p x g.1).2 _))
    (hρ.cont.comp_continuous (h.cont p x 1) fun c => (CircleWeights₂.inW Br h p x 1).2 c)
  obtain ⟨N, fN, hN⟩ := h.smooth k (inc k) n ρ p x hρ
  have sm : ∀ m, WeilDeligneTheory.Smooth (r m) := fun m => ⟨N, fN, fun g hg hg' => rk m g (hN g ⟨0, 0, rfl, fun y => by
    rw [pow_zero, pow_one, pow_one]; exact hg.1 y⟩ hg')⟩
  have bd : ∀ m, Bdd (r m) := fun m => ⟨1, fun g i j => entry_norm_bound_of_unitary (mem_unitaryGroup_iff'.2 (ru m g)) i j⟩
  have W : IsWt (PolarisedDeformation.pt k (D.prime p x) hP) (fun σ c => (ρ (D.loc p x σ c)).trace)
      (s.val.bind fun m => (boundedConstituents k (D.prime p x) (ch (r m))).map fun a => (a, m)) := fun σ hσ c t hc => by
    refine (rt ⟨σ, hσ⟩ c t hc).trans ?_
    rw [Multiset.map_bind, Multiset.sum_bind]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun m _ => ?_)
    have e := congrFun (LocalCoefficients.wlf.dec.ex0 (PolarisedDeformation.pt k _ hP) _ (r m) (sm m) (bd m)) σ
    rw [CircleWeights₂.sum_ap] at e
    have e2 : ch (r m) σ = (r m ⟨σ, hσ⟩).trace := dif_pos hσ
    rw [Multiset.map_map]
    exact (congrArg (· * t ^ m) (e2.symm.trans e.symm)).trans Multiset.sum_map_mul_right.symm
  exact ⟨_, W, CircleWeights₂.ic _ _ _ n W (by show (ρ (D.loc p x 1 1)).trace = n; rw [h.one, hρ.one]; simp)⟩

theorem s_fin : St_fin := by
  intro ev sv small D B six k _ A n ρ h
  have key : ∀ p x, (∀ a ∈ finiteParameter (PolarisedDeformation.pt k _ (B.weil.max p x).1) A, a.2 = 0) ∧ ∀ σ ∈ WW k (D.prime p x), ∀ c,
      (ρ (D.loc p x σ c)).trace = boundedParameterCharacter (PolarisedDeformation.pt k _ (B.weil.max p x).1) (finiteParameter (PolarisedDeformation.pt k _ (B.weil.max p x).1) A) σ c := fun p x => by
    obtain ⟨M, w, -⟩ := B.wt B.circle B.bridge D B.weil k n ρ p x (B.weil.max p x).1 h.2.1
    exact sv B.circle _ _ _ (finiteParameter (PolarisedDeformation.pt k _ (B.weil.max p x).1) A) w (CircleWeights₂.cls B.bridge B.weil h.2.1 p x) ((small B.prerequisites₃ k A).1 h.1 _ _)
      (((ev B.circle).1 _ _ _ _ ((ev B.circle).2.1 _ _ _ w) ((ev B.circle).2.2 D B k A n ρ (p, x) h)).trans (six k A (p, x) h.1))
  refine ⟨fun P hP => ?_, fun p x c σ hσ => ((key p x).2 σ hσ c).trans ?_⟩
  · obtain ⟨p, x, rfl⟩ := B.weil.onto P hP
    exact (key p x).1
  · unfold finiteParameterCharacter; symm; exact dif_pos (B.weil.max p x).1

end LocalLanglandsTheory
