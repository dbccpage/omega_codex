import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.FormalMaps
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.Depth

noncomputable section
namespace SteinbergForms.Abelian.Germ
open MvPowerSeries Module
set_option linter.unusedSectionVars false

variable {σ ι κ ρ k : Type} [Field k] [Fintype σ] [Fintype ι] [Fintype κ] [Fintype ρ] (ψ : Germ ι κ k)

def ideal : Ideal (MvPowerSeries ι k) := .span (Set.range ψ)

def IsFinite : Prop := ∃ n, deep ι k n ≤ ψ.ideal

def length : ℕ := finrank k (MvPowerSeries ι k ⧸ ψ.ideal)

def IsBasis (e : ρ → MvPowerSeries ι k) : Prop := Function.Bijective fun c : ρ → MvPowerSeries κ k => ∑ i, e i * ψ.pull (c i)

variable {ψ} {χ : Germ σ ι k}

theorem ideal_eq : ψ.ideal = (deep κ k 1).map ψ.pull := by simp [ideal, deep_one, Ideal.map_span, ← Set.range_comp, Function.comp_def]
theorem ideal_comp : (ψ.comp χ).ideal = ψ.ideal.map χ.pull := by rw [ideal, ideal, Ideal.map_span, ← Set.range_comp]; rfl
theorem ideal_le : ψ.ideal ≤ deep ι k 1 := Ideal.span_le.2 (by simp [Set.range_subset_iff])
theorem pull_mem_ideal {f} (h : constantCoeff f = 0) : ψ.pull f ∈ ψ.ideal := ψ.ideal_eq ▸ Ideal.mem_map_of_mem _ (mem_deep_one.2 h)

theorem mem_ideal_pow {q : ℕ} [NeZero q] {f} : f ∈ (pow q : Germ ι ι k).ideal ↔ ∀ d : ι →₀ ℕ, (∀ i, d i < q) → coeff d f = 0 := by
  simpa [ideal, pow] using mem_span_pow (f := f) (s := .univ) (n := q)

theorem isFinite_pow (q : ℕ) [NeZero q] : (pow q : Germ ι ι k).IsFinite :=
  ⟨∑ _ : ι, q + 1, fun _ h => mem_ideal_pow.2 fun d l => mem_deep.1 h d (Nat.lt_succ_of_le (d.degree_eq_sum ▸ Finset.sum_le_sum fun i _ => (l i).le))⟩

theorem isFinite_iff : ψ.IsFinite ↔ deep ι k 1 ≤ ψ.ideal.radical := by
  refine ⟨fun ⟨n, h⟩ f m => ⟨n, h (by simpa using pow_mem_deep m n)⟩, fun h => ?_⟩
  obtain ⟨q, l⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h (IsNoetherian.noetherian _)
  exact (isFinite_pow (ι := ι) (k := k) (q + 1)).imp fun n a => a.trans <| Ideal.span_le.2 <| Set.range_subset_iff.2 fun i =>
    Ideal.pow_mem_of_pow_mem _ (l (Ideal.pow_mem_pow (by simp) q)) q.le_succ

theorem IsFinite.comp (h : ψ.IsFinite) (h' : χ.IsFinite) : (ψ.comp χ).IsFinite :=
  isFinite_iff.2 <| (isFinite_iff.1 h').trans <| Ideal.radical_le_radical_iff.2 <| by
    rw [ideal_comp, χ.ideal_eq]; exact (Ideal.map_mono (isFinite_iff.1 h)).trans (Ideal.map_radical_le _)

theorem IsFinite.of_comp (h : (ψ.comp χ).IsFinite) : χ.IsFinite :=
  h.imp fun _ l => l.trans (by rw [ideal_comp, χ.ideal_eq]; exact Ideal.map_mono ideal_le)

def boxEquiv (q : ℕ) [NeZero q] : (MvPowerSeries ι k ⧸ (pow q : Germ ι ι k).ideal) ≃ₗ[k] (ι → Fin q) → k :=
  let e (a : ι → Fin q) : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => a i
  let f : MvPowerSeries ι k →ₗ[k] (ι → Fin q) → k := .pi fun a => coeff (e a)
  have i : Function.Injective e := fun a b h => funext fun i => Fin.ext congr($h i)
  (Submodule.Quotient.restrictScalarsEquiv k _).symm ≪≫ₗ Submodule.quotEquivOfEq _ _ (Submodule.ext fun g => mem_ideal_pow.trans
    ⟨fun h => funext fun a => h _ fun i => (a i).2, fun h d l => by simpa [f, e] using congrFun h fun i => ⟨d i, l i⟩⟩) ≪≫ₗ
    f.quotKerEquivOfSurjective i.surjective_comp_right

theorem length_pow (q : ℕ) [NeZero q] : (pow q : Germ ι ι k).length = q ^ Fintype.card ι := by
  classical
  simp [length, (boxEquiv q).finrank_eq]

theorem IsFinite.finite (h : ψ.IsFinite) : Module.Finite k (MvPowerSeries ι k ⧸ ψ.ideal) := by
  obtain ⟨n, h⟩ := h
  have := Module.Finite.equiv (boxEquiv (ι := ι) (k := k) (n + 1)).symm
  have l : (pow (n + 1) : Germ ι ι k).ideal ≤ ψ.ideal :=
    Ideal.span_le.2 (Set.range_subset_iff.2 fun i => h (deep_anti (by simp) (pow_mem_deep (n := 1) (by simp) _)))
  exact .of_surjective (Ideal.Quotient.factorₐ k l).toLinearMap (Ideal.Quotient.factor_surjective l)

theorem IsFinite.length_pos (h : ψ.IsFinite) : 0 < ψ.length := by
  have := h.finite
  have := Ideal.Quotient.nontrivial_iff.2 ((Ideal.ne_top_iff_one ψ.ideal).2 fun m => by simpa using ideal_le m)
  exact finrank_pos

theorem ideal_of_isUnit [DecidableEq ι] {ψ : Germ ι ι k} (u : IsUnit (jacobian ψ)) : ψ.ideal = deep ι k 1 :=
  ideal_le.antisymm fun f h => by simpa [← comp_pull, inv_comp u] using ψ.pull_mem_ideal (f := ψ.inv.pull f) (by simpa using h)

theorem length_of_isUnit [DecidableEq ι] {ψ : Germ ι ι k} (u : IsUnit (jacobian ψ)) : ψ.length = 1 := by
  rw [length, show ψ.ideal = (pow 1).ideal by rw [ideal_of_isUnit u, deep_one]; simp [ideal, pow], ← length, length_pow, one_pow]

theorem IsFinite.reg (h : ψ.IsFinite) (c : Fintype.card κ = Fintype.card ι) {s : Finset κ} {i} (m : i ∉ s) : Formal.Reg (ψ i) (.span (ψ '' s)) := by
  classical
  obtain ⟨n, h⟩ := h
  have a (t : Finset ι) : Formal.Depth ψ.ideal t.card (.span ((X · ^ n) '' (↑tᶜ : Set ι))) := by
    induction t using Finset.induction with
    | empty => trivial
    | insert j t l d =>
      rw [Finset.card_insert_of_notMem l]
      refine ⟨X j ^ n, h (by simpa using pow_mem_deep (n := 1) (f := (X j : MvPowerSeries ι k)) (by simp) n), fun f a => mem_span_pow.2 fun e b => ?_, ?_⟩
      · simpa [X_pow_eq, coeff_add_monomial_mul] using mem_span_pow.1 a (.single j n + e) fun i z => by
          simp only [Finset.mem_compl, Finset.mem_insert, not_or] at z
          simpa [z.1] using b i (by simp [z])
      · rwa [← Finset.insert_compl_insert l, Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert] at d
  refine Formal.Depth.reg (by simpa [c, ideal] using a .univ) (fun i => IsLocalRing.maximalIdeal_le_jacobson _ ?_) m
  simp [isUnit_iff_constantCoeff]

variable (ψ) in
@[simps] def combine (e : ρ → MvPowerSeries ι k) : (ρ → MvPowerSeries κ k) →ₗ[k] MvPowerSeries ι k where
  toFun c := ∑ i, e i * ψ.pull (c i)
  map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum]

variable {e : ρ → MvPowerSeries ι k}

theorem combine_smul (a : MvPowerSeries κ k) (c) : ψ.combine e (a • c) = ψ.pull a * ψ.combine e c := by simp [Finset.mul_sum, mul_left_comm]

theorem combine_mem {I : Ideal _} {c : ρ → MvPowerSeries κ k} (h : ∀ i, c i ∈ I) : ψ.combine e c ∈ I.map ψ.pull :=
  sum_mem fun i _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (h i))

theorem exists_combine {I J : Ideal (MvPowerSeries κ k)} (h : ∀ f, ∃ c, f - ψ.combine e c ∈ J.map ψ.pull) {f} (m : f ∈ I.map ψ.pull) :
    ∃ c, (∀ i, c i ∈ I) ∧ f - ψ.combine e c ∈ (I * J).map ψ.pull := by
  induction m using Submodule.closure_induction with
  | zero => exact ⟨0, by simp, by simp⟩
  | add x y _ _ a b =>
    obtain ⟨c, a, a'⟩ := a; obtain ⟨d, b, b'⟩ := b
    exact ⟨c + d, fun i => add_mem (a i) (b i), by rw [map_add, add_sub_add_comm]; exact add_mem a' b'⟩
  | smul_mem f _ m =>
    obtain ⟨a, m, rfl⟩ := m; obtain ⟨c, l⟩ := h f
    refine ⟨a • c, fun i => Ideal.mul_mem_right _ _ m, ?_⟩
    rw [combine_smul, smul_eq_mul, mul_comm f, ← mul_sub, Ideal.map_mul]; exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ m) l

theorem combine_surjective (h : ∀ f, ∃ c, f - ψ.combine e c ∈ ψ.ideal) : Function.Surjective (ψ.combine e) := fun f => by
  rw [ideal_eq] at h
  choose! c a b using fun n f => exists_combine (I := deep κ k n) h (f := f)
  let x : ℕ → ρ → MvPowerSeries κ k := Nat.rec 0 fun n x => x + c n (f - ψ.combine e x)
  have s n : x (n + 1) = x n + c n (f - ψ.combine e (x n)) := rfl
  have m n : f - ψ.combine e (x n) ∈ (deep κ k n).map ψ.pull := by
    induction n with
    | zero => simp [Ideal.map_top]
    | succ n m => rw [s, map_add, ← sub_sub]; exact Ideal.map_mono (Ideal.mul_le.2 fun _ u _ w => mul_mem_deep u w) (b n _ m)
  choose w l using fun i => exists_limit (x := (x · i)) fun n => by simpa only [s, Pi.add_apply, add_sub_cancel_left] using a n _ (m n) i
  refine ⟨w, eq_of_deep fun n => Ideal.map_le_iff_le_comap.2 (fun _ => ψ.pull_deep) ?_⟩
  simpa only [map_sub, sub_sub_sub_cancel_right] using sub_mem (combine_mem (ψ := ψ) (e := e) (c := w - x n) (l · n)) (m n)

theorem IsFinite.isBasis (h : ψ.IsFinite) (c : Fintype.card κ = Fintype.card ι) {e : ρ → MvPowerSeries ι k}
    (b : Function.Bijective fun a : ρ → k => ∑ i, a i • Ideal.Quotient.mk ψ.ideal (e i)) : ψ.IsBasis e := by
  classical
  have r (c) : Ideal.Quotient.mk ψ.ideal (ψ.combine e c) = ∑ i, constantCoeff (c i) • Ideal.Quotient.mk ψ.ideal (e i) := by
    rw [combine_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => Ideal.Quotient.eq (y := constantCoeff (c i) • e i).2 ?_
    convert Ideal.mul_mem_left _ (e i) (ψ.pull_mem_ideal (f := c i - C (constantCoeff (c i))) (by simp)) using 1
    simp [smul_eq_C_mul]; ring
  refine ⟨(injective_iff_map_eq_zero (ψ.combine e)).2 fun a z => ?_, combine_surjective fun f => ?_⟩
  swap
  · obtain ⟨a, l⟩ := b.2 (Ideal.Quotient.mk _ f)
    exact ⟨fun i => C (a i), Ideal.Quotient.eq.1 (by rw [r, ← l]; simp)⟩
  suffices l : ∀ (t : Finset κ) a, ψ.combine e a ∈ Ideal.span (ψ '' ↑tᶜ) → ∀ i, a i ∈ Ideal.span (X '' (↑tᶜ : Set κ)) from
    funext fun i => by simpa using l .univ a (by rw [z]; exact zero_mem _) i
  intro t
  induction t using Finset.induction with
  | empty =>
    simp only [Finset.compl_empty, Finset.coe_univ, Set.image_univ, ← deep_one, mem_deep_one]
    exact fun a m => congrFun (b.1 (a₂ := 0) (((r a).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 m)).trans (by simp)))
  | insert j t n ih =>
    rw [← Finset.insert_compl_insert n] at ih
    have n : j ∉ (insert j t)ᶜ := by simp
    generalize (insert j t)ᶜ = s at *
    simp only [Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert] at ih
    have l (q : ℕ) : ∀ a, ψ.combine e a ∈ Ideal.span (ψ '' s) → ∀ i, ∃ g, a i - X j ^ q * g ∈ Ideal.span (X '' (s : Set κ)) := by
      induction q with
      | zero => exact fun a _ i => ⟨a i, by simp⟩
      | succ q l =>
        intro a m i
        choose a' u using fun i => Formal.mem_adjoin.1 (ih a (Ideal.mem_sup_right m) i)
        have w := combine_mem (ψ := ψ) (e := e) (c := a - (X j : MvPowerSeries κ k) • a') fun i => by simpa [mul_comm] using u i
        simp only [map_sub, combine_smul, Ideal.map_span, Set.image_image, pull_X] at w
        obtain ⟨g, l⟩ := l a' (h.reg c n _ (by simpa only [sub_sub_cancel] using sub_mem m w)) i
        exact ⟨g, by convert add_mem (u i) (Ideal.mul_mem_left _ (X j) l) using 1; ring⟩
    refine fun a m i => mem_span_X.2 fun d z => ?_
    obtain ⟨g, l⟩ := l (d j + 1) a m i
    simpa [X_pow_dvd_iff.1 (dvd_mul_right (X j ^ (d j + 1)) g) d (by simp)] using mem_span_X.1 l d z

theorem IsFinite.exists_basis (h : ψ.IsFinite) (c : Fintype.card κ = Fintype.card ι) : ∃ e : Fin ψ.length → MvPowerSeries ι k, ψ.IsBasis e := by
  have := h.finite
  let b : Basis (Fin ψ.length) k (MvPowerSeries ι k ⧸ ψ.ideal) := finBasis ..
  choose e l using fun i => Ideal.Quotient.mk_surjective (b i)
  exact ⟨e, h.isBasis c (by simpa only [l, ← b.equivFun_symm_apply] using b.equivFun.symm.bijective)⟩

theorem IsBasis.finrank_map (b : ψ.IsBasis e) (I : Ideal (MvPowerSeries κ k)) :
    finrank k (MvPowerSeries ι k ⧸ I.map ψ.pull) = Fintype.card ρ * finrank k (MvPowerSeries κ k ⧸ I) := by
  classical
  let E := LinearEquiv.ofBijective (ψ.combine e) b
  have m : (Submodule.pi .univ fun _ : ρ => I.restrictScalars k).map E.toLinearMap = (I.map ψ.pull).restrictScalars k := by
    refine le_antisymm (by rintro _ ⟨c, h, rfl⟩; exact combine_mem (h · trivial)) fun f h => ?_
    obtain ⟨c, l, z⟩ := exists_combine (e := e) (J := ⊥) (fun f => (b.2 f).imp fun c z => by simp [← z]) h
    exact ⟨c, fun i _ => l i, show ψ.combine e c = f from (sub_eq_zero.1 (by simpa using z)).symm⟩
  have := ((Submodule.Quotient.equiv _ _ E m).symm ≪≫ₗ Submodule.quotientPi _ ≪≫ₗ (Finsupp.linearEquivFunOnFinite k _ ρ).symm).finrank_eq
  rwa [finrank_finsupp] at this

theorem IsFinite.length_comp (h : χ.IsFinite) (c : Fintype.card ι = Fintype.card σ) : (ψ.comp χ).length = ψ.length * χ.length := by
  obtain ⟨e, b⟩ := h.exists_basis c
  rw [length, ideal_comp, b.finrank_map, Fintype.card_fin, mul_comm]; rfl

end SteinbergForms.Abelian.Germ
