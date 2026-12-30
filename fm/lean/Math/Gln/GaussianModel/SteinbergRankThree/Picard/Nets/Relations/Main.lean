import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Relations.GlobalSections
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.CoxRing

noncomputable section

namespace SteinbergRankThree.Picard.Relations

open Maass Half Lam Finset MvPolynomial
open Minors (Lines)
open scoped NNReal

variable [Datum] {σ : Scale} {ι κ : Type} [Fintype ι] [Fintype κ] {p : (cox σ ι).Point} {ν μ ξ : Lines ι} {f t : Scalars σ ι}

def Takes (ν μ : Lines ι) (f : Scalars σ ι) : Prop := ∀ w : Width, IsSect ν.1 μ.1 w (f w)

theorem Takes.mem (h : Takes ν μ f) (m : t ∈ (cox σ ι).sec (ξ + ν)) : f * t ∈ (cox σ ι).sec (ξ + μ) := fun w =>
  (m w).trans (add_comm ν ξ ▸ add_comm μ ξ ▸ (h w).shift ξ)

variable (p) in
def Vanishes (ν μ : Lines ι) (f : Scalars σ ι) : Prop := ∀ ξ, ∀ t ∈ (cox σ ι).sec (ξ + ν), f * t ∈ p.zero (ξ + μ)

theorem Takes.vanishes (h : Takes ν μ f) (m : t ∈ (cox σ ι).sec (ξ + ν)) (n : t ∉ p.zero (ξ + ν)) (z : f * t ∈ p.zero (ξ + μ)) : Vanishes p ν μ f := by
  refine fun ζ s k => ((p.mul (h.mem k) m).1 ?_).resolve_right n
  convert (p.mul (h.mem m) k).2 (.inl z) using 1; exacts [congrArg _ (by abel), by ring]

variable (ι) in
abbrev ample : Lines ι := ⟨_, polar_mem⟩

variable (σ) in
theorem exists_net (μ : Lines ι) : ∃ (n : ℕ) (x : Fin n → Scalars σ ι), (cox σ ι).IsNet (ample ι + μ) x := by
  have k := (Line.wide_polar (p := piPolar ι)).add_right μ.1
  choose n q h using k.exists_isNet σ
  exact ⟨n, fun c w => q w w.2 c, k, fun w => h w w.2⟩

variable (p) in
theorem exists_not_vanishes {ν μ : κ → Lines ι} {f : κ → Scalars σ ι} (h : ∀ i (w : Width), IsPower (ν i).1 (μ i).1 w (f i w))
    (cover : ∀ (w : Width) x, ∃ i, x ∈ units (ν i).1 (μ i).1 w (f i w)) : ∃ i, ¬Vanishes p (ν i) (μ i) (f i) := by
  classical
  choose n x net using fun i => exists_net σ (∑ j ∈ univ.erase i, μ j + ν i)
  have e (i) : ample ι + ∑ j ∈ univ.erase i, μ j + μ i = ample ι + ∑ j, μ j := by rw [add_assoc, sum_erase_add _ _ (mem_univ i)]
  simp only [← add_assoc] at net
  have k (w : Width) : IsNet (ample ι + ∑ j, μ j).1 w fun c : Σ i, Fin (n i) => f c.1 w * x c.1 c.2 w := by
    refine ⟨fun ⟨i, c⟩ => (((net i).2 w).power c).trans ?_, fun y => ?_⟩
    · rw [← e i, add_comm _ (ν i), add_comm _ (μ i)]; exact (h i w).shift _
    obtain ⟨i, a⟩ := cover w y
    obtain ⟨c, b⟩ := ((net i).2 w).cover y
    exact ⟨⟨i, c⟩, units_trans ⟨b, by rw [← e i, add_comm _ (ν i), add_comm _ (μ i)]; exact units_shift _ a⟩⟩
  obtain ⟨m, ⟨u⟩⟩ := Finite.exists_equiv_fin (Σ i, Fin (n i))
  obtain ⟨c, z⟩ := p.net (μ := ample ι + ∑ j, μ j) (x := (fun c : Σ i, Fin (n i) => f c.1 * x c.1 c.2) ∘ u.symm)
    ⟨Line.wide_polar.add_right _, fun w => (k w).comp u.symm.surjective⟩
  exact ⟨(u.symm c).1, fun v => z (e _ ▸ v _ _ ((cox σ ι).net_mem (net _) _))⟩

theorem Cut.takes (c : Cut (admissible ι)) : Takes (σ := σ) c.low c.high 1 := fun _ => (IsPower.of_le c.like.1.factor c.le).1

variable (p) in
theorem exists_vanishes {c : κ → Cut (admissible ι)} (cover : ∀ y, ∃ j, y ∈ (c j).core) : ∃ j, Vanishes p (c j).low (c j).high 1 := by
  classical
  by_contra! h
  have k (s : Finset κ) : ∀ ξ, ∀ t ∈ (cox σ ι).sec (ξ + ∑ j ∈ s, (c j).low), t ∈ p.zero (ξ + ∑ j ∈ s, (c j).high) → t ∈ p.zero (ξ + ∑ j ∈ s, (c j).low) := by
    induction s using Finset.cons_induction with
    | empty => exact fun _ _ _ => id
    | cons j s _ ih =>
      intro ξ t m z
      rw [sum_cons, ← add_assoc] at m z ⊢; rw [add_right_comm] at m ⊢
      refine by_contra fun n => h j ((c j).takes.vanishes m n ?_)
      rw [add_right_comm]; exact ih _ _ (add_right_comm ξ .. ▸ (c j).takes.mem m) (by rwa [one_mul])
  obtain ⟨n, x, net⟩ := exists_net σ (∑ j, (c j).low)
  obtain ⟨i, z⟩ := p.net net
  have m := (cox σ ι).net_mem net i
  have inv : Takes (σ := σ) (∑ j, (c j).low) (∑ j, (c j).high) fun w i _ _ => (ℓ : Cl)⁻¹ ^ expo w i := fun w => by
    refine (IsPower.of_pow Bundles.IsUnitFn.ell.2 (by simp [(c _).like.1.factor]) fun g z => ?_).1
    obtain ⟨j, l⟩ := cover (g, z)
    simp only [AddSubmonoid.coe_finsetSum, Line.sum_ω, ← mul_prod_erase _ _ (mem_univ j), ← mul_assoc]
    exact mul_le_mul' (by simpa [Cut.core] using l) (prod_le_prod fun j _ => (c j).le g z)
  refine z (k _ _ _ m ?_)
  convert (p.mul (cox σ ι).ϖ_mem (inv.mem m)).2 (.inl p.ϖ_mem) using 1; · rw [zero_add]
  ext; simp [cox, NeZero.ne ℓ]

theorem ideal_le_relations (c : Cut (admissible ι)) {Z : Set (cox σ ι).Point} (v : ∀ p ∈ Z, Vanishes p c.low c.high 1) :
    ideal σ c.support ≤ (cox σ ι).relations Z := by
  have add (μ ν : Lines ι) : X (μ + ν) - X μ - X ν ∈ (cox σ ι).relations Z := Ideal.subset_span (.inl ⟨μ, ν, rfl⟩)
  refine Ideal.span_le.2 ?_
  rintro _ (⟨μ, ν⟩ | @⟨n, ν, μ, U, u, cover⟩); · exact add μ ν
  choose f power unit using fun i (w : Width) => u i w w.2
  choose m x net using fun i => exists_net σ (ν i)
  have : ∏ i, (X (ample ι + μ i) - X (ample ι + ν i)) ∈ (cox σ ι).relations Z := by
    have t (i) : Takes (ν i) (μ i) (f i) := fun w => (power i w).1
    refine Ideal.subset_span (.inr ⟨_, _, _, _, ⟨m, x, fun i c => f i * x i c, net, fun i c => (t i).mem ((cox σ ι).net_mem (net i) c), fun p z =>
      ⟨fun _ _ _ => by convert zero_mem (p.zero _) using 1; ring, ?_⟩⟩, rfl⟩)
    obtain ⟨_ | i, h⟩ := exists_not_vanishes p (κ := Option (Fin n)) (ν := (·.elim c.low ν)) (μ := (·.elim c.high μ)) (f := (·.elim 1 f))
      (Option.rec (fun _ => .of_le c.like.1.factor c.le) power) fun w y => (em (y ∈ c.support)).elim
        (fun s => let ⟨i, m⟩ := Set.mem_iUnion.1 (cover s); ⟨some i, unit i w m⟩) fun s => ⟨none, by simp [units, not_not.1 s]⟩
    · exact (h (v p z)).elim
    exact ⟨i, (p.net (net i)).imp fun c n z => h ((t i).vanishes ((cox σ ι).net_mem (net i) c) n z)⟩
  simp only [SetLike.mem_coe, ← Ideal.Quotient.eq_zero_iff_mem, map_prod, map_sub, sub_sub, sub_eq_zero, map_add] at add this ⊢
  simpa only [add, add_sub_add_left_eq_sub] using this

theorem bounded {χ : Minors.Poly ι →ₗ[ℝ] ℝ} (h : (cox σ ι).IsLocal χ) : Minors.Bounded χ := fun T => by
  classical
  refine (h T).imp fun K h r S covers k => h r fun p => ?_
  choose! a small mem using k
  obtain ⟨κ, _, c, cover, k⟩ := exists_cuts σ covers (x := fun p => r - ∑ t ∈ T, a p t • t) mem
  obtain ⟨j, v⟩ := exists_vanishes p cover
  obtain ⟨⟨q, s, m⟩, n, x, net⟩ := And.intro (k j) (exists_net σ (c j).low)
  refine ⟨univ.image fun i => (ample ι + (c j).high, x i), forall_mem_image.2 fun i _ => one_mul (x i) ▸ v _ _ ((cox σ ι).net_mem net i), a q, small q s,
    ideal_le_relations _ (fun p z => ?_) m⟩
  obtain ⟨i, n⟩ := p.net net
  exact (c j).takes.vanishes ((cox σ ι).net_mem net i) n ((one_mul (x i)).symm ▸ forall_mem_image.1 z (mem_univ i))

end SteinbergRankThree.Picard.Relations
