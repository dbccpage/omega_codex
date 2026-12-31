import Gln.Results.Clauses.Motives.Correspondences.AdicCoefficientSteps

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂)

namespace MainClauses.ArithmeticGeometry.Chow

namespace Degree

open Classical in
theorem polar (ι : Type) [Fintype ι] [DecidableEq ι] : ∃ (N : ℕ) (s : (ι → Bool) → ℤ), N ≠ 0 ∧ ∀ (K M M' : Type) [CommRing K] [AddCommGroup M] [AddCommGroup M'] [Module K M] [Module K M']
    (μ : MultilinearMap K (fun _ : ι => M) M'), (∀ z (σ : Equiv.Perm ι), μ (z ∘ σ) = μ z) → ∀ (a : M) (z : ι → M),
    (N : K) • μ z = ∑ ε : ι → Bool, (s ε : K) • μ fun _ => a + ∑ j, if ε j then z j else 0 := by
  refine ⟨(Finset.univ.filter fun r : ι → Option ι => ∀ j, ∃ i, r i = some j).card, fun ε => ∏ j, if ε j then 1 else -1,
    Finset.card_ne_zero.2 ⟨some, by simp⟩, fun K M M' _ _ _ _ _ μ hμ a z => ?_⟩
  let z' : Option ι → M := fun o => o.elim a z
  let c : (ι → Bool) → Option ι → K := fun ε o => if ∀ j, o = some j → ε j then 1 else 0
  have h1 : ∀ ε : ι → Bool, (a + ∑ j, if ε j then z j else 0) = ∑ o, c ε o • z' o := fun ε => by
    rw [Fintype.sum_option]
    simp [c, z']
  have h2 : ∀ ε : ι → Bool, (μ fun _ => a + ∑ j, if ε j then z j else 0) = ∑ r : ι → Option ι, (∏ i, c ε (r i)) • μ fun i => z' (r i) := fun ε => by
    rw [h1, μ.map_sum fun _ o => c ε o • z' o]
    exact Finset.sum_congr rfl fun r _ => μ.map_smul_univ _ _
  have h3 : ∀ (ε : ι → Bool) (r : ι → Option ι), ∏ i, c ε (r i) = ∏ j, if (∃ i, r i = some j) → ε j then (1 : K) else 0 := fun ε r => by
    simp only [c]
    rw [Fintype.prod_boole, Fintype.prod_boole]
    exact if_congr ⟨fun h j ⟨i, e⟩ => h i j e, fun h i j e => h j ⟨i, e⟩⟩ rfl rfl
  have h4 : ∀ r : ι → Option ι, (∑ ε : ι → Bool, ((∏ j, if ε j then 1 else -1 : ℤ) : K) * ∏ i, c ε (r i)) = if ∀ j, ∃ i, r i = some j then 1 else 0 := fun r => by
    have := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset Bool))
      fun j b => (((if b then 1 else -1 : ℤ)) : K) * if (∃ i, r i = some j) → b then (1 : K) else 0
    rw [Fintype.piFinset_univ] at this
    simp only [h3, Int.cast_prod, ← Finset.prod_mul_distrib]
    rw [← this, ← Fintype.prod_boole]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases h : ∃ i, r i = some j <;> simp [h]
  simp only [h2, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, h4]
  rw [Finset.card_filter, Nat.cast_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases h : ∀ j, ∃ i, r i = some j
  · rw [if_pos h, if_pos h, Nat.cast_one]
    choose g hg using h
    have hi : Function.Injective g := fun j j' e => Option.some.inj (by rw [← hg, ← hg, e])
    rw [← hμ (fun i => z' (r i)) (Equiv.ofBijective g hi.bijective_of_finite)]
    congr 2
    funext j
    simp [z', hg]
  · rw [if_neg h, if_neg h, Nat.cast_zero, zero_smul, zero_smul]

variable {κ : Type} [Field κ] {Z : Scheme.{0}} {z : Z ⟶ Sp κ}

def VeryAmple (A : Div z) : Prop := ∃ (n : ℕ) (e : Z ⟶ Space κ n), IsClosedImmersion e ∧ e ≫ Space.π κ n = z ∧
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (h : Hyper ℓ κ), h.cl A = pull e 2 (h.h n)

def Keeps (D : Div z) : Prop := ∀ A, VeryAmple A → VeryAmple (A + D)

theorem keeps_zero : Keeps (0 : Div z) := fun A h => by rwa [add_zero]

theorem Keeps.add {D E : Div z} (h : Keeps D) (h' : Keeps E) : Keeps (D + E) := fun A hA => by
  rw [← add_assoc]; exact h' _ (h _ hA)

theorem cl_of {ℓ : ℕ} [Fact ℓ.Prime] (h : Hyper ℓ κ) (f) : h.cl (t := z) (FreeAbelianGroup.of f) = pull f.2.1 2 (h.h f.1) :=
  FreeAbelianGroup.lift_apply_of _ _

theorem keeps_of (maps : St_maps) (f) : Keeps (z := z) (FreeAbelianGroup.of f) := by
  rintro A ⟨n, e, he, hz, hA⟩
  obtain ⟨k, hk, -, hc⟩ := (maps κ).2.1 Z n f.1 e f.2.1 (hz.trans f.2.2.symm) ((n + 1) * f.1 + n) (finProdFinEquiv (m := n + 1) (n := f.1 + 1)).symm
  exact ⟨_, k, hc he, hk.1.trans hz, fun ℓ _ h => by rw [map_add, hA, cl_of, h.segre hk]⟩

theorem exists_keeps (maps : St_maps) (D : Div z) : ∃ Q, Keeps Q ∧ Keeps (Q + D) := by
  induction D using FreeAbelianGroup.induction_on with
  | zero => exact ⟨0, keeps_zero, keeps_zero.add keeps_zero⟩
  | of f => exact ⟨0, keeps_zero, keeps_zero.add (keeps_of maps f)⟩
  | neg f _ => exact ⟨_, keeps_of maps f, by rw [add_neg_cancel]; exact keeps_zero⟩
  | add x y hx hy =>
    obtain ⟨P, hP, hP'⟩ := hx
    obtain ⟨Q, hQ, hQ'⟩ := hy
    exact ⟨P + Q, hP.add hQ, by rw [add_add_add_comm]; exact hP'.add hQ'⟩

theorem trace_power (cup : Cup) {ℓ : ℕ} [Fact ℓ.Prime] (h : Hyper ℓ κ) {d n m : ℕ} {t} (ht : IsTrace (ℓ := ℓ) (d := d) z t) {e : Z ⟶ Space κ n} {φ : Z ⟶ Space κ d}
    (hz : e ≫ Space.π κ n = z) (hl : IsLinear e φ) (hm : HasDegree φ m) : t (prod d fun _ => pull e 2 (h.h n)) = (m : ℚ_[ℓ]) • prod d fun _ => h.h d := by
  rw [← h.linear hl, ← (cup ℓ).pull_prod φ d fun _ => h.h d]
  exact ht φ (hl.1.trans hz) m hm _

theorem split {ℓ : ℕ} [Fact ℓ.Prime] (c : St_cup ℓ) {d : ℕ} (hd : 0 < d) (x y : H ℓ Z 2) (hxy : adicCupProduct 4 rfl x y = 0) :
    (prod d fun _ => x + y) = (prod d fun _ => x) + prod d fun _ => y := by
  obtain ⟨μ, hμ⟩ := c.multilinear Z d
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [← hμ, ← hμ, ← hμ]
  refine (μ.map_add_univ (fun _ => x) fun _ => y).trans ?_
  rw [Finset.sum_eq_add_of_mem Finset.univ ∅ (Finset.mem_univ _) (Finset.mem_univ _) Finset.univ_nonempty.ne_empty, Finset.piecewise_univ, Finset.piecewise_empty]
  rintro s - ⟨h1, h2⟩
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 h2
  obtain ⟨j, hj⟩ : ∃ j, j ∉ s := by
    by_contra hh
    exact h1 (Finset.eq_univ_iff_forall.2 fun j => not_not.1 fun hj => hh ⟨j, hj⟩)
  rw [hμ]
  refine c.prod_zero _ i j (fun e => hj (e ▸ hi)) ?_
  rwa [Finset.piecewise_eq_of_mem _ _ _ hi, Finset.piecewise_eq_of_notMem _ _ _ hj]

theorem pull_pull {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℕ) (x : H ℓ Z i) : pull (f ≫ g) i x = pull f i (pull g i x) :=
  LinearMap.congr_fun (EtaleCohomologyTheory.W_pull_comp f g i) x

end Degree

open Degree

theorem st_degree (cup : Cup) (maps : St_maps) (proj : St_projection) (degreeAt : St_degreeAt) (prime : St_prime) : St_degree := by
  intro κ _ _ d Z z hz D
  have key : ∀ A : Div z, VeryAmple A → ∃ m : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : κ) ≠ 0 → ∀ h : Hyper ℓ κ,
      primeTrace ℓ d z (prod d fun _ => h.cl A) = (m : ℚ_[ℓ]) • prod d fun _ => h.h d := by
    rintro A ⟨n, e, he, hez, hA⟩
    obtain ⟨M, φ, V, hl, hf, hV, hE, -⟩ := proj κ d n Z e (hez ▸ hz.2) ⊥ (by simp)
    obtain ⟨m, hm, -⟩ := (degreeAt κ d Z φ).2.2 V hV hE
    refine ⟨m, fun ℓ _ hℓ h => ?_⟩
    rw [hA]
    exact trace_power cup h ((prime κ ℓ hℓ d Z).1 z hz).1 hez ⟨hl.1, M, fun L _ => hl.2 L⟩ hm
  obtain ⟨n, e, he, hez⟩ := hz.2.1
  choose Q hQ hQ' using fun i => exists_keeps maps (D i)
  let a : Div z := FreeAbelianGroup.of ⟨n, e, hez⟩ + ∑ j, Q j
  have ha : ∀ ε : Fin d → Bool, VeryAmple (a + ∑ j, if ε j then D j else 0) := fun ε => by
    rw [add_assoc, ← Finset.sum_add_distrib]
    refine Finset.sum_induction _ Keeps (fun _ _ => Keeps.add) keeps_zero (fun j _ => ?_) _ ⟨n, e, he, hez, fun ℓ _ h => cl_of h _⟩
    split_ifs
    exacts [hQ' j, (hQ j).add keeps_zero]
  choose m hm using fun ε => key _ (ha ε)
  obtain ⟨N, s, hN, hs⟩ := polar (Fin d)
  refine ⟨(N : ℚ)⁻¹ * ∑ ε, (s ε : ℚ) * m ε, fun ℓ _ hℓ h => ?_⟩
  obtain ⟨μ, hμ⟩ := (cup ℓ).multilinear Z d
  have h1 := congrArg (primeTrace ℓ d z) (hs _ _ _ μ (fun z σ => by rw [hμ, hμ, (cup ℓ).symm]) (h.cl a) fun i => h.cl (D i))
  have h2 : ∀ ε : Fin d → Bool, (h.cl a + ∑ j, if ε j then h.cl (D j) else 0) = h.cl (a + ∑ j, if ε j then D j else 0) := fun ε => by
    rw [map_add h.cl a, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    exacts [rfl, (map_zero _).symm]
  simp only [h2, hμ, map_smul, map_sum (primeTrace ℓ d z), hm _ ℓ hℓ h, smul_smul, ← Finset.sum_smul] at h1
  push_cast
  rw [mul_smul, ← h1, inv_smul_smul₀ (Nat.cast_ne_zero.2 hN)]

theorem st_nonzero (cup : Cup) (vanish : St_vanish) (drop : St_drop) (maps : St_maps) (prime : St_prime) : St_nonzero := by
  intro κ _ _ d n X e _ hd hs x hx
  obtain ⟨T, a, k, O, hT, hO, hc, hk, N, σ, u, u', ψ, ψ', m, hu, hu', hψ, hψ', hm, hm'⟩ := drop κ d n X e hd hs x hx
  refine ⟨T, a, k, O, hT.1, hO, hu'.2.1.trans (Category.assoc _ _ _), hk, fun ℓ _ hℓ h he => ?_⟩
  haveI := ((cup ℓ).point κ).2.2 2 two_pos
  have h0 : pull (x ≫ e) 2 (h.h n) = 0 := Subsingleton.elim _ _
  obtain ⟨k', hk', hl⟩ := ((maps κ).2.2.1 _ n _ _ hk.2.1).2 _ hk
  haveI : IsClosedImmersion (x ≫ e ≫ Space.π κ n) := hx ▸ inferInstance
  haveI : IsClosedImmersion x := IsClosedImmersion.of_comp x (e ≫ Space.π κ n)
  have h1 : pull O.ι 2 (pull k 2 (h.h _) - pull (a ≫ e) 2 (h.h n)) = 0 := by
    rw [map_sub, ← pull_pull, h.linear hl, h.segre hk', pull_pull, pull_pull, h0, map_zero, map_zero, zero_add, pull_pull O.ι, sub_self]
  have h2 : pull (pullback.fst a x) 2 (pull (a ≫ e) 2 (h.h n)) = 0 := by
    rw [← pull_pull, pullback.condition_assoc, pull_pull, h0, map_zero]
  have h3 := (vanish.1 T _ _ O.ι (pullback.fst a x) fun y => by
    rw [Scheme.Opens.range_ι, Scheme.Pullback.range_fst]; exact hc y).2 ℓ 2 2 4 rfl _ _ h1 h2
  have h4 := split (cup ℓ) hd _ _ h3
  have h5 := split (cup ℓ) hd _ (pull (a ≫ e) 2 (h.h n) + pull (a ≫ e) 2 (h.h n)) (by rw [map_add, h3, add_zero])
  rw [sub_add_cancel, ← he, right_eq_add] at h4
  rw [h4, zero_add, ← add_assoc, sub_add_cancel, add_comm, ← h.segre hu', ← h.segre hu] at h5
  have ht := ((prime κ ℓ hℓ d T).1 _ hT).1
  have h6 := trace_power cup h ht (hu.1.trans (Category.assoc _ _ _)) hψ hm
  rw [← h5, trace_power cup h ht (hu'.1.trans (Category.assoc _ _ _)) hψ' hm', Nat.cast_succ, add_smul, one_smul, left_eq_add] at h6
  exact (h.top d).1 h6

end MainClauses.ArithmeticGeometry.Chow
