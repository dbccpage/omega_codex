import Gln.Results.AllFields.ProperCorrespondences.Steps
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Dual.Lemmas

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.ProperChow

namespace BlowUpFormula

open Module

variable {K : Type} [Field K] {V Z E : Type} [AddCommGroup V] [Module K V] [AddCommGroup Z] [Module K Z] [AddCommGroup E] [Module K E]

theorem mem_of_orth {B : V →ₗ[K] V →ₗ[K] K} (hB : IsPerfect B) (S : Submodule K V) (x : V) (h : ∀ w, (∀ s ∈ S, B s w = 0) → B x w = 0) : x ∈ S := by
  haveI := hB.1
  by_contra hx
  obtain ⟨f, hf, hS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  have hi : Function.Injective B.flip := (injective_iff_map_eq_zero _).2 fun w hw => hB.2.2 w fun y => LinearMap.congr_fun hw y
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := B.flip) (Subspace.dual_finrank_eq (K := K) (V := V)).symm).1 hi f
  subst hw
  refine hf (h w fun s hs => ?_)
  have : B.flip w s ∈ S.map (B.flip w) := Submodule.mem_map_of_mem hs
  rw [hS] at this
  exact this

theorem flip {B : V →ₗ[K] V →ₗ[K] K} (hB : IsPerfect B) : IsPerfect B.flip := ⟨hB.1, hB.2.2, hB.2.1⟩

theorem pow_comm {Θ T : End K V} (h : ∀ e, Θ (T e) = (4 : K) • T (Θ e)) (m : ℕ) (e : V) : Θ ((T ^ m) e) = (4 : K) ^ m • (T ^ m) (Θ e) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ' T, End.mul_apply, End.mul_apply, h, ih, map_smul, smul_smul, pow_succ']

theorem eq_zero_of_other (θ : End K V) {t : K} {x : V} (hx : θ x = t • x) (h : x ∈ ⨆ s, ⨆ _ : s ≠ t, θ.eigenspace s) : x = 0 :=
  Submodule.disjoint_def.1 (θ.eigenspaces_iSupIndep t) x (End.mem_eigenspace_iff.2 hx) h

variable [CharZero K]

theorem two_pow_inj {a b : ℕ} (h : (2 : K) ^ a = 2 ^ b) : a = b :=
  Nat.pow_right_injective le_rfl (show 2 ^ a = 2 ^ b by exact_mod_cast h)

theorem four_pow (m : ℕ) : (4 : K) ^ m = 2 ^ (2 * m) := by
  rw [pow_mul]
  norm_num

theorem nil [Module.Finite K V] {Θ T : End K V} (hΘ : (⨆ m : ℕ, Θ.eigenspace (2 ^ m)) = ⊤) (h : ∀ e, Θ (T e) = (4 : K) • T (Θ e)) : ∃ N, ∀ e, (T ^ N) e = 0 := by
  have hf : ((fun m : ℕ => (2 : K) ^ m) ⁻¹' {μ | Θ.HasEigenvalue μ}).Finite := (End.finite_hasEigenvalue Θ).preimage fun a _ b _ hab => two_pow_inj hab
  obtain ⟨M, hM⟩ := hf.bddAbove
  have : (⊤ : Submodule K V) ≤ LinearMap.ker (T ^ (M + 1)) := by
    rw [← hΘ]
    refine iSup_le fun k e he => ?_
    by_contra hne
    have h1 : (T ^ (M + 1)) e ∈ Θ.eigenspace (2 ^ (2 * (M + 1) + k)) := by
      rw [End.mem_eigenspace_iff] at he ⊢
      rw [pow_comm h, he, map_smul, smul_smul, four_pow, ← pow_add]
    have h2 : Θ.HasEigenvalue (2 ^ (2 * (M + 1) + k)) := End.hasEigenvalue_iff.2 fun hb => hne (by rw [hb] at h1; exact h1)
    have : 2 * (M + 1) + k ≤ M := hM h2
    omega
  exact ⟨M + 1, fun e => this Submodule.mem_top⟩

structure Loc (l : End K E) (ρ : Z →ₗ[K] E) (ρ' : E →ₗ[K] Z) (c : ℕ) (θ : End K Z) (Θ : End K E) (one : Z) : Prop where
  up (z) : Θ (ρ z) = ρ (θ z)
  down (e) : (4 : K) ^ c • θ (ρ' e) = ρ' (Θ e)
  raise (e) : Θ (l e) = (4 : K) • l (Θ e)
  unit : θ one = one
  gradeZ : (⨆ m : ℕ, θ.eigenspace (2 ^ m)) = ⊤
  gradeE : (⨆ m : ℕ, Θ.eigenspace (2 ^ m)) = ⊤
  span : Submodule.span K {u | ∃ (μ : End K Z) (ν : End K E), μ one = u ∧ ρ ∘ₗ μ = ν ∘ₗ ρ ∧ ρ' ∘ₗ ν = μ ∘ₗ ρ' ∧ Commute l ν} = ⊤

variable {l : End K E} {ρ : Z →ₗ[K] E} {ρ' : E →ₗ[K] Z} {c : ℕ} {θ : End K Z} {Θ : End K E} {one : Z}

omit [CharZero K] in
theorem linear {μ : End K Z} {ν : End K E} (h1 : ρ ∘ₗ μ = ν ∘ₗ ρ) (h2 : ρ' ∘ₗ ν = μ ∘ₗ ρ') (h3 : Commute l ν) (m : ℕ) (z : Z) :
    ρ' ((l ^ m) (ρ (μ z))) = μ (ρ' ((l ^ m) (ρ z))) := by
  have a1 : ρ (μ z) = ν (ρ z) := LinearMap.congr_fun h1 z
  have a2 : (l ^ m) (ν (ρ z)) = ν ((l ^ m) (ρ z)) := LinearMap.congr_fun (h3.pow_left m).eq _
  rw [a1, a2]
  exact LinearMap.congr_fun h2 _

theorem Loc.shift (L : Loc l ρ ρ' c θ Θ one) (m : ℕ) (e : E) : θ (ρ' ((l ^ m) e)) = ((4 : K) ^ m / 4 ^ c) • ρ' ((l ^ m) (Θ e)) := by
  have h4 : (4 : K) ^ c ≠ 0 := pow_ne_zero _ (by norm_num)
  have := L.down ((l ^ m) e)
  rw [pow_comm L.raise, map_smul] at this
  rw [div_eq_inv_mul, mul_smul, ← this, inv_smul_smul₀ h4]

theorem Loc.vanish (L : Loc l ρ ρ' c θ Θ one) {m : ℕ} (hm : m < c) (z : Z) : ρ' ((l ^ m) (ρ z)) = 0 := by
  have h4 : (4 : K) ^ c ≠ 0 := pow_ne_zero _ (by norm_num)
  have h0 : ρ' ((l ^ m) (ρ one)) = 0 := by
    have h1 := L.shift m (ρ one)
    rw [L.up, L.unit] at h1
    refine eq_zero_of_other θ h1 ?_
    have : (⊤ : Submodule K Z) ≤ ⨆ s, ⨆ _ : s ≠ (4 : K) ^ m / 4 ^ c, θ.eigenspace s := by
      rw [← L.gradeZ]
      refine iSup_le fun k => le_iSup₂_of_le (f := fun s (_ : s ≠ (4 : K) ^ m / 4 ^ c) => θ.eigenspace s) (2 ^ k) (fun h => ?_) le_rfl
      rw [eq_div_iff h4, four_pow, four_pow, ← pow_add] at h
      have := two_pow_inj h
      omega
    exact this Submodule.mem_top
  have : (⊤ : Submodule K Z) ≤ LinearMap.ker (ρ' ∘ₗ (l ^ m) ∘ₗ ρ) := by
    rw [← L.span, Submodule.span_le]
    rintro _ ⟨μ, ν, rfl, h1, h2, h3⟩
    exact (linear h1 h2 h3 m one).trans (by rw [h0, map_zero])
  exact this (Submodule.mem_top (x := z))

theorem Loc.onto [Module.Finite K E] (L : Loc l ρ ρ' c θ Θ one) (hρ : Function.Surjective ρ') (hE : ∀ e, ∃ z v, e = ρ z + l v) :
    Function.Surjective (ρ' ∘ₗ (l ^ c) ∘ₗ ρ) := by
  have h4 : (4 : K) ^ c ≠ 0 := pow_ne_zero _ (by norm_num)
  obtain ⟨R, hR⟩ : ∃ R, R = LinearMap.range (ρ' ∘ₗ (l ^ c) ∘ₗ ρ) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = ⨆ s, ⨆ _ : s ≠ (1 : K), θ.eigenspace s := ⟨_, rfl⟩
  have h1 (m : ℕ) : (⊤ : Submodule K Z) ≤ (R ⊓ θ.eigenspace 1 ⊔ P).comap (ρ' ∘ₗ (l ^ m) ∘ₗ ρ) := by
    rw [← L.gradeZ]
    refine iSup_le fun k z hz => ?_
    show ρ' ((l ^ m) (ρ z)) ∈ R ⊓ θ.eigenspace 1 ⊔ P
    rcases lt_or_ge m c with hm | hm
    · rw [L.vanish hm]
      exact zero_mem _
    have h2 := L.shift m (ρ z)
    rw [L.up, End.mem_eigenspace_iff.1 hz, map_smul, map_smul, map_smul, smul_smul, ← End.mem_eigenspace_iff] at h2
    by_cases h : (4 : K) ^ m / 4 ^ c * 2 ^ k = 1
    · rw [h] at h2
      rw [div_mul_eq_mul_div, div_eq_one_iff_eq h4, four_pow, four_pow, ← pow_add] at h
      have h3 := two_pow_inj h
      have h5 : m = c := by omega
      refine Submodule.mem_sup_left ⟨?_, h2⟩
      rw [hR, h5]
      exact ⟨z, rfl⟩
    · refine Submodule.mem_sup_right ?_
      rw [hP]
      exact le_iSup₂_of_le (f := fun s (_ : s ≠ (1 : K)) => θ.eigenspace s) _ h le_rfl h2
  obtain ⟨N, hN⟩ := nil L.gradeE L.raise
  have h2 (m : ℕ) : (∀ e, ρ' ((l ^ m) e) ∈ R ⊓ θ.eigenspace 1 ⊔ P) → ∀ e, ρ' e ∈ R ⊓ θ.eigenspace 1 ⊔ P := by
    induction m with
    | zero => exact fun h => h
    | succ m ih =>
      refine fun h => ih fun e => ?_
      obtain ⟨z, v, rfl⟩ := hE e
      rw [map_add, map_add]
      refine add_mem (h1 m (Submodule.mem_top (x := z))) ?_
      have := h v
      rwa [pow_succ, End.mul_apply] at this
  obtain ⟨e, he⟩ := hρ one
  have h3 := h2 N (fun e => by rw [hN, map_zero]; exact zero_mem _) e
  rw [he] at h3
  obtain ⟨r, hr, y, hy, hry⟩ := Submodule.mem_sup.1 h3
  have hy0 : y = 0 := by
    refine eq_zero_of_other θ (t := 1) ?_ (hP ▸ hy)
    rw [← sub_eq_iff_eq_add'.2 hry.symm, map_sub, L.unit, End.mem_eigenspace_iff.1 hr.2, one_smul, one_smul]
  rw [hy0, add_zero] at hry
  obtain ⟨z₀, hz₀⟩ : one ∈ LinearMap.range (ρ' ∘ₗ (l ^ c) ∘ₗ ρ) := by
    rw [← hR, ← hry]
    exact hr.1
  rw [← LinearMap.range_eq_top, eq_top_iff, ← L.span, Submodule.span_le]
  rintro _ ⟨μ, ν, rfl, a1, a2, a3⟩
  exact ⟨μ z₀, (linear a1 a2 a3 c z₀).trans (congrArg μ hz₀)⟩

theorem Loc.indep (L : Loc l ρ ρ' c θ Θ one) (hρ : Function.Injective ρ) (hl : ∀ v z, ρ' v = 0 → l v = ρ z → v = 0) (k : ℕ) :
    k ≤ c → ∀ z : ℕ → Z, ∑ m ∈ Finset.range k, (l ^ m) (ρ (z m)) = 0 → ∀ m < k, z m = 0 := by
  induction k with
  | zero => exact fun _ _ _ m hm => absurd hm (Nat.not_lt_zero m)
  | succ k ih =>
    intro hk z h m hm
    have h1 : l (∑ m ∈ Finset.range k, (l ^ m) (ρ (z (m + 1)))) = ρ (-z 0) := by
      rw [Finset.sum_range_succ', pow_zero, End.one_apply, add_eq_zero_iff_eq_neg] at h
      rw [map_neg, ← h, map_sum]
      exact Finset.sum_congr rfl fun m _ => by rw [pow_succ', End.mul_apply]
    have h2 := hl _ _ (by
      rw [map_sum]
      exact Finset.sum_eq_zero fun m hm => L.vanish (by have := Finset.mem_range.1 hm; omega) _) h1
    cases m with
    | zero =>
      rw [h2, map_zero] at h1
      exact neg_eq_zero.1 (hρ (h1.symm.trans (map_zero ρ).symm))
    | succ m => exact ih (by omega) (fun m => z (m + 1)) h2 m (by omega)

theorem Loc.inter [Module.Finite K Z] [Module.Finite K E] (L : Loc l ρ ρ' c θ Θ one) (hs : Function.Surjective (ρ' ∘ₗ (l ^ c) ∘ₗ ρ))
    (hl : ∀ v z, ρ' v = 0 → l v = ρ z → v = 0) (v : E) (hv : ∀ m ≤ c, ρ' ((l ^ m) v) = 0) : v = 0 := by
  have h4 : (4 : K) ^ c ≠ 0 := pow_ne_zero _ (by norm_num)
  have hi := LinearMap.injective_iff_surjective.2 hs
  obtain ⟨t, ht⟩ := (ρ' ∘ₗ (l ^ c) ∘ₗ ρ).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hs)
  have ht' (z : Z) : ρ' ((l ^ c) (ρ (t z))) = z := LinearMap.congr_fun ht z
  have hθ (z : Z) : θ (t z) = t (θ z) := by
    refine hi ?_
    show ρ' ((l ^ c) (ρ (θ (t z)))) = ρ' ((l ^ c) (ρ (t (θ z))))
    have := L.shift c (ρ (t z))
    rw [ht', div_self h4, one_smul, L.up] at this
    rw [ht', this]
  obtain ⟨T, hT⟩ : ∃ T : End K E, ∀ e, T e = l e - ρ (t (ρ' ((l ^ (c + 1)) e))) := ⟨l - ρ ∘ₗ t ∘ₗ ρ' ∘ₗ (l ^ (c + 1)), fun _ => rfl⟩
  obtain ⟨N, hN⟩ := nil (T := T) L.gradeE fun e => by
    rw [hT, hT, map_sub, L.raise, L.up, hθ, L.shift, pow_succ' (4 : K), mul_div_assoc, div_self h4, mul_one, map_smul, map_smul, smul_sub]
  have key (n : ℕ) : ∀ v : E, (∀ m ≤ c, ρ' ((l ^ m) v) = 0) → (T ^ n) v = 0 → v = 0 := by
    induction n with
    | zero => exact fun v _ h => h
    | succ n ih =>
      intro v hv h
      rw [pow_succ, End.mul_apply] at h
      have h1 : T v = 0 := by
        refine ih _ (fun m hm => ?_) h
        have e1 : (l ^ m) (l v) = (l ^ (m + 1)) v := by rw [pow_succ, End.mul_apply]
        rw [hT, map_sub, map_sub, e1]
        rcases hm.lt_or_eq with hm | hm
        · rw [L.vanish hm, hv _ hm, sub_zero]
        · rw [hm, ht', sub_self]
      rw [hT, sub_eq_zero] at h1
      exact hl v _ (hv 0 (Nat.zero_le c)) h1
  exact key N v hv (hN v)

end BlowUpFormula

open BlowUpFormula in
theorem blow : St_Blow := by
  intro K _ _ n A A' _ _ _ _ Z E _ _ _ _ B B' BZ BE β β' i j j' ρ ρ' c θ Θ one hB hB' hZE aβ aj aρ hββ hw hex hsu hx hg u hu
  have L (a) : Loc (j a ∘ₗ j' a : Module.End K _) (ρ a) (ρ' a) (c a) (θ a) (Θ a) (one a) := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hg a
    exact ⟨LinearMap.congr_fun h1, LinearMap.congr_fun h2, LinearMap.congr_fun h3, h4, h5, h6, h7⟩
  obtain ⟨l, hl⟩ : ∃ l : ∀ a, Module.End K (E a), ∀ a, j a ∘ₗ j' a = l a := ⟨_, fun _ => rfl⟩
  simp only [hl] at L hu
  have hl' (a v) : j a (j' a v) = l a v := LinearMap.congr_fun (hl a) v
  have hββ' (x) : β' (β x) = x := LinearMap.congr_fun hββ x
  have hw' (a x) : j a (β x) = ρ a (i a x) := LinearMap.congr_fun (hw a) x
  have hx' (a b) (h : a ≠ b) (v) : j a (j' b v) = 0 := LinearMap.congr_fun (hx a b h) v
  have hsum (a) (v : ∀ a, E a) : j a (∑ b, j' b (v b)) = l a (v a) := by
    rw [map_sum, Finset.sum_eq_single a (fun b _ h => hx' a b h.symm _) (fun h => absurd (Finset.mem_univ a) h), hl']
  have hu' (x) : u x = ∑ a, j' a (∑ m ∈ Finset.range (c a), (l a ^ m) (ρ a (ρ' a ((l a ^ (c a - 1 - m)) (j a x))))) := by
    simp only [hu, LinearMap.sum_apply, map_sum, LinearMap.comp_apply]
  have hk (a) (z : ℕ → Z a) : ρ' a (∑ m ∈ Finset.range (c a), (l a ^ m) (ρ a (z m))) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun m hm => (L a).vanish (Finset.mem_range.1 hm) _
  have hkill (a v) (h : ρ' a v = 0) : β' (j' a v) = 0 := hB.2.1 _ fun w => by rw [aβ, aj, hw', ← aρ, h, map_zero, LinearMap.zero_apply]
  have hone (a) (e : E a) : ∃ x z, e = j a x + ρ a z := by
    obtain ⟨x, z, h⟩ := hsu (Pi.single a e)
    exact ⟨x, z a, by rw [← h, Pi.single_eq_same]⟩
  have hex' (a x z) (h : j a x = ρ a z) (h' : ∀ b, b ≠ a → j b x = 0) : ∃ y, β y = x ∧ i a y = z := by
    obtain ⟨y, h1, h2⟩ := hex x (Pi.single a z) fun b => by
      by_cases hb : b = a
      · subst hb
        rw [Pi.single_eq_same, h]
      · rw [Pi.single_eq_of_ne hb, map_zero, h' b hb]
    exact ⟨y, h1, by rw [h2, Pi.single_eq_same]⟩
  have hρ (a) : Function.Injective (ρ a) := (injective_iff_map_eq_zero _).2 fun z hz => by
    obtain ⟨y, h1, h2⟩ := hex' a 0 z (by rw [hz, map_zero]) fun b _ => map_zero _
    rw [← h2, ← hββ' y, h1, map_zero, map_zero]
  have hinj (a v z) (h : ρ' a v = 0) (h' : l a v = ρ a z) : v = 0 := by
    obtain ⟨y, h1, -⟩ := hex' a (j' a v) z ((hl' a v).trans h') fun b hb => hx' b a hb v
    have h2 : j' a v = 0 := by rw [← h1, ← hββ' y, h1, hkill a v h, map_zero]
    refine (hZE a).2.2.1 v fun e => ?_
    obtain ⟨x, z, rfl⟩ := hone a e
    rw [map_add, ← aj, ← aρ, h, h2, map_zero, map_zero, LinearMap.zero_apply, LinearMap.zero_apply, add_zero]
  have hρ' (a) : Function.Surjective (ρ' a) := fun z => by
    refine mem_of_orth (hZE a).1 (LinearMap.range (ρ' a)) z fun w h => ?_
    have : w = 0 := hρ a (((hZE a).2.2.2 _ fun e => by rw [← aρ]; exact h _ ⟨e, rfl⟩).trans (map_zero _).symm)
    rw [this, map_zero]
  have hker (x) (h : β' x = 0) : ∃ v : ∀ a, E a, (∀ a, ρ' a (v a) = 0) ∧ x = ∑ a, j' a (v a) := by
    have := mem_of_orth hB' ((Submodule.pi Set.univ fun a => LinearMap.ker (ρ' a)).map (∑ a, j' a ∘ₗ LinearMap.proj (R := K) (φ := E) a)) x fun w hw => by
      have h1 (a) : j a w ∈ LinearMap.range (ρ a) := mem_of_orth (BlowUpFormula.flip (hZE a).2) _ _ fun v hv => by
        have h2 : ρ' a v = 0 := (hZE a).1.2.1 _ fun z => by rw [aρ]; exact hv _ ⟨z, rfl⟩
        show BE a v (j a w) = 0
        rw [← aj]
        refine hw _ ⟨Pi.single a v, fun b _ => ?_, ?_⟩
        · show ρ' b (Pi.single (M := E) a v b) = 0
          by_cases hb : b = a
          · subst hb
            rw [Pi.single_eq_same, h2]
          · rw [Pi.single_eq_of_ne hb, map_zero]
        · rw [LinearMap.sum_apply, Finset.sum_eq_single a (fun b _ hb => ?_) (fun h => absurd (Finset.mem_univ a) h)]
          · show j' a (Pi.single (M := E) a v a) = _
            rw [Pi.single_eq_same]
          · show j' b (Pi.single (M := E) a v b) = 0
            rw [Pi.single_eq_of_ne hb, map_zero]
      choose z hz using h1
      obtain ⟨y, rfl, -⟩ := hex w z fun a => (hz a).symm
      rw [← aβ, h, map_zero, LinearMap.zero_apply]
    obtain ⟨v, hv, rfl⟩ := this
    exact ⟨v, fun a => hv a trivial, by rw [LinearMap.sum_apply]; rfl⟩
  have hE (a) (e : E a) : ∃ z v, e = ρ a z + l a v := by
    obtain ⟨x, z, rfl⟩ := hone a e
    obtain ⟨v, -, hv⟩ := hker (x - β (β' x)) (by rw [map_sub, hββ', sub_self])
    refine ⟨z + i a (β' x), v a, ?_⟩
    rw [← hsum, ← hv, map_sub, map_add, hw']
    abel
  refine ⟨LinearMap.ext fun x => ?_, LinearMap.ext fun x => ?_, fun x h0 h => ?_⟩
  · show u (β x) = 0
    rw [hu']
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Finset.sum_eq_zero fun m hm => ?_, map_zero]
    rw [hw', (L a).vanish (by have := Finset.mem_range.1 hm; omega), map_zero, map_zero]
  · show β' (u x) = 0
    rw [hu', map_sum]
    exact Finset.sum_eq_zero fun a _ => hkill a _ (hk a _)
  · obtain ⟨v, hv, hxv⟩ := hker x h0
    rw [hxv]
    refine Finset.sum_eq_zero fun a _ => ?_
    haveI := (hZE a).1.1
    haveI := (hZE a).2.1
    have h1 := congrArg (j a) h
    rw [hu', hsum, map_zero, ← map_zero (ρ a)] at h1
    have h2 := (L a).indep (hρ a) (hinj a) _ le_rfl _ (hinj a _ _ (hk a _) h1)
    rw [(L a).inter ((L a).onto (hρ' a) (hE a)) (hinj a) (v a) fun m hm => ?_, map_zero]
    cases m with
    | zero => exact hv a
    | succ m =>
      have h3 := h2 (c a - 1 - m) (by omega)
      have h4 : c a - 1 - (c a - 1 - m) = m := by omega
      simp only [h4] at h3
      rwa [hxv, hsum, ← Module.End.mul_apply, ← pow_succ] at h3

end MainClauses.ArithmeticGeometry.ProperChow
