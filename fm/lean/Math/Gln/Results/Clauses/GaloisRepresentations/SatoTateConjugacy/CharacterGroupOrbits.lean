import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.Main

set_option autoImplicit false

noncomputable section

open Function Subgroup GeneralLinearForms.Unique GeneralLinearForms.Unique.FlatP GeneralLinearForms.Unique.AbelP
open scoped Classical

namespace MainClauses.ArithmeticGeometry.Name
namespace CharacterGroupOrbits

theorem orbits {G M : Type} [Group G] [CommGroup M] {s : ℕ} (W : Subgroup G) [Fintype (G ⧸ W)] (a : G →* Equiv.Perm (Fin s)) (ha : ∀ g i, a g i = i ↔ g ∈ W) (f : Fin s → M) :
    ∏ k, ∏ x : G ⧸ W, (if ∀ g, k ≤ a g k then f (a x.out k) else 1) = ∏ i, f i := by
  rw [← Fintype.prod_prod_type' (fun k (x : G ⧸ W) => if ∀ g, k ≤ a g k then f (a x.out k) else 1), ← Finset.prod_filter]
  have mv : ∀ g h k j, a g k = a h j → a (h⁻¹ * g) k = j := fun g h k j e => by
    rw [map_mul, Equiv.Perm.mul_apply, e, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
  refine Finset.prod_bij (fun p _ => a p.2.out p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ fun _ _ => rfl
  · rintro ⟨k, x⟩ hk ⟨j, y⟩ hj e
    have h1 := mv _ _ _ _ e
    have h2 := mv _ _ _ _ e.symm
    obtain rfl : k = j := le_antisymm (((Finset.mem_filter.1 hk).2 _).trans h1.le) (((Finset.mem_filter.1 hj).2 _).trans h2.le)
    have h3 := QuotientGroup.eq.2 ((ha _ _).1 h2)
    rw [QuotientGroup.out_eq', QuotientGroup.out_eq'] at h3
    exact Prod.ext rfl h3
  · intro i _
    obtain ⟨_, ⟨g, rfl⟩, hg⟩ := Set.exists_min_image (Set.range fun g => a g i) id (Set.toFinite _) (Set.range_nonempty _)
    refine ⟨(a g i, QuotientGroup.mk g⁻¹), Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => hg _ ⟨h * g, by simp⟩⟩, ?_⟩
    obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul W g⁻¹
    show a (QuotientGroup.mk g⁻¹ : G ⧸ W).out (a g i) = i
    rw [hw]
    exact mv _ _ _ _ ((ha _ _).2 w.2)

variable {G : Cpt} {A W : Subgroup G} {s : ℕ}

theorem mem_ann {X : Subgroup (CircleCharacters A)} {x : G} : x ∈ ann X ↔ ∃ h : x ∈ A, ∀ χ ∈ X, χ ⟨x, h⟩ = 1 := by
  constructor
  · rintro ⟨y, h, rfl⟩
    exact ⟨y.2, fun χ k => mem_iInf.1 (mem_iInf.1 h χ) k⟩
  · rintro ⟨h, k⟩
    exact ⟨⟨x, h⟩, mem_iInf.2 fun χ => mem_iInf.2 (k χ), rfl⟩

def mon (l : A ≤ W) (θ : Fin s → CircleCharacters W) (m : Fin s → ℤ) : CircleCharacters A := ∏ i, res l (θ i) ^ m i

theorem mon_apply (l : A ≤ W) (θ : Fin s → CircleCharacters W) (m : Fin s → ℤ) (x : A) : mon l θ m x = ∏ i, θ i ⟨x, l x.2⟩ ^ m i :=
  (map_prod (MonoidHom.eval x) _ _).trans (Finset.prod_congr rfl fun _ _ => map_zpow (MonoidHom.eval x) _ _)

theorem mon_mem_cts (l : A ≤ W) {θ : Fin s → CircleCharacters W} (ct : ∀ i, θ i ∈ cts W) (m : Fin s → ℤ) : mon l θ m ∈ cts A :=
  prod_mem fun i _ => zpow_mem (res_mem l (ct i)) _

theorem free [A.Normal] [W.Normal] (c : IsClosed (A : Set G)) (z : A ≤ IdentityComponentCentre₂ G) (l : A ≤ W) (o : IsOpen (W : Set G)) (a : G →* Equiv.Perm (Fin s)) (ha : ∀ g i, a g i = i ↔ g ∈ W)
    (θ : Fin s → CircleCharacters W) (ct : ∀ i, θ i ∈ cts W) (e : ∀ g i, act g (θ i) = θ (a g i)) (inj : Injective (mon l θ)) :
    ∃ X : Subgroup (CircleCharacters A), Good X ∧ ∀ y, y ∈ X ↔ ∃ m, mon l θ m = y := by
  have mul : ∀ m m', mon l θ (m + m') = mon l θ m * mon l θ m' := fun m m' => by
    simp only [mon, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]
  have one : ∀ g k (n : ℤ), act g (res l (θ k) ^ n) = res l (θ (a g k)) ^ n := fun g k n => by rw [act_zpow, ← res_act, e]
  have ac : ∀ g m, act g (mon l θ m) = mon l θ fun i => m (a g⁻¹ i) := fun g m => by
    rw [mon, mon, act_prod]
    exact Fintype.prod_equiv (a g) _ _ fun i => by rw [one]; simp
  obtain ⟨X, hX⟩ : ∃ X : Subgroup (CircleCharacters A), ∀ y, y ∈ X ↔ ∃ m, mon l θ m = y :=
    ⟨(MonoidHom.mk' (fun m : Multiplicative (Fin s → ℤ) => mon l θ m.toAdd) fun m m' => mul _ _).range, fun _ => Iff.rfl⟩
  obtain ⟨cf, hc⟩ := inj.hasLeftInverse
  have mem : ∀ k, res l (θ k) ∈ X := fun k => (hX _).2 ⟨Pi.single k 1, by
    rw [mon, Finset.prod_eq_single k (fun j _ h => by rw [Pi.single_eq_of_ne h, zpow_zero]) (fun h => (h (Finset.mem_univ _)).elim), Pi.single_eq_same, zpow_one]⟩
  refine ⟨X, ⟨c, z, fun χ k => ?_, fun t ht => ⟨X, le_rfl, ht, fun g y k => ?_, s, fun _ => W,
    fun k y => res l (θ k) ^ ((if ∀ g, k ≤ a g k then 1 else 0) * cf y k), fun k => ⟨W, 1, o, fun p => by simp, by simp, fun y hy => ?_⟩, fun y hy => ?_⟩⟩, hX⟩
  · obtain ⟨m, rfl⟩ := (hX _).1 k
    exact mon_mem_cts l ct m
  · obtain ⟨m, rfl⟩ := (hX _).1 k
    exact (hX _).2 ⟨_, (ac g m).symm⟩
  · obtain ⟨m, rfl⟩ := (hX _).1 hy
    refine ⟨zpow_mem (mem k) _, fun y' hy' => ?_, fun g hg => ?_, fun g hg => ?_, fun H h1 h2 _ => ?_⟩
    · obtain ⟨m', rfl⟩ := (hX _).1 hy'
      simp only [← mul, hc _, Pi.add_apply, mul_add, zpow_add]
    · simp only [ac, hc _, one, (ha g k).2 hg, (ha g⁻¹ k).2 (inv_mem hg)]
    · simp only [one, (ha g k).2 hg]
    · obtain rfl : W = H := le_antisymm h1 h2
      refine realised _ (zpow_mem (ct k) ((if ∀ g, k ≤ a g k then 1 else 0) * cf (mon l θ m) k)) fun x h e => ?_
      obtain rfl : h = inclusion l x := Subtype.ext e
      exact DFunLike.congr_fun (map_zpow (res l) _ _) x
  · obtain ⟨m, rfl⟩ := (hX _).1 hy
    have := W.quotient_finite_of_isOpen o
    have := Fintype.ofFinite (G ⧸ W)
    refine (Finset.prod_congr rfl fun k _ => ?_).trans (orbits W a ha fun i => res l (θ i) ^ m i)
    rw [trc, finprod_eq_prod_of_fintype]
    refine Finset.prod_congr rfl fun x _ => ?_
    simp only [ac, hc _, one, inv_inv]
    split_ifs <;> simp

theorem single [A.Normal] (c : IsClosed (A : Set G)) (z : A ≤ IdentityComponentCentre₂ G) (η : G →ₜ* Circle) : ∃ X : Subgroup (CircleCharacters A), Good X ∧ ∀ x, x ∈ ann X ↔ x ∈ A ∧ η x = 1 := by
  let ξ : CircleCharacters (⊤ : Subgroup G) := η.toMonoidHom.comp (Subgroup.subtype _)
  have ct : ξ ∈ cts ⊤ := η.continuous.comp continuous_subtype_val
  have l : A ≤ ⊤ := le_top
  have fx : ∀ g, ∀ y ∈ zpowers (res l ξ), act g y = y := by
    rintro g _ ⟨n, rfl⟩
    simp only [act_zpow, ← res_act, act_self (mem_top g)]
  refine ⟨zpowers (res l ξ), ⟨c, z, ?_, fun t ht => ⟨_, le_rfl, ht, fun g y k => (fx g y k).symm ▸ k, 1, fun _ => ⊤, fun _ => id,
    fun _ => ⟨⊤, 1, isOpen_univ, fun p => by simp, by simp, fun y hy => ⟨hy, fun _ _ => rfl, fun _ _ => rfl, fun g _ => fx g y hy, fun H h1 h2 _ => ?_⟩⟩, fun y hy => ?_⟩⟩, fun x => ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact zpow_mem (res_mem l ct) n
  · obtain rfl : ⊤ = H := le_antisymm h1 h2
    obtain ⟨n, rfl⟩ := hy
    refine realised _ (zpow_mem ct n) fun x h e => ?_
    obtain rfl : h = inclusion l x := Subtype.ext e
    exact DFunLike.congr_fun (map_zpow (res l) _ _) x
  · have := QuotientGroup.subsingleton_quotient_top (G := G)
    rw [Fin.prod_univ_one, trc, finprod_eq_single _ (1 : G ⧸ (⊤ : Subgroup G)) fun x h => (h (Subsingleton.elim _ _)).elim]
    exact (congrArg (act _) (fx _ _ hy)).trans (fx _ _ hy)
  · rw [mem_ann]
    refine ⟨fun ⟨h, k⟩ => ⟨h, k _ (mem_zpowers _)⟩, fun ⟨h, k⟩ => ⟨h, ?_⟩⟩
    rintro _ ⟨n, rfl⟩
    refine (map_zpow (MonoidHom.eval (⟨x, h⟩ : A)) (res l ξ) n).trans ?_
    show η x ^ n = 1
    rw [k, one_zpow]

theorem of_ker {χ : CircleCharacters (G0 G)} {x : G0 G} (h : x.1 ∈ χ.ker.map (G0 G).subtype) : χ x = 1 := by
  obtain ⟨y, k, e⟩ := h
  obtain rfl : y = x := Subtype.ext e
  exact k

theorem first [(IdentityComponentCentre₂ G).Normal] [W.Normal] (o : IsOpen (W : Set G)) (a : G →* Equiv.Perm (Fin s)) (ha : ∀ g i, a g i = i ↔ g ∈ W)
    (θ : Fin s → CircleCharacters W) (ct : ∀ i, θ i ∈ cts W) (e : ∀ g i, act g (θ i) = θ (a g i)) (c : IsClosed (IdentityComponentCentre₂ G : Set G)) (ε : G0 G) (e2 : ε * ε = 1) (l : G0 G ≤ W) (θε : ∀ i, θ i ⟨ε, l ε.2⟩ = 1)
    (u : ∀ χ ∈ cts (G0 G), χ ε = 1 → ∃! m, ∀ x, χ x = mon l θ m x) (η : G →ₜ* Circle) (hη : (η ε : ℂ) = -1) :
    ∃ X : Subgroup (CircleCharacters (IdentityComponentCentre₂ G)), Good X ∧ ∀ x, x ∈ ann X ∧ η x = 1 ↔ x ∈ IdentityComponentCentre₂ G ⊓ Der G := by
  have l' : IdentityComponentCentre₂ G ≤ W := inf_le_left.trans l
  have ev : ∀ m x (h : x ∈ IdentityComponentCentre₂ G), mon l' θ m ⟨x, h⟩ = mon l θ m ⟨x, h.1⟩ := fun m x h => by rw [mon_apply, mon_apply]
  let ξ : CircleCharacters (G0 G) := η.toMonoidHom.comp (Subgroup.subtype _)
  have cξ : ξ ∈ cts _ := η.continuous.comp continuous_subtype_val
  obtain ⟨X, g, hX⟩ := free c le_rfl l' o a ha θ ct e fun m m' h => by
    refine (u _ (mon_mem_cts l ct m) (by simp only [mon_apply, θε, one_zpow, Finset.prod_const_one])).unique (fun _ => rfl) fun x => div_eq_one.1 ?_
    have k : IdentityComponentCentre₂ G ⊔ Der G ≤ (mon l θ m / mon l θ m').ker.map (G0 G).subtype :=
      sup_le (fun y k => ⟨⟨y, k.1⟩, (div_eq_one.2 (by rw [← ev m y k, ← ev m' y k, h]) : mon l θ m ⟨y, k.1⟩ / mon l θ m' ⟨y, k.1⟩ = 1), rfl⟩) (der_le (div_mem (mon_mem_cts l ct m) (mon_mem_cts l ct m')))
    rw [(t_centre.2 G).2.2.2.1] at k
    exact of_ker (k x.2)
  refine ⟨X, g, fun x => ⟨fun ⟨h, k⟩ => ?_, fun h => ⟨mem_ann.2 ⟨h.1, fun χ k => ?_⟩, of_ker (χ := ξ) (x := ⟨x, h.1.1⟩) (der_le cξ h.2)⟩⟩⟩
  · obtain ⟨h, j⟩ := mem_ann.1 h
    have kill : ∀ χ ∈ cts (G0 G), χ ε = 1 → χ ⟨x, h.1⟩ = 1 := fun χ p q => by
      obtain ⟨m, hm, -⟩ := u χ p q
      rw [hm, ← ev m x h]
      exact j _ ((hX _).2 ⟨m, rfl⟩)
    refine ⟨h, mem_derived_of_forall_character_eq_one ⟨x, h.1⟩ fun χ p => ?_⟩
    have sq : (χ ε : ℂ) * χ ε = 1 := by rw [← Circle.coe_mul, ← map_mul, e2, map_one, Circle.coe_one]
    rcases mul_self_eq_one_iff.1 sq with q | q
    · exact kill χ p (Circle.ext q)
    · have r : χ ⟨x, h.1⟩ * η x = 1 := kill (χ * ξ) (mul_mem p cξ) (Circle.ext (by
        show ((χ ε * η ε : Circle) : ℂ) = ((1 : Circle) : ℂ)
        rw [Circle.coe_mul, q, hη, Circle.coe_one]; norm_num))
      rwa [k, mul_one] at r
  · obtain ⟨m, rfl⟩ := (hX _).1 k
    rw [ev]
    exact of_ker (der_le (mon_mem_cts l ct m) h.2)

end CharacterGroupOrbits
end MainClauses.ArithmeticGeometry.Name
