import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.SteinbergForms
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.TransportAtP
import Gln.Functoriality.SmallRank.PadicHodgeTheory.HodgeTate.Subcharacters
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.HodgeTateWeights
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.BrauerDataLemmas
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace SemistableCompatibility
namespace MultisetWeightProduct
open PolarisedDeformation

theorem exists_enum {Y : Type} [Fintype Y] (X : Multiset ℤ) (h : Multiset.card X = Fintype.card Y) :
    ∃ f : Y → ℤ, Finset.univ.val.map f = X := by
  classical
  obtain ⟨l, rfl⟩ := Quot.exists_rep X
  have hl : l.length = Fintype.card Y := h
  let e := (Fintype.equivFin Y).trans (finCongr hl.symm)
  refine ⟨fun y => l.get (e y), ?_⟩
  have h1 : Finset.univ.val.map (fun y => l.get (e y)) = Finset.univ.val.map l.get := by
    change Multiset.map (l.get ∘ e) _ = _
    rw [← Multiset.map_map]
    congr 1
    have := congrArg Finset.val (Finset.map_univ_equiv e)
    rw [Finset.map_val] at this
    exact this
  rw [h1, Fin.univ_val_map, List.ofFn_get]
  rfl


theorem map_equiv {Y Y' : Type} [Fintype Y] [Fintype Y'] (e : Y ≃ Y') (g : Y' → ℤ) :
    Finset.univ.val.map (fun y => g (e y)) = Finset.univ.val.map g := by
  change Multiset.map (g ∘ e) _ = _
  rw [← Multiset.map_map]
  congr 1
  have := congrArg Finset.val (Finset.map_univ_equiv e)
  rw [Finset.map_val] at this
  exact this

theorem map_fin2 {Y : Type} [Fintype Y] (f : Fin 2 × Y → ℤ) :
    Finset.univ.val.map f = Finset.univ.val.map (fun q => f (0, q)) + Finset.univ.val.map (fun q => f (1, q)) := by
  have : (Finset.univ : Finset (Fin 2 × Y)).val =
      ((Finset.univ : Finset (Fin 2)).val.bind fun h => Finset.univ.val.map fun q => (h, q)) := by
    rw [← Finset.univ_product_univ, Finset.product_val]; rfl
  rw [this, Multiset.map_bind]
  have h2 : (Finset.univ : Finset (Fin 2)).val = {0, 1} := rfl
  rw [h2]
  simp [Multiset.insert_eq_cons, Multiset.map_map]

theorem sumset_card₂ (s t : Multiset ℤ) : Multiset.card (multisetSumset s t) = Multiset.card s * Multiset.card t := by
  simp [multisetSumset, Multiset.card_bind]

theorem sumset_add_left (s₁ s₂ t : Multiset ℤ) : multisetSumset (s₁ + s₂) t = multisetSumset s₁ t + multisetSumset s₂ t := by
  simp [multisetSumset, Multiset.add_bind]

theorem sumset_add_right (s t₁ t₂ : Multiset ℤ) : multisetSumset s (t₁ + t₂) = multisetSumset s t₁ + multisetSumset s t₂ := by
  simp [multisetSumset, Multiset.map_add, Multiset.bind_add]

theorem sumset_zero_left (t : Multiset ℤ) : multisetSumset 0 t = 0 := by simp [multisetSumset]

theorem sumset_map_add_right (s t : Multiset ℤ) (c : ℤ) : multisetSumset s (t.map (· + c)) = (multisetSumset s t).map (· + c) := by
  simp only [multisetSumset, Multiset.map_bind, Multiset.map_map]
  congr 1; funext a; congr 1; funext x; simp [add_assoc]

theorem sumset_map_add_left₂ (s t : Multiset ℤ) (c : ℤ) : multisetSumset (s.map (· + c)) t = (multisetSumset s t).map (· + c) := by
  simp only [multisetSumset, Multiset.map_bind, Multiset.bind_map, Multiset.map_map]
  congr 1; funext a; congr 1; funext x; simp; ring

theorem sumset_sum_left {ι : Type} (S : Finset ι) (X : ι → Multiset ℤ) (t : Multiset ℤ) :
    multisetSumset (∑ i ∈ S, X i) t = ∑ i ∈ S, multisetSumset (X i) t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [sumset_zero_left]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, sumset_add_left, ih]

theorem map_sub_sumset (s t : Multiset ℤ) (c₁ c₂ : ℤ) :
    (multisetSumset s t).map (fun v => c₁ + c₂ - v) = multisetSumset (s.map (c₁ - ·)) (t.map (c₂ - ·)) := by
  simp only [multisetSumset, Multiset.map_bind, Multiset.bind_map, Multiset.map_map]
  congr 1; funext a; congr 1; funext x; simp; ring

def arithmeticGrid (m G : ℕ) : Multiset ℤ := (Multiset.range m).map fun i => ((i * G : ℕ) : ℤ)

theorem grid_eq (m G : ℕ) (d₁ d₂ : ℤ) : grid m G d₁ d₂ = (arithmeticGrid m G).map (· + d₁) + (arithmeticGrid m G).map (· + d₂) := by
  simp only [grid, multisetSumset, arithmeticGrid]
  have h : ∀ a : ℤ, Multiset.map (fun x => a + x) {d₁, d₂} = {a + d₁} + {a + d₂} := by
    intro a; simp [Multiset.insert_eq_cons, Multiset.singleton_add]
  simp_rw [h, Multiset.bind_add, Multiset.bind_singleton]

theorem sumset_grid (X : Multiset ℤ) (m G : ℕ) (d₁ d₂ : ℤ) :
    multisetSumset X (grid m G d₁ d₂) = (multisetSumset X (arithmeticGrid m G)).map (· + d₁) + (multisetSumset X (arithmeticGrid m G)).map (· + d₂) := by
  rw [grid_eq, sumset_add_right, sumset_map_add_right, sumset_map_add_right]

theorem card_arithmeticGrid (m G : ℕ) : Multiset.card (arithmeticGrid m G) = m := by simp [arithmeticGrid]

theorem arithmeticGrid_neg (m G : ℕ) : (arithmeticGrid m G).map (fun v => -v) = (arithmeticGrid m G).map (· + (-(((m - 1) * G : ℕ) : ℤ))) := by
  have h : (Multiset.range m).map (fun i => m - 1 - i) = Multiset.range m := by
    rw [Multiset.Nodup.ext ((Multiset.nodup_range m).map_on ?_) (Multiset.nodup_range m)]
    · intro a; simp only [Multiset.mem_map, Multiset.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩; omega
      · intro ha; exact ⟨m - 1 - a, by omega, by omega⟩
    · intro x hx y hy hxy; simp only [Multiset.mem_range] at hx hy; omega
  conv_lhs => rw [arithmeticGrid, ← h]
  simp only [arithmeticGrid, Multiset.map_map, Function.comp_def]
  apply Multiset.map_congr rfl
  intro i hi
  simp only [Multiset.mem_range] at hi
  have : m - 1 - i + i = m - 1 := by omega
  have h2 : (((m - 1) * G : ℕ) : ℤ) = ((m - 1 - i) * G : ℕ) + ((i * G : ℕ) : ℤ) := by
    rw [← Nat.cast_add, ← Nat.add_mul, this]
  rw [h2]; ring

theorem grid_neg (m G : ℕ) (d₁ d₂ : ℤ) : (grid m G d₁ d₂).map (fun v => -v) =
    grid m G (-d₁ - (((m - 1) * G : ℕ) : ℤ)) (-d₂ - (((m - 1) * G : ℕ) : ℤ)) := by
  rw [grid_eq, grid_eq, Multiset.map_add, Multiset.map_map, Multiset.map_map]
  have e : ∀ d : ℤ, (arithmeticGrid m G).map ((fun v => -v) ∘ (· + d)) = (arithmeticGrid m G).map (· + (-d - (((m - 1) * G : ℕ) : ℤ))) := by
    intro d
    have : ((fun v : ℤ => -v) ∘ (· + d)) = (· + -d) ∘ (fun v => -v) := by funext v; simp; ring
    rw [this, ← Multiset.map_map, arithmeticGrid_neg, Multiset.map_map]
    congr 1; funext v; simp; ring
  rw [e, e]


theorem nodup_map_add (X : Multiset ℤ) (c : ℤ) (h : X.Nodup) : (X.map (· + c)).Nodup :=
  h.map (add_left_injective c)

theorem nodup_sumset_of_separated (X T : Multiset ℤ) (w : ℤ) (hX : X.Nodup) (hT : T.Nodup)
    (hw : ∀ x ∈ X, ∀ x' ∈ X, x - x' ≤ w) (hs : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → w < t - t' ∨ w < t' - t) :
    (multisetSumset X T).Nodup := by
  unfold multisetSumset
  rw [Multiset.nodup_bind]
  refine ⟨fun x _ => hT.map (add_right_injective x), ?_⟩
  refine Multiset.Nodup.pairwise (fun x hx x' hx' hne => ?_) hX
  rw [Function.onFun, Multiset.disjoint_left]
  intro v hv hv'
  simp only [Multiset.mem_map] at hv hv'
  obtain ⟨t, ht, rfl⟩ := hv
  obtain ⟨t', ht', e⟩ := hv'
  by_cases htt : t = t'
  · subst htt; exact hne (by linarith)
  · have h1 := hs t ht t' ht' htt; have h2 := hw x hx x' hx'; have h3 := hw x' hx' x hx; omega

theorem nodup_sum {ι : Type} (S : Finset ι) (X : ι → Multiset ℤ) (hX : ∀ i ∈ S, (X i).Nodup)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ v ∈ X i, v ∉ X j) : (∑ i ∈ S, X i).Nodup := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Multiset.nodup_add]
    refine ⟨hX a (by simp), ih (fun i hi => hX i (by simp [hi]))
      (fun i hi j hj => hd i (by simp [hi]) j (by simp [hj])), ?_⟩
    rw [Multiset.disjoint_left]
    intro v hv hv'
    rw [Multiset.mem_sum] at hv'
    obtain ⟨j, hj, hvj⟩ := hv'
    exact hd a (by simp) j (by simp [hj]) (fun e => ha (e ▸ hj)) v hv hvj

theorem sum_swap {I : Type} [DecidableEq I] (f : I → ℤ) (A B : I) (hAB : A ≠ B) (q : ℕ → I) (o : ℕ) :
    ∑ t ∈ Finset.range o, f (Equiv.swap A B (q t)) = ∑ t ∈ Finset.range o, f (q t) +
      (f B - f A) * (∑ t ∈ Finset.range o, if q t = A then (1 : ℤ) else 0) +
      (f A - f B) * (∑ t ∈ Finset.range o, if q t = B then (1 : ℤ) else 0) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro t _
  by_cases h1 : q t = A
  · rw [h1, Equiv.swap_apply_left, if_pos rfl, if_neg hAB]; ring
  · by_cases h2 : q t = B
    · rw [h2, Equiv.swap_apply_right, if_pos rfl, if_neg (Ne.symm hAB)]; ring
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, if_neg h1, if_neg h2]; ring

section prd
variable {p s : ℕ} [Fact p.Prime]

theorem symPowerProductWeights₂_swap (a b : Fin s → (Qb →+* Ql p) → ℤ) (k : Fin s → ℕ) (τ τ' : Qb →+* Ql p)
    (h : ∀ t, (a t τ' = a t τ ∧ b t τ' = b t τ) ∨ (a t τ' = b t τ ∧ b t τ' = a t τ)) :
    DeRhamReciprocity.F.symPowerProductWeights₂ 0 a b k τ' = DeRhamReciprocity.F.symPowerProductWeights₂ 0 a b k τ := by
  classical
  let e : (∀ t : Fin s, Fin (k t + 1)) ≃ (∀ t : Fin s, Fin (k t + 1)) :=
    Equiv.piCongrRight fun t => if a t τ' = a t τ ∧ b t τ' = b t τ then Equiv.refl _ else Fin.revPerm
  unfold DeRhamReciprocity.F.symPowerProductWeights₂
  rw [← map_equiv e]
  congr 1; funext x
  simp only [Pi.zero_apply, zero_add]
  apply Finset.sum_congr rfl; intro t _
  simp only [e, Equiv.piCongrRight_apply, Pi.map_apply]
  by_cases ht : a t τ' = a t τ ∧ b t τ' = b t τ
  · simp only [ht, and_self, if_true, Equiv.refl_apply]
  · have ht' := (h t).resolve_left ht
    rw [if_neg ht, ht'.1, ht'.2]
    have hv : (((Fin.revPerm (x t)) : ℕ) : ℤ) = (k t : ℤ) - (x t : ℕ) := by
      simp only [Fin.revPerm_apply, Fin.val_rev]; omega
    rw [hv]; ring

theorem symPowerProductWeights₂_refl (a b : Fin s → (Qb →+* Ql p) → ℤ) (k : Fin s → ℕ) (w : Fin s → ℤ) (τ : Qb →+* Ql p)
    (hab : ∀ t, a t τ + b t τ = w t) :
    (DeRhamReciprocity.F.symPowerProductWeights₂ 0 a b k τ).map (fun v => (∑ t, (k t : ℤ) * w t) - v) = DeRhamReciprocity.F.symPowerProductWeights₂ 0 a b k τ := by
  classical
  let e : (∀ t : Fin s, Fin (k t + 1)) ≃ (∀ t : Fin s, Fin (k t + 1)) :=
    Equiv.piCongrRight fun _ => Fin.revPerm
  unfold DeRhamReciprocity.F.symPowerProductWeights₂
  rw [Multiset.map_map, ← map_equiv e]
  congr 1; funext x
  simp only [Function.comp_apply, Pi.zero_apply, zero_add, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro t _
  simp only [e, Equiv.piCongrRight_apply, Pi.map_apply]
  have hv : (((Fin.revPerm (x t)) : ℕ) : ℤ) = (k t : ℤ) - (x t : ℕ) := by
    simp only [Fin.revPerm_apply, Fin.val_rev]; omega
  rw [hv, ← hab t]; ring
end prd

end MultisetWeightProduct
end SemistableCompatibility
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Pointwise
noncomputable section
namespace SemistableCompatibility
namespace EmbeddingIndexInjective
open PolarisedDeformation DeRhamReciprocity DeRhamReciprocity.F

variable {p : ℕ} [Fact p.Prime]

theorem comp_mul (j : Qb →+* Ql p) (g h : G) :
    (j.comp (g : Qb →+* Qb)).comp (h : Qb →+* Qb) = j.comp ((g * h : G) : Qb →+* Qb) := by
  ext x; rfl

theorem comp_inj (j : Qb →+* Ql p) {g h : G} (e : j.comp (g : Qb →+* Qb) = j.comp (h : Qb →+* Qb)) : g = h := by
  ext x; exact j.injective (RingHom.congr_fun e x)

theorem comp_one (j : Qb →+* Ql p) : j.comp ((1 : G) : Qb →+* Qb) = j := by ext x; rfl

section placeUnderNumber
variable {I : Type} [Nonempty I]

def cosetIndexOf (σ : I → G) (H : Subgroup G) (g : G) : I := Classical.epsilon fun x => (σ x)⁻¹ * g ∈ H

variable {L M : Fld} {σ : I → G}

theorem cosetIndexOf_spec (h : IsCosetRepresentativeSystem L M σ) {g : G} (hg : g ∈ Gal L) : (σ (cosetIndexOf σ (Gal M) g))⁻¹ * g ∈ Gal M :=
  Classical.epsilon_spec (h.2 g hg).exists

theorem cosetIndexOf_eq (h : IsCosetRepresentativeSystem L M σ) {g : G} (hg : g ∈ Gal L) {x : I} (hx : (σ x)⁻¹ * g ∈ Gal M) :
    cosetIndexOf σ (Gal M) g = x :=
  (h.2 g hg).unique (cosetIndexOf_spec h hg) hx

theorem cosetIndexOf_self (h : IsCosetRepresentativeSystem L M σ) (x : I) : cosetIndexOf σ (Gal M) (σ x) = x :=
  cosetIndexOf_eq h (h.1 x) (by rw [inv_mul_cancel]; exact one_mem _)

theorem cosetIndexOf_mul (baseField_le_middleField : L ≤ M) (h : IsCosetRepresentativeSystem L M σ) {g k : G} (hg : g ∈ Gal L) (hk : k ∈ Gal M) :
    cosetIndexOf σ (Gal M) (g * k) = cosetIndexOf σ (Gal M) g := by
  refine cosetIndexOf_eq h (mul_mem hg (Gal_anti baseField_le_middleField hk)) ?_
  rw [← mul_assoc]; exact mul_mem (cosetIndexOf_spec h hg) hk

theorem cosetIndexOf_eq_iff (baseField_le_middleField : L ≤ M) (h : IsCosetRepresentativeSystem L M σ) {g g' : G} (hg : g ∈ Gal L) (hg' : g' ∈ Gal L) :
    cosetIndexOf σ (Gal M) g = cosetIndexOf σ (Gal M) g' ↔ g⁻¹ * g' ∈ Gal M := by
  constructor
  · intro e
    have h1 := cosetIndexOf_spec h hg; have h2 := cosetIndexOf_spec h hg'
    rw [e] at h1
    have := mul_mem (inv_mem h1) h2
    simpa [mul_assoc] using this
  · intro e
    have : g' = g * (g⁻¹ * g') := by group
    rw [this, cosetIndexOf_mul baseField_le_middleField h hg e]
end placeUnderNumber

theorem cosetRepresentatives_prod {a b : ℕ} {L M M'' : Fld} {σM : Fin a → G} {σ₂ : Fin b → G} (baseField_le_middleField : L ≤ M) (middleField_le_topField : M ≤ M'')
    (h1 : IsCosetRepresentativeSystem L M σM) (h2 : IsCosetRepresentativeSystem M M'' σ₂) : IsCosetRepresentativeSystem L M'' (productCosetRepresentatives σM σ₂) := by
  refine ⟨fun x => mul_mem (h1.1 x.1) (Gal_anti baseField_le_middleField (h2.1 x.2)), fun g hg => ?_⟩
  obtain ⟨i, hi, -⟩ := h1.2 g hg
  obtain ⟨y, hy, -⟩ := h2.2 _ hi
  refine ⟨(i, y), ?_, ?_⟩
  · simpa [productCosetRepresentatives, mul_inv_rev, mul_assoc] using hy
  · rintro ⟨i', y'⟩ h'
    simp only [productCosetRepresentatives, mul_inv_rev, mul_assoc] at h'
    have hi' : (σM i')⁻¹ * g ∈ Gal M := by
      have := mul_mem (h2.1 y') (Gal_anti middleField_le_topField h')
      simpa [← mul_assoc] using this
    have ei : i' = i := (h1.2 g hg).unique hi' hi
    subst ei
    have ey : y' = y := (h2.2 _ hi).unique h' hy
    rw [ey]

section side
def orbitRepIdeal (k : Fld) (P : Ideal Zb) : Ideal Zb := Classical.epsilon fun Q => Same k Q P

theorem orbitRepIdeal_same (k : Fld) (P : Ideal Zb) : Same k (orbitRepIdeal k P) P :=
  Classical.epsilon_spec (p := fun Q => Same k Q P) ⟨P, 1, one_mem _, (one_smul G P).symm⟩

theorem same_smul_right {k : Fld} {X P : Ideal Zb} {g : G} (hg : g ∈ Gal k) : Same k X (g • P) ↔ Same k X P := by
  constructor
  · rintro ⟨t, ht, e⟩; exact ⟨g⁻¹ * t, mul_mem (inv_mem hg) ht, by rw [mul_smul, ← e, inv_smul_smul]⟩
  · rintro ⟨t, ht, e⟩; exact ⟨g * t, mul_mem hg ht, by rw [mul_smul, ← e]⟩

theorem orbitRepIdeal_smul {k : Fld} {P : Ideal Zb} {g : G} (hg : g ∈ Gal k) : orbitRepIdeal k (g • P) = orbitRepIdeal k P := by
  have : (fun Q => Same k Q (g • P)) = (fun Q => Same k Q P) := funext fun Q => propext (same_smul_right hg)
  simp only [orbitRepIdeal, this]

def liesOverChosenPlace (L : Fld) (P : Ideal Zb) : Prop := Same L (orbitRepIdeal (kp L) P) P

theorem liesOverChosenPlace_iff_mem_gal {L : Fld} {P : Ideal Zb} (hs : Spl L P) {t : G} (ht : t ∈ Gal (kp L))
    (hP : P = t • orbitRepIdeal (kp L) P) (hLk : Gal L ≤ Gal (kp L)) : liesOverChosenPlace L P ↔ t ∈ Gal L := by
  constructor
  · rintro ⟨g, hg, e⟩
    have e' : g⁻¹ • P = orbitRepIdeal (kp L) P := inv_smul_eq_iff.2 e
    have hd : t * g⁻¹ ∈ loc (kp L) P := by
      refine Subgroup.mem_inf.2 ⟨?_, mul_mem ht (inv_mem (hLk hg))⟩
      show (t * g⁻¹) • P = P
      rw [mul_smul, e']; exact hP.symm
    have := mul_mem (hs hd) hg
    simpa using this
  · intro h; exact ⟨t, h, hP⟩

theorem liesOverChosenPlace_smul_of_mem_gal {L : Fld} (hcm : CM (kp L) L) {P : Ideal Zb} {g : G} (hg : g ∈ Gal L) :
    liesOverChosenPlace L (g • P) ↔ liesOverChosenPlace L P := by
  unfold liesOverChosenPlace
  rw [orbitRepIdeal_smul (Gal_anti hcm.le hg), same_smul_right hg]

theorem liesOverChosenPlace_smul_iff_not {L : Fld} (hcm : CM (kp L) L) {P : Ideal Zb} (hs : Spl L P) {s : G} (hs' : Spl L (s • P))
    (h1 : s ∈ Gal (kp L)) (h2 : s ∉ Gal L) : liesOverChosenPlace L (s • P) ↔ ¬ liesOverChosenPlace L P := by
  have hLk : Gal L ≤ Gal (kp L) := Gal_anti hcm.le
  obtain ⟨t, ht, hP⟩ := orbitRepIdeal_same (kp L) P
  have hsP : s • P = (s * t) • orbitRepIdeal (kp L) (s • P) := by rw [orbitRepIdeal_smul h1, mul_smul, ← hP]
  rw [liesOverChosenPlace_iff_mem_gal hs' (mul_mem h1 ht) hsP hLk, liesOverChosenPlace_iff_mem_gal hs ht hP hLk]
  constructor
  · intro hst htL; exact h2 (by simpa using mul_mem hst (inv_mem htL))
  · intro htL; exact hcm.two s h1 t ht h2 htL
end side

section ind
def idealOfEmbedding (j : Qb →+* Ql p) : Ideal Zb := Classical.epsilon fun P => PadicHodge.Ind j P

theorem idealOfEmbedding_spec (j : Qb →+* Ql p) : PadicHodge.Ind j (idealOfEmbedding j) := Classical.epsilon_spec (PadicHodge.exists_P j)

theorem ind_unique {j : Qb →+* Ql p} {P P' : Ideal Zb} (h : PadicHodge.Ind j P) (h' : PadicHodge.Ind j P') : P = P' :=
  Ideal.ext fun x => (h x).trans (h' x).symm

theorem idealOfEmbedding_eq {j : Qb →+* Ql p} {P : Ideal Zb} (h : PadicHodge.Ind j P) : idealOfEmbedding j = P := ind_unique (idealOfEmbedding_spec j) h

theorem idealOfEmbedding_comp (j : Qb →+* Ql p) (g : G) : idealOfEmbedding (j.comp (g : Qb →+* Qb)) = g⁻¹ • idealOfEmbedding j :=
  idealOfEmbedding_eq (LarsenPink.Ind.comp (idealOfEmbedding_spec j) g)

theorem idealOfEmbedding_isMaximal_and_mem (j : Qb →+* Ql p) : (idealOfEmbedding j).IsMaximal ∧ (p : Zb) ∈ idealOfEmbedding j :=
  ⟨PadicHodge.Ind.max (idealOfEmbedding_spec j), LarsenPink.Ind.mem (idealOfEmbedding_spec j)⟩
end ind

section plc
variable {N : ℕ} [Nonempty (Fin N)]

def placeUnderIndex (L M : Fld) (σM : Fin N → G) (Q : Ideal Zb) : Fin N :=
  Classical.epsilon fun i : Fin N => Same M ((σM i)⁻¹ • orbitRepIdeal L Q) Q

def placeUnderNumber (L M : Fld) (σM : Fin N → G) (Q : Ideal Zb) : ℕ := (placeUnderIndex L M σM Q).val

theorem placeUnderNumber_smul {L M : Fld} (baseField_le_middleField : L ≤ M) (σM : Fin N → G) {Q : Ideal Zb} {h : G} (hh : h ∈ Gal M) :
    placeUnderNumber L M σM (h • Q) = placeUnderNumber L M σM Q := by
  unfold placeUnderNumber placeUnderIndex
  rw [orbitRepIdeal_smul (Gal_anti baseField_le_middleField hh)]
  have : (fun i : Fin N => Same M ((σM i)⁻¹ • orbitRepIdeal L Q) (h • Q)) = (fun i => Same M ((σM i)⁻¹ • orbitRepIdeal L Q) Q) :=
    funext fun i => propext (same_smul_right hh)
  rw [this]

theorem placeUnderNumber_lt {L M : Fld} (σM : Fin N → G) (Q : Ideal Zb) : placeUnderNumber L M σM Q < N := (placeUnderIndex L M σM Q).isLt

theorem placeUnderNumber_injective {L M : Fld} (baseField_le_middleField : L ≤ M) {σM : Fin N → G} (hr : IsCosetRepresentativeSystem L M σM) (hg : GalOver L M) {P : Ideal Zb}
    (hloc : loc L P ≤ Gal M) : Function.Injective fun i => placeUnderNumber L M σM ((σM i)⁻¹ • P) := by
  obtain ⟨t, ht, hP⟩ := orbitRepIdeal_same L P
  have hR : ∀ i, orbitRepIdeal L ((σM i)⁻¹ • P) = orbitRepIdeal L P := fun i => orbitRepIdeal_smul (inv_mem (hr.1 i))
  intro i i₂ e
  simp only [placeUnderNumber, placeUnderIndex, hR] at e
  generalize orbitRepIdeal L P = R at hP e
  have ex : ∀ i, ∃ i', Same M ((σM i')⁻¹ • R) ((σM i)⁻¹ • P) := by
    intro i
    have hg' : t⁻¹ * σM i ∈ Gal L := mul_mem (inv_mem ht) (hr.1 i)
    refine ⟨cosetIndexOf σM (Gal M) (t⁻¹ * σM i), ((σM (cosetIndexOf σM (Gal M) (t⁻¹ * σM i)))⁻¹ * (t⁻¹ * σM i))⁻¹,
      inv_mem (cosetIndexOf_spec hr hg'), ?_⟩
    rw [hP, smul_smul, smul_smul]; congr 1; group
  have e' := Fin.ext e
  obtain ⟨h₁, hh₁, e₁⟩ := Classical.epsilon_spec (ex i)
  obtain ⟨h₂, hh₂, e₂⟩ := Classical.epsilon_spec (ex i₂)
  rw [e'] at e₁
  have hGM : Gal M ≤ Gal L := Gal_anti baseField_le_middleField
  have hkM : h₂ * h₁⁻¹ ∈ Gal M := mul_mem hh₂ (inv_mem hh₁)
  have hQ : (σM i₂)⁻¹ • P = (h₂ * h₁⁻¹ * (σM i)⁻¹) • P := by
    rw [e₂, mul_smul, mul_smul, e₁, inv_smul_smul]
  have hd : σM i * (h₂ * h₁⁻¹)⁻¹ * (σM i₂)⁻¹ ∈ loc L P := by
    refine Subgroup.mem_inf.2 ⟨?_, mul_mem (mul_mem (hr.1 i) (inv_mem (hGM hkM))) (inv_mem (hr.1 i₂))⟩
    show (σM i * (h₂ * h₁⁻¹)⁻¹ * (σM i₂)⁻¹) • P = P
    rw [mul_smul, hQ, smul_smul]
    rw [show σM i * (h₂ * h₁⁻¹)⁻¹ * (h₂ * h₁⁻¹ * (σM i)⁻¹) = 1 by group, one_smul]
  have h3 : (σM i₂)⁻¹ * σM i ∈ Gal M := by
    have := mul_mem (hg.2 _ (inv_mem (hr.1 i₂)) _ (hloc hd)) hkM
    convert this using 1
    group
  have := (cosetIndexOf_eq_iff baseField_le_middleField hr (hr.1 i₂) (hr.1 i)).2 h3
  rw [cosetIndexOf_self hr, cosetIndexOf_self hr] at this
  exact this.symm
end plc

end EmbeddingIndexInjective
end SemistableCompatibility
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace SemistableCompatibility
namespace FibreBijectionBound
open PolarisedDeformation DeRhamReciprocity DeRhamReciprocity.F EmbeddingIndexInjective

variable {p : ℕ} [Fact p.Prime]

section bound
theorem fin_range {X : Type} (F : Fld) [FiniteDimensional ℚ F] (f : (Qb →+* Ql p) → X)
    (hf : ∀ j, ∀ g ∈ Gal F, f (j.comp (g : Qb →+* Qb)) = f j) : (Set.range f).Finite := by
  classical
  let res : (Qb →+* Ql p) → (F →ₐ[ℚ] Ql p) := fun j => (j.comp (algebraMap F Qb)).toRatAlgHom
  let lift : (F →ₐ[ℚ] Ql p) → (Qb →+* Ql p) := fun φ => Classical.epsilon fun j => res j = φ
  have key : ∀ j, f (lift (res j)) = f j := by
    intro j
    have hr : res (lift (res j)) = res j := Classical.epsilon_spec (p := fun j' => res j' = res j) ⟨j, rfl⟩
    obtain ⟨s, hs⟩ := PadicHodge.exists_comp j (lift (res j))
    have hsF : s ∈ Gal F := by
      refine mem_Gal.2 fun x hx => j.injective ?_
      have := congrArg (fun φ : F →ₐ[ℚ] Ql p => φ ⟨x, hx⟩) hr
      simp only [res, RingHom.toRatAlgHom_apply, RingHom.comp_apply] at this
      rw [hs] at this
      exact this
    rw [hs]; exact hf j s hsF
  refine (Set.finite_range fun φ : F →ₐ[ℚ] Ql p => f (lift φ)).subset ?_
  rintro _ ⟨j, rfl⟩
  exact ⟨res j, key j⟩

theorem bound_of (F : Fld) [FiniteDimensional ℚ F] (f : (Qb →+* Ql p) → Multiset ℤ)
    (hf : ∀ j, ∀ g ∈ Gal F, f (j.comp (g : Qb →+* Qb)) = f j) : ∃ B : ℤ, ∀ j, ∀ v ∈ f j, |v| ≤ B := by
  obtain ⟨B, hB⟩ := ((fin_range F f hf).image fun s => (s.map fun v => |v|).sum).bddAbove
  refine ⟨B, fun j v hv => ?_⟩
  have h1 : |v| ≤ ((f j).map fun v => |v|).sum :=
    Multiset.single_le_sum (fun x hx => by
      obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hx; exact abs_nonneg y) _ (Multiset.mem_map_of_mem _ hv)
  exact h1.trans (hB ⟨f j, ⟨j, rfl⟩, rfl⟩)
end bound

section perm
variable {I : Type} [Fintype I] [Nonempty I] {L M : Fld} {σ : I → G}

theorem perm_bij (baseField_le_middleField : L ≤ M) (hr : IsCosetRepresentativeSystem L M σ) (T : G → G) (hT1 : ∀ a ∈ Gal L, T a ∈ Gal L)
    (hT2 : ∀ a ∈ Gal L, ∀ b ∈ Gal L, (T a)⁻¹ * T b ∈ Gal M → a⁻¹ * b ∈ Gal M) :
    Function.Bijective fun x => cosetIndexOf σ (Gal M) (T (σ x)) := by
  refine Finite.injective_iff_bijective.1 fun x x' e => ?_
  have h1 := (cosetIndexOf_eq_iff baseField_le_middleField hr (hT1 _ (hr.1 x)) (hT1 _ (hr.1 x'))).1 e
  have h2 := hT2 _ (hr.1 x) _ (hr.1 x') h1
  rw [← cosetIndexOf_self hr x, ← cosetIndexOf_self hr x']
  exact (cosetIndexOf_eq_iff baseField_le_middleField hr (hr.1 x) (hr.1 x')).2 h2

theorem map_perm (baseField_le_middleField : L ≤ M) (hr : IsCosetRepresentativeSystem L M σ) (T : G → G) (hT1 : ∀ a ∈ Gal L, T a ∈ Gal L)
    (hT2 : ∀ a ∈ Gal L, ∀ b ∈ Gal L, (T a)⁻¹ * T b ∈ Gal M → a⁻¹ * b ∈ Gal M) (f : I → ℤ) :
    Finset.univ.val.map (fun x => f (cosetIndexOf σ (Gal M) (T (σ x)))) = Finset.univ.val.map f :=
  MultisetWeightProduct.map_equiv (Equiv.ofBijective _ (perm_bij baseField_le_middleField hr T hT1 hT2)) f
end perm

section fibre
variable {N d : ℕ} [NeZero N] [NeZero d] {L M M'' : Fld} {σM : Fin N → G} {σ₂ : Fin d → G}

theorem fst_xOf (baseField_le_middleField : L ≤ M) (middleField_le_topField : M ≤ M'') (h1 : IsCosetRepresentativeSystem L M σM) (h2 : IsCosetRepresentativeSystem M M'' σ₂) (T : G → G)
    (hT1 : ∀ a ∈ Gal L, T a ∈ Gal L) (hT3 : ∀ a ∈ Gal L, ∀ b ∈ Gal L, a⁻¹ * b ∈ Gal M → (T a)⁻¹ * T b ∈ Gal M)
    (i : Fin N) (y : Fin d) :
    (cosetIndexOf (productCosetRepresentatives σM σ₂) (Gal M'') (T (productCosetRepresentatives σM σ₂ (i, y)))).1 = cosetIndexOf σM (Gal M) (T (σM i)) := by
  have hr := cosetRepresentatives_prod baseField_le_middleField middleField_le_topField h1 h2
  have hy : σ₂ y ∈ Gal M := h2.1 y
  have hGL : Gal M ≤ Gal L := Gal_anti baseField_le_middleField
  have hb : productCosetRepresentatives σM σ₂ (i, y) ∈ Gal L := hr.1 _
  set x' := cosetIndexOf (productCosetRepresentatives σM σ₂) (Gal M'') (T (productCosetRepresentatives σM σ₂ (i, y)))
  have hx' := cosetIndexOf_spec hr (hT1 _ hb)
  have hab : (T (σM i))⁻¹ * T (productCosetRepresentatives σM σ₂ (i, y)) ∈ Gal M :=
    hT3 _ (h1.1 i) _ hb (by simpa [productCosetRepresentatives] using hy)
  symm
  refine cosetIndexOf_eq h1 (hT1 _ (h1.1 i)) ?_
  have e : (σM x'.1)⁻¹ * T (σM i) = σ₂ x'.2 * ((productCosetRepresentatives σM σ₂ x')⁻¹ * T (productCosetRepresentatives σM σ₂ (i, y))) *
      ((T (σM i))⁻¹ * T (productCosetRepresentatives σM σ₂ (i, y)))⁻¹ := by
    simp only [productCosetRepresentatives]; group
  rw [e]
  exact mul_mem (mul_mem (h2.1 _) (Gal_anti middleField_le_topField hx')) (inv_mem hab)

theorem fibre_bij (baseField_le_middleField : L ≤ M) (middleField_le_topField : M ≤ M'') (h1 : IsCosetRepresentativeSystem L M σM) (h2 : IsCosetRepresentativeSystem M M'' σ₂) (T : G → G)
    (hT1 : ∀ a ∈ Gal L, T a ∈ Gal L)
    (hT2 : ∀ a ∈ Gal L, ∀ b ∈ Gal L, (T a)⁻¹ * T b ∈ Gal M'' → a⁻¹ * b ∈ Gal M'')
    (hT3 : ∀ a ∈ Gal L, ∀ b ∈ Gal L, a⁻¹ * b ∈ Gal M → (T a)⁻¹ * T b ∈ Gal M) (i : Fin N) :
    Function.Bijective fun y => (cosetIndexOf (productCosetRepresentatives σM σ₂) (Gal M'') (T (productCosetRepresentatives σM σ₂ (i, y)))).2 := by
  have hbij := perm_bij (baseField_le_middleField.trans middleField_le_topField) (cosetRepresentatives_prod baseField_le_middleField middleField_le_topField h1 h2) T hT1 hT2
  refine Finite.injective_iff_bijective.1 fun y y' e => ?_
  have : (i, y) = (i, y') := hbij.1 (Prod.ext (by
    simp only
    rw [fst_xOf baseField_le_middleField middleField_le_topField h1 h2 T hT1 hT3, fst_xOf baseField_le_middleField middleField_le_topField h1 h2 T hT1 hT3]) e)
  exact (Prod.mk.inj this).2

theorem map_fibre (baseField_le_middleField : L ≤ M) (middleField_le_topField : M ≤ M'') (h1 : IsCosetRepresentativeSystem L M σM) (h2 : IsCosetRepresentativeSystem M M'' σ₂) (T : G → G)
    (hT1 : ∀ a ∈ Gal L, T a ∈ Gal L)
    (hT2 : ∀ a ∈ Gal L, ∀ b ∈ Gal L, (T a)⁻¹ * T b ∈ Gal M'' → a⁻¹ * b ∈ Gal M'')
    (hT3 : ∀ a ∈ Gal L, ∀ b ∈ Gal L, a⁻¹ * b ∈ Gal M → (T a)⁻¹ * T b ∈ Gal M)
    (f : Fin N × Fin d → ℤ) (i : Fin N) :
    Finset.univ.val.map (fun y => f (cosetIndexOf (productCosetRepresentatives σM σ₂) (Gal M'') (T (productCosetRepresentatives σM σ₂ (i, y))))) =
      Finset.univ.val.map (fun y => f (cosetIndexOf σM (Gal M) (T (σM i)), y)) := by
  have hr := cosetRepresentatives_prod baseField_le_middleField middleField_le_topField h1 h2
  have hbij := perm_bij (baseField_le_middleField.trans middleField_le_topField) hr T hT1 hT2
  let g : Fin d → Fin d := fun y => (cosetIndexOf (productCosetRepresentatives σM σ₂) (Gal M'') (T (productCosetRepresentatives σM σ₂ (i, y)))).2
  have hg : Function.Bijective g := by
    refine Finite.injective_iff_bijective.1 fun y y' e => ?_
    have : (i, y) = (i, y') := hbij.1 (Prod.ext (by
      simp only
      rw [fst_xOf baseField_le_middleField middleField_le_topField h1 h2 T hT1 hT3, fst_xOf baseField_le_middleField middleField_le_topField h1 h2 T hT1 hT3]) e)
    exact (Prod.mk.inj this).2
  have hf : ∀ y, f (cosetIndexOf (productCosetRepresentatives σM σ₂) (Gal M'') (T (productCosetRepresentatives σM σ₂ (i, y)))) = f (cosetIndexOf σM (Gal M) (T (σM i)), g y) := by
    intro y; congr 1; exact Prod.ext (fst_xOf baseField_le_middleField middleField_le_topField h1 h2 T hT1 hT3 i y) rfl
  simp_rw [hf]
  exact MultisetWeightProduct.map_equiv (Equiv.ofBijective g hg) (fun y => f (cosetIndexOf σM (Gal M) (T (σM i)), y))
end fibre

end FibreBijectionBound
end SemistableCompatibility
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open scoped Pointwise Classical
noncomputable section
namespace SemistableCompatibility
namespace ConjugateEmbeddingLabel
open PolarisedDeformation DeRhamReciprocity DeRhamReciprocity.F MultisetWeightProduct EmbeddingIndexInjective FibreBijectionBound

variable {p n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K Y : Fld} {e : ℤ} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)} {b : Prop}

def cconj : G := Classical.choose DworkFamily.BrauerGaloisStep.ex_conj
theorem cconj_spec : GreenbergWilesCohomology.Conj cconj := Classical.choose_spec DworkFamily.BrauerGaloisStep.ex_conj

def basePadicEmbedding : Qb →+* Ql p := (IsAlgClosed.lift (R := ℚ) (M := Ql p) (S := Qb)).toRingHom

variable (d : St4 ι K Y e μ r b)

theorem dpos : 0 < d.D := Fin.pos_iff_nonempty.2 ⟨d.eZ.symm fun _ => 0⟩

instance neZero_productDim : NeZero d.D := ⟨(dpos d).ne'⟩
instance ne2n [NeZero n] : NeZero (2 * n) := ⟨by have := NeZero.pos n; omega⟩
instance neD2 [NeZero n] : NeZero d.d₂ := ⟨by rw [d.hd]; have := dpos d; have := NeZero.pos n; positivity⟩
instance neCC [NeZero n] : NeZero d.c := ⟨by rw [d.hc]; have := dpos d; have := NeZero.pos n; positivity⟩

abbrev TopPlaceIndex := Fin (2 * n) × Fin d.d₂
abbrev productCosetRep : TopPlaceIndex d → G := productCosetRepresentatives d.σM d.σ₂
abbrev cosetCard : ℕ := Fintype.card (TopPlaceIndex d)

def thetaSecondWeight : ℤ := AutomorphyLifting.E.hf (n * d.c) - ∑ t, (d.k t : ℤ) * d.w t

def weightMultisetBound : ℤ := Classical.epsilon fun B : ℤ => ∀ j, (∀ v ∈ μ j, |v| ≤ B) ∧ ∀ v ∈ symPowerProductWeights₂ 0 d.a d.b' d.k j, |v| ≤ B

def shiftSpacing : ℤ := 4 * |weightMultisetBound d| + 1

variable [NeZero n]

def weightShiftUnderPlace (Q : Ideal Zb) : ℤ :=
  if liesOverChosenPlace d.L Q then shiftSpacing d * placeUnderNumber d.L d.M d.σM Q else thetaSecondWeight d - e - shiftSpacing d * placeUnderNumber d.L d.M d.σM (cconj⁻¹ • Q)

def shiftAtPlace (P : Ideal Zb) (i : Fin (2 * n)) : ℤ := weightShiftUnderPlace d ((d.σM i)⁻¹ • P)

def shiftedWeightBound : ℤ := 2 * |weightMultisetBound d| + |thetaSecondWeight d - e| + shiftSpacing d * (2 * n)
def gridLength : ℕ := 2 * d.D * n
def gridParameter (N : ℕ) (G₀ : (Ideal Zb → Fin (2 * n) → ℤ) → ℕ) : ℕ := N * (2 * (G₀ (shiftAtPlace d) + (2 * shiftedWeightBound d).toNat + 1))
def clusterDistance (G : ℕ) : ℤ := ((gridLength d + 1) * G : ℕ)

def embeddingsAtPlace (R : Ideal Zb) : Finset (Qb →+* Ql p) :=
  if h : R.IsMaximal ∧ (p : Zb) ∈ R then Classical.choose (d.emb R h.1 h.2) else ∅

def numberedEmbedding (R : Ideal Zb) (t : Fin (2 + cosetCard d ^ 3)) : Qb →+* Ql p :=
  if h : 2 + cosetCard d ^ 3 ≤ (embeddingsAtPlace d R).card then ((embeddingsAtPlace d R).equivFin.symm (Fin.castLE h t)).1 else basePadicEmbedding

def tripleNumbering : TopPlaceIndex d × TopPlaceIndex d × TopPlaceIndex d ≃ Fin (cosetCard d ^ 3) :=
  (Fintype.equivFin _).trans (finCongr (by simp [Fintype.card_prod, pow_succ, mul_assoc]))

def tpos (T : TopPlaceIndex d × TopPlaceIndex d × TopPlaceIndex d) : Fin (2 + cosetCard d ^ 3) := Fin.natAdd 2 (tripleNumbering d T)

def isPositivePlaceOverP (P : Ideal Zb) : Prop := P.IsMaximal ∧ (p : Zb) ∈ P ∧ liesOverChosenPlace d.L P

def isSpecialEmbedding (j : Qb →+* Ql p) : Prop := ∃ P, isPositivePlaceOverP d P ∧ ∃ t, j = numberedEmbedding d (orbitRepIdeal d.L P) t

def equivModBaseGalois (j j' : Qb →+* Ql p) : Prop := ∃ g ∈ Gal d.L, j' = j.comp (g : Qb →+* Qb)

def embeddingClassRep (j : Qb →+* Ql p) : Qb →+* Ql p :=
  Classical.epsilon fun s => equivModBaseGalois d s j ∧ (isSpecialEmbedding d s ∨ ¬ ∃ s', isSpecialEmbedding d s' ∧ equivModBaseGalois d s' j)

def galoisFactorOfEmbedding (j : Qb →+* Ql p) : G := Classical.epsilon fun g => g ∈ Gal d.L ∧ j = (embeddingClassRep d j).comp (g : Qb →+* Qb)

def embeddingOverChosenPlace (j : Qb →+* Ql p) : Prop := liesOverChosenPlace d.L (idealOfEmbedding j)

def half : ℕ := n * gridLength d
def fibrePositionEquiv : Fin d.d₂ ≃ Fin 2 × Fin (half d) :=
  (finCongr (by rw [d.hd]; unfold half gridLength; ring)).trans finProdFinEquiv.symm
def gridSumEnumeration (G : ℕ) (r0 : Qb →+* Ql p) : Fin (half d) → ℤ :=
  Classical.epsilon fun f => Finset.univ.val.map f = multisetSumset (μ r0) (arithmeticGrid (gridLength d) G)
def isSecondClusterEmbedding (r0 : Qb →+* Ql p) : Prop := ∃ P, isPositivePlaceOverP d P ∧ r0 = numberedEmbedding d (orbitRepIdeal d.L P) 1
def clusterOffset (G : ℕ) (r0 : Qb →+* Ql p) (h : Fin 2) : ℤ :=
  if isSecondClusterEmbedding d r0 then (if h = 0 then clusterDistance d G else 0) else (if h = 0 then 0 else clusterDistance d G)
def base (G : ℕ) (r0 : Qb →+* Ql p) (x : TopPlaceIndex d) : ℤ :=
  gridSumEnumeration d G r0 (fibrePositionEquiv d x.2).2 + clusterOffset d G r0 (fibrePositionEquiv d x.2).1 + weightShiftUnderPlace d ((d.σM x.1)⁻¹ • idealOfEmbedding r0)

def cosetOrbitSum (f : TopPlaceIndex d → ℤ) (g s : TopPlaceIndex d) : ℤ :=
  ∑ t ∈ Finset.range (cosetCard d), f (cosetIndexOf (productCosetRep d) (Gal d.M'') (productCosetRep d g ^ t * productCosetRep d s))
def tripleEmbeddingLabel (G : ℕ) (r0 : Qb →+* Ql p) (T : TopPlaceIndex d × TopPlaceIndex d × TopPlaceIndex d) (x : TopPlaceIndex d) : ℤ :=
  if T.2.1.1 = T.2.2.1 ∧ cosetOrbitSum d (base d G r0) T.1 T.2.1 = cosetOrbitSum d (base d G r0) T.1 T.2.2 then
    base d G r0 (Equiv.swap T.2.1 T.2.2 x)
  else base d G r0 x
def isTripleEmbedding (r0 : Qb →+* Ql p) (T : TopPlaceIndex d × TopPlaceIndex d × TopPlaceIndex d) : Prop := ∃ P, isPositivePlaceOverP d P ∧ r0 = numberedEmbedding d (orbitRepIdeal d.L P) (tpos d T)
def representativeLabel (G : ℕ) (r0 : Qb →+* Ql p) (x : TopPlaceIndex d) : ℤ :=
  if h : ∃ T, isTripleEmbedding d r0 T then tripleEmbeddingLabel d G r0 (Classical.choose h) x else base d G r0 x
def apos (G : ℕ) (j : Qb →+* Ql p) : ℤ := representativeLabel d G (embeddingClassRep d j) (cosetIndexOf (productCosetRep d) (Gal d.M'') (galoisFactorOfEmbedding d j))
def thetaSecondWeights (G : ℕ) (j : Qb →+* Ql p) : ℤ :=
  if embeddingOverChosenPlace d j then apos d G j else thetaSecondWeight d - apos d G (j.comp (cconj : Qb →+* Qb))

def shiftedSymmetricProductWeights (r0 : Qb →+* Ql p) : Multiset ℤ :=
  ∑ i, (symPowerProductWeights₂ 0 d.a d.b' d.k (r0.comp (d.σM i : Qb →+* Qb))).map (· + weightShiftUnderPlace d ((d.σM i)⁻¹ • idealOfEmbedding r0))
def halfCosetCount : ℕ := 2 * n * d.D * gridLength d
def primedFieldPositionEquiv : Fin d.c ≃ Fin 2 × Fin (halfCosetCount d) :=
  (finCongr (by rw [d.hc]; unfold halfCosetCount gridLength; ring)).trans finProdFinEquiv.symm
def shiftedGridEnumeration (G : ℕ) (r0 : Qb →+* Ql p) : Fin (halfCosetCount d) → ℤ :=
  Classical.epsilon fun f => Finset.univ.val.map f = multisetSumset (shiftedSymmetricProductWeights d r0) (arithmeticGrid (gridLength d) G)
def thetaPrimeLabel (G : ℕ) (r0 : Qb →+* Ql p) (z : Fin d.c) : ℤ := shiftedGridEnumeration d G r0 (primedFieldPositionEquiv d z).2 + clusterOffset d G r0 (primedFieldPositionEquiv d z).1
def thetaPrimePositiveWeight (G : ℕ) (j : Qb →+* Ql p) : ℤ := thetaPrimeLabel d G (embeddingClassRep d j) (cosetIndexOf d.σ' (Gal d.M') (galoisFactorOfEmbedding d j))
def thetaPrimeWeights (G : ℕ) (j : Qb →+* Ql p) : ℤ :=
  if embeddingOverChosenPlace d j then thetaPrimePositiveWeight d G j else (AutomorphyLifting.E.hf (n * d.c) - e) - thetaPrimePositiveWeight d G (j.comp (cconj : Qb →+* Qb))
def inducedThetaPrimeWeights (G : ℕ) (j : Qb →+* Ql p) : Multiset ℤ := Finset.univ.val.map fun z => thetaPrimeWeights d G (j.comp (d.σ' z : Qb →+* Qb))
def dfun (G : ℕ) (h : Fin 2) (j : Qb →+* Ql p) : ℤ :=
  if embeddingOverChosenPlace d j then clusterOffset d G (embeddingClassRep d j) h else -clusterOffset d G (embeddingClassRep d (j.comp (cconj : Qb →+* Qb))) h - (((gridLength d - 1) * G : ℕ) : ℤ)

end ConjugateEmbeddingLabel
end SemistableCompatibility
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open scoped Pointwise Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace SemistableCompatibility
namespace TowerRepresentativeIndex
open PolarisedDeformation DeRhamReciprocity DeRhamReciprocity.F MultisetWeightProduct EmbeddingIndexInjective FibreBijectionBound ConjugateEmbeddingLabel

theorem le_of_tower₅ {A B : Fld} (h : FieldTower₃ A B) : A ≤ B := by
  induction h with
  | refl => exact le_rfl
  | tail _ s ih => obtain ⟨_, s⟩ := s; exact ih.trans s.2.2.2.1

theorem orbitRepIdeal_eq_of_same {k : Fld} {P P' : Ideal Zb} (h : Same k P P') : orbitRepIdeal k P = orbitRepIdeal k P' := by
  obtain ⟨g, hg, rfl⟩ := h; exact (orbitRepIdeal_smul hg).symm

theorem orbitRepIdeal_idem (k : Fld) (P : Ideal Zb) : orbitRepIdeal k (orbitRepIdeal k P) = orbitRepIdeal k P := orbitRepIdeal_eq_of_same (orbitRepIdeal_same k P)

variable {p n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K Y : Fld} {e : ℤ} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)} {b : Prop}

theorem smul_isMaximal_and_prime_mem {P : Ideal Zb} (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) (g : G) :
    (g • P).IsMaximal ∧ (p : Zb) ∈ g • P := by
  refine ⟨WeilDeligneTheory.A.max_smul hP g, ?_⟩
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]; convert hp using 1
  exact map_natCast (MulSemiringAction.toRingHom G Zb g⁻¹) p

theorem orbitRepIdeal_isMaximal_and_mem (L : Fld) {P : Ideal Zb} (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) :
    (orbitRepIdeal L P).IsMaximal ∧ (p : Zb) ∈ orbitRepIdeal L P := by
  obtain ⟨g, -, e⟩ := orbitRepIdeal_same L P
  rw [← inv_smul_eq_iff.2 e]; exact smul_isMaximal_and_prime_mem hP hp _

variable (d : St4 ι K Y e μ r b)

theorem baseField_le_middleField : d.L ≤ d.M := d.le.1
theorem middleField_le_topField : d.M ≤ d.M'' := d.le.2
theorem base_le_topField : d.L ≤ d.M'' := d.le.1.trans d.le.2
theorem base_le_characterField : d.L ≤ d.M' := le_of_tower₅ d.secondTower
theorem isRepresentatives_primedField : IsCosetRepresentativeSystem d.L d.M' d.σ' := ⟨fun i => (d.mem' i).1, d.reps'⟩

theorem complexConj_mem_gal_maximalReal (X : Fld) : cconj ∈ Gal (kp X) := DworkFamily.BrauerGaloisStep.conj_mem cconj_spec
theorem cc_L : cconj ∉ Gal d.L := d.fdL.1.cx _ cconj_spec
theorem cc_M2 : cconj ∉ Gal d.M'' := d.fdM.1.cx _ cconj_spec
theorem cc_Mc : cconj ∉ Gal d.M' := d.fd'.1.cx _ cconj_spec

theorem conj_mem_gal_baseField {g h : G} (hg : g ∈ Gal (kp d.L)) (hh : h ∈ Gal d.L) : g * h * g⁻¹ ∈ Gal d.L :=
  PolarisedDeformation.ke.gal_conj_mem_of_maximalReal d.fdL.1 g hg h hh
theorem conj_mem_gal_middleField {g h : G} (hg : g ∈ Gal (kp d.L)) (hh : h ∈ Gal d.M) : g * h * g⁻¹ ∈ Gal d.M := d.galM'.2 g hg h hh
theorem conj_mem_gal_topField {g h : G} (hg : g ∈ Gal (kp d.L)) (hh : h ∈ Gal d.M'') : g * h * g⁻¹ ∈ Gal d.M'' := d.gal'.2 g hg h hh
theorem conj_mem_gal_characterField {g h : G} (hg : g ∈ Gal (kp d.L)) (hh : h ∈ Gal d.M') : g * h * g⁻¹ ∈ Gal d.M' := d.galW.2 g hg h hh

theorem out_of {X : Fld} (hX : CM (kp X) X) (hLX : d.L ≤ X) {s : G} (h1 : s ∈ Gal (kp X)) (h2 : s ∉ Gal X) :
    s ∈ Gal (kp d.L) ∧ s ∉ Gal d.L := by
  refine ⟨Gal_anti (inf_le_inf_right _ hLX) h1, fun hs => cc_L d ?_⟩
  have h3 := hX.two s h1 cconj (complexConj_mem_gal_maximalReal X) h2 (hX.cx _ cconj_spec)
  have := mul_mem (inv_mem hs) (Gal_anti hLX h3)
  simpa using this

theorem spl_all {P : Ideal Zb} (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) : Spl d.L P := (d.spl P hP hp).1

theorem embeddingOverChosenPlace_comp_of_mem {j : Qb →+* Ql p} {g : G} (hg : g ∈ Gal d.L) : embeddingOverChosenPlace d (j.comp (g : Qb →+* Qb)) ↔ embeddingOverChosenPlace d j := by
  unfold embeddingOverChosenPlace; rw [idealOfEmbedding_comp]; exact liesOverChosenPlace_smul_of_mem_gal d.fdL.1 (inv_mem hg)

theorem embeddingOverChosenPlace_comp_iff_not {j : Qb →+* Ql p} {s : G} (h1 : s ∈ Gal (kp d.L)) (h2 : s ∉ Gal d.L) :
    embeddingOverChosenPlace d (j.comp (s : Qb →+* Qb)) ↔ ¬ embeddingOverChosenPlace d j := by
  unfold embeddingOverChosenPlace; rw [idealOfEmbedding_comp]
  obtain ⟨hm, hp⟩ := idealOfEmbedding_isMaximal_and_mem j
  have h3 := smul_isMaximal_and_prime_mem hm hp s⁻¹
  exact liesOverChosenPlace_smul_iff_not d.fdL.1 (spl_all d hm hp) (spl_all d h3.1 h3.2) (inv_mem h1)
    (fun h => h2 (by simpa using inv_mem h))


section cls
variable [NeZero n]

theorem eqv_refl (j : Qb →+* Ql p) : equivModBaseGalois d j j := ⟨1, one_mem _, (comp_one j).symm⟩
theorem eqv_symm {j j' : Qb →+* Ql p} (h : equivModBaseGalois d j j') : equivModBaseGalois d j' j := by
  obtain ⟨g, hg, rfl⟩ := h; exact ⟨g⁻¹, inv_mem hg, by rw [comp_mul, mul_inv_cancel, comp_one]⟩
theorem eqv_trans {j j' j'' : Qb →+* Ql p} (h : equivModBaseGalois d j j') (h' : equivModBaseGalois d j' j'') : equivModBaseGalois d j j'' := by
  obtain ⟨g, hg, rfl⟩ := h; obtain ⟨g', hg', rfl⟩ := h'; exact ⟨g * g', mul_mem hg hg', by rw [comp_mul]⟩
theorem eqv_comp (j : Qb →+* Ql p) {g : G} (hg : g ∈ Gal d.L) : equivModBaseGalois d j (j.comp (g : Qb →+* Qb)) := ⟨g, hg, rfl⟩

theorem cosetCard_eq : cosetCard d = 2 * n * d.d₂ := by simp [cosetCard, TopPlaceIndex, Fintype.card_prod]

theorem embeddingsAtPlace_spec {R : Ideal Zb} (hR : R.IsMaximal) (hp : (p : Zb) ∈ R) :
    (∀ j ∈ embeddingsAtPlace d R, PadicHodge.Ind j R) ∧ 2 + cosetCard d ^ 3 ≤ (embeddingsAtPlace d R).card ∧
      ∀ j ∈ embeddingsAtPlace d R, ∀ j' ∈ embeddingsAtPlace d R, ∀ g ∈ Gal d.L, j' = j.comp (g : Qb →+* Qb) → j' = j := by
  unfold embeddingsAtPlace; rw [dif_pos ⟨hR, hp⟩, cosetCard_eq]; exact Classical.choose_spec (d.emb R hR hp)

theorem numberedEmbedding_mem {R : Ideal Zb} (hR : R.IsMaximal) (hp : (p : Zb) ∈ R) (t : Fin (2 + cosetCard d ^ 3)) :
    numberedEmbedding d R t ∈ embeddingsAtPlace d R := by
  unfold numberedEmbedding; rw [dif_pos (embeddingsAtPlace_spec d hR hp).2.1]; exact Finset.coe_mem _

theorem numberedEmbedding_induces {R : Ideal Zb} (hR : R.IsMaximal) (hp : (p : Zb) ∈ R) (t : Fin (2 + cosetCard d ^ 3)) :
    PadicHodge.Ind (numberedEmbedding d R t) R := (embeddingsAtPlace_spec d hR hp).1 _ (numberedEmbedding_mem d hR hp t)

theorem numberedEmbedding_inj {R : Ideal Zb} (hR : R.IsMaximal) (hp : (p : Zb) ∈ R) {t t' : Fin (2 + cosetCard d ^ 3)}
    (h : numberedEmbedding d R t = numberedEmbedding d R t') : t = t' := by
  have hc := (embeddingsAtPlace_spec d hR hp).2.1
  unfold numberedEmbedding at h; rw [dif_pos hc, dif_pos hc] at h
  exact Fin.castLE_injective hc ((embeddingsAtPlace d R).equivFin.symm.injective (Subtype.ext h))

theorem specialEmbedding_unique {s s' : Qb →+* Ql p} (hs : isSpecialEmbedding d s) (hs' : isSpecialEmbedding d s') (h : equivModBaseGalois d s s') : s = s' := by
  obtain ⟨P, ⟨hP, hp, -⟩, t, rfl⟩ := hs
  obtain ⟨P', ⟨hP', hp', -⟩, t', rfl⟩ := hs'
  obtain ⟨g, hg, e⟩ := h
  have hR := orbitRepIdeal_isMaximal_and_mem d.L hP hp; have hR' := orbitRepIdeal_isMaximal_and_mem d.L hP' hp'
  have i1 := numberedEmbedding_induces d hR.1 hR.2 t; have i2 := numberedEmbedding_induces d hR'.1 hR'.2 t'
  have i3 : PadicHodge.Ind (numberedEmbedding d (orbitRepIdeal d.L P') t') (g⁻¹ • orbitRepIdeal d.L P) := by rw [e]; exact LarsenPink.Ind.comp i1 g
  have eR : orbitRepIdeal d.L P' = g⁻¹ • orbitRepIdeal d.L P := ind_unique i2 i3
  have eR' : orbitRepIdeal d.L P = orbitRepIdeal d.L P' := by
    rw [← orbitRepIdeal_idem d.L P, ← orbitRepIdeal_idem d.L P', eR]; exact (orbitRepIdeal_smul (inv_mem hg)).symm
  rw [eR'] at e ⊢
  exact ((embeddingsAtPlace_spec d hR'.1 hR'.2).2.2 _ (numberedEmbedding_mem d hR'.1 hR'.2 _) _ (numberedEmbedding_mem d hR'.1 hR'.2 _) g hg e).symm

theorem rho_spec (j : Qb →+* Ql p) :
    equivModBaseGalois d (embeddingClassRep d j) j ∧ (isSpecialEmbedding d (embeddingClassRep d j) ∨ ¬ ∃ s', isSpecialEmbedding d s' ∧ equivModBaseGalois d s' j) := by
  refine Classical.epsilon_spec (p := fun s => equivModBaseGalois d s j ∧ (isSpecialEmbedding d s ∨ ¬ ∃ s', isSpecialEmbedding d s' ∧ equivModBaseGalois d s' j)) ?_
  by_cases h : ∃ s', isSpecialEmbedding d s' ∧ equivModBaseGalois d s' j
  · obtain ⟨s', h1, h2⟩ := h; exact ⟨s', h2, Or.inl h1⟩
  · exact ⟨j, eqv_refl d j, Or.inr h⟩

theorem rho_congr {j j' : Qb →+* Ql p} (h : equivModBaseGalois d j j') : embeddingClassRep d j = embeddingClassRep d j' := by
  have e : ∀ s, equivModBaseGalois d s j ↔ equivModBaseGalois d s j' :=
    fun s => ⟨fun h1 => eqv_trans d h1 h, fun h1 => eqv_trans d h1 (eqv_symm d h)⟩
  unfold embeddingClassRep; simp only [e]

theorem rho_comp (j : Qb →+* Ql p) {g : G} (hg : g ∈ Gal d.L) : embeddingClassRep d (j.comp (g : Qb →+* Qb)) = embeddingClassRep d j :=
  (rho_congr d (eqv_comp d j hg)).symm

theorem embeddingClassRep_of_special {s : Qb →+* Ql p} (hs : isSpecialEmbedding d s) : embeddingClassRep d s = s := by
  obtain ⟨h1, h2⟩ := rho_spec d s
  rcases h2 with h2 | h2
  · exact specialEmbedding_unique d h2 hs h1
  · exact absurd ⟨s, hs, eqv_refl d s⟩ h2

theorem galoisFactorOfEmbedding_spec (j : Qb →+* Ql p) : galoisFactorOfEmbedding d j ∈ Gal d.L ∧ j = (embeddingClassRep d j).comp (galoisFactorOfEmbedding d j : Qb →+* Qb) := by
  refine Classical.epsilon_spec (p := fun g => g ∈ Gal d.L ∧ j = (embeddingClassRep d j).comp (g : Qb →+* Qb)) ?_
  obtain ⟨g, hg, e⟩ := (rho_spec d j).1; exact ⟨g, hg, e⟩

theorem galoisFactorOfEmbedding_comp₂ (j : Qb →+* Ql p) {g : G} (hg : g ∈ Gal d.L) :
    galoisFactorOfEmbedding d (j.comp (g : Qb →+* Qb)) = galoisFactorOfEmbedding d j * g := by
  have h1 := (galoisFactorOfEmbedding_spec d (j.comp (g : Qb →+* Qb))).2
  have h2 := (galoisFactorOfEmbedding_spec d j).2
  rw [rho_comp d j hg] at h1
  apply comp_inj (embeddingClassRep d j)
  rw [← comp_mul, ← h2, ← h1]

theorem galoisFactorOfEmbedding_eq_one_of_rhoC_eq {j : Qb →+* Ql p} (h : embeddingClassRep d j = j) : galoisFactorOfEmbedding d j = 1 := by
  have h2 := (galoisFactorOfEmbedding_spec d j).2
  apply comp_inj j
  rw [comp_one]; conv_rhs => rw [h2, h]
end cls

end TowerRepresentativeIndex
end SemistableCompatibility
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open scoped Pointwise Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace SemistableCompatibility
namespace CharacterWeightAdmissible
open PolarisedDeformation DeRhamReciprocity DeRhamReciprocity.F MultisetWeightProduct EmbeddingIndexInjective FibreBijectionBound ConjugateEmbeddingLabel TowerRepresentativeIndex

variable {p n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K Y : Fld} {e : ℤ} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)} {b : Prop}
variable (d : St4 ι K Y e μ r b) [NeZero n] (Gn : ℕ)

theorem isRepresentatives_topField : IsCosetRepresentativeSystem d.L d.M'' (productCosetRep d) := cosetRepresentatives_prod (baseField_le_middleField d) (middleField_le_topField d) d.representativesTower d.secondCosetRepresentatives

theorem conj_in {X : Fld} (hX : ∀ {g h : G}, g ∈ Gal (kp d.L) → h ∈ Gal X → g * h * g⁻¹ ∈ Gal X) {g : G}
    (hg : g ∈ Gal X) : cconj⁻¹ * g * cconj ∈ Gal X := by
  have := hX (inv_mem (complexConj_mem_gal_maximalReal d.L)) hg; simpa using this

theorem comp_cc (j : Qb →+* Ql p) (g : G) :
    (j.comp (g : Qb →+* Qb)).comp (cconj : Qb →+* Qb) = (j.comp (cconj : Qb →+* Qb)).comp ((cconj⁻¹ * g * cconj : G) : Qb →+* Qb) := by
  rw [comp_mul, comp_mul, show g * cconj = cconj * (cconj⁻¹ * g * cconj) by group]

theorem apos_comp_of_mem_gal_topField (j : Qb →+* Ql p) {g : G} (hg : g ∈ Gal d.M'') : apos d Gn (j.comp (g : Qb →+* Qb)) = apos d Gn j := by
  have hgL := Gal_anti (base_le_topField d) hg
  unfold apos
  rw [rho_comp d j hgL, galoisFactorOfEmbedding_comp₂ d j hgL, cosetIndexOf_mul (base_le_topField d) (isRepresentatives_topField d) (galoisFactorOfEmbedding_spec d j).1 hg]

theorem thetaPrimePositiveWeight_comp (j : Qb →+* Ql p) {g : G} (hg : g ∈ Gal d.M') : thetaPrimePositiveWeight d Gn (j.comp (g : Qb →+* Qb)) = thetaPrimePositiveWeight d Gn j := by
  have hgL := Gal_anti (base_le_characterField d) hg
  unfold thetaPrimePositiveWeight
  rw [rho_comp d j hgL, galoisFactorOfEmbedding_comp₂ d j hgL, cosetIndexOf_mul (base_le_characterField d) (isRepresentatives_primedField d) (galoisFactorOfEmbedding_spec d j).1 hg]

theorem thetaSecondWeights_comp_of_mem_gal (j : Qb →+* Ql p) {g : G} (hg : g ∈ Gal d.M'') : thetaSecondWeights d Gn (j.comp (g : Qb →+* Qb)) = thetaSecondWeights d Gn j := by
  have hgL := Gal_anti (base_le_topField d) hg
  by_cases hp : embeddingOverChosenPlace d j
  · have hp' : embeddingOverChosenPlace d (j.comp (g : Qb →+* Qb)) := (embeddingOverChosenPlace_comp_of_mem d hgL).2 hp
    simp only [thetaSecondWeights, if_pos hp, if_pos hp', apos_comp_of_mem_gal_topField d Gn j hg]
  · have hp' : ¬ embeddingOverChosenPlace d (j.comp (g : Qb →+* Qb)) := fun h => hp ((embeddingOverChosenPlace_comp_of_mem d hgL).1 h)
    simp only [thetaSecondWeights, if_neg hp, if_neg hp']
    rw [comp_cc, apos_comp_of_mem_gal_topField d Gn _ (conj_in d (conj_mem_gal_topField d) hg)]

theorem thetaPrimeWeights_comp (j : Qb →+* Ql p) {g : G} (hg : g ∈ Gal d.M') : thetaPrimeWeights d Gn (j.comp (g : Qb →+* Qb)) = thetaPrimeWeights d Gn j := by
  have hgL := Gal_anti (base_le_characterField d) hg
  by_cases hp : embeddingOverChosenPlace d j
  · have hp' : embeddingOverChosenPlace d (j.comp (g : Qb →+* Qb)) := (embeddingOverChosenPlace_comp_of_mem d hgL).2 hp
    simp only [thetaPrimeWeights, if_pos hp, if_pos hp', thetaPrimePositiveWeight_comp d Gn j hg]
  · have hp' : ¬ embeddingOverChosenPlace d (j.comp (g : Qb →+* Qb)) := fun h => hp ((embeddingOverChosenPlace_comp_of_mem d hgL).1 h)
    simp only [thetaPrimeWeights, if_neg hp, if_neg hp']
    rw [comp_cc, thetaPrimePositiveWeight_comp d Gn _ (conj_in d (conj_mem_gal_characterField d) hg)]

theorem thetaSecondWeights_admissible : AutomorphyLifting.X.IsConjugateSymmetricWeights d.M'' (thetaSecondWeight d) (fun j => {thetaSecondWeights d Gn j}) := by
  intro τ
  refine ⟨fun g hg => by simp only [thetaSecondWeights_comp_of_mem_gal d Gn τ hg], fun s hs1 hs2 => ?_⟩
  obtain ⟨h1, h2⟩ := out_of d d.fdM.1 (base_le_topField d) hs1 hs2
  have hsc : s * cconj ∈ Gal d.M'' := d.fdM.1.two s hs1 cconj (complexConj_mem_gal_maximalReal _) hs2 (cc_M2 d)
  have hcs : cconj⁻¹ * s ∈ Gal d.M'' :=
    d.fdM.1.two _ (inv_mem (complexConj_mem_gal_maximalReal _)) s hs1 (fun h => cc_M2 d (by simpa using inv_mem h)) hs2
  simp only [Multiset.map_singleton, Multiset.singleton_inj]
  by_cases hp : embeddingOverChosenPlace d τ
  · have hp' : ¬ embeddingOverChosenPlace d (τ.comp (s : Qb →+* Qb)) := fun h => ((embeddingOverChosenPlace_comp_iff_not d h1 h2).1 h) hp
    simp only [thetaSecondWeights, if_pos hp, if_neg hp']
    rw [comp_mul, apos_comp_of_mem_gal_topField d Gn τ hsc]
  · have hp' : embeddingOverChosenPlace d (τ.comp (s : Qb →+* Qb)) := (embeddingOverChosenPlace_comp_iff_not d h1 h2).2 hp
    simp only [thetaSecondWeights, if_neg hp, if_pos hp']
    have : τ.comp (s : Qb →+* Qb) = (τ.comp (cconj : Qb →+* Qb)).comp ((cconj⁻¹ * s : G) : Qb →+* Qb) := by
      rw [comp_mul, mul_inv_cancel_left]
    rw [this, apos_comp_of_mem_gal_topField d Gn _ hcs]; ring

theorem wOk_thetaPrimeWeights : AutomorphyLifting.X.IsConjugateSymmetricWeights d.M' (AutomorphyLifting.E.hf (n * d.c) - e) (fun j => {thetaPrimeWeights d Gn j}) := by
  intro τ
  refine ⟨fun g hg => by simp only [thetaPrimeWeights_comp d Gn τ hg], fun s hs1 hs2 => ?_⟩
  obtain ⟨h1, h2⟩ := out_of d d.fd'.1 (base_le_characterField d) hs1 hs2
  have hsc : s * cconj ∈ Gal d.M' := d.fd'.1.two s hs1 cconj (complexConj_mem_gal_maximalReal _) hs2 (cc_Mc d)
  have hcs : cconj⁻¹ * s ∈ Gal d.M' :=
    d.fd'.1.two _ (inv_mem (complexConj_mem_gal_maximalReal _)) s hs1 (fun h => cc_Mc d (by simpa using inv_mem h)) hs2
  simp only [Multiset.map_singleton, Multiset.singleton_inj]
  by_cases hp : embeddingOverChosenPlace d τ
  · have hp' : ¬ embeddingOverChosenPlace d (τ.comp (s : Qb →+* Qb)) := fun h => ((embeddingOverChosenPlace_comp_iff_not d h1 h2).1 h) hp
    simp only [thetaPrimeWeights, if_pos hp, if_neg hp']
    rw [comp_mul, thetaPrimePositiveWeight_comp d Gn τ hsc]
  · have hp' : embeddingOverChosenPlace d (τ.comp (s : Qb →+* Qb)) := (embeddingOverChosenPlace_comp_iff_not d h1 h2).2 hp
    simp only [thetaPrimeWeights, if_neg hp, if_pos hp']
    have : τ.comp (s : Qb →+* Qb) = (τ.comp (cconj : Qb →+* Qb)).comp ((cconj⁻¹ * s : G) : Qb →+* Qb) := by
      rw [comp_mul, mul_inv_cancel_left]
    rw [this, thetaPrimePositiveWeight_comp d Gn _ hcs]; ring

theorem dfun_comp_of_mem_gal (h : Fin 2) (j : Qb →+* Ql p) {g : G} (hg : g ∈ Gal d.L) :
    dfun d Gn h (j.comp (g : Qb →+* Qb)) = dfun d Gn h j := by
  by_cases hp : embeddingOverChosenPlace d j
  · have hp' : embeddingOverChosenPlace d (j.comp (g : Qb →+* Qb)) := (embeddingOverChosenPlace_comp_of_mem d hg).2 hp
    simp only [dfun, if_pos hp, if_pos hp', rho_comp d j hg]
  · have hp' : ¬ embeddingOverChosenPlace d (j.comp (g : Qb →+* Qb)) := fun h => hp ((embeddingOverChosenPlace_comp_of_mem d hg).1 h)
    simp only [dfun, if_neg hp, if_neg hp']
    rw [comp_cc, rho_comp d _ (conj_in d (conj_mem_gal_baseField d) hg)]

end CharacterWeightAdmissible
end SemistableCompatibility
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open scoped Pointwise Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace SemistableCompatibility
namespace PositiveEmbeddingWeights
open PolarisedDeformation DeRhamReciprocity DeRhamReciprocity.F MultisetWeightProduct EmbeddingIndexInjective FibreBijectionBound ConjugateEmbeddingLabel TowerRepresentativeIndex CharacterWeightAdmissible

theorem swap_fibre {N m : ℕ} (f : Fin N × Fin m → ℤ) (A B : Fin N × Fin m) (hAB : A.1 = B.1) (i : Fin N) :
    Finset.univ.val.map (fun y => f (Equiv.swap A B (i, y))) = Finset.univ.val.map (fun y => f (i, y)) := by
  let τ : Fin m ≃ Fin m := if i = A.1 then Equiv.swap A.2 B.2 else Equiv.refl _
  have key : ∀ y, Equiv.swap A B (i, y) = (i, τ y) := by
    intro y
    by_cases hi : i = A.1
    · have hτ : τ = Equiv.swap A.2 B.2 := if_pos hi
      rw [hτ]
      obtain ⟨a1, a2⟩ := A; obtain ⟨b1, b2⟩ := B
      simp only at hi hAB; subst hi; subst hAB
      by_cases h1 : y = a2
      · subst h1; simp [Equiv.swap_apply_left]
      · by_cases h2 : y = b2
        · subst h2; simp [Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne (by simpa using h1) (by simpa using h2),
            Equiv.swap_apply_of_ne_of_ne h1 h2]
    · have hτ : τ = Equiv.refl _ := if_neg hi
      rw [hτ, Equiv.refl_apply, Equiv.swap_apply_of_ne_of_ne]
      · intro h; exact hi (by rw [← h])
      · intro h; exact hi (by rw [hAB, ← h])
  simp_rw [key]
  exact map_equiv τ (fun y => f (i, y))

variable {p n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K Y : Fld} {e : ℤ} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)} {b : Prop}
variable (d : St4 ι K Y e μ r b) [NeZero n] (Gn : ℕ)

theorem symPowerProductWeights₂_inv (τ : Qb →+* Ql p) {h : G} (hh : h ∈ Gal d.M) :
    symPowerProductWeights₂ 0 d.a d.b' d.k (τ.comp (h : Qb →+* Qb)) = symPowerProductWeights₂ 0 d.a d.b' d.k τ := by
  unfold symPowerProductWeights₂
  congr 1; funext x
  congr 1; apply Finset.sum_congr rfl; intro t _
  rw [((d.wtY t τ).2 h hh).1, ((d.wtY t τ).2 h hh).2]

theorem mu_inv (τ : Qb →+* Ql p) {g : G} (hg : g ∈ Gal d.L) : μ (τ.comp (g : Qb →+* Qb)) = μ τ := (d.weightsAdmissible τ).1 g hg

theorem psi_smul {Q : Ideal Zb} {h : G} (hh : h ∈ Gal d.M) : weightShiftUnderPlace d (h • Q) = weightShiftUnderPlace d Q := by
  have hL : h ∈ Gal d.L := Gal_anti (baseField_le_middleField d) hh
  unfold weightShiftUnderPlace
  by_cases hq : liesOverChosenPlace d.L Q
  · rw [if_pos ((liesOverChosenPlace_smul_of_mem_gal d.fdL.1 hL).2 hq), if_pos hq, placeUnderNumber_smul (baseField_le_middleField d) _ hh]
  · rw [if_neg (fun h' => hq ((liesOverChosenPlace_smul_of_mem_gal d.fdL.1 hL).1 h')), if_neg hq, smul_smul,
      show cconj⁻¹ * h = (cconj⁻¹ * h * cconj) * cconj⁻¹ by group, ← smul_smul,
      placeUnderNumber_smul (baseField_le_middleField d) _ (conj_in d (conj_mem_gal_middleField d) hh)]

theorem map_representativeLabel_eq_map_base (r0 : Qb →+* Ql p) (i : Fin (2 * n)) :
    Finset.univ.val.map (fun y => representativeLabel d Gn r0 (i, y)) = Finset.univ.val.map (fun y => base d Gn r0 (i, y)) := by
  unfold representativeLabel
  split_ifs with h
  · unfold tripleEmbeddingLabel
    split_ifs with h2
    · exact swap_fibre _ _ _ h2.1 i
    · rfl
  · rfl

theorem gridSumEnumeration_spec (hμ : DworkFamily.IsRegularHodgeTate n μ) (r0 : Qb →+* Ql p) :
    Finset.univ.val.map (gridSumEnumeration d Gn r0) = multisetSumset (μ r0) (arithmeticGrid (gridLength d) Gn) := by
  refine Classical.epsilon_spec (p := fun f => Finset.univ.val.map f = multisetSumset (μ r0) (arithmeticGrid (gridLength d) Gn))
    (exists_enum _ ?_)
  rw [sumset_card₂, card_arithmeticGrid, (hμ r0).2, Fintype.card_fin]; rfl

theorem base_fibre (hμ : DworkFamily.IsRegularHodgeTate n μ) (r0 : Qb →+* Ql p) (i : Fin (2 * n)) :
    Finset.univ.val.map (fun y => base d Gn r0 (i, y)) =
      (multisetSumset (μ r0) (grid (gridLength d) Gn (clusterOffset d Gn r0 0) (clusterOffset d Gn r0 1))).map (· + weightShiftUnderPlace d ((d.σM i)⁻¹ • idealOfEmbedding r0)) := by
  have h1 : Finset.univ.val.map (fun y => base d Gn r0 (i, y)) = Finset.univ.val.map
      (fun hq : Fin 2 × Fin (half d) => gridSumEnumeration d Gn r0 hq.2 + clusterOffset d Gn r0 hq.1 + weightShiftUnderPlace d ((d.σM i)⁻¹ • idealOfEmbedding r0)) := by
    simp only [base]
    exact map_equiv (fibrePositionEquiv d) (fun hq => gridSumEnumeration d Gn r0 hq.2 + clusterOffset d Gn r0 hq.1 + weightShiftUnderPlace d ((d.σM i)⁻¹ • idealOfEmbedding r0))
  rw [h1, map_fin2, sumset_grid, ← gridSumEnumeration_spec d Gn hμ r0]
  simp only [Multiset.map_add, Multiset.map_map, Function.comp_def]


theorem left_T2 (k : G) {X : Fld} : ∀ a ∈ Gal d.L, ∀ b ∈ Gal d.L, (k * a)⁻¹ * (k * b) ∈ Gal X → a⁻¹ * b ∈ Gal X := by
  intro a _ b _ h; simpa [mul_assoc] using h
theorem left_T3 (k : G) {X : Fld} : ∀ a ∈ Gal d.L, ∀ b ∈ Gal d.L, a⁻¹ * b ∈ Gal X → (k * a)⁻¹ * (k * b) ∈ Gal X := by
  intro a _ b _ h; simpa [mul_assoc] using h

theorem psi_move {k : G} (hk : k ∈ Gal d.L) (R : Ideal Zb) (i : Fin (2 * n)) :
    weightShiftUnderPlace d ((d.σM i)⁻¹ • k⁻¹ • R) = weightShiftUnderPlace d ((d.σM (cosetIndexOf d.σM (Gal d.M) (k * d.σM i)))⁻¹ • R) := by
  have hs := cosetIndexOf_spec d.representativesTower (mul_mem hk (d.representativesTower.1 i))
  set i' := cosetIndexOf d.σM (Gal d.M) (k * d.σM i)
  rw [show (d.σM i')⁻¹ = ((d.σM i')⁻¹ * (k * d.σM i)) * ((d.σM i)⁻¹ * k⁻¹) by group, mul_smul, psi_smul d hs,
    mul_smul]

theorem pos_fibre (hμ : DworkFamily.IsRegularHodgeTate n μ) {j : Qb →+* Ql p} (hj : embeddingOverChosenPlace d j) (i : Fin (2 * n)) :
    Finset.univ.val.map (fun y => thetaSecondWeights d Gn (j.comp (productCosetRep d (i, y) : Qb →+* Qb))) =
      (multisetSumset (μ j) (grid (gridLength d) Gn (dfun d Gn 0 j) (dfun d Gn 1 j))).map (· + shiftAtPlace d (idealOfEmbedding j) i) := by
  obtain ⟨hk, hjk⟩ := galoisFactorOfEmbedding_spec d j
  have hx : ∀ x, thetaSecondWeights d Gn (j.comp (productCosetRep d x : Qb →+* Qb)) =
      representativeLabel d Gn (embeddingClassRep d j) (cosetIndexOf (productCosetRep d) (Gal d.M'') (galoisFactorOfEmbedding d j * productCosetRep d x)) := by
    intro x
    have hxL : productCosetRep d x ∈ Gal d.L := (isRepresentatives_topField d).1 x
    have hp : embeddingOverChosenPlace d (j.comp (productCosetRep d x : Qb →+* Qb)) := (embeddingOverChosenPlace_comp_of_mem d hxL).2 hj
    simp only [thetaSecondWeights, if_pos hp, apos, rho_comp d j hxL, galoisFactorOfEmbedding_comp₂ d j hxL]
  simp_rw [hx]
  rw [map_fibre (baseField_le_middleField d) (middleField_le_topField d) d.representativesTower d.secondCosetRepresentatives (fun a => galoisFactorOfEmbedding d j * a) (fun a ha => mul_mem hk ha)
    (left_T2 d _) (left_T3 d _) (representativeLabel d Gn (embeddingClassRep d j)) i, map_representativeLabel_eq_map_base, base_fibre d Gn hμ]
  have hμ' : μ j = μ (embeddingClassRep d j) := by
    have := mu_inv d (embeddingClassRep d j) hk; rw [← hjk] at this; exact this
  have hd : ∀ h, dfun d Gn h j = clusterOffset d Gn (embeddingClassRep d j) h := fun h => by simp only [dfun, if_pos hj]
  have hI : idealOfEmbedding j = (galoisFactorOfEmbedding d j)⁻¹ • idealOfEmbedding (embeddingClassRep d j) := by
    have := idealOfEmbedding_comp (embeddingClassRep d j) (galoisFactorOfEmbedding d j); rw [← hjk] at this; exact this
  rw [hμ', hd 0, hd 1, shiftAtPlace, hI, psi_move d hk]

theorem shiftedGridEnumeration_spec (r0 : Qb →+* Ql p) :
    Finset.univ.val.map (shiftedGridEnumeration d Gn r0) = multisetSumset (shiftedSymmetricProductWeights d r0) (arithmeticGrid (gridLength d) Gn) := by
  refine Classical.epsilon_spec (p := fun f => Finset.univ.val.map f = multisetSumset (shiftedSymmetricProductWeights d r0) (arithmeticGrid (gridLength d) Gn))
    (exists_enum _ ?_)
  have hD : Multiset.card (Finset.univ : Finset (∀ t, Fin (d.k t + 1))).val = d.D := by
    rw [Finset.card_val, Finset.card_univ, ← Fintype.card_congr d.eZ, Fintype.card_fin]
  rw [sumset_card₂, card_arithmeticGrid, Fintype.card_fin, shiftedSymmetricProductWeights, Multiset.card_sum]
  simp only [Multiset.card_map, symPowerProductWeights₂, hD, Finset.card_univ, Fintype.card_fin, Finset.sum_const, smul_eq_mul]
  unfold halfCosetCount; ring

theorem zpart_eq {j : Qb →+* Ql p} {k : G} (hk : k ∈ Gal d.L) (hjk : j = (embeddingClassRep d j).comp (k : Qb →+* Qb)) :
    shiftedSymmetricProductWeights d (embeddingClassRep d j) = ∑ i, (symPowerProductWeights₂ 0 d.a d.b' d.k (j.comp (d.σM i : Qb →+* Qb))).map (· + shiftAtPlace d (idealOfEmbedding j) i) := by
  have hbij := perm_bij (baseField_le_middleField d) d.representativesTower (fun a => k * a) (fun a ha => mul_mem hk ha) (left_T2 d k)
  unfold shiftedSymmetricProductWeights
  rw [← hbij.sum_comp]
  apply Finset.sum_congr rfl; intro i _
  have hs := cosetIndexOf_spec d.representativesTower (mul_mem hk (d.representativesTower.1 i))
  have hI : idealOfEmbedding j = k⁻¹ • idealOfEmbedding (embeddingClassRep d j) := by
    have := idealOfEmbedding_comp (embeddingClassRep d j) k; rw [← hjk] at this; exact this
  have hZ : symPowerProductWeights₂ 0 d.a d.b' d.k (j.comp (d.σM i : Qb →+* Qb)) =
      symPowerProductWeights₂ 0 d.a d.b' d.k ((embeddingClassRep d j).comp (d.σM (cosetIndexOf d.σM (Gal d.M) (k * d.σM i)) : Qb →+* Qb)) := by
    conv_rhs => rw [← symPowerProductWeights₂_inv d _ hs, comp_mul, show d.σM (cosetIndexOf d.σM (Gal d.M) (k * d.σM i)) *
      ((d.σM (cosetIndexOf d.σM (Gal d.M) (k * d.σM i)))⁻¹ * (k * d.σM i)) = k * d.σM i by group, ← comp_mul, ← hjk]
  rw [hZ, shiftAtPlace, hI, psi_move d hk]

theorem pos_nu {j : Qb →+* Ql p} (hj : embeddingOverChosenPlace d j) :
    inducedThetaPrimeWeights d Gn j = multisetSumset (∑ i, (symPowerProductWeights₂ 0 d.a d.b' d.k (j.comp (d.σM i : Qb →+* Qb))).map (· + shiftAtPlace d (idealOfEmbedding j) i))
      (grid (gridLength d) Gn (dfun d Gn 0 j) (dfun d Gn 1 j)) := by
  obtain ⟨hk, hjk⟩ := galoisFactorOfEmbedding_spec d j
  have hx : ∀ z, thetaPrimeWeights d Gn (j.comp (d.σ' z : Qb →+* Qb)) =
      thetaPrimeLabel d Gn (embeddingClassRep d j) (cosetIndexOf d.σ' (Gal d.M') (galoisFactorOfEmbedding d j * d.σ' z)) := by
    intro z
    have hzL : d.σ' z ∈ Gal d.L := (isRepresentatives_primedField d).1 z
    have hp : embeddingOverChosenPlace d (j.comp (d.σ' z : Qb →+* Qb)) := (embeddingOverChosenPlace_comp_of_mem d hzL).2 hj
    simp only [thetaPrimeWeights, if_pos hp, thetaPrimePositiveWeight, rho_comp d j hzL, galoisFactorOfEmbedding_comp₂ d j hzL]
  unfold inducedThetaPrimeWeights
  simp_rw [hx]
  rw [map_perm (base_le_characterField d) (isRepresentatives_primedField d) (fun a => galoisFactorOfEmbedding d j * a) (fun a ha => mul_mem hk ha) (left_T2 d _)]
  have h1 : Finset.univ.val.map (thetaPrimeLabel d Gn (embeddingClassRep d j)) = Finset.univ.val.map
      (fun hq : Fin 2 × Fin (halfCosetCount d) => shiftedGridEnumeration d Gn (embeddingClassRep d j) hq.2 + clusterOffset d Gn (embeddingClassRep d j) hq.1) := by
    exact map_equiv (primedFieldPositionEquiv d) (fun hq => shiftedGridEnumeration d Gn (embeddingClassRep d j) hq.2 + clusterOffset d Gn (embeddingClassRep d j) hq.1)
  have hd : ∀ h, dfun d Gn h j = clusterOffset d Gn (embeddingClassRep d j) h := fun h => by simp only [dfun, if_pos hj]
  rw [h1, map_fin2, hd 0, hd 1, ← zpart_eq d hk hjk, sumset_grid, ← shiftedGridEnumeration_spec d Gn]
  simp only [Multiset.map_map, Function.comp_def]

end PositiveEmbeddingWeights
end SemistableCompatibility
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open scoped Pointwise Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace SemistableCompatibility
namespace NegativeEmbeddingWeights
open PolarisedDeformation DeRhamReciprocity DeRhamReciprocity.F MultisetWeightProduct EmbeddingIndexInjective FibreBijectionBound ConjugateEmbeddingLabel TowerRepresentativeIndex CharacterWeightAdmissible PositiveEmbeddingWeights

theorem pair_eq {x y u v : ℤ} (h : x ::ₘ {y} = u ::ₘ {v}) : (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  rcases Multiset.cons_eq_cons.1 h with ⟨h1, h2⟩ | ⟨-, cs, h1, h2⟩
  · exact Or.inl ⟨h1, Multiset.singleton_inj.1 h2⟩
  · have hc : cs = 0 := by
      have h3 := congrArg Multiset.card h1
      rw [Multiset.card_singleton, Multiset.card_cons] at h3
      exact Multiset.card_eq_zero.1 (by omega)
    subst hc
    rw [Multiset.cons_zero] at h1 h2
    exact Or.inr ⟨(Multiset.singleton_inj.1 h2).symm, Multiset.singleton_inj.1 h1⟩

variable {p n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K Y : Fld} {e : ℤ} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)} {b : Prop}
variable (d : St4 ι K Y e μ r b) [NeZero n] (Gn : ℕ)

theorem cc_out : cconj⁻¹ ∈ Gal (kp d.L) ∧ cconj⁻¹ ∉ Gal d.L :=
  ⟨inv_mem (complexConj_mem_gal_maximalReal _), fun h => cc_L d (by simpa using inv_mem h)⟩
theorem complexConj_inv_mem_and_notMem_topField : cconj⁻¹ ∈ Gal (kp d.M'') ∧ cconj⁻¹ ∉ Gal d.M'' :=
  ⟨inv_mem (complexConj_mem_gal_maximalReal _), fun h => cc_M2 d (by simpa using inv_mem h)⟩

theorem z_conj (τ : Qb →+* Ql p) {s : G} (hs1 : s ∈ Gal (kp d.M'')) (hs2 : s ∉ Gal d.M'') :
    symPowerProductWeights₂ 0 d.a d.b' d.k (τ.comp (s : Qb →+* Qb)) = symPowerProductWeights₂ 0 d.a d.b' d.k τ := by
  refine symPowerProductWeights₂_swap _ _ _ _ _ fun t => ?_
  have h := ((d.weightAux t) τ).2 s hs1 hs2
  have hw := (d.wtY t τ).1
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton] at h
  rw [show d.w t - d.a t τ = d.b' t τ by omega, show d.w t - d.b' t τ = d.a t τ by omega] at h
  rcases pair_eq h with h | h
  · exact Or.inr h
  · exact Or.inl h

theorem psi_neg {Q : Ideal Zb} (hQ : Q.IsMaximal) (hp : (p : Zb) ∈ Q) (hn : ¬ liesOverChosenPlace d.L Q) :
    weightShiftUnderPlace d Q = thetaSecondWeight d - e - weightShiftUnderPlace d (cconj⁻¹ • Q) := by
  have h3 := smul_isMaximal_and_prime_mem hQ hp cconj⁻¹
  have hpos : liesOverChosenPlace d.L (cconj⁻¹ • Q) :=
    (liesOverChosenPlace_smul_iff_not d.fdL.1 (spl_all d hQ hp) (spl_all d h3.1 h3.2) (cc_out d).1 (cc_out d).2).2 hn
  unfold weightShiftUnderPlace; rw [if_neg hn, if_pos hpos]

include d in
theorem mu_conj (j : Qb →+* Ql p) : μ j = (μ (j.comp (cconj : Qb →+* Qb))).map (e - ·) := by
  have h : μ (j.comp (cconj : Qb →+* Qb)) = (μ j).map (e - ·) := (d.weightsAdmissible j).2 cconj (complexConj_mem_gal_maximalReal d.L) (cc_L d)
  rw [h, Multiset.map_map]
  conv_lhs => rw [← Multiset.map_id (μ j)]
  congr 1; funext v; simp


theorem neg_T1 (k1 : G) (hk1 : k1 ∈ Gal d.L) : ∀ a ∈ Gal d.L, k1 * (cconj⁻¹ * a * cconj) ∈ Gal d.L :=
  fun a ha => mul_mem hk1 (conj_in d (conj_mem_gal_baseField d) ha)
theorem neg_T2 {X : Fld} (hX : ∀ {g h : G}, g ∈ Gal (kp d.L) → h ∈ Gal X → g * h * g⁻¹ ∈ Gal X) (k1 : G) :
    ∀ a ∈ Gal d.L, ∀ b ∈ Gal d.L, (k1 * (cconj⁻¹ * a * cconj))⁻¹ * (k1 * (cconj⁻¹ * b * cconj)) ∈ Gal X →
      a⁻¹ * b ∈ Gal X := by
  intro a _ b _ h
  have := hX (complexConj_mem_gal_maximalReal d.L) h
  convert this using 1; group
theorem neg_T3 {X : Fld} (hX : ∀ {g h : G}, g ∈ Gal (kp d.L) → h ∈ Gal X → g * h * g⁻¹ ∈ Gal X) (k1 : G) :
    ∀ a ∈ Gal d.L, ∀ b ∈ Gal d.L, a⁻¹ * b ∈ Gal X →
      (k1 * (cconj⁻¹ * a * cconj))⁻¹ * (k1 * (cconj⁻¹ * b * cconj)) ∈ Gal X := by
  intro a _ b _ h
  have := hX (inv_mem (complexConj_mem_gal_maximalReal d.L)) h
  convert this using 1; group

theorem neg_fibre (hμ : DworkFamily.IsRegularHodgeTate n μ) {j : Qb →+* Ql p} (hj : ¬ embeddingOverChosenPlace d j) (i : Fin (2 * n)) :
    Finset.univ.val.map (fun y => thetaSecondWeights d Gn (j.comp (productCosetRep d (i, y) : Qb →+* Qb))) =
      (multisetSumset (μ j) (grid (gridLength d) Gn (dfun d Gn 0 j) (dfun d Gn 1 j))).map (· + shiftAtPlace d (idealOfEmbedding j) i) := by
  have hp' : embeddingOverChosenPlace d (j.comp (cconj : Qb →+* Qb)) := (embeddingOverChosenPlace_comp_iff_not d (complexConj_mem_gal_maximalReal _) (cc_L d)).2 hj
  obtain ⟨hk, hjk⟩ := galoisFactorOfEmbedding_spec d (j.comp (cconj : Qb →+* Qb))
  have hx : ∀ x, thetaSecondWeights d Gn (j.comp (productCosetRep d x : Qb →+* Qb)) = thetaSecondWeight d - representativeLabel d Gn (embeddingClassRep d (j.comp (cconj : Qb →+* Qb)))
      (cosetIndexOf (productCosetRep d) (Gal d.M'') (galoisFactorOfEmbedding d (j.comp (cconj : Qb →+* Qb)) * (cconj⁻¹ * productCosetRep d x * cconj))) := by
    intro x
    have hxL : productCosetRep d x ∈ Gal d.L := (isRepresentatives_topField d).1 x
    have hn : ¬ embeddingOverChosenPlace d (j.comp (productCosetRep d x : Qb →+* Qb)) := fun h => hj ((embeddingOverChosenPlace_comp_of_mem d hxL).1 h)
    have hg : cconj⁻¹ * productCosetRep d x * cconj ∈ Gal d.L := conj_in d (conj_mem_gal_baseField d) hxL
    simp only [thetaSecondWeights, if_neg hn, apos]
    rw [comp_cc, rho_comp d _ hg, galoisFactorOfEmbedding_comp₂ d _ hg]
  simp_rw [hx]
  set k1 := galoisFactorOfEmbedding d (j.comp (cconj : Qb →+* Qb))
  set r1 := embeddingClassRep d (j.comp (cconj : Qb →+* Qb))
  have e1 : Finset.univ.val.map (fun y : Fin d.d₂ => thetaSecondWeight d - representativeLabel d Gn r1
      (cosetIndexOf (productCosetRep d) (Gal d.M'') (k1 * (cconj⁻¹ * productCosetRep d (i, y) * cconj)))) =
      (Finset.univ.val.map (fun y => representativeLabel d Gn r1
      (cosetIndexOf (productCosetRep d) (Gal d.M'') (k1 * (cconj⁻¹ * productCosetRep d (i, y) * cconj))))).map (fun v => thetaSecondWeight d - v) := by
    rw [Multiset.map_map]; rfl
  rw [e1, map_fibre (baseField_le_middleField d) (middleField_le_topField d) d.representativesTower d.secondCosetRepresentatives (fun a => k1 * (cconj⁻¹ * a * cconj)) (neg_T1 d k1 hk)
    (neg_T2 d (conj_mem_gal_topField d) k1) (neg_T3 d (conj_mem_gal_middleField d) k1) (representativeLabel d Gn r1) i, map_representativeLabel_eq_map_base, base_fibre d Gn hμ]
  have hμj : μ j = (μ r1).map (e - ·) := by
    rw [mu_conj d j]; congr 1
    have := mu_inv d r1 hk; rw [← hjk] at this; exact this
  have hd : ∀ h, dfun d Gn h j = -clusterOffset d Gn r1 h - (((gridLength d - 1) * Gn : ℕ) : ℤ) := fun h => by
    simp only [dfun, if_neg hj]; rfl
  have hQ := idealOfEmbedding_isMaximal_and_mem j
  have hQ' := smul_isMaximal_and_prime_mem hQ.1 hQ.2 (d.σM i)⁻¹
  have hn' : ¬ liesOverChosenPlace d.L ((d.σM i)⁻¹ • idealOfEmbedding j) :=
    fun h => hj ((liesOverChosenPlace_smul_of_mem_gal d.fdL.1 (inv_mem (d.representativesTower.1 i))).1 h)
  have hI1 : idealOfEmbedding r1 = k1 • cconj⁻¹ • idealOfEmbedding j := by
    have h1 := idealOfEmbedding_comp r1 k1; rw [← hjk, idealOfEmbedding_comp] at h1
    rw [h1, smul_inv_smul]
  have hs := cosetIndexOf_spec d.representativesTower (neg_T1 d k1 hk _ (d.representativesTower.1 i))
  set i' := cosetIndexOf d.σM (Gal d.M) (k1 * (cconj⁻¹ * d.σM i * cconj))
  have key : ∀ X : Ideal Zb, weightShiftUnderPlace d ((cconj⁻¹ * (d.σM i)⁻¹) • X) = weightShiftUnderPlace d ((d.σM i')⁻¹ • k1 • cconj⁻¹ • X) := by
    intro X
    rw [smul_smul, smul_smul, show (d.σM i')⁻¹ * k1 * cconj⁻¹ = ((d.σM i')⁻¹ * (k1 * (cconj⁻¹ * d.σM i * cconj))) *
      (cconj⁻¹ * (d.σM i)⁻¹) by group, mul_smul ((d.σM i')⁻¹ * (k1 * (cconj⁻¹ * d.σM i * cconj))), psi_smul d hs]
  have hu : shiftAtPlace d (idealOfEmbedding j) i = thetaSecondWeight d - e - weightShiftUnderPlace d ((d.σM i')⁻¹ • idealOfEmbedding r1) := by
    rw [shiftAtPlace, psi_neg d hQ'.1 hQ'.2 hn', hI1, smul_smul, key]
  rw [hμj, hd 0, hd 1, hu, ← grid_neg]
  have e2 : (grid (gridLength d) Gn (clusterOffset d Gn r1 0) (clusterOffset d Gn r1 1)).map (fun v => -v) =
      (grid (gridLength d) Gn (clusterOffset d Gn r1 0) (clusterOffset d Gn r1 1)).map (0 - ·) := by
    congr 1; funext v; ring
  rw [e2, ← map_sub_sumset]
  simp only [Multiset.map_map, Function.comp_def]
  congr 1; funext v; ring


theorem map_labc_univ_eq_sumM_grid (r0 : Qb →+* Ql p) :
    Finset.univ.val.map (thetaPrimeLabel d Gn r0) = multisetSumset (shiftedSymmetricProductWeights d r0) (grid (gridLength d) Gn (clusterOffset d Gn r0 0) (clusterOffset d Gn r0 1)) := by
  have h1 : Finset.univ.val.map (thetaPrimeLabel d Gn r0) = Finset.univ.val.map
      (fun hq : Fin 2 × Fin (halfCosetCount d) => shiftedGridEnumeration d Gn r0 hq.2 + clusterOffset d Gn r0 hq.1) :=
    map_equiv (primedFieldPositionEquiv d) (fun hq => shiftedGridEnumeration d Gn r0 hq.2 + clusterOffset d Gn r0 hq.1)
  rw [h1, map_fin2, sumset_grid, ← shiftedGridEnumeration_spec d Gn]
  simp only [Multiset.map_map, Function.comp_def]

theorem multiset_map_finset_sum₄ {ι' : Type} (s : Finset ι') (X : ι' → Multiset ℤ) (f : ℤ → ℤ) :
    (∑ i ∈ s, X i).map f = ∑ i ∈ s, (X i).map f :=
  map_sum (Multiset.mapAddMonoidHom f) X s

theorem neg_nu {j : Qb →+* Ql p} (hj : ¬ embeddingOverChosenPlace d j) :
    inducedThetaPrimeWeights d Gn j = multisetSumset (∑ i, (symPowerProductWeights₂ 0 d.a d.b' d.k (j.comp (d.σM i : Qb →+* Qb))).map (· + shiftAtPlace d (idealOfEmbedding j) i))
      (grid (gridLength d) Gn (dfun d Gn 0 j) (dfun d Gn 1 j)) := by
  have hp' : embeddingOverChosenPlace d (j.comp (cconj : Qb →+* Qb)) := (embeddingOverChosenPlace_comp_iff_not d (complexConj_mem_gal_maximalReal _) (cc_L d)).2 hj
  obtain ⟨hk, hjk⟩ := galoisFactorOfEmbedding_spec d (j.comp (cconj : Qb →+* Qb))
  have hx : ∀ z, thetaPrimeWeights d Gn (j.comp (d.σ' z : Qb →+* Qb)) = (AutomorphyLifting.E.hf (n * d.c) - e) -
      thetaPrimeLabel d Gn (embeddingClassRep d (j.comp (cconj : Qb →+* Qb)))
        (cosetIndexOf d.σ' (Gal d.M') (galoisFactorOfEmbedding d (j.comp (cconj : Qb →+* Qb)) * (cconj⁻¹ * d.σ' z * cconj))) := by
    intro z
    have hzL : d.σ' z ∈ Gal d.L := (isRepresentatives_primedField d).1 z
    have hn : ¬ embeddingOverChosenPlace d (j.comp (d.σ' z : Qb →+* Qb)) := fun h => hj ((embeddingOverChosenPlace_comp_of_mem d hzL).1 h)
    have hg : cconj⁻¹ * d.σ' z * cconj ∈ Gal d.L := conj_in d (conj_mem_gal_baseField d) hzL
    simp only [thetaPrimeWeights, if_neg hn, thetaPrimePositiveWeight]
    rw [comp_cc, rho_comp d _ hg, galoisFactorOfEmbedding_comp₂ d _ hg]
  unfold inducedThetaPrimeWeights
  simp_rw [hx]
  set k1 := galoisFactorOfEmbedding d (j.comp (cconj : Qb →+* Qb))
  set r1 := embeddingClassRep d (j.comp (cconj : Qb →+* Qb))
  have e1 : Finset.univ.val.map (fun z : Fin d.c => (AutomorphyLifting.E.hf (n * d.c) - e) - thetaPrimeLabel d Gn r1
      (cosetIndexOf d.σ' (Gal d.M') (k1 * (cconj⁻¹ * d.σ' z * cconj)))) =
      (Finset.univ.val.map (fun z => thetaPrimeLabel d Gn r1 (cosetIndexOf d.σ' (Gal d.M') (k1 * (cconj⁻¹ * d.σ' z * cconj))))).map
        (fun v => (AutomorphyLifting.E.hf (n * d.c) - e) + 0 - v) := by
    rw [Multiset.map_map]; congr 1; funext z; simp
  rw [e1, map_perm (base_le_characterField d) (isRepresentatives_primedField d) (fun a => k1 * (cconj⁻¹ * a * cconj)) (neg_T1 d k1 hk)
    (neg_T2 d (conj_mem_gal_characterField d) k1) (thetaPrimeLabel d Gn r1), map_labc_univ_eq_sumM_grid, zpart_eq d hk hjk, map_sub_sumset]
  have hd : ∀ h, dfun d Gn h j = -clusterOffset d Gn r1 h - (((gridLength d - 1) * Gn : ℕ) : ℤ) := fun h => by
    simp only [dfun, if_neg hj]; rfl
  have e2 : (grid (gridLength d) Gn (clusterOffset d Gn r1 0) (clusterOffset d Gn r1 1)).map (0 - ·) =
      grid (gridLength d) Gn (dfun d Gn 0 j) (dfun d Gn 1 j) := by
    rw [hd 0, hd 1, ← grid_neg]; congr 1; funext v; ring
  rw [e2]
  congr 1
  have hbij := perm_bij (baseField_le_middleField d) d.representativesTower (fun a => cconj⁻¹ * a * cconj) (fun a ha => conj_in d (conj_mem_gal_baseField d) ha)
    (by intro a _ b _ h; have := conj_mem_gal_middleField d (complexConj_mem_gal_maximalReal d.L) h; convert this using 1; group)
  rw [multiset_map_finset_sum₄, ← hbij.sum_comp]
  apply Finset.sum_congr rfl; intro i _
  have hs := cosetIndexOf_spec d.representativesTower (conj_in d (conj_mem_gal_baseField d) (d.representativesTower.1 i))
  set i' := cosetIndexOf d.σM (Gal d.M) (cconj⁻¹ * d.σM i * cconj)
  have hZ : symPowerProductWeights₂ 0 d.a d.b' d.k (j.comp (d.σM i : Qb →+* Qb)) =
      symPowerProductWeights₂ 0 d.a d.b' d.k ((j.comp (cconj : Qb →+* Qb)).comp (d.σM i' : Qb →+* Qb)) := by
    have e3 : j.comp (d.σM i : Qb →+* Qb) = ((((j.comp (cconj : Qb →+* Qb)).comp (d.σM i' : Qb →+* Qb)).comp
        (((d.σM i')⁻¹ * (cconj⁻¹ * d.σM i * cconj) : G) : Qb →+* Qb)).comp (cconj⁻¹ : G)) := by
      rw [comp_mul, comp_mul, comp_mul]; congr 2; group
    rw [e3, z_conj d _ (complexConj_inv_mem_and_notMem_topField d).1 (complexConj_inv_mem_and_notMem_topField d).2, symPowerProductWeights₂_inv d _ hs]
  have hQ := idealOfEmbedding_isMaximal_and_mem j
  have hQ' := smul_isMaximal_and_prime_mem hQ.1 hQ.2 (d.σM i)⁻¹
  have hn' : ¬ liesOverChosenPlace d.L ((d.σM i)⁻¹ • idealOfEmbedding j) :=
    fun h => hj ((liesOverChosenPlace_smul_of_mem_gal d.fdL.1 (inv_mem (d.representativesTower.1 i))).1 h)
  have hu : shiftAtPlace d (idealOfEmbedding j) i = thetaSecondWeight d - e - shiftAtPlace d (idealOfEmbedding (j.comp (cconj : Qb →+* Qb))) i' := by
    rw [shiftAtPlace, shiftAtPlace, psi_neg d hQ'.1 hQ'.2 hn', idealOfEmbedding_comp, smul_smul, smul_smul,
      show (d.σM i')⁻¹ * cconj⁻¹ = ((d.σM i')⁻¹ * (cconj⁻¹ * d.σM i * cconj)) * (cconj⁻¹ * (d.σM i)⁻¹) by group,
      mul_smul ((d.σM i')⁻¹ * (cconj⁻¹ * d.σM i * cconj)), psi_smul d hs]
  rw [← hZ, hu, Multiset.map_map]
  have hrefl := symPowerProductWeights₂_refl d.a d.b' d.k d.w (j.comp (d.σM i : Qb →+* Qb)) (fun t => (d.wtY t _).1)
  conv_rhs => rw [← hrefl, Multiset.map_map]
  congr 1; funext v; simp only [Function.comp_apply, thetaSecondWeight]; ring

end NegativeEmbeddingWeights
end SemistableCompatibility
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open scoped Pointwise Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace SemistableCompatibility
namespace MultisetSumWeights
open PolarisedDeformation DeRhamReciprocity DeRhamReciprocity.F MultisetWeightProduct EmbeddingIndexInjective FibreBijectionBound ConjugateEmbeddingLabel TowerRepresentativeIndex CharacterWeightAdmissible PositiveEmbeddingWeights NegativeEmbeddingWeights

theorem sumset_univ_map {Y : Type} [Fintype Y] (l : Y → ℤ) (Z : Multiset ℤ) :
    multisetSumset (Finset.univ.val.map l) Z = ∑ y, Z.map (l y + ·) := by
  simp only [multisetSumset, Multiset.bind_map, Finset.sum_eq_multiset_sum]
  rfl

theorem sumset_sum_right {ι' : Type} (S : Finset ι') (s : Multiset ℤ) (X : ι' → Multiset ℤ) :
    multisetSumset s (∑ i ∈ S, X i) = ∑ i ∈ S, multisetSumset s (X i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [multisetSumset]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, sumset_add_right, ih]

theorem symPowerProductWeights₂_shift {p s : ℕ} [Fact p.Prime] (f : (Qb →+* Ql p) → ℤ) (a b : Fin s → (Qb →+* Ql p) → ℤ)
    (k : Fin s → ℕ) (τ : Qb →+* Ql p) : symPowerProductWeights₂ f a b k τ = (symPowerProductWeights₂ 0 a b k τ).map (f τ + ·) := by
  unfold symPowerProductWeights₂; rw [Multiset.map_map]; congr 1; funext x; simp

variable {p n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K Y : Fld} {e : ℤ} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)} {b : Prop}
variable (d : St4 ι K Y e μ r b) [NeZero n] (Gn : ℕ)

theorem fibre_all (hμ : DworkFamily.IsRegularHodgeTate n μ) (j : Qb →+* Ql p) (i : Fin (2 * n)) :
    Finset.univ.val.map (fun y => thetaSecondWeights d Gn (j.comp (productCosetRep d (i, y) : Qb →+* Qb))) =
      (multisetSumset (μ j) (grid (gridLength d) Gn (dfun d Gn 0 j) (dfun d Gn 1 j))).map (· + shiftAtPlace d (idealOfEmbedding j) i) := by
  by_cases hj : embeddingOverChosenPlace d j
  · exact pos_fibre d Gn hμ hj i
  · exact neg_fibre d Gn hμ hj i

theorem nu_all (j : Qb →+* Ql p) :
    inducedThetaPrimeWeights d Gn j = multisetSumset (∑ i, (symPowerProductWeights₂ 0 d.a d.b' d.k (j.comp (d.σM i : Qb →+* Qb))).map (· + shiftAtPlace d (idealOfEmbedding j) i))
      (grid (gridLength d) Gn (dfun d Gn 0 j) (dfun d Gn 1 j)) := by
  by_cases hj : embeddingOverChosenPlace d j
  · exact pos_nu d Gn hj
  · exact neg_nu d Gn hj

theorem wt_eq (hμ : DworkFamily.IsRegularHodgeTate n μ) (j : Qb →+* Ql p) :
    multisetSumset (μ j) (inducedThetaPrimeWeights d Gn j) = inducedWeights (productCosetRepresentatives d.σM d.σ₂) (symPowerProductWeights₂ (thetaSecondWeights d Gn) d.a d.b' d.k) j := by
  unfold inducedWeights
  simp only [symPowerProductWeights₂_shift (thetaSecondWeights d Gn)]
  rw [Fintype.sum_prod_type]
  have hZ : ∀ i y, symPowerProductWeights₂ 0 d.a d.b' d.k (j.comp (productCosetRepresentatives d.σM d.σ₂ (i, y) : Qb →+* Qb)) =
      symPowerProductWeights₂ 0 d.a d.b' d.k (j.comp (d.σM i : Qb →+* Qb)) := by
    intro i y
    rw [show productCosetRepresentatives d.σM d.σ₂ (i, y) = d.σM i * d.σ₂ y from rfl, ← comp_mul, symPowerProductWeights₂_inv d _ (d.secondCosetRepresentatives.1 y)]
  simp only [hZ]
  have hf : ∀ i, ∑ y, (symPowerProductWeights₂ 0 d.a d.b' d.k (j.comp (d.σM i : Qb →+* Qb))).map
      (thetaSecondWeights d Gn (j.comp (productCosetRepresentatives d.σM d.σ₂ (i, y) : Qb →+* Qb)) + ·) =
      (multisetSumset (multisetSumset (μ j) (grid (gridLength d) Gn (dfun d Gn 0 j) (dfun d Gn 1 j)))
        (symPowerProductWeights₂ 0 d.a d.b' d.k (j.comp (d.σM i : Qb →+* Qb)))).map (· + shiftAtPlace d (idealOfEmbedding j) i) := by
    intro i
    rw [← sumset_univ_map, fibre_all d Gn hμ j i, sumset_map_add_left₂]
  simp only [hf]
  rw [nu_all, sumset_sum_left, sumset_sum_right]
  apply Finset.sum_congr rfl; intro i _
  rw [sumset_map_add_left₂, sumset_map_add_right, PolarisedDeformation.ke.multisetSumset_comm₃ (symPowerProductWeights₂ 0 _ _ _ _), PolarisedDeformation.ke.multisetSumset_assoc]

end MultisetSumWeights
end SemistableCompatibility
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open scoped Pointwise Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace SemistableCompatibility
namespace GridWeightNodup
open PolarisedDeformation DeRhamReciprocity DeRhamReciprocity.F MultisetWeightProduct EmbeddingIndexInjective FibreBijectionBound ConjugateEmbeddingLabel TowerRepresentativeIndex CharacterWeightAdmissible PositiveEmbeddingWeights NegativeEmbeddingWeights MultisetSumWeights

variable {p n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K Y : Fld} {e : ℤ} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)} {b : Prop}
variable (d : St4 ι K Y e μ r b) [NeZero n] (Gn : ℕ)

theorem exists_weight_bound : ∃ B : ℤ, ∀ j, (∀ v ∈ μ j, |v| ≤ B) ∧ ∀ v ∈ symPowerProductWeights₂ 0 d.a d.b' d.k j, |v| ≤ B := by
  have : FiniteDimensional ℚ d.M'' := d.fdM.1.fd
  obtain ⟨B1, h1⟩ := bound_of d.M'' μ (fun j g hg => mu_inv d j (Gal_anti (base_le_topField d) hg))
  obtain ⟨B2, h2⟩ := bound_of d.M'' (symPowerProductWeights₂ 0 d.a d.b' d.k) (fun j g hg => symPowerProductWeights₂_inv d j (Gal_anti (middleField_le_topField d) hg))
  exact ⟨max B1 B2, fun j => ⟨fun v hv => (h1 j v hv).trans (le_max_left _ _),
    fun v hv => (h2 j v hv).trans (le_max_right _ _)⟩⟩

theorem abs_weight_le_bound (j : Qb →+* Ql p) : (∀ v ∈ μ j, |v| ≤ |weightMultisetBound d|) ∧ ∀ v ∈ symPowerProductWeights₂ 0 d.a d.b' d.k j, |v| ≤ |weightMultisetBound d| := by
  have h := Classical.epsilon_spec (p := fun B : ℤ => ∀ j, (∀ v ∈ μ j, |v| ≤ B) ∧
    ∀ v ∈ symPowerProductWeights₂ 0 d.a d.b' d.k j, |v| ≤ B) (exists_weight_bound d) j
  exact ⟨fun v hv => (h.1 v hv).trans (le_abs_self _), fun v hv => (h.2 v hv).trans (le_abs_self _)⟩

theorem shiftSpacing_pos : 0 < shiftSpacing d := by unfold shiftSpacing; positivity

theorem psi_bound (Q : Ideal Zb) : |weightShiftUnderPlace d Q| ≤ |thetaSecondWeight d - e| + shiftSpacing d * (2 * n) := by
  have h0 := placeUnderNumber_lt (L := d.L) (M := d.M) d.σM Q
  have h1 := placeUnderNumber_lt (L := d.L) (M := d.M) d.σM (cconj⁻¹ • Q)
  have hs := shiftSpacing_pos d
  have hn : ((placeUnderNumber d.L d.M d.σM Q : ℕ) : ℤ) < 2 * n := by exact_mod_cast h0
  have hn' : ((placeUnderNumber d.L d.M d.σM (cconj⁻¹ • Q) : ℕ) : ℤ) < 2 * n := by exact_mod_cast h1
  unfold weightShiftUnderPlace
  split_ifs
  · rw [abs_le]; constructor <;> nlinarith [abs_nonneg (thetaSecondWeight d - e)]
  · rw [abs_le]; constructor <;> nlinarith [abs_nonneg (thetaSecondWeight d - e), le_abs_self (thetaSecondWeight d - e), neg_abs_le (thetaSecondWeight d - e)]

theorem shiftSpacing_le_abs_shiftAtPlace_sub {P : Ideal Zb} (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) {i i' : Fin (2 * n)} (h : i ≠ i') :
    shiftSpacing d ≤ |shiftAtPlace d P i - shiftAtPlace d P i'| := by
  have hs := shiftSpacing_pos d
  have key : ∀ (f : Fin (2 * n) → ℕ), Function.Injective f → ∀ c : ℤ, ∀ s : ℤ, s = 1 ∨ s = -1 →
      shiftSpacing d ≤ |(c + s * (shiftSpacing d * f i)) - (c + s * (shiftSpacing d * f i'))| := by
    intro f hf c s hs1
    have hne : (f i : ℤ) ≠ f i' := by exact_mod_cast hf.ne h
    have : 1 ≤ |(f i : ℤ) - f i'| := Int.one_le_abs (sub_ne_zero.2 hne)
    rcases hs1 with rfl | rfl
    · rw [show c + 1 * (shiftSpacing d * f i) - (c + 1 * (shiftSpacing d * f i')) = shiftSpacing d * (f i - f i') by ring, abs_mul,
        abs_of_pos hs]; nlinarith
    · rw [show c + -1 * (shiftSpacing d * f i) - (c + -1 * (shiftSpacing d * f i')) = shiftSpacing d * (f i' - f i) by ring, abs_mul,
        abs_of_pos hs, abs_sub_comm]; nlinarith
  have hlocP : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → loc d.L Q ≤ Gal d.M := fun Q hQ hq =>
    ((d.spl Q hQ hq).2.trans inf_le_left).trans (Gal_anti (middleField_le_topField d))
  by_cases hq : liesOverChosenPlace d.L P
  · have hpi : ∀ i, liesOverChosenPlace d.L ((d.σM i)⁻¹ • P) := fun i => (liesOverChosenPlace_smul_of_mem_gal d.fdL.1 (inv_mem (d.representativesTower.1 i))).2 hq
    have e1 : ∀ i, shiftAtPlace d P i = 0 + 1 * (shiftSpacing d * (placeUnderNumber d.L d.M d.σM ((d.σM i)⁻¹ • P) : ℕ)) := by
      intro i; rw [shiftAtPlace, weightShiftUnderPlace, if_pos (hpi i)]; ring
    rw [e1, e1]
    exact key _ (placeUnderNumber_injective (baseField_le_middleField d) d.representativesTower d.galM (hlocP P hP hp)) 0 1 (Or.inl rfl)
  · have hni : ∀ i, ¬ liesOverChosenPlace d.L ((d.σM i)⁻¹ • P) :=
      fun i h' => hq ((liesOverChosenPlace_smul_of_mem_gal d.fdL.1 (inv_mem (d.representativesTower.1 i))).1 h')
    have hc := smul_isMaximal_and_prime_mem hP hp cconj⁻¹
    let T : G → G := fun a => cconj⁻¹ * a * cconj
    have hbij := perm_bij (baseField_le_middleField d) d.representativesTower T (fun a ha => conj_in d (conj_mem_gal_baseField d) ha)
      (by intro a _ b _ h; have := conj_mem_gal_middleField d (complexConj_mem_gal_maximalReal d.L) h; convert this using 1; simp only [T]; group)
    have e1 : ∀ i, shiftAtPlace d P i = (thetaSecondWeight d - e) + (-1) * (shiftSpacing d *
        (placeUnderNumber d.L d.M d.σM ((d.σM (cosetIndexOf d.σM (Gal d.M) (T (d.σM i))))⁻¹ • cconj⁻¹ • P) : ℕ)) := by
      intro i
      have hQ' := smul_isMaximal_and_prime_mem hP hp (d.σM i)⁻¹
      have hs := cosetIndexOf_spec d.representativesTower (conj_in d (conj_mem_gal_baseField d) (d.representativesTower.1 i))
      rw [shiftAtPlace, psi_neg d hQ'.1 hQ'.2 (hni i), weightShiftUnderPlace, if_pos, smul_smul, smul_smul,
        show (d.σM (cosetIndexOf d.σM (Gal d.M) (T (d.σM i))))⁻¹ * cconj⁻¹ =
          ((d.σM (cosetIndexOf d.σM (Gal d.M) (T (d.σM i))))⁻¹ * T (d.σM i)) * (cconj⁻¹ * (d.σM i)⁻¹) by simp only [T]; group,
        mul_smul _ (cconj⁻¹ * (d.σM i)⁻¹), placeUnderNumber_smul (baseField_le_middleField d) _ hs]
      · ring
      · have h3 := smul_isMaximal_and_prime_mem hQ'.1 hQ'.2 cconj⁻¹
        exact (liesOverChosenPlace_smul_iff_not d.fdL.1 (spl_all d hQ'.1 hQ'.2) (spl_all d h3.1 h3.2) (cc_out d).1 (cc_out d).2).2 (hni i)
    rw [e1, e1]
    exact key _ ((placeUnderNumber_injective (baseField_le_middleField d) d.representativesTower d.galM (hlocP _ hc.1 hc.2)).comp hbij.1) _ (-1) (Or.inr rfl)


theorem mem_sumset_iff₂ {s t : Multiset ℤ} {x : ℤ} : x ∈ multisetSumset s t ↔ ∃ a ∈ s, ∃ c ∈ t, x = a + c := by
  simp only [multisetSumset, Multiset.mem_bind, Multiset.mem_map]
  constructor
  · rintro ⟨a, ha, c, hc, rfl⟩; exact ⟨a, ha, c, hc, rfl⟩
  · rintro ⟨a, ha, c, hc, rfl⟩; exact ⟨a, ha, c, hc, rfl⟩

theorem dfun_sub_eq_clusterDistance_or_neg (j : Qb →+* Ql p) :
    dfun d Gn 1 j - dfun d Gn 0 j = clusterDistance d Gn ∨ dfun d Gn 1 j - dfun d Gn 0 j = -clusterDistance d Gn := by
  have h10 : ¬ ((1 : Fin 2) = 0) := by decide
  by_cases hj : embeddingOverChosenPlace d j
  · simp only [dfun, if_pos hj, clusterOffset]
    by_cases hs : isSecondClusterEmbedding d (embeddingClassRep d j)
    · simp [hs, h10]
    · simp [hs, h10]
  · simp only [dfun, if_neg hj, clusterOffset]
    by_cases hs : isSecondClusterEmbedding d (embeddingClassRep d (j.comp (cconj : Qb →+* Qb)))
    · left; simp [hs, h10]; ring
    · right; simp [hs, h10]; try ring

theorem abs_shiftAtPlace_le (P : Ideal Zb) (i : Fin (2 * n)) : |shiftAtPlace d P i| ≤ |thetaSecondWeight d - e| + shiftSpacing d * (2 * n) := psi_bound d _

theorem nodup_all (hμ : DworkFamily.IsRegularHodgeTate n μ) (hG : 2 * shiftedWeightBound d < Gn) (j : Qb →+* Ql p) : (multisetSumset (μ j) (inducedThetaPrimeWeights d Gn j)).Nodup := by
  have hB := abs_weight_le_bound d
  set B := |weightMultisetBound d|
  have hsp : shiftSpacing d = 4 * B + 1 := rfl
  have hw0 : shiftedWeightBound d = 2 * B + |thetaSecondWeight d - e| + shiftSpacing d * (2 * n) := rfl
  have hGpos : (0 : ℤ) < Gn := by
    have h1 := shiftSpacing_pos d; have h2 : (0 : ℤ) ≤ |thetaSecondWeight d - e| := abs_nonneg _; have h3 : (0 : ℤ) ≤ B := abs_nonneg _
    have h4 : (0 : ℤ) ≤ shiftSpacing d * (2 * n) := by positivity
    linarith
  rw [nu_all, ← PolarisedDeformation.ke.multisetSumset_assoc, sumset_sum_right]
  simp only [sumset_map_add_right]
  set A := ∑ i, (multisetSumset (μ j) (symPowerProductWeights₂ 0 d.a d.b' d.k (j.comp (d.σM i : Qb →+* Qb)))).map (· + shiftAtPlace d (idealOfEmbedding j) i)
  have hW : ∀ i, ∀ v ∈ (multisetSumset (μ j) (symPowerProductWeights₂ 0 d.a d.b' d.k (j.comp (d.σM i : Qb →+* Qb)))).map (· + shiftAtPlace d (idealOfEmbedding j) i),
      |v - shiftAtPlace d (idealOfEmbedding j) i| ≤ 2 * B := by
    intro i v hv
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hv
    obtain ⟨a, ha, c, hc, rfl⟩ := mem_sumset_iff₂.1 hw
    have h1 := (hB j).1 a ha; have h2 := (hB _).2 c hc
    rw [show a + c + shiftAtPlace d (idealOfEmbedding j) i - shiftAtPlace d (idealOfEmbedding j) i = a + c by ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hA : A.Nodup := by
    refine nodup_sum _ _ (fun i _ => nodup_map_add _ _ (d.regZ _ j)) ?_
    intro i _ i' _ hii v hv hv'
    have h1 := hW i v hv; have h2 := hW i' v hv'
    have h3 := shiftSpacing_le_abs_shiftAtPlace_sub d (idealOfEmbedding_isMaximal_and_mem j).1 (idealOfEmbedding_isMaximal_and_mem j).2 hii
    have : |shiftAtPlace d (idealOfEmbedding j) i - shiftAtPlace d (idealOfEmbedding j) i'| ≤ 4 * B := by
      calc |shiftAtPlace d (idealOfEmbedding j) i - shiftAtPlace d (idealOfEmbedding j) i'| = |(v - shiftAtPlace d (idealOfEmbedding j) i') - (v - shiftAtPlace d (idealOfEmbedding j) i)| := by ring_nf
        _ ≤ |v - shiftAtPlace d (idealOfEmbedding j) i'| + |v - shiftAtPlace d (idealOfEmbedding j) i| := abs_sub _ _
        _ ≤ 4 * B := by linarith
    linarith
  have hAb : ∀ x ∈ A, |x| ≤ shiftedWeightBound d := by
    intro x hx
    obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 hx
    have h1 := hW i x hi; have h2 := abs_shiftAtPlace_le d (idealOfEmbedding j) i
    calc |x| = |(x - shiftAtPlace d (idealOfEmbedding j) i) + shiftAtPlace d (idealOfEmbedding j) i| := by ring_nf
      _ ≤ |x - shiftAtPlace d (idealOfEmbedding j) i| + |shiftAtPlace d (idealOfEmbedding j) i| := abs_add_le _ _
      _ ≤ shiftedWeightBound d := by rw [hw0]; linarith
  have hR : ∀ x ∈ arithmeticGrid (gridLength d) Gn, 0 ≤ x ∧ x ≤ ((gridLength d - 1) * Gn : ℕ) := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.1 hx
    rw [Multiset.mem_range] at hk
    exact ⟨by positivity, by exact_mod_cast Nat.mul_le_mul_right _ (by omega)⟩
  have hX : (multisetSumset A (arithmeticGrid (gridLength d) Gn)).Nodup := by
    refine nodup_sumset_of_separated _ _ (2 * shiftedWeightBound d) hA ?_ ?_ ?_
    · exact (Multiset.nodup_range _).map fun a b h => by
        have hG' : 0 < Gn := by exact_mod_cast hGpos
        exact Nat.eq_of_mul_eq_mul_right hG' (by exact_mod_cast h)
    · intro x hx x' hx'; have := hAb x hx; have := hAb x' hx'
      have := le_abs_self x; have := neg_abs_le x'; linarith
    · intro t ht t' ht' hne
      obtain ⟨k, -, rfl⟩ := Multiset.mem_map.1 ht
      obtain ⟨k', -, rfl⟩ := Multiset.mem_map.1 ht'
      have hkk : k ≠ k' := fun h => hne (by rw [h])
      rcases Nat.lt_or_gt_of_ne hkk with h | h
      · right
        have : ((k * Gn : ℕ) : ℤ) + Gn ≤ ((k' * Gn : ℕ) : ℤ) := by
          push_cast; nlinarith [show (k : ℤ) + 1 ≤ k' by exact_mod_cast h]
        linarith
      · left
        have : ((k' * Gn : ℕ) : ℤ) + Gn ≤ ((k * Gn : ℕ) : ℤ) := by
          push_cast; nlinarith [show (k' : ℤ) + 1 ≤ k by exact_mod_cast h]
        linarith
  have hgrid : grid (gridLength d) Gn (dfun d Gn 0 j) (dfun d Gn 1 j) =
      multisetSumset (arithmeticGrid (gridLength d) Gn) {dfun d Gn 0 j, dfun d Gn 1 j} := rfl
  rw [hgrid, ← PolarisedDeformation.ke.multisetSumset_assoc]
  have hdl : clusterDistance d Gn = ((gridLength d + 1) * Gn : ℕ) := rfl
  have hm1 : (((gridLength d - 1) * Gn : ℕ) : ℤ) + 2 * Gn ≤ ((gridLength d + 1) * Gn : ℕ) := by
    have hm : 1 ≤ gridLength d := by
      show 0 < gridLength d; unfold gridLength; have := dpos d; have := NeZero.pos n; positivity
    have : (gridLength d - 1) * Gn + 2 * Gn = (gridLength d + 1) * Gn := by rw [← Nat.add_mul]; congr 1; omega
    exact_mod_cast this.le
  have hdd := dfun_sub_eq_clusterDistance_or_neg d Gn j
  refine nodup_sumset_of_separated _ _ (2 * shiftedWeightBound d + (((gridLength d - 1) * Gn : ℕ) : ℤ)) hX ?_ ?_ ?_
  · rw [Multiset.insert_eq_cons, Multiset.nodup_cons, Multiset.mem_singleton]
    refine ⟨fun h => ?_, Multiset.nodup_singleton _⟩
    have hΔ : 0 < clusterDistance d Gn := by
      rw [hdl]; have : 0 < Gn := by exact_mod_cast hGpos
      positivity
    rcases hdd with h' | h' <;> rw [h] at h' <;> linarith
  · intro x hx x' hx'
    obtain ⟨a, ha, c, hc, rfl⟩ := mem_sumset_iff₂.1 hx
    obtain ⟨a', ha', c', hc', rfl⟩ := mem_sumset_iff₂.1 hx'
    have := hAb a ha; have := hAb a' ha'; have := hR c hc; have := hR c' hc'
    have := le_abs_self a; have := neg_abs_le a'; linarith
  · intro t ht t' ht' hne
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ht ht'
    rcases hdd with h' | h' <;> rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl <;>
      first | exact absurd rfl hne | (left; linarith) | (right; linarith)

end GridWeightNodup
end SemistableCompatibility
end
end
