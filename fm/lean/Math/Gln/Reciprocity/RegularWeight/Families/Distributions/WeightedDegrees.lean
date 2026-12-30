import Gln.Reciprocity.RegularWeight.Statements.WeightChange.WeightedSubstitution
import Gln.Reciprocity.RegularWeight.Families.Distributions.ProductSums
import Gln.Reciprocity.RegularWeight.Families.DistributionModules.KernelDefs
section

namespace PhiModuleTheory.D.WeightedCoefficientBounds
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries

section
variable {ι : Type} (w : ι → ℕ)

theorem weightedDegree_add₃ (j k : ι →₀ ℕ) : weightedDegree w (j + k) = weightedDegree w j + weightedDegree w k := by
  unfold weightedDegree
  exact Finsupp.sum_add_index' (fun i => by simp) (fun i a b => by ring)

theorem weightedDegree_zero₃ : weightedDegree w (0 : ι →₀ ℕ) = 0 := by simp [weightedDegree]

theorem weightedDegree_single (i : ι) (k : ℕ) : weightedDegree w (Finsupp.single i k) = w i * k := by
  unfold weightedDegree
  exact Finsupp.sum_single_index (by simp)

theorem le_weightedDegree₂ (hw : ∀ i, 0 < w i) (j : ι →₀ ℕ) (i : ι) : j i ≤ weightedDegree w j := by
  classical
  by_cases hi : i ∈ j.support
  · have h1 : j i ≤ w i * j i := Nat.le_mul_of_pos_left _ (hw i)
    have h2 : w i * j i ≤ weightedDegree w j :=
      Finset.single_le_sum (f := fun i => w i * j i) (fun _ _ => Nat.zero_le _) hi
    omega
  · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _

theorem finite_setOf_wdeg_le [Finite ι] (hw : ∀ i, 0 < w i) (n : ℕ) : {j : ι →₀ ℕ | weightedDegree w j ≤ n}.Finite := by
  have h : (Set.pi Set.univ fun _ : ι => Set.Iic n).Finite := Set.Finite.pi fun _ => Set.finite_Iic n
  refine (h.preimage (f := Finsupp.equivFunOnFinite) Finsupp.equivFunOnFinite.injective.injOn).subset ?_
  intro j hj i _
  exact le_trans (le_weightedDegree₂ w hw j i) hj
end

section
variable {R : Type} [CommRing R] (π : R)

theorem span_mul {a b : R} {m n : ℕ} (ha : a ∈ Ideal.span {π ^ m}) (hb : b ∈ Ideal.span {π ^ n}) :
    a * b ∈ Ideal.span {π ^ (m + n)} := by
  rw [Ideal.mem_span_singleton] at *
  rw [pow_add]; exact mul_dvd_mul ha hb

theorem span_mono {m n : ℕ} (h : m ≤ n) {a : R} (ha : a ∈ Ideal.span {π ^ n}) :
    a ∈ Ideal.span {π ^ m} := by
  rw [Ideal.mem_span_singleton] at *
  exact dvd_trans (pow_dvd_pow π h) ha

theorem span_pow_eq (n : ℕ) : Ideal.span {π} ^ n = Ideal.span {π ^ n} := Ideal.span_singleton_pow π n
end

section
variable {R : Type} [CommRing R] (π : R) {ι : Type} (w : ι → ℕ)

def CoBd (a b : ℕ) (f : MvPowerSeries ι R) : Prop :=
  ∀ l, MvPowerSeries.coeff l f ∈ Ideal.span {π ^ (weightedDegree w l + a - b)}

def CoLo (a n : ℕ) (f : MvPowerSeries ι R) : Prop :=
  ∀ l, MvPowerSeries.coeff l f ∈ Ideal.span {π ^ (weightedDegree w l + a)} ∧
    (n < weightedDegree w l + a → MvPowerSeries.coeff l f = 0)

variable {π w}

theorem coBd_mul {a₁ b₁ a₂ b₂ : ℕ} {f g : MvPowerSeries ι R} (hf : CoBd π w a₁ b₁ f)
    (hg : CoBd π w a₂ b₂ g) : CoBd π w (a₁ + a₂) (b₁ + b₂) (f * g) := by
  classical
  intro l
  rw [MvPowerSeries.coeff_mul]
  refine Ideal.sum_mem _ fun p hp => ?_
  have e := weightedDegree_add₃ w p.1 p.2
  rw [Finset.HasAntidiagonal.mem_antidiagonal.mp hp] at e
  exact span_mono π (by omega) (span_mul π (hf p.1) (hg p.2))

theorem coLo_mul {a₁ n₁ a₂ n₂ : ℕ} {f g : MvPowerSeries ι R} (hf : CoLo π w a₁ n₁ f)
    (hg : CoLo π w a₂ n₂ g) : CoLo π w (a₁ + a₂) (n₁ + n₂) (f * g) := by
  classical
  intro l
  rw [MvPowerSeries.coeff_mul]
  refine ⟨Ideal.sum_mem _ fun p hp => ?_, fun hl => Finset.sum_eq_zero fun p hp => ?_⟩
  · have e := weightedDegree_add₃ w p.1 p.2
    rw [Finset.HasAntidiagonal.mem_antidiagonal.mp hp] at e
    exact span_mono π (by omega) (span_mul π (hf p.1).1 (hg p.2).1)
  · have e := weightedDegree_add₃ w p.1 p.2
    rw [Finset.HasAntidiagonal.mem_antidiagonal.mp hp] at e
    by_cases h1 : n₁ < weightedDegree w p.1 + a₁
    · rw [(hf p.1).2 h1, zero_mul]
    · rw [(hg p.2).2 (by omega), mul_zero]

theorem coBd_one : CoBd π w 0 0 (1 : MvPowerSeries ι R) := by
  classical
  intro l
  rw [MvPowerSeries.coeff_one]
  split_ifs with h
  · subst h; rw [weightedDegree_zero₃]; simp
  · exact Ideal.zero_mem _

theorem coLo_one : CoLo π w 0 0 (1 : MvPowerSeries ι R) := by
  classical
  intro l
  rw [MvPowerSeries.coeff_one]
  split_ifs with h
  · subst h; rw [weightedDegree_zero₃]; simp
  · exact ⟨Ideal.zero_mem _, fun _ => rfl⟩

theorem coBd_pow {b : ℕ} {f : MvPowerSeries ι R} (hf : CoBd π w 0 b f) (k : ℕ) :
    CoBd π w 0 (b * k) (f ^ k) := by
  induction k with
  | zero => simpa using (coBd_one (π := π) (w := w))
  | succ k ih =>
    have := coBd_mul ih hf
    rwa [Nat.add_zero, ← Nat.mul_succ, ← pow_succ] at this

theorem coLo_pow {n : ℕ} {f : MvPowerSeries ι R} (hf : CoLo π w 0 n f) (k : ℕ) :
    CoLo π w 0 (n * k) (f ^ k) := by
  induction k with
  | zero => simpa using (coLo_one (π := π) (w := w))
  | succ k ih =>
    have := coLo_mul ih hf
    rwa [Nat.add_zero, ← Nat.mul_succ, ← pow_succ] at this

theorem coBd_prod {κ : Type} (s : Finset κ) (n : κ → ℕ) (F : κ → MvPowerSeries ι R)
    (h : ∀ i ∈ s, CoBd π w 0 (n i) (F i)) : CoBd π w 0 (∑ i ∈ s, n i) (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (coBd_one (π := π) (w := w))
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    simpa using coBd_mul (h i (Finset.mem_insert_self i s)) (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

theorem coLo_prod {κ : Type} (s : Finset κ) (n : κ → ℕ) (F : κ → MvPowerSeries ι R)
    (h : ∀ i ∈ s, CoLo π w 0 (n i) (F i)) : CoLo π w 0 (∑ i ∈ s, n i) (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (coLo_one (π := π) (w := w))
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    simpa using coLo_mul (h i (Finset.mem_insert_self i s)) (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

theorem coBd_fprod {Y : ι → MvPowerSeries ι R} (hY : ∀ v, CoBd π w 0 (w v) (Y v)) (j : ι →₀ ℕ) :
    CoBd π w 0 (weightedDegree w j) (j.prod fun v k => Y v ^ k) :=
  coBd_prod j.support (fun v => w v * j v) _ fun v _ => coBd_pow (hY v) (j v)

theorem coLo_fprod {Y : ι → MvPowerSeries ι R} (hY : ∀ v, CoLo π w 0 (w v) (Y v)) (j : ι →₀ ℕ) :
    CoLo π w 0 (weightedDegree w j) (j.prod fun v k => Y v ^ k) :=
  coLo_prod j.support (fun v => w v * j v) _ fun v _ => coLo_pow (hY v) (j v)

theorem coBd_null (hfin : ∀ n, {j : ι →₀ ℕ | weightedDegree w j ≤ n}.Finite) {a b : ℕ} {f : MvPowerSeries ι R}
    (hf : CoBd π w a b f) : IsRes (Ideal.span {π}) f :=
  ProductIndexAdicSums.null_of_deg (weightedDegree w) hfin _ b fun l => by
    rw [span_pow_eq]; exact span_mono π (by omega) (hf l)

end
end PhiModuleTheory.D.WeightedCoefficientBounds
end
section

namespace PhiModuleTheory.D.SeriesLiftLimit
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D.WeightedCoefficientBounds

section
variable {R R' : Type} [CommRing R] [CommRing R'] {I : Ideal R} {I' : Ideal R'}

theorem lim_map (φ : R →+* R') (hφ : ∀ k x, x ∈ I ^ k → φ x ∈ I' ^ k) {X : Type} {g : X → R} {L : R}
    (h : IsLimSum I g L) : IsLimSum I' (fun x => φ (g x)) (φ L) := by
  intro k
  obtain ⟨S, hS, hSL⟩ := h k
  exact ⟨S, fun j hj => hφ k _ (hS j hj), by rw [← map_sum, ← map_sub]; exact hφ k _ hSL⟩

theorem lim_embed {X Y : Type} {f : X → Y} (hf : Function.Injective f) {g : X → R'} {g' : Y → R'} {L : R'}
    (h1 : ∀ x, g' (f x) = g x) (h0 : ∀ y, (∀ x, f x ≠ y) → g' y = 0) (h : IsLimSum I' g L) :
    IsLimSum I' g' L := by
  classical
  intro k
  obtain ⟨S, hS, hSL⟩ := h k
  refine ⟨S.image f, fun y hy => ?_, ?_⟩
  · by_cases hx : ∃ x, f x = y
    · obtain ⟨x, rfl⟩ := hx
      rw [h1]; exact hS x fun hx => hy (Finset.mem_image_of_mem f hx)
    · rw [h0 y (not_exists.mp hx)]; exact Ideal.zero_mem _
  · rw [Finset.sum_image fun x _ y _ h => hf h]
    simp_rw [h1]; exact hSL

theorem lim_null {X : Type} {g : X → R'} {L : R'} (h : IsLimSum I' g L) : IsNull I' g := by
  intro k
  obtain ⟨S, hS, -⟩ := h k
  exact S.finite_toSet.subset fun j hj => by
    by_contra h'
    exact hj (hS j h')

theorem pow_map (φ : R →+* R') {π : R} {π' : R'} (hπ : π' ∣ φ π) :
    ∀ k x, x ∈ Ideal.span {π} ^ k → φ x ∈ Ideal.span {π'} ^ k := by
  intro k x hx
  rw [span_pow_eq, Ideal.mem_span_singleton] at *
  exact dvd_trans (pow_dvd_pow_of_dvd hπ k) (by rw [← map_pow]; exact map_dvd φ hx)
end

section
variable {A : Type} [CommRing A] {ι : Type}

theorem mval_map {A' : Type} [CommRing A'] (φ : A →+* A') (a : ι → A) (j : ι →₀ ℕ) :
    φ (monomialValue₄ a j) = monomialValue₄ (fun i => φ (a i)) j := by
  simp only [monomialValue₄, Finsupp.prod, map_prod, map_pow]

theorem mval_mapDomain {κ : Type} (f : ι → κ) (a : κ → A) (j : ι →₀ ℕ) :
    monomialValue₄ a (Finsupp.mapDomain f j) = monomialValue₄ (fun i => a (f i)) j := by
  unfold monomialValue₄
  exact Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem wdeg_mapDomain₂ {κ : Type} (f : ι → κ) (w : κ → ℕ) (j : ι →₀ ℕ) :
    weightedDegree w (Finsupp.mapDomain f j) = weightedDegree (fun i => w (f i)) j := by
  unfold weightedDegree
  exact Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)

variable {I : Ideal A}

theorem isRes_one : IsRes I (1 : MvPowerSeries ι A) := by
  have := isRes_C (I := I) (ι := ι) (1 : A)
  rwa [map_one] at this

theorem isRes_pow {f : MvPowerSeries ι A} (hf : IsRes I f) (k : ℕ) : IsRes I (f ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact isRes_one
  | succ k ih => rw [pow_succ]; exact ih.mul hf

variable [IsAdicComplete I A]

theorem restrictedEval_one (a : ι → A) : evF I (1 : MvPowerSeries ι A) a = 1 := by
  have := restricted_eval_C (I := I) (ι := ι) (1 : A) a
  rwa [map_one] at this

theorem restrictedEval_pow {f : MvPowerSeries ι A} (hf : IsRes I f) (a : ι → A) (k : ℕ) :
    evF I (f ^ k) a = evF I f a ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact restrictedEval_one a
  | succ k ih => rw [pow_succ, pow_succ, restricted_eval_mul (isRes_pow hf k) hf, ih]

theorem restrictedEval_finsuppProd {Y : ι → MvPowerSeries ι A} (hY : ∀ v, IsRes I (Y v)) (a : ι → A) (j : ι →₀ ℕ) :
    IsRes I (j.prod fun v k => Y v ^ k) ∧
      evF I (j.prod fun v k => Y v ^ k) a = j.prod fun v k => evF I (Y v) a ^ k := by
  classical
  unfold Finsupp.prod
  induction j.support using Finset.induction_on with
  | empty => exact ⟨by rw [Finset.prod_empty]; exact isRes_one, by rw [Finset.prod_empty, Finset.prod_empty]; exact restrictedEval_one a⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact ⟨(isRes_pow (hY i) _).mul ih.1, by rw [restricted_eval_mul (isRes_pow (hY i) _) ih.1, restrictedEval_pow (hY i), ih.2]⟩
end

section
variable {R R' : Type} [CommRing R] [CommRing R'] {X Y : Type}

open Classical in
noncomputable def renameMapSeries (f : X → Y) (φ : R →+* R') (g : MvPowerSeries X R) : MvPowerSeries Y R' :=
  fun l => if h : ∃ j, Finsupp.mapDomain f j = l then φ (MvPowerSeries.coeff h.choose g) else 0

variable {f : X → Y} (hf : Function.Injective f) (φ : R →+* R') (g : MvPowerSeries X R)
include hf

open Classical in
theorem coeff_mapDomain_renameMapSeries (j : X →₀ ℕ) :
    MvPowerSeries.coeff (Finsupp.mapDomain f j) (renameMapSeries f φ g) = φ (MvPowerSeries.coeff j g) := by
  have h : ∃ j', Finsupp.mapDomain f j' = Finsupp.mapDomain f j := ⟨j, rfl⟩
  change (if h : _ then _ else _) = _
  rw [dif_pos h, Finsupp.mapDomain_injective hf h.choose_spec]

omit hf in
open Classical in
theorem coeff_renameMapSeries_eq_zero (l : Y →₀ ℕ) (hl : ∀ j, Finsupp.mapDomain f j ≠ l) :
    MvPowerSeries.coeff l (renameMapSeries f φ g) = 0 := by
  change (if h : _ then _ else _) = _
  rw [dif_neg (not_exists.mpr hl)]

theorem coeffBound_renameMapSeries {π : R} {π' : R'} (hπ : π' ∣ φ π) (w : Y → ℕ) {d : ℕ}
    (hg : HasWeightedBound π (fun x => w (f x)) d g) : CoBd π' w 0 d (renameMapSeries f φ g) := by
  intro l
  by_cases hl : ∃ j, Finsupp.mapDomain f j = l
  · obtain ⟨j, rfl⟩ := hl
    rw [coeff_mapDomain_renameMapSeries hf, wdeg_mapDomain₂, Nat.add_zero]
    have := hg j
    rw [Ideal.mem_span_singleton] at *
    exact dvd_trans (pow_dvd_pow_of_dvd hπ _) (by rw [← map_pow]; exact map_dvd φ this)
  · rw [coeff_renameMapSeries_eq_zero φ g l (not_exists.mp hl)]; exact Ideal.zero_mem _

theorem restrictedEval_renameMapSeries {I : Ideal R} {I' : Ideal R'} [IsAdicComplete I' R'] (hφ : ∀ k x, x ∈ I ^ k → φ x ∈ I' ^ k)
    (a : X → R) (a' : Y → R') (ha : ∀ x, a' (f x) = φ (a x)) {L : R}
    (hL : IsLimSum I (fun j => MvPowerSeries.coeff j g * monomialValue₄ a j) L) :
    evF I' (renameMapSeries f φ g) a' = φ L := by
  have h := lim_embed (Finsupp.mapDomain_injective hf)
    (g' := fun l => MvPowerSeries.coeff l (renameMapSeries f φ g) * monomialValue₄ a' l) (fun j => by
      rw [coeff_mapDomain_renameMapSeries hf, mval_mapDomain, map_mul, mval_map]
      simp only [ha]) (fun l hl => by
      rw [coeff_renameMapSeries_eq_zero φ g l hl, zero_mul]) (lim_map φ hφ hL)
  exact nsum_eq_of_isNull_of_isLimSum (lim_null h) h
end
end PhiModuleTheory.D.SeriesLiftLimit
end
section

namespace PhiModuleTheory.D.KernelRepresentation
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D.WeightedCoefficientBounds PhiModuleTheory.D.SeriesLiftLimit

section
variable {B : Type} [CommRing B] {C V P β : Type} (proj : P → C) (xc : P → V → B)

open Classical in
noncomputable def evGen (j : C × (V →₀ ℕ)) (p : P) : B := if proj p = j.1 then monomialValue₄ (xc p) j.2 else 0

open Classical in
noncomputable def kerOf (cm : C → C) (G : C → β → β → MvPowerSeries V B) (Y : C → V → MvPowerSeries V B)
    (jb lb : (C × (V →₀ ℕ)) × β) : B :=
  if cm lb.1.1 = jb.1.1 then
    MvPowerSeries.coeff lb.1.2 (G lb.1.1 lb.2 jb.2 * jb.1.2.prod fun v k => Y lb.1.1 v ^ k) else 0

variable (π : B) (w : V → ℕ) (d : β → ℕ) (cm : C → C) (G : C → β → β → MvPowerSeries V B)
  (Y : C → V → MvPowerSeries V B)

theorem kerOf_wt (hG : ∀ c b' b, CoBd π w (d b') (d b) (G c b' b)) (hY : ∀ c v, CoBd π w 0 (w v) (Y c v))
    (jb lb : (C × (V →₀ ℕ)) × β) :
    kerOf cm G Y jb lb ∈ Ideal.span {π ^ ((weightedDegree w lb.1.2 + d lb.2) - (weightedDegree w jb.1.2 + d jb.2))} := by
  unfold kerOf
  split_ifs
  · have := coBd_mul (hG lb.1.1 lb.2 jb.2) (coBd_fprod (hY lb.1.1) jb.1.2) lb.1.2
    exact span_mono π (by omega) this
  · exact Ideal.zero_mem _

theorem kerOf_lo (hG : ∀ c b' b, CoLo π w (d b') (d b) (G c b' b)) (hY : ∀ c v, CoLo π w 0 (w v) (Y c v))
    (jb lb : (C × (V →₀ ℕ)) × β) :
    kerOf cm G Y jb lb ∈ Ideal.span {π ^ (weightedDegree w lb.1.2 + d lb.2)} ∧
      (weightedDegree w jb.1.2 + d jb.2 < weightedDegree w lb.1.2 + d lb.2 → kerOf cm G Y jb lb = 0) := by
  unfold kerOf
  split_ifs
  · have := coLo_mul (hG lb.1.1 lb.2 jb.2) (coLo_fprod (hY lb.1.1) jb.1.2) lb.1.2
    exact ⟨span_mono π (by omega) this.1, fun h => this.2 (by omega)⟩
  · exact ⟨Ideal.zero_mem _, fun _ => rfl⟩

theorem kerOf_repr [IsAdicComplete (Ideal.span {π}) B] (a : P → P) (W : P → β → β → B)
    (hGr : ∀ c b' b, IsRes (Ideal.span {π}) (G c b' b)) (hYr : ∀ c v, IsRes (Ideal.span {π}) (Y c v))
    (ha : ∀ p, proj (a p) = cm (proj p))
    (hW : ∀ p b' b, W p b' b = evF (Ideal.span {π}) (G (proj p) b' b) (xc p))
    (hx : ∀ p v, xc (a p) v = evF (Ideal.span {π}) (Y (proj p) v) (xc p)) :
    Repr π (evGen proj xc) a W (kerOf cm G Y) := by
  classical
  intro p j b b'
  set c₀ := proj p
  have hinj : Function.Injective fun m : V →₀ ℕ => (c₀, m) := fun m m' h => (Prod.mk.inj h).2
  by_cases hc : cm c₀ = j.1
  · set F := G c₀ b' b * j.2.prod fun v k => Y c₀ v ^ k
    have hF : IsRes (Ideal.span {π}) F := (hGr c₀ b' b).mul (restrictedEval_finsuppProd (hYr c₀) (xc p) j.2).1
    have hlim := isLimSum_nsum (hF.isNull_terms (xc p))
    refine lim_embed hinj (g := fun m => MvPowerSeries.coeff m F * monomialValue₄ (xc p) m) (fun m => ?_)
      (fun l hl => ?_) (ProductIndexAdicSums.lim_congr hlim (fun _ => rfl) ?_)
    · show (if cm c₀ = j.1 then _ else _) * (if proj p = c₀ then _ else _) = _
      rw [if_pos hc, if_pos rfl]
    · simp only [evGen]
      rw [if_neg (fun h => hl l.2 (Prod.ext h rfl)), mul_zero]
    · change evF (Ideal.span {π}) F (xc p) = _
      rw [restricted_eval_mul (hGr c₀ b' b) (restrictedEval_finsuppProd (hYr c₀) (xc p) j.2).1, (restrictedEval_finsuppProd (hYr c₀) (xc p) j.2).2,
        ← hW, evGen, if_pos ((ha p).trans hc), monomialValue₄]
      congr 1
      exact Finsupp.prod_congr fun v _ => by rw [hx]
  · refine ProductIndexAdicSums.lim_congr (isLimSum_of_support (g := fun _ : C × (V →₀ ℕ) => (0 : B)) ∅ fun _ _ => rfl)
      (fun l => ?_) ?_
    · symm
      simp only [kerOf, evGen]
      split_ifs with h1 h2
      · exfalso; apply hc; rw [← h1, ← h2]
      · rw [mul_zero]
      · rw [zero_mul]
      · rw [zero_mul]
    · rw [Finset.sum_empty, evGen, if_neg (fun h => hc ((ha p).symm.trans h)), mul_zero]
end
end PhiModuleTheory.D.KernelRepresentation
end
section

namespace PhiModuleTheory.D.RestrictedLimitIdentity
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D.WeightedCoefficientBounds PhiModuleTheory.D.SeriesLiftLimit PhiModuleTheory.D.KernelRepresentation

theorem lim_restrict {R X Y : Type} [CommRing R] {I : Ideal R} {f : X → Y} (hf : Function.Injective f)
    {g : Y → R} {L : R} (h0 : ∀ y, (∀ x, f x ≠ y) → g y = 0) (h : IsLimSum I g L) :
    IsLimSum I (fun x => g (f x)) L := by
  classical
  intro k
  obtain ⟨S, hS, hSL⟩ := h k
  refine ⟨S.preimage f hf.injOn, fun x hx => hS _ fun hm => hx (Finset.mem_preimage.mpr hm), ?_⟩
  rw [Finset.sum_preimage f S hf.injOn g fun y _ hy => h0 y fun x hx => hy ⟨x, hx⟩]
  exact hSL

theorem deg_fin {C V β : Type} [Finite C] [Finite β] (w : V → ℕ) (d : β → ℕ)
    (hfin : ∀ n, {m : V →₀ ℕ | weightedDegree w m ≤ n}.Finite) (n : ℕ) :
    {jb : (C × (V →₀ ℕ)) × β | weightedDegree w jb.1.2 + d jb.2 ≤ n}.Finite :=
  ((Set.finite_univ.prod (hfin n)).prod Set.finite_univ).subset fun jb h =>
    Set.mem_prod.mpr ⟨Set.mem_prod.mpr ⟨trivial, show weightedDegree w jb.1.2 ≤ n by
      have : weightedDegree w jb.1.2 + d jb.2 ≤ n := h
      omega⟩, trivial⟩

theorem ident {B : Type} [CommRing B] [IsDomain B] {π : B} [IsAdicComplete (Ideal.span {π}) B]
    {C V P : Type} [Finite V] (proj : P → C) (xc : P → V → B) {Q : Set B}
    (hQ : ∀ k : ℕ, ∃ x ∈ Q, x ≠ 0 ∧ x ∈ Ideal.span {π} ^ k)
    (hsurj : ∀ c (a : V → B), (∀ v, a v ∈ Q) → ∃ p, proj p = c ∧ xc p = a)
    (cf : C × (V →₀ ℕ) → B) (hcf : IsNull (Ideal.span {π}) cf)
    (h : ∀ p, IsLimSum (Ideal.span {π}) (fun l => cf l * evGen proj xc l p) 0) : cf = 0 := by
  classical
  funext cm
  obtain ⟨c, m⟩ := cm
  have hinj : Function.Injective fun m : V →₀ ℕ => (c, m) := fun m m' h => (Prod.mk.inj h).2
  let f : MvPowerSeries V B := fun m => cf (c, m)
  have hf : IsRes (Ideal.span {π}) f := ProductIndexAdicSums.null_comp hcf hinj
  have h0 : f = 0 := eq_zero_of_restricted_eval_eq_zero hf hQ fun a ha => by
    obtain ⟨p, hp, rfl⟩ := hsurj c a ha
    have hl := lim_restrict hinj (fun l hl => by
      simp only [evGen]
      rw [if_neg (fun e => hl l.2 (Prod.ext (hp.symm.trans e) rfl)), mul_zero]) (h p)
    have hl' : IsLimSum (Ideal.span {π}) (fun j => MvPowerSeries.coeff j f * monomialValue₄ (xc p) j) 0 :=
      ProductIndexAdicSums.lim_congr hl (fun j => by simp only [evGen]; rw [if_pos hp]; rfl) rfl
    exact nsum_eq_of_isNull_of_isLimSum (lim_null hl') hl'
  have := congrArg (MvPowerSeries.coeff m) h0
  rw [map_zero] at this
  exact this
end PhiModuleTheory.D.RestrictedLimitIdentity
end
section

namespace PhiModuleTheory.D.AffineSubstitutionBounds
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D.WeightedCoefficientBounds PhiModuleTheory.D.SeriesLiftLimit

section
variable {R : Type} [CommRing R] {π : R} {V : Type} {w : V → ℕ}

theorem coBd_C {a b : ℕ} {r : R} (hr : r ∈ Ideal.span {π ^ (a - b)}) :
    CoBd π w a b (MvPowerSeries.C r : MvPowerSeries V R) := by
  classical
  intro l
  rw [MvPowerSeries.coeff_C]
  split_ifs with h
  · subst h; rwa [weightedDegree_zero₃, Nat.zero_add]
  · exact Ideal.zero_mem _

theorem coLo_C {a n : ℕ} {r : R} (hr : r ∈ Ideal.span {π ^ a}) (hz : n < a → r = 0) :
    CoLo π w a n (MvPowerSeries.C r : MvPowerSeries V R) := by
  classical
  intro l
  rw [MvPowerSeries.coeff_C]
  split_ifs with h
  · subst h; rw [weightedDegree_zero₃, Nat.zero_add]; exact ⟨hr, hz⟩
  · exact ⟨Ideal.zero_mem _, fun _ => rfl⟩

theorem coeffBound_C_mul_X {a b : ℕ} {r : R} (v : V) (hr : r ∈ Ideal.span {π ^ (w v + a - b)}) :
    CoBd π w a b (MvPowerSeries.C r * MvPowerSeries.X v : MvPowerSeries V R) := by
  classical
  intro l
  rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X]
  split_ifs with h
  · subst h; rw [weightedDegree_single, Nat.mul_one, mul_one]; exact hr
  · rw [mul_zero]; exact Ideal.zero_mem _

theorem lowCoeffBound_C_mul_X {a n : ℕ} {r : R} (v : V) (hr : r ∈ Ideal.span {π ^ (w v + a)})
    (hz : n < w v + a → r = 0) :
    CoLo π w a n (MvPowerSeries.C r * MvPowerSeries.X v : MvPowerSeries V R) := by
  classical
  intro l
  rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X]
  split_ifs with h
  · subst h; rw [weightedDegree_single, Nat.mul_one, mul_one]; exact ⟨hr, hz⟩
  · rw [mul_zero]; exact ⟨Ideal.zero_mem _, fun _ => rfl⟩

theorem coBd_add {a b : ℕ} {f g : MvPowerSeries V R} (hf : CoBd π w a b f) (hg : CoBd π w a b g) :
    CoBd π w a b (f + g) := fun l => by rw [map_add]; exact Ideal.add_mem _ (hf l) (hg l)

theorem coLo_add {a n : ℕ} {f g : MvPowerSeries V R} (hf : CoLo π w a n f) (hg : CoLo π w a n g) :
    CoLo π w a n (f + g) := fun l => by
  rw [map_add]
  exact ⟨Ideal.add_mem _ (hf l).1 (hg l).1, fun h => by rw [(hf l).2 h, (hg l).2 h, add_zero]⟩

theorem coBd_sum {X : Type} (s : Finset X) {a b : ℕ} (f : X → MvPowerSeries V R)
    (h : ∀ x, CoBd π w a b (f x)) : CoBd π w a b (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro l; rw [Finset.sum_empty, map_zero]; exact Ideal.zero_mem _
  | insert x s hx ih => rw [Finset.sum_insert hx]; exact coBd_add (h x) ih

theorem coLo_sum {X : Type} (s : Finset X) {a n : ℕ} (f : X → MvPowerSeries V R)
    (h : ∀ x, CoLo π w a n (f x)) : CoLo π w a n (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro l; rw [Finset.sum_empty, map_zero]; exact ⟨Ideal.zero_mem _, fun _ => rfl⟩
  | insert x s hx ih => rw [Finset.sum_insert hx]; exact coLo_add (h x) ih
end

section
variable {R : Type} [CommRing R] {I : Ideal R} {V : Type}

theorem isRes_sum {X : Type} (s : Finset X) (f : X → MvPowerSeries V R) (h : ∀ x, IsRes I (f x)) :
    IsRes I (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have := isRes_C (I := I) (ι := V) (0 : R)
    rwa [map_zero] at this
  | insert x s hx ih => rw [Finset.sum_insert hx]; exact (h x).add ih

noncomputable def affineSeries {X : Type} [Fintype X] (ι : X → V) (k : R) (m : X → R) : MvPowerSeries V R :=
  MvPowerSeries.C k + ∑ x, MvPowerSeries.C (m x) * MvPowerSeries.X (ι x)

theorem affineSeries_isRestricted {X : Type} [Fintype X] (ι : X → V) (k : R) (m : X → R) : IsRes I (affineSeries ι k m) :=
  (isRes_C k).add (isRes_sum _ _ fun x => (isRes_C (m x)).mul (isRes_X (ι x)))

theorem restrictedEval_affineSeries [IsAdicComplete I R] {X : Type} [Fintype X] (ι : X → V) (k : R) (m : X → R) (a : V → R) :
    evF I (affineSeries ι k m) a = k + ∑ x, m x * a (ι x) := by
  classical
  have hs : ∀ s : Finset X, IsRes I (∑ x ∈ s, MvPowerSeries.C (m x) * MvPowerSeries.X (ι x)) ∧
      evF I (∑ x ∈ s, MvPowerSeries.C (m x) * MvPowerSeries.X (ι x)) a = ∑ x ∈ s, m x * a (ι x) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      have h0 := isRes_C (I := I) (ι := V) (0 : R)
      have e0 := restricted_eval_C (I := I) (0 : R) a
      rw [map_zero] at h0 e0
      exact ⟨h0, e0⟩
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx]
      have hx' : IsRes I (MvPowerSeries.C (m x) * MvPowerSeries.X (ι x) : MvPowerSeries V R) :=
        (isRes_C (m x)).mul (isRes_X (ι x))
      exact ⟨hx'.add ih.1, by rw [restricted_eval_add hx' ih.1, restricted_eval_mul (isRes_C _) (isRes_X _), restricted_eval_C, restricted_eval_X, ih.2]⟩
  unfold affineSeries
  rw [restricted_eval_add (isRes_C k) (hs _).1, restricted_eval_C, (hs _).2]
end
end PhiModuleTheory.D.AffineSubstitutionBounds
end
section

noncomputable section
namespace PhiModuleTheory.D.WeightedKernelRepresentation
open ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D.ProductIndexAdicSums

variable {B : Type} [CommRing B] (ϖ : B) {J P β : Type} (deg : J × β → ℕ) (ev : J → P → B)

def KWeight (K : J × β → J × β → B) : Prop := ∀ j l, K j l ∈ Ideal.span {ϖ} ^ (deg l - deg j)

theorem wt_iff (K : J × β → J × β → B) :
    KWeight ϖ deg K ↔ ∀ j l, K j l ∈ Ideal.span {ϖ ^ (deg l - deg j)} := by
  simp only [KWeight, Ideal.span_singleton_pow]

def kernelRowProduct (K₁ K₂ : J × β → J × β → B) : J × β → J × β → B :=
  fun j l => adicSum₂ (Ideal.span {ϖ}) fun k => K₁ j k * K₂ k l

open Classical in
def idKer : J × β → J × β → B := fun x y => if x = y then 1 else 0

variable {ϖ deg}

theorem row_null (hfin : ∀ n, {j | deg j ≤ n}.Finite) {K : J × β → J × β → B} (hK : KWeight ϖ deg K)
    (j : J × β) : IsNull (Ideal.span {ϖ}) (K j) :=
  null_of_deg deg hfin _ (deg j) (hK j)

theorem term_wt {K₁ K₂ : J × β → J × β → B} (h₁ : KWeight ϖ deg K₁) (h₂ : KWeight ϖ deg K₂) (j k l : J × β) :
    K₁ j k * K₂ k l ∈ Ideal.span {ϖ} ^ (deg l - deg j) := by
  have := Ideal.mul_mem_mul (h₁ j k) (h₂ k l)
  rw [← pow_add] at this
  exact Ideal.pow_le_pow_right (by omega) this

theorem prod_null (hfin : ∀ n, {j | deg j ≤ n}.Finite) {K₁ K₂ : J × β → J × β → B} (h₁ : KWeight ϖ deg K₁)
    (j l : J × β) : IsNull (Ideal.span {ϖ}) (fun k => K₁ j k * K₂ k l) :=
  null_of_deg deg hfin _ (deg j) fun k => Ideal.mul_mem_right _ _ (h₁ j k)

theorem wt_prod (hc : IsAdicComplete (Ideal.span {ϖ}) B) (hfin : ∀ n, {j | deg j ≤ n}.Finite)
    {K₁ K₂ : J × β → J × β → B} (h₁ : KWeight ϖ deg K₁) (h₂ : KWeight ϖ deg K₂) : KWeight ϖ deg (kernelRowProduct ϖ K₁ K₂) := fun j l =>
  haveI := hc
  nsum_mem_pow (prod_null hfin h₁ j l) fun k => term_wt h₁ h₂ j k l

theorem wt_one : KWeight ϖ deg (idKer (B := B) (J := J) (β := β)) := by
  intro j l
  unfold idKer
  split_ifs with h
  · subst h; simp
  · exact zero_mem _

theorem repr_one [DecidableEq β] : Repr ϖ ev (fun p => p) (fun _ => (1 : Matrix β β B)) idKer := by
  classical
  intro p j b b'
  refine lim_congr (isLimSum_of_support {j} (fun l hl => ?_)) (fun l => rfl) ?_
  · have hl' : j ≠ l := fun h => hl (by simp [h])
    simp [idKer, hl']
  · by_cases hb : b = b'
    · subst hb; simp [idKer]
    · simp [idKer, hb, Ne.symm hb]

theorem repr_mul (hc : IsAdicComplete (Ideal.span {ϖ}) B) (hfin : ∀ n, {j | deg j ≤ n}.Finite) [Fintype β]
    {a₁ a₂ : P → P} {W₁ W₂ : P → Matrix β β B} {K₁ K₂ : J × β → J × β → B} (h₁ : KWeight ϖ deg K₁)
    (h₂ : KWeight ϖ deg K₂) (r₁ : Repr ϖ ev a₁ W₁ K₁) (r₂ : Repr ϖ ev a₂ W₂ K₂) :
    Repr ϖ ev (fun p => a₁ (a₂ p)) (fun p => W₂ p * W₁ (a₂ p)) (kernelRowProduct ϖ K₁ K₂) := by
  have := hc
  intro p j b b'
  show IsLimSum _ _ ((W₂ p * W₁ (a₂ p)) b' b * ev j (a₁ (a₂ p)))
  set q := a₂ p with hq
  have hfin' : ∀ n, {l : J | deg (l, b') ≤ n}.Finite := fun n =>
    (hfin n).preimage (fun _ _ _ _ h => (Prod.ext_iff.mp h).1)
  have hg : IsNull (Ideal.span {ϖ})
      (fun x : (J × β) × J => K₁ (j, b) x.1 * (K₂ x.1 (x.2, b') * ev x.2 p)) :=
    null_of_deg2 deg (fun l => deg (l, b')) hfin hfin' _ (deg (j, b))
      (fun k l => by rw [← mul_assoc]; exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (h₁ _ _)))
      (fun k l => by rw [← mul_assoc]; exact Ideal.mul_mem_right _ _ (term_wt h₁ h₂ _ _ _))
  obtain ⟨L, hL⟩ := hg.exists_limSum
  have hR : IsLimSum (Ideal.span {ϖ}) (fun k : J × β => K₁ (j, b) k * (W₂ p b' k.2 * ev k.1 q)) L :=
    lim_rows hg hL fun k => (r₂ p k.1 k.2 b').mul_left (K₁ (j, b) k)
  have hC : IsLimSum (Ideal.span {ϖ}) (fun l => kernelRowProduct ϖ K₁ K₂ (j, b) (l, b') * ev l p) L :=
    lim_rows (null_swap hg) (lim_swap hL) fun l =>
      lim_congr ((isLimSum_nsum (prod_null hfin h₁ (j, b) (l, b'))).mul_left (ev l p))
        (fun k => by simp only [Prod.swap_prod_mk]; ring) (by simp only [kernelRowProduct]; ring)
  have hf : IsNull (Ideal.span {ϖ}) (fun k : J × β => K₁ (j, b) k * (W₂ p b' k.2 * ev k.1 q)) :=
    (row_null hfin h₁ (j, b)).mono fun _ _ h => Ideal.mul_mem_right _ _ h
  obtain ⟨L₂, hL₂⟩ := hf.exists_limSum
  have hs : IsLimSum (Ideal.span {ϖ}) (fun c : β => W₂ p b' c * (W₁ q c b * ev j (a₁ q))) L₂ :=
    lim_rows (null_swap hf) (lim_swap hL₂) fun c =>
      lim_congr ((r₁ q j b c).mul_left (W₂ p b' c)) (fun m => by simp only [Prod.swap_prod_mk]; ring) rfl
  have e₂ := (lim_fintype (I := Ideal.span {ϖ}) _).unique hs
  have e := hR.unique (e₂ ▸ hL₂)
  refine lim_congr hC (fun l => rfl) ?_
  rw [e, Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ => by ring

theorem repr_unique
    (hid : ∀ c : J → B, IsNull (Ideal.span {ϖ}) c →
      (∀ p, IsLimSum (Ideal.span {ϖ}) (fun l => c l * ev l p) 0) → c = 0)
    {a : P → P} {W : P → β → β → B} {K K' : J × β → J × β → B}
    (hK : ∀ j, IsNull (Ideal.span {ϖ}) (K j)) (hK' : ∀ j, IsNull (Ideal.span {ϖ}) (K' j))
    (r : Repr ϖ ev a W K) (r' : Repr ϖ ev a W K') : K = K' := by
  funext x y
  obtain ⟨j, b⟩ := x
  obtain ⟨l, b'⟩ := y
  have inj : Function.Injective (fun l : J => (l, b')) := fun _ _ h => (Prod.ext_iff.mp h).1
  have h := hid (fun l => K (j, b) (l, b') - K' (j, b) (l, b'))
    (null_sub (null_comp (hK (j, b)) inj) (null_comp (hK' (j, b)) inj)) fun p =>
      lim_congr ((r p j b b').add ((r' p j b b').mul_left (-1))) (fun l => by simp only [Pi.add_apply]; ring)
        (by ring)
  exact sub_eq_zero.mp (congrFun h l)

end PhiModuleTheory.D.WeightedKernelRepresentation

end
end
section

namespace PhiModuleTheory.D
open ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D.ProductIndexAdicSums PhiModuleTheory.D.WeightedKernelRepresentation

theorem ptK : PtK := by
  intro A _ G _ S ϖ 𝔪 B _ _ J P β _ _ deg ev a W hlev hcpl hmem hfin hid h1 hco hgen
  have hgood : ∀ γ ∈ Submonoid.closure S, ∃ K₀ : J × β → J × β → B,
      KWeight (algebraMap A B ϖ) deg K₀ ∧ Repr (algebraMap A B ϖ) ev (a γ) (W γ) K₀ := by
    intro γ hγ
    induction hγ using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨K₀, hw, hr⟩ := hgen x hx
      exact ⟨K₀, (wt_iff _ _ _).mpr hw, hr⟩
    | one =>
      have ea : a 1 = fun p => p := funext fun p => (h1 p).1
      have eW : W 1 = fun _ => 1 := funext fun p => (h1 p).2
      exact ⟨idKer, wt_one, by rw [ea, eW]; exact repr_one ev⟩
    | mul x y hx hy ihx ihy =>
      obtain ⟨K₁, w₁, r₁⟩ := ihx
      obtain ⟨K₂, w₂, r₂⟩ := ihy
      have ea : a (x * y) = fun p => a x (a y p) := funext fun p => (hco x hx y hy p).1
      have eW : W (x * y) = fun p => W y p * W x (a y p) := funext fun p => (hco x hx y hy p).2
      exact ⟨kernelRowProduct _ K₁ K₂, wt_prod hcpl hlev w₁ w₂, by
        rw [ea, eW]; exact repr_mul ev hcpl hlev w₁ w₂ r₁ r₂⟩
  choose K hKw hKr using fun γ : Submonoid.closure S => hgood γ.1 γ.2
  have huniq : ∀ γ K₀, (∀ j, IsNull (Ideal.span {algebraMap A B ϖ}) (K₀ j)) →
      Repr (algebraMap A B ϖ) ev (a γ.1) (W γ.1) K₀ → K γ = K₀ := fun γ K₀ hK₀ hr =>
    repr_unique ev hid (row_null hlev (hKw γ)) hK₀ (hKr γ) hr
  refine ⟨K, ⟨hlev, hcpl, hmem, hfin, fun δ j l => (wt_iff _ _ _).mp (hKw δ) j l, ?_, ?_⟩, hKr, huniq⟩
  · have e : K 1 = idKer := huniq 1 idKer (row_null hlev wt_one) (by
      have ea : a (1 : Submonoid.closure S).1 = fun p => p := funext fun p => (h1 p).1
      have eW : W (1 : Submonoid.closure S).1 = fun _ => 1 := funext fun p => (h1 p).2
      rw [ea, eW]; exact repr_one ev)
    intro j l
    rw [e]
    classical
    constructor
    · intro h; simp [idKer, h]
    · intro h; simp [idKer, h]
  · intro δ δ' j l
    have e : K (δ * δ') = kernelRowProduct _ (K δ) (K δ') :=
      huniq _ _ (row_null hlev (wt_prod hcpl hlev (hKw δ) (hKw δ'))) (by
        have ea : a (δ * δ').1 = fun p => a δ.1 (a δ'.1 p) := funext fun p => (hco _ δ.2 _ δ'.2 p).1
        have eW : W (δ * δ').1 = fun p => W δ'.1 p * W δ.1 (a δ'.1 p) :=
          funext fun p => (hco _ δ.2 _ δ'.2 p).2
        rw [ea, eW]; exact repr_mul ev hcpl hlev (hKw δ) (hKw δ') (hKr δ) (hKr δ'))
    rw [e]
    have := hcpl
    exact isLimSum_nsum (prod_null hlev (hKw δ) j l)

end PhiModuleTheory.D
end
