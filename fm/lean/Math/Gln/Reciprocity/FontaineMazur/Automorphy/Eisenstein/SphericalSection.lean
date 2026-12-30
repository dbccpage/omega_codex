import Gln.Reciprocity.FontaineMazur.Automorphy.Eisenstein.Grade
import Gln.Reciprocity.FontaineMazur.Automorphy.Hecke.Levi
import Gln.Reciprocity.FontaineMazur.Automorphy.ShalikaSeries.ConstantTerms

noncomputable section

open Filter MeasureTheory FontaineMazurTheory.Automorphy.Hecke
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct)
open scoped Classical

namespace FontaineMazurTheory.Automorphy.Eisenstein

variable {K : Type} [Field K] [NumberField K] {v : Place K} {n k l N : ℕ} {g p c r κ : G K (k + l)} {m m' : G K k × G K l}

theorem adele_ext {x y : Adele K} (h : x.1 = y.1) (h' : ∀ v, at_ v x = at_ v y) : x = y := Prod.ext h (AutomorphicRepresentationsGL.ext_ev h')

theorem exists_infinite_eq (x : GL (Fin n) (ArchimedeanCompletionProduct K)) : ∃ g : G K n, infinite g = x ∧ ∀ v, component v g = 1 := by
  let f : GL (Fin n) (ArchimedeanCompletionProduct K) →* Matrix (Fin n) (Fin n) (Adele K) :=
    ⟨⟨fun x => .of fun i j => (x.val i j, if i = j then 1 else 0), by
      ext1 i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]⟩, fun x y => by
      ext1 i j; refine Prod.ext ?_ ?_ <;> simp [Matrix.mul_apply, Prod.fst_sum, Prod.snd_sum]⟩
  refine ⟨f.toHomUnits x, Units.ext rfl, fun v => Units.ext (Matrix.ext fun i j => ?_)⟩
  change AutomorphicRepresentationsGL.ev v (if i = j then 1 else 0) = if i = j then 1 else 0
  split_ifs <;> simp

theorem hasLevel_of_components {g : G K n} (h : ∀ v, component v g = 1) : HasLevel N g := by
  have e {g : G K n} {v} (h : component v g = component v 1) (i j) : at_ v (g.val i j) = at_ v ((1 : G K n).val i j) :=
    congrArg (·.val i j) h
  exact ⟨fun v i j => by simp [e ((h v).trans (map_one _).symm)], fun v i j => by
    rw [e (by simp [h])]; exact IsIntegral.one v i j⟩

theorem hasLevel_single (hv : ¬Divides v N) {x : Local v n} (hx : x ∈ RamanujanSelberg.KO v n) : HasLevel N (single v x) :=
  hasLevel_of_away (single_mem_away hv x) (single_mem_unitsOff hx)

theorem displacement_congr {g h : G K n} (e : infinite g = infinite h) : displacement g = displacement h := by
  simp only [displacement, archNorm_eq, map_sub, show arch g.val = arch h.val from congrArg Units.val e]

namespace HasLevi

protected theorem infinite (h : HasLevi p m) : HasLevi (infinite p) (infinite m.1, infinite m.2) := h.map _

protected theorem component (h : HasLevi p m) (v) : HasLevi (component v p) (component v m.1, component v m.2) := h.map _

theorem of_components (h : HasLevi (infinite p) (infinite m.1, infinite m.2))
    (h' : ∀ v, HasLevi (component v p) (component v m.1, component v m.2)) : HasLevi p m :=
  ⟨Matrix.ext fun i j => adele_ext (congrFun₂ h.1 i j) fun v => congrFun₂ (h' v).1 i j,
    Matrix.ext fun i j => adele_ext (congrFun₂ h.2 i j) fun v => congrFun₂ (h' v).2 i j,
    Matrix.ext fun i j => adele_ext (congrFun₂ h.3 i j) fun v => congrFun₂ (h' v).3 i j⟩

protected theorem single {p : Local v (k + l)} {m} (h : HasLevi p m) : HasLevi (single v p) (single v m.1, single v m.2) := by
  refine of_components (by simpa using! hasLevi_one) fun w => ?_
  obtain rfl | ne := eq_or_ne w v
  · simpa
  · simpa [component_single_ne ne] using! hasLevi_one

theorem sub_one₁ (h : HasLevi p m) (i j) : (m.1.val - 1) i j = (p.val - 1) (Fin.castAdd l i) (Fin.castAdd l j) := by
  simp [entry₁₁, h.1, Matrix.one_apply]

theorem sub_one₂ (h : HasLevi p m) (i j) : (m.2.val - 1) i j = (p.val - 1) (Fin.natAdd k i) (Fin.natAdd k j) := by
  simp [entry₂₂, h.3, Matrix.one_apply]

theorem hasLevel (h : HasLevi p m) (level : HasLevel N p) : HasLevel N m.1 ∧ HasLevel N m.2 :=
  ⟨⟨fun v i j => h.sub_one₁ i j ▸ level.1 v _ _, (show b₁₁ p⁻¹ = (m.1⁻¹).val from h.inv.1) ▸ fun v _ _ => level.2 v _ _⟩,
    fun v i j => h.sub_one₂ i j ▸ level.1 v _ _, (show b₂₂ p⁻¹ = (m.2⁻¹).val from h.inv.3) ▸ fun v _ _ => level.2 v _ _⟩

theorem displacement_le (h : HasLevi p m) : displacement m.1 ≤ displacement p ∧ displacement m.2 ≤ displacement p := by
  constructor <;> refine (archNorm_le_iff (displacement_nonneg p)).2 fun i => ?_
  · refine le_trans ?_ (sum_le_archNorm _ (Fin.castAdd l i))
    simp only [h.sub_one₁, Fin.sum_univ_add]
    exact le_add_of_nonneg_right (by positivity)
  · refine le_trans ?_ (sum_le_archNorm _ (Fin.natAdd k i))
    simp only [h.sub_one₂, Fin.sum_univ_add]
    exact le_add_of_nonneg_left (by positivity)

theorem degree_eq (h : HasLevi p m) : degree p = degree m.1 + degree m.2 :=
  (degree_congr (h.det.trans (det_levi m).symm)).trans (degree_levi m)

end HasLevi

theorem radical_eq_shear {R : Type} [CommRing R] (x : Fin (k + l) → Fin (k + l) → R) :
    radical k x = shear fun i j => x (Fin.castAdd l i) (Fin.natAdd k j) := by
  ext i j
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp [val_radical, cornerBlock, val_shear, Matrix.one_apply, (castAdd_lt_natAdd ..).ne, (castAdd_lt_natAdd ..).ne',
      fun i : Fin k => i.2.not_ge]

theorem hasLevi_dual_radical (x : Fin (k + l) → Fin (k + l) → Adele K) : HasLevi (dual (radical k x)) 1 := by
  constructor <;> simp only [b₁₁, b₁₂, b₂₂, val_dual, radical_eq_shear, ← shear_neg] <;> ext1 i j <;>
    simp [val_shear, Matrix.one_apply, eq_comm]

theorem HasLevi.exists_eq (h : HasLevi p m) : ∃ x, p = dual (radical k x) * levi m := by
  have q := h.mul (hasLevi_levi m).inv
  simp only [← mul_inv_eq_iff_eq_mul]
  generalize p * (levi m)⁻¹ = u at q
  rw [mul_inv_cancel] at q
  have q' := hasLevi_dual_radical fun i j => -u.val j i
  refine ⟨_, ext_blocks (q.1.trans q'.1.symm) (q.2.trans q'.2.symm) ?_ (q.3.trans q'.3.symm)⟩
  simp only [b₂₁, val_dual, radical_eq_shear, ← shear_neg]
  ext1 i j; simp [val_shear]

structure InCell (N : ℕ) (c : G K (k + l)) : Prop where
  near : c ∈ near K (k + l) N
  eq : ∃ w, infinite c = shear w

theorem InCell.congr (h : InCell N c) (level : HasLevel N g) (e : infinite g = infinite c) : InCell N g :=
  ⟨⟨level, displacement_congr e ▸ h.1.2⟩, e ▸ h.2⟩

theorem inCell_one : InCell N (1 : G K (k + l)) := ⟨one_mem_near N, 0, by simp⟩

theorem InCell.degree_eq (h : InCell N c) : degree c = 0 := by
  obtain ⟨w, e⟩ := h.2
  have level : HasLevel N (shear fun i j => ((w i j, 0) : Adele K)) :=
    hasLevel_of_components fun v => (map_shear _ _).trans shear_zero
  have := (level.symm.mul h.1.1).degree_eq (displacement_eq_zero.2 (by
    rw [map_mul, map_inv, inv_mul_eq_one, e]; exact map_shear _ _))
  rwa [degree_mul, degree_inv, degree_congr (h := (1 : G K k)) (det_shear.trans (by simp)), degree_one, neg_zero, zero_add] at this

def Lies (N : ℕ) (g : G K (k + l)) (m : G K k × G K l) : Prop := ∃ p c, HasLevi p m ∧ InCell N c ∧ g = p * c

theorem exists_iwasawa (h : r ∈ away K (k + l) N) : ∃ p m κ, HasLevi p m ∧ HasLevel N κ ∧ infinite κ = 1 ∧ r = p * κ := by
  refine away_induction (P := fun r : G K (k + l) => ∃ p m κ, HasLevi p m ∧ HasLevel N κ ∧ infinite κ = 1 ∧ r = p * κ)
    ⟨1, 1, 1, hasLevi_one, .one N, map_one _, by simp⟩ ?_ h
  rintro v x _ hv - - ⟨p, m, κ, hp, level, e, rfl⟩
  rw [← mul_assoc, single_mul]
  generalize (component v p)⁻¹ * x * component v p = y
  obtain ⟨a, ha, hy⟩ := leviPart_spec y
  exact ⟨_, _, _, hp.mul hy.single, (hasLevel_single hv ha).symm.mul level, by simp [e], by simp [mul_assoc]⟩

namespace Lies

theorem left (h : Lies N g m) (hp : HasLevi p m') : Lies N (p * g) (m' * m) :=
  let ⟨_, c, a, b, e⟩ := h
  ⟨_, c, hp.mul a, b, by rw [e, mul_assoc]⟩

theorem right (h : Lies N g m) (level : HasLevel N κ) (one : infinite κ = 1) : Lies N (g * κ) m :=
  let ⟨p, c, a, b, e⟩ := h
  ⟨p, c * κ, a, b.congr (b.1.1.mul level) (by simp [one]), by rw [e, mul_assoc]⟩

theorem degree_eq (h : Lies N g m) : degree g = degree m.1 + degree m.2 := by
  obtain ⟨p, c, a, b, rfl⟩ := h
  simp [a.degree_eq, b.degree_eq]

theorem of_mul_away (h : Lies N (g * r) m) (hr : r ∈ away K (k + l) N) : ∃ m, Lies N g m := by
  obtain ⟨p, c, a, b, e⟩ := h
  obtain ⟨p', m', κ, hp, level, one, e'⟩ := exists_iwasawa (N := N) (r := c * r⁻¹ * c⁻¹)
    ⟨by simp [hr.1], fun v hv => by simp [hr.2.1 v hv], hr.2.2.mono fun v h => by simp [h]⟩
  refine ⟨_, _, κ * c, a.mul hp, b.congr (level.mul b.1.1) (by simp [one]), ?_⟩
  rw [mul_assoc, ← mul_assoc p', ← e', eq_mul_inv_of_mul_eq e]; group

theorem exists_single (h : Lies N g m) (hv : ¬Divides v N) (one : component v g = 1) :
    ∃ m, Lies N g m ∧ component v m.1 = 1 ∧ component v m.2 = 1 ∧
      ∀ y, Lies N (g * single v y) (m.1 * single v (leviPart y).1, m.2 * single v (leviPart y).2) := by
  obtain ⟨p, c, m, a, b, hc, rfl⟩ : ∃ p c m, HasLevi p m ∧ InCell N c ∧ component v c = 1 ∧ g = p * c := by
    obtain ⟨p, c, a, b, rfl⟩ := h
    rw [map_mul] at one
    refine ⟨_, single v (component v p) * c, _, a.mul (a.component v).single.inv,
      b.congr ((hasLevel_single hv ?_).mul b.1.1) (by simp), by simpa, by group⟩
    exact eq_inv_of_mul_eq_one_left one ▸ inv_mem (mem_unitsOff_of_hasLevel b.1.1 v hv)
  rw [map_mul, hc, mul_one] at one
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 ((a.component v).unique (one ▸ hasLevi_one))
  refine ⟨m, ⟨p, c, a, b, rfl⟩, e₁, e₂, fun y => ?_⟩
  obtain ⟨κ, hκ, hy⟩ := leviPart_spec y
  exact ⟨_, _, a.mul hy.single, b.congr ((hasLevel_single hv hκ).symm.mul b.1.1) (by simp),
    by simp [mul_assoc, (commute_single hc y).eq]⟩

end Lies

def OfLevel {Y : Type} (N : ℕ) (F : G K n → Y) : Prop := ∀ κ, HasLevel N κ → infinite κ = 1 → ∀ g, F (g * κ) = F g

theorem OfLevel.isSpherical {F : G K n → ℂ} (h : OfLevel N F) : IsSpherical N F :=
  isSpherical_of_level fun u a b => h u a (displacement_eq_zero.1 b)

theorem ofLevel_degree : OfLevel N (degree : G K n → ℝ) := fun κ a b g => by simp [a.degree_eq (displacement_eq_zero.2 b)]

def OfLevel₂ {Y : Type} (N : ℕ) (F : G K k × G K l → Y) : Prop :=
  (∀ y, OfLevel N fun x => F (x, y)) ∧ ∀ x, OfLevel N fun y => F (x, y)

theorem OfLevel₂.eq {Y : Type} {F : G K k × G K l → Y} (hF : OfLevel₂ N F) (h : Lies N g m) (h' : Lies N g m') : F m' = F m := by
  obtain ⟨p, c, a, ⟨b, w, hw⟩, rfl⟩ := h
  obtain ⟨p', c', a', ⟨b', w', hw'⟩, e⟩ := h'
  have q := a.inv.mul a'
  rw [show p⁻¹ * p' = c * c'⁻¹ by rw [eq_mul_inv_of_mul_eq e.symm]; group] at q
  obtain ⟨l₁, l₂⟩ := q.hasLevel (b.1.mul b'.1.symm)
  have inf := q.infinite
  rw [map_mul, map_inv, hw, hw', ← shear_neg, ← shear_add] at inf
  simpa using (hF.1 _ _ l₁ (Units.ext (inf.1.symm.trans b₁₁_shear)) m.1).trans
    (hF.2 m.1 _ l₂ (Units.ext (inf.3.symm.trans b₂₂_shear)) m.2)

def sec (N : ℕ) (F : G K k × G K l → ℂ) (g : G K (k + l)) : ℂ := if h : ∃ m, Lies N g m then F h.choose else 0

variable {F : G K k × G K l → ℂ}

theorem sec_eq_zero (h : ¬∃ m, Lies N g m) : sec N F g = 0 := dif_neg h

theorem exists_of_sec_ne_zero (h : sec N F g ≠ 0) : ∃ m, Lies N g m ∧ F m ≠ 0 :=
  let ⟨e, ne⟩ := dite_ne_right_iff.1 h
  ⟨_, e.choose_spec, ne⟩

theorem norm_sec_le {M : ℝ} (hM : 0 ≤ M) (h : ∀ m, Lies N g m → ‖F m‖ ≤ M) : ‖sec N F g‖ ≤ M := by
  unfold sec; split_ifs with e
  exacts [h _ e.choose_spec, by simpa]

theorem sec_eq (hF : OfLevel₂ N F) (h : Lies N g m) : sec N F g = F m :=
  have e : ∃ m, Lies N g m := ⟨m, h⟩
  (dif_pos e).trans (hF.eq h e.choose_spec)

theorem sec_mul (hF : OfLevel₂ N F) (hp : HasLevi p m) (g) : sec N F (p * g) = sec N (fun y => F (m * y)) g := by
  by_cases h : ∃ m, Lies N g m
  · rw [sec_eq hF (h.choose_spec.left hp), sec, dif_pos h]
  · rw [sec_eq_zero h, sec_eq_zero fun ⟨_, e⟩ => h ⟨_, inv_mul_cancel_left p g ▸ e.left hp.inv⟩]

theorem ofLevel_sec (F : G K k × G K l → ℂ) : OfLevel N (sec N F) := fun κ a b g => by
  have e : Lies N (g * κ) = Lies N g :=
    funext fun m => propext ⟨fun h => by simpa using h.right a.symm (by simp [b]), (·.right a b)⟩
  exact congrArg (fun P : G K k × G K l → Prop => if h : ∃ m, P m then F h.choose else 0) e

theorem measurableSet_lies (hN : 0 < N) {s : Set (G K k × G K l)} (hs : IsClosed s) :
    MeasurableSet {g | ∃ m ∈ s, Lies N g m} := by
  have inf : Continuous (infinite : G K (k + l) → _) := Continuous.units_map _ (continuous_id.matrix_map continuous_fst)
  have cell : IsClosed {c : G K (k + l) | InCell N c} := by
    have : Continuous fun c : G K (k + l) => (infinite c).val := Units.continuous_val.comp inf
    convert (isClosed_near hN).inter (isClosed_eq inf
      (continuous_shear.comp (this.matrix_submatrix (Fin.castAdd l) (Fin.natAdd k)))) using 1
    ext c
    exact ⟨fun ⟨a, w, e⟩ => ⟨a, e.trans (congrArg shear ((congrArg b₁₂ e).trans b₁₂_shear).symm)⟩, fun h => ⟨h.1, _, h.2⟩⟩
  have para : IsClosed {x : G K (k + l) × G K k × G K l | HasLevi x.1 x.2} := by
    have : Continuous fun x : G K (k + l) × G K k × G K l => x.1.val := Units.continuous_val.comp continuous_fst
    simp only [show ∀ (p : G K (k + l)) m, HasLevi p m ↔ b₁₁ p = m.1.val ∧ b₁₂ p = 0 ∧ b₂₂ p = m.2.val from
      fun _ _ => ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩]
    exact (isClosed_eq (this.matrix_submatrix _ _) (Units.continuous_val.comp continuous_snd.fst)).and
      ((isClosed_eq (this.matrix_submatrix _ _) continuous_const).and
        (isClosed_eq (this.matrix_submatrix _ _) (Units.continuous_val.comp continuous_snd.snd)))
  have sigma (n) : SigmaCompactSpace (G K n) := ⟨fun N => ball K n (N + 1), fun N => isCompact_ball N.succ_pos,
    Set.iUnion_eq_univ_iff.2 fun g =>
      let ⟨N, h, pos⟩ := ((eventually_mem_ball g).and (eventually_ge_nat 1)).exists
      ⟨N - 1, by rwa [Nat.sub_add_cancel pos]⟩⟩
  obtain ⟨C, compact, e⟩ := (isSigmaCompact_univ.of_isClosed_subset ((para.inter (hs.preimage continuous_snd)).prod cell)
    (Set.subset_univ _)).image (continuous_fst.fst.mul continuous_snd)
  convert MeasurableSet.iUnion fun i => (compact i).measurableSet using 1
  rw [e]; ext g
  exact ⟨fun ⟨m, hm, p, c, a, b, e⟩ => ⟨((p, m), c), ⟨⟨a, hm⟩, b⟩, e.symm⟩,
    fun ⟨_, ⟨⟨a, hm⟩, b⟩, e⟩ => ⟨_, hm, _, _, a, b, e.symm⟩⟩

theorem measurable_sec (hN : 0 < N) (hF : OfLevel₂ N F) (cont : Continuous F) : Measurable (sec N F) := by
  refine measurable_of_isClosed fun s hs => ?_
  convert (measurableSet_lies hN (hs.preimage cont)).union
    ((measurableSet_lies hN isClosed_univ).compl.inter (.const (0 ∈ s))) using 1
  ext g
  refine ⟨fun mem => ?_, fun h => h.elim (fun ⟨m, a, b⟩ => ?_) fun h => ?_⟩
  · by_cases h : ∃ m, Lies N g m
    · exact .inl (h.imp fun m h => ⟨by rwa [Set.mem_preimage, ← sec_eq hF h], h⟩)
    · exact .inr ⟨fun ⟨m, _, e⟩ => h ⟨m, e⟩, by rwa [Set.mem_preimage, sec_eq_zero h] at mem⟩
  · rwa [Set.mem_preimage, sec_eq hF b]
  · rw [Set.mem_preimage, sec_eq_zero fun ⟨m, e⟩ => h.1 ⟨m, trivial, e⟩]; exact h.2

def degrees (m : G K k × G K l) : ℝ × ℝ := (degree m.1, degree m.2)

variable (k l) in
def modulus (s : ℝ × ℝ) : ℂ := Real.exp ((l * s.1 - k * s.2) / 2)

def product (φ₁ : G K k → ℂ) (φ₂ : G K l → ℂ) (A : ℝ × ℝ → ℂ) (m : G K k × G K l) : ℂ :=
  modulus k l (degrees m) * A (degrees m) * (φ₁ m.1 * φ₂ m.2)

variable {φ₁ : G K k → ℂ} {φ₂ : G K l → ℂ} {A : ℝ × ℝ → ℂ}

theorem weight_ne_zero (h : product φ₁ φ₂ A m ≠ 0) : A (degrees m) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h)

theorem ofLevel_product (h₁ : OfLevel N φ₁) (h₂ : OfLevel N φ₂) (A) : OfLevel₂ N (product φ₁ φ₂ A) :=
  ⟨fun y κ a b g => by simp only [product, degrees, ofLevel_degree κ a b, h₁ κ a b],
    fun y κ a b g => by simp only [product, degrees, ofLevel_degree κ a b, h₂ κ a b]⟩

theorem continuous_product (h₁ : Continuous φ₁) (h₂ : Continuous φ₂) (hA : Continuous A) : Continuous (product φ₁ φ₂ A) := by
  unfold product modulus degrees; fun_prop

def spread (X : ℝ) (c : (Place K →₀ ℕ) → ℂ) (d : ℝ × ℝ) (A : ℝ × ℝ → ℂ) (s : ℝ × ℝ) : ℂ :=
  ∑ e ∈ below K X, c e * A (s + logNorm e • d)

theorem exists_of_spread_ne_zero {X : ℝ} {c : (Place K →₀ ℕ) → ℂ} {d s} (h : spread X c d A s ≠ 0) :
    ∃ t ≥ (0 : ℝ), A (s + t • d) ≠ 0 :=
  let ⟨e, _, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  ⟨_, logNorm_nonneg e, right_ne_zero_of_mul ne⟩

theorem degreeLE_sec {D : ℝ} (hA : ∀ s, A s ≠ 0 → s.1 + s.2 ≤ D) : DegreeLE D (sec N (product φ₁ φ₂ A)) := fun _ ne =>
  let ⟨_, h, ne⟩ := exists_of_sec_ne_zero ne
  h.degree_eq.trans_le (hA _ (weight_ne_zero ne))

theorem raise_sec {a : Place K → Fin n → ℂ} {β τ} {D X : ℝ} (ha : Omits N a) (le : ∀ v i, ‖a v i‖ ≤ 1) (h₁ : OfLevel N φ₁)
    (h₂ : OfLevel N φ₂) (e₁ : ∀ v, ¬Divides v N → IsEigenAt v (β v) φ₁) (e₂ : ∀ v, ¬Divides v N → IsEigenAt v (τ v) φ₂)
    (hA : ∀ s, A s ≠ 0 → s.1 + s.2 ≤ D) (pos : 0 ≤ X) (hX : D ≤ degree g + X) : raise a (sec N (product φ₁ φ₂ A)) g =
      sec N (product φ₁ φ₂ (spread X (coefficient (tensor a β)) (1, 0) (spread X (coefficient (tensor a τ)) (0, 1) A))) g := by
  have level := ofLevel_product h₁ h₂
  have deg := degreeLE_sec (N := N) (φ₁ := φ₁) (φ₂ := φ₂) hA
  have sph := (ofLevel_sec (N := N) (product φ₁ φ₂ A)).isSpherical
  obtain ⟨_, mass⟩ := exists_hasMass_weighted K (k + l) n
  replace mass := mass N a 1 1 X ha le (by simp) pos
  rw [raise_eq_act deg a hX]
  by_cases h : ∃ m, Lies N g m
  swap
  · rw [sec_eq_zero h]
    exact mass.act_eq_zero fun r hr => sec_eq_zero fun ⟨_, e⟩ => h (e.of_mul_away hr.1)
  obtain ⟨m, h⟩ := h
  rw [h.degree_eq] at hX
  rw [sec_eq (level _) h]
  obtain ⟨p, c, hp, hc, rfl⟩ := h
  rw [act_right (weighted_mem ha 1 X) sph (mem_unitsOff_of_hasLevel hc.1.1),
    mass.act_congr (F' := sec N (product φ₁ φ₂ A)) (g' := levi m) fun r hr => by
      obtain ⟨p', m', κ, hp', a, b, rfl⟩ := exists_iwasawa hr.1
      rw [sec_eq (level A) ⟨_, _, hp.mul hp', hc.congr (a.mul hc.1.1) (by simp [b]), by group⟩,
        sec_eq (level A) ⟨_, _, (hasLevi_levi m).mul hp', inCell_one.congr a (by simp [b]), by group⟩],
    ← raise_eq_act deg a (by rwa [degree_levi])]
  have back (f : G K (k + l) → ℂ) (m) : f (levi m) = modulus k l (degrees m) * descend (-1) f m := by
    rw [descend, modulus, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    simp only [degrees, neg_one_mul, neg_div, add_neg_cancel]; simp
  have down (x y) : descend (-1) (sec N (product φ₁ φ₂ A)) (x, y) = φ₁ x * (A (degree x, degree y) * φ₂ y) := by
    refine mul_left_cancel₀ (a := modulus k l (degrees (x, y))) (by simp [modulus]) ?_
    rw [← back, sec_eq (level A) ⟨_, 1, hasLevi_levi _, inCell_one, (mul_one _).symm⟩]
    simp only [product, degrees]; ring
  let B (t : ℝ) := ∑ᶠ e, A (t, degree m.2 + logNorm e) * coefficient (tensor a τ) e
  have hB (t) (ne : B t ≠ 0) : t ≤ D - degree m.2 := by
    obtain ⟨e, ne⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero ne)
    linarith [show t + (degree m.2 + logNorm e) ≤ D from hA _ (left_ne_zero_of_mul ne), logNorm_nonneg e]
  have inner (x) : raise a (fun y => φ₁ x * (A (degree x, degree y) * φ₂ y)) m.2 = φ₂ m.2 * (B (degree x) * φ₁ x) := by
    rw [raise_const_mul, raise_eigen (f := fun t => A (degree x, t)) ha e₂ fun t ne => le_sub_left_of_add_le (hA _ ne)]
    ring
  have cut (t) (ht : degree m.1 ≤ t) : B t = spread X (coefficient (tensor a τ)) (0, 1) A (t, degree m.2) := by
    refine (finsum_eq_sum_of_support_subset (s := below K X) _ fun e ne => mem_below.2 ?_).trans (by simp [spread, mul_comm])
    linarith [show t + (degree m.2 + logNorm e) ≤ D from hA _ (left_ne_zero_of_mul ne)]
  rw [back (raise a _), descend_raise (.inr ⟨rfl, fun x g => by simp [sec_mul (level A) (hasLevi_dual_radical x)]⟩) ha deg sph]
  simp only [down, inner]
  rw [raise_const_mul, raise_eigen ha e₁ hB, finsum_eq_sum_of_support_subset (s := below K X) _ fun e ne =>
    mem_below.2 (by linarith [hB _ (left_ne_zero_of_mul ne)]), product, spread]
  simp only [fun e : Place K →₀ ℕ => cut _ (le_add_of_nonneg_right (logNorm_nonneg e)), degrees, Prod.smul_mk, smul_eq_mul,
    mul_one, mul_zero, Prod.mk_add_mk, add_zero, mul_comm (coefficient _ _)]
  ring

end FontaineMazurTheory.Automorphy.Eisenstein
