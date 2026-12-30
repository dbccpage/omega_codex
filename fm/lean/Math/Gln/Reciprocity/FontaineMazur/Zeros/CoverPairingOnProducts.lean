import Gln.Reciprocity.FontaineMazur.Cover.Defs
import Gln.Reciprocity.FontaineMazur.WeilPairing.Conductor.ContinuousSpectrum

noncomputable section

open MeasureTheory Real Set Filter Topology
open scoped ContDiff

namespace FontaineMazurTheory.Zeros

open Cover

variable {K : Type} {D E : ℝ → ℝ} {c c' : K → ℝ}

def outer (D : ℝ → ℝ) (c : K → ℝ) (x : Pt K) : ℝ := D x.u * c x.sheet

@[simp] theorem outer_one (D : ℝ → ℝ) : outer D (1 : K → ℝ) = base D := funext fun _ => mul_one _

variable [Group K] [SheetGroup K] {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def entries (κ : K) (i j : Fin (SheetGroup.rank K)) : ℝ := SheetGroup.rep κ i j

theorem continuous_entries : Continuous (entries (K := K)) := SheetGroup.continuous_rep

theorem injective_entries : Function.Injective (entries (K := K)) := SheetGroup.injective_rep

def IsSmoothInEntries (c : K → X) : Prop := ∃ f, ContDiff ℝ ∞ f ∧ ∀ κ, c κ = f (entries κ)

namespace IsSmoothInEntries

variable {a a' : K → X} {b : K → Y}

theorem const (x : X) : IsSmoothInEntries fun _ : K => x := ⟨_, contDiff_const, fun _ => rfl⟩

theorem comp (ha : IsSmoothInEntries a) {F : X → Y} (hF : ContDiff ℝ ∞ F) : IsSmoothInEntries fun κ => F (a κ) :=
  let ⟨_, hf, eq⟩ := ha
  ⟨_, hF.comp hf, fun κ => congrArg F (eq κ)⟩

theorem comp₂ (ha : IsSmoothInEntries a) (hb : IsSmoothInEntries b) {F : X × Y → Z} (hF : ContDiff ℝ ∞ F) :
    IsSmoothInEntries fun κ => F (a κ, b κ) :=
  let ⟨_, hf, eq⟩ := ha
  let ⟨_, hg, eq'⟩ := hb
  ⟨_, hF.comp (hf.prodMk hg), fun κ => by simp only [eq, eq', Function.comp]⟩

theorem add (ha : IsSmoothInEntries a) (ha' : IsSmoothInEntries a') : IsSmoothInEntries (a + a') := ha.comp₂ ha' contDiff_add

theorem sub (ha : IsSmoothInEntries a) (ha' : IsSmoothInEntries a') : IsSmoothInEntries (a - a') := ha.comp₂ ha' (contDiff_fst.sub contDiff_snd)

theorem smul (ha : IsSmoothInEntries a) (r : ℝ) : IsSmoothInEntries (r • a) := ha.comp (contDiff_const_smul r)

theorem one : IsSmoothInEntries (1 : K → ℝ) := const 1

protected theorem continuous (ha : IsSmoothInEntries a) : Continuous a :=
  let ⟨_, hf, eq⟩ := ha
  (hf.continuous.comp continuous_entries).congr fun κ => (eq κ).symm

theorem of_finite [Finite K] (a : K → X) : IsSmoothInEntries a := by
  have := Fintype.ofFinite K
  have bump (κ : K) := exists_contDiff_tsupport_subset (n := ⊤)
    ((toFinite (entries '' {κ}ᶜ)).isClosed.compl_mem_nhds (x := entries κ) (by rw [injective_entries.mem_set_image]; simp))
  choose f support _ smooth _ one using bump
  refine ⟨fun m => ∑ κ, f κ m • a κ, .sum fun κ _ => (smooth κ).smul contDiff_const, fun κ => ?_⟩
  dsimp only
  rw [Fintype.sum_eq_single κ, one, one_smul]
  intro κ' ne
  rw [image_eq_zero_of_notMem_tsupport fun h => support κ' h ⟨κ, ne.symm, rfl⟩, zero_smul]

end IsSmoothInEntries

theorem isTest_outer (hD : Weil.IsTest D) (hc : IsSmoothInEntries c) : IsTest (outer D c) := by
  obtain ⟨f, hf, eq⟩ := hc
  refine ⟨⟨_, hD.contDiff.fst'.mul hf.snd', fun x => congrArg _ (eq _)⟩, ?_⟩
  refine .intro (Pt.isometryProd.toHomeomorph.isCompact_preimage.2 (IsCompact.prod hD.hasCompactSupport isCompact_univ))
    fun x out => ?_
  exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport fun h => out ⟨h, trivial⟩) _

theorem deg_outer (D : ℝ → ℝ) (c : K → ℝ) : deg (outer D c) = Weil.deg D * ∫ κ, c κ := Pt.integral_mul D c

theorem wt_outer (D : ℝ → ℝ) (c : K → ℝ) : wt (outer D c) = Weil.wt D * ∫ κ, c κ := by
  simp only [wt, outer, ← mul_assoc]
  exact Pt.integral_mul (fun u => exp u * D u) c

omit [SheetGroup K] in
theorem reflect_outer (D : ℝ → ℝ) (c : K → ℝ) : reflect (outer D c) = outer (Weil.reflect D) fun κ => c κ⁻¹ := by
  ext x
  simp [reflect, outer, Weil.reflect, Pt.freq, exp_neg, mul_assoc]

variable (Q : Form K) (law : FrobeniusLaw K)

def atOne (c : K → ℝ) (D : ℝ → ℝ) : ℝ := Q (outer D c) 1

theorem isTestLinear_atOne (hc : IsSmoothInEntries c) : Weil.IsTestLinear (atOne Q c) where
  add hD hE := (congrArg (Q · 1) (funext fun _ => add_mul ..)).trans (Q.map_add (isTest_outer hD hc) (isTest_outer hE hc) 1)
  smul hD r := (congrArg (Q · 1) (funext fun _ => mul_assoc ..)).trans (Q.map_smul (isTest_outer hD hc) r 1)

theorem atOne_add (hc : IsSmoothInEntries c) (hc' : IsSmoothInEntries c') (hD : Weil.IsTest D) :
    atOne Q (c + c') D = atOne Q c D + atOne Q c' D :=
  (congrArg (Q · 1) (funext fun _ => mul_add ..)).trans (Q.map_add (isTest_outer hD hc) (isTest_outer hD hc') 1)

theorem atOne_sub (hc : IsSmoothInEntries c) (hc' : IsSmoothInEntries c') (hD : Weil.IsTest D) :
    atOne Q (c - c') D = atOne Q c D - atOne Q c' D := by
  rw [eq_sub_iff_add_eq, ← atOne_add Q (hc.sub hc') hc' hD, sub_add_cancel]

theorem atOne_smul (hc : IsSmoothInEntries c) (r : ℝ) (hD : Weil.IsTest D) : atOne Q (r • c) D = r * atOne Q c D :=
  (congrArg (Q · 1) (funext fun _ => mul_left_comm ..)).trans (Q.map_smul (isTest_outer hD hc) r 1)

theorem atOne_one (hD : Weil.IsTest D) : atOne Q 1 D = Weil.pairing D 0 := by rw [atOne, outer_one, Q.map_base hD, Pt.one_u]

def SeesPrimes : Prop := ∀ D, IsTestDivisor D → D 1 = 0 → ∀ s : Finset (ℕ × ℤ),
  ∑ i ∈ s, log i.1 * min 1 ((i.1 : ℝ) ^ i.2) * ∫ g, D (Pt.frob i.1 g ^ i.2) ∂law.measure i.1 ≤ Q D 1

variable {Q law}

theorem SeesPrimes.nonneg (h : SeesPrimes Q law) {D : Pt K → ℝ} (hD : IsTest D) (h0 : 0 ≤ D) (zero : D 1 = 0) : 0 ≤ Q D 1 :=
  h D ⟨hD, h0⟩ zero ∅

theorem SeesPrimes.sum_le (h : SeesPrimes Q law) (hD : Weil.IsTest D) (h0 : 0 ≤ D) (hc : IsSmoothInEntries c) (c0 : 0 ≤ c)
    (zero : D 0 * c 1 = 0) {s : Finset ℕ} (prime : ∀ p ∈ s, p.Prime) (N : ℕ) :
    ∑ p ∈ s, ∑ j ∈ Finset.range N, log p * (D (log (p ^ (j + 1) : ℕ)) * (∫ g, c (g ^ (j + 1)) ∂law.measure p) +
      D (-log (p ^ (j + 1) : ℕ)) / (p ^ (j + 1) : ℕ) * ∫ g, c (g ^ (j + 1))⁻¹ ∂law.measure p) ≤ atOne Q c D := by
  refine le_of_eq_of_le ?_ (h _ ⟨isTest_outer hD hc, fun _ => mul_nonneg (h0 _) (c0 _)⟩ zero
    (s ×ˢ (Finset.range N).biUnion fun j => {((j + 1 : ℕ) : ℤ), -((j + 1 : ℕ) : ℤ)}))
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.sum_biUnion fun i _ j _ ne => by simp [Function.onFun]; omega]
  refine Finset.sum_congr rfl fun j _ => ?_
  have one : (1 : ℝ) ≤ p ^ (j + 1) := one_le_pow₀ (mod_cast (prime p hp).one_le)
  rw [Finset.sum_pair (by omega)]
  simp only [zpow_neg, zpow_natCast, outer, Pt.inv_u, Pt.inv_sheet, Pt.pow_u, Pt.pow_sheet, Pt.frob_u, Pt.frob_sheet,
    integral_const_mul, Nat.cast_pow, log_pow, min_eq_left one, min_eq_right (inv_le_one_of_one_le₀ one)]
  ring

end FontaineMazurTheory.Zeros
