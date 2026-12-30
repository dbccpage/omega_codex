import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Relations.SpecialFibreEquations
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Relations.LineDifferences
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Sections.PoincareSeries
import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.Defs

noncomputable section

namespace SteinbergRankThree.Picard.Relations

open Maass Half Lam Set Filter MvPolynomial
open Bundles (fine)
open Minors (Lines Piece Covers)
open scoped NNReal

variable [Datum] {σ : Scale} {ι : Type} [Fintype ι] {A B : Set ((ι → G) × (ι → Hs))} {v : ι → Vertex} {z : ι → Hs}

variable (σ A) in
inductive Primitive : Minors.Poly ι → Prop
  | add (μ ν : Lines ι) : Primitive (X (μ + ν) - X μ - X ν)
  | cover {n : ℕ} (ν μ : Fin n → Lines ι) (U : Fin n → Set _) : (∀ i, (ν i).1.Unit σ (μ i).1 (U i)) → A ⊆ ⋃ i, U i → Primitive (∏ i, (X (μ i) - X (ν i)))

variable (σ A) in
def ideal : Ideal (Minors.Poly ι) := .span {x | Primitive σ A x}

theorem ideal_le (s : ∀ x ∈ A, ∃ γ : ι → Γ, γ • x ∈ B) : ideal σ B ≤ ideal σ A := Ideal.span_mono fun
  | _, .add μ ν => .add μ ν
  | _, .cover ν μ _ u c => .cover ν μ _ (fun i => (u i).orbit) fun x m => let ⟨γ, m⟩ := s x m; mem_iUnion.2 ((mem_iUnion.1 (c m)).imp fun _ m => ⟨γ, m⟩)

variable (σ A) in
theorem exists_obeys : ∃ φ, Obeys σ (admissible ι) A φ ∧ ∀ μ : Lines ι, φ μ = Ideal.Quotient.mk (ideal σ A) (X μ) := by
  obtain ⟨φ, e⟩ : ∃ φ : PiLine ι → _, ∀ μ : Lines ι, φ μ = Ideal.Quotient.mk (ideal σ A) (X μ) := 
    ⟨Function.extend Subtype.val _ 0, Subtype.val_injective.extend_apply _ _⟩
  have z {x} (h : Primitive σ A x) : Ideal.Quotient.mk (ideal σ A) x = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span h)
  exact ⟨φ, ⟨fun a b => by simpa [← e, sub_sub, sub_eq_zero] using z (.add ⟨_, a⟩ ⟨_, b⟩),
    fun a b u c => by simpa [← e] using z (.cover (fun i => ⟨_, a i⟩) (fun i => ⟨_, b i⟩) _ u c)⟩, e⟩

theorem closed : Closed (admissible ι) (.pi fun _ => polarisation) := ⟨polar_mem, admissible_of_below, exists_positive⟩

def bump (v : ι → Vertex) (z : ι → Hs) : ℝ≥0 := (ℓ : ℝ≥0) ^ (-5 : ℤ) * Finset.univ.sup fun i => spread (v i).pt (z i) ^ 6

theorem nef_bump (v : ι → Vertex) : Nef ⊥ (bump v) := by
  have (u : Vertex) : Nef ⊥ (spread u.pt) := fun R => (Vertex.exists_spread_eq u R).imp fun _ h => ⟨fun f m => (h.1 f m).choose_spec.isFn, h.2⟩
  convert (Nef.ell (-5)).mul (.finsetSup (s := .univ) fun i _ => ((this (v i)).comp (isFn_apply (A := fun _ => Hs) i)).pow 6)
  exact funext (by simp [bump])

theorem bump_le_iff {c} : bump v z ≤ c ↔ ∀ i, spread (v i).pt (z i) ^ 6 ≤ ℓ ^ 5 * c := by
  rw [bump, zpow_neg, inv_mul_le_iff₀ (zpow_pos ell_pos _)]; simp

theorem spread_lt_of_bump (h : bump v z ≤ 1) (i) : spread (v i).pt (z i) < ℓ :=
  lt_of_pow_lt_pow_left₀ 6 zero_le ((bump_le_iff.1 h i).trans_lt (by simpa using pow_lt_pow_right₀ one_lt_ell (Nat.lt_succ_self 5)))

theorem bump_bounded (v : ι → Vertex) : ∃ R, {z | bump v z ≤ 1} ⊆ region _ R := by
  obtain ⟨R, m⟩ := exists_region fun i => (v i).pt
  refine ⟨R + 1, fun z h => mem_region_pi.2 fun i => mem_region_iff_height.2 ?_⟩
  grw [height_le_spread (v i).pt, spread_lt_of_bump h i, mem_region_iff_height.1 (mem_region_pi.1 m i), pow_succ']

theorem exists_bump_le (z : ι → Hs) : ∃ v : ι → Vertex, ∀ γ : ι → Γ, ℓ * bump (fun i => unitMat (γ i) • v i) (γ • z) ≤ 1 := by
  have (z : Hs) : ∃ v : Vertex, 1 / 3 ≤ v.hat z := by
    obtain ⟨s, m⟩ := Vertex.exists_inv_smul_mem z
    have e := Vertex.affine_eq m fun _ => 1
    rw [Vertex.affine_const, Fin.sum_univ_three] at e
    by_contra! h; linarith [h (.corner s 0), h (.corner s 1), h (.corner s 2)]
  choose v h using this
  refine ⟨v ∘ z, fun γ => (le_div_iff₀' ell_pos).1 (bump_le_iff.2 fun i => ?_)⟩
  have l := (h (z i)).trans (Vertex.hat_smul (γ := unitMat (γ i)) ..).ge
  rw [show (ℓ : ℝ≥0) ^ 5 * (1 / ℓ) = ℓ ^ 4 by have := ell_pos; field_simp, ← Bundles.logb_le_iff (pow_pos (spread_pos ..) _) (pow_pos ell_pos _)]
  simp only [NNReal.coe_pow, Real.logb_pow, NNReal.coe_natCast, Vertex.logb_ell, show (γ • z) i = unitMat (γ i) • z i from congrArg (· • z i) (Units.ext rfl : (Γ.toSL (γ i)).toGL = unitMat (γ i)),
    Function.comp]
  push_cast; linarith [(le_max_iff.1 l).resolve_left (by norm_num)]

variable (σ) in
theorem fine_mem_ideal {p : Piece ι} {x} (m : x ∈ p.ideal) : ∀ᶠ Z in fine (ι → G), Z ⊆ p.Z → MeasurableSet Z → x ∈ ideal σ (Z ×ˢ {z | bump p.v z ≤ 1}) := by
  induction m using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ a b => filter_upwards [a, b] with _ a b s m using add_mem (a s m) (b s m)
  | smul c _ _ a => filter_upwards [a] with _ a s m using Ideal.mul_mem_left _ c (a s m)
  | mem _ r =>
    obtain ⟨μ, ν⟩ | ⟨μ, ν, f, fn, kind, h⟩ := r; · exact .of_forall fun _ _ _ => Ideal.subset_span (.add μ ν)
    filter_upwards [closed.relation (σ := σ) (domain_le_one (nef_bump _) (bump_bounded p.v).choose_spec) (fun i => (μ i).2) (fun i => (ν i).2) fn
      fun i => by obtain h | ⟨e, -⟩ := kind i; exacts [.inl h, .inr (e ▸ .one)]] with Z k s m
    obtain ⟨φ, o, e⟩ := exists_obeys σ (Z ×ˢ {z | bump p.v z ≤ 1})
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simpa [e] using k m (p.bounded.closure_of_subset (s.trans subset_closure)) (fun g a z b => h g (s a) z fun i => Vertex.hat_pos_iff.2 (spread_lt_of_bump b i)) φ o

variable (σ) in
theorem exists_cuts {S : Finset (Piece ι)} (h : Covers S) {x : Piece ι → Minors.Poly ι} (m : ∀ p ∈ S, x p ∈ p.ideal) :
    ∃ (κ : Type) (_ : Fintype κ) (c : κ → Cut (admissible ι)), (∀ y, ∃ j, y ∈ (c j).core) ∧ ∀ j, ∃ p ∈ S, x p ∈ ideal σ (c j).support := by
  choose n Z _ all meas _ mem cut using fun p : S => Bundles.exists_fine_partition
    ((fine_mem_ideal σ (m p p.2)).and (closed.exists_cut (nef_bump _) (bump_bounded p.1.v).choose_spec)) p.1.bounded subset_closure p.1.measurable
  have sub p k : Z p k ⊆ p.1.Z := all p ▸ subset_iUnion _ k
  choose c core supp using fun p k => cut p k (meas p k) (p.1.bounded.closure_of_subset ((sub p k).trans subset_closure))
  refine ⟨Σ p, Fin (n p), inferInstance, fun j => c j.1 j.2, fun (g, z) => ?_, fun ⟨p, k⟩ => ⟨p, p.2, ideal_le (supp p k) (mem p k (sub p k) (meas p k))⟩⟩
  obtain ⟨v, l⟩ := exists_bump_le z
  obtain ⟨γ, p, s, i, e⟩ := h g v
  obtain ⟨k, i⟩ := mem_iUnion.1 ((all ⟨p, s⟩).ge i)
  exact ⟨⟨_, k⟩, core _ k γ g z i (funext e ▸ l γ)⟩

end SteinbergRankThree.Picard.Relations
