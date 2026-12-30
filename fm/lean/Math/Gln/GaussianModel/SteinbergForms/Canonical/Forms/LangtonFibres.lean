import Gln.GaussianModel.SteinbergForms.Canonical.Forms.FactorsAndSides
import Gln.GaussianModel.SteinbergForms.Canonical.Forms.Koszul
import Gln.GaussianModel.SteinbergForms.Canonical.Forms.ChartHypotheses

noncomputable section
namespace SteinbergForms.Canonical.Forms
open CategoryTheory GaussianFoundations RankTwoForms Filter Finset Round Filling
open GaussianFoundations.Laurent (Lies)
open SteinbergRankThree (Bop)
open Divisor (std)
open Lifting (Nets)

set_option linter.unusedSectionVars false

@[simps] def share {ι κ : Type} [Fintype κ] [DecidableEq κ] {n W} {A : Nets κ n} {S : ι → A.Parts} {ν} (F : Nets.Functional S ν W) (c : Set.Icc (-1 : ℝ) 1) :
    Nets.Functional S (c.1 • ν) W where
  toFun ρ := c * F ρ
  smul _ _ := by rw [F.smul, mul_left_comm]
  valid' C := have le (x : ℝ) : |c * x| ≤ |x| := by grw [abs_mul, abs_le.2 c.2, one_mul]
    ⟨⟨fun t => (le _).trans ((F.valid' C).abs_le t), fun t e => by simpa only [← mul_sub] using (le _).trans ((F.valid' C).ext t e)⟩,
      fun t k => by simpa [mul_sub] using (le _).trans ((F.valid' C).side t k)⟩

theorem divisible_of {m : ℕ} [NeZero m] {A : Type} [Ring A] [Sited A] [Filtered A] [Space A m] [Constants A] [Common A] [Spanning A] (f : ℚ →+* A) (h : ∀ x, f x ∈ form 0) :
    Langton.Divisible (placed A).bundles := fun k n =>
  have e : k * f k⁻¹ = 1 := by simpa only [map_mul, map_intCast, map_one] using congr(f $(mul_inv_cancel₀ (Int.cast_ne_zero.2 n)))
  ⟨_, ⟨⟨Line.unit_one (A := A) ▸ inv_ratio (const_ratio (intCast_mem _ k)) e, widen (h _) (sub_self _).ge⟩, fun _ => ⟨.one, .one⟩⟩, (zsmul_eq_mul ..).trans e⟩

def Cut.fibre {m : ℕ} [NeZero m] {A B : Type} [Ring A] [Sited A] [Filtered A] [Space A m] [Constants A] [Common A] [Spanning A] [Ring B] [Sited B] [Filtered B] [Space B m]
    (Z : Cut A) (P : Factor A B) {r} (z : 0 ≤ r) (rat : ℚ →+* B) (narrow : ∀ x, rat x ∈ form 0) {N : Nets (Fin 2) (m + 1)} {S : N.Parts} {ν W} {σ : Langton.Scale}
    (F : Nets.Functional (fun _ : Unit => S) ν W) (κ : Set.Icc (-1 : ℝ) 1) (ψ : Langton.Graded N.degrees B) (mem : ∀ {a s}, s ∈ N.sec a → ψ s ∈ form (σ.d a))
    (nil : ∃ k : ℕ, ψ (S.ϖ ^ k) = ψ 0) (net : ∀ k, Langton.IsNet P.theory (σ.d (Pi.single k 1)) fun i => ψ (N.x k i))
    (exists_net : ∀ s, ∀ t > 0, ∃ y : Fin (m + 1) → B, Langton.IsNet P.theory (Pi.single s t) y)
    (side : ∀ b {D : RamanujanBound.LenCat ℚ} (Φ : Cx (plain B).bundles ⥤ D) [Φ.Additive] h e, letI M : N.Mod D := (Langton.lines (𝔉 := (plain B).bundles) ψ σ.d h).map Φ; M.Torsion S.ϖ →
      (∀ a d, a + d ∈ Nets.window _ W → ∀ s, s ∈ form (σ.d d) ∧ P.π (Z.eqn b) * s = 0 → RamanujanBound.rank (Φ.map (Langton.arrow₁ (𝔉 := (plain B).bundles) (σ.d a) (σ.d (a + d)) s)) ≤ e) →
        |F M.ranks - ν (fun _ => b) fun a => RamanujanBound.len (M.obj a)| ≤ W * (N.defect W M + e)) : Langton.Fibre (theory A) (Z.sides z) (m + 1) W σ (κ.1 • ν) where
  𝔉 := (plain B).bundles
  algebra := rat.toAlgebra' fun x => central fun g => congr($(RingHom.ext_rat ((MulSemiringAction.toRingHom _ _ g).comp rat) rat) x)
  smul_mem q h := mul_form (narrow q) h (zero_add _).le
  scalar := Plain.width.injective
  L := P.theory
  dim := ⟨_, P.theory_extends.dim⟩
  emb := P.embedding
  ρ_eq := P.ρ_eq
  nef n l := P.vanishes (fun _ => n.symm) fun _ => le_add_of_nonneg_right l
  exists_net
  A := N
  parts := S
  α := share F κ
  ψ
  form h _ _ e := mem_plain (mem h) (by rw [← e, add_sub_cancel_left])
  nil
  net
  ideal b d := form (σ.d d) ⊓ (AddMonoidHom.mulLeft (P.π (Z.eqn b))).ker
  ideal_mem h _ _ e := mem_plain (B := B) h.1 (by rw [← e, add_sub_cancel_left])
  side b _ Φ _ h e t k := (side b Φ h e t k).trans' (by
    grw [share_toFun, Pi.smul_apply, LinearMap.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_le.2 κ.2, one_mul])
  fill b d {f y} h l R ε e := by
    rw [map_add]
    obtain ⟨δ, i, b, k⟩ := Z.fill P z b (mem h) (l · |>.1) (map_add σ.d .. ▸ (l · |>.2.1.le)) R e
    exact ⟨δ, i, b, fun s h => k s h.1 h.2⟩

namespace ChartWithDepth
variable {m : ℕ} [NeZero m] {τ} (C : ChartWithDepth m τ) {w : Width} {S : Set Site}

def real : Width →+ Width := .mk' (fun w s => w (C.swap.symm s) * C.steps.step s) fun _ _ => funext fun _ => add_mul ..

@[simp] theorem scaled_real (w) : C.scaled (C.real w) = w := funext fun k => by simp [scaled_apply, real, mul_left_comm, (C.scale_pos k).ne']
theorem real_eq (T : ℕ+) (a : Fin 2 → ℕ) : C.real (T * a ·) = (C.steps.times T).d a := funext fun _ => by simp [real]; ring

open Classical in
def ofGerm (g : letI := C.datum; C.Y.Germ) : C.Form := letI := C.datum; C.ofStrict (Function.invFun (fun f : C.strict => (f.1 : C.Y.Germ)) g)

theorem ofStrict_low {f : C.strict} (h : ∀ᶠ y in C.mean.ae, Low C.θ (f.1 y)) : C.ofStrict f = 0 := Subtype.ext (C.cls_low fun _ => h)

theorem ofStrict_eq {f g : C.strict} (h : C.size C.θ (f - g).1 ≤ 0) : (C.ofStrict f).1 = C.ofStrict g := C.eq_of tendsto_const_nhds (.of_forall fun _ => h)

theorem size_zero {s : C.seq} {f} (e : ∀ k, s.1 k = f) (h : C.cls s = 0) : C.size C.θ f = 0 := by simpa [e, h] using C.tendsto_norm s

theorem ofGerm_coe (f : C.strict) : C.ofGerm f.1 = C.ofStrict f := by
  let := C.datum
  rw [ofGerm, ← sub_eq_zero, ← map_sub]
  refine C.ofStrict_low (((Germ.coe_eq.1 (Function.apply_invFun_apply (f := fun f : C.strict => (f.1 : C.Y.Germ)) (a := f))).filter_mono C.Y.gauss.ae_le).mono fun y e => ?_)
  simp [e, Low.zero]

theorem of_sec {g} : letI := C.datum; g ∈ C.Y.sec S (std _ w) → ∃ f : C.strict, f ∈ form (C.real w) ∧ Off S f.1 ∧ g = f.1 :=
  fun ⟨f, h, o, e⟩ => have k : f ∈ C.integral (C.real w) := by simpa [integral] using h
    ⟨⟨f, _, k⟩, k, o, e.symm⟩

theorem isNet {A : Type} [Ring A] [Sited A] [Filtered A] [Space A m] [Constants A] [Common A] [Spanning A] (P : Factor A C.Form) {s t} {y : _ → C.strict}
    (h : ∀ i, C.IsMonomial i (Pi.single s t) (y i)) (c : ∀ i j, Commute (C.ofStrict (y i)) (C.ofStrict (y j))) :
    Langton.IsNet P.theory (Pi.single s t) (C.ofStrict <| y ·) := by
  have mem i := C.ofStrict_mem (C.monomials.mem (h i))
  refine ⟨fun i _ _ e => mem_plain (mem i) (by simp [← e]), c, fun w l => ?_⟩
  have p (j : ℕ) : 0 ≤ w + j • Pi.single s t := add_nonneg (zero_le_one.trans l) (nsmul_nonneg (h 0).1 _)
  have k j {a : Type} (_ : a) := (p j).trans (add_zero _).ge
  rw [← P.theory.twist_zero]
  convert C.monomials.koszul h (zero_le_one.trans l) using 2 with j
  · exact (P.cells_h (k j)).trans (by simp)
  refine sum_congr rfl fun j _ => (P.cells_ρ _ (k j) (k _)).trans (.trans (congrArg₂ ℓ.len (by simp) (Matrix.ext fun K I => ?_)) (C.len_ofStrict ..))
  exact (Langton.mat_arrow (fun _ _ => sum_mem fun i _ => zsmul_mem (mem_plain (mem i) (by simp [add_mul])) _) ..).trans (by simp)

variable [letI := C.datum; HasRationals C.K]

def ofRat : ℚ →+* C.strict := letI := C.datum
  ((Pi.constRingHom _ _).comp HasRationals.out.choose).codRestrict _ fun x => ⟨0, C.const_integral ⟨Bop.norm_le_one_iff.1 (HasRationals.out.choose_spec x)⟩⟩

theorem ofRat_mem (x) : C.ofStrict (C.ofRat x) ∈ form 0 := let := C.datum; C.ofStrict_mem (C.const_integral ⟨Bop.norm_le_one_iff.1 (HasRationals.out.choose_spec x)⟩)

def germs (S) : letI := C.datum; Langton.Graded (C.Y.widths S) C.Form := letI := C.datum
  { toFun g := C.ofGerm g
    one := (C.ofGerm_coe 1).trans (map_one _)
    add h k := have ⟨f, _, _, i⟩ := C.of_sec h; have ⟨g, _, _, j⟩ := C.of_sec k
      (congr(C.ofGerm ($i + $j)).trans (C.ofGerm_coe (f + g))).trans (by rw [map_add, ← ofGerm_coe, ← ofGerm_coe, ← i, ← j]; rfl)
    mul h k := have ⟨f, _, _, i⟩ := C.of_sec h; have ⟨g, _, _, j⟩ := C.of_sec k
      (congr(C.ofGerm ($i * $j)).trans (C.ofGerm_coe (f * g))).trans (by rw [_root_.map_mul, ← ofGerm_coe, ← ofGerm_coe, ← i, ← j]; rfl) }

theorem germs_mem {v s} : letI := C.datum; s ∈ (C.Y.widths S).hom v w → C.ofGerm s ∈ form (C.real w - C.real v) := fun h =>
  have ⟨f, k, _, e⟩ := C.of_sec h; (congrArg C.ofGerm e).trans (C.ofGerm_coe f) ▸ map_sub C.real .. ▸ C.ofStrict_mem k

variable {Z : C.Pt → Bool} {q W : ℕ} {c t : ℝ} {T : ℕ+} (F : letI := C.datum; C.Y.Wide Z S q W c T) {σ : Langton.Scale}

def graded : letI := C.datum; Langton.Graded F.A.degrees C.Form := letI := C.datum
  ⟨(C.germs S <| F.φ ·), by rw [map_one, Langton.Graded.one], fun h k => by rw [map_add, Langton.Graded.add _ (F.mem h) (F.mem k)],
    fun h k => by rw [F.φ.map_mul, Langton.Graded.mul _ (F.mem h) (F.mem k)]⟩

theorem graded_nil : letI := C.datum; ∃ k : ℕ, C.graded F (F.parts.ϖ ^ k) = C.graded F 0 := by
  let := C.datum
  obtain ⟨δ, d, e⟩ := F.scalar
  obtain ⟨k, l⟩ := Archimedean.arch C.θ d
  have low : Low δ (Bop.power C.K δ).1 := ⟨by simp [SteinbergRankThree.Divisible]⟩
  let f : C.strict := ⟨_, _, C.const_integral (low.mono d.le)⟩
  refine ⟨k, .trans (congrArg C.ofGerm ?_) <| (C.ofGerm_coe (f ^ k)).trans <| (ChartWithDepth.ofStrict_low _ (.of_forall fun _ => ?_)).trans (by simp)⟩
  exacts [by simp [e, f], ((low.pow k).mono l :)]

variable (eq : ∀ a : Fin 2 → ℕ, C.real (T * a ·) = σ.d a)
include eq

theorem graded_mem {a s} : letI := C.datum; s ∈ F.A.sec a → C.graded F s ∈ form (σ.d a) := fun h => by
  let := C.datum; simpa only [eq, map_zero, sub_zero] using! C.germs_mem (F.mem (Lifting.Forms.mem_hom h (zero_add a)))

theorem graded_net {A : Type} [Ring A] [Sited A] [Filtered A] [Space A m] [Constants A] [Common A] [Spanning A] (P : Factor A C.Form) (k) : letI := C.datum
    Langton.IsNet P.theory (σ.d (Pi.single k 1)) fun i => C.graded F (F.A.x k i) := by
  let := C.datum
  choose u e h i using F.unit k
  choose f int _ a using h
  choose g int' _ b using i
  have w : σ.d (Pi.single k 1) = Pi.single (C.swap k) (T * (C.scale k)⁻¹) := by
    rw [← eq]; ext s; by_cases s = C.swap k <;> simp [ChartWithDepth.real, Pi.single_apply, Equiv.symm_apply_eq, *]
  have is i : C.Y.Inverse (std _ (C.scaled (σ.d (Pi.single k 1))) - .mono Wall.coord (C.exponent i (σ.d (Pi.single k 1)))) (f i) (g i) := by
    convert Filling.Forms.Inverse.mk (int i) (int' i) (Germ.coe_eq.1 (by simp [a, b])) using 1
    rw [ChartWithDepth.mono_exponent _ _ (σ.d_nonneg _), ← eq, ChartWithDepth.scaled_real, Poles.gap_apply, ← Nat.cast_smul_eq_nsmul ℝ]
    fin_cases k <;> simp [Divisor.std_apply, smul_sub, -Finsupp.single_mul]
  have v i : C.germs S (F.φ (F.A.x k i)) = ChartWithDepth.ofStrict _ ⟨f i, _, ChartWithDepth.mem_integral _ (is i).1⟩ :=
    (congrArg _ ((a i).trans (e i)).symm).trans (ChartWithDepth.ofGerm_coe _ ⟨f i, _⟩)
  simp only [graded, v]; conv => arg 2; rw [w]
  refine C.isNet _ (fun i => w ▸ ⟨σ.d_nonneg _, _, is i⟩) fun i j => ?_
  have n i a := F.mem (Lifting.Forms.mem_hom (a := a) (F.A.x_mem k i) rfl)
  rw [← v, ← v, commute_iff_eq, ← Langton.Graded.mul _ (n i _) (n j 0), ← Langton.Graded.mul _ (n j _) (n i 0), ((F.A.x_comm k i _).map F.φ).eq]

theorem graded_side (b) {D : RamanujanBound.LenCat ℚ} (Φ : Cx (plain C.Form).bundles ⥤ D) [Φ.Additive] (deep : t ≤ T * c / W) {r : C.Form}
    (kills : ∀ f : C.strict, (∀ᶠ y in C.mean.ae, Z y = b → Low t (f.1 y)) → r * C.ofStrict f = 0) : letI := C.datum; ∀ h e,
    letI M : F.A.Mod D := (Langton.lines (𝔉 := (plain C.Form).bundles) (C.graded F) σ.d h).map Φ; M.Torsion F.parts.ϖ →
    (∀ a d, a + d ∈ Nets.window _ W → ∀ s, s ∈ form (σ.d d) ∧ r * s = 0 → RamanujanBound.rank (Φ.map (Langton.arrow₁ (𝔉 := (plain C.Form).bundles) (σ.d a) (σ.d (a + d)) s)) ≤ e) →
      |F.number M.ranks - farSides (m + 1) q (fun _ => b) fun a => RamanujanBound.len (M.obj a)| ≤ W * (F.A.defect W M + e) := by
  let := C.datum
  have add := map_add σ.d
  generalize ⇑σ.d = d at eq add
  obtain rfl := funext eq
  refine fun _ e tors h => F.side F.mem b e ((Langton.lines (𝔉 := (plain C.Form).bundles) (C.germs S) C.real fun h => mem_plain (C.germs_mem h) le_rfl).map Φ) tors
    fun a d _ w s k low => h a d w (C.ofGerm s) ⟨widen (C.germs_mem k) (sub_le_iff_le_add'.2 (add a d).le), ?_⟩
  obtain ⟨f, -, -, e⟩ := C.of_sec (g := s) k
  rw [e, Fibre.low_coe] at low; rw [e, ofGerm_coe]
  exact kills f (low.mono fun y h z => Low.mono ⟨Bop.deep_iff.1 (by simpa [z] using! h)⟩ deep)

end ChartWithDepth

namespace Setting
variable {m : ℕ} [NeZero m] {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι] (X : Setting m ι) [∀ p, letI := (X.C p).datum; HasRationals (X.C p).K]

theorem divisible : Langton.Divisible (placed X.A).bundles :=
  divisible_of (RingHom.pi fun p => (X.slab p).ofStrict.comp (X.slab p).ofRat) fun x p => (X.slab p).ofRat_mem x

variable {X} {Z : ∀ p, (X.C p).Pt → Bool} {t r c : ℝ} {p : ι} {S : Set Site} {q W : ℕ} {T : ℕ+}

set_option maxHeartbeats 800000 in
def SeparatedRationalCut.fibre (P : X.SeparatedRationalCut Z t) (z : 0 ≤ r) (F : letI := (X.C p).datum; (X.C p).Y.Wide (Z p) S q W c T) (deep : t ≤ T * c / W) (κ : Set.Icc (-1 : ℝ) 1)
    {σ : Langton.Scale} (eq : ∀ a : Fin 2 → ℕ, (X.slab p).real (T * a ·) = σ.d a) : Langton.Fibre (theory X.A) (P.cut.sides z) (m + 1) W σ (κ.1 • farSides (m + 1) q) :=
  letI := (X.C p).datum
  P.cut.fibre (X.factor p) z ((X.slab p).ofStrict.comp (X.slab p).ofRat) (X.slab p).ofRat_mem F.number κ ((X.slab p).graded F) ((X.slab p).graded_mem F eq)
    ((X.slab p).graded_nil F) ((X.slab p).graded_net F eq _) (fun s t z => by
      choose y h using fun i => (X.slab p).monomials.out i (w := Pi.single s t) (Pi.single_nonneg.2 z.le)
      obtain ⟨g, c⟩ := exists_commuting y y
      exact ⟨_, (X.slab p).isNet _ (fun i => (X.slab p).monomials.smul (g i) (h i)) fun i j => ((c i).2 j).map _⟩)
    fun b _ Φ _ => (X.slab p).graded_side F eq b Φ deep (r := P.eqn b p) fun _ h => P.eqn_iff.2 (P.test_low h)

end Setting
end SteinbergForms.Canonical.Forms
