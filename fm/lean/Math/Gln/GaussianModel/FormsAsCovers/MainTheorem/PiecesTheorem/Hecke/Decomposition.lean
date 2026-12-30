import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.LegVanishing
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.PiecewisePolynomialClass
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Functoriality.ChartNets

noncomputable section
namespace FormsAsCovers.Summit.Hecke
open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Hecke FormsAsCovers.Tests.Cusp Space Sheaves Filter Finset Fibres NumberField
open Grand (Chain HasField Fld frank)
open Grand.Limit (Divisors)
open FormsAsCovers.Graph (Pair IsGauss step band)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Infinity.True (IsFamily)
open FormsAsCovers.Infinity.True.Finite (on)
variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {Ω : Set P} {Z U : P → ℝ} {S : Ω → ℝ} {t : Rule Ω} {Φ Ψ : Operator P}

variable (d Z Φ) in
def IsClass : Prop := ∃ c : Class Z, ∀ᶠ T in theories P d, ∀ ⦃a χ⦄, T.IsTest (T.LiesOn Z) a χ → c.Gives T χ (Φ T χ)

variable (d Z U Φ) in
def VanishesFarAlongLeg : Prop := IsClass d Z Φ ∧ ∀ᶠ r : ℝ in atTop, ∀ᶠ T in theories P d, ∀ ⦃a χ⦄, T.IsTest (T.LiesOn Z) a χ →
  ∀ M, T.LiesOn Z M → T.LiesOn (U - r • Z) M → Φ T χ M = 0

theorem IsClass.comp : IsClass d Z Φ → IsClass d Z Ψ → IsLocal Z d Ψ → IsClass d Z fun T χ => Φ T (Ψ T χ) := fun ⟨c, h⟩ ⟨c', k⟩ l =>
  ⟨c.mul c', by filter_upwards [h, k, l.bound] with T h k ⟨_, b⟩ _ _ t using (h (b t)).mul (k t)⟩

theorem isClass_id (z : Z ∈ (whole P).Div) : IsClass d Z fun _ => id := ⟨⟨Unit, fun _ => Z, 1, fun _ => z, by simp⟩, .of_forall fun _ _ _ t => ⟨t.1, by simp⟩⟩

theorem VanishesFarAlongLeg.comp (h : VanishesFarAlongLeg d Z U Φ) (k : IsClass d Z Ψ) (l : IsLocal Z d Ψ) : VanishesFarAlongLeg d Z U fun T χ => Φ T (Ψ T χ) :=
  ⟨h.1.comp k l, h.2.mono fun _ h => by filter_upwards [h, l.bound] with T h ⟨_, b⟩ _ _ t using h (b t)⟩

variable (d Ω Z) in
def lifts : Submodule ℝ (Operator P × Rule Ω) where
  carrier := {x | ∀ᶠ I in inner Ω Z d, ∀ ⦃a χ⦄, I.S.IsTest (I.S.LiesOn Z) a χ → ∀ M, x.1 I.S χ (I.ι M) = x.2 I.T (χ ∘ I.ι) M}
  zero_mem' := Eventually.of_forall (f := inner Ω Z d) fun _ _ _ _ _ => rfl
  add_mem' a b := (Eventually.and (f := inner Ω Z d) a b).mono fun _ h _ _ t M => congrArg₂ (· + ·) (h.1 t M) (h.2 t M)
  smul_mem' r _ a := Eventually.mono (f := inner Ω Z d) a fun _ h _ _ t M => congrArg (r * ·) (h t M)

theorem mem_lifts : (Φ, t) ∈ lifts d Ω Z ↔ ∀ᶠ I in inner Ω Z d, ∀ ⦃a χ⦄, I.S.IsTest (I.S.LiesOn Z) a χ → ∀ M, Φ I.S χ (I.ι M) = t I.T (χ ∘ I.ι) M := .rfl

section
variable (node : IsNode Ω Z) (e : on Ω Z = S) (pw : t ∈ piecewise (space Ω) S S)
include node e pw

variable (d) in
theorem exists_lift : ∃ Φ, (Φ, t) ∈ lifts d Ω Z := by
  subst e
  obtain ⟨c, h⟩ := exists_class (d := d) node pw
  refine ⟨fun T χ => Classical.epsilon (c.Gives T χ), mem_lifts.2 ?_⟩
  filter_upwards [h, inner_whole (eventually_theories_of_rich (c.unique node.div))] with I h u _ _ k M
  exact (u (Classical.epsilon_spec ⟨_, h k⟩) (h k) _ (I.forall_iff.1 (fun _ => id) M)).trans (I.extend_apply ..)

theorem isClass_of_lift (l : (Φ, t) ∈ lifts d Ω Z) : IsClass d Z Φ := by
  subst e
  refine (exists_class (d := d) node pw).imp fun c h => node.of_inner ?_
  filter_upwards [h, mem_lifts.1 l] with I h l _ χ k
  have e := (I.forall_iff (p := fun M => Φ I.S χ M = I.extend (t I.T (χ ∘ I.ι)) M)).2 fun M => (l k M).trans (I.extend_apply ..).symm
  exact ⟨fun _ _ _ x a b c => by rw [e _ a, e _ b, e _ c]; exact (h k).1 x a b c, fun x M m => (e M (on_left M m)).trans ((h k).2 x M m)⟩

theorem vanishingSubmodule_of_lift (l : (Φ, t) ∈ lifts d Ω Z) {V F : Ω → ℝ} (div : V ∈ (space Ω).Div)
    (zero : ∀ᶠ T in (space Ω).rich, T.HasAngles S → ∀ a χ, T.IsTest (T.LiesOn S) a χ → ∀ M, T.LiesOn (S ⊓ F) M → t T χ M = 0)
    (le : ∀ᶠ r : ℝ in atTop, Within S (V - r • S) F) : VanishesFarAlongLeg d Z (up V) Φ := by
  refine ⟨isClass_of_lift node e pw l, le.mono fun r le => node.of_inner ?_⟩
  subst e
  have dF := sub_mem (up_div V) ((whole P).Div.smul_mem r node.div)
  filter_upwards [eventually_inner_of_rich zero, mem_lifts.1 l, inner_liesOn dF, eventually_inner_of_rich (eventually_inf (on_div node.div) (on_div dF))] with I zero l lies inf _ χ k
  refine I.forall_iff.2 fun M m => (l k M).trans (zero I.angles _ _ (I.isTest_iff.2 k) M (le.liesOn M ?_))
  simpa only [map_sub, on_up div, map_smul] using inf M (I.liesOn M) ((lies M).2 m)

end

variable {n N : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] [IsGauss (Fld n)] {pr : P → Pair n} (G : Good n N) {f : Lattices n N → ℝ} {σ ε : ℝ}

variable (pr f) in
def combination : Operator P := ∑ j : Fin (frank n + 1), G.coeff j • fun T => Fibres.test pr T (hecke G.v j f) (special pr G.v)

def guide : Option ℝ → Chain (Graph.base n) → ℝ
  | none, c => c.fieldAnomaly G.b
  | some σ, c => (1 + (Real.exp (σ - step G.v / 2))⁻¹) * band c (link (step G.v) σ)

variable (pr) in
abbrev guideOn (x : Option ℝ) : sharp pr → ℝ := fun p => guide G x (pr p).det

set_option linter.unusedSectionVars false

theorem guide_none : guideOn pr G none = G.Z _ fun p => (pr p).chain := funext fun p => (pr p).first _

theorem isSmall_trim (w : IsShort f σ) (p : 0 < ε) (j : ℕ) : IsSmall (hecke G.v j (trim f ε)) (σ + j * Real.log G.v.asIdeal.absNorm) :=
  ⟨(w.1.trim p.le).hecke j G.not_mem, Good.spot_hecke G.not_mem fun o => w.2 fun z => o (by simp [trim, z, p.le]), w.1.compact j G.not_mem p⟩

variable (h : IsFamily pr) (rank : 2 ≤ frank n)
include h rank

theorem isClass_test (w : IsSmall f σ) : IsClass d (special pr G.v) fun T => Fibres.test pr T f (special pr G.v) :=
  have s := isSpecial h rank G.not_mem
  let ⟨K, fine, _⟩ := exists_fine (N := N) s.fibre.1 (.of_forall fun _ => trivial)
  isClass_of_lift s.1 rfl (fine.piecewise s.fibre w) (mem_lifts.2 (s.inner_charts K ⟨w.1, w.2⟩))

set_option maxHeartbeats 800000 in
theorem combination_mem (w : IsShort f σ) (pos : 0 < ε) : combination pr G (trim f ε) ∈ Submodule.span ℝ
    {Φ | ∃ x : Option ℕ, VanishesFarAlongLeg d (special pr G.v) (up (guideOn pr G (x.map fun j : ℕ => σ + j * Real.log G.v.asIdeal.absNorm))) Φ} := by
  have s := isSpecial h rank G.not_mem
  have eS := (on_legs h rank G).2.2
  have fib := s.fibre
  rw [eS] at fib
  have sm := isSmall_trim G w pos
  have sm₀ : IsSmall (trim f ε) σ := by simpa only [hecke_zero G.not_mem (w.1.trim pos.le), Nat.cast_zero, zero_mul, add_zero] using sm 0
  obtain ⟨⟨K, fine, -⟩, C, bound⟩ := And.intro (exists_fine (N := N) fib.1 (.of_forall fun _ => trivial)) (w.1.bound 1)
  choose W fines _ using fun x => exists_fine (N := N) (fib.window (G.windows.linear x)).1 (.of_forall fun _ => trivial)
  have pW (x) := (fines x).piecewise (fib.window (G.windows.linear x)) sm₀
  have dL (σ) := G.linked_div fib.1 h.dets σ
  choose r one δ pδ near far using fun j : ℕ => ((eventually_ge_atTop 1).and (exists_branch_cutoff (R := C / ε) fib fine fines sm₀ (fun g ne => (le_div_iff₀ pos).2 <|
    le_trans (by rw [pow_one]; exact mul_le_mul_of_nonneg_left (le_of_not_ge fun s => ne (by
      simp only [trim, min_eq_right (abs_le.1 s).2, max_eq_right (abs_le.1 s).1, sub_self])) (extent_pos _).le) (bound.le g)) (sm j) (dL _) (G.linked_under fib.1 _))).exists
  have pδ' (j) := sub_piecewise (pδ j) (sub_piecewise (fine.piecewise fib (sm j)) (sum_piecewise (I := {x | G.codim x = j}) fib.div pW))
  choose Φ lΦ using fun j => exists_lift d s.1 eS (pδ j)
  choose Ψ lΨ using fun j => exists_lift d s.1 eS (pδ' j)
  have dZ := mem_div (G.flat fib.1).1.1
  have slow {x : ℝ} {p : sharp pr} (l : 1 ≤ x) (a : 0 < G.S _ (fun p => (pr p).chain) p) (b : 0 < G.Z _ (fun p => (pr p).chain) p - x * G.S _ (fun p => (pr p).chain) p) :
      G.S _ (fun p => (pr p).chain) p = G.Z' _ (fun p => (pr p).chain) p := (min_choice ..).resolve_left ((le_mul_of_one_le_left a.le l).trans_lt (sub_pos.1 b)).ne
  rw [← sub_add_cancel (combination pr G (trim f ε)) (∑ j : Fin (frank n + 1), G.coeff j • (Φ j - Ψ j))]
  refine add_mem (Submodule.subset_span ⟨none, ?_⟩) (sum_mem fun j _ => Submodule.smul_mem _ _ (sub_mem (Submodule.subset_span ⟨some j, ?_⟩) (Submodule.subset_span ⟨none, ?_⟩)))
  · obtain ⟨x, one, z⟩ := exists_leg fib W sm₀
    rw [Option.map_none, guide_none]
    refine vanishingSubmodule_of_lift (F := G.Z _ (fun p => (pr p).chain) - x • G.Z' _ fun p => (pr p).chain) s.1 eS
      (sum_piecewise (I := univ) fib.div fun x => smul_piecewise (pW x) (G.coeff (G.codim x))) ?_ dZ (by simpa only [Finset.sum_apply, Pi.smul_apply, Hecke.total] using z)
      ((eventually_ge_atTop x).mono fun y l => ⟨1, zero_le_one, fun p a b => ?_⟩)
    · have k (j : ℕ) : (fun T => Fibres.test pr T (hecke G.v j (trim f ε)) (special pr G.v), Hecke.total (on _ (special pr G.v)) (hecke G.v j (trim f ε)) K) ∈
        lifts d (sharp pr) (special pr G.v) := mem_lifts.2 (s.inner_charts K ⟨(sm j).1, (sm j).2⟩)
      convert sum_mem (t := univ) fun (j : Fin (frank n + 1)) _ => Submodule.smul_mem _ (G.coeff j) (sub_mem (k j) (sub_mem (lΦ j) (lΨ j))) using 1
      simp only [Prod.mk_sub_mk, Prod.smul_mk, ← prod_mk_sum, eS, sub_sub_cancel, combination, ← sum_sub_distrib, ← smul_sub]
      congr 1
      rw [← sum_fiberwise_of_maps_to (g := G.codim) (t := range (frank n + 1)) fun _ _ => mem_range_succ_iff.2 (Nat.sub_le ..), sum_range]
      exact sum_congr rfl fun j _ => by rw [smul_sum]; exact sum_congr rfl fun _ m => by rw [(mem_filter.1 m).2]
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, one_mul, ← slow (one.trans l) a b]; gcongr
  · have κ := Real.exp_pos (σ + j.1 * Real.log G.v.asIdeal.absNorm - step G.v / 2)
    refine vanishingSubmodule_of_lift s.1 eS (pδ j) (lΦ j) ((space _).Div.smul_mem _ (dL _)) ((mem_zero.1 (far j)).mono fun _ k _ => k) ?_
    have eq {p} := G.linked_eq (p := p) (σ := σ + j.1 * Real.log G.v.asIdeal.absNorm) fib.1
    change ∀ᶠ r : ℝ in atTop, Within _ ((1 + (Real.exp _)⁻¹) • G.linked _ pr _ - _) _
    generalize Real.exp _ = k at κ eq ⊢
    filter_upwards [eventually_ge_atTop (1 + k⁻¹), eventually_ge_atTop ((1 + k⁻¹) * (r j + 1) * (1 + k⁻¹))] with y l l'
    refine ⟨1 + k⁻¹, by positivity, fun p a b => ?_⟩
    have := one j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at b ⊢
    have : G.Z _ (fun p => (pr p).chain) p ≤ (1 + k⁻¹) * G.S _ (fun p => (pr p).chain) p := by
      obtain e | e : G.S _ (fun p => (pr p).chain) p = _ ∨ G.S _ (fun p => (pr p).chain) p = _ := min_choice ..
      · exact e.ge.trans (le_mul_of_one_le_left a.le (by simp [κ.le]))
      rw [e] at a b ⊢
      exact ((le_inv_mul_iff₀ κ).2 (not_lt.1 fun x => by rw [eq x] at b; nlinarith)).trans (by linarith)
    grw [← l', this]; linarith
  · rw [Option.map_none, guide_none]
    refine vanishingSubmodule_of_lift s.1 eS (pδ' j) (lΨ j) dZ ((mem_zero.1 (near j)).mono fun _ k _ => k) ?_
    filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (Real.exp (σ + j.1 * Real.log G.v.asIdeal.absNorm - step G.v / 2))⁻¹] with y l l'
    refine ⟨1, zero_le_one, fun p a b => ?_⟩
    have e := slow l a b
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e] at a b ⊢
    rw [G.linked_eq fib.1 ((inv_mul_lt_iff₀ (Real.exp_pos _)).1 (by nlinarith))]
    linarith [le_mul_of_one_le_left ((G.nonneg fib.1).1 p) (one j), le_mul_of_one_le_left a.le l]

end FormsAsCovers.Summit.Hecke
