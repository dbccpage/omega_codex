import Gln.GaussianModel.SteinbergForms.Leaf.LabelledFunctions.OrdinaryRows
import Gln.GaussianModel.SteinbergForms.Leaf.LabelledFunctions.HahnBanach
import Gln.GaussianModel.SteinbergForms.Leaf.LabelledFunctions.FundamentalDomainLabels
import Gln.GaussianModel.SteinbergForms.Leaf.Affinoid.Descent
import Gln.GaussianModel.SteinbergForms.Leaf.Affinoid.GaloisKummerActions
import Gln.GaussianModel.SteinbergRankThree.Adic.Lattice.Bounded

noncomputable section
namespace SteinbergForms.Leaf
open GaussianFoundations Maass RankTwoForms Filter Labelled Setting
open SteinbergRankThree (Ordinary OrdOver)
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl Coef)
open scoped NNReal MatrixGroups

variable [SteinbergRankThree.Datum] {σ : Scale} {n : ℕ} {s t : Stage} {ι κ : σ → Type} {f : ∀ i, κ i → Pt n → Cl} {q : ∀ i, (Pt n → Cl) → ι i → Cl}
  {M : σ → Submodule s.1.int (Pt n → Cl)}

namespace IsTest

theorem exists_le (h : IsTest s q) (R : ℝ≥0) : ∃ C : ℝ≥0, ∀ᶠ i in σ.𝒰, ∀ f, Capped s (R ^ σ.N i) f → ∀ u, ‖q i f u‖₊ ≤ C ^ σ.N i := by
  obtain ⟨⟨C, b⟩, c, m, z, l⟩ := And.intro h.bdd (s.1.exists_le_norm R)
  refine ⟨‖c‖₊ * C, ?_⟩
  filter_upwards [b, h.smul] with i b e f k u
  have m := inv_mem (pow_mem m (σ.N i))
  have p := pow_pos (nnnorm_pos.2 z) (σ.N i)
  simpa [e _ m f k.bdd, inv_mul_le_iff₀ p, mul_pow] using b _ (k.smul m le_rfl).1 (fun y => by simpa [inv_mul_le_iff₀ p] using (k.2 y).trans (by gcongr; exact l)) u

theorem ordOver (h : IsTest s q) (k : IsRow s f) : OrdOver s.1 fun i => .of fun u v => q i (f i v) u := by
  obtain ⟨R, k⟩ := k.capped
  obtain ⟨C, b⟩ := h.exists_le R
  have e : ∀ᶠ i in σ.𝒰, ∀ u v, q i (f i v) u ∈ s.1 ∧ ‖q i (f i v) u‖ ≤ (C : ℝ) ^ σ.N i := by
    filter_upwards [k, b, h.mem] with i k b m u v using ⟨m _ (k v).bdd u, b _ (k v) u⟩
  exact ⟨(Ordinary.of_le _ e).1, e.mono fun _ h u v => (h u v).1⟩

theorem of_polar (o : IsWide (n := n) s (M ·)) {p : ∀ i, ι i → _} (h : ∀ᶠ i in σ.𝒰, ∀ u, p i u ∈ polar (M i)) : IsTest s fun i f u => p i u f := by
  obtain ⟨r, z, o⟩ := o
  obtain ⟨c, g⟩ := exists_gauge σ z
  refine ⟨.of_forall fun _ _ _ _ _ => funext fun _ => map_add .., .of_forall fun i c m f _ => funext fun u => (p i u).map_smul ⟨c, m⟩ f, h.mono fun _ h f _ u => (h u).1 f, 2 * r⁻¹, ?_⟩
  filter_upwards [h, o, g.eventually_inv] with i h o l f m b u
  have k := (Capped.mk m b).smul (g.mem i _) (g.le i)
  have : ‖c i * p i u f‖₊ ≤ 1 := (congrArg nnnorm ((p i u).map_smul ⟨_, g.mem i _⟩ f)).ge.trans ((h u).2 _ (o _ k.1 (mul_one (r ^ _) ▸ k.2))).2
  grw [← l, nnnorm_inv]; rwa [NNReal.le_inv_iff_mul_le (by simpa using g.ne i), mul_comm, ← nnnorm_mul]

end IsTest

theorem exists_test (E : σ → Submodule s.1.field (Pt n → Cl)) (q : ∀ i, (Pt n → Cl) → ι i → Cl) (o : IsWide (n := n) s (M ·))
    (h : ∀ᶠ i in σ.𝒰, ∀ f ∈ E i, (∀ g ∈ E i, q i (f + g) = q i f + q i g) ∧ (∀ c ∈ s.1, q i (c • f) = c • q i f) ∧ ∀ u, q i f u ∈ s.1 ∧ (f ∈ M i → ‖q i f u‖₊ ≤ 1)) :
    ∃ p, IsTest s p ∧ ∀ᶠ i in σ.𝒰, (∀ f ∈ E i, p i f = q i f) ∧ ∀ f ∈ M i, ∀ u, ‖p i f u‖₊ ≤ 1 := by
  obtain ⟨p, h⟩ := Filter.skolem.1 <| h.mono fun i h => Classical.skolem.1 fun u => exists_polar (M i) (E i) (q i · u) fun f m =>
    ⟨fun g k => congrFun ((h f m).1 g k) u, fun c k => congrFun ((h f m).2.1 c k) u, (h f m).2.2 u⟩
  exact ⟨_, .of_polar o (h.mono fun _ h u => (h u).1), h.mono fun _ h => ⟨fun f m => funext fun u => (h u).2 f m, fun f m u => ((h u).1.2 f m).2⟩⟩

theorem IsRow.exists_test [∀ i, Fintype (κ i)] (h : IsRow s f) (o : IsWide (n := n) s (M ·)) : ∃ p : ∀ i, κ i → _, ∀ᶠ i in σ.𝒰,
    (∀ u, p i u ∈ polar (M i)) ∧ ∀ g ∈ Submodule.span s.1.field (.range (f i)), (∀ u, ‖p i u g‖ ≤ 1) → g ∈ M i := by
  obtain ⟨r, z, o⟩ := o
  obtain ⟨C, h⟩ := h.capped
  obtain ⟨δ, z, l⟩ := exists_pos_mul_lt z C
  obtain ⟨c, g⟩ := exists_gauge σ z
  exact Filter.skolem.1 ((h.and o).mono fun i h => exists_polars (M := M i) (f i) (g.mem i _) (g.ne i) fun u =>
    have k := (h.1 u).smul (g.mem i _) (g.le i); h.2 _ k.1 fun z => by grw [k.2 z, ← l, mul_comm, mul_pow] :)

namespace Labelled

theorem linearIndependent_closure_of_mem_functions {J : Type} {f : J → Pt n → Cl} (m : ∀ j, f j ∈ s.fns n) (h : LinearIndependent s.1.field f) : LinearIndependent Cl f := by
  classical
  rw [linearIndependent_iff_finset_linearIndependent]; intro T; show LinearIndepOn Cl f T
  induction T using Finset.induction with
  | empty => simp
  | insert a T o ih =>
    rw [Finset.coe_insert]; refine ih.insert fun k => h.notMem_span_image (s := T) o ?_
    obtain ⟨c, e⟩ := (Submodule.mem_span_image_finset_iff_exists_fun Cl).1 k
    choose d r using fun j => (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := s.1.field) (c j)).2 fun τ =>
      Fintype.linearIndependent_iffₛ.1 ih (τ ∘ c) c (.trans (funext fun z => by
        have k := inv_inv τ ▸ (Stage.conj_conj s τ⁻¹ z).symm
        simpa [m _ k] using congr(τ ($e (z.conj τ⁻¹)))) e.symm) j
    exact (Submodule.mem_span_image_finset_iff_exists_fun _).2 ⟨d, by simpa only [← r, algebraMap_smul] using e⟩

theorem mono_shift (c b : LabelExponent n) (z : Pt n) : Shtuka.mono c (z.shift b) = (Roots.unity : Roots Cl) (∑ j, ∑ i, b i j * c j i) * Shtuka.mono c z := by
  have e {α : Type} (T : Finset α) (a : α → ℚ_[ℓ]) : (Roots.unity : Roots Cl) (∑ i ∈ T, a i) = ∏ i ∈ T, (Roots.unity : Roots Cl) (a i) := by
    induction T using Finset.cons_induction <;> simp [Roots.apply_add, *]
  simp [Shtuka.mono, Finset.prod_mul_distrib, e, mul_comm]

theorem exists_extension {W : Type} [AddCommGroup W] [Module Cl W] (q : s.bdd n →ₗ[s.1.field] W) :
    ∃ p : (Pt n → Cl) →ₗ[Cl] W, (∀ f : s.bdd n, p f = q f) ∧ ∀ c ∉ box n s.2, ∀ f ∈ s.fns n, p (Shtuka.mono c * f) = 0 := by
  let B := {b : LabelExponent n // ∀ i j, ‖b i j‖ * ℓ ^ s.2 ≤ 1}
  let S (b : B) : Module.End Cl (Pt n → Cl) := .funLeft _ _ (·.shift b)
  let E (χ : B → Cl) := ⨅ b, (S b).maxGenEigenspace (χ b)
  have i : iSupIndep E := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo S fun a b _ =>
    Module.End.mapsTo_maxGenEigenspace_of_comm (LinearMap.ext fun f => funext fun z => congrArg f (by ext : 3; simp [add_right_comm])) _
  have e (c) {f} (m : f ∈ s.fns n) : Shtuka.mono c * f ∈ E fun b => (Roots.unity : Roots Cl) (∑ j, ∑ i, b.1 i j * c j i) :=
    (Submodule.mem_iInf _).2 fun b => Module.End.eigenspace_le_maxGenEigenspace <| Module.End.mem_eigenspace_iff.2 <|
      funext fun z => by simp [S, mono_shift, m (Stage.conj_shift z b.2), mul_assoc]
  let N := ⨆ (χ) (_ : χ ≠ 1), E χ
  let b := Module.Basis.ofVectorSpace s.1.field (s.bdd n)
  have l := (linearIndependent_closure_of_mem_functions (fun j => (b j).2.1) (b.linearIndependent.map' (s.bdd n).val.toLinearMap (LinearMap.ker_eq_bot.2 Subtype.val_injective))).map
    (f := N.mkQ) ((i 1).mono (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => by simpa [Pi.mul_def, Pi.one_def] using e 0 (b j).2.1)) N.ker_mkQ.le)
  obtain ⟨p, h⟩ := LinearMap.exists_extend ((Module.Basis.span l).constr Cl (q ∘ b))
  refine ⟨p ∘ₗ N.mkQ, LinearMap.congr_fun (f := (p ∘ₗ N.mkQ).restrictScalars _ ∘ₗ (s.bdd n).val.toLinearMap) (b.ext fun j => ?_), fun c o f m => ?_⟩
  · have := (LinearMap.congr_fun h (Module.Basis.span l j)).trans (Module.Basis.constr_basis ..)
    rw [Module.Basis.span_apply] at this; exact this
  refine (congrArg p ((Submodule.Quotient.mk_eq_zero N).2 (Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem (fun k => o fun j i => ?_) (e c m))))).trans p.map_zero
  simpa [Matrix.single_apply, ite_and, Roots.unity_eq_one, inv_mul_le_iff₀ (pow_pos ell_gt_zero _)] using
    congrFun k ⟨.single i j (ℓ ^ s.2), fun _ _ => by rw [Matrix.single_apply]; split <;> simp⟩

variable (n ι) in
@[ext] structure Test where
  app (i : σ) : (Pt n → Cl) →ₗ[Cl] ι i → Cl
  bdd (s : Stage) (R : ℝ≥0) : ∃ (𝕜 : Coef) (C : ℝ≥0), ∀ᶠ i in σ.𝒰, ∀ f, Capped s (R ^ σ.N i) f → ∀ u, app i f u ∈ 𝕜 ∧ ‖app i f u‖₊ ≤ C ^ σ.N i
  smooth (s : Stage) : ∃ C, IsCompact C ∧ ∀ᶠ i in σ.𝒰, ∀ c ∉ C, ∀ f ∈ s.fns n, app i (Shtuka.mono c * f) = 0

instance : Nonempty (Test n ι) := ⟨0, fun _ _ => ⟨⊥, by simp⟩, fun _ => ⟨∅, by simp⟩⟩

theorem _root_.SteinbergForms.Leaf.IsTest.exists_extension (h : IsTest s q) : ∃ p : Test n ι, ∀ᶠ i in σ.𝒰,
    (∀ f : s.bdd n, p.app i f = q i f) ∧ ∀ c ∉ box n s.2, ∀ f ∈ s.fns n, p.app i (Shtuka.mono c * f) = 0 := by
  obtain ⟨p, e⟩ := Filter.skolem.1 <| (h.add.and h.smul).mono fun i h =>
    Labelled.exists_extension (s := s) (n := n) ⟨⟨(q i ·), fun f g => h.1 f f.2 g g.2⟩, fun c f => h.2 c c.2 f f.2⟩
      |> id (α := ∃ p : (Pt n → Cl) →ₗ[Cl] ι i → Cl, (∀ f : s.bdd n, p f = q i f) ∧ ∀ c ∉ box n s.2, ∀ f ∈ s.fns n, p (Shtuka.mono c * f) = 0)
  have D (t) := (exists_descent n (le_sup_left (a := s) (b := t))).some
  choose c m a b k using fun t => (D t).basis_eq
  have d {t : Stage} (i) {f} (h : f ∈ t.fns n) (x) : p i (Shtuka.mono x * f) = ∑ j, c t j • p i (Shtuka.mono (x + a t j) * (D t).proj j f) := by
    conv_lhs => rw [← (D t).sum_eq (Stage.functions_mono le_sup_right h)]
    simp only [← map_smul, Finset.mul_sum, map_sum, k]; congr! 2; ext; simp [Shtuka.mono_add]; ring
  refine ⟨⟨p, fun t R => ?_, fun t => ⟨_, isCompact_box (k := (s ⊔ t).2), e.mono fun i e x o f h => ?_⟩⟩, e⟩
  · obtain ⟨C, l⟩ := h.exists_le (2 * R)
    refine ⟨(s ⊔ t).1, 2 * C, ?_⟩
    filter_upwards [e, l, h.mem, eventually_mul_pow σ (D t).C R, eventually_all.2 fun j => eventually_mul_pow σ ‖c t j‖₊ C] with i e l r g y f h u
    have w (j) : Capped s ((2 * R) ^ σ.N i) ((D t).proj j f) := ⟨(D t).proj_mem j (h.mono le_sup_right).1, fun _ => ((D t).proj_le j fun _ y _ => h.2 y).trans g⟩
    have o : Shtuka.mono 0 = (1 : Pt n → Cl) := by ext; simp
    have x (j) : p i (Shtuka.mono (a t j) * (D t).proj j f) u ∈ s.1 ∧ ‖p i (Shtuka.mono (a t j) * (D t).proj j f) u‖₊ ≤ C ^ σ.N i := by
      by_cases o : a t j ∈ box n s.2; swap; · simp [e.2 _ o _ (w j).1]
      have k := one_mul ((2 * R) ^ σ.N i) ▸ Capped.mul (r := 1) ⟨mono_mem_functions_of_norm_le o, by simp⟩ (w j)
      rw [e.1 ⟨_, k.bdd⟩]; exact ⟨r _ k.bdd u, l _ k u⟩
    rw [show p i f u = ∑ j, c t j * p i (Shtuka.mono (a t j) * (D t).proj j f) u by simpa [o] using congrFun (d i h.1 0) u]
    exact ⟨sum_mem fun j _ => mul_mem (m t j) (le_sup_left (a := s.1) (x j).1), IsUltrametricDist.nnnorm_sum_le_of_forall_le fun j _ => by
      grw [nnnorm_mul, (x j).2, y j]⟩
  · refine (d i h x).trans (Finset.sum_eq_zero fun j _ => ?_)
    rw [e.2 _ (fun l => o ((add_mem_cancel_right (mem_box.2 (b t j))).1 (box_mono le_sup_left l))) _ ((D t).proj_mem j (Stage.functions_mono le_sup_right h)), smul_zero]

namespace Test
variable (q : Test n ι)

theorem ordinary (h : IsRow s f) : Ordinary fun i => .of fun u v => q.app i (f i v) u := by
  obtain ⟨R, h⟩ := h.capped
  obtain ⟨𝕜, C, b⟩ := q.bdd s R
  exact .of_le (r := C) 𝕜 ((h.and b).mono fun _ h u v => h.2 _ (h.1 v) u)

def comp {F : σ → Pt n → Cl} (h : ∃ s, IsRow s fun i (_ : Unit) => F i) (a b : SL(n, ℚ_[ℓ])) : Test n ι where
  app i := q.app i ∘ₗ .mulLeft _ (F i) ∘ₗ .funLeft _ _ fun z => a • z.translate b.1
  bdd t R := by
    obtain ⟨s, h⟩ := h
    obtain ⟨⟨r, h⟩, t', -, m⟩ := And.intro h.capped (exists_comp_translate_mem_functions t a.1 b.1)
    obtain ⟨𝕜, C, l⟩ := q.bdd (s ⊔ t') (r * R)
    exact ⟨𝕜, C, (h.and l).mono fun i h f k => h.2 _ (mul_pow r R _ ▸ ((h.1 ()).mono le_sup_left).mul (.mono ⟨m f k.1, fun _ => k.2 _⟩ le_sup_right))⟩
  smooth t := by
    obtain ⟨⟨s, h⟩, t', -, m⟩ := And.intro h (exists_comp_translate_mem_functions t a.1 b.1)
    obtain ⟨C, c, l⟩ := q.smooth (s ⊔ t')
    refine ⟨_, c.image (f := (b⁻¹.1 * · * a⁻¹.1)) (by fun_prop), (h.1.and l).mono fun i h c o f k => .trans (congrArg (q.app i) ?_) <|
      h.2 (b.1 * (c * a.1)) (fun k => o ⟨_, k, ?_⟩) _ (mul_mem (Stage.functions_mono le_sup_left (h.1 ())) (Stage.functions_mono le_sup_right (m f k)))⟩
    · ext; simp [Shtuka.sl_smul, Shtuka.mono_smul, Shtuka.mono_translate, mul_left_comm]
    · simp [← mul_assoc, Matrix.adjugate_mul]; simp [mul_assoc, Matrix.mul_adjugate]

theorem comp_app {F : σ → Pt n → Cl} (h a b i f) : (q.comp (F := F) h a b).app i f = q.app i (F i * fun z => f (a • z.translate b.1)) := rfl

end Test
end Labelled
end SteinbergForms.Leaf
