import Gln.GaussianModel.RationalPoints.Construction.Family.Curve.DegreeRules
import Gln.GaussianModel.RationalPoints.Scalars.Tensor
import Gln.GaussianModel.RationalPoints.Scalars.OrdinarySubspaces

noncomputable section
namespace GaussianFoundations.Points.Construction
open Filter Topology Lin.Sub Curve
variable {k : Type} [Field k] {ι κ β σ J : Type} [Finite ι] [Finite κ] [Finite β] [Finite σ] [Finite J] {L L' : Lin} [Module k L.M] [Linear k L]
  [Module k L'.M] [Linear k L']

variable (k) in
def Scales [Ranked L] [Ranked L'] (P : L.Sub ι → Prop) (φ : L.Sub ι → L'.Sub κ) (b : ℝ) : Prop :=
  ∃ a : ℝ, ∀ (σ β : Type) [Finite σ] [Finite β] (f : Matrix σ β k) (N : σ → L.Sub ι), (∀ s, P (N s)) → (∀ x : β → k, act f x = 0 → x = 0) →
    rk ((Lin.Sub.pi fun s => φ (N s)).scalarComap (kroneckerOneRight κ f)) = a * Nat.card β + b * rk ((Lin.Sub.pi N).scalarComap (kroneckerOneRight ι f))

theorem kcomap_right_le {f : Matrix σ β k} (i : ∀ x : β → k, act f x = 0 → x = 0) (N : L.Sub ι) : (N.right σ).scalarComap (kroneckerOneRight ι f) ≤ N.right β := by
  classical
  obtain ⟨g, e⟩ := (actₗ k f).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 i)
  have e : scalarComp (matrixOf g) f = 1 := ext_act fun x => by simpa using LinearMap.congr_fun e x
  exact fun x m => by
    have := mem_scalarComap.1 (right_le_scalarComap (matrixOf g) N (mem_scalarComap.1 m))
    have inv (y : β → L.M) : act (matrixOf g) (fun s => act f y s) = y := (act_scalarComp ..).symm.trans (by simp [e])
    rw [act_kroneckerOneRight, act_kroneckerOneRight] at this; dsimp only at this; simpa only [inv] using this

section
variable [Tensor L] [Siteless k L]

variable (k ι) in
theorem scales_tens {Q' Q : L.Sub κ} (l : Q' ≤ Q) :
    Scales k (fun N : L.Sub ι => Indep N Q' ∧ Indep N Q) (fun N => Q'.right ι ⊔ N.tens Q) (rk Q - rk Q') := by
  refine ⟨Nat.card ι * rk Q', fun σ β _ _ f N h inj => ?_⟩
  have i : Indep (Lin.Sub.pi N) Q := Class.pi (Apart Q) fun s => (h s).2
  have i' : Indep (Lin.Sub.pi N) Q' := Class.pi (Apart Q') fun s => (h s).1
  have e : (Lin.Sub.pi fun s => Q'.right ι ⊔ (N s).tens Q) = (Q'.right _ ⊔ (Lin.Sub.pi N).tens Q).reindex (.prodAssoc ..) := by
    rw [reindex_eq_map, Lin.Sub.map_sup, ← reindex_eq_map, ← reindex_eq_map, pi_sup]; congr 1 <;> ext <;> simp [forall_and, forall_comm (α := σ) (β := κ)]
  have le := (scalarComap_mono _ (pi_mono fun s => sup_le (b := (N s).tens Q) (right_mono l) inf_le_right)).trans (kcomap_right_le inj (Q.right ι))
  trans rk ((Q'.right _ ⊔ ((Lin.Sub.pi N).scalarComap (kroneckerOneRight ι f)).tens Q).reindex (.prodAssoc ..))
  · rw [← inf_eq_left.2 le, ← layer_tens_kcomap i' l, e]; congr 1; ext; simp
  · rw [rk_reindex, rk_layer_tens (Class.kcomap (Apart Q) i) (Class.kcomap (Apart Q') i') l]; simp; ring

variable (k ι) in
theorem scales_pow {Q' Q : L.Sub Unit} (l : Q' ≤ Q) :
    Scales k (fun N : L.Sub ι => Indep N Q' ∧ Indep N Q) (fun N => Q'.pow ι ⊔ N ⊓ Q.pow ι) (rk Q - rk Q') := by
  refine ⟨Nat.card ι * rk Q', fun σ β _ _ f N h inj => ?_⟩
  have i : Indep (Lin.Sub.pi N) Q := Class.pi (Apart Q) fun s => (h s).2
  have i' : Indep (Lin.Sub.pi N) Q' := Class.pi (Apart Q') fun s => (h s).1
  have e : (Lin.Sub.pi fun s => Q'.pow ι ⊔ N s ⊓ Q.pow ι) = Q'.pow _ ⊔ Lin.Sub.pi N ⊓ Q.pow _ := by rw [pi_sup]; congr 1 <;> ext <;> simp [forall_and]
  have le := (scalarComap_mono _ (pi_mono fun s => sup_le (pow_mono l) (inf_le_right (a := N s)))).trans (kcomap_right_le inj (Q.pow ι))
  trans rk (Q'.pow _ ⊔ (Lin.Sub.pi N).scalarComap (kroneckerOneRight ι f) ⊓ Q.pow _)
  · rw [← inf_eq_left.2 le, ← layer_pow_kcomap i' l, e]; congr 1; ext; simp
  · rw [rk_layer_pow (Class.kcomap (Apart Q) i) (Class.kcomap (Apart Q') i') l]; simp; ring

end

namespace Fam
variable [Ground k] [Uncountable k] {t : J → ℤ}

section
variable [Ranked L] [Ranked L'] {Y : (Fam (J → M k) L).Sub ι} {P : L.Sub ι → Prop} {φ : L.Sub ι → L'.Sub κ} {b : ℝ} {Y' : (Fam (J → M k) L').Sub κ}

variable (t) in
theorem rk_cut_of_scales (h : Scales k P φ b) (e : ∀ᶠ p in general _, P (Y.fibre p) ∧ Y'.fibre p = φ (Y.fibre p)) {w : β → M k → k} {a} {S : Finset (M k)}
    (base : IsBasis w a) (pos : 0 < a) (l : a < S.card) :
    rk (cut w S fun u => shift t u Y') - a * rk Y' = b * (rk (cut w S fun u => shift t u Y) - a * rk Y) := eventually_const (f := general (J → M k)).1 <| by
  obtain ⟨c, h⟩ := h
  have eq {L : Lin} [Module k L.M] [Linear k L] {ι} [Finite ι] (F : M k → L.Sub ι) :
      cut w S F = (Lin.Sub.pi fun u : S => F u).scalarComap (kroneckerOneRight ι (.of fun u b => w b u.1)) := by ext; simp [evalAt]; rfl
  filter_upwards [e, fibre_rk Y, fibre_rk Y', fibre_rk (cut w S fun u => shift t u Y), fibre_rk (cut w S fun u => shift t u Y'), fibre_cut_shift t w Y S,
    fibre_cut_shift t w Y' S, eventually_all.2 fun u : S => (Morphism.general (by fun_prop) (move_surjective t u.1)).eventually e] with p e r r' s s' f f' on
  have one := h Unit Unit 1 _ (fun _ => e.1) (by simp)
  classical simp [kroneckerOneRight_eq, ← e.2, r, r'] at one
  rw [← s, ← s', f, f', eq, eq]
  simp only [fun u => (on u).2]
  rw [h _ _ _ _ (fun u => (on u).1) fun x z => ?_, one, ← base.card_eq pos]; · push_cast; ring
  have := eq_zero_of_evalAt (x := fun p : β × Unit => x p.1) base.indep <| (base.system.determined l).evalAt (mem_span_self w) fun u m => by
    rw [evalAt, act_scalarMatrix_of_formula]; exact funext fun _ => congrFun z ⟨u, m⟩
  exact funext fun b => congrFun this (b, ())

variable [Complete L] [Complete L']

variable (t) in
theorem of_scales (h : Scales k P φ b) (pos : 0 ≤ b) (e : ∀ᶠ p in general _, P (Y.fibre p) ∧ Y'.fibre p = φ (Y.fibre p)) :
    (Fam.Fin t Y' ↔ b = 0 ∨ Fam.Fin t Y) ∧ Fam.deg t Y' = b * Fam.deg t Y := by
  suffices height t Y' = .ofReal b * height t Y by
    obtain rfl | p := pos.eq_or_lt <;> simp [fin_iff, Fam.deg, ENNReal.mul_eq_top, ne_of_gt, *]
  refine tendsto_nhds_unique (tendsto_height t Y') ((ENNReal.Tendsto.const_mul (tendsto_height t Y) (by simp)).congr' ((eventually_gt_atTop 0).mono fun a p => ?_))
  obtain ⟨S, m, large⟩ := exists_grids (k := k)
  have s := isBasis_sec (.single (0 : M k) a)
  rw [Finsupp.degree_single] at s
  have : count t Y' a - a * rk Y' = b * (count t Y a - a * rk Y) := tendsto_nhds_unique_of_eventuallyEq
    (((continuous_rk.tendsto _).comp (tendsto_cut t Y' s.inSystem m large)).sub_const _)
    ((((continuous_rk.tendsto _).comp (tendsto_cut t Y s.inSystem m large)).sub_const _).const_mul b)
    ((large.eventually_gt_atTop a).mono fun n l => rk_cut_of_scales t h e s (mod_cast p) (mod_cast l))
  beta_reduce; rw [← ENNReal.ofReal_mul pos]; congr 1; linarith

variable {P : Class L} [P.HasScalars k] (φ : PartialRankEmbedding P L') [φ.KeepsScalars k]

omit [Ground k] [Uncountable k] [Complete L] [Complete L'] in
variable (k ι) in
theorem _root_.GaussianFoundations.Points.Construction.scales_rank_one : Scales k (fun N : L.Sub ι => P N) (fun N => φ N) 1 := ⟨0, fun _ _ _ _ f N h _ => by
  rw [← φ.map_pi h, ← φ.map_kcomap (k := k) (f := kroneckerOneRight ι f) (P.pi h), φ.rk_eq (P.kcomap (P.pi h))]; simp⟩

theorem fin_fam (h : P.fam _ Y) : Fam.Fin t (φ.fam _ Y) ↔ Fam.Fin t Y := by
  simpa using (of_scales t (scales_rank_one k ι φ) zero_le_one (Eventually.and h (fibre_fam φ h))).1

theorem deg_fam (h : P.fam _ Y) : Fam.deg t (φ.fam _ Y) = Fam.deg t Y := by
  simpa using (of_scales t (scales_rank_one k ι φ) zero_le_one (Eventually.and h (fibre_fam φ h))).2

end

theorem exists_deg_le [Tensor L] [Siteless k L] [Complete L] {Y : (Fam (J → M k) L).Sub ι} {r : ℝ} (h : Fam.Fin t Y → Fam.deg t Y < r) :
    ∃ K : ℝ, ∀ {Q' Q : L.Sub Unit}, Q' ≤ Q → (∀ᶠ p in general _, Indep (Y.fibre p) Q' ∧ Indep (Y.fibre p) Q) → ∀ T, Fam.Fin t T →
      Fam.deg t T ≤ (rk Q - rk Q') * r + K * dist T (const _ (Q'.pow ι) ⊔ Y ⊓ const _ (Q.pow ι)) := by
  obtain ⟨D, S, big, pos, lt⟩ := exists_cut_lt h
  refine ⟨S.card + D.degree, fun {Q' Q} l i T f => ?_⟩
  set Y' := const (J → M k) (Q'.pow ι) ⊔ Y ⊓ const _ (Q.pow ι)
  have e := rk_cut_of_scales t (Y := Y) (Y' := Y') (scales_pow k ι l) (by
    filter_upwards [i, fibre_sup (const _ (Q'.pow ι)) (Y ⊓ const _ (Q.pow ι)), fibre_inf Y (const _ (Q.pow ι)), fibre_const _ (Q.pow ι), fibre_const _ (Q'.pow ι)]
      with p i a b c d using ⟨i, by rw [a, b, c, d]⟩) (isBasis_sec D) pos big
  have a := (le_abs_self _).trans ((abs_rk_sub_le ..).trans ((dist_finsetInf S _ _).trans (S.sum_le_card_nsmul _ (dist T Y') fun u _ =>
    (dist_kcomap_le (evalAt ι (secBasis D) u) (shift t u T) (shift t u Y')).trans (by simp))))
  have b := mul_le_mul_of_nonneg_left (neg_le_of_abs_le (abs_rk_sub_le T Y')) (mod_cast pos.le : (0 : ℝ) ≤ D.degree)
  have c := deg_le_cut f (isBasis_sec D) S
  have d := mul_le_mul_of_nonneg_left lt.le (sub_nonneg.2 (rk_mono l))
  simp only [cut, nsmul_eq_mul] at a c d e; linarith

end Fam
end GaussianFoundations.Points.Construction
