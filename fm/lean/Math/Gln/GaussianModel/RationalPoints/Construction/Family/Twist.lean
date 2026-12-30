import Gln.GaussianModel.RationalPoints.Construction.Family.MovingZero

noncomputable section
namespace GaussianFoundations.Points.Construction
open Filter Topology Lin.Sub Fam
variable {k : Type} [Field k] [Ground k] {ι β J V : Type} [Finite ι] [Fintype β] [Finite J] [AddCommGroup V] [Module k V] {L : Lin} [Module k L.M] [Linear k L]
  {w : β → M k → k}

private theorem isBasis_pencil : IsBasis (fun c (u : M k) => pen u c) 2 := by
  have i : LinearIndependent k fun c (u : M k) => pen u c := Fintype.linearIndependent_iff.2 fun g e => by
    have a : ∑ c, g c * ![0, 1] c = 0 := by simpa only [Finset.sum_apply] using! congrFun e 0
    have b : ∑ c, g c * ![1, 0] c = 0 := by simpa only [Finset.sum_apply] using! congrFun e (.mk 0 0 (by simp))
    simpa using And.intro b a
  have s := isSystem_forms (k := k) (.single () 1)
  rw [Finsupp.single_eq_same] at s
  have d := s.finrank_eq (by simp)
  refine ⟨i, Submodule.eq_of_le_of_finrank_le (S₂ := forms (X := M k) (.single () 1)) (Submodule.span_le.2 (Set.range_subset_iff.2 (IsForm.pen (X := M k) ()))) ?_ ▸ s⟩
  erw [finrank_span_eq_card i]; simp at d ⊢; omega

private theorem pencil_trick {U a} (s : IsSystem (k := k) U a) {f g} (m : f ∈ U) (m' : g ∈ U) (q : M k)
    (z : ∀ᶠ u in general (M k), pen u 0 * f (q + u) + pen u 1 * g (q + u) = 0) [Uncountable k] (u : M k) : pen u 0 * f (q + u) + pen u 1 * g (q + u) = 0 := by
  obtain ⟨W, s, l⟩ := isBasis_pencil.system.exists_mul_le (s.add q)
  have mem c {f} (m : f ∈ U) : (fun u => pen u c * f (q + u)) ∈ W :=
    l (Submodule.mul_mem_mul (Submodule.subset_span ⟨c, rfl⟩) (mem_composed.2 ⟨f, m, by simp only [add_comm]⟩))
  by_contra n
  obtain ⟨u, a, b⟩ := (z.and (general_le_cofinite (s.eventually_ne_zero (add_mem (mem 0 m) (mem 1 m')) fun e => n (congrFun e u)))).exists
  exact b a

variable [Uncountable k] [Ranked L]

private theorem rk_pencil_le {a} (h : IsBasis w a) {N : L.Sub (β × ι)} {G : L.Sub (Fin 2 × β × ι)} {q v : M k} (n : v ≠ 0)
    (l : G ≤ N.scalarComap (evalAt _ (fun c u => pen u c) v)) (z : ∀ᶠ u in general (M k), G ≤ (scalarKer (evalAt ι w (q + u))).scalarComap (evalAt _ (fun c u => pen u c) u)) :
    rk G ≤ rk (N ⊓ (scalarKer (evalAt ι w (q + v)) ⊓ scalarKer (evalAt ι w (q + -v)))) := by
  have one : pen v 0 = 1 := by rcases v with _ | _; exacts [(n rfl).elim, rfl]
  have neg : pen (-v) = pen v := by rcases v with _ | _ <;> rfl
  let f (x : Fin 2 × β × ι → L.M) (ℓ : Module.Dual k L.M) i c : M k → k := ∑ b, ℓ (x (c, b, i)) • w b
  have mem x ℓ i c : f x ℓ i c ∈ Submodule.span k (.range w) := (Submodule.mem_span_range_iff_exists_fun k).2 ⟨_, rfl⟩
  have val x ℓ i u s : ℓ (act (evalAt ι w s) (act (evalAt _ (fun c u => pen u c) u) x) i) = pen u 0 * f x ℓ i 0 s + pen u 1 * f x ℓ i 1 s := by
    simp [act_evalAt, f, Finset.mul_sum, ← Finset.sum_add_distrib]; congr! 1; ring
  have zero {x} (m : x ∈ G) ℓ i := pencil_trick h.system (mem x ℓ i 0) (mem x ℓ i 1) q (z.mono fun u l => by simp [← val, mem_bot.1 (mem_scalarComap.1 (mem_scalarComap.1 (l m)))])
  rw [← rank_scalarMap_eq_of_injOn (f := evalAt _ (fun c u => pen u c) v)]
  · refine rk_mono (scalarMap_le_iff_le_scalarComap.2 fun x m => ?_)
    simp only [mem_scalarComap, mem_inf, mem_bot]
    refine ⟨l m, ?_, ?_⟩ <;> refine funext fun i => (Module.forall_dual_apply_eq_zero_iff k _).1 fun ℓ => ?_
    exacts [by rw [val, zero m], by rw [val, ← neg, zero m]]
  refine fun x m e => funext fun ⟨c, b, i⟩ => (Module.forall_dual_apply_eq_zero_iff k _).1 fun ℓ => ?_
  have e s : f x ℓ i 0 s + pen v 1 * f x ℓ i 1 s = 0 := by simpa [e, one] using (val x ℓ i v s).symm
  have z : f x ℓ i 1 = 0 := by
    by_contra n
    have p := ((IsForm.pen (X := M k) () 1).sub ((IsForm.pen (X := M k) () 0).const_mul (pen v 1))).eventually_ne_zero (p := 0) (show (1 : k) - _ * 0 ≠ 0 by simp)
    obtain ⟨u, a, b⟩ := (p.and ((add_right_injective q).tendsto_cofinite.eventually (h.system.eventually_ne_zero (mem x ℓ i 1) n))).exists
    exact mul_ne_zero a b (by simp only [Variety.proj_self]; linear_combination zero m ℓ i u - pen u 0 * e (q + u))
  exact Fintype.linearIndependent_iff.1 h.indep (fun b => ℓ (x (c, b, i))) (show f x ℓ i c = 0 by fin_cases c <;> simp_all [funext_iff, -val]) b

namespace Fam
variable [Complete L] {t v : J → ℤ} {Y : (Fam (J → M k) L).Sub ι} {a : ℕ}

theorem fin_moving {a} (h : IsBasis w a) (l : 1 < a) {N : (Fam (J → M k) L).Sub (β × ι)} (n : ∀ v, Fam.Fin v N) (v) : Fam.Fin v (moving w N) := by
  obtain ⟨v, φ, rfl⟩ : ∃ (u : J → ℤ) (φ : ℤ), twisted u φ = v := ⟨fun j => v (some j), v none, funext fun | none | some _ => rfl⟩
  exact Class.inf _ (fin_lift.2 (n v)) (Class.left _ (deg_zeroAt L h l _).2.1)

private theorem fibre_pencil {a} (h : IsBasis w a) (l : 1 < a) (S : (Fam (J → M k) L).Sub (β × ι)) {v : M k} (n : v ≠ 0) : ∀ᶠ p in general (Option J → M k),
    rk (Γ (twisted 0 1) (fun c (u : M k) => pen u c) (moving w S)) ≤
      rk ((S.fibre fun j => p j) ⊓ (scalarKer (evalAt ι w (p none + v)) ⊓ scalarKer (evalAt ι w (p none + -v)))) := by
  have z : ∀ᶠ p in general _, (moving w S).fibre p ≤ scalarKer (evalAt ι w (p none)) := by
    filter_upwards [(le_iff (Y := moving w S)).1 inf_le_right, fibre_left ι (zeroAt J L w), fibre_zeroAt J L h l] with p a b c; rwa [b, c, left_scalarKer] at a
  have s : shift (twisted 0 1) v (moving w S) ≤ Fam.lift S := (Lax.mono _ inf_le_left).trans_eq (by rw [pull_pull]; simp [move, twisted])
  generalize moving w S = N at z s
  have le := ((le_Γ_iff (twisted 0 1) N isBasis_pencil.inSystem).1 le_rfl v).trans (scalarComap_mono _ s)
  have f := fibre_Γ (twisted 0 1) N isBasis_pencil.inSystem
  generalize Γ (twisted 0 1) (fun c (u : M k) => pen u c) N = G at le f
  filter_upwards [fibre_rk G, le_iff.1 le, fibre_kcomap (Fam.lift S) (evalAt (β × ι) (fun c u => pen u c) v), fibre_pull S restrict_some_surjective (by fun_prop), f,
    z.slide] with p a b c d f z
  rw [c, d] at b; rw [← a]; refine rk_pencil_le h n b ?_
  filter_upwards [z (φ := (move (twisted 0 1) · p)) (by fun_prop) 0 (by simp), Curve.le_sections.1 f.le] with u z l
  simpa [move, twisted] using l.trans (scalarComap_mono _ z)

theorem deg_moving_le (h : IsBasis w (a + 2)) (pos : 0 < a) (n : ∀ v, Fam.Fin v (Γ t w Y)) :
    Fam.deg (twisted 0 1) (moving w (Γ t w Y)) + 2 * rk (moving w (Γ t w Y)) ≤ count t Y a := by
  classical
  have l : (1 : ℤ) < a + 2 := by omega
  have b := (antitone_count (twisted 0 1) (moving w (Γ t w Y))).le_of_tendsto (tendsto_count (fin_moving h l n _)) 2
  rw [← rk_Γ _ _ (a := 2) isBasis_pencil two_pos] at b
  obtain ⟨v, two⟩ := (finite_torsion (k := k) (a := 2) two_ne_zero).exists_notMem
  obtain ⟨q, all⟩ := (fibre_pencil h l (Γ t w Y) (v := v) (by rintro rfl; simp at two)).adjoined.exists
  have ne : q + v ≠ q + -v := by simpa [two_smul, eq_neg_iff_add_eq_zero] using two
  obtain ⟨c, s⟩ := exists_similar_cut t Y (w := w) (S := {q + v, q + -v}) (by rwa [Finset.card_pair ne]) pos
  have r := s.rk_eq
  simp only [adjoined, Option.elim] at all
  generalize e : (scalarKer (evalAt ι w (q + v)) ⊓ scalarKer (evalAt ι w (q + -v)) : L.Sub _) = Z at all
  rw [show Curve.cut w {q + v, q + -v} (fun _ => ⊥) = const (J → M k) Z by simp [Curve.cut, ← e], Emb.rk_eq, ← count] at r
  refine eventually_const (f := general (J → M k)).1 ?_
  filter_upwards [all, fibre_rk (Γ t w Y ⊓ const _ Z), fibre_inf (Γ t w Y) (const _ Z), fibre_const (J → M k) Z] with p l c d f
  rw [d, f] at c; push_cast at b; linarith

theorem exists_image {a} (h : IsBasis w a) (l : 1 < a) {N : (Fam (J → M k) L).Sub (β × ι)} (n : Fam.Fin v N) (φ : ℤ) :
    ∃ I, Slices I (fun q => N.scalarMap₂ (evalAt ι w q)) ∧ Fam.Fin (twisted v φ) I ∧
      Fam.deg v N ≤ Fam.deg (twisted v φ) (moving w N) + Fam.deg (twisted v φ) I + a * φ ^ 2 * rk I := by
  obtain ⟨o, fin, d⟩ := deg_zeroAt L h l (twisted v φ)
  have z := fibre_zeroAt J L h l
  rw [moving]; generalize zeroAt J L w = K at *
  have r : rk (⊤ : (Fam (Option J → M k) L).Sub β) = rk K + 1 := by
    obtain ⟨p, a, b⟩ := (z.and (fibre_rk K)).exists
    simpa [← b, a, ← (const (J → M k)).rk_eq (scalarKer (evalRow w (p none)) : L.Sub β)] using (free_top (J := J) (L := L) h l (p none)).rk_eq
  obtain ⟨I, e, f, -⟩ := exists_tens o (Class.top _) le_top r (T := Fam.lift N ⊔ K.left ι) le_sup_right fun _ => by simp
  replace f := f (twisted v φ) (Class.sup _ (fin_lift.2 n) (Class.left _ fin))
  refine ⟨I, ?_, f, ?_⟩
  · have : ∀ᶠ p in general _, I.fibre p = (N.fibre (p ·)).scalarMap₂ (evalAt ι w (p none)) := by
      filter_upwards [fibre_sup (Fam.lift N) (K.left ι), fibre_sup (K.left ι) (tens ⊤ I), fibre_tens (⊤ : Lin.Sub _ β) I, fibre_top _ β L, fibre_left ι K, z,
        fibre_pull N restrict_some_surjective (by fun_prop)] with p a b c d f g i
      obtain ⟨_, u⟩ := h.exists_unitAt (L := L) l (p none)
      have m := u.scalarMap_valued_evalAt (le_refl (I.fibre p))
      rw [le_antisymm (a := valued ..) inf_le_right (tens_le_valued le_rfl)] at m
      rw [e, b, c, d, f, g, i, left_scalarKer] at a
      rw [← m]; simpa [scalarMap_sup, scalarMap_scalarComap] using congrArg (scalarMap₂ (evalAt ι w (p none))) a
    filter_upwards [this.adjoined] with q a
    filter_upwards [a, eventually_fibre_scalarMap_eq N (evalAt ι w q)] with p a b using a.trans b.symm
  have s := deg_super (fin_lift.2 n) (Class.left (κ := ι) _ fin)
  have d' := deg_tens o o le_rfl fin fin f
  rw [sup_of_le_left (b := K.tens I) inf_le_left] at d'
  rw [e, deg_tens o (Class.top _) le_top fin (Class.top _) f, d', r, deg_lift, deg_top, d, show twisted v φ none = φ from rfl] at s; linarith

variable (t v Y) in
def gain (φ : ℤ) (a : ℕ) : ℝ :=
  Fam.deg (twisted v φ) (moving (stdBasis k (a + 1)) (sec t Y (a + 1))) + φ ^ 2 * count t Y a - Fam.deg v (sec t Y a)

private theorem expand {Λ : Type} [AddCommGroup Λ] {f : Λ → ℝ} (h : f ∈ intForms Λ) (v t : Λ) (φ : ℤ) :
    f (v + φ • t) = f v + φ * (f (v + t) - f v - f t) + φ ^ 2 * f t := by
  let P (φ : ℤ) := f (v + φ • t) = f v + φ * (f (v + t) - f v - f t) + φ ^ 2 * f t
  have e (φ : ℤ) : f (v + (φ + 1) • t) + f (v + (φ - 1) • t) = 2 * f (v + φ • t) + 2 * f t := by simpa [add_smul, sub_smul, add_assoc, add_sub_assoc] using h (v + φ • t) t
  refine (show P φ ∧ P (φ + 1) from ?_).1
  induction φ with
  | zero => simp [P]; ring
  | succ n ih => refine ⟨ih.2, ?_⟩; have := e (n + 1); simp only [P, add_sub_cancel_right] at *; push_cast at *; linarith [ih.1, ih.2]
  | pred n ih => refine ⟨?_, by simpa using ih.1⟩; have := e (-n); simp only [P] at *; push_cast at *; linarith [ih.1, ih.2]

variable (y : ∀ v, Fam.Fin v Y) (s : ∀ᶠ a in atTop, ∀ v, Fam.Fin v (sec t Y a))
  (inc : Tendsto (fun a => Fam.deg v (sec t Y (a + 1)) - Fam.deg v (sec t Y a)) atTop (𝓝 (Fam.deg v Y)))
include y

private theorem tendsto_step : Tendsto (fun a => count t Y (a + 1) - count t Y a) atTop (𝓝 (rk Y)) := by
  convert (((tendsto_add_atTop_iff_nat 1).2 (tendsto_count (y t))).sub (tendsto_count (y t))).add_const (rk Y) using 2 <;> push_cast <;> ring

include s inc

private theorem le_gain (φ : ℤ) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ a in atTop, -(φ * (Fam.deg (v + t) Y - Fam.deg v Y - Fam.deg t Y) + φ ^ 2 * rk Y) - ε < gain t v Y φ a := by
  have onto : Function.Surjective fun p : Option J → M k => move t (p none) fun j => p j := fun p => ⟨adjoined 0 p, move_zero ..⟩
  let Z := pull _ onto (by fun_prop) Y
  have mv u (p : Option J → M k) : move t (move (twisted v φ) u p none) (fun j => move (twisted v φ) u p j) = move (v + φ • t) u (move t (p none) fun j => p j) := by
    ext; simp only [move, twisted, Option.elim, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; module
  have d : Fam.deg (twisted v φ) Z = _ := (deg_pull _ _ mv).trans (expand (deg_mem_intForms y) v t φ)
  obtain ⟨δ, p, near⟩ := Metric.isOpen_iff.1 (isClosed_deg (twisted v φ) (Fam.deg (twisted v φ) Z + ε / 2)).isOpen_compl Z fun h => by linarith [h.2]
  filter_upwards [eventually_gt_atTop 0, (tendsto_add_atTop_nat 1).eventually s, (tendsto_step (t := t) y).eventually_const_lt (sub_lt_self _ p),
    (inc.add ((tendsto_count (y t)).const_mul ((φ : ℝ) ^ 2))).eventually_const_lt (sub_lt_self _ (half_pos pos))] with a pos s r b
  have h := isBasis_std (k := k) (a + 1)
  obtain ⟨I, i, f, c⟩ := exists_image h (by omega) (s v) φ
  have le : I ≤ Z := i.le (F' := fun q => shift t q Y) (by
    filter_upwards [(fibre_pull Y onto (by fun_prop)).adjoined] with q a
    filter_upwards [a, fibre_pull Y (move_surjective t q) (by fun_prop)] with p a b using a.trans b.symm)
    fun q => scalarMap_le_iff_le_scalarComap.2 ((le_Γ_iff t Y h.inSystem).1 le_rfl q)
  have e : rk I = count t Y (a + 1) - count t Y a := by
    obtain ⟨q, e⟩ := i.rk_eq.exists
    obtain ⟨c, s⟩ := exists_similar_zero t Y h pos q
    have := rk_kexact (evalAt ι (stdBasis k (a + 1)) q) (sec t Y (a + 1))
    rw [← s.rk_eq, e, Emb.rk_eq] at this; exact eq_sub_of_add_eq' this
  have z : rk Z = rk Y := Emb.rk_eq ..
  have u := not_le.1 fun l => near (a := I) (by rw [Metric.mem_ball, dist_of_le le]; linarith) ⟨f, l⟩
  grw [rk_mono le, z] at c
  rw [gain]; push_cast at c; linarith

theorem tendsto_gain (φ : ℤ) : Tendsto (gain t v Y φ) atTop (𝓝 (-(φ * (Fam.deg (v + t) Y - Fam.deg v Y - Fam.deg t Y) + φ ^ 2 * rk Y))) := by
  refine (tendsto_add_atTop_iff_nat 1).1 (Metric.tendsto_nhds.2 fun ε pos => ?_)
  have one {P} := (tendsto_add_atTop_nat 1).eventually (p := P)
  filter_upwards [eventually_gt_atTop 0, one (one s), one (le_gain y s inc φ pos), one (le_gain y s inc (-φ) (half_pos pos)),
    ((tendsto_step (t := t) y).const_mul (2 * (φ : ℝ) ^ 2)).eventually_const_lt (sub_lt_self _ (half_pos pos))] with a p s l l' r
  have h := isBasis_std (k := k) (a + 1 + 1)
  have pure := deg_moving_le (a := a) h p s
  have f := deg_mem_intForms (fin_moving h (by omega) s)
  have sl := slices_moving h (by omega) (sec t Y (a + 1 + 1))
  obtain ⟨q, e, d⟩ := (sl.rk_eq.and (sl.deg_eq v)).exists
  obtain ⟨c, i⟩ := exists_similar_zero t Y h (by omega) q
  rw [← i.rk_eq, Emb.rk_eq, ← count] at e
  rw [i.symm.deg_eq (Class.inf _ (s v) (by in_class)), deg_shift] at d
  have law := f (twisted v 0) (φ • twisted 0 1)
  beta_reduce at law
  rw [IntForm.zsmul f, show twisted v 0 + φ • twisted 0 1 = twisted v φ by ext (_ | _) <;> simp [twisted],
    show twisted v 0 - φ • twisted 0 1 = twisted v (-φ) by ext (_ | _) <;> simp [twisted]] at law
  rw [← e] at pure
  simp only [gain, Real.dist_eq, abs_sub_lt_iff, Int.cast_neg] at *
  constructor <;> linarith [mul_le_mul_of_nonneg_left pure (sq_nonneg (φ : ℝ))]

end Fam
end GaussianFoundations.Points.Construction
