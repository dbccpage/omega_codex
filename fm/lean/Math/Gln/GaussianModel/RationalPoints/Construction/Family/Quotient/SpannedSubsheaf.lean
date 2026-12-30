import Gln.GaussianModel.RationalPoints.Construction.Family.Quotient.GeneratedSheaf
import Gln.GaussianModel.RationalPoints.Construction.Family.Quotient.Defs
import Gln.GaussianModel.RationalPoints.Construction.Family.Mixture

noncomputable section
namespace GaussianFoundations.Points.Construction
open Filter Topology Lin.Sub Curve
variable {k : Type} [Field k] [Ground k] [Uncountable k] {ι β J : Type} [Finite ι] [Finite β] [Finite J] {L : Lin} [Module k L.M] [Linear k L]
  {t : J → ℤ} {w : β → M k → k} {e : ℤ} {S : Finset (M k)} {ε : ℝ}

omit [Ground k] [Uncountable k] in
private theorem evalAt_sub (q u : M k) : evalAt ι (fun b u => w b (u + q)) (u - q) = evalAt ι w u := congrArg (evalAt ι w) (sub_add_cancel u q)

omit [Uncountable k] in
private theorem exists_polar (h : IsBasis w (e + S.card)) : ∃ σ : M k, ∀ (q : M k) {O G} {N : L.Sub (β × ι)},
    (∀ u ∈ S, u - q ∈ O ∧ N ≤ scalarComap (evalAt ι w u) (G (u - q))) → Polar O G (fun b u => w b (u + q)) N e (σ - e • q) := by
  obtain ⟨m, D, n, d, s⟩ := h.system
  refine ⟨divSum D - ∑ u ∈ S, u, fun q O G N l => ?_⟩
  obtain ⟨m', n', c⟩ := composed_add_sec D q
  have move (D : M k →₀ ℤ) : (D.mapDomain (· - q)).degree = D.degree ∧ divSum (D.mapDomain (· - q)) = divSum D - D.degree • q := by
    induction D using Finsupp.induction_linear with
    | zero => simp
    | add D E a b => simp only [Finsupp.mapDomain_add, map_add, a, b, add_smul, true_and]; abel
    | single u n => simp [smul_sub]
  refine ⟨S.map (Equiv.subRight q).toEmbedding, D.mapDomain (· - q), fun u => (m (u + q) * m' u)⁻¹, by simp [n, n'], fun b => ?_,
    by rw [(move D).1, d, Finset.card_map], ?_, Finset.forall_mem_map.2 fun u o => (l u o).1, le_cut.2 (Finset.forall_mem_map.2 fun u o =>
      (l u o).2.trans_eq (congrArg (scalarComap · _) (evalAt_sub q u).symm))⟩
  · obtain ⟨f, o, e⟩ := mem_scaled.1 (s.le (mem_span_self w b))
    obtain ⟨g, o, e'⟩ := mem_scaled.1 (c.le (mem_composed.2 ⟨f, o, rfl⟩))
    convert o using 1; ext u
    have := n (u + q); have := n' u
    simp only [Pi.mul_apply, ← e, ← congrFun e' u]; field_simp
  · simp [(move D).2, d, add_smul]; abel

variable [Ranked L] [Complete L] {Y Y' : (Fam (J → M k) L).Sub ι}
namespace Fam

private theorem exists_values (h : InSystem w) (N : (Fam (J → M k) L).Sub (β × ι)) (ℓ : (J → M k) → M k) (m : Morphism ℓ) (s : ℓ.Surjective) :
    ∃ I : (Fam (J → M k) L).Sub ι, (∀ᶠ p in general _, I.fibre p = (N.fibre p).scalarMap₂ (evalAt ι w (ℓ p))) ∧ ∀ v, Fam.Fin v N → Fam.Fin v I := by
  obtain ⟨g, n, r⟩ : ∃ g : M k → k, (∀ᶠ u in cofinite, g u ≠ 0) ∧ Rational fun u => g u • evalAt ι w u := by
    by_cases! z : ∀ u, evalAt ι w u = 0
    · exact ⟨1, by simp, .of_forall fun _ _ _ => by simpa [z] using RegularAt.const 0⟩
    · obtain ⟨u, z⟩ := z
      obtain ⟨g, -, n, r⟩ := (h.exists_regular (ι := ι) u).resolve_left z
      exact ⟨g, n, eventually_all.2 fun i => eventually_all.2 fun b => (r i b).general⟩
  have r : Rational fun p => g (ℓ p) • evalAt ι w (ℓ p) := ((m.general s).eventually r).mono fun _ r i b => (r i b).comp m
  have f := fibre_of ((isFamily N).isFamily_scalarMap r)
  refine ⟨_, ?_, fun v h => finite_of_fibre_eq_scalarMap h r f⟩
  filter_upwards [f, (m.general s).eventually (n.filter_mono general_le_cofinite)] with p e n using e.trans (scalarMap_smul _ _ n)

theorem exists_generated (h : IsBasis w (e + S.card)) (n : e ≠ 0) (y : Fam.Fin t Y) (le : Y ≤ Y') {N} (sub : N ≤ Γ t w Y' ⊓ Fam.cut t w S Y) (pos : 0 < ε) :
    ∃ T, Fam.lift Y ≤ T ∧ T ≤ Fam.lift Y' ∧ (∀ (P : Class L) [P.HasScalars k], P.fam _ Y → P.fam _ N → P.fam _ T) ∧
      (∀ v φ, Fam.Fin v Y → Fam.Fin (v - φ • t) N → Fam.Fin (twisted v φ) T) ∧
      rk N - rk (Γ t w Y) ≤ Fam.deg (twisted t 1) T - Fam.deg t Y + e * (rk T - rk Y) + ε := by
  choose c hc using fun i => zsmul_surjective n (Infinite.natEmbedding (M k) i)
  let back (i : ℕ) (p : Option J → M k) := move t (-(p none + c i)) fun j => p j
  have onto (i) : (back i).Surjective := fun p => ⟨(·.elim (-c i) p), by simp [back]⟩
  have mor (i) : Morphism (back i) := by fun_prop
  have slide (i v φ u p) : back i (move (twisted v φ) u p) = move (v - φ • t) u (back i p) := by ext; simp [back, move, twisted]; module
  choose I fib fin using fun i => exists_values h.inSystem (pull _ (onto i) (mor i) N) (fun p => p none + c i) (by fun_prop)
    fun u => ⟨fun _ => u - c i, by simp⟩
  replace fib (i) : ∀ᶠ p in general _, (I i).fibre p = (N.fibre (back i p)).scalarMap₂ (evalAt ι w (p none + c i)) := by
    filter_upwards [fib i, fibre_pull N (onto i) (mor i)] with p a b; rw [a, b]
  have at_back {P : (J → M k) → Prop} (h : ∀ᶠ p in general _, P p) (i) := ((mor i).general (onto i)).eventually h
  have at_old {P : (J → M k) → Prop} (h : ∀ᶠ p in general _, P p) :=
    (Morphism.general (by fun_prop) (restrict_some_surjective (k := k) (J := J))).eventually h
  have line (i u p) : move t u (back i p) = move t (u - (p none + c i)) fun j => p j := by simp only [back, move_move, sub_eq_add_neg]
  have good {Y : (Fam (J → M k) L).Sub ι} {p u} (h : GoodAt Y.fibre (move t u p)) : GoodAt (fun u => Y.fibre (move t u p)) u :=
    h.comp (φ := fun u => move t u p) (by fun_prop)
  let T (m : ℕ) := Fam.lift Y ⊔ (Finset.range m).sup I
  obtain ⟨m, small⟩ : ∃ m, rk (T (m + 1)) - rk (T m) ≤ ε := by
    have := tendsto_atTop_ciSup (f := fun m => rk (T m)) (fun _ _ l => by simp only [T]; gcongr) ⟨_, Set.forall_mem_range.2 fun _ => rk_le_card _⟩
    exact (((this.comp (tendsto_add_atTop_nat 1)).sub this).eventually (ge_mem_nhds (by simpa))).exists
  have finite (v φ) (a : Fam.Fin v Y) (b : Fam.Fin (v - φ • t) N) : Fam.Fin (twisted v φ) (T (m + 1)) :=
    Class.sup _ (fin_lift.2 a) (Class.finsetSup _ fun i _ => fin i _ ((fin_pull _ _ (slide i v φ)).2 b))
  refine ⟨T (m + 1), le_sup_left, sup_le (Lax.mono _ le) (Finset.sup_le fun i _ => le_iff.2 ?_),
    fun P _ a b => Class.sup _ (Class.fam_pull _ _ a) (Class.finsetSup _ fun i _ => ?_), finite, ?_⟩
  · filter_upwards [fib i, fibre_pull Y' restrict_some_surjective (by fun_prop), at_old (isFamily Y').goodAt, at_back (le_iff.1 (sub.trans inf_le_left)) i,
      at_back (fibre_Γ t Y' h.inSystem) i] with p a b g l s
    have g := good (Y := Y') (p := back i p) (u := p none + c i) (by simpa only [line, sub_self, move_zero])
    rw [a, b, scalarMap_le_iff_le_scalarComap]; simpa only [line, sub_self, move_zero] using (l.trans_eq s).trans (g.isFamily.tame.sections_le h.inSystem g)
  · filter_upwards [fib i, at_back b i] with p a b using a ▸ P.kmap b
  have fibT (m) : ∀ᶠ p in general _,
      (T m).fibre p = (Y.fibre fun j => p j) ⊔ (Finset.range m).sup fun i => (N.fibre (back i p)).scalarMap₂ (evalAt ι w (p none + c i)) := by
    filter_upwards [eventually_countable_forall.2 fib, fibre_pull Y restrict_some_surjective (by fun_prop), fibre_finsetSup (.range m) I,
      fibre_sup (Fam.lift Y) ((Finset.range m).sup I)] with p a b c d
    simp only [T, d, c, b, a]
  obtain ⟨σ, polar⟩ := exists_polar (ι := ι) (L := L) h
  have poles (u) (o : u ∈ S) : ∀ᶠ p in general _, GoodAt Y.fibre (move t u p) ∧ N.fibre p ≤ (Y.fibre (move t u p)).scalarComap (evalAt ι w u) := by
    filter_upwards [(Morphism.general (by fun_prop) (move_surjective t u)).eventually (isFamily Y).goodAt, le_iff.1 (le_cut.1 (sub.trans inf_le_right) u o),
      fibre_kcomap (shift t u Y) (evalAt ι w u), fibre_pull Y (move_surjective t u) (by fun_prop)] with p g l a b using ⟨g, b ▸ a ▸ l⟩
  refine eventually_const (f := general (Option J → M k)).1 ?_
  filter_upwards [(eventually_countable_forall.2 fun m => (fibT m).and (fibre_rk (T m))).slide, height_fibre (twisted t 1) (T (m + 1)),
    at_old (height_fibre t Y), at_old (isFamily Y).goodAt, at_old (fibre_rk Y), eventually_countable_forall.2 (at_back (S.eventually_all.2 poles)),
    at_back (fibre_rk N) m, at_back (fibre_rk (Γ t w Y)) m, at_back (fibre_Γ t Y h.inSystem) m, (isFamily (T (m + 1))).goodAt]
    with p all hT hY g rY poles rN rΓ eΓ gT
  let G (u : M k) := Y.fibre (move t u fun j => p j)
  let w' (i b) (u : M k) := w b (u + (p none + c i))
  have g : GoodAt G 0 := good (by simpa)
  have curve (m) : ∀ᶠ u in general _, (T m).fibre (move (twisted t 1) u p) = spanned G w' (N.fibre <| back · p) m u ∧
      rk (spanned G w' (N.fibre <| back · p) m u) = rk (T m) := by
    filter_upwards [all (φ := fun u => move (twisted t 1) u p) (by fun_prop) 0 (by simp)] with u a
    suffices e : _ from ⟨e, e ▸ (a m).2⟩
    rw [(a m).1, spanned]; congr 2; ext1 i
    rw [slide, show move (twisted t 1) u p none + c i = u + (p none + c i) by simp [move, twisted]; abel,
      show move (t - (1 : ℤ) • t) u (back i p) = back i p by ext; simp [move]]
    rfl
  have key := defect_spanned g.isFamily.tame (hY.trans_ne y) (w := w') (N := (N.fibre <| back · p))
    (fun i => polar (p none + c i) fun u o => (line i u p ▸ poles i u o).imp_left good)
    (fun i j z => (Infinite.natEmbedding (M k)).injective (by simpa [← hc] using z))
    ((curve m).mono fun _ => And.right) ((curve (m + 1)).mono fun _ => And.right)
  have sec : sections (w' m) G ≤ (Γ t w Y).fibre (back m p) := eΓ ▸ le_sections.2 (by
    filter_upwards [(Morphism.general (φ := (· - (p none + c m))) (by fun_prop) (Equiv.subRight _).surjective).eventually
      (eventually_sections_le (w' m) G)] with u l
    rwa [line, ← evalAt_sub (w := w) (p none + c m) u])
  have rk₁ := rk_le_rk_add_excess (N.fibre (back m p)) (sections (w' m) G)
  have rk₂ := rk_mono sec
  rw [show generalFibreRank G = rk Y by rw [← g.rk_eq]; simpa [G], show Curve.height G = _ from hY] at key
  have gT := GoodAt.comp (F := (T (m + 1)).fibre) (φ := fun u => move (twisted t 1) u p) (z := 0) (by simpa) (by fun_prop)
  replace key (D) := le_of_eq_of_le (a := defect (fun u => (T (m + 1)).fibre (move (twisted t 1) u p)) D) (by
    rw [defect, defect, sections_congr ((curve _).mono fun _ => And.left), genericRank_eq_of_eventually ((curve _).mono fun _ => And.right),
      genericRank_eq_of_eventually ((curve _).mono fun _ a => (congrArg rk a.1).trans a.2)]) (key D)
  have := ENNReal.toReal_le_of_le_ofReal ((gT.isFamily.tame.defect_nonneg (D := .single 0 1) (by simp)).trans (key _))
    (hT.ge.trans (iSup_le fun D => ENNReal.ofReal_le_ofReal (key D)))
  simp only [Fam.deg]; linarith

end Fam
end GaussianFoundations.Points.Construction
