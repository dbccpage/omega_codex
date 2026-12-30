import Gln.GaussianModel.SteinbergForms.Canonical.Purity.FlatLines.LongProduct
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Generation.Lines

namespace SteinbergForms.Canonical.Folding
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology PairedFactors Generate Finset
open SteinbergRankThree (Bop)
open Filling.Divisor (std deg)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {X : Target Y} {s : Scales} {α : Type} {S U V : Set Site}
  {A B : Y.Pt → K.Sub Unit} {O : Set X.G} {v w : Width} {b c τ σ η ε θ : ℝ}
set_option linter.unusedSectionVars false

namespace Flats

set_option maxHeartbeats 400000 in
theorem exists_mul (ℓ : Line X U A w b τ) (k : Line X V B v c σ) (d : Disjoint U V) : ∃ l : Line X (U ∪ V) (fun y => A y ⊔ B y) (w + v) (b * c) (τ + σ),
    (ℓ.E = ⊤ → k.E = ⊤ → l.E = ⊤) ∧ ∀ O, (∀ j, (ℓ.χ j).supp ⊆ O) → (∀ j, (k.χ j).supp ⊆ O) → ∀ j, (l.χ j).supp ⊆ O := by
  have far (i j) := d.mono ((ℓ.on i).trans ℓ.subset) ((k.on j).trans k.subset)
  have pos {U B w b τ} (ℓ : Line X U (B : Y.Pt → K.Sub Unit) w b τ) : 0 ≤ rk ℓ.E * ∏ j, ((ℓ.L j).unit * (ℓ.χ j).area) :=
    mul_nonneg (rk_nonneg _) (prod_nonneg fun j _ => mul_nonneg (ℓ.L j).unit_pos.le (by simp))
  refine ⟨{
    L := Fin.append ℓ.L k.L, χ := Fin.append ℓ.χ k.χ, d := min ℓ.d k.d, sites := ℓ.sites ∪ k.sites, E := ℓ.E.tens k.E, f := (wide _ k.f).comp ℓ.f, pos := lt_min ℓ.pos k.pos
    countable := ℓ.countable.union k.countable, fam := ℓ.fam.inl.sup k.fam.inr, fits := Fin.addCases (by simpa using ℓ.fits) (by simpa using k.fits)
    on := Fin.addCases (fun j => le_sup_of_le_left (by simpa using ℓ.on j)) fun j => le_sup_of_le_right (by simpa using k.on j)
    subset := Set.union_subset_union ℓ.subset k.subset, on_f := Class.HasMap.comp (on_wide (On.inr k.on_f)) (On.inl ℓ.on_f)
    on_E := by have := ℓ.on_E; have := k.on_E; have := ℓ.subset; have := k.subset; clear far pos; sites
    width_le := by simpa only [Fin.sum_univ_add, Fin.append_left, Fin.append_right] using add_le_add ℓ.width_le k.width_le
    peak_le i := by simpa only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, mul_add] using add_le_add (ℓ.peak_le i) (k.peak_le i)
    apart i j := ?_, rk_le := ?_, range_le := ?_, le y x m := ?_ }, fun a b => by simp [a, b], fun _ a b => Fin.addCases (by simpa) (by simpa)⟩
  · cases i using Fin.addCases <;> cases j using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
    exacts [fun h => ℓ.apart (by simpa using h), fun _ => far _ _, fun _ => (far _ _).symm, fun h => k.apart (by simpa using h)]
  · refine le_of_eq_of_le ?_ (mul_le_mul ℓ.rk_le k.rk_le (pos k) ((pos ℓ).trans ℓ.rk_le))
    rw [rk_tens (On.indep ℓ.on_E k.on_E (d.mono sdiff_le sdiff_le))]
    simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right]; ring
  · have e := congr(span $(act_wide (M := sub ℓ.f.range) k.on_f (lies_sub.2 (On.compl (Class.HasMap.image ℓ.on_f (Class.top _)) d.symm))))
    simp only [span_act, span_product, span_sub, span_ball] at e
    rw [Lin.Map.range, Lin.Map.image_comp, e]
    intro x m
    have a (j) := ℓ.range_le ((mem_tens.1 m).1 j); have b (i) := k.range_le ((mem_tens.1 m).2 i)
    simp only [Lin.Sub.mem_inf, mem_tens, Lin.Sub.mem_pow, Lin.Sub.mem_finsetInf, Fin.forall_fin_add, Fin.append_left, Fin.append_right, mem_univ, true_imp_iff] at a b ⊢
    exact ⟨⟨(a · |>.1), (b · |>.1)⟩, fun p => ⟨(a p.2).2 p.1, (b p.1).2 p.2⟩⟩
  have l := k.Γ_le (y := y) (Δ := univ.sup fun j => (Fin.append ℓ.L k.L j).K (X.pt y) ((Fin.append ℓ.χ k.χ j).lower (min ℓ.d k.d))) (Z := ℓ.ker y) (by
    simp only [Finset.sup_le_iff, Fin.forall_fin_add, Fin.append_left, Fin.append_right]
    exact ⟨fun j _ => le_sup_of_le_right (((ℓ.L j).K_anti _ (Cell.lower_le_lower le_rfl inf_le_left)).trans (ℓ.le_ker j y)),
      fun j _ => le_sup_of_le_left (((k.L j).K_anti _ (Cell.lower_le_lower le_rfl inf_le_right)).trans (k.le_ker j y))⟩) (On.compl (ℓ.on_ker y) (d.symm.mono_right ℓ.subset))
  rw [pow_unit, sup_comm] at l
  simpa using ℓ.Γ_le l (On.compl (k.fam.on y) d) (show x ∈ _ by simpa [Line.Γ, Lin.Sub.mem_pow, wide_apply] using m)

variable (X O) in
def Lined (U : Set Site) (B : Y.Pt → K.Sub Unit) (w : Width) (b τ η : ℝ) : Prop := ∃ (A : _) (ℓ : Line X U A w b τ),
  ℓ.E = ⊤ ∧ (∀ j, (ℓ.χ j).supp ⊆ O) ∧ IsExpr X A ∧ B ≤ A ∧ (Y.gauss.mean fun y => exc (A y) (B y)) ≤ η

namespace Lined

theorem mono (h : Lined X O U B w b τ η) (cV : V.Countable) (s : U ⊆ V) (l : w ≤ v) (k : b ≤ c) (t : τ ≤ σ) (e : η ≤ ε) : Lined X O V B v c σ ε :=
  let ⟨A, ℓ, top, o, x, le, near⟩ := h
  ⟨A, { ℓ with
    countable := cV, fam := ℓ.fam.mono s, subset := ℓ.subset.trans s, on_f := On.mono ℓ.on_f s, on_E := On.mono ℓ.on_E (by gcongr)
    width_le := ℓ.width_le.trans l, peak_le i := (ℓ.peak_le i).trans t, rk_le := ℓ.rk_le.trans k }, top, o, x, le, near.trans e⟩

theorem mul (h : Lined X O U A w b τ η) (k : Lined X O V B v c σ ε) (d : Disjoint U V) : Lined X O (U ∪ V) (fun y => A y ⊔ B y) (w + v) (b * c) (τ + σ) (η + ε) := by
  obtain ⟨_, ℓ, top, o, x, le, near⟩ := h
  obtain ⟨_, ℓ', top', o', x', le', near'⟩ := k
  obtain ⟨l, e, s⟩ := exists_mul ℓ ℓ' d
  refine ⟨_, l, e top top', s O o o', x.sup x', sup_le_sup le le', le_trans ?_ (add_le_add near near')⟩
  rw [← Weight.map_add]; exact Weight.mono _ fun _ => excess_sup_sup ..

theorem prod {U : α → _} {B : α → _} (h : ∀ j, Lined X O (U j) (B j) w b τ η) (apart : Pairwise fun i j => Disjoint (U i) (U j)) {F : Finset α} (ne : F.Nonempty) :
    Lined X O (⋃ j ∈ F, U j) (fun y => F.sup (B · y)) (#F • w) (b ^ #F) (#F • τ) (#F • η) := by
  induction ne using Nonempty.cons_induction with
  | singleton j => simpa using h j
  | cons j F m _ ih => simpa only [card_cons, sup_cons, succ_nsmul', _root_.pow_succ', mem_cons, Set.iUnion_iUnion_eq_or_left] using (h j).mul ih (disjoint_rest apart m)

theorem isLine (h : Lined X O U B (w + fun _ => ε) b ε η) {N : ℕ} (l : N * b ≤ 1 + ε) (k : N * η ≤ ε) : X.IsLine w ε fun y => (B y).pow (Fin N) := by
  obtain ⟨A, ℓ, top, -, -, -, near⟩ := h
  have := Fintype.ofFinite ℓ.κ
  refine ⟨_, ℓ.L, ℓ.χ, _, inferInstance, wide _ ℓ.f, ℓ.fits, ℓ.apart, fun i => ⟨le_trans ?_ (ℓ.width_le i), ℓ.peak_le i⟩, ?_, ?_, ?_⟩
  · rw [Finset.sum_apply]; exact sum_le_sum fun j _ => le_add_of_nonneg_right (mul_nonneg X.bound_pos.le (by simp))
  · grw [← l, ← ℓ.rk_le]; simp [top, mul_assoc]
  · exact Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 <| Lin.Sub.mem_pow.2 fun p => by
      simpa only [wide_apply] using Lin.Sub.mem_pow.1 ((ℓ.range_le.trans inf_le_right) (Lin.Map.mem_image.2 ⟨fun _ => x p.1, trivial, rfl⟩)) p.2
  grw [← k, ← near, ← Weight.const_mul]
  refine Weight.mono _ fun y => le_trans (excess_mono₃ (fun x m => ?_) le_rfl) ((excess_pow (A y) (B y)).trans_le (by simp))
  refine Lin.Sub.mem_pow.2 fun i => ℓ.le y (Lin.Map.mem_preimage.2 (Lin.Sub.mem_pow.2 fun j => ?_))
  refine (Finset.sup_mono_fun fun j _ => (ℓ.L j).K_anti _ ((ℓ.χ j).lower_le_self _)) ?_
  simpa only [wide_apply] using Lin.Sub.mem_pow.1 (Lin.Map.mem_preimage.1 m) (i, j)

end Lined

theorem loss_mul {f g : Bop K} {A B} (p : 0 ≤ θ) (d : Disjoint U V) (o : f.On U) (o' : g.On V) (a : On U A) (b : On V B) (i : f.lattice ≤ ball 0) :
    loss θ (f * g).lattice (A ⊔ B) ≤ exc ⊤ B * loss θ f.lattice A + exc ⊤ A * loss θ g.lattice B := by
  have := o.lattice; have := o'.lattice
  have x := dep_sup_pow (M := ball 0) (N := f.lattice ⊔ sub A) p b
  have y := dep_sup_pow (M := ball 0) (N := g.lattice ⊔ sub B) p (Class.HasMap.preimage o a)
  rw [pow_unit] at x y
  refine (dep_triangle p _ (f.lattice ⊔ sub (A ⊔ B)) _).trans (add_le_add (by rw [loss, ← x]; simp [sup_assoc]) ?_)
  refine (dep_le_of_le (sup_le_sup_left (le_sup_of_le_right le_sup_right) _) i).trans (((dep_image i le_rfl ?_).trans_eq y).trans
    (mul_le_mul_of_nonneg_right (by simpa using (Bop.val f).excess_preimage_le₄ ⊤ A) (dep_nonneg ..)))
  rw [act_sup, act_sup, act_sub, act_sub, ← lattice_mul, sup_assoc, ← Hom.map_sup, sup_comm A]
  exact sup_le_sup_left (sub.mono (sup_le_sup (Atom.image_le_self (o.mono d.subset_compl_right) b) (Lin.Map.image_le_iff.2 le_rfl))) _

end Flats
open Flats

theorem Based.mul {v w z : ℝ} (h : Based X s w v θ η) (k : Based X s z v θ ε) (pw : 0 ≤ w) (pz : 0 ≤ z) (p : 0 ≤ θ) (pη : 0 ≤ η) (pε : 0 ≤ ε) :
    Based X s (w + z) v θ (η + ε) := fun S cS => by
  obtain ⟨U, A, b, f, dU, ⟨pb, ⟨ℓ⟩, of, x⟩, long⟩ := h _ (Y.countable.union cS)
  obtain ⟨V, B, c, g, dV, ⟨pc, ⟨l⟩, og, y⟩, long'⟩ := k _ ((Y.countable.union cS).union ℓ.countable)
  simp only [Set.disjoint_union_left] at dU dV
  replace x := Sect.mk dU.1 ℓ.fam of x; replace y := Sect.mk dV.1.1 l.fam og y
  have m := x.mul y dV.2 fun i => by simpa [Scales.div] using mul_nonneg (s.pos i).le pw
  obtain ⟨L, -⟩ := exists_mul ℓ l dV.2
  refine ⟨_, _, b * c, _, dU.2.union_right dV.1.2, ⟨by positivity, ⟨{ L with
    width_le := L.width_le.trans fun _ => by dsimp; nlinarith
    peak_le i := (L.peak_le i).trans (by nlinarith) }⟩, m.on, (m.weaken le_rfl fun _ => by simp [Scales.div, mul_add]).base⟩, ?_⟩
  refine le_trans ?_ (Y.gauss.mean.mono_ae (f := fun y => c * dep θ (f y).lattice (sub (A y)) + b * dep θ (g y).lattice (sub (B y)) - θ * b * c) ?_)
  · rw [Weight.map_sub, Weight.map_add, Weight.const_mul, Weight.const_mul, mean_const]; linear_combination c * long + b * long'
  filter_upwards [x.ae, y.ae, m.ae] with y i j k
  have e := loss_mul p dV.2 (of y) (og y) (ℓ.fam.on y) (l.fam.on y) i
  have r := excess_pad (On.indep (ℓ.fam.on y) (l.fam.on y) dV.2)
  rw [pow_unit] at r
  rw [loss_eq p i, loss_eq p j, loss_eq (I := (f y * g y).lattice) p k, r] at e
  have s := sub_nonneg.2 (ℓ.corank y); have t := sub_nonneg.2 (l.corank y)
  rw [Pi.mul_apply]
  linarith [mul_le_mul_of_nonneg_left (PairedFactors.dep_le p (f y).lattice (A y)) t, mul_le_mul_of_nonneg_left (PairedFactors.dep_le p (g y).lattice (B y)) s, mul_nonneg p (mul_nonneg s t)]

variable (X s) in
theorem powers : Powers X s := fun w pw v _ θ p η pη h m pm => by
  induction m, pm using Nat.le_induction with
  | base => simpa
  | succ m _ ih => simpa [add_mul] using ih.mul h (by positivity) pw.le p.le (by positivity) pη.le

end SteinbergForms.Canonical.Folding
