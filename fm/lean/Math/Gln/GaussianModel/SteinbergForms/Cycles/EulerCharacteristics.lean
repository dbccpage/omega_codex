import Gln.GaussianModel.SteinbergForms.Cycles.GraphIntegrals
import Gln.GaussianModel.SteinbergForms.Cycles.TermBundle
import Gln.GaussianModel.SteinbergForms.Cycles.HilbertPolynomials
import Gln.GaussianModel.SteinbergForms.Cycles.BundleProduct

noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory SteinbergForms.Cycle
variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [Tensor Ω'] [Complete Ω'] [IsRich Ω'] {G : DimGroup} {P P' ι ι' κ κ' : Type} [MulAction G P]
  [MulAction G P'] [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] {S : Variety Ω G P} {S' : Variety Ω' G P'} {F : S.Ground} {F' : S'.Ground}
  {τ : Scaling G} {Y : Sheaf Ω G P ι} {Y' : Sheaf Ω G P ι'} {v v' : ℝ} {e : G → ℝ} {c : (κ ⊕ κ ≃ ι) → ℝ}
set_option linter.unusedSectionVars false

theorem Variety.Ground.obeys_iff : F.Obeys e c ↔ ∀ (Y : Sheaf Ω G P ι) v, Y.IsBundle F v → matched e c (Y.euler S) = 0 := by
  classical
  simp only [Obeys, finsum_eq_sum_of_fintype]; rfl

namespace Sheaf.IsBundle
variable (b : Y.IsBundle F v)
include b

theorem fits_of {T} (m : T ∈ F.frames) (w : ∀ a, v ≤ T.width a) (i) : S.Fits T (Y.cell i) :=
  (b.fits i).of_width_le (F.subset m) fun a => (b.within.width i a).2.trans (w a)

theorem joins {M : Tuple Ω G P κ} (m : ∀ k, M.frame k ∈ F.frames) (w : ∀ k a, v ≤ (M.frame k).width a) (o : Y.LiesOn M.sitesᶜ) (π) : Y.term.Joins S M π :=
  ⟨disjoint_compl_left.mono_left o.sites, b.fits, fun i => b.fits_of (m _) (w _) i⟩

variable [S.Smooth]

theorem exists_hasPoly (κ : Type) [Fintype κ] : ∃ w ≥ v, 0 < w ∧ ∀ (π : ι → κ) g, Y.HasPoly S π g w (Y.poly S π g) :=
  have ⟨w, h⟩ := exists_reach G ι κ v; ⟨max v (max 1 w), by simp, by positivity, fun π g => (h b π g).1.mono (by simp)⟩

theorem degreeOf_le (π : ι → κ) (g k) : (Y.poly S π g).degreeOf k ≤ G.m := ((exists_reach G ι κ v).choose_spec b π g).2 k

theorem isNice (x : κ × Fin 2 → ℝ) : ∃ C, IsNice (fun (π : ι → κ) g => (Y.poly S π g).eval x) C := by
  obtain ⟨w, l, p, h⟩ := b.exists_hasPoly κ; obtain ⟨U, u, o⟩ := Y.exists_liesOn
  obtain ⟨N, a, k⟩ := exists_weights (κ × Fin 2) G.m (w + ‖x‖)
  have z (s) (j : Fin N) : w ≤ x s + (w + ‖x‖ + j.1) := by linarith [neg_le_of_abs_le (norm_le_pi_norm x s), j.1.cast_nonneg (α := ℝ)]
  choose M m e d using fun j : Fin N => F.exists_tuple u (w := fun k a => x (k, a) + (w + ‖x‖ + j.1)) fun _ _ => p.trans_le (z ..)
  have o (j) := o.mono (d j).subset_compl_right
  have (π : ι → κ) (g) : (Y.poly S π g).eval x = ∑ j, a j / Y.unit * Y.term.number (M j) π g := by
    rw [← k _ (b.degreeOf_le π g)]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [term_number, h π g _ (fun _ => F.subset (m ..)) (by simp only [e, z, implies_true]) (o j), ← mul_assoc, div_mul_cancel₀ _ Y.unit_pos.ne']; simp only [e]
  simp only [this]
  exact ⟨∑ j, |a j / Y.unit| * (Nat.card Unit / (M j).unit), fun π => continuous_finsetSum _ fun j _ =>
    (Term.continuous_number (b.joins (m j) (fun _ _ => by rw [e]; exact l.trans (z ..)) (o j) π)).const_mul _,
    fun π g => (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => by rw [abs_mul]; gcongr; apply Term.abs_number_le)⟩

theorem continuous_euler (π : ι → κ) : Continuous (Y.euler S π) := (b.isNice 0).choose_spec.continuous π

theorem euler_mul (b' : Y'.IsBundle F v') {U} (h : Y.LiesOn U) (h' : Y'.LiesOn Uᶜ) (π : ι → κ) (π' : ι' → κ') (g g') :
    (Y.mul Y' h h').euler S (Sum.map π π') (Sum.elim g g') = Y.euler S π g * Y'.euler S π' g' := by
  obtain ⟨w, -, -, p⟩ := b.exists_hasPoly κ; obtain ⟨w', -, -, p'⟩ := b'.exists_hasPoly κ'
  obtain ⟨t, -, -, q⟩ := ((b.mono (.refl F) (le_max_left v 1)).mul (b'.mono (.refl F) (le_max_left v' 1)) (by simp) (by simp) h h').exists_hasPoly (κ ⊕ κ')
  suffices (Y.mul Y' h h').poly S (Sum.map π π') (Sum.elim g g') = (Y.poly S π g).rename (Prod.map .inl id) * (Y'.poly S π' g').rename (Prod.map .inr id) by
    simp [euler, this]
  refine poly_ext (max t (max w w')) fun x l => ?_
  simp only [max_le_iff] at l
  obtain ⟨A, a, o⟩ := Y.exists_liesOn; obtain ⟨A', a', o'⟩ := Y'.exists_liesOn
  obtain ⟨M, m, e, d⟩ := S.exists_tuple (a.union a') (w := fun k a => x (.inl k, a)) fun _ _ => (l _).1
  obtain ⟨M', m', e', d'⟩ := S.exists_tuple ((a.union a').union M.countable) (w := fun k a => x (.inr k, a)) fun _ _ => (l _).1
  have k : Y'.LiesOn (A ∩ U ∪ M.sites)ᶜ := (o'.inter h').mono fun _ m k => k.elim (m.2 ·.2) (Set.disjoint_left.1 d (.inr m.1))
  have n := number_mul ((o.inter h).mono Set.subset_union_left) k (M' := M') Set.subset_union_right
    (d'.mono_left (Set.union_subset_union_left _ fun _ m => .inl m.1)).subset_compl_left (o.mono (by sites)) (o'.mono (by sites)) π π' g g'
  change (Y.mul Y' h h').number _ _ _ = _ at n
  rw [q _ _ _ (by simpa using ⟨m, m'⟩) (by simp [e, e', l]) (.mul h h' (o.mono (by rw [Tuple.sum_sites]; sites)) (o'.mono (by rw [Tuple.sum_sites]; sites))),
    p π g M m (by simp [e, l]) (o.mono (by sites)), p' π' g' M' m' (by simp [e', l]) (o'.mono (by sites))] at n
  rw [map_mul, MvPolynomial.eval_rename, MvPolynomial.eval_rename]
  convert n using 4 with ⟨k | k, a⟩ <;> simp [e, e', Function.comp_def, Prod.map]

theorem euler_box (b' : Y'.IsBundle F v') (π : ι → κ) (π' : ι' → κ') (g g') :
    (Y.box Y').euler S (Sum.map π π') (Sum.elim g g') = Y.euler S π g * Y'.euler S π' g' := by rw [Sheaf.box, b.euler_mul (b'.move _), euler_move]

theorem euler_map [S'.Smooth] (f : F.Hom F' τ) (e : S'.bound = S.bound) (s : ∀ i, (τ.app (Y.cell i)).supp ⊆ S'.nhd) (π : ι → κ) (g) :
    (Y.map f b.within.mem).euler S' π (τ.aut ∘ g) = G.vol τ.scale ^ (Fintype.card ι + Fintype.card κ) * Y.euler S π g := by
  obtain ⟨w, k, -, p⟩ := b.exists_hasPoly κ; obtain ⟨t, -, z, q⟩ := (b.map f e s).exists_hasPoly κ
  have ev (p : MvPolynomial (κ × Fin 2) ℝ) (x) :
      (MvPolynomial.bind₁ (fun k => .C (τ.scale k.2) * .X k) p).eval x = p.eval fun k => τ.scale k.2 * x k := by
    induction p using MvPolynomial.induction_on <;> simp [*]
  suffices MvPolynomial.bind₁ (fun k => .C (τ.scale k.2) * .X k) ((Y.map f b.within.mem).poly S' π (τ.aut ∘ g)) =
      .C (G.vol τ.scale ^ (Fintype.card ι + Fintype.card κ)) * Y.poly S π g by
    simpa only [ev, map_mul, MvPolynomial.eval_C, Pi.zero_apply, mul_zero, euler, Pi.zero_def] using congr(MvPolynomial.eval 0 $this)
  refine poly_ext (max w (t / τ.scale.least)) fun x l => ?_
  simp only [max_le_iff, div_le_iff₀' τ.scale_pos.least] at l
  obtain ⟨A, a, o⟩ := Y.exists_liesOn
  obtain ⟨M, m, e, d⟩ := F.exists_tuple a (w := fun k a => x (k, a)) fun _ _ => (l _).1
  have o := o.mono d.subset_compl_right
  have n := b.isOver.number_map f m o (π := π) (fun i => (b.fits_of (m _) (fun a => by rw [e]; exact k.trans (l _).2.1) i).wide) g
  rw [p π g M (fun _ => F.subset (m _)) (by simp [e, l]) o, q _ _ _ (fun _ => F'.subset (f.mem (m _)))] at n
  · simpa [ev, f.width_eq (m _), e] using n
  · intro k a; rw [Tuple.map_frame, f.width_eq (m _), e]; exact (l (k, a)).2.2.trans (mul_le_mul_of_nonneg_right (Width.least_le _ a) (l _).1.le)
  · rw [Tuple.map_sites]; exact ⟨fun i => (f.sites_eq (b.within.mem i)).trans_subset (o.frame i), Cycle.on_emb _ b.const o.rel⟩

end Sheaf.IsBundle

theorem Variety.Ground.Hom.obeys [S.Smooth] [S'.Smooth] (f : F.Hom F' τ) (a : τ.aut = .refl _) (b : S'.bound = S.bound) (n : S'.nhd = S.nhd)
    (h : F'.Obeys e c) : F.Obeys e c := obeys_iff.2 fun Y v y => by
  have s (i) : (τ.app (Y.cell i)).supp ⊆ S'.nhd := by simpa [τ.supp_app, a, n] using (y.fits i).small
  have k : (Y.map f y.within.mem).euler S' = fun (π : ι → κ) g => G.vol τ.scale ^ (Fintype.card ι + Fintype.card κ) * Y.euler S π g :=
    funext₂ fun π g => by simpa [a] using y.euler_map f b s π g
  simpa [k, matched_mul, (G.vol_pos τ.scale_pos).ne'] using obeys_iff.1 h _ _ (y.map f b s)

end SteinbergForms
