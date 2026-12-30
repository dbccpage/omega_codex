import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.RowsFromHeart
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.GeneratingScalars
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.TameFormulas
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Flat.NoCommonZero

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Products.Spans
open CategoryTheory GaussianFoundations.Laurent Grand Grand.Variety Grand.Limit RamanujanBound Finset Tests.Filtration Tests.Sec Products.Lat Filter
open Transport (fixed)
variable {P ι : Type} [Divisors P] {d r n₀ : ℕ} {X : Summit.Model P d} (Y : X.Over) {H : (convex P).Convex} {v : P → ℝ} {h : Deg H} {θ : ℚ}

def multiples (h : Deg H) : ℚ →+ Deg H := .mk' (fun t => (t : ℝ) • h) (by simp [add_smul])
theorem multiples_convex (c : IsConvex h.1) (t) (p : 0 ≤ t) : IsConvex (multiples h t).1 := (convex P).Convex.smul_mem (Rat.cast_nonneg.2 p) c

theorem divides_of_isChart {z} (h : Y.all.IsChart v z) : Divides Y z v (d • v) := ⟨Model.Over.mem_of_isChart h, fun D k s m =>
  let ⟨b, m, e⟩ := Model.exists_sum_of_koszul (N := fun j => Y.all.sec (D + j • v)) (s := s) (by rwa [succ_nsmul, ← add_assoc]) fun _ => Model.Over.koszul_of_isChart h k
  ⟨b, m, e ▸ sum_congr rfl fun j _ => (Subring.mem_center_iff.1 (z j).2 _).symm⟩⟩

theorem exists_line (c : IsConvex h.1) : ∃ L : Line (Y.all.deg H) d, L.deg = multiples h ∧ (∀ t > 0, ∀ i, (L.x t i).1 ∈ (Subring.center _).comap Y.all.value) ∧
    (Y.all.axes H).NoZero (.range fun i => (L.x 1 i).1) := by
  have : Nonempty (Fin (d + 1) → Subring.center (Y.all.Alg H)) := ⟨(Y.all.axes H).cen⟩
  choose! x mem chart exact using fun t (p : 0 < t) => Y.all.exists_params (multiples_convex c t p.le)
  refine ⟨⟨_, x, mem _, fun {t} p n => by simpa only [add_smul, map_add, map_nsmul] using exact t p _ (multiples_convex c (n • t) (by positivity))⟩, rfl, fun t p i => ?_, ?_⟩
  · obtain ⟨y, -, m, e⟩ := chart t p
    rw [Subring.mem_comap, e, value_of (m i)]; exact (y i).2
  obtain ⟨y, k, -, e⟩ := chart 1 one_pos
  simp only [e]; exact Divides.noZero (δ := d • multiples h 1) (divides_of_isChart Y k)

variable {Y} in
theorem spanning_of_divides (c : IsConvex h.1) (p : 0 < θ) {z : Fin (r + 1) → _} {k : ℝ} (div : Divides Y z (multiples h θ) (k • multiples h θ)) :
    Spanning (Y.all.deg H) (multiples h) θ (Y.all.cen (multiples h θ) <| z ·) :=
  ⟨p, fun _ => of_mem .., (tendsto_ratCast_atTop_iff.2 tendsto_id |>.eventually_ge_atTop (k * θ + θ)).mono fun s l y m => by
    obtain ⟨y, m', rfl⟩ := exists_of m
    obtain ⟨b, mem, rfl⟩ := div.out ((convex P).Convex.smul_mem (sub_nonneg.2 l) c) y (Y.sec_le (le_of_eq (by simp [multiples]; module)) m')
    replace mem (j) : b j ∈ Y.all.sec (multiples h (s - θ)) := Y.sec_le (le_of_eq (by simp [multiples]; module)) (mem j)
    have e : multiples h (s - θ) + multiples h θ = multiples h s := by simp
    simp only [← Subring.mem_center_iff.1 (z _).2]
    exact ⟨fun j => Y.all.of _ (b j), fun _ => of_mem .., ((of_sum fun j _ => e ▸ Y.all.mul (mem j) (div.mem j)).trans (sum_congr rfl fun j _ => of_mul (mem j) (div.mem j) e)).symm⟩⟩

open Summit.Model in
theorem exists_isChart {n Q x} (q : IsPolytope Q) (h : IsParams (Y.variety n) Q x) :
    ∃ y, Y.all.IsChart (Q ∘ X.val n) y ∧ ∀ᶠ m in late, ∀ i, (y i).1 m = (x i).1 := by
  have (m : ℕ) : ∃ R y, IsPolytope R ∧ IsParams (Y.variety m) R y ∧ (n ≤ m → R ∘ X.val m = Q ∘ X.val n ∧ y = x) := by
    by_cases l : n ≤ m
    · obtain ⟨f, k, e⟩ := X.mono l
      have k : ((X.chart n).map Y.change).Maps ((X.chart m).map Y.change) id f := Chart.Maps.map (c := .id ..) k Y.change
      exact ⟨_, x, q.comp f, Cover.Model.Inclusion.isParams (X := Y.variety n) (X' := Y.variety m)
        ⟨.id _, f, fun _ => rfl, fun φ => congrArg (UltraPower.diag late) (k.x φ), k.mem⟩ q h fun _ => rfl, fun _ => ⟨funext fun p => congrArg Q (e p), rfl⟩⟩
    · obtain ⟨y, h, -⟩ := exists_params_sup (Y.variety m) .zero .zero
      exact ⟨_, y, .sup .zero .zero, h, fun h => (l h).elim⟩
  choose R y r k e using this
  have l := (eventually_ge_atTop n).filter_mono Nat.hyperfilter_le_atTop
  exact ⟨_, ⟨R, y, .of_eq r (l.mono fun m l => (e m l).1), k, rfl⟩, l.mono fun m l i => congr(($((e m l).2) i).1)⟩

theorem exists_coefs (cv : IsConvex v) {φ : Fin (r + 1) → X.E n₀} (top : ∀ p, IsGreatest (.range fun j => X.val n₀ p (φ j)) (v p)) :
    ∃ T : Fin (d + 1) → _ → Subring.center Y.Ring, (∀ i j, (T i j).1 ∈ Y.all.sec 0) ∧ Divides Y (fun i => ∑ j, Lat.unit Y (φ j) * T i j) v (d • v) := by
  classical
  have q : IsPolytope fun G : Val (X.E n₀) => (univ.image φ).sup' (by simp) G := ⟨_, _, rfl⟩
  obtain ⟨x, params, m⟩ := Model.exists_plain_params (Y.variety n₀) q (fun _ m G => le_sup' G m) fun _ => (le_sup'_iff _).1 le_rfl
  obtain ⟨y, chart, same⟩ := exists_isChart Y q params
  rw [show (fun G : Val (X.E n₀) => (univ.image φ).sup' (by simp) G) ∘ X.val n₀ = v from
    funext fun p => le_antisymm (sup'_le (by simp) _ (forall_mem_image.2 fun j _ => (top p).2 ⟨j, rfl⟩))
    ((top p).1.elim fun j e => e.ge.trans (le_sup' (X.val n₀ p) (mem_image_of_mem φ (mem_univ j))))] at chart
  simp only [coe_image, coe_univ, Set.image_univ, ← Set.range_comp, Submodule.mem_span_range_iff_exists_fun] at m
  choose c eq using m
  let T (i j) : Subring.center Y.Ring := ⟨fun _ => (c i j).1.1, Subring.mem_center_iff.2 fun s => funext fun n => Subring.mem_center_iff.1 (c i j).1.2 (s n)⟩
  have mem (i j) : (T i j).1 ∈ Y.all.sec 0 := let ⟨a, e⟩ := (c i j).2; Set.mem_of_eq_of_mem (funext fun _ => e.symm) (Y.const_mem_sec fun _ => a)
  replace eq (i n) : (∑ j, Lat.unit Y (φ j) * T i j).1 n = x i := by
    simp only [← eq, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, mul_comm (Lat.unit ..)]; rfl
  refine ⟨T, mem, fun i => ?_, fun D k s m => ?_⟩
  · rw [AddSubmonoidClass.coe_finsetSum]; exact sum_mem fun j _ => add_zero v ▸ Y.all.mul (Lat.unit_mem Y fun p => (top p).2 ⟨j, rfl⟩) (mem i j)
  obtain ⟨b, mb, rfl⟩ := (divides_of_isChart Y chart).out k s m
  obtain ⟨o, one⟩ := params.exists_one q
  have null {s : Y.Ring} (z : ∀ᶠ n in late, s n = 0) : s ∈ Y.all.sec (D + d • v) := by
    obtain ⟨Q, near⟩ := X.exists_near (Divisors.add_mem k ((convex P).Convex.nsmul_mem cv d))
    exact (Tests.Tower.mem_sec (T := Y.tower) near).2 fun _ _ h => (Tests.Tower.Maps.of_mem (T := Y.tower) (Q := Q) (s := 0) (fun _ => zero_mem _) h).congr' (z.mono fun n e => by simp only [e]; rfl)
  refine ⟨fun i => b i + (fun _ => o i) * ∑ j, ((y j).1 - fun _ => (x j).1) * b j, fun i => add_mem (mb i) (null ?_), funext fun n => ?_⟩
  · exact same.mono fun n e => by simp [e]
  · simp [-AddSubmonoidClass.coe_finsetSum, eq, mul_add, sum_add_distrib, ← mul_assoc, ← sum_mul, one, sub_mul]

omit Y in
theorem exists_form (Q : Poly ι X H n₀ r) (n : ι) (t : ℚ≥0) {e : ℕ} {f : Pol r} (h : f.IsHomogeneous e) :
    ∃ w ∈ Q.forms (e * t) n, ∀ Y : X.Over, fixed Y w = (MvPolynomial.aeval (fun j => Lat.unit Y ((t : ℚ) • Q.vertex n j)) f).1 := by
  induction h using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => exact ⟨0, zero_mem _, fun _ => by ext; simp [fixed]⟩
  | add _ _ _ _ a b => obtain ⟨⟨a, m, e⟩, b, m', e'⟩ := And.intro a b; exact ⟨_, add_mem m m', fun Y => by rw [map_add, Subring.coe_add, ← e, ← e']; ext; simp [fixed]⟩
  | monomial s c eq =>
    refine ⟨c • Q.monomial n (s · * t), (Q.forms _ n).zsmul_mem (AddSubgroup.subset_closure
      (Set.mem_image_of_mem _ (by simp [← eq, Finsupp.weight_apply, Finsupp.sum_fintype, sum_mul]))) _, fun Y => ?_⟩
    let u : AddChar (X.E n₀) _ := ⟨Lat.unit Y, Lat.unit_zero Y, Lat.unit_add Y⟩
    have : ∏ j, u ((t : ℚ) • Q.vertex n j) ^ s j = u (∑ j, ((s j * t : ℚ≥0) : ℚ) • Q.vertex n j) := by
      simp only [← u.map_nsmul_eq_pow, NNRat.coe_mul, NNRat.coe_natCast, mul_smul, Nat.cast_smul_eq_nsmul]; exact (map_prod u.toMonoidHom ..).symm
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_pow]; erw [this]; ext; simp [u, Lat.unit, Poly.monomial, fixed]

end FormsAsCovers.Summit.Products.Spans
