import Gln.GaussianModel.QuaternionForms.Threefold.OrdinaryLines.Reduction
import Gln.GaussianModel.QuaternionForms.Threefold.OrdinaryLines.Scalars
import Gln.GaussianModel.QuaternionForms.Threefold.OrdinaryLines.Polarisation

noncomputable section
namespace QuaternionForms.Threefold
open Walls Variety Set Function Filter Topology MeasureTheory
open scoped Quaternion
set_option linter.unusedSectionVars false

section
variable {X X' : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] {H : Set (X → ENNReal)} [TopologicalSpace X']
  {H' : Set (X' → ENNReal)} {U : Set X} {φ f g : X → ℝ} {c : Multiset (Form X)}

variable (H c φ f g) in
structure IsSymbol : Prop where
  compact : HasCompactSupport φ
  smooth (x) : SmoothAt H φ x
  forms : ∀ q ∈ c, ∀ x ∈ tsupport φ, q.PosAt H x ∧ q.HessianAt H x
  affine : ∀ x ∈ tsupport φ, AffineAt H f x ∧ AffineAt H g x

theorem IsSymbol.tests_cons_mul (s : IsSymbol H φ f g c) : Tests H φ (.mul f g ::ₘ c) :=
  tests_cons_iff.2 ⟨fun x m => (s.affine x m).imp (·.smoothAt) (·.smoothAt),
    .of_continuous (continuous_iff_continuousAt.2 fun x => (s.smooth x).continuousAt) s.compact, fun q k x m => (s.forms q k x m).1.smoothAt⟩

omit [MeasurableSpace X] [BorelSpace X] [T2Space X] in
theorem IsSymbol.comap (s : IsSymbol H φ f g c) {π : X' → X} (p : Pulls π H' H) (k : IsProperMap π) :
    IsSymbol H' (φ ∘ π) (f ∘ π) (g ∘ π) (c.map (.comap π)) :=
  have l := tsupport_comp_subset_preimage φ p.1
  ⟨(k.isCompact_preimage s.1).of_isClosed_subset (isClosed_tsupport _) l, fun _ => p.smoothAt (s.2 _),
    Multiset.forall_mem_map_iff.2 fun q k _ m => (s.3 q k _ (l m)).imp (·.comap p) (·.comap p), fun _ m => (s.4 _ (l m)).imp p.affineAt p.affineAt⟩

theorem measure_re {L : (X → ℝ) → ℍ} (m : IsMeasureOn L U) (a : ℍ) : IsMeasureOn (fun φ => (a * L φ).re) U :=
  m.clm (LinearMap.toContinuousLinearMap ((⟨⟨fun q => q.re, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : ℍ →ₗ[ℝ] ℝ) ∘ₗ .mulLeft ℝ a))

theorem re_sum {κ : Type*} (s : Finset κ) (f : κ → ℍ) : (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re :=
  map_sum (AddMonoidHom.mk' (fun q : ℍ => q.re) fun _ _ => rfl) ..

variable [Boxed H] [SigmaCompactSpace X] (Y : Cut H U) (t : TestOn φ U) (F : SmoothOn H f (tsupport φ)) (G : SmoothOn H g (tsupport φ))
include t F G

theorem norm_Ω_le (p : 0 ≤ φ) : ‖Y.Ω φ f g‖ ≤ (Y.Ω φ f f).re + (Y.Ω φ g g).re := by
  have n {f} (a : SmoothOn H f (tsupport φ)) : 0 ≤ (Y.Ω φ f f).re := by simpa using Y.nonneg (f := fun _ : Unit => f) 1 t p fun _ => a
  exact le_of_sq_le_sq (by nlinarith [Y.cauchy t p F G, n F, n G]) (add_nonneg (n F) (n G))

theorem of_affine_left {a : ℍ} (k : ∀ ψ h, TestOn ψ (tsupport φ) → (∀ x ∈ tsupport ψ, AffineAt H h x) → (a * Y.Ω ψ h g).re = 0) :
    (a * Y.Ω φ f g).re = 0 := by
  refine Brackets.eq_of_local (measure_re ((Y.measure_Ω f g).mono fun x m => ⟨t.2 m, F x m, G x m⟩) a) .zero (Brackets.testOn_self t.1) fun x m => ?_
  obtain ⟨n, h, Φ, d, b, e⟩ := F x m
  filter_upwards [Brackets.small_chart b e _] with ψ ⟨u, b, e⟩
  rw [(Y.chain ⟨u.1, u.2.trans t.2⟩ (fun i => Brackets.smoothOn (b i)) d e).1 g fun x m => G x (u.2 m), Finset.mul_sum, re_sum]
  exact Finset.sum_eq_zero fun i _ => k _ _ ⟨u.1.mul_continuousOn (Brackets.continuousOn_chart b d i), tsupport_mul_subset_left.trans u.2⟩
    fun x m => b i x (tsupport_mul_subset_left m)

theorem of_affine {a : ℍ} (k : ∀ ψ f g, TestOn ψ (tsupport φ) → (∀ x ∈ tsupport ψ, AffineAt H f x ∧ AffineAt H g x) → (a * Y.Ω ψ f g).re = 0) :
    (a * Y.Ω φ f g).re = 0 := by
  have e {ψ f g} (u : TestOn ψ (tsupport φ)) (F : SmoothOn H f (tsupport ψ)) (G : SmoothOn H g (tsupport ψ)) :
      (a * Y.Ω ψ f g).re = (star a * Y.Ω ψ g f).re := by
    rw [← Y.star_Ω (f := f) (g := g) ⟨u.1, u.2.trans t.2⟩ F G]; simp
  refine of_affine_left Y t F G fun ψ f u b => ?_
  replace G x (m : x ∈ tsupport ψ) := G x (u.2 m)
  refine (e u (Brackets.smoothOn b) G).trans (of_affine_left Y ⟨u.1, u.2.trans t.2⟩ G (Brackets.smoothOn b) fun χ g w c => ?_)
  rw [← e ⟨w.1, w.2.trans u.2⟩ (fun x m => (b x (w.2 m)).smoothAt) (Brackets.smoothOn c)]
  exact k _ _ _ ⟨w.1, w.2.trans u.2⟩ fun x m => ⟨b x (w.2 m), c x m⟩

end

variable {B R ι : Type} [NRing B] [Nontrivial B] [NRing R] [Fintype ι] (Z : Variety B R ι) {y : Pt B} [y.IsAnchored] {a : ℍ} {φ f g : Z.space y → ℝ}

section
variable (z : ∀ (R ι : Type) [NRing R] [Fintype ι] (Z : Variety B R ι) (c φ f g), IsSymbol (Z.coords y) φ f g c → (a * Z.Ω y c φ f g).re = 0)
include z

theorem vanish_potential {K u} {h : Multiset (Z.space y → ℝ)} (k : IsCompact K) (b : IsBump (Z.coords y) φ {x | K ∈ boxes (Z.coords y) x})
    (F : AffineOn (Z.coords y) f K) (G : AffineOn (Z.coords y) g K) (A : ∀ f ∈ h, AffineOn (Z.coords y) f K) (pot : IsBasicPotential u) :
    (a * Z.Ω y (h.map .sq) (φ * fun x => u x.1) f g).re = 0 := by
  refine eq_zero_of_small (C := 6 * ‖a‖ * (Z.inter y φ ((f ::ₘ h).map .sq) + Z.inter y φ ((g ::ₘ h).map .sq))) fun ε pos => ?_
  obtain ⟨_, _, P, π, e, w, base, onto, smooth, near⟩ := exists_near_inter Z y pot pos
  have box := b.tsupport_subset
  have s : IsSymbol (Z.coords y) φ f g (h.map .sq) := ⟨b.isTest.compact, b.smooth, Multiset.forall_mem_map_iff.2 fun f k x m =>
    have : AffineAt _ f x := ⟨K, box m, A f k⟩; ⟨⟨rfl, this.smoothAt⟩, this, this⟩, fun x m => ⟨⟨K, box m, F⟩, K, box m, G⟩⟩
  have cu : Continuous fun x : Z.space y => u x.1 := pot.continuous.comp continuous_subtype_val
  have cw : Continuous w := continuous_iff_continuousAt.2 fun x => (smooth x).continuousAt
  have same := π.Ω_map e onto ⟨b.isTest.mul_continuousOn cu.continuousOn, fun q k x m => s.tests_cons_mul.2 q k x (tsupport_mul_subset_left m)⟩
  rw [show y.rot π.base = .refl by simp [base]] at same
  replace s := s.comap (π.pulls e) (π.isProperMap e onto)
  let L d := (a * P.Ω y ((h.map .sq).map (.comap (π.map e))) (φ ∘ π.map e * d) (f ∘ π.map e) (g ∘ π.map e)).re
  have T {d} (c : Continuous d) := (Brackets.testOn_self s.tests_cons_mul.1).mul (f := d) c.continuousOn
  have add {d d'} (c : Continuous d) (c' : Continuous d') : L (d + d') = L d + L d' := by
    simp only [L, mul_add]; exact Brackets.apply_add (measure_re (P.measure_Ω.mono fun x m q k => s.tests_cons_mul.2 q k x m) a) (T c) (T c')
  have zero : L w = 0 := z _ _ P _ _ _ _ ⟨s.1.mul_right, fun x => (s.2 x).mul (smooth x), fun q k x m => s.3 q k x ((T cw).2 m), fun x m => s.4 x ((T cw).2 m)⟩
  have small {d} (c : Continuous d) (l : ∀ x, d x ∈ Icc 0 |w x - u (π.map e x)|) :
      |L d| ≤ ‖a‖ * (Z.inter y φ ((f ::ₘ h).map .sq) * (3 * ε) + Z.inter y φ ((g ::ₘ h).map .sq) * (3 * ε)) := by
    have S {f} (F : AffineOn (Z.coords y) f K) : SmoothOn (P.coords y) (f ∘ π.map e) (tsupport (φ ∘ π.map e * d)) := fun x m =>
      ((π.pulls e).affineAt ⟨K, box (tsupport_comp_subset_preimage φ (π.continuous_map e) ((T c).2 m)), F⟩).smoothAt
    have E {f} (F : AffineOn (Z.coords y) f K) := near (f ::ₘ h) k (continuous_iff_continuousAt.2 fun x => (b.smooth x).continuousAt)
      (fun x => (b.mem x).1) box (Multiset.forall_mem_cons.2 ⟨F, A⟩) c l
    have n := norm_Ω_le (P.cut (isRegion_posForms (c := (h.map .sq).map (.comap (π.map e)))) fun q k _ m => m q k)
      ⟨(T c).1, fun x m q k => (s.3 q k x ((T c).2 m)).1⟩ (S F) (S G) fun x => mul_nonneg (b.mem _).1 (l x).1
    have t := (T c).tests_of_testOn_tsupport (tests_cons_iff.1 s.tests_cons_mul).2
    erw [cut_Ω, P.re_Ω (Circles.tmul (S F) (S F) t), P.re_Ω (Circles.tmul (S G) (S G) t)] at n
    simp only [Multiset.map_cons] at E ⊢
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (n.trans (add_le_add (E F) (E G))) (norm_nonneg _))
    simpa only [Quaternion.inner_def, star_star, norm_star] using abs_real_inner_le_norm a (star (P.Ω y _ (φ ∘ π.map e * d) (f ∘ π.map e) (g ∘ π.map e)))
  have c₁ : Continuous fun x => max (w x - u (π.map e x)) 0 := (cw.sub (cu.comp (π.continuous_map e))).max continuous_const
  have c₂ : Continuous fun x => max (u (π.map e x) - w x) 0 := ((cu.comp (π.continuous_map e)).sub cw).max continuous_const
  have key := (add (cu.comp (π.continuous_map e)) c₁).symm.trans (.trans (congrArg L (by ext x; simp only [Pi.add_apply, comp_apply]; grind)) (add cw c₂))
  have l₁ := abs_le.1 (small c₁ fun x => ⟨le_max_right .., max_le (le_abs_self _) (abs_nonneg _)⟩)
  have l₂ := abs_le.1 (small c₂ fun x => ⟨le_max_right .., max_le ((le_abs_self _).trans (abs_sub_comm ..).le) (abs_nonneg _)⟩)
  have : L ((fun x => u x.1) ∘ π.map e) = (a * Z.Ω y (h.map .sq) (φ * fun x => u x.1) f g).re := congrArg (fun q : ℍ => (a * q).re) same
  rw [abs_le]; constructor <;> linarith

theorem vanish_affine {c} (t : Tests (Z.coords y) φ c) (A : ∀ x ∈ tsupport φ, AffineAt (Z.coords y) f x ∧ AffineAt (Z.coords y) g x) :
    (a * Z.Ω y c φ f g).re = 0 := by
  obtain ⟨χ, b, one⟩ := exists_bump t.compact fun x m => (isRegion_affineAt.inter isRegion_affineAt) x (A x m)
  have e {φ χ : Z.space y → ℝ} (one : ∀ x ∈ tsupport φ, χ x = 1) : χ * φ = φ := (mul_comm ..).trans ((Elem.mul_eq_mul one).trans (mul_one φ))
  have := (Z.isCurrent_Ω a (f := f) (g := g) (tests_singleton_iff.2 ⟨fun x m => (b.tsupport_subset m).imp AffineAt.smoothAt AffineAt.smoothAt, b.isTest⟩)).ext
    ((Z.isInter y).1.const_mul 0) t fun x m => ?_
  · rwa [e fun x m => Brackets.eq_at (φ := χ) (ψ := 1) (one x m), zero_mul] at this
  obtain ⟨⟨_, m₁, F⟩, _, m₂, G⟩ := A x m
  refine ⟨_, inter_mem (one x m) (inter_mem m₁ m₂), fun K sub k ψ h _ cont _ box A => ?_⟩
  have l : tsupport ψ ⊆ K := fun x m => mem_of_mem_boxes (box x m)
  replace F := F.mono fun x m => (sub m).2.1
  replace G := G.mono fun x m => (sub m).2.2
  rw [e fun x m => (sub (l m)).1, zero_mul]
  obtain ⟨χ, b, one⟩ := exists_bump (k.of_isClosed_subset (isClosed_tsupport _) l) fun x m => isRegion_interior x (box x m)
  have M := measure_re (U := tsupport χ) ((Z.measure_Ω (c := h.map .sq) (f := f) (g := g)).mono fun x m =>
    have s {f} (F : AffineOn (Z.coords y) f K) := AffineAt.smoothAt ⟨K, b.tsupport_subset m, F⟩
    Multiset.forall_mem_cons.2 ⟨⟨s F, s G⟩, Multiset.forall_mem_map_iff.2 fun f k => ⟨s (A f k), s (A f k)⟩⟩) a
  obtain ⟨C, bound⟩ := Brackets.exists_norm M b.isTest.compact
  obtain ⟨Ψ, c, eq⟩ := exists_continuous Z cont b.isTest.compact
  refine eq_zero_of_small (C := C) fun ε pos => ?_
  obtain ⟨u, w, p, q, near⟩ := Pt.exists_sub_near c pos
  have T {d} (c : Continuous d) := (Brackets.testOn_self b.isTest).mul (f := d) c.continuousOn
  have T' {u} (p : IsBasicPotential u) := T (d := fun x => u x.1) (p.continuous.comp continuous_subtype_val)
  have := bound _ ε ((T cont).diff ((T' p).diff (T' q))) fun x => by
    by_cases m : x ∈ tsupport χ
    · simp only [Pi.sub_apply, Pi.mul_apply, ← mul_sub, abs_mul, abs_of_nonneg (b.mem x).1, ← eq x m]
      exact (mul_le_of_le_one_left (abs_nonneg _) (b.mem x).2).trans (near _)
    · simp [image_eq_zero_of_notMem_tsupport m, pos.le]
  rwa [Brackets.apply_sub M (T cont) ((T' p).diff (T' q)), Brackets.apply_sub M (T' p) (T' q), vanish_potential Z z k b F G A p,
    vanish_potential Z z k b F G A q, sub_zero, sub_zero, e fun x m => Brackets.eq_at (φ := χ) (ψ := 1) (one x m)] at this

end

theorem algebra_le [Nonempty ι] (Z : Variety B R ι) {V : Submodule ℝ ℍ} (h : ∀ (R ι : Type) [NRing R] [Fintype ι] (Z : Variety B R ι) (c φ f g),
    (∀ i, IsOrdinary Z i) → c.card + 1 = Fintype.card ι → IsSymbol (Z.coords y) φ f g c → Z.Ω y c φ f g ∈ V) : y.algebra.toSubmodule ≤ V := by
  refine Pt.algebra_le Z fun R ι _ _ Z c φ f g _ t p _ F G => V.orthogonal_orthogonal ▸ fun a o => ?_
  have e (q : ℍ) : inner ℝ a q = (star a * q).re := by simp [Quaternion.inner_def]
  rw [e, ← Z.cut_Ω (isRegion_posForms (c := c)) fun q k _ m => m q k]
  refine of_affine _ ⟨t, fun x m q k => p q k x m⟩ F G fun ψ f g u A => ?_
  erw [cut_Ω]
  refine vanish_affine Z (fun R ι _ _ Z c φ f g s => ?_) ⟨u.1, fun q k x m => (p q k x (u.2 m)).smoothAt⟩ A
  by_cases! n : c.card + 1 ≠ Fintype.card ι
  · simp [Z.Ω_of_card s.tests_cons_mul n]
  obtain ⟨_, _, P, π, ord, p, k, same⟩ := exists_ordinary (y := y) Z .univ
  rw [← e, ← same _ _ _ _ s.tests_cons_mul, real_inner_comm]
  exact o _ (h _ _ P _ _ _ _ (by simpa using ord) (by simpa) (s.comap p k))

end QuaternionForms.Threefold
