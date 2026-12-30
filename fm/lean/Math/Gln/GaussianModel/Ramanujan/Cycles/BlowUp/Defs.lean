import Gln.GaussianModel.Ramanujan.Variety.Dimension.FlatMaps
import Gln.GaussianModel.Ramanujan.Variety.Smooth.Charts.JacobianCriterion

noncomputable section
namespace RamanujanBound.Variety
open Function Filter
variable {k : Type} [Field k] {X Y W : Variety k} {ι : Type}

structure Map.Exceptional (π : Map W X) (z : X.Point) (f : W.Form) : Prop where
  regular : IsRegular f.val
  dvd : ∀ a ∈ z.ideal, f.val ∣ π.ring a
  free (w : W.Point) : ∃ a ∈ z.ideal, ∃ b ∉ w.ideal, π.ring a = f.val * b

namespace Map.Exceptional
variable {π : Map W X} {z : X.Point} {f : W.Form}

theorem one (h : ∀ w, ¬ z ≤ π.pt w) : π.Exceptional z 1 := by
  refine ⟨isRegular_one, fun _ _ => one_dvd _, fun w => ?_⟩
  obtain ⟨s, m, n⟩ := exists_form (h w)
  exact ⟨_, m, _, (π.mem_pt s.mem).not.1 n, (one_mul _).symm⟩

theorem le_pt (h : π.Exceptional z f) {w : W.Point} : z ≤ π.pt w ↔ f.val ∈ w.ideal := by
  rw [Point.le_def, π.le_pt, Ideal.map_le_iff_le_comap]
  refine ⟨fun l => ?_, fun m a ha => Ideal.mem_of_dvd w.ideal (h.dvd a ha) m⟩
  obtain ⟨a, ha, b, hb, e⟩ := h.free w
  exact (w.isPrime.mem_or_mem (e ▸ Ideal.mem_comap.1 (l ha))).resolve_right hb

def toCentre (h : π.Exceptional z f) : Map (W.cut (.span {f.val})) (X.cut z.ideal) where
  ring := Ideal.quotientMap _ π.ring fun a ha => Ideal.mem_span_singleton.2 (h.dvd a ha)
  deg := π.deg
  map_mem := by
    rintro g _ ⟨a, m, rfl⟩
    exact ⟨_, π.map_mem m, rfl⟩
  irr_le := (π.comp (W.cutMap _)).irr_le.trans <| Ideal.radical_mono <| Ideal.map_le_iff_le_comap.2 fun _ m =>
    Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem (Ideal.Quotient.mk z.ideal) m)

theorem comp_toCentre (h : π.Exceptional z f) : (X.cutMap z.ideal).comp h.toCentre = π.comp (W.cutMap _) := rfl

instance (h : π.Exceptional z f) [l : π.Linear] : h.toCentre.Linear := ⟨fun c => congrArg (Ideal.Quotient.mk _) (l.commutes c)⟩

end Map.Exceptional

def Crossing (z : ι → X.Point) : Prop := ∀ y : X.Point, IsMax y → ∃ (σ : Type) (_ : Fintype σ) (b : σ → ι) (s : σ → X.A),
  Smoothness.Independent k y.ideal s ∧ (∀ j, z (b j) ≤ y ∧ s j ∈ (z (b j)).ideal) ∧
    ∀ i, z i ≤ y → ∀ a ∈ (z i).ideal, ∃ t ∉ y.ideal, t * a ∈ Ideal.span (s '' (b ⁻¹' {i}))

def Map.Conical (q : Map Y X) : Prop := ∀ x : X.Point, ∃ (o : Ideal (Y.cut (x.ideal.map q.ring)).A) (_ : o.IsPrime),
  IsRegularLocalRing (Localization.AtPrime o) ∧ ∀ y, q.pt ((Y.cutMap _).pt y) = x → y.ideal ≤ o

structure BlowUp [Fintype ι] (z : ι → X.Point) where
  W : Variety k
  [projective : W.Projective]
  [isDomain : IsDomain W.A]
  map : Map W X
  [linear : map.Linear]
  form : ι → W.Form
  exceptional (i) : map.Exceptional (z i) (form i)
  injective : Injective map.ring
  surjective : Surjective map.pt
  dim : W.dim = X.dim
  degrees (g : W.G) : ∃ (a : X.G) (n : ι → ℤ), map.deg a + ∑ i, n i • (form i).deg = g
  ample {h : X.G} : X.Ample h → ∀ᶠ n : ℕ in atTop, W.Ample (map.deg (n • h) - ∑ i, (form i).deg)
  smooth {w : W.Point} : Algebra.IsSmoothAt k (map.pt w).ideal → Algebra.IsSmoothAt k w.ideal
  smooth_cut (i) : (W.cut (.span {(form i).val})).SmoothAlong ⊥
  [integral : ∀ i, (W.cut (.span {(form i).val})).Integral]
  lift {Y : Variety k} (g : Map Y X) [g.Linear] (s : ι → Y.Form) : (∀ i, g.Exceptional (z i) (s i)) →
    ∃ g' : Map Y W, g'.Linear ∧ map.comp g' = g ∧ ∀ i, g'.form (form i) = s i
  flat : map.FlatOn {w | ∀ i, (form i).val ∉ w.ideal}
  flat_centre [Subsingleton ι] (i) : (exceptional i).toCentre.FlatOn .univ
  conical [Subsingleton ι] (i) : (exceptional i).toCentre.Conical

attribute [instance] BlowUp.projective BlowUp.isDomain BlowUp.linear BlowUp.integral

theorem BlowUp.smoothAlong [Fintype ι] {z : ι → X.Point} (B : BlowUp z) {I : Ideal X.A} [X.Homog I] (h : X.SmoothAlong I) :
    B.W.SmoothAlong (I.map B.map.ring) := fun _ m => B.smooth (h _ (B.map.le_pt.2 m))

end RamanujanBound.Variety
