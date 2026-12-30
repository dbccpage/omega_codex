import Gln.GaussianModel.Foundations.Integers.CoverAsCurve
import Gln.GaussianModel.Foundations.CurveSquare.Regular

namespace GaussianFoundations.Integers.Twist
open Rules
variable {L L' : Lin} [World L] [HasCopies L] [World L'] {ι : Type} [Finite ι]

theorem ext_smoothing (φ : Ext L L') (k : φ.Keeps) (s : (Neutral : Class L').HasSwaps) (b : ℝ) (A : L.Sub ι) (w : ℝ) :
    φ (smoothing b A w) = smoothing b (φ A) w := by
  have := φ.neBot_copies k s
  obtain ⟨c, d, a, e⟩ := ((φ.eventually_dom (smoothing b (φ A) w)).and ((φ.eventually_dom (φ A)).and (φ.eventually_fix A))).exists
  obtain ⟨y, l⟩ := c.ht_le d (subbundle_smoothing ..)
  have x := subbundle_smoothing b A w
  have down : hp b (φ A) w ≤ -ht (c (smoothing b (φ A) w)) - |b| * exc (c (smoothing b (φ A) w)) (c (φ A)) + w * rk (c (smoothing b (φ A) w)) := by
    rw [c.emb.exc_apply_apply d a, c.emb.rk_eq d, hp_eq]; gcongr
  rw [e] at down
  have up := le_hp (φ.bdl_iff.2 x) b (φ A) w
  have le := le_smoothing (b := b) (A := φ A) (w := w) (φ.bdl_iff.2 x)
  rw [φ.ht_eq x, φ.excess_hom_eq, φ.rk_eq, ← hp_eq] at up le
  exact eq_of_le_of_rk_le (le (down.trans (le_hp y b A w))) (by simpa [c.emb.rk_eq d] using rk_mono (le_smoothing y (up.trans down)))

theorem exact_cover [Sheaves L'] [Places L'] {Θ : Theta L} {Z : Flow} {N : Cover Θ Z} (R : Realisation N L') (C : Square L' Z) [C.Wide]
    (alg : C.Alg = R.curve.Alg) (tr : ∀ u (X : L'.Sub Unit), C.tr u X = R.curve.tr u X) {B : L.Sub Unit} (m : N.field B) (b w : ℝ) :
    N.field (smoothing b B w) ∧ ∀ u, N.act u (smoothing b B w) = smoothing (Z.exp u * b) (N.act u B) (Z.exp u * w) := by
  have a : C.Alg (R.ext B) := alg ▸ R.alg m
  have : N.field (smoothing b B w) :=
    R.ext.mem_of_above R.keeps R.swaps (R.alg_le_above (by rw [ext_smoothing _ R.keeps R.swaps, ← alg]; exact Square.alg_smoothing a b w))
  exact ⟨this, fun u => R.ext.eq_iff.1 (by
    rw [← R.tr_ext this, ext_smoothing _ R.keeps R.swaps, ext_smoothing _ R.keeps R.swaps, ← R.tr_ext m, ← tr, ← tr, Square.tr_smoothing a])⟩

end GaussianFoundations.Integers.Twist
