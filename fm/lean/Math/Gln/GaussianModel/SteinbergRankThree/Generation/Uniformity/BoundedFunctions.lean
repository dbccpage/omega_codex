import Gln.GaussianModel.SteinbergRankThree.Frames.RationalField
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.SubadditiveMeasures

namespace SteinbergRankThree.Surface.Var.Symmetries
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Real

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P ι : Type} [MulAction G P] [Finite ι] {S : Surface Ω G P}
  {v : S.Var} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {R : v.Symmetries Φ} {B : Ω.Sub ι}

theorem bounded_iff_gauge : R.Bounded B ↔ R.field B ∧ ∀ φ, ∃ C, ∀ s, (v.degreeGauge 0).IsBoundedOnFrames (R.act (φ * R.Fr s) B) (C * exp s) :=
  ⟨fun ⟨b, h⟩ => ⟨b, fun φ => (h φ).imp fun _ h s => ⟨R.field_le (R.act.mem _ b), fun T m o => (le_div_iff₀' T.width_pos).1
    (h s T m.1 (R.act.inv_apply_apply _ b ▸ (R.act _).on (R.act.mem _ b) o))⟩⟩,
  fun ⟨b, h⟩ => ⟨b, fun φ => (h φ).imp fun _ h s T m o => (le_div_iff₀' T.width_pos).2 ((h s).2 T ⟨m, T.width_pos.le⟩ ((R.act _).on b o))⟩⟩

variable (R) in
def boundedClass : Class Ω where
  Mem := R.Bounded
  top := bounded_iff_gauge.2 ⟨Class.top _, fun _ => ⟨0, fun _ => by simpa using Gauge.IsBoundedOnFrames.const (Class.top _)⟩⟩
  inf a b := bounded_iff_gauge.2 ⟨Class.inf _ a.1 b.1, fun φ =>
    let ⟨C, h⟩ := (bounded_iff_gauge.1 a).2 φ; let ⟨D, k⟩ := (bounded_iff_gauge.1 b).2 φ
    ⟨C + D, fun s => by rw [PHom.map_inf _ a.1 b.1, add_mul]; exact (h s).inf (k s)⟩⟩
  map a := bounded_iff_gauge.2 ⟨Class.map _ a.1, fun φ => ((bounded_iff_gauge.1 a).2 φ).imp fun _ h s => by
    rw [PHom.map_map _ _ a.1]; exact (h s).map _⟩
  comap a := bounded_iff_gauge.2 ⟨Class.comap _ a.1, fun φ => ((bounded_iff_gauge.1 a).2 φ).imp fun _ h s => by
    rw [PHom.map_comap _ _ a.1]; exact (h s).comap _⟩

theorem boundedClass_act (b : R.Bounded B) (φ) : R.boundedClass (R.act φ B) := bounded_iff_gauge.2 ⟨R.act.mem _ b.1, fun ψ => by
  simpa only [mul_assoc, R.act.mul_apply φ _ b.1] using (bounded_iff_gauge.1 b).2 (φ * ψ)⟩

end SteinbergRankThree.Surface.Var.Symmetries
