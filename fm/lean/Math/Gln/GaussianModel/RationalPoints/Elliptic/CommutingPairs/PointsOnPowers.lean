import Gln.GaussianModel.RationalPoints.Elliptic.CommutingPairs.OrdinaryPoints
import Gln.GaussianModel.RationalPoints.Elliptic.Sites.Basic

noncomputable section
namespace GaussianFoundations.Points
open Lin.Sub
variable {k : Type} [Field k] {ι X : Type} [Finite ι] [Variety k X] {L : Lin} [Module k L.M] [Linear k L] {W W' : L.Sub Unit}

def _root_.GaussianFoundations.Lin.Sub.SplitsOn (Z : L.Sub ι) (W W' : L.Sub Unit) : Prop := Z ≤ Z ⊓ W.pow ι ⊔ Z ⊓ W'.pow ι

theorem _root_.GaussianFoundations.Lin.Sub.SplitsOn.symm {Z : L.Sub ι} (h : Z.SplitsOn W W') : Z.SplitsOn W' W := le_trans h (sup_comm ..).le

variable (k) in
theorem exists_window_projection (c : IsCompl W W') : ∃ e : Module.End k L.M, (∀ v, e (e v) = e v) ∧ (∀ v, e v = v ↔ (fun _ => v) ∈ W) ∧
    ∀ {ι : Type} [Finite ι] {Z : L.Sub ι}, Z.SplitsOn W W' ↔ ∀ x ∈ Z, (fun i => e (x i)) ∈ Z := by
  let s (W : L.Sub Unit) : Submodule k L.M := (W.toSubmodule k).comap (.pi fun _ => .id)
  have d : IsCompl (s W) (s W') := ⟨Submodule.disjoint_def.2 fun v h h' => congrFun (mem_bot.1 (c.1.le_bot ⟨h, h'⟩)) (),
    codisjoint_iff_le_sup.2 fun v _ =>
      let ⟨a, h, b, h', e⟩ := mem_sup.1 (c.2.top_le (mem_top (x := fun _ => v))); Submodule.mem_sup.2 ⟨a (), h, b (), h', congrFun e ()⟩⟩
  obtain ⟨e, m, m', one, zero⟩ : ∃ e : Module.End k L.M, (∀ v, e v ∈ s W) ∧ (∀ v, v - e v ∈ s W') ∧ (∀ v, e v = v ↔ v ∈ s W) ∧ ∀ v ∈ s W', e v = 0 :=
    ⟨(s W).projection (s W') d, by simp, Submodule.sub_projection_mem d, by simp, by simp⟩
  refine ⟨e, fun v => (one _).2 (m v), one, fun {ι} _ Z => ⟨fun h x n => ?_, fun h x n => ?_⟩⟩
  · obtain ⟨a, h, b, h', rfl⟩ := mem_sup.1 (h n)
    simpa [fun i => (one _).2 (mem_pow.1 h.2 i), fun i => zero _ (mem_pow.1 h'.2 i)] using h.1
  · exact mem_sup.2 ⟨_, ⟨h x n, mem_pow.2 fun _ => m _⟩, _, ⟨sub_mem (H := Z) n (h x n), mem_pow.2 fun _ => m' _⟩, by simp⟩

namespace LPoint
variable [Ground k] {P Q : LPoint X L}

theorem splitsOn (c : IsCompl W W') (b : P.base.SplitsOn W W') (l : ∀ j, (P.lines j).SplitsOn W W') (E : X → Submodule k (ι → k)) :
    (P E).SplitsOn W W' :=
  let ⟨e, _, _, s⟩ := exists_window_projection k c
  s.2 fun _ m => VPoint.MapsTo.of_line (P := P.toV) (Q := P.toV) (g := e) (fun _ => s.1 b _) (fun j => s.1 (l j)) m

theorem exists_restrict (c : IsCompl W W') (b : P.base.SplitsOn W W') (l : ∀ j, (P.lines j).SplitsOn W W') :
    ∃ R : LPoint X L, R.base = P.base ⊓ W ∧ ∀ {ι : Type} [Finite ι] (E : X → Submodule k (ι → k)), R E = P E ⊓ W.pow ι := by
  obtain ⟨e, i, one, s⟩ := exists_window_projection k c
  have h : P.toV.MapsTo P.toV e := fun _ _ E => s.1 (splitsOn c b l E)
  obtain ⟨R, b, r⟩ := exists_toV (P.toV.restrict e i h) (P.base ⊓ W) (by simp [one]) fun j => ⟨P.lines j ⊓ W.pow _, by simp [one]⟩
  exact ⟨R, b, fun E => Lin.Sub.ext fun x => by rw [← mem_toV, r]; simp [one]⟩

theorem exists_direct (d : Disjoint P.base Q.base) :
    ∃ R : LPoint X L, R.base = P.base ⊔ Q.base ∧ ∀ {ι : Type} [Finite ι] (E : X → Submodule k (ι → k)), R E = P E ⊔ Q E := by
  obtain ⟨R, b, r⟩ := exists_toV (P.toV.direct Q.toV <| Submodule.disjoint_def.2 fun v h h' => congrFun (mem_bot.1 (d.le_bot ⟨h, h'⟩)) ())
    (P.base ⊔ Q.base) (fun v => Submodule.mem_sup.trans <| .trans ⟨fun ⟨a, h, b, h', e⟩ => ⟨_, h, _, h', funext fun _ => e⟩,
      fun ⟨a, h, b, h', e⟩ => ⟨a (), h, b (), h', congrFun e ()⟩⟩ mem_sup.symm)
    fun j => ⟨P.lines j ⊔ Q.lines j, by simp [mem_sup, Submodule.mem_sup]⟩
  exact ⟨R, b, fun E => Lin.Sub.ext fun x => by rw [← mem_toV, r]; simp [mem_sup, Submodule.mem_sup]⟩

end LPoint
end GaussianFoundations.Points
