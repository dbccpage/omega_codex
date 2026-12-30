import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.Basic
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.TransportedSheaves
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Basic

noncomputable section
namespace FormsAsCovers.Summit.Transport
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Filter Topology
open Grand.Limit (Divisors)
open FormsAsCovers.Shear (tw)
open FormsAsCovers.Tests.Filtration (of_mem of_mul)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {h : Deg H} {θ θ' C : ℝ} {E F N : Y.Cx H}

theorem mul_mem_injective {s t} : s ∈ injective Y H → t ∈ injective Y H → s * t ∈ injective Y H
  | ⟨a, _, m, u, e⟩, ⟨b, _, n, v, f⟩ => ⟨a + b, _, Y.all.mul m n, u.mul v, e ▸ f ▸ of_mul m n rfl⟩

theorem thinAt_mono (nef : h ∈ (Y.all.rich H).nef) (l : θ ≤ θ') (one : θ' ≤ θ + 1) (E : Y.Cx H) : thinAt h θ E ≤ (1 + cost d 1) * thinAt h θ' E := by
  obtain ⟨z, m, u⟩ := Y.exists_central (U := ((θ' - θ) • h : Deg H).1) (by exact (Y.all.rich H).nef.smul_mem (sub_nonneg.2 l) nef)
  have i : Y.all.of ((θ' - θ) • h) z ∈ injective Y H := ⟨_, _, m, u, rfl⟩
  exact thin_mono nef (.of_abs nef (x := θ' - θ) (by grind)) (of_mem ..) (fun _ j => ⟨mul_mem_injective i j, mul_mem_injective j i⟩) (by module) E

theorem tendsto_thinAt {h'} (a : IsAmple (Y.all.rich H) h) (n : h' ∈ (Y.all.rich H).nef) (t : Tendsto (thinAt h · E) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (thinAt h' · E) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨K, p, l⟩ := ((eventually_gt_atTop 0).and (a.eventually h')).exists
  have := cost_twist_constant_pos d K
  refine squeeze_zero' (.of_forall fun _ => thin_nonneg ..) (g := fun θ => cost d K * ((1 + cost d K) * thinAt h (K * θ) E)) ?_ (by
    simpa using ((t.comp (by simpa using TendstoNhdsWithinIoi.const_mul p (tendsto_id (x := 𝓝[>] (0 : ℝ))))).const_mul (1 + cost d K)).const_mul (cost d K))
  filter_upwards [Ioo_mem_nhdsGT one_pos] with θ ⟨q, one⟩
  obtain ⟨z, m, u⟩ := Y.exists_central (U := (θ • (K • h - h') : Deg H).1) (by exact (Y.all.rich H).nef.smul_mem q.le l.2)
  have i : Y.all.of (θ • (K • h - h')) z ∈ injective Y H := ⟨_, _, m, u, rfl⟩
  refine (thin_le a.nef l ..).trans (mul_le_mul_of_nonneg_left ?_ this.le)
  exact thin_mono a.nef (.of_le a.nef (x := θ * K) (mul_smul θ K h ▸ (Dom.of_nef l.2 (by simpa using n)).smul q.le) (by nlinarith)) (of_mem ..)
    (fun _ j => ⟨mul_mem_injective i j, mul_mem_injective j i⟩) (by module) E

theorem isThick_iff (a : IsAmple (Y.all.rich H) h) : IsThick E ↔ Tendsto (thinAt h · E) (𝓝[>] 0) (𝓝 0) :=
  ⟨tendsto_thinAt .polar a.nef, tendsto_thinAt a (Y.all.rich H).mem⟩

namespace IsThick

theorem tendsto (t : IsThick E) (n : h ∈ (Y.all.rich H).nef) : Tendsto (thinAt h · E) (𝓝[>] 0) (𝓝 0) := tendsto_thinAt .polar n t

theorem of_le (e : IsThick E) (f : IsThick F) (l : ∀ μ : Y.Cx H → ℝ, IsSize μ → μ N ≤ μ E + μ F) : IsThick N :=
  squeeze_zero (fun _ => thin_nonneg ..) (fun _ => l _ (isSize_thin ..)) (by simpa using Tendsto.add e f)

theorem ext₂ (t : IsExt E N F) (e : IsThick E) (f : IsThick F) : IsThick N := e.of_le f fun _ m => m.le_add t

theorem ext₁ (t : IsExt N E F) (e : IsThick E) (f : IsThick F) : IsThick N := e.of_le f fun _ m => m.le₁ t

theorem ext₃ (t : IsExt E F N) (e : IsThick E) (f : IsThick F) : IsThick N := e.of_le f fun _ m => m.le₃ t

theorem iso (e : IsThick E) (i : E ≅ F) : IsThick F := Tendsto.congr (fun _ => (isSize_thin ..).iso i) e

theorem shift (e : IsThick E) (n : ℤ) : IsThick (E⟦n⟧) := Tendsto.congr (fun _ => ((isSize_thin ..).shift E n).symm) e

theorem sum (e : IsThick E) (f : IsThick F) : IsThick (E ⊞ F) := ext₂ (IsTri.biprod E F).isExt e f

theorem twist (e : IsThick E) (g : Deg H) : IsThick ((tw _ _ g).obj E) := by
  obtain ⟨K, l⟩ := ((IsAmple.polar (A := Y.all.rich H)).eventually g).exists
  exact squeeze_zero (fun _ => thin_nonneg ..) (fun _ => thin_tw (Y.all.rich H).mem l ..) (by simpa using! Tendsto.const_mul (cost d K) e)

theorem cut {σ : Stability (Y.Cx H)} (n : IsThick N) (a : IsAmple (Y.all.rich H) h) (f : IsFrame (Y.all.rich H) h C σ) (t : IsExt E N F)
    (lo : σ.below (θ + 2 * Real.pi / 3) E) (hi : σ.above θ F) : IsThick E ∧ IsThick F := by
  suffices IsThick E from ⟨this, ext₃ t this n⟩
  have := f.one_le; have := size_nonneg h N
  refine (isThick_iff a).2 (squeeze_zero' (.of_forall fun _ => thin_nonneg ..) (g := fun δ => C * (thinAt h δ N + δ * size h N)) ?_
    (by simpa using ((n.tendsto a.nef).add ((tendsto_id'.2 nhdsWithin_le_nhds).mul_const (size h N))).const_mul C))
  filter_upwards [Ioo_mem_nhdsGT one_pos] with δ ⟨p, one⟩
  have : 0 ≤ thinAt h δ N := thin_nonneg ..
  exact thin_le_of (by positivity) fun s u m => by grw [f.cut s t lo hi p.le one.le (.refl (a.smul p).nef), loss_le_thin u m]

end IsThick
end FormsAsCovers.Summit.Transport
