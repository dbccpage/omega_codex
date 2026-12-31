import Gln.GaussianModel.FiniteCovers.Algebraicity.Flags.Main
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace AbelianMotives.Flags
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators NNReal

universe u v
variable {L M N : Type*} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] [CompleteLattice M] [GaussianFoundations.RankLattice M] [CompleteSpace M] [CompleteLattice N] [GaussianFoundations.RankLattice N] [CompleteSpace N] {a b c d s t : ℝ}

section U1
variable {J : Type} {𝒱 : Ultrafilter J} {X : J → Type u} [∀ j, MetricSpace (X j)] [∀ j, Zero (X j)]
  {Y : J → Type v} [∀ j, MetricSpace (Y j)] [∀ j, Zero (Y j)]

theorem MetricUltralimit₃.tendsto_of_bound {f : J → ℝ} {C : ℝ} (h : ∀ᶠ j in 𝒱, |f j| ≤ C) :
    Tendsto f 𝒱 (𝓝 (limUnder (𝒱 : Filter J) f)) := by
  obtain ⟨x, -, l⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds (𝒱.map f) (le_principal_iff.2 (h.mono fun _ p => abs_le.1 p))
  exact tendsto_nhds_limUnder ⟨x, l⟩

theorem MetricUltralimit₃.tendsto_of_close {f g e : J → ℝ} (h : Tendsto f 𝒱 (𝓝 a)) (k : Tendsto e 𝒱 (𝓝 0))
    (l : ∀ᶠ j in 𝒱, |f j - g j| ≤ e j) : Tendsto g 𝒱 (𝓝 a) :=
  h.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) l k)

def MetricUltralimit₃.Near (𝒱 : Ultrafilter J) (y : ∀ j, X j) : Prop := ∃ C : ℝ, ∀ᶠ j in 𝒱, dist (y j) 0 ≤ C
def Ultra (𝒱 : Ultrafilter J) (X : J → Type u) [∀ j, MetricSpace (X j)] [∀ j, Zero (X j)] : Type u :=
  Quot fun y z : {y : ∀ j, X j // MetricUltralimit₃.Near 𝒱 y} => Tendsto (fun j => dist (y.1 j) (z.1 j)) 𝒱 (𝓝 0)
def Ultra.mk (y : ∀ j, X j) (h : MetricUltralimit₃.Near 𝒱 y) : Ultra 𝒱 X := Quot.mk _ ⟨y, h⟩
def Ultra.rep (a : Ultra 𝒱 X) : ∀ j, X j := (Quot.out a).1

theorem Ultra.near_rep (p : Ultra 𝒱 X) : MetricUltralimit₃.Near 𝒱 p.rep := (Quot.out p).2

theorem Ultra.equivalence :
    Equivalence fun y z : {y : ∀ j, X j // MetricUltralimit₃.Near 𝒱 y} => Tendsto (fun j => dist (y.1 j) (z.1 j)) 𝒱 (𝓝 0) := by
  refine ⟨fun y => by simp, fun h => h.congr fun _ => dist_comm .., fun h k => ?_⟩
  exact squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_triangle ..) (by simpa using h.add k)

theorem MetricUltralimit₃.Near.tendsto_dist {y z : ∀ j, X j} (h : MetricUltralimit₃.Near 𝒱 y) (k : MetricUltralimit₃.Near 𝒱 z) :
    Tendsto (fun j => dist (y j) (z j)) 𝒱 (𝓝 (limUnder (𝒱 : Filter J) fun j => dist (y j) (z j))) := by
  obtain ⟨C, h⟩ := h
  obtain ⟨D, k⟩ := k
  refine MetricUltralimit₃.tendsto_of_bound (C := C + D) ((h.and k).mono fun j p => ?_)
  rw [abs_dist]
  exact (dist_triangle_right _ _ 0).trans (add_le_add p.1 p.2)

instance : MetricSpace (Ultra 𝒱 X) where
  dist p q := limUnder (𝒱 : Filter J) fun j => dist (p.rep j) (q.rep j)
  dist_self p := tendsto_nhds_unique (p.near_rep.tendsto_dist p.near_rep) (Ultra.equivalence.refl (Quot.out p))
  dist_comm _ _ := congrArg (limUnder (𝒱 : Filter J)) (funext fun _ => dist_comm _ _)
  dist_triangle p q r := le_of_tendsto_of_tendsto' (p.near_rep.tendsto_dist r.near_rep)
    ((p.near_rep.tendsto_dist q.near_rep).add (q.near_rep.tendsto_dist r.near_rep)) fun _ => dist_triangle _ _ _
  eq_of_dist_eq_zero {p q} h := by
    have k := p.near_rep.tendsto_dist q.near_rep
    rw [show (limUnder (𝒱 : Filter J) fun j => dist (p.rep j) (q.rep j)) = 0 from h] at k
    exact (Quot.out_eq p).symm.trans (Eq.trans (Quot.sound (a := Quot.out p) (b := Quot.out q) k) (Quot.out_eq q))
instance : Zero (Ultra 𝒱 X) := ⟨.mk (fun _ => 0) ⟨0, by simp⟩⟩

namespace MetricUltralimit₃
class Free (𝒱 : Ultrafilter J) : Prop where
  ex : ∃ f : J → ℕ, Tendsto f 𝒱 atTop
def Lim (y : ∀ j, X j) (a : Ultra 𝒱 X) : Prop := ∃ h : Near 𝒱 y, Ultra.mk y h = a
open Classical in
variable (𝒱 X) in
def point (y : ∀ j, X j) : Ultra 𝒱 X := if h : Near 𝒱 y then .mk y h else 0
def map (f : ∀ j, X j → Y j) (a : Ultra 𝒱 X) : Ultra 𝒱 Y := point 𝒱 Y fun j => f j (a.rep j)
variable {y z : ∀ j, X j} {p q : Ultra 𝒱 X}
theorem _root_.AbelianMotives.Flags.Ultra.lim_rep (p : Ultra 𝒱 X) : Lim p.rep p := ⟨p.near_rep, Quot.out_eq p⟩
theorem lim_zero : Lim (fun _ => 0) (0 : Ultra 𝒱 X) := ⟨_, rfl⟩
theorem Near.lim_point (h : Near 𝒱 y) : Lim y (point 𝒱 X y) :=
  ⟨h, by simp only [point, h, ↓reduceDIte]⟩
theorem Near.lim (h : Near 𝒱 y) : ∃ p : Ultra 𝒱 X, Lim y p :=
  ⟨.mk y h, h, rfl⟩
theorem Lim.near (h : Lim y p) : Near 𝒱 y := h.1
theorem Near.of_le_lim (h : Lim y p) {r : J → ℝ} (t : Tendsto r 𝒱 (𝓝 a)) (d : ∀ᶠ j in 𝒱, dist (z j) (y j) ≤ r j) : Near 𝒱 z := by
  obtain ⟨C, b⟩ := h.near
  refine ⟨a + 1 + C, ?_⟩
  filter_upwards [b, d, t.eventually_le_const (lt_add_one a)] with j u v w
  exact (dist_triangle _ (y j) _).trans (add_le_add (v.trans w) u)
theorem Lim.close (h : Lim y p) (k : Lim z p) : Tendsto (fun j => dist (y j) (z j)) 𝒱 (𝓝 0) :=
  Ultra.equivalence.eqvGen_iff.1 (Quot.eqvGen_exact (h.2.trans k.2.symm))
theorem Lim.of_close (h : Lim y p) (k : Tendsto (fun j => dist (z j) (y j)) 𝒱 (𝓝 0)) : Lim z p := by
  obtain ⟨n, rfl⟩ := id h
  exact ⟨.of_le_lim h k (.of_forall fun _ => le_rfl), Quot.sound k⟩
protected theorem Lim.dist (h : Lim y p) (k : Lim z q) : Tendsto (fun j => dist (y j) (z j)) 𝒱 (𝓝 (dist p q)) := by
  refine tendsto_of_close (p.near_rep.tendsto_dist q.near_rep) ?_ (.of_forall fun j => dist_dist_dist_le (p.rep j) (q.rep j) (y j) (z j))
  simpa using (p.lim_rep.close h).add (q.lim_rep.close k)
theorem Lim.eq_iff (h : Lim y p) (k : Lim z q) : p = q ↔ Tendsto (fun j => dist (y j) (z j)) 𝒱 (𝓝 0) :=
  ⟨fun e => h.close (e ▸ k), fun t => eq_of_dist_eq_zero (tendsto_nhds_unique (h.dist k) t)⟩
protected theorem Lim.eq (h : Lim y p) (k : Lim z q) (e : ∀ j, y j = z j) : p = q := by
  obtain rfl : y = z := funext e
  exact h.2.symm.trans k.2
theorem Lim.map_one (h : Lim y p) (f : ∀ j, X j → Y j) (o : Near 𝒱 fun j => f j 0)
    (l : ∀ᶠ j in 𝒱, ∀ x x', dist (f j x) (f j x') ≤ dist x x') : Lim (fun j => f j (y j)) (map f p) := by
  have n : Near 𝒱 fun j => f j (p.rep j) := .of_le_lim o.lim_point (p.lim_rep.dist lim_zero) (l.mono fun _ u => u ..)
  exact n.lim_point.of_close (squeeze_zero' (.of_forall fun _ => dist_nonneg) (l.mono fun _ u => u ..) (h.close p.lim_rep))
theorem unique_real {f g : J → ℝ} (h : Tendsto f 𝒱 (𝓝 a)) (k : Tendsto g 𝒱 (𝓝 b)) (e : ∀ j, f j = g j) : a = b :=
  tendsto_nhds_unique (h.congr e) k
end MetricUltralimit₃
class RateBound (𝒱 : Ultrafilter J) (K : J → Type u) [∀ j, CompleteLattice (K j)] [∀ j, GaussianFoundations.RankLattice (K j)] : Prop where
  ex : ∃ C : ℝ, ∀ᶠ j in 𝒱, GaussianFoundations.rk (⊤ : K j) ≤ C
end U1

end AbelianMotives.Flags
