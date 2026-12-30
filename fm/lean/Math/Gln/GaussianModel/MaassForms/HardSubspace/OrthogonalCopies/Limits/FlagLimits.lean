import Gln.GaussianModel.Foundations.Cube.InfinitelyManySites.OperatorLimits
import Gln.GaussianModel.Foundations.ChargedBits.RingActionGraphs
import Gln.GaussianModel.Foundations.Flag.Main

noncomputable section
namespace Maass.HardSubspace₂
open GaussianFoundations GaussianFoundations.Flag Lin.Sub Filter Topology
open GaussianFoundations.Cube.InfiniteSiteLimit (HasOperatorLimit)
variable {I ι κ : Type} [Finite ι] [Finite κ] {𝒰 : Ultrafilter I} {L : I → Lin} [∀ i, Ranked (L i)] {M : Lin} [Ranked M] {P : Families L}

theorem unifSq_of_bounded {l : Filter I} {y : ∀ i, GaussianFoundations.Flag ((L i).Sub ι)} {B : ℝ} (h : ∀ᶠ i in l, y i (-B) = ⊤ ∧ y i B = ⊥) : UnifSq l y :=
  fun _ pos => ⟨B ^ 2, h.mono fun i h => (MeasureTheory.integral_eq_zero_of_ae <| by
    filter_upwards [lawSupportedIn_Ici_iff.2 h.1, lawSupportedIn_Iio_iff.2 h.2] with x a b
    exact max_eq_right (sub_nonpos.2 (sq_le_sq' a (le_of_lt b)))).trans_le pos.le⟩

variable (ι) in
def flagLim (Λ : UltraOn 𝒰 P M) : Lim (M.Sub ι) (𝒰 : Filter I) fun i => (L i).Sub ι :=
  ⟨fun X a => P X ∧ Λ.lim X = a, ⟨P.top, Λ.lim_top⟩, fun h h' => ⟨P.inf h.1 h'.1, by rw [Λ.lim_inf h.1 h'.1, h.2, h'.2]⟩, fun h => h.2 ▸ Λ.tendsto_rk h.1⟩

abbrev FlagTo (Λ : UltraOn 𝒰 P M) (y : ∀ i, GaussianFoundations.Flag ((L i).Sub ι)) (z : GaussianFoundations.Flag (M.Sub ι)) : Prop := (flagLim ι Λ).Tends y z

variable {Λ : UltraOn 𝒰 P M} {y y' : ∀ i, GaussianFoundations.Flag ((L i).Sub ι)} {z z' : GaussianFoundations.Flag (M.Sub ι)} {a : ∀ i, AddMonoid.End (L i).M} {b : AddMonoid.End M.M}
  {ε : I → ℝ} {c : ℝ}

variable (Λ) in
theorem exists_flagTo [Complete M] (p : ∀ t, P (y · t)) (U : UnifSq 𝒰 y) : ∃ z, FlagTo Λ y z :=
  have r t : (flagLim ι Λ).Rel (y · t) (Λ.lim (y · t)) := ⟨p t, rfl⟩
  ⟨_, Lim.tends_reg r (Lim.tame r U)⟩

theorem maps_lim (h : HasOperatorLimit Λ a b) {X Y : ∀ i, (L i).Sub ι} (p : P X) (q : P Y) (m : ∀ᶠ i in 𝒰, ∀ x ∈ X i, (fun k => a i (x k)) ∈ Y i) :
    ∀ x ∈ Λ.lim X, (fun k => b (x k)) ∈ Λ.lim Y := by
  obtain ⟨G, g, e, e'⟩ := h
  rw [← TestsBoundedBy.IsGraph.sends e', TestsBoundedBy.Sends, ← Λ.lim_left g, ← Λ.lim_comap _ p, ← Λ.lim_comap _ q, ← Λ.lim_inf (by in_families) (by in_families)]
  exact Λ.lim_mono (by in_families) (by in_families) (m.mono fun i => (TestsBoundedBy.IsGraph.sends (e i)).2)

namespace FlagTo
variable (h : FlagTo Λ y z)
include h

theorem mem (t) : P (y · t) := let ⟨_, r, _⟩ := h; (r t).1
theorem near : Near z fun t => Λ.lim (y · t) := let ⟨_, r, n⟩ := h; (funext fun t => (r t).2) ▸ n

theorem tendsto (t) : Tendsto (fun s => Λ.lim (y · s)) (𝓝[<] t) (𝓝 (z t)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) (eventually_nhdsWithin_of_forall fun s l => ?_)
    (tendsto_iff_dist_tendsto_zero.1 (z.tendsto_lt t)))
  rw [dist_comm, GaussianFoundations.dist_of_le (h.near l).1, dist_comm, GaussianFoundations.dist_of_le (z.antitone (le_of_lt l))]
  gcongr; exact h.near.le s

theorem rel {y' : ∀ i, GaussianFoundations.Flag ((L i).Sub κ)} {z'} (h' : FlagTo Λ y' z') {R : Set (M.Sub ι × M.Sub κ)} (cl : IsClosed R)
    (r : ∀ s t, s < t - c → (Λ.lim (y · t), Λ.lim (y' · s)) ∈ R) (t) : (z t, z' (t - c)) ∈ R :=
  cl.mem_of_tendsto (tendsto_const_nhds.prodMk_nhds (h'.tendsto _)) <| eventually_nhdsWithin_of_forall fun s l =>
    cl.mem_of_tendsto ((h.tendsto t).prodMk_nhds tendsto_const_nhds) <|
      (eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds (lt_sub_iff_add_lt.1 l))).mono fun u l => r s u (lt_sub_iff_add_lt.2 l)

theorem maps (h' : FlagTo Λ y' z') (ab : HasOperatorLimit Λ a b) (e : Tendsto ε 𝒰 (𝓝 0)) (m : ∀ᶠ i in 𝒰, ∀ t, ∀ x ∈ y i t, (fun k => a i (x k)) ∈ y' i (t - ε i)) (t) :
    ∀ x ∈ z t, (fun k => b (x k)) ∈ z' t := by
  have cl : IsClosed {p : M.Sub ι × M.Sub ι | ∀ x ∈ p.1, (fun i => b (x i)) ∈ p.2} := by
    obtain ⟨G, -, -, g⟩ := ab
    simp only [← TestsBoundedBy.IsGraph.sends g]; exact isClosed_le (by fun_prop) (by fun_prop)
  simpa using h.rel h' (c := 0) cl (fun s t l => maps_lim ab (h.mem t) (h'.mem s) <| (m.and ((e.const_sub t).eventually_const_le l)).mono
    fun i m x k => (y' i).antitone m.2 (m.1 t x k)) t

theorem le_comap {y' : ∀ i, GaussianFoundations.Flag ((L i).Sub κ)} {z'} (h' : FlagTo Λ y' z') {f : Mat ι κ} (e : Tendsto ε 𝒰 (𝓝 c))
    (m : ∀ᶠ i in 𝒰, ∀ t, y i t ≤ (y' i (t - ε i)).comap f) (t) : z t ≤ (z' (t - c)).comap f :=
  h.rel h' (R := {p | p.1 ≤ p.2.comap f}) (isClosed_le (by fun_prop) (by fun_prop)) (fun s t l =>
    (Λ.lim_mono (h.mem t) (P.comap (h'.mem s)) <| (m.and ((e.const_sub t).eventually_const_le l)).mono
      fun i m => (m.1 t).trans (Lin.Sub.comap_mono f ((y' i).antitone m.2))).trans_eq (Λ.lim_comap f (h'.mem s))) t

protected theorem map {f : ∀ i, Flag.Map ((L i).Sub ι) ((L i).Sub κ)} {g : Flag.Map (M.Sub ι) (M.Sub κ)}
    (e : ∀ X, P X → P (fun i => f i (X i)) ∧ Λ.lim (fun i => f i (X i)) = g (Λ.lim X)) : FlagTo Λ (fun i => (y i).map (f i)) (z.map g) :=
  ⟨_, fun t => e _ (h.mem t), fun _ _ l => ⟨g.mono (h.near l).1, g.mono (h.near l).2⟩⟩

protected theorem meanOn (U : UnifSq 𝒰 y) {X} (p : P X) : Tendsto (fun i => (y i).meanOn (X i)) 𝒰 (𝓝 (z.meanOn (Λ.lim X))) := by
  have : FlagTo Λ (fun i => ind (X i)) (ind (Λ.lim X)) := ⟨ind (Λ.lim X),
    fun t => by simp only [ind_apply]; split_ifs; exacts [⟨P.top, Λ.lim_top⟩, ⟨p, rfl⟩, ⟨P.bot, Λ.lim_bot⟩], fun _ _ l => by constructor <;> gcongr⟩
  simpa using Lim.Tends.pair h this U (unifSq_of_bounded (B := 2) (.of_forall fun _ => by norm_num [ind_apply]))

end FlagTo
end Maass.HardSubspace₂
