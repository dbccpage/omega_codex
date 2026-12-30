import Gln.GaussianModel.RankTwo.Points.Balance.Frames.DegreeOfMultiples
import Gln.GaussianModel.RankTwo.Points.Cuts.RowDegree

noncomputable section
namespace RankTwoForms.Points.Balance
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset Component Filter Topology Equiv
open scoped BigOperators

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {w : Weight P} {A : P → K.Sub Unit} {Y : K.Mod Unit} {X : Samp K P} {G : Grids K w}
  {a b c m η Θ : ℝ}

@[reducible] def net {Ω} (C : Grid K P Ω) (ω : Ω) : Net K P := ⟨C.ρ, C.γ, C.sites, C.μ, C.pos, C.cone ω, C.pt ω⟩

theorem rowLen_net {Ω} (C : Grid K P Ω) (ω r t) : (net C ω).rowLen A Y (ball Θ) r t = C.len Y (C.van A ω {r} t Θ) := by
  simp only [Net.rowLen, Grid.len, Grid.van, Cone.van, inf_singleton, Net.row]
  congr 3; ext1 c; rw [Net.cell, Hom.map_sup]; ac_rfl

namespace Nets

def IsLimit (𝒩 : Nets K w) (G : Grids K w) : Prop :=
  ∃ u : Weight (Grid K P G.Ω), u.IsMean ∧ u.ae ≤ G.filter ∧ ∀ f, 𝒩.E f = u fun C => G.mean fun ω => f (net C ω)

theorem mean_expect {Ω α : Type} [Fintype α] (v : Weight Ω) (f : α → Ω → ℝ) : (v fun ω => 𝔼 a, f a ω) = 𝔼 a, v (f a) := by
  simp [expect_eq_sum_div_card]

theorem eventually_nonempty (G : Grids K w) : ∀ᶠ C in G.filter, Nonempty C.ρ ∧ Nonempty C.γ :=
  have (a : Axis) (h : 1 ≤ a.mass univ) : Nonempty a := by
    by_contra! e; rw [univ_eq_empty] at h; norm_num [Axis.mass] at h
  (G.long 1).mono fun _ => .imp (this _) (this _)

theorem exists_isLimit (G : Grids K w) : ∃ 𝒩 : Nets K w, 𝒩.IsLimit G := by
  let u := ultrafilterLimitMean (.of G.filter)
  have l : u.ae ≤ G.filter := ae_ultrafilterLimitMean.trans_le (Ultrafilter.of_le _)
  have ae {p : Net K P → Prop} (h : ∀ᶠ C in G.filter, ∀ ω, p (net C ω)) : ∀ᶠ x in (u.bind fun C => G.mean.map (net C)).ae, p x :=
    u.ae_bind <| (h.filter_mono l).mono fun _ h => by rw [Weight.ae_map, eventually_map]; exact .of_forall h
  refine ⟨⟨u.bind fun C => G.mean.map (net C), fun {g} d => ultrafilterLimitMean_eq (tendsto_const_nhds.congr' ?_), fun c => ae ((G.off c).mono fun _ h _ => h),
    fun e => ae ((G.fine e).mono fun _ h _ => h), fun M => ae ((G.long M).mono fun _ h _ => h)⟩, u, inferInstance, l, fun _ => rfl⟩
  refine ((G.law.and (eventually_nonempty G)).filter_mono (Ultrafilter.of_le _)).mono fun C ⟨h, _, _⟩ => ?_
  change _ = G.mean fun ω => 𝔼 r : C.ρ, 𝔼 c : C.γ, g (C.pt ω r c)
  simp only [mean_expect, h _ _ g d, Fintype.expect_const]

theorem len_lat (𝒩 : Nets K w) (X : Samp K P) :
    𝒩.len X.kernel (lat X.source) (twist Θ (lat X.source)) m = 𝒩.len X.kernel (lat X.source) (ball Θ) m := by
  refine 𝒩.len_congr ((𝒩.lies (lat X.source)).mono fun x n r t => len_congr_right (le_antisymm ?_ ?_)) (by within) (by within)
  · exact inf_le_inf_left _ (x.row_mono (by simp [twist_lat]) subset_rfl)
  refine le_inf inf_le_left (Finset.le_inf fun c i => (inf_le_inf (lat_le_sub _) (Finset.inf_le i)).trans ?_)
  have o := x.cone.on_ker r c
  have := mul_le_sup (I' := ball Θ) (J := x.cone.ker r c) le_rfl n (by sites) (by sites) o
  rw [mul_lat (by sites [lies_lat.1 n]), ball_mul_eq] at this
  rw [Net.cell, Net.cell, sup_right_comm, sup_comm, inf_comm, sup_inf_assoc_of_le _ (sub.mono (X.kernel_le _))]; order

namespace IsLimit
variable {𝒩 : Nets K w} (h : 𝒩.IsLimit G)
include h

protected theorem swap : 𝒩.swap.IsLimit G.swap :=
  let ⟨u, _, l, e⟩ := h; ⟨u.map Grid.swap, inferInstance, (u.ae_map _).trans_le (Filter.map_mono l), fun _ => e _⟩

theorem len_mem (v : Y ≲ ball 0) {s : Set ℝ} (i : s = .Iic c ∨ s = .Ici c)
    (k : ∀ᶠ C in G.filter, ∀ r π, (G.mean fun ω => C.len Y (C.van A ω {r} (seg π 0 m) Θ)) ∈ s) : 𝒩.len A Y (ball Θ) m ∈ s := by
  obtain ⟨u, _, l, e⟩ := h
  have b := G.mean.bdd_apply (f := fun (C : Grid K P G.Ω) ω => 𝔼 p : C.ρ × Perm C.γ, (net C ω).rowLen A Y (ball Θ) p.1 (seg p.2 0 m))
    ((bdd_expect (f := fun x p => Row.len A Y (ball Θ) 0 m ⟨x, p⟩) (Row.bdd_len' (by within))).comp fun y : Grid K P G.Ω × G.Ω => net y.1 y.2)
  rw [len, line, pick_apply, e]
  have k := (k.and (eventually_nonempty G)).filter_mono l
  obtain rfl | rfl := i
  · refine (u.mono_ae (g := fun _ => c) (k.mono fun C ⟨k, _, _⟩ => ?_) b).trans (by simp)
    simp only [rowLen_net, mean_expect]; exact expect_le univ_nonempty fun _ _ => k _ _
  · refine (u.mono_ae (f := fun _ => c) (k.mono fun C ⟨k, _, _⟩ => ?_) (.const c) b).trans' (by simp)
    simp only [rowLen_net, mean_expect]; exact le_expect univ_nonempty fun _ _ => k _ _

theorem deg (k : G.RowBound X b) : 𝒩.Deg X (b * w X.rank) := fun Θ t m _ => le_of_forall_pos_le_add fun η e => by
  rw [len_lat, span_lat]
  refine h.len_mem (by within) (.inl rfl) ((k Θ t η e).mono fun C k r π => le_trans ?_ ((k r).trans_eq ?_))
  · refine G.mean.mono (fun ω => ?_) ((Bdd.const _).mul (Grids.bdd_len_van ..)) ((Bdd.const _).mul (Grids.bdd_len_van ..))
    rw [Grid.rowLen, ← rowLen_net, ← rowLen_net]; exact (net C ω).rowLen_mono le_rfl le_rfl (subset_univ _) (lat_within_ball ..)
  · rw [show w.share X.kernel X.source = w X.rank from rfl]; ring

theorem often (k : 𝒩.Deg X (b * w X.rank)) : G.OftenRowBound X b := fun Θ t m p η e n => by
  have k := k Θ t m p
  rw [len_lat, span_lat, show w.share X.kernel X.source = w X.rank from rfl] at k
  have := h.len_mem (A := X.kernel) (Θ := Θ) (m := m) (c := w X.rank * (Θ ^ 2 / 2 + b * Θ) + η) (lat_within_ball X.source 0) (.inr rfl) (by
    filter_upwards [n, G.fine e, G.long m] with C n f l r π
    exact le_of_not_ge fun k => n ⟨r, seg π 0 m, ⟨by linarith [le_mass_seg π 0 l.2], mass_seg_le π 0 p⟩, k⟩)
  linarith [Set.mem_Ici.1 this]

theorem fills (k : G.Fills X b a η) (v : X.size = 1) (p : 0 ≤ a) (e : η ≤ 1) : 𝒩.Fills X a η := by
  have T : Tendsto (fun ε => (1 - η) * ((a - ε) * w X.rank)) (𝓝[>] 0) (𝓝 ((1 - η) * (a * w X.rank))) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto T (eventually_mem_nhdsWithin.mono fun ε e0 => Set.mem_Ici.1 (h.len_mem .rfl (.inr rfl) ?_))
  filter_upwards [k, G.fine e0, G.long a] with C k f l r π
  have k := k {r} (seg π 0 a) (.inr (by simp)) (.inl (mass_seg_le π 0 p))
  have := C.γ.pos; have := C.pos; have := sub_nonneg.2 e; have : 0 ≤ w X.rank := w.nonneg X.rank_nonneg
  rw [Samp.source_eq_top v, lat_top] at k
  simp only [Set.mem_Ici, Grid.len, Weight.const_mul]
  grw [← k, ← f.2, le_mass_seg π 0 l.2]
  exact le_of_eq (by simp [Axis.mass, field])

end Nets.IsLimit
end RankTwoForms.Points.Balance
