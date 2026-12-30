import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Limit.FrameLimits
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Limit.LocalOperators
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Stars.Exactness.Main

noncomputable section

namespace SteinbergRankThree.Picard.RescaledFrameLimit

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Lam Filter Topology Function Modules

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {𝒰 : Ultrafilter ℕ} {Ω : Lin} [Tensor Ω] [Complete Ω] {P : Type}
  [MulAction 𝔾 P] {S : Surface Ω 𝔾 P} {v : S.Var} (τ : RescaledFrameLimit K 𝒰 v)

structure LimLeaf (B : ℕ → FrameChainWithNet K) (U : Modules.Leaf v (netSize σ)) : Prop where
  lim (a) : τ.Lim (fun n => (B n).frame a) (U.frame a)
  op (a c) : τ.map (fun n => (B n).op a c) = U.op a c
  sites (n) : (B n).sites = U.sites
  length (n) : (B n).length = U.length

@[reducible] def limitLeafFamily : LeafFamily v where
  h := netSize σ
  leaves := {U | ∃ B, τ.LimLeaf B U}
  exists_leaf {w d R} m p q c := by
    have r := rate_pos; have t := τ.pos
    obtain ⟨𝒲, s⟩ := τ.exists_window (w := fun (a : ℕ) (_ : Unit) => (w + (a ⊓ m : ℕ) * d) / rate) (B := (w + m * d) / rate)
      (fun _ _ => ⟨by positivity, by gcongr; simp⟩) c
    let B n : FrameChainWithNet K := ⟨𝒲.roots n, 𝒲.term n, m, τ.t n * (d / rate), mul_pos (t n) (div_pos q r), fun l => by simp [𝒲.w_eq, l]; ring⟩
    have e a : (𝒲.frame a ()).width = w + (a ⊓ m : ℕ) * d := by rw [𝒲.width_eq, mul_div_cancel₀ _ r.ne']
    have o n : (B n).sites = 𝒲.sites () := congrFun (𝒲.roots_sites n) ()
    have lim a : τ.Lim (fun n => (B n).frame a) _ := 𝒲.lim a ()
    refine ⟨{ frame a := 𝒲.frame a (), op a c := τ.map fun n => (B n).op a c, step := d, length := m, sites := 𝒲.sites (), step_pos := q
              countable := 𝒲.countable (), mem a := (lim a).mem, width_eq l := by simp [e, l], unit_eq := by simp [𝒲.unit_eq]
              sites_le a := (𝒲.frame_sites a ()).le, on_op a c := τ.on_map fun n => o n ▸ (B n).on_op a c
              isLocal a c := (lim a).isLocal (lim _) (fun n => (B n).image_le ..) fun n => (B n).image_K_le a c
              acts := ⟨fun c x => ?_, fun c d _ => ?_⟩, width_le a := by simp [e]; positivity },
      ⟨B, lim, fun _ _ => rfl, o, fun _ => rfl⟩, by simp [e], rfl, le_rfl, s ()⟩
    · exact (lim _).space.le (τ.map_mem (fun n => (B n).image_le ..) ((lim _).space.ge x))
    · change (τ.map _).comp (τ.map _) _ = (τ.map _).comp (τ.map _) _
      simp only [← map_comp, FrameChainWithNet.op_comm _ _ c d]

structure HasSmallSupport (α : Profile 𝔾) : Prop where
  small : tsupport α ⊆ τ.S₀.nhd
  sparse : Sparse graphSpread (support α)
  sparse_star : Sparse graphSpread (support α.star)

theorem eventually_thin_hasSmallSupport : ∀ᶠ α in thin 𝔾, τ.HasSmallSupport α := by
  obtain ⟨U, u, h⟩ := eventually_smallSets.1 (eventually_sparse graphSpread)
  have := (Maass.thin_support (G := 𝔾) u).mono fun α s => h _ ((subset_tsupport _).trans s)
  filter_upwards [Maass.thin_support τ.S₀.nhd_mem, this, tendsto_star_thin.eventually this] with _ using .mk

def room : ℝ := τ.S₀.bound ⊔ 4 * (rate * graphCostWidth)

variable {J : ℕ}

structure LimBranch (c : ℕ → Bough K J) (b : Branch τ.limitLeafFamily J) : Prop where
  root : τ.Lim (fun n => (c n).root) b.root
  leaf (j) : τ.LimLeaf (fun n => (c n).leaf j) (b.leaf j)
  α (n j) : (c n).α j = τ.t n • b.α j

theorem exists_limBranch (b : Branch τ.limitLeafFamily J) : ∃ c, τ.LimBranch c b := by
  obtain ⟨T, h⟩ := τ.exists_lim b.root_mem
  choose B k using b.leaf_mem
  exact ⟨fun n => ⟨T n, (B · n), _, h.1 n, fun j => (b.apart j).mono (h.sites n) ((k j).sites n).le, by simpa only [(k _).sites] using b.disjoint⟩,
    h, k, fun _ _ => rfl⟩

variable {τ} {β : Profile 𝔾}

theorem HasSmallSupport.smul (h : τ.HasSmallSupport β) (t : ℝ) : τ.HasSmallSupport (t • β) :=
  have s : support (t • β) ⊆ support β := fun _ => mt fun e => by simp [e]
  ⟨(closure_mono s).trans h.small, h.sparse.mono le_rfl s, h.sparse_star.mono le_rfl fun u => @s u⁻¹⟩

theorem bound_le_room (β : Profile 𝔾) : τ.S₀.bound * β.peak ≤ τ.room * β.peak := mul_le_mul_of_nonneg_right le_sup_left β.peak_nonneg

variable (τ) in
theorem cost_rate_mul_peak_le_room_mul_peak (β : Profile 𝔾) : 4 * (rate * graphCostWidth) * β.peak ≤ τ.room * β.peak := mul_le_mul_of_nonneg_right le_sup_right β.peak_nonneg

namespace LimBranch

variable {c : ℕ → Bough K J} {b : Branch τ.limitLeafFamily J} (h : τ.LimBranch c b)
include h

theorem sites (n) : (c n).sites ⊆ b.sites := Set.union_subset_union (h.root.sites n) (Set.iUnion_mono fun j => ((h.leaf j).sites n).le)

theorem space (k) : τ.sub (fun n => (c n).space k) = b.space k := by
  simp only [Bough.space, sub_inf, sub_finsetInf, h.root.space, ((h.leaf _).lim _).space]; rfl

theorem sub_branchRelations_eq {T U} (l : τ.Lim T U) (d : Disjoint b.sites U.sites) (s : τ.HasSmallSupport β) (w : τ.room * β.peak ≤ b.root.width ⊓ U.width)
    (s' : ∀ j, τ.HasSmallSupport (b.α j)) (w' : ∀ j, τ.room * (b.α j).peak ≤ b.root.width ⊓ ((b.leaf j).frame 0).width) (k) :
    τ.sub (fun n => (c n).valuedBranchRelations k (T n) (τ.t n • β)) = b.branchRelations k U β := by
  replace w := le_inf_iff.1 ((bound_le_room _).trans w)
  replace w' j := le_inf_iff.1 ((bound_le_room _).trans (w' j))
  simp only [Bough.valuedBranchRelations, sub_sup, sub_finsetSup, h.α]
  exact congrArg₂ max (h.root.D l (d.mono_left Set.subset_union_left) s.small w.1 w.2) <| Finset.sup_congr rfl fun j _ =>
    h.root.D ((h.leaf j).lim _) ((b.apart j).mono_right ((b.leaf j).sites_le _)) (s' j).small (w' j).1 ((w' j).2.trans ((b.leaf j).width_le _))

end LimBranch

end SteinbergRankThree.Picard.RescaledFrameLimit
