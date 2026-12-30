import Gln.GaussianModel.SteinbergRankThree.Surface.Polarisation.Defs
import Gln.GaussianModel.SteinbergRankThree.Surface.FatPointVanishing
import Gln.GaussianModel.MaassForms.Variety.Hull.Basic

noncomputable section

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {T L : Frame Ω G P} {N C K : Ω.Sub Unit} {E ψ β : Profile G} {R : Set Site} {u l Λ Λ₁ ε : ℝ}

variable (v) in
structure Beside (T L : Frame Ω G P) (N C K : Ω.Sub Unit) : Prop where
  left : T ∈ v.frames
  right : L ∈ v.frames
  disjoint : Disjoint T.sites L.sites
  source : v.const N
  sub : v.const C
  le : C ≤ N
  kernel : v.field K
  off : On (T.sites ∪ L.sites)ᶜ N ∧ On (T.sites ∪ L.sites)ᶜ C ∧ On (T.sites ∪ L.sites)ᶜ K

namespace Beside

theorem rawHull_jets_pad_le_sub (b : v.Beside T L N C K) (f : S.Fits T ψ) (e : S.Fits T E) (e' : S.Fits L E) (i : InGraphs E ψ β) (p : 0 ≤ Λ) (p₁ : 0 ≤ Λ₁)
    (up : ∀ Λ ≥ 0, ∀ᶠ α : Profile G in thin G, (v.pad T α * (v.pad L E * sys N K)).raw v.const (Λ / α.area) ≤ u)
    (low : ∀ᶠ α : Profile G in thin G, l ≤ (v.pad T α * (v.pad L E * sys C K)).raw v.const (Λ₁ / α.area)) :
    (sys (T.space ⊓ N) (v.jets T ψ K ⊔ C) * v.pad L β).raw v.const Λ ≤ u - l := by
  obtain ⟨m, n, d, cN, cC, le, k, oN, oC, oK⟩ := b
  have a {X : Ω.Sub Unit} (o : On (T.sites ∪ L.sites)ᶜ X) : On T.sitesᶜ X := On.mono o (Set.compl_subset_compl.2 Set.subset_union_left)
  have a' {X : Ω.Sub Unit} (o : On (T.sites ∪ L.sites)ᶜ X) : On L.sitesᶜ X := On.mono o (Set.compl_subset_compl.2 Set.subset_union_right)
  have dK : v.dom T K := ⟨k, a oK⟩
  have dL : v.dom T (L.K v.pt E) := ⟨v.field_K n E, On.mono (L.on_K ..) d.subset_compl_left⟩
  have dA : v.dom T (L.K v.pt E ⊔ K) := Class.sup _ dL dK
  have first {X} (o : On (T.sites ∪ L.sites)ᶜ X) (α) :
      v.pad T α * (v.pad L E * sys X K) = sys (T.space ⊓ (L.space ⊓ X)) (T.K v.pt α ⊔ (L.K v.pt E ⊔ K)) := by
    rw [pad, pad, sys_mul L.on_space (L.on_K ..) (a' o) (a' oK),
      sys_mul T.on_space (T.on_K ..) (Class.inf _ (On.mono L.on_space d.subset_compl_left) (a o)) dA.2]
  simp only [first oN, first oC, Sys.raw_sys_eq_unnormalisedHull] at up low
  rw [mul_comm, pad, sys_mul L.on_space (L.on_K ..) (Class.inf _ (On.mono T.on_space d.subset_compl_right) (a' oN))
    (Class.sup _ (On.mono (v.on_jets m f dK (a' oK)) (Set.union_subset d.subset_compl_right le_rfl)) (a' oC)), Sys.raw_sys_eq_unnormalisedHull, inf_left_comm]
  have lim : Tendsto (fun ε : ℝ => u - l + (Λ₁ + Λ * (ψ.area + 1)) * ε) (𝓝[>] 0) (𝓝 (u - l)) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim (eventually_mem_nhdsWithin.mono fun ε (pos : 0 < ε) => ?_)
  have share := v.excess_jets_le_excess_mark (U := ⊥) m f (show S.nhd ∈ 𝓝ˢ {1} from nhdsSet_singleton (X := G) ▸ S.nhd_mem) (by simp [Level.Fixes])
    (v.fieldAt_bot.ge dA.1) dA.2 pos
  rw [Level.thin_bot] at share
  obtain ⟨α, z, up, low, share⟩ := (thin_ne_zero.and ((up ((|u| + 1) / ε) (by positivity)).and (low.and share))).exists
  have α0 := Divisor.area_pos.2 z
  obtain ⟨M, j⟩ : ∃ M, IsMinimiser v.const ((|u| + 1) / ε / α.area) (T.space ⊓ (L.space ⊓ N)) (T.K v.pt α ⊔ (L.K v.pt E ⊔ K)) M :=
    ⟨_, isMinimiser (v.const.inf (v.const_space m) (v.const.inf (v.const_space n) cN)) (by positivity) _⟩
  replace share := share v (.refl _) rfl M j.mem (by simpa using j.le.trans inf_le_left)
  have same : exc M (T.mark v.pt α (L.K v.pt E ⊔ K)) = exc M (T.K v.pt α ⊔ (L.K v.pt E ⊔ K)) := by
    rw [Frame.mark, pow_unit, pow_unit, ← sup_inf_assoc_of_le _ (T.K_le ..), excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_comm _ T.space, ← inf_assoc,
      inf_eq_left.2 (j.le.trans inf_le_left)]
  rw [same] at share
  rw [j.eq, div_mul_comm] at up
  replace low := low.trans (rawHull_le (by positivity) j.mem)
  rw [div_mul_comm] at low
  generalize hs : exc M (T.K v.pt α ⊔ (L.K v.pt E ⊔ K)) / α.area = s at *
  have s0 : 0 ≤ s := hs ▸ div_nonneg (exc_nonneg ..) α0.le
  have s1 : s ≤ ε := le_of_mul_le_mul_right (a := (|u| + 1) / ε)
    (by rw [mul_div_cancel₀ _ pos.ne']; linarith [le_abs_self u, exc_nonneg (T.space ⊓ (L.space ⊓ N)) M]) (by positivity)
  have sub : T.space ⊓ (L.space ⊓ C) ≤ T.space ⊓ (L.space ⊓ N) := by gcongr
  have cost : exc (T.space ⊓ (L.space ⊓ N)) (T.space ⊓ (L.space ⊓ C) ⊔ M) = exc (T.space ⊓ (L.space ⊓ N)) M - exc (T.space ⊓ (L.space ⊓ C)) M := by
    rw [excess_of_ge₂ (sup_le sub j.le), excess_of_ge₂ j.le, exc]; ring
  have inside : v.jets T ψ (L.K v.pt E ⊔ K) ≤ L.K v.pt β ⊔ v.jets T ψ K := by
    have h : T.K v.pt ψ ≤ L.K v.pt β ⊔ v.jets T ψ K := le_sup_of_le_right (by simpa using v.K_le_jets T ψ K)
    rw [v.jets_sup m f dL dK, v.jets_K m f n d e e']
    exact sup_le (sup_le ((T.D_le_box L v.pt i).trans (sup_le (inf_le_left.trans h) (inf_le_right.trans le_sup_left))) h) le_sup_right
  have image : exc (T.space ⊓ (L.space ⊓ C) ⊔ M) (L.K v.pt β ⊔ (v.jets T ψ K ⊔ C)) ≤ ψ.area * ε + ε := by
    refine (excess_sup_le₂ ..).trans ?_
    rw [excess_eq_zero₂.2 (by order), zero_add]
    exact (excess_mono₃ le_rfl (by order)).trans (share.trans (by have := ψ.area_nonneg; gcongr))
  refine (rawHull_le p (Class.sup _ (v.const.inf (v.const_space m) (v.const.inf (v.const_space n) cC)) j.mem)).trans ?_
  have : 0 ≤ s * ((|u| + 1) / ε) := by positivity
  linarith [mul_le_mul_of_nonneg_left image p, mul_le_mul_of_nonneg_left s1 p₁]

theorem eventually_rawHull_le₂ (b : v.Beside T L N C K) (f : S.Fits T ψ) (e : S.Fits T ψ.star) (e' : S.Fits L ψ.star) (p : 0 ≤ Λ) (p₁ : 0 ≤ Λ₁)
    (pos : 0 < ε) (up : ∀ Λ ≥ 0, ∀ᶠ α : Profile G in thin G, (v.pad T α * (v.pad L ψ.star * sys N K)).raw v.const (Λ / α.area) ≤ u)
    (low : ∀ᶠ α : Profile G in thin G, l ≤ (v.pad T α * (v.pad L ψ.star * sys C K)).raw v.const (Λ₁ / α.area)) :
    ∀ᶠ β : Profile G in thin G, (sys (T.space ⊓ N) (v.jets T ψ K ⊔ C) * v.pad L β).raw v.const (Λ / β.area) ≤ u - l + ε := by
  obtain ⟨δ, near, δ0 : 0 < δ⟩ := ((((ψ.tendsto_area_lower.const_sub ψ.area).const_mul (Λ * L.unit * T.unit)).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))).eventually_le_const (by simpa using pos) |>.and eventually_mem_nhdsWithin).exists
  have i := ψ.inside_lower δ0
  generalize ψ.lower δ = φ at *
  filter_upwards [i.inGraphs, S.thin_fits e'.mem, thin_ne_zero] with β g fβ z
  have β0 := Divisor.area_pos.2 z
  have dK : v.dom T K := ⟨b.kernel, On.mono b.off.2.2 (Set.compl_subset_compl.2 Set.subset_union_left)⟩
  refine (Sys.mul_le_add_inf (v.const.inf (v.const_space b.left) b.source) (v.over_pad b.right fβ z).source (by positivity) _
    (v.jets T φ K ⊔ C)).trans (add_le_add (b.rawHull_jets_pad_le_sub (f.mono i.le) e e' (inGraphs_star.2 g) (by positivity) p₁ up low) (le_trans ?_ near))
  have h : exc (T.space ⊓ N ⊓ (v.jets T φ K ⊔ C)) (v.jets T ψ K ⊔ C) ≤ T.unit * (ψ.area - φ.area) := by
    refine (excess_mono₃ inf_le_right le_rfl).trans ((excess_sup_right_le ..).trans ?_)
    rw [v.jets_of_le b.left f dK i.le]
    refine (excess_sup_le₂ ..).trans ?_
    simpa [i.le] using (excess_mono₃ le_rfl (by simpa using v.K_le_jets T ψ K)).trans (T.excess_kernel_kernel_le v.pt φ ψ)
  rw [v.rank_pad fβ]
  have := L.unit_pos
  calc _ ≤ Λ / β.area * (T.unit * (ψ.area - φ.area) * (L.unit * β.area)) := by gcongr
    _ = _ := by field_simp

end Beside
end SteinbergRankThree.Surface.Var
