import Gln.GaussianModel.SteinbergForms.Frames.Wronskians.GenericJets
import Gln.GaussianModel.SteinbergForms.Frames.Wronskians.Superadditive
import Gln.GaussianModel.SteinbergForms.Frames.FrameInclusion

noncomputable section
namespace SteinbergForms.Wronskian
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Cell SteinbergForms.Stars
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι : Type} [MulAction G P] [Fintype ι] {S : Variety Ω G P} {W : Frame Ω G P}
  {U : ι → Frame Ω G P} {α : Cell G} {A : ι → Cell G} {pts : Set P} {ε : ℝ} {N B : Ω.Sub Unit} {f : Ω.Map Unit Unit}

theorem le_iSup_of_local {F : Cell G → P → Ω.Sub Unit} {c : ℝ} (w : ∀ φ ≤ α, ∀ x, exc W.space (W.K x φ) = W.unit * φ.area)
    (o : On W.sitesᶜ N) (anti : Antitone F) (p : 0 ≤ c)
    (kernel : ∀ φ ≤ α, ∀ x, f.image (W.K x φ ⊓ N) ≤ F φ x) (gen : ∀ φ ≤ α, ∀ X y, ∀ ε > 0, ∀ᶠ x in S.generic, exc X (F φ y) ≤ exc X (F φ x) + ε)
    (h : ∀ u ∈ α.supp, ∃ V ∈ 𝓝 (1 : G), ∀ φ ≤ α, (φ.about u⁻¹).supp ⊆ V → ∃ y, c * φ.area ≤ exc (f.image (W.space ⊓ N)) (F φ y)) :
    c * α.area ≤ ⨆ x, exc (f.image (W.space ⊓ N)) (F α x) := by
  have n := S.nonempty
  have le (φ x) : exc (f.image (W.space ⊓ N)) (F φ x) ≤ ⨆ x, exc (f.image (W.space ⊓ N)) (F φ x) :=
    le_ciSup (f := fun x => exc _ (F φ x)) ⟨_, Set.forall_mem_range.2 fun _ => excess_le_rk₂ ..⟩ x
  refine le_of_local (f := fun φ => ⨆ x, exc (f.image (W.space ⊓ N)) (F φ x)) (fun φ χ l => ciSup_le fun x => (excess_mono₃ le_rfl (anti l x)).trans (le ..))
    (Real.iSup_nonneg fun _ => exc_nonneg ..) p fun u m => (h u m).imp fun V => .imp_right fun h φ a s χ b d => ?_
  obtain ⟨y, h⟩ := h φ a s
  refine le_sub_iff_add_le'.1 (ciSup_le fun z => le_of_forall_pos_le_add fun ε e => ?_)
  obtain ⟨x, u, v⟩ := ((gen φ a (f.image (W.space ⊓ N)) y _ (half_pos e)).and (gen χ b (f.image (W.space ⊓ N)) z _ (half_pos e))).exists
  have r {φ} (l : φ ≤ α) : rk (W.K x φ ⊓ N) = (rk W.space - W.unit * φ.area) * rk N := by
    rw [(On.indep_compl (W.on_K x φ) o).rk_inf, ← w φ l x]; simp [excess_eq_rank_sub_rank_inf₂]
  have k {φ} (l : φ ≤ α) := le_inf (inf_le_inf_right N (W.K_le x φ)) (Lin.Map.image_le_iff.1 (kernel φ l x))
  have i {ψ} (l : ψ ≤ φ ⊔ χ) := inf_le_inf_left (W.space ⊓ N) (f.preimage_mono (anti l x))
  have t := le (φ ⊔ χ) x; have r₀ := r α.zero_le; have r₁ := r (sup_le a b)
  rw [SteinbergRankThree.Including.excess_image_eq_excess_preimage₄ _ _ (F _ x), excess_eq_rank_sub_rank_inf₂ _ (f.preimage _)] at u v t
  rw [W.K_zero, area_zero] at r₀
  rw [W.K_sup, inf_inf_distrib_right, area_sup d] at r₁
  linarith [rk_mono (sup_le_sup (k a) (k b)), rk_mono (le_inf (i le_sup_left) (i le_sup_right)), r a, r b, rk_sup_add_inf (W.K x φ ⊓ N) (W.K x χ ⊓ N),
    rk_sup_add_inf (W.space ⊓ N ⊓ f.preimage (F φ x)) (W.space ⊓ N ⊓ f.preimage (F χ x))]

variable (W U α A pts ε N B f) in
structure Spread : Prop where
  off_N : On W.sitesᶜ N
  off_B : On W.sitesᶜ B
  rank : W.unit * α.area * exc N B ≤ jets U A
  space : f.image (W.space ⊓ N) ≤ spaces U
  kernel {x} : x ∈ pts → f.image (W.space ⊓ N ⊓ (W.K x α ⊔ B)) ≤ kernels U A x
  onto : ∃ y ∈ pts, (1 - ε) * jets U A ≤ exc (f.image (W.space ⊓ N)) (kernels U A y)

variable [IsRich Ω] {v : S.Var}

theorem values_kernels (m : ∀ a, U a ∈ v.frames) (A) : v.Values (kernels U A v.pt) (kernels U A) := by
  unfold kernels
  induction (univ : Finset ι) using Finset.cons_induction with
  | empty => exact v.values_const (Class.bot _)
  | cons a s _ k => simp only [sup_cons]; exact Tracks.sup (v.values_K (m a) _) k

variable (dense : ∃ᶠ x in S.generic, x ∈ pts)
include dense

theorem excess_eq_of_values {X Y : Ω.Sub Unit} {X' Y' c} (a : v.Values X X') (b : v.Values Y Y') (h : ∀ x ∈ pts, exc (X' x) (Y' x) = c) : exc X Y = c :=
  tendsto_nhds_unique_of_frequently_eq (v.tendsto_excess₂ a b) tendsto_const_nhds (dense.mono h)

theorem Spread.into (h : Spread W U α A pts ε N B f) (w : W ∈ v.frames) (m : ∀ a, U a ∈ v.frames) (d : Pairwise fun a b => Disjoint (U a).sites (U b).sites)
    (s : ∀ a, (A a).supp ⊆ S.nhd) (z : ∀ a, A a ≠ 0) (full : ∀ a, ∀ x ∈ pts, exc (U a).space ((U a).K x (A a)) = (U a).unit * (A a).area) (n : v.const N)
    (b : v.const B) (c : v.const f.graph) (p : 0 ≤ ε) (l : ε ≤ 1 / 2) : Into v.const (3 * ε) (v.pad W α) (∏ a, v.pad (U a) (A a)) := by
  obtain ⟨y, mem, onto⟩ := h.onto
  have C := v.const.inf (v.const_space w) n
  have J := jets_pos U z
  replace onto : (1 - ε) * jets U A ≤ exc (f.image (W.space ⊓ N)) (kernels U A v.pt) := onto.trans <| le_of_forall_pos_le_add fun δ q =>
    ge_of_tendsto_of_frequently ((v.tendsto_excess₂ (v.values_const (Class.HasMap.image c C)) (values_kernels m A)).add_const δ) <|
      (dense.and_eventually (eventually_excess_kernels_le (fun a => v.subset (m a)) d s _ y q)).mono fun x h => h.2 fun a => (full a x h.1).trans (full a y mem).symm
  have k := le_inf inf_le_left <| Lin.Map.image_le_iff.1 <| excess_eq_zero₂.1 <| excess_eq_of_values dense (v.values_relImage c (Tracks.inf (v.values_const C)
    (Tracks.sup (v.values_K w α) (v.values_const b)))) (values_kernels m A) fun x m => excess_eq_zero₂.2 (h.kernel m)
  have r : exc (spaces U) (kernels U A v.pt) = jets U A := (excess_kernels_eq_prod d ..).trans <| prod_congr rfl fun a _ =>
    excess_eq_of_values dense (v.values_const (v.const_space (m a))) (v.values_K (m a) _) (full a)
  have e := excess_inf_sup_of_on_compl₂ W.on_space (W.on_K v.pt α) h.off_N h.off_B
  have up := e.trans_le ((mul_le_mul_of_nonneg_right (W.excess_space_le₂ ..) (exc_nonneg ..)).trans h.rank)
  have D := SteinbergRankThree.Including.dist_kernel (W.space ⊓ N) (f.preimage (kernels U A v.pt)) (W.K v.pt α ⊔ B)
  rw [excess_eq_zero₂.2 (k.trans inf_le_right), dist_comm] at D
  rw [SteinbergRankThree.Including.excess_image_eq_excess_preimage₄] at onto
  have low : (1 - ε) * jets U A ≤ exc (W.space ⊓ N) (W.K v.pt α ⊔ B) := by linarith [dist_nonneg.trans D.le]
  have i := into_mul v.rich (v.rich.swaps_iff_le_exchangeable.2 v.field_le_overfield_const) (v.pad W α)
    (Sys.over_sys.2 ⟨n, v.const_le b, pos_of_mul_pos_right (e ▸ low.trans_lt' (mul_pos (by linarith) J)) (exc_nonneg ..)⟩)
  simp only [Variety.Var.pad, Stars.prod_sys d, sys_mul W.on_space (W.on_K v.pt α) h.off_N h.off_B] at i ⊢
  exact (i.trans (into_of_map (ε := ε) (δ := 2 * ε) v.rich (J.trans_eq r.symm) c h.space (by nlinarith)
    (by grw [r, ← low]; nlinarith [mul_nonneg (mul_nonneg p (sub_nonneg.2 l)) J.le]) (by positivity))).mono (by linarith)

end SteinbergForms.Wronskian
