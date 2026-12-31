import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Correction.InvertibleForm
import Gln.GaussianModel.SteinbergRankThree.Frames.Inclusions.Basic

noncomputable section

namespace SteinbergRankThree.Surface.Var.Carrier
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Lin.Map Maass Including Correction Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} {V : Set G}
  {ψ α β : Profile G} {w u ε : ℝ} {a n i : ℕ} (C : v.Carrier V ψ w u a n)

theorem fits_root (s : tsupport β ⊆ S.nhd) (b : S.bound * β.peak ≤ w) (l : i ≤ n) : S.Fits (C.T i) β :=
  ⟨v.subset (C.mem i), s, C.width_eq l ▸ le_add_of_le_of_nonneg b (mul_nonneg i.cast_nonneg (C.width_src ▸ C.src.width_pos.le))⟩

variable [IsRich Ω] (small : V ⊆ S.nhd)

section
variable (z : β ≠ 0) (s : tsupport β ⊆ V) (b : S.bound * β.peak ≤ w)

def chain : Chain v.const where
  n := n
  R := C.R
  T i := (C.T i).space
  K i := (C.T i).K v.pt β
  ρ := (C.T 0).unit * β.area
  Scalar := C.Scalar
  q := C.q
  rich := v.rich
  countable := C.countable.mono Set.subset_union_left
  pos := mul_pos (C.T 0).unit_pos (Divisor.area_pos.2 z)
  const_T i := v.const_space (C.mem i)
  kernelCondition₂ i := v.field_le_overfield_const (v.field_K (C.mem i) β)
  on_T i := On.mono (C.T i).on_space (C.sites i)
  on_K i := On.mono ((C.T i).on_K ..) (C.sites i)
  le _ := Frame.K_le ..
  rank l := by rw [S.exc_K (C.fits_root (s.trans small) b l), C.unit_eq l]
  scalar_q := C.scalar_q
  const := C.const_scalar
  on_sites := C.on_scalar
  mem_T x l m := by
    have := C.scalar_K x l 0
    simp only [Frame.K_zero] at this; exact this (mem_image.2 ⟨_, m, rfl⟩)
  mem_K x l m := C.scalar_K x l β (mem_image.2 ⟨_, m, rfl⟩)
  comm x y l := C.comm_scalar x y l _
  onto l := C.q_onto l s (C.fits_root (s.trans small) b l.le)

theorem chain_form {M} (m : C.Form M) : (C.chain small z s b).Form C.R' 1 C.src.space C.leaf.space M := by
  have key {i f} (l : i < n) {β} (x : f ∈ (C.T i).K v.pt β) (y : f ∈ C.src.space) :=
    C.form_K m l β 0 (mem_image.2 ⟨f, ⟨x, (C.src.K_zero _).ge y⟩, rfl⟩)
  exact ⟨C.const_form m, C.on_form m, fun l x y => Frame.K_le _ _ _ (key l ((Frame.K_zero ..).ge x) y).1,
    fun l x y => Frame.K_le _ _ _ (key l ((Frame.K_zero ..).ge x) y).2, fun l x y => (key l x y).1, fun t l x y => C.comm_form t m l _ ⟨x, y⟩⟩

theorem chain_commutes : (C.chain small z s b).Commutes C.R' C.src.space C.Λ :=
  fun {_ g} l r d => C.comm_Λ (Λ' := fun j => (perm g).onMap (C.Λ j)) l r d fun _ => by simp

variable (z' : α ≠ 0) (s' : tsupport α ⊆ V) (b' : S.bound * α.peak ≤ u) (g : InGraphs ψ β α)

omit [IsRich Ω] in
theorem box_le_sup (i) : (C.T i).box C.leaf v.pt β α ≤ (C.T i).K v.pt β ⊔ C.leaf.K v.pt α := sup_le_sup inf_le_left inf_le_right

include g

theorem chain_divisible (j) : (C.chain small z s b).Divisible C.R' a C.src.space C.leaf.space (C.leaf.K v.pt α) C.Λ (C.ξ j) :=
  ⟨_, C.chain_form small z s b (C.form_M j), fun _ l => image_le_iff.2 fun f m =>
    mem_preimage.2 (C.box_le_sup _ (Frame.D_le_box _ _ _ g (C.divides j l f m)))⟩

include s' b'

theorem chain_invertible : (C.chain small z s b).Invertible C.R' C.src.space (C.src.K v.pt α) C.leaf.space (C.leaf.K v.pt α) C.Λ := by
  have f : S.Fits C.src α := ⟨v.subset C.mem_src, s'.trans small, b'.trans C.width_src.ge⟩
  have f' := f.of_width_le (v.subset C.mem_leaf) (by nlinarith [C.width_src, C.width_leaf, C.src.width_pos, a.cast_nonneg (α := ℝ)])
  refine ⟨C.chain_form small z s b C.form_Λ, C.countable.mono Set.subset_union_right, ⟨C.disjoint, On.mono C.src.on_space C.sites_src,
    On.mono (C.src.on_K ..) C.sites_src, On.mono C.leaf.on_space C.sites_leaf, On.mono (C.leaf.on_K ..) C.sites_leaf⟩, Frame.K_le .., Frame.K_le ..,
    by rw [S.exc_K f, S.exc_K f', C.unit_src], fun l => ?_,
    fun l => (C.Λ_onto l s s' (C.fits_root (s.trans small) b l.le) f g).trans (sup_le_sup_left (C.box_le_sup _) _)⟩
  simpa only [Frame.K_zero, chain] using (C.form_K C.form_Λ l 0 α).trans inf_le_right

include small z s b

include z' in
theorem into_leaf (l : a < n) : Into v.const 0 (v.pad (C.T a) β) (v.pad (C.T 1) β * v.pad C.leaf α) := by
  let c := C.chain small z s b
  have h : c.Invertible .. := C.chain_invertible small z s b s' b' g
  have ⟨d, o₁, o₂, o₃, o₄⟩ := h.sites
  have pad := v.over_pad C.mem_src ⟨v.subset C.mem_src, s'.trans small, b'.trans C.width_src.ge⟩ z'
  refine ((into_mul v.rich (v.rich.swaps_iff_le_exchangeable.2 v.field_le_overfield_const) _ pad).trans (δ := 2 * 0) ?_).mono (by simp)
  change Into _ _ (sys (c.T a) (c.K a) * sys _ _) (sys (c.T 1) (c.K 1) * sys _ _)
  rw [sys_mul_of_disjoint d (c.on_T _) (c.on_K _) o₁ o₂, sys_mul_of_disjoint d (c.on_T _) (c.on_K _) o₃ o₄]
  have e₁ := c.excess_chain_eq_mul l.le (On.compl o₁ d) (On.compl o₂ d)
  have e₂ := c.excess_chain_eq_mul (show 1 ≤ n by omega) (On.compl o₃ d) (On.compl o₄ d)
  have st := c.form_steps ∅ (Class.top _) a
  have l' : 0 + a < n := by omega
  refine into_of_lift (Z := c.K (a + 1) ⊔ C.leaf.K v.pt α) v.rich (h.form.const a) (st.const 1) const_core
    (v.const.inf (c.const_T 1) (v.const_space C.mem_leaf)) ?_ (by rw [e₁, e₂, h.rank]) ?_ core_le
    (image_le_iff.2 ((h.kernel l).trans_le inf_le_right)) (add_comm 1 a ▸ st.image_sup_le (show _ ≤ n by omega) (by sites) inf_le_right) ?_
  · rw [e₂, ← h.rank]; exact mul_pos c.pos (Sys.over_sys.1 pad).2.2
  · have := C.finite; have := Fintype.ofFinite C.ι
    have spans : c.T a ≤ Finset.univ.sup fun j => (C.ξ j 0).image (c.T 0) := by
      simpa only [zero_add, Finset.sup_univ_eq_iSup, c, chain] using C.spans l'.le
    have := c.on_T 0; have o j := c.on_sites (C.scalar_ξ j) 0
    grw [spans, isProduct_inf.finsetSup fun j _ => by sites [o j], image_le_iff]
    refine Finset.sup_le fun j _ => image_le_iff.1 ?_
    obtain ⟨M, m, div⟩ : c.Divisible .. := C.chain_divisible small z s b g j
    rw [← Correction.image_inf (by sites [o j]) (by sites), ← image_comp, ← add_sub_cancel (steps c.q 1 a * M 0) (Lin.Map.comp ..)]
    refine (image_add_le ..).trans (sup_le_sup ?_ (le_core (Class.HasMap.image (.sub (.comp (h.form.const a) (c.const (C.scalar_ξ j) 0))
      (.comp (st.const 1) (m.const 0))) (v.const.inf (c.const_T 0) (v.const_space C.mem_src))) (by simpa only [zero_add, mul_eq_comp] using div 0 l')))
    rw [mul_eq_comp, image_comp]; exact image_mono _ (m.image_le (show _ ≤ n by omega) le_rfl)
  have := h.excess_image_eq_mul (A := ⊥) l le_rfl (by sites [c.on_T a]) (by sites)
  rw [sup_bot_eq, sup_bot_eq, c.rank l.le] at this
  rw [this, e₁, h.rank]; simp

theorem into_power {X : Sys Ω} {t : ℕ} (x : X.Over v.const v.field) (h : Into v.const ε (v.pad C.leaf α) X) (e : 4 ^ a * (4 * ε) < 1) (a0 : 0 < a)
    (t0 : 0 < t) (long : t ^ 2 < n) (r : ℕ) (l : a * r + r ≤ n) :
    Into v.const (2 * (r * (5 / t) + 2⁻¹ ^ r)) (v.pad (C.T (a * r)) β) (v.pad (C.T (2 * r)) β * X ^ r) := by
  let c := C.chain small z s b
  have inv : c.Invertible .. := C.chain_invertible small z s b s' b' g
  have ⟨_, _, _, _, _⟩ := inv.sites
  obtain ⟨N, A, S₁, c₁, _, _, _, rfl⟩ := X.exists_off c.countable
  obtain ⟨Q, Q', f, q, q', -, zq, _, _, rank, cf, of, le, onto, -, near⟩ := h.exists_spectators (δ := 2⁻¹ / 4 ^ a) v.rich
    (v.rich.swaps_iff_le_exchangeable.2 v.field_le_overfield_const) (Sys.over_sys.2 ⟨v.const_space C.mem_leaf, v.field_K C.mem_leaf α,
      by simpa [pad] using h.rank_pos_iff.2 x.pos⟩) x (by rw [lt_div_iff₀ (by positivity)]; linarith) c.countable (inv.countable.union c₁)
    (by sites) ⟨by sites, by sites, by sites, by sites⟩
  obtain ⟨S₂, _, c₂, _⟩ := On.exists_countable of
  obtain ⟨S₃, _, c₃, _⟩ := On.exists_countable (show On c.Rᶜ Q by sites)
  obtain ⟨S₄, _, c₄, _⟩ := On.exists_countable (show On c.Rᶜ Q' by sites)
  have oq : On (c.R ∪ C.R')ᶜ Q := by sites
  have sub : C.R' ⊆ C.R' ∪ (S₁ ∪ S₂ ∪ S₃ ∪ S₄) := Set.subset_union_left
  have eq : sys (N ⊓ Q') A = sys N A * sys Q' ⊥ := sys_inf_of_indep (by sites) (by sites)
  have ν : exc (N ⊓ Q') A = exc N A * rk Q' := by simpa using congrArg Sys.rank eq
  have ⟨cn, fa, pos⟩ := Sys.over_sys.1 (eq ▸ x.mul (Sys.over_const q' zq))
  obtain ⟨S', U, E, F, fills, oe, err, div⟩ := (inv.times oq (by sites) sub (inv.countable.union (((c₁.union c₂).union c₃).union c₄)) (by sites)).exists_letter
    (Chain.Commutes.mono (C.chain_commutes small z s b) sub inf_le_left) (v.const.inf (v.const_space C.mem_src) q) cn
    (Class.inf _ (v.field_le_overfield_const (v.field_K C.mem_leaf α)) (le_baseConstantPart q)) (v.field_le_overfield_const fa) cf ⟨by sites, by sites, by sites⟩ le onto
    (by rw [isProduct_inf.excess_tensor_eq (by sites) (by sites), ν, rank]) pos t0 long
  have into := Chain.into_pow_of_letter (c := c) C.scalar_ξ C.spans fills (fun j => div (C.scalar_ξ j) ?_) oe ?_ pos a0 r l
  · have drop : Into v.const 0 (sys (N ⊓ Q') A) (sys N A) := eq ▸ (into_mul_const_left q' zq).2 (.refl ..)
    exact (into.trans ((drop.pow r).mul_left _)).mono (by simp)
  · obtain ⟨M, m, div⟩ : c.Divisible .. := C.chain_divisible small z s b g j
    refine ⟨M, (m.times oq).mono sub le_rfl le_rfl, fun i l => ?_⟩
    have : On (c.R ∪ C.R') (C.Λ (i + a) * C.ξ j i - steps c.q (i + 1) a * M i).graph :=
      Class.HasMap.sub (.comp (inv.form.on_sites _) (On.inl (c.on_sites (C.scalar_ξ j) i))) (.comp ((c.form_steps _ (Class.top _) a).on_sites _) (m.on_sites i))
    grw [← inf_assoc, Correction.image_inf (by sites) (by sites [c.on_T i]), div i l, Indep.sup_inf (by sites [c.on_K (i + a + 1)]) (by sites)]
    exact sup_le_sup_right inf_le_left _
  have : exc (f.image (C.leaf.K v.pt α ⊓ Q)) A ≤ 2⁻¹ / 4 ^ a * exc (N ⊓ Q') A := by
    rw [excess_image_eq_excess_preimage₄, ν, ← rank]
    exact (excess_mono₃ (le_inf (inf_le_inf_right _ (Frame.K_le ..)) inf_le_left) inf_le_right).trans ((excess_le_dist₂ ..).trans near)
  grw [err, this]; field_simp; rfl

end

theorem into_succ (nhd : V ∈ 𝓝 1) (s : tsupport α ⊆ S.nhd) (b : S.bound * α.peak ≤ w) (l : i < n) :
    Into v.const 0 (v.pad (C.T i) α) (v.pad (C.T (i + 1)) α) := by
  have q := C.const_scalar C.scalar_q i
  have le β := C.scalar_K C.scalar_q l β
  have rank {β : Profile G} (s : tsupport β ⊆ S.nhd) (b : S.bound * β.peak ≤ w) :
      exc (C.T i).space ((C.T i).K v.pt β) = exc (C.T (i + 1)).space ((C.T (i + 1)).K v.pt β) := by
    rw [S.exc_K (C.fits_root s b l), S.exc_K (C.fits_root s b l.le), C.unit_eq l, C.unit_eq l.le]
  have key {β : Profile G} (s : tsupport β ⊆ V ∩ S.nhd) (b : S.bound * β.peak ≤ w) g :
      (C.T i).K v.pt (β.about g) = (C.T i).space ⊓ (C.q i).preimage ((C.T (i + 1)).K v.pt (β.about g)) := by
    rw [Set.subset_inter_iff] at s
    have e := excess_le_of_le_sup₂ (C.q_onto l s.1 (C.fits_root s.2 b l.le))
    rw [← rank s.2 b, excess_image_eq_excess_preimage₄, excess_of_ge₂ (Frame.K_le ..), excess_eq_rank_sub_rank_inf₂] at e
    have t := v.const_space (C.mem i); have K := v.field_K (C.mem (i + 1)) β
    have q' : v.field.HasMap (C.q i) := v.const_le q
    rw [← Frame.K_smul, ← v.act_K g (C.mem i), eq_of_le_of_rk_le (le_inf (Frame.K_le ..) (image_le_iff.1 (le β))) (by linarith),
      PHom.map_inf _ (v.const_le t) (q'.preimage K), PHom.map_preimage _ q' K, PHom.onMap_eq_self _ q' (v.act_const g q), v.act_const g t,
      v.act_K g (C.mem _), Frame.K_smul]
  refine into_sys q (by simpa only [Frame.K_zero] using le 0) (rank s b) ?_
  rw [zero_mul, dist_le_zero]
  refine (inf_le_inf_left _ (image_le_iff.1 (le α))).antisymm (le_inf inf_le_left ?_)
  obtain ⟨m, φ, g, h, e⟩ := α.exists_sup_about (inter_mem nhd S.nhd_mem)
  conv_rhs => rw [← e, Frame.K_finsetSup]
  refine le_inf inf_le_left (Finset.le_inf fun j m => ?_)
  rw [key (h j).1 ((mul_le_mul_of_nonneg_left (h j).2 S.bound_pos.le).trans b), ← e]
  gcongr; exact Finset.le_sup_of_le m le_rfl

end SteinbergRankThree.Surface.Var.Carrier
