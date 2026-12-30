import Gln.GaussianModel.SteinbergForms.Frames.ScalarSections.Defs
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Correction.InvertibleForm

noncomputable section

namespace SteinbergForms.Correction.Carrier
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Lin.Map Maass SteinbergRankThree.Including SteinbergRankThree.Correction Filter Topology Variety Variety.Var
open SteinbergRankThree.Surface.Var (steps)

variable {Ω : Lin} [Tensor Ω] {G : DimGroup} {P : Type} [MulAction G P] {V : Set G} {α β : Cell G} {t t' w u : Width} {ε : ℝ} {a n i : ℕ} {d : Layout a}

section
variable {k : SubField Ω} {F : Set (Frame Ω G P)} {pts : Set P} (C : Carrier k F pts d n V t t' w u)

include C in
theorem step_pos : u.Pos := by simpa [C.width_eq] using (C.T 1 0).width_pos

theorem le_width (e i) : ![w, u] e ≤ (C.T e i).width := C.width_eq e i ▸ le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) C.step_pos.le)

theorem width_apply (e) (l : i ≤ n) (j) : (C.T e i).width j = ![w, u] e j + i * u j := by simp [C.width_eq, l]

theorem apart (i j) : Disjoint (C.T 0 i).sites (C.T 1 j).sites := d.disjoint.mono (C.sites ..) (C.sites ..)

theorem on_K (e i x β) : On (d.R e) ((C.T e i).K x β) := On.mono ((C.T e i).on_K ..) (C.sites e i)

theorem on_space (e i) : On (d.R e) (C.T e i).space := On.mono (C.T e i).on_space (C.sites e i)

theorem fits [Complete Ω] {S : Variety Ω G P} (m : F ⊆ S.frames) {e s} (h : β.Within S.nhd s) (b : S.bound • s ≤ ![w, u] e) (i) : S.Fits (C.T e i) β :=
  ⟨m (C.mem e i), h.1, ((smul_le_smul_of_nonneg_left h.2 S.bound_pos.le).trans b).trans (C.le_width e i)⟩

theorem scalar_space (b) (l : i + d.deg b ≤ n) : (C.ξ b i).image (C.T 0 i).space ≤ (C.T 0 (i + d.deg b)).space := by
  simpa only [Frame.K_zero] using C.scalar_K b C.pt_mem l 0

theorem form_space (b) (l : i < n) : (C.Λ b i).image ((C.T 0 i).space ⊓ (C.T 1 0).space) ≤ (C.T 0 (i + 1)).space ⊓ (C.T 1 (a + 1)).space := by
  simpa only [Frame.K_zero] using C.form_K b C.pt_mem l 0 0

end

variable [Complete Ω] [IsRich Ω] {S : Variety Ω G P} {v : S.Var} (C : Carrier v.const v.frames {v.pt} d n V t t' w u)

section
variable (z : β ≠ 0) (s : β.Within V t') (b : ∀ i, S.Fits (C.T 0 i) β)

def chain : Chain v.const where
  n := n
  R := d.R 0
  T i := (C.T 0 i).space
  K i := (C.T 0 i).K v.pt β
  ρ := (C.T 0 0).unit * β.area
  Scalar e x := ∃ b, d.deg b = e ∧ C.ξ b = x
  q := C.ξ none
  rich := v.rich
  countable := d.countable 0
  pos := mul_pos (C.T 0 0).unit_pos (Cell.area_pos.2 z)
  const_T i := v.const_space (C.mem 0 i)
  kernelCondition₂ i := v.field_le_overfield_const (v.field_K (C.mem 0 i) β)
  on_T := C.on_space 0
  on_K _ := C.on_K ..
  le _ := Frame.K_le ..
  rank _ := by rw [S.exc_K (b _), C.unit_eq]
  scalar_q := ⟨none, rfl, rfl⟩
  const := fun ⟨b, _, e⟩ => e ▸ C.const_scalar b
  on_sites := fun ⟨b, _, e⟩ => e ▸ C.on_scalar b
  mem_T := by rintro _ _ _ _ ⟨b, rfl, rfl⟩ l m; exact C.scalar_space b l (mem_image.2 ⟨_, m, rfl⟩)
  mem_K := by rintro _ _ _ _ ⟨b, rfl, rfl⟩ l m; exact C.scalar_K b rfl l β (mem_image.2 ⟨_, m, rfl⟩)
  comm := by rintro _ _ _ _ _ f ⟨b, rfl, rfl⟩ ⟨c, rfl, rfl⟩ l _; exact congr($(C.comm_scalar b c l) f)
  onto l := by simpa only [show C.pt = _ from C.pt_mem] using C.scalar_onto l s

theorem chain_form (j) : (C.chain z s b).Form (d.R 1) 1 (C.T 1 0).space (C.T 1 (a + 1)).space (C.Λ j) := by
  have key {i f} (l : i < n) {β} (x : f ∈ (C.T 0 i).K v.pt β) (y : f ∈ (C.T 1 0).space) :=
    C.form_K j rfl l β 0 (mem_image.2 ⟨f, ⟨x, (Frame.K_zero ..).ge y⟩, rfl⟩)
  refine ⟨C.const_form j, C.on_form j, fun l x y => Frame.K_le _ _ _ (key l ((Frame.K_zero ..).ge x) y).1,
    fun l x y => Frame.K_le _ _ _ (key l ((Frame.K_zero ..).ge x) y).2, fun l x y => (key l x y).1, ?_⟩
  rintro _ _ _ f ⟨c, rfl, rfl⟩ l _ _
  exact congr($(C.comm_form c j l) f)

variable (sb : β.Within V t) (sa : α.Within V t) (b' : ∀ i, S.Fits (C.T 1 i) α)
include sb sa b'

theorem chain_invertible :
    (C.chain z s b).Invertible (d.R 1) (C.T 1 0).space ((C.T 1 0).K v.pt α) (C.T 1 (a + 1)).space ((C.T 1 (a + 1)).K v.pt α) (C.Λ none) := by
  refine ⟨C.chain_form z s b _, d.countable 1, ⟨d.disjoint, C.on_space .., C.on_K .., C.on_space .., C.on_K ..⟩, Frame.K_le .., Frame.K_le ..,
    by rw [S.exc_K (b' _), S.exc_K (b' _), C.unit_eq 1 (a + 1)], fun l => ?_, fun l => ?_⟩
  · simpa only [Frame.K_zero, chain] using (C.form_K none rfl l 0 α).trans inf_le_right
  · simpa only [show C.pt = _ from C.pt_mem, chain] using C.form_onto l sb sa

include z s b in
theorem into_power {X : Sys Ω} {m : ℕ} (x : X.Over v.const v.field) (h : Into v.const ε (v.pad (C.T 1 (a + 1)) α) X) (e : 4 ^ a * (4 * ε) < 1) (a0 : 0 < a)
    (m0 : 0 < m) (long : m ^ 2 < n) (r : ℕ) (l : a * r + r ≤ n) :
    Into v.const (2 * (r * (5 / m) + 2⁻¹ ^ r)) (v.pad (C.T 0 (a * r)) β) (v.pad (C.T 0 (2 * r)) β * X ^ r) := by
  let c := C.chain z s b
  have inv : c.Invertible .. := C.chain_invertible z s b sb sa b'
  have scalar (j : d.ι) : c.Scalar a (C.ξ j) := ⟨j, rfl, rfl⟩
  have comm : c.Commutes (d.R 1) (C.T 1 0).space (C.Λ none) := fun l r d f _ => congr($(C.comm_copy l r d) f)
  have ⟨_, _, _, _, _⟩ := inv.sites
  obtain ⟨N, A, S₁, c₁, _, _, _, rfl⟩ := X.exists_off c.countable
  obtain ⟨Q, Q', f, q, q', -, zq, _, _, rank, cf, of, le, onto, -, near⟩ := h.exists_spectators (δ := 2⁻¹ / 4 ^ a) v.rich
    (v.rich.swaps_iff_le_exchangeable.2 v.field_le_overfield_const) (Sys.over_sys.2 ⟨v.const_space (C.mem ..), v.field_K (C.mem ..) α,
      by simpa [pad] using h.rank_pos_iff.2 x.pos⟩) x (by rw [lt_div_iff₀ (by positivity)]; linarith) c.countable (inv.countable.union c₁)
    (by sites) ⟨by sites, by sites, by sites, by sites⟩
  obtain ⟨S₂, _, c₂, _⟩ := On.exists_countable of
  obtain ⟨S₃, _, c₃, _⟩ := On.exists_countable (show On c.Rᶜ Q by sites)
  obtain ⟨S₄, _, c₄, _⟩ := On.exists_countable (show On c.Rᶜ Q' by sites)
  have oq : On (c.R ∪ d.R 1)ᶜ Q := by sites
  have sub : d.R 1 ⊆ d.R 1 ∪ (S₁ ∪ S₂ ∪ S₃ ∪ S₄) := Set.subset_union_left
  have eq : sys (N ⊓ Q') A = sys N A * sys Q' ⊥ := sys_inf_of_indep (by sites) (by sites)
  have ν : exc (N ⊓ Q') A = exc N A * rk Q' := by simpa using congrArg Sys.rank eq
  have ⟨cn, fa, pos⟩ := Sys.over_sys.1 (eq ▸ x.mul (Sys.over_const q' zq))
  obtain ⟨S', U, E, F, fills, oe, err, div⟩ := (inv.times oq (by sites) sub (inv.countable.union (((c₁.union c₂).union c₃).union c₄)) (by sites)).exists_letter
    (Chain.Commutes.mono comm sub inf_le_left) (v.const.inf (v.const_space (C.mem ..)) q) cn
    (Class.inf _ (v.field_le_overfield_const (v.field_K (C.mem ..) α)) (le_baseConstantPart q)) (v.field_le_overfield_const fa) cf ⟨by sites, by sites, by sites⟩ le onto
    (by rw [isProduct_inf.excess_tensor_eq (by sites) (by sites), ν, rank]) pos m0 long
  have into := Chain.into_pow_of_letter (c := c) scalar (fun l => (C.spans l).trans_eq (Finset.sup_univ_eq_iSup _)) fills
    (fun j => div (scalar j) ?_) oe ?_ pos a0 r l
  · have drop : Into v.const 0 (sys (N ⊓ Q') A) (sys N A) := eq ▸ (into_mul_const_left q' zq).2 (.refl ..)
    exact (into.trans ((drop.pow r).mul_left _)).mono (by simp)
  · have m : c.Form .. := C.chain_form z s b j
    refine ⟨_, (m.times oq).mono sub le_rfl le_rfl, fun i l => ?_⟩
    have div : (C.Λ none (i + a) * C.ξ j i - steps c.q (i + 1) a * C.Λ j i).image (c.T i ⊓ (C.T 1 0).space) ≤ c.K (i + a + 1) ⊔ _ := C.divides j rfl l sb sa
    have : On (c.R ∪ d.R 1) (C.Λ none (i + a) * C.ξ j i - steps c.q (i + 1) a * C.Λ j i).graph :=
      Class.HasMap.sub (.comp (inv.form.on_sites _) (On.inl (c.on_sites (scalar j) i))) (.comp ((c.form_steps _ (Class.top _) a).on_sites _) (m.on_sites i))
    grw [← inf_assoc, SteinbergRankThree.Correction.image_inf (by sites) (by sites [c.on_T i]), div, Indep.sup_inf (by sites [c.on_K (i + a + 1)]) (by sites)]
    exact sup_le_sup_right inf_le_left _
  have : exc (f.image ((C.T 1 (a + 1)).K v.pt α ⊓ Q)) A ≤ 2⁻¹ / 4 ^ a * exc (N ⊓ Q') A := by
    rw [excess_image_eq_excess_preimage₄, ν, ← rank]
    exact (excess_mono₃ (le_inf (inf_le_inf_right _ (Frame.K_le ..)) inf_le_left) inf_le_right).trans ((excess_le_dist₂ ..).trans near)
  grw [err, this]; field_simp; rfl

end

theorem into_succ (nhd : V ∈ 𝓝 1) (small : V ⊆ S.nhd) (s : α.Within S.nhd t') (b : S.bound • t' ≤ w) (l : i < n) :
    Into v.const 0 (v.pad (C.T 0 i) α) (v.pad (C.T 0 (i + 1)) α) := by
  have q := C.const_scalar none i
  have le β : _ ≤ (C.T 0 (i + 1)).K v.pt β := C.scalar_K none rfl l β
  have rank {β : Cell G} (s : β.Within S.nhd t') : exc (C.T 0 i).space ((C.T 0 i).K v.pt β) = exc (C.T 0 (i + 1)).space ((C.T 0 (i + 1)).K v.pt β) := by
    rw [S.exc_K (C.fits (e := 0) v.subset s b _), S.exc_K (C.fits (e := 0) v.subset s b _), C.unit_eq, C.unit_eq 0 (i + 1)]
  have key {β : Cell G} (s : β.Within V t') g : (C.T 0 i).K v.pt (β.about g) = (C.T 0 i).space ⊓ (C.ξ none i).preimage ((C.T 0 (i + 1)).K v.pt (β.about g)) := by
    have e := excess_le_of_le_sup₂ (C.scalar_onto l s)
    rw [show C.pt = _ from C.pt_mem, ← rank ⟨s.1.trans small, s.2⟩, excess_image_eq_excess_preimage₄, excess_of_ge₂ (Frame.K_le ..), excess_eq_rank_sub_rank_inf₂] at e
    have t := v.const_space (C.mem 0 i); have K := v.field_K (C.mem 0 (i + 1)) β
    have q' : v.field.HasMap (C.ξ none i) := v.const_le q
    rw [← Frame.K_smul, ← v.act_K g (C.mem 0 i), eq_of_le_of_rk_le (le_inf (Frame.K_le ..) (image_le_iff.1 (le β))) (by linarith),
      PHom.map_inf _ (v.const_le t) (q'.preimage K), PHom.map_preimage _ q' K, PHom.onMap_eq_self _ q' (v.act_const g q), v.act_const g t,
      v.act_K g (C.mem ..), Frame.K_smul]
  refine into_sys q (C.scalar_space none l) (rank s) ?_
  rw [zero_mul, dist_le_zero]
  refine (inf_le_inf_left _ (image_le_iff.1 (le α))).antisymm (le_inf inf_le_left ?_)
  obtain ⟨m, φ, g, h, e⟩ := α.exists_sup_about nhd
  conv_rhs => rw [← e, Frame.K_finsetSup]
  refine le_inf inf_le_left (Finset.le_inf fun j m => ?_)
  rw [key ⟨(h j).1, (h j).2.trans s.2⟩, ← e]
  gcongr; exact Finset.le_sup_of_le m le_rfl

end SteinbergForms.Correction.Carrier
