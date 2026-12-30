import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.GenericValues
import Gln.GaussianModel.SteinbergForms.Variety.RationalFrames.RationalityCriterion
import Gln.GaussianModel.SteinbergForms.Variety.Extension.RescaledLimits

noncomputable section
namespace SteinbergForms.Twigs
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι : Type} [MulAction G P] [Fintype ι] {S : Variety Ω G P} {F : S.Ground} {X : Stage G ι}
  {T N : Frame Ω G P} {ψ : Cell G}

theorem about_induction {p : Cell G → Prop} {V : Set G} (v : V ∈ 𝓝 1) (sup : ∀ ψ φ, p ψ → p φ → p (ψ ⊔ φ)) (h : ∀ (ψ : Cell G) g, ψ.supp ⊆ V → p (ψ.about g))
    (ψ) : p ψ := Variety.cell_induction univ_mem v (by simpa using h 0 1 (by simp)) sup (fun ψ g s _ => h ψ g s) ψ

theorem le_D_of_fits {Y} (f : S.Fits T ψ) (d : Disjoint T.sites N.sites) (l : Y ≤ T.space ⊓ N.space) (h : ∀ x E, S.Fits T E → E ≠ 0 → Y ≤ T.D N ψ ⊔ T.K x E) :
    Y ≤ T.D N ψ := by
  refine (Frame.le_D ..).2 ⟨l, fun x A B => ?_⟩
  induction A using about_induction S.nhd_mem with
  | sup A C a c => exact fun i => (le_inf (a (i.mono le_rfl le_sup_left le_rfl)) (c (i.mono le_rfl le_sup_right le_rfl))).trans (Frame.box_sup_left d x A C B).ge
  | h E g s =>
    intro i
    by_cases z : E = 0 ∨ B = 0
    · rcases z with rfl | rfl <;> simpa using l
    obtain ⟨u, k⟩ := (inGraphs_star.2 i).exists_about_le (not_or.1 z).2
    refine (le_inf (h (g • x) E ⟨f.mem, s, (smul_le_smul_of_nonneg_left (by simpa using Cell.peak_mono k) S.bound_pos.le).trans f.wide⟩ (not_or.1 z).1)
      (l.trans inf_le_right)).trans ?_
    rw [sup_inf_assoc_of_le _ (T.D_le_right ..), T.K_smul]; exact sup_le (T.D_le_box _ _ i) le_sup_left

variable (X F) in
structure Stage.Over where
  emb : SitedFieldEmbedding Ω X.Big
  seq : Frame Ω G P → ∀ i, Frame (X.E i) G (X.Z i)
  const : F.const.image emb = X.const
  mem {T : Frame Ω G P} : T ∈ F.frames → ∀ i, seq T i ∈ (X.vars i).frames
  width {T : Frame Ω G P} : T ∈ F.frames → ∀ i, (seq T i).width = T.width
  sites {T : Frame Ω G P} : T ∈ F.frames → ∀ i, (seq T i).sites ⊆ T.sites
  fits {T : Frame Ω G P} {ψ : Cell G} : T ∈ F.frames → S.Fits T ψ → ∀ i, (X.V i).Fits (seq T i) ψ
  space {T : Frame Ω G P} : T ∈ F.frames → emb T.space = ulim X.𝒰 fun i => (seq T i).space
  K {T : Frame Ω G P} : T ∈ F.frames → ∀ x ψ, ∃ y : ∀ i, X.Z i, emb (T.K x ψ) = ulim X.𝒰 fun i => (seq T i).K (y i) ψ
  D {T N : Frame Ω G P} {ψ : Cell G} : T ∈ F.frames → N ∈ F.frames → Disjoint T.sites N.sites → S.Fits T ψ → S.Fits N ψ →
    emb (T.D N ψ) = ulim X.𝒰 fun i => (seq T i).D (seq N i) ψ

namespace Stage.Over
variable (O : X.Over F) {M : Tuple Ω G P ι} (m : ∀ j, M.frame j ∈ F.frames) (n : N ∈ F.frames)

theorem const_iff {κ : Type} [Finite κ] {A : Ω.Sub κ} : X.const (O.emb A) ↔ F.const A :=
  O.const ▸ ⟨fun ⟨_, c, e⟩ => O.emb.toEmb.eq_iff.1 e ▸ c, fun c => ⟨_, c, rfl⟩⟩

include n in
theorem tendsto_unit : Tendsto (fun i => (O.seq N i).unit) X.𝒰 (𝓝 N.unit) := by
  simpa [← O.space n, Frame.rk_space, O.width n, (G.vol_pos N.width_pos).ne'] using (tendsto_rk_ultralimit X.𝒰 fun i => (O.seq N i).space).div_const (G.vol N.width)

@[simps sites width unit] def root : X.Root :=
  ⟨fun i => ⟨fun j => O.seq (M.frame j) i, fun _ _ n => (M.disjoint n).mono (O.sites (m _) i) (O.sites (m _) i)⟩, M.sites, (M.frame · |>.width), M.unit, M.countable,
    fun i => Set.iUnion_mono fun j => O.sites (m j) i, fun i j => O.mem (m j) i, fun i j => O.width (m j) i,
    fun i k _ _ n => (M.disjoint n).mono (O.sites (m _) i) (O.sites (m _) k), M.unit_pos, tendsto_finsetProd _ fun j _ => O.tendsto_unit (m j)⟩

@[simp] theorem root_space : (O.root m).space = O.emb M.space := by simp [Root.space, Tuple.space, O.space (m _), root]

include O in
theorem rooted : X.Rooted := ⟨fun p => have ⟨_, m, w, _⟩ := F.exists_tuple Set.countable_empty p; ⟨O.root m, funext w⟩⟩

def kernel (j : ι) (N : Frame Ω G P) (ψ : Cell G) : X.Big.Sub Unit := ulim X.𝒰 fun i => (O.seq N i).K ((X.vars i).var j).pt ψ

include n

theorem field_kernel (j ψ) : X.field (O.kernel j N ψ) := SubField.uprod_ultralimit (.of_forall fun i => (X.vars i).field_K j (O.mem n i) ψ)

theorem on_kernel (j ψ) : On N.sites (O.kernel j N ψ) := on_ultralimit (.of_forall fun i => On.mono (Frame.on_K ..) (O.sites n i))

theorem kernel_le (j ψ) : O.kernel j N ψ ≤ O.emb N.space := O.space n ▸ ultralimit_mono₄ (by simp)

theorem excess_kernel (j) (f : S.Fits N ψ) : exc (O.emb N.space) (O.kernel j N ψ) = N.unit * ψ.area :=
  O.space n ▸ tendsto_nhds_unique (tendsto_exc_ultralimit ..) (by simpa only [(X.V _).exc_K (O.fits n f _)] using (O.tendsto_unit n).mul_const _)

theorem Γ_kernel {j} (d : Disjoint M.sites N.sites) (f : S.Fits (M.frame j) ψ) (f' : S.Fits N ψ) :
    (O.root m).Γ (O.kernel j N ψ) = O.emb (M.space ⊓ (M.frame j).D N ψ) := by
  have o := On.compl (O.on_kernel n j ψ) d
  have s (i) := (O.sites n i).trans d.subset_compl_left
  have q (i) := On.mono ((O.seq N i).on_K ((X.vars i).var j).pt ψ) (s i)
  have d' := d.mono_left (M.subset_sites j)
  have e := O.D (m j) n d' f f'
  apply le_antisymm
  · obtain ⟨Y, -, h⟩ := O.const ▸ (O.root m).const_Γ o
    have a : Y ≤ M.space := by simpa [← h] using (O.root m).Γ_le o
    have b : Y ≤ N.space := O.emb.toEmb.le_iff.1 (h.trans_le (((O.root m).sections_mono (O.kernel_le n j ψ)).trans
      ((O.root m).Γ_le_const (O.const_iff.2 (F.const_space n)) (by simpa using On.compl N.on_space d))))
    refine h.ge.trans (O.emb.mono (le_inf a (le_D_of_fits f d' (le_inf (a.trans (M.space_le j)) b) fun x E g z => O.emb.toEmb.le_iff.1 (h.trans_le ?_))))
    obtain ⟨y, k⟩ := O.K (m j) x E
    choose V v using fun l => ((eventually_ge_atTop E.area).and (eventually_gt_atTop (G.vol (M.frame l).width))).exists
    rw [Hom.map_sup, e, k, ← ultralimit_sup, ← excess_eq_zero₂]
    have p := prod_nonneg (s := univ) fun l _ => E.area_nonneg.trans (v l).1
    refine le_antisymm ((Stars.le_of_forall_near (fun ε pos => (O.root m).excess_sections_ultralimit_le (e := Fintype.card ι * ε * (M.unit + 1)) o q p ?_) (by fun_prop)).trans_eq
      (by simp [kernel])) (exc_nonneg ..)
    filter_upwards [(O.root m).tendsto_unit.eventually_le_const (lt_add_one M.unit)] with i u
    filter_upwards [(X.vars i).sees_D ((O.root m).mem i) j (O.mem n i) (d.mono ((O.root m).subset i) (O.sites n i)) (O.fits (m j) f i) (O.fits n f' i)
      (O.fits (m j) g i) z (y i) pos (V := V) (by simpa only [Root.width_eq] using! v)] with β h Y c l
    exact (h Y c l).trans (by gcongr)
  rw [Hom.map_inf, ← O.root_space m, e, Root.space, ← ultralimit_inf, kernel, (O.root m).le_sections q]
  intro ε p
  obtain ⟨δ, z, l⟩ := exists_pos_mul_lt p M.unit
  filter_upwards [((O.root m).tendsto_unit.mul_const δ).eventually_le_const l] with i l
  obtain ⟨A, a, k, h⟩ := (X.vars i).thin_knots ((O.root m).tuple i) (fun _ : Unit => s i) (fun _ => ψ) (fun _ => j) z
  simp only [Vars.kernels, knots, univ_unique, sup_singleton] at k h
  refine h.mono fun β h => ⟨_, Class.inf _ ((O.root m).const_tuple i)
    ((X.vars i).const_D (O.mem (m j) i) (O.mem n i) (d'.mono (O.sites (m j) i) (O.sites n i)) (O.fits (m j) f i) (O.fits n f' i)), by simp, ?_⟩
  have := ((O.root m).tuple i).unit_pos
  grw [excess_self₃, Vars.share_le_add _ _ (Root.off a) (Root.off (q i)) (by simp), Vars.share_of_le _ _ _ (by simpa using! inf_le_of_right_le h), k]; linarith

end Stage.Over
end SteinbergForms.Twigs
