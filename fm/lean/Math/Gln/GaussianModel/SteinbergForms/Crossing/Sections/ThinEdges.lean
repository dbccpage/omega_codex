import Gln.GaussianModel.SteinbergForms.Crossing.Sections.ChainAbsorption
import Gln.GaussianModel.SteinbergForms.Crossing.Sections.ConstantRelations
import Gln.GaussianModel.SteinbergForms.Crossing.Sections.FibreSplitting
import Gln.GaussianModel.SteinbergForms.Crossing.Sections.ThinEdgeRanks
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.TranslatedDiagonals
noncomputable section
namespace SteinbergForms.Sections
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology Filling Cover Lifting
open Cover.Lengths (Reads value Pulls Index probe)
open Filling.Divisor (hodge poles)
variable [SteinbergRankThree.Datum] {G : DimGroup} {K : Lin} [Tensor K] [ValuedField K] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {S : Set Site} {D D' : Filling.Divisor n}
  {α γ : Cell G} {r : ℕ} {e : ℝ}

variable (G Y) in
structure Mapping where
  {Γ P : Type}
  [group : Group Γ]
  [action : MulAction G P]
  {T : Y.Toric Γ}
  {V : Variety K G P}
  [generating : V.Generating]
  [smooth : V.Smooth]
  {var : V.Var}
  φ : Mapped T var
  ergodic : T.Ergodic
  Φ : Width →L[ℝ] Width
  pos : (Φ 1).Pos
  pulls {𝒜} (h : var.IsForms (hyperfilter ℕ) 𝒜) : Pulls φ h ergodic Φ
  framed : Cover.Framed Y V φ.pt
  width_eq (w) : framed.width (Φ w) = w

namespace Mapping
attribute [instance] group action generating smooth
variable (μ : Mapping G Y)

abbrev covering : Covering μ.var Y := { μ with
  hom := ⟨.refl _, id, id, id, by simp, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, by simp⟩
  onto := le_antisymm (fun _ _ X h => ⟨X, h, rfl⟩) fun _ _ _ ⟨_, h, e⟩ => e ▸ h
  frames := by simp
  fits _ := id }

theorem stretch : μ.covering.Stretch (μ.Φ 1) := fun h => ⟨μ.Φ, (μ.pulls h).mono, le_rfl, (μ.pulls h).triv⟩

theorem nonneg {w} (p : 0 ≤ w) : 0 ≤ μ.Φ w := (μ.var.exists_isForms Nat.hyperfilter_le_atTop).elim fun _ h => map_zero μ.Φ ▸ (μ.pulls h).mono p

theorem width_add (w) (a) : μ.framed.width (Divisor.deg (D + poles n (μ.Φ w) + hodge n a)) = μ.framed.width (Divisor.deg (D + hodge n a)) + w := by
  simp [μ.width_eq, add_right_comm]

theorem fits_hodge (h : μ.framed.Fits D α) (a) : μ.framed.Fits (D + hodge n a) α := by
  have le : Divisor.deg D ≤ Divisor.deg (D + hodge n a) := fun _ => by simp [hodge]
  obtain ⟨σ, c, p, e⟩ := μ.framed.diagonal
  exact ⟨fun k => (h.ample k).trans_le (le k), h.small, h.wide.trans (by rw [e, e]; exact fun k => mul_le_mul_of_nonneg_left (le _) (p k).le)⟩

theorem rk_mix {N U : Frame K G μ.P} {A B} (f : μ.framed.Fits D α) (f' : μ.V.Fits N α) (m : U ∈ μ.V.frames) (w : U.width = μ.framed.width (Divisor.deg D))
    (d : Disjoint (Y.sites ∪ U.sites) N.sites) (a : On (Y.sites ∪ U.sites)ᶜ A) (b : On (Y.sites ∪ U.sites)ᶜ B) (g) :
    rk (ends Y D (fun y => N.K (μ.φ.pt y) (α.about g)) A B) = μ.framed.degree * rk (U.space ⊓ A ⊔ U.D N (α.about g) ⊓ B) / U.unit :=
  eq_div_of_mul_eq U.unit_pos.ne' (μ.framed.rk_mix m w f f' d a b g)

variable (S) in
structure Row where
  T : ℕ → Frame K G μ.P
  U : ℕ → Set Site
  countable (r : ℕ) : (U r).Countable
  mem (r : ℕ) : T r ∈ μ.var.frames
  sub (r : ℕ) : (T r).sites ⊆ U r ∧ U r ⊆ U (r + 1) ∧ U r ⊆ S \ Y.sites
  off (r : ℕ) : Disjoint (U r) (T (r + 1)).sites

namespace Row
variable {μ} (ρ : μ.Row S)

abbrev chain : Chain S Y := ⟨(ρ.T · |>.space), ρ.U, (ρ.T · |>.sites), ρ.sub, ρ.off, (ρ.T · |>.on_space)⟩
abbrev space (r : ℕ) := ρ.chain.source (r + 1)
abbrev kernel (r α y) := (ρ.T r).K (μ.φ.pt y) α

theorem apart (r) : Disjoint Y.sites (ρ.U r) := Set.disjoint_sdiff_right.mono_right (ρ.sub r).2.2

theorem reads (r α) : Reads Y (ρ.kernel r α) (value Y (ρ.kernel r α)) ∧ value Y (ρ.kernel r α) = μ.φ.val ((ρ.T r).K μ.var.pt α) :=
  have h := μ.φ.reads_K (ρ.mem r) ((ρ.apart r).mono_right (ρ.sub r).1) α
  ⟨h.value_eq.symm ▸ h, h.value_eq⟩

def corank (D : Filling.Divisor n) (r : ℕ) (α : Cell G) (N : K.Sub Unit) : ℝ := exc (Y.frame D ⊓ (ρ.space r).pow _) (ends Y D (ρ.kernel r α) N (ρ.space r))

theorem corank_eq {U : Frame K G μ.P} {N} (f : μ.framed.Fits D α) (f' : μ.V.Fits (ρ.T r) α) (m : U ∈ μ.V.frames) (w : U.width = μ.framed.width (Divisor.deg D))
    (d : Disjoint (ρ.U r) U.sites) (le : N ≤ ρ.space r) (o : On (ρ.U r) N) (g) :
    ρ.corank D r (α.about g) N = μ.framed.degree * (exc (ρ.space r ⊓ U.space) (N ⊔ U.D (ρ.T r) (α.about g)) / U.unit) := by
  have off := (ρ.apart r).union_left d.symm
  have t := ρ.chain.on_top r
  have k {N} (o : On (ρ.U r) N) := μ.rk_mix f f' m w (off.mono_right (ρ.sub r).1) (On.compl o off) (On.compl t off) g
  have a := k t
  rw [ends, sup_eq_left.2 (inf_le_inf_right _ inf_le_left), sup_eq_left.2 (inf_le_inf_right _ (Frame.D_le_left ..))] at a
  have cut : ρ.space r ⊓ U.space ⊓ (N ⊔ U.D (ρ.T r) (α.about g)) = U.space ⊓ N ⊔ U.D (ρ.T r) (α.about g) ⊓ ρ.space r := by
    rw [inf_assoc, ← inf_sup_assoc_of_le _ (Frame.D_le_left ..), inf_comm, sup_inf_assoc_of_le _ (inf_le_right.trans le)]
  rw [corank, excess_of_ge₂ (sup_le (by gcongr) (inf_le_inf_right _ inf_le_left)), a, k o, excess_eq_rank_sub_rank_inf₂, cut, inf_comm U.space]; ring

def Shrinks (D D' : Filling.Divisor n) (r : ℕ) (α γ : Cell G) (e : ℝ) : Prop := ∀ N ≤ ρ.space r, On (ρ.U r) N →
  ρ.corank D (r + 1) γ (N ⊓ (ρ.T (r + 1)).space ⊔ ρ.space r ⊓ (ρ.T (r + 1)).D (ρ.T r) α) ≤ (ρ.corank D' r α N + e) * ((ρ.T (r + 1)).unit * γ.area)

structure Fits (D r α) : Prop where
  framed : μ.framed.Fits D α
  left : μ.V.Fits (ρ.T r) α
  right : μ.V.Fits (ρ.T (r + 1)) α

theorem thin_shrinks (ample : D.Ample) (f : ρ.Fits D' r α) (w : μ.framed.width (Divisor.deg D') = μ.framed.width (Divisor.deg D) + (ρ.T (r + 1)).width) (g) (pos : 0 < e) :
    ∀ᶠ γ in G.thin, ρ.Shrinks D D' r (α.about g) γ e := by
  have fresh {D : Filling.Divisor n} (h : D.Ample) (r) : ∃ A ∈ μ.V.frames, A.width = μ.framed.width (Divisor.deg D) ∧ Disjoint (ρ.U r) A.sites :=
    have ⟨A, m, w, d⟩ := μ.V.exists_tuple (ι := Unit) (ρ.countable r) fun _ => μ.framed.width_pos h
    ⟨_, m (), w (), d.mono_right (A.subset_sites ())⟩
  obtain ⟨A, m, wA, d⟩ := fresh ample (r + 1)
  obtain ⟨A', m', wA', d'⟩ := fresh f.framed.ample r
  have sub := Set.union_subset (ρ.sub r).2.1 (ρ.sub (r + 1)).1
  filter_upwards [Minors.Modules.thin_edge (ρ.countable r) (ρ.sub r).1 f.left f.right (ρ.off r) m m' (d.mono_left sub) d' (by rw [wA', w, wA]) (ρ.chain.on_top r) g
    (div_pos pos μ.framed.degree_pos), μ.framed.thin_fits ample, μ.V.thin_fits f.right.mem, Cell.thin_ne_zero] with γ h fits fits' zero N le o
  have t := ρ.chain.on_top r
  have hang : N ⊓ (ρ.T (r + 1)).space ⊔ ρ.space r ⊓ (ρ.T (r + 1)).D (ρ.T r) (α.about g) ≤ ρ.space (r + 1) := sup_le (inf_le_inf_right _ le) (inf_le_inf_left _ (Frame.D_le_left ..))
  have := (ρ.sub r).1; have := ρ.off r; have := (ρ.T (r + 1)).on_space
  have oΔ := (ρ.T (r + 1)).on_D (ρ.T r) (α.about g); have oD := A.on_D (ρ.T (r + 1)) γ
  have eq := ρ.corank_eq fits fits' m wA d hang (by sites) 1
  rw [Cell.about_one] at eq
  have p := mul_pos (ρ.T (r + 1)).unit_pos (Cell.area_pos.2 zero)
  have q := μ.framed.degree_pos
  rw [eq, ρ.corank_eq f.framed f.left m' wA' d' le o, ← div_le_iff₀ p, mul_div_assoc, div_div, ← le_div_iff₀' q, add_div, mul_div_cancel_left₀ _ q.ne']
  refine le_trans (div_le_div_of_nonneg_right ?_ (mul_pos A.unit_pos p).le) (sub_le_iff_le_add'.1 ((le_abs_self _).trans (h N o).le))
  rw [show ρ.space (r + 1) ⊓ A.space = ρ.space r ⊓ (A.space ⊓ (ρ.T (r + 1)).space) from (inf_right_comm ..).trans (inf_assoc ..)]
  refine (excess_mono₃ le_rfl ?_).trans (excess_inf_of_le_ranked le_rfl).le
  have c : On (ρ.U r \ (ρ.T r).sites) _ := ρ.chain.on_source r
  have lΔ := And.intro ((ρ.T (r + 1)).D_le_left (ρ.T r) (α.about g)) ((ρ.T (r + 1)).D_le_right (ρ.T r) (α.about g))
  generalize (ρ.T (r + 1)).D (ρ.T r) (α.about g) = Δ at oΔ lΔ
  have x : (N ⊔ Δ ⊔ A.D (ρ.T (r + 1)) γ) ⊓ ρ.space r ≤ N ⊔ (ρ.space r ⊓ Δ ⊔ A.D (ρ.T (r + 1)) γ) := by
    rw [sup_assoc, sup_inf_assoc_of_le _ le]
    refine sup_le_sup_left ?_ _
    change _ ⊓ (ρ.chain.source r ⊓ (ρ.T r).space) ≤ ρ.chain.source r ⊓ (ρ.T r).space ⊓ _ ⊔ _
    rw [← inf_assoc, Indep.sup_inf (On.indep_compl c (by sites)).symm (On.indep_compl c (by sites)).symm, sup_inf_assoc_of_le _ (inf_le_left.trans lΔ.2)]
    exact sup_le_sup (le_inf (le_inf inf_le_right (inf_le_left.trans lΔ.2)) inf_le_left) (inf_le_left.trans inf_le_left)
  grw [← inf_assoc, x, inf_le_right (a := A.space), sup_comm, sup_inf_assoc_of_le _ (sup_le (inf_le_right.trans lΔ.1) (Frame.D_le_right ..)), sup_comm, sup_assoc]

structure Edge (D D' s W) (C : Set G) (ε u : ℝ) (r : ℕ) (α γ : Cell G) : Prop where
  merge : ∃ m : Merging (Sᶜ ∪ ρ.U r) Y D D' s (ρ.T (r + 1)).space (value Y (ρ.kernel (r + 1) γ)) W (ε * u), dist (m.k * ((ρ.T (r + 1)).unit * γ.area)) 1 ≤ ε
  close : ∃ δ, Nat.card (Index Y s) * δ ≤ ε * u * ((ρ.T (r + 1)).unit * γ.area) ∧ ∀ g ∈ C, ∀ x,
    dist ((ρ.T (r + 1)).K x γ ⊓ (ρ.T r).space ⊔ (ρ.T (r + 1)).D (ρ.T r) (Cell.about α g)) ((ρ.T (r + 1)).box (ρ.T r) x γ (Cell.about α g)) ≤ δ
  shrinks : ∀ a ∈ Nets.window (Fin 2) W, ρ.Shrinks (D + hodge n a) (D' + hodge n a) r α γ (ε * u)
  small : ∀ a ∈ Nets.window (Fin 2) W, exc (top Y D (ρ.T (r + 1)).space a) (mixed Y μ.φ.pt _ (ρ.T (r + 1)) γ) ≤
    (rk (Y.frame (D' + hodge n a)) + 1) * ((ρ.T (r + 1)).unit * γ.area)

theorem thin_edge {s W ε u} {C : Set G} (count : Sᶜ.Countable) (sub : Y.sites ⊆ S) (ample : D.Ample) (eq : D' = D + poles n (μ.Φ (ρ.T (r + 1)).width)) (f : ρ.Fits D' r α)
    (mem : ∀ a ∈ Nets.window (Fin 2) W, D' + hodge n a ∈ s) (c : IsCompact C) (p : 0 < ε) (q : 0 < u) : ∀ᶠ γ in G.thin, ρ.Edge D D' s W C ε u r α γ := by
  have pos := mul_pos p q
  have amp (a) : (D + hodge n a).Ample := fun k => (ample k).trans_le (by simp [hodge])
  have off := (ρ.apart (r + 1)).mono_right (ρ.sub _).1
  have d : Disjoint (ρ.T (r + 1)).sites (Y.sites ∪ (Sᶜ ∪ ρ.U r)) := by have := ρ.sub (r + 1); have := ρ.off r; grind
  have d' : Disjoint Y.sites (Sᶜ ∪ ρ.U r) := by have := ρ.apart r; grind
  have small {δ} (p : 0 < δ) (a) : ∀ᶠ γ : Cell G in G.thin, exc (top Y D (ρ.T (r + 1)).space a) (mixed Y μ.φ.pt _ (ρ.T (r + 1)) γ) ≤
      (rk (Y.frame (D' + hodge n a)) + δ) * ((ρ.T (r + 1)).unit * γ.area) := by
    have t := (Continuous.tendsto (f := fun w => μ.framed.degree * G.vol (μ.framed.width (Divisor.deg (D + hodge n a)) + (ρ.T (r + 1)).width + μ.V.bound • w))
      (by fun_prop) 0).comp (Cell.tendsto_peak_thin (G := G))
    rw [smul_zero, add_zero, ← μ.width_add, ← eq, ← μ.framed.rk_frame (μ.fits_hodge f.framed a).ample] at t
    filter_upwards [t.eventually_le_const (lt_add_of_pos_right _ p), μ.framed.thin_fits (amp a), μ.V.thin_fits f.right.mem] with γ h x y
    rw [show μ.framed.width (Divisor.deg (D' + hodge n a)) = _ from eq ▸ μ.width_add _ a] at h
    exact (μ.framed.excess_mixed_mem_volume_interval (μ.framed.algebraic y.mem) off x ⟨μ.V.subset_full y.mem, y.small, y.wide⟩).2.trans (mul_le_mul_of_nonneg_right h (mul_nonneg (Frame.unit_pos _).le γ.area_nonneg))
  obtain ⟨δ, z, le, le', fine⟩ := ((eventually_le_nhds p).and ((eventually_le_nhds pos).and ((Nets.window (Fin 2) W).eventually_all.2 fun a _ =>
    (Continuous.tendsto' (f := fun δ => (rk (Y.frame (D' + hodge n a)) + δ) * (1 + δ)) (by fun_prop) 0 _ (by simp)).eventually_le_const
      (lt_add_of_pos_right (rk (Y.frame (D' + hodge n a))) pos)))).exists_gt
  obtain ⟨𝒜, h⟩ := μ.var.exists_isForms Nat.hyperfilter_le_atTop
  obtain ⟨_, η, merges⟩ := (μ.pulls h).eventually_merges s (amp 0) (ρ.mem (r + 1)) (count.union (ρ.countable r)) d d' z
  obtain ⟨θ, t, tiny⟩ := exists_pos_mul_lt pos (Nat.card (Index Y s))
  filter_upwards [merges, Minors.Modules.thin_close f.left f.right ((ρ.off r).mono_left (ρ.sub r).1).symm t c, (Nets.window (Fin 2) W).eventually_all.2 fun a _ =>
    (ρ.thin_shrinks (amp a) ⟨μ.fits_hodge f.framed a, f.left, f.right⟩ (eq ▸ μ.width_add _ a) 1 pos).and ((small one_pos a).and (small z a))] with γ ⟨k, Δ, size, m, onto⟩ close all
  rw [← (ρ.reads _ γ).2] at m
  refine ⟨⟨⟨k, Δ, { m with rk_le l := by grw [m.rk_le l, le'], exc_le a b := (m.exc_le a b).trans le', le_exc a b _ l := by grw [m.le_exc a b l, le'] },
    ⟨On.mono (Frame.on_space _) (by grind), On.mono ((ρ.reads _ γ).1.on (Frame.countable _) fun _ => Frame.on_K ..) (by grind)⟩, ?_, fun {a} i => ?_⟩, size.le.trans le⟩,
    ⟨_, (mul_assoc ..).ge.trans (mul_le_mul_of_nonneg_right tiny.le (mul_nonneg (Frame.unit_pos _).le γ.area_nonneg)), close⟩, fun a i => by simpa using (all a i).1, (all · · |>.2.1)⟩
  · have o := On.compl (ρ.T (r + 1)).on_space off
    rw [Twigs.image_inf_pow (On.indep_compl (Lengths.on_sites_testObject ..) o) (On.indep_compl (Y.on_frame _) o), image_probe_frame_eq_range, eq, add_right_comm]
    exact (onto _ (Lengths.on_probed ..) ((excess_self₃ _).trans_le η.le)).trans le'
  have size := sub_le_iff_le_add'.1 ((le_abs_self _).trans size.le)
  have := rk_nonneg (Y.frame (D' + hodge n a))
  grw [excess_mono₃ le_rfl (Lin.Map.image_le_iff.1 ((ρ.reads _ γ).1.image_sections s)), (all a i).2.2, mul_left_comm, size, fine a i, Lengths.rk_probed (mem a i)]

end Row
end Mapping
end SteinbergForms.Sections
