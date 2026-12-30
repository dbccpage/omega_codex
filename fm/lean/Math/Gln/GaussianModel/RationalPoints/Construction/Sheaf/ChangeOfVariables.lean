import Gln.GaussianModel.RationalPoints.Construction.Sheaf.Defs

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub Rules Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι κ : Type} [Finite ι] [Finite κ] {c : Curve L Z}
  {V V' : Vars c} {F G : Axis c} {x v : Axis c → Z → ℝ} {S : Set Site} {ψ : Z → ℝ} {w : ℝ}

theorem sites_nonempty (F : Axis c) : F.sites.Nonempty := by
  by_contra n
  have p := F.width_pos
  have o : On F.sites (F.T (F.width / 2)) := F.on_T subset_rfl
  have i := (On.indep o o (by simp [Set.not_nonempty_iff_eq_empty.1 n])).rk_inf
  have r := F.rk_T (half_le_self p.le)
  rw [max_eq_left (by positivity)] at r
  have : rk (F.T (F.width / 2)) = 1 / 2 := mul_left_cancel₀ p.ne' (by linarith)
  norm_num [this] at i

theorem ne_of_disjoint (d : Disjoint F.sites G.sites) : F ≠ G := fun e => (sites_nonempty F).ne_empty (by simpa [e] using d)

structure IsCopy (F G : Axis c) (g : Equiv.Perm Site) : Prop where
  out : ∃ h, G = F.copy h ∧ ∀ s ∈ F.sites, h s = g s

theorem IsCopy.copy (F : Axis c) (g : Equiv.Perm Site) : IsCopy F (F.copy g) g := ⟨g, rfl, fun _ _ => rfl⟩
theorem IsCopy.self {g : Equiv.Perm Site} (h : ∀ s ∈ F.sites, g s = s) : IsCopy F F g := ⟨1, rfl, fun s m => (h s m).symm⟩

namespace IsCopy
variable {g : Equiv.Perm Site} (h : IsCopy F G g)
include h

theorem width : G.width = F.width := by obtain ⟨k, rfl, -⟩ := h; simp
theorem sites : G.sites = g '' F.sites := by obtain ⟨k, rfl, e⟩ := h; exact (F.copy_sites k).trans (Set.image_congr e)
theorem T (w) : G.T w = perm g (F.T w) := by obtain ⟨k, rfl, e⟩ := h; exact (F.copy_T k).trans (On.congr (F.on_T subset_rfl) e)

theorem K (p : Profile ψ) : G.K ψ = perm g (F.K ψ) := by
  obtain ⟨k, rfl, e⟩ := h; exact (F.copy_K p k).trans (On.congr (F.on_K subset_rfl) e)

theorem Γ (A : L.Sub ι) : G.Γ (perm g A) = perm g (F.Γ A) := by
  obtain ⟨k, rfl, e⟩ := h
  rw [← mul_inv_cancel_left k g, perm_mul k, perm_mul k, F.copy_Γ, F.perm_Γ (g := k⁻¹ * g) fun s m => by simp [← e s m]]

end IsCopy

namespace Vars

theorem countable (V : Vars c) : V.sites.Countable := V.axes.countable_toSet.biUnion fun F _ => F.countable
theorem sites_mono (l : V ≤ V') : V.sites ⊆ V'.sites := Set.iUnion₂_subset fun _ m => V'.sites_subset (l m).1
theorem ambient_le_T (m : F ∈ V.axes) : V.amb ≤ F.T (V.w F) := Finset.inf_le (f := fun F : Axis c => F.T (V.w F)) m
theorem ambient_anti (l : V ≤ V') : V'.amb ≤ V.amb := Finset.le_inf fun _ m => (l m).2 ▸ ambient_le_T (l m).1
theorem on_sites_ambient (V : Vars c) : On V.sites V.amb := Class.finsetInf _ fun F m => F.on_T (V.sites_subset m)

theorem exists_room (V : Vars c) : ∃ η > 0, ∀ F ∈ V.axes, V.w F + η < F.width :=
  (eventually_mem_nhdsWithin.and (p := (· ∈ Set.Ioi (0 : ℝ))) <| V.axes.eventually_all.2 fun _ m =>
    nhdsWithin_le_nhds ((eventually_lt_nhds (sub_pos.2 (V.lt m))).mono fun _ => lt_sub_iff_add_lt'.1)).exists

theorem fits_zero (V : Vars c) : V.Fits 0 := ⟨fun _ => Smooth.zero, fun m => by simpa using V.lt m⟩
theorem Fits.shift (h : V.Fits x) (z : Z) : V.Fits fun F => Z.shift z (x F) := ⟨fun m => (h.smooth m).shift z, fun m => by simpa using h.lt m⟩
theorem Fits.list (h : V.Fits x) (k : ℕ) : V.Fits (Grid.list k x) := h.shift _
theorem Fits.mono (h : V.Fits x) (l : V' ≤ V) : V'.Fits x := ⟨fun m => h.smooth (l m).1, fun m => (l m).2 ▸ h.lt (l m).1⟩
theorem Fits.profile (h : V.Fits x) (m : F ∈ V.axes) : Profile (x F) := (h.smooth m).profile
@[simp] theorem Fits.wide_axes (h : V.Fits x) : h.wide.axes = V.axes := rfl
@[simp] theorem Fits.wide_sites (h : V.Fits x) : h.wide.sites = V.sites := rfl
theorem Fits.wide_w (h : V.Fits x) (m : F ∈ V.axes) : h.wide.w F = V.w F + mass (x F) := by simp [wide, m]

theorem Fits.wide_shift (h : V.Fits x) (z : Z) : (h.shift z).wide = h.wide :=
  ext rfl fun F (m : F ∈ V.axes) => by simp [Fits.wide_w _ m]

theorem Fits.add (h : V.Fits x) (k : h.wide.Fits v) : V.Fits (x + v) := ⟨fun m => (h.smooth m).add (k.smooth m), fun m => by
  simpa [h.wide_w m, (h.profile m).mass_add (k.profile m), add_assoc] using k.lt m⟩

theorem Fits.of_add (h : V.Fits x) (s : ∀ F ∈ V.axes, Smooth (v F)) (k : V.Fits (x + v)) : h.wide.Fits v :=
  ⟨s _, fun {F} (m : F ∈ V.axes) => by simpa [h.wide_w m, (h.profile m).mass_add (s F m).profile, add_assoc] using k.lt m⟩

theorem Fits.wide_add (h : V.Fits x) (k : h.wide.Fits v) : (h.add k).wide = k.wide :=
  ext rfl fun F (m : F ∈ V.axes) => by rw [k.wide_w m, h.wide_w m, Fits.wide_w _ m, Pi.add_apply, (h.profile m).mass_add (k.profile m), add_assoc]

@[simp] theorem New.vars_axes (h : V.New F w) : h.vars.axes = insert F V.axes := rfl
@[simp] theorem New.vars_w (h : V.New F w) : h.vars.w = Function.update V.w F w := rfl
theorem New.vars_sites (h : V.New F w) : h.vars.sites = F.sites ∪ V.sites := by simp [sites]
theorem New.le (h : V.New F w) : V ≤ h.vars := fun _ m => ⟨by simp [m], Function.update_of_ne (ne_of_mem_of_not_mem m h.notMem) ..⟩

theorem New.newVars_ambient (h : V.New F w) : h.vars.amb = F.T w ⊓ V.amb := by
  rw [amb, h.vars_axes, Finset.inf_insert]
  exact congrArg₂ _ (by simp) (Finset.inf_congr rfl fun G m => by rw [(h.le m).2])

theorem new (d : Disjoint V.sites F.sites) (p : 0 < w) (l : w < F.width) : V.New F w :=
  ⟨d, fun m => ne_of_disjoint (d.mono_left (V.sites_subset m)) rfl, p, l⟩

theorem exists_new (V : Vars c) (n : S.Countable) (W : ℝ) : ∃ F : Axis c, Disjoint S F.sites ∧ W < F.width ∧ ∀ w, 0 < w → w < F.width → V.New F w := by
  obtain ⟨F, l, d⟩ := Axis.exists_wide c (n.union V.countable) (W + 1)
  rw [Set.disjoint_union_left] at d
  exact ⟨F, d.1, by linarith, fun _ => new d.2⟩

def one (F : Axis c) (w : ℝ) (p : 0 < w) (l : w < F.width) : Vars c :=
  ⟨{F}, Function.update 0 F w, by simp +contextual, by simp +contextual [p], by simp +contextual [l], by simp +contextual⟩

@[simp] theorem one_axes (p l) : (one F w p l).axes = {F} := rfl
@[simp] theorem one_w (p l) : (one F w p l).w F = w := by simp [one]
@[simp] theorem one_sites (p l) : (one F w p l).sites = F.sites := by simp [sites]
@[simp] theorem one_ambient (p l) : (one F w p l).amb = F.T w := by simp [amb]
theorem one_rat (p l) : (one F w p l).Rat = F.Off := by simp [Rat, Axis.Off]

abbrev only (m : F ∈ V.axes) : Vars c := one F (V.w F) (V.pos m) (V.lt m)

theorem only_le (m : F ∈ V.axes) : only m ≤ V := fun G n => by obtain rfl := Finset.mem_singleton.1 n; simpa

theorem le_union_left (h : Disjoint V.sites V'.sites) : V ≤ V.union V' h := fun F m => by simp [union, m]

theorem le_union_right (h : Disjoint V.sites V'.sites) : V' ≤ V.union V' h := fun F m => by
  have : F ∉ V.axes := fun n => ne_of_disjoint (h.mono (V.sites_subset n) (V'.sites_subset m)) rfl
  simp [union, m, this]

theorem union_sites (h : Disjoint V.sites V'.sites) : (V.union V' h).sites = V.sites ∪ V'.sites := Finset.set_biUnion_union ..

theorem ambient_eq_inf_of_axes_union {W : Vars c} (l : V ≤ W) (l' : V' ≤ W) (e : W.axes = V.axes ∪ V'.axes) : W.amb = V.amb ⊓ V'.amb :=
  le_antisymm (le_inf (ambient_anti l) (ambient_anti l')) <| Finset.le_inf fun F m => by
    rcases Finset.mem_union.1 (e ▸ m) with m | m
    exacts [inf_le_of_left_le ((l m).2 ▸ ambient_le_T m), inf_le_of_right_le ((l' m).2 ▸ ambient_le_T m)]

theorem union_ambient (h : Disjoint V.sites V'.sites) : (V.union V' h).amb = V.amb ⊓ V'.amb := ambient_eq_inf_of_axes_union (le_union_left h) (le_union_right h) rfl

structure Copy (V V' : Vars c) (g : Equiv.Perm Site) (e : Axis c → Axis c) : Prop where
  axes : V'.axes = V.axes.image e
  copy {F : Axis c} : F ∈ V.axes → IsCopy F (e F) g
  w_eq {F : Axis c} : F ∈ V.axes → V'.w (e F) = V.w F

theorem disjoint_copy {g} {e : Axis c → Axis c} (h : ∀ F ∈ V.axes, IsCopy F (e F) g) (m : F ∈ V.axes) (n : G ∈ V.axes) (k : F ≠ G) :
    Disjoint (e F).sites (e G).sites := by
  rw [(h F m).sites, (h G n).sites, Set.disjoint_image_iff g.injective]; exact V.disjoint m n k

theorem injOn_copy {g} {e : Axis c → Axis c} (h : ∀ F ∈ V.axes, IsCopy F (e F) g) : Set.InjOn e V.axes :=
  fun _ m _ n k => by_contra fun d => ne_of_disjoint (disjoint_copy h m n d) k

theorem exists_copy (V : Vars c) {g} {e : Axis c → Axis c} (h : ∀ F ∈ V.axes, IsCopy F (e F) g) : ∃ V', V.Copy V' g e := by
  have k {F} (m : F ∈ V.axes) : ∑ G ∈ V.axes with e G = e F, V.w G = V.w F :=
    Finset.sum_eq_single_of_mem F (by simpa) fun G n d => (d (injOn_copy h (Finset.mem_filter.1 n).1 m (Finset.mem_filter.1 n).2)).elim
  refine ⟨⟨V.axes.image e, fun H => ∑ G ∈ V.axes with e G = H, V.w G, fun m n d => ?_, fun m => ?_, fun m => ?_, fun m => ?_⟩, rfl, h _, k⟩
  · obtain ⟨F, a, rfl⟩ := Finset.mem_image.1 m
    obtain ⟨G, b, rfl⟩ := Finset.mem_image.1 n
    exact disjoint_copy h a b (ne_of_apply_ne e d)
  · obtain ⟨F, a, rfl⟩ := Finset.mem_image.1 m
    exact (V.pos a).trans_eq (k a).symm
  · obtain ⟨F, a, rfl⟩ := Finset.mem_image.1 m
    exact (k a).trans_lt ((h F a).width ▸ V.lt a)
  · exact Finset.sum_eq_zero fun G n => (m (Finset.mem_image.2 ⟨G, Finset.mem_filter.1 n⟩)).elim

theorem copy_self {g : Equiv.Perm Site} (h : ∀ s ∈ V.sites, g s = s) : V.Copy V g id :=
  ⟨by simp, fun m => .self fun s n => h s (V.sites_subset m n), fun _ => rfl⟩

namespace Copy
variable {g : Equiv.Perm Site} {e : Axis c → Axis c} (k : V.Copy V' g e)
include k

theorem mem (m : F ∈ V.axes) : e F ∈ V'.axes := k.axes ▸ Finset.mem_image_of_mem e m
theorem exists_eq (m : G ∈ V'.axes) : ∃ F ∈ V.axes, e F = G := Finset.mem_image.1 (k.axes ▸ m)

theorem sites : V'.sites = g '' V.sites := by
  rw [Vars.sites, k.axes, Finset.set_biUnion_finset_image, Vars.sites, Set.image_iUnion₂]
  exact Set.iUnion₂_congr fun _ m => (k.copy m).sites

theorem amb : V'.amb = perm g V.amb := by
  rw [Vars.amb, k.axes, Finset.inf_image, Vars.amb, Hom.map_finsetInf]
  exact Finset.inf_congr rfl fun F m => by simp [k.w_eq m, (k.copy m).T]

theorem ν (x) : V'.ν x = V.ν (x ∘ e) := by rw [Vars.ν, k.axes, Finset.sum_image (injOn_copy fun _ => k.copy)]; rfl

theorem fits (h : V'.Fits x) : V.Fits (x ∘ e) :=
  ⟨fun m => h.smooth (k.mem m), fun m => by simpa [k.w_eq m, (k.copy m).width] using h.lt (k.mem m)⟩

end Copy
end Vars
end GaussianFoundations.Points.Construction
