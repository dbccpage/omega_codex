import Gln.GaussianModel.SteinbergForms.Cycles.KernelPreservingMaps
import Gln.GaussianModel.SteinbergForms.Cycles.SheafLimits

noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset
variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {G : DimGroup} {P P' ι ι' κ : Type} [MulAction G P] [MulAction G P']
  [Fintype ι] [Fintype ι'] [Fintype κ] {S : Variety Ω G P} {S' : Variety Ω' G P'} {F F₁ : S.Ground} {F' : S'.Ground} {τ : Scaling G} {U : Set Site}
  {v v' ε : ℝ} {Y : Sheaf Ω G P ι} {cells : Finset (Cell G)}
set_option linter.unusedSectionVars false

namespace Tuple
variable (T : Tuple Ω G P ι) (f : F.Hom F' τ) (m : ∀ i, T.frame i ∈ F.frames)

@[simps] def map : Tuple Ω' G P' ι := ⟨fun i => f.frame (T.frame i), fun _ _ n => (f.disjoint (m _) (m _)).2 (T.disjoint n)⟩
@[simp] theorem map_sites : (T.map f m).sites = T.sites := by simp [sites, f.sites_eq (m _)]
@[simp] theorem map_space : (T.map f m).space = f.emb T.space := by simp [space, f.emb.map_finsetInf fun i _ => F.const_space (m i), f.map_space (m _)]
theorem map_unit : (T.map f m).unit = T.unit / G.vol τ.scale ^ Fintype.card ι := by
  have := G.vol_pos τ.scale_pos
  rw [eq_div_iff (by positivity)]; simp [unit, ← f.unit_eq (m _), prod_mul_distrib]

theorem _root_.SteinbergForms.Scaling.one_le_max (τ : Scaling G) : 1 ≤ max ‖τ.scale‖ ‖τ.scale⁻¹‖ := (le_total 1 (τ.scale 0)).elim
  (fun h => le_max_of_le_left (h.trans (Width.le_norm ..))) fun h => le_max_of_le_right (((one_le_inv₀ (τ.scale_pos 0)).2 h).trans (Width.le_norm τ.scale⁻¹ 0))

variable {T} in
theorem Within.map (h : T.Within F v) : (T.map f h.mem).Within F' (v * max ‖τ.scale‖ ‖τ.scale⁻¹‖) := ⟨fun i => f.mem (h.mem i), fun i a => by
  have p := (T.frame i).width_pos a; have q := τ.scale_pos a; have w := h.width i a; have r := p.trans_le w.2
  rw [map_frame, f.width_eq (h.mem i), Pi.mul_apply, mul_comm (τ.scale a), mul_inv]
  exact ⟨mul_le_mul w.1 (inv_le_of_inv_le₀ q (le_max_of_le_right (Width.le_norm τ.scale⁻¹ a))) (by positivity) p.le,
    mul_le_mul w.2 (le_max_of_le_left (Width.le_norm ..)) q.le r.le⟩⟩

end Tuple
namespace Sheaf

@[simp] theorem map_toTuple (f : F.Hom F' τ) (m) : (Y.map f m).toTuple = Y.toTuple.map f m := rfl

structure IsOver (Y : Sheaf Ω G P ι) (F : S.Ground) : Prop where
  mem (i) : Y.frame i ∈ F.frames
  fits (i) : S.Fits (Y.frame i) (Y.cell i)
  const : F.const Y.rel

theorem IsBundle.isOver (b : Y.IsBundle F v) : Y.IsOver F := ⟨b.within.mem, b.fits, b.const⟩

section
variable (h : Y.IsOver F) (f : F.Hom F' τ) {M : Tuple Ω G P κ} (m : ∀ k, M.frame k ∈ F.frames) (o : Y.LiesOn M.sitesᶜ) {π : ι → κ}
  (w : ∀ i, S.bound • (Y.cell i).peak ≤ (M.frame (π i)).width) (g : ι → G)
include h m o w

theorem IsOver.const_null : F.const (Y.null M π g) :=
  have a := F.const.inf (Y.const_space h.mem) (M.const_space m)
  F.const.sup (F.const.inf a h.const) (Class.finsetSup _ fun i _ => F.const.inf a
    (F.const_D (F.translate_mem (m _) _) (h.mem i) (o.disjoint _ i) ⟨F.subset (F.translate_mem (m _) _), (h.fits i).small, w i⟩ (h.fits i)))

theorem IsOver.null_map : (Y.map f h.mem).null (M.map f m) π (τ.aut ∘ g) = f.emb (Y.null M π g) := by
  have k (i) := f.map_D_wide (F.translate_mem (m (π i)) (g i)⁻¹) (h.mem i) (o.disjoint _ i) ⟨F.subset (F.translate_mem (m _) _), w i⟩ (h.fits i).toWide
  have a := Y.const_space h.mem; have b := M.const_space m; have c := h.const; have d (i) := (k i).1
  simp (disch := (intros; in_class)) [null, (k _).2, f.frame_translate (m _)]

theorem IsOver.number_map :
    (Y.map f h.mem).number (M.map f m) π (τ.aut ∘ g) = G.vol τ.scale ^ (Fintype.card ι + Fintype.card κ) * Y.number M π g := by
  have a := Y.const_space h.mem; have b := M.const_space m
  rw [number, h.null_map f m o w, map_toTuple, Tuple.map_space, Tuple.map_space, ← f.emb.map_inf a b, f.emb.exc_apply_apply (F.const.inf a b) (h.const_null m o w g),
    Tuple.map_unit, Tuple.map_unit, number, pow_add]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring

end

namespace Splitting
variable (s : Y.Splitting F v ε cells)

theorem off : Y.LiesOn s.M.sitesᶜ := s.apart.mono (Set.compl_subset_compl.2 (Set.subset_union_left.trans s.lies.1))
theorem off' : Y.LiesOn s.M'.sitesᶜ := s.apart.mono (Set.compl_subset_compl.2 (Set.subset_union_right.trans s.lies.1))

def mono (l : F.GroundFieldLe F₁) (k : v ≤ v') : Y.Splitting F₁ v' ε cells :=
  { s with
    within := ⟨s.within.1.mono l.frames k, s.within.2.mono l.frames k⟩
    const := ⟨l.const s.const.1, l.const s.const.2.1, l.const s.const.2.2.1, l.const s.const.2.2.2⟩
    rk_le := s.rk_le.trans (by have := s.M'.unit_pos; have := rk_nonneg s.C'; gcongr) }

@[simps] def move (g : Equiv.Perm Site) : (Y.move g).Splitting F v ε cells where
  M := s.M.move g
  M' := s.M'.move g
  C := perm g s.C
  C' := perm g s.C'
  φ := (perm g : Emb Ω Ω).onMap s.φ
  p := (perm g : Emb Ω Ω).onMap s.p
  sites := g '' s.sites
  apart := Set.image_compl_eq g.bijective ▸ s.apart.move g
  lies := by
    simp only [Tuple.move_sites, ← Set.image_union, ← Set.image_sdiff g.injective, ← Hom.map_graph]
    exact ⟨Set.image_mono s.lies.1, On.image s.lies.2.1 g, On.image s.lies.2.2.1 g, On.image s.lies.2.2.2 g⟩
  within := ⟨s.within.1.move g, s.within.2.move g⟩
  fits i := ⟨(s.fits i).1.move g, (s.fits i).2.move g⟩
  const := by
    simp only [← Hom.map_graph]
    exact ⟨F.const.perm_mem g s.const.1, F.const.perm_mem g s.const.2.1, F.const.perm_mem g s.const.2.2.1, F.const.perm_mem g s.const.2.2.2⟩
  pos := by simpa using s.pos
  rk_le := by simpa using s.rk_le
  onto := by simpa using congr(perm g $s.onto)
  into := by simpa [null_move] using (perm g : Emb Ω Ω).mono s.into
  fixes := by have := s.fixes; rw [← (perm g : Emb Ω Ω).rk_eq (Lin.Map.image ..)] at this; convert this using 2 <;> simp [null_move]
  local_φ i x ψ m a b := by
    simpa using Frame.Leaks.move (fun x => s.local_φ i x ψ m (by simpa using a.move g⁻¹) (by simpa using b.move g⁻¹)) g x
  local_p i x ψ m a b := by
    simpa using Frame.Leaks.move (fun x => s.local_p i x ψ m (by simpa using a.move g⁻¹) (by simpa using b.move g⁻¹)) g x

def reindex (e : ι' ≃ ι) : (Y.reindex e).Splitting F v ε cells :=
  have n (M : Tuple Ω G P ι) : (Y.reindex e).null (M.comap e) id 1 = Y.null M id 1 := by simpa using Y.null_reindex M id 1 e e
  { s with
    M := s.M.comap e
    M' := s.M'.comap e
    apart := ⟨fun _ => s.apart.frame _, s.apart.rel⟩
    lies := by simpa using s.lies
    within := ⟨s.within.1.comap e, s.within.2.comap e⟩
    fits _ := s.fits _
    rk_le := by simpa using s.rk_le
    onto := by simpa using s.onto
    into := by simpa [n] using s.into
    fixes := by simpa [n] using s.fixes
    local_φ i := by simpa using s.local_φ (e i)
    local_p i := by simpa using s.local_p (e i) }

end Splitting
namespace IsBundle
variable (b : Y.IsBundle F v)
include b

theorem mono (l : F.GroundFieldLe F₁) (k : v ≤ v') : Y.IsBundle F₁ v' :=
  ⟨b.within.mono l.frames k, b.fits, l.const b.const, fun ε e c => (b.split ε e c).map (·.mono l k), b.spare⟩

theorem move (s) : (Y.move s).IsBundle F v :=
  ⟨b.within.move s, fun i => (b.fits i).move s, F.const.perm_mem s b.const, fun ε e c => (b.split ε e c).map (·.move s), b.spare⟩

theorem reindex (e : ι' ≃ ι) : (Y.reindex e).IsBundle F v :=
  ⟨b.within.comap e, fun _ => b.fits _, b.const, fun ε p c => (b.split ε p c).map (·.reindex e), fun _ => b.spare _⟩

theorem map (f : F.Hom F' τ) (e : S'.bound = S.bound) (n : ∀ i, (τ.app (Y.cell i)).supp ⊆ S'.nhd) :
    (Y.map f b.within.mem).IsBundle F' (v * max ‖τ.scale‖ ‖τ.scale⁻¹‖) := by
  classical
  have fit {T i} (m : T ∈ F.frames) (h : S.Fits T (Y.cell i)) : S'.Fits (f.frame T) (τ.app (Y.cell i)) :=
    ⟨F'.subset (f.mem m), n i, (f.wide e.le m h.toWide).wide⟩
  refine ⟨b.within.map f, fun i => fit (b.within.mem i) (b.fits i), f.const b.const, fun ε p cells => ?_, fun i a => by
    simpa [Sheaf.map, e, f.width_eq (b.within.mem i), mul_left_comm S.bound, τ.scale_pos a] using b.spare i a⟩
  choose N φ g small eq using fun ψ => (τ⁻¹.app ψ).exists_sup_about
    (inter_mem S.nhd_mem (τ.aut.continuous.tendsto' 1 1 (map_one τ.aut) S'.nhd_mem))
  have t : 0 < G.vol τ.scale ^ Fintype.card ι := pow_pos (G.vol_pos τ.scale_pos) _
  set V := G.vol τ.scale ^ Fintype.card ι with hV
  obtain ⟨δ, d, l₀, l⟩ : ∃ δ > 0, δ ≤ ε / V / V ∧ ∀ ψ ∈ cells, N ψ * δ ≤ min (ε / V) (ε / V / V) :=
    Eventually.exists_gt <| (eventually_le_nhds (by positivity)).and <| (eventually_all_finset _).2 fun ψ _ =>
    ((continuous_const_mul (N ψ : ℝ)).tendsto' 0 0 (mul_zero _)).eventually_le_const (by positivity)
  obtain ⟨s⟩ := b.split δ d (cells.biUnion fun ψ => univ.image (φ ψ))
  have m := s.within.1.mem; have m' := s.within.2.mem
  obtain ⟨c, c', cφ, cp⟩ := s.const
  have cM := s.M.const_space m; have cM' := s.M'.const_space m'; have cY := Y.const_space b.within.mem
  have cn := b.isOver.const_null m s.off (π := id) (fun i => (s.fits i).1.wide) 1
  have cn' := b.isOver.const_null m' s.off' (π := id) (fun i => (s.fits i).2.wide) 1
  have one : τ.aut ∘ (1 : ι → G) = 1 := by ext; simp
  have en := one ▸ b.isOver.null_map f m s.off (π := id) (fun i => (s.fits i).1.wide) 1
  have en' := one ▸ b.isOver.null_map f m' s.off' (π := id) (fun i => (s.fits i).2.wide) 1
  have leak {q : Ω.Map Unit Unit} {Z η i ψ} (cq : F.const q.graph) (cz : F.const Z) (o : On s.M.sitesᶜ Z) (k : q.image (Z ⊓ s.M.space) ≤ s.M'.space)
      (h : ∀ x, ∀ ψ ∈ cells.biUnion fun ψ => univ.image (φ ψ), S.Fits (s.M.frame i) ψ → S.Fits (s.M'.frame i) ψ →
        exc (q.image (Z ⊓ s.M.space ⊓ (s.M.frame i).K x ψ)) ((s.M'.frame i).K x ψ) ≤ η) (r : ψ ∈ cells) (a : S'.Fits (f.frame (s.M.frame i)) ψ)
      (a' : S'.Fits (f.frame (s.M'.frame i)) ψ) :
      (f.frame (s.M.frame i)).Leaks (f.frame (s.M'.frame i)) (f.emb.onMap q) (f.emb Z ⊓ f.emb s.M.space) ψ (N ψ * η) := by
    have z : ψ = univ.sup fun j => (τ.app (φ ψ j)).about (τ.aut (g ψ j)) := by
      have := congr(τ.app $(eq ψ)).symm; rw [← Scaling.mul_app, mul_inv_cancel, Scaling.one_app] at this
      refine this.trans (Cell.ext fun _ _ => by simp)
    have w {T} (m : T ∈ F.frames) (a : S'.Fits (f.frame T) ψ) (j) : S.Fits T (φ ψ j) := ⟨F.subset m, (small ψ j).1.trans Set.inter_subset_left, fun i => by
      have := (a.mono ((le_sup (f := fun j => (τ.app (φ ψ j)).about (τ.aut (g ψ j))) (mem_univ j)).trans z.ge)).wide i
      simpa [e, f.width_eq m, mul_left_comm S.bound, τ.scale_pos i] using this⟩
    obtain ⟨X, ox, ex, cx⟩ := s.M.exists_rest i
    rw [← f.emb.map_inf cz cM]
    suffices (f.emb.onMap q).image (f.emb (Z ⊓ s.M.space)) ≤ (f.frame (s.M'.frame i)).space ∧ ∀ j, (f.frame (s.M.frame i)).Leaks (f.frame (s.M'.frame i))
        (f.emb.onMap q) (f.emb (Z ⊓ s.M.space)) ((τ.app (φ ψ j)).about (τ.aut (g ψ j))) η by
      simpa only [← z, card_univ, Fintype.card_fin] using Frame.Leaks.finsetSup (s := univ) this.1 this.2
    refine ⟨?_, fun j => ?_⟩
    · rw [← f.emb.map_image cq (F.const.inf cz cM), ← f.map_space (m' i)]
      exact f.emb.mono (Class.HasMap.image cq (F.const.inf cz cM)) (F.const_space (m' i)) (k.trans (s.M'.space_le i))
    rw [ex, ← inf_assoc] at h ⊢
    refine (Frame.Leaks.map (fun x => h x _ (by simpa using ⟨ψ, r, j, rfl⟩) (w (m i) a j) (w (m' i) a' j)) f e.le (m i) (m' i) cq
      (F.const.inf cz (cx _ fun j => F.const_space (m j))) (by sites [s.M.subset_sites i]) (w (m i) a j) (w (m' i) a' j).toWide ?_).about _
    rw [τ.supp_app]; exact Set.image_subset_iff.2 fun u k => ((small ψ j).1 k).2
  have u := Y.unit_pos; have u' := s.M'.unit_pos; have r := s.pos
  have hφ : F.const.HasMap s.φ := cφ; have hp : F.const.HasMap s.p := cp
  refine ⟨s.M.map f m, s.M'.map f m', f.emb s.C, f.emb s.C', f.emb.onMap s.φ, f.emb.onMap s.p, s.sites,
    ⟨fun i => (f.sites_eq (b.within.mem i)).trans_subset (s.apart.frame i), Cycle.on_emb _ b.const s.apart.rel⟩, ?_, ⟨s.within.1.map f, s.within.2.map f⟩,
    fun i => ⟨fit (m i) (s.fits i).1, fit (m' i) (s.fits i).2⟩, ?_, by rwa [f.emb.rk_eq c'], ?_, ?_, ?_, ?_, fun i x ψ k a a' => ?_,
    fun i x ψ k a a' => ?_⟩
  · simp only [Tuple.map_sites, f.emb.graph_onMap hφ]
    exact ⟨s.lies.1, Cycle.on_emb _ c s.lies.2.1, Cycle.on_emb _ c' s.lies.2.2.1, Cycle.on_emb _ cφ s.lies.2.2.2⟩
  · rw [f.emb.graph_onMap hφ, f.emb.graph_onMap hp]; exact ⟨f.const c, f.const c', f.const cφ, f.const cp⟩
  · have q : 0 ≤ v := nonneg_of_mul_nonneg_left ((mul_nonneg (rk_nonneg _) s.M.unit_pos.le).trans s.rk_le) (by positivity)
    simp only [Tuple.map_unit, f.emb.rk_eq c, f.emb.rk_eq c', ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (s.rk_le.trans (by gcongr; exact le_mul_of_one_le_right q τ.one_le_max)) t.le
  · simpa (disch := in_class) using congr(f.emb $s.onto)
  · rw [en']; simpa (disch := in_class) using f.emb.mono (hp.image (by in_class)) (by in_class) s.into
  · have z := F.const.inf c cn
    rw [en, ← f.emb.map_inf c cn, ← f.emb.onMap_sub hφ hp, ← f.emb.map_image (hφ.sub hp) z, f.emb.rk_eq ((hφ.sub hp).image z), map_toTuple, Tuple.map_unit,
      Tuple.map_unit, f.emb.rk_eq c']
    grw [s.fixes, l₀]; exact le_of_eq (by ring)
  · rw [Tuple.map_space, Tuple.map_unit, f.emb.rk_eq c']
    refine (leak cφ c (On.mono s.lies.2.1 fun _ h => h.2) (s.onto.trans_le inf_le_right) (s.local_φ i) k a a' x).trans ?_
    rw [← mul_assoc]; grw [(l ψ k).trans (min_le_left ..)]; exact le_of_eq (by ring)
  · rw [map_toTuple, Tuple.map_space, Tuple.map_space, Tuple.map_unit, Tuple.map_unit, f.emb.rk_eq c', inf_right_comm (f.emb s.C), ← f.emb.map_inf c cY]
    have h := s.local_p i; have j := s.into; rw [inf_right_comm s.C] at h j
    refine (leak cp (F.const.inf c cY) (by sites [s.lies.2.1, s.off.space]) (j.trans (inf_le_of_right_le ((null_le ..).trans inf_le_right))) h k a a' x).trans ?_
    rw [← mul_assoc]; grw [(l ψ k).trans (min_le_right ..)]; exact le_of_eq (by ring)

end IsBundle
end Sheaf
end SteinbergForms
