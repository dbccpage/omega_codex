import Gln.GaussianModel.Varieties.Descent.SpinStates.FirstSmoothing
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2000
noncomputable section
namespace GaussianVarieties.Descent.Uses
open GaussianCohomology Formula GaussianFoundations.Laurent Filter Topology
open GaussianFoundations (Site)
variable {F F' R κ : Type} [OpField F] [Algebra Qbar F] [OpField F'] [Algebra Qbar F'] [OpField R] [Algebra Qbar R] {S : Blocks} {γ : Germs F R} {γ' : Germs F' R}
  {K : Smoother R S} {Q : Heart.Probes R S.width} {P : Rig Q γ.n K.len} {A : Arm γ K P.mid.v} {Y : κ → Submodule (UltraPower R γ.filter) (UltraPower R γ.filter)}
  {B : Big P (.range A.frame) Y} {a₀ : ℕ} {c : Frame} {W : Problem S (UltraPower R γ.filter) Unit} {w : IsWild γ a₀ c W} {X : Setting γ.emb.toOpHom} {Z : Set Site} {𝒱 : Ultrafilter ℕ}
  {Λ : (ℕ → UltraPower R γ.filter) →+* UltraPower R γ'.filter} {𝒯 : Set (Finset ℕ × F)} (h : Uses B w X) (T : X.Spins B.O Z 𝒱 Λ 𝒯) (d : Disjoint B.O (.range A.frame))
local notation "𝕌" => UltraPower R γ.filter
local notation "𝕍" => UltraPower R γ'.filter

theorem _root_.GaussianVarieties.Descent.smul_eq_of_agree {α : Type} [MulAction Sym α] {x : α} {g k : Sym} (l : Lies Z x) (e : ∀ s ∈ Z, g s = k s) : g • x = k • x :=
  inv_smul_eq_iff.1 ((smul_smul ..).trans (l.fixed fun s m => k.symm_apply_eq.2 (e s m)))

theorem _root_.GaussianVarieties.Descent.agree_on_frame {a : Frame} {g k : Sym} (e : g • a = k • a) : ∀ s ∈ Set.range a, g s = k s := Set.forall_mem_range.2 fun n => congr($e n)
theorem _root_.GaussianVarieties.Descent.fixes_frame {a : Frame} {g : Sym} (e : g • a = a) : ∀ s ∈ Set.range a, g s = s := agree_on_frame (k := 1) e

include d in
theorem _root_.GaussianVarieties.Descent.Big.ring_le [Nonempty S.ι] : A.ring ≤ B.ring := fun _ m =>
  have d := d.mono_left (Set.subset_union_right.trans B.subset)
  ⟨Lies.mono (A.ring_lies m) (Set.union_subset_union_left _ (P.window_subset.trans B.subset)), fun j =>
    sup_le (α := Subring _) (P.mid.actions_keep d j) (fun _ l => keeps_apart ((P.mid.lies_total.apply j).apart l d)) m⟩

include h d

theorem apart (i) : X.Γ i • A.frame ⫫ T.home := (A.frame.lies.image _).apart T.home.lies <| T.off.symm.mono_left <|
  Set.subset_union_of_subset_right (Set.subset_iUnion_of_subset i (Set.image_mono (Set.subset_sdiff.2 ⟨h.sites ▸ Set.subset_union_right, d.symm⟩))) _

theorem spin_eq (i) {x : 𝕌} (l : Lies (.range A.frame) x) : T.spin i x = Λ fun _ => X.Γ i • x := by
  refine .trans (congrArg T.c ?_) ((T.spect _ (Frame.apart_iff.2 ((l.image _).mono (Frame.image_range.subset.trans
    (disjoint_frames.1 (h.apart T d i)).subset_compl_right)))).trans (by rw [T.unit {i}, mul_one]))
  rw [X.P_one, map_smul, h.p_two, ← smul_mul', (commute_lies B.own.2.1 l d).eq, mul_assoc]

variable [Nonempty S.ι] [RamanujanBound.IsHard (lin F)] {C : ℝ} {grid : Finset ℤ} (good : Q.Good S K.len C a₀ grid)
include good

theorem defect_le (i) {E} (u : FormsAsCovers.Hall.IsUnits E) (l : ∀ a b, Lies (.range A.frame) (E a b)) {a : ℕ} (lo : 0 < a) (hi : a + S.width + 1 < K.len) :
    (P.mid.v.var γ.filter).defect E a (‖T.spin i ·‖) ≤ 0 := by
  have : RamanujanBound.IsHard (lin 𝕌) := .map γ.emb.toLin.toEmb
  obtain ⟨U, V, δ, r, pos, tame, zero, lim⟩ := T.tamed i
  have e k : γ.emb.toOpHom (X.p k) = B.v k * B.u k := h.p_eq ▸ B.p_eq k
  simp only [e, h.sites, h.marks] at tame zero lim
  have p := B.inside.part 2
  replace lim {f} (m : f ∈ A.ring) := lim _ (h.mem (Finset.mem_singleton_self i) (B.mem_locals (B.ring_le d m))) (by simp only [← mul_assoc, p.absorb])
    (by rw [← mul_assoc, p.inv ((B.ring_le d m).2 none _ p.top)])
  refine le_of_le_of_eq (le_of_tendsto_of_tendsto ((tendsto_finsetSum _ fun _ _ => lim (A.ops_mem (.inr ⟨_, rfl⟩))).sub
    (((lim (Var.koszul_mem A.ops_mem fun a b => le_sup_right (α := Subring _) (l a b))).const_mul _).const_mul _)) (zero.const_mul C) (tame.mono fun n t => ?_)) (mul_zero C)
  have := mul_le_mul_of_nonneg_left (B.inside.defect_le good.regularises good.pos u
    (lies_pi.2 fun a => lies_pi.2 fun b => (l a b).mono (Set.subset_sdiff.2 ⟨Set.subset_union_right, d.symm.mono_right B.subset⟩)) lo hi t) (pos n)
  simp only [Var.defect, ← Finset.mul_sum] at this ⊢
  linarith

set_option maxHeartbeats 800000 in
theorem exists_state (E : Extension γ γ') (const : ∀ x, Λ (fun _ => x) = E.ι x) (sub : .range A.frame ⊆ Z) (rat : ∀ i, ∃ z, letI H := A.head ⊓ (A.m.var _).deg K.centre
      (∀ x ∈ A.ring, x ∈ H → T.spin i x ∈ 𝕍 ∙ γ'.emb z) ∧ ∀ g ∈ A.ring, (∀ x ∈ H, x * g = 0) → γ'.emb z * T.spin i g = 0) :
    ∃ M : State A E, M.home = T.home ∧ ∀ {i} {g π : Sym}, g • T.home = T.home → π • T.home = T.home → π • X.Γ i • A.frame = g • A.frame →
      ∀ x ∈ A.ring, g • M.α i x = π • T.spin i x := by
  have off := T.off.mono_right (sub.trans Set.subset_union_left)
  have ap := disjoint_frames.2 off
  choose π fix eq using fun i => Frame.exists_perm₁ (h.apart T d i) ap.symm
  have inner {D x} (l : Lies (P.mid.v.sites ∪ D) x) : Lies (B.O ∪ D) (B.v 2 * x * B.u 2) := (lying 𝕌 _).mul_mem (mul_mem (B.own.2.1.mono Set.subset_union_left)
    (l.mono (Set.union_subset_union_left _ (P.window_subset.trans B.subset)))) (B.own.1.mono Set.subset_union_left)
  have moved {i D} {x : 𝕌} {g π : Sym} (f : π • T.home = T.home) (e : π • X.Γ i • A.frame = g • A.frame) (s : D ⊆ .range A.frame) (l : Lies (B.O ∪ D) x) :
      Lies (X.Γ i '' B.O ∪ g '' D) (π • X.Γ i • x) := ((l.image _).image _).mono <| by
    rintro _ ⟨_, ⟨y, m | m, rfl⟩, rfl⟩
    exacts [.inl ⟨y, m, (fixes_frame f _ (T.own i ⟨y, m, rfl⟩)).symm⟩, .inr ⟨y, m, (agree_on_frame ((mul_smul ..).trans e) y (s m)).symm⟩]
  let α i : 𝕌 →+ 𝕍 := (DistribSMul.toAddMonoidHom 𝕍 (π i)).comp (T.spin i)
  have ea i x : α i x = π i • T.spin i x := rfl
  have hom i : HomOn A.ring (α i) := ⟨by rw [ea, (h.hom T i).1, smul_one], fun a b => by rw [ea, (h.hom T i).2 (B.ring_le d a) (B.ring_le d b), smul_mul']; rfl⟩
  have spect i {x} (l : Lies (.range A.frame) x) : α i x = E.ι x := by
    rw [ea, h.spin_eq T d i l, const, ← map_smul, smul_smul, l.fixed (fixes_frame ((mul_smul ..).trans (eq i)))]
  have lies i {D x} (s : D ⊆ .range A.frame) (l : Lies (P.mid.v.sites ∪ D) x) : Lies (.range T.home ∪ D) (α i x) := by
    rw [show α i x = _ from (T.smul (fix i) _).1]
    exact (T.home.lies.mono Set.subset_union_left).of₂ ((moved (g := 1) (fix i) (eq i) s (inner l)).mono (Set.union_subset_union (T.own i) (by simp))) fun g a b => by
      rw [(T.smul a _).1, b]
  have exact i (a : ℤ) (lo : 1 ≤ a) (hi : a + S.width < K.high) : ((P.mid.v.var γ.filter).map (α i)).Exact ⊤ a := by
    lift a to ℕ using by omega
    obtain ⟨U, u, l⟩ := exists_units 𝕌 (Finset (Fin (S.width + 1))) A.frame
    have valid := (hom i).valid P.mid.v.valid A.ops_mem
    have := Var.homology_eq (a := a) (T := .range T.home) valid (u.map E.ι.toRingHom) (lies_pi.2 fun a => lies_pi.2 fun b => (E.ι.lies_iff.2 (l a b)).mono off.subset_compl_left)
      (by rw [Var.ops_map]; exact Set.image_subset_iff.2 fun o m => by simpa using lies i (Set.empty_subset _) (by simpa using P.mid.v.lies_ops o m)) lies_top lies_bot
      fun _ => mem_keeping.2 (by simp)
    simp only [img_top, img_bot, relDim_bot, realDim_span_singleton] at this
    simp only [Var.exact_iff valid (X := ⊤) fun _ _ => id, top_inf_eq]
    refine (this.trans ?_).trans_le (h.defect_le T d good i u l (a := a) (by omega) (by unfold Smoother.len; omega))
    have k : ((P.mid.v.var γ.filter).map (α i)).koszul (fun a b => E.ι.toRingHom (U a b)) a = α i ((P.mid.v.var γ.filter).koszul U a) := by
      simp only [Var.koszul, map_sum]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
      have x := A.ops_mem (.inr ⟨a + s.card, rfl⟩)
      have y := kosMat_mem _ (fun j => A.ops_mem (.inl ⟨j, rfl⟩)) s t
      rw [(hom i).2 (le_sup_right (α := Subring _) (l s t)) (mul_mem x y), (hom i).2 x y, spect i (l s t)]
      simp only [kosMat, Matrix.of_apply, map_sum, apply_ite (α i), map_zsmul, map_zero]; rfl
    rw [Var.defect, k]; simp [Var.defect, ea]
  refine ⟨⟨T.home, ap, α, hom, spect, lies, fun {i j g} n f e a ma b mb => ?_, exact, fun i => ?_⟩, rfl, fun {i g ρ} a b e x m => ?_⟩
  · have f' : (g * π j) • T.home = T.home := by rw [mul_smul, fix, f]
    rw [ea j, smul_smul, show α i a = _ from (T.smul (fix i) _).1, show (g * π j) • T.spin j b = _ from (T.smul f' _).1]
    refine T.hom.commute ((T.smul (fix i) _).2 (h.mem_ring T (B.ring_le d ma))) ((T.smul f' _).2 (h.mem_ring T (B.ring_le d mb)))
      (commute_lies (moved (g := 1) (fix i) (eq i) subset_rfl (inner (A.ring_lies ma))) (moved (g := g) f' (by rw [mul_smul, eq]) subset_rfl (inner (A.ring_lies mb))) ?_)
    have s := Set.subset_union_left.trans h.subset
    rw [Frame.image_range, Frame.image_range, one_smul]
    exact .union_left (.union_right ((X.apart n).mono (Set.image_mono s) (Set.image_mono s)) ((disjoint_frames.1 (f ▸ ap.smul g)).mono_left (T.own i)))
      (.union_right (off.symm.mono_right (T.own j)) (disjoint_frames.1 e.symm))
  · obtain ⟨z, im, ker⟩ := rat i
    replace ker g (m : g ∈ A.ring) (k : ∀ x ∈ A.head ⊓ (A.m.var _).deg K.centre, x * g = 0) : π i • γ'.emb z * α i g = 0 := by rw [ea, ← smul_mul', ker g m k, smul_zero]
    let s : Slot A E := ⟨1, .range T.home, α i, hom i, fun l => (spect i l).trans (one_smul ..).symm, by simpa using @lies i⟩
    have deg : along E.ι.toRingHom ((A.m.var γ.filter).deg K.centre) = (s.var A.m).deg K.centre :=
      along_span.trans (congrArg (𝕍 ∙ ·) (spect i ((A.m.lies_ops _ (.inr ⟨_, rfl⟩)).mono (A.m_sites ▸ zone_subset))).symm)
    refine ⟨F' ∙ π i • z, inferInstance, ?_⟩
    rw [along_span, OpHom.coe_toRingHom, map_smul]
    refine le_antisymm ((Submodule.span_singleton_le_iff_mem ..).2 ⟨A.mem_main (hom i) le_rfl ker, A.mem_along (spect i) (lies_span (A.m_sites ▸ A.m.lies_ops _ (.inr ⟨_, rfl⟩))) ker⟩) ?_
    rw [deg]
    exact s.head_le (by simpa [s] using off) ⟨inferInstance, lies_top, fun _ _ => id, exact i⟩ fun x a b => by rw [← copy_span, mem_copy]; exact (inv_smul_smul (π i) (T.spin i x)).symm ▸ im x a b
  have f : (g * π i) • T.home = T.home := by rw [mul_smul, fix, a]
  rw [ea, smul_smul]
  refine (T.smul f _).1.trans (.trans (congrArg _ (smul_eq_of_agree ((inner (A.ring_lies m)).image _) ?_)) (T.smul b _).1.symm)
  rw [Set.image_union, Frame.image_range]
  exact fun s m => m.elim (fun m => agree_on_frame (f.trans b.symm) s (T.own i m)) (agree_on_frame (by rw [mul_smul, eq, e]) s)
end GaussianVarieties.Descent.Uses
