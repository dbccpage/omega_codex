import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ExactLattices.LatticeQuotient
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ExactLattices.RealRows

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost)
open scoped ENNReal
open scoped NNReal
variable {P V : Type} [Divisors P] {d K : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} [AddCommGroup V] {n s η : ℝ}

theorem koszulHomologyLength_subquotient_shift {G B 𝒮 F V : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike 𝒮 B] [AddSubgroupClass 𝒮 B] {𝒜 : G → 𝒮} [GradedRing 𝒜] [OpField F] [AddCommGroup V]
    [Module Fᵐᵒᵖ V] {φ : B →+* Module.End Fᵐᵒᵖ V} {A : Sub 𝒜 φ} (𝔸 : Axes 𝒜 d) (fin : A.IsFinite) (C D β) :
    Ranks.koszulHomologyLength₃ 𝔸 ((Inner.shift A β).sp (Inner.shift C β)) D = Ranks.koszulHomologyLength₃ 𝔸 (A.sp C) (D + β) := by
  rw [← ENNReal.ofReal_eq_ofReal_iff Ranks.koszulHomologyLength_nonneg₂ Ranks.koszulHomologyLength_nonneg₂, Hodge.koszulHomologyLength_eq_sum_homology, Hodge.koszulHomologyLength_eq_sum_homology]
  simp only [Inner.homology_subquotient_eq_mod fin, Inner.homology_subquotient_eq_mod (A := Inner.shift A β) fun _ => fin _, Compare.homol_mod, Inner.shift_row, add_right_comm _ _ β, sub_add_eq_add_sub _ _ β]

section
variable {F : Type} [OpField F] [Module Fᵐᵒᵖ V] {Y : X.Over} {φ : Y.all.Alg H →+* Module.End Fᵐᵒᵖ V} (A R J : Sub (Y.all.deg H) φ) {v : Deg H} (am : IsAmple (Y.all.rich H) v)

structure IsNearlyRegularMod (n s η : ℝ) : Prop where
  finite : A.IsFinite
  defectLeAndLengthLe : ∀ t ∈ Set.Icc (1 / 2) n, ∀ Z ∈ [R, R ⊔ J], Ranks.koszulHomologyLength₃ am.axes (A.sp Z) (t • v) ≤ η ∧ len ((A.sp Z).obj (t • v)) ≤ s
  later : ∀ t ∈ Set.Icc (1 / 2) n, Inner.Lies η (J.row (t • v)) (R.row (t • v))

theorem cast_mem {t : ℕ} (lo : 1 ≤ t) (hi : t ≤ n) : (t : ℝ) ∈ Set.Icc (1 / 2) n := ⟨le_trans (by norm_num) (Nat.one_le_cast.2 lo), hi⟩

variable (v) in
def IsDense (n ξ η : ℝ) : Prop := ∀ ⦃s t : ℝ⦄, 16⁻¹ ≤ s → t ∈ Set.Icc s (s + ξ) → t ≤ n →
  Inner.Lies η (A.row (t • v)) (A.row (s • v) ⊔ R.row (t • v)) ∧ Inner.Lies η (A.row (s • v) ⊓ R.row (t • v)) (R.row (s • v))

variable {A R J} in
theorem exists_divide (fin : A.IsFinite) {Z} (e : Z = R ⊔ J) : ∃ f : A.sp R ⟶ A.sp Z, ∀ ⦃n s η⦄, IsNearlyRegularMod A R J am n s η → ∀ t : ℕ, 1 ≤ t → t ≤ n →
    (isoError (f.app (t • v)) ≤ η ∧ len ((A.sp R).obj (t • v)) ≤ s) ∧ len ((A.sp Z).obj (t • v)) ≤ s ∧ Ranks.koszulHomologyLength₃ am.axes (A.sp Z) (t • v) ≤ η := by
  subst e
  obtain ⟨f, rank⟩ := fin.exists_hom (u := .id) (C := R) (C' := R ⊔ J) fin (fun _ _ => rfl) (fun _ => (Submodule.map_id _).le) fun _ => (Submodule.map_id _).trans_le le_sup_left
  refine ⟨f, fun n s η h t lo hi => ?_⟩
  have m := cast_mem lo hi
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  refine ⟨⟨?_, (h.defectLeAndLengthLe t m _ (.head _)).2⟩, (h.defectLeAndLengthLe t m _ (.tail _ (.head _))).symm⟩
  rw [isoError_eq, rank, fin.len_sp_obj_eq_toReal, fin.len_sp_obj_eq_toReal, Submodule.map_id]
  exact (by intros; linarith : ∀ p q : ℝ, p ≤ 0 + q + (0 + η + 0) → p + q - 2 * q ≤ η) _ _
    (Inner.Lies.refl.between (fin ((t : ℝ) • v)) ((Inner.Lies.refl.sup (h.later t m)).trans (.of_le (sup_idem _).le)))
end

structure AreRows (C : Inner.Cover X) (a : ℝ) (α : Deg C.H) (A R J : Sub (C.Y.all.deg C.H) C.φ) : Prop where
  finite : A.IsFinite
  top {D : Deg C.H} : Cvx (D + α) → A.row D = C.Γ.row (D + α)
  bot (D : Deg C.H) : R.row D = C.Rel.row (D + α + a • C.e)
  rel (D : Deg C.H) : J.row D = C.Rel.row (D + α)

variable (X K) in
theorem exists_eventually_isNearlyRegularMod [NeZero d] : ∃ Λ > 0, ∃ s, ∀ {ι : Type} {𝒰 : Ultrafilter ι} {C : ι → Inner.Cover X} {δ a x n : ℝ} {v u α α₀} {A R J : ∀ _ : ι, _} (r : Fine.IsAimed 𝒰 C δ x v u α α₀),
    Inner.IsInner K δ a 𝒰 C → (∀ i, AreRows (C i) a (α i) (A i) (R i) (J i)) → 1 ≤ n → n + 2 + Inner.room d 1 ≤ K → 4 * (K * x) ≤ a →
    ∀ᶠ i in 𝒰, IsNearlyRegularMod (A i) (R i) (J i) (r.ample i) n s (Λ * δ) := by
  obtain ⟨⟨Λ, Λ0, s, flaws⟩, Λ', pos, later⟩ := And.intro (Fine.exists_flaws K X) (Fine.exists_eventually_rank_row_le K X)
  refine ⟨Λ + Λ', by positivity, s, fun {_ _ C δ a x n v u α α₀ A R J} r inner rows one long narrow => ?_⟩
  obtain ⟨⟨δ0, _⟩, _, _⟩ := And.intro (And.intro inner.pos inner.nonneg) (And.intro r.pos ((Inner.room d 1).cast_nonneg (α := ℝ)))
  filter_upwards [r.dom, flaws r inner one (by linarith) narrow, later (n := n) r inner (by linarith) (by nlinarith)] with i dom flaws later
  have h := rows i
  refine ⟨h.1, fun t m => ?_, fun t m => h.bot _ ▸ h.rel _ ▸ (Inner.Lies.mk (by positivity) (later ⟨t, le_trans (by norm_num) m.1, m.2⟩)).mono (by nlinarith only [Λ0, δ0])⟩
  have cv := cvx (r.ample i)
  have x : Cvx (t • v i + α i) := (In.mono dom.1 cv (by linarith [m.1, r.small])).1
  have key {Z Z' : Sub ((C i).Y.all.deg (C i).H) (C i).φ} (e : ∀ D, Z.row D = Z'.row (D + α i)) (mem : (C i).Γ.sp Z' ∈ [(C i).inner a, (C i).quot a]) :
      Ranks.koszulHomologyLength₃ (r.ample i).axes ((A i).sp Z) (t • v i) ≤ (Λ + Λ') * δ ∧ len (((A i).sp Z).obj (t • v i)) ≤ s := by
    rw [h.1.len_sp_obj_eq_toReal, h.top x, e, ← (C i).finite.len_sp_obj_eq_toReal, koszulHomologyLength_congr_rows (A := Inner.shift (C i).Γ (α i)) (C := Inner.shift Z' (α i)) _ (fun _ => (C i).finite _) h.1 fun k _ =>
      ⟨h.top (by rw [IsAmple.axes_h]; exact (x.add (cv.smul k.cast_nonneg)).congr), congrArg _ (e _)⟩, koszulHomologyLength_subquotient_shift _ (C i).finite]
    exact (flaws t m ((C i).Γ.sp Z') mem).imp_left (·.trans (by nlinarith only [pos, δ0]))
  exact List.forall_mem_cons.2 ⟨key (Z' := Inner.shift (C i).Rel (a • (C i).e)) h.bot (.head _), List.forall_mem_singleton.2
    (key (Z' := Inner.shift (C i).Rel (a • (C i).e) ⊔ (C i).Rel) (fun D => congrArg₂ (· ⊔ ·) (h.bot D) (h.rel D)) (.tail _ (.head _)))⟩

variable (X K) in
theorem exists_dense : ∃ Λ > 0, ∀ {ι : Type} {𝒰 : Ultrafilter ι} {C : ι → Inner.Cover X} {δ a x n ξ : ℝ} {v u α α₀} {A R J : ∀ _ : ι, _}, Inner.IsInner K δ a 𝒰 C →
    Fine.IsAimed 𝒰 C δ x v u α α₀ → (∀ i, AreRows (C i) a (α i) (A i) (R i) (J i)) → n + 3 ≤ K → (n + 2) * x ≤ a / 4 → ξ ∈ Set.Icc 0 δ → (∀ i, 0 ≤ (v i).1) →
    Inner.Slight 𝒰 C (fun i => ξ • ((v i).1 - (C i).q.1) - x • (C i).e.1) →
    (∀ i D, (C i).InNefDegreeRange 0 K D → Rk ((C i).Γ.row D ⊓ (C i).Rel.row (D + ξ • (C i).q)) ((C i).Rel.row D) ≤ .ofReal δ) → ∀ᶠ i in 𝒰, IsDense (A i) (R i) (v i) n ξ (Λ * δ) :=
  (Fine.exists_dense K X).imp fun _ => .imp_right fun k _ _ _ _ _ _ _ _ v _ α _ _ _ _ inner r rows long narrow m up under thin => by
    filter_upwards [r.dom, k inner r long narrow m up under (.of_forall fun i D w => ⟨inner.pos.le, thin i D w⟩)] with i dom k s t lo m hi
    have x {t : ℝ} (l : 16⁻¹ ≤ t) : Cvx (t • v i + α i) := (In.mono dom.1 (cvx (r.ample i)) (by linarith [r.small])).1
    rw [(rows i).top (x lo), (rows i).top (x (lo.trans m.1)), (rows i).bot, (rows i).bot]; exact k lo m hi

namespace Turning
variable {ρ : P → P} {C : Robustness.Whole.Charts X} (e : Turning X C.model H ρ) (𝕋 : Summit.Near.EvenSiteBaseChange X.self)
  [Module 𝕋.base.Cᵐᵒᵖ V] {y : X.self.Fn →+* Module.End 𝕋.base.Cᵐᵒᵖ V} {A R J : Join.Lattice H y} {p : Deg H}
  {am' : IsAmple (X.self.all.rich H) (e.deg p)} {δ : ℝ≥0} (h : IsNearlyRegularMod A R J am' n s η)

theorem row_mono (A : Join.Lattice H y) {a b : Deg H} (l : a.1 ≤ b.1) : A.row a ≤ A.row b := fun v m => by
  have := A.stable (of_mem (b - a) 1) m
  rwa [Submodule.mem_comap, RingHom.comp_apply, RingHom.comp_apply, value_of (X.self.all.one (D := (b - a).1) (sub_nonneg.2 l)), map_one, map_one] at this

include h

theorem isRegular [NeZero d] (am) {r : ℕ} {ξ η'} (dense : IsDense A R (e.deg p) n ξ η') (up : 0 ≤ (e.deg p).1) (pos : 0 ≤ η) (l : Hodge.flawCostConstant d (d + 1) * η ≤ δ) (l' : η' ≤ δ)
    (long : (r + ((d + 2) * (d + 1 + 2) + (d + 1)) : ℕ) ≤ n) : (e.side A R).IsRegular (Values.slowCopier 𝕋 C) (p := p) am r ξ s δ := by
  have le {k : ℕ} (l : k ≤ (d + 2) * (d + 1 + 2) + (d + 1)) : r + k ≤ n := le_trans (mod_cast Nat.add_le_add_left l r) long
  refine ⟨fun t i => (e.irregularity_side_quotient_le R h.1 am am' pos fun k l => (h.defectLeAndLengthLe _ ⟨le_add_of_le_of_nonneg i.1 k.cast_nonneg, by linarith [i.2, le l]⟩ _ (.head _)).1).trans l, fun t i => ?_, fun a b lo i hi => ?_⟩
  · refine le_of_eq_of_le ?_ (h.defectLeAndLengthLe t (cast_mem i.1 ((Nat.cast_le.2 (le_add_right i.2)).trans long)) _ (.head _)).2
    rw [Sub.IsFinite.len_sp_obj_eq_toReal (A := e.lattice A) fun _ => h.1 _, h.1.len_sp_obj_eq_toReal, Sub.row_inf, QuaternionForms.Gauge.self_inf, ← Nat.cast_smul_eq_nsmul ℝ]; rfl
  obtain ⟨x, z⟩ := (dense (le_trans (by norm_num) lo) i (hi.trans (by simpa using le (k := 1) (by omega)))).imp (·.2.trans (ENNReal.ofReal_le_coe.2 l')) (·.2.trans (ENNReal.ofReal_le_coe.2 l'))
  constructor
  · rwa [Sub.row_inf, inf_comm, ← sup_inf_assoc_of_le _ (show (e.lattice A).row (a • p) ≤ (e.lattice A).row (b • p) from row_mono 𝕋 A (smul_le_smul_of_nonneg_right i.1 up)), inf_comm, Rk.self_inf]
  exact ((Rk.anti_right (inf_le_inf_right _ inf_le_left)).trans_eq (Rk.self_inf ..)).trans ((Rk.mono_left (inf_le_inf_left _ inf_le_right)).trans z)

theorem side_nearlyAnnihilatesRows {𝒟 k} {r : ℕ} (m : (r : ℝ) ∈ Set.Icc (1 / 2) n) (l : η ≤ δ)
    (kills : ∀ z : Deg H, z.1 ∈ 𝒟 → e.deg z = z ∧ 0 ≤ z.1 ∧ ∀ t ≥ (1 : ℝ), A.row (t • e.deg p) ≤ J.row (t • e.deg p + z)) : (e.side A R).NearlyAnnihilatesRows (Values.slowCopier 𝕋 C) p 𝒟 k r δ := by
  refine ⟨e.lattice A ⊓ e.lattice J, inf_le_left, fun t i z k => ?_, ?_⟩ <;> rw [← Nat.cast_smul_eq_nsmul ℝ]
  · obtain ⟨fix, pos, le⟩ := kills z k
    change A.row (e.deg _) ≤ A.row (e.deg _) ⊓ J.row (e.deg _)
    rw [map_add, fix]; exact le_inf (row_mono 𝕋 A (le_add_of_nonneg_right pos)) (le t (Nat.one_le_cast.2 i.1))
  exact (Rk.inf_inf ..).trans (add_le_of_nonpos_of_le (Rk.self _).le ((h.later r m).2.trans (ENNReal.ofReal_le_coe.2 l)))

end Turning

theorem Turning.hasBed {ρ} {C : Robustness.Whole.Charts X} (e : Turning X C.model H ρ) (turn : Values.IsTurn e.shift) (top : ∃ x ≥ (1 : ℝ), H.1 ∘ ρ ≤ x • H.1) {𝕋 : Summit.Near.EvenSiteBaseChange X.self}
    [Module 𝕋.base.Cᵐᵒᵖ V] {y : X.self.Fn →+* Module.End 𝕋.base.Cᵐᵒᵖ V} {A : Join.Lattice H y} (R) {Γ : Values.Bed H 𝕋} {ι p B} (free : Γ.IsFree) (of : Γ.R.IsRowMatrixModel A.itself ι)
    (size : ∀ t ∈ Set.Icc (1 : ℝ) (d + 2), Γ.R.dim (t • e.deg p) ≤ B) : (e.side A R).HasFreeCover (Values.slowCopier 𝕋 C) p B :=
  let ⟨Γ', ι, free, of, le⟩ := Values.Bed.exists_res e.same free of turn top
  ⟨Γ', _, ι, e.toLattice A ≫ Sub.toMod _ _, of, free, fun a => Sub.cls_surjective (A := e.lattice A) (C := e.lattice A ⊓ e.lattice R) a, fun t i => (le _).trans (size t i)⟩

end FormsAsCovers.Summit.Robustness.Covers
