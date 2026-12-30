import Gln.GaussianModel.Varieties.Jets.ThickDiagonalColumns
import Gln.GaussianModel.Varieties.Jets.SmallDefect
import Gln.GaussianModel.Varieties.Jets.ChangeOfAxes

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Jets
open RamanujanBound RamanujanBound.Variety Filter TensorProduct

variable {k Λ M : Type} [CommRing k] {X : Variety k} {S : Blocks} [e : Embedded X S] [Ring Λ] [BigLength Λ] [AddCommGroup M] [Module Λ M] [Module k M]
  [SMulCommClass k Λ M]

structure IsSyzygy (J : Ideal (X.prod X).A) (P : GradedSubspaceAction (fun g => (X.deg g : Set X.A)) Λ M)
    (N : GradedSubspaceAction (fun g => ((X.prod X).deg g : Set (X.prod X).A)) Λ (M ⊗[k] X.A)) : Prop where
  act (a b m y) : N.act (a ⊗ₜ[k] b) (m ⊗ₜ y) = P.act a m ⊗ₜ (b * y)
  scalar (c : k) (m) : P.act (algebraMap k _ c) m = c • m
  deg (g h) : N.deg (g, h) = .span Λ (.image2 (· ⊗ₜ ·) (P.deg g) (X.deg h)) ⊓ ⨆ f ∈ J, (N.act f).range

local notation "𝔵" => Map.ring (Variety.fst X X)
local notation "𝔶" => Map.ring (Variety.snd X X)

variable (Λ) in
def attach (y : X.A) : M →ₗ[Λ] M ⊗[k] X.A := ⟨⟨(· ⊗ₜ y), (add_tmul · · y)⟩, fun _ _ => rfl⟩

variable (Λ) in
def contractByFunctional (φ : X.A →ₗ[k] k) : M ⊗[k] X.A →ₗ[Λ] M := ⟨((TensorProduct.rid k M).toLinearMap ∘ₗ φ.lTensor M).toAddHom, fun c ξ =>
  TensorProduct.inductionOn ξ (fun m y => smul_comm (φ y) c m) (by simp +contextual)⟩

namespace IsSyzygy
open Finset Axial
open Fintype (card)
omit e
variable {J : Ideal (X.prod X).A} {P : GradedSubspaceAction (fun g => (X.deg g : Set X.A)) Λ M} {N} (H : IsSyzygy J P N) {σ : Type} {β : Idx} {g h : X.G}
  (b : Module.Basis β k (X.deg h)) {ξ : M ⊗[k] X.A}

variable (Λ) in
def embed : (β → M) →ₗ[Λ] M ⊗[k] X.A := ∑ p, attach Λ (b p).1 ∘ₗ .proj p

omit [BigLength Λ] in
theorem embed_apply (m : β → M) : embed Λ b m = ∑ p, m p ⊗ₜ (b p).1 := LinearMap.sum_apply ..

omit [BigLength Λ] in
theorem contractByFunctional_embed (m : β → M) (p) : contractByFunctional Λ (coord b p) (embed Λ b m) = m p := by rw [embed_apply, map_sum]; simp [contractByFunctional, coord_self]

include H

theorem act_mul (a y m) : N.act (𝔶 y * 𝔵 a) (m ⊗ₜ 1) = P.act a m ⊗ₜ y := by
  rw [show 𝔶 y * 𝔵 a = a ⊗ₜ[k] y from show (1 ⊗ₜ y * a ⊗ₜ 1 : X.A ⊗[k] X.A) = _ by simp, H.act, mul_one]

theorem act_fst (a m y) : N.act (𝔵 a) (m ⊗ₜ y) = P.act a m ⊗ₜ y := (H.act a 1 m y).trans (by rw [one_mul])

theorem act_fst_mul (a r m) : N.act (𝔵 a * r) (m ⊗ₜ 1) = N.act r (P.act a m ⊗ₜ 1) := by rw [mul_comm, map_mul, Module.End.mul_apply, H.act_fst]

theorem contractByFunctional_act (φ r m) : contractByFunctional Λ φ (N.act r (m ⊗ₜ 1)) = P.act (evalSnd φ r) m :=
  box_induction (fun a y => by rw [H.act_mul, evalSnd_mul, Algebra.smul_def, map_mul]; exact (H.scalar ..).symm)
    (fun _ _ a b => by simp only [map_add, LinearMap.add_apply, a, b]) r

theorem deg_eq : N.deg (g, h) = (Submodule.pi .univ fun _ => P.deg g).map (embed Λ b) ⊓ ⨆ f ∈ J, (N.act f).range := by
  refine (H.deg g h).trans (congrArg (· ⊓ _) (le_antisymm (Submodule.span_le.2 ?_) ?_))
  · rintro _ ⟨m, k, y, l, rfl⟩
    exact ⟨fun p => coord b p y • m, fun p _ => by simpa [H.scalar] using P.act_mem (SetLike.algebraMap_mem_graded X.deg (coord b p y)) k,
      by simp only [embed_apply, smul_tmul, ← tmul_sum, sum_coord b l]⟩
  · rintro _ ⟨m, k, rfl⟩
    rw [embed_apply]
    exact Submodule.sum_mem _ fun p _ => Submodule.subset_span ⟨_, k p trivial, _, (b p).2, rfl⟩

theorem mem {d r m} (j : r ∈ J) (hr : r ∈ (X.prod X).deg (d, h)) (hm : m ∈ P.deg g) : N.act r (m ⊗ₜ 1) ∈ N.deg (g + d, h) := (H.deg ..).ge
  ⟨box_deg_induction hr (fun _ a _ y => by rw [H.act_mul]; exact Submodule.subset_span ⟨_, P.act_mem a hm, _, y, rfl⟩) fun _ _ a b => by rw [map_add]; exact add_mem a b,
    Submodule.mem_iSup_of_mem r (Submodule.mem_iSup_of_mem j ⟨_, rfl⟩)⟩

variable {b} in
theorem retracts {d x ρ} (R : Retracts J b d x ρ) {m} (near : embed Λ b m ∈ ⨆ f ∈ J, (N.act f).range) : ∑ p, N.act (ρ p) (m p ⊗ₜ 1) = N.act (𝔵 x) (embed Λ b m) := by
  let Φ : Module.End Λ (M ⊗[k] X.A) := ∑ p, N.act (ρ p - 𝔶 (b p) * 𝔵 x) ∘ₗ attach Λ 1 ∘ₗ contractByFunctional Λ (coord b p)
  have eq (ξ) : Φ ξ = ∑ p, N.act (ρ p - 𝔶 (b p) * 𝔵 x) (contractByFunctional Λ (coord b p) ξ ⊗ₜ 1) := LinearMap.sum_apply ..
  have : ⨆ f ∈ J, (N.act f).range ≤ Φ.ker := iSup₂_le fun f j => Set.range_subset_iff.2 fun ξ => TensorProduct.inductionOn ξ (fun m y => by
    have := congrArg (N.act · (m ⊗ₜ 1)) (R.sum _ (J.mul_mem_right (𝔶 y * 𝔵 1) j))
    simp only [map_sum, LinearMap.sum_apply, H.act_fst_mul, ← H.contractByFunctional_act, ← eq] at this
    rwa [map_mul, Module.End.mul_apply, H.act_mul, map_one, map_zero] at this) fun _ _ a b => by rw [map_add]; exact add_mem a b
  replace := (eq _).symm.trans (this near)
  simp only [contractByFunctional_embed, map_sub, LinearMap.sub_apply, H.act_mul, sum_sub_distrib, sub_eq_zero] at this
  simp only [this, embed_apply, map_sum, H.act_fst]

variable (x : X.System σ) (g h)

def line : Axial σ Λ (M ⊗[k] X.A) := let _ := H; ⟨fun q => N.deg (g + q • x.deg, h), fun j => N.act (𝔵 (x.val j)),
  fun j q _ m => (N.raises ((X.fst X).map_mem (x.mem j))).mem m (Prod.ext (show g + q • x.deg + x.deg = _ + _ by module) (add_zero h)), fun _ _ => N.commute ..⟩

theorem line_pow (j) (c : ℕ) : (H.line g h x).axis j ^ c = N.act (𝔵 (x.val j ^ c)) := by rw [map_pow, map_pow]; rfl

variable {h}

theorem hom : ((P.axial (fun j => P.raises (x.mem j)) g).pi β 0).Hom ⟨fun _ => ⊤, (H.line g h x).axis, fun _ _ _ _ => trivial, (H.line g h x).comm⟩ 0 (embed Λ b) :=
  ⟨fun _ => trivial, fun j m => by simp only [embed_apply, line, map_sum, H.act_fst]; rfl⟩

theorem line_deg (q) : (H.line g h x).deg q = (H.hom g b x).image.deg q ⊓ ⨆ f ∈ J, (N.act f).range := by simpa using! H.deg_eq b

theorem finite_box : (H.hom g b x).image.Finite := .image (.pi fun _ => P.finite _) _

variable [Fintype σ] [LinearOrder σ]

theorem defect_box (q) : (H.hom g b x).image.defect q ≤ card β * P.defect x.val (fun _ => x.deg) (g + q • x.deg) := by
  have : (embed Λ (M := M) b).ker = ⊥ := LinearMap.ker_eq_bot'.2 fun m z => funext fun p => by rw [← contractByFunctional_embed (Λ := Λ) b m, z, map_zero]; rfl
  refine ((H.hom g b x).defect_le (.pi fun _ => P.finite _) q).2.2.trans ((add_le_add (b := 0) ?_ (defect_pi fun _ => P.finite _)).trans (by simp [GradedSubspaceAction.defect_axial]))
  rw [defect, show (H.hom g b x).ker.chains q = ⊥ by simp [chains, this], Submodule.map_bot]; simp [rlen]

theorem defect_line {c : ℕ} (R : ∀ j, ∃ ρ, Retracts J b (c • x.deg) (x.val j ^ c) ρ) {ε} {q : ℤ}
    (small : ∀ p : ℤ, |p| ≤ (card σ + 1) * (c + 2) → card β * P.defect x.val (fun _ => x.deg) (g + (q + p) • x.deg) ≤ ε) :
    (H.line g h x).defect q ≤ loss σ (c + 1) * (2 ^ card σ * ((card σ + 1) * ε)) := by
  choose ρ R using R
  let r (j) : Module.End Λ (M ⊗[k] X.A) := ∑ p, N.act (ρ j p) ∘ₗ attach Λ 1 ∘ₗ contractByFunctional Λ (coord b p)
  have eq (j ξ) : r j ξ = ∑ p, N.act (ρ j p) (contractByFunctional Λ (coord b p) ξ ⊗ₜ 1) := LinearMap.sum_apply ..
  refine defect_retract (H.finite_box g b x) (K := (embed Λ b).range ⊓ ⨆ f ∈ J, (N.act f).range) (Q := H.line g h x) rfl
    (fun q => by rw [H.line_deg g b, ← inf_assoc, Hom.image_deg, inf_eq_left.2 LinearMap.map_le_range]) ?_ r (fun j => ⟨?_, fun i ξ => ?_⟩) (fun j ξ => ?_) ?_
    fun p l => (H.defect_box ..).trans (small p l)
  · rintro j _ ⟨⟨m, rfl⟩, k⟩
    exact ⟨⟨_, (H.hom g b x).comm j m⟩, (iSup₂_le fun f i _ ⟨ξ, q⟩ => Submodule.mem_iSup_of_mem f (Submodule.mem_iSup_of_mem i ⟨_, (N.comm f _ ξ).trans (congrArg _ q)⟩) :
      ⨆ f ∈ J, (N.act f).range ≤ (⨆ f ∈ J, (N.act f).range).comap (N.act (𝔵 (x.val j)))) k⟩
  · rintro q _ ⟨m, k, rfl⟩
    refine ((H.line_deg g b x _).le ?_).1
    simp only [eq, contractByFunctional_embed]
    exact sum_mem fun p _ => (congrArg (N.deg ⟨·, h⟩) (by module)).le (H.mem ((R j).mem p) ((R j).deg p) (k p trivial))
  · simp only [eq, map_sum]
    refine sum_congr rfl fun p _ => .trans (congrArg _ ?_) (N.comm ..)
    refine TensorProduct.inductionOn ξ (fun m y => ?_) fun _ _ a b => by simp only [map_add, add_tmul, a, b]
    rw [H.act_fst]
    refine congrArg (· ⊗ₜ _) ((congrArg _ (H.act_fst ..)).trans ?_)
    exact (H.scalar ..).symm.trans ((P.comm ..).trans (congrArg _ (H.scalar ..)))
  · refine eq j ξ ▸ sum_mem fun p _ => ⟨?_, Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem ((R j).mem p) ⟨_, rfl⟩)⟩
    rw [← (sum_evalSnd b ((R j).deg p)).trans (ite_eq_left rfl)]
    simp only [map_sum, LinearMap.sum_apply, mul_comm (𝔵 _), H.act_mul]
    exact ⟨_, embed_apply ..⟩
  · rintro j _ ⟨⟨m, rfl⟩, k⟩
    simp only [eq, contractByFunctional_embed, H.retracts (R j) k, Hom.image_axis, line_pow]

theorem exact [(X.prod X).Homog J] (y : X.System σ) {d a} {h : ℕ → X.G} (step : ∀ p, h p = h 0 + p • y.deg) (ha : a ∈ X.deg d)
    (good : ∀ n p : ℕ, ((X.prod X).O.sub J).Good ((n + 1) • d, h p)) {β : Finset σ → Idx} (b : ∀ T, Module.Basis (β T) k (X.deg (h #T)))
    (R : ∀ T, ∃ ρ, Retracts J (b T) d a ρ) {ξ : Finset σ → M ⊗[k] X.A} (mem : ∀ T, ξ T ∈ N.deg (g, h #T)) (z : kos (fun i => N.act (𝔶 (y.val i))) ξ = 0) :
    ∃ η : Finset σ → M ⊗[k] X.A, (∀ T, η T ∈ N.deg (g + (card σ + 2) • d, h #T)) ∧ ∀ T, kos (fun i => N.act (𝔶 (y.val i))) η T = N.act (𝔵 (a ^ (card σ + 2))) (ξ T) := by
  choose ρ R using R
  obtain ⟨s, t, q⟩ := exists_column_homotopy y step ha good b ρ R
  choose m hm eq using fun T => ((H.deg_eq (b T)).le (mem T)).1
  let ev (s : (Σ T, β T) → Finset σ → (X.prod X).A) (T) := ∑ j, N.act (s j T) (m _ j.2 ⊗ₜ 1)
  have κ (s T) : kos (fun i => N.act (𝔶 (y.val i))) (ev s) T = ev (fun j => Koszul.d (fun i => 𝔶 (y.val i)) (s j)) T := by
    simp only [ev, kos_apply, Koszul.d_apply, map_sum, LinearMap.sum_apply, map_zsmul, smul_eq_mul, map_mul, smul_sum]; exact sum_comm
  have one : ev (fun j => Pi.single j.1 (ρ _ j.2)) = (N.act (𝔵 a)).compLeft _ ξ := funext fun T => by
    refine (Fintype.sum_sigma _).trans ((Fintype.sum_eq_single T fun U n => by simp [n.symm]).trans ?_)
    simpa only [Pi.single_eq_same] using! (H.retracts (m := m T) (R T) (eq T ▸ ((H.deg_eq (b T)).le (mem T)).2)).trans (congrArg _ (eq T))
  have null (φ T) : ∑ j : Σ T, β T, P.act (evalSnd φ (Koszul.d (fun i => 𝔶 (y.val i)) (Pi.single j.1 (ρ _ j.2)) T)) (m _ j.2) = 0 := by
    have := congrArg (contractByFunctional Λ φ) (κ (fun j => Pi.single j.1 (ρ _ j.2)) T).symm
    rw [one, ← kos_comp (x := fun i => N.act (𝔶 (y.val i))) fun _ => N.comm _ _, z] at this
    simpa only [ev, map_sum, H.contractByFunctional_act, map_zero, Pi.zero_apply] using this
  refine ⟨ev s, fun T => sum_mem fun j _ => H.mem ((q j).1 T).1 ((q j).1 T).2 (hm _ _ trivial), fun T => ?_⟩
  rw [κ]
  simp only [ev, (q _).2, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sub, LinearMap.sub_apply, sum_sub_distrib, map_sum, LinearMap.sum_apply]
  rw [sum_comm]
  refine .trans (congrArg₂ (· - ·) ?_ (sum_eq_zero fun i _ => ?_)) (sub_zero _)
  · simp only [pow_succ a (card σ + 1), map_mul, Module.End.mul_apply, ← map_sum]; exact congrArg _ (congrFun one T)
  · simp only [H.act_fst_mul, ← map_sum, ← sum_tmul, null, zero_tmul, map_zero]

end IsSyzygy

open Axial
open Fintype (card)

def Size.Errors (z : Size S) (P : GradedSubspaceAction (fun g => (X.deg g : Set X.A)) Λ M) (g : X.G) (E : ℤ →o NNReal) : Prop :=
  ∀ q ≥ 0, z.vol * P.defect (e.axes z.u).val (fun _ => e.unit z.u) (g + q • e.unit z.u) ≤ E q

theorem exists_errors (f : ℤ → ℝ) {m : ℕ} {ε} (pos : 0 ≤ ε) (h : ∀ q ≤ m, f q ≤ ε) : ∃ E : ℤ →o NNReal, (∀ q ≥ 0, f q ≤ E q) ∧ E m ≤ ε :=
  ⟨⟨fun q => (Finset.Icc 0 q).sup fun p => (f p).toNNReal, fun _ _ l => Finset.sup_mono (Finset.Icc_subset_Icc_right l)⟩,
    fun q l => Real.toNNReal_le_iff_le_coe.1 (Finset.le_sup (f := fun p => (f p).toNNReal) (by simpa)),
    Finset.sup_le (a := (⟨ε, pos⟩ : NNReal)) fun q k => Real.toNNReal_le_iff_le_coe.2 (by lift q to ℕ using (Finset.mem_Icc.1 k).1; exact h q (by simpa using k))⟩

variable (X) [base : Base X]

theorem exists_card_le (B : ℕ) : ∃ C : ℕ, ∀ z : Size S, ∀ w ≤ B • z.u, ∀ (β : Idx) (_ : Module.Basis β k (X.deg (e.unit w))) (d E : ℝ),
    0 ≤ d → z.vol * d ≤ E → card β * d ≤ C * E := by
  have := base.domain
  obtain ⟨C, h⟩ := exists_basis X B
  refine ⟨⌈C⌉₊, fun z w l β b d E p k => ?_⟩
  obtain ⟨_, b', le : _ ≤ C * z.vol⟩ := h z.u z.pos (w ·) fun i => mod_cast l i
  have := z.vol_pos
  grw [Fintype.card_congr (b.indexEquiv b'), le, ← k, ← Nat.le_ceil, mul_assoc]

theorem exists_small_box (B : ℕ) : ∃ n, ∀ (z : Size S) (Λ M : Type) [Ring Λ] [BigLength Λ] [AddCommGroup M] [Module Λ M] [Module k M] [SMulCommClass k Λ M]
    (P : GradedSubspaceAction _ Λ M) N (H : IsSyzygy (e.thick z.t) P N) g E, z.Errors P g E → ∀ w ≤ B • z.u,
    ∀ (β : Idx) (b : Module.Basis β k (X.deg (e.unit w))) (c : ℕ), (H.hom g b (e.axes z.u)).image.Small E c n :=
  (exists_card_le X B).imp fun _ h z _ _ _ _ _ _ _ _ P _ H _ E s w l β b _ q k => (H.defect_box ..).trans <|
    h z w l β b _ _ (P.defect_eq fun j => P.raises ((e.axes z.u).mem j)).1 ((s q (by omega)).trans (E.mono (by omega)))

theorem eventually_small_step : ∀ᶠ a : ℕ in atTop, ∀ B n : ℕ, ∃ n', ∀ (z : Size S) (Λ M : Type) [Ring Λ] [BigLength Λ] [AddCommGroup M] [Module Λ M] [Module k M] [SMulCommClass k Λ M]
    (P : GradedSubspaceAction _ Λ M) N (H : IsSyzygy (e.thick z.t) P N) g E, z.Errors P g E → ∀ (c : ℕ) (v w : S.ι → ℕ), a • z.u ≤ w → w + (S.width + 1) • v ≤ B • z.u →
    (∀ p < S.width + 1, (H.line g (e.unit (w + p • v)) (e.axes z.u)).Small E c n) → (H.line g (e.unit (w + (S.width + 1) • v)) (e.axes z.u)).Small E c n' ∧
      N.defect (fun j => 𝔶 ((e.axes v).val j)) (fun _ => (0, e.unit v)) (g + c • e.unit z.u, e.unit w) ≤ n' * E (c + n') := by
  filter_upwards [exists_retracts X, eventually_thick X] with a ret good B n
  obtain ⟨C, box⟩ := exists_small_box X B
  obtain ⟨d, big, ret⟩ := ret B
  choose β basis using fun w => nonempty_basis X (e.unit w)
  refine (exists_small_top (σ := Fin (S.width + 1)) ((S.width + 1 + 2) * d) (n + C)).imp fun n' top z Λ M _ _ _ _ _ _ P N H g E s c v w low high ih => ?_
  rw [Fintype.card_fin] at top
  have mem (p) (k : p ≤ S.width + 1) : w + p • v ∈ Set.Icc (a • z.u) (B • z.u) := ⟨le_add_right low, le_trans (add_le_add le_rfl (nsmul_le_nsmul_left zero_le k)) high⟩
  have step (p : ℕ) : e.unit (w + p • v) = e.unit w + p • e.unit v := by rw [e.unit_plus, e.unit_times]
  refine (top Λ _ E c (fun p => (H.hom g (basis (w + p • v)).some (e.axes z.u)).image) (fun p => H.line g (e.unit (w + p • v)) (e.axes z.u))
    (fun j => N.act (𝔶 ((e.axes v).val j))) (fun p => ⟨H.finite_box _ _ _, rfl, rfl, fun q => (H.line_deg ..).trans_le inf_le_left⟩) (fun _ _ => N.commute ..)
    (fun p j => ⟨fun m => (N.raises ((X.snd X).map_mem ((e.axes v).mem j))).mem m ?_, fun _ _ => N.comm ..⟩) (fun q j m k zero => ?_)
    (fun p l => (box z Λ M P N H g E s _ (mem p l).2 _ _ c).mono le_add_self) fun p l => (ih p l).mono le_self_add).imp_right fun h => ?_
  · rw [add_zero, step, step, succ_nsmul]; exact Prod.ext (add_zero _) (add_assoc ..)
  · have := H.exact _ (e.axes v) (h := fun p => e.unit (w + p • v)) (by simpa using! step) (X.pow_mem ((e.axes z.u).mem j) d) (fun n p => ?_) (fun T => (basis _).some)
      (fun T => ret z _ (mem _ (by simpa using T.card_le_univ)) _ _ j) k zero
    · refine this.imp fun η h => ⟨fun T => (congrArg (N.deg ⟨·, _⟩) (by simp only [Fintype.card_fin]; module)).le (h.1 T), fun T => ?_⟩
      rw [h.2, Hom.image_axis, H.line_pow, pow_mul', Fintype.card_fin]
    obtain ⟨d, rfl⟩ := exists_add_of_le big
    obtain ⟨w, rfl⟩ := exists_add_of_le low
    convert (good z ((n * (a + d) + d) • z.u) (w + p • v)).1 using 2 <;> simp only [e.unit_plus, e.unit_times, Embedded.axes] <;> module
  refine le_of_eq_of_le ?_ (h c le_rfl)
  rw [GradedSubspaceAction.defect, show strand N.deg _ _ = .pi .univ fun T : Finset (Fin (S.width + 1)) => (H.line g (e.unit (w + T.card • v)) (e.axes z.u)).deg c from
    congrArg _ (funext fun T => congrArg N.deg (by rw [Finset.sum_const, step, natCast_zsmul]; exact Prod.ext (add_eq_left.2 (nsmul_zero (M := X.G) _)) rfl))]

theorem exists_small_line : ∃ c : ℕ, ∀ b : ℕ, ∃ n, ∀ (z : Size S) (Λ M : Type) [Ring Λ] [BigLength Λ] [AddCommGroup M] [Module Λ M] [Module k M] [SMulCommClass k Λ M]
    (P : GradedSubspaceAction _ Λ M) N (H : IsSyzygy (e.thick z.t) P N) g E, z.Errors P g E →
    ∀ w ∈ Set.Icc (c • z.u) (b • z.u), (H.line g (e.unit w) (e.axes z.u)).Small E c n := by
  obtain ⟨a, ret, step⟩ := ((exists_retracts X).and (eventually_small_step X)).exists
  let r := S.width + 1
  obtain ⟨d, -, ret⟩ := ret (a + r)
  let c := a + (r + 1) * (d + 2)
  refine ⟨c, fun b => ?_⟩
  suffices ∃ n, ∀ (z : Size S) (Λ M : Type) [Ring Λ] [BigLength Λ] [AddCommGroup M] [Module Λ M] [Module k M] [SMulCommClass k Λ M]
    (P : GradedSubspaceAction _ Λ M) N (H : IsSyzygy (e.thick z.t) P N) g E, z.Errors P g E →
      ∀ w ∈ Set.Icc (a • z.u) ((a + r + b) • z.u), (H.line g (e.unit w) (e.axes z.u)).Small E c n from
    this.imp fun n h z Λ M _ _ _ _ _ _ P N H g E s w l => h z Λ M P N H g E s w
      (Set.Icc_subset_Icc (nsmul_le_nsmul_left zero_le le_self_add) (nsmul_le_nsmul_left zero_le le_add_self) l)
  induction b with
  | zero =>
    obtain ⟨C, size⟩ := exists_card_le X (a + r)
    refine ⟨c + ⌈loss (Fin r) (d + 1) * 2 ^ card (Fin r) * (card (Fin r) + 1) * C⌉₊, fun z Λ M _ _ _ _ _ _ P N H g E s w l q k => ?_⟩
    obtain ⟨β, ⟨b⟩⟩ := nonempty_basis X (e.unit w)
    have : (c : ℤ) = a + (card (Fin (S.width + 1)) + 1) * (d + 2) := by simp [c, r]
    refine (H.defect_line g b (e.axes z.u) (ret z w l β b) (ε := C * E (q + c)) fun p o => size z w l.2 β b _ _
      (P.defect_eq fun j => P.raises ((e.axes z.u).mem j)).1 ((s _ (by linarith [abs_le.1 o])).trans (E.mono (by linarith [abs_le.1 o])))).trans ?_
    refine le_trans ?_ (error_le le_add_self (q := q + c) (by omega))
    grw [← Nat.le_ceil]; exact le_of_eq (by ring)
  | succ b ih =>
    obtain ⟨n, ih⟩ := ih
    refine (step (a + r + (b + 1)) n).imp fun n' step z Λ M _ _ _ _ _ _ P N H g E s w l => ?_
    have ex (i) : ∃ v w₀, w i = w₀ + r * v ∧ a * z.u i ≤ w₀ ∧ ∀ p < r, w₀ + p * v ≤ (a + r + b) * z.u i := by
      obtain k | k := le_total (w i) ((a + r) * z.u i)
      · exact ⟨0, _, rfl, l.1 i, fun _ _ => by nlinarith⟩
      obtain ⟨d, k⟩ := exists_add_of_le k
      exact ⟨z.u i, a * z.u i + d, by linarith, le_self_add, fun p _ => by have : w i ≤ (a + r + (b + 1)) * z.u i := l.2 i; nlinarith⟩
    choose v w₀ q low high using ex
    obtain rfl : w = w₀ + r • v := funext q
    exact (step z Λ M P N H g E s c v w₀ low l.2 fun p k => ih z Λ M P N H g E s _ ⟨le_add_right low, (high · p k)⟩).1

theorem defect_syzygy : ∃ c : ℕ, ∀ b : ℕ, ∃ (m : ℕ) (C : ℝ), ∀ (z : Size S) (Λ M : Type) [Ring Λ] [BigLength Λ] [AddCommGroup M] [Module Λ M]
    [Module k M] [SMulCommClass k Λ M] (P : GradedSubspaceAction _ Λ M) N, IsSyzygy (e.thick z.t) P N → ∀ (g : X.G) (ε : ℝ),
      (∀ q ≤ m, P.defect (e.axes z.u).val (fun _ => e.unit z.u) (g - c • e.unit z.u + q • e.unit z.u) ≤ ε) → ∀ w ∈ Set.Icc (c • z.u) (b • z.u),
      N.defect (fun j => (X.fst X).ring ((e.axes z.u).val j)) (fun _ => (e.unit z.u, 0)) (g, e.unit w) ≤ C * z.vol * ε ∧
      N.defect (fun j => (X.snd X).ring ((e.axes z.u).val j)) (fun _ => (0, e.unit z.u)) (g, e.unit w) ≤ C * z.vol * ε := by
  obtain ⟨c₀, line⟩ := exists_small_line X
  obtain ⟨c, big, step⟩ := ((eventually_ge_atTop c₀).and (eventually_small_step X)).exists
  refine ⟨c, fun b => ?_⟩
  obtain ⟨n, line⟩ := line (b + (S.width + 1))
  obtain ⟨n', step⟩ := step (b + (S.width + 1)) n
  refine ⟨c + n + n', (n + n' : ℕ), fun z Λ M _ _ _ _ _ _ P N H g ε small w l => ?_⟩
  have pos : 0 ≤ ε := (P.defect_eq fun j => P.raises ((e.axes z.u).mem j)).1.trans (small 0 (by simp))
  have := z.vol_pos
  obtain ⟨E, s : z.Errors P (g - c • e.unit z.u) E, le⟩ := exists_errors (fun q => z.vol * P.defect (e.axes z.u).val (fun _ => e.unit z.u) (g - c • e.unit z.u + q • e.unit z.u))
    (m := c + n + n') (ε := z.vol * ε) (by positivity) fun q k => by grw [natCast_zsmul, small q k]
  have all (p) (k : p ≤ S.width + 1) := line z Λ M P N H _ E s (w + p • z.u)
    ⟨le_add_right ((nsmul_le_nsmul_left zero_le big).trans l.1), add_smul b _ z.u ▸ add_le_add l.2 (nsmul_le_nsmul_left zero_le k)⟩
  have x := (all 0 (by simp) c (by omega)).trans (error_le (le_self_add (b := n')) (q' := (c + n + n' : ℕ)) (by omega))
  have y := (step z Λ M P N H _ E s c z.u w l.1 (add_smul b _ z.u ▸ add_le_add l.2 le_rfl) fun p k q _ => all p k.le q (by omega)).2.trans
    (error_le (le_add_self (b := n)) (q' := (c + n + n' : ℕ)) (by omega))
  rw [sub_add_cancel] at y
  grw [mul_assoc, ← le]
  refine ⟨le_of_eq_of_le ?_ x, y⟩
  rw [zero_smul, add_zero, GradedSubspaceAction.defect, show strand N.deg _ _ = (H.line (g - c • e.unit z.u) (e.unit w) (e.axes z.u)).chains c from
    congrArg _ (funext fun T => congrArg N.deg (by
      rw [Finset.sum_const]; exact Prod.ext (show g + T.card • e.unit z.u = _ + _ • e.unit z.u by module) (add_eq_left.2 (nsmul_zero (M := X.G) _))))]; rfl

theorem exact_syzygy : ∃ c : ℕ, ∀ b : ℕ, ∃ (m : ℕ) (C : ℝ), ∀ (z : Size S) (Λ M M'' : Type) [Ring Λ] [BigLength Λ] [AddCommGroup M] [Module Λ M] [Module k M]
    [SMulCommClass k Λ M] [AddCommGroup M''] [Module Λ M''] [Module k M''] [SMulCommClass k Λ M''] (P' P : GradedSubspaceAction _ Λ M) (P'' : GradedSubspaceAction _ Λ M'') N' N N'',
      IsSyzygy (e.thick z.t) P' N' → IsSyzygy (e.thick z.t) P N → IsSyzygy (e.thick z.t) P'' N'' → ∀ φ : M →ₗ[Λ] M'', P'.act = P.act →
      (∀ a x, φ (P.act a x) = P''.act a (φ x)) → (∀ g, P'.deg g = P.deg g ⊓ φ.ker) → (∀ g, P''.deg g = (P.deg g).map φ) → ∀ (g : X.G) (ε : ℝ),
      (∀ q ≤ m, letI d := g - c • e.unit z.u + q • e.unit z.u; P'.defect (e.axes z.u).val (fun _ => e.unit z.u) d ≤ ε ∧
        P.defect (e.axes z.u).val (fun _ => e.unit z.u) d ≤ ε ∧ P''.defect (e.axes z.u).val (fun _ => e.unit z.u) d ≤ ε) → ∀ w ∈ Set.Icc (c • z.u) (b • z.u),
      rlen Λ (N'.deg (g, e.unit w)) + rlen Λ (N''.deg (g, e.unit w)) ≤ rlen Λ (N.deg (g, e.unit w)) + C * z.vol * ε := by
  obtain ⟨c₀, line⟩ := exists_small_line X
  obtain ⟨c, big, ret⟩ := ((eventually_ge_atTop c₀).and (exists_retracts X)).exists
  refine ⟨c, fun B => ?_⟩
  obtain ⟨n, line⟩ := line B
  obtain ⟨C, box⟩ := exists_small_box X B
  obtain ⟨d, -, ret⟩ := ret B
  let m := grow (Fin (S.width + 1)) d (n + n + C)
  refine ⟨c + m, m, fun z Λ M M'' _ _ _ _ _ _ _ _ _ _ P' P P'' N' N N'' H' H H'' φ act comm ker image g ε small w l => ?_⟩
  obtain ⟨g, rfl⟩ := add_right_surjective ((c : ℤ) • e.unit z.u) g
  simp only [natCast_zsmul, add_sub_cancel_right] at small
  have pos : 0 ≤ ε := (P.defect_eq fun j => P.raises ((e.axes z.u).mem j)).1.trans (small 0 (by simp)).2.1
  have vol := z.vol_pos
  let x := e.axes z.u
  obtain ⟨E, s, le⟩ := exists_errors (fun q => z.vol * P'.defect x.val (fun _ => e.unit z.u) (g + q • e.unit z.u) ⊔
    (z.vol * P.defect x.val (fun _ => e.unit z.u) (g + q • e.unit z.u) ⊔ z.vol * P''.defect x.val (fun _ => e.unit z.u) (g + q • e.unit z.u)))
    (m := c + m) (ε := z.vol * ε) (by positivity) (by simpa [vol] using small)
  simp only [sup_le_iff, forall_and] at s
  obtain ⟨β, ⟨b⟩⟩ := nonempty_basis X (e.unit w)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : M ⊗[k] X.A →ₗ[Λ] M'' ⊗[k] X.A, ∀ m y, Φ (m ⊗ₜ y) = φ m ⊗ₜ y :=
    ⟨⟨(LinearMap.rTensor X.A (⟨φ.toAddHom, fun c m => by simpa [H.scalar, H''.scalar] using comm (algebraMap k _ c) m⟩ : M →ₗ[k] M'')).toAddHom, fun c ξ =>
      TensorProduct.inductionOn ξ (fun m y => congrArg (· ⊗ₜ y) (φ.map_smul c m)) (by simp +contextual)⟩, fun _ _ => rfl⟩
  have lin (r ξ) : Φ (N.act r ξ) = N''.act r (Φ ξ) ∧ N'.act r ξ = N.act r ξ := TensorProduct.inductionOn (R := k) (M := X.A) (N := X.A) r
    (fun a y => TensorProduct.inductionOn ξ (fun _ _ => by rw [H.act, H'.act, hΦ, hΦ, H''.act, comm, act]; trivial) (by simp +contextual))
    fun _ _ a b => by rw [N.act.map_add, N'.act.map_add, N''.act.map_add]; simp only [LinearMap.add_apply, map_add, a, b, and_self]
  have emb (m) : Φ (IsSyzygy.embed Λ b m) = IsSyzygy.embed Λ b (φ ∘ m) := by simp [IsSyzygy.embed_apply, hΦ]
  have hom : (H.line g (e.unit w) x).Hom (H''.line g (e.unit w) x) 0 Φ := ⟨fun h => by
    obtain ⟨⟨m, k, rfl⟩, near⟩ := (H.deg_eq b).le h
    rw [add_zero]
    exact (H''.deg_eq b).ge ⟨⟨_, fun p t => (image _).ge ⟨_, k p t, rfl⟩, (emb m).symm⟩, (iSup₂_le fun f i _ ⟨ξ, q⟩ => Submodule.mem_iSup_of_mem f
      (Submodule.mem_iSup_of_mem i ⟨_, q ▸ (lin ..).1.symm⟩) : ⨆ f ∈ e.thick z.t, (N.act f).range ≤ (⨆ f ∈ e.thick z.t, (N''.act f).range).comap Φ) near⟩, fun _ _ => (lin ..).1⟩
  have eq : hom.ker = H'.line g (e.unit w) x := by
    have : N'.act = N.act := RingHom.ext fun r => LinearMap.ext fun ξ => (lin r ξ).2
    simp only [Hom.ker, IsSyzygy.line, this, H.deg_eq b, H'.deg_eq b, inf_right_comm _ _ Φ.ker, Submodule.map_inf_eq_map_inf_comap (p' := Φ.ker)]
    congr! 4 with q
    ext m
    simp only [Submodule.mem_inf, Submodule.mem_pi, ker, Submodule.mem_comap, LinearMap.mem_ker, emb, Set.mem_univ, true_imp_iff, forall_and]
    exact and_congr_right' ⟨fun h p => (IsSyzygy.contractByFunctional_embed (Λ := Λ) b (φ ∘ m) p).symm.trans (by rw [h, map_zero]), fun h => by simp [IsSyzygy.embed_apply, h]⟩
  have l' := Set.Icc_subset_Icc_left (nsmul_le_nsmul_left (a := z.u) zero_le big) l
  have fin : (H.line g (e.unit w) x).Finite := fun _ => N.finite _
  have im : hom.image.Small E c₀ (n + n) := (line z Λ M P' N' H' g E s.1 w l').add (line z Λ M P N H g E s.2.1 w l') fun q => eq ▸ (hom.defect_le fin q).2.2
  have near := (Small.sandwich (Z := H''.line g (e.unit w) x) (Q := hom.image) (c := d) ((box z Λ M'' P'' N'' H'' g E s.2.2 w l.2 β b c₀).mono le_add_self) (im.mono le_self_add)
    (H''.finite_box _ _ _) rfl rfl (fun q => Submodule.map_le_iff_le_comap.2 fun m h => add_zero q ▸ hom.mem h) (fun q => (H''.line_deg ..).trans_le inf_le_left) fun q j m h => by
      obtain ⟨⟨m, k, rfl⟩, near⟩ := (H''.deg_eq b).le h
      obtain ⟨ρ, R⟩ := ret z w l β b j
      rw [Hom.image_axis, H''.line_pow, ← H''.retracts R near]
      refine sum_mem fun p _ => ?_
      obtain ⟨v, k, q⟩ := (image _).le (k p trivial)
      exact ⟨_, (congrArg (N.deg ⟨·, _⟩) (by simp only [x, Embedded.axes]; module)).le (H.mem (R.mem p) (R.deg p) k), by rw [(lin ..).1, hΦ, q]⟩).2 c (by omega)
  have sum := congrArg ENNReal.toReal (moduleLength_map_add (A := (H.line g (e.unit w) x).deg c) Φ)
  rw [ENNReal.toReal_add (by exact fin.image hom c) (by exact fin.ker hom c), ← hom.ker_deg, eq] at sum
  grw [mul_assoc, ← le]
  exact le_trans (add_le_add le_rfl (sub_le_iff_le_add'.1 near)) ((add_assoc ..).symm.trans (congrArg (· + _) ((add_comm ..).trans sum))).le

end GaussianVarieties.Jets
