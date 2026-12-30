import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.SingleCell.EventualTwistValues
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Cells.AgreeingCells

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand Grand.Variety Filter Topology Products Products.Rough Prime.Yoneda Prime.Hulls
open Grand.Limit (Divisors IsConvex)
open Free (act)
open Model.Over (Flat steady_mem)
open Prime.Strong (Shuts)
open Matrix (replicateCol blockDiagonal')
open scoped Matrix
open Prime.Strong (splits_top)
open Summit.Generic (Scale)
variable {P F Ω' ι : Type} [OpField F] [OpField Ω'] [Divisors P] [Fintype ι] [DecidableEq ι] {d n : ℕ} [NeZero d] [NeZero n] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex}
  {a b o : Deg H} [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {φ : F →ₒ Ω'} (Γ : Plane S φ T.reserved) {B : Prime.Ground} {A : B.Tame tripleUltrafilter} (N : Sites T A)
  {𝓢 : Subring (Up Γ.E)} (loc : 𝓢 →+* N.splits.ring) (A' : B.Tame tripleUltrafilter) (cell : Bool → B.Cell tripleUltrafilter)
variable {Γ N loc} {E : Y.Sheaf H} {L : Flat fun _ => E.M} {k : Deg H → ℕ} {R : ∀ a : Deg H, IsConvex a.1 → N.Row L (a + o) (k a)} {C₀ : Type} [OpField C₀] {j : C₀ →+* Up Γ.E}
  {W : GrMod (Y.all.deg H) (ModuleCat.{0} C₀ᵐᵒᵖ)} {J : Site ↪ Site}
variable (u : ι → Deg H) (j₀ : ι)

def slotPart (Z : Summit.Generic.Part W) : Summit.Generic.Part (Summit.Strong.Defect.twists W u) :=
  ⟨fun a => (Z.row (a + u j₀)).comap (.proj (φ := fun j => W.obj (a + u j)) j₀), fun _ _ _ m _ k => Z.keeps (by simpa using m) k⟩

abbrev summandPart (Z : Summit.Generic.Part W) := (Z.twisted (u j₀)).map (Summit.Strong.Defect.single W u j₀)

variable {u j₀} {Z Z' : Summit.Generic.Part W}

theorem keeps_slot {ρ : Prime.Strong.Runs (ℕ × ℕ × ℕ) W} {θ} (h : ρ.Keeps θ Z) : (ρ.twists u).Keeps θ (slotPart u j₀ Z) :=
  ⟨fun _ _ _ m _ k => h.step (by simpa using m) _ k, fun b w v k => by
    have key {c} (e : b + u j₀ + w • θ.g = c) : (W.act _ c (Y.all.of (w • θ.g) (θ.y ^ w).1)).hom (v j₀) ∈ Z.row c → v j₀ ∈ Z.row _ := by
      subst e; simpa only [Prime.Strong.Pole.step, add_sub_cancel_left] using h.shuts _ w (v j₀)
    exact key (add_right_comm ..) (by simpa only [Prime.Strong.Pole.step, add_sub_cancel_left] using! k)⟩

abbrev rowsOf {W : GrMod (Y.all.deg H) (ModuleCat.{0} C₀ᵐᵒᵖ)} (Z : Summit.Generic.Part W) : GradedSubmodules W := Summit.Strong.Defect.forth (CategoryTheory.CategoryStruct.id W) Z

theorem rowsOf_apply (Z : Summit.Generic.Part W) (c) : (rowsOf Z).1 c = Z.row c := le_antisymm (by rintro _ ⟨v, -, rfl⟩; exact v.2) fun v m => ⟨⟨v, m⟩, trivial, rfl⟩

theorem koszul_rowsOf [HasLengths W] (𝔹 : Axes (Y.all.deg H) d) (Z : Summit.Generic.Part W) (c) : Summit.Generic.koszul 𝔹 (Z.mod ⊥) c = .ofReal (submoduleKoszulLength 𝔹.cen 𝔹.h (rowsOf Z) c) :=
  Summit.Strong.Defect.koszul_forth Z fun _ _ => ⟨Rk.eq_zero fun _ => id, Rk.eq_zero fun v _ => ⟨v, rfl⟩⟩

theorem koszul_whole [HasLengths W] {𝔹 : Axes (Y.all.deg H) d} (zero : (Y.all.axes H).NoZero (.range 𝔹.x)) (p : IsConvex 𝔹.h.1) (q : IsConvex a.1)
    (good : ∀ a : Deg H, IsConvex a.1 → (Y.all.axes H).Good W a) : Summit.Generic.koszul 𝔹 ((⊤ : Summit.Generic.Part W).mod ⊥) a = 0 := by
  rw [koszul_rowsOf, show rowsOf (⊤ : Summit.Generic.Part W) = ⊤ from Subtype.ext (funext (rowsOf_apply _)), ← tail_zero (z := 𝔹.cen) 𝔹.mem, tail,
    show chains (k := d + 1) 𝔹.h (⊤ : GradedSubmodules W) 0 a = ⊤ from chains_zero.trans (Submodule.pi_top _), Submodule.map_top, top_inf_eq]
  exact ENNReal.ofReal_eq_zero.2 (Rk.real_eq_zero (Whole.exact_of_noZero (z := 𝔹.cen) 𝔹.mem (Δ := {a : Deg H | IsConvex a.1}) zero
    (fun _ m n => ⟨convex_add m (convex_nsmul p n) rfl, convex_add m (convex_nsmul (a := (Y.all.axes H).h) H.2 n) rfl⟩) good q).linearMap_ker_eq.le).le

section
variable {M M' : Type} [AddCommGroup M] [Module C₀ᵐᵒᵖ M] [AddCommGroup M'] [Module C₀ᵐᵒᵖ M'] (f : M →ₗ[C₀ᵐᵒᵖ] M')

theorem dim_map_add_dim_ker_inf [Finite' C₀ M] [Finite' C₀ M'] (U : Submodule C₀ᵐᵒᵖ M) : dm (U.map f) + dm (f.ker ⊓ U) = dm U := by rw [FormsAsCovers.Summit.Products.Rough.dim_map_eq_sub_dim_inf_ker, inf_comm, sub_add_cancel]

theorem homol_comap [Finite' C₀ M] [Finite' C₀ M'] {D : M →ₗ[C₀ᵐᵒᵖ] M} {D' : M' →ₗ[C₀ᵐᵒᵖ] M'} (onto : Function.Surjective f) (comm : f ∘ₗ D = D' ∘ₗ f)
    (exact : D.ker ⊓ f.ker ≤ f.ker.map D) (U : Submodule C₀ᵐᵒᵖ M') : FormsAsCovers.Summit.Products.Rough.homol D (U.comap f) ≤ FormsAsCovers.Summit.Products.Rough.homol D' U := by
  have a := dim_map_add_dim_ker_inf f (U.comap f); have b := dim_map_add_dim_ker_inf f ((U.comap f).map D); have c := dim_map_add_dim_ker_inf D f.ker
  rw [Submodule.map_comap_eq_of_surjective onto, inf_eq_left.2 (LinearMap.ker_le_comap f)] at a
  rw [← Submodule.map_comp, comm, Submodule.map_comp, Submodule.map_comap_eq_of_surjective onto] at b
  have p : dm (D.ker ⊓ f.ker) ≤ dm (f.ker.map D) := dim_submodule_mono exact
  have q : dm (f.ker.map D) ≤ dm (f.ker ⊓ (U.comap f).map D) := dim_submodule_mono (le_inf (Submodule.map_le_iff_le_comap.2 fun v (k : f v = 0) =>
    congr($comm v).trans ((congrArg D' k).trans D'.map_zero)) (Submodule.map_mono (LinearMap.ker_le_comap f)))
  unfold FormsAsCovers.Summit.Products.Rough.homol; linarith only [a, b, c, p, q]

theorem homol_slot {τ : Type} [Fintype τ] {V : τ → ι → Type} [∀ T j, AddCommGroup (V T j)] [∀ T j, Module C₀ᵐᵒᵖ (V T j)] [∀ T j, Finite' C₀ (V T j)]
    (D : (∀ T j, V T j) →ₗ[C₀ᵐᵒᵖ] ∀ T j, V T j) (D' : ∀ j, (∀ T, V T j) →ₗ[C₀ᵐᵒᵖ] ∀ T, V T j) (val : ∀ v T j, D v T j = D' j (v · j) T) (exact : ∀ j, Function.Exact (D' j) (D' j))
    (j₀) (U : ∀ T, Submodule C₀ᵐᵒᵖ (V T j₀)) : FormsAsCovers.Summit.Products.Rough.homol D (.pi .univ fun T => (U T).comap (.proj j₀)) ≤ FormsAsCovers.Summit.Products.Rough.homol (D' j₀) (.pi .univ U) := by
  refine homol_comap (M := ∀ T j, V T j) (M' := ∀ T, V T j₀) ⟨⟨(· · j₀), fun _ _ => rfl⟩, fun _ _ => rfl⟩ (fun w => ⟨(Pi.single j₀ <| w ·), by simp⟩)
    (LinearMap.ext fun v => funext (val v · j₀)) (fun v ⟨(null : D v = 0), (zero : (v · j₀) = 0)⟩ => ?_) (.pi .univ U)
  choose x eq none using fun j => show ∃ x, D' j x = (v · j) ∧ (j = j₀ → x = 0) by
    obtain rfl | n := eq_or_ne j j₀
    exacts [⟨0, by rw [zero, map_zero], fun _ => rfl⟩, ((exact j (v · j)).1 (funext fun T => (val ..).symm.trans congr($null T j))).imp fun _ => (⟨·, (absurd · n)⟩)]
  exact ⟨fun T j => x j T, none _ rfl, funext₂ fun T j => (val ..).trans (congrFun (eq j) T)⟩

theorem gaps_retract (g : M' →ₗ[C₀ᵐᵒᵖ] M) (h : Function.LeftInverse g f) (U V : Submodule C₀ᵐᵒᵖ M) :
    ex (V.map f) (U.map f) + ex (V.comap g) (U.comap g) - 2 * ex (V.map f) (U.comap g) = 0 := by
  change (Rk _ _).toReal + (Rk _ _).toReal - 2 * (Rk _ _).toReal = 0
  rw [← Rk.map_left g (V.comap g), Submodule.map_comap_eq_of_surjective h.surjective, Rk.map_left, Rk.map_left, Submodule.comap_map_eq_of_injective h.injective, ← Submodule.comap_comp,
    show g ∘ₗ f = .id from LinearMap.ext h, Submodule.comap_id]; ring

end

omit [DecidableEq ι] in
theorem diff_twists (𝔹 : Axes (Y.all.deg H) d) (v T j) :
    Whole.diff (Summit.Strong.Defect.twists W u) 𝔹.cen 𝔹.h a v T j = Whole.diff (W.twist (u j)) 𝔹.cen 𝔹.h a (v · j) T := by
  rw [Whole.diff_apply, Whole.diff_apply]
  exact (Finset.sum_apply (M := fun j => W.obj (a + T.card • 𝔹.h + u j)) j T _).trans (Finset.sum_congr rfl fun _ _ => rfl)

set_option maxHeartbeats 600000 in
theorem koszul_slot [HasLengths W] [HasLengths (Summit.Strong.Defect.twists W u)] {𝔹 : Axes (Y.all.deg H) d} (zero : (Y.all.axes H).NoZero (.range 𝔹.x)) (p : IsConvex 𝔹.h.1)
    (q : IsConvex a.1) (cv : ∀ j, IsConvex (u j).1) (good : ∀ a : Deg H, IsConvex a.1 → (Y.all.axes H).Good W a) :
    Summit.Generic.koszul 𝔹 ((slotPart u j₀ Z).mod ⊥) a ≤ Summit.Generic.koszul 𝔹 (Z.mod ⊥) (a + u j₀) := by
  have : HasLengths (W.twist (u j₀)) := fun a => ‹HasLengths W› _
  have exact (j) := Whole.exact_of_noZero (M := W.twist (u j)) (z := 𝔹.cen) 𝔹.mem (Δ := {a : Deg H | IsConvex a.1}) zero
    (fun _ m n => ⟨convex_add m (convex_nsmul p n) rfl, convex_add m (convex_nsmul (a := (Y.all.axes H).h) H.2 n) rfl⟩) 
    (fun a m => Axes.good_twist.2 (good (a + u j) (IsConvex.add m (cv j)))) q
  rw [← Summit.Generic.koszul_twisted, ← Summit.Generic.Part.mod_twisted]
  refine (koszul_rowsOf ..).trans_le (le_trans (ENNReal.ofReal_le_ofReal ?_) (koszul_rowsOf 𝔹 (Z.twisted (u j₀)) a).ge)
  simp only [submoduleKoszulLength, chains_zero, rowsOf_apply]
  exact homol_slot (V := fun (T : Finset (Fin (d + 1))) j => W.obj (a + T.card • 𝔹.h + u j)) (Whole.diff (Summit.Strong.Defect.twists W u) 𝔹.cen 𝔹.h a)
    (fun j => Whole.diff (W.twist (u j)) 𝔹.cen 𝔹.h a) (diff_twists 𝔹) exact j₀ fun _ => Z.row _

set_option maxHeartbeats 1600000 in
theorem IsAdmissibleSetting.IsDensityFrom.home {c : Coords Γ R j (Summit.Strong.Defect.twists W u)} {𝔹 : Axes (Y.all.deg H) d} {z z' e y} {bed : IsAdmissibleSetting 𝔹.h 0 z z' e Γ R j y} {κ : Type}
    {𝒰 : Ultrafilter κ} {m p τ r C ν η} {ray : IsRay 𝒰 m p} (dense : bed.IsDensityFrom r τ ray C ν) (le : Z ≤ Z') (pos : 0 < η)
    (a : c.IsGood J 𝔹.h (summandPart u j₀ Z)) (b : c.IsGood J 𝔹.h (summandPart u j₀ Z')) (x : c.IsGood J 𝔹.h (slotPart u j₀ Z)) (w : c.IsGood J 𝔹.h (slotPart u j₀ Z'))
    (t : c.IsGood J 𝔹.h (slotPart u j₀ ⊤)) (flaws : ∀ V ∈ [x.sub bed, w.sub bed, t.sub bed], ∀ n ∈ Finset.Icc 1 (measureCount d r), V.1.scalarKoszulHomology bed.round y n ≤ η) (s : ℤˣ) :
    |c.measure J bed ν s (summandPart u j₀ Z') (summandPart u j₀ Z) - (s : ℤ) * (ν 1 (t.sub bed) (x.sub bed) - ν 1 (t.sub bed) (w.sub bed))| ≤ 4 * (C * η) := by
  have inner {Z : Summit.Generic.Part W} : summandPart u j₀ Z ≤ slotPart u j₀ Z := fun a => Submodule.map_le_iff_le_comap.2 fun v m =>
    show Pi.single (M := fun j => W.obj (a + u j)) j₀ v j₀ ∈ Z.row _ by rwa [Pi.single_eq_same]
  have l₁ := x.keeps.sub_mono bed.holds w.keeps fun _ => Submodule.comap_mono (le _); have l₂ := w.keeps.sub_mono bed.holds t.keeps fun _ => Submodule.comap_mono le_top
  have near := dense.near s (X := a.sub bed) (Y := b.sub bed) (X' := x.sub bed) (Y' := w.sub bed) (a.keeps.sub_mono bed.holds b.keeps fun _ => Submodule.map_mono (le _)) l₁
    (a.keeps.sub_mono bed.holds x.keeps inner) (b.keeps.sub_mono bed.holds w.keeps inner) le_rfl fun n _ => by
      simp only [IsAdmissibleSetting.gap, Coords.IsGood.sub, Coords.Keeps.excess_submodule_row_eq]
      exact (gaps_retract (.single C₀ᵐᵒᵖ (fun j => W.obj (n • 𝔹.h + u j)) j₀) (.proj j₀) (fun _ => by simp) (Z.row _) (Z'.row _)).le
  have add (s) := dense.add s (X := x.sub bed) (Y := w.sub bed) (Z := t.sub bed) l₁ l₂
  simp only [List.forall_mem_cons] at flaws
  have c₁ := dense.close (X := x.sub bed) (Y := w.sub bed) l₁ pos fun n m => ⟨flaws.1 n m, flaws.2.1 n m⟩
  have c₂ := dense.close (X := w.sub bed) (Y := t.sub bed) l₂ pos fun n m => ⟨flaws.2.1 n m, flaws.2.2.1 n m⟩
  have c₃ := dense.close (X := x.sub bed) (Y := t.sub bed) (l₁.trans l₂) pos fun n m => ⟨flaws.1 n m, flaws.2.2.1 n m⟩
  rw [Coords.measure_eq bed b a]; rw [abs_le] at near c₁ c₂ c₃ ⊢
  obtain rfl | rfl := Int.units_eq_one_or s <;> simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] <;> constructor <;> linarith only [near, c₁, c₂, c₃, add 1, add (-1)]

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
