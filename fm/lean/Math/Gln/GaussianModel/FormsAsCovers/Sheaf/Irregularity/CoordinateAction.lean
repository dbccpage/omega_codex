import Gln.GaussianModel.FormsAsCovers.Sheaf.Irregularity.KoszulLength
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.NearlyRegularModules.RoundingOnCones

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Sheaf

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Pairing Grand Grand.GradedComplexes Blur.Letters

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B]
  {G' B' σ' : Type} [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike σ' B'] [AddSubgroupClass σ' B'] {r : ℕ} {R : Type} [Ring R]

section
variable {𝒜 : ℤ → σ} [GradedRing 𝒜] {𝒜' : ℤ → σ'} [GradedRing 𝒜'] (M : GradedModule₂ 𝒜 R) (N : GradedModule₂ 𝒜' R) (e : ∀ n, M.obj n ≃ₗ[R] N.obj n)

def totEquiv : Tot M ≃ₗ[R] Tot N := DFinsupp.mapRange.linearEquiv e

theorem totEquiv_of (k m) : totEquiv M N e (Tot.of M k m) = Tot.of N k (e k m) := DFinsupp.mapRange_single (hf := fun _ => map_zero _)

variable {M N e} in
theorem totEquiv_smul {x y} (hx : x ∈ 𝒜 1) (hy : y ∈ 𝒜' 1) (h : ∀ a b, b - a = 1 → ∀ m, e b (M.act a b x m) = N.act a b y (e a m)) (t) :
    totEquiv M N e (x • t) = y • totEquiv M N e t := tot_ext fun b =>
  (congrArg (e b) (totPart_smul hx (add_sub_cancel 1 b) t)).trans ((h _ _ (by simp) _).trans (totPart_smul hy (add_sub_cancel 1 b) (totEquiv M N e t)).symm)

end

variable {𝒜 : G → σ} [GradedRing 𝒜] {𝒜' : G' → σ'} [GradedRing 𝒜'] (𝔸 : Axes 𝒜 r) (𝔸' : Axes 𝒜' r) (M : GradedModule₂ 𝒜 R) (N : GradedModule₂ 𝒜' R)

def SameRay : Prop := ∃ e : ∀ n : ℤ, M.obj (n • 𝔸.h) ≃ₗ[R] N.obj (n • 𝔸'.h),
  ∀ i a b, b - a = 1 → ∀ m, e b (M.act _ _ (𝔸.x i) m) = N.act _ _ (𝔸'.x i) (e a m)

variable {𝔸 𝔸'} in
theorem res_act_x (φ : Hom 𝔸' 𝔸) {a b} (e : b - a = 𝔸'.h) (i) : ((φ.res R).obj M).act a b (𝔸'.x i) = M.act _ _ (𝔸.x i) :=
  (M.restrict_act _ _ φ.mem (e ▸ 𝔸'.mem i)).trans (by rw [φ.ring_x])

theorem sameRay_space : SameRay 𝔸 (space r) M ((𝔸.toSpace.res R).obj M) := by
  have (d d' : ℤ → G) (h : d = d') : ∃ e : ∀ n, M.obj (d n) ≃ₗ[R] M.obj (d' n), ∀ x a b m, e b (M.act _ _ x m) = M.act _ _ x (e a m) := by
    subst h; exact ⟨fun _ => .refl .., fun _ _ _ _ => rfl⟩
  obtain ⟨e, h⟩ := this (· • 𝔸.h) (fun n => (n • (1 : ℤ)) • 𝔸.h) (by simp)
  exact ⟨e, fun i a b k m => by rw [res_act_x M 𝔸.toSpace (by simpa)]; exact h ..⟩

theorem defect_space [BigLength R] (a : ℤ) :
    defect (space r) ((𝔸.toSpace.res R).obj M) a (a + 1) (a + 1 + 1) = defect 𝔸 M (a • 𝔸.h) ((a + 1) • 𝔸.h) ((a + 1 + 1) • 𝔸.h) := by
  have (a : ℤ) := res_act_x M 𝔸.toSpace (a := a) (b := a + 1) (by simp)
  simp only [defect, kos, this]; rfl

variable {𝔸 𝔸' M N}

namespace SameRay

theorem pad : SameRay 𝔸 𝔸' M N → SameRay (pad 𝔸) (pad 𝔸') M N := fun ⟨e, h⟩ => ⟨e, Fin.cases (by simp) h⟩

theorem cone (h : SameRay 𝔸 𝔸' M N) : SameRay (rayCoords 𝔸).cone.axes (rayCoords 𝔸').cone.axes ((coneF 𝔸 R).obj M) ((coneF 𝔸' R).obj N) := by
  obtain ⟨e, h⟩ := h
  let E := totEquiv (((rayHom 𝔸).res R).obj M) (((rayHom 𝔸').res R).obj N) e
  have w (n) : (window _ (.Ici 0) n).map E.toLinearMap = window _ (.Ici 0) n := (Submodule.map_iSup ..).trans <| iSup_congr fun k => by
    rw [← LinearMap.range_comp, ← (e k).range_comp (Tot.of (((rayHom 𝔸').res R).obj N) k)]
    exact congrArg _ (LinearMap.ext (totEquiv_of (((rayHom 𝔸).res R).obj M) (((rayHom 𝔸').res R).obj N) e k))
  refine ⟨fun n => E.ofSubmodules _ _ (w _), fun i a b k m => Subtype.ext ?_⟩
  have d : (1 : ℤ) = b • 1 - a • 1 := by simp [k]
  refine (congrArg E (windowF_act (ray_stable 𝔸) (a := a • 1) (b := b • 1) (by rw [← d]; exact (rayCoords 𝔸).cone.mem i) m)).trans <|
    .trans ?_ (windowF_act (ray_stable 𝔸') (a := a • 1) (b := b • 1) (by rw [← d]; exact (rayCoords 𝔸').cone.mem i) _).symm
  have := totEquiv_smul (M := ((rayHom 𝔸).res R).obj M) (N := ((rayHom 𝔸').res R).obj N) (e := e) ((rayCoords 𝔸).mem i) ((rayCoords 𝔸').mem i)
    (fun a b k m => by erw [res_act_x M (rayHom 𝔸) k i, res_act_x N (rayHom 𝔸') k i]; exact h i a b k m) m.1
  change _ = _ • E m.1
  simp only [map_add, map_nsmul, val_inCone, val_horizon, add_smul, smul_assoc, one_smul]
  exact congrArg (· + _) this

open MvPolynomial in
theorem nonempty_iso (h : SameRay 𝔸 𝔸' M N) : Nonempty ((𝔸.toSpace.res R).obj M ≅ (𝔸'.toSpace.res R).obj N) := by
  obtain ⟨e, h⟩ := h
  let E := totEquiv ((𝔸.toSpace.res R).obj M) ((𝔸'.toSpace.res R).obj N) e
  have x (i t) : E ((X i : MvPolynomial (Fin (r + 1)) ℤ) • t) = (X i : MvPolynomial (Fin (r + 1)) ℤ) • E t := totEquiv_smul ((space r).mem i) ((space r).mem i)
    (fun a b k m => by erw [res_act_x M 𝔸.toSpace k i, res_act_x N 𝔸'.toSpace k i]; exact h i a b k m) t
  have all (p : MvPolynomial (Fin (r + 1)) ℤ) : ∀ t, E (p • t) = p • E t := by
    induction p using MvPolynomial.induction_on with
    | C a => simp [Int.cast_smul_eq_zsmul]
    | add p q a b => simp [add_smul, a, b]
    | mul_X p i a => simp only [mul_smul, a, x, implies_true]
  refine ⟨Hom.isoMk' (fun n => (e n).toModuleIso) fun a b p _ => ModuleCat.hom_ext (LinearMap.ext fun m => ?_)⟩
  have := congrArg (totPart _ b) (all p (Tot.of _ a m))
  rw [totEquiv_of, totPart_smul_of] at this
  exact (congrArg (e b) (totPart_smul_of (M := (𝔸.toSpace.res R).obj M) p m).symm).trans this

theorem irreg_eq [BigLength R] [NeZero r] (h : SameRay 𝔸 𝔸' M N) (s : Scale r) : irreg s ((𝔸.of R).obj M) = irreg s ((𝔸'.of R).obj N) := by
  have e : (𝔸.U R).obj ((𝔸.of R).obj M) ≅ (𝔸'.U R).obj ((𝔸'.of R).obj N) :=
    (Axes.up r R).mapIso ((𝔸.toSpace.pushOf R).app M ≪≫ ((space r).of R).mapIso h.nonempty_iso.some ≪≫ (𝔸'.toSpace.pushOf R).symm.app N)
  have : IsTrunc s ((𝔸.of R).obj M) = IsTrunc s ((𝔸'.of R).obj N) := funext fun _ => propext <| exists_congr fun _ =>
    and_congr_left' ⟨(·.of_iso (.refl _) e (.refl _)), (·.of_iso (.refl _) e.symm (.refl _))⟩
  rw [irreg, trunc, this]; rfl

end SameRay

end FormsAsCovers.Sheaf
