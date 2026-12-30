import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.ShallowSubmodulesLimit

noncomputable section
namespace FormsAsCovers.Summit.Prime.Ends
open QuaternionForms hiding len img
open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Variety Filter Model Model.Over
open Grand.Limit (Divisors)

variable {P ρ α : Type} [Divisors P] [Fintype ρ] [DecidableEq ρ] [Fintype α] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {p : Deg H}

variable (Y p) in
abbrev Shift := {z : (Subring.center Y.Ring)ˣ // z.1.1 ∈ Y.all.sec p ∧ z⁻¹.1.1 ∈ Y.all.sec ↑(-p)}

def Shift.inv (z : Shift Y p) : Shift Y (-p) := ⟨z.1⁻¹, z.2.2, by rw [neg_neg]; exact z.2.1⟩

variable (Y H) in
def principal : AddSubgroup (Deg H) := .ofSub {p | Nonempty (Shift Y p)} ⟨0, 1, Y.all.one le_rfl, Y.all.one (by simp)⟩ fun p ⟨x⟩ q ⟨y⟩ =>
  ⟨x.1 * y.1⁻¹, Y.all.mul x.2.1 y.2.2, by rw [neg_add_rev, neg_neg]; exact Y.all.mul y.2.1 x.2.2⟩

theorem mem_principal {n} {φ : X.E n} (h : ∀ q, X.val n q φ = p.1 q) : p ∈ principal Y H :=
  ⟨.mkOfMulEqOne (Products.Lat.unit Y φ) (Products.Lat.unit Y (-φ)) (by simp [← Products.Lat.unit_add]), Products.Lat.unit_mem Y (h · |>.le), Products.Lat.unit_mem Y fun q => by simp [h]⟩

variable (V : Wide Y H) (z : Shift Y p)

namespace Shift
section
variable {a b a' b' : Deg H}

theorem mem (e : b - a = p) : Y.steady z.1.1 ∈ Y.wideSec ↑(b - a) := by rw [e]; exact steady_mem z.2.1

theorem back (e : b - a = p) (v) : nearSectionMul V b a (Y.steady z.inv.1.1) (nearSectionMul V a b (Y.steady z.1.1) v) = v := by
  rw [wideMul_wideMul_apply V (z.mem e) (z.inv.mem (by rw [← e, neg_sub])), ← map_mul, ← Subring.coe_mul, inv, Units.inv_mul, Subring.coe_one, map_one, nearSectionMul, sub_self, Tests.Filtration.of_one,
    RamanujanBound.GrMod.act_one]; rfl

def equiv (e : b - a = p) : V.obj a ≃ₗ[Y.flat.Cᵐᵒᵖ] V.obj b :=
  { nearSectionMul V a b (Y.steady z.1.1) with invFun := nearSectionMul V b a (Y.steady z.inv.1.1), left_inv := z.back V e, right_inv := z.inv.back V (by rw [← e, neg_sub]) }

theorem comm (e : a' - a = p) (f : b' - b = p) {s} (m : s ∈ Y.wideSec ↑(b - a)) (v) : nearSectionMul V a' b' s (z.equiv V e v) = z.equiv V f (nearSectionMul V a b s v) :=
  (wideMul_wideMul_apply V (z.mem e) (sub_eq_sub_iff_sub_eq_sub.1 (f.trans e.symm) ▸ m) v).trans <|
    .trans (congrArg (nearSectionMul V _ _ · v) (Subring.mem_center_iff.1 (seq_central fun _ => z.1.1.2) s)) (wideMul_wideMul_apply V m (z.mem f) v).symm

end

def rows {a a' : ρ → Deg H} (e : ∀ r, a' r - a r = p) := LinearEquiv.piCongrRight fun r => z.equiv V (e r)

end Shift

variable {V} (K : ∀ a, Submodule Y.flat.Cᵐᵒᵖ (V.obj a))

def IsSteady : Prop := ∀ ⦃a b : Deg H⦄ ⦃s⦄, s ∈ Y.all.sec ↑(b - a) → K a ≤ (K b).comap (nearSectionMul V a b (Y.steady s))

theorem map_rows_map_odds_comm {a a' : ρ → Deg H} (e : ∀ r, a' r - a r = p) {x : Matrix ρ ρ Y.flat.Fn} (m : ∀ i j, x i j ∈ Y.wideSec ↑(a i - a j)) (Z : Submodule Y.flat.Cᵐᵒᵖ (∀ r, V.obj (a r))) :
    (Z.map (z.rows V e).toLinearMap).map (odds V a' a' x) = (Z.map (odds V a a x)).map (z.rows V e).toLinearMap := by
  simp only [← Submodule.map_comp]; congr 1; refine LinearMap.ext fun v => funext fun i => ?_
  simp [odds, nearSectionBlockMap_apply, Shift.rows, z.comm V (e _) (e i) (auxMap_mem (m i _))]

namespace IsSteady
variable {K} (h : IsSteady K)
include h

theorem mem_iff {a b : Deg H} (e : b - a = p) {v} : z.equiv V e v ∈ K b ↔ v ∈ K a :=
  ⟨fun m => z.back V e v ▸ h (by rw [← neg_sub, e]; exact z.2.2) m, (h (by rw [e]; exact z.2.1) ·)⟩

theorem Rk_eq {a b : Deg H} (m : b - a ∈ principal Y H) : Rk ⊤ (K b) = Rk ⊤ (K a) := m.elim fun z =>
  (Rk.comap_eq (f := (z.equiv V rfl).toLinearMap) (z.equiv V rfl).surjective ⊤ _).symm.trans (congrArg _ (SetLike.ext fun _ => h.mem_iff z rfl))

variable {a b a' b' : ρ → Deg H}

theorem excess (e : ∀ r, a' r - a r = p) (Z : Submodule Y.flat.Cᵐᵒᵖ (∀ r, V.obj (a r))) : excess K a' (Z.map (z.rows V e).toLinearMap) = excess K a Z :=
  congrArg ENNReal.toReal ((Rk.map_left ..).trans (congrArg _ (SetLike.ext fun _ => forall₂_congr fun r _ => h.mem_iff z (e r))))

variable {x : α → α → Matrix ρ ρ Y.flat.Fn} (m : ∀ j i r s, x j i r s ∈ Y.wideSec ↑(b r - a s)) (f : ∀ r, b' r - b r = p) (o : α)
include m f

theorem solved (e : ∀ r, a' r - a r = p) : solved K a' b' x o = (solved K a b x o).map (z.rows V e).toLinearMap := SetLike.ext fun y => by
  obtain ⟨y, rfl⟩ := (z.rows V e).surjective y
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, mem_solved, mem_solved, (z.rows V e).surjective.comp_left.exists]
  refine exists_congr fun v => and_congr (forall₂_congr fun j r => ?_) (z.rows V e).injective.eq_iff
  rw [← h.mem_iff z (f r)]; simp only [map_sum, ← z.comm V (e _) (f r) (auxMap_mem (m j _ r _))]; rfl

theorem solved_mul : Ends.solved K a b' (fun j i => .of fun r s => Y.steady z.1.1 * x j i r s) o = Ends.solved K a b x o := SetLike.ext fun y => by
  have e : od (Y.steady z.1.1) = Y.steady z.1.1 := by
    obtain ⟨θ, -, -, e⟩ := exists_odd (Y := Y) fun _ _ : Unit => Y.steady z.1.1
    rw [e () (), Units.mul_inv_eq_iff_eq_mul]; exact Subring.mem_center_iff.1 (seq_central fun _ => z.1.1.2) _
  rw [mem_solved, mem_solved]
  refine exists_congr fun v => and_congr_left' (forall₂_congr fun j r => ?_)
  rw [← h.mem_iff z (f r)]; simp only [map_sum, Matrix.of_apply, map_mul, e, ← wideMul_wideMul_apply V (auxMap_mem (m j _ r _)) (z.mem (f r))]; rfl

end IsSteady

theorem blockRank_shift (M : Y.Mod H) {g g' : Deg H} (m : g' - g ∈ principal Y H) (a : α → Deg H) (b : ρ → Deg H) (x) : blockRank M (a · + g') (b · + g') x = blockRank M (a · + g) (b · + g) x := by
  obtain ⟨z⟩ := m
  have back {p} (z : Shift Y p) {a b} (e : b - a = p) (v) : (Over.mul M b a z.inv.1.1).hom ((Over.mul M a b z.1.1).hom v) = v := by
    refine (Over.mul_mul (by rw [e]; exact z.2.1) (by rw [← neg_sub, e]; exact z.2.2) v).trans ?_
    rw [← Subring.coe_mul, Shift.inv, Units.inv_mul]; simp [Over.mul, Tests.Filtration.of_one]
  let e (c) : M.obj (c + g) ≃ₗ[Y.Cᵐᵒᵖ] M.obj (c + g') := { (Over.mul M (c + g) (c + g') z.1.1).hom with
    invFun := (Over.mul M _ _ z.inv.1.1).hom, left_inv := back z (by abel), right_inv := back z.inv (by abel) }
  refine (Yoneda.len_congr (.piCongrRight (e <| a ·)) (.piCongrRight (e <| b ·)) fun v => funext fun j => ?_).symm
  refine (LinearMap.sum_apply ..).trans (.trans (Finset.sum_congr rfl fun i _ => ?_) ((congrArg (e (b j)) (LinearMap.sum_apply ..)).trans (map_sum ..)).symm)
  change (M.act _ _ _).hom ((Over.mul M (a i + g) (a i + g') z.1.1).hom (v i)) = (Over.mul M (b j + g) (b j + g') z.1.1).hom ((M.act _ _ (x j i)).hom (v i))
  simp only [Over.mul, add_sub_add_left_eq_sub]; exact ((Products.Shifted.central M (g' - g) (Y.all.cen (g' - g) z.1.1)).comm (by abel) (by abel) _ _).symm

theorem dim_shift (M : Y.Mod H) {a b : Deg H} (m : b - a ∈ principal Y H) : dim M b = dim M a := by
  have e (c : Deg H) : blockRank M (fun _ : Unit => c) (fun _ : Unit => c) (fun _ _ => 1) = dim M c :=
    (Yoneda.len_congr (g := .id) (.funUnique ..) (.funUnique ..) fun v => by simp [Model.block]).trans (congrArg Yoneda.mass LinearMap.range_id)
  simpa only [e, zero_add] using blockRank_shift M m (fun _ : Unit => 0) (fun _ : Unit => 0) fun _ _ => 1

end FormsAsCovers.Summit.Prime.Ends
