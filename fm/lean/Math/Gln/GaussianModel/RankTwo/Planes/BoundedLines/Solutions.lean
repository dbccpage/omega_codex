import Gln.GaussianModel.RankTwo.Planes.BoundedLines.Binomials
import Gln.GaussianModel.RankTwo.Planes.BoundedLines.SmallIntegers
import Gln.GaussianModel.RankTwo.Planes.Codes.ColouredCells
import Gln.GaussianModel.RankTwo.Planes.ColouredLattices.GaussianMarkings
import Gln.GaussianModel.Foundations.Classes.DirectSums

noncomputable section
namespace RankTwoForms.Planes.Bounded
open GaussianFoundations Maass Lin.Sub Lattices Pascal Codes Matrix Finset
open Letters (Colour Level Place place Steady)
open Adele (cellSize cellSize_pos one_le_cellSize)
variable {μ T X : Type} [Fintype μ] {n : Ideal FldInt}

def corner (Γ : Grid) (t : Γ.Tile n) : Place n := (coord.symm fun j => t.1 j * Γ.mesh, t.2)
def centre (Γ : Grid) := coord.symm fun _ => Γ.side / 2
def reach (ϱ : ℝ) : ℝ := 2 * (cellSize * ϱ + 1)

theorem two_le_reach {ϱ} (p : 0 < ϱ) : 2 ≤ reach ϱ := by unfold reach; linarith [mul_pos cellSize_pos p]

def Fine (Z : Matrix (Fin 2) (Fin 2) Arch) : Prop := ∀ y, ∃ a, ‖y + lat Z a‖ ≤ 2⁻¹

structure Typical (Γ : Grid) (Z : Matrix (Fin 2) (Fin 2) Arch) (k : Level n) (η : ℝ) (θ : Finset (Pt × Γ.Tile n)) : Prop where
  norm_le : ∀ a ∈ θ, ‖lat Z a.1‖ ≤ reach Γ.side
  close : ∃ u : Place n, ∀ a ∈ θ, u.2 + colour k a.1 = a.2.2 ∧ dist (u.1 + lat Z a.1) (corner Γ a.2).1 ≤ η
  full (a) : cellSize * (‖lat Z a - centre Γ‖ + 2) < Γ.side / 2 → ∃ t, (a, t) ∈ θ
  inj : Set.InjOn Prod.fst (θ : Set (Pt × Γ.Tile n))

variable {Γ : Grid} {Z : Matrix (Fin 2) (Fin 2) Arch} {ε η δ ρ S W : ℝ} {θ : Finset (Pt × Γ.Tile n)} {R : ℕ} {k : Level n}

def square (R : ℕ) : Finset Pt := Fintype.piFinset fun _ => (Adele.finite_ball 0 R).toFinset

theorem mem_square {a : Pt} : a ∈ square R ↔ ∀ i, ‖toArch (a i)‖ ≤ R := by simp [square, norm_toAdele]

theorem exists_typical [Letters.Clear n] (k : Level n) (o : Colour n) (r : ∀ a, ‖lat Z a‖ ≤ reach Γ.side → a ∈ square R) {u} (h : ‖u‖ ≤ 1) {σ : Arch} (near : ‖σ - 1‖ ≤ ε)
    (small : ε * reach Γ.side ≤ 1) (l : cellSize * Γ.mesh + ε * reach Γ.side ≤ η) :
    ∃ θ ⊆ square R ×ˢ univ, Typical Γ Z k η θ ∧ ∀ a t, (a, t) ∈ θ ↔ Γ.In t.1 (u + σ • lat Z a) ∧ o + colour k a = t.2 := by
  classical
  have m := Γ.mesh_pos
  have e0 := (norm_nonneg _).trans near
  have d a : ‖(σ - 1) • lat Z a‖ ≤ ε * ‖lat Z a‖ := by grw [norm_smul_le, near]
  have split a : u + σ • lat Z a = u + lat Z a + (σ - 1) • lat Z a := by module
  have nr {a t} (i : Γ.In t (u + σ • lat Z a)) : ‖lat Z a‖ ≤ reach Γ.side := by
    have : ‖u + σ • lat Z a - (σ - 1) • lat Z a - u‖ ≤ cellSize * Γ.side + ε * ‖lat Z a‖ + 1 := by grw [norm_sub_le, norm_sub_le, i.norm_le, d, h]
    rw [split, add_sub_cancel_right, add_sub_cancel_left] at this
    grw [← two_le_reach Γ.side_pos] at small
    unfold reach; nlinarith [norm_nonneg (lat Z a)]
  let θ : Finset (Pt × Γ.Tile n) := {a ∈ square R ×ˢ (univ : Finset (Γ.Tile n)) | Γ.In a.2.1 (u + σ • lat Z a.1) ∧ o + colour k a.1 = a.2.2}
  have e a : a ∈ θ ↔ Γ.In a.2.1 (u + σ • lat Z a.1) ∧ o + colour k a.1 = a.2.2 := by simpa [θ] using fun i _ => r _ (nr i)
  refine ⟨θ, filter_subset .., ⟨fun a i => nr ((e a).1 i).1, ⟨(u, o), fun a i => ⟨((e a).1 i).2, ?_⟩⟩, fun a big => ?_, ?_⟩, fun _ _ => e _⟩
  · have i := ((e a).1 i).1
    refine (dist_triangle_left _ _ (u + σ • lat Z a.1)).trans (le_trans ?_ ((add_comm ..).trans_le l))
    simp only [dist_eq_norm]
    refine add_le_add (by grw [split, add_sub_cancel_left, d, nr i]) (norm_le_of_coord fun j => ?_)
    simp only [map_sub, corner, LinearEquiv.apply_symm_apply, Pi.sub_apply]
    exact abs_le.2 ⟨by linarith [i j], by linarith [i j]⟩
  · have := cellSize_pos
    have b : ‖lat Z a‖ ≤ reach Γ.side := by
      grw [← sub_add_cancel (lat Z a) (centre Γ), norm_add_le, norm_le_of_coord (u := centre Γ) (r := Γ.side / 2) fun _ => by simp [centre, abs_of_pos, Γ.side_pos], reach]
      nlinarith [one_le_cellSize, Γ.side_pos, norm_nonneg (lat Z a - centre Γ)]
    obtain ⟨t, i⟩ := Γ.exists_in (u := u + σ • lat Z a) fun j => by
      have : |coord (u + (σ - 1) • lat Z a + (lat Z a - centre Γ)) j| < Γ.side / 2 := by grw [abs_coord_le, norm_add₃_le, h, d, b, small]; linarith
      simp only [split, map_add, map_sub, centre, LinearEquiv.apply_symm_apply, Pi.add_apply, Pi.sub_apply, abs_lt] at this ⊢
      constructor <;> linarith
    exact ⟨(t, o + colour k a), (e _).2 ⟨i, rfl⟩⟩
  · rintro ⟨a, t⟩ i ⟨_, t'⟩ i' ⟨⟩
    have {t t'} (i : (a, t) ∈ θ) (i' : (a, t') ∈ θ) : t.1 ≤ t'.1 := fun j => by
      have := (((e _).1 i).1 j).1.trans_lt (((e _).1 i').1 j).2
      rw [← add_one_mul, mul_lt_mul_iff_of_pos_right m] at this
      exact Nat.le_of_lt_add_one (mod_cast this)
    rw [Prod.ext ((this i i').antisymm (this i' i)) (((e _).1 i).2.symm.trans ((e _).1 i').2)]

variable {τ : Scale} {Q : Width τ} {L : Lin} [World L] {𝒲 : AllFields τ L} (F : Frame 𝒲 Q)

def Thin (Y : Place n → L.Sub Unit) (Z : Matrix (Fin 2) (Fin 2) Arch) (k : Level n) (R : ℕ) (κ δ : ℝ) : Prop :=
  ∀ (u : Place n) (X : Finset Pt) (ι : Type) [Finite ι] (f : Pt → L.Map ι Unit),
  (∀ a, On ∅ (f a).graph) → X ⊆ square R → ∀ ν, (∀ z (X' : Finset Pt), (∀ t, z + (2 : FldInt) • t ∈ X → z + (2 : FldInt) • t ∈ X') → rk (X'.inf fun a => (f a).ker) ≤ ν) →
    rk (X.inf fun a => (f a).preimage (Y (u + place Z k a))) ≤ κ * Nat.card ι + δ + 2 ^ (2 * fldDeg) * ν

theorem thin_of_sparse {Y : Place n → L.Sub Unit} {κ} (s : Letters.Sparse Y Z k R κ δ) : Thin Y Z k R κ δ := fun u X ι _ f o l ν H => by
  refine (s u X ι f o fun a m => mem_square.1 (l m)).trans (add_le_add le_rfl ((sum_le_sum fun e _ =>
    H (fun j => intBasis.equivFun.symm fun i => (e j i).val) _ fun t m => mem_filter.2 ⟨m, fun j i => ?_⟩).trans (by simp [← pow_mul, mul_comm])))
  rw [← intBasis.equivFun_apply]
  simp only [two_smul, Pi.add_apply, map_add, LinearEquiv.apply_symm_apply, Int.cast_add, ← two_mul ((_ : ℤ) : ZMod 2), show (2 : ZMod 2) = 0 from rfl]; simp

abbrev lin (c : μ → FldInt) : L.Map μ Unit := form fun m => const F (intEmb (c m))

def sols (f : X → μ → FldInt) (Y : T → L.Sub Unit) (θ : Finset (X × T)) : L.Sub μ := θ.inf fun a => (lin F (f a.1)).preimage (Y a.2)

theorem sols_mem {P : Class L} (c : ∀ c, P.HasMap (const F c)) {Y : T → L.Sub Unit} (y : ∀ t, P (Y t)) {f : X → μ → FldInt} {θ} : P (sols F f Y θ) :=
  Class.finsetInf _ fun _ _ => (hasMap_form fun _ => c _).preimage (y _)

theorem excess_inf_preimage_le_card {α : Type} (s : Finset α) (f : α → L.Map μ Unit) {Y Y' : α → L.Sub Unit} (h : ∀ a ∈ s, dist (Y a) (Y' a) ≤ δ) :
    exc (s.inf fun a => (f a).preimage (Y a)) (s.inf fun a => (f a).preimage (Y' a)) ≤ #s * δ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [forall_mem_cons] at h
    grw [inf_cons, inf_cons, excess_inf_inf, ih h.2, Lin.Map.excess_preimage_le₄, excess_le_dist₂, h.1]; simp; linarith

variable (Z R S W ρ) in
def nullity : ℝ := rk (({a ∈ square R | ‖lat Z a‖ ≤ ρ} : Finset _).inf fun a => (lin F (pascal S W a)).ker)

namespace Typical
variable (h : Typical Γ Z k η θ) (r : ∀ a, ‖lat Z a‖ ≤ reach Γ.side → a ∈ square R)
include h

theorem rk_class (s : 0 < S) (w : 0 < W) (fine : Fine Z) (l : cellSize * (2 * ρ + 3) < Γ.side / 2) (z) {X : Finset Pt}
    (sub : ∀ a t, (z + (2 : FldInt) • a, t) ∈ θ → z + (2 : FldInt) • a ∈ X) : rk (X.inf fun a => (lin F (pascal S W a)).ker) ≤ nullity Z ρ S W R F := by
  obtain ⟨y, hy⟩ := fine ((2⁻¹ : ℝ) • (lat Z z - centre Γ))
  obtain ⟨c, c', inv, hc⟩ := exists_double s w (z + (2 : FldInt) • y)
  let G : L.Map (triangle S W) (triangle S W) := .comp (.ofMat (.pull (·, ()))) (.tuple fun l => form (const F <| c · l))
  have eq (e : _ → _) x : form (const F <| e ·) (G x) = form (fun m => const F (∑ l, c m l * e l)) x := by
    have row l : (fun _ => G x l) = form (const F <| c · l) x := by simp [G]
    simp only [form_apply, row, map_sum, mul_comm (c _ _), map_mul, Lin.Map.sum_apply, Lin.Map.mul_apply]; exact sum_comm
  have inj x (q : G x = 0) : x = 0 := funext fun m => by
    have := eq (c' · m) x
    simp only [← Matrix.mul_apply, inv, q, map_zero] at this
    rw [form_apply, sum_eq_single m (fun _ _ n => by simp [n]) (by simp)] at this
    simpa using congrFun this.symm ()
  rw [← G.rk_exact, show G.ker = ⊥ from le_bot_iff.1 fun x m => inj x (by simpa using m), inf_bot_eq, rk_bot, zero_add]
  refine rk_mono (Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 (mem_finsetInf.2 fun t k => ?_))
  obtain ⟨u, i⟩ := h.full (z + (2 : FldInt) • (y + t)) <| by
    have := cellSize_pos
    rw [show lat Z _ - centre Γ = (2 : ℝ) • ((2⁻¹ : ℝ) • (lat Z z - centre Γ) + lat Z y + lat Z t) by simp only [two_smul FldInt, map_add]; module]
    grw [norm_smul, norm_add_le, hy, (mem_filter.1 k).2, Real.norm_two]; linarith
  simpa only [Lin.Map.mem_preimage, eq, hc, smul_add, add_assoc] using mem_finsetInf.1 m _ (sub _ _ i)

include r

theorem card_le : (#θ : ℝ) ≤ #(square R) := mod_cast card_le_card_of_injOn Prod.fst (fun a m => r _ (h.norm_le a m)) h.inj

theorem nullity_le : nullity Z (reach Γ.side) S W R F ≤ rk (sols F (pascal S W) ⊥ θ) :=
  rk_mono (Finset.le_inf fun a m => inf_le (mem_filter.2 ⟨r _ (h.norm_le a m), h.norm_le a m⟩))

theorem le_rk {E : Place n → L.Sub Unit} {p : ℝ} (d : 0 ≤ δ) (e : ∀ u, rk (E u) = p) (o : ∀ u, On F.sitesᶜ (E u)) (c : Steady E Z k R η δ) :
    #(triangle S W) * p ≤ rk (sols F (pascal S W) (E ∘ corner Γ) θ) + #(square R) * δ := by
  obtain ⟨u, l⟩ := h.close
  grw [← h.card_le r, ← excess_inf_preimage_le_card θ (lin F <| pascal S W ·.1) fun a m => c u (corner Γ a.2) a.1 (mem_square.1 (r _ (h.norm_le a m))) (l a m).1 (l a m).2]
  refine le_trans (le_of_eq_of_le (b := rk ((E u).pow (triangle S W))) (by simp [e]) (rk_mono ?_)) (rk_le_rk_add_excess ..)
  refine Finset.le_inf fun _ _ x m => ?_
  rw [Lin.Map.mem_preimage, form_apply, ← pow_unit (E u)]
  exact sum_mem fun l _ => F.op_mem_pow _ _ (.scalar (Adm.const _)) (F.stable (o u)) (mem_pow.2 fun _ => mem_pow.1 m l)

theorem rk_le {Y : Place n → L.Sub Unit} {κ : ℝ} (s : 0 < S) (w : 0 < W) (fine : Fine Z) (side : cellSize * (2 * ρ + 3) < Γ.side / 2) (d : 0 ≤ δ) (thin : Thin Y Z k R κ δ)
    (c : ∀ u u', u.2 = u'.2 → dist u.1 u'.1 ≤ η → dist (Y u) (Y u') ≤ δ) :
    rk (sols F (pascal S W) (Y ∘ corner Γ) θ) ≤ κ * #(triangle S W) + δ + 2 ^ (2 * fldDeg) * nullity Z ρ S W R F + #(square R) * δ := by
  classical
  obtain ⟨u, l⟩ := h.close
  grw [← h.card_le r, ← excess_inf_preimage_le_card θ (lin F <| pascal S W ·.1) fun a m => (dist_comm ..).trans_le (c (u + place Z k a.1) (corner Γ a.2) (l a m).1 (l a m).2)]
  refine (rk_le_rk_add_excess ..).trans (add_le_add ?_ le_rfl)
  have := thin u (θ.image Prod.fst) _ (lin F <| pascal S W ·) (fun _ => hasMap_form fun _ => on_const ..) (image_subset_iff.2 fun a m => r _ (h.norm_le a m))
    (nullity Z ρ S W R F) fun z X sub => h.rk_class F s w fine side z fun a t m => sub a (mem_image_of_mem _ m)
  rwa [inf_image, Nat.card_eq_finsetCard] at this

end Typical
end RankTwoForms.Planes.Bounded
