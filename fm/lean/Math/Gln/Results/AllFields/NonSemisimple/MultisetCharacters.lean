import Gln.Results.AllFields.NonSemisimple.Steps
import Gln.Results.AllFields.NonSemisimple.GradedTraces

set_option autoImplicit false

open Matrix Module Finset WeilDeligneTheory WeilDeligneTheory.P CharactersWithLocalConditions
open SymmetricPowerDeduction.Loc (sup parameterDim)

noncomputable section
namespace SectionsAndComplements.Close.Gs
namespace Cut
variable {x : Pt} {n : ℕ}

def char (x : Pt) : Multiset (BoundedIrreducibleWeilCharacter x.k x.P × ℝ) →+ (G → ℂ) :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun a => a.1.1 * nrm x.k x.P a.2)

def points (x : Pt) (j : ℕ) : Multiset ((BoundedIrreducibleWeilCharacter x.k x.P × ℕ) × ℝ) →+ Multiset (BoundedIrreducibleWeilCharacter x.k x.P × ℝ) where
  toFun φ := φ.bind fun a => (Multiset.range (a.1.2 + 1 - j)).map fun i : ℕ => (a.1.1, a.2 + (a.1.2 : ℝ) / 2 - i)
  map_zero' := rfl
  map_add' _ _ := Multiset.add_bind _ _ _

def image (V : WeilDeligneRep₂ x.k x.P ℂ n) (j : ℕ) : G → ℂ := subgroupExtendByZero₃ fun w : x.W => tO (L (V.ρ w)) (LinearMap.range (L V.N ^ j))

theorem char_inj : Function.Injective (char x) := (dec' weil).inj x

def point (c : BoundedIrreducibleWeilCharacter x.k x.P × ℝ) : (locOf x).Irr × ℝ := ((c.1, 0), c.2)

theorem cut_eq (j : ℕ) (φ : Par x) : cut j φ = (points x j φ).map point := by
  refine Eq.trans ?_ (Multiset.map_bind φ _ point).symm
  exact Multiset.bind_congr fun a _ => (Multiset.map_map point (fun i : ℕ => (a.1.1, a.2 + (a.1.2 : ℝ) / 2 - i)) _).symm

theorem sup_eq (φ : Par x) : sup φ = cut 0 φ :=
  Multiset.bind_congr fun a _ => Multiset.map_congr rfl fun i _ => Prod.ext rfl <| by
    show a.2 + ((((a.1.2 + 1 : ℕ) : ℝ) - 1) / 2 - i) = a.2 + (a.1.2 : ℝ) / 2 - i
    push_cast; ring

theorem dim_eq (M : Multiset (BoundedIrreducibleWeilCharacter x.k x.P × ℝ)) : (parameterDim (l := locOf x) (M.map point) : ℂ) = char x M 1 := by
  refine Eq.trans ?_ (multiset_map_sum_apply₃ M _ 1).symm
  refine (congrArg (fun t : Multiset ℕ => (t.sum : ℂ)) (Multiset.map_map _ _ _)).trans ?_
  rw [Nat.cast_multiset_sum, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun c _ => ?_)
  obtain ⟨m, -, h⟩ := c.1.isB (b := False)
  show ((⌊(c.1.1 1).re⌋₊ * (0 + 1) : ℕ) : ℂ) = c.1.1 1 * nrm x.k x.P c.2 1
  simp [h.one, nrm, deg_one weil]

theorem char_line (j m : ℕ) (M : Multiset (BoundedIrreducibleWeilCharacter x.k x.P × ℝ)) :
    char x (points x j (M.map fun c => ((c.1, m), c.2 - (m : ℝ) / 2))) = char x M * ∑ i ∈ range (m + 1 - j), nrm x.k x.P (-i) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons c M ih =>
    rw [← Multiset.singleton_add, Multiset.map_add, map_add, map_add, ih, map_add, add_mul]
    congr 1
    have ap (M) : char x M = (M.map fun a => a.1.1 * nrm x.k x.P a.2).sum := rfl
    refine (congrArg (char x) (Multiset.singleton_bind _ _)).trans ?_
    rw [ap, ap, Multiset.map_map, Multiset.map_singleton, Multiset.sum_singleton, mul_sum]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun i _ => ?_)
    show c.1.1 * nrm x.k x.P (c.2 - (m : ℝ) / 2 + (m : ℝ) / 2 - i : ℝ) = c.1.1 * nrm x.k x.P c.2 * nrm x.k x.P (-i)
    rw [mul_assoc, ← nrm_add weil]
    congr 2
    push_cast; ring

theorem char_points (V : WeilDeligneRep₂ x.k x.P ℂ n) (j : ℕ) : char x (points x j V.par) = image V j := by
  have prim (m) : char x (dec x.k x.P (V.prim m)) = V.prim m := let ⟨_, h⟩ := isSmoothCharacterBounded_prim V m; h.dec weil
  rw [WeilDeligneRep₂.par, map_sum, map_sum]
  simp only [char_line, prim]
  funext g
  rw [Finset.sum_apply]
  by_cases hg : g ∈ x.W
  · lift g to x.W using hg
    rw [image, subgroupExtendByZero_coe, tO_range (rel V g) (nu_ne ℂ x _) (N_pow V)]
    refine sum_congr rfl fun m _ => ?_
    rw [Pi.mul_apply, prim_eq, Finset.sum_apply]
    simp only [nrm_neg]
  · simp [WeilDeligneRep₂.prim, image, subgroupExtendByZero_of_not_mem _ hg]

theorem image_one (V : WeilDeligneRep₂ x.k x.P ℂ n) (j : ℕ) : image V j 1 = (V.N ^ j).rank := by
  refine (subgroupExtendByZero_coe _ (1 : x.W)).trans ?_
  rw [map_one, ← L_pow, L, Matrix.mulVecLin_one, tO]
  exact (dite_eq_left fun _ h => h).trans (LinearMap.trace_id ℂ _)

variable {V : WeilDeligneRep₂ x.k x.P ℂ n} {s : ℕ} {d : Fin s → ℕ} {e : (Σ i, Fin (d i)) ≃ Fin n} {U : ∀ i, WeilDeligneRep₂ x.k x.P ℂ (d i)}

theorem points_blocks (hN : Blocks e V.N fun i => (U i).N) (hρ : ∀ w, Blocks e (V.ρ w) fun i => (U i).ρ w) (j : ℕ) :
    ∃ M, points x j V.par = points x j (∑ i, (U i).par) + M ∧ (j = 0 → M = 0) := by
  let θ (i) : G → ℂ := subgroupExtendByZero₃ fun w : x.W => tO (L ((U i).ρ w)) (piece e (LinearMap.range (L V.N ^ j)) i) -
    tO (L ((U i).ρ w)) (LinearMap.range (L (U i).N ^ j))
  have isCh (i) : char x (dec x.k x.P (θ i)) = θ i := by
    obtain ⟨m, h⟩ := exists_chA_subquotient (coef_iff_smooth_and_bounded.2 ⟨(U i).smooth, False.elim⟩ : Coef (AA False x.k x.P) (U i).ρ)
      (fun w => st_range (rel (U i) w) j) (fun w => st_piece (hρ w) (st_range (rel V w) j) i) (range_le hN j i)
    exact (isSmoothCharacterBounded_iff.2 ⟨_, h, rfl⟩).dec weil
  refine ⟨∑ i, dec x.k x.P (θ i), char_inj ?_, fun j0 => char_inj ?_⟩
  · simp only [map_add, map_sum, isCh, char_points]
    funext g
    by_cases hg : g ∈ x.W
    · simp only [Pi.add_apply, Finset.sum_apply, image, θ, subgroupExtendByZero_of_mem₂ _ hg, ← sum_add_distrib, add_sub_cancel]
      exact tO_pieces (hρ _) (st_range (rel V _) j)
    · simp [image, θ, subgroupExtendByZero_of_not_mem _ hg]
  · have all (i) : piece e (LinearMap.range (L V.N ^ j)) i = LinearMap.range (L (U i).N ^ j) :=
      le_antisymm (fun v _ => ⟨v, by rw [j0]; rfl⟩) (range_le hN j i)
    simp only [map_sum, isCh, map_zero]
    simp only [θ, all, sub_self]
    exact sum_eq_zero fun _ _ => subgroupExtendByZero_zero
end Cut
open SectionsAndComplements.Close.Gs.Cut

theorem st_cut : St_cut := fun x n V => by
  refine ⟨fun j => ⟨?_, fun V' h => ?_⟩, fun s d e U hN hρ => ⟨?_, fun j => ?_⟩⟩
  · refine Nat.cast_injective (R := ℂ) ?_
    rw [← image_one, ← char_points, ← dim_eq]
    exact congrArg (fun φ => (parameterDim φ : ℂ)) (cut_eq j V.par).symm
  · refine (cut_eq j V.par).trans ((congrArg _ (char_inj ((char_points V j).trans (Eq.trans ?_ (char_points V' j).symm)))).trans (cut_eq j V'.par).symm)
    refine congrArg subgroupExtendByZero₃ (funext fun w => ?_)
    rw [← L_pow, ← L_pow]
    exact h w
  · obtain ⟨M, h, z⟩ := points_blocks hN hρ 0
    rw [z rfl, add_zero] at h
    exact ((sup_eq _).trans (cut_eq 0 _)).trans ((congrArg _ h.symm).trans ((sup_eq V.par).trans (cut_eq 0 V.par)).symm)
  · obtain ⟨M, h, -⟩ := points_blocks hN hρ j
    exact (cut_eq j _).trans_le ((Multiset.map_le_map ((Multiset.le_add_right _ M).trans_eq h.symm)).trans_eq (cut_eq j V.par).symm)

end SectionsAndComplements.Close.Gs
