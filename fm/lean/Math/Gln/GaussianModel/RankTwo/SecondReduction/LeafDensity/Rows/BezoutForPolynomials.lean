import Gln.GaussianModel.RankTwo.Congruence.Rows.MarkedPoints.LengthContinuity
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.Rows.Bezout
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.PointExponent

noncomputable section
namespace RankTwoForms.Integers.Dense
open GaussianFoundations hiding lenAt
open GaussianFoundations.Galois Maass Planes Points Filter Topology Finset ValuedField Lin.Sub Rows
open Lattices hiding move
open Grid (lenAt zeros polys LocalRingAtPrime)
open scoped MatrixGroups
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} [F.Principal] {Λ : Levels W} {A : F.Pt → F.K.Sub Unit} {σ Θ δ : ℝ}

variable (F) in
structure Rows.Error (δ D : ℝ) where
  val : (F.I → G) → ℝ
  steady : Steady val
  mem (b) : val b ∈ Set.Icc 0 D
  le (w) : IsLaw w → w val ≤ δ

theorem Rows.Error.nonneg {D} (E : Error F δ D) (b) : 0 ≤ E.val b := (E.mem b).1

variable (A) in
def Rows.Follows (C : ℝ) (f : (F.I → G) → ℝ) : Prop := ∀ b b', ∀ η > 0, (∀ k, dist (A (onRow b' k)) (A (onRow b k)) ≤ η) → f b' ≤ f b + C * η

theorem IsKernel.steady (h : IsKernel A) {C f} (b : Bdd f) (near : Follows A C f) : Steady f := ⟨b, fun η e => by
  obtain ⟨η, e, small⟩ := exists_pos_mul_lt e C
  obtain ⟨δ, d, h⟩ := h.near η e
  exact ⟨δ, d, fun v b k => (near b (v * b) η e fun j => h v (onRow b j) k).trans (add_le_add_right small.le _)⟩⟩

theorem IsKernel.exists_error (h : IsKernel A) {ι : Type} [Nonempty ι] (f : ι → (F.I → G) → ℝ) (C D : ℝ) (m : ∀ j b, f j b ∈ Set.Icc 0 D)
    (near : ∀ j, Follows A C (f j)) (le : ∀ w, IsLaw w → ∀ j : _ → ι, (w fun b => f (j b) b) ≤ δ) : ∃ E : Error F δ D, ∀ j b, f j b ≤ E.val b := by
  have up (j b) : f j b ≤ ⨆ j, f j b := le_ciSup ⟨D, Set.forall_mem_range.2 fun j => (m j b).2⟩ j
  have mem (b) : ⨆ j, f j b ∈ Set.Icc 0 D := ⟨Real.iSup_nonneg fun _ => (m ..).1, ciSup_le fun _ => (m ..).2⟩
  refine ⟨⟨_, h.steady (.of_mem mem) fun b b' η e k => ciSup_le fun j => (near j b b' η e k).trans (add_le_add_left (up ..) _), mem,
    fun w l => le_of_forall_pos_le_add fun η e => ?_⟩, up⟩
  choose j k using fun b => exists_lt_of_lt_ciSup (sub_lt_self (⨆ j, f j b) e)
  have := l.1
  simpa using (w.mono (k · |>.le) ((Bdd.of_mem mem).sub (.const _)) (.of_mem fun _ => m ..)).trans (le w l j)

theorem Rows.tendsto_order {M : ℕ} (p : 0 < M) : Tendsto (fun n : ℕ => (M / n : ℝ)) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat _, (eventually_gt_atTop 0).mono fun _ _ => Set.mem_Ioi.2 (by positivity)⟩

theorem Rows.lenAt_le_add {β : Type} (s : Finset β) (p : 0 ≤ Θ) {Y : F.K.Mod Unit} (y : Y ≤ ball 0) (B B' : β → _) :
    lenAt s Θ Y B' ≤ lenAt s Θ Y B + ∑ k ∈ s, Θ * exc (B k) (B' k) := by
  have := Grid.within_inf (s := s) (Θ := Θ) (E := B) y; have := Grid.within_inf (s := s) (Θ := Θ) (E := B') y
  grw [lenAt, len_mono_right Y (inf_le_right (a := s.inf fun k => ball Θ ⊔ sub (B k))), len_inf_eq Y (s.inf fun k => ball Θ ⊔ sub (B k)) (s.inf fun k => ball Θ ⊔ sub (B' k)),
    len_finsetInf_le s (Y ⊓ s.inf fun k => ball Θ ⊔ sub (B k)) fun k => ball Θ ⊔ sub (B' k), lenAt]
  refine add_le_add_right (sum_le_sum fun k m => ?_) _
  grw [Congruence.Rows.len_sup_sub_le p (by grw [inf_le_left, y]; simp) _ (B k), len_of_le (inf_le_of_right_le (Finset.inf_le m)), zero_add]

theorem Rows.lenAt_polys_le {β : Type} (s : Finset β) (p : 0 < Θ) (l B) {u v : ℝ} (z : 0 ≤ u) (h : u ≤ v) (o : v ≤ 1) :
    lenAt s Θ (lat (polys F Λ l v)) B ≤ lenAt s Θ (lat (polys F Λ l u)) B + Θ * (v - u) := by
  have (v : ℝ) : HasLim fun i => (Λ.frame (l i)).polys Unit v := .of_on Λ.finite.countable fun i => Λ.sites_frame _ ▸ Frame.on_polys _
  have e : exc (polys F Λ l v) (polys F Λ l u) ≤ v - u := F.limit.excess_lim_le₂ (.of_forall fun i => by
    rw [excess_of_ge₂ (Acts.polys_mono _ h), Acts.rk_polys _ z (by simp; linarith), Acts.rk_polys _ (z.trans h) (by simpa)])
  have m : polys F Λ l u ≤ polys F Λ l v := F.limit.lim_le_lim fun _ => Acts.polys_mono _ h
  grw [← e, ← reducedExcess_le_excess (θ := Θ), mul_excMod, lenAt, len_eq_of_le_left (lat_mono m) _ (Grid.within_inf (lat_le_ball _)), add_comm, lenAt]
  refine add_le_add_right ((len_mono_right (lat (polys F Λ l v)) (sup_le_sup_left (Grid.ball_le_inf s Θ B) (lat (polys F Λ l u)))).trans_eq ?_) _
  rw [← len_inf_of_le (lat_le_ball _) (Z := sub _ ⊔ _), sup_comm (sub _), sup_inf_assoc_of_le _ (ball_le_ball p.le), sup_comm]; rfl

namespace IsPlain
variable (h : IsPlain Λ.sites A σ)
include h

theorem eventually_error (C : ℕ) (p : 0 < Θ) (o : 0 < δ) : ∀ᶠ M in atTop, ∀ᶠ n in atTop, ∃ E : Error F δ Θ, ∀ b {β : Type} (s : Finset β) (k : β → Rows.Int F), #s ≤ C * n →
    ∀ v ∈ Set.Icc 0 1, lenAt s Θ (lat (polys F Λ (low F M) v)) (fun j => zeros F Λ (low F M) (k j).val n ⊔ A (onRow b (k j))) ≤ σ * Θ * v + E.val b := by
  classical
  obtain ⟨d, -, main⟩ := h.bezout
  have small (c : ℝ) := (tendsto_const_div_atTop_nhds_zero_nat c).eventually_le_const (half_pos o)
  obtain ⟨J, hJ, fine⟩ := ((eventually_gt_atTop 0).and (small Θ)).exists
  filter_upwards [eventually_gt_atTop 0, small ((Θ + 1) * (Θ * σ) + J * (Θ * d)), tendsto_natCast_atTop_atTop.eventually_ge_atTop (J * (Θ + 1))] with M hM small big
  filter_upwards [eventually_gt_atTop 0, (tendsto_order hM).eventually (eventually_all.2 fun j : Fin J => main (j / J * M + Θ) (by positivity) (C * M))] with n hn main
  have hσ := h.mem.1
  have scale := Λ.scale_width (Nat.cast_pos.2 hM)
  have : Nonempty {S : Finset (Rows.Int F) // #S ≤ C * n} := ⟨∅, by simp⟩
  let f (z : {S : Finset (Rows.Int F) // #S ≤ C * n} × Set.Icc (0 : ℝ) 1) (b) :=
    (lenAt z.1.1 Θ (lat (polys F Λ (low F M) z.2)) (fun k => zeros F Λ (low F M) k.val n ⊔ A (onRow b k)) - σ * Θ * z.2)⁺
  have mem (z b) : f z b ∈ Set.Icc 0 Θ :=
    ⟨posPart_nonneg _, sup_le ((sub_le_self _ (mul_nonneg (by positivity) z.2.2.1)).trans (Grid.lenAt_le (lat_le_ball _) p.le)) p.le⟩
  refine (h.exists_error f ((C * n : ℕ) * Θ) Θ mem (fun z b b' η e k => sup_le ?_ (by positivity)) fun w l z => ?_).imp fun E e b β s k c v m => ?_
  · grw [← show _ ≤ f z b from le_posPart _, lenAt_le_add _ p.le (lat_le_ball _) (fun k : Rows.Int F => zeros F Λ (low F M) k.val n ⊔ A (onRow b k)),
      sum_le_card_nsmul _ _ (Θ * η) fun j _ => by grw [excess_sup_sup, excess_self₃, zero_add, excess_le_dist₂, dist_comm, k], nsmul_eq_mul, z.1.2]
    linarith
  swap
  · simpa [f, lenAt, inf_image, Function.comp_def, add_comm] using (le_posPart _).trans (e (⟨s.image k, card_image_le.trans c⟩, ⟨v, m⟩) b)
  have := l.1
  let g (j : Fin J) (b) := (M * len (ball 0) (ball Θ ⊔ collision (Λ.frame M) Unit (n : ℝ)⁻¹ A (j / J * M + Θ) b (z b).1) - (j / J * M + Θ + 1) * (Θ * σ))⁺
  have bdd (j) : Bdd (g j) := (((Bdd.const _).mul (.of_mem fun _ => len_collision_mem le_rfl (by positivity))).sub (.const _)).posPart
  have mean (j) : w (g j) ≤ Θ * d := by
    simpa [g, scale, gaussLen, fun B => (by simpa using len_target (ball 0 : F.K.Mod Unit) B p.le : len (ball 0) (ball Θ ⊔ sub B) = Θ * exc ⊤ B),
      excess_of_ge₂, h.rk_eq] using main j (Λ.frame M) (Λ.sites_frame _) Unit
      (by have : (j + 1 : ℝ) ≤ J := mod_cast j.2; rw [scale]; simp; field_simp; nlinarith) (n : ℝ)⁻¹ (by rw [scale]; ring) (C * n) (by push_cast; field_simp; rfl)
      Θ p (ball 0) le_rfl (ball Θ) (ball_le_ball p.le) (by simp) (by simp) (by simp) w l (z · |>.1) (z · |>.1.2)
  refine (w.mono (g := fun b => Θ / J + ((Θ + 1) * (Θ * σ) + ∑ j, g j b) / M) (fun b => sup_le ?_ (by positivity)) (.of_mem fun _ => mem ..)).trans ?_
  swap
  · simp only [Weight.map_add, Weight.div_const, Weight.const, Weight.IsMean.mass_eq, one_mul, Weight.map_sum]
    grw [sum_le_card_nsmul _ _ _ fun j _ => mean j]; simpa using add_le_add fine small
  obtain ⟨j, u, v⟩ : ∃ j : Fin J, (j / J : ℝ) ≤ (z b).2 ∧ (z b).2 - (j / J : ℝ) ≤ 1 / J := by
    obtain ⟨v, a, c⟩ := (z b).2
    refine ⟨⟨⌊v * J⌋₊ ⊓ (J - 1), by omega⟩, (div_le_iff₀ (by positivity)).2 (le_trans (by simp) (Nat.floor_le (by positivity))), ?_⟩
    field_simp; push_cast [Nat.cast_pred hJ]
    exact sub_le_comm.1 (le_min (Nat.sub_one_lt_floor _).le (by nlinarith [J.cast_nonneg (α := ℝ)]))
  grw [lenAt_polys_le _ p _ _ (by positivity) u (z b).2.2.2, v, ← u, lenAt_le_dilate (fun k => k) hM p.le (by positivity) fun _ => h.off _,
    ← single_le_sum (f := (g · b)) (fun _ _ => posPart_nonneg _) (mem_univ j), ← show _ ≤ g j b from le_posPart _]
  simp only [collision, condition, Far.explicit, Grid.zeros, Acts.kernel, Acts.polys_eq_top _ (show (Nat.card Unit : ℝ) ≤ 1 by simp), top_inf_eq, pow_unit]
  exact le_of_eq (by field_simp; ring)

theorem leaf_bezout (C : ℕ) (p : 0 < Θ) (o : 0 < δ) : ∀ᶠ M in atTop, ∀ᶠ n in atTop, ∃ e : G → ℝ, Continuous e ∧ Bdd e ∧ (∀ g, 0 ≤ e g) ∧
    (∀ g, ∫ θ in Adele.cell 1, e (g * slide θ) ≤ δ) ∧ ∀ g {β : Type} (s : Finset β) (k : β → Slope F), #s ≤ C * n → ∀ v ∈ Set.Icc 0 1,
      lenAt s Θ (lat (polys F Λ (low F M) v)) (fun j => zeros F Λ (low F M) (fun i => (k j).val i) n ⊔ A fun i => (g * fricke, -(intEmb (F.p i).gen * (k j).val i))) ≤
        σ * Θ * v + e g := (h.eventually_error C p o).mono fun M k => k.mono (fun n ⟨E, e⟩ => by
  refine ⟨_, E.steady.continuous, E.steady.bdd.comp _, fun _ => E.nonneg _, fun g => E.steady.leaf g ▸ E.le _ (isLaw_leaf g), fun g β s k c v m => ?_⟩
  refine le_of_eq_of_le (congrArg _ (funext fun j => ?_)) (e (fun _ => g * fricke) s (k · |>.num) c v m)
  exact congrArg₂ _ (zeros_num F ..).symm (h.congr ((k j).toQbar_num.mono fun i e => ⟨1, by simp [Int.val, e]⟩)))

end IsPlain

namespace Rows
variable (γ : F.I → IntMat) (y x : Slope F)

def Starts : Prop := ∀ i, intEmb (γ i 0 0) = y.val i * intEmb (γ i 1 0)

def coordinate : Int F := fun i => Ring.inverse (x.num i - y.num i)

def factor : Int F := fun i => Ring.inverse (algebraMap _ (LocalRingAtPrime (F.p i)) (γ i 1 0))

def gain : Int F := fun i => algebraMap _ (LocalRingAtPrime (F.p i)) (γ i).det * factor γ i ^ 2

def direction : Int F := fun i => gain γ i * coordinate y x i + factor γ i * algebraMap _ (LocalRingAtPrime (F.p i)) (γ i 1 1)

theorem isUnit_det (p : RayPrime) (γ : IntMat) : IsUnit (algebraMap _ (LocalRingAtPrime p) γ.det) := LocalRingAtPrime.isUnit_iff.2 (IntMat.residue_ne p γ.det_dvd)

theorem starts_long {g : G} (h : coord g 1 1 ≠ 0) : Starts (F := F) (fun _ => coord g * .fricke) (.ofRat (rowOf g)) := fun _ =>
  mul_left_cancel₀ (intEmb_ne ((coord g).carry_ne .fricke)) <| by
    rw [mul_left_comm]; simp only [← map_mul, IntMat.mul_entry]; simp [emb_rowOf, intEmb_ne h, ← mul_assoc]

theorem starts_random (y : F.I → ℕ) : Starts (fun i => .upper (y i : FldInt) * .fricke) (.ofNat y) := fun _ => by simp

variable {γ y x} (r : Starts γ y)
include r

theorem Starts.factor : ∀ᶠ i in F.𝒰, algebraMap _ (LocalRingAtPrime (F.p i)) (γ i 0 0) = y.num i * algebraMap _ (LocalRingAtPrime (F.p i)) (γ i 1 0) ∧ factor γ i * algebraMap _ (LocalRingAtPrime (F.p i)) (γ i 1 0) = 1 := y.toQbar_num.mono fun i e => by
  have : algebraMap _ (LocalRingAtPrime (F.p i)) (γ i 0 0) = y.num i * algebraMap _ (LocalRingAtPrime (F.p i)) (γ i 1 0) := toQbar_injective _ (by simpa [e] using r i)
  refine ⟨this, Ring.inverse_mul_cancel _ (isUnit_of_dvd_unit ?_ (isUnit_det _ (γ i)))⟩
  simp only [← IntMat.det_eq, map_sub, map_mul, this]
  exact ((dvd_mul_left ..).mul_right _).sub (dvd_mul_left ..)

theorem Starts.isUnit : ∀ᶠ i in F.𝒰, IsUnit (gain γ i) := r.factor.mono fun _ h => (isUnit_det ..).mul (.pow _ (.of_mul_eq_one _ h.2))

theorem Starts.moebius (d : x.Apart y) :
    ∀ᶠ i in F.𝒰, (-algebraMap _ (LocalRingAtPrime (F.p i)) (γ i 1 0) * direction γ y x i + algebraMap _ (LocalRingAtPrime (F.p i)) (γ i 1 1)) * x.num i = -algebraMap _ (LocalRingAtPrime (F.p i)) (γ i 0 0) * direction γ y x i + algebraMap _ (LocalRingAtPrime (F.p i)) (γ i 0 1) := by
  filter_upwards [r.factor, d.isUnit] with i ⟨a, b⟩ u
  have u : coordinate y x i * _ = 1 := Ring.inverse_mul_cancel _ u
  simp only [direction, gain, ← IntMat.det_eq, map_sub, map_mul, a]
  grind only

theorem Starts.eq_cross (h : IsKernel A) (b : G) (d : x.Apart y) : A (onRow (fun i => b * ofInt (γ i)) (direction γ y x)) = A (cross b y x) := h.eq_cross d <| by
  filter_upwards [r.moebius d, x.toQbar_num, r.factor] with i e c ⟨_, u⟩
  have n := LocalRingAtPrime.isUnit_iff.1 (.of_mul_eq_one_right _ u)
  refine ⟨γ i, -(direction γ y x).val i, by simp, ?_, by simpa [c] using congrArg (LocalRingAtPrime.toQbar _) e⟩
  rw [Slope.res, HasResidue.eq ⟨_, _, n, (r i).symm, div_mul_cancel₀ _ n⟩, div_mul_cancel₀ _ n]

end Rows

namespace IsPlain
variable (h : IsPlain Λ.sites A σ)
include h

theorem rowBezout (p : 0 < Θ) (o : 0 < δ) : ∀ᶠ M in atTop, ∀ᶠ n in atTop, ∃ E : Error F δ Θ, ∀ b γ y, Starts γ y →
    RowBezout Λ A σ M n Θ b y (E.val fun i => b * ofInt (γ i)) :=
  (h.eventually_error 2 p o).mono fun M k => k.mono fun n => .imp fun E e b γ y r S c _ d v m => by
    refine le_of_eq_of_le ?_ (e _ S (direction γ y) c v m)
    rw [Rows.lenAt_moebius (y := Slope.num) _ _ _ _ (.of_forall fun i => isUnit_of_dvd_unit ⟨-1, by simp only [← IntMat.det_eq, map_sub, map_mul]; ring⟩ (isUnit_det _ (γ i)))
      (fun x m => r.moebius (d x m)) p.le m fun _ => h.off _]
    rw [total, lenAt, van]
    exact congrArg _ (inf_congr rfl fun x m => by rw [r.eq_cross h.1 b (d x m), ← zeros_num])

theorem longRows : LongRows Λ A σ := fun _ p _ o => (h.rowBezout p o).mono fun _ k => k.mono fun _ ⟨E, e⟩ =>
  ⟨_, .of_eventually (.of_forall (E.steady.small_leaf E.nonneg E.le)), fun g n => by simpa [← mul_assoc] using e (basis g) _ _ (starts_long n)⟩

theorem randomRows : RandomRows Λ A σ := fun _ p _ o => (h.rowBezout p (half_pos o)).mono fun _ k => k.mono fun _ ⟨E, e⟩ =>
  ⟨fun l y => E.val fun i => rowBasis l (y i), fun _ => E.steady.bdd.comp _,
    .of_eventually ((eventually_small_line F p (half_lt_self o)).mono fun _ k => k _ E.steady E.mem (E.le _ isLaw_random)), fun _ y => e _ _ _ (starts_random y)⟩

end IsPlain
end RankTwoForms.Integers.Dense
