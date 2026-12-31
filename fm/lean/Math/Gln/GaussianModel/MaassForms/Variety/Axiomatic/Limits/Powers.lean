import Gln.GaussianModel.MaassForms.Variety.Axiomatic.Limits.Order
import Gln.GaussianModel.MaassForms.Variety.Limit.VolumeUpperBound

namespace Maass.Varieties.Printed.Limits
open GaussianFoundations Filter Topology
open Fintype (card)
noncomputable section
set_option linter.unusedSectionVars false

open scoped NNReal
open Volume NefSum

def RootLe (d : ℕ) (h : ℝ → ℝ) (v : ℝ) : Prop := ∀ r > 0, v < r ^ d → ∀ ⦃α : Type⦄ ⦃s : Finset α⦄ ⦃c L⦄, Under d s c L → ∑ j ∈ s, c j * h (L j) ≤ r

namespace RootLe
variable {d : ℕ} {h : ℝ → ℝ} {v v' r Λ : ℝ}

theorem mono (b : RootLe d h v) (l : v ≤ v') : RootLe d h v' := fun r p lt => b r p (l.trans_lt lt)

theorem le (b : RootLe d h v) (d0 : d ≠ 0) (p : 0 ≤ r) (l : v ≤ r ^ d) {α : Type} {s : Finset α} {c L} (u : Under d s c L) : ∑ j ∈ s, c j * h (L j) ≤ r :=
  le_of_forall_gt_imp_ge_of_dense fun r' lt => b r' (p.trans_lt lt) (l.trans_lt (pow_lt_pow_left₀ lt p d0)) u

theorem of_tendsto {α : Type} {f : Filter α} [f.NeBot] {g : α → ℝ → ℝ} (b : ∀ᶠ k in f, RootLe d (g k) v) (t : ∀ Λ, 0 ≤ Λ → Tendsto (g · Λ) f (𝓝 (h Λ))) : RootLe d h v :=
  fun r p lt _ _ _ _ u => le_of_tendsto (tendsto_finsetSum _ fun j m => (t _ (u.nonneg j m).2).const_mul _) (b.mono fun _ b => b r p lt u)

theorem scale {t : ℝ} (p : 0 < t) (b : RootLe d h (v * t ^ d)) : RootLe d (fun Λ => h (Λ * t ^ d) / t ^ d) v := by
  intro r r0 lt α s c L u
  refine le_of_mul_le_mul_right (le_of_eq_of_le ?_ (b (r * t) (by positivity) (by rw [mul_pow]; gcongr) (s := s) (c := fun j => c j * t / t ^ d) (L := fun j => L j * t ^ d)
    ⟨fun j m => by have ⟨_, _⟩ := u.nonneg j m; constructor <;> positivity, fun q q0 => le_of_eq_of_le ?_ ((le_div_iff₀ p).1 (u.le (q / t) (by positivity)))⟩)) p
  all_goals rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
  · ring
  · rw [div_mul_comm, ← min_div_div_right (by positivity), ← div_pow, mul_div_cancel_right₀ _ (by positivity)]; ring

theorem le_of_full (b : RootLe d h v) (d0 : d ≠ 0) (p : 0 ≤ v) (full : v ≤ h v) (lt : v < Λ) : h Λ ≤ v := by
  obtain ⟨r, r0, rfl⟩ : ∃ r, 0 ≤ r ∧ r ^ d = v := ⟨_, by positivity, Real.rpow_inv_natCast_pow p d0⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero d0
  obtain ⟨q, q0, rfl⟩ := exists_root d (p.trans_lt lt)
  obtain ⟨c, e, c0, e0, u, eq, -⟩ := exists_chord d r0 (lt_of_pow_lt_pow_left₀ _ q0.le lt)
  have := b.le d0 r0 le_rfl u
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
  exact le_of_mul_le_mul_left (by linear_combination this + c * full - eq) e0

theorem full_le (b : RootLe d h v) (d0 : d ≠ 0) (p : 0 ≤ v) (full : v' ≤ h v') : v' ≤ v := by
  by_contra! lt
  obtain ⟨r, r0, rfl⟩ : ∃ r, 0 ≤ r ∧ r ^ d = v := ⟨_, by positivity, Real.rpow_inv_natCast_pow p d0⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero d0
  obtain ⟨q, q0, rfl⟩ := exists_root d (p.trans_lt lt)
  have := b.le d0 r0 le_rfl (under_single d q0)
  grw [Finset.sum_singleton, ← full, pow_succ, inv_mul_cancel_left₀ (by positivity)] at this
  exact this.not_gt (lt_of_pow_lt_pow_left₀ _ q0.le lt)

end RootLe

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] [Nonempty ι] {𝓕 : Varieties Ω ι}
  {X : ∀ n, Sys (Ω n)} {J : Type} {ξ : NefSum 𝓕} {F : Boxes 𝓕} {v t g η Λ : ℝ}

variable (𝓕) in
def scaled (X : ∀ n, Sys (Ω n)) (t Λ : ℝ) : ℝ := 𝓕.hull X (Λ * t ^ card ι) / t ^ card ι

theorem rootLe_hull (x : 𝓕.Rational X) : RootLe (card ι) (𝓕.hull X) (𝓕.vol (𝓕.cls X)) := fun _ p lt _ _ _ _ u =>
  le_of_pow_le_pow_left₀ Fintype.card_ne_zero p.le (((bogomolov x u.nonneg u.le).trans_eq (volume_eq_vol (.cls _))).trans lt.le)

theorem rootLe_scaled (x : 𝓕.Rational X) (p : 0 < t) (h : 𝓕.vol (𝓕.cls X) ≤ v * t ^ card ι) : RootLe (card ι) (scaled 𝓕 X t) v := .scale p ((rootLe_hull x).mono h)

theorem Sequence.rootLe {I : J → Type} {Ω : ∀ k, I k → Lin} [∀ k n, Tensor (Ω k n)] [∀ k n, Complete (Ω k n)] {S : Sequence Ω ι} {N}
    (x : ∀ᶠ k in S.𝒱, (S.term k).Rational (N k)) (p : 0 < η)
    (h : ∀ᶠ k in S.𝒱, (S.term k).vol ((S.term k).cls (N k) + (S.u k * η) • (S.term k).rulings) ≤ v * S.u k ^ card ι) :
    RootLe (card ι) (S.limit.hull (glue N)) v := by
  classical
  have F k : Boxes (S.term k) := Classical.ofNonempty
  have o := over_limit.2 (x.mono fun _ h => h.over)
  refine fun r r0 lt α s c L u => (Finset.sum_le_sum fun j m => mul_le_mul_of_nonneg_left (hull_limit_le F o (u.nonneg j m).2 p) (u.nonneg j m).1).trans
    (RootLe.of_tendsto (g := fun k => scaled (S.term k) (N k * (F k).cube (S.u k * η)) (S.u k)) ?_ (fun _ => tendsto_hull (over_cube F o η)) r r0 lt u)
  filter_upwards [x, h] with k x h
  have b := (F k).box_cube (mul_pos (S.pos k) p).le
  exact rootLe_scaled (x.mul b.even.rational) (S.pos k) (by rwa [cls_mul_box x b])

theorem eventually_vol_lt {ξ ρ : 𝓕.Cl} (x : Nef ξ) (r : Nef ρ) (lt : 𝓕.vol ξ < v) : ∃ η : ℝ, 0 < η ∧ 𝓕.vol (ξ + η • ρ) < v := by
  obtain ⟨η, p, h⟩ := (eventually_mem_nhdsWithin.and ((tendsto_volume x r).eventually_lt_const ((volume_eq_vol x).trans_lt lt))).exists
  exact ⟨η, p, volume_eq_vol (x.add (r.smul (le_of_lt p))) ▸ h⟩

variable [DecidableEq ι]

theorem min_le_hullOver {s} (x : 𝓕.Over X) (p : 0 ≤ g) (h : g ≤ 𝓕.hullOver s X g) (l : 0 ≤ Λ) : min g Λ ≤ 𝓕.hullOver s X Λ := by
  obtain le | lt := le_or_gt g Λ
  · exact min_le_of_left_le (h.trans (hullOver_mono x p le))
  have q := l.trans_lt lt
  have := (concaveOn_hullOver (s := s) x).2 p (Set.self_mem_Ici) (div_nonneg l p) (sub_nonneg.2 ((div_le_one q).2 lt.le)) (add_sub_cancel ..)
  simp only [hullOver_zero x, smul_eq_mul, mul_zero, add_zero] at this
  grw [← h, div_mul_cancel₀ _ q.ne'] at this
  exact min_le_of_right_le this

def Boxes.Ample (F : Boxes 𝓕) (ξ : NefSum 𝓕) : Prop := ∃ η > 0, ∀ᶠ t in atTop, 𝓕.Covers (ξ.power t) (F.cube (t * η))

namespace Boxes

theorem Ample.add (h : F.Ample ξ) (ξ' : NefSum 𝓕) : F.Ample (ξ' + ξ) := h.imp fun _ h => ⟨h.1, by
  obtain ⟨_, -, c⟩ := ξ.power_add ξ'
  filter_upwards [h.2, eventually_ge_atTop 0] with t h p using add_comm ξ ξ' ▸ (c t p).1.trans ((covers_mul (ξ.rational t).over (ξ'.rational t).over).trans h)⟩

theorem Ample.smul (h : F.Ample ξ) {c : ℝ≥0} (p : 0 < c) : F.Ample (c • ξ) :=
  let ⟨η, e, h⟩ := h
  ⟨c * η, by positivity, by simpa only [power_smul, mul_assoc, id] using (tendsto_id.atTop_mul_const (NNReal.coe_pos.2 p)).eventually h⟩

variable (F)

theorem ample_of_covers (p : 0 < η) (h : ∀ t, 0 ≤ t → 𝓕.Covers (ξ.power t) (F.cube η ^ ⌊t⌋₊)) : F.Ample ξ :=
  ⟨η / 2, half_pos p, (eventually_ge_atTop 2).mono fun t l => (h t (by linarith)).trans <| (covers_of_eq (F.cube_pow p.le (Nat.floor_pos.2 (by linarith)))).trans <|
    F.covers (fun _ => by dsimp; positivity) fun _ => by nlinarith [Nat.lt_floor_add_one t]⟩

theorem ample_mul (x : 𝓕.Rational X) (p : 0 < η) : F.Ample (of (x.mul (F.rational_cube p.le))) :=
  F.ample_of_covers p fun t _ => by simpa [mul_pow, mul_comm] using covers_mul ((F.over fun _ => η).pow ⌊t⌋₊) (x.over.pow ⌊t⌋₊)

theorem even_ruling (i) : 𝓕.Even (F.sys (Pi.single i 1)) (Pi.single i 1) := F.even (Pi.single_nonneg.2 zero_le_one)

def rulings : NefSum 𝓕 := ∑ i, of (F.even_ruling i).rational

@[simp] theorem toCl_rulings : toCl F.rulings = 𝓕.rulings := by simp [rulings, (F.even_ruling _).cls_axis, Varieties.rulings]

theorem ample (ξ : NefSum 𝓕) {c : ℝ≥0} (p : 0 < c) : F.Ample (ξ + c • F.rulings) := by
  refine ((F.ample_of_covers one_pos fun t t0 => ?_).smul p).add ξ
  rw [cube, ← Finset.univ_sum_single fun _ => (1 : ℝ), rulings]
  have q (i : ι) : (0 : ι → ℝ) ≤ Pi.single i 1 := Pi.single_nonneg.2 zero_le_one
  generalize_proofs r
  have n := Finset.univ_nonempty (α := ι)
  generalize (Finset.univ : Finset ι) = s at n
  induction n using Finset.Nonempty.cons_induction with
  | singleton i => simpa using Covers.refl _
  | cons i s _ _ h =>
    obtain ⟨_, -, c⟩ := power_add (of (r i)) (∑ i ∈ s, of (r i))
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (c t t0).1.trans <| (h.mul_left (NefSum.rational _ t).over).trans <| covers_of_eq <|
      (F.add (q i) (s.sum_nonneg fun i _ => q i)).mono fun n e => by simp [← e, mul_pow]

end Boxes

namespace Scale
open Sequence
variable (U : Scale J)

theorem even_of {a} (x : 𝓕.Even X a) : (U.seq 𝓕).limit.Even (U.bundle (of x.rational)) a := by simpa [degs, x.deg_eq] using U.even_bundle (of x.rational)

theorem w_le_hullOver {l : List ι} (n : l.Nodup) (ξ : NefSum 𝓕) (p : 0 ≤ Λ) : min (w l (toCl ξ)) Λ ≤ (U.seq 𝓕).limit.hullOver l.toFinset (U.bundle ξ) Λ := by
  have o (ξ : NefSum 𝓕) := (U.rational_bundle ξ).over
  induction l generalizing ξ Λ with
  | nil => exact (hullOver_empty (U.rational_bundle ξ) p).ge
  | cons i l ih =>
    have key m : ∀ (ξ : NefSum 𝓕) g, Gains (w l) (i :: l).toFinset i m (toCl ξ) g → ∃ g', 0 ≤ g' ∧ g ≤ g' ∧ g' ≤ (U.seq 𝓕).limit.hullOver (i :: l).toFinset (U.bundle ξ) g' := by
      induction m with
      | zero => exact fun ξ g h => ⟨0, le_rfl, h, hullOver_nonneg (o ξ) le_rfl⟩
      | succ m next =>
        rintro ξ g ⟨_, δ, nef, d, ⟨a, a0, z, le⟩, h⟩
        obtain ⟨Y, y, rfl⟩ := nef.exists_cls
        obtain ⟨g', g0, gg, full⟩ := next (of y) _ (by simpa using h)
        obtain ⟨V, v⟩ := 𝓕.exists_axis i d
        obtain ⟨W, b⟩ := 𝓕.exists_box a0
        have w0 := w_nonneg l (𝓕.cls Y)
        have q : 0 ≤ g' + δ * w l (𝓕.cls Y) := by positivity
        have le := NefSumLe.of_cls (U := U) (ξ' := of y + of v.even.rational) (ξ := ξ + of b.even.rational) (by simpa [v.even.cls_axis, b.cls_eq]) 1 one_pos
        rw [one_smul, one_smul] at le
        have h₁ := ((U.bundle_add _ _).2.trans (le.trans (U.bundle_add _ _).1)).hullOver_le ((o _).mul (o _)) ((o _).mul (o _)) (i :: l).toFinset q
        have h₂ := newton (s := (i :: l).toFinset) (by simp) (o (of y)) ((U.even_of v.even).box (i := i) fun j n => by simp [n]) g0 w0
        have h₃ := ih n.of_cons (of y) w0
        rw [hullOver_mul_eq (o ξ) (U.rational_bundle _) (by rwa [(U.even_of b.even).deg_eq]) q] at h₁
        rw [erase_head n] at h₂
        rw [toCl_single, NNReal.coe_one, one_smul, min_self] at h₃
        exact ⟨_, q, by linarith, by linear_combination h₁ + h₂ + δ * h₃ + full⟩
    rw [min_le_iff, or_iff_not_imp_right]
    refine fun no => w_le fun m g h => ?_
    obtain ⟨g', g0, le, full⟩ := key m ξ g h
    exact le.trans ((min_le_iff.1 (min_le_hullOver (o ξ) g0 full p)).resolve_right no)

theorem rootLe_bundle (ξ : NefSum 𝓕) : RootLe (card ι) ((U.seq 𝓕).limit.hull (U.bundle ξ)) (𝓕.vol (toCl ξ)) := by
  intro r r0 lt
  obtain ⟨η, p, lt⟩ := eventually_vol_lt ξ.nef 𝓕.nef_rulings lt
  refine Sequence.rootLe (S := U.seq 𝓕) (.of_forall fun k => ξ.rational _) p (.of_forall fun k => ?_) r r0 lt
  have u := U.pos k
  rw [mul_comm (𝓕.vol _), ← vol_smul]
  refine (nef_ample (.cls _) (mul_pos u p).le).vol_mono ((nef_ample ξ.nef p.le).smul u.le) ?_
  simpa [mul_smul] using ξ.cls_power_le u.le

theorem hull_bundle_of_le (F : Boxes 𝓕) (ξ : NefSum 𝓕) (l : 0 ≤ Λ) (h : ∀ η (p : 0 < η) Λ, 0 ≤ Λ →
    min (𝓕.vol (toCl ξ + η • 𝓕.rulings)) Λ ≤ (U.seq 𝓕).limit.hull (U.bundle (ξ + of (F.rational_cube p.le))) Λ) :
    (U.seq 𝓕).limit.hull (U.bundle ξ) Λ = min (𝓕.vol (toCl ξ)) Λ := by
  have o := (U.rational_bundle ξ).over
  have lo {Λ} (l : 0 ≤ Λ) : min (𝓕.vol (toCl ξ)) Λ ≤ (U.seq 𝓕).limit.hull (U.bundle ξ) Λ := le_of_forall_pos_le_add fun ε e => by
    obtain ⟨η, p, le⟩ := hull_mul_le o l e
    grw [ξ.nef.vol_mono (nef_ample ξ.nef p.le) (le_add_of_nonneg_right (𝓕.nef_rulings.smul p.le).nonneg), h η p Λ l, (U.bundle_add _ _).2.hull_le l]
    exact le _ (U.rational_bundle _) fun i => (congrFun (U.even_of (F.box_cube p.le).even).deg_eq i).le
  have v := ξ.nef.vol_nonneg
  refine (lo l).antisymm' (le_min ?_ (price_hull_le_parameter₂ o l))
  exact (le_or_gt Λ _).elim (price_hull_le_parameter₂ o l).trans ((U.rootLe_bundle ξ).le_of_full Fintype.card_ne_zero v (by simpa only [min_self] using lo v))

theorem _root_.Maass.Varieties.Printed.Limits.Boxes.cls_cube (F : Boxes 𝓕) (p : 0 ≤ η) : 𝓕.cls (F.cube η) = η • 𝓕.rulings := by
  simpa using cls_mul_box .one (F.box_cube p)

theorem hull_bundle (ξ : NefSum 𝓕) (l : 0 ≤ Λ) : (U.seq 𝓕).limit.hull (U.bundle ξ) Λ = min (𝓕.vol (toCl ξ)) Λ := by
  have F : Boxes 𝓕 := Classical.ofNonempty
  have h := lists_univ (ι := ι)
  refine U.hull_bundle_of_le F ξ l fun η p Λ l => ?_
  have n := nef_ample ξ.nef p.le
  grw [← hullOver_univ (U.rational_bundle _).over l, ← h.all, ← U.w_le_hullOver h.nodup _ l, ← volume_eq_vol n, h.volume_eq n, h.edge_ample ξ.nef p, ← h.length, root_pow h.ne]
  exacts [by simp [F.cls_cube p.le], edge_nonneg ..]

theorem tendsto_scaled (a : F.Ample ξ) (l : 0 ≤ Λ) : Tendsto (fun k => scaled 𝓕 (ξ.power (U.u k)) (U.u k) Λ) U.𝒱 (𝓝 (min (𝓕.vol (toCl ξ)) Λ)) := by
  have o (ξ : NefSum 𝓕) := (U.rational_bundle ξ).over
  have t := tendsto_hull (o ξ) l
  refine (le_antisymm ((le_hull_limit (o ξ) l).trans_eq (U.hull_bundle ξ l)) ?_) ▸ t
  have : Tendsto (fun θ : ℝ => min (θ ^ card ι * 𝓕.vol (toCl ξ)) Λ) (𝓝[<] 1) (𝓝 (min (𝓕.vol (toCl ξ)) Λ)) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto this ?_
  filter_upwards [Ico_mem_nhdsLT one_pos] with θ ⟨p, lt⟩
  lift θ to ℝ≥0 using p
  obtain ⟨c, c0, one⟩ := exists_pos_add_of_lt' (show θ < 1 from lt)
  obtain ⟨η, e, a⟩ := a.smul c0
  obtain ⟨_, -, add⟩ := power_add (θ • ξ) (c • ξ)
  rw [← add_smul, one, one_smul] at add
  rw [← vol_smul, ← NNReal.smul_def, ← map_smul, ← U.hull_bundle _ l]
  refine (hull_limit_le (fun _ => F) (o _) l e).trans (le_of_tendsto_of_tendsto (tendsto_hull (over_cube (fun _ => F) (o _) η) l) t ?_)
  filter_upwards [U.tendsto.eventually a] with k a
  have x := (NefSum.rational (θ • ξ) (U.u k)).over
  exact div_le_div_of_nonneg_right (((add _ (U.pos k).le).1.trans (a.mul_left x)).hull_le (ξ.rational _).over (x.mul (F.over _)) ((U.seq 𝓕).mul_pow_card_nonneg_for_price k l))
    (pow_pos (U.pos k) _).le

theorem isLUB_root (a : F.Ample ξ) {r : ℝ} (p : 0 < r) (e : r ^ card ι = 𝓕.vol (toCl ξ)) :
    IsLUB {x | ∃ (k : J) (α : Type) (s : Finset α) (c L : _), Under (card ι) s c L ∧ x = ∑ j ∈ s, c j * scaled 𝓕 (ξ.power (U.u k)) (U.u k) (L j)} r := by
  refine ⟨?_, fun b h => ?_⟩
  · rintro _ ⟨k, α, s, c, L, u, rfl⟩
    refine (rootLe_scaled (ξ.rational _) (U.pos k) ?_).le Fintype.card_ne_zero p.le e.ge u
    rw [mul_comm, ← vol_smul]
    exact (Nef.cls _).vol_mono (ξ.nef.smul (U.pos k).le) (ξ.cls_power_le (U.pos k).le)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_one_of_ne_zero (Fintype.card_ne_zero (α := ι))
  have := le_of_tendsto' ((U.tendsto_scaled a (pow_pos p (d + 1)).le).const_mul (r ^ d)⁻¹) fun k => 
    h ⟨k, _, {()}, fun _ => (r ^ d)⁻¹, fun _ => r ^ (d + 1), by rw [hd]; exact under_single d p, by simp⟩
  rwa [← e, hd, min_self, pow_succ, inv_mul_cancel_left₀ (by positivity)] at this

end Scale

theorem theorem_18_6_3 (a : F.Ample ξ) (l : 0 ≤ Λ) : Tendsto (fun t => scaled 𝓕 (ξ.power t) t Λ) atTop (𝓝 (min (𝓕.vol (toCl ξ)) Λ)) := by
  have nat : Tendsto (fun m : ℕ => scaled 𝓕 (ξ.power m) m Λ) atTop (𝓝 (min (𝓕.vol (toCl ξ)) Λ)) :=
    (tendsto_add_atTop_iff_nat 1).1 ((tendsto_iff_ultrafilter ..).2 fun 𝒱 h => by simpa [standard] using (standard 𝒱 h).tendsto_scaled a l)
  have mono {t u : ℝ} (p : 0 ≤ t) (le : t ≤ u) : 𝓕.hull (ξ.power t) (Λ * t ^ card ι) ≤ 𝓕.hull (ξ.power u) (Λ * u ^ card ι) :=
    ((ξ.power_mono le).hull_le (ξ.rational _).over (ξ.rational _).over (by positivity)).trans (hull_mono (ξ.rational _).over (by positivity) (by gcongr))
  have lo := (nat.comp tendsto_nat_floor_atTop).mul ((tendsto_nat_floor_div_atTop (R := ℝ)).pow (card ι))
  have hi := (nat.comp tendsto_nat_ceil_atTop).mul ((tendsto_nat_ceil_div_atTop (R := ℝ)).pow (card ι))
  rw [one_pow, mul_one] at lo hi
  refine lo.squeeze' hi ?_ ?_
  all_goals
    filter_upwards [eventually_ge_atTop 1] with t p
    have := Nat.floor_pos.2 p
    simp only [Function.comp, scaled, div_pow]
    rw [div_mul_div_cancel₀ (by positivity)]
    gcongr ?_ / _
  exacts [mono (by positivity) (Nat.floor_le (by positivity)), mono (by positivity) (Nat.le_ceil t)]

theorem theorem_18_6_2 (U : Scale J) (ξ : NefSum 𝓕) (l : 0 ≤ Λ) : (U.seq 𝓕).limit.hull (U.bundle ξ) Λ = min (𝓕.vol (toCl ξ)) Λ := by
  have F : Boxes 𝓕 := Classical.ofNonempty
  refine U.hull_bundle_of_le F ξ l fun η p Λ l => ?_
  have o := (U.rational_bundle (ξ + of (F.rational_cube p.le))).over
  have a : F.Ample (of (F.rational_cube p.le)) := F.ample_of_covers p fun _ _ => by simpa using Covers.refl _
  have t := Sequence.tendsto_hull (S := U.seq 𝓕) o l
  have h := (tendsto_nhds_unique ((theorem_18_6_3 (a.add ξ) l).comp U.tendsto) t).trans_le (Sequence.le_hull_limit (S := U.seq 𝓕) o l)
  rwa [map_add, toCl_single, NNReal.coe_one, one_smul, F.cls_cube p.le] at h

theorem Scale.NefSumLe.vol_le {U : Scale J} {ξ' : NefSum 𝓕} (h : U.NefSumLe ξ' ξ) : 𝓕.vol (toCl ξ') ≤ 𝓕.vol (toCl ξ) := by
  have l := ξ'.nef.vol_nonneg
  simpa [theorem_18_6_2 U _ l] using (h 1 one_pos).hull_le l

end
end Maass.Varieties.Printed.Limits
