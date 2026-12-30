import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.FarFunctional.CommonMarkedRing
import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Fibre.FrameNormalisation
import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.FarFunctional.NearlyKilledModules

noncomputable section
namespace SteinbergForms.Canonical.Limit
open GaussianFoundations Maass RankTwoForms ValuedField Filling Filling.FilledFibreForms Lifting Filter Topology Finset Nets
open SteinbergRankThree (Bop)
open Divisor (hodge)
variable {n : ℕ} [NeZero n]

section
variable {K : Lin} [Tensor K] [ValuedField K] {A : Nets (Fin 2) n} {S : Unit → A.Parts} {M N : Piece K S}

def coimage (φ : M.Hom N) (θ : ℝ) (int : ∀ a, (φ.app a).act (ball 0) ≤ ball 0) : (M.R.map sub).Pair :=
  ⟨fun a => lat (M.V a), fun a => lat (M.V a) ⊓ (φ.app a).submodulePreimage (twist θ (lat (φ.image.V a))), M.lattice.stable,
    M.lattice.stable.preimage ((φ.comm.map sub).mono fun _ => lat_le_sub _) (φ.image.lattice.stable.twist θ), fun _ => inf_le_left, fun a =>
      Within.rfl.inf ((act_le_iff.1 (le_lat_iff.2 ⟨by simp, (act_mono _ (lat_le_ball _)).trans (int a)⟩)).trans_within ((within_twist ..).submodulePreimage_mono _))⟩

omit [NeZero n] in
theorem coimage_bot (φ : M.Hom N) (θ int a) : (coimage φ θ int).bot a = lat (M.V a) ⊓ (φ.app a).submodulePreimage (ball θ) :=
  eq_of_forall_le_iff fun X => by
    dsimp only [coimage]; rw [le_inf_iff, le_inf_iff, ← act_le_iff, ← act_le_iff]
    refine and_congr_right fun l => ?_
    have := (act_mono (φ.app a) (l.trans (lat_le_sub _))).trans (act_sub ..).le
    rw [lat, GaussianFoundations.Hom.map_inf, twist_sub, twist_ball, add_zero, le_inf_iff, and_iff_right this]

omit [NeZero n] in
theorem coimage_deep (φ : M.Hom N) {θ} (p : 0 ≤ θ) (int a) : twist θ ((coimage φ θ int).top a) ≤ (coimage φ θ int).bot a :=
  (le_inf (twist_le _ p) (act_le_iff.1 (by grw [act_twist, show (coimage φ θ int).top a ≤ _ from lat_le_ball _, int]; simp))).trans (coimage_bot ..).ge

omit [NeZero n] in
theorem exists_hom (φ : M.Hom N) (int) {θ} (p : 0 < θ) : ∃ u : (coimage φ θ int).mod ⟶ (φ.image.lattice.cut θ).mod,
    ∀ a, RamanujanBound.isoError (u.app a) = (rk (φ.image.V a) - RamanujanBound.len ((coimage φ θ int).mod.obj a) / θ) * θ := by
  have e := abs_of_pos p
  have s : (coimage φ θ int).Sends (φ.image.lattice.cut θ) fun a => sub.onMap (φ.app a) := ((φ.comm.map sub).mono fun _ => lat_le_sub _).sends
    (fun a => le_lat_iff.2 ⟨(span_act ..).le.trans (by simp [coimage]), (act_mono _ (lat_le_ball _)).trans (int a)⟩) fun a => act_le_iff.2 (inf_le_of_right_le (by simp [e]))
  refine ⟨s.hom, fun a => ?_⟩
  have r : RamanujanBound.rank (s.hom.app a) = RamanujanBound.len ((coimage φ θ int).mod.obj a) := (s.rank_hom a).trans ((FilledFibreForms.len_act_eq _ _ _ ((s.top a).trans_within (within_twist ..))).trans
    (by rw [e]; exact (len_inf ..).symm))
  rw [isoError_eq_sub, r, show RamanujanBound.len ((φ.image.lattice.cut θ).mod.obj a) = _ from len_twist_self (lat (φ.image.V a)) (abs_nonneg θ), e, span_lat]; field_simp; ring

omit [NeZero n] in
theorem tendsto_coimage (φ : M.Hom N) (int a) : Tendsto (fun θ => RamanujanBound.len ((coimage φ θ int).mod.obj a) / θ) atTop (𝓝 (rk (φ.image.V a))) := by
  have l : (φ.app a).act (lat (M.V a)) ≤ lat (φ.image.V a) := le_lat_iff.2 ⟨by simp, (act_mono _ (lat_le_ball _)).trans (int a)⟩
  convert Lifting.tendsto_len_twist l (lat_within_ball ..) using 3
  exacts [(len_inf ..).trans (FilledFibreForms.len_act_eq _ _ _ (l.trans_within (within_twist ..))).symm, by simp]

omit [NeZero n] in
theorem tendsto_defect (φ : M.Hom N) (int W) : Tendsto (fun θ => A.defect W (coimage φ θ int).mod / θ) atTop (𝓝 (φ.image.defect W)) := by
  simp only [Nets.defect, Piece.defect, sum_div]
  refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun k _ => (φ.image.lattice.tends.homology (A.isChain a k)).congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    ((eventually_gt_atTop 0).mono fun θ p => ?_) ((tendsto_finsetSum univ fun (I : Finset (Fin n)) _ =>
      (tendsto_coimage φ int (a + Pi.single k #I)).const_sub (rk (φ.image.V (a + Pi.single k #I)))).trans (by simp)))
  obtain ⟨u, e⟩ := exists_hom φ int p
  rw [Real.dist_eq, id, ← sub_div, abs_div, abs_of_pos p, div_le_iff₀ p, sum_mul, abs_sub_comm]
  simpa only [e] using Degrees.Mod.abs_homology_sub_le (A.isChain a k) u

variable (n) in
theorem exists_coimage (W : ℕ) : ∃ C : ℕ, ∀ {K : Lin} [Tensor K] [ValuedField K] {A : Nets (Fin 2) n} {S : Unit → A.Parts} {M N : Piece K S} (φ : M.Hom N) (int) {ν θ}
    {F : Functional S ν W}, F.IsLong → 0 < θ → |φ.image.number F - F (coimage φ θ int).mod.ranks / θ| ≤
      C * (A.defect C (coimage φ θ int).mod / θ + ∑ a ∈ window (Fin 2) C, (rk (φ.image.V a) - RamanujanBound.len ((coimage φ θ int).mod.obj a) / θ)) := by
  obtain ⟨V, near⟩ := Functional.nearIso.{1} Unit (Fin 2) n W
  obtain ⟨U, reg⟩ := exists_defect n (V + W)
  refine ⟨(V + W) * U + U + V, fun {K _ _ A S M N} φ int ν θ F long p => ?_⟩
  obtain ⟨u, err⟩ := exists_hom φ int p
  have a := φ.image.abs_number_sub_le long p
  have b := near F u (M.adic.tors (coimage_deep φ p.le int)) (φ.image.adic.tors (θ := |θ|) fun _ => le_rfl)
  have c := (reg u).1
  generalize hC : (V + W) * U + U + V = C
  rw [← mul_div_cancel_right₀ (∑ a ∈ _, _) p.ne', sum_mul, ← add_div]; simp only [← err]
  have w {V} (l : V ≤ C) : ∑ a ∈ window _ V, RamanujanBound.isoError (u.app a) ≤ ∑ a ∈ window _ C, RamanujanBound.isoError (u.app a) :=
    sum_le_sum_of_subset_of_nonneg (fun a m => mem_window.2 fun k => (mem_window.1 m k).trans l) (by simp)
  grw [w (V := U) (by omega), show A.defect U _ ≤ A.defect C _ from A.defect_mono _ (by omega)] at c
  grw [show A.defect W _ ≤ A.defect (V + W) _ from A.defect_mono _ le_add_self, c] at a
  grw [show A.defect V _ ≤ A.defect (V + W) _ from A.defect_mono _ le_self_add, c, (w (V := V) (by omega)).trans (le_add_of_nonneg_left (A.defect_nonneg C (coimage φ θ int).mod))] at b
  have z := add_nonneg (A.defect_nonneg C (coimage φ θ int).mod) (sum_nonneg (s := window _ C) fun a _ => (by simp : 0 ≤ RamanujanBound.isoError (u.app a)))
  generalize A.defect C (coimage φ θ int).mod + _ = x at *
  grw [abs_sub_le _ (F (φ.image.lattice.cut θ).mod.ranks / θ), a, ← sub_div, abs_div, abs_sub_comm, b, abs_of_pos p, ← hC]
  push_cast; field_simp; nlinarith [mul_nonneg U.cast_nonneg z]

omit [NeZero n] in
theorem ranks_coimage (φ : M.Hom N) (θ int) (proj : ∀ a, (M.R.act a a 1).act (ball 0) ≤ lat (M.V a)) (m : A.degrees.Block) :
    (coimage φ θ int).mod.ranks m = len ((blockMap fun x y => (φ.app _).comp (M.R.act (m.src x) (m.tgt y) (m.entry x y))).act (ball 0)) (ball θ) := by
  have B {α : Type} [Finite α] {σ : α → Type} [∀ a, Finite (σ a)] (t) (x : (Σ a, σ a) → _) : x ∈ (ball t : K.Mod _) ↔ ∀ a, (x ⟨a, ·⟩) ∈ (ball t : K.Mod _) := by
    simp only [← ball_pow (ι := Σ a, σ a), ← ball_pow (ι := σ _), Lin.Sub.mem_pow, Sigma.forall]
  have up := Rep.Lattice.image_le (coimage φ θ int).upper m
  have w := up.trans_within (Within.sigma fun y => (coimage φ θ int).fin (m.tgt y))
  rw [Rep.Lattice.ranks_eq, FilledFibreForms.len_act_eq _ _ _ w]
  replace w := (act_le_iff.1 le_rfl).trans_within (w.submodulePreimage_mono _)
  simp only [coimage_bot, show (coimage φ θ int).top = fun a => lat (M.V a) from rfl] at w up ⊢
  generalize hf : (blockMap fun x y => (φ.app _).comp (M.R.act (m.src x) (m.tgt y) (m.entry x y))) = f
  have key : (Lin.Sub.sigma fun x => lat (M.V (m.src x))) ⊓ (blockMap fun x y => M.R.act (m.src x) (m.tgt y) (m.entry x y)).submodulePreimage
      (.sigma fun y => lat (M.V _) ⊓ (φ.app (m.tgt y)).submodulePreimage (ball θ)) = (.sigma fun x => lat (M.V (m.src x))) ⊓ f.submodulePreimage (ball θ) := by
    ext z; rw [Lin.Sub.mem_inf, Lin.Sub.mem_inf]
    refine and_congr_right fun k => ?_
    rw [mem_preact, mem_preact, B, Lin.Sub.mem_sigma, ← hf]
    refine forall_congr' fun y => ?_
    rw [Lin.Sub.mem_inf, and_iff_right (Lin.Sub.mem_sigma.1 (up ((mem_act _).2 ⟨z, k, rfl⟩)) y), mem_preact]
    simp only [onMap_blockMap, blockMap_apply, ← Finset.sum_fn, map_sum]; simp
  have eq : f.act (ball 0) = f.act (.sigma fun x => lat (M.V (m.src x))) := by
    refine le_antisymm (act_le_iff.2 fun z k => (mem_preact _).2 ((mem_act _).2 ⟨fun j => sub.onMap (M.R.act _ _ 1) (z ⟨j.1, ·⟩) j.2, Lin.Sub.mem_sigma.2 fun x =>
      proj _ ((mem_act _).2 ⟨_, (B ..).1 k x, rfl⟩), ?_⟩)) (act_mono _ fun z k => (B ..).2 fun x => lat_le_ball _ (Lin.Sub.mem_sigma.1 k x))
    have o (x y u) := congr(sub.onMap $((mul_one (m.entry x y) ▸ M.R.act_mul (m.mem x y) (A.degrees.one_mem _)).symm) u)
    simp only [Hom.onMap_comp, Lin.Map.comp_apply] at o
    ext ⟨y, j⟩; simp [← hf, onMap_blockMap, blockMap_apply, o]
  rw [len_congr_right key, eq, FilledFibreForms.len_act_eq _ _ _ ((((Within.rfl.inf w).trans_le (key.trans_le inf_le_right)).act f).trans_le (act_le_iff.2 le_rfl))]
end

variable (n) in
theorem exists_converge (W : ℕ) : ∃ C : ℕ, ∀ {I : Type} {l : Filter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {L : Lin} [Tensor L] [ValuedField L]
    {A : Nets (Fin 2) n} {S : Unit → A.Parts} {P Q : ∀ i, Piece (K i) S} {P' Q' : Piece L S} (φ : ∀ i, (P i).Hom (Q i)) (ψ : P'.Hom Q') (int : ∀ i, _) (int') {ν} {M : I → ℝ} {δ}
    {F : Functional S ν W}, F.IsLong → 0 < δ → (∀ i, 0 < M i) → (∀ i a X, ((P i).R.act a a (S ()).ϖ).act X ≤ twist (δ * M i) (((P i).R.act a a 1).act X)) →
      (∀ θ, Degrees.Mod.Tends (fun i => (coimage (φ i) (θ * M i) (int i)).mod) M l (coimage ψ θ int').mod) → ∀ ε > 0, ∀ᶠ i in l,
        |(φ i).image.number F - ψ.image.number F| ≤ C * (ψ.image.defect C + ∑ a ∈ window (Fin 2) C, |rk ((φ i).image.V a) - rk (ψ.image.V a)|) + ε := by
  obtain ⟨C, h⟩ := exists_coimage n W
  obtain ⟨V, near⟩ := Functional.eventually_near.{1} Unit (Fin 2) n W
  refine ⟨C + C + V, fun {I l K _ _ L _ _ A S P Q P' Q'} φ ψ int int' ν M δ F long pδ pM small T ε p => ?_⟩
  have E := (((tendsto_defect ψ int' C).add (tendsto_finsetSum (window _ C) fun a _ => (tendsto_coimage ψ int' a).const_sub (rk (ψ.image.V a)))).const_mul (2 * C : ℝ)).add
    ((tendsto_defect ψ int' V).const_mul (V : ℝ))
  simp only [sub_self, sum_const_zero, add_zero] at E
  obtain ⟨θ, pθ, E⟩ := ((eventually_gt_atTop 0).and (E.eventually_le_const (lt_add_of_pos_right _ (div_pos p three_pos)))).exists
  filter_upwards [(tendsto_pi_nhds.2 (T θ)).eventually (near F (coimage ψ θ int').mod ⌈θ / δ⌉₊ 0 (ε / 3 * θ) (by positivity)),
    (((((T θ).defect C).div_const θ).add (tendsto_finsetSum (window _ C) fun a _ => (((T θ).len a).div_const θ).const_sub (rk (ψ.image.V a)))).const_mul (C : ℝ)).eventually_le_const
      (lt_add_of_pos_right _ (div_pos p three_pos))] with i a b
  have m := pM i
  replace a := (a (coimage (φ i) (θ * M i) (int i)).mod _ m (fun _ => Rep.Pair.act_pow _ (mul_pos pδ m) (small i) ((mul_div_mul_right _ _ m.ne').trans_le (Nat.le_ceil _))
    (coimage_deep _ (by positivity) _)) (funext fun _ => (mul_div_cancel₀ _ m.ne').symm)).1
  rw [show F (fun x => _ / M i) = F (coimage (φ i) (θ * M i) (int i)).mod.ranks / M i by simp only [div_eq_inv_mul]; exact F.smul ..] at a
  replace a := div_le_div_of_nonneg_right a (abs_nonneg θ)
  rw [← abs_div, abs_of_pos pθ, sub_div, add_div, mul_div_cancel_right₀ _ pθ.ne', mul_div_assoc] at a
  have c := h (φ i) (int i) long (mul_pos pθ m); have d := h ψ int' long pθ
  simp only [div_mul_eq_div_div_swap] at c
  have e := mul_le_mul_of_nonneg (Nat.cast_le (α := ℝ) |>.2 (show C ≤ C + C + V by omega)) ((sum_le_sum fun a _ => le_abs_self (rk ((φ i).image.V a) - rk (ψ.image.V a))).trans
    (sum_le_sum_of_subset_of_nonneg (s := window _ C) (t := window _ (C + C + V)) (fun a m => mem_window.2 fun k => (mem_window.1 m k).trans (by omega)) (by simp)))
  have f {U} (l : U ≤ C + C + V) : U * ψ.image.defect U ≤ U * ψ.image.defect (C + C + V) := by gcongr; exact A.defect_mono _ l
  simp only [sum_sub_distrib] at b c d e E; rw [abs_le] at a c d ⊢; push_cast at e ⊢
  constructor <;> linarith only [a.1, a.2, b, c.1, c.2, d.1, d.2, e C.cast_nonneg (by positivity), E, f (U := C) (by omega), f (U := V) (by omega)]

end SteinbergForms.Canonical.Limit
