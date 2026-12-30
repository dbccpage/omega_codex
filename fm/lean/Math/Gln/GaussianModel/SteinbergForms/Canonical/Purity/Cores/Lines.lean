import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Cores.Action
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Cores.Fractions
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Cores.Defs
import Gln.GaussianModel.SteinbergForms.Canonical.Separation.FibreVanishing

namespace SteinbergForms.Canonical.Folding.Cores

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology PairedFactors
open SteinbergRankThree (Bop)
open Cover.Lengths (sections Reads value)
open Filling.Divisor (std deg volume)
open Tame (wt)
open SteinbergForms.Atom (rg range_mul_eq_image)
open Lin.Map (mem_image mem_preimage image_le_iff image_mono image_comp)
open Finset (univ mem_univ)
open RankTwoForms.Heights (Nearly)
open HodgeMetricFramesVote (ev)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {X : Target Y} {σ : Scales} {S U V : Set Site} {O : Set X.G} {N : ℕ}
  {w : Width} {e ε η v d D D' : ℝ} {B : Y.Pt → K.Sub Unit} {ι : Type} [Fintype ι] {f κ : Y.Pt → Bop K}

set_option linter.unusedSectionVars false

theorem nearly_gens {M : K.Mod ι} (Z) (w : M ≲ ball 0 := by within) : Nearly 0 (gens M Z) M Z := by
  obtain ⟨f, rfl⟩ := FilledFibreForms.exists_act_ball w
  rw [Map.gens_act]; exact (Map.nearly_act (Map.nearly_ball le_rfl _) f).trans_le (act_le_iff.2 le_rfl)

theorem nearly_pow {M Z : K.Mod Unit} : Nearly 0 e M Z → Nearly 0 (N * e) (M.pow (Fin N)) (Z.pow _) := fun ⟨_, A, r, l⟩ =>
  ⟨le_rfl, A.pow _, by simp only [rk_pow, Nat.card_fin]; gcongr, by simpa [pow_sup] using pow_mono (κ := Fin N) l⟩

noncomputable def entry (ρ : K.Map ι Unit) (i : ι) : K.Map Unit Unit := ρ.comp (.ofMat (.push fun _ => i))

theorem sum_entry (ρ : K.Map ι Unit) (z : ι → Bop K) : ∑ i, entry ρ i * Bop.val (z i) = ρ.comp (Bop.toMap (col z)) := by
  classical
  ext1 x
  simp only [entry, Lin.Map.sum_apply, Lin.Map.mul_apply, Lin.Map.comp_apply, ← map_sum]
  congr 1; ext k; rw [Finset.sum_apply, Fintype.sum_eq_single k fun _ h => by simp [h]]; simp [Bop.toMap_apply]

theorem kills_entry {ρ : K.Map ι Unit} {Z : K.Sub Unit} (h : Z.pow ι ≤ ρ.ker) (i) : Z ≤ (entry ρ i).ker := by
  rw [entry, Lin.Map.ker, Lin.Map.preimage_comp, ← image_le_iff]
  exact le_trans (by simpa using image_pow_le (S := ∅) (φ := .ofMat (.push fun _ : Unit => i)) (Q := Z) (Class.HasMap.ofMat ..) (by simp)) h

theorem on_entry {ρ : K.Map ι Unit} (h : On U ρ.graph) (i) : On U (entry ρ i).graph := Class.HasMap.comp h (.ofMat ..)

theorem exists_col {φ : K.Map Unit ι} (h : φ.act (ball 0) ≤ ball 0) : ∃ z : ι → Bop K, Bop.toMap (col z) = φ := let ⟨a, e⟩ := FilledFibreForms.exists_toMap h.within; ⟨(a · ()), e⟩

theorem on_col {z : ι → Bop K} (h : On U (Bop.toMap (col z)).graph) (i) : (z i).On U :=
  (HodgeMetricFramesVote.on_ev (a := (col z).map fun c (_ : Unit) => c) (y := ())).1 (by rwa [← HodgeMetricFramesVote.toMap_eq]) i ()

theorem rk_sum_le {ρ : ι → K.Map Unit Unit} {Z} (h : ∀ i, Z ≤ (ρ i).ker) (P : ι → Y.Pt → Bop K) (y) :
    rk (∑ i, ρ i * Bop.val (P i y)).range ≤ exc (ev (col P) y).range (Z.pow ι) := by
  refine le_of_eq_of_le ?_ (rk_comp_le (f := ∑ i, (ρ i).comp (.ofMat (.pull fun _ => i))) _ fun x m => ?_)
  · congr 2; ext1; simp [HodgeMetricFramesVote.ev_apply]
  simpa using Finset.sum_eq_zero fun i _ => by simpa using h i (mem_pow.1 m i)

theorem Room.exists_row (h : Room S U) {f : K.Map Unit ι} {Z} (o : On S f.graph) (z : On S Z) : ∃ ρ : K.Map ι Unit, On U ρ.graph ∧ ρ.act (ball 0) ≤ ball 0 ∧ Z ≤ ρ.ker ∧
    rk (ρ.comp f - 1).range ≤ gens (ball 0) (f.act (ball 0) ⊔ sub Z) + rk (f.preimage Z) := by
  obtain ⟨q, j, s, lat⟩ := exists_projector Z
  obtain ⟨c, int, k⟩ := Generators.exists_solve (1 : K.Map ι ι) f Z
  obtain ⟨g, fix, on⟩ := h.exists_on (c.comp (1 - q))
  have a : Z ≤ (c.comp (1 - q)).ker := s ▸ image_le_iff.2 fun x _ => by simp [show q (q x) = _ from congr($j x)]
  have b : (c.comp (1 - q)).act (ball 0) ≤ ball 0 := by grw [act_comp, act_sub_le, lat, lat_le_ball]; simpa
  refine ⟨_, on, by simpa [move_act] using (move g).mono b, by simpa [On.fixed z fix] using (perm g).mono a, le_of_eq_of_le (b := rk ((c.comp (1 - q)).comp f - 1).range) ?_ ?_⟩
  · rw [← (perm g).rk_eq (X := ((c.comp (1 - q)).comp f - 1).range)]
    simp [-Emb.rk_eq, Lin.Map.range, Hom.onMap_comp, onMap_fixed o fix]
  rw [act_one] at k
  grw [rk_le_rk_add_excess _ (f.preimage Z), FilledFibreForms.excess_preimage₄, ← k, add_comm, ← excess_sup_self₆ (A := (1 - f.comp c).range)]
  refine add_le_add (excess_mono₃ (image_le_iff.2 (image_le_iff.2 fun x _ => ?_)) le_rfl) le_rfl
  simp only [mem_preimage]
  exact mem_sup.2 ⟨_, mem_image.2 ⟨q (f x) - f x, mem_top, rfl⟩, _, s.le (mem_image.2 ⟨-f x, mem_top, rfl⟩), by simp; abel⟩

theorem Base.change {u v w} {A} (h : Base Y B v w κ) (l : v ≤ u) (b : Fam Y U B) (a : Fam Y V A) (le : ∀ y, B y ≤ A y) (o : Off Y.sites κ) {c : Bop K}
    (int : c.lattice ≤ ball 0) (off : c.On Y.sitesᶜ) : Base Y A u w (κ * fun _ => c) := by
  obtain ⟨r, i, k⟩ := h
  refine ⟨r, i.mul (.const (Generate.norm_le.2 int)) (add_zero _), fun x l' => ?_⟩
  filter_upwards [k x (l.trans l'), eventually_ge_atTop (x + w + r)] with t k l
  have : Generate.Takes Y (fun _ => c) (std n (x + w)) (std n (x + w)) := ⟨by simpa using .const (Generate.norm_le.2 int), fun _ => off⟩
  grw [(acts i.1 o l).act_mul this.acts, act_comp, this.ball, k, b.reads.sections_mono a.reads le]

theorem Base.mem {v w} (h : Base Y B v w κ) (o : Off S κ) : κ ∈ standardPoleForms Y S := let ⟨_, i, _⟩ := h; mem_standardForms_of_off i.1 o

theorem lattice_col {z : ι → Bop K} (h : (Bop.toMap (col z)).act (ball 0) ≤ ball 0) (i) : (z i).lattice ≤ ball 0 := by
  rw [Bop.lattice, show Bop.val (z i) = (Lin.Map.ofMat (.pull fun _ => i)).comp (Bop.toMap (col z)) by ext; simp [Bop.toMap_apply]]
  grw [act_comp, h, act_ofMat, map_ball_le]

set_option maxHeartbeats 400000 in
theorem IsFlat.exists_row (h : IsFlat X σ U O N w v ε D D' B κ) (s : S.Countable) (le : Y.sites ⊆ S) (far : Disjoint S U) (p : 0 < ε) :
    ∃ (V : Set Site) (τ k : Fin N → Bop K) (ρ : Y.Pt → K.Map (Fin N) Unit), V.Countable ∧ Disjoint S V ∧ U ⊆ V ∧ (∀ i, (τ i).On V ∧ (k i).On V ∧ (k i).lattice ≤ ball 0) ∧
      (∀ y, On V (ρ y).graph ∧ (ρ y).act (ball 0) ≤ ball 0 ∧ (B y).pow _ ≤ (ρ y).ker) ∧ (Y.gauss.mean fun y => rk ((ρ y).comp (Bop.toMap (col τ)) - 1).range) ≤ 5 * ε ∧
      (Y.gauss.mean fun y => head D' ((ρ y).comp (Bop.toMap (col (κ y * k ·))))) ≤ 8 * ε ∧
      (Y.gauss.mean fun y => Map.tail (-D) ((ρ y).comp (Bop.toMap (col (κ y * k ·))))) ≤ ε := by
  obtain ⟨ℓ, -⟩ := h.line
  obtain ⟨T, dT, cT, (room : Room _ _)⟩ := exists_perm_into ℓ.countable s far
  obtain ⟨V, dV, cV, (room' : Room _ _)⟩ := exists_perm_into cT s dT
  have size (y) : N * exc ⊤ (B y) ≤ 1 + ε := by grw [ℓ.corank, mul_div_left_comm, div_self_le_one, mul_one]
  have pre : Fam Y U fun y => (Bop.val (κ y)).preimage (B y) := .of (SteinbergForms.Sections.reads_form ⟨⟨_, h.base.choose_spec.1.1⟩,
    fun y => (h.on y).mono (far.mono_left le).subset_compl_left⟩ ℓ.fam.reads).2 fun y => Class.HasMap.preimage (h.on y) (ℓ.fam.on y)
  obtain ⟨_, oτ, iτ, gτ⟩ := room.exists_column (g := 1) (by simpa using ℓ.fam) ℓ.countable ℓ.fam.on N p size
  obtain ⟨_, ok, ik, gk⟩ := room.exists_column (g := 1) (by simpa using pre) ℓ.countable pre.on N p fun y => by grw [FilledFibreForms.excess_preimage₄, le_top (a := Lin.Map.image _ ⊤), size]
  obtain ⟨τ, rfl⟩ := exists_col iτ
  obtain ⟨k, rfl⟩ := exists_col ik
  choose ρ oρ iρ kills inv using fun y => room'.exists_row oτ (Class.pow _ (On.mono (ℓ.fam.on y) room.subset))
  have one : (Y.gauss.mean fun y => rk ((ρ y).comp (Bop.toMap (col τ)) - 1).range) ≤ 5 * ε := by
    refine (Y.gauss.mean.mono fun y => (inv y).trans (add_le_add le_rfl (rk_preimage_le ..))).trans ?_
    simp only [Weight.map_add, Weight.map_sub, Weight.const_mul, mean_const]; linarith [h.rank]
  have eq (y) : Bop.toMap (col (κ y * k ·)) = (diag _ (Bop.val (κ y))).comp (Bop.toMap (col k)) := by ext; simp [Bop.toMap_apply, diag_apply]
  have all (y) : (diag (Fin N) (Bop.val (κ y))).act (ball 0) = (κ y).lattice.pow _ := Labels.act_diag_ball _
  have drop (y M) : (ρ y).act (M ⊔ sub ((B y).pow _)) ≤ (ρ y).act M := by grw [act_sup, act_sub, image_le_iff.2 (kills y)]; simp
  have deep (y t) : (ρ y).act (ball t) ≤ ball t := by simpa [← act_twist] using (twist t).mono (iρ y)
  refine ⟨V, τ, k, ρ, cV, dV, room.subset.trans room'.subset, fun i => ⟨(on_col oτ i).mono room'.subset, (on_col ok i).mono room'.subset, lattice_col ik i⟩,
    fun y => ⟨oρ y, iρ y, kills y⟩, one, ?_, le_trans ?_ h.upper⟩
  · refine (Y.gauss.mean.mono (g := fun y => rk ((ρ y).comp (Bop.toMap (col τ)) - 1).range + N * gens (ball D') ((κ y).lattice ⊔ sub (B y)) +
      gens (ball 0) ((Bop.toMap (col k)).act (ball 0) ⊔ sub (((Bop.val (κ y)).preimage (B y)).pow _))) fun y => ?_).trans
        (by simp only [Weight.map_add, Weight.const_mul]; linarith [h.lower])
    have a := (Map.nearly_sub 1 ((ρ y).comp (Bop.toMap (col τ))) (ball D')).trans_le (Z := (ρ y).act ((ball D').pow _))
      ((act_comp ..).trans_le (act_mono _ (by simpa [← act_twist] using (twist D').mono iτ)))
    have b := (Map.nearly_act (nearly_pow (N := N) (nearly_gens (M := ball D') ((κ y).lattice ⊔ sub (B y)))) (ρ y)).trans_le
      (Z := (ρ y).act ((diag _ (Bop.val (κ y))).act (ball 0))) (by simpa [all, pow_sup] using drop y ((κ y).lattice.pow _))
    have c := (Map.nearly_act (Map.nearly_act (nearly_gens (M := ball 0) ((Bop.toMap (col k)).act (ball 0) ⊔ sub (((Bop.val (κ y)).preimage (B y)).pow _)))
      (diag _ (Bop.val (κ y)))) (ρ y)).trans_le (Z := ((ρ y).comp (Bop.toMap (col (κ y * k ·)))).act (ball 0)) (by
        rw [eq, act_comp, act_comp, act_sup, act_sub]
        exact (act_mono _ (sup_le_sup_left (sub.mono (image_le_iff.2 fun x => by simp [diag_apply])) _)).trans (drop ..))
    rw [act_one, ← rk_range_neg, neg_sub] at a
    simpa only [add_zero, twist_zero] using! ((a.trans b).trans c).gens_le
  rw [← Weight.const_mul]
  refine Weight.mono _ fun y => tail_le (d := 0) (s := D)
    (((Map.nearly_act (nearly_pow (N := N) (nearly_gens (ball D ⊔ sub (B y)) (κ y).lattice_within)) (ρ y)).trans_le ?_).of_le_left (by grw [eq, act_comp, act_comp, ik, all]))
  simpa [pow_sup] using (drop y _).trans (deep y D)

variable (Y σ) in
theorem eventually_solid (w : Width) (p : 0 < η) : ∀ᶠ ε in 𝓝 0, ∀ {ι : Type} [Fintype ι] {U A B} {P : ι → Y.Pt → Bop K}, U.Countable → Disjoint Y.sites U → Fam Y U A → Fam Y U B →
    (∀ y, A y ≤ B y) → (∀ i y, (P i y).On U) → (∀ i, Base Y B (weight σ fun _ => ε) (weight σ w) (P i)) →
    (1 - 8 * ε ≤ Y.gauss.mean fun y => exc (ev (col P) y).range ((B y).pow ι)) → (∀ v : Width, v.Pos → (∀ i, 2 * ε ≤ v i) →
      Nat.card ι * exc (Y.frame (σ.div v)) (sections Y _ A) ≤ (1 + ε) * rk (Y.frame (σ.div (v + w + fun _ => 3 * ε)))) → Solid Y U A B P (weight σ w) η := by
  have small (c : ℝ) : ∀ᶠ ε in 𝓝 0, weight σ (fun _ => c * ε) ≤ fun _ => η :=
    eventually_all.2 fun k => ((show Continuous fun ε => σ.scale k * (c * ε) by fun_prop).tendsto' 0 0 (by simp)).eventually_le_const p
  filter_upwards [small 1, small 2, small 3, eventually_le_nhds (div_pos p (show (0 : ℝ) < 8 by simp))] with ε one two three l ι _ U A B P c far a b le on base rank few
  refine ⟨c, far, p, a, b, le, on, fun i => (base i).imp fun _ k => ⟨k.1, fun u l => k.2 u (le_trans (by simpa using one) l)⟩, by linarith, fun {u} k => ?_⟩
  obtain ⟨v, rfl⟩ := (weight σ).surjective u
  refine (few v (σ.swap.surjective.forall.2 fun i => pos_of_mul_pos_right (p.trans_le (k i)) (σ.pos i).le) ((weight σ).le_iff_le.1 (two.trans k))).trans
    (mul_le_mul (by linarith) (vol_mono (Y := Y) (u := weight σ _) ?_) (rk_nonneg _) (by positivity))
  grw [weight_add, weight_add, three]

variable (X) in
noncomputable def still : (Y.Pt → K.Map Unit Unit) →+* Germ Y (inner X) := (Cores.mk _).comp (Pi.constRingHom ..)

variable (X) in
noncomputable def plain : (Y.Pt → Bop K) →+* Germ Y (inner X) := (still X).comp (Bop.val.compLeft _)

theorem rank_still (x) : rank (still X x) = Y.gauss.mean fun y => rk (x y).range := tendsto_nhds_unique (tendsto_rank _ fun _ => x) tendsto_const_nhds

theorem germTail_still_eq_mean_tail (d x) : tl d (still X x) = Y.gauss.mean fun y => Map.tail d (x y) := tendsto_nhds_unique (tendsto_germTail _ d fun _ => x) tendsto_const_nhds

theorem Inside.still_mul {ρ : Y.Pt → K.Map Unit Unit} (h : Inside B f) (k : ∀ y, B y ≤ (ρ y).ker) : still X ρ * plain X f = 0 :=
  eq_zero_of_rank ((rank_still (ρ * _)).trans_le ((Weight.mono _ fun y => rk_comp_le _ (k y)).trans h))

variable (X σ) in
structure Model (S : Set Site) (O : Set X.G) (w : Width) (v e d D : ℝ) where
  (V U : Set Site)
  N : ℕ
  ε : ℝ
  B : Y.Pt → K.Sub Unit
  line : Line X V B (w + fun _ => ε) ((1 + ε) / N) ε
  P : Fin N → Y.Pt → Bop K
  τ : Fin N → Bop K
  ρ : Fin N → Y.Pt → K.Map Unit Unit
  (F c : Y.Pt → Bop K)
  small : ε ∈ Set.Ioc 0 e
  supp (j) : (line.χ j).supp ⊆ O
  expr : IsExpr X B
  subset : V ⊆ U
  root : Y.sites ⊆ S
  far : Disjoint S U
  solid : Solid Y U line.kernel B P (weight σ w) e
  base (i) : Base Y B (weight σ fun _ => v) (weight σ w) (P i)
  on (y) : (F y).On U ∧ (c y).On U
  on_ρ (i) : (τ i).On U ∧ ∀ y, On U (ρ i y).graph
  kills (i y) : B y ≤ (ρ i y).ker
  bounded (i y) : (ρ i y).act (ball 0) ≤ ball (-D)
  inverse : rank (∑ i, still X (ρ i) * plain X (fun _ => τ i) - 1) ≤ e
  tail : tl d (∑ i, still X (ρ i) * plain X (P i)) ≤ e
  integral : Y.gauss.Integral (σ.div w + e • std n 1) F
  flat : Map.Flat Y e e c
  inside (i) : Inside B ((fun _ => τ i) * c - P i * F)

theorem sum_still (ρ : ι → Y.Pt → K.Map Unit Unit) (P : ι → _) : ∑ i, still X (ρ i) * plain X (P i) = still X fun y => ∑ i, ρ i y * Bop.val (P i y) := by
  simp only [plain, RingHom.comp_apply, ← map_mul, ← map_sum]; congr 1; ext1; simp

theorem sum_inside {ρ : ι → Y.Pt → K.Map Unit Unit} {z P : ι → _} {c F} (k : ∀ i y, B y ≤ (ρ i y).ker) (h : ∀ i, Inside B (z i * c - P i * F)) :
    (∑ i, still X (ρ i) * plain X (z i)) * plain X c = (∑ i, still X (ρ i) * plain X (P i)) * plain X F := by
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by simpa [mul_sub, sub_eq_zero, mul_assoc] using (h i).still_mul (X := X) (k i)

noncomputable def divideByScalar (t : ℝ) : K.Map Unit Unit := (scalarMap t).inv (scalarMap_bijective t)

@[simp] theorem mul_divideByScalar (t) : scalarMap t * divideByScalar (K := K) t = 1 := Lin.Map.comp_inv ..

@[simp] theorem unscale_mul (t) : divideByScalar (K := K) t * scalarMap t = 1 := Lin.Map.inv_comp ..

@[simp] theorem act_divideByScalar (t) (M : K.Mod Unit) : (divideByScalar t).act M = twist (-t) M := by
  simpa only [act_mul, act_scalarMap, twist_twist, add_neg_cancel, twist_zero, act_one] using congr(($(unscale_mul (K := K) t)).act (twist (-t) M))

theorem on_divideByScalar (S t) : On S (divideByScalar (K := K) t).graph := by rw [divideByScalar, Lin.Map.graph_inv]; exact Class.relSymm _ (on_scalarMap ..)

theorem tail_divideByScalar (s t) (f : K.Map Unit Unit) : Map.tail t (divideByScalar s * f) = Map.tail (-s + t) f := by
  have := tail_scalar s (-s + t) (divideByScalar s * f)
  rwa [← mul_assoc, mul_divideByScalar, one_mul, add_neg_cancel_left, eq_comm] at this

theorem on_mul {x z : K.Map Unit Unit} (a : On S x.graph) (b : On S z.graph) : On S (x * z).graph := Class.HasMap.comp a b

theorem scalar_cancel (t) (x z : K.Map Unit Unit) : divideByScalar t * x * (scalarMap t * z) = x * z := by
  rw [(Map.commute_of_on (on_divideByScalar ∅ t) (show On .univ x.graph by simp) (by simp)).eq, mul_assoc, ← mul_assoc _ _ z]; simp

variable (X σ) in
set_option maxHeartbeats 600000 in
theorem eventually_model (packs : X.Packs σ.div) (pw : w.Pos) (p : 0 < e) : ∀ᶠ ε in 𝓝[>] 0, ∀ {S U O N v D D' B κ}, IsFlat X σ U O N w v ε D D' B κ → v ≤ ε →
    S.Countable → Y.sites ⊆ S → Disjoint S U → Nonempty (Model X σ S O w v e (D' + e - D) (D' + e)) := by
  obtain ⟨δ, q, trim⟩ := exists_trimmed Y (weight σ w) p
  obtain ⟨η, z, divide⟩ := (eventually_divide Y (weight σ w) q).exists_gt
  rw [eventually_nhdsWithin_iff]
  filter_upwards [eventually_solid Y σ w p, eventually_solid Y σ w z, eventually_le_nhds (show 0 < δ / 21 by positivity), eventually_le_nhds (show 0 < e / 5 by positivity)]
    with ε solid solid' tiny small (pos : 0 < ε) S V O N v D D' B κ h le cS sub far
  obtain ⟨U, τ, k, ρ, cU, dU, subset, hk, hρ, one, head, tail⟩ := h.exists_row cS sub far pos
  obtain ⟨ℓ, supp⟩ := h.line
  have off := dU.mono_left sub
  let P (i) : Y.Pt → Bop K := κ * fun _ => k i
  have oP (i y) : (P i y).On U := ((h.on y).mono subset).mul (hk i).2.1
  have base {u} (l : v ≤ u) (i) : Base Y B (weight σ fun _ => u) (weight σ w) (P i) :=
    Base.change (by simpa [div_eq] using h.base) ((weight σ).monotone (a := fun _ => v) fun _ => l) ℓ.fam ℓ.fam (fun _ => le_rfl)
      (fun y => (h.on y).mono (subset.trans off.subset_compl_left)) (hk i).2.2 ((hk i).2.1.mono off.subset_compl_left)
  have kills (i y) := kills_entry (hρ y).2.2 i
  let φ (y) := (ρ y).comp (Bop.toMap (col (κ y * k ·)))
  choose s int near using fun y => Generators.exists_solve (scalarMap D' : K.Map Unit Unit) (φ y) ⊥
  let x (y) := s y * divideByScalar D'
  have inv : rank (1 - still X φ * still X x) ≤ 8 * ε := (rank_still (1 - φ * x)).trans_le <| le_trans (Weight.mono _ fun y => by
    have := near y
    simp only [excess_bot₂, act_scalarMap, twist_ball, add_zero, show ValuedField.sub (⊥ : K.Sub Unit) = ⊥ by simp, sup_bot_eq] at this
    refine le_of_eq_of_le (congrArg (fun f : K.Map Unit Unit => rk f.range) ?_) ((Map.rk_mul_le (scalarMap D' - (φ y).comp (s y)) (divideByScalar D')).1.trans this)
    rw [sub_mul, mul_divideByScalar]; rfl) head
  have full : 1 - 8 * ε ≤ rank (still X φ) := by
    have := rank_add (1 - still X φ * still X x) (still X φ * still X x)
    rw [sub_add_cancel, rank_one] at this; linarith [(rank_mul (still X φ) (still X x)).1]
  have rank' : 1 - 8 * ε ≤ Y.gauss.mean fun y => exc (ev (col P) y).range ((B y).pow _) :=
    full.trans ((rank_still _).trans_le (Weight.mono _ fun y => by simpa only [sum_entry] using! rk_sum_le (kills · y) P y))
  have few (u : Width) (pu : u.Pos) (l : ∀ i, 2 * ε ≤ u i) :
      Nat.card (Fin N) * exc (Y.frame (σ.div u)) (sections Y _ ℓ.kernel) ≤ (1 + ε) * rk (Y.frame (σ.div (u + w + fun _ => 3 * ε))) := by
    grw [line_count packs ℓ (off.mono_right subset) pu (fun i => (add_pos (pw i) pos).le) fun i => by linarith [l i], ← mul_assoc]
    exact mul_le_mul (by grw [Nat.card_fin, mul_div_left_comm, div_self_le_one, mul_one])
      (vol_mono (Y := Y) ((weight σ).monotone fun i => by simp; linarith)) (rk_nonneg _) (by positivity)
  have fam := fam_kernel ℓ (off.mono_right subset)
  obtain ⟨c, narrow, F, mF, ins⟩ := divide (solid' cU off (fam.mono subset) (ℓ.fam.mono subset) ℓ.le oP (base le) rank' few).isApproximateBasis_of_solid τ
  obtain ⟨r, -, flat, deep⟩ := trim (d := D') (x := x) narrow mF (by
    have eq := sum_inside (X := X) kills ins
    simp only [sum_still, sum_entry] at eq
    replace one := (rank_still (X := X) ((fun y => (ρ y).comp (Bop.toMap (col τ))) - 1)).trans_le one
    change _ = still X φ * _ at eq
    have : rank (still X φ * (still X x * plain X c - plain X F)) ≤ 8 * ε + 5 * ε := by
      grw [← inv, ← one, ← rank_add, ← (rank_mul (_ + _) (plain X c)).1, ← rank_neg, mul_sub, ← eq, map_sub, _root_.map_one]
      exact le_of_eq (congrArg _ (by noncomm_ring))
    exact (rank_still (X := X) _).symm.trans_le (show rank (still X x * plain X c - plain X F) ≤ δ by linarith [(rank_mul (still X φ) (still X x * plain X c - plain X F)).2.2]))
    (Weight.le_const _ fun y => (gens_of_le (by simpa [x, act_mul, ← act_twist] using (twist (-D')).mono (int y))).trans_le q.le)
  have ring (b : Bool) : cond b (c * r) (F * r) ∈ Y.ring := by cases b; exacts [⟨_, deep.1⟩, ⟨_, flat.1.1⟩]
  obtain ⟨g, fix, o⟩ := Y.exists_fixing ring cU cS dU.symm
  obtain ⟨T, cT, dT, oT⟩ := exists_sites (Y := Y) (a := fun b => g • cond b (c * r) (F * r)) (fun b => ⟨_, Y.perm_mem g (ring b).choose_spec⟩) o
  have l := subset.trans (Set.subset_union_left (t := T))
  refine ⟨⟨V, U ∪ T, N, ε, B, ℓ, P, fun i => (Bop.power K (D' + e)).1 * τ i, fun i y => divideByScalar (D' + e) * entry (ρ y) i, Filling.pw (D' + e) * g • (F * r), g • (c * r),
    ⟨pos, by linarith⟩, supp, h.expr, l, sub, dU.union_right dT,
    solid (cU.union cT) ((dU.union_right dT).mono_left sub) (fam.mono l) (ℓ.fam.mono l) ℓ.le (fun i y => On.inl (oP i y)) (base le) rank' few, base le_rfl,
    fun y => ⟨(Bop.on_power ..).mul (On.inr (oT false y)), On.inr (oT true y)⟩,
    fun i => ⟨(Bop.on_power ..).mul (On.inl (hk i).1), fun y => on_mul (on_divideByScalar ..) (On.inl (on_entry (hρ y).1 i))⟩,
    fun i y z m => by simp [show entry (ρ y) i z = 0 by simpa using kills i y m], fun i y => ?_, ?_, ?_,
    (((deep.perm g).vanishes_power_mul _).mono (by linarith)).integral, ⟨flat.1.perm g, by simpa only [Y.gauss.depth_perm] using flat.2⟩, fun i => ?_⟩⟩
  · grw [act_mul, entry, act_comp, act_ofMat, map_ball_le, (hρ y).2.1]; simp
  · simp only [sum_still, map_mul, Bop.val_power, scalar_cancel, sum_entry]
    exact (rank_still (_ - 1)).trans_le (one.trans (by linarith))
  · simp only [sum_still, germTail_still_eq_mean_tail, mul_assoc, ← Finset.mul_sum, tail_divideByScalar, sum_entry, show -(D' + e) + (D' + e - D) = -D by ring]
    exact tail.trans (by linarith)
  convert (((ins i).mul r).perm g).mul (Filling.pw (D' + e)) using 1
  · exact funext fun y => (On.fixed (On.mono (ℓ.fam.on y) subset) fix).symm
  simp only [smul_mul', smul_sub, smul_eq_self (oP i) fix, smul_eq_self (f := fun _ : Y.Pt => τ i) (fun _ => (hk i).1) fix]
  rw [← power_comm₂, ← mul_assoc (P i), ← power_comm₂]
  change Filling.pw _ * (fun _ => τ i) * _ - _ = _
  noncomm_ring

end SteinbergForms.Canonical.Folding.Cores
