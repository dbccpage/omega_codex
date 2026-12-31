import Gln.GaussianModel.SteinbergForms.Local.SequenceConfigurations

noncomputable section
namespace SteinbergForms.Local
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms SteinbergRankThree SteinbergRankThree.Half Filter Set Theta
open scoped Topology MatrixGroups
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Shtuka Roots)
open Kummer (near)
open Real (exp)

theorem exists_nested {X J : Type} [TopologicalSpace X] [Countable J] (P : J → Set X → Prop) {N : Set X} (o : IsOpen N) (z : N.Nonempty)
    (h : ∀ j, ∀ U ⊆ N, IsOpen U → U.Nonempty → ∃ x ∈ U, ∃ W ∈ 𝓝 x, P j W) : ∃ x : ℕ → X, range x ⊆ N ∧ ∀ j, ∃ W, P j W ∧ ∀ᶠ m in atTop, x m ∈ W := by
  obtain _ | _ := isEmpty_or_nonempty J
  · exact ⟨fun _ => z.some, by simpa using z.some_mem, isEmptyElim⟩
  obtain ⟨f, s⟩ := exists_surjective_nat J
  let O := {U // U ⊆ N ∧ IsOpen U ∧ U.Nonempty}
  have this (m) (U : O) : ∃ V : O, V.1 ⊆ U ∧ ∃ W, P (f m) W ∧ V.1 ⊆ W := let ⟨x, i, W, k, p⟩ := h (f m) U U.2.1 U.2.2.1 U.2.2.2
    ⟨⟨U ∩ interior W, fun _ m => U.2.1 m.1, U.2.2.1.inter isOpen_interior, x, i, mem_interior_iff_mem_nhds.2 k⟩, inter_subset_left, W, p, fun _ m => interior_subset m.2⟩
  choose next le W p w using this
  let U (m : ℕ) : O := m.rec ⟨N, le_rfl, o, z⟩ next
  choose x i using fun m => (U m).2.2.2
  exact ⟨x, range_subset_iff.2 fun m => (U m).2.1 (i m), s.forall.2 fun j => ⟨_, p j (U j), (eventually_gt_atTop j).mono fun m l =>
    w _ _ (antitone_nat_of_succ_le (f := fun m => (U m).1) (fun _ => le _ _) l (i m))⟩⟩

variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {I : Type}

theorem Tame.integral {Y : Set (Shtuka Cl n)} (h : Tame Y) : Tame (image2 (fun (k : GL (Fin n) ℚ_[ℓ]) z => k.1 • z) (Local.integral n) Y) := by
  refine ⟨h.bdd.imp fun R => .imp_right fun b => forall_mem_image2.2 fun k i z m => le_trans ?_ (b z m),
    h.off.imp fun c => .imp_right fun b => forall_mem_image2.2 fun k i z m => by simpa [Shtuka.base_smul, _root_.norm_smul, norm_det_integral i] using b z m⟩
  simp only [pi_norm_le_iff_of_nonempty (_ • z).entry, pi_norm_le_iff_of_nonempty (z.site _), Shtuka.entry_smul, Shtuka.site_apply]
  exact fun _ _ => sum_le (norm_nonneg _) fun _ _ => (smul_le ((mem_integral.1 i).1 ..) _).trans (entry_le ..)

theorem Tame.eventually_smul {Y : Set (Shtuka Cl n)} (h : Tame Y) {δ} (p : 0 < δ) : ∀ᶠ k : GL (Fin n) ℚ_[ℓ] in 𝓝 1, ∀ z ∈ Y, ‖z.entry - (k.1 • z).entry‖ ≤ δ := by
  obtain ⟨R, l, b⟩ := h.bdd
  obtain ⟨e, E⟩ := (eventually_smul_le Cl l p).exists
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => ((continuous_const.sub (Units.continuous_val.matrix_elem i j) (f := fun _ : GL (Fin n) ℚ_[ℓ] =>
    (1 : Matrix _ _ ℚ_[ℓ]) i j)).norm.tendsto' 1 0 (by simp)).eventually_le_const (norm_pos_iff.2 (pow_ne_zero e p_ne))] with k o z m
  nth_rw 1 [← one_smul (Matrix (Fin n) (Fin n) ℚ_[ℓ]) z]
  simp only [pi_norm_le_iff_of_nonempty, Pi.sub_apply, Shtuka.entry_smul, Shtuka.site_apply, ← Finset.sum_sub_distrib, ← sub_smul]
  refine fun i j => sum_le p.le fun a _ => ?_
  grw [← div_mul_cancel₀ (_ - k.1 i a) (pow_ne_zero e p_ne), mul_smul, smul_le (by rw [norm_div]; exact div_le_one_of_le₀ (o i a) (norm_nonneg _)), E _ ((entry_le ..).trans (b z m))]

namespace Sections
variable {σ : Scale} {H Δ A Λ : Type} [Group H] [TopologicalSpace H] [Group Δ] {toH : Δ →* H} {mat : Δ →* GL (Fin n) ℚ_[ℓ]} (𝒮 : Sections σ A toH mat)
  {k K L : Lin} [Tensor k] [Tensor L] [Tensor K] [ValuedField K] [AdicField σ K] {ε η : ℝ} (e : Λ → ConfigurationLabel n H)

def pointRank (T : Test K Λ A) (g : H) (z : Shtuka Cl n) : ℝ :=
  𝒮.leafRank z (T.flat e) (fun b => g * (e (T.label b)).1) (fun b => (e (T.label b)).2.1) fun b => exp (e (T.label b)).2.2.1

section
variable {𝒱 : Ultrafilter I} (V : ValuedPow 𝒱 1 K) [Unbounded 𝒱] (g : I → H) {z : I → Shtuka Cl n} (t : Tame (range z)) (T : Test k Λ A)
include t

theorem le_count (j : SitedFieldEmbedding k K) {c} (h : ∀ᶠ m in 𝒱, 𝒮.pointRank e (T.map j) (g m) (z m) ≤ 1 - c) (p : 0 < η) :
    c ≤ T.count ((V.diag one_pos).comp j) (lower η fun l => 𝒮.family V g z (e l)) := by
  obtain ⟨η', o, l⟩ := 𝒮.count_flat_le V g t T e ((V.diag one_pos).comp j) p
  obtain ⟨C, R⟩ := (eventually_all.2 fun b => 𝒮.readable_tame (t.range_translate (e (T.label b)).2.1) (Real.exp_pos (e (T.label b)).2.2.1)).exists
  exact ((sub_le_sub_iff_left 1).1 (sub_count_le ((T.map j).flat e) _ (g := fun m b => g m * (e (T.label b)).1) (x := 𝒮.flats V g z T e)
    (fun b => 𝒮.converges_limit V _ (t.range_translate _) (Real.exp_pos _)) (h.mono fun m h => ⟨fun b => R b _ ⟨m, rfl⟩, h⟩) o)).trans l

variable [IsTopologicalGroup H]

theorem eventually_count_le (j : SitedFieldEmbedding k V.K) (p : 0 < η) (q : 0 < ε) : ∀ᶠ u : H × GL (Fin n) ℚ_[ℓ] in 𝓝 1,
    T.count j (fun l => 𝒮.family V (g · * u.1) (u.2.1 • z ·) (e l)) ≤ T.count j (lower η fun l => 𝒮.family V g z (e l)) + ε := by
  obtain ⟨η', o, l⟩ := 𝒮.count_flat_le V g t T e j p
  have tb (b) := t.range_translate (e (T.label b)).2.1
  have r (b) := Real.exp_pos (e (T.label b)).2.2.1
  obtain ⟨N, i, X⟩ := count_le_near (T.flat e) j (g := fun m b => g m * (e (T.label b)).1) (x := 𝒮.flats V g z T e) (fun b => 𝒮.converges_limit V _ (tb b) (r b)) o q
  obtain ⟨C, ⟨D, X⟩, R, S⟩ := (X.and ((eventually_all.2 fun b => 𝒮.readable_tame (tb b).integral (r b)).and (eventually_all.2 fun b => (tb b).integral.shift (r b)))).exists
  choose δ d S using (S · D)
  filter_upwards [(eventually_all.2 fun b => (by fun_prop : Continuous fun u : H => (u * (e (T.label b)).1)⁻¹ * (e (T.label b)).1).tendsto' 1 1 (by simp) i).prod_nhds
    ((eventually_all.2 fun b => (tb b).eventually_smul (d b)).and (isOpen_integral.mem_nhds (one_mem _)))] with u ⟨a, c, I⟩
  grw [← l, ← count_flat]
  refine X (g' := fun m b => g m * u.1 * (e (T.label b)).1) (fun b => 𝒮.converges_limit V _ ((t.range_smul u.2).range_translate _) (r b)) (.of_forall fun m b => ?_)
  simp only [Shtuka.translate_smul]
  have M := mem_image2_of_mem (f := fun (k : GL (Fin n) ℚ_[ℓ]) z => k.1 • z) (s := Local.integral n) I (mem_range_self (f := fun m => (z m).translate (e (T.label b)).2.1) m)
  exact ⟨R b _ M, 1, ⟨_, a b, by simp [mul_assoc]⟩, by simpa using S b _ ⟨1, one_mem _, _, ⟨m, rfl⟩, one_smul ..⟩ _ M (c b _ ⟨m, rfl⟩)⟩

theorem orbit_count_le (j : SitedFieldEmbedding k V.K) {η'} (l : η < η') (q : 0 < ε) {G : Subgroup H} (p : G × SL(n, ℚ_[ℓ])) : ∀ᶠ v : G × SL(n, ℚ_[ℓ]) in 𝓝 p,
    T.count j (lower η fun l => 𝒮.family V (fun _ => v.1) (v.2.1 • z ·) (e l)) ≤ T.count j (lower η' fun l => 𝒮.family V (fun _ => p.1) (p.2.1 • z ·) (e l)) + ε := by
  have C : Continuous fun v : G × SL(n, ℚ_[ℓ]) => ((p.1⁻¹ * v.1).1, (v.2 * p.2⁻¹).toGL) := .prodMk (by fun_prop) (Matrix.SpecialLinearGroup.continuous_toGL.comp (by fun_prop))
  filter_upwards [(C.tendsto' p 1 (by simp)).eventually (𝒮.eventually_count_le e V (fun _ => p.1) (t.range_smul p.2.toGL) (T.vary (T.param η)) j (sub_pos.2 l) q)] with v h
  simpa only [T.count_param, lower_lower, Matrix.SpecialLinearGroup.coe_GL_coe_matrix, smul_smul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_right, ← G.coe_mul,
    mul_inv_cancel_left] using h

end

variable [IsTopologicalGroup H] [TopologicalSpace Λ] {e} (ce : Continuous e) {j' : SitedFieldEmbedding k L} {x : Λ → Family L A} (cx : Family.Continuous j' x) {𝒯 : Set (Test k Λ A)}
include cx

omit [IsTopologicalGroup H] in
theorem sameTests_smul_of_norm_det_eq_one {𝒱 : Ultrafilter I} {V : ValuedPow 𝒱 1 K} [Unbounded 𝒱] {g z j} (t : Tame (range z)) (h : HaveSameType j' j x fun l => 𝒮.family V g z (e l))
    {δ} (d : ‖(mat δ).1.det‖ = 1) : HaveSameType j' j x fun l => 𝒮.family V (toH δ * g ·) ((mat δ).1 • z ·) (e l) := fun T => by
  refine le_antisymm (le_of_tendsto ((cx.tendsto T).mono_left (nhdsWithin_le_nhds (s := Iio 0))) ?_) (ge_of_tendsto ((cx.tendsto T).mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ?_) <;>
    refine eventually_mem_nhdsWithin.mono fun η p => ?_ <;> rw [← T.count_param, h]
  · refine (𝒮.count_le_smul V g t δ _ j e (neg_pos.2 p)).trans_eq ?_
    rw [T.count_param]; unfold lower; simp [d]
  · rw [T.count_param]; simpa [d, smul_smul] using 𝒮.count_le_smul V (toH δ * g ·) (t.range_smul (mat δ)) δ⁻¹ T j e p

theorem orbit_count {𝒱 : Ultrafilter I} {V : ValuedPow 𝒱 1 K} [Unbounded 𝒱] {z j} (t : Tame (range z)) {G : Subgroup H} {S : Set (G × SL(n, ℚ_[ℓ]))} (d : Dense S)
    (h : ∀ p ∈ S, HaveSameType j' j x fun l => 𝒮.family V (fun _ => p.1) (p.2.1 • z ·) (e l)) (T : Test k Λ A) :
    let f (p : G × SL(n, ℚ_[ℓ])) := T.count j fun l => 𝒮.family V (fun _ => p.1) (p.2.1 • z ·) (e l)
    (∀ p, T.count j' x ≤ f p) ∧ ∀ p ∈ S, Tendsto f (𝓝 p) (𝓝 (T.count j' x)) := by
  intro f
  have ge (p) : T.count j' x ≤ f p := le_of_tendsto ((cx.tendsto T).mono_left (nhdsWithin_le_nhds (s := Iio 0))) <|
    eventually_mem_nhdsWithin.mono fun η l => le_of_forall_pos_le_add fun ε q => by
      obtain ⟨v, m, o⟩ := d.inter_nhds_nonempty (𝒮.orbit_count_le e V t T j l q p)
      rwa [mem_ofPred, ← T.count_param, ← h v m, T.count_param, lower_zero] at o
  refine ⟨ge, fun p m => tendsto_order.2 ⟨fun s l => .of_forall fun v => l.trans_le (ge v), fun s l => ?_⟩⟩
  obtain ⟨η, o, q⟩ := ((((cx.tendsto T).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).eventually_lt_const l).and self_mem_nhdsWithin).exists
  filter_upwards [𝒮.orbit_count_le e V t T j q (half_pos (sub_pos.2 o)) p] with v a
  rw [lower_zero, ← T.count_param, ← h p m, T.count_param] at a
  exact a.trans_lt (by linarith)

include ce

theorem exists_good (c : 𝒯.Countable) (d : Test.Dense 𝒯) {j : SitedFieldEmbedding k K} {g : H} (h : ∀ T ∈ 𝒯, ∀ z ∈ offGraphs n, 𝒮.pointRank e (T.map j) g z ≤ 1 - T.count j' x ∧
      ∀ s < 1 - T.count j' x, ∃ᶠ y in near z, y ∈ offGraphs n ∧ s < 𝒮.pointRank e (T.map j) g y)
    {𝒱 : Ultrafilter ℕ} (free : (𝒱 : Filter ℕ) ≤ atTop) (V : ValuedPow 𝒱 1 K) {z N} (m : z ∈ offGraphs n) (i : N ∈ near z) :
    ∃ y : ℕ → Shtuka Cl n, range y ⊆ N ∧ Tame (range y) ∧ HaveSameType j' ((V.diag one_pos).comp j) x fun l => 𝒮.family V (fun _ => g) y (e l) := by
  have : Unbounded 𝒱 := ⟨_, tendsto_natCast_atTop_atTop.mono_left free⟩
  have := c.to_subtype
  let _ : TopologicalSpace (Shtuka Cl n) := .induced Shtuka.entry inferInstance
  have nh (z : Shtuka Cl n) : near z = 𝓝 z := (nhds_induced ..).symm
  obtain ⟨Y, o, t⟩ := exists_tame m
  obtain ⟨y, l, P⟩ := exists_nested (fun (T : 𝒯 × ℕ) W => ∀ y : ℕ → Shtuka Cl n, range y ⊆ Y → (∀ᶠ m in atTop, y m ∈ W) →
      T.1.1.count ((V.diag one_pos).comp j) (fun l => 𝒮.family V (fun _ => g) y (e l)) ≤ T.1.1.count j' x + 1 / (T.2 + 1))
    isOpen_interior ⟨z, mem_interior_iff_mem_nhds.2 (nh z ▸ inter_mem i o)⟩ fun ⟨⟨T, mT⟩, s⟩ U l op ⟨v, mv⟩ => by
      have q : 0 < 1 / (s + 1 : ℝ) / 2 := by positivity
      obtain ⟨w, ⟨-, lt⟩, mw⟩ := (((h T mT v (t.log_ne (interior_subset (l mv)).2)).2 _ (sub_lt_self _ q)).and_eventually (nh v ▸ op.mem_nhds mv)).exists
      have wY := (interior_subset (l mw)).2
      have tb (b) := t.translate (e (T.label b)).2.1.det_ne_zero
      have r (b) := Real.exp_pos (e (T.label b)).2.2.1
      have cv {y : ℕ → _} (l : range y ⊆ Y) (b) := 𝒮.converges_limit V (fun _ => g * (e (T.label b)).1) ((t.mono l).range_translate (e (T.label b)).2.1) (r b)
      have cw := cv (y := fun _ => w) (by simpa)
      have R := eventually_all.2 fun b => 𝒮.readable_tame (tb b) (r b)
      obtain ⟨C, R'⟩ := R.exists
      obtain ⟨η, a, o⟩ := (((tendsto_count ((T.map j).flat e) _ cw fun b => R' b _ ⟨w, wY, rfl⟩).eventually_le_const (sub_lt_sub_left lt 1)).and (Ioc_mem_nhdsGT one_pos)).exists
      obtain ⟨N, i, X⟩ := count_le_near ((T.map j).flat e) (V.diag one_pos) (g := fun _ b => g * (e (T.label b)).1) cw o q
      obtain ⟨C, ⟨D, X⟩, R, S⟩ := (X.and (R.and (eventually_all.2 fun b => eventually_shift_near (translate_mem (t.log_ne wY) (e (T.label b)).2.1) (r b)))).exists
      refine ⟨w, mw, _, nh w ▸ eventually_all.2 fun b => (tendsto_translate _).eventually (S b D), fun y l ev => ?_⟩
      refine (X (g' := fun _ b => g * (e (T.label b)).1) (cv l) ((ev.filter_mono free).mono fun m k b => ⟨R b _ ⟨_, l ⟨m, rfl⟩, rfl⟩, (k b).covers i⟩)).trans ?_
      rw [Test.count]; linarith
  rw [subset_def] at l
  have lY : range y ⊆ Y := fun _ m => (interior_subset (l _ m)).2
  refine ⟨y, fun _ m => (interior_subset (l _ m)).1, t.mono lY, d.haveSameType_of_count_le (𝒮.semi_family V _ (t.mono lY) ce) cx
    (fun T m η => 𝒮.le_count e V _ (t.mono lY) T j (.of_forall fun i => (h T m _ (t.log_ne (lY ⟨i, rfl⟩))).1)) fun T m => ?_⟩
  simpa using ge_of_tendsto' (tendsto_one_div_add_atTop_nhds_zero_nat.const_add (T.count j' x)) fun s => let ⟨_, a, b⟩ := P (⟨T, m⟩, s); a y lY b

end Sections
end SteinbergForms.Local
