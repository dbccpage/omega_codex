import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Cores.ReadingsIsomorphism

namespace SteinbergForms.Canonical.Folding.Cores

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology PairedFactors
open SteinbergRankThree (Bop)
open Cover.Lengths (sections Reads value)
open Filling.Divisor (std deg volume)
open Tame (wt)
open SteinbergForms.Atom (rg range_mul_eq_image)
open Lin.Map (mem_image mem_preimage image_le_iff image_mono image_comp)
open Finset (univ mem_univ)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {X : Target Y} {σ : Scales} {𝒦 : Kernels X σ} {S U V : Set Site}
  {u v w : Fin 2 → ℝ} {e r δ : ℝ} {T : Tower 𝒦} {f : T.Seq} {x z : Germ Y (outer X)} {O O' : Set X.G}

set_option linter.unusedSectionVars false

theorem rank_step {C a b : ℝ} {A P u v : Germ Y (outer X)} (s : Scalar C P) (h : rank (A * u - v * x) ≤ a) (k : rank (P * x - z) ≤ b) : rank (P * A * u - v * z) ≤ a + b := by
  grw [← h, ← k, ← (rank_mul P (A * u - _)).2.1, ← (rank_mul v (_ - z)).2.1, ← rank_add, mul_sub, mul_sub, (s v).1.left_comm, sub_add_sub_cancel, mul_assoc]

theorem scalar_one : Scalar 0 (1 : Germ Y (outer X)) := by simp [Scalar]

theorem rank_chain {C D a : ℝ} {P Q h F c c' d g G x₁ x₂ x₃ x₄ : Germ Y (outer X)} (s : Scalar C P) (t : Scalar D Q) (eq : h * F = c) (e₁ : rank (P * 1 - F * x₁) ≤ a)
    (e₂ : rank (P * (c * x₁) - c' * x₂) ≤ a) (e₃ : rank (P * x₂ - d * x₃) ≤ a) (near : rank (g * G - d) ≤ e) (e₄ : rank (P * (G * x₃) - x₄) ≤ a) :
    rank (Q * (P * (1 * (P * (P * P)))) * h - c' * g * (Q * x₄)) ≤ 4 * a + e := by
  replace e₁ := (rank_mul h _).2.1.trans e₁
  replace near := (rank_mul _ x₃).1.trans near
  rw [mul_one, mul_sub, ← mul_assoc, eq, ← (s h).1.eq, ← one_mul (c * x₁)] at e₁
  rw [← rank_neg, sub_mul, neg_sub, mul_assoc, ← one_mul (d * x₃)] at near
  replace e₂ := rank_step s e₁ e₂
  rw [one_mul] at e₂
  replace e₃ := rank_step scalar_one (rank_step s e₂ e₃) near
  rw [← mul_assoc c'] at e₃
  exact (rank_step (z := Q * x₄) (b := 0) t (rank_step s e₃ e₄) (by simp)).trans (by linarith)

theorem exists_common {L : ℕ → Twist T O w} (far : Pairwise fun i j => Disjoint (L i).U (L j).U) (I : Finset ℕ) : ∃ c : T.Seq, Good 0 c ∧ Iso (T.val c) ∧
    (∀ i, Commute (L i).c c) ∧ ∀ i ∈ I, ∃ f, Good w f ∧ (L i).h⁻¹.1 * T.θ c = T.θ f := by
  induction I using Finset.induction with
  | empty => exact ⟨1, good_one le_rfl, ⟨1, one_mem _, T.val.map_one.symm⟩, by simp⟩
  | insert i I _ ih =>
    obtain ⟨c, good, iso, comm, k⟩ := ih
    refine ⟨(L i).c * c, (L i).good.2.mul good, map_mul T.val .. ▸ (L i).iso.mul iso, fun j => .mul_right ?_ (comm j),
      (Finset.forall_mem_insert ..).2 ⟨⟨_, (L i).good.1.mul good, by simp [← (L i).second, mul_assoc]⟩, fun j m => ?_⟩⟩
    · obtain rfl | ne := eq_or_ne j i; exacts [rfl, commute_seq (fun _ _ => ((L j).on.2 ..).mono (far ne).subset_compl_right) (L i).on.2]
    obtain ⟨f, good, e⟩ := k j m
    exact ⟨_, good.mul (L i).good.2, by rw [(comm i).eq, map_mul, ← mul_assoc, e, map_mul]⟩

variable (H : Flats X σ)
include H

variable (T) in
theorem Flats.exists_lower (pr : 0 < r) (p : 0 < e) (l : e ≤ 1) : ∃ D ≥ 0, ∀ U : Set Site, U.Countable → ∃ (h : _) (F c : T.Seq), Whole (weight σ (fun _ => r) + fun _ => e) F ∧
    Whole (fun _ => e) c ∧ Long e c ∧ rank (h * T.θ F - T.θ c) ≤ e ∧ (∀ f : T.Seq, (∀ j y, ((f j).1 y).On U) → Commute h (T.θ f)) ∧ ∀ x, T.Holds r x → tl D (h * x) ≤ 0 := by
  obtain ⟨ε, model, q⟩ := ((eventually_model X σ 𝒦.packs (w := fun _ => r) (fun _ => pr) p).and self_mem_nhdsWithin).exists
  obtain ⟨D, deep⟩ := H.deep r pr ε q
  refine ⟨max (D + e) 0, le_sup_right, fun U c => ?_⟩
  have this (j) : ∃ M : Model X σ T.S .univ (fun _ => r) (min ε (err j)) e (D + e - 0) (D + e), Disjoint U M.U := by
    obtain ⟨V, N, B, κ, far, h⟩ := deep _ (lt_min q (err_pos j)) _ (T.countable.union c)
    obtain ⟨M⟩ := model h inf_le_left (T.countable.union c) ((T.A 0).le.trans Set.subset_union_left) far
    exact ⟨{ M with root := (T.A 0).le, far := M.far.mono_left le_sup_left }, M.far.mono_left le_sup_right⟩
  choose M far using this
  refine ⟨glue X fun j => (M j).read (T.A j).θ (M j).P, fun j => ⟨_, (M j).F_mem⟩, fun j => ⟨_, (M j).c_mem⟩,
    .of_forall fun j => by simpa only [smul_std, map_add] using! (M j).integral, .of_forall fun j => smul_std (n := n) e ▸ (M j).flat.1,
    long_of (.of_forall fun j => ⟨e, ⟨p, l⟩, e, le_rfl, (M j).flat⟩), ?_,
    fun f o => Commute.map (x := fun j => (M j).read (T.A j).θ (M j).P) (y := fun j => (T.A j).θ (f j))
      (funext fun j => (M j).commute (T.A j) (f j).2 fun y => (o j y).mono (far j).subset_compl_right) (glue X), ?_⟩
  · rw [T.θ_def, T.θ_def, glue_mul, glue_sub]
    exact le_of_tendsto' (rank_glue _) fun j => (M j).second (T.A j)
  rintro _ ⟨x, rfl, k⟩
  rw [glue_mul]
  exact (germTail_anti _ le_sup_left).trans (le_of_tendsto (tendsto_germTail_glue _ _) ((k.and (err_le pr)).mono fun j k =>
    (M j).bound (T.A j) inf_le_right (fun _ => pr.le) (k.1.mono (fun _ => k.2) fun _ => le_add_of_nonneg_left (err_pos j).le)))

set_option maxHeartbeats 400000 in
theorem Flats.bounded {L : ℕ → Twist T O w} (far : Pairwise fun i j => Disjoint (L i).U (L j).U) (p : 0 < δ) : ∃ C ≥ 0, ∃ P, Scalar C P ∧ ∀ i (I : Finset ℕ), ∃ z : Germ Y (outer X),
    rank (P * (L i).h.1 - z) ≤ δ ∧ ∀ j ∈ I, (L j).h⁻¹.1 * z ∈ integers Y (outer X) := by
  obtain ⟨e, q, one, small⟩ := ((eventually_le_nhds one_pos).and (eventually_le_nhds (show 0 < δ / 9 by positivity))).exists_gt
  obtain ⟨r, pr, whole⟩ := (eventually_whole (X := X) σ w).exists
  obtain ⟨D, pD, lower⟩ := H.exists_lower T (r := 1 + r) (by positivity) q one
  have big (v : Fin 2 → ℝ) : ∀ᶠ R in atTop, v ≤ weight σ fun _ => R := eventually_all.2 fun k => (tendsto_id.const_mul_atTop (σ.pos k)).eventually_ge_atTop (v k)
  obtain ⟨R, ⟨pR, first⟩, ⟨-, second⟩, l, l'⟩ := ((eventually_whole (X := X) σ w).and ((eventually_whole (X := X) σ 0).and
    ((big (weight σ (fun _ => 1 + r) + fun _ => e)).and (big fun _ => e)))).exists
  obtain ⟨C, pC, inv⟩ := T.exists_inverse pR q
  have s := scalar_power (Y := Y) (𝒱 := outer X)
  refine ⟨_, by positivity, _, (s D).mul ((s C).mul (scalar_one.mul ((s C).mul ((s C).mul (s C))))), fun i I => ?_⟩
  obtain ⟨c, good, iso, -, k⟩ := exists_common far I
  choose! f hf eq using k
  obtain ⟨U, cU, -, o⟩ := exists_support f
  obtain ⟨h, F, d, hF, hd, long, near, comm, tail⟩ := lower U cU
  obtain ⟨x₁, h₁, e₁⟩ := inv (first (L i).good.1) ((L i).iso_F.long q) (T.holds_one (by positivity))
  obtain ⟨x₂, h₂, e₂⟩ := inv (second good) (iso.long q) (h₁.mul one_pos (second (L i).good.2))
  obtain ⟨x₃, h₃, e₃⟩ := inv (hd.mono l') long (h₂.mono one_pos (by simpa))
  obtain ⟨x₄, h₄, e₄⟩ := inv (second (good_one le_rfl)) (Iso.long ⟨1, one_mem _, T.val.map_one.symm⟩ q) (h₃.mul one_pos (hF.mono l))
  rw [T.θ.map_one, one_mul] at e₄
  refine ⟨_, (rank_chain (s C) (s D) (L i).second e₁ e₂ e₃ near e₄).trans (by linarith), fun j m => mem_integers ?_⟩
  rw [← mul_assoc (L j).h⁻¹.1, ← mul_assoc (L j).h⁻¹.1, eq j m, ← (comm _ (o j)).eq, ← (power_comm D (h * T.θ (f j))).left_comm, germTail_power_mul, add_zero, mul_assoc]
  exact tail _ (h₄.mul one_pos (whole (hf j m)))

variable (T) in
set_option maxHeartbeats 600000 in
include T in
theorem Flats.nonempty_seed {B : ℝ} (pw : ∀ k, 0 < w k) (big : ∀ k, n * w k ≤ B) (p : 0 < δ) (o : O ∈ 𝓝 1) : Nonempty (Seed X (outer X) O w B δ) := by
  classical
  obtain ⟨L, -, far⟩ := @exists_seq_of_forall_finset_exists' (Twist T .univ w) (fun _ => True) (fun L M => Disjoint L.U M.U) ⟨fun _ _ h => h.symm⟩ fun s _ =>
    (H.exists_twist T pw univ_mem (s.countable_toSet.biUnion fun L _ => L.countable)).imp fun _ h => by simpa using h
  have cL := Set.countable_iUnion (L · |>.countable)
  have ratio {M : Twist T .univ w} (d : Disjoint (⋃ i, (L i).U) M.U) (i) : Frac 0 (((L i).h⁻¹ * (L i).k).1 * M.J.1) := by
    rw [← Units.val_mul, show (L i).h⁻¹ * (L i).k = (L i).J⁻¹ by simp [Twist.J], ← (M.comm_J (L i) (Set.disjoint_iUnion_left.1 d i)).inv_right.eq]; exact H.ratio M (L i) pw
  obtain ⟨M, dM⟩ := H.exists_twist T pw univ_mem cL
  have form (i) : Frac (std n w) ((L i).h⁻¹.1 * M.J.1) := by
    rw [(M.comm ((L i).free (Set.disjoint_iUnion_left.1 dM i).symm).2).units_inv_left.eq,
      Units.inv_eq_of_mul_eq_one_right (a := T.θ (L i).F * (L i).unit_c.unit⁻¹.1) (by simp [← mul_assoc, (L i).second]), ← mul_assoc]
    exact (H.has M pw (L i).good.1.near).mul (isForm_inv (H.narrow (L i).good.2.near))
  obtain ⟨I, I', g, g', hg, hg', tails⟩ := exists_core (a := fun i => (L i).h⁻¹) (k := (L · |>.k))
    (fun _ ne => exists_contracts form ne fun _ => (Units.isUnit _).mul (Units.isUnit _)) (fun _ ne => exists_contracts (ratio dM) ne fun _ => (Units.isUnit _).mul (Units.isUnit _))
    (fun i j ne => have k := (L j).commute ((L i).free (far ne).symm).1; ⟨(Commute.units_of_val k.2).inv_right, .units_of_val k.1⟩) (L · |>.mem) (fun _ => H.bounded far) p
  obtain ⟨c, good, iso, -, k⟩ := exists_common far I
  choose F hF eq using fun i : I => k i i.2
  obtain ⟨m, z, x, hm, hz, rank, bezout⟩ := H.bezout T pw big p
  obtain ⟨u, eu⟩ := isUnit_θ good fun _ => iso.long
  let f (a : Option (I ⊕ (Fin 2 → Fin n))) := a.elim 1 (Sum.elim F m)
  have near : ∀ a, Near w (f a) := Option.rec (good_one (pw · |>.le)).near (Sum.rec (hF · |>.near) (hm · |>.near))
  obtain ⟨U, cU, -, oU⟩ := exists_support fun a : Option _ => a.elim c f
  obtain ⟨N, dN⟩ := H.exists_twist T pw univ_mem (cL.union cU)
  obtain ⟨W, -⟩ := H.exists_twist T (w := w + fun _ => 1) (fun k => add_pos (pw k) one_pos) o cU
  obtain ⟨b, expr, -, cut⟩ := W.cut
  choose s hs using fun a => cut (f a) (near a 1 one_pos)
  obtain ⟨γ, -, eγ⟩ := hg.sum
  refine ⟨⟨_, fun a => T.θ (f a) * (g' * u)⁻¹.1, fun a => ?_, fun l a => a.elim 0 (Sum.elim (l.elim γ 0) (if l = some · then 1 else 0)), g * g'⁻¹, ?_, tails,
    fun I l => l.elim 0 (z I), fun I => Option.rec (by simpa using (Map.Poles.of_mem (a := 0) (.of_forall fun _ => zero_mem _)).isForm) (hz I),
    ⟨x * (g' * u)⁻¹.1, rank.trans (rank_unit (Units.isUnit _) x).2.ge, fun I => ?_⟩, b, expr, s, none, by simp [hs, f], fun a => by simp [hs, f, mul_assoc]⟩⟩
  · have comm (a) := N.comm (free_θ fun j y => (oU a j y).mono (dN.mono_left le_sup_right).subset_compl_right)
    have narrow : Frac 0 (g' * N.J).1 := by
      obtain ⟨γ, -, e⟩ := hg'.sum
      rw [Units.val_mul, e, Finset.sum_mul]
      exact .sum fun i => by rw [mul_assoc]; exact (has_const _).mul (ratio (dN.mono_left le_sup_left) i) (add_zero _)
    convert ((H.has N pw (near a)).mul (F := std n w) (isForm_inv (x := u) (eu ▸ H.narrow good.near))).mul (F := std n w) (isForm_inv narrow) using 1
    rw [← show T.θ (f a) * N.J.1 = N.J.1 * T.θ (f a) from comm (some a), mul_assoc _ N.J.1, ← (Commute.units_inv_left (u := u) (eu ▸ comm none)).eq]; simp [mul_assoc]
  · have zero : (const 0 : Germ Y (outer X)) = 0 := map_zero (val _)
    simp [eγ, Finset.sum_mul, f, zero, ← eq, ← eu, mul_assoc, -Finset.univ_eq_attach]
  have zero : (const 0 : Germ Y (outer X)) = 0 := map_zero (val _)
  have one : (const 1 : Germ Y (outer X)) = 1 := _root_.map_one (val _)
  simp [← bezout I, apply_ite const, zero, one, f, Finset.sum_mul, mul_assoc]

variable (𝒦) in
include 𝒦 in
theorem Flats.hasCores (W : Far X σ atTop) : HasCores X := ⟨n ^ 2 + 1, fun B => ⟨n * B, fun w m e p O o => by
  obtain ⟨T⟩ := nonempty_tower 𝒦 W
  obtain ⟨v, l, pos, δ, q, k⟩ := eventually_core X (m · |>.1) (n * B) p
  exact (H.nonempty_seed T pos (fun k => mul_le_mul_of_nonneg_left ((l k).trans (m k).2) n.cast_nonneg) q o).elim k⟩⟩

end SteinbergForms.Canonical.Folding.Cores
