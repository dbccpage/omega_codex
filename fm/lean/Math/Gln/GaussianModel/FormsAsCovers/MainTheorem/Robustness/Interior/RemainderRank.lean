import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Interior.DeepRounding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Interior.InteriorDecomposition
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Interior.AlmostRegularComplex
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Hodge.BoundarySupportedComplexes

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Inner
open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology QuaternionForms Hodge Set
open Grand.Limit (Divisors IsConvex)
open Language.Thick (coh)
open scoped ENNReal

open Limits Grand.GradedComplexes
open Ranks (koszulHomologyLength₃)

variable {P ι : Type} [Divisors P] {d K N : ℕ} {X : Summit.Model P d} {η ε a m : ℝ} {𝒰 : Ultrafilter ι}

theorem Cover.served_len {C : Cover X} {h c k M} {am : IsAmple C.A h} (s : c ∈ C.served am k N M m ε) : len (M.obj c) ≤ m := by simpa using (s.2.2 0 zero_le).2

theorem Cover.Spans.rankRow_le {C : Cover X} {M Q S c} (h : C.Spans M Q S ε) (y : Form (C.Y.all.deg C.H)) (m : c ∈ S) (n : c + y.g ∈ S) :
    rankRow y Q c ≤ rank (M.act c (c + y.g) y.x) + 2 * ε := by
  obtain ⟨T, u, v, k⟩ := h
  have near {M} (u : T ⟶ M) := And.intro (abs_le.1 (rank_near (T.act c (c + y.g) y.x) (u.app _)).1) (abs_le.1 (rank_near (u.app c) (M.act c (c + y.g) y.x)).2)
  simp only [GrMod.Hom.comm] at near
  linarith [near u, near v, k _ m, k _ n, rankRow_le_irreg y Q c, Frame.irreg_nonneg Q (c + y.g)]

variable {C : ι → Cover X} {Z : ∀ i, Set (Form ((C i).Y.all.deg (C i).H))} {t : ∀ i, (C i).Cx → ℝ} {B D W : ∀ i, Deg (C i).H}

theorem Based.part (b : Based 𝒰 C 0 0 1 B D) (p : 0 ≤ a) (l : a ≤ 1) : Based 𝒰 C 0 0 1 (a • B) (a • D) :=
  ⟨b.1.mono fun _ m => (m.smul p).mono, b.2.mono fun i => (C i).A.nef.smul_mem p, (b.3.smul p).le fun i y => by simp [← mul_sub, abs_of_nonneg p]⟩

theorem Cover.form_dvd (C : Cover X) {W : Deg C.H} {n : ℕ} (p : 0 ≤ W.1) (a0 : 0 ≤ a) (l : n * a ≤ 1) : (C.Y.all.cox C.H).form (a • W) ^ n ∣ (C.Y.all.cox C.H).form W := by
  have q := smul_nonneg a0 p
  rw [← (C.Y.all.cox C.H).form_smul (g := a • W) q]
  exact ⟨_, ((C.Y.all.cox C.H).form_sub (g := (n : ℝ) • a • W) (g' := W) (smul_nonneg n.cast_nonneg q) ((smul_smul ..).trans_le (smul_le_of_le_one_left p l))).symm⟩

variable [NeZero d]

theorem IsTestCompatible.abs_le {V} {Q : ∀ i, (C i).Cx} (test : IsTestCompatible 𝒰 C Z K η t) (pos : 0 < η) (ε0 : 0 ≤ ε) (a0 : 0 ≤ a) (small : factors d * a ≤ 1) (V0 : 0 ≤ V)
    (edge : HasNorm 𝒰 (fun i => (C i).p) (KilledByDivisor (Member C Z) V) t η) (nef : ∀ i, W i ∈ (C i).A.nef) (deep : HasDeepSizeBound 𝒰 (fun i => (C i).p + W i) Q)
    (h : ∀ᶠ i in 𝒰, (W i).1 = V ∧ Member C Z i (Q i) ∧ size ((C i).p + W i) (Q i) ≤ m ∧ ∀ k < factors d, ∀ n ≤ reach d,
      rankRow (((C i).Y.all.cox (C i).H).form (a • W i)) (Q i) ((n + 1) • ((C i).p + W i) + k • a • W i) ≤ ε) :
    ∀ᶠ i in 𝒰, |t i (Q i)| ≤ cost d 1 * |boundaryConstantCost d| * (ε + η * m) + 2 * η := by
  have low i : Dom (C i).A ((1 : ℝ) • ((C i).p + W i)) (C i).p := .of_nef (C i).ample.nef (by simpa using nef i)
  have cv i := ((C i).ample.add (nef i)).nef
  have _ (i) : Nonempty ((C i).Cx) := ⟨Q i⟩
  have s : ∀ᶠ i in 𝒰, ∃ I J : (C i).Cx, IsSplit (C i).A ((C i).p + W i) ((C i).p + W i) (boundaryConstantCost d) (((C i).Y.all.cox (C i).H).form (a • W i) ^ factors d) (Q i) I J ∧
      size ((C i).p + W i) I ≤ boundaryConstantCost d * ε := h.mono fun i h => by
    refine exists_edge ((C i).ample.add (nef i)) ((Dom.of_nef (nef i) (by simpa using (C i).ample.nef)).trans ?_) ε0 h.2.2.2
    exact (Dom.of_abs (x := factors d * a) (y := 1) (nef i) (by rwa [abs_of_nonneg (by positivity)])).congr (one_smul ..) (by rw [Tests.Cox.form_g]; module)
  obtain ⟨I, s⟩ := skolem.1 s
  obtain ⟨J, s⟩ := skolem.1 s
  have mem : ∀ᶠ i in 𝒰, ∀ ⦃E⦄, Like (C i).A ((C i).p + W i) ((C i).p + W i) E (Q i) → Member C Z i E := by
    filter_upwards [test.kills, h] with i k h E l
    refine (member_iff ((C i).ample.add (nef i))).1 (l.has (cv i) ⟨fun y m => ?_, fun _ => False.elim⟩ ((member_iff ((C i).ample.add (nef i))).2 h.2.1))
    exact ((low i).congr (one_smul ..) (one_smul ℝ _).symm).trans ((k y m).1.of_le (C i).ample.nef K.cast_inv_le_one)
  have down (E : ∀ i, (C i).Cx) (u : ∀ᶠ i in 𝒰, Under (C i).A ((C i).p + W i) (boundaryConstantCost d) (E i) (Q i)) : HasDeepSizeBound 𝒰 (fun i => (C i).p) E :=
    (deep.under (F := E) (.of_forall cv) u).change one_pos (.of_forall fun i => ⟨cv i, low i⟩)
  have on : ∀ᶠ i in 𝒰, KilledByDivisor (Member C Z) V i (J i) := by
    filter_upwards [mem, s, h] with i mem s h
    exact ⟨mem s.1.kernel, W i, h.1, s.1.kills.of_dvd ((C i).form_dvd (h.1 ▸ V0) a0 small)⟩
  filter_upwards [h, s, mem, test.add, test.norm (down I (s.mono fun _ s => s.1.image_le)) ((mem.and s).mono fun _ k => k.1 k.2.1.image) η pos,
    edge (down J (s.mono fun _ s => s.1.kernel_le)) on η pos] with i h ⟨s, le⟩ mem add u v
  have := cost_twist_constant_pos d 1; have c0 := s.image_le.1
  grw [s.test (t := t i) fun _ _ _ e x y z => add e (mem x) (mem y) (mem z), abs_add_le, u, v, size_le (cv i) (low i), size_le (cv i) (low i), le, s.kernel_le.size, h.2.2.1,
    abs_of_nonneg c0]
  linarith

variable (X) in
set_option maxHeartbeats 800000 in
theorem exists_same (N : ℕ) : ∀ᶠ K : ℕ in atTop, ∃ Λ > 0, ∀ {ι : Type} {𝒰 : Ultrafilter ι} {C : ι → Cover X} {Z t σ} {η a : ℝ}, IsInner K η a 𝒰 C → K * a ≤ 1 →
    IsTestCompatible 𝒰 C Z K η t → Ranks.Extends 𝒰 (L := fun i => (C i).stage (Z i) (C i).ample) N t σ → Bounded N 𝒰 (fun i => (C i).p) (fun i => (C i).quot a) →
    |σ (fun i => (C i).quot a) - σ fun i => (C i).Γ.sp (C i).Rel| ≤ Λ * η := by
  obtain ⟨k, big⟩ := exists_gt (N + d + reach d + factors d)
  obtain ⟨n₀, _, sheaf⟩ := exists_sheaf X (2 * k)
  filter_upwards [eventually_ge_atTop (3 * (k + n₀) + 2 + room d 2)] with K large
  obtain ⟨Λ, _, m, _, rest⟩ := exists_rest K X
  have := cost_twist_constant_pos d 1; have := lipschitzCostConstant_pos d K
  refine ⟨N * (N * (78 + 5 * lipschitzCostConstant d K)) + (3 * N ^ 2 + 1) * (n₀ * Λ) + (cost d 1 * |boundaryConstantCost d| * (8 + 2 * (n₀ * Λ) + cost d 1 * ((d + 1) * (m + n₀ * Λ))) + 2), by positivity,
    fun {_ 𝒰 C Z t σ η a} h narrow test r bounded => ?_⟩
  have η0 := h.pos; have a0 := h.nonneg; have η1 : η ≤ 1 := by linarith [h.small]
  have a1 := h.le.trans η1
  obtain ⟨V, W, c, V0, edge, nef, good⟩ := test.exists_fixed (Q := fun i W => ∀ n ∈ Iic (k + n₀), ∀ l ∈ Iic (k + n₀), ∀ j ∈ Iic (k + n₀), ∀ (nef : W ∈ (C i).A.nef) D,
      (C i).p + n • (C i).p + l • W + j • a • W = D → (koszulHomologyLength₃ ((C i).ample.add nef).axes ((C i).rest a) D ≤ Λ * η ∧ len (((C i).rest a).obj D) ≤ m) ∧
        Lies (4 * η + 4 * η) ((C i).Γ.row D) ((C i).Γ.row (D + a • W - a • (C i).e))) fun {_ 𝒱 f W} lim nef b => by
    refine (finite_Iic _).eventually_all.2 fun n x => (finite_Iic _).eventually_all.2 fun l y => (finite_Iic _).eventually_all.2 fun j z => ?_
    have fits : (1 + n * 1 + l * 1 + j * 1 + 1 + room d 2 : ℝ) ≤ K := by simp only [mem_Iic] at x y z; exact_mod_cast (by omega)
    have r0 := (room d 2).cast_nonneg (α := ℝ); have := h.le; have := h.small
    have e := ((Based.polar.step .polar n).step b l).step (b.part a0 a1) j
    have cv i : (C (f i)).p + n • (C (f i)).p + l • W i + j • a • W i - a • (C (f i)).e ∈ (C (f i)).A.nef := by
      convert add_mem (add_mem (add_mem ((C (f i)).mem_interval_p.back a0).nef (nsmul_mem (C (f i)).ample.nef n)) (nsmul_mem (nef i) l))
        (nsmul_mem ((C (f i)).A.nef.smul_mem a0 (nef i)) j) using 1; abel
    filter_upwards [rest (k := 1 + n * 1 + l * 1 + j * 1) (fun i => (C (f i)).ample.add (nef i)) (h.comp lim) ((Based.polar.add b).mono (by simp) (by norm_num)) e.mono (by positivity)
      (by linarith) (.of_forall cv), (h.comp lim).same e.mono, (h.comp lim).same ((e.add (b.part a0 a1)).back a0
        (.of_forall fun i => Set.mem_of_eq_of_mem (add_sub_right_comm ..) (add_mem (cv i) ((C (f i)).A.nef.smul_mem a0 (nef i))))).mono] with i u v w
    rintro _ _ rfl
    exact ⟨u, (v _ (.head _)).2.trans (by simpa only [Pi.add_apply, Pi.smul_apply, add_sub_cancel_right] using (w _ (.head _)).1)⟩
  have serve : ∀ᶠ i in 𝒰, ∀ n < k, ∀ l ≤ k, ∀ j ≤ k, ∀ D, (C i).p + n • (C i).p + l • W i + j • a • W i = D →
      D ∈ (C i).served ((C i).ample.add (nef i)) (2 * k) n₀ ((C i).rest a) m (Λ * η) := good.mono fun i g n x l y j z D e => by
    subst e
    have mem {x y : ℝ} (p : 0 ≤ x) (q : 0 ≤ y) := add_mem ((C i).A.nef.smul_mem p (C i).ample.nef) ((C i).A.nef.smul_mem q (nef i))
    refine ⟨by convert mem (x := n + 1) (y := l + j * a) (by positivity) (by positivity) using 1; module, ?_, fun o _ =>
      (g.2.2 (n + o) (mem_Iic.2 (by omega)) (l + o) (mem_Iic.2 (by omega)) j (mem_Iic.2 (by omega)) (nef i) ((C i).p + n • (C i).p + l • W i + j • a • W i + o • ((C i).p + W i)) (by module)).1⟩
    convert mem (x := 2 * k - (n + 1)) (y := 2 * k - (l + j * a)) (sub_nonneg.2 (mod_cast (by omega))) (sub_nonneg.2 (by grw [y, a1, z]; linarith)) using 1; module
  obtain ⟨Q, deep, spans⟩ := sheaf (c := 1 + c) (m := m) (ε := Λ * η) (fun i => (C i).ample.add (nef i)) (fun i => (C i).Γ.twist (a • (C i).e) ⊓ (C i).Γ ⊔ (C i).Rel) test (by omega)
    (fun _ => le_sup_right) ((good.and serve).mono fun i ⟨g, s⟩ => ⟨by simpa using nef i, ((Dom.refl (C i).ample.nef).add g.2.1).congr,
      fun n _ => s n (by omega) (n + 1) (by omega) 0 zero_le _ (by module)⟩)
  have ray := serve.mono fun i s n (m : n ∈ Finset.Icc 1 N) => s (n - 1) (by have := Finset.mem_Icc.1 m; omega) 0 zero_le 0 zero_le (n • (C i).p) (by
    rw [zero_smul, zero_smul, add_zero, add_zero, ← succ_nsmul', Nat.sub_add_cancel (Finset.mem_Icc.1 m).1])
  have b : Bounded N 𝒰 (fun i => (C i).p) fun i => (C i).rest a := ⟨m, ray.mono fun _ s n m => Cover.served_len (s n m)⟩
  have near : ∀ᶠ i in 𝒰, ∀ n ∈ Finset.Icc 1 N, isoError (((C i).split a).app (n • (C i).p)) ≤ (78 + 5 * lipschitzCostConstant d K) * η := (Finset.eventually_all _).2 fun n m => by
    obtain ⟨_, _⟩ : (1 : ℝ) ≤ n ∧ (n : ℝ) ≤ K := mod_cast (by have := Finset.mem_Icc.1 m; omega)
    have e : Based 𝒰 C 0 2⁻¹ K (fun i => n • (C i).p) fun i => n • (C i).p := ((Based.polar (𝒰 := 𝒰) (C := C) (x := 0)).nsmul n).mono
    filter_upwards [h.split_le e (e.1.mono fun _ m => (m.back a0).nef (by linarith [h.le, h.small]))] with i l
    exact le_of_add_le_of_nonneg_left l (isoError_nonneg _)
  have one := rank_map r.1 (fun i => (C i).split a) near ⟨_, h.fits.mono fun i f n m => by
    obtain ⟨_, _⟩ : (1 : ℝ) ≤ n ∧ (n : ℝ) ≤ K := mod_cast (by have := Finset.mem_Icc.1 m; omega)
    exact (Cover.length_subquotient_eq_dim (C i).finite).trans_le (Cover.image_zero.ge.trans (f.le ((C i).mem_interval_p.smul n.cast_nonneg).mono.congr))⟩
  rw [r.sum bounded.isFit_of_bounded b.isFit_of_bounded] at one
  obtain ⟨i, two, three⟩ := ((rank_spans r (deep.change one_pos (.of_forall fun i => ⟨((C i).ample.add (nef i)).nef, .of_nef (C i).ample.nef (by simpa using nef i)⟩)) b
    (show 0 < n₀ * (Λ * η) by positivity) ((spans.and ray).mono fun _ ⟨s, r⟩ => ⟨s.1, s.2.2, r⟩)).and (test.abs_le (ε := 4 * η + 4 * η + 2 * (n₀ * (Λ * η)))
    (m := cost d 1 * ((d + 1) * (m + n₀ * (Λ * 1)))) η0 (by positivity) a0 (le_trans (by gcongr; omega) narrow) V0 edge nef deep <| by
      filter_upwards [good, serve, spans] with i ⟨val, _, g⟩ s ⟨mem, sz, spans⟩
      refine ⟨val, mem, by grw [sz, η1], fun j _ n _ => (spans.rankRow_le _ (s n (by omega) (n + 1) (by omega) j (by omega) _ (by module))
        (s n (by omega) (n + 1) (by omega) (j + 1) (by omega) _ (by rw [Tests.Cox.form_g]; module))).trans (add_le_add_left ?_ _)⟩
      have l := (g n (mem_Iic.2 (by omega)) (n + 1) (mem_Iic.2 (by omega)) j (mem_Iic.2 (by omega)) (nef i) ((n + 1) • ((C i).p + W i) + j • a • W i) (by module)).2
      generalize (n + 1) • ((C i).p + W i) + j • a • W i = D at l ⊢
      have p : 0 ≤ (a • W i).1 := smul_nonneg a0 (val ▸ V0)
      rw [show (((C i).Y.all.cox (C i).H).form (a • W i)).x = (C i).Y.all.of (a • W i) 1 from ite_eq_left p]
      refine ((C i).finite.rank_act (b := D + a • W i) (x := (C i).Y.all.of (a • W i) 1) (by simpa using Tests.Filtration.of_mem ..)).trans_le (Lies.dim_le ⟨l.1, ?_⟩)
      rw [(C i).eq, Tests.Filtration.value_of ((C i).Y.all.one p), map_one, Module.End.one_eq_id, Submodule.map_id]
      exact (Rk.anti_right (le_sup_of_le_left (inf_le_inf_left _ ((C i).row_mono _ (D := D) (le_add_of_nonneg_right p))))).trans ((Rk.inf_self ..).trans_le l.2))).exists
  rw [abs_le] at one two three ⊢
  constructor <;> linarith only [one, two, three]

end FormsAsCovers.Summit.Robustness.Inner
