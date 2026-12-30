import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Splitting.SubquotientRounding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Bracket

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Split

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational Robustness.Ranks Generic Grand.GradedComplexes
open Language.Thick (coh)
open Transport.Frame (irreg)
open Robustness.Hodge (boundaryConstantCost)

variable {ι : Type} {r N : ℕ} [NeZero r] {𝒰 : Ultrafilter ι} {L : ι → Stage r}

theorem rank_act_le_add_isoError {l : Stage r} {Z M V : l.Mod} (u : Z ⟶ M) (v : Z ⟶ V) (a b x) : rank (V.act a b x) ≤ rank (M.act a b x) + isoError (v.app a) + isoError (u.app b) := by
  have p := rank_sylvester (v.app a) (V.act a b x)
  have q := rank_sylvester (Z.act a b x) (u.app b)
  rw [← v.comm] at p; rw [u.comm] at q
  rw [error_eq, error_eq]
  linarith [rank_comp_le_left (Z.act a b x) (v.app b), rank_comp_le_right (u.app a) (M.act a b x), ker_add u b, coker_eq v a, len_nonneg ((kernel v).obj a),
    len_nonneg ((cokernel u).obj b)]

variable (r) in
def factors : ℕ := Robustness.Hodge.factors r + 1

theorem factors_pos : 0 < factors r := Nat.succ_pos _

abbrev widen (l : Stage r) {g : l.G} (nef : g ∈ l.A.nef) : Stage r :=
  { l with h := l.h + factors r • g, ample := ample_of l.ample (nef_of (nsmul_mem nef (factors r))) }

structure IsCut (l : Stage r) (h : l.G) (y : Form l.𝒜) (N : ℕ) (C η : ℝ) (M : l.Mod) (F E I B : l.Cx) : Prop where
  under : ∀ X ∈ [E, I, B], l.κ.Has h X ∧ ∀ θ ∈ Set.Icc 0 1, l.κ.gauge h θ X ≤ C * l.κ.gauge h θ F
  near : l.κ.Has l.h E → Generic.IsNear l.κ l.h N M E (C * η)
  small : size l.h I ≤ C * η
  kills : Kills y (𝟙 B.obj)
  test ⦃t : l.Cx → ℝ⦄ : l.κ.IsAdditive h t → t E = t I + t B

variable (r N) in
set_option maxHeartbeats 600000 in
theorem exists_cut : ∃ C ≥ 0, ∀ᶠ K : ℕ in atTop, ∀ (l : Stage r) (y : Form l.𝒜) (nef : y.g ∈ l.A.nef) {F : l.Cx} {M : l.Mod} {η}, IsInside (widen l nef) K F M →
    IsEven l.A M (plane y.g l.h K) η → (∀ c ∈ plane y.g l.h K, rank (M.act c (c + y.g) y.x) ≤ η) →
      ∃ E I B, IsCut l (widen l nef).h (y ^ factors r) N C η (M.twist (2 • (widen l nef).h)) F E I B := by
  obtain ⟨R, hR⟩ : ∃ R, R = Robustness.Hodge.reach r := ⟨_, rfl⟩
  obtain ⟨n, round, n0⟩ := ((eventually_nearComplexInRow r (N + R + 2)).and (eventually_gt_atTop 0)).exists
  obtain ⟨J, hJ⟩ : ∃ J, J = N + (R + 3) + (R + 4) * factors r := ⟨_, rfl⟩
  have := cost_twist_constant_pos r 1
  obtain ⟨C, c₀, c₁, c₂⟩ := ((eventually_ge_atTop (n : ℝ)).and ((eventually_ge_atTop (boundaryConstantCost r * n)).and (eventually_ge_atTop (cost r 1 * (boundaryConstantCost r * (1 + 3 * n)))))).exists
  refine ⟨C, n.cast_nonneg.trans c₀, (eventually_ge_atTop (2 * (n * J) + n + J)).mono fun K big l y nef F M η k even dead => ?_⟩
  have am := (widen l nef).ample; have base := l.ample.nef
  have f₁ : factors r ≤ (R + 4) * factors r := Nat.le_mul_of_pos_left _ (by omega)
  have ev {c} (m : c ∈ plane y.g l.h J) : IsEven l.A M (plane c (l.h + factors r • y.g) n) η :=
    even.mono ((plane_trans m ⟨factors r, 1, by omega, by omega, by module⟩).trans (plane_mono (by omega))) le_rfl
  have pos := (rank_nonneg _).trans (dead 0 ⟨0, 0, by simp⟩)
  obtain ⟨E, Z, u, v, has, under, ties⟩ := round (widen l nef) { k with small := k.small.mono am.nef (inv_anti₀ (mod_cast n0) (mod_cast by omega)) } (ev ⟨0, 0, by simp⟩)
  dsimp only at u am has under ties ⊢
  have next {i j : ℕ} (p : i ≤ R) (q : j ≤ factors r) := ties ((i + 1) • (l.h + factors r • y.g) + j • y.g) (add_mem (nsmul_mem am.nef _) (nsmul_mem nef j))
    (nef_of (add_mem (add_mem (nef_sub am.nef (show i + 2 ≤ N + R + 2 by omega)) (nef_sub nef q)) base))
    (ev ⟨((i + 1) * factors r + j : ℕ), (i + 1 : ℕ), by rw [Int.natAbs_natCast, hJ]; nlinarith only [p, q], by omega, by module⟩)
  obtain ⟨I, B, s, small⟩ := Robustness.Hodge.exists_edge (y := y) (E := E) (η := (1 + 3 * n) * η) am (.of_nef (nsmul_mem nef _)
      (nef_of (add_mem base nef) (by rw [factors]; module))) (by positivity) fun j q i p => by
    replace q : j < factors r := q.trans (Nat.lt_succ_self _)
    rw [← hR] at p
    have a := next p q.le; have b := next p (j := j + 1) q
    rw [succ_nsmul y.g, ← add_assoc] at b
    have c := dead ((i + 1) • (l.h + factors r • y.g) + j • y.g + 2 • (l.h + factors r • y.g))
      ⟨((i + 3) * factors r + j : ℕ), (i + 3 : ℕ), by rw [Int.natAbs_natCast]; nlinarith only [p, q, hJ, big, Nat.zero_le (n * J)], by omega, by module⟩
    rw [add_right_comm _ _ y.g] at c
    grw [Robustness.Hodge.rankRow_le_irreg, rank_act_le_add_isoError (l := l) u v, a.right, b.left, a.irreg]
    exact (add_le_add (add_le_add (add_le_add c le_rfl) le_rfl) le_rfl).trans_eq (by ring)
  have le : n * η ≤ C * η := by gcongr
  have row {i} (m : i ∈ Icc 1 N) := have p := (mem_Icc.1 m).2
    ties (i • l.h) (nsmul_mem base i) (nef_of (add_mem (nef_sub base (show i ≤ N + R + 2 by omega)) (nsmul_mem nef ((N + R + 2) * factors r))))
      (ev ⟨0, i, by omega, by omega, by module⟩)
  have tiny : l.κ.Small l.A (l.h + factors r • y.g) := by simpa using k.small.mono am.nef (Nat.cast_inv_le_one K)
  have part {X} (x : Robustness.Hodge.Like l.A (l.h + factors r • y.g) (l.h + factors r • y.g) X E) (z : Robustness.Hodge.Under l.A (l.h + factors r • y.g) (boundaryConstantCost r) X E) :
      l.κ.Has (l.h + factors r • y.g) X ∧ ∀ θ ∈ Set.Icc 0 1, l.κ.gauge (l.h + factors r • y.g) θ X ≤ C * l.κ.gauge (l.h + factors r • y.g) θ F :=
    ⟨x.has am.nef tiny has, fun θ m => (z.thin m.1 m.2 (.refl (l.A.nef.smul_mem m.1 am.nef)) _).trans ((mul_le_mul_of_nonneg_left (under θ m) z.nonneg).trans
      ((mul_assoc ..).ge.trans (mul_le_mul_of_nonneg_right c₁ (Kind.gauge_nonneg m.1))))⟩
  refine ⟨E, I, B, ?_, fun e => ⟨e, ⟨Z, u, v, fun i m => ⟨⟨(row m).1,
    inverts_twist (k.inverts _ (nef_of (add_mem (nsmul_mem base i) am.nef) (by dsimp only; module))), has.inverts _⟩, (row m).2.trans le, (row m).3.trans le⟩⟩,
    fun _ m => (row m).4.trans le⟩, ?_, s.kills.of_dvd (pow_dvd_pow y (Nat.le_succ _)), fun _ add => s.test (Robustness.Hodge.addsNear add am.nef tiny has)⟩
  · simp only [List.forall_mem_cons]
    exact ⟨⟨has, fun θ m => (under θ m).trans (mul_le_mul_of_nonneg_right c₀ (Kind.gauge_nonneg m.1))⟩, part s.1 s.3, part s.2 s.4, nofun⟩
  have d : Dom l.A ((1 : ℝ) • (l.h + factors r • y.g)) l.h := .of_nef base (nef_of (nsmul_mem nef (factors r)))
  grw [size_le am.nef d, small, ← c₂]; exact le_of_eq (by ring)

variable (𝒰) in
def Vanishes (t : ∀ i, (L i).Cx → ℝ) (y : ∀ i, Form (L i).𝒜) : Prop := ∀ ⦃Q⦄, IsDeep 𝒰 Q → (∀ᶠ i in 𝒰, Kills (y i) (𝟙 (Q i).obj)) → ∀ ε > 0, ∀ᶠ i in 𝒰, |t i (Q i)| ≤ ε

variable (r N) in
theorem exists_rest : ∃ C ≥ (0 : ℝ), ∀ᶠ K : ℕ in atTop, ∀ {ι : Type} {𝒰 : Ultrafilter ι} {L : ι → Stage r} {t σ} {y : ∀ i, Form (L i).𝒜} (nef : ∀ i, (y i).g ∈ (L i).A.nef)
    {F : ∀ i, (L i).Cx} {M : ∀ i, (L i).Mod} {η : ℝ}, Extends 𝒰 N t σ → IsDeepTest 𝒰 t → Vanishes 𝒰 t (y · ^ factors r) →
    (∀ i (E : (L i).Cx), (L i).κ.Has (widen (L i) (nef i)).h E → (L i).κ.Has (L i).h E) → (∀ Q, IsDeep (L := fun i => widen (L i) (nef i)) 𝒰 Q → IsDeep (L := L) 𝒰 Q) →
    IsDeep (L := fun i => widen (L i) (nef i)) 𝒰 F →
    (∀ᶠ i in 𝒰, IsInside (widen (L i) (nef i)) K (F i) (M i) ∧ IsEven (L i).A (M i) (plane (y i).g (L i).h K) η ∧
      ∀ a ∈ plane (y i).g (L i).h K, rank ((M i).act a (a + (y i).g) (y i).x) ≤ η) → |σ fun i => (M i).twist (2 • (widen (L i) (nef i)).h)| ≤ C * η := by
  obtain ⟨C, C0, cut⟩ := exists_cut r N
  refine ⟨(3 * N ^ 2 + 1) * C, by positivity, cut.mono fun K cut ι 𝒰 L t σ y nef F M η ext test null has compare deep good => ?_⟩
  obtain ⟨E, k⟩ := skolem.1 (good.mono fun i k => cut (L i) (y i) (nef i) k.1 k.2.1 k.2.2)
  obtain ⟨I, k⟩ := skolem.1 k
  obtain ⟨B, k⟩ := skolem.1 k
  replace has {i X} := has i X
  have low {X : ∀ i, (L i).Cx} (m : ∀ i, X i ∈ [E i, I i, B i]) : IsDeep 𝒰 X := compare X fun ε p => by
    filter_upwards [deep (ε / (C + 1)) (by positivity), Ioo_mem_nhdsGT one_pos] with θ d n
    filter_upwards [d, k] with i d k
    replace n := Set.Ioo_subset_Icc_self n
    refine ⟨(k.1 _ (m i)).1, ((k.1 _ (m i)).2 θ n).trans ?_⟩
    grw [show (L i).κ.gauge _ θ (F i) ≤ _ from d.2]; field_simp; simp
  refine le_of_forall_pos_le_add fun ε p => ?_
  replace p := div_pos p three_pos
  obtain ⟨i, k, add, a, b, c⟩ := (k.and (test.add.and ((abs_rank_sub ext (low (X := E) (by simp)) (k.mono fun i k => k.near (has (k.1 _ (by simp)).1)) p).and
    ((test.bound (low (X := I) (by simp)) _ p).and (null (low (X := B) (by simp)) (k.mono fun _ k => k.kills) _ p))))).exists
  rw [k.test fun _ _ _ e x y z => add e (has x) (has y) (has z)] at a
  rw [abs_le] at a b c ⊢; constructor <;> linarith only [a.1, a.2, b.1, b.2, c.1, c.2, k.small]

end FormsAsCovers.Summit.Prime.Split
