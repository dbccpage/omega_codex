import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.WeakModuleSubquotients
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Bracket

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Generic
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational Robustness.Ranks
open Transport.Frame (rowModuleFunctor)
open scoped NNReal ENNReal
local notation "𝔤" => Grand.ParametrisedFamilies.gauge _
variable {ι : Type} {r N K : ℕ} {𝒰 : Ultrafilter ι} {L : ι → Stage r}

abbrev withUnit (l : Stage r) (y : Axes.Form l.𝒜) : Stage r := { l with κ := { l.κ with unit := insert y l.κ.unit } }

section
variable {l : Stage r} {y : Axes.Form l.𝒜} {η : ℝ}

theorem IsNear.forget {M : l.Mod} {Q : l.Cx} : IsNear (withUnit l y).κ l.h K M Q η → IsNear l.κ l.h K M Q η := fun ⟨⟨a, b, c⟩, ⟨Z, u, v, k⟩, reg⟩ =>
  ⟨⟨a, b, fun y m => c y (.inr m)⟩, ⟨Z, u, v, fun n m => (k n m).imp_left fun ⟨a, b, c⟩ => ⟨fun y m => a y (.inr m), fun y m => b y (.inr m), fun y m => c y (.inr m)⟩⟩, reg⟩

theorem Casts.forget {V M : GrMod l.𝒜 (ModuleCat.{0} l.c.R)} : Casts V M (withUnit l y).κ l.h K η → Casts V M l.κ l.h K η := fun ⟨a, f, k⟩ =>
  have sub : window l.κ l.h K ⊆ window (withUnit l y).κ l.h K := fun _ => .imp fun _ => .imp_right (.imp_right (.imp fun _ => .imp_left .inr))
  ⟨(a <| sub ·), f.mono sub, k⟩

end

variable (N 𝒰 L) in
structure Weak where
  V (i : ι) : GrMod (L i).𝒜 (ModuleCat.{0} (L i).c.R)
  𝔹 (i : ι) : Axes (L i).𝒜 r
  y (i : ι) : Axes.Form (L i).𝒜
  w : ι → ℕ
  nef (i : ι) : (𝔹 i).h ∈ (L i).A.nef
  eq (i : ι) : (𝔹 i).h + w i • (y i).g = (L i).h
  pos (i : ι) : 0 < w i
  tiny (i : ι) : ∀ y ∈ (L i).κ.unit, (L i).h - y.g ∈ (L i).A.nef
  small (i : ι) : (withUnit (L i) (y i)).κ.Small (L i).A ((N : ℝ)⁻¹ • (L i).h)
  weak (i : ι) : IsWeak (L i).A (withUnit (L i) (y i)).κ (L i).h (V i)
  bounded (n : ℕ) : ∃ m, ∀ i, (elen ((V i).obj (n • (𝔹 i).h))).toReal ≤ m
  socle {n : ℕ} (k : ℕ) : 1 ≤ n → Tendsto (fun i => 𝔤 (⨅ j, ((V i).act (n • (𝔹 i).h) (n • (𝔹 i).h + k • (𝔹 i).h) ((𝔹 i).x j ^ k)).hom.ker) ⊥) 𝒰 (𝓝 0)
  deep {n : ℕ} {ε : ℝ≥0∞} : 1 ≤ n → 0 < ε → ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ᶠ i in 𝒰, ∀ s ∈ (L i).κ.U, s ∈ (L i).𝒜 (θ • (L i).h) →
    𝔤 ((V i).act (n • (L i).h) (n • (L i).h + θ • (L i).h) s).hom.ker ⊥ ≤ ε

namespace Weak
variable (M : Weak N 𝒰 L)

abbrev Parts := ∀ i, Part (M.V i)

def Steady (X : M.Parts) : Prop := ∀ i, (X i).IsSteady (L i).A (withUnit (L i) (M.y i)).κ

def KoszulHomologyLE (Y X : M.Parts) (η : ℝ) : Prop := ∀ᶠ i in 𝒰, ∀ n ∈ Icc 1 N, koszul (M.𝔹 i) ((Y i).mod (X i)) (n • (M.𝔹 i).h) ≤ .ofReal η

variable (K) in
structure FiniteModuleReading where
  mod (Y X : M.Parts) (i : ι) : (L i).Mod
  add {σ : (∀ i, (L i).Mod) → ℝ} {X Y Z : M.Parts} : IsRank 𝒰 K σ → M.Steady X → M.Steady Y → M.Steady Z → X ≤ Y → Y ≤ Z → σ (mod Z X) ≤ σ (mod Y X) + σ (mod Z Y)
  zero {σ : (∀ i, (L i).Mod) → ℝ} (X : M.Parts) : IsRank 𝒰 K σ → σ (mod X X) = 0
  near {σ : (∀ i, (L i).Mod) → ℝ} {X Y X' Y' : M.Parts} {η : ℝ} : IsRank 𝒰 K σ → M.Steady X → M.Steady Y → M.Steady X' → M.Steady Y' → X ≤ X' → Y ≤ Y' →
    (∀ᶠ i in 𝒰, ∀ n ∈ Icc 1 K, letI a := n • (M.𝔹 i).h; gap (Y i) (X i) a + gap (Y' i) (X' i) a - 2 * gap (Y i) (X' i) a ≤ η) → |σ (mod Y X) - σ (mod Y' X')| ≤ K ^ 2 * η
  rounds {X Y : M.Parts} {η : ℝ} : M.Steady X → M.Steady Y → 0 < η → M.KoszulHomologyLE Y X η → ∃ Q : ∀ i, (L i).Cx, IsDeep 𝒰 Q ∧
    ∀ᶠ i in 𝒰, Casts ((Y i).mod (X i)) ((rowModuleFunctor _ _).obj (mod Y X i)) (L i).κ (L i).h K (N * η) ∧ IsNear (L i).κ (L i).h K (mod Y X i) (Q i) (N * η)

theorem nef_unit (i) : (M.y i).g ∈ (L i).A.nef := (M.small i).2 _ (Set.mem_insert (M.y i) _)

variable {M} in
theorem Steady.isOnto {Y} (k : M.Steady Y) (X : M.Parts) (i) : IsOnto ((Y i).mod (X i)) (L i).κ (L i).h K := fun _ m y o =>
  (k i).epi (.inr o) (nef_trans (one_nsmul (L i).h ▸ nef_sub (L i).ample.nef (mem_Icc.1 m).1 :) (M.tiny i y o)) (sub_add_cancel ..)

theorem exists_bound (T : ℕ) : ∃ m, ∀ n ∈ Icc 1 T, ∀ i, (elen ((M.V i).obj (n • (L i).h))).toReal ≤ m :=
  ((eventually_all_finset _).2 fun n _ => (M.bounded n).elim fun m k => (eventually_ge_atTop m).mono fun _ l i => by
    have := (ConcreteCategory.isIso_iff_bijective _).2 ((M.weak i).bijective (j := n * M.w i) (b := n • (L i).h) (Set.mem_insert (M.y i) _) (M.nef_unit i) (nsmul_mem (M.nef i) n)
      (by rw [← M.eq]; module))
    rw [← objectLength_congr (asIso ((M.V i).act (n • (M.𝔹 i).h) (n • (L i).h) ((M.y i).x ^ (n * M.w i))))]; exact (k i).trans l).exists

theorem exists_scalars {n q : ℕ} (m : 1 ≤ n ∧ n ≤ q) {ε : ℝ≥0∞} (pos : 0 < ε) : ∀ᶠ i in 𝒰, ∀ a, a = n • (M.𝔹 i).h ∨ a = n • (L i).h → ∃ t : Fin (r + 1) → (L i).B,
    (∀ j, t j ∈ (L i).𝒜 (q • (L i).h - a) ∧ ∀ s, Commute (t j) s) ∧ 𝔤 (⨅ j, ((M.V i).act a (q • (L i).h) (t j)).hom.ker) ⊥ ≤ ε := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le m.2
  filter_upwards [(M.socle k m.1).eventually_le_const pos] with i l a e
  obtain ⟨u, v, e, sum⟩ : ∃ u v : ℕ, n • (M.𝔹 i).h + u • (M.y i).g = a ∧ v + u = (n + k) * M.w i :=
    e.elim (fun e => ⟨0, _, by simp [e], rfl⟩) fun e => ⟨n * M.w i, k * M.w i, by rw [e, ← M.eq]; module, by ring⟩
  have top : n • (M.𝔹 i).h + k • (M.𝔹 i).h + (v + u) • (M.y i).g = (n + k) • (L i).h := by rw [sum, ← M.eq]; module
  have mem (j) := SetLike.pow_mem_graded k ((M.𝔹 i).mem j)
  refine ⟨fun j => (M.y i).x ^ v * (M.𝔹 i).x j ^ k, fun j => ⟨?_, fun s => .mul_left (.pow_left (Subring.mem_center_iff.1 (M.y i).cen.2 s).symm v) (((M.𝔹 i).central j s).pow_left k)⟩,
    ((M.weak i).socle_le (Set.mem_insert (M.y i) _) (M.nef_unit i) (nsmul_mem (M.nef i) n) (nsmul_mem (M.nef i) k) mem e top).trans l⟩
  convert SetLike.mul_mem_graded (SetLike.pow_mem_graded v (M.y i).mem) (mem j) using 2; rw [← top, ← e]; module

end Weak

variable [NeZero r]

variable (r) in
set_option maxHeartbeats 800000 in
theorem exists_embedding (T : ℕ) : ∀ᶠ N : ℕ in atTop, ∀ {ι : Type} {𝒰 : Ultrafilter ι} {L : ι → Stage r} (M : Weak N 𝒰 L),
    ∃ E : ∀ i, Embedding T (M.w i) (withUnit (L i) (M.y i)) (M.V i) (M.𝔹 i) (M.y i), IsDeep (L := L) 𝒰 (E · |>.F) ∧ ∀ δ > 0, ∀ᶠ i in 𝒰, (E i).Loses δ := by
  obtain ⟨b, q, one, late, weak⟩ := exists_weak r T
  filter_upwards [weak] with N weak ι 𝒰 L M
  have tiny (i) : ∀ y ∈ insert (M.y i) (L i).κ.unit, (L i).h - y.g ∈ (L i).A.nef := Set.forall_mem_insert.2 ⟨by
    rw [← M.eq, add_sub_assoc]; exact add_mem (M.nef i) (by simpa using nef_sub (m := 1) (M.nef_unit i) (M.pos i)), M.tiny i⟩
  choose F f has clean ker gauge using fun i => weak (withUnit (L i) (M.y i)) (M.small i) (tiny i) _ (M.weak i)
  refine ⟨fun i => ⟨F i, f i, has i, clean i, M.weak i, .inl rfl, fun y o => ⟨(M.small i).2 y o, tiny i y o⟩, ⟨M.nef i, M.nef_unit i⟩, M.eq i, M.pos i⟩, ?_, fun δ pos => ?_⟩
  swap
  · filter_upwards [(eventually_all_finset (Icc 1 T)).2 fun n m => M.exists_scalars (n := n) (q := q) (by rw [mem_Icc] at m; omega) (ENNReal.ofReal_pos.2 pos)] with i k
    refine ⟨pos.le, fun n m a e => (QuaternionForms.Gauge.triangle _ _ ((torsion (L i).A (q • (L i).h) (M.V i)).row a) _).trans ?_⟩
    obtain ⟨t, mem, le⟩ := k n m a e
    exact (add_le_add (ker i a).le ((QuaternionForms.Gauge.mono_left _ (le_iInf fun j v o => mem_torsion.1 o _ (by simp) _ (mem j).1)).trans le)).trans_eq (zero_add _)
  obtain ⟨m, bound⟩ := M.exists_bound q
  refine IsModulus.deep (L := L) (η := fun i θ => (L i).κ.gauge (L i).h θ (F i)) ⟨fun _ _ m => Kind.gauge_nonneg m.1, fun ε p => ?_⟩ (.of_forall fun i =>
    ⟨⟨(has i).1, (has i).2, fun y o => (has i).3 y (.inr o)⟩, fun _ _ => le_rfl⟩)
  obtain ⟨η, pos, lt⟩ := exists_pos_mul_lt p (N * (r + 2) : ℝ)
  filter_upwards [Icc_mem_nhdsGT one_pos, M.deep (n := q) (by omega) (ENNReal.ofReal_pos.2 pos), nhdsWithin_le_nhds
    ((show ContinuousAt (fun θ : ℝ => N * ((r + 2) * η + θ * m)) 0 by fun_prop).eventually_le_const (u := ε) (by simpa [mul_assoc] using lt))] with θ mem deep le
  filter_upwards [deep, M.exists_scalars (n := b) (q := q) (by omega) (ENNReal.ofReal_pos.2 pos)] with i deep k
  obtain ⟨t, x, y⟩ := k _ (.inr rfl)
  refine (gauge i (bound · · i) mem (by positivity) fun s u d => (lost_le (c := fun _ => q • (L i).h) univ ((L i).A.nef.smul_mem mem.1 (L i).ample.nef) d
    fun j => ⟨⟨by simp, (x j).1⟩, (x j).2 s⟩).trans ?_).trans le
  refine (add_le_add (sum_le_sum fun _ _ => deep s u d) ((QuaternionForms.Gauge.mono _ (inf_univ_eq_iInf _).le bot_le).trans y)).trans_eq ?_
  rw [ENNReal.ofReal_mul' pos.le, ENNReal.ofReal_add r.cast_nonneg zero_le_two]; simp; ring

theorem rank_ext {σ} (rank : IsRank 𝒰 K σ) {A B C : ∀ i, (L i).Mod} (h : ∀ i, ∃ (f : A i ⟶ B i) (g : _ ⟶ C i) (o : _), (ShortComplex.mk f g o).ShortExact) :
    IsFit 𝒰 K B → IsFit 𝒰 K C → σ B ≤ σ A + σ C := by
  choose f g o short using h; exact rank.ext (T := fun i => .mk _ _ (o i)) (.of_forall short)

theorem rank_zero {σ} (rank : IsRank 𝒰 K σ) {Z : ∀ i, (L i).Mod} (z : ∀ i a, len ((Z i).obj a) = 0) : σ Z = 0 := by
  have sum (i a) : len ((Z i ⊞ Z i).obj a) = 0 := by rw [len_sum, z, add_zero]
  have err {i} {A B : Spaces (L i).c.R} (f : A ⟶ B) (a : len A = 0) (b : len B = 0) : isoError f = 0 := (isoError_nonneg f).antisymm' (by linarith [isoError_eq f, rank_nonneg f])
  have fit {Z : ∀ i, (L i).Mod} (z : ∀ i a, len ((Z i).obj a) = 0) : IsFit 𝒰 K Z := ⟨0, .of_forall fun i _ _ => ⟨(z ..).le, fun _ _ => isoError_eq_zero_iff.1 (err _ (z ..) (z ..))⟩⟩
  have := rank.near (η := 0) (fun i => (biprod.fst : Z i ⊞ Z i ⟶ _)) (fit sum) (fit z) (.of_forall fun i => (sum_eq_zero fun _ _ => err _ (sum ..) (z ..)).le)
  simpa [rank.sum (fit z) (fit z)] using this

variable (r K) in
set_option maxHeartbeats 800000 in
theorem eventually_nonempty_reading : ∀ᶠ N : ℕ in atTop, ∀ {ι : Type} {𝒰 : Ultrafilter ι} {L : ι → Stage r} (M : Weak N 𝒰 L), Nonempty (M.FiniteModuleReading K) := by
  obtain ⟨T, le, flat⟩ := exists_flat r K
  filter_upwards [flat, exists_embedding r T, eventually_gt_atTop T] with N flat embed big ι 𝒰 L M
  obtain ⟨E, deep, loses⟩ := embed M
  obtain ⟨m, bound⟩ := ((eventually_all_finset (Icc 1 K)).2 fun n _ => (eventually_ge_atTop _).mono fun m l i => ((M.bounded n).choose_spec i).trans (c := m) l).exists
  have mem {n} (m : n ∈ Icc 1 K) : 1 ≤ n ∧ n ≤ T := mem_Icc.1 (Icc_subset_Icc_right le m)
  obtain ⟨mod, e⟩ : ∃ m : ∀ i, Part (M.V i) → Part (M.V i) → (L i).Mod, ∀ i, m i = (E i).mod := ⟨_, fun _ => rfl⟩
  have lens {δ} (pos : 0 < δ) : ∀ᶠ i in 𝒰, ∀ n ∈ Icc 1 K, ∀ ⦃X Y⦄, M.Steady X → M.Steady Y →
      letI a := len ((mod i (Y i) (X i)).obj (n • (L i).h)); a ≤ gap (Y i) (X i) (n • (M.𝔹 i).h) ∧ gap (Y i) (X i) (n • (M.𝔹 i).h) ≤ a + δ :=
    (loses δ pos).mono fun i k n o X Y x y => by
      have := (k.len_mod (mem o) (.inr rfl) (Y i) (X i)).2.2
      rw [(E i).gap_eq (x i) (y i)] at this; rw [e]; exact this
  have fit {X Y : M.Parts} (x : M.Steady X) (y : M.Steady Y) : IsFit 𝒰 K fun i => mod i (Y i) (X i) := ⟨m, (lens one_pos).mono fun i k n o =>
    ⟨(k n o x y).1.trans (le_trans (ENNReal.toReal_mono ((M.weak i).finite (nsmul_mem (M.nef i) n))
      ((QuaternionForms.Gauge.mono _ le_top bot_le).trans (elen_eq_top_bot _).ge)) (bound n o i)), by simp only [e]; exact fun s u => ((E i).inverts (x i) (y i) (mem o)).1 s (.inr u)⟩⟩
  refine ⟨fun Y X i => mod i (Y i) (X i), fun {σ X Y Z} rank x y z u v => rank_ext rank (fun i => ?_) (fit x z) (fit y z), fun {σ} X rank => Generic.rank_zero rank fun i => ?_,
    fun {σ X Y X' Y' η} rank x y x' y' u v k => ?_, fun {X Y η} x y pos reg => ?_⟩
  · rw [e]; exact (E i).exists_short (u i) (v i)
  · rw [e]; exact (E i).len_self _
  · choose f eq using fun i => show ∃ f : mod i (Y i) (X i) ⟶ mod i (Y' i) (X' i), ∀ a, RamanujanBound.rank (f.app a) = len ((mod i (Y i) (X' i)).obj a) by
      rw [e]; exact (E i).exists_map (u i) (v i)
    refine le_of_forall_pos_le_add fun ε p => ?_
    obtain ⟨δ, pos, lt⟩ := exists_pos_mul_lt p (2 * K ^ 2 : ℝ)
    refine (rank.near (η := K * (η + 2 * δ)) f (fit x y) (fit x' y') ?_).trans (by linarith)
    filter_upwards [k, lens pos] with i k l
    refine (sum_le_card_nsmul _ _ (η + 2 * δ) fun n o => ?_).trans_eq (by simp [mul_add])
    rw [isoError_eq, eq]; linarith only [k n o, (l n o x y).1, (l n o x' y').1, (l n o x' y).2]
  choose Q spec using fun i => show ∃ Q : (L i).Cx, (E i).Loses η ∧ (∀ n ∈ Icc 1 T, koszul (M.𝔹 i) ((Y i).mod (X i)) (n • (M.𝔹 i).h) ≤ .ofReal η) →
      (Casts ((Y i).mod (X i)) ((rowModuleFunctor _ _).obj (mod i (Y i) (X i))) (L i).κ (L i).h K (N * η) ∧ IsNear (L i).κ (L i).h K (mod i (Y i) (X i)) Q (N * η)) ∧
        ∀ θ ∈ Set.Icc 0 1, (L i).κ.gauge (L i).h θ Q ≤ N * (L i).κ.gauge (L i).h θ (E i).F by
    have pick {p : Prop} {q : (L i).Cx → Prop} (h : p → ∃ Q, q Q) : ∃ Q, p → q Q := (em p).elim (fun k => (h k).imp fun _ x _ => x) fun no => ⟨(E i).F, (no ·|>.elim)⟩
    refine pick fun k => ?_
    obtain ⟨cast, Q, near, gauge⟩ := flat (η := η) (E i) (M.small i) (x i) (y i) k.1 k.2
    rw [← e] at cast near; exact ⟨Q, ⟨cast.forget, near.forget⟩, gauge⟩
  replace reg := ((loses η pos).and (reg.mono fun _ k n (m : n ∈ Icc 1 T) => k n (Icc_subset_Icc_right big.le m))).mono spec
  exact ⟨Q, (deep.modulus.smul (x := N) (mod_cast by omega)).deep (L := L) (reg.mono fun _ k => ⟨k.1.2.has, k.2⟩), reg.mono fun _ => And.left⟩

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {𝔸 : Axes 𝒜 r} {A : Rich 𝔸}
  (D : Scale ι A) {η : ℝ}

theorem Scale.close {R : ι → Type} [∀ i, Ring (R i)] [∀ i, Algebra ℚ (R i)] [∀ i, BigLength (R i)] {M : Weak N D.𝒰 fun i => D.stage (R i) i} (ρ : M.FiniteModuleReading (reach r)) {X Y}
    (x : M.Steady X) (y : M.Steady Y) (pos : 0 < η) (reg : M.KoszulHomologyLE Y X η) :
    |D.bracket (R := R) 1 (ρ.mod Y X) + D.bracket (R := R) (-1) (ρ.mod Y X)| ≤ 6 * reach r ^ 2 * N * η := le_of_forall_pos_le_add fun ε p => by
  obtain ⟨Q, deep, near⟩ := ρ.rounds x y pos reg
  obtain ⟨i, k⟩ := (eventually_all.2 fun s => abs_rank_sub (D.extends_bracket R s) deep (near.mono fun _ => And.right) (half_pos p)).exists
  have a := abs_le.1 (k 1); have b := abs_le.1 (k (-1))
  push_cast at a b
  exact abs_le.2 ⟨by linarith [a.1, b.1], by linarith [a.2, b.2]⟩

set_option maxHeartbeats 800000 in
theorem Scale.alike [HasStandard 𝔸] {R : Bool → ι → Type} [∀ k i, Ring (R k i)] [∀ k i, Algebra ℚ (R k i)] [∀ k i, BigLength (R k i)]
    {M : ∀ k, Weak N D.𝒰 fun i => D.stage (R k i) i} (ρ : ∀ k, (M k).FiniteModuleReading (reach r)) {X Y : ∀ k, (M k).Parts} {c : Bool → ι → ℝ≥0} {e x : Bool → ℝ}
    (reg : ∀ k, (M k).Steady (X k) ∧ (M k).Steady (Y k) ∧ 0 < e k ∧ (M k).KoszulHomologyLE (Y k) (X k) (e k)) (lim : ∀ k, Tendsto (fun i => (c k i : ℝ)) D.𝒰 (𝓝 (x k)))
    (le : ∀ᶠ i in D.𝒰, ∀ k, c k i ≤ 1 ∧ c k i * e k ≤ η)
    (same : ∀ᶠ i in D.𝒰, ∀ {α β : Type} [Fintype α] [Fintype β] (a : α → window (D.κ i) (D.h i) (reach r)) (b : β → window (D.κ i) (D.h i) (reach r)) (s : α → β → B),
      (∀ i j, s i j ∈ 𝒜 (b j - a i)) → ∃ x ≠ ∞, ∀ k, c k i * 𝔤 (matrix ((Y k i).mod (X k i)) (a · |>.1) (b · |>.1) s).range ⊥ = x) (s : ℤˣ) :
    |x true * D.bracket (R := R true) s ((ρ true).mod (Y true) (X true)) - x false * D.bracket (R := R false) s ((ρ false).mod (Y false) (X false))| ≤
      (slack r + 6 * reach r ^ 2) * N * η := le_of_forall_pos_le_add fun ε p => by
  replace p := div_pos p three_pos
  choose Q deep near using fun k => (ρ k).rounds (reg k).1 (reg k).2.1 (reg k).2.2.1 (reg k).2.2.2
  have η0 : 0 ≤ η := le.exists.elim fun i k => (mul_nonneg (c true i).2 (reg true).2.2.1.le).trans (k true).2
  refine le_of_tendsto (((lim true).mul_const _).sub ((lim false).mul_const _)).abs ?_
  filter_upwards [le, same, eventually_all.2 near, D.agree (η := N * η) ((deep true).modulus.add (deep false).modulus) p (by positivity),
    eventually_all.2 fun k => abs_rank_sub (D.extends_bracket (R k) s) (deep k) ((near k).mono fun _ => And.right) p] with i le same near agree close
  have t (k) : Tendsto (fun θ => (D.κ i).gauge (D.h i) θ (Q k i)) (𝓝[>] 0) (𝓝 0) := by
    simpa using! (near k).2.has.thick.add ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (size (D.h i) (Q k i)))
  have l := agree (U := pure ()) (R := fun k _ => R k i) (c := fun k _ => c k i) (M := fun k _ => (ρ k).mod (Y k) (X k) i) (Q := fun k _ => Q k i)
    (e := fun k _ => N * e k) (V := fun k _ => (Y k i).mod (X k i))
    ⟨fun k a m => ⟨_, .of_forall fun _ => (ENNReal.coe_toNNReal (ENNReal.mul_ne_top ENNReal.coe_ne_top ((near k).1.finite m))).ge⟩,
      fun a b s m => (same a b s m).imp fun _ h => ⟨h.1, fun k => tendsto_const_nhds.congr fun _ => (h.2 k).symm⟩⟩ 
    (fun k a => ⟨c k i * len (((ρ k).mod (Y k) (X k) i).obj a), .of_forall fun _ => le_rfl⟩) (fun _ => (reg false).2.1.isOnto (X false) i)
    (fun k _ => (near k).1) (fun k _ => ⟨(near k).2, by grw [mul_left_comm, (le k).2]⟩) (fun k θ m _ => (mul_le_of_le_one_left (Kind.gauge_nonneg m.1) (le k).1).trans
      (by cases k; exacts [le_add_of_nonneg_left (Kind.gauge_nonneg m.1), le_add_of_nonneg_right (Kind.gauge_nonneg m.1)])) (by simpa using! (t true).add (t false))
  replace l := abs_le.1 (eventually_pure.1 l)
  have key (k) : |c k i * (D.bracket (R := R k) s ((ρ k).mod (Y k) (X k)) - (s : ℤ) * D.t (R := R k i) (Q k i))| ≤ 3 * reach r ^ 2 * N * η + ε / 3 := by
    grw [abs_mul, NNReal.abs_eq, close k, ← (le k).2]; linarith [mul_le_of_le_one_left p.le (show (c k i : ℝ) ≤ 1 from (le k).1)]
  have a := abs_le.1 (key true); have b := abs_le.1 (key false)
  obtain rfl | rfl := Int.units_eq_one_or s <;> push_cast at a b <;> exact abs_le.2 ⟨by linarith [a.1, b.2, l.1, l.2], by linarith [a.2, b.1, l.1, l.2]⟩

end FormsAsCovers.Summit.Generic
