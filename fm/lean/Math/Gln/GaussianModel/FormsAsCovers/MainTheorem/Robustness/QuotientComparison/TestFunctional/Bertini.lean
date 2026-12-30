import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.WeakModuleSubquotients
import Mathlib.LinearAlgebra.Vandermonde

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Generic
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational Robustness.Ranks
open Language.Thick (coh)
open Transport.Frame (rowModuleFunctor)
open scoped ENNReal

theorem exists_greedy {R V : Type} [Ring R] [AddCommGroup V] [Module R V] (ℓ : QuaternionForms.Gauge R) (K : ℕ → Submodule R V) {k : ℕ} {ε} (lt : ℓ (⊤ : Submodule R V) ⊥ < (k + 1) * ε) (n : ℕ) :
    ∃ (c : ℕ) (S : Fin n → Finset ℕ), Pairwise (fun i j => Disjoint (S i) (S j)) ∧ ∀ j, #(S j) ≤ k ∧ ℓ (K c) ((S j).sup K) ≤ ε := by
  have one (U : Finset ℕ) : ∃ S, Disjoint S U ∧ #S ≤ k ∧ ∀ c ∉ U, ℓ (K c) (S.sup K) ≤ ε := by
    by_contra! no
    have all (j : ℕ) : j ≤ k + 1 → ∃ S, Disjoint S U ∧ #S ≤ j ∧ j * ε ≤ ℓ (S.sup K) ⊥ := by
      induction j with intro l
      | zero => exact ⟨∅, by simp⟩
      | succ j ih =>
        obtain ⟨S, d, few, big⟩ := ih (by omega)
        obtain ⟨c, out, new⟩ := no S d (by omega)
        refine ⟨insert c S, disjoint_insert_left.2 ⟨out, d⟩, (card_insert_le ..).trans (by omega), ?_⟩
        rw [sup_insert, sup_comm, ℓ.sup_left, sup_bot_eq, Nat.cast_succ, add_one_mul]
        exact add_le_add big new.le
    obtain ⟨S, -, -, l⟩ := all _ le_rfl
    exact lt.not_ge (le_trans (by simp) (l.trans (ℓ.mono_left le_top)))
  choose S d few le using one
  let U (j : ℕ) : Finset ℕ := j.rec ∅ fun _ U => U ∪ S U
  have mono : Monotone U := monotone_nat_of_le_succ fun _ => subset_union_left
  have apart {i j} (l : i < j) : Disjoint (S (U j)) (S (U i)) := (d _).mono_right (subset_union_right.trans (mono l))
  obtain ⟨c, out⟩ := (U n).exists_notMem
  exact ⟨c, (S <| U ·), fun i j ne => ne.lt_or_gt.elim (apart · |>.symm) apart, fun j => ⟨few _, le _ c fun m => out (mono j.2.le m)⟩⟩

section
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 𝔹 : Axes 𝒜 r}
  {R : Type} [Ring R] [BigLength R] {A : Rich 𝔸} {V : GrMod 𝒜 (ModuleCat.{0} R)} {a g q : G}
local notation "𝔤" => Grand.ParametrisedFamilies.gauge R

variable (A) in
def HasSkoda : Prop := ∀ g ∈ A.nef, ∃ y : Fin (r + 1) → Subring.center B, (∀ i, (y i).1 ∈ 𝒜 g) ∧
  ∀ c, c - r • g ∈ A.nef → ∀ t ∈ 𝒜 (c + g), ∃ b : _ → B, (∀ i, b i ∈ 𝒜 c) ∧ ∑ i, b i * y i = t

theorem act_sum {ι : Type} (s : Finset ι) (x : ι → B) (b v) : V.act a b (∑ i ∈ s, x i) v = ∑ i ∈ s, V.act a b (x i) v := by simp [ModuleCat.hom_sum]

abbrev Part.kernel (T : Part V) (a g : G) (x : B) := (T.row (a + g)).comap (V.act a (a + g) x).hom

theorem Part.mem_of_disjoint (T : Part V) {x : ℕ → Subring.center B} (mem : ∀ c, (x c).1 ∈ 𝒜 g) (n : ℕ) {S : Fin (r + 1) → Finset ℕ} {v} (apart : Pairwise fun i j => Disjoint (S i) (S j))
    (few : ∑ j, #(S j) < n) (free : ∀ i < n, ∀ b, a + i • g = b → ∀ c : Fin (r + 1) → ℕ, c.Injective → ⨅ j, T.kernel b g (x (c j)) ≤ T.row b)
    (m : ∀ j, v ∈ T.row a ⊔ (S j).sup (T.kernel a g <| x ·)) : v ∈ T.row a := by
  induction n generalizing a S with
  | zero => omega
  | succ n ih =>
  by_cases! none : ∃ j, S j = ∅
  · exact none.elim fun j e => by simpa [e] using m j
  choose c o using none
  refine free 0 n.succ_pos a (by simp) c (fun i j e => by_contra fun ne => disjoint_left.1 (apart ne) (o i) (e ▸ o j)) ((Submodule.mem_iInf _).2 fun j => ?_)
  have deg (c a) : (x c).1 ∈ 𝒜 (a + g - a) := by simpa using mem c
  refine ih (a := a + g) (S := fun i => (S i).erase (c j)) (fun _ _ ne => (apart ne).mono (erase_subset ..) (erase_subset ..))
    ((sum_lt_sum (f := fun i => #((S i).erase (c j))) (fun _ _ => card_erase_le) ⟨j, mem_univ _, card_erase_lt_of_mem (o j)⟩).trans_le (Nat.le_of_lt_succ few))
    (fun i l b e => free (i + 1) (by omega) b (by rw [← e]; module)) fun i => Submodule.mem_comap.1 ((?_ : _ ≤ (_ : Submodule R _)) (m i))
  refine sup_le ((T.keeps (deg ..)).trans (Submodule.comap_mono le_sup_left)) (Finset.sup_le fun d k w z => ?_)
  obtain rfl | ne := eq_or_ne d (c j)
  · exact Submodule.mem_sup_left z
  refine Submodule.mem_sup_right (le_sup (f := (T.kernel (a + g) g <| x ·)) (mem_erase.2 ⟨ne, k⟩) ?_)
  have := (act_comp V (deg (c j) a) (a + g + g) (x d)).symm.trans (Subring.mem_center_iff.1 (x d).2 (x (c j)) ▸ act_comp V (deg d a) (a + g + g) (x (c j)))
  exact Set.mem_of_eq_of_mem (s := (T.row (a + g + g) : Set (V.obj (a + g + g)))) congr($this w) (T.keeps (deg (c j) (a + g)) z)

theorem mem_of_vandermonde [Algebra ℚ R] {M : Type} [AddCommGroup M] [Module R M] {T : Submodule R M} {n} {c : Fin n → ℕ} (inj : c.Injective) {w : Fin n → M}
    (m : ∀ i, ∑ j : Fin n, c i ^ j.1 • w j ∈ T) (j) : w j ∈ T := by
  obtain ⟨B, e⟩ := ((Matrix.isUnit_iff_isUnit_det _).2 (Matrix.det_vandermonde_ne_zero_iff.2 ((Nat.cast_injective (R := ℚ)).comp inj)).isUnit).exists_left_inv
  let _ : Module ℚ M := .compHom M (algebraMap ℚ R)
  have : ∑ i, B j i • ∑ k : Fin n, c i ^ k.1 • w k = ∑ k, (1 : Matrix _ _ ℚ) j k • w k := by
    simp only [← e, Matrix.mul_apply, sum_smul, smul_sum, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
    exact sum_comm.trans (by simp)
  exact Set.mem_of_eq_of_mem (s := (T : Set M)) (this.trans (by simp [Matrix.one_apply])).symm (sum_mem fun i _ => T.smul_mem (algebraMap ℚ R (B j i)) (m i))

theorem HasSkoda.exists_scalar [Algebra ℚ R] (h : HasSkoda A) (nef : g ∈ A.nef) {k : ℕ} {ε} (lt : elen (V.obj a) < (k + 1) * ε) (room : q - a - ((r + 1) * (k + 1)) • g ∈ A.nef) :
    ∃ z ∈ 𝒜 g, lost A q V a g z ≤ (r + 1) * ε := by
  obtain ⟨y, deg, skoda⟩ := h g nef
  let x (c : ℕ) := ∑ j : Fin (r + 1), c ^ j.1 • y j
  have eq c : (x c).1 = ∑ j : Fin (r + 1), c ^ j.1 • (y j).1 := map_sum (Subring.center B).subtype ..
  have mem c : (x c).1 ∈ 𝒜 g := eq c ▸ sum_mem fun j _ => nsmul_mem (deg j) _
  obtain ⟨c, S, apart, small⟩ := exists_greedy 𝔤 ((torsion A q V).kernel a g <| x ·) (elen_eq_top_bot (V.obj a) ▸ lt) (r + 1)
  refine ⟨_, mem c, ((𝔤).anti_right fun v m => ?_).trans (((𝔤).iInf_le_sum ..).trans ((sum_le_sum fun j _ => (small j).2).trans_eq (by simp)))⟩
  refine (torsion A q V).mem_of_disjoint mem ((r + 1) * k + 1) apart (Nat.lt_succ_of_le ((sum_le_sum fun j _ => (small j).1).trans_eq (by simp)))
    (fun i l b e c inj v z => mem_torsion.2 fun d late t o => ?_) fun j => Submodule.mem_sup_right ((Submodule.mem_iInf _).1 m j)
  have each := mem_of_vandermonde (T := (torsion A q V).row (b + g)) inj (w := fun j => V.act b (b + g) (y j) v) fun i => by
    simpa [-nsmul_eq_mul, eq, ModuleCat.hom_sum] using (Submodule.mem_iInf _).1 z i
  obtain ⟨u, p, rfl⟩ := skoda (d - (b + g)) (by convert add_mem (add_mem late room) (nef_sub nef (Nat.le_of_lt_succ l)) using 1; rw [← e]; module) t (by convert o using 2; abel)
  rw [act_sum]
  exact sum_eq_zero fun j _ => congr($(act_comp V (a := b) (b := b + g) (by simpa using deg j) d (u j)) v).trans (mem_torsion.1 (each j) d late _ (p j))

open Robustness.Hodge in
theorem socle_le_koszul : 𝔤 (⨅ j, (V.act a (a + 𝔹.h) (𝔹.x j)).hom.ker) ⊥ ≤ koszul 𝔹 V a := by
  refine le_trans ?_ (single_le_sum (f := fun p : ℕ => homol 𝔹 V p (a + p • 𝔹.h)) (fun _ _ => bot_le) (mem_range.2 (r + 1).succ_pos))
  rw [zero_smul, add_zero, Nat.cast_zero]
  have : IsEmpty (Idx r (0 - 1)) := ⟨fun T => by have := T.2; omega⟩
  let f : V.obj a →ₗ[R] Idx r 0 → V.obj a := .pi fun _ => .id
  refine ((𝔤).map_eq (f := f) (fun _ _ e => congrFun e ⟨∅, rfl⟩) ..).ge.trans ((𝔤).mono ?_ ?_)
  · rintro _ ⟨v, z, rfl⟩
    refine funext fun U => (delta_apply ..).trans (sum_eq_zero fun T _ => ?_)
    rw [Koszul.coef, AddSubmonoidClass.coe_finsetSum, act_sum]
    refine sum_eq_zero fun i _ => ?_
    split
    · exact congr($((V.act a (a + 𝔹.h)).map_zsmul (Koszul.sign i U.1) (𝔹.x i)) v).trans ((congrArg (Koszul.sign i U.1 • ·) ((Submodule.mem_iInf _).1 z i)).trans (smul_zero _))
    simp
  rintro _ ⟨v, rfl⟩
  rw [Subsingleton.elim v 0, map_zero]; exact zero_mem _

theorem gauge_torsion {η} (n : ℕ) (late : a + n • 𝔹.h - q ∈ A.nef) (k : ∀ j < n, koszul 𝔹 V (a + j • 𝔹.h) ≤ η) : 𝔤 ((torsion A q V).row a) ⊥ ≤ (r + 2) ^ n * η := by
  induction n generalizing a with
  | zero => exact ((𝔤).eq_zero fun v i => by simpa using mem_torsion.1 i a (by simpa using late) 1 (by rw [sub_self]; exact SetLike.one_mem_graded _)).trans_le bot_le
  | succ n ih =>
    replace ih := @ih (a + 𝔹.h) (by rwa [add_assoc, ← succ_nsmul']) fun j l => by rw [add_assoc, ← succ_nsmul']; exact k _ (by omega)
    refine ((𝔤).triangle _ (⨅ j, (V.act a (a + 𝔹.h) (𝔹.x j)).hom.ker) _).trans ((add_le_add (((𝔤).iInf_le_sum ..).trans (sum_le_sum fun j _ => le_trans ?_ ih))
      (socle_le_koszul.trans (le_mul_of_one_le_of_le (one_le_pow₀ (a := (r + 2 : ℝ≥0∞)) (n := n) (le_add_left one_le_two)) (show koszul 𝔹 V a ≤ η by simpa using k 0 n.succ_pos)))).trans_eq (by simp; ring))
    exact ((𝔤).mono_left ((torsion A q V).keeps (b := a + 𝔹.h) (s := 𝔹.x j) (by simpa using 𝔹.mem j))).trans ((𝔤).comap_le _ _ ⊥)

end

variable {ι : Type} {r : ℕ} (N : ℕ) (𝒰 : Ultrafilter ι) {L : ι → Stage r} (V : ∀ i, GrMod (L i).𝒜 (ModuleCat.{0} (L i).c.R))

structure AreBoundedNearlySurjective : Prop where
  weak (i : ι) : IsWeak (L i).A (L i).κ (L i).h (V i)
  skoda (i : ι) : HasSkoda (L i).A
  small (i : ι) : (L i).κ.Small (L i).A ((N : ℝ)⁻¹ • (L i).h)
  tiny (i : ι) : ∀ y ∈ (L i).κ.unit, (L i).h - y.g ∈ (L i).A.nef
  bounded : ∃ m, ∀ᶠ i in 𝒰, ∀ n ∈ Icc 1 N, (elen ((V i).obj (n • (L i).h))).toReal ≤ m
  onto : ∀ ε > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ᶠ i in 𝒰, ∀ n ∈ Icc 1 N, ∀ s ∈ (L i).κ.U, s ∈ (L i).𝒜 (θ • (L i).h) →
    Grand.ParametrisedFamilies.gauge _ ⊤ ((V i).act (n • (L i).h) (n • (L i).h + θ • (L i).h) s).hom.range ≤ .ofReal ε

variable (r) in
set_option maxHeartbeats 600000 in
theorem exists_stout [NeZero r] (T : ℕ) : ∃ q : ℕ, ∀ᶠ N : ℕ in atTop, ∀ {ι : Type} {𝒰 : Ultrafilter ι} {L : ι → Stage r} {V}, AreBoundedNearlySurjective (L := L) N 𝒰 V →
    ∃ (F : ∀ i, (L i).Cx) (f : ∀ i, Shadow (V i) ((rowModuleFunctor _ _).obj (coh 0 (F i))) {c | T • (L i).h - c ∈ (L i).A.nef}), IsDeep 𝒰 F ∧ ∀ i,
      (L i).κ.Has (L i).h (F i) ∧ Clean (L i).A (T • (L i).h) 0 (F i).obj ∧ ∀ a, Grand.ParametrisedFamilies.gauge _ ((f i).app a).hom.ker ⊥ ≤ Grand.ParametrisedFamilies.gauge _ ((torsion (L i).A (q • (L i).h) (V i)).row a) ⊥ := by
  obtain ⟨b, q, one, late, weak⟩ := exists_weak r (T + 1)
  refine ⟨q, ?_⟩
  filter_upwards [weak, eventually_ge_atTop q] with N weak big ι 𝒰 L V h
  choose F f has clean ker gauge using fun i => weak (L i) (h.small i) (h.tiny i) _ (h.weak i)
  have nef i := (L i).ample.nef
  refine ⟨F, fun i => (f i).mono fun _ => nef_trans (nef_sub (nef i)), fun ε p => ?_, fun i => ⟨has i, (clean i).mono (nef_sub (nef i)), fun a =>
    (QuaternionForms.Gauge.triangle ..).trans ((add_le_add (ker i ⟨a, _⟩).le le_rfl).trans_eq (zero_add _))⟩⟩
  obtain ⟨⟨m, bound⟩, η, pos, lt⟩ := And.intro h.bounded (exists_pos_mul_lt p (N * (r + 2) : ℝ))
  obtain ⟨k, many⟩ := exists_lt_nsmul pos m
  filter_upwards [Icc_mem_nhdsGT one_pos, h.onto η pos, nhdsWithin_le_nhds
    (((show ContinuousAt (fun θ : ℝ => N * ((r + 2) * η + θ * m)) 0 by fun_prop).eventually_le_const (u := ε) (by simpa [mul_assoc] using lt)).and
      ((show ContinuousAt (fun θ : ℝ => (r + 1) * (k + 1) * θ) 0 by fun_prop).eventually_le_const (u := 1) (by simp)))] with θ mem onto ⟨le, room⟩
  filter_upwards [onto, bound] with i onto bound
  have o : b ∈ Icc 1 N := mem_Icc.2 (by omega)
  have fin := (h.weak i).finite (nsmul_mem (nef i) b)
  obtain ⟨z, deg, small⟩ := (h.skoda i).exists_scalar (V := V i) (a := b • (L i).h) (q := q • (L i).h) ((L i).A.nef.smul_mem mem.1 (nef i)) (k := k) (ε := .ofReal η)
    (by rw [← ENNReal.toReal_lt_toReal fin (by finiteness), ← Nat.cast_succ, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal pos.le, Nat.cast_succ]
        linarith [bound b o, nsmul_eq_mul k η])
    (by convert add_mem (nef_sub (m := b + 1) (n := q) (nef i)) ((L i).A.nef.smul_mem (sub_nonneg.2 room) (nef i)) using 1; module)
  refine ⟨has i, (gauge i (fun n o => bound n (Icc_subset_Icc_right big o)) mem (by positivity) fun s u d => ?_).trans le⟩
  refine (lost_le_lost (z := z) fin (by rwa [add_sub_cancel_left]) (by rwa [add_sub_cancel_left])).trans ((add_le_add (onto b o s u d) small).trans_eq ?_)
  rw [ENNReal.ofReal_mul' pos.le, ENNReal.ofReal_add r.cast_nonneg zero_le_two]; simp; ring

end FormsAsCovers.Summit.Generic
