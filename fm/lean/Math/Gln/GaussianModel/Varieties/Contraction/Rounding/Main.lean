import Gln.GaussianModel.Varieties.Contraction.Rounding.Kernel
import Gln.GaussianModel.Varieties.Contraction.Cubic

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 5
noncomputable section
namespace GaussianVarieties.Contract
open CategoryTheory Filter RamanujanBound Function Finset Toric Local.Value
open Round (Ranks Weight Values)
open Jets (rlen)

attribute [local irreducible] Local.Value.eval Local.Value.map Local.Mod.tensAct Local.Value.sub Local.Value.part Layout.Kernel.carry Layout.Kernel.arrows Layout.Kernel.matrix

variable {A Λ : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] {G : Local A} [Ring Λ] [BigLength Λ] {S : Blocks} [Nonempty S.ι]

abbrev Local.Mod.spared {B : G.I → Type} [∀ i, Ring (B i)] [∀ i, Algebra A (B i)] {𝓑 : Bounds A B} (M : G.Mod Λ 𝓑) : G.Mod Λ 𝓑 :=
  { M with
    op := M.op.comp G.spare.toRingHom
    act_scalar m := (M.act_scalar m).trans (congrArg M.op (G.spare_mat ..).symm)
    act_shift a h x := by simpa [G.spare_shift Local.Has.mem] using M.act_shift a h (G.spare x) }

namespace Layout
variable (L : Layout S G) [L.Divisible] (X : Variety A) [e : Embedded X S] [Jets.Base X] (w : ℕ)

abbrev Number := ∀ ⦃Λ : Type⦄ [Ring Λ] [BigLength Λ] (M : G.Mod Λ (L.integral X)), (ℤ → Submodule Λ M) → ℝ

variable (S) in
abbrev size {M : Type} [AddCommGroup M] [Module Λ M] (N : ℤ → Submodule Λ M) : ℝ := ∑ a ∈ range (w + S.width + 2), rlen Λ (N a)

def Regular (z : G.O) (M : G.Mod Λ (L.integral X)) (N : ℤ → Submodule Λ M) : Prop := L.Sheaf X z M N ∧ ∀ a : ℤ, 0 ≤ a → a ≤ w → L.degreeDefect X M N a ≤ 0

variable {L X w}

def Weighs (φ : Weight (L.Window X w)) (f : L.Number X) : Prop := ∀ {Λ : Type} [Ring Λ] [BigLength Λ] {z} {M : G.Mod Λ _} {N ρ}, L.Sheaf X z M N → Presents ρ M N → φ ρ = f M N

def weigh (μ : Weight (L.Window X w)) : L.Func X := fun M N => μ ((L.toric X).ranks _ (rep M.spared) (N ·.1))

variable {z : G.O} {tw : ℕ → ℤ} {c : ℕ} {C : ℕ → ℝ}

theorem center_pow [Central z] (k : ℕ) : (L.toric X).center (central_op z) ^ k = (L.toric X).center (central_op (z ^ k)) := by
  induction k with refine NatTrans.ext (funext fun V => hom_ext fun j i => ?_)
  | zero => simp
  | succ k h => simp [pow_succ, h, CatCenter.mul_app', mul_assoc, ← (central_op z (V.e _ _)).left_comm, ← mul_sum]

omit [L.Divisible] in
theorem Sheaf.zero {M : G.Mod Λ _} {N} (h : L.Sheaf X z M N) : L.Sheaf X 0 M N := ⟨fun a => ⟨(h.fine a).whole, by simp, (h.fine a).fin⟩, h.maps⟩

theorem Presents.degreeDefect_le_of_presents {M : G.Mod Λ _} {N ρ} (p : Presents (w := w) ρ M N) (h : L.Sheaf X z M N) (a : ℤ) (x : 0 ≤ a) (y : a ≤ w) :
    L.degreeDefect X M N a ≤ (L.toric X).graded.defect w ρ ∧ rlen Λ (N a) ≤ (L.toric X).graded.size w ρ := by
  have := fun a => (h.fine a).fin
  lift a to ℕ using x
  rw [p.defect, p.size]
  exact ⟨single_le_sum (f := fun a : ℕ => L.degreeDefect X M N a) (fun _ _ => h.axes.nonneg) (mem_range.2 (by omega)),
    single_le_sum (f := fun a : ℕ => rlen Λ (N a)) (fun _ _ => realLength_nonneg) (mem_range.2 (by omega))⟩

section
variable {M : G.Mod Λ (e.bounds L.u)} {N : ℚ → Submodule Λ M} (h : L.Graded X z M N)
include h

theorem Graded.acts : (L.toric X).Acts (twists S.width w) (rep M.spared) (N ·.1) := ⟨fun _ => h.fin _, fun m n => rep_mem (M := M.spared) h.stable h.maps m _ n⟩

theorem Graded.spared [Central z] : L.Sheaf X z (L.weak X M.spared 1) (N ·) :=
  ⟨fun _ => ⟨h.stable _, fun q m => show M.op (G.spare z) q = 0 by rw [Central.spare, h.kill _ q m], h.fin _⟩,
    fun a n => show M.Maps _ _ _ by simpa only [between_add, Int.cast_add] using h.maps a (a + n)⟩

theorem Graded.numbers : letI ρ := (L.toric X).ranks (twists _ w) (rep M.spared) (N ·.1)
    (L.toric X).graded.size w ρ = ∑ a ∈ range (w + S.width + 2), rlen Λ (N a) ∧ (L.toric X).graded.defect w ρ = ∑ a ∈ range (w + 1), L.degreeDefect X M (N ·) a :=
  have := h.fin; ⟨(presents_rep M.spared (N ·)).size, (presents_rep M.spared (N ·)).defect⟩

end

theorem isTest_weigh [Central z] {μ} {H ε} (le : ε ≤ 1) (t : (L.toric X).Rounded w μ ((L.toric X).center (central_op z)) H ε) (H0 : 0 ≤ H) (ε0 : 0 ≤ ε) :
    L.IsTest X (weigh μ) z w (H * (2 + 3 * Round.Graded.terms S.width w) + 1) (3 * ε) := by
  have kill {Λ : Type} [Ring Λ] [BigLength Λ] {M : G.Mod Λ _} {N} (h : L.Graded X z M N) (a : Fin (w + S.width + 2)) q (m : q ∈ N a.1) : rep M.spared (L.ofOp X z) q = 0 := by
    rw [rep_op]; exact (h.spared.fine a.1).kill q m
  have T := Round.Graded.terms_pos (r := S.width) (w := w)
  refine ⟨fun h => ?_, @fun Λ _ _ M M' N D f m h zero step => ?_⟩
  · have := (t _).1 _ (h.acts.acts_up.kills _ (kill h))
    rw [← Round.Graded.size_ranks, Acts.ranks_functor, Acts.ranks_up, h.numbers.1] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by nlinarith only [H0, T, le]) (sum_nonneg fun _ _ => realLength_nonneg))
  have comm j x : ∀ q, f j (rep M.spared x q) = rep (M' j).spared x (f j q) := Ops.induction x (fun o => by simpa only [rep_op] using! (h j).2.2.op o)
    (fun _ _ a l => by simp only [rep_gen _ a l]; obtain ⟨_, _, _, l, rfl⟩ := l; exact (h j).2.2.act a l)
    (fun _ _ a b q => by simp only [map_add, LinearMap.add_apply, a, b]) fun _ _ a b q => by simp only [map_mul, Module.End.mul_apply, a, b]
  obtain ⟨le, k⟩ := t.chain H0 ε0 (fun j => upMap (f j) fun _ => comm j _) (h · |>.1.acts.acts_up) (h · |>.2.1.acts.acts_up) comm (m := m)
    (fun a => eq_bot_iff.2 fun _ m => (congrFun zero _).le m) (kill (h m).1) (fun j => kill (h j).2.1) fun j l a =>
      ⟨Submodule.ext fun q => (SetLike.ext_iff.1 (step j l a.1).1 q :), fun _ m => (step j l _).2 m⟩
  simp only [Acts.ranks_up, (h _).1.numbers, (h _).2.1.numbers, sum_add_distrib, sum_comm (s := range m)] at le k
  have := sum_nonneg fun (a : ℕ) (_ : a ∈ range (w + 1)) => sum_nonneg fun j (_ : j ∈ range m) => (h j).2.1.degreeDefect_nonneg a
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
  exact k.trans (by nlinarith only [le, this, ε0])

namespace Kernel
variable (K : L.Kernel X tw c C)

abbrev next (M : G.Mod Λ (L.integral X)) := L.weak X (L.sec X (K.value M)) 1

def IsSmoothingOf (w a : ℕ) (κ : Fin (S.width + 1) → ℝ) (f g : L.Number X) : Prop := ∀ {Λ : Type} [Ring Λ] [BigLength Λ] {M : G.Mod Λ _} {N}, L.Regular X w 0 M N →
  ∑ n, κ n * f (K.next M) (fun b => K.smooth M N a (a + n.1 + b)) = g M N

omit [L.Divisible] in
theorem sheaf_next [Central z] {M : G.Mod Λ _} {N} (h : L.Sheaf X z M N) (a b) : L.Sheaf X z (K.next M) fun g => K.smooth M N a (b + g) :=
  ⟨fun _ => K.fine_smooth h .., fun g n _ _ _ k s m => ⟨maps_top (K.fine_part (h.fine _) 1).whole.stable _ _
    (by rwa [← add_assoc, add_right_comm _ n, Int.cast_add _ n, between_add]) s m.1, ((K.hom_δ M 0).act (L.adm_whole X n) k s).trans (by rw [m.2, map_zero])⟩⟩

omit [L.Divisible] in
theorem finLen_terms {M : G.Mod Λ _} {N} (h : L.Sheaf X 0 M N) (p a b) : FinLen Λ (K.terms M (L.line X) N p a b) := (fine_top (L := L) (X := X) (K.fine_part (h.fine _) p) _).fin

section
variable {v : Values} {F : L.Window X w ⥤ v.C} [F.Additive] {M : G.Mod v.R (L.integral X)} {N : ℤ → Submodule v.R M} {act} (sh : Shows F act (N ·.1))
  (h : L.Sheaf X 0 M N) (l : Linked M act) {a : ℤ} {p : ℕ} (x : 0 ≤ a + tw (p + 2) ∧ a + tw (p + 2) ≤ w) (n : ℤ)
include sh h l x

theorem range_carry : (K.carry a sh (p + 2) (place S w (a + tw (p + 2))) n).range = K.terms M (L.line X) N (p + 2) a (a + n) := by
  rw [(K.carry_bij a sh h l ..).2, place_eq x, tops_eq_terms]

theorem len_round : len (F.obj (((K.round w a).X p).obj ((L.toric X).line _ (n : ℚ)))) = rlen v.R (K.terms M (L.line X) N (p + 2) a (a + n)) :=
  (congrArg ENNReal.toReal (moduleLength_congr (.ofInjective _ (K.carry_bij a sh h l ..).1))).trans (relLength_eq (K.range_carry sh h l x n))

variable (y : 0 ≤ a + tw (p + 1 + 2) ∧ a + tw (p + 1 + 2) ≤ w)
include y

theorem carry_round : K.carry a sh (p + 2) _ n ∘ₗ lin (F.map (((K.round w a).d p).app ((L.toric X).line _ (n : ℚ)))) =
    K.step M _ (p + 2) ∘ₗ K.carry a sh (p + 1 + 2) (place S w (a + tw (p + 1 + 2))) n := LinearMap.ext fun s => by
  rw [show (K.round w a).d p = _ from dif_pos (by rw [place_eq x, place_eq y]; exact add_sub_add_left_eq_sub ..)]
  exact K.carry_step a sh h l (p + 2) (place_eq y) (place_eq x) _ n s

theorem rank_round : rank (F.map (((K.round w a).d p).app ((L.toric X).line _ (n : ℚ)))) = rlen v.R ((K.terms M (L.line X) N (p + 3) a (a + n)).map (K.step M _ (p + 2))) :=
  (rank_lin _).trans ((realLength_map _ (K.carry_bij a sh h l ..).1).symm.trans (relLength_eq ((LinearMap.range_comp ..).symm.trans
    ((congrArg _ (K.carry_round sh h l x n y)).trans ((LinearMap.range_comp ..).trans (congrArg _ (K.range_carry sh h l y n)))))))

end

omit K [L.Divisible]
variable (X tw c C)

theorem eventually_nearly (p : ℕ) : ∀ᶠ a : ℕ in atTop, ∀ᶠ w : ℕ in atTop, (0 ≤ a + tw p ∧ a + tw p ≤ w) ∧ ∀ n : ℕ, ∀ᶠ H in atTop, ∀ {G : Local A} {L : Layout S G}
    (K : L.Kernel X tw c C) {Λ : Type} [Ring Λ] [BigLength Λ] {M : G.Mod Λ _} {N s δ}, L.Sheaf X 0 M N → (∀ g : ℤ, 0 ≤ g → g ≤ w → L.degreeDefect X M N g ≤ δ ∧ rlen Λ (N g) ≤ s) →
    letI T q := K.terms M (L.line X) N q a
    rlen Λ (T p (a + n)) ≤ H * s ∧ rlen Λ ↥(T (p + 1) (a + n) ⊓ (K.step M _ p).ker) ≤ rlen Λ ((T (p + 2) (a + n)).map (K.step M _ (p + 1))) + H * δ ∧
      koszulHomologyLength₄ (T (p + 1) · ⊓ (K.step M _ p).ker) (K.right M _ _) (fun _ => 1) (a + n : ℤ) ≤ H * δ := by
  obtain ⟨r, ex, le⟩ := ((eventually_exact_le X tw c C p).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop |tw p|)).exists
  obtain ⟨b, reg⟩ := eventually_atTop.1 (eventually_regular X)
  rw [abs_le] at le
  filter_upwards [eventually_ge_atTop (r + b.toNat)] with a ha
  filter_upwards [eventually_ge_atTop (a + r)] with w hw
  refine ⟨by omega, fun n => ?_⟩
  obtain ⟨B, B0, reg⟩ := ((eventually_ge_atTop 0).and (eventually_near (a := a + n) (n := r) fun g l => reg g (by rw [abs_le] at l; omega))).exists
  filter_upwards [eventually_ge_atTop (B * C p), eventually_ge_atTop (r * B)] with H H₁ H₂ G L K Λ _ _ M N s δ h sm
  obtain ⟨x, m, eq⟩ := K.exists_len (z := 0) (p := p) (b := a + n) (reg _ (by rw [abs_le]; omega) L)
  have := K.finLen_terms h
  have := fun a => (h.fine a).fin
  obtain ⟨i, j⟩ := ex K (L.line X) (a := a) h (K.finLen_terms h) (fun g l => (sm g (by rw [abs_le] at l; omega) (by rw [abs_le] at l; omega)).1) (fun g l => reg g l L) B0
  have k := (mul_assoc ..).ge.trans (mul_le_mul_of_nonneg_right H₂ (h.axes.nonneg.trans (sm 0 le_rfl (by omega)).1))
  exact ⟨(eq a h).2.trans_le (mul_le_mul (m.2.trans H₁) (sm _ (by omega) (by omega)).2 realLength_nonneg (m.1.trans (m.2.trans H₁))),
    (sub_le_iff_le_add'.1 ((exc_eq_rlen_sub_rlen_inf ..).ge.trans (i.trans k))).trans (add_le_add (realLength_mono inf_le_right) le_rfl), j.trans k⟩

theorem eventually_bounded (l : ℕ) : ∀ᶠ a : ℕ in atTop, ∀ᶠ w : ℕ in atTop, ∀ N, ∀ᶠ H in atTop, ∀ {G : Local A} {L : Layout S G} [L.Divisible] (K : L.Kernel X tw c C),
    (K.round w a).Bounded l N H := by
  obtain ⟨b, reg⟩ := eventually_atTop.1 (eventually_exact X)
  have all {I : Type} {f : Filter I} {P} n := ((Set.finite_le_nat n).eventually_all (l := f) (p := P)).2
  filter_upwards [all (l + 3) fun p _ => eventually_nearly X tw c C p, all (l + 3) fun p _ => tendsto_natCast_atTop_atTop.eventually_ge_atTop (b - tw p)] with a k high
  filter_upwards [all _ k] with w k N
  filter_upwards [all _ fun p l => all N fun n _ => (k p l).2 n] with H le G L _ K
  simp only [Set.mem_ofPred_eq] at k high le
  refine ⟨fun v F _ V n p pl => ?_, fun v F _ n nN p pl => ?_, fun v F _ n nN p pl => ?_⟩ <;> obtain ⟨M, N, act, sh, h, lk, pr⟩ := exists_module F
  · refine (K.carry_acts a sh h lk (p + 2) _).exact (fun _ => (K.carry_bij a sh h lk ..).1) ?_ V
    have ax : (fun j => K.acts M ((L.toric X).x (Pi.single j 1))) = L.axes X (L.sec X (K.value M)) := funext fun j => by
      rw [toric_axis]; exact (rep_root (L.sec X (K.value M)) ..).trans (by simp [axes])
    simp only [ax, (K.carry_bij a sh h lk ..).2, topSubmodule, show ∀ m : ℕ, (n + m + (a + tw (p + 2) : ℤ) : ℚ) = (n + a + tw (p + 2) + m : ℤ) by intro; push_cast; ring]
    exact reg _ (by have := high (p + 2) (by omega); omega) L _ _ (K.fine_part (h.fine _) _).whole.stable
  · exact (K.len_round sh h lk (k _ (by omega)).1 n).trans_le (le (p + 2) (by omega) n nN K h (pr.degreeDefect_le_of_presents h)).1
  · have := K.finLen_terms h
    have x := K.rank_round sh h lk (p := p) (k _ (by omega)).1 n (k _ (by omega)).1
    have y := K.rank_round sh h lk (p := p + 1) (k _ (by omega)).1 n (k _ (by omega)).1
    refine ((K.len_round sh h lk (k _ (by omega)).1 n).trans ((rlen_eq_rlen_inf_ker_add_rlen_map _ (K.step M _ (p + 2))).trans (add_comm ..))).trans_le ?_
    exact (add_le_add x.ge ((le (p + 2) (by omega) n nN K h (pr.degreeDefect_le_of_presents h)).2.1.trans (add_le_add y.ge le_rfl))).trans (add_assoc ..).ge

set_option maxHeartbeats 800000 in
theorem eventually_next : ∀ᶠ a : ℕ in atTop, ∀ᶠ w : ℕ in atTop, ∀ {G : Local A} {L : Layout S G} [L.Divisible] (K : L.Kernel X tw c C), ∀ ρ ∈ Round.realised (L.Window X w),
    (L.toric X).graded.defect w ρ = 0 → ∃ (v : Values) (M : G.Mod v.R _) (N : _), L.Regular X w 0 M N ∧ Presents ρ M N ∧ ∀ n : ℕ,
      letI σ := Round.coranks (((L.toric X).graded.twist w n).whiskerLeft ((K.round w a).d 0)) ρ
      σ ∈ Round.realised _ ∧ (L.toric X).graded.defect w σ = 0 ∧ Presents σ (K.next M) fun b => K.smooth M N a (a + n + b) := by
  filter_upwards [eventually_all.2 fun p : Fin 4 => eventually_nearly X tw c C p] with a k
  filter_upwards [eventually_all.2 k] with w k G L _ K ρ m zero
  obtain ⟨v, F, _, rfl⟩ := Round.Graded.exists_module m
  obtain ⟨M, N, act, sh, h, lk, pr⟩ := exists_module F
  have sm := zero ▸ pr.degreeDefect_le_of_presents h
  refine ⟨v, M, N, ⟨h, fun a x y => (sm a x y).1⟩, pr, fun n => ?_⟩
  have fin := K.finLen_terms h
  have ex (p : Fin 4) n := (((k p).2 n).exists.choose_spec K h sm).2
  simp only [mul_zero, add_zero] at ex
  have le p b : (K.terms M (L.line X) N (p + 2) a b).map (K.step M _ (p + 1)) ≤ K.terms M _ N (p + 1) a b ⊓ (K.step M _ p).ker :=
    Submodule.map_le_iff_le_comap.2 fun s m => ⟨K.step_mem M _ h.maps _ _ _ s m, K.step_step ..⟩
  have eq p n := (realLength_mono (le _ _)).antisymm (ex p n).1
  have nx := K.sheaf_next h a (a + n)
  have acts : (L.toric X).Acts (twists S.width w) (K.acts M) fun b => K.terms M _ N 1 a (a + (n + b.1 : ℕ)) ⊓ (K.step M _ 0).ker := ⟨fun _ => inferInstance, fun x m =>
    ⟨(K.tops_eq_terms ..).le (K.acts_mem a (h.fine _).whole 1 (cast_mem x) _ ((K.tops_eq_terms ..).ge m.1)), (LinearMap.congr_fun (K.step_acts ..) _).trans ((congrArg _ m.2).trans (LinearMap.map_zero _))⟩⟩
  have cast (b : ℕ) : (n + b : ℚ) = ((n + b : ℕ) : ℤ) := by simp
  have rg (b : ℕ) := cast b ▸ K.range_carry sh h lk (p := 0) (k 2).1 (n + b : ℕ)
  rw [Intertwines.coranks (F := F) acts (((L.toric X).graded.twist w n).whiskerLeft ((K.round w a).d 0))
    (j := fun b => (K.step M _ 1 ∘ₗ K.carry a sh 2 (place S w (a + tw 2)) (n + b.1) :))
    (fun _ _ x m s => (congrArg (K.step M _ 1) (K.carry_acts a sh h lk 2 _ (cast_mem m) s)).trans (LinearMap.congr_fun (K.step_acts M 1 x) _))
    (fun b s => le 0 _ ⟨_, (rg b.1).le ⟨s, rfl⟩, rfl⟩) (fun b s => (congrArg (K.step M _ 1) (LinearMap.congr_fun
      (cast b.1 ▸ K.carry_round sh h lk (p := 0) (k 2).1 (n + b.1 : ℕ) (k 3).1) s)).trans (K.step_step ..)) fun b => ?_]
  · have p : Presents (Round.ranks acts.functor) (K.next M) fun b => K.smooth M N a (a + n + b) := by
      rw [acts.ranks_functor]; simp only [Nat.cast_add, ← add_assoc]; exact presents_rep (L.sec X (K.value M)) fun b => K.smooth M N a (a + n + b)
    have := fun a => (nx.fine a).fin
    refine ⟨Round.mem_realised _, (Round.Graded.defect_nonneg _).antisymm' (p.defect.trans_le (sum_nonpos fun b _ => .trans (Eq.le ?_) (ex 0 (n + b)).2)), p⟩
    exact (congrArg (koszulHomologyLength₄ _ · _ _) (K.axes_eq M)).trans (defect_congr₂ fun _ => by rw [Nat.cast_add, ← add_assoc, ← add_assoc]; rfl)
  refine ⟨(relLength_eq ((LinearMap.range_comp ..).trans (congrArg _ (rg b.1)))).trans (eq 0 _), ?_⟩
  exact (congrArg₂ _ ((cast b.1 ▸ K.rank_round sh h lk (p := 0) (k 2).1 (n + b.1 : ℕ) (k 3).1).trans (eq 1 _)) (eq 0 _).symm).trans
    ((rlen_eq_rlen_inf_ker_add_rlen_map ..).symm.trans (cast b.1 ▸ K.len_round sh h lk (p := 0) (k 2).1 (n + b.1 : ℕ)).symm)

theorem eventually_rounding : ∀ᶠ a : ℕ in atTop, ∀ᶠ w : ℕ in atTop, ∃ κ, 0 < ∑ n, κ n ∧ ∃ B > 0, ∀ {G : Local A} {L : Layout S G} [L.Divisible] (K : L.Kernel X tw c C) (z : G.O) [Central z]
    {φ φ₁ φ₂ : Weight (L.Window X w)} {f f₁ f₂}, Round.Graded.Adds φ → Weighs φ f → Weighs φ₁ f₁ → Weighs φ₂ f₂ → K.IsSmoothingOf w a κ f f₁ → K.IsSmoothingOf w a κ f₁ f₂ →
    (∀ {Λ : Type} [Ring Λ] [BigLength Λ] {M : G.Mod Λ _} {N}, L.Regular X w z M N → |f M N| ≤ size S w N) → ∀ ε ∈ Set.Ioc 0 1, ∃ H > 0, ∀ k : ℕ, ∃ μ : Weight (L.Window X w),
      L.IsTest X (weigh μ) (z ^ k) w B (3 * ε) ∧ ∀ {Λ : Type} [Ring Λ] [BigLength Λ] {M : G.Mod Λ _} {N}, L.Graded X (z ^ k) M N →
        |weigh μ M N - f₂ (L.weak X M.spared 1) (N ·)| ≤ 2 * ε * size S w (N ·) + H * ∑ a ∈ range (w + 1), L.degreeDefect X M (N ·) a := by
  have : NeZero S.width := ⟨Fintype.card_ne_zero⟩
  obtain ⟨l, round⟩ := Round.exists_rounding S.width
  filter_upwards [eventually_bounded X tw c C l, eventually_next X tw c C] with a bd nx
  filter_upwards [bd, nx] with w bd nx
  obtain ⟨N, κ, pos, round⟩ := round w
  obtain ⟨C₀, bd⟩ := (bd N).exists
  obtain ⟨B, B0, round⟩ := round C₀
  have T := Round.Graded.terms_pos (r := S.width) (w := w)
  refine ⟨κ, pos, B * (2 + 3 * Round.Graded.terms S.width w) + 1, by positivity, @fun G L _ K z _ φ φ₁ φ₂ f f₁ f₂ adds w₀ w₁ w₂ s₁ s₂ norm ε ε0 => ?_⟩
  have step {φ ψ f g} (x : Weighs φ f) (y : Weighs ψ g) (s : K.IsSmoothingOf w a κ f g) ρ (m : ρ ∈ Round.realised _) (d : (L.toric X).graded.defect w ρ = 0) :
      φ ((K.round w a).smooth κ ρ) = ψ ρ := by
    obtain ⟨v, M, N, r, p, k⟩ := nx K ρ m d
    rw [y r.1 p, ← s r, Round.Graded.Kernel.smooth, _root_.sum_apply, map_sum]
    exact sum_congr rfl fun n _ => (φ.map_smul ..).trans (congrArg _ (x (K.sheaf_next r.1 _ _) (k n).2.2))
  obtain ⟨H₁, p₁, near⟩ := (Round.isCone_realised (s := (L.toric X).graded.size w) (by simp) (by simpa using Round.Graded.exists_len_le)).exists_bound
    (f := φ ∘L (K.round w a).smooth κ ∘L (K.round w a).smooth κ - φ₂) (c := (L.toric X).graded.defect w) (by rintro _ ⟨_, F, _, rfl⟩; exact Round.Graded.defect_nonneg F)
    (fun ρ m d => sub_eq_zero.2 <| .trans (by
      obtain ⟨v, M, N, r, p, k⟩ := nx K ρ m d
      change (φ ∘L _) ((∑ _, _ : _ →L[ℝ] _) ρ) = φ₁ ((∑ _, _ : _ →L[ℝ] _) ρ)
      rw [_root_.sum_apply, map_sum, map_sum]
      exact sum_congr rfl fun n _ => by rw [_root_.smul_apply, map_smul, map_smul]; exact congrArg _ (step w₀ w₁ s₁ _ (k n).1 (k n).2.1)) (step w₁ w₂ s₂ ρ m d)) ε0.1
  obtain ⟨H₂, p₂, round⟩ := round _ _ (bd K) φ adds ε ε0.1
  refine ⟨H₂ + H₁, by positivity, fun k => ?_⟩
  obtain ⟨μ, spec⟩ := round _ (K.scalar w a z) 1 zero_le_one (fun v F _ k d => have ⟨M, N, h, p⟩ := exists_killed F k; by
    rw [w₀ h p, p.size, one_mul]; exact norm ⟨h, fun a x y => d ▸ (p.degreeDefect_le_of_presents h a x y).1⟩) k
  simp only [center_pow, mul_one] at spec
  refine ⟨μ, isTest_weigh ε0.2 (fun v => by simp only [← Round.Graded.size_ranks]; exact ⟨fun M _ k => ((spec v).1 M k).1, (spec v).2⟩) B0.le ε0.1.le, @fun Λ _ _ M N h => ?_⟩
  have x := ((spec _).1 _ (h.acts.acts_up.kills _ fun a q m => show rep _ (L.ofOp X (z ^ k)) _ = 0 by rw [rep_op]; exact (h.spared.fine a.1).kill q m)).2
  have y := near _ (Round.mem_realised (h.acts (w := w)).acts_up.functor)
  rw [h.acts.acts_up.ranks_functor, h.acts.ranks_up, h.numbers.1, h.numbers.2] at x y
  rw [← w₂ h.spared (presents_rep ..)]
  refine (abs_sub_le ..).trans ((add_le_add x y).trans_eq ?_)
  rw [show size S w (N ·) = ∑ a ∈ range (w + S.width + 2), rlen _ (N a) from rfl]; ring

end Kernel
end Layout
end GaussianVarieties.Contract
