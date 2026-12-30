import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.ApproximateSectionSystemsQuery
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.ShallowSubmodulesLimit

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Ends
open QuaternionForms hiding len
open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Variety Filter Topology Model Model.Over
open Grand.Limit (Divisors)
open Products (power GradedSubmodules Shifted)
open Products.Lat (Stage Mult Presented Leg Query Dir grid)

variable {P ι ρ α : Type} [Divisors P] [Fintype ρ] [DecidableEq ρ] [Fintype α] {d q : ℕ} [NeZero d] {X : Model P d} {H : (convex P).Convex} {F : Products.Lat.Frame ι X H} {E : Stage F}

local notation "Cv" => Grand.Limit.IsConvex

variable (F ρ q) in
structure SystemShape where
  L : Leg ι
  level : ρ → Fin (q + 1)
  root : ρ
  zero : level root = 0
  twist : ι → Deg H
  slow : ι → Deg H
  steps : ι → ℕ
  k : ℕ
  isConvex (n) : Cv (twist n).1 ∧ Cv (slow n).1
  tiny : F.Tiny twist ∧ F.Tiny slow ∧ F.Tiny fun n => (steps n + 1 : ℝ)⁻¹ • F.deg (Dir.fast.by L.f) n

namespace SystemShape
variable (A : SystemShape ρ q F) (n : ι)

def row (r : ρ) : Deg H := F.deg (grid q (A.level r) 0 0) n + (A.level r).1 • A.twist n
abbrev fast : Deg H := F.deg (Dir.fast.by A.L.f) n
def step : Deg H := (A.steps n + 1 : ℝ)⁻¹ • A.fast n
def extra : Deg H := A.slow n + (d + 1) ^ 2 • A.step n

def Fits {Y : X.Over} (x : Matrix ρ ρ Y.flat.Fn) : Prop :=
  ∀ r s, x r s ∈ Y.wideSec ↑(A.row n r + A.extra n + A.fast n + A.k • A.fast n - A.row n s) ∧ (A.level r < A.level s → x r s = 0)

omit [Fintype ρ] [DecidableEq ρ] [NeZero d] in
theorem convex_step : Cv (A.step n).1 := Divisors.smul_mem (by positivity) (F.convex_deg _ n)

omit [Fintype ρ] [DecidableEq ρ] [NeZero d] in
theorem exists_grid {r s} (l : A.level s ≤ A.level r) : ∃ k : ℕ, (A.level r).1 = A.level s + k ∧ grid q (A.level r) 0 0 = grid q (A.level s) 0 0 + grid q k 0 0 :=
  (exists_add_of_le (Fin.le_def.1 l)).imp fun k e => ⟨e, by simp [grid, e, add_div, Pi.single_add]⟩

variable {A n}

theorem Fits.exists_small {Y : X.Over} {x : Matrix ρ ρ Y.flat.Fn} (h : A.Fits n x) (full : F.IsFull) (l : ℕ) (r s) :
    ∃ a ∈ Y.wideSec ↑(A.row n r + A.extra n + A.fast n - A.row n s), ∃ b ∈ Y.wideSec ↑(A.row n r + A.extra n + A.k • A.fast n - A.row n s),
      x r s = a + (Y.steady (Products.Lat.unit Y ((A.L.f : ℚ) • F.fast.vertex n 1)) - l) * b ∧ (A.level r < A.level s → a = 0) := by
  obtain ⟨m, z⟩ := h r s
  obtain lt | le := lt_or_ge (A.level r) (A.level s)
  · exact ⟨0, zero_mem _, 0, zero_mem _, by simp [z lt]⟩
  have c : Cv (A.row n r - A.row n s).1 := by
    obtain ⟨k, e, g⟩ := A.exists_grid le
    rw [show A.row n r - A.row n s = F.deg (grid q k 0 0) n + k • A.twist n by rw [row, row, g, e, F.deg_add]; module]
    exact (F.convex_deg _ n).add (nsmul_mem (S := (convex P).Convex) (A.isConvex n).1 k)
  let t : ℚ := (A.steps n + 1 : ℚ)⁻¹ * A.L.f
  have top (p) : IsGreatest (.range fun j => X.val F.n₀ p (t • F.fast.vertex n j)) ((A.step n).1 p) := by
    convert (monotone_mul_left_of_nonneg (show (0 : ℝ) ≤ t by positivity)).map_isGreatest (F.fast.greatest n p)
    · rw [← Set.range_comp]; simp only [map_rat_smul, Rat.smul_def]; rfl
    · simp [step, F.deg_by, t, mul_assoc, Products.Lat.Frame.dir]
  have div : Products.Lat.Divides Y ![1, Products.Lat.unit Y (t • F.fast.vertex n 1)] (A.step n) ((d + 1 : ℝ) ^ 2 • (A.step n).1) := by
    convert! Products.Lat.divides_units Y top using 1; ext1 j; fin_cases j <;> simp [full.zero]
  have pow (k : ℕ) (φ : X.E F.n₀) : Y.steady (Products.Lat.unit Y φ) ^ k = Y.steady (Products.Lat.unit Y ((k : ℚ) • φ)) := by
    induction k <;> simp [pow_succ, add_smul, Products.Lat.unit_add, *]
  have e : A.fast n = (A.steps n + 1 : ℝ) • A.step n := (smul_inv_smul₀ (by positivity) _).symm
  obtain ⟨a, i, b, j, k⟩ := exists_remainder F.big div (Divisors.smul_mem (by positivity) (A.convex_step n)) (A.convex_step n)
    (fun p => (top p).2 ⟨0, by simp [full.zero]⟩) (D := (A.row n r - A.row n s + A.slow n).1) (c.add (A.isConvex n).2) l (A.steps n) (A.k * (A.steps n + 1))
    (wideSec_mono (le_of_eq (by rw [e, extra]; push_cast; module)) m)
  rw [pow, smul_smul, Nat.cast_succ, mul_inv_cancel_left₀ (by positivity)] at k
  exact ⟨a, wideSec_mono (le_of_eq (by rw [e, extra]; push_cast; module)) i, b, wideSec_mono (le_of_eq (by rw [e, extra]; push_cast; module)) j, k, (absurd · le.not_gt)⟩

end SystemShape

omit [NeZero d] in
theorem point_mem (L : Leg ι) (n l) {a b : Deg H} (e : a + F.deg (Dir.fast.by L.f) n = b) (v) : (E.M n).act a b ↑(Products.Steps.point (L.x E n) (L.y E n) l) v ∈ (L.fibre (W := E) ⊥ {l} n).1 b := by
  obtain rfl : a = b - ({l} : Finset ℕ).card • F.deg (Dir.fast.by L.f) n := by simp [← e]
  exact Submodule.mem_sup_right ⟨v, trivial, by rw [Finset.prod_singleton]; rfl⟩

theorem coe_point {B : Type} [Ring B] (x y : Subring.center B) (m l : ℕ) : (Products.Steps.point x (Products.Steps.point x y m) l).1 = y.1 - (m + l) • x.1 := by
  simp [Products.Steps.point, add_mul, sub_sub]

set_option maxHeartbeats 800000 in
omit [NeZero d] in
theorem sub_eq_point {Y : X.Over} (V : Wide Y H) {act i j k'} {x y : Subring.center (Y.flat.all.Alg H)} {f : Deg H} {z : Y.flat.Fn} (deg : x.1 ∈ Y.flat.all.deg H f)
    (_ : (⟨V.obj, act, i, j, k'⟩ : Y.flat.Mod H).obj = V.obj) (one : 1 ∈ Y.wideSec f) (mem : z ∈ Y.wideSec f)
    (first : ∀ {a b}, a + f = b → ∀ v, (act a b x).hom v = nearSectionMul V a b 1 v) (second : ∀ {a b}, a + f = b → ∀ v, (act a b y).hom v = nearSectionMul V a b z v)
    (k m l : ℕ) {a b c : Deg H} (e : b + k • f = c) {r t} (p : r ∈ Y.wideSec ↑(b - a)) (q : t ∈ Y.wideSec ↑(c - f - a)) (v) :
    nearSectionMul V a c (r + (z - (m + l : ℕ)) * t) v - (act b c ↑(x ^ k)).hom (nearSectionMul V a b r v) = (act (c - f) c ↑(Products.Steps.point x (Products.Steps.point x y m) l)).hom (nearSectionMul V a _ t v) := by
  have wide {s a b} (e : a + f = b) (m : s ∈ Y.wideSec f) : s ∈ Y.wideSec ↑(b - a) := by rwa [← e, add_sub_cancel_left]
  have pow : r ∈ Y.wideSec ↑(c - a) ∧ (act b c ↑(x ^ k)).hom (nearSectionMul V a b r v) = nearSectionMul V a c r v := by
    clear q
    induction k generalizing c with
    | zero => obtain rfl : b = c := (by simpa using e); exact ⟨p, by rw [pow_zero, Subring.coe_one, j]; rfl⟩
    | succ k ih =>
    rw [succ_nsmul, ← add_assoc] at e
    obtain ⟨m, ih⟩ := ih rfl
    refine ⟨one_mul r ▸ Y.wide.mul_mem_sub m (wide e one), ?_⟩
    rw [Subring.coe_pow, pow_succ', k' c _ (SetLike.pow_mem_graded k deg) (add_comm ..), ModuleCat.hom_comp, LinearMap.comp_apply, ← Subring.coe_pow, ih, first e, wideMul_wideMul_apply V m (wide e one), one_mul]
  replace e := sub_add_cancel c f
  let φ : Y.wideSec ↑(c - (c - f)) →+ _ := .mk' (fun s => nearSectionMul V _ c s.1 (nearSectionMul V a (c - f) t v)) fun s t => wideMul_add_apply _ s.2 t.2 _
  have w := wide e (sub_mem mem (nsmul_mem one (m + l)))
  rw [pow.2, ← nsmul_one, wideMul_add_apply _ pow.1 (Y.wide.mul_mem_sub q w), add_sub_cancel_left, ← wideMul_wideMul_apply _ q w,
    coe_point, map_sub, map_nsmul,
    ModuleCat.hom_sub, ModuleCat.hom_nsmul, LinearMap.sub_apply, LinearMap.smul_apply, first e, second e]
  exact (φ.map_sub ⟨_, wide e mem⟩ ((m + l) • ⟨_, wide e one⟩)).trans (congrArg _ (φ.map_nsmul ..))

omit [NeZero d] in
theorem solve_eq {Y : X.Over} (V : Wide Y H) {act i j k} (N : GradedSubmodules (⟨V.obj, act, i, j, k⟩ : Y.flat.Mod H)) {c} (e : Fin (c + 1) ≃ α × ρ) {o r} (root : e 0 = (o, r)) (a b : ρ → Deg H)
    (x : α → α → Matrix ρ ρ Y.flat.Fn) (u : ∀ p q, Shifted (⟨V.obj, act, i, j, k⟩ : Y.flat.Mod H) (b (e p).2 - a (e q).2))
    (val : ∀ p q s t, (u p q).app s t = nearSectionMul V s t (od (x (e p).1 (e q).1 (e p).2 (e q).2))) (zero : a r = 0) (g) :
    (Products.System.solve ⟨fun i => a (e i).2, fun i => b (e i).2, u⟩ ⊤ (fun _ => N) 0).1 g =
      (solved (V := V) N.1 (g + a ·) (g + b ·) x o).map (nearSectionMul V _ g 1 ∘ₗ .proj (φ := fun r => V.obj (g + a r)) r) := by
  obtain ⟨rfl, rfl⟩ : (e 0).1 = o ∧ (e 0).2 = r := Prod.ext_iff.1 root
  have one (a b : Deg H) (z : a = b) (v) : (act a b 1).hom v = nearSectionMul V a b 1 v := by subst z; rw [nearSectionMul, sub_self, Tests.Filtration.of_one, RamanujanBound.GrMod.act_one, j]
  specialize one (g + a (e 0).2) g (by rw [zero, add_zero])
  have sum (p) (v : ∀ p : α × ρ, V.obj (g + a p.2)) : ∑ q, (u p q).app _ (g + b (e p).2) (v (e q)) = ∑ i, ∑ s, nearSectionMul V _ (g + b (e p).2) (od (x (e p).1 i (e p).2 s)) (v (i, s)) := by
    simp only [val]; exact (e.sum_comp fun q => nearSectionMul V _ (g + b (e p).2) (od (x (e p).1 q.1 (e p).2 q.2)) (v q)).trans (Fintype.sum_prod_type _)
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, ⟨-, k⟩, rfl⟩
    obtain ⟨v, rfl⟩ := (Equiv.piCongrLeft (fun p : α × ρ => V.obj (g + a p.2)) e).symm.surjective v
    exact ⟨_, (mem_solved ..).2 ⟨fun i s => v (i, s), Prod.forall'.1 (e.surjective.forall.2 fun j => Set.mem_of_eq_of_mem (sum j v).symm (k j)), rfl⟩, (one _).symm⟩
  rintro _ ⟨_, m, rfl⟩
  obtain ⟨v, k, rfl⟩ := (mem_solved ..).1 m
  exact ⟨fun i => v (e i).1 (e i).2, ⟨fun _ => trivial, fun j => Set.mem_of_eq_of_mem (sum j fun p => v p.1 p.2) (k ..)⟩, one _⟩

namespace Ready
variable (h : Ready E) (ν ν' : Mult ι)

theorem act_vertex (L : Leg ι) (n j) {a b : Deg H} (e : a + F.deg (Dir.fast.by L.f) n = b) (v) :
    (((h.stage.pow ν').pow ν).M n).act a b ((E.Y n).flat.all.cen (F.deg (Dir.fast.by L.f) n) ((((h.stage.pow ν').pow ν).vertex F.fastAxis L.f j).1 n)) v =
      nearSectionMul (h.all ν ν' n) a b ((E.Y n).steady (Products.Lat.unit (E.Y n) ((L.f : ℚ) • F.fast.vertex n j))) v := by
  rw [← h.act_unit ν ν' n fun p => by
    rw [← e, add_sub_cancel_left, F.deg_by, map_rat_smul]; exact mul_le_mul_of_nonneg_left ((F.fast.greatest n p).2 ⟨j, rfl⟩) (by positivity), mul, sub_eq_of_eq_add' e.symm, vertex_eq]; rfl

theorem sub_mem_fibre (L : Leg ι) (n) (k l : ℕ) {a b c : Deg H} (e : b + k • F.deg (Dir.fast.by L.f) n = c) {r t} (p : r ∈ (E.Y n).wideSec ↑(b - a))
    (q : t ∈ (E.Y n).wideSec ↑(c - F.deg (Dir.fast.by L.f) n - a)) (v) :
    nearSectionMul (h.all ν ν' n) a c (r + ((E.Y n).steady (Products.Lat.unit (E.Y n) ((L.f : ℚ) • F.fast.vertex n 1)) - (L.skip n + l : ℕ)) * t) v -
      (show (h.all ν ν' n).obj c from (((h.stage.pow ν').pow ν).M n).act b c ↑(L.x ((h.stage.pow ν').pow ν) n ^ k) (nearSectionMul (h.all ν ν' n) a b r v)) ∈ (L.fibre (W := (h.stage.pow ν').pow ν) ⊥ {l} n).1 c := by
  have mem (j) : (E.Y n).steady (Products.Lat.unit (E.Y n) ((L.f : ℚ) • F.fast.vertex n j)) ∈ (E.Y n).wideSec (F.deg (Dir.fast.by L.f) n) :=
    steady_mem (vertex_eq E F.fastAxis L.f j n ▸ (E.vertex F.fastAxis L.f j).2 n)
  have zero : (E.Y n).steady (Products.Lat.unit (E.Y n) ((L.f : ℚ) • F.fast.vertex n 0)) = 1 := by simp [h.full.zero]
  let M := ((h.stage.pow ν').pow ν).M n
  exact Set.mem_of_eq_of_mem (sub_eq_point (h.all ν ν' n) (act := M.act) (i := M.act_of_ne) (j := M.act_one) (k' := M.act_mul) (x := L.x ((h.stage.pow ν').pow ν) n) (Tests.Filtration.of_mem ..) rfl
    (zero ▸ mem 0) (mem 1) (fun e v => (h.act_vertex ν ν' L n 0 e v).trans (by rw [zero])) (h.act_vertex ν ν' L n 1) k _ l e p q v) (point_mem (E := (h.stage.pow ν').pow ν) L n l (sub_add_cancel ..) _)

def op (n) {e : Deg H} {s} (m : s ∈ (E.Y n).wideSec e) : Shifted (((h.stage.pow ν').pow ν).M n) e := ((oddMap (h.flat n) (h.taut n).space m).pow _).pow _

theorem op_app (n) {e : Deg H} {s} (m : s ∈ (E.Y n).wideSec e) (a b) : (h.op ν ν' n m).app a b = nearSectionMul (h.all ν ν' n) a b (od s) := rfl

theorem op_commutes (n) {e : Deg H} {s} (m : s ∈ (E.Y n).wideSec e) {t} (u : ((E.pow ν').pow ν).Endo t) : (h.op ν ν' n m).Commutes ((((h.copy.pow ν').pow ν).endo u).u n) :=
  fun a b c d x y z w => by
  have := (h.taut_pow ν ν' n).space
  have : ∀ a, IsLat (E.Y n).flat.C ((h.all ν ν' n).obj a) := (((h.stage.pow ν').pow ν).isTame.plain n).space
  rw [op_app, op_app]
  exact Lim.commutes F.big (h.taut_pow ν ν' n).thick (u.u n) y z (h.sends ν ν' n u a c) (h.sends ν ν' n u b d) (auxMap_mem (by rwa [← x, add_sub_cancel_left])) w

set_option maxHeartbeats 1000000 in
theorem exists_query (p : Presented ((E.pow ν').pow ν)) (A : SystemShape ρ q F) (x : ∀ n, α → α → Matrix ρ ρ (E.Y n).flat.Fn) (fits : ∀ n i j, A.Fits n (x n i j)) (o : α) {c}
    (card : Fintype.card (α × ρ) = c + 1) : ∃ s : Query (h.stage.natural ν ν') (p.copy ((h.copy.pow ν').pow ν)) A.L q c, ∀ N n g, (s.solve N n).1 g =
      (solved (V := h.all ν ν' n) (N n).1 (g + A.row n ·) (fun r => g + (A.row n r + A.extra n + A.fast n + A.k • A.fast n)) (x n) o).map
        (nearSectionMul (h.all ν ν' n) _ g 1 ∘ₗ .proj (φ := fun r => (h.all ν ν' n).obj (g + A.row n r)) A.root) := by
  classical
  obtain ⟨e, root⟩ : ∃ e : Fin (c + 1) ≃ α × ρ, e 0 = (o, A.root) := ⟨(Fintype.equivFinOfCardEq card).symm.setValue 0 _, Equiv.setValue_eq ..⟩
  choose r small t rest eq zero using fun l n (j i : Fin (c + 1)) => (fits n (e j).1 (e i).1).exists_small h.full (A.L.skip n + l) (e j).2 (e i).2
  have near (r) : F.Near (grid q (A.level r) 0 0) (A.row · r) := (A.tiny.1.nsmul (A.level r)).congr (by simp [SystemShape.row])
  have tiny : F.Tiny A.extra := A.tiny.2.1.add (A.tiny.2.2.nsmul _)
  have far (r) : F.Near (grid q (A.level r) 0 0 + Dir.fast.by A.L.f) fun n => A.row n r + A.extra n + A.fast n := ((near r).add tiny).congr fun n => by
    simp only [Pi.sub_apply, Pi.add_apply, F.deg_add, SystemShape.fast]; abel
  have up (n r) : Cv (A.row n r - F.deg (grid q (A.level r) 0 0) n).1 := by rw [SystemShape.row, add_sub_cancel_left]; exact nsmul_mem (S := (convex P).Convex) (A.isConvex n).1 _
  refine ⟨{
    a := fun n i => A.row n (e i).2, b := fun n j => A.row n (e j).2 + A.extra n + A.fast n, k := A.k, left := fun i => A.level (e i).2, right := fun i => A.level (e i).2
    u := fun n j i => h.op ν ν' n (fits n (e j).1 (e i).1 (e j).2 (e i).2).1
    small := fun l n j i => h.op ν ν' n (small l n j i)
    isSystem := fun l => ⟨fun _ => ⟨by simp [grid], near _⟩, fun _ => ⟨by simp [grid], far _⟩, by simp [root, A.zero, grid, SystemShape.row, Products.Lat.Frame.deg], fun j i => ?_⟩
    endo := fun j i => (lt_or_ge (A.level (e j).2) (A.level (e i).2)).imp (fun lt n => funext₂ fun a b => (h.op_app ν ν' n _ a b).trans
      (by rw [(fits n _ _ _ _).2 lt, map_zero, wideMul_zero]; rfl)) fun le => by
      obtain ⟨k, -, g⟩ := A.exists_grid le
      exact ⟨grid q k 0 0 + Dir.fast.by A.L.f + A.k • Dir.fast.by A.L.f, ⟨_, ((far (e j).2).add (near (e i).2).neg).congr fun n => by
        simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, g, F.deg_add, F.deg_nsmul, SystemShape.fast]; abel,
        fun n => h.op ν ν' n (fits n (e j).1 (e i).1 (e j).2 (e i).2).1⟩, fun _ => ⟨rfl, rfl⟩⟩
    above := fun n i => ⟨up .., ?_⟩
    commutes := fun l n j i t => h.op_commutes ν ν' n (small l n j i) (p.u t)
    same := fun l n j i g v _ => ?_ }, fun N n g => ?_⟩
  · refine (lt_or_ge (A.level (e j).2) (A.level (e i).2)).imp (fun lt n => funext₂ fun a b => (h.op_app ν ν' n (small l n j i) a b).trans (by rw [zero l n j i lt, map_zero, wideMul_zero]; rfl)) fun le => ?_
    obtain ⟨k, -, g⟩ := A.exists_grid le
    exact ⟨grid q k 0 0 + Dir.fast.by A.L.f, _, ⟨⟨_, ((far (e j).2).add (near (e i).2).neg).congr fun n => by simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, g, F.deg_add]; abel,
      fun n => oddMap (h.flat n) (h.taut n).space (small l n j i)⟩, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
  · rw [F.deg_add, add_sub_add_right_eq_sub, add_sub_right_comm]; exact (up ..).add ((A.isConvex n).2.add (nsmul_mem (S := (convex P).Convex) (A.convex_step n) _))
  · have k := h.sub_mem_fibre ν ν' A.L n A.k l (a := g + A.row n (e i).2) (add_assoc g (A.row n (e j).2 + A.extra n + A.fast n) _)
      (auxMap_mem (by rw [add_sub_add_left_eq_sub]; exact small l n j i)) (auxMap_mem (wideSec_mono (le_of_eq (congrArg _ (by abel))) (rest l n j i))) v
    rwa [← od_steady_center, ← map_natCast od, ← map_sub, ← map_mul, ← map_add, ← eq] at k
  exact solve_eq (h.all ν ν' n) (act := (((h.stage.pow ν').pow ν).M n).act) (N n) e root (A.row n) (fun r => A.row n r + A.extra n + A.fast n + A.k • A.fast n) (x n) _
    (fun _ _ => h.op_app ν ν' n _) (by simp [A.zero, grid, SystemShape.row, Products.Lat.Frame.deg]) g

end FormsAsCovers.Summit.Prime.Ends.Ready
