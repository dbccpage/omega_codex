import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.NearlyLinearModules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Defs

noncomputable section

namespace FormsAsCovers.Summit.Products.Lat.Leg

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Stage Finset
open Steps hiding fibre big embed point

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {g w : Point} {K k j : ℕ}
  {N Z : ℕ → W.Sub} (L : Leg ι)

def rational (Y : X.Over) : ℚ →+* Y.all.Alg H :=
  let c : ℚ →+* Y.Ring := Y.const.comp ((Pi.constRingHom ℕ _).comp ((UltraPower.diag late).toRingHom.comp (algebraMap ℚ Y.K)))
  have m q : c q ∈ Y.all.sec (0 : Deg H) := Y.const_mem_sec _
  .mk' ⟨⟨fun q => Y.all.of 0 (c q), by rw [map_one, Tests.Filtration.of_one]⟩, fun p q => by simp only [map_mul, Tests.Filtration.of_mul (m p) (m q) (add_zero 0)]⟩
    fun p q => (congrArg _ (map_add c p q)).trans (Tests.Filtration.of_add (m p) (m q))

scoped instance (Y : X.Over) : Algebra ℚ (Y.all.Alg H) := (rational Y).toAlgebra' fun q x => by
  let u := Units.map (rational (H := H) Y).toMonoidHom (.mk0 (q.den : ℚ) (by simp))
  have : Commute u.1 x := by simpa [u] using Nat.cast_commute q.den x
  rw [← q.num_div_den, div_eq_mul_inv, map_mul, map_intCast]; exact (Int.cast_commute ..).mul_left this.units_inv_left

theorem convex_of_le (l : g ≤ w) (n) : IsConvex (F.deg w n - F.deg g n).1 := by
  simpa only [one_smul] using F.convex_sub (g := g) (e := w) (s := 1) (t := 1) (fun i => by simpa using l i) n

theorem up_add (a b) : L.up (a + b) = L.up a + L.up b := by simp [up, add_mul, Pi.single_add]

@[simp] theorem up_zero : L.up 0 = 0 := by simp [up]

theorem up_one : L.up 1 = Dir.fast.by L.f := by simp [up]

theorem deg_up (k n) : F.deg (L.up k) n = k • F.deg (Dir.fast.by L.f) n := by simp only [up, F.deg_by]; push_cast; module

variable (W)

theorem x_mem (n) : (L.x W n).1 ∈ (W.Y n).all.deg H (F.deg (Dir.fast.by L.f) n) := Tests.Filtration.of_mem ..

theorem y_mem (n) : (L.y W n).1 ∈ (W.Y n).all.deg H (F.deg (Dir.fast.by L.f) n) := point_mem (L.x_mem W n) (Tests.Filtration.of_mem ..) _

theorem isSteady_of (n) {R : Type} [Ring R] {M : GrMod ((W.Y n).all.deg H) (ModuleCat.{0} R)} (good : ∀ a : Deg H, IsConvex a.1 → ((W.Y n).all.axes H).Good M a)
    {a : Deg H} (c : IsConvex a.1) : IsSteady (L.x W n) (L.y W n) (F.deg (Dir.fast.by L.f) n) (⊥ : GradedSubmodules M) a := by
  have deg : ∀ i, (![L.x W n, L.y W n] i).1 ∈ (W.Y n).all.deg H (F.deg (Dir.fast.by L.f) n) := Fin.forall_fin_two.2 ⟨L.x_mem W n, L.y_mem W n⟩
  have add {a : Deg H} (c : IsConvex a.1) (k : ℕ) : IsConvex (a + k • F.deg (Dir.fast.by L.f) n).1 :=
    Divisors.add_mem c ((convex P).Convex.nsmul_mem (F.convex_deg _ n) k)
  refine ⟨deg 0, deg 1, fun k => (Whole.isKoszul_iff deg).2 (Whole.exact_of_noZero deg (𝔸 := (W.Y n).all.axes H) (Δ := {a | IsConvex a.1}) (fun i => ?_)
    (fun a c k => ⟨add c k, Divisors.add_mem c ((convex P).Convex.nsmul_mem H.2 k)⟩) good (add c k)), by simp⟩
  refine ((divides_vertex F.fastAxis L.f n).noZero i).imp fun _ h => Ideal.span_le.2 (Set.range_subset_iff.2 (Fin.forall_fin_two.2 ?_)) h
  have m j := Ideal.subset_span (Set.mem_range_self (f := fun i => (![L.x W n, L.y W n] i).1) j)
  exact ⟨m 0, (Submodule.sub_mem_iff_left _ (Ideal.mul_mem_left _ _ (m 0))).1 (m 1)⟩

theorem isSteady (n) {a : Deg H} (c : IsConvex a.1) : IsSteady (L.x W n) (L.y W n) (F.deg (Dir.fast.by L.f) n) (⊥ : GradedSubmodules (W.M n)) a :=
  L.isSteady_of W n (W.isTame.regular n) c

def point (j : ℕ) : W.Scalar (Dir.fast.by L.f) := letI v := W.vertex F.fastAxis L.f
  ⟨fun n => (v 1).1 n - (L.skip n + j) • (v 0).1 n, fun n => sub_mem ((v 1).2 n) (nsmul_mem ((v 0).2 n) _)⟩

def central (k : ℕ) (z : ∀ n, Subring.center ((W.Y n).all.Alg H)) : W.Endo (L.up k) :=
  ⟨fun n => k • F.deg (Dir.fast.by L.f) n, funext (L.deg_up (F := F) k) ▸ F.near_deg _, fun n => .central _ _ (z n)⟩

def embed (K k j : ℕ) : W.Endo (L.up (K + k)) := L.central W _ fun n => lagrange (L.x W n) (L.y W n) K k j

variable {W}

theorem fibre_single (A : W.Sub) (j) : L.fibre A {j} = A ⊔ (L.point W j).endo.push ⊤ := funext fun n => by
  refine congrArg (A n ⊔ ·) ?_
  rw [card_singleton, one_smul, prod_singleton]; refine congrArg (fun z => (Shifted.central _ _ z).map ⊤) (Subtype.ext ?_)
  let φ : (W.Y n).all.sec (F.deg (Dir.fast.by L.f) n) →+ _ := .mk' ((W.Y n).all.of (F.deg (Dir.fast.by L.f) n) ·.1) fun a b => Tests.Filtration.of_add a.2 b.2
  let v i : (W.Y n).all.sec (F.deg (Dir.fast.by L.f) n) := ⟨_, (W.vertex F.fastAxis L.f i).2 n⟩
  change φ (v 1) - L.skip n * φ (v 0) - j * φ (v 0) = φ (v 1 - (L.skip n + j) • v 0)
  simp [add_mul, sub_sub]

theorem fibre_mono {A B : W.Sub} (l : A ≤ B) (s) : L.fibre A s ≤ L.fibre B s := fun n => sup_le_sup_right (l n) _

theorem isSharp (K k j) : IsSharp (L.embed W K k j) := funext fun n => (L.deg_up _ n).symm

theorem big_eq : L.big K k N = (range (K + 1)).sup (fun j => (L.embed W K k j).push (N j)) ⊔ L.fibre ⊥ (range (K + 1)) :=
  funext fun n => by rw [Pi.sup_apply, Finset.sup_apply]; rfl

theorem big_sup : L.big K k (N ⊔ Z) = L.big K k N ⊔ L.big K k Z := eq_of_forall_ge_iff fun _ => by
  simp only [big_eq, sup_le_iff, Finset.sup_le_iff, Pi.sup_apply, (Endo.gc_push _).l_sup]; grind

theorem fill_succ {α : Type*} [Top α] (N : ℕ → α) (i) : Function.update (fun j => if j < i then ⊤ else N j) i ⊤ = fun j => if j < i + 1 then ⊤ else N j := by grind

theorem big_filled : L.big K k (fun j => if j < K + 1 then ⊤ else N j) = L.big K k ⊤ := by
  rw [big_eq, big_eq]; exact congrArg (· ⊔ _) (sup_congr rfl fun j m => congrArg _ (ite_eq_left (mem_range.1 m)))

theorem big_mono (l : N ≤ Z) : L.big K k N ≤ L.big K k Z := by rw [← sup_of_le_right l, big_sup]; exact le_sup_left

theorem big_update (m : j ∈ range (K + 1)) : (L.embed W K k j).push ⊤ ⊔ L.big K k N = L.big K k (Function.update N j ⊤) := by
  rw [big_eq, big_eq, ← sup_assoc]; congr 1
  rw [← insert_erase m, sup_insert, sup_insert, ← sup_assoc, ← (Endo.gc_push _).l_sup, top_sup_eq, Function.update_self]
  exact congrArg _ (sup_congr rfl (by simp +contextual))

structure Over (g : Point) (N : ℕ → W.Sub) : Prop where
  lt : L.f < g .fast
  le (j : ℕ) : L.fibre ⊥ {j} ≤ N j

namespace Over

variable {L} (h : L.Over g N)
include h

theorem add (t) : L.Over (g + t) N := ⟨h.lt.trans_le le_self_add, h.le⟩

theorem mono (l : N ≤ Z) : L.Over g Z := ⟨h.lt, fun j => (h.le j).trans (l j)⟩

theorem isConvex (n) : IsConvex (F.deg g n - F.deg (Dir.fast.by L.f) n).1 := convex_of_le (fun i => by cases i <;> simp [h.lt.le]) n

theorem gap_pull (k) (m : j ∈ range (K + 1)) : gap g ↓(N j) ↓((L.embed W K k j).pull (L.big K k N)) = 0 :=
  gap_of_eq fun n => ((L.isSteady W n (h.isConvex n)).comap_big (sub_add_cancel ..) (h.le · n) m).symm

theorem gap_top (K k) : gap (g + L.up (K + k)) ↓⊤ ↓(L.big K k (⊤ : ℕ → W.Sub)) = 0 :=
  gap_of_eq fun n => (GradedSubmodules.top_apply _).trans ((L.isSteady W n (h.isConvex n)).big_top (sub_add_cancel ..) (by rw [F.deg_add, deg_up])).symm

theorem le_sum (f : W.Sub → ℝ) (c : ℕ → ℝ)
    (step : ∀ j ∈ range (K + 1), ∀ V, (∀ t, gap (g + t) ↓(N j) ↓((L.embed W K k j).pull V) = 0) → f V ≤ f ((L.embed W K k j).push ⊤ ⊔ V) + c j) :
    f (L.big K k N) ≤ f (L.big K k ⊤) + ∑ j ∈ range (K + 1), c j := by
  have key i (l : i ≤ K + 1) : f (L.big K k N) ≤ f (L.big K k fun j => if j < i then ⊤ else N j) + ∑ j ∈ range i, c j := by
    induction i with
    | zero => simp
    | succ i ih =>
      have m := mem_range.2 l
      have := step i m (L.big K k fun j => if j < i then ⊤ else N j) fun t => by
        simpa using ((h.add t).mono (Z := fun j => if j < i then ⊤ else N j) fun j => by dsimp only; split <;> simp).gap_pull k m
      rw [L.big_update m, fill_succ] at this
      rw [sum_range_succ]; linarith [ih (by omega)]
  simpa only [big_filled] using key _ le_rfl

theorem fault_big {κ} [Fintype κ] {o : κ → Point} {C σ} (s : IsIrregularityMeasure o C σ) (K k) : σ (g + L.up (K + k)) (L.big K k N) ≤ ∑ j ∈ range (K + 1), σ g (N j) := by
  have := h.le_sum (K := K) (k := k) (σ (g + L.up (K + k))) (σ g <| N ·) fun j _ V e => by
    linarith [(abs_le.1 (s.exact (L.isSharp K k j) g V)).2, s.le_add fun i => (e (o i)).le]
  linarith [s.top (g + L.up (K + k)), s.le_add fun i => (add_right_comm g .. ▸ (h.add (o i)).gap_top K k).le]

theorem excess_top_big_eq_sum (K k) : exc (g + L.up (K + k)) ↓⊤ ↓(L.big K k N) = ∑ j ∈ range (K + 1), exc g ↓⊤ ↓(N j) := by
  have (c : ℝ) := h.le_sum (K := K) (k := k) (c * exc (g + L.up (K + k)) ↓⊤ ↓·) (fun j => c * exc g ↓⊤ ↓(N j)) fun j _ V e => by
    rw [excess_congr_of_gap_eq_zero (g := g) gap_self (add_zero g ▸ e 0), ← (L.isSharp K k j).exc, principal_sup, ← mul_add, ← excess_sup_left₂, sup_of_le_left (down_mono le_top)]
  simp only [(gap_eq_zero.1 (h.gap_top K k)).1.eq, ← mul_sum] at this
  linarith [this 1, this (-1)]

theorem excess_bigFibre_eq_sum (K k Z) : exc (g + L.up (K + k)) ↓(L.big K k Z) ↓(L.big K k N) = ∑ j ∈ range (K + 1), exc g ↓(Z j) ↓(N j) := by
  have e g (Z N : W.Sub) : exc g ↓Z ↓N = exc g ↓⊤ ↓N - exc g ↓⊤ ↓(Z ⊔ N) := by simp only [excess_principal, top_sup_eq]; ring
  rw [e, ← big_sup, h.excess_top_big_eq_sum, (h.mono le_sup_right).excess_top_big_eq_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => (e ..).symm

theorem gap_big (z : L.Over g Z) (K k) : gap (g + L.up (K + k)) ↓(L.big K k Z) ↓(L.big K k N) = ∑ j ∈ range (K + 1), gap g ↓(Z j) ↓(N j) := by
  simp only [gap, h.excess_bigFibre_eq_sum, z.excess_bigFibre_eq_sum, sum_add_distrib]

variable (lin : ∀ j, IsLinear g (N j))
include lin

theorem isLinear (K k) : IsLinear (g + L.up (K + k)) (L.big K k N) := by
  have p : Point.Pos (Function.update g .fast (g .fast - L.f)) := fun i => by
    rw [Function.update_apply]; split; exacts [tsub_pos_of_lt h.lt, (lin 0).pos i]
  have a := (IsLinear.top (p.add (L.up k))).push (L.central W #(range (K + 1)) fun n => ∏ j ∈ range (K + 1), Steps.point (L.x W n) (L.y W n) j) rfl
  rw [big_eq]; refine .sup (.finsetSup ((lin 0).pos.add _) _ fun j => (lin j).push _ rfl) (((IsLinear.bot a.pos).sup a).cast ?_)
  obtain ⟨c, e⟩ := exists_add_of_le h.lt.le
  ext1 i; cases i <;> simp [up, e]; ring

variable [NeZero d]

theorem defect_bigFibre_le_sum (w K k) : quotientIrregularity w (g + L.up (K + k)) (L.big K k N) ≤ ∑ j ∈ range (K + 1), quotientIrregularity w g (N j) := by
  simp only [(lin _).irregularity_eq_sum_of_isLinear, (h.isLinear lin K k).irregularity_eq_sum_of_isLinear]
  rw [sum_comm (s := range _)]; refine sum_le_sum fun o _ => ?_
  rw [sum_comm, add_right_comm]; exact sum_le_sum fun _ _ => (h.add o).fault_big (isIrregularityMeasure_koszul ..) K k

theorem test_big {τ A} (b : F.Bounds w τ A) (K k) : |test τ w (g + L.up (K + k)) (⊤ : W.Sub) - test τ w (g + L.up (K + k)) (L.big K k N) -
    ∑ j ∈ range (K + 1), (test τ w g (⊤ : W.Sub) - test τ w g (N j))| ≤ F.cost w * A * (2 * ∑ j ∈ range (K + 1), quotientIrregularity w g (N j)) := by
  let U (i j : ℕ) := if j < i then ⊤ else N j
  have p := (lin 0).pos
  have ov i : L.Over g (U i) := h.mono fun j => by simp only [U]; split <;> simp
  have all i j : IsLinear g (U i j) := by simp only [U]; split; exacts [.top p, lin j]
  have long := b.long (g := g + L.up (K + k)) (K + 1) (V := (L.big K k <| U ·)) (U := N) (Z := fun _ => ⊤) (c := fun _ => g) (u := L.embed W K k)
    (fun _ _ l => L.big_mono fun j => by simp only [U]; split_ifs <;> first | omega | simp)
    fun j l => ⟨rfl, L.isSharp .., le_top, by rw [big_eq]; exact le_sup_of_le_left (le_sup_of_le (mem_range.2 l) (by simp [U])),
      (L.big_update (mem_range.2 l)).trans (congrArg _ (fill_succ N j))⟩
  have last : L.big K k (U (K + 1)) = L.big K k ⊤ := L.big_filled
  have near := b.near (g + L.up (K + k)) ⊤ (L.big K k (⊤ : ℕ → W.Sub))
  have := b.nonneg
  grw [(h.mono le_top).defect_bigFibre_le_sum fun _ => .top p, apart, sum_eq_zero (s := F.wideBox w) fun o _ => add_right_comm g o _ ▸ (h.add o).gap_top K k] at near
  simp only [irregularity_top_eq_zero p, irregularity_top_eq_zero (p.add _), Pi.top_apply, sum_const_zero, add_zero, mul_zero, abs_nonpos_iff, sub_eq_zero] at near
  rw [last, ← near, show U 0 = N from rfl] at long
  grw [long, h.defect_bigFibre_le_sum lin, two_mul]; gcongr with j m
  have e t := ((ov j).add t).gap_pull k m
  simp only [show U j j = N j from ite_eq_right j.lt_irrefl] at e
  simp only [irregularity_top_eq_zero p, apart, top_inf_eq, e, ((ov _).isLinear (all _) K k).jump, sum_const_zero, add_zero, le_rfl]

end Over

end FormsAsCovers.Summit.Products.Lat.Leg
