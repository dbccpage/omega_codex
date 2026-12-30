import Gln.GaussianModel.SteinbergForms.Cycles.SmallGap.FreeComplexes

noncomputable section
namespace SteinbergForms.Cycle.Small
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter
open GaussianFoundations.Laurent (Op)
open SteinbergForms.Twigs (mat mat_mul mat_apply op_mul op_sum op_one op_zero op_sub op_add op_neg)
open Lin.Map (mem_image mem_preimage image_le_iff)
variable {K Ω : Lin} [Tensor K] [Complete K] [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι α β : Type} [MulAction G P] [Fintype ι] [Fintype α] [Fintype β]
  {S : Variety Ω G P} {F : S.Ground} {𝒜 : FormsOn K ι F} {A U V : Set Site} {E E' : 𝒜.Line}
set_option linter.unusedSectionVars false
variable {γ : Type} [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ] {a k : ℕ} {x v : ι × Fin 2 → ℝ} {η ε w : ℝ} {Y : Pre 𝒜 α} {X : Pre 𝒜 β} {B : 𝒜.Line}
  {z : Matrix α γ (Op K)}
open Matrix (diagonal fromBlocks)

theorem len_zero {L : α → 𝒜.Line} : 𝒜.len L (0 : Matrix β α (Op K)) = 0 := by
  have z : 𝒜.IsMap L (fun _ : β => 1) 0 := fun _ _ => zero_mem _
  simpa [← Op.rk_range] using 𝒜.len_const (c := 0) (U := .univ) z op_zero op_zero (by simp) (by simp) fun _ _ => op_zero

namespace Pre

def miss (Y : Pre 𝒜 α) (B : 𝒜.Line) (z : Matrix α γ (Op K)) (a : ℕ) (E : 𝒜.Line) : ℝ :=
  𝒜.len (Y.line · * E) (diagonal (Y.q a)) - 𝒜.len (Y.line · * E) (diagonal (Y.q (a - 1)) * Y.d a) - 𝒜.len (fun _ => B * E) (diagonal (Y.q a) * z)

def Spans (Y : Pre 𝒜 α) (B : 𝒜.Line) (z : Matrix α γ (Op K)) (U : Set Site) (a : ℕ) (x : ι × Fin 2 → ℝ) (η : ℝ) : Prop :=
  ∀ E, 𝒜.IsLine E → Disjoint U (𝒜.sites E) → 𝒜.width E = x → Y.miss B z a E ≤ η

def stop (Y : Pre 𝒜 α) (k : ℕ) : Pre 𝒜 α := { Y with d a := if a ≤ k then Y.d a else 0 }

theorem Valid.stop (y : Y.Valid U) (k) : (Y.stop k).Valid U :=
  { y with d a := by dsimp only [Pre.stop]; split; exacts [y.d a, Maps.zero]
           ker a := by dsimp only [Pre.stop]; split; exacts [y.ker a, fun _ _ => by simp]
           square a := by dsimp only [Pre.stop]; split_ifs <;> simp [y.square] }

variable [Fact 𝒜.Tied] [IsRich Ω]

theorem Valid.koszul (y : Y.Valid U) (split : Y.Split U w) (top : Y.d (a + 2) = 0) (lB : 𝒜.IsLine B) (sB : 𝒜.sites B ⊆ U) (m : Maps U (fun _ => B) Y.line z)
    (zero : diagonal (Y.q a) * Y.d (a + 1) * z = 0) (pw : 0 ≤ w) (pv : 0 ≤ v) (pη : 0 ≤ η) (pos : ∀ i s, (dim G ι + 1) * w < 𝒜.width (Y.line i) s + x s)
    (pB : ∀ s, 0 < (𝒜.width B + (x + dim G ι • v)) s) (b : ∀ k < dim G ι, Y.HomologyLe (a + 1 - (dim G ι - k)) (x + k • v) η) (span : Y.Spans B z U (a + 1) (x + dim G ι • v) η) :
    Y.Spans B z U (a + 1) (x + (dim G ι + 1) • v) ((dim G ι + 1) * 2 ^ (dim G ι + 1) * η) := by
  obtain ⟨n, p, u, o, cp, cu, dis, out⟩ := exists_parts (dim G ι)
  have big (c) (m : c ∈ insert o p) (s) : w ≤ (if c ∈ u then v else fun _ => w) s := by clear * - m dis out; rw [ite_eq_right (by grind [Finset.disjoint_left])]
  obtain ⟨E, l, e, d⟩ := 𝒜.exists_apart (x - p.card • fun _ => w) y.countable
  obtain ⟨C⟩ := nonempty_colours (𝒜 := 𝒜) (u := fun i => if i ∈ u then v else fun _ => w) (y.countable.union (𝒜.countable E)) fun _ => by dsimp; split; exacts [pv, fun _ => pw]
  have off (s) := Set.disjoint_union_left.1 (C.off_line (s := s) fun i _ => C.off i)
  have line (s) := 𝒜.isLine_mul.2 ⟨l, C.isLine_line, (off s).2⟩
  have far (s) : Disjoint U (𝒜.sites (E * C.line s)) := 𝒜.sites_mul .. ▸ d.union_right (off s).1
  have wide {t} (i : p ⊆ t) (j : t ⊆ p ∪ u) : 𝒜.width (E * C.line t) = x + (t \ p).card • v := by
    rw [𝒜.width_mul, C.width_line, ← Finset.sum_sdiff i, Finset.sum_ite_of_false (Finset.disjoint_left.1 dis), Finset.sum_ite_of_true (sdiff_le_iff.2 j : t \ p ⊆ u), e,
      Finset.sum_const, Finset.sum_const]; abel
  let High (t) := p ⊆ t ∧ t ⊆ p ∪ u ∧ dim G ι ≤ (t \ p).card
  obtain ⟨R, ⟨r, zone⟩, sub, mem⟩ := (((y.shows C split l d le_rfl fun i s => by simp [e, cp]; linarith [pos i s]).and
    (eventually_all.2 fun c => large_subset (C.countable c) (by simp))).and ((large_subset y.countable (by simp)).and
    (eventually_all.2 fun t => eventually_imp_distrib_left.2 fun h : High t => Ample.large ⟨𝒜.isLine_mul.2 ⟨lB, line t, (far t).mono_left sB⟩, by
      rw [𝒜.width_mul, wide h.1 h.2.1]; exact fun s => (pB s).trans_le (add_le_add le_rfl (add_le_add le_rfl (nsmul_le_nsmul_left pv h.2.2 s))), by simp⟩))).exists
  have form {t} (h : High t) : R.Mat (fun _ => B * (E * C.line t)) (Y.line · * E * C.line t) z := have k := ((r.q 0).source · |>.mem t)
    ⟨fun _ => mem t h, k, fun i j => ⟨mem t h, k i, by simpa only [mul_assoc] using (m.twist (fun _ => sB) (y.line · |>.2) (line t) (far t) i j).1, On.mono (m i j).2 sub⟩⟩
  have form' {t} (h : High t) := (form h).mul (Real.mat_diagonal ((r.q 0).source · |>.form t))
  obtain ⟨N, hN⟩ : ∃ N : Finset (Fin n) → Ω.Sub α, ∀ t, N t = (R.map (fun _ => B * (E * C.line t)) (Y.line · * E * C.line .univ) (diagonal (fun _ : α => C.X tᶜ) * z)).range :=
    ⟨_, fun _ => rfl⟩
  have comm {L} {f : Matrix α α (Op K)} (h : Maps U Y.line L f) (t) : f * (diagonal (fun _ : α => C.X t) * z) = diagonal (fun _ : α => C.X t) * (f * z) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]; congr 1; ext1 i j; simp [(C.commute (On.inl (h i j).2)).eq]
  have cycle {t} (h : High t) : N t ≤ C.cube R (Y.line · * E) t ⊓ (Y.δ C R E (a + 1)).preimage (Y.rels C R E a) := (hN t).trans_le <| image_le_iff.2 fun c _ => mem_preimage.2
    ⟨Colours.mem_cube.2 ⟨_, (form h).map_mul (Real.mat_diagonal ((r.q 0).source · |>.form t)) c⟩, mem_preimage.2 (mem_ker.2 (by
      simp only [δ, Colours.act]; rw [((r.d _).mat _).map_mul ((r.q _).mat _), (form' h).map_mul (((r.d _).mat _).mul ((r.q _).mat _)), comm (.mul (y.diag _) (y.d _)), zero]; simp))⟩
  have key {t} (h : High t) : exc (C.cube R (Y.line · * E) t ⊓ (Y.δ C R E (a + 1)).preimage (Y.rels C R E a)) (N t ⊔ Y.rels C R E (a + 1)) =
      R.sec.scale * Y.miss B z (a + 1) (E * C.line t) := by
    have e := r.eq t (a + 1); simp only [hom, Pre.h, δ, Colours.act, top, Real.map_zero, Lin.Map.image_zero, sup_bot_eq, mul_zero, len_zero, sub_zero] at e
    have f := (form h).mul ((r.q (a + 1)).mat t); have g := (form' h).mul ((r.q (a + 1)).mat .univ); have k := (form' h).excess_range_ker ((r.q (a + 1)).mat .univ)
    rw [comm (y.diag _)] at g k
    have back : diagonal (fun _ : α => (C.unit_X (s := tᶜ)).unit⁻¹.1) * (diagonal (fun _ : α => C.X tᶜ) * (diagonal (Y.q (a + 1)) * z)) = diagonal (Y.q (a + 1)) * z := by
      rw [← Matrix.mul_assoc]; simp
    rw [← hN, (𝒜.len_left (f.2.2 · · |>.3) (g.2.2 · · |>.3)).antisymm ((congrArg _ back).ge.trans (𝒜.len_left (g.2.2 · · |>.3) (by rw [back]; exact (f.2.2 · · |>.3))))] at k
    rw [miss, mul_sub, ← e, ← k, eq_sub_iff_add_eq]; exact (Minors.Modules.excess_add_excess₂ ..).trans (congrArg (exc · _) (sup_eq_left.2 (cycle h)))
  have s := Finset.union_sdiff_cancel_left dis; have cube : IsCube (C.cube R (Y.line · * E)) _ := IsCube.isCube_pi ((r.q 0).source · |>.isCube)
  have all : High (p ∪ u) := ⟨by simp, le_rfl, by rw [s]; omega⟩
  let X (j) := if j = a + 1 then N (p ∪ u) ⊔ Y.rels C R E j else Y.rels C R E j
  have le (j) : Y.rels C R E j ≤ X j := by unfold X; split <;> simp
  have hX (t) : hom (Y.δ C R E) (C.cube R (Y.line · * E) t) X (a + 1) =
      exc (C.cube R (Y.line · * E) t ⊓ (Y.δ C R E (a + 1)).preimage (Y.rels C R E a)) (N (p ∪ u) ⊔ Y.rels C R E (a + 1)) := by simp [hom, X, δ, Colours.act, top]
  have main := hom_le_of_onto (d := Y.δ C R E) (X := X) (a := a + 1) (P := p) (o := o) cube.mono (fun s => ⟨(r.acts s).top, fun {j c} m => le _ (by
      unfold X at m; split at m; swap; exact (r.acts s).rel m
      subst j; exact mem_preimage.1 (sup_le ((cycle all).trans inf_le_right) (fun _ m => mem_preimage.2 ((r.acts s).rel (a := a + 1) m)) m)), fun m => le _ ((r.acts s).square m)⟩)
    (fun j i => by rw [show X j = _ from ite_eq_right (by omega)]; exact r.injects (by omega) big j) (r.zero · |>.trans (le 0)) all.1 out
    (cube.onto Finset.sdiff_subset (by rw [s]; omega)) (mul_nonneg R.sec.scale_pos.le pη) fun t i j k e => by
      have e' := e; rw [Finset.card_union_of_disjoint dis] at e; have := Finset.card_sdiff_add_card_eq_card i
      obtain rfl | n := k.eq_zero_or_pos; swap
      · obtain rfl : k = dim G ι - (t \ p).card := by omega
        rw [hom, show X (a + 1 - _) = _ from ite_eq_right (by omega), show X (a + 1 - _ - 1) = _ from ite_eq_right (by omega)]
        exact (r.eq ..).trans_le (mul_le_mul_of_nonneg_left (b _ (by omega) y (line t) (far t) (wide i j.1)) R.sec.scale_pos.le)
      have h : High t := ⟨i, j.1, by omega⟩
      refine (hX t).trans_le ((excess_mono₃ le_rfl (sup_le_sup_right ?_ _)).trans ((key h).trans_le
        (mul_le_mul_of_nonneg_left (span _ (line t) (far t) (by rw [wide i j.1]; congr; omega)) R.sec.scale_pos.le)))
      obtain ⟨c, k, e⟩ := Finset.exists_eq_insert_iff.2 ⟨j.1, by omega⟩; rw [← e] at all ⊢
      have apart : Disjoint (C.zone c) (𝒜.sites (B * (E * C.line t))) := by
        rw [𝒜.sites_mul, 𝒜.sites_mul]; sites [C.off c, C.off_line (s := t) fun i m => C.disjoint (ne_of_mem_of_not_mem m k).symm]
      have step := Real.mat_diagonal fun _ : γ => Real.Form.mk (x := C.x c) (mem _ h) (mem _ all) (by
        simpa only [one_mul, Colours.line, Finset.prod_insert k, mul_left_comm (C.L c)] using twist_mem (C.mem c) (R.isLine _ (mem _ h))
          (apart.mono_left (by simpa [𝒜.sites_one] using C.sites c)) (On.mono (C.on c) apart.subset_compl_right)) (On.mono (C.on c) (zone c))
      rw [hN, hN]; refine image_le_iff.2 fun v _ => mem_preimage.2 (mem_image.2 ⟨_, trivial, (step.map_mul (form' all) v).trans ?_⟩)
      congr 2; ext1 i j; simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, C.X_compl k, mul_assoc]
      rw [(Twigs.commute (On.inl (m i j).2) (On.mono (C.on c) (C.off c).subset_compl_left)).eq]
  rw [hX, key all, s, cu] at main; push_cast at main
  intro L k i j; have e := j.trans (by rw [wide all.1 le_rfl, s, cu] : _ = 𝒜.width (E * C.line (p ∪ u)))
  have t {γ} [Fintype γ] [DecidableEq γ] {M : γ → _} {f} (h : Maps U M Y.line' f) (o) := len_twist h.isMap y.countable o (y.line' · |>.2) (h · · |>.2) k (line _) i (far _) e
  rw [miss, t (y.diag _) y.line, t (.mul (y.diag _) (y.d _)) y.line, t (.mul (y.diag _) m) fun _ => ⟨lB, sB⟩]; rw [miss] at main
  exact le_of_mul_le_mul_left (by linarith) R.sec.scale_pos

theorem Valid.spread (y : Y.Valid U) (split : Y.Split U w) (lB : 𝒜.IsLine B) (sB : 𝒜.sites B ⊆ U) (m : Maps U (fun _ => B) Y.line z)
    (zero : diagonal (Y.q a) * Y.d (a + 1) * z = 0) (pw : 0 ≤ w) (pv : ∀ s, v s ∈ Set.Icc 0 1) (pη : 0 ≤ η) {t R : ℝ} (pos : ∀ i s, 0 < 𝒜.width (Y.line i) s + t)
    (pB : ∀ s, 0 < 𝒜.width B s + (t + (dim G ι + 1) * (w + 1))) (b : ∀ j ≤ a, ∀ x, (∀ s, x s ∈ Set.Icc t R) → Y.HomologyLe j x η)
    (span : Y.Spans B z U (a + 1) (fun _ => t + (dim G ι + 1) * (w + 1)) η) (n : ℕ) (le : ∀ s, t + (dim G ι + 1) * (w + 1) + n * v s ≤ R) :
    Y.Spans B z U (a + 1) ((fun _ => t + (dim G ι + 1) * (w + 1)) + n • v) (((dim G ι + 1) * 2 ^ (dim G ι + 1)) ^ n * η) := by
  have one : (1 : ℝ) ≤ (dim G ι + 1) * 2 ^ (dim G ι + 1) := one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ one_le_two)
  have p (n : ℕ) (s) : 0 ≤ n * v s ∧ n * v s ≤ n := ⟨mul_nonneg n.cast_nonneg (pv s).1, mul_le_of_le_one_right n.cast_nonneg (pv s).2⟩
  have same : (Y.stop (a + 1)).Spans B z U (a + 1) = Y.Spans B z U (a + 1) := by unfold Spans; simp only [miss, Pre.stop, le_rfl, ite_true]
  induction n with
  | zero => simpa using span
  | succ n step =>
    push_cast at le; rw [← same] at step ⊢
    convert (y.stop (a + 1)).koszul (a := a) (v := v) (x := (fun _ => t + (dim G ι + 1) * (w + 1)) + n • v - dim G ι • v) (η := ((dim G ι + 1) * 2 ^ (dim G ι + 1)) ^ n * η) split
      (ite_eq_right (by omega)) lB sB m (by simpa [Pre.stop]) pw (pv · |>.1) (by positivity) (fun i s => ?_) (fun s => ?_) (fun r i => ?_)
      (by rw [sub_add_cancel]; exact step fun s => by linarith [le s, (pv s).1]) using 1
    · simp only [succ_nsmul]; abel
    · ring
    · simp [Pre.stop]; linarith [pos i s, p n s, p (dim G ι) s]
    · simp; linarith [pB s, p n s]
    obtain ⟨E, l, e, d⟩ := 𝒜.exists_apart ((fun _ => t + (dim G ι + 1) * (w + 1)) + n • v - dim G ι • v + r • v) y.countable
    refine e ▸ ((y.stop _).le l d).mono (le_of_eq_of_le ?_ ((b (a + 1 - (dim G ι - r)) (by omega) _ (fun s => ?_) y l d e).trans (le_mul_of_one_le_left pη (one_le_pow₀ one))))
    · simp only [Pre.h, Pre.stop]; rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    simp; constructor <;> linarith [p n s, p r s, p (dim G ι) s, le s, (pv s).1, mul_nonneg (dim G ι).cast_nonneg pw, mul_le_mul_of_nonneg_right (Nat.cast_le.2 i.le) (pv s).1]

def attach (X : Pre 𝒜 β) (B : 𝒜.Line) (z : Matrix β γ (Op K)) (k : ℕ) : Pre 𝒜 (β ⊕ γ) :=
  ⟨Sum.elim X.line fun _ => B, Sum.elim X.line' fun _ => B, fun a => Sum.elim (X.q a) fun _ => if a = k + 1 then 1 else 0, fun a => fromBlocks (X.d a) (-z) 0 0⟩

theorem IsMap.attach {f} {u : Matrix β γ (Op K)} (h : Y.IsMap X f U) (x : (X.attach B u k).Valid U) (m : Maps U (fun _ => B) Y.line z)
    (e : ∀ a, diagonal (Y.q (a - 1)) * (Y.d a * if a = k + 1 then z else 0) + diagonal (Y.q (a - 1)) * (f (a - 1) * u) = 0) :
    Y.IsMap (X.attach B u k) (fun a => (f a).fromCols (if a = k + 1 then z else 0)) U := by
  refine ⟨h.target, x, fun a i => Sum.forall.2 ⟨h.maps a i, fun j => ?_⟩, fun a => ker_fromCols (h.ker a) ?_, fun a => ?_⟩
  · split; exacts [m i j, ⟨zero_mem _, op_zero⟩]
  · obtain rfl | n := eq_or_ne a (k + 1); exacts [.inl fun _ => ite_eq_left rfl, .inr (ite_eq_right n)]
  simp only [Pre.attach, Matrix.fromCols_mul_fromBlocks, Matrix.mul_fromCols, Matrix.mul_zero, add_zero, h.comm, Matrix.mul_neg, eq_neg_of_add_eq_zero_left (e a)]

theorem IsMap.le_attach {f} {u u' : Matrix β γ (Op K)} (h : Y.IsMap X f U) (e : diagonal (X.q k) * u = diagonal (X.q k) * u') {Z}
    (eq : Z = Y.cone (X.attach B u k) fun a => (f a).fromCols (if a = k + 1 then z else 0)) (y : Z.Valid U) :
    ((Y.cone X f).Spans B (z.fromRows u') U (k + 1) x η → Z.HomologyLe (k + 1) x η) ∧ ∀ a ≤ k, (Y.cone X f).HomologyLe a x η → Z.HomologyLe a x η := by
  obtain ⟨E, i, rfl, d⟩ := 𝒜.exists_apart x y.countable
  have key {a} (l : a ≤ k + 1) {δ} [Fintype δ] := y.h_le (γ := δ) (a := a) (Y := Y.cone X f) i d (e := Sum.map id .inl) (Function.injective_id.sumMap Sum.inl_injective)
    (by simp [eq, Pre.attach]; omega) (by
      subst eq; unfold Pre.cone; congr 1; exacts [funext (Sum.forall.2 ⟨fun _ => rfl, fun _ => rfl⟩),
        funext (Sum.forall.2 ⟨fun _ => rfl, fun _ => rfl⟩), funext₂ fun _ => Sum.forall.2 ⟨fun _ => rfl, fun _ => rfl⟩, funext₃ (by rintro _ (_ | _) (_ | _) <;> rfl)])
  refine ⟨fun s => (y.le i d).mono ((key le_rfl fun j : γ => .inr (.inr j)).trans (le_of_eq_of_le (congrArg _ ?_) (s E i d rfl))),
    fun a l s => (y.le i d).mono ((key (by omega) (Sum.map id .inl)).trans (le_of_eq_of_le (congrArg _ ?_) (s h.cone i d rfl)))⟩ <;> subst eq
  · refine congrArg _ (Matrix.ext (Sum.forall.2 ⟨by simp, fun i j => ?_⟩)); simpa [Pre.attach] using congr($e i j)
  · exact congrArg₂ _ (funext (Sum.forall.2 ⟨fun _ => rfl, fun _ => rfl⟩)) (congrArg _ (Matrix.ext (by rintro (_ | _) (_ | _) <;> rfl)))

theorem _root_.SteinbergForms.Cycle.Small.exists_view {C : Round.Cx 𝒜.bundles} {u : Matrix C.ι γ (Op K)} (neg : ∀ i, C.deg i < 0) (b : 𝒜.IsLine B) (m : Maps U (fun _ => B) (view C).line u)
    (d : (view C).d 0 * u = 0) (g : ∀ i j, u i j ≠ 0 → C.deg i = -k) {p : ∀ (α : Type) [Fintype α] [DecidableEq α], Pre 𝒜 α → Prop}
    (h : ∀ V, ((view C).attach B u k).Valid V → p _ ((view C).attach B u k)) : ∃ C' : Round.Cx 𝒜.bundles, (∀ i, C'.deg i < 0) ∧ p _ (view C') := by
  let C' : Round.Cx 𝒜.bundles := ⟨C.ι ⊕ γ, Sum.elim C.line fun _ => B, Sum.elim C.deg fun _ => -(k + 1 : ℕ), (fromBlocks ((view C).d 0) (-u) 0 0 : Matrix _ _ (Op K)),
    Sum.forall.2 ⟨C.one_mem, fun _ => 𝒜.one_mem_iff.2 b⟩, by
      rintro (i | i) (j | j); exacts [C.d_mem i j, ⟨(m.neg i j).1, fun (n : -u i j ≠ 0) => by simp [g i j (neg_ne_zero.1 n)]⟩, zero_mem _, zero_mem _],
    show (fromBlocks ((view C).d 0) (-u) 0 0 * fromBlocks ((view C).d 0) (-u) 0 0 : Matrix _ _ (Op K)) = 0 by
      rw [Matrix.fromBlocks_multiply, Matrix.mul_neg, d, show (view C).d 0 * (view C).d 0 = 0 from C.square]; simp⟩
  have neg' : ∀ i, C'.deg i < 0 := Sum.forall.2 ⟨neg, fun _ => show -((k + 1 : ℕ) : ℤ) < 0 by omega⟩
  have e : view C' = (view C).attach B u k := congrArg (Pre.mk _ _ · _) (funext₂ fun a => Sum.forall.2 ⟨fun _ => rfl,
    fun _ => if_congr (show -((k + 1 : ℕ) : ℤ) = -a ↔ _ by omega) rfl rfl⟩)
  exact ⟨C', neg', have ⟨V, v⟩ := exists_valid neg'; e ▸ h V (e ▸ v)⟩

set_option maxHeartbeats 600000 in
theorem Valid.exists_free (y : Y.Valid U) (split : Y.Split U w) (pw : 0 ≤ w) {t : ℝ} (pos : ∀ i s, 0 < 𝒜.width (Y.line i) s + t) (R : ℝ) (k : ℕ) (p : 0 < ε) :
    letI t := t + k * ((dim G ι + 1) * (w + 1)); ∃ C : Round.Cx 𝒜.bundles, (∀ i, C.deg i < 0) ∧ ∃ f, ∃ V ⊇ U, Y.IsMap (view C) f V ∧
      (∀ i s, 0 < 𝒜.width ((view C).line i) s + t) ∧ ∀ a ≤ k, ∀ x, (∀ s, x s ∈ Set.Icc t R) → (Y.cone (view C) f).HomologyLe a x ε := by
  induction k generalizing ε with
  | zero =>
    let C : Round.Cx 𝒜.bundles := ⟨Empty, nofun, nofun, 0, nofun, nofun, by simp⟩
    obtain ⟨V, v⟩ := exists_valid (C := C) nofun; have c := y.countable.union v.countable
    have h : Y.IsMap (view C) 0 _ := ⟨y.mono c Set.subset_union_left, v.mono c Set.subset_union_right, fun _ => .zero, fun _ _ _ => by simp, by simp⟩
    exact ⟨C, nofun, 0, _, Set.subset_union_left, h, nofun, fun a l x m => Nat.le_zero.1 l ▸ (h.cone.le_zero
      (Sum.forall.2 ⟨fun i s => (pos i s).trans_le (by simpa using (m s).1), nofun⟩)).mono p.le⟩
  | succ k ind =>
  rw [Nat.cast_succ, add_one_mul (k : ℝ), ← add_assoc]
  replace pos (i s) := (pos i s).trans_le (add_le_add le_rfl (le_add_of_nonneg_right (show 0 ≤ k * ((dim G ι + 1) * (w + 1)) by positivity)))
  generalize t + k * ((dim G ι + 1) * (w + 1)) = t at pos ind
  obtain ⟨n, big⟩ := exists_nat_gt (max 0 (R - t)); rw [max_lt_iff] at big
  have one : (1 : ℝ) ≤ (dim G ι + 1) * 2 ^ (dim G ι + 1) := one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ one_le_two)
  obtain ⟨δ, pδ, small⟩ := exists_pos_mul_lt p (((dim G ι + 1) * 2 ^ (dim G ι + 1)) ^ n)
  obtain ⟨C, neg, f, V, sub, h, wide, le⟩ := ind pδ
  have step : (0 : ℝ) ≤ (dim G ι + 1) * (w + 1) := by positivity
  have all : ∀ i s, 0 < 𝒜.width ((Y.cone (view C) f).line i) s + t := Sum.forall.2 ⟨pos, wide⟩
  obtain ⟨r, B, z, W, b, pB, c, m, zero, span⟩ := h.cone.exists_cycles (x := fun _ => t + (dim G ι + 1) * (w + 1)) (fun i s => by linarith [all i s]) pδ (k + 1)
  obtain ⟨z, u, rfl⟩ : ∃ p q, z = Matrix.fromRows p q := ⟨_, _, z.fromRows_toRows.symm⟩
  have e := zero
  simp only [Nat.add_sub_cancel, cone_q, cone_d, ← Matrix.fromBlocks_diagonal, Matrix.fromBlocks_multiply, Matrix.fromBlocks_mul_fromRows, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, zero_add, ← Matrix.fromRows_zero, Matrix.fromRows_ext_iff, Matrix.mul_neg, Matrix.neg_mul, neg_eq_zero, neg_zero] at e
  have idem : diagonal ((view C).q k) * (diagonal ((view C).q k) * u) = diagonal ((view C).q k) * u := by ext1; simp +contextual
  refine exists_view (k := k) (u := diagonal ((view C).q k) * u) (p := fun _ _ _ X => ∃ f, ∃ V ⊇ U, Y.IsMap X f V ∧
      (∀ i s, 0 < 𝒜.width (X.line i) s + (t + (dim G ι + 1) * (w + 1))) ∧ ∀ a ≤ k + 1, ∀ x, (∀ s, x s ∈ Set.Icc (t + (dim G ι + 1) * (w + 1)) R) → (Y.cone X f).HomologyLe a x ε) neg b
    ((Maps.mono (h.source.diag k) Set.subset_union_left).mul (Maps.mono (fun i => m (.inr i)) Set.subset_union_right)) ?_ (by simp +contextual) fun A x => ?_
  · obtain _ | k := k; simp only [view_zero neg, Matrix.diagonal_zero', Matrix.zero_mul, Matrix.mul_zero]
    rw [← Matrix.mul_assoc, ← view_mul]; exact e.2
  replace c := (h.target.countable.union c).union (x.countable.union (𝒜.countable B))
  obtain ⟨⟨iV, iW⟩, iA, iB⟩ := (Set.union_subset_iff.1 (subset_refl (V ∪ W ∪ (A ∪ 𝒜.sites B)))).imp Set.union_subset_iff.1 Set.union_subset_iff.1
  replace h := h.mono c iV; replace m := m.mono iW
  have h' := h.attach (z := z) (x.mono c iA) (m <| .inl ·) fun a => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc _ (f _)]; split
    · subst a; rw [← e.1]; exact congrArg _ (sub_eq_zero.1 ((Matrix.mul_sub ..).symm.trans (mul_eq_zero_of_ker (h.ker k) (by rw [Matrix.mul_sub, idem, sub_self]))))
    · rw [Matrix.mul_zero, zero_add]; exact mul_eq_zero_of_ker (h.ker _) (by ext1 i; have := neg i; simp; omega)
  refine ⟨_, _, sub.trans iV, h', Sum.forall.2 ⟨fun i s => (wide i s).trans_le (add_le_add le_rfl (by linarith)), fun _ => pB⟩, fun a l x i => ?_⟩
  obtain l | rfl := Nat.le_succ_iff.1 l
  · exact ((h.le_attach idem rfl h'.cone).2 a l (le a l x fun s => ⟨by linarith [(i s).1], (i s).2⟩)).mono ((le_mul_of_one_le_left pδ.le (one_le_pow₀ one)).trans small.le)
  obtain ⟨v, rfl⟩ : ∃ v, (fun _ => t + (dim G ι + 1) * (w + 1)) + n • v = x := ⟨fun s => (x s - (t + (dim G ι + 1) * (w + 1))) / n, by ext; simp [mul_div_cancel₀ _ big.1.ne']⟩
  simp only [Pi.add_apply, Pi.smul_apply, Set.mem_Icc] at i; simp only [nsmul_eq_mul] at i
  exact ((h.le_attach idem rfl h'.cone).1 (h.cone.spread (a := k) (v := v) ((split.mono c (sub.trans iV)).cone (split_view c)) b iB m zero pw (fun s => by clear * - i big step; constructor <;> nlinarith [i s]) pδ.le
    all pB le (fun E l d => span E l (d.mono_left iW)) n (i · |>.2))).mono small.le

end Pre
end SteinbergForms.Cycle.Small
