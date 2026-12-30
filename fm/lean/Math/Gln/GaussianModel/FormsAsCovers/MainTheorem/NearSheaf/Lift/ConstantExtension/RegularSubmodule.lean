import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Lift.ConstantExtension.InvariantSubmodules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Lift.RegularRows

noncomputable section
namespace FormsAsCovers.Summit.Near.EvenSiteBaseChange
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Model Model.Over Matrix Set

local notation "I" => ℕ × ℕ × ℕ

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a b : Deg H} (𝕋 : EvenSiteBaseChange Y)
  (A : Shown M) (big : X.IsBig H)

local notation "𝐡" => Tests.Space.polar H

theorem tendsto_monomials {K E : Type} [OpField K] [AddCommGroup E] [Module ℚ E] (V : Pads K E) {Q} {s : Finset E} (ne : s.Nonempty)
    (le : ∀ φ ∈ s, ∀ G : Val E, G φ ≤ Q G) : Tendsto (fun _ : ℕ => V.x '' s) late (V.sections Q) := by
  have one {φ} (l : ∀ G : Val _, G φ ≤ Q G) : Tendsto (fun _ : ℕ => {V.x φ}) late (V.sections Q) := tendsto_const_pure.mono_right fun _ => V.x_mem_sections l
  induction ne using Finset.Nonempty.cons_induction with
  | singleton φ => rw [Finset.coe_singleton, image_singleton]; exact one (le φ (by simp))
  | cons φ s _ _ ih =>
    rw [Finset.coe_cons, image_insert_eq]; exact V.tendsto_union.comp ((one (le φ (by simp))).prodMk (ih fun ψ m => le ψ (Finset.mem_cons_of_mem m)))

theorem exists_slow_chart {n Q} (q : IsPolytope Q) : ∃ x N, Y.all.IsChart (Q ∘ X.val n) x ∧ Tendsto (fun _ : ℕ => N) late ((Y.variety n).sections Q) ∧ ∀ i,
    𝕋.change.hom (Y.fn (x i)) ∈ Submodule.span 𝕋.base.Cᵐᵒᵖ (𝕋.change.hom '' (Y.embed '' N)) ∧ twice _ (𝕋.change.hom (Y.fn (x i))) ∈ (𝕋.base.flat.variety n).𝒜 Q := by
  obtain ⟨s, t, y, p, ne, le, eq⟩ := exists_const_params (Y.variety n) q
  obtain ⟨x, c, e⟩ := exists_isChart_same_coordinates q p
  refine ⟨x, _, c, tendsto_monomials _ ne le, fun i => ?_⟩
  have : 𝕋.change.hom (Y.fn (x i)) = ∑ φ ∈ s, 𝕋.change.hom (Y.embed ((Y.variety n).x φ)) * emb _ _ (𝕋.change.j (UltraPower.diag late (t i φ).1)) := by
    rw [e, eq]
    refine (map_sum (𝕋.change.hom.comp (UltraPower.diag late)) ..).trans (Finset.sum_congr rfl fun φ _ => ?_)
    rw [← 𝕋.change.const, ← map_mul, ← ((Y.variety n).commute_unit φ _).eq]
    exact congrArg 𝕋.change.hom ((map_mul (UltraPower.diag late) ..).trans (congrArg _ (emb_mk fun _ => (t i φ).1).symm))
  rw [this, map_sum]
  refine ⟨sum_mem fun φ m => Submodule.smul_mem _ (op _) (Submodule.subset_span ⟨_, ⟨_, ⟨φ, m, rfl⟩, rfl⟩, rfl⟩), sum_mem fun φ m => ?_⟩
  rw [map_mul, show 𝕋.change.hom (Y.embed ((Y.variety n).x φ)) = _ from 𝕋.embed _]
  exact add_zero Q ▸ (𝕋.base.flat.variety n).mul_mem ((𝕋.base.flat.variety n).unit_mem (le φ m))
    ((congrArg (· ∈ _) (emb_mk₂ (F := 𝕋.base.Fn) fun _ => 𝕋.change.j _)).mp ((𝕋.base.flat.variety n).const_mem _))

theorem action_const (c) : (𝕋.action A big).act a a (𝕋.base.flat.const c) = ev (ev (UltraPower.mk late c)) • 𝕋.proj A a := by
  obtain ⟨k, e⟩ := mk₃_surjective (R := 𝕋.base.C) (UltraPower.mk late c)
  obtain ⟨δ⟩ : Nonempty Tiny := inferInstance
  have one q := Y.all.one (big.smul (δ.2.1 q)).nonneg
  have : ev (ev (mk₃ k)) • 𝕋.proj A a = limitMatrix fun q => op (ev (ev (k q))) • (𝕋.mat A).act a a 1 := Matrix.ext fun i j =>
    (congrArg (· * _) ((congrArg ev (move_mk₃ ..)).trans (move_mk₃ ..))).trans ((map_mul mk₃ ..).symm.trans (congrArg mk₃ (funext fun q =>
      ((lies_ev _).apart (𝕋.odd_one A (Y.all.one_mem_sub a) i j) disjoint_halves).commute)))
  rw [← e, this]
  refine Cleared.action_eq A big (Q := 0) (x := (emb _ _ <| k ·)) ⟨δ, 1, fun q => [(1, k q)], by simp, one, fun q => by simpa using one q, Shares.zero.dvd (by simp [value])⟩
    (fun n => ⟨fun _ => {1}, by simpa using! tendsto_one (Y.variety n).toPads (late : Filter ℕ) 0, fun q => ?_⟩) .zero (const_mem_sec ..)
    (by rw [fn_const, ← e]; exact emb_mk₃ k) (add_zero _).le ((limitMatrix_mul₂ ..).symm.trans (by simp [(𝕋.mat A).mul_one (Y.all.one_mem_sub a)])) fun θ p =>
      (limitMatrix_mul₂ ..).symm.trans (by simp [combine, (𝕋.mat A).mul_one (mem_step (u := θ • 𝐡) (Y.all.one (big.smul p).nonneg) a)])
  simpa using Submodule.smul_mem _ (op (k (n, q))) (Submodule.mem_span_singleton_self (1 : 𝕋.base.Fn))

theorem action_unit {n} {φ : X.E n} (l : ∀ p, a.1 p + X.val n p φ ≤ b.1 p) :
    (𝕋.action A big).act a b (fun _ => (𝕋.base.flat.variety n).unit φ) = 𝕋.seqMat A a b fun _ _ => (Y.variety n).unit φ := by
  have this m : ∃ ψ : X.E m, n ≤ m → (X.chart m).x ψ = (X.chart n).x φ ∧ ∀ p, X.val m p ψ = X.val n p φ := by
    by_cases l : n ≤ m
    exacts [let ⟨f, h, e⟩ := X.mono l; ⟨f φ, fun _ => ⟨(h.x φ).symm, fun p => congr($(e p) φ)⟩⟩, ⟨0, (absurd · l)⟩]
  choose ψ e using this
  have ge : ∀ᶠ m in late, n ≤ m := Nat.hyperfilter_le_atTop (eventually_ge_atTop n)
  have poly {m} (ψ : X.E m) : IsPolytope fun G : Val _ => G ψ := ⟨{ψ}, by simp, by simp⟩
  have mem (Y : X.Over) := Y.mem_of_chart (poly φ) ((Y.variety n).unit_mem fun _ => le_rfl)
  have same : ∀ᶠ q : I in tripleUltrafilter, 𝕋.change.hom (Y.embed (Y.change.hom ((X.chart q.1).x (ψ q.1)))) = 𝕋.change.hom (Y.embed (Y.change.hom ((X.chart n).x φ))) :=
    (Summit.tendsto_stage.eventually ge).mono fun q l => by rw [(e _ l).1]
  refine (action_eq_wide A big (Q := fun m G => G (ψ m)) (β := fun _ _ => (Y.variety n).unit φ)
    (x := fun q => 𝕋.change.hom (Y.embed (Y.change.hom ((X.chart q.1).x (ψ q.1)))))
    (fun m => ⟨_, tendsto_monomials (Y.variety m).toPads (Finset.singleton_nonempty (ψ m)) (by simp), fun _ => Submodule.subset_span
      (mem_image_of_mem _ (mem_image_of_mem _ (mem_image_of_mem (Y.variety m).x (Finset.mem_singleton_self (ψ m)))))⟩)
    (.of_eq (poly <| ψ ·) (ge.mono fun m l => funext (e m l).2)) (mem _) ?_ same
    (fun _ => Subring.mem_center_iff.2 fun s => funext fun _ => ((Y.variety n).commute_unit φ _).symm) (steady_mem (mem Y)) l).trans
    (𝕋.wideMat_seq A big (.of_forall fun _ => Y.sec_le (fun p => le_sub_iff_add_le'.2 (l p)) (mem Y)))
  exact (mk₃_eq_iff (a := fun _ => 𝕋.base.embed (𝕋.base.change.hom ((X.chart n).x φ)))).2
    (tendsto_const_nhds.congr' (same.mono fun q e => by dsimp only; rw [e, 𝕋.embed, sub_self, norm_zero]))

theorem unit_zero (Y : X.Over) : (fun _ => (Y.variety 0).unit 0 : Y.Ring) = 1 :=
  funext fun _ => (congrArg (UltraPower.diag late) (Y.variety 0).x.map_zero_eq_one).trans (map_one _)

theorem action_one (l : a.1 ≤ b.1) : (𝕋.action A big).act a b 1 = 𝕋.seqMat A a b 1 := by
  have := 𝕋.action_unit A big (a := a) (b := b) (n := 0) (φ := 0) fun p => by simpa using l p
  exact (congrArg _ (unit_zero _).symm).trans (this.trans (congrArg (fun s => 𝕋.seqMat A a b fun _ => s) (unit_zero Y)))

theorem seq_chart_mem_wideSec {Q} (q : X.Near H Q) {y : ℕ → Fin (d + 1) → Subring.center Y.Ring} (hy : ∀ n, Y.all.IsChart (Q n ∘ X.val n) (y n)) (i) :
    Y.seq (fun q => y q.1 i) ∈ Y.wideSec H := by
  refine (mem_wideSec H.2).2 ⟨_, (seq_apply _).symm, Y.nearby_of_weak H.2 fun δ p => ?_⟩
  filter_upwards [Summit.tendsto_stage.eventually (q.lim δ p)] with n l
  exact ⟨_, X.isConvex (q.polytope n.1), fun p => sub_le_iff_le_add'.1 (le_of_abs_le (l p)), Y.mem_of_isChart (hy n.1) i⟩

variable [NeZero d] {m : Deg H → ℕ} {W : ∀ a, Matrix (Fin (A.n a)) (Fin (m a)) 𝕋.base.C} (piece : IsPiece (𝕋.mat A) (Mx.img <| W ·))
include piece

theorem exactOn_wideMat_img_limitMatrix {Q} (q : X.Near H Q) {y : ℕ → Fin (d + 1) → Subring.center Y.Ring} (hy : ∀ n, Y.all.IsChart (Q n ∘ X.val n) (y n)) :
    ExactOn (fun i a b => (𝕋.wideMat A big).act a b (Y.seq fun q => y q.1 i)) fun a => Mx.img (limitMatrix fun _ => W a) := by
  obtain ⟨u, chart, val⟩ := exists_chart_eq Y H
  have old : ExactOn (fun i a b => (𝕋.wideMat A big).act a b (Y.seq fun _ => u i)) fun a => Mx.img (limitMatrix fun _ => W a) :=
    (piece.exact.map (mk₃.comp (Pi.constRingHom ..))).congr fun i a => by
      rw [coordinates, val, 𝕋.wideMat_seq A big (.of_forall fun _ => mem_step (u := 𝐡) (Y.mem_of_isChart chart i) a)]; rfl
  refine ExactOn.change (keeps_wide big piece) (x := fun i => ⟨_, seq_central fun q => (y q.1 i).2⟩) (y := fun i => ⟨_, seq_central fun _ => (u i).2⟩)
    (seq_chart_mem_wideSec q hy) (fun i => Free.seq_mem (g := 𝐡) (fun _ => Y.mem_of_isChart chart i) H.2) (fun j => ?_) old
  obtain ⟨b, near, e⟩ := exists_near_sum q hy (SetLike.pow_mem_graded (A := Y.all.part H) (i := 𝐡) (d + 1) (Y.mem_of_isChart chart j))
  refine ⟨fun i => Y.seq fun q => b i q.1, fun i => (mem_wideSec (nsmul_mem H.2 d)).2 ⟨_, (seq_apply _).symm, (near i).comp Summit.tendsto_stage⟩, ?_⟩
  simp only [← map_mul, ← map_sum, ← map_pow]
  rw [seq_apply, seq_apply]
  exact mk₃_eq_iff.2 ((e.comp Summit.tendsto_stage).congr fun _ => by simp)

theorem isPiece (o : ∀ a i j, Lies (range TestsBoundedBy.odd) (W a i j)) : IsPiece (𝕋.action A big) fun a => Mx.img (limitMatrix fun _ => W a) := by
  have keeps : Keeps (𝕋.action A big) fun a => Mx.img (limitMatrix fun _ => W a) :=
    ⟨fun c m => by rw [𝕋.action_one A big le_rfl]; exact proj_piece piece c _ m, fun p q m => action_mem big piece o p q m _⟩
  obtain ⟨x, chart, val⟩ := exists_chart_eq 𝕋.base.flat H
  obtain ⟨Q, q⟩ := X.exists_near H.2
  choose y N hy t span mem using fun n => 𝕋.exists_slow_chart (q.polytope n)
  obtain ⟨v, eq⟩ : ∃ v : _ → Subring.center 𝕋.base.flat.Ring, ∀ i, (v i).1 = fun n => twice _ (𝕋.change.hom (Y.fn (y n i))) :=
    ⟨fun i => Tests.Tower.scalar (T := 𝕋.base.flat.tower) fun n => ⟨_, map_central (twice _) (map_central 𝕋.change.hom (Subring.mem_center_iff.2
      ((UltraPower.mk_surjective late).forall.2 fun s => Commute.map (Subring.mem_center_iff.1 (y n i).2 s) Y.fn)))⟩, fun _ => rfl⟩
  have sec i : (v i).1 ∈ 𝕋.base.flat.all.sec H := eq i ▸ (Tests.Tower.mem_sec (T := 𝕋.base.flat.tower) q).2 (.of_mem (mem · i))
  have mid : ExactOn (fun i a b => (𝕋.action A big).act a b (v i)) _ := (𝕋.exactOn_wideMat_img_limitMatrix A big piece q hy).congr fun i a =>
    (action_eq_wide A big (x := fun q => 𝕋.change.hom (Y.fn (y q.1 i))) (β := fun q => y q.1 i) (a := a) (b := a + 𝐡) (fun n => ⟨_, t n, fun _ => span n i⟩) q (sec i)
      (congrArg 𝕋.base.flat.fn (eq i)) (.of_forall fun _ => rfl) (fun q => (y q.1 i).2) (seq_chart_mem_wideSec q hy i) le_rfl).symm
  refine ⟨keeps, (ExactOn.change keeps (x := x) (y := v) (mem_of_isChart chart) sec (fun j => ?_) mid).congr fun i a => by rw [coordinates, val]⟩
  simpa only [zero_add] using! exists_sum_chart chart (Model.Near.zero (X := X)).convex
    (𝕋.base.flat.sec_le (zero_add _).ge (SetLike.pow_mem_graded (A := 𝕋.base.flat.all.part H) (i := 𝐡) (d + 1) (sec j)))

end FormsAsCovers.Summit.Near.EvenSiteBaseChange
