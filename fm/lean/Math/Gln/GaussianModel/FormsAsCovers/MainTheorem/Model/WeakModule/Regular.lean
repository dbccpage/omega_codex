import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.Submodules

noncomputable section

namespace FormsAsCovers.Summit.Weak
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Model Model.Over Matrix Set Summit.Near
open GaussianFoundations.TestsBoundedBy (even odd)
open Submodule (span)
open Free (κ pad vec FreeAmbientModule rows)
open EvenSiteBaseChange (op_smul_mulVec pad_eq span_pad value)

local notation "I" => ℕ × ℕ × ℕ

variable {P α : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {G : Degrees H} {𝕋 : EvenSiteBaseChange Y} {a b : Deg H}
  (A : Ready G 𝕋) (big : X.IsBig H)

local notation "𝐡" => Tests.Space.polar H

namespace Ready
open EvenSiteBaseChange (tendsto_monomials unit_zero seq_chart_mem_wideSec)

theorem action_const (c) : (A.action big).act a a (𝕋.base.flat.const c) = ev (ev (UltraPower.mk late c)) • A.proj a := by
  obtain ⟨k, e⟩ := mk₃_surjective (R := 𝕋.base.C) (UltraPower.mk late c)
  obtain ⟨δ⟩ : Nonempty Tiny := inferInstance
  have one q := Y.all.one (big.smul (δ.2.1 q)).nonneg
  have : ev (ev (mk₃ k)) • A.proj a = limitMatrix fun q => op (ev (ev (k q))) • A.R.act a a 1 := Matrix.ext fun i j =>
    (congrArg (· * _) ((congrArg ev (move_mk₃ ..)).trans (move_mk₃ ..))).trans ((map_mul mk₃ ..).symm.trans (congrArg mk₃ (funext fun q =>
      ((lies_ev _).apart (A.odd_one (Y.all.one_mem_sub a) i j) disjoint_halves).commute)))
  rw [← e, this]
  refine A.action_eq big (Q := 0) (x := (emb _ _ <| k ·)) ⟨δ, 1, fun q => [(1, k q)], by simp, one, fun q => by simpa using one q, Shares.zero.dvd (by simp [value])⟩
    (fun n => ⟨fun _ => {1}, by simpa using! tendsto_one (Y.variety n).toPads (late : Filter ℕ) 0, fun q => ?_⟩) .zero (const_mem_sec ..)
    (by rw [fn_const, ← e]; exact emb_mk₃ k) (add_zero _).le ((limitMatrix_mul₂ ..).symm.trans (by simp [A.R.mul_one (Y.all.one_mem_sub a)]))
    (fun g => by rw [← this, show A.proj a = 0 from A.terms.off 1 g, smul_zero]) fun _ θ p =>
      (limitMatrix_mul₂ ..).symm.trans (by simp [combine, A.R.mul_one (mem_step (u := θ • 𝐡) (Y.all.one (big.smul p).nonneg) a)])
  simpa using Submodule.smul_mem _ (op (k (n, q))) (Submodule.mem_span_singleton_self (1 : 𝕋.base.Fn))

theorem ev_central {β : I → Y.Ring} (c : ∀ q, β q ∈ Subring.center _) : ev (Y.seq β) = Y.seq β := (ev_seq β).trans (congrArg _ (funext fun q => toEven_central ⟨_, c q⟩))

theorem action_unit {n} {φ : X.E n} (l : ∀ p, a.1 p + X.val n p φ ≤ b.1 p) :
    (A.action big).act a b (fun _ => (𝕋.base.flat.variety n).unit φ) = A.seqMat a b fun _ _ => (Y.variety n).unit φ := by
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
    (steady_mem (mem Y)) l).trans <| .trans (congrArg _ (ev_central fun _ => Subring.mem_center_iff.2 fun s => funext fun _ => ((Y.variety n).commute_unit φ _).symm))
    (A.wideMat_seq big (.of_forall fun _ => Y.sec_le (fun p => le_sub_iff_add_le'.2 (l p)) (mem Y)))
  exact (mk₃_eq_iff (a := fun _ => 𝕋.base.embed (𝕋.base.change.hom ((X.chart n).x φ)))).2
    (tendsto_const_nhds.congr' (same.mono fun q e => by dsimp only; rw [e, 𝕋.embed, sub_self, norm_zero]))

theorem action_one (l : a.1 ≤ b.1) : (A.action big).act a b 1 = A.seqMat a b 1 := by
  have := A.action_unit big (a := a) (b := b) (n := 0) (φ := 0) fun p => by simpa using l p
  exact (congrArg _ (unit_zero _).symm).trans (this.trans (congrArg (fun s => A.seqMat a b fun _ => s) (unit_zero Y)))

variable (A : Ready (H := H) ⊤ 𝕋) (big : X.IsBig H) [NeZero d] {m : Deg H → ℕ} {W : ∀ a, Matrix (Fin (A.n a)) (Fin (m a)) 𝕋.base.C} (piece : IsPiece A.R.matrices (Mx.img <| W ·))
include piece

theorem right_of_piece ⦃b : Deg H⦄ (c : IsConvex b.1) (_ : (⊤ : Degrees H) b) : ∀ ε > 0, ∃ᶠ θ : ℝ in 𝓝[>] 0, Mx.rk (W (b + θ • 𝐡)) ≤ Mx.rk (W b) + ε := fun ε p => by
  let alg := algebraAlong ℚ (twice 𝕋.base.K)
  obtain ⟨χ, val⟩ := piece.exists_hilbert
  refine ((exists_small_step χ b 𝐡 p).and_eventually self_mem_nhdsWithin).mono fun θ h => ?_
  linarith [h.1, show _ = Mx.rk (W b) from val b c, show _ = Mx.rk (W (b + θ • 𝐡)) from val _ (isConvex_add c (le_of_lt h.2) rfl)]

theorem exactOn_wideMat_limitMatrix {Q} (q : X.Near H Q) {y : ℕ → Fin (d + 1) → Subring.center Y.Ring} (hy : ∀ n, Y.all.IsChart (Q n ∘ X.val n) (y n)) :
    ExactOn (fun i a b => (A.wideMat big).act a b (Y.seq fun q => y q.1 i)) fun a => Mx.img (limitMatrix fun _ => W a) := by
  obtain ⟨u, chart, val⟩ := exists_chart_eq Y H
  have old : ExactOn (fun i a b => (A.wideMat big).act a b (Y.seq fun _ => u i)) fun a => Mx.img (limitMatrix fun _ => W a) :=
    (piece.exact.map (mk₃.comp (Pi.constRingHom ..))).congr fun i a => by
      rw [coordinates, val, A.wideMat_seq big (.of_forall fun _ => mem_step (u := 𝐡) (Y.mem_of_isChart chart i) a)]; rfl
  refine have k := keeps_wide big (A := A) ⟨piece.one, piece.mem⟩ (A.right_of_piece piece); ExactOn.change (R := Rows.matrices (F := Y.wide) (A.wideMat big)) ⟨k.one, k.mem⟩ (x := fun i => ⟨_, seq_central fun q => (y q.1 i).2⟩) (y := fun i => ⟨_, seq_central fun _ => (u i).2⟩)
    (seq_chart_mem_wideSec q hy) (fun i => Free.seq_mem (g := 𝐡) (fun _ => Y.mem_of_isChart chart i) H.2) (fun j => ?_) old
  obtain ⟨b, near, e⟩ := exists_near_sum q hy (SetLike.pow_mem_graded (A := Y.all.part H) (i := 𝐡) (d + 1) (Y.mem_of_isChart chart j))
  refine ⟨fun i => Y.seq fun q => b i q.1, fun i => (mem_wideSec (nsmul_mem H.2 d)).2 ⟨_, (seq_apply _).symm, (near i).comp Summit.tendsto_stage⟩, ?_⟩
  simp only [← map_mul, ← map_sum, ← map_pow]
  rw [seq_apply, seq_apply]
  exact mk₃_eq_iff.2 ((e.comp Summit.tendsto_stage).congr fun _ => by simp)

theorem isPiece (o : ∀ a i j, Lies (range TestsBoundedBy.odd) (W a i j)) : IsPiece (A.action big).matrices fun a => Mx.img (limitMatrix fun _ => W a) := by
  have keeps : Keeps (A.action big).matrices fun a => Mx.img (limitMatrix fun _ => W a) :=
    ⟨fun c m => by dsimp only; rw [A.action_one big le_rfl]; exact proj_piece (A := A) ⟨piece.one, piece.mem⟩ c _ m, fun p q m => action_mem big (A := A) ⟨piece.one, piece.mem⟩ (A.right_of_piece piece) o p q m _⟩
  obtain ⟨x, chart, val⟩ := exists_chart_eq 𝕋.base.flat H
  obtain ⟨Q, q⟩ := X.exists_near H.2
  choose y N hy t span mem using fun n => 𝕋.exists_slow_chart (q.polytope n)
  obtain ⟨v, eq⟩ : ∃ v : _ → Subring.center 𝕋.base.flat.Ring, ∀ i, (v i).1 = fun n => twice _ (𝕋.change.hom (Y.fn (y n i))) :=
    ⟨fun i => Tests.Tower.scalar (T := 𝕋.base.flat.tower) fun n => ⟨_, map_central (twice _) (map_central 𝕋.change.hom (Subring.mem_center_iff.2
      ((UltraPower.mk_surjective late).forall.2 fun s => Commute.map (Subring.mem_center_iff.1 (y n i).2 s) Y.fn)))⟩, fun _ => rfl⟩
  have sec i : (v i).1 ∈ 𝕋.base.flat.all.sec H := eq i ▸ (Tests.Tower.mem_sec (T := 𝕋.base.flat.tower) q).2 (.of_mem (mem · i))
  have mid : ExactOn (fun i a b => (A.action big).act a b (v i)) _ := (A.exactOn_wideMat_limitMatrix big piece q hy).congr fun i a =>
    (action_eq_wide A big (x := fun q => 𝕋.change.hom (Y.fn (y q.1 i))) (β := fun q => y q.1 i) (a := a) (b := a + 𝐡) (fun n => ⟨_, t n, fun _ => span n i⟩) q (sec i)
      (congrArg 𝕋.base.flat.fn (eq i)) (.of_forall fun _ => rfl) (seq_chart_mem_wideSec q hy i) le_rfl |>.trans (congrArg _ (ev_central fun q => (y q.1 i).2))).symm
  refine ⟨keeps, (ExactOn.change keeps (x := x) (y := v) (mem_of_isChart chart) sec (fun j => ?_) mid).congr fun i a => by rw [coordinates, val]⟩
  simpa only [zero_add] using! exists_sum_chart chart (Model.Near.zero (X := X)).convex
    (𝕋.base.flat.sec_le (zero_add _).ge (SetLike.pow_mem_graded (A := 𝕋.base.flat.all.part H) (i := 𝐡) (d + 1) (sec j)))

end Ready

end FormsAsCovers.Summit.Weak
