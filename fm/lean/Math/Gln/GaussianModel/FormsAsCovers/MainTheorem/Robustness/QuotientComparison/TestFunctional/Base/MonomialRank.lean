import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.TestFunctional.Base.ConvexDegrees
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Product.ScalarRelations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FixedFunctions.ScalarJets

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Inner
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over Matrix MulOpposite
open GaussianFoundations.TestsBoundedBy (even odd spare)
open Weak (ample isConvex_of_ample)
open Products.Lat (unit unit_mem)
local notation "I" => ℕ × ℕ × ℕ
local notation "Cvx" => Grand.Limit.IsConvex
local infixl:70 " ⬝ " => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {B : Ground} {P κ : Type} [Limit.Divisors P] [Fintype κ] {d r n₀ : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {a b Q : Deg H} (R : Inner Y H A)
  (h : B.SplitsAt tripleUltrafilter) (c : B.Cell tripleUltrafilter) (m : ℕ)
local notation "𝐡" => Tests.Space.polar H
local notation "𝐊" => Op (Values.L (Ground.Cell.Λ c m))

theorem _root_.FormsAsCovers.Summit.Prime.exists_ratios {φ : X.E n₀} {u : Y.flat.Fn} (k : IsUnit u) (mem : u ∈ Y.wideSec (X.val n₀ · φ)) :
    (∃ v ∈ Y.wideSec 0, v * u = Y.steady (unit Y φ) ∧ u * v = Y.steady (unit Y φ)) ∧ ∃ v ∈ Y.wideSec 0, v * Y.steady (unit Y φ) = u := by
  obtain ⟨u, rfl⟩ := k
  have x (φ : X.E n₀) := steady_mem (unit_mem Y (φ := φ) fun _ => le_rfl)
  exact ⟨⟨_, wideSec_mono (fun _ => by simp) (Y.wide.mul (x φ) (Yoneda.inv_mem_wideSec mem)), u.inv_mul_cancel_right _,
    (congrArg _ (Subring.mem_center_iff.1 (steadyCenter (unit Y φ)).2 _).symm).trans (u.mul_inv_cancel_left _)⟩,
    _, wideSec_mono (fun _ => by simp) (Y.wide.mul mem (x (-φ))), by rw [mul_assoc, ← _root_.map_mul, ← Subring.coe_mul, ← Products.Lat.unit_add]; simp⟩

def IsScalar (w : Y.flat.Fn) : Prop := ∃ x : UltraPower B.E tripleUltrafilter, Lies B.rowsᶜ x ∧ ∀ ⦃a b : Deg H⦄ ⦃s t⦄, Cvx (b - a).1 → Joins a b s → Joins a b t → Y.seq s * w = Y.seq t →
  op x • (R.act a b s).map A.ι = (R.act a b t).map A.ι

variable {R}
include h

theorem IsThick.exists_wide (thick : R.IsThick) (big : X.IsBig H) (size : ∀ {a : Deg H}, Cvx a.1 → Mx.rk (R.on c m a a 1) = Mx.rk (R.act a a 1)) :
    ∃ W : Weak.Rows 𝐊 (ample H) R.n Y.wideSec, (∀ {a b s}, ample H a → ample H b → Joins a b s → W.act a b (Y.seq s) = R.on c m a b s) ∧
      ∀ {b k} {y : Matrix _ (Fin k) 𝐊}, ample H b → W.act b b 1 ⬝ y = y →
        (∀ θ > (0 : ℝ), ∃ σ ∈ Weak.terms Y ↑(b + θ • 𝐡 - b), IsUnit (Y.seq σ) ∧ W.act b (b + θ • 𝐡) (Y.seq σ) ⬝ y = 0) → y = 0 := by
  have j {a b s} (p : ample H a) (q : ample H b) (k : s ∈ Weak.terms Y ↑(b - a)) : Joins a b s := ⟨isConvex_of_ample p, isConvex_of_ample q, k⟩
  obtain ⟨Z, eq⟩ := Weak.Rows.exists_of (G := ample H) (sec := Weak.terms Y) (fun a _ => Y.all.one_mem_sub a) (fun a b s x => x = R.on c m a b s) (fun _ _ _ => ⟨_, rfl⟩)
    (by rintro _ _ _ _ _ _ _ p q k l rfl rfl rfl; exact R.on_add h c m (j p q k) (j p q l))
    (by rintro _ _ _ _ _ _ _ p q o k l rfl rfl; exact ⟨Weak.exact_mul k l, fun _ e => e ▸ R.on_mul h c m (j p q k) (j q o l)⟩)
  have key {a b : Deg H} {s} {ε : ℝ} (p : ample H a) (q : ample H b) (k : s ∈ Weak.terms Y ↑(b - a))
      (l : Joins a b s → Mx.rk (R.act a a 1) + Mx.rk (R.act b b 1) - 2 * Mx.rk (R.on c m a b s) ≤ ε) : Z.dim a ≤ Mx.rk (Z.act a b s) + ε ∧ Z.dim b ≤ Mx.rk (Z.act a b s) + ε := by
    replace l := l (j p q k)
    rw [← size (j p q k).1, ← size (j p q k).2, ← eq p q k, ← eq p p (Z.one a), ← eq q q (Z.one b), ← Weak.Rows.dim, ← Weak.Rows.dim] at l
    constructor <;> linarith only [l, Z.rk_le_left k, Z.rk_le_right k]
  have firm : Z.IsThick := by
    refine ⟨fun {a b s} k z => ?_, fun {a ε} p z => ?_, fun {a ε} p z => ?_⟩
    · by_cases g : ample H a ∧ ample H b
      · rw [eq g.1 g.2 k, on, R.null (j g.1 g.2 k) z]; exact Matrix.ext fun _ _ => (congrArg (c.loc m) (map_zero A.ι)).trans (h.loc c m).map_zero
      exact Z.off _ g
    · obtain ⟨θ, o, l⟩ := (eventually_mem_nhdsWithin.and (thick c a ε z)).exists
      exact ⟨θ, o, fun s k u => (key p ((ample H).up p o) (by rwa [add_sub_cancel_left]) (l m _ _ s (.inl rfl) rfl · u)).1⟩
    obtain ⟨θ, o, q, l⟩ := (eventually_mem_nhdsWithin.and (((ample H).down p).and (thick c a ε z))).exists
    exact ⟨θ, o, fun s k u => (key q p (by rwa [Over.lower, sub_sub_cancel]) (l m _ _ s (.inr rfl) (sub_add_cancel ..).symm · u)).2⟩
  obtain ⟨W, seq⟩ := firm.exists_wide big
  refine ⟨W, fun p q k => (seq k.mem).trans (eq p q k.mem), fun {b _ y} q fix k => firm.eq q ?_ (Matrix.mul_zero _) fun θ o => ?_⟩
  · rwa [← seq (Z.one b), _root_.map_one]
  obtain ⟨σ, mem, u, z⟩ := k θ o
  exact ⟨σ, mem, u, by rwa [Matrix.mul_zero, ← seq mem]⟩

set_option maxHeartbeats 600000 in
theorem rk_share {x : κ → Subring.center Y.Ring} (j : ∀ k, Joins a b fun _ : I => (x k).1) {e : B.seqs I} (idem : B.generic tripleUltrafilter (e * e) = B.generic tripleUltrafilter e)
    (off : Lies B.rowsᶜ e.1) : Mx.rk (c.ρ m e • stack fun k => R.on c m a b fun _ => x k) ≤ ‖B.generic tripleUltrafilter e‖ * Mx.rk (stack fun k => R.on c m a b fun _ => x k) ∧
      ∀ k p q, Commute (c.ρ m e) (R.on c m a b (fun _ => x k) p q) := by
  have few : B.rows.Countable := B.countable.mono Set.subset_union_left
  have lies k p q : Lies B.rows (A.ι (R.act a b (fun _ => x k) p q)) :=
    A.ι.lies_iff.2 (((R.lies (S := ∅) (j k) (.of_fixed fun g => funext fun _ => central_fixed g (x k))).mono (by simp)).of fun _ e => congrFun₂ e p q)
  have comm {e : B.seqs I} (off : Lies B.rowsᶜ e.1) k p q : Commute (c.ρ m e) (R.on c m a b (fun _ => x k) p q) := by
    have key (x y : h.ring) (k : Commute x.1 y.1) : Commute (c.loc m x.1) (c.loc m y.1) := (show Commute x y from Subtype.ext k).map (h.loc c m)
    rw [← h.loc_mk]
    exact key ⟨_, h.mem_ring.2 (h.isLocal e)⟩ ⟨_, h.mem_ring.2 (R.isLocal (j k) p q)⟩ (Apart.commute ⟨_, lies k p q, UltraPower.lies_mk tripleUltrafilter off.apply⟩).symm
  exact ⟨h.rk_smul_idem c m few (lies_pi.2 fun p => lies_pi.2 fun q => Weak.lies_of_spare few fun g f =>
    ((R.isLocal (j p.1) p.2 q).loc_smul g).symm.trans (congrArg _ ((lies p.1 p.2 q).fixed f)))
    (fun e off => ⟨diagonal fun _ => c.ρ m e, Matrix.ext fun p q => by rw [mul_diagonal]; exact comm off p.1 p.2 q⟩) idem off, comm off⟩

omit h in
theorem exists_scalar {u : κ → Y.flat.Fn} (k : ∀ j, R.IsScalar (u j)) (E : Y.K) (t : κ → Y.K) : ∃ x : UltraPower B.E tripleUltrafilter, Lies B.rowsᶜ x ∧ ‖x‖ ≤ ‖E‖ ∧
    ∀ ⦃a b : Deg H⦄ ⦃s⦄ ⦃γ : κ → _⦄, Cvx (b - a).1 → Joins a b s → (∀ j, Joins a b (γ j) ∧ Y.seq s * (Y.steady (Y.const fun _ => UltraPower.diag late (E * t j)) * u j) = Y.seq (γ j)) →
      op x • (R.act a b s).map A.ι = (R.act a b (∑ j, γ j)).map A.ι := by
  choose x off eq using k
  let φ : Y.K →+* Y.flat.C := (mk₃.comp (Pi.constRingHom ..)).comp ((UltraPower.diag late).toRingHom.comp (UltraPower.diag late).toRingHom)
  let ψ : Y.K →+* UltraPower B.E tripleUltrafilter := ((A.ι.comp R.κ).comp R.j).toRingHom.comp ((moveHom R.site).comp φ)
  refine ⟨∑ j, ψ (E * t j) * x j, (lying _ B.rowsᶜ).sum_mem fun j _ => (lying _ B.rowsᶜ).mul_mem (show ψ (E * t j) ∈ lying _ B.rowsᶜ from ((A.ι.comp R.κ).comp R.j).lies_iff.2
    ((lies_move R.site (Nominal.lies _)).mono (by simp [R.range_site]))) (off j), ?_, fun a b s γ cv js k => ?_⟩
  · simp only [ψ.map_mul, mul_assoc, ← Finset.mul_sum]; exact (Laurent.rank_mul_le_left ..).trans (norm_hom ψ E).le
  rw [R.act_sum js.1 js.2 (k · |>.1)]
  refine Matrix.ext fun p q => ?_
  simp only [Matrix.smul_apply, map_apply, op_smul_eq_mul, Finset.mul_sum, Matrix.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have jc : Joins a a fun _ : I => Y.const fun _ => UltraPower.diag late (E * t j) := ⟨js.1, js.1, fun _ => const_mem_sub ..⟩
  refine .trans ?_ (congrFun₂ (eq j cv (js.mul jc) (k j).1 (by rw [_root_.map_mul, mul_assoc]; exact (k j).2)) p q)
  obtain ⟨U, one, apart⟩ := R.exists_one js.1
  have const : R.act a a (fun _ : I => Y.const fun _ => UltraPower.diag late (E * t j)) = op (R.κ (R.j (QuaternionForms.move R.site (φ (E * t j))))) • R.act a a 1 :=
    (R.const (fun _ _ => UltraPower.diag late (E * t j)) js.1).trans (one ▸ Matrix.ext fun p q => ((apart (φ (E * t j))).symm.of fun _ e => congrFun₂ e p q).commute.symm.map R.κ)
  rw [← R.mul jc js, const, Matrix.mul_smul, R.mul (.one js.1) js, mul_one, ← mul_assoc]
  exact congrArg (· * x j) (_root_.map_mul A.ι ..).symm

set_option maxHeartbeats 1600000 in
theorem IsThick.rk_row_le (thick : R.IsThick) (big : X.IsBig H) (size : ∀ {a : Deg H}, Cvx a.1 → Mx.rk (R.on c m a a 1) = Mx.rk (R.act a a 1))
    {φ : Fin (r + 1) → X.E n₀} (le : ∀ j p, X.val n₀ p (φ j) ≤ Q.1 p) (cv : Cvx Q.1) (pos : 0 ≤ Q.1) (p : ample H a)
    (base : ∀ j, ∃ u ∈ Y.wideSec (X.val n₀ · (φ j)), IsUnit u ∧ R.IsScalar u) (t : _ → Matrix (Fin (R.n a)) κ 𝐊) :
    Mx.rk (∑ j, R.on c m a (a + Q) (fun _ => unit Y (φ j)) ⬝ t j) ≤ Mx.rk (stack fun j => R.on c m a (a + Q) fun _ => unit Y (φ j)) := by
  obtain ⟨W, seq, faithful⟩ := thick.exists_wide h c m big size
  choose u mem isUnit scalar using base
  choose v mv _ uv using fun j => (exists_ratios (isUnit j) (mem j)).1
  choose v' mv' vu using fun j => (exists_ratios (isUnit j) (mem j)).2
  have q := (ample H).add p cv
  have jx j : Joins a (a + Q) fun _ : I => (unit Y (φ j)).1 := ⟨isConvex_of_ample p, isConvex_of_ample q, fun _ => mem_step (unit_mem Y (le j)) a⟩
  have mx j := steady_mem ((jx j).mem 0)
  have ex j : W.act a (a + Q) (Y.steady (unit Y (φ j))) = R.on c m a (a + Q) fun _ => unit Y (φ j) := seq p q (jx j)
  have flat {s} (k : s ∈ Y.wideSec 0) (a : Deg H) : s ∈ Y.wide.sec ↑(a - a) := by rwa [sub_self]
  obtain ⟨S, count, lies⟩ := exists_lies u
  obtain ⟨E, T, units, -, far, on⟩ := FormsAsCovers.Hall.exists_units (Fin (r + 1)) Y.K count
  obtain ⟨x, off, small, acts⟩ := exists_scalar scalar (E 0 0) (E 0)
  obtain ⟨χ, eχ⟩ : ∃ χ : Y.K →+* Y.flat.Fn, ∀ k, Y.steady (Y.const fun _ => UltraPower.diag late k) = χ k :=
    ⟨Y.steady.comp (Y.const.comp ((Pi.constRingHom ..).comp (UltraPower.diag late).toRingHom)), fun _ => rfl⟩
  simp only [eχ, units.mul, ite_true] at acts
  have mχ k : χ k ∈ Y.wideSec 0 := eχ k ▸ steady_mem (Y.const_mem_sec _)
  have comm i j k : Commute (χ (E i j)) (u k) := by
    refine ((lies.apply k).apart (T := T) ?_ far).commute.symm
    rw [← eχ, steady_apply, seq_apply]
    refine (on i j).of fun g e => (smul_mk₃ ..).trans (congrArg mk₃ (funext fun _ => ?_))
    change g • Y.fn _ = _
    rw [fn_const]
    exact (_root_.map_smul (((emb Y.C Y.Fn).comp (UltraPower.diag late)).comp (UltraPower.diag late)) g (E i j)).symm.trans (congrArg _ e)
  have each k : χ (E 0 k) * u k ∈ Y.wide.sec ↑(a + Q - a) := vu k ▸ Y.wide.mul_mem_sub (Y.wide.mul_mem_sub (mx k) (flat (mv' k) _)) (flat (mχ _) _)
  have mw : ∑ k, χ (E 0 k) * u k ∈ Y.wide.sec ↑(a + Q - a) := sum_mem fun k _ => each k
  obtain ⟨M, eM⟩ : ∃ M, W.act a (a + Q) (∑ k, χ (E 0 k) * u k) = M := ⟨_, rfl⟩
  obtain ⟨e, free, idem, ⟨zero, share⟩, -⟩ := h.exists_space off (B.countable.mono Set.subset_union_left)
  have kill : M ⬝ diagonal (fun _ : Fin (R.n a) => c.ρ m e) = 0 := faithful q (by rw [← Matrix.mul_assoc, ← eM, W.one_mul mw]) fun θ z => by
    obtain ⟨σ, mσ, uσ, k⟩ := exists_common_den big each z rfl
    choose γ mγ eγ using k
    have top := (ample H).up q z
    have cθ := (big.smul z).convex
    have jγ k : Joins a (a + Q + θ • 𝐡) (γ k) := ⟨(jx 0).1, isConvex_of_ample top, mγ k⟩
    have jσ : Joins a (a + Q + θ • 𝐡) σ := ⟨(jx 0).1, (jγ 0).2, fun i => Y.sec_le (sub_le_sub_left (le_add_of_nonneg_right pos) _) (mσ i)⟩
    have sum : Joins a (a + Q + θ • 𝐡) (∑ k, γ k) := ⟨jσ.1, jσ.2, sum_mem (S := Weak.terms Y _) fun k _ => mγ k⟩
    refine ⟨σ, mσ, uσ, ?_⟩
    rw [← Matrix.mul_assoc, ← eM, W.mul q mw (Free.seq_mem mσ (by rwa [add_sub_cancel_left])), Finset.mul_sum, Finset.sum_congr rfl fun k _ => eγ k, ← map_sum, seq p top sum]
    refine Matrix.ext fun i j => (mul_diagonal ..).trans ?_
    rw [← h.loc_mk]
    refine ((h.loc c m).map_mul ⟨_, h.mem_ring.2 (R.isLocal sum i j)⟩ ⟨_, h.isLocal e⟩).symm.trans ((congrArg _ (Subtype.ext ?_)).trans (h.loc c m).map_zero)
    have : A.ι (R.act a _ σ i j) * x = A.ι (R.act a _ (∑ k, γ k) i j) :=
      congrFun₂ (acts (by rw [add_assoc, add_sub_cancel_left]; exact cv.add cθ) jσ fun k => ⟨jγ k, eγ k⟩) i j
    exact (congrArg (· * B.generic tripleUltrafilter e) this).symm.trans (by rw [mul_assoc, zero, mul_zero]; rfl)
  obtain ⟨low, swap⟩ := rk_share (R := R) h c m jx (e := 1 - e)
    (by rw [_root_.map_mul] at idem; simp only [_root_.map_mul, _root_.map_sub, RingHom.map_one]; exact IsIdempotentElem.one_sub idem)
    (lies_pi.2 fun i => (lying B.E _).sub_mem (x := 1) (y := e.1 i) (one_mem _) (free.apply i))
  rw [_root_.map_sub (B.generic tripleUltrafilter), RingHom.map_one] at low
  have column : Mx.rk M ≤ Mx.rk (c.ρ m (1 - e) • stack fun k => R.on c m a (a + Q) fun _ => unit Y (φ k)) := by
    refine le_trans (le_of_eq (congrArg Mx.rk ?_)) (Mx.rk_mul_le_right (Matrix.of fun i (k : Σ _ : Fin (r + 1), Fin (R.n (a + Q))) => W.act (a + Q) (a + Q) (χ (E 0 k.1) * v' k.1) i k.2) _)
    have : M = ∑ k, W.act (a + Q) (a + Q) (χ (E 0 k) * v' k) ⬝ R.on c m a (a + Q) fun _ => unit Y (φ k) := eM.symm.trans ((W.sum each).trans (Finset.sum_congr rfl fun k _ => by
      rw [← ex, W.mul q (mx k) (Y.wide.mul_mem_sub (flat (mv' k) _) (flat (mχ _) _)), mul_assoc, vu]))
    refine Matrix.ext fun i j => .trans (show M i j = M i j * c.ρ m (1 - e) by
      rw [_root_.map_sub, RingHom.map_one, mul_one_sub, show M i j * c.ρ m e = 0 from (mul_diagonal ..).symm.trans (congrFun₂ kill i j), sub_zero]) ?_
    simp only [this, Matrix.sum_apply, mul_apply, Fintype.sum_sigma, Finset.sum_mul, mul_assoc, ← (swap ..).eq]; rfl
  have back k : Y.steady (unit Y (φ k)) = ∑ j, χ (E j 0) * ((∑ k, χ (E 0 k) * u k) * (χ (E k j) * v k)) := by
    have one j l : χ (E j 0) * (χ (E 0 l) * u l * (χ (E k j) * v k)) = χ (E j 0 * E 0 l * E k j) * (u l * v k) := by simp only [χ.map_mul, mul_assoc, (comm k j l).left_comm]
    simp only [Finset.sum_mul, Finset.mul_sum, one, units.mul, ite_true, apply_ite χ, χ.map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, uv]
    rw [← Finset.sum_mul, ← map_sum, units.sum, χ.map_one, one_mul]
  have row : ∑ j, R.on c m a (a + Q) (fun _ => unit Y (φ j)) ⬝ t j = ∑ j, W.act (a + Q) (a + Q) (χ (E j 0)) ⬝ (M ⬝ ∑ k, W.act a a (χ (E k j) * v k) ⬝ t k) := by
    simp only [Matrix.mul_sum]
    refine .trans (Finset.sum_congr rfl fun k _ => ?_) Finset.sum_comm
    have x j := Y.wide.mul_mem_sub (flat (mv k) a) (flat (mχ (E k j)) a)
    rw [← ex, back, W.sum fun j => Y.wide.mul_mem_sub (Y.wide.mul_mem_sub (x j) mw) (flat (mχ _) _), Matrix.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [← W.mul q (Y.wide.mul_mem_sub (x j) mw) (flat (mχ _) _), ← W.mul p (x j) mw, eM, Matrix.mul_assoc, Matrix.mul_assoc]
  have norm : (r + 1) * ‖E 0 0‖ = 1 := by
    simpa [diagonal_apply, Pi.single_apply, apply_ite (‖·‖)] using (rk_fold units (Matrix.diagonal (Pi.single 0 1)) fun _ _ i j => by
      simp only [diagonal_apply, Pi.single_apply]; split_ifs <;> simp).symm
  rw [row]
  refine (Finset.le_sum_of_subadditive (Mx.rk : Matrix (Fin (R.n (a + Q))) κ 𝐊 → ℝ) Mx.rk_zero.le Mx.rk_add_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun j _ =>
    ((Mx.rk_mul_le_right ..).trans (Mx.rk_mul_le_left ..)).trans (column.trans (low.trans (mul_le_mul_of_nonneg_right (share.trans small) (Mx.rk_nonneg _))))).trans_eq ?_)
  rw [Finset.card_fin, nsmul_eq_mul, ← mul_assoc, Nat.cast_succ, norm, one_mul]

end FormsAsCovers.Summit.Prime.Inner
