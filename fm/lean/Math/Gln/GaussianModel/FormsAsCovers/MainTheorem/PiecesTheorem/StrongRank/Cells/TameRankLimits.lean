import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Cells.FibreRow
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.TwoCellAgreement

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Inner.Folding
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Finset Maass Matrix Summit.Prime.Strong Summit.Weak.Cone
open GaussianFoundations.TestsBoundedBy (even odd spare)
open Ground.Cell (limit)
open Generic (gap koszul)
open scoped ENNReal

local notation "Cvx" => Grand.Limit.IsConvex

variable {B : Ground} {P ν : Type} [Limit.Divisors P] {d N K W m : ℕ} [NeZero d] [NeZero N] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} [Fintype ν] [DecidableEq ν]
  {𝔸 : ν → Window 𝕐 H d} {R Q : Inner 𝕐 H A} {h : B.SplitsAt tripleUltrafilter} {g : ν → Deg H} {F : Q.Folding fun l : Finset (Fin (d + 1)) × ν => g l.2 + #l.1 • (𝔸 l.2).h} {p : Q.Poles h}
  {f : 𝕐.C →ₒ B.E} {Θ : Ray 𝕐 H N} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {c : B.Cell tripleUltrafilter} {X Y Z X₁ Y₁ : c.Sub} {a : Deg H} {C l L ε : ℝ}

variable {α β : Type} [Fintype α] [Fintype β] {T U : Set Site}

variable (A h) in
abbrev tame : Subring (Op A.L) := h.ring.comap A.ι.toRingHom

theorem exists_den {ι : Type} (x : ι → Op A.L) (s : Finset ι) (pos : 0 < ε) : (∃ q ∈ tame A h, 1 - ε ≤ ‖q‖ ∧ ∀ i ∈ s, ∃ p ∈ tame A h, ‖x i * q - p‖ ≤ ε) ∧
    ∃ q ∈ tame A h, 1 - ε ≤ ‖q‖ ∧ ∀ i ∈ s, ∃ p ∈ tame A h, ‖q * x i - p‖ ≤ ε := by
  have mem {y} : (∃ a ∈ B.seqs (ℕ × ℕ × ℕ), A.ι y = UltraPower.mk tripleUltrafilter a) → y ∈ tame A h := fun ⟨a, m, e⟩ => show B.IsLocal (A.ι y) from e ▸ h.isLocal ⟨a, m⟩
  induction s using Finset.cons_induction generalizing ε with
  | empty => constructor <;> exact ⟨1, one_mem _, by simp [pos.le]⟩
  | cons i s _ ih =>
    obtain ⟨⟨q, m, l, k⟩, q', m', l', k'⟩ := ih (half_pos pos)
    obtain ⟨⟨p, _, r, n, big, e, -⟩, _, p', r', n', big', -, e'⟩ := And.intro (A.ratio (x i * q) (half_pos pos)) (A.ratio (q' * x i) (half_pos pos))
    simp only [forall_mem_cons]
    exact ⟨⟨_, Subring.mul_mem _ m (mem (n r (by simp))), by linarith [rank_sylvester q r], ⟨p, mem (n p (by simp)), by rw [← mul_assoc]; linarith⟩, fun j o =>
      let ⟨t, u, v⟩ := k j o; ⟨_, Subring.mul_mem _ u (mem (n r (by simp))), by grw [← mul_assoc, ← sub_mul, Laurent.rank_mul_le_left]; linarith⟩⟩,
      _, Subring.mul_mem _ (mem (n' r' (by simp))) m', by linarith [rank_sylvester r' q'], ⟨p', mem (n' p' (by simp)), by rw [mul_assoc]; linarith⟩, fun j o =>
      let ⟨t, u, v⟩ := k' j o; ⟨_, Subring.mul_mem _ (mem (n' r' (by simp))) u, by grw [mul_assoc, ← mul_sub, Laurent.rank_mul_le_right]; linarith⟩⟩

variable (h) in
theorem exists_dens {ι : Type} [Fintype ι] (x : ι → Op A.L) : ∃ (q r : ℕ → tame A h) (p t : ℕ → ι → tame A h), Tendsto (‖q · |>.1‖) atTop (𝓝 1) ∧ Tendsto (‖r · |>.1‖) atTop (𝓝 1) ∧
    ∀ i, Tendsto (fun n => ‖x i * q n - p n i‖) atTop (𝓝 0) ∧ Tendsto (fun n => ‖r n * x i - t n i‖) atTop (𝓝 0) := by
  have := fun n : ℕ => exists_den (h := h) x .univ (Nat.one_div_pos_of_nat (n := n) (α := ℝ))
  simp only [mem_univ, true_implies, forall_and] at this
  choose q m l p n k using this.1; choose r m' l' t n' k' using this.2
  have z := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have one {q : ℕ → Op A.L} (l : ∀ n : ℕ, 1 - 1 / (n + 1) ≤ ‖q n‖) := (sub_zero (1 : ℝ) ▸ z.const_sub 1).squeeze (tendsto_const_nhds (x := 1)) l fun _ => Laurent.rank_le_one _
  exact ⟨(⟨_, m ·⟩), (⟨_, m' ·⟩), (⟨_, n · ·⟩), (⟨_, n' · ·⟩), one l, one l', fun i => ⟨squeeze_zero (by simp) (k · i) z, squeeze_zero (by simp) (k' · i) z⟩⟩

theorem rk_diff {K : Type} [OpField K] (M T : Matrix α β K) : Mx.rk (M - T) ≤ Mx.rk M + Mx.rk T :=
  sub_eq_add_neg M T ▸ (Mx.rk_add_le ..).trans (add_le_add le_rfl (rk_le_of_ker fun v e => by rw [neg_mulVec, e, neg_zero]))

theorem rk_cleared {K : Type} [OpField K] {r U U' : Matrix β β K} {q V V' : Matrix α α K} {T M M' : Matrix β α K} (e : U * T * V = M) (x : Mx.rk (r * U - U') ≤ ε) (y : Mx.rk (V * q - V') ≤ ε)
    (z : Mx.rk (M * q - M') ≤ ε) : Mx.rk (r * M' - U' * T * V') ≤ ε + ε + ε := by
  rw [show r * M' - U' * T * V' = (r * U - U') * (T * (V * q)) + U' * T * (V * q - V') - r * (M * q - M') by simp only [← e, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel]
  exact (rk_diff ..).trans (add_le_add ((Mx.rk_add_le ..).trans (add_le_add ((Mx.rk_mul_le_left ..).trans x) ((Mx.rk_mul_le_right ..).trans y))) ((Mx.rk_mul_le_right ..).trans z))

theorem tendsto_null {K : Type} [OpField K] {M : ℕ → Matrix α β K} (k : ∀ i j, Tendsto (‖M · i j‖) atTop (𝓝 0)) : Tendsto (Mx.rk <| M ·) atTop (𝓝 0) := by
  classical
  refine squeeze_zero (fun _ => Mx.rk_nonneg _) (fun n => ?_) (by simpa using tendsto_finsetSum .univ fun (p : α × β) _ => k p.1 p.2)
  rw [show Mx.rk (M n) = Mx.rk (∑ p : α × β, Matrix.single p.1 () (1 : K) * (diagonal fun _ : Unit => M n p.1 p.2) * Matrix.single () p.2 (1 : K)) from congrArg _ (by
    ext i j; rw [Matrix.sum_apply, Fintype.sum_eq_single (i, j)] <;> simp +contextual [mul_apply, Matrix.single_apply]; grind)]
  exact (le_sum_of_subadditive (Mx.rk : Matrix α β K → ℝ) Mx.rk_zero.le Mx.rk_add_le _ _).trans (sum_le_sum fun _ _ => (Mx.rk_mul_le_left ..).trans ((Mx.rk_mul_le_right ..).trans (by simp)))

set_option maxHeartbeats 800000 in
theorem tendsto_tame {N} (Λ : Strong.Layout N U) (c : B.Cell tripleUltrafilter) {T : Matrix β α h.ring} (k : IsTame A.ι.toRingHom.range (T.map h.ring.subtype)) :
    Tendsto (fun m => Mx.rk (T.map ((h.loc c m).comp (moved h Λ.first)))) (hyperfilter ℕ) (𝓝 (Mx.rk (T.map h.ring.subtype))) := by
  classical
  have le m (T : Matrix β α h.ring) : Mx.rk (T.map ((h.loc c m).comp (moved h Λ.first))) ≤ Mx.rk (T.map h.ring.subtype) :=
    (h.rk_loc_le c m (T.map (moved h Λ.first))).trans (Weak.Action.rk_map (moveHom Λ.first : UltraPower B.E tripleUltrafilter →+* _) (T.map h.ring.subtype)).le
  refine tendsto_order.2 ⟨fun x lt => ?_, fun _ l => .of_forall fun m => (le m T).trans_lt l⟩
  have lift {α β : Type} (M : Matrix α β A.ι.toRingHom.range) : ∃ M' : Matrix α β (Op A.L), M.map (Subring.subtype _) = M'.map A.ι :=
    ⟨(M · · |>.2.choose), Matrix.ext fun i j => (M i j).2.choose_spec.symm⟩
  obtain ⟨U, V, M, e, rank⟩ := k
  obtain ⟨⟨U, u⟩, ⟨V, v⟩, M, w⟩ := And.intro (lift U) (And.intro (lift V) (lift M))
  rw [u, v, w] at e; rw [w, Mx.rk_map (φ := A.ι) A.ι.rank_map] at rank
  obtain ⟨⟨q, _, p, _, big, -, right⟩, _, r, _, t, -, large, left⟩ := And.intro (exists_dens h fun k : (α ⊕ β) × α => fromRows V M k.1 k.2) (exists_dens h fun k : β × β => U k.1 k.2)
  have z : 0 < (Mx.rk M - x) / 6 := by linarith
  have small {α β : Type} [Fintype α] [Fintype β] (M : ℕ → Matrix α β (Op A.L)) k := (tendsto_null (M := M) k).eventually_le_const z
  obtain ⟨n, e₁, e₂, e₃, e₄⟩ := ((small (fun n => diagonal (fun _ => (r n).1) * U - .of fun i j => t n (i, j)) fun i j => by simpa using (left (i, j)).2).and <|
    (small (fun n => V * diagonal (fun _ => (q n).1) - .of fun i j => p n (.inl i, j)) fun i j => by simpa using (right (.inl i, j)).1).and <|
    (small (fun n => M * diagonal (fun _ => (q n).1) - .of fun i j => p n (.inr i, j)) fun i j => by simpa using (right (.inr i, j)).1).and <|
    (((big.const_sub 1).const_mul (Fintype.card α : ℝ)).add ((large.const_sub 1).const_mul (Fintype.card β : ℝ))).eventually_le_const (u := (Mx.rk M - x) / 6) (by simpa using z)).exists
  let ι : tame A h →+* h.ring := A.ι.toRingHom.restrict _ _ fun _ => id
  let U' := (Matrix.of fun i j => t n (i, j)).map ι; let V' := (Matrix.of fun i j => p n (.inl i, j)).map ι
  let M' := (diagonal (fun _ : β => r n) * Matrix.of fun i j => p n (.inr i, j)).map ι
  have val : M'.map h.ring.subtype = (diagonal (fun _ : β => (r n).1) * Matrix.of fun i j => (p n (.inr i, j)).1).map A.ι := by ext : 1; simp [M', ι]
  have close : Mx.rk ((M' - U' * T * V').map h.ring.subtype) ≤ (Mx.rk M - x) / 2 := by
    rw [← Mx.rk_map (φ := A.ι) A.ι.rank_map] at e₁ e₂ e₃
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul] at e₁ e₂ e₃
    rw [Matrix.map_sub _ (map_sub _), val, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul]
    exact (rk_cleared e e₁ e₂ e₃).trans_eq (by ring)
  have big : x + (Mx.rk M - x) / 2 < Mx.rk (M'.map h.ring.subtype) := by
    have := Mx.rk_add_le (M * diagonal (fun _ => (q n).1) - .of fun i j => (p n (.inr i, j)).1) (.of fun i j => (p n (.inr i, j)).1)
    have a := Mx.rk_sylvester M (diagonal fun _ => (q n).1); have b := Mx.rk_sylvester (diagonal fun _ : β => (r n).1) (.of fun i j => (p n (.inr i, j)).1)
    rw [sub_add_cancel] at this; simp only [Mx.rk_diagonal, sum_const, card_univ, nsmul_eq_mul, rkOf_field] at a b
    rw [val, Mx.rk_map (φ := A.ι) A.ι.rank_map]; linarith
  have lim := (ENNReal.tendsto_toReal (Strong.Rep.rank_ne_top _ _)).comp (Λ.tendsto_first h (A := A) c (T := M') fun _ _ => ⟨_, rfl⟩)
  simp only [Λ.rank_generic, Function.comp_def, ENNReal.toReal_ofReal (Mx.rk_nonneg _)] at lim
  refine (lim.eventually_const_lt (big.trans_eq (Weak.Action.rk_map (moveHom Λ.first : UltraPower B.E tripleUltrafilter →+* _) _).symm)).mono fun m (l : _ < Mx.rk (M'.map ((h.loc c m).comp (moved h Λ.first)))) => ?_
  nth_rw 1 [← sub_add_cancel M' (U' * T * V')] at l
  grw [Matrix.map_add _ (map_add _), Mx.rk_add_le, le m (M' - _), close, Matrix.map_mul, Mx.rk_mul_le_left, Matrix.map_mul, Mx.rk_mul_le_right] at l; linarith

namespace Term
variable (S : F.Term p R f Θ W) (O : CellChoice f c) (Λ : SheafLayout (B.rows ∪ T) U (R.twist S.cv)) {z : Op A.L} {Z' : c.Sub} (u : c.IsSub U Z) (u' : c.IsSub U Z') (le : Z ≤ Z')

abbrev fresh : Fresh ((R.twist S.cv).acts h Λ.J) := Λ.toFresh h fun p q k => congrFun₂ ((R.twist S.cv).gives h Λ.J p q k)

theorem isFixed (k : S.tuple.IsKernel T z) : (S.fresh Λ).IsFixed ((R.twist S.cv).farChart h Λ.J) (S.raised Λ (F.generic p T S.π S.cv Λ.J z)) := fun {a} q n M kill v m => by
  obtain ⟨E, idem, img, mem⟩ : ∃ E : Matrix _ _ (Op A.L), E * E = E ∧ Mx.img E = Rk.closure (rowOf (F.generic p T S.π S.cv Λ.J z) q) ∧
      ∀ v, v ∈ (S.raised Λ (F.generic p T S.π S.cv Λ.J z)).row a ↔ E.map A.ι *ᵥ ((R.twist S.cv).farCone Λ.J).val q v = ((R.twist S.cv).farCone Λ.J).val q v :=
    ⟨_, idem_map (splits_top _).choose_spec.1, (splits_top _).choose_spec.2, Base.mem_up _ _ q⟩
  obtain ⟨V, count, on⟩ := exists_lies fun i j => E i j
  obtain ⟨γ, eq⟩ := Site.exists_extend (count.union Λ.few.1) Λ.fresh.injective.injOn
  have le : Mx.img E ≤ (Mx.lin (1 - γ • E)).ker := img.trans_le <| (Rk.closure_mono fun v m => by
    obtain ⟨w, e⟩ := img.ge (Rk.le_closure _ (generic_smul (k.2.mono_left Set.subset_union_left).subset_compl_right (fun t n => (Λ.off _).1 (.inr (Λ.site t ▸ S.site ▸ n))) k.lies
      (fun t n => (eq t (.inr n)).trans (Λ.exists_fresh.choose_spec.1 t n)) q m))
    have : E *ᵥ γ⁻¹ • v = γ⁻¹ • v := by rw [← e, Mx.lin_apply, mulVec_mulVec, idem]
    rw [LinearMap.mem_ker, Mx.lin_apply, sub_mulVec, one_mulVec, sub_eq_zero]
    exact funext fun i => by simpa [mulVec, dotProduct, smul_sum] using congrArg (γ • · i) this.symm).trans (show Saturated (Mx.lin (1 - γ • E)).ker from saturated_bot.comap _).closure_eq.le
  replace le : γ • E * E = E := ext_iff_mulVec.2 fun v => Eq.symm (by simpa [sub_mulVec, sub_mul, sub_eq_zero] using le ⟨v, rfl⟩)
  have zero : M * E.map A.ι = 0 := ext_iff_mulVec.2 fun v => by
    obtain ⟨D, e⟩ := Mx.img_le_img.1 (img.trans_le ((Rk.closure_mono (LinearMap.map_le_range.trans (Weak.Cone.range_val _ q).le)).trans (saturated_iff_fg.2 (Mx.fg_img _)).closure_eq.le))
    obtain ⟨w, val⟩ := (((R.twist S.cv).farCone Λ.J).range_val q).ge (show E.map A.ι *ᵥ v ∈ _ from ⟨D.map A.ι *ᵥ v, by rw [e, Matrix.map_mul, ← mulVec_mulVec]; rfl⟩)
    rw [zero_mulVec, ← mulVec_mulVec, ← val]; exact kill w ((mem w).2 (by rw [val, mulVec_mulVec, ← Matrix.map_mul, idem]))
  refine (congrArg _ ((mem v).1 m).symm).trans ?_
  rw [mulVec_mulVec, ← le, Matrix.map_mul, ← Matrix.mul_assoc, show (γ • E).map A.ι = (E.map A.ι).map (S.fresh Λ).e from Matrix.ext fun i j =>
    (_root_.map_smul A.ι ..).trans (move_eq Λ.fresh (A.ι.lies_iff.2 (((on.apply i).apply j).mono Set.subset_union_left)) eq).symm, ← Matrix.map_mul, zero]; simp

theorem invariant (m) {n} (D E : Matrix (Fin n) (Fin n) h.ring) : letI ρ := Λ.rep (m := m) h u u' le (O.φ m)
    Weak.Invariant (Mx.img ((D.map (S.fresh Λ).hom).map ρ.ψ) ⊓ ρ.fixed (E.map (S.fresh Λ).hom)) := fun t v ⟨x, y⟩ => by
  have odd x : Lies (.range odd) (O.φ m (Λ.ψ h c m (moved h Λ.fresh x))) := odd_into O (Λ.ψ_fresh h c m x ▸ lies_range_odd_oddEmbedding _)
  have keeps {e} {v : Fin n → _} (k : v ∈ power (QuaternionForms.img (O.φ m (od e))) _) : spare t • v ∈ power (QuaternionForms.img (O.φ m (od e))) _ := fun i o =>
    let ⟨w, l⟩ := QuaternionForms.mem_img.1 (k i o); QuaternionForms.mem_img.2 ⟨spare t • w, by rw [Pi.smul_apply, l, smul_mul', (odd_into O (lies_range_odd_oddEmbedding e)).fixed (by simp)]⟩
  refine ⟨Weak.Invariant.img (fun _ _ => odd _) t v x, Strong.Rep.mem_fixed _ |>.2 ⟨keeps y.1, ?_⟩⟩
  rw [spare_mulVec (M := (1 - E.map (S.fresh Λ).hom).map (Λ.rep (m := m) h u u' le (O.φ m)).ψ) fun i j => (congrArg (fun x => Lies _ (O.φ m (Λ.ψ h c m x))) (congrFun₂ ((map_sub (S.fresh Λ).hom.mapMatrix 1 E).trans (congrArg (· - _) (_root_.map_one _))) i j)).mp (odd _)]
  exact keeps y.2

theorem steps (k : S.tuple.IsKernel T z) (b : Deg H) (w : ℕ) (v) : Pole.step _ b (b + w • Θ.Φ) (Θ.y ^ w).1 v ∈ (F.generic p T S.π S.cv Λ.J z).row _ → v ∈ (F.generic p T S.π S.cv Λ.J z).row b :=
  generic_of_step (k.2.mono_left Set.subset_union_left).subset_compl_right (Poles.pow S.poles.1 w)

theorem steady_fibre (k : S.tuple.IsKernel T z) : (S.weak O).Steady (S.fibre O Λ u u' le (F.generic p T S.π S.cv Λ.J z)) := fun m => by
  obtain ⟨π, s⟩ := (S.ready.twist S.cv).suit
  have pole y i := Poles.isPole Λ.J (s.units m y i).1.choose_spec.1 (s.units m y i).1.choose_spec.2
  have inv {K : Type} [OpField K] (φ : Op A.L →+* K) := Poles.inverts (Φ := Θ.pole) Λ.J s.pole.1 φ
  exact Fibre.steady (𝓣 := A.ι.toRingHom.range) (l := ⊥) (r := 0) (K := fun m => (O.𝕋 m).base.C) ⟨fun m => Λ.rep (m := m) h u u' le (O.φ m), (Acts.Gives.chart <| S.gives O Λ u u' le ·),
    (Acts.Gives.full <| S.gives O Λ u u' le ·), ((R.twist S.cv).base h Λ.J).acts, fun _ _ => tendsto_bot⟩ h.matrices _ ((S.weak O).weak m) (pole · · |>.1)
      (Base.isSteady _ _ (pole · · |>.2) ((inv (.id _)).steady_lift (s.units m · · |>.2) _ (S.steps Λ k)) ((inv A.ι.toRingHom).steady_lift (s.units m · · |>.2) ⊤ fun _ _ _ _ => trivial))

theorem eq_of_matches {σ} (rank : Robustness.Ranks.IsRank Θ.D.𝒰 K σ) (ρ : (S.weak O).FiniteModuleReading K) {X Y X' Y'} (x : (S.weak O).Steady X) (y : (S.weak O).Steady Y) (x' : (S.weak O).Steady X')
    (y' : (S.weak O).Steady Y') (k : ∀ᶠ m in Θ.D.𝒰, ∀ n ∈ Icc 1 K, Matches (𝕐 := 𝕐) (Y m) (X m) (Y' m) (X' m) (n • Θ.𝔹.h)) : σ (ρ.mod Y X) = σ (ρ.mod Y' X') := by
  have inf {X X'} (x : (S.weak O).Steady X) (x' : (S.weak O).Steady X') : ∃ Z, (S.weak O).Steady Z ∧ Z ≤ X ∧ Z ≤ X' ∧ ∀ m a, (X m).row a ≤ (X' m).row a → (Z m).row a = (X m).row a :=
    ⟨fun m => ⟨fun a => (X m).row a ⊓ (X' m).row a, fun _ _ _ k => inf_le_inf ((X m).keeps k) ((X' m).keeps k)⟩, fun m _ n _ p =>
      (Submodule.map_inf _ (((S.weak O).weak m).unit p _ n rfl).1).trans (congrArg₂ _ (x m n p) (x' m n p)), fun _ _ => inf_le_left, fun _ _ => inf_le_right, fun _ _ => inf_eq_left.2⟩
  obtain ⟨⟨U, u, u₁, u₂, e⟩, V, v, v₁, v₂, f⟩ := And.intro (inf x x') (inf y y')
  have p := ρ.near (η := 0) rank u v x y u₁ v₁ (k.mono fun m k n i => by simp only [gap, e m _ (k n i).1, f m _ (k n i).2.1]; linarith)
  have q := ρ.near (η := 0) rank u v x' y' u₂ v₂ <| k.mono fun m k n i => by
    have fin := (((R.twist S.cv).cone h c m).map (O.φ m)).ne_top (nef Θ n)
    simp only [gap, e m _ (k n i).1, f m _ (k n i).2.1, gauge_eq]; linarith [ENNReal.toReal_mono (fin _ _) (k n i).2.2.1, ENNReal.toReal_mono (fin _ _) (k n i).2.2.2]
  rw [mul_zero, abs_nonpos_iff] at p q; linarith

end Term

end FormsAsCovers.Summit.Prime.Inner.Folding
