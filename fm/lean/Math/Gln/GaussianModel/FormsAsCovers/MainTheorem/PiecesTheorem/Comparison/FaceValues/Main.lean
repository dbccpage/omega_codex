import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FaceValues.GenericKernelFibre
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Tests.ValueFromBracket
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Matrices.Corners

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Inner.Folding.AdaptedToRay
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Finset Maass Matrix Summit.Prime.Strong Summit.Weak.Cone
open FormsAsCovers.Summit.Prime.Inner.Folding.Term
open Generic (gap koszul)
local notation "Cvx" => Grand.Limit.IsConvex
variable {P K₁ : Type} [OpField K₁] [Limit.Divisors P] {d N K : ℕ} [NeZero d] [NeZero N] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {B : Ground} {A : B.Tame tripleUltrafilter}
  {R : Inner 𝕐 H A} {h : B.SplitsAt tripleUltrafilter} {f : 𝕐.C →ₒ B.E} {Θ : Ray 𝕐 H N} [Algebra ℚ (Op A.L)]
  [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] (S : AdaptedToRay R h f Θ) {c : B.Cell tripleUltrafilter} (O : CellChoice f c) {T : Set Site} {Λ : SheafLayout (B.rows ∪ T) ∅ (R.twist S.cv)}
  {φ : K₁ →+* Op A.L} {M : RamanujanBound.GrMod (𝕐.all.deg H) (ModuleCat.{0} K₁ᵐᵒᵖ)} (base : Strong.Base ((R.twist S.cv).acts h Λ.J) M (A.ι.toRingHom.comp φ)) {X Y : Generic.Part M}
variable {Q' : Inner 𝕐 H A} (π : R.Map Q') (site : Q'.site = R.site) (full : ∀ m {a : Deg H}, Cvx a.1 → Mx.rk (Q'.on c m a a 1) ≤ Mx.rk ((π.app a).map (c.loc m <| A.ι ·)))

theorem gauge_coneMap {K L α β : Type} [OpField K] [OpField L] [Fintype α] [Fintype β] {n : Deg H → ℕ} (Γ : Weak.Cone K 𝕐 n) (ψ : K →+* L) {a : α → Deg H} {b : β → Deg H}
    (p : ∀ i, Cvx (a i).1) (q : ∀ j, Cvx (b j).1) {s : α → β → 𝕐.all.Alg H} (m : ∀ i j, s i j ∈ 𝕐.all.deg H (b j - a i)) :
    Grand.ParametrisedFamilies.gauge Lᵐᵒᵖ (Generic.matrix (Γ.map ψ).module a b s).range ⊥ = Grand.ParametrisedFamilies.gauge Kᵐᵒᵖ (Generic.matrix Γ.module a b s).range ⊥ := by
  classical
  rw [← show (fun i j => 𝕐.all.of (b j - a i) (𝕐.all.value (s i j))) = s from funext₂ fun i j => Tests.Filtration.of_value (m i j), Prime.gauge_eq, Prime.gauge_eq,
    FormsAsCovers.Summit.Prime.Lift.rank_cone _ p q fun i j => Tests.Filtration.value_mem (m i j), FormsAsCovers.Summit.Prime.Lift.rank_cone _ p q fun i j => Tests.Filtration.value_mem (m i j),
    ← Weak.Action.rk_map ψ]
  rfl

open CategoryTheory in
theorem casts_pull {K : Type} [OpField K] {n k : Deg H → ℕ} {C : Weak.Cone K 𝕐 n} {D : Weak.Cone K 𝕐 k} (π : C.Onto D) {κ : Robustness.Ranks.Kind (𝕐.all.deg H)} {g J} {η : ℝ} (pos : 0 ≤ η)
    (cv : ∀ a ∈ Generic.window κ g J, Cvx a.1) : Generic.Casts ((π.pull ⊤).mod (π.pull ⊥)) D.module κ g J η ∧ ∀ a ∈ Generic.window κ g J, RamanujanBound.elen (D.module.obj a) ≠ ⊤ := by
  have fin (a) (m : a ∈ Generic.window κ g J) : RamanujanBound.elen (D.module.obj a) ≠ ⊤ := by
    rw [Summit.Generic.elen_eq_top_bot, Prime.gauge_eq, ← Rk.map_eq (D.val_injective (cv a m))]; exact Rk.ne_top _ _
  obtain ⟨f, iso⟩ : ∃ f : Generic.Shadow ((π.pull ⊤).mod (π.pull ⊥)) D.module (Generic.window κ g J), ∀ a, IsIso (f.app a) := by
    obtain ⟨f, iso⟩ := π.exists_shadow (Y := ⊤) (X := ⊥) (W := Generic.window κ g J) fun a => cv a a.2
    have all (a : Deg H) : IsIso ((Generic.Part.incl (⊤ : Generic.Part D.module)).app a) := (ConcreteCategory.isIso_iff_bijective _).2
      ⟨by rintro ⟨_, x, _, rfl⟩ ⟨_, y, _, rfl⟩ (rfl : x = y); rfl, fun v => ⟨⟨_, v, trivial, rfl⟩, rfl⟩⟩
    exact ⟨f.comp ⟨fun a => (Generic.Part.incl (⊤ : Generic.Part D.module)).app a.1, fun a b s _ => (Generic.Part.incl (⊤ : Generic.Part D.module)).comm ..⟩,
      fun a => IsIso.comp_isIso' (iso a) (all a)⟩
  exact ⟨⟨fun m => (RamanujanBound.objectLength_congr (asIso (f.app ⟨_, m⟩))).trans_ne (fin _ m), f, fun _ m => by
    rwa [Generic.error, RamanujanBound.imageLength_of_epi, RamanujanBound.objectLength_congr (asIso (f.app (Generic.rung m))), two_mul, sub_self]⟩, fin⟩

def _root_.FormsAsCovers.Summit.Prime.Lift.HasRounding {K : Type} [OpField K] {n : Deg H → ℕ} (κ : Robustness.Ranks.Kind (𝕐.all.deg H)) (g : Deg H) (Γ : Weak.Cone K 𝕐 n) (t : Generic.Test (𝕐.all.axes H))
    (η v e : ℝ) : Prop := ∃ (L : Type) (_ : OpField L) (_ : Algebra ℚ L) (ψ : K →+* L) (M : _) (E : (𝕐.all.axes H).Mod Lᵐᵒᵖ),
  Generic.Casts (Γ.map ψ).module ((Transport.Frame.rowModuleFunctor _ _).obj M) κ g (Generic.reach d) η ∧ Generic.IsNear κ g (Generic.reach d) M E η ∧ |t E - v| ≤ e

set_option maxHeartbeats 500000 in
theorem value_of_eventually_bracket [Generic.HasStandard (𝕐.all.axes H)] {φ : K₁ →ₒ Op A.L} (δ : Descent (R.twist S.cv) Λ.J φ.toRingHom) (ρ : (S.weak O).FiniteModuleReading K) (wide : Generic.reach d ≤ K)
    {η κ v e : ℝ} (η0 : 0 < η) (κ0 : 0 < κ) (good : (δ.base h).IsGood Θ) (entries : ∀ b : Deg H, Cvx b.1 → ∀ i j, π.app b i j ∈ Set.range φ)
    (poles : (S.weak O).Steady (S.cut O π site full false)) (unit : ∀ m, Lift.IsUnitTest (𝕐.all.rich H) (Θ.D.κ m) (Θ.D.h m) fun _ _ _ _ E => Θ.D.t E / κ) :
    letI X := δ.part fun b => (Mx.lin (π.app (b + S.o))).ker
    δ.ρ.Keeps Θ.pole X → (∀ t ∈ Icc 1 N, koszul Θ.𝔹 (Generic.Part.mod ⊤ X) (t • Θ.𝔹.h) ≤ .ofReal η) →
    |Θ.D.bracket (R := fun m => (O.𝕋 m).base.Cᵐᵒᵖ) 1 (ρ.mod (S.plain O (δ.base h) ⊤) (S.plain O (δ.base h) X)) - v| ≤ e →
    letI e := κ * ((Generic.Scale.slack d + 1) * (N * (2 * η))) + (5 * Generic.reach d ^ 2 * N + 1) * (2 * η) + e
    ∀ᶠ m in Θ.D.𝒰, Lift.RoundingTestNear (Θ.D.κ m) (Θ.D.h m) ((Q'.twist S.cv).module h c m) (Θ.D.t ·) (N * (2 * η)) v e ∧
      Lift.HasRounding (Θ.D.κ m) (Θ.D.h m) ((Q'.twist S.cv).cone h c m) Θ.D.t (N * (2 * η)) v e := by
  have rows {b : Deg H} (q : Cvx b.1) (v) : v ∈ (δ.part fun b => (Mx.lin (π.app (b + S.o))).ker).row b ↔ π.app (b + S.o) *ᵥ φ ∘ δ.C.val q v = 0 :=
    δ.mem_part (Z := fun b => (Mx.lin (π.app (b + S.o))).ker) (fun {a b s} i v (l : π.app _ *ᵥ v = 0) => (Matrix.mulVec_mulVec ..).trans <| (congrArg (· *ᵥ v)
      (π.comm (Joins.twist (a := a) (b := b) (s := (moveHom Λ.J <| s ·)) ⟨i.1, i.2, (Inner.move_mem Λ.J <| i.3 ·)⟩ S.cv))).trans (by simp only [← Matrix.mulVec_mulVec, l, Matrix.mulVec_zero])) q
  generalize δ.part (fun b => (Mx.lin (π.app (b + S.o))).ker) = X at rows ⊢
  intro keeps flaws le
  obtain ⟨top, flawed, same⟩ := S.regular_cut (K := K) O (δ.base h) π site full good keeps.shuts poles
    (fun q v => (mem_coneBase (C := δ.C) (e := A.ι.toRingHom.comp φ.toRingHom) (X := ⊤) (T := 0) ((R.twist S.cv).farChart h Λ.J) _ q (fun _ => iff_of_true trivial (by simp)) v).2 (by simp))
    (fun {b} q => by
      obtain ⟨T, e⟩ : ∃ T : Matrix _ _ _, T.map φ = π.app (b + S.o) := by choose T e using entries (b + S.o) (q.add S.cv); exact ⟨T, Matrix.ext e⟩
      rw [← e]
      refine mem_coneRows (C := δ.C) (e := A.ι.toRingHom.comp φ.toRingHom) (X := X) (T := T) ((R.twist S.cv).farChart h Λ.J) _ q fun v => ?_
      rw [rows q, ← e, ← φ.injective.comp_left.eq_iff (a := T *ᵥ _)]; exact Eq.congr (funext (φ.toRingHom.map_mulVec _ _)).symm (by simp)) η0 flaws
  rw [same (FormsAsCovers.Summit.Robustness.Ranks.IsRank.mono (Θ.D.extends_bracket (fun m => (O.𝕋 m).base.Cᵐᵒᵖ) 1).toIsRank wide) ρ] at le
  have cv (m a) (k : a ∈ Generic.window (Θ.D.κ m) (Θ.D.h m) (Generic.reach d)) : Cvx a.1 :=
    (FormsAsCovers.Summit.Prime.Lift.window_nef (Θ.D.ample m).nef (fun y u => ⟨(Θ.D.small m).2 y u, (S.weak O).tiny m y u⟩) k).1
  refine Eventually.and (Lift.value_of_near_module d (D := Θ.D) (M := S.weak O) (S := S.cut O π site full false) (T := S.cut O π site full true)
    (R := fun m => (O.𝕋 m).base.Cᵐᵒᵖ) (L := fun m => (Op (c.Λ m).L)ᵐᵒᵖ) (V := fun m => (((Q'.cone h c m).twist S.cv).map (O.φ m)).module)
    (U := fun m => (Q'.twist S.cv).module h c m) ρ wide ⟨poles, top, flawed⟩ ⟨by positivity, κ0⟩ unit (.of_forall fun m => ?_)
    (fun m _ _ _ _ a b s k => gauge_coneMap ((Q'.cone h c m).twist S.cv) (O.φ m) (fun i => cv m _ (a i).2) (fun i => cv m _ (b i).2) k) le) ?_
  · have k := casts_pull (π.onto (h := h) S.cv c m (O.φ m) site (full m)) (η := N * (2 * η)) (by positivity) (cv m)
    exact ⟨k.1, top.isOnto _ m, k.2⟩
  obtain ⟨E, deep, rounds⟩ := ρ.less wide poles top (by positivity) flawed
  filter_upwards [rounds, Generic.abs_rank_sub (Θ.D.extends_bracket (fun m => (O.𝕋 m).base.Cᵐᵒᵖ) 1) deep (rounds.mono fun _ => And.right) η0] with m ⟨cast, round⟩ close
  obtain ⟨g, onto, comm, row⟩ := (π.onto (h := h) S.cv c m (O.φ m) site (full m)).exists_maps
  have last {x y : ℝ} (p : |x - ((1 : ℤˣ) : ℤ) * y| ≤ 3 * Generic.reach d ^ 2 * (N * (2 * η)) + η) (q : |x - v| ≤ e) :
      |y - v| ≤ κ * ((Generic.Scale.slack d + 1) * (N * (2 * η))) + (5 * Generic.reach d ^ 2 * N + 1) * (2 * η) + e := by
    have slack : 0 ≤ Generic.Scale.slack d := by have := Transport.cost_twist_constant_pos d (Generic.reach d); rw [Generic.Scale.slack_def]; positivity
    rw [Units.val_one, Int.cast_one, one_mul, abs_sub_comm] at p
    linarith only [abs_sub_le y x v, p, q, η0, show 0 ≤ κ * ((Generic.Scale.slack d + 1) * (N * (2 * η))) by positivity, show 0 ≤ (Generic.reach d : ℝ) ^ 2 * N * η by positivity]
  exact ⟨_, inferInstance, inferInstance, O.φ m, _, E m, Rays.casts_onto (Z := (((Q'.cone h c m).twist S.cv).map (O.φ m)).module)
    ⟨fun a => ModuleCat.ofHom (g a (cv m a a.2)), fun a b _ k => ModuleCat.hom_ext (LinearMap.ext (comm _ _ k))⟩ (fun a => ⟨onto _ _, row ⊥ (cv m a a.2), row ⊤ (cv m a a.2)⟩) cast,
    round, last close le⟩

end FormsAsCovers.Summit.Prime.Inner.Folding.AdaptedToRay
