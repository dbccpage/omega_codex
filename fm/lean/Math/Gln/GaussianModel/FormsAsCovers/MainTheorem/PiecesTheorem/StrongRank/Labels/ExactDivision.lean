import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.BaseAtlas

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Term
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Variety Filter Powers Model Model.Over Yoneda
open Main
open Closed (IsCover)
open FormsAsCovers.Near.Diagonal (Base)
open UltraPower (diag)
variable {G : Main.Given} {C : Main.Choices G} {Q : Fin 2 → C.T.P → ℝ} {H : (convex C.Top).Convex} (F : C.Frame Q H)

set_option maxHeartbeats 800000 in
theorem exists_exactFlow (n) (α β : ℕ) {f : ℚ≥0} (f0 : 0 < f) : ∃ ρ : Fin 2 → ℚ, (∀ j, 0 < ρ j) ∧
    ((β + 1) * (ρ 0 * Real.log 2) = f * (legUnit * F.N' n) ∧ (α + 1) * (ρ 1 * Real.log 2) = legUnit * ⌈Real.exp (F.L n / 9)⌉₊ * F.N n) ∧ ∀ (deg : ℝ × ℝ →ₗ[ℝ] Deg H) {k} (φ : Fin 2 → C.top.E k),
    (∀ j q, C.top.val k q (φ j) = C.T.val (C.place 0 q) (C.target.square.full.hom.exp (C.target.square.full.holds.half j))) →
    (∀ v, (deg v).1 = C.base.pull (poles ((marked C.holds).flow ρ) v) ∘ C.place 0) → ∃ Λ : ℝ × ℝ →ₗ[ℝ] Deg H,
      (α + 1 : ℝ) • Λ (1, 0) = F.frame.slow.deg n ∧ (β + 1 : ℝ) • Λ (0, 1) = F.frame.deg (Products.Lat.Dir.fast.by f) n ∧ 
        ∀ a b : ℕ, ∃ ψ : C.top.E k, ∀ q, C.top.val k q ψ = (Λ (a, b) - deg (b, a)).1 q := by
  obtain ⟨⟨N, N', x, y⟩, p, q, -⟩ := And.intro (F.rational n) (F.pos n)
  rw [x, Rat.cast_pos] at p; rw [y, Rat.cast_pos] at q
  obtain ⟨ρ, pos, a, b⟩ : ∃ ρ : Fin 2 → ℚ, (∀ j, 0 < ρ j) ∧ ρ 0 = 2 * f * N' / (β + 1) ∧ ρ 1 = 2 * ⌈Real.exp (F.L n / 9)⌉₊ * N / (α + 1) :=
    ⟨![_, _], Fin.forall_fin_two.2 ⟨by dsimp; positivity, by dsimp; positivity⟩, rfl, rfl⟩
  refine ⟨ρ, pos, by rw [a, b, x, y, legUnit]; push_cast; constructor <;> field_simp,
    fun deg k φ val eq => ⟨.coprod (.toSpanSingleton ℝ _ ((α + 1 : ℝ)⁻¹ • F.frame.slow.deg n)) (.toSpanSingleton ℝ _ ((β + 1 : ℝ)⁻¹ • F.frame.deg (Products.Lat.Dir.fast.by f) n)),
    by simp [α.cast_add_one_ne_zero], by simp [β.cast_add_one_ne_zero], fun i j => ⟨-((j * ρ 0) • φ 0 + (i * ρ 1) • φ 1), fun t => ?_⟩⟩⟩
  simp only [LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply, Products.Lat.Frame.deg_by, Products.Lat.Frame.dir, Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul, F.fast, F.slow, eq,
    Prime.Term.poles_flow _ (pos · |>.le), Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Function.comp, smul_eq_mul, map_neg, map_add, map_rat_smul, Rat.smul_def, val]
  erw [Total.pull_poles, Total.half_eq, Total.half_eq]
  simp only [a, b, x, y, Matrix.cons_val, Choices.fast, Choices.slow, Scene.pr, legUnit]; push_cast; ring

variable {A : C.base.counted.Atlas} {f : A.model.Lower C.top (C.base.pull · ∘ C.place 0)} {𝔽 : CoverField C.L} [IsCover 𝔽] {Y : C.top.Over} {i : Op (Far.Const C.L) →ₒ Y.flat.C}
  {home : ClosureSquareData i} (B : Footing C.toScene A 𝔽)

def Floor.IsExact (Φ : Floor (Y := Y.flat) H f home 𝔽) (n : F.ι) (α β : ℕ) (t : ℚ≥0) : Prop :=
  (β + 1) * (Real.exp Φ.guest.s * Real.log 2) = t * (legUnit * F.N' n) ∧ (α + 1) * (Real.exp Φ.guest.t * Real.log 2) = legUnit * ⌈Real.exp (F.L n / 9)⌉₊ * F.N n

set_option maxHeartbeats 2400000 in
theorem Footing.exists_exact (same : (diag late).comp ((diag late).comp (baseConstsEmbedding Y.flat (marked C.holds) f)) = i) {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
    [T2Space Γ] (z : Zone (Weil C.L) Γ) {rows shared : Set Site} (count : (rows ∪ shared).Countable) (apart : Disjoint rows shared) (inf : rows.Infinite) (n α β) {t : ℚ≥0} (t0 : 0 < t) :
    ∃ Φ : Floor (Y := Y.flat) H f home 𝔽, B.Flows (fun r => (.log (r 0), .log (r 1))) Φ ∧ Φ.IsExact F n α β t ∧ Nonempty (Φ.Steps F n α β t) := by
  let times (r : Fin 2 → ℚ) : ℝ × ℝ := (.log (r 0), .log (r 1))
  obtain ⟨⟨ρ, pos, exact, flow⟩, k, mem⟩ := And.intro (exists_exactFlow F n α β t0) B.base.units
  obtain ⟨φ, val⟩ : ∃ φ : Fin 2 → C.top.E k, ∀ j q, C.top.val k q (φ j) = C.T.val (C.place 0 q) (C.target.square.full.hom.exp (C.target.square.full.holds.half j)) :=
    ⟨fun j => f.exp k ⟨_, mem j⟩, fun j q => (congrFun (f.val k ⟨_, mem j⟩) q).trans (Total.pull_exp C.target.square.full _ _)⟩
  have eq (v q) : C.base.pull (poles ((marked (W := C.base.counted) (C.holds.restrict B.le B.𝓣)).flow ρ) v) (C.place 0 q) =
      v.1 * ρ 0 * max (C.top.val k q (φ 0)) 0 + v.2 * ρ 1 * max (C.top.val k q (φ 1)) 0 := by
    rw [poles_flow _ (pos · |>.le), val, val]; exact Total.pull_poles C.target.square.full (v.1 * ρ 0, v.2 * ρ 1) _
  have unit (ψ : C.top.E k) : Limit.IsConvex (C.top.val k · ψ) := C.top.isConvex (Toric.isPolytope_lin ψ)
  have leg (j) : (fun q => max (C.top.val k q (φ j)) 0) ∈ Deg H := by
    have := F.pos n; have := this.1; have := (F.pos n).2.1
    have k : ∀ j, ![C.fast, C.slow] j ∘ C.place 0 ∈ Deg H := Fin.forall_fin_two.2
      ⟨(Submodule.smul_mem_iff _ (by positivity)).1 (F.fast n ▸ (F.frame.fast.deg n).2), (Submodule.smul_mem_iff _ (by positivity)).1 (F.slow n ▸ (F.frame.slow.deg n).2)⟩
    exact Set.mem_of_eq_of_mem (funext fun q => by simp only [Pi.add_apply, val, Total.half_eq]; fin_cases j <;> rfl)
      ((Deg H).add_mem ((Deg H).smul_mem (Real.log 2) (k j)) (val_mem_deg C.top H (φ j)))
  have dom (v) : C.base.pull (poles ((marked (W := C.base.counted) (C.holds.restrict B.le B.𝓣)).flow ρ) v) ∘ C.place 0 ∈ Deg H :=
    Set.mem_of_eq_of_mem (funext (eq v)) ((Deg H).add_mem ((Deg H).smul_mem (v.1 * ρ 0) (leg 0)) ((Deg H).smul_mem (v.2 * ρ 1) (leg 1)))
  obtain ⟨K, big, low⟩ := exists_polarisation B.base
  obtain ⟨_, ⟨a, b⟩, U, Λ, E, line, rfl⟩ := Term.exists_floor f (C.holds.restrict B.le B.𝓣) home (by rw [← same]; exact congrArg ((diag late).comp <| (diag late).comp ·) (baseConstsEmbedding_restrict ..))
    B.base (B.flows ρ pos).1 dom big low z count apart inf (times ρ).1 (times ρ).2
  obtain ⟨Θ, x, y, e⟩ := flow ((B.flows ρ pos).1.baseComparison₂ U Λ dom).deg φ val fun _ => rfl
  have pencil (j) {v} (p : 0 ≤ v) (h : ∀ x : Fin 2 → ℝ, v.1 * ρ 0 * x 0 + v.2 * ρ 1 * x 1 = ρ j * x j) : Generic.IsPencil Y.flat.flat (((B.flows ρ pos).1.baseComparison₂ U Λ dom).deg v) :=
    isPencil_leg _ (φ := ρ j • φ j) (((B.flows ρ pos).1.baseComparison₂ U Λ dom).isConvex p) fun q => ((eq v q).trans (h fun j => max (C.top.val k q (φ j)) 0)).trans <| by
      rw [map_rat_smul, Rat.smul_def, mul_max_of_nonneg _ _ (Rat.cast_nonneg.2 (pos j).le), mul_zero, max_comm]
  exact ⟨_, ⟨ρ, pos, U, Λ, dom, E, line, rfl, Prod.ext a b⟩, 
    ⟨(congrArg ((β + 1 : ℝ) * ·) (congrArg (· * Real.log 2) ((congrArg Real.exp a).trans (Real.exp_log (Rat.cast_pos.2 (pos 0)))))).trans exact.1,
      (congrArg ((α + 1 : ℝ) * ·) (congrArg (· * Real.log 2) ((congrArg Real.exp b).trans (Real.exp_log (Rat.cast_pos.2 (pos 1)))))).trans exact.2⟩,
    ⟨Θ, x, y, fun a b => (e a b).elim fun ψ e => ⟨Ends.mem_principal e, (unit ψ).congr e,
      (unit (-ψ)).congr fun q => by rw [map_neg, e]; exact neg_sub ..⟩,
    ⟨pencil 0 (by simp [Prod.le_def]) (by simp), pencil 1 (by simp [Prod.le_def]) (by simp)⟩, (B.flows ρ pos).2, exists_polarisation (B.flows ρ pos).1⟩⟩

end FormsAsCovers.Summit.Prime.Term
