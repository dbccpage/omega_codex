import Gln.GaussianModel.Varieties.Descent.Ultrapower.DoubleUltrapower
import Gln.GaussianModel.Varieties.Relation.RelationVanishing

namespace GaussianVarieties.Return
open GaussianCohomology Filter Topology GaussianFoundations.Laurent Marked Omega Germs
open RamanujanBound (IsHard)

variable {S : Blocks} {F R α : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [IsHard (lin F)] [IsHard (lin R)] [Fintype α] [DecidableEq α]
  {γ : Germs F R} [γ.HasSections]

variable {V : Ultrafilter ℕ} {W W₁ W₂ : Problem S (UltraPower F V) α} {W' : Bool → Problem S (UltraPower F (iterated V V)) α} {δ x y r : ℝ}
  {φ : Bool → (γ.ultra V).Hom (γ.ultra (iterated V V))} (sides : ∀ b x, (φ b).emb (UltraPower.mk V x) = UltraPower.mk _ (x <| side b ·))
  {μ : ∀ ⦃α : Type⦄ [Fintype α], Problem S (UltraPower F V) α → ℝ} (t : (γ.ultra V).Test (2 * S.room) μ)
  (kills : ∀ W : Problem S F Unit, γ.RegularFrom (2 * S.room) W → μ (W.map (γ.toUltra V).emb) = 0) (d : δ ∈ Set.Ioc 0 1)
include sides t kills d

local notation "γ₁" => ultra γ V
local notation "γ₂" => ultra γ (iterated V V)

theorem val_eq (h : (γ₁).Setting fun _ : Unit => W) (h' : (γ₂).Setting W') (eq : h'.B = h.B)
    (tgt : ∀ p c g, (γ₁).IsModel ((γ₁).scale S) (h.target true) c g →
      (γ₁).IsModel ((γ₁).scale S) (h.target p) c g ∧ (γ₂).IsModel ((γ₂).scale S) (h'.target p) c ((φ p).emb <| g ·))
    (a : (γ₁).Val (2 * S.room) μ (Blocks.Spot.dual δ) ((γ₁).type ((γ₁).scale S) h.source) x)
    (b : (γ₁).Val (2 * S.room) μ (Blocks.Spot.dual δ) ((γ₁).type ((γ₁).scale S) (h.target true)) y) : x = y := by
  obtain ⟨c, ⟨⟨_, G, -, mg⟩, one⟩, ⟨-, two⟩, ⟨f, mf⟩, ⟨-, vx⟩, -, vy⟩ := (h.eventually_models.and (h'.eventually_models.and
    (tendsto_natCast_atTop_atTop.eventually ((eventually_source γ (h.good.le_tw 1).1).and ((a.eventually t).and (b.eventually t)))))).exists
  replace mf : IsSource γ₁ h.B.src c (germ V fun _ => f) := source_map (γ.toUltra V) mf
  obtain ⟨g, mg⟩ := (germ_surjective V).exists.1 ⟨_, mg true⟩
  obtain ⟨low, onto⟩ := one _ _ mf fun p => (tgt p _ _ mg).1
  have cross := (two _ _ (source_map (B := h'.B.src) (φ true) (eq ▸ mf)) fun p => (tgt p _ _ mg).2).1
  simp only [sides] at cross
  have self : Low (germ V fun _ => f) (germ V g) (best (germ V fun _ => f) (germ V g)) := fun s ε p =>
    let ⟨u, η, p, k⟩ := low s ε p; ⟨u, η, p, fun ψ c w => best_le.2 (k true ψ c w)⟩
  obtain ⟨κ, type⟩ := exists_rational self fun b s ε p => let ⟨u, η, p, k⟩ := cross s ε p; ⟨u, η, p, fun ψ c w => best_le.2 (k b ψ c w)⟩
  obtain ⟨rx, rfl⟩ := vx _ mf.type_eq
  obtain ⟨ry, rfl⟩ := vy _ mg.type_eq
  obtain ⟨reg, e⟩ := of_best t rx ry self (fun _ l => let ⟨c, G, m, tr⟩ := (γ₁).exists_transverse d l; ⟨c, G, m, fun ε p => (onto G tr true ε p).mono fun _ => best_le.2⟩) type
  rw [show tuple _ (germ V fun _ => κ) = (tuple (Blocks.Spot.dual δ) κ).map (γ.toUltra V).emb by simp only [tuple, Conds.problem, Problem.map, ← Set.range_comp]; rfl] at reg e
  rw [sub_eq_zero.1 (e.trans (kills _ ⟨countable_tuple, by simpa using reg.2⟩))]

theorem mul_eq_zero_of_worth {N N' b L C grid} {B : Heart.Probes R S.width} (good : B.Good S L C (2 * S.room) grid) (le : b ≤ L) (same : ∀ p, Same (φ p) N W ((N' : Bool → ℕ) p) (W' p))
    (one : (γ₁).RegularFrom S.room W ∧ (γ₁).Lipschitz W b L L ∧ (γ₁).IsKernel W L)
    (two : ∀ p, (γ₂).RegularFrom S.room (W' p) ∧ (γ₂).Lipschitz (W' p) b L L ∧ (γ₂).IsKernel (W' p) L)
    (bal : (γ₂).Balanced W' (fun p => (if p then 1 else -1) * N' p) b L) (w : (γ₁).ToricBundleValue μ W δ (B.mid.tw 1 + b) (B.mid.cx.d 0) r) : N * r = 0 := by
  obtain ⟨x, src⟩ := exists_free t d (Fin 2) B.src (good.le_tw · |>.1)
  obtain ⟨y, tgt⟩ := exists_free t d Unit B.tgt (good.le_tw · |>.2.1)
  have idem (N : ℕ) : ∀ᶠ η : ℝ in 𝓝[>] 0, ∃ e : R, e * e = e ∧ ‖e‖ = η * N ∧ ‖e‖ ≤ 1 ∧ ‖e‖ * (L * C) ≤ 1 := by
    have small (c : ℝ) : ∀ᶠ η in 𝓝[>] 0, η * c ≤ 1 := nhdsWithin_le_nhds (((continuous_mul_const c).tendsto' 0 0 (zero_mul _)).eventually_le_const one_pos)
    filter_upwards [small N, small (N * (L * C)), self_mem_nhdsWithin] with η a b (p : 0 < η)
    exact (exists_idempotent R (by positivity) a).imp fun _ ⟨i, n⟩ => ⟨i, n, n ▸ a, by rwa [n, mul_assoc]⟩
  have : ∀ᶠ η : ℝ in 𝓝[>] 0, x = y + η * N * r := by
    filter_upwards [idem N, eventually_all.2 (idem <| N' ·), self_mem_nhdsWithin] with η ⟨e, i, n, small⟩ all (pos : 0 < η)
    choose e' i' n' small' using all
    let h : (γ₁).Setting fun _ : Unit => W := ⟨b, L, B, C, grid, fun _ _ => e, le, good, fun _ => one.1, fun _ => one.2.1, fun _ => one.2.2, fun _ _ => i, by simpa,
      fun _ _ _ _ => .of_forall fun _ => .of_forall fun _ _ _ _ _ => by simp only [sub_self, zero_mul, Finset.sum_const_zero, abs_zero]; positivity⟩
    have diff (k) : ‖if k = true then e' k else 0‖ - ‖if k = false then e' k else 0‖ = η * ((if k then 1 else -1) * N' k) := by cases k <;> simp [n']
    let h' : (γ₂).Setting W' := ⟨b, L, B, C, grid, fun p k => if k = p then e' k else 0, le, good, (two · |>.1), (two · |>.2.1), (two · |>.2.2), by simp +contextual [i'],
      by simp [small'], fun t l ε p => (bal t l _ (div_pos p pos)).mono fun _ h => h.mono fun i h _ _ _ w => by
        simp only [diff, mul_assoc η, ← Finset.mul_sum]; grw [abs_mul, h w, abs_of_pos pos, ← mul_assoc, mul_div_cancel₀ _ pos.ne']⟩
    rw [val_eq sides t kills d h h' rfl (fun p _ _ m => ⟨m, target_map (φ p) h h' rfl pos (same p) rfl n (by cases p <;> simp [h', n']) m⟩) src (h.val_target t tgt (fun _ => w) true),
      Fintype.sum_unique, ← n]
  obtain ⟨η, a, p⟩ := (this.and self_mem_nhdsWithin).exists
  obtain ⟨η', b, -, l⟩ := (this.and (Ioo_mem_nhdsGT p)).exists
  exact mul_left_cancel₀ (sub_pos.2 l).ne' (by linarith)

theorem smoothed_eq_zero {a₀ steps N N₂} (reg : (γ₁).RegularFrom a₀ W) (ne : steps ≠ []) (first : a₀ + S.room ≤ (List.getLast steps ne : ℕ × ℝ).1)
    (all : ∀ s ∈ steps, 2 * S.room ≤ s.1 ∧ 0 < s.2 ∧ s.2 ≤ 1) (null : (γ₂).NullAfter (fun p : Bool => if p then 1 else -1) (fun p => W.map (φ p).emb) steps)
    (gen : (γ₁).Generated W steps) (gen' : ∀ p, (γ₂).Generated (W.map (φ p).emb) steps)
    (s : (γ₁).IsSmoothed S.room W steps N W₁) (pos : 0 < N) (last : (γ₁).IsSmoothed S.room W₁ [(2 * S.room, δ)] N₂ W₂) (pos₂ : 0 < N₂) : μ W₂ = 0 := by
  choose N' pos' W' s' using fun p => (regular_map (φ p) reg).exists_smoothed ne first all
  obtain ⟨_, N₂, _, rfl, ⟨rfl, rfl⟩, -, -, -, o⟩ := last.built
  suffices ∑ _ : Unit, (N : ℝ) * (N₂ * μ W₂) = 0 by simpa [pos.ne', show N₂ ≠ 0 by omega]
  refine sum_mul_eq_zero_of_isOmega (c := fun _ : Unit => N) (fun _ => s.1) ?_ t d le_rfl fun _ => ⟨o, last.1⟩
  filter_upwards [s.lipschitz pos gen, eventually_all.2 fun p => (s' p).lipschitz (pos' p) (gen' p), null.balanced s'] with b x y z
  filter_upwards [x, eventually_all.2 y, z, eventually_ge_atTop b, tendsto_natCast_atTop_atTop.eventually ((s.isKernel ne).and (eventually_all.2 fun p => (s' p).isKernel ne))]
    with L x y z le k B C grid good r w
  exact (Fintype.sum_unique _).trans (mul_eq_zero_of_worth sides t kills d good le (fun p => same_smoothed _ s (s' p) reg.1 (by grind)) ⟨s.1, x, k.1⟩ (fun p => ⟨(s' p).1, y p, k.2 p⟩) z (w _))

end GaussianVarieties.Return
