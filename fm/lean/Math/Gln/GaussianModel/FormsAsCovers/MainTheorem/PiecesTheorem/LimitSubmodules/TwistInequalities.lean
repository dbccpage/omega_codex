import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.UnitShift
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.RaySubspaces

noncomputable section
namespace FormsAsCovers.Summit.Prime.Ends
open QuaternionForms hiding len img
open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Variety Filter Topology Model Model.Over FormsAsCovers.Tuples
open Grand.Limit (Divisors)
open Yoneda hiding stack blocks along
open Products (GradedSubmodules)
open Inner.Folding (fresh)

local notation "I" => ℕ × ℕ × ℕ

variable {F Ω P ρ κ α : Type} [OpField F] [OpField Ω] [Divisors P] [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] [Fintype α] {d : ℕ} {X : Model P d} {Y : X.Over}
  {H : (convex P).Convex} [Consts Y.C F] {S : Exchange Y.C F} (T : NearSectionPair H S) {V : Wide Y H} (K : ∀ a, Submodule Y.flat.Cᵐᵒᵖ (V.obj a)) {g h o : Deg H} {l : ρ → ℕ} {U : Set Site}

def gap {a} (A B : Submodule Y.flat.Cᵐᵒᵖ (V.obj a)) : ℝ := (Rk A B).toReal + (Rk B A).toReal

def piece (a : ρ → Deg H) (Z : Submodule Y.flat.Cᵐᵒᵖ (∀ r, V.obj (a r))) (r : ρ) (b : Deg H) := K b ⊔ Z.map (nearSectionMul V _ b 1 ∘ₗ .proj (φ := fun r => V.obj (a r)) r)

section
variable (Z : ∀ a : ℕ, Submodule Y.flat.Cᵐᵒᵖ (V.obj (g + a • h)))

def length (a : ℕ) : ℝ := (Rk (Z a) (K _)).toReal

def rankOn (b : κ → ℕ) (x : Matrix κ κ (Subring.center Y.Ring)) : ℝ :=
  excess K (g + b · • h) ((Submodule.pi .univ (Z <| b ·)).map (nearSectionBlockMap V (fun _ => .id) (g + b · • h) (g + b · • h) (Y.steady <| x · ·)))

def Kept (q : ℕ) (J : Site ↪ Site) : Prop := ∀ ⦃a b⦄, a ≤ q → b ≤ q → ∀ s ∈ Y.all.sec ↑(b • h - a • h), Z a ≤ (Z b).comap (nearSectionMul V _ _ (acting T (QuaternionForms.move J fun _ => s)))

theorem nearSectionBlockMap_one (a : κ → Deg H) : nearSectionBlockMap V (fun _ => .id) a a (Y.steady <| (1 : Matrix κ κ (Subring.center Y.Ring)) · ·) = .id := LinearMap.ext fun v => funext fun i => by
  rw [nearSectionBlockMap_apply, Fintype.sum_eq_single i fun _ n => by simp [n.symm], Matrix.one_apply_eq, Subring.coe_one, map_one, nearSectionMul, sub_self, Tests.Filtration.of_one, RamanujanBound.GrMod.act_one]; rfl

theorem rankOn_one [∀ a, IsLat Y.flat.C (V.obj a)] (b : κ → ℕ) : rankOn K Z b 1 = ∑ i, length K Z (b i) := by
  rw [rankOn, nearSectionBlockMap_one, Submodule.map_id, excess, Rk.pi]; exact ENNReal.toReal_sum fun _ _ => Rk_finite _ _

end

variable (Y H) in
structure Term where
  (C ε δ ζ η l cost : ℝ)
  q : ℕ
  margin : ℕ
  step : ℕ
  h : Deg H
  g : ℕ → Deg H
  μ : ℕ → ℝ
  x : Fin (d + 1) → Subring.center Y.Ring

variable (E : Term Y H)

def Term.Obeys (sol : ∀ i, Submodule Y.flat.Cᵐᵒᵖ (V.obj (E.g i + 0 • E.h))) (γ : ℝ) (model : ∀ i (a : ℕ), Submodule Y.flat.Cᵐᵒᵖ (V.obj (E.g i + a • E.h))) : Prop :=
  ∀ᶠ i in atTop, ∀ (Z : ∀ a : ℕ, Submodule Y.flat.Cᵐᵒᵖ (V.obj (E.g i + a • E.h))) J, (∀ a, K _ ≤ Z a) → Kept T Z E.q J → gap (Z 0) (sol i) ≤ E.ζ * E.μ i →
    letI e := length K Z E.q - E.l * length K Z 0; letI y := E.C * (e + (E.C * E.ε + 2 * E.δ) * E.μ i)
    (γ - 2 * E.δ) * E.μ i ≤ e ∧ (∀ a ≤ E.q, gap (Z a) (model i a) ≤ y) ∧ ∀ a, E.margin ≤ a → a + E.margin ≤ E.q →
      rankOn K Z (fun U : Finset (Fin (d + 1)) => a + U.card * E.step) 1 - 2 * rankOn K Z (a + ·.card * E.step) (.of (RamanujanBound.Koszul.coef E.x)) ≤ E.cost * (y + E.η * E.μ i)

variable {T K E} [Serves Y.C F] {B : Ground} {A : B.Tame tripleUltrafilter} {N : Sites T A} {M : Y.Mod H} {R : GradedSubmodules M} [∀ a, IsLat Y.flat.C (V.obj a)] {J : Lim M V}

omit [Consts Y.C F] [Serves Y.C F] [∀ a, IsLat Y.flat.C (V.obj a)] in
theorem keeps_rel (fills : ∀ a, J.Fills (R.1 a) (K a)) {a b : Deg H} {s} (m : s ∈ Y.all.sec ↑(b - a)) (γ : 𝔖) : K a ≤ (K b).comap (nearSectionMul V a b (γ • Y.steady s)) := fun _ k => by
  obtain ⟨v, mem, rfl⟩ := ((fills a).2 _).1 k
  replace m := Y.hasSwaps.copy γ m
  rw [steady_apply, ← seq_smul]; exact ((fills b).2 _).2 ⟨_, fun q => R.2 _ _ _ (mem q), (J.act (fun _ => m) (steady_mem m) v).symm⟩

omit [Serves Y.C F] in
theorem exists_acting (J : Site ↪ Site) (s : Y.Ring) : ∃ γ : 𝔖, acting T (QuaternionForms.move J fun _ => s) = γ • Y.steady s := by
  obtain ⟨a, i⟩ := exists_move_eq J fun _ : I => s
  obtain ⟨b, j⟩ := exists_move_eq T.free (a • fun _ : I => s)
  obtain ⟨c, k⟩ := exists_move_eq TestsBoundedBy.odd (Y.seq (b • a • fun _ : I => s))
  exact ⟨c * b * a, by rw [acting, i, j]; exact k.trans (by simp only [seq_smul, mul_smul, steady_apply])⟩

variable (σ : Scaled (Y := Y) (GradedSubmodules.quot R) N o (l · • E.h))

variable (E) in
structure Term.Twists (m : ℝ) where
  v : ℕ → ℕ × ℕ
  large : Tendsto v atTop atTop
  eq : ∀ᶠ i in atTop, E.g i - (o + T.deg (whole (v i))) ∈ principal Y H
  unit : Tendsto (fun i => σ.w / ((v i).1 * (v i).2) * E.μ i) atTop (𝓝 m)

variable {σ} {m : ℝ} (W : E.Twists σ m)

namespace Term.Twists

abbrev weight (i : ℕ) : ℝ := σ.w / ((W.v i).1 * (W.v i).2)

variable (K) in
def Shows (Z : ∀ i, Submodule Y.flat.Cᵐᵒᵖ (∀ r, V.obj (E.g i + l r • E.h))) (X : A.L.Sub Unit) : Prop := ∀ t : blocks Y (l · • E.h),
  Tendsto (fun i => W.weight i * excess K _ ((Z i).map (operator T V (E.g i) t))) atTop (𝓝 (rk (img (σ.G.fold t) X)))

omit [∀ a, IsLat Y.flat.C (V.obj a)] in
theorem shows [IsChain Y (l · • E.h)] (steady : IsSteady K) (Z : ∀ a b : ρ → Deg H, Submodule Y.flat.Cᵐᵒᵖ (∀ r, V.obj (a r))) {u X}
    (h : Ends.Shows K σ (fun v => Z (l · • E.h + o + T.deg v) (l · • E.h + o + T.deg (v + u))) X)
    (natural : ∀ v {p} (z : Shift Y p) {a b : ρ → Deg H} (e : ∀ r, a r - (l r • E.h + o + T.deg v) = p), (∀ r, b r - (l r • E.h + o + T.deg (v + u)) = p) →
      Z a b = (Z (l · • E.h + o + T.deg v) (l · • E.h + o + T.deg (v + u))).map (z.rows V e).toLinearMap) :
    W.Shows K (fun i => Z (E.g i + l · • E.h) (E.g i + l · • E.h + T.deg u)) X := fun t => (Tendsto.comp (h t) W.large).congr' <| W.eq.mono fun i ⟨z⟩ => by
  beta_reduce
  rw [natural (whole (W.v i)) z (a := (E.g i + l · • E.h)) (fun _ => by abel) fun _ => by rw [map_add]; abel,
    map_rows_map_odds_comm z _ (NearSectionPair.near_wide (T := T) (a := (l · • E.h + o)) (by rw [sub_self]; exact Sites.spread_near t)), steady.excess z]
  exact mul_div_right_comm ..

variable {W}

theorem Shows.tendsto {Z X} (h : W.Shows K Z X) (fills : ∀ a, J.Fills (R.1 a) (K a)) (k : ∀ᶠ i in atTop, IsFreshKept T U (Z i)) {f : κ → ρ} (inj : f.Injective) (x m) {b : κ → ℕ}
    (e : (l <| f ·) = b) : Tendsto (fun i => W.weight i * rankOn K (along T K U (Z i)) b (.of x)) atTop (𝓝 (rk (img (σ.G.fold (place f x m)) X))) :=
  (h _).congr' <| k.mono fun _ k => congrArg _ <| k.excess_place K inj x m e fun i j => by
    simpa only [one_smul] using keeps_rel fills (a := E.g _ + b j • E.h) (b := E.g _ + b i • E.h) (by rw [add_sub_add_left_eq_sub, ← e]; exact m i j) 1

theorem Shows.eventually_gap {Z Z' X X' r} (h : W.Shows K Z X) (h' : W.Shows K Z' X') (k : ∀ᶠ i in atTop, IsFreshKept T U (Z' i)) (le : ∀ i, Z i ≤ Z' i) {a} (e : l r = a)
    (near : dist X' X < E.ζ * m) : ∀ᶠ i in atTop, gap (along T K U (Z' i) a) (piece K _ (Z i) r _) ≤ E.ζ * E.μ i := by
  have one (g) : operator T V g (1 : blocks Y (l · • E.h)) = .id := LinearMap.ext fun v => funext fun r => by
    rw [operator_apply, Fintype.sum_eq_single r fun _ n => by simp [n.symm]]; simpa using wideMul_acting_one_apply T _ (v r)
  have t := (h' 1).sub (h 1)
  simp only [one, Submodule.map_id, σ.G.fold.map_one, Tuples.img_one, ← mul_sub] at t
  filter_upwards [k, t.eventually_lt (W.unit.const_mul E.ζ) (by linarith [dist_eq_two_mul_excess X X', dist_comm X X', exc_nonneg X X'])] with i k lt
  refine le_trans ?_ (lt_of_mul_lt_mul_left (lt.trans_eq (mul_left_comm ..)) (div_nonneg σ.pos.le (by positivity))).le
  subst e
  rw [piece, nearSectionMul, sub_self, Tests.Filtration.of_one, RamanujanBound.GrMod.act_one, ModuleCat.hom_id, LinearMap.id_comp]
  have low : K _ ⊔ (Z i).map (.proj r) ≤ along T K U (Z' i) (l r) := (sup_le_sup_left (Submodule.map_mono (le i)) _).trans (k.along_eq K r).ge
  rw [gap, Rk.eq_zero low, ENNReal.toReal_zero, add_zero, excess, excess, ← Rk.sup_self (Z' i), ← Rk.sup_self (Z i), ← Rk.add_of_le (sup_le_sup_right (le i) _) le_sup_right,
    ENNReal.toReal_add (Rk_finite _ _) (Rk_finite _ _), add_sub_cancel_right, k.along_eq]
  refine ENNReal.toReal_mono (Rk_finite _ _) ((Rk.sup_le_add ..).trans ?_)
  rw [Rk.eq_zero (X := K _) (Y := K _ ⊔ _) le_sup_left, zero_add]
  refine le_trans (Rk.mono (Submodule.map_mono le_sup_left) ?_) (Rk.map_le (.proj (φ := fun r => V.obj (E.g i + l r • E.h)) r) ..)
  rw [Submodule.map_sup, sup_comm]; exact sup_le_sup (by rintro _ ⟨v, m, rfl⟩; exact m r trivial) le_rfl

end Term.Twists

omit [Consts Y.C F] in
def cut (f : κ → ρ) : blocks Y (l · • h) := place f (1 : Matrix κ κ _) fun i j => by rw [Matrix.one_apply]; split; exacts [‹i = j› ▸ Y.all.one_mem_sub _, zero_mem _]

variable [IsChain Y (l · • E.h)] {φ : F →ₒ Ω} (Γ : Standard S φ T.reserved)

variable (K) in
structure Term.Twists.Good (X : A.L.Sub Unit) (γ : ℝ) (model : ∀ i (a : ℕ), Submodule Y.flat.Cᵐᵒᵖ (V.obj (E.g i + a • E.h))) where
  U : Set Site
  countable : U.Countable
  lies : On (B.rows ∪ N.site '' U) X
  keeps (s) : Lies (N.site '' U)ᶜ (σ.G.fold s) → Keeps (σ.G.fold s) X
  Z (i : ℕ) : Submodule Y.flat.Cᵐᵒᵖ (∀ r, V.obj (E.g i + l r • E.h))
  shows : W.Shows K Z X
  kept : ∀ᶠ i in atTop, IsFreshKept T U (Z i)
  system : ∃ (n : ℕ) (x : Fin (n + 1) → Fin (n + 1) → Matrix ρ ρ Y.flat.Fn) (u : ℕ × ℕ) (S : Set Site), S.Countable ∧ T.free ⁻¹' S ⊆ U ∧ (∀ j i r s, Lies S (x j i r s)) ∧
    (∀ j i, x j i ∈ T.near (l · • E.h + o) (whole u)) ∧ letI span (a b) := ⨆ s : fresh Y (l · • E.h) U, (solved K a b x 0).map (odds V a a (T.spread s.1))
    (∀ i, span (E.g i + l · • E.h) (E.g i + l · • E.h + T.deg (whole u)) = Z i) ∧ Ends.Shows K σ (fun v => span (l · • E.h + o + T.deg v) (l · • E.h + o + T.deg (v + whole u))) X
  r : ℕ → ℝ
  rank {κ : Type} [Fintype κ] [DecidableEq κ] {f : κ → ρ} : f.Injective → rk (img (σ.G.fold (cut f)) X) = ∑ i, r (l (f i))
  growth : (γ - 2 * E.δ) * m ≤ r E.q - E.l * r 0
  near : ∀ y > E.C * (r E.q - E.l * r 0 + (E.C * E.ε + 2 * E.δ) * m), ∀ᶠ i in atTop, ∀ a ≤ E.q, W.weight i * gap (along T K U (Z i) a) (model i a) ≤ y
  fault {f : Finset (Fin (d + 1)) → ρ} {a} (mem) : f.Injective → (∀ U, l (f U) = a + U.card * E.step) → E.margin ≤ a → a + E.margin ≤ E.q →
    rk (img (σ.G.fold (cut f)) X) - 2 * rk (img (σ.G.fold (place f (RamanujanBound.Koszul.coef E.x) mem)) X) ≤ E.cost * (E.C * (r E.q - E.l * r 0 + (E.C * E.ε + 2 * E.δ) * m) + E.η * m)

variable (K) in
structure Term.Twists.Pinned (X : A.L.Sub Unit) (γ : ℝ) (model : ∀ i (a : ℕ), Submodule Y.flat.Cᵐᵒᵖ (V.obj (E.g i + a • E.h))) extends W.Good K X γ model where
  {n : ℕ}
  (x : Fin (n + 1) → Fin (n + 1) → Op A.L × Matrix ρ ρ Y.flat.Fn) (u : ℕ × ℕ) (sites : Set Site)
  few : sites.Countable ∧ T.free ⁻¹' (sites ∪ TestsBoundedBy.odd '' sites) ⊆ U
  mem (j i) : x j i ∈ Sites.pairs Γ σ.G ∧ (x j i).2 ∈ T.near (l · • E.h + o) (whole u) ∧ ∀ r s, Lies sites ((x j i).2 r s)
  mover : ∃ θ : Y.flat.Fnˣ, θ.1 ∈ Y.wideSec 0 ∧ θ⁻¹.1 ∈ Y.wideSec 0 ∧ Lies sites θ.1 ∧ ∀ j i r s, od ((x j i).2 r s) = θ * (x j i).2 r s * θ⁻¹.1
  span (i) : ⨆ s : fresh Y (l · • E.h) U, (solved K (E.g i + l · • E.h) (E.g i + l · • E.h + T.deg (whole u)) (x · · |>.2) 0).map (operator T V (E.g i) s.1) = Z i
  inside : solve (fun i j => left (x i j).1) 0 ≤ inside X
  fills (t) : mass (⨆ s : fresh Y (l · • E.h) U, (solve (fun i j => left (x i j).1) 0).map (left (σ.G.fold (t * s.1)))) = rk (img (σ.G.fold t) X)

set_option maxHeartbeats 800000 in
theorem Term.Twists.exists_good [Fact (Sites.Injects σ.R)] (big : X.IsBig H) (taut : IsTaut M) (fills : ∀ a, J.Fills (R.1 a) (K a)) (clears : T.Clears) (last : ∃ r, l r = E.q) {root} (zero : l root = 0) {D c ζ u}
    (above : (D, D) ≤ u)
    (small : 6 * ζ < E.ζ * m) {p : ℝ → _ → Prop} (obeys : ∀ x : Fin (4 * size 1 c + 12 + 1) → Fin (4 * size 1 c + 12 + 1) → _,
      (∀ i j, x i j ∈ Sites.pairs Γ σ.G ∧ (x i j).2 ∈ T.near (l · • E.h + o) (whole (D, D))) → ∃ γ model, p γ model ∧
        E.Obeys T K (fun i => piece K _ (solved K (E.g i + l · • E.h) (E.g i + l · • E.h + T.deg (whole u)) (x · · |>.2) 0) root _) γ model)
    (count : U.Countable) {X Z : A.L.Sub Unit} (sub : ∀ s ∈ fresh Y (l · • E.h) U, Keeps (σ.G.fold s) X) (built : FormsAsCovers.Labels.Built (Sites.level Γ σ.G D) c Z) (near : dist X Z ≤ ζ) :
    ∃ X' γ model, dist X X' ≤ 4 * ζ ∧ p γ model ∧ Nonempty (W.Pinned K Γ X' γ model) := by
  obtain ⟨x, mem, ⟨Z, near, first⟩, U, count, h⟩ := exists_system σ big taut fills Γ clears count sub built near above
  obtain ⟨θ, θ₁, θ₂, moves⟩ := exists_odd fun j i : _ × ρ => (x j.1 i.1).2 j.2 i.2
  obtain ⟨S, -, few, both⟩ := (Nominal.lies (θ.1, fun j i r s => (x j i).2 r s)).exists_countable
  obtain ⟨const, lies⟩ := lies_prod.1 both
  obtain ⟨U', count, old, new⟩ : ∃ U' : Set Site, U'.Countable ∧ U ⊆ U' ∧ T.free ⁻¹' (S ∪ TestsBoundedBy.odd '' S) ⊆ U' :=
    ⟨_, count.union ((few.union (few.image _)).preimage T.free.injective), le_sup_left, le_sup_right⟩
  specialize h U' old count; clear old; rename' U' => U
  obtain ⟨⟨X', close, on, keeps, second, pin⟩, γ, model, good, obeys⟩ := And.intro h (obeys x mem)
  have quadrant := second
  have steady : IsSteady K := fun _ _ _ m => by simpa only [one_smul] using keeps_rel fills m 1
  have wide (v j i) := NearSectionPair.near_wide (T := T) (a := (l · • E.h + o)) (v := v) (w := v + whole u) (by rw [add_sub_cancel_left]; exact NearSectionPair.near_mono (whole_mono above) (mem j i).2)
  replace first := W.shows steady (solved K · · (x · · |>.2) 0) first fun v _ z _ _ e f => steady.solved z (wide v) f 0 e
  replace second := W.shows steady (fun a b => ⨆ s : fresh Y (l · • E.h) U, (solved K a b (x · · |>.2) 0).map (odds V a a (T.spread s.1))) second fun v _ z _ _ e f => by
    rw [steady.solved z (wide v) f 0 e, Submodule.map_iSup]
    exact iSup_congr fun s => map_rows_map_odds_comm z e (NearSectionPair.near_wide (T := T) (a := (l · • E.h + o)) (by rw [sub_self]; exact Sites.spread_near s.1)) _
  obtain ⟨sol, sols⟩ : ∃ sol : ∀ i, Submodule Y.flat.Cᵐᵒᵖ (∀ r, V.obj (E.g i + l r • E.h)),
    ∀ i, solved K (E.g i + l · • E.h) (E.g i + l · • E.h + T.deg (whole u)) (x · · |>.2) 0 = sol i := ⟨_, fun _ => rfl⟩
  simp only [sols] at first second obeys
  have le (i) : sol i ≤ ⨆ s : fresh Y (l · • E.h) U, (sol i).map (operator T V (E.g i) s.1) := le_iSup_of_le 1 fun v m => ⟨v, m, funext fun r => by
    rw [operator_apply, Fintype.sum_eq_single r fun _ n => by simp [n.symm]]; simpa using wideMul_acting_one_apply T _ (v r)⟩
  have kept : ∀ᶠ i in atTop, IsFreshKept T U (⨆ s : fresh Y (l · • E.h) U, (sol i).map (operator T V (E.g i) s.1)) := .of_forall fun i s m => iSup_le fun t => by
    have k := odds_spread_mul (V := V) (T := T) (E.g i + l · • E.h) (fun _ _ => add_sub_add_left_eq_sub ..) s t.1
    rw [← Submodule.map_le_iff_le_comap, ← Submodule.map_comp, ← k]; exact le_iSup_of_le ⟨_, mul_mem m t.2⟩ le_rfl
  obtain ⟨Z', e⟩ : ∃ Z : ∀ i, Submodule Y.flat.Cᵐᵒᵖ (∀ r, V.obj (E.g i + l r • E.h)), ∀ i, ⨆ s : fresh Y (l · • E.h) U, (sol i).map (operator T V (E.g i) s.1) = Z i := ⟨_, fun _ => rfl⟩
  simp only [e] at second le kept
  have pos (i) : 0 ≤ W.weight i := div_nonneg σ.pos.le (by positivity)
  have sum {κ : Type} [Fintype κ] [DecidableEq κ] {f : κ → ρ} (inj : f.Injective) :
      Tendsto (fun i => ∑ k, W.weight i * length K (along T K U (Z' i)) (l (f k))) atTop (𝓝 (rk (img (σ.G.fold (cut f)) X'))) :=
    (second.tendsto fills kept inj _ _ rfl).congr fun i => (congrArg _ (rankOn_one ..)).trans (Finset.mul_sum ..)
  let r (a) := limUnder atTop fun i => W.weight i * length K (along T K U (Z' i)) a
  have row {a} (h : ∃ r, l r = a) : Tendsto (fun i => W.weight i * length K (along T K U (Z' i)) a) atTop (𝓝 (r a)) :=
    h.elim fun t e => tendsto_nhds_limUnder ⟨_, by simpa only [e, Fintype.sum_unique] using sum (f := fun _ : Unit => t) fun _ _ _ => rfl⟩
  replace obeys := (obeys.and (kept.and (first.eventually_gap second kept le zero (by linarith [dist_triangle_left X' Z X])))).mono fun i ⟨h, k, gap⟩ =>
    (exists_avoid count).elim fun J d => h (along T K U (Z' i)) J (fun _ => le_sup_left) (fun a b _ le s m => by
      obtain ⟨⟨γ, e⟩, δ, f⟩ := And.intro (exists_move_eq J fun _ : I => s) (exists_acting (T := T) J s)
      have o := (lies_move J (Nominal.lies fun _ : I => s)).mono (Set.image_univ.trans_le d.subset_compl_right)
      rw [e] at f o ⊢
      exact along_keeps K (o.apply 0) (Y.hasSwaps.copy γ m) ((keeps_rel fills (by rwa [add_sub_add_left_eq_sub]) δ).trans_eq (by rw [← f]; rfl))) gap
  have growth := (row last).sub ((row ⟨_, zero⟩).const_mul E.l)
  have bound := (growth.add (W.unit.const_mul (E.C * E.ε + 2 * E.δ))).const_mul E.C
  refine ⟨X', γ, model, close, good, ⟨⟨U, count, on, keeps, Z', second, kept,
    ⟨_, (x · · |>.2), u, S, few, fun _ m => new (.inl m), fun j i r s => (((lies.apply j).apply i).apply r).apply s, fun j i => NearSectionPair.near_mono (whole_mono above) (mem j i).2, fun i => by rw [← e, ← sols], quadrant⟩, r, fun inj => tendsto_nhds_unique (sum inj) (tendsto_finsetSum _ fun _ _ => row ⟨_, rfl⟩),
    le_of_tendsto_of_tendsto (W.unit.const_mul _) growth (obeys.mono fun i h => ?_), fun y lt => (obeys.and (bound.eventually_le_const lt)).mono fun i ⟨h, k⟩ a le => ?_,
    fun {f a} mem inj e x y => le_of_tendsto_of_tendsto ((second.tendsto fills kept inj _ _ (funext e)).sub ((second.tendsto fills kept inj _ mem (funext e)).const_mul 2))
      ((bound.add (W.unit.const_mul E.η)).const_mul E.cost) (obeys.mono fun i h => ?_)⟩, x, u, S, ⟨few, new⟩,
    fun j i => ⟨(mem j i).1, NearSectionPair.near_mono (whole_mono above) (mem j i).2, fun r s => (((lies.apply j).apply i).apply r).apply s⟩,
    ⟨θ, θ₁, θ₂, const, fun j i r s => moves (j, r) (i, s)⟩, fun i => .trans (by rw [← sols]) (e i), pin.1, pin.2⟩⟩
  · linear_combination mul_le_mul_of_nonneg_left h.1 (pos i)
  · linear_combination mul_le_mul_of_nonneg_left (h.2.1 a le) (pos i) + k
  · change W.weight i * rankOn K _ _ 1 - _ ≤ _; linear_combination mul_le_mul_of_nonneg_left (h.2.2 a x y) (pos i)

end FormsAsCovers.Summit.Prime.Ends
