import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.GenericLengths

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over Matrix
open Grand.Limit (Divisors)
open Fintype (card)

theorem closure_linearise {R : Type} [Ring R] {S : Set R} {p : ∀ {α β : Type} [Fintype α] [Fintype β], Matrix α β R → Prop} (sign : ∀ s : SignType, ↑s ∈ S)
    (base : ∀ {α β : Type} [Fintype α] [Fintype β] (x : Matrix α β R), (∀ a b, x a b ∈ S) → p x)
    (step : ∀ {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ] (z : Matrix α β R) (x : Matrix α γ R) (y : Matrix γ β R), p (fromBlocks z x y 1) → p (z - x * y))
    {α β : Type} [Fintype α] [Fintype β] (x : Matrix α β R) (m : ∀ a b, x a b ∈ Subring.closure S) : p x := by
  classical
  let G : ℕ → Set R := Nat.rec S fun _ G => {a | ∃ z ∈ G, ∃ x ∈ G, ∃ y ∈ G, z - x * y = a}
  have all (n) {a} (m : a ∈ S) : a ∈ G n := by induction n generalizing a with | zero => exact m | succ n ih => exact ⟨_, ih m, 0, ih (sign 0), 0, ih (sign 0), by simp⟩
  have op {z x y} (a : ∀ᶠ n in atTop, z ∈ G n) (b : ∀ᶠ n in atTop, x ∈ G n) (c : ∀ᶠ n in atTop, y ∈ G n) : ∀ᶠ n in atTop, z - x * y ∈ G n := by
    rw [← map_add_atTop_eq_nat 1]; exact eventually_map.2 ((a.and (b.and c)).mono fun _ h => ⟨_, h.1, _, h.2.1, _, h.2.2, rfl⟩)
  have z : ∀ᶠ n in atTop, 0 ∈ G n := .of_forall (all · (sign 0))
  have o : ∀ᶠ n in atTop, 1 ∈ G n := .of_forall (all · (sign 1))
  obtain ⟨n, h⟩ := (eventually_all.2 fun a => eventually_all.2 fun b => Subring.closure_induction (p := fun a _ => ∀ᶠ n in atTop, a ∈ G n) (fun _ m => .of_forall (all · m)) z o
    (fun _ _ _ _ a b => by simpa using op a (op z o o) b) (fun _ _ a => by simpa using op z o a) (fun _ _ _ _ a b => by simpa using op z (op z o a) b) (m a b)).exists
  clear m
  induction n generalizing α β with
  | zero => exact base x h
  | succ n ih =>
  choose z a u b v c e using h
  convert step (.of z) (.of fun i (g : α × β) => if i = g.1 then u i g.2 else 0) (.of fun g j => if g.2 = j then v g.1 j else 0) (ih _ ?_)
  · ext i j; exact (e i j).symm.trans (congrArg (z i j - ·) (show _ = ∑ g : α × β, (if i = g.1 then u i g.2 else 0) * if g.2 = j then v g.1 j else 0 by simp [Fintype.sum_prod_type]))
  rintro (i | i) (j | j) <;> simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply, Matrix.one_apply] <;> try split
  exacts [a i j, b .., all _ (sign 0), c .., all _ (sign 0), all _ (sign 1), all _ (sign 0)]

variable {F Ω P ρ α β γ : Type} [OpField F] [OpField Ω] [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] {M : Y.Mod H} {S : Exchange Y.C F}
  [Fintype ρ] [DecidableEq ρ] [Fintype α] [Fintype β] [Fintype γ] {u w : ℕ × ℕ} {r : ℝ}

theorem rk_schur [DecidableEq γ] (z : Matrix α β Ω) (x : Matrix α γ Ω) (y : Matrix γ β Ω) : Mx.rk (fromBlocks z x y 1) = Mx.rk (z - x * y) + card γ := by
  classical
  rw [← Mx.rk_one (A := Ω), ← Mx.rk_fromBlocks]
  have k (x : Matrix α γ Ω) (y : Matrix γ β Ω) (m : Matrix (α ⊕ γ) (β ⊕ γ) Ω) :=
    (Mx.rk_mul_le_left _ (fromBlocks (1 : Matrix β β Ω) 0 y (1 : Matrix γ γ Ω))).trans (Mx.rk_mul_le_right (fromBlocks (1 : Matrix α α Ω) x 0 (1 : Matrix γ γ Ω)) m)
  exact le_antisymm (by simpa [fromBlocks_multiply] using! k x y (fromBlocks (z - x * y) 0 0 1)) (by simpa [fromBlocks_multiply, sub_eq_add_neg] using! k (-x) (-y) (fromBlocks z x y 1))

namespace NearSectionPair
variable (T : NearSectionPair H S) (L : Flat fun _ => M) (a : ρ → Deg H) {x : Matrix α β (Matrix ρ ρ Y.flat.Fn)} {y : Matrix β γ (Matrix ρ ρ Y.flat.Fn)}

def onAll (v w : ℝ × ℝ) (x : Matrix α β (Matrix ρ ρ Y.flat.Fn)) := blocks (T.on L a v w <| x · ·)

structure HasRank (u : ℕ × ℕ) (x : Matrix α β (Matrix ρ ρ Y.flat.Fn)) (r : ℝ) : Prop where
  near (i j) : x i j ∈ T.near a (whole u)
  grows : Grows (fun v => len (T.onAll L a v (v + whole u) x)) r

theorem total_pi (v) : (Rk (⊤ : Submodule Y.flat.Cᵐᵒᵖ (α → T.Rows L a v)) ⊥).toReal = card α * T.total L a v := by rw [Rk_power]; simp [total, mass]

variable {T L a}

theorem onAll_mul (p : ∀ i j, x i j ∈ T.near a (whole w)) (q : ∀ i j, y i j ∈ T.near a (whole u)) (v) :
    len (T.onAll L a v (v + whole (u + w)) (x * y)) = len (T.onAll L a _ (v + whole u + whole w) x ∘ₗ T.onAll L a v (v + whole u) y) := by
  rw [map_add, ← add_assoc]
  refine congrArg len (LinearMap.ext fun m => funext fun i => ?_)
  simp only [onAll, LinearMap.comp_apply, blocks_apply, map_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => (on_sum L (fun j => by rw [add_assoc, add_sub_cancel_left, add_comm]; exact near_mul (p i j) (q j k)) _).trans
    (Finset.sum_congr rfl fun j _ => (on_on L (by simpa using q j k) (by simpa using p i j) _).symm)

theorem near_one [DecidableEq α] (i j : α) : (1 : Matrix α α (Matrix ρ ρ Y.flat.Fn)) i j ∈ T.near a (whole u) := by
  rw [one_apply]; split; exacts [near_diagonal (Y.wide.one (T.nonneg (whole_nonneg u))), zero_mem _]

section
variable (size : Grows (T.total L a) 1)
include size

theorem grows_pi (u) : Grows (fun v => card α * T.total L a (v + whole u)) (card α) := by simpa [Grows, mul_div_assoc] using Tendsto.const_mul (card α : ℝ) (size.shift u)

theorem HasRank.mul {s t} (p : T.HasRank L a w x s) (q : T.HasRank L a u y t) (e : s = card β ∧ t = r ∨ t = card β ∧ s = r) : T.HasRank L a (u + w) (x * y) r := by
  refine ⟨fun i k => by rw [add_comm, map_add, mul_apply]; exact sum_mem fun j _ => near_mul (p.1 i j) (q.1 j k), ?_⟩
  have low := (p.2.shift u |>.add q.2).sub (grows_pi (α := β) size u)
  rw [show s + t - card β = r by rcases e with ⟨i, j⟩ | ⟨i, j⟩ <;> linarith only [i, j]] at low
  have k (v) := len_comp (T.onAll L a _ (v + whole u + whole w) x) (T.onAll L a v (v + whole u) y)
  simp only [total_pi, ← onAll_mul p.1 q.1] at k
  rcases e with ⟨-, rfl⟩ | ⟨-, rfl⟩
  exacts [low.squeeze q.2 fun v => ⟨sub_le_iff_le_add.2 (k v).2.2, (k v).2.1⟩, low.squeeze (p.2.shift u) fun v => ⟨sub_le_iff_le_add.2 (k v).2.2, (k v).1⟩]

end

theorem len_blocks [DecidableEq γ] (v w) :
    len (T.onAll L a v w (fromBlocks x 0 0 (1 : Matrix γ γ _))) = len (T.onAll L a v w x) + len (T.onAll L a v w (1 : Matrix γ γ _)) := by
  rw [len_congr (g := (T.onAll L a v w x).prodMap (T.onAll L a v w (1 : Matrix γ γ _))) (.sumArrowLequivProdArrow ..) (.sumArrowLequivProdArrow ..) fun _ =>
    Prod.ext (funext (by simp [onAll, blocks_apply, on_zero])) (funext (by simp [onAll, blocks_apply, on_zero])), len, LinearMap.range_prodMap, ← Submodule.prod_bot, Rk.prod]
  exact ENNReal.toReal_add (Rk_finite _ _) (Rk_finite _ _)

theorem Spans.grows_iSup (h : T.Spans L a) (size : Grows (T.total L a) 1) {ι : Type} {N : ι → ∀ v, Submodule Y.flat.Cᵐᵒᵖ (T.Rows L a v)} {J : ι → Submodule Ωᵐᵒᵖ Ω}
    (kept : ∀ F : Finset ι, T.IsKept L a fun v => ⨆ g : F, N g v) (lim : ∀ F : Finset ι, Grows (fun v => mass (⨆ g : F, N g v)) (mass (⨆ g : F, J g))) :
    Grows (fun v => mass (⨆ g, N g v)) (mass (⨆ g, J g)) :=
  .of_finite size lim (fun _ => ⟨mass_mono (iSup_comp_le J _), fun v => mass_mono (iSup_comp_le (N · v) _)⟩) (fun _ => exists_finite J) (fun v _ => exists_finite (N · v)) fun F => h.exists_rate (kept F)

theorem Spans.grows (h : T.Spans L a) {N} (k : T.IsKept L a N) (t : Tendsto (fun n : ℕ => (T.total L a (n, n) - mass (N (n, n))) / n ^ 2) atTop (𝓝 r)) :
    Grows (fun v => T.total L a v - mass (N v)) r := by
  obtain ⟨s, g, -⟩ := h.exists_rate k
  rwa [tendsto_nhds_unique t g.diag]

omit [Fintype ρ] [DecidableEq ρ] in
theorem Spans.comp {σ : Type} (h : T.Spans L a) (f : σ → ρ) : T.Spans L fun p => a (f p) :=
  have k {u} : T.Steps L a u → T.Steps L (fun p => a (f p)) u := fun ⟨z, m, h⟩ => ⟨z, m, fun v l p => h v l (f p)⟩
  ⟨k h.1, k h.2⟩

theorem isKept_range [DecidableEq α] {u} (m : ∀ i j, x i j ∈ T.near a u) :
    T.IsKept L (fun p : α × ρ => a p.2) fun w => (T.onAll L a (w - u) w x).range.map (curry Y.flat.C α fun i => L.mod.obj (a i + T.deg w)).symm.toLinearMap := by
  rintro v w z k _ ⟨_, ⟨_, ⟨y, rfl⟩, rfl⟩, rfl⟩
  have e : T.onAll L a (w - u) w x (T.on L a (v - u) _ (scalar ρ z) <| y ·) = (T.on L a v w (scalar ρ z) <| T.onAll L a (v - u) v x y ·) := funext fun i => by
    simp only [onAll, blocks_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [on_on L (near_scalar (by rwa [sub_sub_sub_cancel_right])) (by rw [sub_sub_cancel]; exact m _ j), on_on L (by rw [sub_sub_cancel]; exact m _ j) (near_scalar k), commute_scalar]
  refine ⟨_, ⟨_, e⟩, funext fun p => ?_⟩
  generalize T.onAll L a (v - u) v x y = t
  rw [on_scalar]; exact on_scalar (w := w) L z (t p.1) p.2

theorem Spans.hasRank (h : T.Spans L a) (size : Grows (T.total L a) 1) (m : ∀ i j, x i j ∈ T.near a (whole u))
    (t : Tendsto (fun n : ℕ => len (T.onAll L a (n, n) (((n : ℝ), (n : ℝ)) + whole u) x) / n ^ 2) atTop (𝓝 r)) : T.HasRank L a u x r := by
  classical
  let e (w) := curry Y.flat.C α fun i => L.mod.obj (a i + T.deg w)
  obtain ⟨s, k, -⟩ := (h.comp (Prod.snd : α × ρ → ρ)).exists_rate (isKept_range (L := L) m)
  have val (w N) : mass (Submodule.map (e w).symm.toLinearMap N) = mass N := by rw [mass, ← Submodule.map_bot (e w).symm.toLinearMap, Rk.map_eq (e w).symm.injective, mass]
  have top (w) : T.total L (fun p : α × ρ => a p.2) w = card α * T.total L a w := by rw [← total_pi, ← mass, ← val, Submodule.map_top, LinearEquiv.range, total]
  replace k : Grows (fun v => len (T.onAll L a v (v + whole u) x)) (card α - s) := by
    convert (grows_pi (α := α) size u).sub (k.shift u) using 2
    rw [top, val, sub_sub_cancel, add_sub_cancel_right, len, mass]
  exact ⟨m, by rwa [tendsto_nhds_unique t k.diag]⟩

variable (T L a) in
structure Reflects (R : Set (Ω × Matrix ρ ρ Y.flat.Fn)) : Prop where
  size : Grows (T.total L a) 1
  one (α : Type) [Fintype α] [DecidableEq α] (u) : T.HasRank L a u (1 : Matrix α α _) (card α)
  out {α β : Type} [Fintype α] [Fintype β] (x : Matrix α β _) : (∀ i j, x i j ∈ R) → ∃ u, T.HasRank L a u (x.map Prod.snd) (Mx.rk (x.map Prod.fst))

namespace Reflects
variable {R : Set (Ω × Matrix ρ ρ Y.flat.Fn)} (h : T.Reflects L a R)
include h

theorem change (p : T.HasRank L a u x r) (m : ∀ i j, x i j ∈ T.near a (whole w)) : T.HasRank L a w x r := by
  classical
  have k := ((h.one α w).mul h.size p (.inl ⟨rfl, rfl⟩)).2
  have up := (k.add (grows_pi (α := α) h.size w)).sub ((h.one α u).2.shift w)
  rw [add_comm u] at k up; rw [add_sub_cancel_right] at up
  refine ⟨m, k.squeeze up fun v => ?_⟩
  have l := len_comp (T.onAll L a _ (v + whole w + whole u) (1 : Matrix α α _)) (T.onAll L a v (v + whole w) x)
  rw [total_pi, ← onAll_mul near_one m] at l; exact ⟨l.2.1, by linarith only [l.2.2]⟩

theorem closure (sign : ∀ s : SignType, ↑s ∈ R) : T.Reflects L a (Subring.closure R : Set (Ω × Matrix ρ ρ Y.flat.Fn)) := by
  classical
  have low (x : Subring.closure R) : ∀ᶠ u in atTop, x.1.2 ∈ T.near a (whole u) := by
    have up {x u} (m : x ∈ T.near a (whole u)) := (eventually_ge_atTop u).mono fun _ l => near_mono (whole_mono l) m
    exact Subring.closure_induction (p := fun x _ => ∀ᶠ u in atTop, x.2 ∈ T.near a (whole u)) (fun x m => (h.out (.of fun _ _ : Unit => x) fun _ _ => m).elim fun _ k => up (k.1 () ()))
      (.of_forall fun _ => zero_mem _) (.of_forall fun _ => near_one () ()) (fun _ _ _ _ p q => (p.and q).mono fun _ k => add_mem k.1 k.2) (fun _ _ p => p.mono fun _ => neg_mem)
      (fun _ _ _ _ p q => let ⟨u, p, q⟩ := (p.and q).exists; up (u := u + u) (map_add whole u u ▸ near_mul p q)) x.2
  let f := (RingHom.fst ..).comp (Subring.closure R).subtype
  let g := (RingHom.snd ..).comp (Subring.closure R).subtype
  replace low {α β : Type} [Fintype α] [Fintype β] (x : Matrix α β _) : ∃ u, ∀ i j, x.map g i j ∈ T.near a (whole u) := (eventually_all.2 fun i => eventually_all.2 (low <| x i ·)).exists
  have unit {α : Type} [Fintype α] [DecidableEq α] {x y : Matrix α α (Subring.closure R)} (e : x * y = 1) : ∃ u, T.HasRank L a u (y.map g) (card α) := by
    obtain ⟨⟨w, p⟩, u, q⟩ := And.intro (low x) (low y)
    refine ⟨u, q, (h.one α (u + w)).2.squeeze (grows_pi h.size 0) fun v => ?_⟩
    rw [← Matrix.map_one g g.map_zero g.map_one, ← e, Matrix.map_mul, onAll_mul p q, map_zero, add_zero, ← total_pi]
    exact ⟨(len_comp ..).2.1, by rw [len, ← Submodule.map_top]; exact (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans (mass_map ..).le⟩
  refine ⟨h.size, h.one, fun x m => closure_linearise (R := Subring.closure R) (S := Subtype.val ⁻¹' R) (p := fun x => ∃ u, T.HasRank L a u (x.map g) (Mx.rk (x.map f)))
    (fun s => Set.mem_of_eq_of_mem (s := R) (SignType.map_cast (Subring.closure R).subtype s) (sign s)) (fun x => h.out (x.map (↑))) (fun {α β γ} _ _ _ _ z x y ⟨u, k⟩ => ?_)
    (.of fun i j => ⟨_, m i j⟩) fun i j => Subring.closure_induction (p := fun x m => (⟨x, m⟩ : Subring.closure R) ∈ Subring.closure (Subtype.val ⁻¹' R))
      (fun _ m => Subring.subset_closure m) (Subring.zero_mem _) (Subring.one_mem _) (fun _ _ _ _ => Subring.add_mem _) (fun _ _ => Subring.neg_mem _) (fun _ _ _ _ => Subring.mul_mem _) (m i j)⟩
  have i : fromBlocks (1 : Matrix α α _) x 0 (1 : Matrix γ γ _) * fromBlocks (1 : Matrix α α _) (-x) 0 (1 : Matrix γ γ _) = 1 := by simp [fromBlocks_multiply]
  have j (y : Matrix γ β (Subring.closure R)) : fromBlocks (1 : Matrix β β _) 0 y (1 : Matrix γ γ _) * fromBlocks (1 : Matrix β β _) 0 (-y) (1 : Matrix γ γ _) = 1 := by simp [fromBlocks_multiply]
  obtain ⟨⟨_, p⟩, ⟨_, q⟩, w, m⟩ := And.intro (unit i) (And.intro (unit (j y)) (low (fromBlocks (z - x * y) 0 0 (1 : Matrix γ γ _))))
  replace k := (p.mul h.size k (.inl ⟨rfl, rfl⟩)).mul h.size q (.inr ⟨rfl, rfl⟩)
  rw [← Matrix.map_mul, ← Matrix.map_mul] at k
  simp only [fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, Matrix.neg_mul, add_neg_cancel, zero_add, add_zero, ← sub_eq_add_neg] at k
  refine ⟨w, fun i j => m (.inl i) (.inl j), ?_⟩
  convert (h.change k m).2.sub (h.one γ w).2 using 2
  · rw [fromBlocks_map, Matrix.map_one g g.map_zero g.map_one, Matrix.map_zero g g.map_zero, Matrix.map_zero g g.map_zero, len_blocks, add_sub_cancel_right]
  rw [fromBlocks_map, Matrix.map_one f f.map_zero f.map_one, rk_schur, Matrix.map_sub f f.map_sub, Matrix.map_mul, add_sub_cancel_right]

variable (zero : 0 ∈ R) {Z : α → α → Ω × Matrix ρ ρ Y.flat.Fn} (low : ∀ i j, Z i j ∈ R ∧ (Z i j).2 ∈ T.near a (whole u)) (o : α)
include zero low

theorem grows_finite {t : γ → Ω × Matrix ρ ρ Y.flat.Fn} (m : ∀ g, t g ∈ R ∧ (t g).2 ∈ T.near a 0) :
    Grows (fun v => mass (⨆ g, (solve (fun i j => T.on L a v (v + whole u) (Z i j).2) o).map (T.on L a v v (t g).2))) (mass (⨆ g, (solve (fun i j => left (Z i j).1) o).map (left (t g).1))) := by
  have k (t : γ → Ω × _) (m : ∀ g, t g ∈ R ∧ (t g).2 ∈ T.near a (whole u)) :
      Grows (fun v => len (blocks fun i j => T.on L a v (v + whole u) (stack Z o t i j).2)) (len (blocks fun i j => left (stack Z o t i j).1)) := by
    have all : ∀ i j, stack Z o t i j ∈ R ∧ (stack Z o t i j).2 ∈ T.near a (whole u) := by
      rintro (_ | ⟨_, _⟩) ⟨_, _⟩ <;> rw [stack] <;> split; exacts [m _, ⟨zero, zero_mem _⟩, low _ _, ⟨zero, zero_mem _⟩]
    obtain ⟨_, k⟩ := h.out (.of (stack Z o t)) (all · · |>.1)
    rw [show blocks (fun i j => left (stack Z o t i j).1) = Mx.lin ((Matrix.of (stack Z o t)).map Prod.fst) from LinearMap.ext fun _ => funext fun _ => blocks_apply ..]
    exact (h.change k (all · · |>.2)).2
  replace k := (k t fun g => (m g).imp_right (near_mono (whole_nonneg u) ·)).sub (k 0 fun _ => ⟨zero, zero_mem _⟩)
  have e (v g) : T.on L a v (v + whole u) (t g).2 = T.on L a v _ 1 ∘ₗ T.on L a v v (t g).2 := LinearMap.ext fun x =>
    ((on_on L (by simpa using (m g).2) (by simpa using near_one (T := T) (a := a) (u := u) () ()) x).trans (by rw [one_mul])).symm
  rw [len_stack (fun x : Ω × Matrix ρ ρ Y.flat.Fn => left x.1) (LinearMap.ext (by simp))] at k
  simp only [fun v => len_stack (fun x : Ω × _ => T.on L a v (v + whole u) x.2) (on_zero L) Z o t, e, Submodule.map_comp, ← Submodule.map_iSup] at k
  have up := k.add (h.size.sub (h.one Unit u).2)
  rw [Fintype.card_unit, Nat.cast_one, sub_self, add_zero] at up
  refine k.squeeze up fun v => ⟨(le_add_of_nonneg_right ENNReal.toReal_nonneg).trans (mass_map ..).le, ?_⟩
  have k : len (T.onAll L a v (v + whole u) (1 : Matrix Unit Unit _)) ≤ len (T.on L a v (v + whole u) 1) := ENNReal.toReal_mono (Rk_finite _ _) <|
    le_trans (Rk.mono (by rintro _ ⟨x, rfl⟩; exact ⟨_, ⟨x (), rfl⟩, funext (by simp [onAll, blocks_apply])⟩) (Submodule.map_bot _).le) (Rk.map_le (LinearMap.pi fun _ : Unit => .id) ..)
  generalize (⨆ g, _ : Submodule Y.flat.Cᵐᵒᵖ (T.Rows L a v)) = N
  unfold total mass; linarith only [k, (len_map (T.on L a v (v + whole u) 1) (X := N) bot_le bot_le).2]

omit h zero in
theorem isKept {ι : Type} {t : ι → Matrix ρ ρ Y.flat.Fn} (m : ∀ g, t g ∈ T.near a 0) :
    T.IsKept L a fun v => ⨆ g, (solve (fun i j => T.on L a v (v + whole u) (Z i j).2) o).map (T.on L a v v (t g)) := fun v w z k => by
  refine (Submodule.map_iSup ..).trans_le (iSup_mono fun g => ?_)
  rintro _ ⟨_, ⟨_, mem, rfl⟩, rfl⟩
  obtain ⟨x, e, rfl⟩ := mem_solve.1 mem
  have comm {v' w' y} (m : y ∈ T.near a (v' - v)) (e : w' - w = v' - v) (x) : T.on L a w w' y (T.on L a v w (scalar ρ z) x) = T.on L a v' w' (scalar ρ z) (T.on L a v v' y x) := by
    rw [on_on L (near_scalar k) (e ▸ m), on_on L m (sub_eq_sub_iff_sub_eq_sub.1 e ▸ near_scalar k), commute_scalar]
  refine ⟨_, mem_solve.2 ⟨(T.on L a v w (scalar ρ z) <| x ·), fun i => ?_, rfl⟩, comm (by simpa using m g) (by simp) _⟩
  rw [Finset.sum_congr rfl fun j _ => comm (v' := v + whole u) (by simpa using (low i j).2) (by simp) _, ← map_sum, e, map_zero]

theorem grows_span (spans : T.Spans L a) {ι : Type} {t : ι → Ω × Matrix ρ ρ Y.flat.Fn} (m : ∀ g, t g ∈ R ∧ (t g).2 ∈ T.near a 0) :
    Grows (fun v => mass (⨆ g, (solve (fun i j => T.on L a v (v + whole u) (Z i j).2) o).map (T.on L a v v (t g).2))) (mass (⨆ g, (solve (fun i j => left (Z i j).1) o).map (left (t g).1))) :=
  spans.grows_iSup h.size (fun F => isKept low o fun g : F => (m g).2) fun F => h.grows_finite zero low o fun g : F => m g

end FormsAsCovers.Summit.Prime.Yoneda.NearSectionPair.Reflects
