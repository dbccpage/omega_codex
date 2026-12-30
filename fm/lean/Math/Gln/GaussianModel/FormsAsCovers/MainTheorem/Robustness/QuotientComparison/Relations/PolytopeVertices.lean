import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Relations.IntermediateRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.LineProduct.NearlyRegular
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.DeepModules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.CoordinateForms

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Link

open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter RamanujanBound Tests.Filtration Covers Finset
open Summit.Model Summit.Model.Over
open Summit.Robustness.Exact (projectionDefect)
open Summit.Transport (ground)
open Products.Spans Products.Lat

variable {P ι τ : Type} [Divisors P] {d k : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {a b g : Deg H}

section

variable {M : Y.Mod H} {z : Fin (k + 1) → Subring.center Y.Ring}

variable (M) in
structure IsKoszul (p : Deg H) (K : ℝ) : Prop where
  space (a : Deg H) : IsLat Y.C (M.obj a)
  exact {k : ℕ} {z : Fin (k + 1) → Subring.center Y.Ring} {g a : Deg H} : k ≤ d → Cvx g → Cvx (p - g) → Divides Y z g (k • g.1) → In K p a → rowKoszulLength M z g a = 0

def margin (d : ℕ) : ℕ := (d + 1 + (d + 1) + 1) * (d + 1 + (d + 1) + (d + 1) + 1)

theorem isKoszul_of {p : Deg H} {K : ℝ} {y : Fin (d + 1) → Subring.center (Y.all.Alg H)} (space : ∀ a, IsLat Y.C (M.obj a)) (deg : ∀ i, (y i).1 ∈ Y.all.deg H p)
    (h : ∀ a, In (K + margin d) p a → kos Rk M y p a = 0) : IsKoszul M p K := by
  refine ⟨space, fun {k z g a} le cg low div mem => ?_⟩
  have cp : Cvx p := (cg.add low).congr
  have span i : (y i).1 ^ (d + 1) ∈ Ideal.span (.range fun j => (Y.all.cen g (z j)).1) := by
    obtain ⟨s, l, e⟩ := exists_of (SetLike.pow_mem_graded (d + 1) (deg i))
    have c : Cvx ((d + 1) • p - (k + 1) • g) := ((low.smul (k + 1).cast_nonneg).add (cp.smul (sub_nonneg.2 (Nat.cast_le.2 le)))).congr
    obtain ⟨b, m, rfl⟩ := div.2 c s (Y.sec_le (le_of_eq (by change (d + 1) • p.1 = (d + 1) • p.1 - (k + 1) • g.1 + _ + _; module)) l)
    replace m j : b j ∈ Y.all.sec ↑((d + 1) • p - g) := Y.sec_le (le_of_eq (by change (d + 1) • p.1 - (k + 1) • g.1 + _ = (d + 1) • p.1 - g.1; module)) (m j)
    refine e ▸ Ideal.mem_span_range_iff_exists_fun.2 ⟨fun j => Y.all.of ((d + 1) • p - g) (b j), .trans ?_ (of_sum fun j _ => ?_).symm⟩
    exacts [sum_congr rfl fun j _ => Subring.mem_center_iff.1 (z j).2 (b j) ▸ (of_mul (m j) (div.1 j) (sub_add_cancel ..)).symm, by simpa using! Y.all.mul (div.1 j) (m j)]
  have step {g} (o : In 1 p g) (n : ℕ) (a) (m : In (K + margin d - (n + 1 : ℕ)) p a) : In (K + margin d - n) p (a + g) := (m.add o).mono cp (by push_cast; linarith)
  refine nonpos_iff_eq_zero.1 ((kos_product Rk (m := d + 1) (Ω := fun n => {a : Deg H | In (K + margin d - n) p a}) deg deg (fun _ => of_mem ..)
    (fun i j => Set.mem_of_eq_of_mem (congrArg Subtype.val (mul_pow (y i) (y j) _)) (Ideal.mul_mem_left _ _ (span j))) ⟨fun _ _ l _ m => In.mono m cp (by gcongr), ?_⟩
    (fun a m => and_self_iff.2 (h a (In.mono m cp (by simp))).le) rfl a (mem.mono cp ?_)).trans_eq (mul_zero _))
  · rintro _ (rfl | rfl | rfl); exacts [step (.of cp Cvx.zero.congr), step (.of cp Cvx.zero.congr), step (.of cg low.congr)]
  · rw [le_sub_iff_add_le, margin]; gcongr

variable [∀ a, IsLat Y.C (M.obj a)] (h : rowKoszulLength M z g a = 0)
include h

theorem eq_zero_of_forall_mul_eq_zero (e : a + g = b) : ∀ v, (∀ i, Over.mul M a b (z i) v = 0) → v = 0 := by
  rw [show a = a + #(∅ : Finset (Fin (k + 1))) • g by simp]
  intro v o
  obtain ⟨w, x⟩ := saturated_range _ h (x := Pi.single ∅ v) <| funext fun U => (differential_apply _ U).trans <| sum_eq_zero fun i m => by
    by_cases n : U.erase i = ∅; swap; simp [n]
    rw [n, Pi.single_eq_same, ← card_erase_add_one m, n, show a + (#(∅ : Finset (Fin (k + 1))) + 1) • g = b by simpa, o, smul_zero]
  simpa using (congrFun x ∅).symm.trans (differential_apply w ∅)

theorem exists_sum_mul_eq {c} (e : a + k • g = b) (f : b + g = c) : ∀ v, ∃ w : _ → M.obj b, ∑ i, Over.mul M b c (z i) (w i) = v := by
  obtain rfl : c = a + #(univ : Finset (Fin (k + 1))) • g := by rw [← f, ← e, card_fin]; module
  intro v
  obtain ⟨w, x⟩ := saturated_range _ h (x := Pi.single univ v) <| funext fun U => (differential_apply _ U).trans <| sum_eq_zero fun i m => by
    simp [show U.erase i ≠ univ from fun e => notMem_erase i U (e ▸ mem_univ i)]
  have key i : ∃ u, Over.mul M b _ (z i) u = Koszul.sign i univ • Over.mul M _ (a + #(univ : Finset (Fin (k + 1))) • g) (z i) (w (univ.erase i)) := by
    rw [show b = a + #(univ.erase i) • g by simp [e]]; exact ⟨_, map_zsmul ..⟩
  choose u o using key
  exact ⟨u, by simp only [o, ← differential_apply, x, Pi.single_eq_same]⟩

end

variable (X) in
def IsPoly (D : P → ℝ) : Prop := ∃ n Q, IsPolytope Q ∧ Q ∘ X.val n = D

variable (X) in
def monomials (D : P → ℝ) : Set X.F := {f | (∀ g : 𝔖, g • f = f) ∧ ∀ Y : X.Over, Transport.fixed Y f ∈ Y.all.sec D}

variable (X) in
def words : Submonoid X.F := .closure (⋃ n, Set.range (X.chart n).x)

theorem IsPoly.isConvex {D} : IsPoly X D → IsConvex D := fun ⟨_, _, q, e⟩ => e ▸ X.isConvex q

theorem IsPoly.eventually {D} (h : IsPoly X D) : ∀ᶠ r in atTop, ∃ f : Fin (r + 1) → X.F, (∀ i, f i ∈ monomials X D ∩ words X) ∧ ∀ Y : X.Over, ∃ x : _ → Subring.center Y.Ring,
    (∀ i, (x i).1 = Transport.fixed Y (f i)) ∧ ∀ ⦃H⦄ (M : Y.Mod H) ⦃p a b : Deg H⦄ ⦃K⦄, IsKoszul M p K → (b - a).1 = D → Cvx (p - (b - a)) →
      (In K p a → Separate M x a b) ∧ (In K p (a - d • (b - a)) → Generate M x a b) := by
  have cv := h.isConvex
  obtain ⟨n, _, ⟨s, ne, rfl⟩, e⟩ := h
  filter_upwards [eventually_ge_atTop #s] with r le
  have := ne.to_subtype
  obtain ⟨j⟩ : Nonempty (s ↪ Fin (r + 1)) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨φ, inv⟩ := j.injective.hasLeftInverse
  have top p : IsGreatest (.range fun j => X.val n p (φ j)) (D p) := e ▸ ⟨let ⟨a, m, k⟩ := exists_mem_eq_sup' ne (X.val n p); ⟨j ⟨a, m⟩, by simp [inv _, k]⟩,
    Set.forall_mem_range.2 fun i => le_sup' (X.val n p) (φ i).2⟩
  have mem (Y : X.Over) i := Products.Lat.unit_mem Y fun p => (top p).2 ⟨i, rfl⟩
  refine ⟨((X.chart n).x <| φ ·), fun i => ⟨⟨fun _ => (X.chart n).smul_x .., (mem · i)⟩, Submonoid.subset_closure (Set.mem_iUnion_of_mem n ⟨_, rfl⟩)⟩,
    fun Y => ⟨fun i => Products.Lat.unit Y (φ i).1, fun _ => rfl, fun H M p a b K reg eq low => ?_⟩⟩
  clear e; subst eq
  obtain ⟨T, zero, div⟩ := Products.Spans.exists_coefs Y cv top
  have := reg.space
  have sum i v : Over.mul M a b (∑ j, Products.Lat.unit Y (φ j).1 * T i j).1 v = ∑ j, Over.mul M a b (Products.Lat.unit Y (φ j).1 * T i j).1 v := by
    rw [Over.mul, AddSubmonoidClass.coe_finsetSum, of_sum fun j _ => by simpa using Y.all.mul (mem Y j) (zero i j), map_sum]
    exact (LinearMap.congr_fun (ModuleCat.hom_sum ..) v).trans (LinearMap.sum_apply ..)
  refine ⟨fun c => ⟨mem Y, fun v h => eq_zero_of_forall_mul_eq_zero (reg.exact le_rfl cv low div c) (add_sub_cancel a b) v fun i => (sum i v).trans (sum_eq_zero fun j _ => ?_)⟩,
    fun c => ⟨mem Y, eq_top_iff.2 fun v _ => ?_⟩⟩
  · rw [mul_comm, Subring.coe_mul, ← mul_mul (mem Y j) (by simpa using zero i j), h, map_zero]
  obtain ⟨w, rfl⟩ := exists_sum_mul_eq (reg.exact le_rfl cv low div c) (sub_add_cancel a _) (add_sub_cancel a b) v
  exact sum_mem fun i _ => sum i _ ▸ sum_mem fun j _ => Submodule.mem_iSup_of_mem j ⟨_, mul_mul (b := a) (by simpa using zero i j) (mem Y j) _⟩

structure Tied {M : ι → Y.Mod H} (R : ∀ a, Submodule Y.Cᵐᵒᵖ ((total M).obj a)) (p Z : Deg H) (𝓕 : ℝ → Filter Y.Fn) (𝓑 : Set ℝ) (ε : ℝ) (a : Deg H) : Prop where
  graph : ∀ b ∈ 𝓑, ∀ j, projectionDefect (V := fun j => (M j).obj (a + b • Z)) Rk j (R (a + b • Z)) ≤ .ofReal ε
  base : ∀ b ∈ 𝓑, ∀ b' ∈ 𝓑, b ≤ b' → ∀ δ > 0, ∃ θ > 0, ∀ᶠ f in 𝓕 (b' - b), Obeys p R θ δ (a + b • Z) (a + b' • Z) f

def IsFirm (N : Y.Mod H) (p : Deg H) (θ ε : ℝ) (a : Deg H) : Prop := ∀ ⦃e : Deg H⦄, IsConvex e.1 → IsConvex (θ • p - e).1 → ∀ σ ∈ Y.all.sec e, 1 - θ ≤ ‖Y.fn σ‖ →
  Exact.off Rk (Over.mul N (a - e) a σ).hom ≤ .ofReal ε

set_option maxHeartbeats 800000 in
theorem exists_between [Finite τ] {D : τ → P → ℝ} {Q} (poly : ∀ t, IsPoly X (D t) ∧ IsPoly X (Q - D t)) : ∃ n > 0, ∃ φ : τ → τ → Fin n × Fin n → X.F,
    (∀ t t' k, φ t t' k ∈ monomials X (Q - D t' + D t) ∩ words X) ∧ ∀ ⦃ι⦄ ⦃Y : X.Over⦄ ⦃H⦄ ⦃M : ι → Y.Mod H⦄ ⦃R p Z 𝓕 𝓑 ε θ⦄ ⦃g q : Deg H⦄ ⦃u : τ → Deg H⦄, Nonempty ι →
    (∀ j, IsKoszul (M j) p (d + 3)) → q.1 = Q → (∀ t, (u t).1 = D t) → (∀ b ∈ 𝓑, In 2 p (g + (b : ℝ) • Z)) → Cvx p → Cvx (p - q) → 0 ≤ θ → 0 ≤ ε → (Function.Injective fun x : τ × ℝ => u x.1 + x.2 • Z) →
    Tied (M := M) R p Z 𝓕 𝓑 ε g → Tied R p Z 𝓕 𝓑 ε (g + q) → letI O t t' b f := ∀ k, Obeys p R θ ε (g + b • Z) (g + q + b • Z) (ground Y (φ t t' k) * f)
    (∀ t, ∀ b ∈ 𝓑, O t t b 1) → ∃ S, (∀ t, Tied (M := M) S p Z 𝓕 𝓑 (3 * n ^ 2 * ε) (g + u t)) ∧ ∀ t t' f, ∀ b ∈ 𝓑, O t t' b f → IsFirm (total M) p θ ε (g + b • Z) →
      IsFirm (total M) p θ ε (g + u t + b • Z) → Obeys p S θ (6 * n ^ 2 * ε) (g + u t + b • Z) (g + u t' + b • Z) f := by
  obtain ⟨r, x, z⟩ := ((eventually_all.2 (poly · |>.1.eventually)).and (eventually_all.2 (poly · |>.2.eventually))).exists
  choose x mx ξ ex gen using x; choose z mz ζ ez sep using z
  have one : (1 : ℝ) ≤ (r + 1 : ℕ) := by simp
  generalize r + 1 = n at *
  refine ⟨n, mod_cast one, fun t t' k => z t' k.2 * x t k.1, fun t t' k => ⟨⟨fun g => by rw [smul_mul', (mx ..).1.1, (mz ..).1.1], fun Y =>
    Set.mem_of_eq_of_mem (funext fun _ => by simp [Transport.fixed]) (Y.all.mul ((mz t' k.2).1.2 Y) ((mx t k.1).1.2 Y))⟩, (words X).mul_mem (mz ..).2 (mx ..).2⟩, ?_⟩
  intro ι Y H M R p Z 𝓕 𝓑 ε θ g q u ⟨j⟩ reg eq eu big cp lq θ0 ε0 inj first last keeps
  obtain ⟨S, e⟩ : ∃ S : ∀ a, Submodule Y.Cᵐᵒᵖ ((total M).obj a), ∀ t (b : ℝ), S (g + u t + b • Z) = below (ζ t Y) (R (g + q + b • Z)) _ :=
    ⟨fun a => ⨅ (x : τ × ℝ) (_ : u x.1 + x.2 • Z = a - g), below (ζ x.1 Y) (R (g + q + x.2 • Z)) a, fun t b => le_antisymm (iInf₂_le (t, b) (by dsimp only; abel))
      (le_iInf₂ fun x k => by obtain rfl : x = (t, b) := inj (k.trans (by dsimp only; abel)); exact le_rfl)⟩
  have cv t : Cvx (u t) ∧ Cvx (q - u t) := by simpa only [Cvx, Submodule.coe_sub, eq, eu] using (poly t).imp IsPoly.isConvex IsPoly.isConvex
  have one' t : In 1 p (u t) := .of (cv t).1 (lq.add (cv t).2).congr
  replace gen t {b} (m : b ∈ 𝓑) j : Generate (M j) (ξ t Y) (g + b • Z) (g + u t + b • Z) :=
    (gen t Y (M j) (reg j) (by simp [eu]) (lq.add (cv t).2).congr).2 (((big b m).add ((one' t).smul d.cast_nonneg).neg).mono cp (by linarith)).congr
  replace sep t {b} (m : b ∈ 𝓑) j : Separate (M j) (ζ t Y) (g + u t + b • Z) (g + q + b • Z) :=
    (sep t Y (M j) (reg j) (by simp [eu, eq]) (lq.add (cv t).1).congr).1 (((big b m).add (one' t)).mono cp (by linarith [d.cast_nonneg (α := ℝ)])).congr
  have same t t' i k : ground Y (z t' k * x t i) = Y.fn (ζ t' Y k * ξ t Y i) := by rw [map_mul, map_mul, ex, ez]; rfl
  have key t {b} (m : b ∈ 𝓑) j := sup_le_iff.1 <| (isoDefect_intermediate_row_le (gen t m j) (sep t m) fun i k => Obeys.exact (by simpa only [mul_one, same] using keeps t b m (i, k))
    (Y.all.mul_mem_sub ((gen t m j).1 i) ((sep t m j).1 k)) cp θ0).trans (c := .ofReal (3 * n ^ 2 * ε)) <| by
      grw [first.1 b m, last.1 b m, Fintype.card_fin, ← ENNReal.ofReal_natCast]
      simp (disch := positivity) only [← ENNReal.ofReal_add, ← ENNReal.ofReal_mul]
      exact ENNReal.ofReal_le_ofReal (by linear_combination (2 * n * ε) * one)
  refine ⟨S, fun t => ⟨fun b m j => e t b ▸ (key t m j).1, fun b m b' m' l δ z => (last.2 b m b' m' l (δ / n) (by positivity)).imp fun θ => .imp_right (·.mono fun f h => ?_)⟩,
    fun t t' f b m h f₀ f₁ _ _ _ r => (obeys_between (fun i k => same t t' i k ▸ h (i, k)) (gen t m j).1 (sep t' m j).1 (e t b ▸ (key t m j).2) (e t' b) ⟨ε0, ε0, by positivity⟩
      (fun _ _ _ r => ⟨le_self_add.trans (f₁ r.1 r.2 _ r.3 r.rank), le_add_self.trans (f₀ r.1 r.2 _ r.3 r.rank)⟩) r).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  swap
  · simpa only [Fintype.card_fin, mul_div_cancel₀ δ (one_pos.trans_le one).ne'] using h.below (sep t m j).1 (by abel) (e t b) (e t b')
  · rw [Fintype.card_fin]; linear_combination ((2 * n + 1) * ε) * one

end FormsAsCovers.Summit.Robustness.Link
