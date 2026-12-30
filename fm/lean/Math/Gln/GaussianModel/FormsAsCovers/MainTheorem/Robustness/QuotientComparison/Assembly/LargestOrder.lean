import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Conversion.OrderForm
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Sums.FunctionalHypotheses

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Degrees
open GaussianFoundations QuaternionForms Filter Topology Set Compare Robustness.Link
open GaussianFoundations.Laurent hiding reach
open Grand.Variety (ev emb)
open Transport (ground IsAmple)
open Covers (Cvx)
variable {P κ ι : Type} [Grand.Limit.Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {T : Set Site} {k z E : Deg H} {C η η' θ : ℝ} {Y : X.F}
  {𝕋 : Summit.Near.EvenSiteBaseChange X.self} {W : Bool → RamanujanBound.GrMod (X.self.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} {O O' : Compare.Order X H}

variable (X H) in
theorem exists_sheafLayout (inf : T.Infinite) (sub : T ⊆ taken) : ∃ S : Set Site, S.Infinite ∧
    ∀ {θ e} {l : Deg H × X.F}, Lies S l.2 → HasFraction taken θ e (seated l) → HasFraction T θ e (seated l) := by
  obtain ⟨e, inj, mem⟩ : ∃ e : ℕ → Site, e.Injective ∧ ∀ n, e n ∈ T := ⟨_, Subtype.val_injective.comp inf.natEmbedding.injective, (inf.natEmbedding _ · |>.2)⟩
  have half : range (e <| 2 * ·) ⊆ T := range_subset_iff.2 fun _ => mem _
  refine ⟨(TestsBoundedBy.even <| TestsBoundedBy.even <| TestsBoundedBy.even <| TestsBoundedBy.even ·) ⁻¹' range (e <| 2 * ·), (infinite_range_of_injective fun a b h => by have := inj h; omega).preimage fun s m => ?_, ?_⟩
  · obtain ⟨_, ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := sub (half m); exact ⟨s, rfl⟩
  rintro θ v l on ⟨σ, τ, -, den, num, rank, near⟩
  obtain ⟨γ, fix, lies⟩ := exists_within ![σ, τ] (T := T) (countable_range (e <| 2 * ·)) <|
    infinite_of_injective_forall_mem (f := (e <| 2 * · + 1)) (fun a b h => by have := inj h; omega) fun a => ⟨mem _, fun ⟨b, h⟩ => by have := inj h; omega⟩
  replace lies := lies.mono (union_subset half le_rfl)
  obtain ⟨U, inside, -, stay⟩ := Values.lies_move (Values.lies_move (Values.lies_move (Values.lies_move on)))
  have fn s : X.self.fn (γ • s) = γ • X.self.fn s := (UltraPower.smul_mk ..).symm
  refine ⟨γ • σ, γ • τ, ⟨lies.apply 0, lies.apply 1⟩, X.self.hasSwaps.copy _ den, X.self.hasSwaps.copy _ num, by rwa [fn, Laurent.rank_smul], ?_⟩
  dsimp only
  rwa [← stay γ fun s m => fix s (by obtain ⟨_, ⟨_, ⟨_, ⟨s, m, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := inside m; assumption), show ∀ f, ground X.self (γ • f) = γ • ground X.self f from
    map_smul ((UltraPower.diag _).comp ((UltraPower.diag _).comp X.self.change.hom)) γ, fn, fn, ← smul_mul', ← smul_sub, Laurent.rank_smul]

theorem exists_less (S : LatticeWithQuotients O 𝕋 W C η θ) (eq : O'.k = O.k ∧ O'.p = O.p ∧ O'.Z = O.Z) (first : O'.first ⊆ O.first) (kills : O'.𝒵 ⊆ O.𝒵) (sites : O.taken ⊆ O'.taken)
    (base : O'.base ⊆ O.base) (letters : O'.letters ⊆ O.letters) (units : O'.units ⊆ O.units) (le : η ≤ η') : ∃ S' : LatticeWithQuotients O' 𝕋 W C η' θ, S'.Γ = S.Γ := by
  have rows : O'.rows ⊆ O.rows := by rw [Compare.Order.rows, eq.2.2]; exact image2_subset_right first
  have more := ENNReal.ofReal_le_ofReal le
  obtain ⟨k, p, Z, am, F, 𝒵, T, B, 𝓛, 𝓤⟩ := O'
  obtain ⟨rfl, rfl, rfl⟩ : k = O.k ∧ p = O.p ∧ Z = O.Z := eq
  exact ⟨⟨S.Γ, S.M, S.ι, S.of, S.g, S.U, S.w, fun a => (S.lies a).imp fun _ => .imp_left fun h i j => (h i j).mono (union_subset_union_right _ (image_mono sites)),
    fun j a m => (S.sides j a (rows m)).imp_right (.imp (·.trans more) (.imp_left (·.trans le))),
    fun a m => (S.ties a (rows m)).imp (fun h j => ⟨(h j).1.trans more, fun i => ((h j).2 i).trans more⟩) fun h j => (h j).trans (add_le_add more more),
    fun j a m z i => S.kills j a (rows m) z (kills i), fun j _ a m b n i => (S.units j a (rows m) b (rows n) (units i)).imp (·.trans le) (·.trans (add_le_add le_rfl le)),
    fun a m b n i _ _ _ r => (S.letters a (rows m) b (rows n) (letters i) r).trans more,
    fun a m x p n δ z => (S.base a (rows m) x p (rows n) δ z).mono fun _ h => h.mono fun _ h i l => h (base i) (l.mono (compl_subset_compl.2 sites))⟩, rfl⟩

theorem _root_.FormsAsCovers.Summit.Prime.Rays.HasComparableRanks.mono {𝒰 : Ultrafilter ι} {𝕋 : ι → _} {O : ι → Compare.Order X H} {n n' θ' B ω α τ}
    (h : Prime.Rays.HasComparableRanks (𝕋 := 𝕋) 𝒰 O n C η' θ' B ω θ α τ) (long : n ≤ n') (le : η ≤ η') : Prime.Rays.HasComparableRanks 𝒰 O n' C η θ' B ω θ α τ := fun V m k =>
  h V m <| k.mono fun _ ⟨len, S, hall⟩ => ⟨fun j k i => len j k ⟨i.1, i.2.trans long⟩,
    let ⟨S', e⟩ := exists_less S ⟨rfl, rfl, rfl⟩ subset_rfl subset_rfl subset_rfl subset_rfl subset_rfl subset_rfl le; ⟨S', by rwa [e]⟩⟩

variable (X H κ) in
structure Plot where
  (w q u : Deg H) (R : ℝ) (D : ℕ)
  𝓛 : κ → Deg H × X.F
  taken : Set Site
  base : Set X.F

namespace Plot
variable (Γ : Plot κ X H) {𝒳 : Finset (ℝ × ℝ × ℝ)} (am : IsAmple (X.self.all.rich H) k)

abbrev row (k : Deg H) (x : ℝ × ℝ × ℝ) : Deg H := x.1 • Γ.w + x.2.1 • Γ.q + x.2.2 • (k - Γ.w)

open Classical in
variable (𝒳) in
abbrev order (z : Deg H) (Y : X.F) : Compare.Order X H where
  k := k; p := (stretch d)⁻¹ • k; Z := Γ.R⁻¹ • (k - Γ.w - Γ.u); ample := am; first := 𝒳.image (Γ.row k); 𝒵 := {z}; taken := Γ.taken; base := Γ.base
  units := range fun n : ℕ => ((n / Γ.D : ℝ) • (k - Γ.w), Y ^ n)
  letters := {x | ∃ (l : κ) (n : ℕ) (c : X.k), Lies Γ.takenᶜ c ∧ x = ((Γ.𝓛 l).1 + (n / Γ.D : ℝ) • (k - Γ.w), emb X.k X.F c * (Γ.𝓛 l).2 * Y ^ n)}

structure IsFree (Z : Deg H) : Prop where
  large : 1 ≤ Γ.R
  free : Γ.u ∉ Submodule.span ℝ {Z, Γ.w, Γ.q} ∧ Z ∉ Submodule.span ℝ {Γ.u, Γ.w, Γ.q}
  flat (l : κ) : Cvx (Γ.𝓛 l).1 ∧ (Γ.𝓛 l).1 ∈ Submodule.span ℝ {Γ.w, Γ.q}

variable {Γ}

theorem IsFree.smul (h : Γ.IsFree E) {t : ℝ} (ne : t ≠ 0) : Γ.IsFree (t • E) := by
  refine ⟨h.large, ⟨?_, fun m => h.free.2 ((Submodule.smul_mem_iff _ ne).1 m)⟩, h.flat⟩
  rw [Submodule.span_insert, Submodule.span_singleton_smul_eq ne.isUnit, ← Submodule.span_insert]; exact h.free.1

theorem IsFree.grid (h : Γ.IsFree E) (eq : k = Γ.w + E + Γ.u) : Grid (Γ.order 𝒳 am z Y) 𝒳 Γ.w Γ.q Γ.u E Γ.R Γ.D Y Γ.𝓛 := by
  classical
  have e : k - Γ.w = Γ.u + E := by rw [eq]; abel
  exact ⟨⟨eq, congrArg (Γ.R⁻¹ • ·) (sub_eq_of_eq_add' e), h.large⟩, (h.flat · |>.1), h.free, (@Finset.forall_mem_image _ _ (_) ..).2 fun x m => ⟨x, m, by rw [row, e]⟩,
    forall_mem_range.2 fun n => ⟨n, by rw [e]⟩, fun _ ⟨l, n, c, on, x⟩ => ⟨l, n, c, on, (h.flat l).2, e ▸ x⟩⟩

theorem exists_order_on_grid_eq (S : LatticeWithQuotients (Γ.order 𝒳 am z Y) 𝕋 W C η θ) (h : Grid O 𝒳 Γ.w Γ.q Γ.u E Γ.R Γ.D Y Γ.𝓛) (eq : O.k = k ∧ O.p = (stretch d)⁻¹ • O.k) (kills : O.𝒵 ⊆ {z})
    (sites : Γ.taken ⊆ O.taken) (base : O.base ⊆ Γ.base) : ∃ S' : LatticeWithQuotients O 𝕋 W C η θ, S'.Γ = S.Γ := by
  have e : k - Γ.w = Γ.u + E := by rw [← eq.1, h.eq.1]; abel
  refine exists_less S ⟨eq.1, eq.2.trans (congrArg _ eq.1), h.eq.2.1.trans (congrArg _ (sub_eq_of_eq_add' e).symm)⟩ (fun a m => ?_) kills sites base (fun x m => ?_)
    (fun x m => (h.units x m).imp fun _ h => by rw [h, ← e]) le_rfl
  · obtain ⟨x, i, rfl⟩ := h.first a m; exact (@Finset.mem_image _ _ (_) ..).2 ⟨x, i, by rw [row, e]⟩
  obtain ⟨l, n, c, on, -, x⟩ := h.letters x m
  exact ⟨l, n, c, on.mono (compl_subset_compl.2 sites), e ▸ x⟩
end Plot

end FormsAsCovers.Summit.Robustness.Degrees
