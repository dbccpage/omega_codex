import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.BaseTransport.ExactSubmodules.BasePreservesSubmodules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.BaseTransport.QuotientLiftLeak
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.BaseTransport.ExactSubmodules.ScalarMultiples
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Pairs.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Along
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Filter Topology Summit.Model Summit.Model.Over Matrix MulOpposite
open GaussianFoundations.TestsBoundedBy (even odd spare)
open Grand.Limit (Divisors IsConvex)
open Weak (ample)
open Summit.Prime (stack pair)
open Summit.Prime.StrongRankDescent (Stiff Termwise)
variable {B : Summit.Prime.Ground} {P K F I ι κ : Type} [Divisors P] [OpField K] [Countable I] [Fintype ι] [DecidableEq ι] [Fintype κ] {d m : ℕ} {X : Summit.Model P d} {Y : X.Over}
  {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {a b : Deg H} {𝒰 : Ultrafilter I} {c : B.Cell 𝒰} {T : Set Site} {E G : Site ↪ Site} {α β : ι → Type} [∀ l, Fintype (α l)]
  [∀ l, Fintype (β l)]
local notation "𝐊" => Op (Summit.Prime.Values.L (Summit.Prime.Ground.Cell.Λ c m))

def Obeys (R : Summit.Prime.Inner Y H A) (j : F → Y.Fn) (ψ : F → B.E) (𝓕 : Filter F) : Prop := ∀ ⦃a b : Deg H⦄, ample H a → IsConvex (b - a).1 → ∀ ε > 0, ∃ η > 0,
  ∀ᶠ x in 𝓕, ∀ s ∈ Y.all.sec ↑(b - a), ∀ t ∈ Y.all.sec ↑(b - a), ‖Y.fn s * j x - Y.fn t‖ ≤ η →
    Mx.rk ((R.act a b fun _ => t).map A.ι - op (UltraPower.diag tripleUltrafilter (ψ x)) • (R.act a b fun _ => s).map A.ι) ≤ ε

variable (E G) in
structure AgreesOnSites (S : Set Site) : Prop where
  same : ∀ t ∈ Set.range odd ∪ even '' S, G t = E t
  apart (s : Site) : ∀ t ∉ Set.range odd ∪ even '' S, E s ≠ G t

theorem screens (Q : Summit.Prime.Inner Y H A) {S} (le : B.rows ⊆ S) (same : ∀ t ∈ Set.range odd ∪ even '' S, G t = (Summit.Prime.exists_back (Q.site.trans even)).choose t)
    (other : ∀ t ∉ even '' (S \ B.rows), G t = odd t) : AgreesOnSites (Summit.Prime.exists_back (Q.site.trans even)).choose G S := by
  obtain ⟨back, rest⟩ := (Summit.Prime.exists_back (Q.site.trans even)).choose_spec
  refine ⟨same, fun s t n e => ?_⟩
  rw [other t fun k => n (.inr (Set.image_mono Set.sdiff_subset k))] at e
  obtain ⟨u, rfl⟩ | no := em (∃ u, Q.site.trans even u = s); · rw [back] at e; simp at e
  obtain rfl := odd.injective ((rest s no).symm.trans e)
  obtain ⟨u | u, rfl⟩ := TestsBoundedBy.halves.surjective s; swap; exact n (.inl ⟨u, rfl⟩)
  obtain ⟨v, rfl⟩ := Q.range_site.ge fun k : u ∈ B.rows => n (.inr ⟨u, le k, rfl⟩)
  exact no ⟨v, rfl⟩

theorem AgreesOnSites.exists_moves {S V : Set Site} (h : AgreesOnSites E G S) (few : S.Countable) (count : T.Countable) (cV : V.Countable) {M N : Type} [MulAction 𝔖 M] [Nominal M]
    [MulAction 𝔖 N] [Nominal N] (x : M) {y : N} (on : Lies (.range odd ∪ even '' T) y) :
    ∃ γ g : 𝔖, (∀ t ∈ T, γ t ∈ V → γ t ∈ S) ∧ g • x = QuaternionForms.move E x ∧ g • spare γ • y = QuaternionForms.move G y := by
  classical
  obtain ⟨⟨C, cC, lx⟩, D, sub, cD, ly⟩ := And.intro (exists_lies x) on.exists_countable
  obtain ⟨J, off⟩ := Summit.Prime.Pairs.exists_avoid (few.union (cV.union (cC.preimage even.injective)))
  obtain ⟨γ, spec⟩ := Site.exists_extend (few.union count) (f := fun t => if t ∈ S then t else J t) fun s _ t _ => by
    dsimp only; split_ifs with p q q; exacts [id, fun e => (off t (.inl (e ▸ p))).elim, fun e => (off s (.inl (e ▸ q))).elim, (J.injective ·)]
  have fix : ∀ t ∈ Set.range odd ∪ even '' S, spare γ t = t := by rintro _ (⟨t, rfl⟩ | ⟨t, n, rfl⟩); exacts [by simp, by simp [spec t (.inl n), n]]
  have mixed {s t} (p : s ∈ C) (q : t ∉ C) (e : E s = G ((spare γ).symm t)) : False := h.apart s _ (fun k =>
    q (by rwa [E.injective (e.trans (h.same _ k)), ← fix _ k, Equiv.apply_symm_apply] at p)) e
  obtain ⟨g, eq⟩ := Site.exists_extend (cC.union (cD.image (spare γ))) (f := fun t => if t ∈ C then E t else G ((spare γ).symm t)) fun s _ t _ => by
    dsimp only; split_ifs with p q q; exacts [(E.injective ·), (mixed p q · |>.elim), (mixed q p ·.symm |>.elim), fun e => (spare γ).symm.injective (G.injective e)]
  refine ⟨γ, g, fun t n => ?_, (move_eq E lx fun t n => (eq t (.inl n)).trans (ite_eq_left n)).symm, (mul_smul ..).symm.trans (move_eq G ly fun t n => ?_).symm⟩
  · rw [spec t (.inr n)]; split_ifs with p; exacts [fun _ => p, fun k => (off t (.inr (.inl k))).elim]
  rw [Equiv.Perm.mul_apply, eq _ (.inr ⟨t, n, rfl⟩)]
  split_ifs with p; swap; simp
  suffices k : t ∈ Set.range odd ∪ even '' S by rw [fix t k, h.same t k]
  refine (sub n).imp_right ?_
  rintro ⟨u, i, rfl⟩
  exact ⟨u, by_contra fun k => off u (.inr (.inr (by simpa [spec u (.inr i), k] using p))), rfl⟩

theorem AgreesOnSites.keeps {S : Set Site} (h : AgreesOnSites E G S) (few : S.Countable) {α : Type} [Fintype α] {W : Matrix α κ 𝐊} (span : c.HasSpan m T W) {a : B.ring} (off : Lies Sᶜ a.1) :
    ∃ C : Matrix κ κ 𝐊, QuaternionForms.move E (c.ρ m (B.ofFixed I a)) • W.map (moveHom G) = W.map (moveHom G) * C := by
  obtain ⟨V, sub, cV, off⟩ := off.exists_countable
  obtain ⟨γ, g, away, first, second⟩ := h.exists_moves few span.count cV (c.ρ m (B.ofFixed I a)) span.on
  obtain ⟨C, e⟩ := (span.copy γ).keeps a (off.mono (by rintro _ n ⟨t, k, rfl⟩; exact sub n (away t k n)))
  replace second (i k) : moveHom G (W i k) = g • spare γ • W i k := ((congrFun₂ second i k).trans (map_move G (fun w : Matrix _ _ 𝐊 => w i k) (fun _ _ => rfl) _)).symm
  refine ⟨g • C, Matrix.ext fun i k => ?_⟩
  simpa only [← first, mul_apply, map_apply, second, Matrix.smul_apply, Finset.smul_sum, smul_eq_mul, smul_mul'] using congrArg (g • ·) (congrFun₂ e i k)

structure IsScalar {α : Type} (Z : Set K) (T : Set Site) (U : Submodule Kᵐᵒᵖ (α → K)) : Prop where
  fg : U.FG
  stays : Summit.Prime.Pairs.Stays T U
  keeps : ∀ z ∈ Z, ∀ v ∈ U, z • v ∈ U

variable (c m) in
def scalars (χ : Op (c.Λ m).L →+* K) : Set K := (fun a => χ (c.ρ m (B.ofFixed I a))) '' {a | Lies B.sitesᶜ a.1}

variable (s : B.SplitsAt 𝒰) (h : B.SplitsAt tripleUltrafilter) {π : ι → I → ℕ × ℕ × ℕ} (e : ∀ l, 𝒰.map (π l) = tripleUltrafilter) (Q : ι → Summit.Prime.Inner Y H A) (φ : Op (c.Λ m).L →+* K)

abbrev summand (l : ι) : Weak.Rows K (ample H) (Q l).n Y.all.sec := ((Q l).rows h (c.along (π l) (e l)) m).map φ

variable {h e Q φ} {S : Submonoid Y.Fn} {W : ∀ l, Weak.Rows (Power K) (ample H) (Q l).n Y.wideSec} {j : F → Y.Fn} {ψ : F → B.E}

set_option maxHeartbeats 800000 in
include s in
theorem IsScalar.isLinear {χ} {V} (scalar : IsScalar (scalars m c χ) T V) (big : X.IsBig H) (stiff : ∀ l, Stiff (summand h e Q φ l))
    (seq : ∀ l, Termwise (.id _) (summand h e Q φ l) (W l)) (site : ∀ l, φ.comp (Q l).hide = χ) (reads : c.Reads m χ B.sites T) (few : T.Countable) (am : ample H a)
    (cv : IsConvex (b - a).1) (le : a.1 ≤ b.1) (obeys : ∀ l, Obeys (Q l) j ψ (comap j (Y.nearby ↑(b - a)))) (sub : ∀ y ∈ S, ∃ x, j x = y ∧ Lies B.sitesᶜ (ψ x))
    (one : V ≤ Mx.img ((sum Y.all (summand h e Q φ)).act a a 1)) : IsLinear (a := a) S (sum Y.wide W) V b := by
  obtain ⟨N, on, eq⟩ := scalar.stays.liesOn few scalar.fg
  obtain rfl := eq.trans ((le_of_zero scalar.fg ((Rk.closure_left ..).trans (Rk.eq_zero le_rfl))).antisymm (Rk.le_closure _))
  obtain ⟨U, rfl⟩ : ∃ U : ∀ l, Matrix (Fin ((Q l).n a)) _ K, stackedColumns U = N :=
    ⟨fun l r => N ((Summit.Prime.label _).symm ⟨l, r⟩), funext fun _ => congrArg N (Equiv.symm_apply_apply ..)⟩
  have back : stack U = (stackedColumns U).submatrix (Summit.Prime.label _).symm id := by simp [stackedColumns]
  have spans : c.Sees m χ B.sites T (stack U) := back ▸ ⟨reads, lies_pi.2 fun _ => lies_pi.2 fun _ => on _ _, fun x off => by
    choose C spec using fun j => scalar.keeps _ ⟨x, off, rfl⟩ (stackedColumns U · j) ⟨Pi.single j 1, by ext; simp⟩
    exact ⟨.of fun i j => C j i, Matrix.ext fun i j => (congrFun (spec j) _).symm⟩⟩
  replace one := (diagOf_mul_pile ..).symm.trans (mul_of_le ((sum Y.all (summand h e Q φ)).mul_one (Y.all.one_mem_sub a)) one)
  replace one : (stack fun l => (summand h e Q φ l).act a a 1 * U l) = stack U := by simpa [stackedColumns] using congrArg (submatrix · (Summit.Prime.label _).symm id) one
  refine isLinear_sum big stiff seq am cv le (fun l => funext fun r => congrFun one ⟨l, r⟩) fun g step ε z => ?_
  have p := Weak.isConvex_of_ample am
  have top : ample H g := add_sub_cancel a g ▸ (ample H).add am step
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt z (4 * Fintype.card ι)
  choose η η0 near using fun l => obeys l am step δ δ0
  obtain ⟨θ, low, θ0⟩ := ((eventually_all.2 fun l => Ioc_mem_nhdsGT (η0 l)).and self_mem_nhdsWithin).exists
  refine ⟨θ, θ0, _, eventually_comap.1 (eventually_all.2 near), ?_⟩
  rintro _ ⟨nx, mx⟩ _ ⟨ny, my⟩ τ mτ μ mμ ν mν ex ey
  obtain ⟨⟨x, rfl, ox⟩, y, rfl, oy⟩ := And.intro (sub _ mx) (sub _ my)
  have loc (l) {t} (k : t ∈ Y.all.sec ↑(g - a)) := (Q l).isLocal (s := fun _ => t) ⟨p, Weak.isConvex_of_ample top, fun _ => k⟩
  let M {t} (k : t ∈ Y.all.sec ↑(g - a)) (l) : Matrix _ _ s.ring := .of fun i o => ⟨_, (loc l k i o).move s (e l) 1⟩
  have eq {t} (k : t ∈ Y.all.sec ↑(g - a)) (l) : (summand h e Q φ l).act a g t = (M k l).map (χ.comp (s.loc c m)) := site l ▸
    (congrArg (Matrix.map · φ) ((Q l).rows_act h (c.along (π l) (e l)) m am top)).trans (Matrix.ext fun i o => congrArg (φ.comp (Q l).hide) ((loc l k i o).loc_along s (e l) c m).symm)
  have error {x t} (k : t ∈ Y.all.sec ↑(g - a)) (l) : Mx.rk ((M k l).map s.ring.subtype - op (UltraPower.diag 𝒰 (ψ x)) • ((Q l).act a g fun _ => τ).map (B.move (e l) 1 <| A.ι ·)) =
      Mx.rk (((Q l).act a g fun _ => t).map A.ι - op (UltraPower.diag tripleUltrafilter (ψ x)) • ((Q l).act a g fun _ => τ).map A.ι) := by
    have : B.move (e l) 1 (UltraPower.diag tripleUltrafilter (ψ x)) = UltraPower.diag 𝒰 (ψ x) := (Summit.Prime.Ground.move_mk (e l) 1 fun _ => ψ x).trans (congrArg _ (funext fun _ => B.act_one _))
    refine .trans (congrArg Mx.rk (Matrix.ext fun i o => ?_)) (Weak.Action.rk_map (B.move (e l) 1).toRingHom _)
    simp [M, ← this]
  simp only [eq mμ, eq mν]
  refine (spans.rk_pair_le h s ox oy _ (M mμ) (M mν)).trans (add_le_add le_rfl
    ((mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _ fun l _ => add_le_add ((error mμ l).trans_le (nx x rfl l τ mτ μ mμ (ex.trans (low l).2)))
      ((error mν l).trans_le (ny y rfl l τ mτ ν mν (ey.trans (low l).2)))) zero_le_two).trans ?_))
  rw [nsmul_eq_mul, Finset.card_univ]; linarith only [small]

end FormsAsCovers.Summit.Robustness.Along
