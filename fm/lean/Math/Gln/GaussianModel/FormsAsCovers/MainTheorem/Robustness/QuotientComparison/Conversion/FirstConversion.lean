import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Comparison.FreeSheafQuotients

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.StrongRankDescent

open CategoryTheory GaussianFoundations QuaternionForms RamanujanBound Ram Filter Topology Robustness Set
open Grand.Variety (ev)
open GaussianFoundations.Laurent hiding reach
open Summit.Model (dim)
open Grand.Limit (Divisors IsConvex)
open Products.Rough (HasLengths ex dm twist)
open Transport (IsAmple ground fixed)
open Robustness.Covers (Cvx)
open Robustness.Link (PolarisationComparisonData PolarisedCircleProduct)
open Robustness.Exact (plan)
open Robustness.Compare

variable {P J : Type} [Divisors P] {d L N K : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {H' : (convex (P × ℝ)).Convex} [Fact (X.IsBig H)] {𝕋 : Summit.Near.EvenSiteBaseChange Y}
  {δ η m C : ℝ} {V : P × ℝ → ℝ} {t : Deg H} {Δ : Set (Deg H)} {M : GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} {I : Products.GradedSubmodules M}
  {W : Bool → GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} [∀ j, HasLengths (W j)] (T : PolarisedCircleProduct 𝕋.base.flat H H') (A : PolarisationComparisonData X.line H' V δ) (ψ : X.line.F → X.F) (ℓ : ℕ)
  (U : ∀ a, Submodule 𝕋.base.Cᵐᵒᵖ (M.obj a))

omit [NeZero d] [Fact (X.IsBig H)] in
theorem loss_quot {F : Y.Mod H} [HasLengths F] (S : Products.GradedSubmodules F) (a b s) (l : ex ⊤ ((Summit.Model.Over.mul F a b s).hom.range ⊔ S.1 b) ≤ η) :
    Summit.Model.Over.loss (Products.GradedSubmodules.quot S) a b s ≤ 2 * η + (dim (Products.GradedSubmodules.quot S) a - dim (Products.GradedSubmodules.quot S) b) := by
  have fin a : elen ((Products.GradedSubmodules.quot S).obj a) ≠ ⊤ := Rk.ne_top _ _
  have : ex ⊤ (Summit.Model.Over.mul (Products.GradedSubmodules.quot S) a b s).hom.range ≤ η := le_trans (ENNReal.toReal_mono (Rk.ne_top _ _) <| le_trans
    (Rk.mono ((Submodule.map_top _).trans (Submodule.range_mkQ _)).ge (Submodule.map_le_iff_le_comap.2 (sup_le (by rintro _ ⟨v, rfl⟩; exact ⟨(S.1 a).mkQ v, rfl⟩)
      (Submodule.le_comap_mkQ ..)))) (Rk.map_le (S.1 b).mkQ ..)) l
  rw [Summit.Model.Over.loss_eq (fin a) (fin b)]; linarith only [(Summit.Model.coker_eq (fin b)).ge.trans this]

structure Serves₃ (θ x : ℝ) (a b : Deg H') (f : X.line.F) : Prop where
  bears : Bears U (T.mid A.p) θ x (T.mid (a + A.k + A.k) + (ℓ + 1) • T.mid A.k) (T.mid (b + A.k + A.k) + (ℓ + 1) • T.mid A.k) (ψ (ev f))
  ratio : ∃ r : ℚ, (r : ℝ) ∈ Ico 0 θ ∧ ∃ e σ q, Covers.IsRatio A.p r (b - a) e (ground X.line.self f) σ q

structure Feeds (D : Deck L (T.mid A.k) t η m Δ I) (am : IsAmple (Y.all.rich H) (T.mid A.k)) (g : ∀ j, M ⟶ W j) (φ : ℝ → J → X.line.F) (x₀ : ℝ → X.line.F) (N K : ℕ) (C : ℝ) : Prop where
  rows : ∀ u ∈ offsets A, Cvx u ∧ ∀ x ∈ grid N, ∀ n ≤ K + ℓ + Values.margin d + 3, letI a := T.mid (n • A.k + (x • A.k + u)) + T.mid A.k
    D.IsRow g am (T.mid A.p) a ∧ ∀ j, C * dm (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ ((W j).obj a)) ≤ 1
  kills (z : Deg H') : z.1 ∈ A.𝒵 → 0 ≤ z.1 ∧ Weak.ample H' (1 • A.k + z) ∧ Weak.ample H (1 • T.mid A.k + T.mid z) ∧ ∀ j, ∀ n ∈ Icc 1 N,
    letI a := T.mid (n • A.k + A.k + A.k) + (ℓ + 1) • T.mid A.k; (W j).act a (a + T.mid z) (Y.all.of (T.mid z) 1) = 0
  scalar : ∀ t ∈ (plan (d + 1)).steps, ev (x₀ t) = x₀ t ∧ ∀ Y : X.line.Over, fixed Y (x₀ t) ∈ Subring.center _ ∧ fixed Y (x₀ t) ∈ Y.all.sec ↑(t • A.e) ∧
    ∀ i, fixed Y (φ t i * x₀ t) ∈ Y.all.sec ↑(t • A.k)
  onto : ∀ t ∈ (plan (d + 1)).steps, letI z := ψ (x₀ t); ev z = z ∧ (∀ Y : X.Over, fixed Y z ∈ Y.all.sec (T.mid (t • A.e))) ∧ |breadth (t • A.e)| / T.L ≤ η ∧ ∀ j, ∀ n ∈ Icc 1 N,
    letI a := T.mid (n • A.k + A.k + A.k) + (ℓ + 1) • T.mid A.k; letI b := T.mid (n • A.k + t • A.e + A.k + A.k) + (ℓ + 1) • T.mid A.k
    ex ⊤ ((W j).act a b (Y.all.of (T.mid (t • A.e)) (fixed Y z))).hom.range ≤ η ∧ dm (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ ((W j).obj a)) ≤ dm (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ ((W j).obj b)) + η
  lies {a : Deg H} : Weak.ample H a → LiesOn (TestsBoundedBy.even '' (TestsBoundedBy.even '' (.range TestsBoundedBy.odd ∪ TestsBoundedBy.even '' .range (A.sites.trans TestsBoundedBy.even))))ᶜ (Values.fwd (D.Z.row a) (U a))
  kept : ∀ x ∈ grid N, ∀ a ∈ [A.g, A.g + A.q], ∀ b ∈ Icc (0 : ℝ) 1, letI c := x • A.k + (a + b • A.Z)
    IsNearIsoToQuotients ⊤ (U (T.mid (c + A.k + A.k) + (ℓ + 1) • T.mid A.k)) (fun j => ((g j).app _).hom.ker) (.ofReal η) ∧
    (∀ j, Rk ⊤ (U (T.mid (c + A.k + A.k) + (ℓ + 1) • T.mid A.k) ⊓ I.1 _ ⊔ ((g j).app _).hom.ker) ≤ .ofReal η + .ofReal η) ∧ ∀ t ∈ (plan (d + 1)).steps,
      IsSpot (Δ := Δ) (p := T.mid A.k) (K := L) (T.mid (c + t • A.k + A.k + A.k) + (ℓ + 1) • T.mid A.k) ∧ ∀ i, Serves₃ T A ψ ℓ U A.θ' η c (c + t • A.k) (φ t i * x₀ t)
  base : ∀ x ∈ grid N, ∀ a ∈ [A.g, A.g + A.q], ∀ b ∈ Icc (0 : ℝ) 1, ∀ b' ∈ Icc 0 1, b ≤ b' → ∀ δ > 0, ∀ᶠ θ in 𝓝[>] 0, ∀ᶠ f in A.𝓕 (b' - b),
    Serves₃ T A ψ ℓ U θ δ (x • A.k + (a + b • A.Z)) (x • A.k + (a + b' • A.Z)) (move A.sites f)
  letters : ∀ x ∈ grid N, ∀ f ∈ A.S, ∀ b ∈ Icc (0 : ℝ) 1, Serves₃ T A ψ ℓ U A.θ' η (x • A.k + (A.g + b • A.Z)) (x • A.k + (A.g + A.q + b • A.Z)) (move A.taken f)

variable {T A ψ ℓ U} {D : Deck L (T.mid A.k) t η m Δ I} {am : IsAmple (Y.all.rich H) (T.mid A.k)} {g : ∀ j, M ⟶ W j} {φ : ℝ → J → X.line.F}

theorem Feeds.exists_kernel {x₀} (_ : Feeds T A ψ ℓ U D am g φ x₀ N K C) (z : 0 ≤ η) (j) : ∃ S, D.IsKernel g am (T.mid A.p) j S := Deck.exists_kernel z j

theorem _root_.FormsAsCovers.Summit.Robustness.Compare.Deck.Aims.exists_kernel {V} {A : PolarisationComparisonData X H V δ} {D : Deck L A.k t η m Δ I} {φ : ℝ → J → X.F} {x₀} (_ : D.Aims A g U φ x₀ N C) (z : 0 ≤ η) (j) :
    ∃ S, D.IsKernel g (A.isAmple Y) A.p j S := Deck.exists_kernel z j

set_option maxHeartbeats 600000 in
theorem Feeds.fits {x₀ ε η'} {S : Bool → _} (h : Feeds T A ψ ℓ U D am g φ x₀ N K C) (ker : ∀ j, D.IsKernel g am (T.mid A.p) j (S j)) (ap : IsAmple (Y.all.rich H) (T.mid A.p))
    (eq : ∀ f, ground 𝕋.base.flat (ψ f) = T.fn (ground _ f)) (cv : Cvx (T.mid A.k + t) ∧ Cvx (-t)) (η0 : 0 < η) (one : 1 ≤ C) (half : A.θ' ≤ 1 / 2) (slim : (d + 3) * A.θ' * (L ^ d * m) ≤ η)
    (trade : Values.conversionConstantCost d * (2 * η) ≤ ε) (large : 21 * η ≤ η') : Fits T (D.rel U ((ℓ + 1) • T.mid A.k)) A (fun j => twist (S j) ((ℓ + 1) • T.mid A.k + t)) φ x₀ N K C η' ε := by
  have ck : Cvx A.k := (A.isAmple Y.line).nef
  have mid {a} (c : Cvx a) : Cvx (T.mid a) := Summit.Line.isConvex_middle c
  have row {u x} (i : u ∈ offsets A) (k : x ∈ grid N) (n : ℕ) (l : n ≤ K + 2) {a} (e : n • A.k + (x • A.k + u) = a) : 
      Cvx (T.mid a + (ℓ + 1) • T.mid A.k - T.mid A.k - T.mid A.p) ∧ Cvx (T.mid a + ℓ • T.mid A.k) ∧
      (∀ n ∈ Icc 1 (1 + Values.margin d), D.IsRow g am (T.mid A.p) (n • T.mid A.k + (T.mid a + ℓ • T.mid A.k))) ∧ D.IsRow g am (T.mid A.p) (T.mid a + (ℓ + 1) • T.mid A.k) ∧
        ∀ j, C * ex ⊤ ((S j).1 (T.mid a + ((ℓ + 1) • T.mid A.k + t))) ≤ 1 := by
    subst e
    obtain ⟨c, all⟩ := h.rows u i
    have low : Cvx (n • A.k + (x • A.k + u) - A.p) := ((((ck.smul (sub_nonneg.2 k.1.1)).add c).add (ck.smul n.cast_nonneg)).add (Cvx.of (a := A.k - A.p) (A.dom Y.line).2)).congr
    replace low := Cvx.add (map_sub T.mid .. ▸ mid low) ((mid ck).smul ℓ.cast_nonneg)
    have this := all x k (n + ℓ) (by omega)
    rw [show T.mid ((n + ℓ) • A.k + (x • A.k + u)) + T.mid A.k = T.mid (n • A.k + (x • A.k + u)) + (ℓ + 1) • T.mid A.k by simp only [map_add, map_nsmul]; module] at this
    refine ⟨low.congr, (low.add (Cvx.of (a := T.mid A.p) ap.nef)).congr, fun i ⟨a, b⟩ => ?_, this.1,
      fun j => (mul_le_mul_of_nonneg_left (sub_nonneg.1 ((ker j).length η0.le this.1).1) (zero_le_one.trans one)).trans (this.2 j)⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le a
    exact (congrArg _ (by simp only [map_add, map_nsmul]; module)).mp (all x k (n + ℓ + i) (by omega)).1
  have len j a : dim (Products.GradedSubmodules.quot (twist (S j) ((ℓ + 1) • T.mid A.k + t))) a = ex ⊤ ((S j).1 (a + ((ℓ + 1) • T.mid A.k + t))) := congrArg ENNReal.toReal (Rk.top_bot_quotient _)
  have unit {j a} (l : C * ex ⊤ ((S j).1 a) ≤ 1) := (le_mul_of_one_le_left (Products.Rough.ex_nonneg ..) one).trans l
  have ray {a b} (i : a ∈ [A.g, A.g + A.q]) (m : b ∈ Icc (0 : ℝ) 1) : a + b • A.Z ∈ offsets A := .inr (.inl ⟨a, i, b, m, rfl⟩)
  have two {u x} (i : u ∈ offsets A) (k : x ∈ grid N) := row (a := x • A.k + u + A.k + A.k) i k 2 (by simp) (by module)
  have letter {u x b f θ ε ε'} (i : u ∈ offsets A) (k : x ∈ grid N) (h : Serves₃ T A ψ ℓ U θ ε (x • A.k + u) b f)
      (s : IsSpot (Δ := Δ) (p := T.mid A.k) (K := L) (T.mid (b + A.k + A.k) + (ℓ + 1) • T.mid A.k)) (z : 0 < ε) (l : θ ≤ 1 / 2) (le : ε + (d + 3) * θ * (L ^ d * m) ≤ ε') :
      PreservesAfterTwoSteps T (D.rel U ((ℓ + 1) • T.mid A.k)) A.k A.p θ ε' (x • A.k + u) b f := ⟨eq (ev f) ▸ Robustness.Link.respects_ratio_iff.2 fun _ _ _ r =>
    (Deck.respects h.bears (two i k).2.2.2.1 s ap z.le l cv (two i k).1 r).trans (ENNReal.ofReal_le_ofReal le), h.ratio⟩
  have enough : η + (d + 3) * A.θ' * (L ^ d * m) ≤ η' := by linarith only [slim, η0, large]
  refine ⟨fun u i x k j => ?_, fun j n i => ?_, h.scalar, fun s i => ?_, fun a z on => ?_, fun x k a i b l => ?_, fun x k a i b l b' l' le δ z => ?_,
    fun x k f i b l => letter (ray (.head _) l) k (h.letters x k f i b l) (two (ray (.tail _ (.head _)) l) k).2.2.2.1.self η0 half enough⟩
  · have new : IsAmple (𝕋.base.flat.all.rich H) (T.mid A.k) := am
    obtain ⟨y, chart, mem, -⟩ := 𝕋.base.flat.all.params new.nef
    have := IsAmple.same (𝔸' := Transport.axesOf new y) new (Transport.noZero_axesOf new chart)
    refine ⟨y, mem, fun n l => ?_⟩
    obtain ⟨-, c, all, -, size⟩ := row i k n (le_add_right (Finset.mem_Icc.1 l).2) rfl
    rw [← map_nsmul T.mid n, ← map_add T.mid, len]
    have := ((ker j).converts c all).flaw (Transport.axesOf new y) rfl 1 (by simp)
    rw [defect_quot_twist_eq (S j), show ∀ a : Deg H, 1 • T.mid A.k + (a + ℓ • T.mid A.k + t) = a + ((ℓ + 1) • T.mid A.k + t) from fun _ => by module, ← defect_quot_twist_eq (S j)] at this
    exact ⟨(kos_eq (Transport.axesOf new y) _).trans_le (ENNReal.ofReal_le_ofReal (this.trans trade)), unit (size j)⟩
  · obtain ⟨-, c, all, -, size⟩ := row (a := n • A.k + A.k + A.k) (.inl rfl) (mem_grid i) 2 (by simp) (by module)
    refine ⟨(len ..).symm ▸ size j, fun z k => ?_⟩
    obtain ⟨pos, high, low, zero⟩ := h.kills z k
    rw [map_add T.mid _ z, Summit.Model.Over.mul, add_sub_cancel_left]
    exact ⟨pos, high, ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun v => (Submodule.Quotient.mk_eq_zero _).2 ((ker j).kills (a := T.mid (n • A.k + A.k + A.k)) (o := (ℓ + 1) • T.mid A.k)
      (by module) c all (fun _ => pos _) low (zero j n i) v)))⟩
  · obtain ⟨even, sec, thin, old⟩ := h.onto s i
    refine ⟨_, sec _, eq _, fun j n k => ?_⟩
    obtain ⟨-, -, -, r, -⟩ := row (a := n • A.k + A.k + A.k) (.inl rfl) (mem_grid k) 2 (by simp) (by module)
    obtain ⟨-, -, -, r', size⟩ := row (a := n • A.k + s • A.e + A.k + A.k) (.inr (.inr ⟨s, i, rfl⟩)) (mem_grid k) 2 (by simp) (by module)
    have e : T.mid (s • A.e) = T.mid (n • A.k + s • A.e + A.k + A.k) - T.mid (n • A.k + A.k + A.k) := by rw [← map_sub]; congr 1; module
    specialize old j n k
    rw [e] at old sec
    generalize T.mid (n • A.k + s • A.e + A.k + A.k) = b, T.mid (n • A.k + A.k + A.k) = a at old sec r r' size ⊢
    have new := (ker j).coker η0.le r r' even (sec Y) old.1
    have loss := loss_quot (twist (S j) ((ℓ + 1) • T.mid A.k + t)) a b (fixed _ (ψ (x₀ s))) new
    rw [len, len] at loss; rw [len]
    linarith only [large, loss, old.2, ((ker j).length η0.le r).1, ((ker j).length η0.le r').2, (mul_le_of_le_one_right (by positivity) (unit (size j))).trans thin]
  · rw [Deck.rel]
    by_cases am : Weak.ample H (a + (ℓ + 1) • T.mid A.k); swap; · rw [iSup_neg am]; rintro _ rfl; exact map_zero _
    rw [iSup_pos am, Covers.mul_twist]
    exact fun v k => mem_of_eq_of_mem (s := borne t D.Z D.ρ (U (a + (ℓ + 1) • T.mid A.k))) (Summit.Free.mul_module (Summit.Model.Over.const_mem_sub z _) v)
      (borne_const am (h.lies am) (UltraPower.lies_mk _ on) k)
  · obtain ⟨ties, full, kept⟩ := h.kept x k a i b l
    exact ⟨(Deck.IsKernel.isNearIsoToQuotients_rel ker (two (ray i l) k).2.2.2.1 ties full).mono (ENNReal.ofReal_le_ofReal (by linarith only [η0, large])),
      fun s n j => letter (ray i l) k ((kept s n).2 j) (kept s n).1 η0 half enough⟩
  filter_upwards [h.base x k a i b l b' l' le _ (half_pos z), ((show Continuous fun θ : ℝ => (d + 3) * θ * (L ^ d * m) by fun_prop).tendsto' 0 0 (by simp)
    |>.mono_left nhdsWithin_le_nhds).eventually_le_const (half_pos z), Ioc_mem_nhdsGT one_half_pos] with θ h small le
  exact h.mono fun f h => letter (ray i l) k h (two (ray i l') k).2.2.2.1.self (half_pos z) le.2 (by linarith only [small])

end FormsAsCovers.Summit.Prime.StrongRankDescent
