import Gln.GaussianModel.Varieties.Contraction.IntegralKernel
import Gln.GaussianModel.Varieties.Relation.Test

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 5
noncomputable section
namespace GaussianVarieties.Contract
open Filter Topology Module RamanujanBound Function Finset Local Local.Value GaussianCohomology GaussianFoundations.Laurent
open Jets (rlen)

attribute [local irreducible] Value.eval Value.map Mod.tensAct Value.sub Value.part Value.mark koszulHomologyLength₄ rlen Germs.dim Germs.defect

section
variable {I J : Type} {l : Filter I} {r f g : I → ℝ} {a b : ℝ}

def parts (V : Set J) : Filter (Set J) := atTop.map fun s : Finset V => Subtype.val '' (s : Set V)

instance (V : Set J) : (parts V).NeBot := map_neBot

theorem eventually_parts (V : Set J) : ∀ᶠ s in parts V, s.Finite ∧ s ⊆ V := eventually_map.2 (.of_forall fun _ => ⟨Set.toFinite _, by simp⟩)

theorem eventually_mem_parts {V : Set J} {w} (h : w ∈ V) : ∀ᶠ s in parts V, w ∈ s :=
  eventually_map.2 ((eventually_ge_atTop {⟨w, h⟩}).mono fun _ l => ⟨_, singleton_subset_iff.1 l, rfl⟩)

theorem tendsto_parts {V : Set J} {f : I → Set J} (h : ∀ᶠ i in l, (f i).Finite ∧ f i ⊆ V) (k : ∀ w ∈ V, ∀ᶠ i in l, w ∈ f i) : Tendsto f l (parts V) :=
  (atTop_basis.map _).tendsto_right_iff.2 fun s _ => by
    filter_upwards [h, s.eventually_all.2 fun w _ => k w w.2] with i a b
    exact ⟨(a.1.preimage Subtype.val_injective.injOn).toFinset, fun w m => by simpa using b w m, by simpa using a.2⟩

theorem tendsto_image_parts (f : I → J) (V : Set I) : Tendsto (f '' ·) (parts V) (parts (f '' V)) :=
  tendsto_parts ((eventually_parts V).mono fun _ h => ⟨h.1.image f, Set.image_mono h.2⟩)
    (Set.forall_mem_image.2 fun _ m => (eventually_mem_parts m).mono fun _ => Set.mem_image_of_mem f)

variable (l r f a) in
def Below : Prop := ∀ b > a, ∀ᶠ i in l, f i ≤ b * r i

theorem Below.mono (h : Below l r g a) (k : ∀ i, f i ≤ g i) (le : a ≤ b) : Below l r f b := fun c p => (h c (le.trans_lt p)).mono fun i => (k i).trans

theorem Below.add (h : Below l r f a) (k : Below l r g b) : Below l r (fun i => f i + g i) (a + b) := fun c p => by
  filter_upwards [h ((c + a - b) / 2) (by linarith), k ((c + b - a) / 2) (by linarith)] with i x y; linarith

theorem Below.of (p : ∀ i, 0 < r i) (K : ℝ) (h : ∀ η > 0, ∀ᶠ i in l, f i ≤ (a + K * η) * r i) : Below l r f a := fun _ q =>
  have ⟨η, q, lt⟩ := exists_pos_mul_lt (sub_pos.2 q) K
  (h η q).mono fun i h => h.trans (by nlinarith [p i])

theorem Below.mul (h : Below l r f a) (p : ∀ i, 0 < r i) (q : 0 ≤ b) : Below l r (b * f ·) (b * a) :=
  .of p b fun η k => (h (a + η) (by simpa)).mono fun _ h => by nlinarith

theorem Below.sum (p : ∀ i, 0 < r i) {s : Finset J} {f : J → I → ℝ} (h : ∀ j ∈ s, Below l r (f j) a) : Below l r (∑ j ∈ s, f j ·) (#s * a) :=
  .of p #s fun η k => (s.eventually_all.2 fun j m => h j m (a + η) (by simpa)).mono fun _ h => (sum_le_card_nsmul _ _ _ h).trans_eq (by ring)

theorem Below.null (h : Below l r f a) (p : ∀ i, 0 < r i) (q : ∀ i, 0 ≤ g i) (t : Tendsto g l (𝓝 0)) : Below l r (fun i => g i * f i) 0 := fun c k => by
  filter_upwards [h (a + 1) (by simp), (t.mul_const (a + 1)).eventually_lt_const (u := c) (by simpa)] with i x y; nlinarith [p i, q i]

theorem Below.le [l.NeBot] (h : Below l r (|f ·|) a) (p : ∀ i, 0 < r i) (t : Tendsto (fun i => f i / r i) l (𝓝 b)) : |b| ≤ a :=
  le_of_forall_gt_imp_ge_of_dense fun c k => le_of_tendsto t.abs ((h c k).mono fun i h => by rwa [abs_div, abs_of_pos (p i), div_le_iff₀ (p i)])

theorem Below.tendsto {l : Ultrafilter I} (h : Below l r (|f ·|) a) (p : ∀ i, 0 < r i) : Tendsto (fun i => f i / r i) l (𝓝 (limUnder l fun i => f i / r i)) :=
  tendsto_nhds_limUnder <| ((isCompact_closedBall 0 (a + 1)).ultrafilter_le_nhds' (l.map fun i => f i / r i)
    ((h (a + 1) (by simp)).mono fun i h => by simpa [abs_of_pos (p i), div_le_iff₀ (p i)])).imp fun _ => And.right

end

variable {A F R α β K K' : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [Fintype α] [Fintype β] {S T : Blocks}

theorem map_ker (f : K → K') (W : Problem S K α) (g : Matrix α β K) : (W ∪ .ker g).map f = W.map f ∪ .ker (g.map f) :=
  (Set.image_union ..).trans (congrArg _ (Set.range_comp ..).symm)

theorem map_comap [Ring K] [Ring K'] (f : K →+* K') (W : Problem S K α) (g : Matrix α β K) (V : Problem S K β) :
    (W ∪ V.comap g).map f = W.map f ∪ (V.map f).comap (g.map f) := by
  simp only [Problem.map, Problem.comap, Set.image_union, Set.image_image]; congr! 2; exact Prod.ext rfl (funext (f.map_mulVec g _))

theorem far_sol {G : Local A} {Λ : Type} [Ring Λ] [BigLength Λ] [Ring K] [Ring K'] (f : K →+* G.Coef) (f' : K →+* K') {Q : G.Value Λ} {x : S.Mark → Submodule Λ Q} {N z}
    (h : Q.Fine z N) (e : x .zero = ⊥) (d : ∀ {α : Type} [Fintype α], Problem S K' α → ℝ) {ε r : ℝ} (W : Problem S K α) (g : Matrix α β K) (V : Problem S K β) :
    letI P {α : Type} [Fintype α] (W : Problem S K α) := |rlen Λ (Q.sol x (W.map f) N) - d (W.map f') * r| ≤ ε * r
    P W → P V → P (W ∪ .ker g) → P (W ∪ V.comap g) → far (Q.sol x (W.map f) N) (Q.forms (g.map f)) (Q.sol x (V.map f) N) ≤
      (d (W.map f') + d (V.map f') + d (W.map f' ∪ .ker (g.map f')) - 2 * d (W.map f' ∪ (V.map f').comap (g.map f')) + 5 * ε) * r := by
  have := h.fin
  beta_reduce
  rw [far_eq, map_ker, map_ker, map_comap, map_comap, sol_ker _ e, sol_comap _ h.whole]
  simp only [abs_le]; intros; linarith

theorem map_map {S : Blocks} {α K K' K'' : Type} (f : K → K') (g : K' → K'') (W : Problem S K α) : (W.map f).map g = W.map (g <| f ·) := Set.image_image ..

namespace Shallow
variable {X : Variety A} [e : Embedded X S] [Jets.Base X] [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {γ : Germs F R} {side : S.ι → Bool} {E : Factor}
  (g : Shallow X γ side E)

def germ : g.lifts →ₐ[Qbar] F := (AlgHom.fst ..).comp g.lifts.val
def term (t : ℕ) : g.lifts →ₐ[Qbar] (g.v t).Coef := (Pi.evalAlgHom _ _ t).comp ((AlgHom.snd ..).comp g.lifts.val)

theorem tendsto_defect (V : Problem T g.lifts α) (a) : Tendsto (fun U : Problem .. => γ.defect (U.map g.germ) a) (parts V) (𝓝 (γ.defect (V.map g.germ) a)) :=
  (tendsto_map'_iff (f := (γ.defect · a)) |>.2 (γ.tendsto_defect_part (V.map g.germ) a)).comp (tendsto_image_parts _ V)

def Tests (f : ∀ t, ∀ {α : Type} [Fintype α], Problem T (g.v t).Coef α → ℝ) (grid : Finset (T.ι → ℝ)) : Prop := ∃ m C, γ.IsTest m grid C ∧
  ∀ {α : Type} [Fintype α] (V : Problem T g.lifts α), (∀ a ∈ grid, γ.defect (V.map g.germ) a = 0) →
    Tendsto (fun p : Problem T g.lifts α × ℕ => f p.2 (p.1.map (g.term p.2))) ((parts V).curry g.filter) (𝓝 (limUnder atTop fun s => m ((V.map g.germ).part s)))

structure Adds (μ : ∀ t, (g.L t).Func X) (s : Finset ℕ) : Prop where
  out : ∃ C > 0, ∃ ε : ℕ → ℝ, Tendsto ε g.filter (𝓝 0) ∧ ∀ t, 0 ≤ ε t ∧ (g.L t).Adds X (μ t) (g.v t).π s C (ε t)

variable {g} {μ : ∀ t, (g.L t).Func X} {s : Finset ℕ} {r : ℕ → ℝ} {Λ : ℕ → Type} [∀ t, Ring (Λ t)] [∀ t, BigLength (Λ t)]

theorem Adds.tests_of_module_test (h : g.Adds μ s) (p : ∀ t, 0 < r t) {M : ∀ t, (g.v t).Mod (Λ t) _} (N : ∀ t, ∀ {α : Type} [Fintype α], Problem T (g.v t).Coef α → ℚ → Submodule (Λ t) (α → M t))
    (gr : ∀ t {α : Type} [Fintype α] W, (g.L t).Graded X (g.v t).π ((M t).pi α) (N t W))
    (ker : ∀ t {α β : Type} [Fintype α] [Fintype β] W (m : Matrix α β _), N t (W ∪ .ker m) = (N t W · ⊓ ((M t).forms m).ker)) (grid : Finset (T.ι → ℝ)) (B : ℝ)
    (le : ∀ b ∈ s, ∀ {α : Type} [Fintype α] {V : Problem T g.lifts α}, V.Finite →
      Below g.filter r (fun t => rlen (Λ t) (N t (V.map (g.term t)) b)) (B * ∑ a ∈ grid, γ.dim (V.map g.germ) a) ∧
      Below g.filter r (fun t => (g.L t).degreeDefect X ((M t).pi α) (N t (V.map (g.term t)) ·) b) (B * ∑ a ∈ grid, γ.defect (V.map g.germ) a) ∧
      ∀ {β : Type} [Fintype β] {W : Problem T g.lifts β} (m : Matrix β α _), W.Finite →
        Below g.filter r (fun t => far (N t (W.map (g.term t)) b) ((M t).forms (m.map (g.term t))) (N t (V.map (g.term t)) b))
          (B * ∑ a ∈ grid, (γ.defect (V.map g.germ) a + γ.gap (W.map g.germ) (m.map g.germ) (V.map g.germ) a))) (B0 : 0 ≤ B) :
    g.Tests (fun t α _ W => μ t ((M t).pi α) (N t W) / r t) grid := by
  classical
  obtain ⟨C, C0, ε, ε0, h⟩ := h
  let f {α : Type} [Fintype α] (V : Problem T g.lifts α) t := μ t ((M t).pi α) (N t (V.map (g.term t)))
  let L {α : Type} [Fintype α] (V : Problem T g.lifts α) := limUnder g.filter fun t => f V t / r t
  have bd {α : Type} [Fintype α] {V : Problem T g.lifts α} (v : V.Finite) : Below g.filter r (|f V ·|) _ :=
    ((Below.sum p fun b m => (le b m v).1).mul p C0.le).mono (fun t => (h t).2.bounded (gr ..)) le_rfl
  have bound {α : Type} [Fintype α] {V : Problem T g.lifts α} (v : V.Finite) : |L V| ≤ 2 * C * #s * B * ∑ a ∈ grid, γ.dim (V.map g.germ) a :=
    ((bd v).le p ((bd v).tendsto p)).trans <| by
      have : 0 ≤ ∑ a ∈ grid, γ.dim (V.map g.germ) a := sum_nonneg fun _ _ => γ.dim_nonneg
      rw [← sub_nonneg]; ring_nf; positivity
  have add {α β : Type} [Fintype α] [Fintype β] {W : Problem T g.lifts α} {V : Problem T g.lifts β} (m : Matrix α β _) (w : W.Finite) (v : V.Finite) :
      |L W - L (W ∪ .ker m) - L V| ≤ 2 * C * #s * B * ∑ a ∈ grid, (γ.defect (W.map g.germ) a + γ.defect (W.map g.germ ∪ .ker (m.map g.germ)) a +
        γ.defect (V.map g.germ) a + γ.gap (W.map g.germ) (m.map g.germ) (V.map g.germ) a) := by
    have k : (W ∪ .ker m).Finite := w.union (Set.finite_range _)
    have := Below.sum p fun b n => (((((le b n w).2.1.add (le b n k).2.1).add (le b n v).2.1).add ((le b n v).2.2 m w)).mul p C0.le).add
      ((((le b n w).1.mul p zero_le_two).add (le b n v).1).null p (h · |>.1) ε0)
    refine ((this.mono (f := fun t => |f W t - f (W ∪ .ker m) t - f V t|) (fun t => ?_) le_rfl).le p
      (by simpa only [sub_div] using (((bd w).tendsto p).sub ((bd k).tendsto p)).sub ((bd v).tendsto p))).trans ?_
    · have := (h t).2.adds (gr t (W.map (g.term t))) (gr t (V.map (g.term t))) ((M t).hom_forms (m.map (g.term t)))
      unfold f; rw [map_ker, ker]; exact this
    · have n {α : Type} [Fintype α] (W : Problem T F α) : 0 ≤ ∑ a ∈ grid, γ.defect W a := sum_nonneg fun _ _ => γ.defect_nonneg
      have := n (W.map g.germ); have := n (W.map g.germ ∪ .ker (m.map g.germ))
      have : 0 ≤ ∑ a ∈ grid, γ.gap (W.map g.germ) (m.map g.germ) (V.map g.germ) a := sum_nonneg fun _ _ => γ.gap_nonneg ..
      simp only [sum_add_distrib, map_ker]; rw [← sub_nonneg]; ring_nf; positivity
  choose σ hσ using fun x => show ∃ y, g.germ y = x from ⟨⟨_, (g.exists_lift x).choose_spec⟩, rfl⟩
  have inv {α : Type} (W : Problem T F α) : (W.map σ).map g.germ = W := by simp [Problem.map, Set.image_image, Prod.map, comp_def, hσ]
  have test : γ.IsTest (fun _ _ W => L (Problem.map σ W)) grid (2 * C * #s * B) := ⟨@fun _ _ W w => by simpa only [inv] using bound (V := W.map σ) (w.image _),
    @fun _ _ _ _ W V m w v => by simpa only [inv, map_ker, Matrix.map_map, comp_def, hσ, Matrix.map_id'] using add (W := W.map σ) (V := V.map σ) (m.map σ) (w.image _) (v.image _)⟩
  refine ⟨_, _, test, @fun α _ V z => Metric.tendsto_nhds.2 fun η η0 => ?_⟩
  have t : Tendsto (Problem.map g.germ) (parts V) (parts (V.map g.germ)) := tendsto_image_parts _ V
  have a : Tendsto (fun W : Problem T F α => L (W.map σ)) (parts (V.map g.germ)) _ := tendsto_map'_iff.2 (test.tendsto z)
  replace a := a.comp t
  have b := (tendsto_finsetSum grid fun a m => z a m ▸ g.tendsto_defect V a).const_mul (4 * C * #s * B)
  rw [sum_const_zero, mul_zero] at b
  refine ((Metric.tendsto_nhds.1 (a.congr_dist (f₂ := L) (squeeze_zero' (by simp) ((eventually_parts V).mono fun (U : Problem ..) u => ?_) b)) η η0).and
    (eventually_parts V)).mono fun U u => ((bd u.2.1).tendsto p).eventually (Metric.isOpen_ball.mem_nhds u.1)
  have x := add (W := U) (V := (U.map g.germ).map σ) (1 : Matrix α α _) u.1 ((u.1.image _).image _)
  have y := bound (V := U ∪ .ker (1 : Matrix α α _)) (u.1.union (Set.finite_range _))
  have z (W : Problem T F α) a : γ.defect (W ∪ .ker (1 : Matrix α α F)) a = 0 := γ.defect_nonneg.antisymm' (γ.defect_le.trans (by simp))
  simp [map_ker] at y
  simp [y, z, inv, Prod.map, Germs.gap, Problem.comap, funext (Matrix.one_mulVec (α := F) (m := α)), ← two_mul, ← mul_sum] at x
  rw [dist_comm]; exact x.trans_eq (by ring)

theorem Adds.exists_tests_sol_div (h : g.Adds μ s) (p : ∀ t, 0 < r t) (pos : ∀ b ∈ s, 0 < b ∧ S.Divides b) {Q : ∀ t, (g.v t).Value (Λ t)} {N : ∀ t, _} (f : ∀ t, (Q t).Fine (g.v t).π (N t))
    (len : ∀ t, rlen (Λ t) (N t) = r t) : ∃ grid : Finset (S.ι → ℝ), (∀ a ∈ grid, ∃ b ∈ s, (b : S.ι → ℝ) = a) ∧
      g.Tests (fun t α _ W => μ t (((g.L t).sec X (Q t)).pi α) ((g.L t).sol X (Q t) (N t) W) / r t) grid := by
  classical
  have at' {t ε c k} (h : (g.v t).Near ε c k) := len t ▸ h _ _ (f t).kill (f t).whole (f t).fin.1
  refine ⟨s.image Nat.cast, fun _ => mem_image.1, h.tests_of_module_test p (M := fun t => (g.L t).sec X (Q t)) (fun t _ _ => (g.L t).sol X (Q t) (N t))
    (fun t _ _ => Layout.graded_sol (f t) (fun _ => whole_bot) id) (fun t _ _ _ _ W m => funext fun _ => sol_ker m Layout.mark_bot) _ 1 (fun b m α _ V v => ?_) zero_le_one⟩
  have le {f : (S.ι → ℝ) → ℝ} (h : ∀ a, 0 ≤ f a) := (single_le_sum (fun a _ => h a) (mem_image_of_mem Nat.cast m)).trans (one_mul _).ge
  have dim {α : Type} [Fintype α] {V : Problem S g.lifts α} v := g.dim (W := V) v (pos b m).1
  refine ⟨.mono (.of p 1 fun η q => (dim v η q).mono fun t h => ?_) (fun _ => le_rfl) (le fun _ => γ.dim_nonneg),
    .mono (.of p 1 fun η q => (g.defect v (pos b m).1 (pos b m).2 η q).mono fun t h => ?_) (fun _ => le_rfl) (le fun _ => γ.defect_nonneg), @fun β _ W n w =>
    .mono (.of p 5 fun η q => ?_) (fun _ => le_rfl) ((le_add_of_nonneg_left γ.defect_nonneg).trans (le fun a => add_nonneg (γ.defect_nonneg (a := a)) (γ.gap_nonneg ..)))⟩
  · exact (sub_le_iff_le_add'.1 (le_of_abs_le (at' h))).trans_eq (by rw [one_mul, add_mul]; rfl)
  · exact (eq_defect (fun _ => by rw [nsmul_one]; rfl)).trans_le ((h _ _ (f t).kill (f t).whole (f t).fin.1).trans_eq (by rw [one_mul, len]; rfl))
  · filter_upwards [dim w η q, dim v η q, dim (V := W ∪ .ker n) (w.union (Set.finite_range _)) η q, dim (V := W ∪ V.comap n) (w.union (v.image _)) η q] with t a b' c d
    exact far_sol (g.term t).toRingHom g.germ.toRingHom (Layout.fine_top (f t) _) Layout.mark_bot (γ.dim · b) W n V (at' a) (at' b') (at' c) (at' d)

variable (g) {T' : Blocks} (Y Y' : Variety A) [Embedded Y T] [Embedded Y' T'] [Jets.Base Y] [Jets.Base Y']

theorem eventually_steady {s s'} {K : ∀ t, Layout T (g.v t).toLocal} {K' : ∀ t, Layout T' (g.v t).toLocal} (mem : {T, T'} ⊆ ({S, E.blocks false} : Set Blocks))
    (h : ∀ t, (g.v t).IsUnitLayout s (K t)) (k : ∀ t, (g.v t).IsUnitLayout s' (K' t)) {V : Problem (T.prod T') g.lifts α} (v : V.Finite) {a b n : ℕ} {D ρ} (p : ∀ d, a ≤ d + n ∨ b ≤ d + n → 0 < d ∧ (T.prod T').Divides d)
    (le : ∀ a' ∈ Icc (a - n) (a + n), ∀ b' ∈ Icc (b - n) (b + n), γ.dim (V.map g.germ) (Sum.elim a' b') ≤ D ∧ γ.defect (V.map g.germ) (Sum.elim a' b') < ρ) :
    ∀ᶠ t in g.filter, ∀ a' b' : ℤ, |a' - a| ≤ n → |b' - b| ≤ n → (K t).Steady Y (K' t) Y' (V.map (g.term t)) (g.v t).π a' b' D ρ := by
  filter_upwards [(Icc (a - n) (a + n)).eventually_all.2 fun a' x => (Icc (b - n) (b + n)).eventually_all.2 fun b' y =>
    g.generic₂ Y Y' mem h k (a := a') (b := b') v (p _ (by rw [mem_Icc] at x; omega)).1 (p _ (by rw [mem_Icc] at y; omega)).1
      (p _ (by rw [mem_Icc] at x y; omega)).2 _ (sub_pos.2 (le a' x b' y).2)] with t h a' b' x y
  have := mt (p 0) (by simp)
  lift a' to ℕ using by simp only [abs_le, mem_Icc] at x ⊢; omega
  lift b' to ℕ using by simp only [abs_le, mem_Icc] at y ⊢; omega
  specialize h a' (by simp only [abs_le, mem_Icc] at x ⊢; omega) b' (by simp only [abs_le, mem_Icc] at y ⊢; omega)
  refine ⟨_, ⟨γ.dim_nonneg, (le a' (by simp only [abs_le, mem_Icc] at x ⊢; omega) b' (by simp only [abs_le, mem_Icc] at y ⊢; omega)).1⟩, fun Q N f => ⟨(h.1 Q N f.kill f.whole f.fin.1).trans
    (mul_le_mul_of_nonneg_right (sub_le_self _ γ.defect_nonneg) realLength_nonneg), (h.2 Q N f.kill f.whole f.fin.1).trans_eq ?_⟩⟩
  exact congrArg (· * _) (add_sub_cancel ..)

end Shallow
end GaussianVarieties.Contract
