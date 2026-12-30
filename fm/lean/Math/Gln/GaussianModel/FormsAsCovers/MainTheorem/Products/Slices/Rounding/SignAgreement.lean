import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Rounding.SliceHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Rounding.NarrowingStatement

noncomputable section
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Products.Second
open Grand Grand.Limit RamanujanBound Finset Products.Lat Products.Lat.Stage First
open Order.Ideal (principal)

variable {P ι : Type} [Divisors P] {d j k q : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {K : Rounding F.first}
  {K' : Rounding F.second} {g w : Point} {ω γ : ℝ} {ν : Bool → ι → PolyFun (Deg H) →ₗ[ℝ] ℝ} {D : ι → Deg H} {E₀ E E' : Stage F} {T : Finset ℚ≥0}

theorem family_eq (c : Lat.Copy E E') : c.family K = copy K c := by unfold Lat.Copy.family; rfl

theorem shown_bot (c : Lat.Copy E E') {o} (has : (K.family (K'.on E)).Has (g + o)) : Agree (g + o) (K.both K' E').bot (shown K' c g o (K.family E).bot) := by
  rw [shown, Family.span_bot, inner_bot]
  exact ⟨.of_le le_sup_right, ((Agree.of_gap ((copy K (c.pow K'.toMult)).bot has)).le.mono le_rfl (bot_le_both K' E')).sup_le (.of_le le_rfl)⟩

theorem Input.module (S : Input K K' ν D E₀ w g T k ω γ) (σ) (l : j ≤ k) {o} (flat : Flat o) (e : Point) (x : e .round = 0) (y : e .rest = 0) :
    Agree (g + o + e) (principal ((S.N σ j).inner K'.toMult ⊔ (K.both K' S.E).base)) ((K.both K' S.E).span e (Part.inner K'.toMult ((K.family S.E).span o (S.J σ j)))) := by
  have u := S.agree σ l (o := o + e) (by simp [x, flat.round]) (by simp [y, flat.rest])
  rw [← add_assoc] at u
  have v := (agree_inner (u.trans (agree_twice (fine K _) ((S.chain σ).isDef j) o e)) K'.toMult).sup (.refl (K.both K' S.E).bot)
  rw [inner_principal, inner_spans _ e] at v
  rw [principal_sup]
  exact v.trans (.of_eq ((sup_assoc ..).trans (congrArg _ (sup_of_le_right (bot_le_both (K := K) K' S.E)))))

theorem Narrows.exists_test (narrows : Narrows K K' q) (m) (γp : 0 < γ) : ∃ q₂, ∃ η > 0, ∀ {ν D E₀ g T k ω ε} (S : Input K K' ν D E₀ (grid q 0 1 1) g T k ω ε) {o},
    Dir.two.by (lag K' + K'.ℓ) = o → g .slow = 1 → ε ≤ η → ε ≤ γ / 3 → ∀ {E} {c : Lat.Copy S.E E} {I : Bool → (K.on (K'.on E)).Part} {j}, c.IsPrepared → j ≤ k →
    (∀ σ, Agree (g + o) (I σ) (shown K' c g o (S.J σ j))) → (∀ σ, (K.both K' E).HasSmallQuotientKernels (g + o) q₂ (I σ) η η) →
    (∀ σ, ∀ a ≤ 1, ∀ b ≤ 1, letI e := Dir.one.by a + Dir.two.by b; exc (g + o + e) ((K.both K' E).span e (I σ)) (K.both K' E).bot ≤ m) →
    ∀ {τ A}, F.Bounds (grid q 0 1 1) τ A → Cancels F ν D τ → ∀ t ∈ [τ, fun n => τ n ∘ₗ Rough.shift (F.one.deg n)], F.Bounds (grid q 1 1 1) t A →
      |(I true).test t q (g + o) - (I false).test t q (g + o)| ≤ A * γ := by
  obtain ⟨q₂, -, η, ηp, narrows⟩ := narrows m (γ / 3) (by positivity)
  refine ⟨q₂, η, ηp, ?_⟩
  intro ν D E₀ g T k ω ε S o eq one εη εγ E c I j prep l same shut size τ A narrow cancels t i bounds
  obtain ⟨a, m, rfl⟩ : ∃ a ∈ ({0, 1} : Finset ℚ≥0), (fun n => τ n ∘ₗ Rough.shift (F.deg (Dir.one.by a) n)) = t := by
    obtain rfl | rfl := List.mem_pair.1 i
    exacts [⟨0, by simp, funext fun n => LinearMap.ext fun p => congrArg (t n) (funext (by simp))⟩, ⟨1, by simp, by simp [F.deg_by, Frame.dir]⟩]
  have flat : Flat o := eq ▸ flat_two _
  have flaw σ := (S.innerDefectLe σ j l a m).trans εη
  have z := abs_le.1 (S.test narrow cancels j l a m)
  rw [eq, add_right_comm g] at flaw z
  have key σ := abs_le.1 (narrows c prep (show (g + o) .slow = 1 by simp [one, flat.slow]) ((S.chain σ).def_span flat j) (I := I σ) (by rw [family_eq, ← shown]; exact same σ)
    (shut σ) (size σ) le_sup_right (S.module σ l flat) narrow a m bounds (flaw σ))
  have x := key true; have y := key false; have u := mul_le_mul_of_nonneg_left εγ narrow.nonneg
  exact abs_le.2 ⟨by linarith only [x.1, y.2, z.1, u], by linarith only [x.2, y.1, z.2, u]⟩

end FormsAsCovers.Summit.Products.Second
