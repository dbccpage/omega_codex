import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.LiftedModuleRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.SummandRelations

set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.First

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Finset Filter Topology Order.Ideal Products.Lat Products.Lat.Stage

variable {P ι : Type} [Divisors P] {d m C k : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {E₀ E E₁ E' : Stage F} (K : Rounding F.first)
  {Δ : Deform F} {s : Point} {ν : Bool → ι → PolyFun (Deg H) →ₗ[ℝ] ℝ} (L : Lift s m C ν E₁ E') (c₁ : Lat.Copy E E₁) (π : ∀ n, Shifted (E.M n) 0) (D : ι → Deg H) (c : Fin m → ℝ)
  (W : Finset Point) (g : Point) (T : Finset ℚ≥0) (K' : Rounding F.second) (Λ : ℚ≥0) {u τ γ ω ξ : ℝ}

def climb (x : ℚ≥0) : Point := ray + Dir.round.by x + Dir.rest.by x

theorem add_climb (g : Point) (x) : g + Dir.two.by x + climb x = g + (x + 1) • ray := by
  rw [add_assoc]; congr 1; funext i; cases i <;> simp [climb, ray, add_comm]

structure Measured (N : (K.on E).Sub) (R : (K.on E').Sub) (ξ : ℝ) : Prop where
  length : ∀ x ∈ insert 0 (T.image (· + 1)), ∑ σ, exc (g + x • ray + m • s) (principal (part K fun n => L.hom σ (c₁.hom (π n)))) (principal (L.sub K σ R)) ≤
    ∑ i, c i * exc (g + x • ray + (i.1 + 1 + m) • s) (crown K π) (principal N) + ξ
  kernel (σ : Bool) : ∀ x ∈ T, ∃ z : Fin (d + 1) → (K.on E').Scalar (climb x), exc (g + m • s + Dir.two.by x)
    (principal (part K fun n => L.hom σ (c₁.hom (π n))) ⊓ univ.inf fun i => (z i).endo.comap (principal (L.sub K σ R))) (principal (L.sub K σ R)) ≤ ξ
  flaw (σ : Bool) : ∀ w ∈ W, ∀ a ∈ ({0, 1} : Finset ℚ≥0), ∀ t ∈ T, quotientIrregularity w (g + m • s + Dir.one.by a + Dir.two.by t) (L.sub K σ R) ≤ ξ
  test {τ : ι → Transport.Test H} {A : ℝ} : ∀ w ∈ W, F.Bounds w τ A → Cancels F ν D τ → ∀ a ∈ ({0, 1} : Finset ℚ≥0), ∀ t ∈ T,
    |test τ w (g + m • s + Dir.one.by a + Dir.two.by t) (L.sub K true R) - test τ w (g + m • s + Dir.one.by a + Dir.two.by t) (L.sub K false R)| ≤ A * ξ
  near (σ : Bool) : ∀ a ∈ ({0, 1} : Finset ℚ≥0), ∀ t ∈ T, ∀ᶠ n in F.𝒰,
    Rough.IsNear (GradedSubmodules.quot (L.sub K σ R n)) (F.deg (Λ • ray) n) {F.deg (g + m • s + Dir.one.by a + Dir.two.by t) n} (ξ * (K.on E').unit n)
  twice : ∀ w ∈ W, ∀ a ∈ ({0, 1} : Finset ℚ≥0), ∀ t ∈ T, letI o := g + m • s + Dir.one.by a + Dir.two.by (t + K'.ℓ); Stage.quotientIrregularity w o (K.both K' E').base ≤ 0 ∧
    TestIndistinguishable ν D w o (fun σ => Second.swap E' _ _ (twice K' (part K fun n => L.hom σ (c₁.hom (π n))) (L.sub K σ R))) (ξ / spill F w)

variable {K L c₁ π D c W g T K' Λ}

theorem Measured.mono {N R} (h : Measured K L c₁ π D c W g T K' Λ N R ξ) (l : ξ ≤ γ) : Measured K L c₁ π D c W g T K' Λ N R γ :=
  ⟨fun x i => (h.1 x i).trans (add_le_add le_rfl l), fun σ x i => (h.2 σ x i).imp fun _ k => k.trans l, fun σ w m a i t j => (h.3 σ w m a i t j).trans l,
    fun w m b n a i t j => (h.4 w m b n a i t j).trans (mul_le_mul_of_nonneg_left l b.nonneg),
    fun σ a i t j => (h.5 σ a i t j).mono fun n k => k.mono le_rfl (mul_le_mul_of_nonneg_right l ((K.on E').pos n).le),
    fun w m a i t j => (h.6 w m a i t j).imp_right (·.mono (div_le_div_of_nonneg_right l (Nat.cast_nonneg _)))⟩

variable [fits : ∀ E, Δ.Fits (K.family E)]

theorem Measured.staysAt {N R x σ} (h : Measured K L c₁ π D c W g T K' Λ N R ξ) (k : IsCopy K (c₁.trans L.copy) π g N R) (p : IsProj π) (i : x ∈ T) (slope : u ∈ Set.Icc 0 (steep d))
    (best : StaysAt Δ (g + (x + 1) • ray + m • s) u (crown K fun n => L.hom σ (c₁.hom (π n))) (principal (L.sub K σ R) ⊔ (K.family E').bot) γ)
    (low : AgreesWithFirmAt Δ (g + m • s + Dir.two.by x) u (principal (L.sub K σ R) ⊔ (K.family E').bot) τ) :
    StaysAt Δ (g + m • s + Dir.two.by x) u (crown K fun n => L.hom σ (c₁.hom (π n))) (principal (L.sub K σ R) ⊔ (K.family E').bot) ((d + 1 : ℕ) * γ + steep d * ξ + τ) := by
  obtain ⟨z, small⟩ := h.kernel σ x i
  have a := (k.add ((x + 1) • ray)).le_sub σ p
  have b := (k.add ((x + 1) • ray)).sub_le σ
  have l := (k.add (Dir.two.by x)).sub_le σ
  rw [add_right_comm] at a b l best; rw [← add_climb] at a b best; rw [principal_inf] at a
  exact (best.embed low (l.sup (.of_le le_rfl)) (by simp [climb, ray]) slope z).mono
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ((kernel_sup a b z univ).trans small) (steep_pos d).le)) le_rfl)

theorem StaysAt.stays {S N J : (K.on E).Part} (h : StaysAt Δ g u S N γ) (j : (K.family E).Def g J) (a : Agree g N J) (l : J ≤ S) (slope : u ∈ Set.Icc 0 (steep d)) :
    Stays K Δ g u S J γ :=
  let ⟨_, b, h⟩ := h
  (h.near j (.of_le l) slope).mono (by rw [price_discrepancy_eq_zero (b.2.trans a.1) (a.2.trans b.1), mul_zero, add_zero])

theorem stays_bot (π : ∀ n, Shifted (E.M n) 0) (p : (K.family E).Has g) : Stays K Δ g (steep d)⁻¹ (crown K π) (K.family E).bot 0 := fun _ c _ =>
  ⟨_, _, copies_crown c π p, copies_bot p, .bot p le_sup_right⟩

theorem stays_top (π : ∀ n, Shifted (E.M n) 0) (p : (K.family E).Has g) : Stays K Δ g (steep d) (crown K π) (crown K π) 0 := fun E' c _ =>
  ⟨_, _, copies_crown c π p, copies_crown c π p, def_crown _ p, .of_le le_rfl, fun _ => (lows_crown_steep K (E := E') _ p).sub⟩

theorem exists_monotone {𝒟 : Family E} (fine : 𝒟.IsFine) {Z : ℕ → E.Part} {S} (pos : 0 < k) (top : 𝒟.Def g S) (h : ∀ j ≤ k, ∃ J, 𝒟.Def g J ∧ Agree g (Z j) J)
    (zero : Agree g (Z 0) 𝒟.bot) (last : Agree g (Z k) S) (mono : ∀ j < k, Sits g (Z j) (Z (j + 1)) ∧ Sits g (Z j) S) :
    ∃ J : ℕ → E.Part, (∀ j, 𝒟.Def g (J j)) ∧ Monotone J ∧ J 0 = 𝒟.bot ∧ (∀ j ≥ k, J j = S) ∧ ∀ j ≤ k, Agree g (Z j) (J j) := by
  choose! I i a using h
  let J (j : ℕ) : E.Part := j.rec 𝒟.bot fun j J => if j + 1 < k then J ⊔ I (j + 1) ⊓ S else S
  have next j : J (j + 1) = if j + 1 < k then J j ⊔ I (j + 1) ⊓ S else S := rfl
  have all j : 𝒟.Def g (J j) ∧ J j ≤ S ∧ (j ≤ k → Agree g (Z j) (J j)) := by
    induction j with
    | zero => exact ⟨.bot top.has, top.bot_le fine, fun _ => zero⟩
    | succ j ih =>
      rw [next]; split_ifs with l
      · exact ⟨ih.1.sup ((i _ l.le).inf top), sup_le ih.2.1 inf_le_right, fun _ => ⟨((a _ l.le).1.inf (mono _ l).2).mono (inf_idem _).ge le_sup_right,
          ((ih.2.2 (by omega)).2.trans (mono j l.le).1).sup_le ((a _ l.le).2.mono inf_le_left le_rfl)⟩⟩
      · exact ⟨top, le_rfl, fun x => le_antisymm (not_lt.1 l) x ▸ last⟩
  refine ⟨J, (all · |>.1), monotone_nat_of_le_succ fun j => ?_, rfl, ?_, (all · |>.2.2)⟩
  · rw [next]; split; exacts [le_sup_left, (all j).2.1]
  · rintro (_ | j) l; exacts [(pos.not_ge l).elim, ite_eq_right l.not_gt]

theorem stays_span {J : ℕ → (K.on E).Part} {Z : ℕ → (K.on E).Part} {u : ℕ → ℝ} {t j} (γp : 0 ≤ γ) (isDef : ∀ j, (K.family E).Def g (J j)) (up : Monotone J)
    (zero : J 0 = (K.family E).bot ∧ u 0 = (steep d)⁻¹) (last : J k = crown K π ∧ u k = steep d) (l : j ≤ k) (slope : u j ∈ Set.Icc (steep d)⁻¹ (steep d))
    (agree : Agree (g + Dir.two.by t) (Z j) ((K.family E).span (Dir.two.by t) (J j))) (h : 0 < j → j < k → StaysAt Δ (g + Dir.two.by t) (u j) (crown K π) (Z j) γ) :
    Stays K Δ (g + Dir.two.by t) (u j) (crown K π) ((K.family E).span (Dir.two.by t) (J j)) γ := by
  have has := (isDef 0).has
  refine StaysAt.stays (N := (K.family E).span (Dir.two.by t) (J j)) ?_ ((isDef j).span (fine K E) (by simp)) (.refl _)
    (sup_le ((span_le _ _).trans ((up l).trans last.1.le)) le_sup_right) (Set.Icc_subset_Icc_left (inv_pos.2 (steep_pos d)).le slope)
  obtain rfl | x := j.eq_zero_or_pos
  · rw [zero.1, Family.span_bot, zero.2]; exact ⟨_, .refl _, (stays_bot _ (has.add _)).mono γp⟩
  obtain y | rfl := l.lt_or_eq
  · exact (h x y).imp fun _ a => ⟨agree.symm.trans a.1, a.2⟩
  · rw [last.1, last.2]; exact ⟨_, ((isModule_crown K _ has).span (fine K E) _).symm, (stays_top _ (has.add _)).mono γp⟩

theorem exists_defs (lin : IsLinear K Δ) (z : s .slow = 0) (pos : 0 < k) {N : ℕ → (K.on E).Sub} {R : ℕ → (K.on E').Sub} (h : ∀ j ≤ k, IsCopy K (c₁.trans L.copy) π g (N j) (R j))
    (zero : R 0 ≤ K.rel E') (last : R k = part K fun n => L.copy.hom (c₁.hom (π n))) (mono : ∀ j < k, ∀ t, Sits (g + t) (principal (N j)) (principal (N (j + 1)))) (σ) :
    ∃ J : ℕ → (K.on E').Part, (∀ j, (K.family E').Def (g + m • s) (J j)) ∧ Monotone J ∧ J 0 = (K.family E').bot ∧ (∀ j ≥ k, J j = crown K fun n => L.hom σ (c₁.hom (π n))) ∧
      ∀ j ≤ k, Agree (g + m • s) (principal (L.sub K σ (R j)) ⊔ (K.family E').bot) (J j) := by
  have first := h 0 pos.le
  refine exists_monotone (fine K E') pos (def_crown _ (first.has.add _)) (fun j l => (h j l).exists_def σ lin z) ⟨?_, .of_le le_sup_right⟩ ?_
    fun j l => ⟨(h j l.le).mono σ lin z (h _ l) (mono j l), ((h j l.le).sub_le σ).sup (.of_le le_rfl)⟩
  · exact (first.image σ lin z).2.trans ((L.sits_image K σ (source_add s g) fun _ => .of_le (sup_le (Order.Ideal.principal_le_iff.2 (Order.Ideal.mem_principal.2 zero)) le_rfl)).trans
      (L.image_bot (source_add s g) lin z (fun _ => first.has.add _) σ))
  · rw [last]; exact (L.sub_part K σ _ g).sup (.refl _)

omit fits in
theorem firsts_of {π : Bool → ∀ n, Shifted (E.M n) 0} {u : ℕ → ℝ} {J : Bool → ℕ → (K.on E).Part} {Z : Bool → ℕ → (K.on E).Sub} (γp : 0 ≤ γ) (p : ∀ σ, IsProj (π σ))
    (size : ∀ σ n (a : Deg H), IsConvex a.1 → breadth (π σ) n a = lifted (ν σ n) (E₀.sheaf n).cx a / E₀.unit n) (mem : ∀ j ≤ k, u j ∈ Set.Icc (steep d)⁻¹ (steep d))
    (next : ∀ j < k, u (j + 1) - u j ∈ Set.Icc 0 (2 * ω)) (zero : u 0 = (steep d)⁻¹) (last : u k = steep d) (isDef : ∀ σ j, (K.family E).Def g (J σ j)) (up : ∀ σ, Monotone (J σ))
    (bot : ∀ σ, J σ 0 = (K.family E).bot) (top : ∀ σ, ∀ j ≥ k, J σ j = crown K (π σ))
    (inside : ∀ σ, ∀ j ≤ k, ∀ e, Sits (g + e) (principal (part K (π σ) ⊓ K.rel E)) (principal (Z σ j)) ∧ Sits (g + e) (principal (Z σ j)) (principal (part K (π σ))))
    (agree : ∀ σ, ∀ j ≤ k, ∀ e : Point, e .round = 0 → e .rest = 0 → Agree (g + e) (principal (Z σ j) ⊔ (K.family E).bot) ((K.family E).span e (J σ j)))
    (flaws : ∀ σ, ∀ w ∈ W, ∀ j ≤ k, ∀ a ∈ ({0, 1} : Finset ℚ≥0), ∀ t ∈ T, quotientIrregularity w (g + Dir.one.by a + Dir.two.by t) (Z σ j) ≤ γ)
    (tests : ∀ {τ : ι → Transport.Test H} {A : ℝ}, ∀ w ∈ W, F.Bounds w τ A → Cancels F ν D τ → ∀ j ≤ k, ∀ a ∈ ({0, 1} : Finset ℚ≥0), ∀ t ∈ T,
      |test τ w (g + Dir.one.by a + Dir.two.by t) (Z true j) - test τ w (g + Dir.one.by a + Dir.two.by t) (Z false j)| ≤ A * γ) (rounds : ∀ j ≤ k, AreRound K ν D K' Λ W g T (Z · j) γ) :
    ∃ S : FirstSliceChain K ν D E₀ W g T k ω γ, (∀ j ≤ k, AreRound K ν D K' Λ W g T (S.Z · j) γ) ∧ ∀ (Δ : Deform F) [∀ E, Δ.Fits (K.family E)], (∀ σ j, 0 < j → j < k → ∀ t ∈ T,
      StaysAt Δ (g + Dir.two.by t) (u j) (crown K (π σ)) (principal (Z σ j) ⊔ (K.family E).bot) γ) → S.Stay Δ :=
  ⟨⟨E, π, p, fun σ n => size σ n _, u, mem, next, J, isDef, up, bot, top, Z, inside, agree, flaws, tests⟩, rounds, fun _ _ stays σ j l t i =>
    stays_span (Z := fun j => principal (Z σ j) ⊔ (K.family E).bot) γp (isDef σ) (up σ) ⟨bot σ, zero⟩ ⟨top σ k le_rfl, last⟩ l (mem j l)
      (agree σ j l _ (by simp) (by simp)) fun x y => stays σ j x y t i⟩

theorem exists_firsts (lin : IsLinear K Δ) (z : s .slow = 0) (p : IsProj π) (pos : 0 < k) (γp : 0 ≤ γ) {N : ℕ → (K.on E).Sub} {R : ℕ → (K.on E').Sub} {u : ℕ → ℝ}
    (size : ∀ σ n (a : Deg H), IsConvex a.1 → breadth (fun n => L.hom σ (c₁.hom (π n))) n a = lifted (ν σ n) (E₀.sheaf n).cx a / E₀.unit n)
    (h : ∀ j ≤ k, IsCopy K (c₁.trans L.copy) π g (N j) (R j) ∧ Measured K L c₁ π D c W g T K' Λ (N j) (R j) γ ∧ u j ∈ Set.Icc (steep d)⁻¹ (steep d))
    (zero : R 0 ≤ K.rel E' ∧ u 0 = (steep d)⁻¹) (last : (R k = part K fun n => L.copy.hom (c₁.hom (π n))) ∧ u k = steep d)
    (mono : ∀ j < k, (∀ t, Sits (g + t) (principal (N j)) (principal (N (j + 1)))) ∧ u (j + 1) - u j ∈ Set.Icc 0 (2 * ω)) :
    ∃ S : FirstSliceChain K ν D E₀ W (g + m • s) T k ω γ, (∀ j ≤ k, AreRound K ν D K' Λ W (g + m • s) T (S.Z · j) γ) ∧
      ∀ (Δ : Deform F) [∀ E, Δ.Fits (K.family E)], (∀ σ j, 0 < j → j < k → ∀ t ∈ T,
      StaysAt Δ (g + m • s + Dir.two.by t) (u j) (crown K fun n => L.hom σ (c₁.hom (π n))) (principal (L.sub K σ (R j)) ⊔ (K.family E').bot) γ) → S.Stay Δ := by
  choose J isDef up bot top agree using exists_defs lin z pos (fun j l => (h j l).1) zero.1 last.1 fun j l => (mono j l).1
  replace agree σ j l e x y := ((h j l).1.span (e := e) σ lin z x y).trans (((agree σ j l).span e).sup (.refl _))
  have inside σ j (l : j ≤ k) e := And.intro (((h j l).1.add e).le_sub σ p) (((h j l).1.add e).sub_le σ)
  simp only [add_right_comm g _ (m • s)] at inside
  have first σ e : Agree (g + m • s + e) (principal (L.sub K σ (R 0))) (principal ((part K fun n => L.hom σ (c₁.hom (π n))) ⊓ K.rel E')) := by
    obtain ⟨_, -, -, bot, -, a⟩ := exists_defs lin z pos (fun j l => (h j l).1.add e) zero.1 last.1 (fun j l t => (add_assoc g e t).symm ▸ (mono j l).1 _) σ
    replace a := (a 0 pos.le).1.mono le_sup_left bot.le; rw [add_right_comm] at a
    exact ⟨((inside σ 0 pos.le e).2.inf a).mono (inf_idem _).ge (principal_inf ..).ge, (inside σ 0 pos.le e).1⟩
  have rounds j (l : j ≤ k) : AreRound K ν D K' Λ W (g + m • s) T (L.sub K · (R j)) γ := fun a i t q => ⟨((h j l).2.1.near · a i t q), fun w m =>
    have x := (h j l).2.1.twice w m a i t q
    x.2.whole x.1 (L.isProj_hom (p.copy c₁)) ((h 0 pos.le).2.1.twice w m a i t q).2 (fun σ e => by rw [add_assoc, add_assoc]; exact inside σ j l _)
      fun σ e => by rw [add_assoc, add_assoc]; exact first σ _⟩
  exact firsts_of (π := fun σ n => L.hom σ (c₁.hom (π n))) (Z := fun σ j => L.sub K σ (R j)) γp (L.isProj_hom (p.copy c₁)) size (fun j l => (h j l).2.2) (fun j l => (mono j l).2)
    zero.2 last.2 isDef up bot top inside agree (fun σ w m j l => (h j l).2.1.flaw σ w m) (fun w m b n j l => (h j l).2.1.test w m b n) rounds

end FormsAsCovers.Summit.Products.First
