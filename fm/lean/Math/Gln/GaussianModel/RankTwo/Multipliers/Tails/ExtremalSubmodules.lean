import Gln.GaussianModel.RankTwo.Multipliers.Tails.NearlyGenericPoints

noncomputable section
namespace RankTwoForms.Tails
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv
open scoped Pointwise

theorem tower {Q : ℕ → ℝ → ℝ → Prop} {c ε η f z : ℝ} {d : ℕ} (c0 : 0 ≤ c) (η0 : 0 < η) (η1 : η ≤ 1) (small : 1000 * ε ≤ η ^ 3) (deep : 64 ≤ d * η ^ 3)
    (bound : ∀ d f z, Q d f z → -4 ≤ f ∧ 0 ≤ z ∧ z ≤ 4)
    (step : ∀ d f z, Q (d + 1) f z → f < -c →
      ∃ f₁ z₁ f₂ z₂, Q d f₁ z₁ ∧ Q d f₂ z₂ ∧ f₁ + f₂ ≤ 2 * f + 8 * ε ∧ 2 * z - 8 * ε ≤ z₁ + z₂ ∧ z + η - 2 * ε ≤ z₁)
    (q : Q d f z) : -c - 16 * η ≤ f := by
  have l₂ : η ^ 3 ≤ η ^ 2 := pow_le_pow_of_le_one η0.le η1 (by simp)
  have key (d f z) (q : Q d f z) : min (-4 + d * η ^ 3 / 16) (-c) - 16 * η ≤ f - η * z ^ 2 := by
    have sq {d f z} (q : Q d f z) : η * z ^ 2 ≤ η * 4 ^ 2 := by have ⟨_, _, _⟩ := bound d f z q; gcongr
    induction d generalizing f z with
    | zero => simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]; linarith [min_le_left (-4) (-c), sq q, (bound _ _ _ q).1]
    | succ d ih =>
      obtain l | l := le_or_gt (-c) f
      · grw [min_le_right]; linarith [sq q]
      obtain ⟨f₁, z₁, f₂, z₂, q₁, q₂, s, t, u⟩ := step d f z q l
      have ⟨_, _, _⟩ := bound _ _ _ q
      have gain : 2 * z ^ 2 + η ^ 2 / 6 ≤ z₁ ^ 2 + z₂ ^ 2 := by
        have : (η / 2) ^ 2 ≤ (z₁ - z) ^ 2 := by gcongr; nlinarith
        nlinarith [sq_nonneg (z₂ - z), sq_nonneg η]
      have : min (-4 + (d + 1 : ℕ) * η ^ 3 / 16) (-c) ≤ min (-4 + d * η ^ 3 / 16) (-c) + η ^ 3 / 16 := by
        rw [← min_add_add_right]; exact min_le_min (by push_cast; linarith) (by linarith [pow_pos η0 3])
      linarith [ih _ _ q₁, ih _ _ q₂, mul_le_mul_of_nonneg_left gain η0.le, pow_pos η0 3]
  have := key d f z q
  rw [min_eq_right (by linarith)] at this
  linarith [show 0 ≤ η * z ^ 2 by positivity]

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {N A M B D E X X' Y P K a b : Ω.Sub Unit} {S T U : Set Site} {ε η α β m : ℝ} {𝒳 : Set (Sys Ω)} {d : ℕ}

theorem excess_sup_add_excess_inf (X Y V : Ω.Sub Unit) : exc (X ⊔ Y) V + exc (X ⊓ (V ⊔ Y)) V = exc X V + exc Y V := by
  rw [Cut.excess_inf_left_of_le le_sup_left, exc_sup_left_eq_add]; ring

namespace Pt
variable (p : Pt k F)

structure Deep (ε : ℝ) (𝒳 : Set (Sys Ω)) (d : ℕ) : Prop where
  one_mem : 1 ∈ 𝒳
  all : ∀ X ∈ 𝒳 ^ (d + 2), p.Gen ε X

def Stable (η : ℝ) (𝒳 : Set (Sys Ω)) (S : Set Site) (N A X : Ω.Sub Unit) : Prop := ∀ ⦃D E a b⦄, sys D E ∈ 𝒳 → Basis k a D E → Basis k b D E →
  On Sᶜ D → On Sᶜ E → On Sᶜ a → On Sᶜ b →
    exc (X ⊓ a ⊔ X ⊓ b) (p.value (N ⊓ D) (A ⊔ E)) ≤ exc D E * (exc X (p.value N A) + η * (p.mass * exc N A))

def share (N A X : Ω.Sub Unit) : ℝ := exc X (p.value N A) / (p.mass * exc N A)

variable {p}

theorem Deep.two {X Y} (h : p.Deep ε 𝒳 d) (x : X ∈ 𝒳) (y : Y ∈ 𝒳) : p.Gen ε (X * Y) :=
  h.all _ (Set.pow_subset_pow_right (m := 2) h.one_mem (by omega) (sq 𝒳 ▸ Set.mul_mem_mul x y))

theorem Deep.gen {X} (h : p.Deep ε 𝒳 d) (x : X ∈ 𝒳) : p.Gen ε X := mul_one X ▸ h.two x h.one_mem

theorem Deep.mul (h : p.Deep ε 𝒳 (d + 1)) (i : sys D E ∈ 𝒳) (c : T.Countable) (j) (n : On T D) (a : On T E) (x) : (p.mul c j n a x).Deep ε 𝒳 d :=
  ⟨h.one_mem, fun X m => (h.all _ (pow_succ' 𝒳 _ ▸ Set.mul_mem_mul i m)).mul c j n a x (h.all X (Set.pow_subset_pow_right h.one_mem (by omega) m)).over⟩

theorem Gen.share_mem (h : p.Gen ε (sys N A)) (e : ε ≤ 1) (l : X ≤ p.part ⊓ N) (n : On p.sitesᶜ N := by apart) (a : On p.sitesᶜ A := by apart) :
    p.share N A X ∈ Set.Icc 0 2 := by
  have z := mul_pos p.mass_pos h.pos
  refine ⟨div_nonneg (exc_nonneg ..) z.le, (div_le_iff₀ z).2 ?_⟩
  nlinarith [(h.bounds h.source le_rfl).1, excess_mono₃ l (le_refl (p.value N A))]

theorem exists_of_not_stable (h : ¬p.Stable η 𝒳 S N A X) (o : ∀ X ∈ 𝒳, X.Over k F) (n : k N) (f : F A) (u : U.Countable) (sub : S ⊆ U)
    (sub' : p.sites ⊆ S) (oN : On S N) (oA : On S A) (oX : On S X) : ∃ (T : Set Site) (D E a b : _),
      (T.Countable ∧ Disjoint U T ∧ On T D ∧ On T E ∧ On T a ∧ On T b) ∧ (sys D E ∈ 𝒳 ∧ Basis k a D E ∧ Basis k b D E) ∧
      exc D E * (exc X (p.value N A) + η * (p.mass * exc N A)) < exc (X ⊓ a ⊔ X ⊓ b) (p.value (D ⊓ N) (E ⊔ A)) := by
  simp only [Stable, not_forall, not_le] at h
  obtain ⟨D, E, a, b, i, x, y, oD, oE, oa, ob, lt⟩ := h
  obtain ⟨T, t, _, _, _, _⟩ := Site.exists_large ((eventually_on D).and ((eventually_on E).and ((eventually_on a).and (eventually_on b))))
  obtain ⟨g, fix, far⟩ := exists_perm_disjoint (T := T \ S) (A := U \ S) (u.mono sub) (t.mono Set.sdiff_subset) (u.mono Set.sdiff_subset) Set.disjoint_sdiff_left
  have : Disjoint S (g '' (T \ S)) := by
    nth_rw 1 [← Site.image_of_fix fix]; exact Set.disjoint_image_of_injective g.injective Set.disjoint_sdiff_right
  have ⟨kD, fE, _⟩ := Sys.over_sys.1 (o _ i)
  refine ⟨g '' (T \ S), _, _, _, _, ⟨(t.mono Set.sdiff_subset).image g, by sites, ?_, ?_, ?_, ?_⟩, ⟨by rwa [sys_perm], x.perm g, y.perm g⟩, ?_⟩
  iterate 4 exact On.image (On.inter ‹_› ‹_›) g
  have e := p.value_perm (k.inf n kD) (Class.sup _ f fE) fun s m => fix s (sub' m)
  have := excess_perm₂ g (X ⊓ a ⊔ X ⊓ b) (p.value (N ⊓ D) (A ⊔ E))
  simp only [← e, Hom.map_inf, Hom.map_sup, On.fixed oN fix, On.fixed oA fix, On.fixed oX fix] at this
  rwa [inf_comm _ N, sup_comm _ A, this, excess_perm₂]

theorem Gen.share_step (h : p.Gen ε (sys N A)) (h' : p.Gen ε (sys N A * sys D E)) (x : Basis k a D E) (y : Basis k b D E) (l : X ≤ p.part ⊓ N)
    (c : T.Countable) (j) (oD : On T D) (oE : On T E) (o) (oa : On T a) (ob : On T b) (oN : On (p.sites ∪ T)ᶜ N := by apart)
    (oA : On (p.sites ∪ T)ᶜ A := by apart) (oX : On Tᶜ X := by apart) : letI q := p.mul c j oD oE o
    (2 * p.share N A X - 4 * ε ≤ q.share N A (X ⊓ a ⊔ X ⊓ b) + q.share N A (X ⊓ a ⊓ (p.value (D ⊓ N) (E ⊔ A) ⊔ X ⊓ b))) ∧
      p.share N A X - 2 * ε ≤ q.share N A (X ⊓ a ⊔ X ⊓ b) ∧ ∀ η,
      exc D E * (exc X (p.value N A) + η * (p.mass * exc N A)) < exc (X ⊓ a ⊔ X ⊓ b) (p.value (D ⊓ N) (E ⊔ A)) →
        p.share N A X + η ≤ q.share N A (X ⊓ a ⊔ X ⊓ b) := by
  have ⟨kD, fE, r⟩ := Sys.over_sys.1 o
  have lo {a} (x : Basis k a D E) (_ : On T a) := x.rk ▸ h.inj h' kD fE x.toTriv l bot_le Tᶜ
  simp only [bot_inf_eq, sup_bot_eq, inf_comm N D, sup_comm A E] at lo
  have := p.mass_pos
  have := h.pos
  have e : exc X (p.value N A) = p.share N A X * (p.mass * exc N A) := by unfold Pt.share; field_simp
  generalize p.share N A X = s at e
  simp only [e] at lo
  simp only [Pt.share, mul_value, mul_mass, ← add_div, le_div_iff₀ (show 0 < p.mass * exc D E * exc N A by positivity), excess_sup_add_excess_inf, e]
  exact ⟨by linarith [lo x oa, lo y ob], le_trans (by linarith [lo x oa]) (excess_mono₃ le_sup_left le_rfl), fun _ _ => by linarith⟩

theorem image_step {V V₁ V₀ X₁ X₂ Z₁ Z₂ : Ω.Sub Unit} (v : V₁ ⊓ Y ≤ V) (w : V₀ ⊓ P ≤ V) (i : Indep V₁ Y) (i' : Indep X₂ Y) (j : Indep V₀ P) (j' : Indep Z₂ P)
    (x : Indep X₁ Y) (z : Indep Z₁ P) : exc ((X₁ ⊔ X₂) ⊓ Y ⊔ (Z₁ ⊔ Z₂) ⊓ P) V + exc (X₁ ⊓ (V₁ ⊔ X₂) ⊓ Y ⊔ Z₁ ⊓ (V₀ ⊔ Z₂) ⊓ P) V ≤
      exc (X₁ ⊓ Y ⊔ Z₁ ⊓ P) V + exc (X₂ ⊓ Y ⊔ Z₂ ⊓ P) V := by
  rw [← excess_sup_add_excess_inf (X₁ ⊓ Y ⊔ Z₁ ⊓ P), x.sup_inf i', z.sup_inf j']
  have s := i.sup_inf i'
  have t := j.sup_inf j'
  exact add_le_add (excess_mono₃ (by order) le_rfl) (excess_mono₃ (le_inf (by order) ((sup_le_sup (inf_le_inf_right _ inf_le_right)
    (inf_le_inf_right _ inf_le_right)).trans (by rw [s, t]; order))) le_rfl)

theorem Deep.le_of_stable {c : ℝ} (h : p.Deep ε 𝒳 d) (c0 : 0 ≤ c) (η0 : 0 < η) (η1 : η ≤ 1) (e0 : 0 ≤ ε) (small : 1000 * ε ≤ η ^ 3) (deep : 64 ≤ d * η ^ 3)
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (m0 : 0 < m) (iN : sys N A ∈ 𝒳) (kM : k M) (fB : F B) (lY : Y ≤ M) (lP : P ≤ N ⊓ M) (u : U.Countable)
    (o : S ⊆ U ∧ On S N ∧ On S A ∧ On (U \ S) M ∧ On (U \ S) B ∧ On (U \ S) Y ∧ On U P ∧ On U K)
    (base : ∀ (q : Pt k F) d X X', q.Deep ε 𝒳 d → Disjoint q.sites U → X ≤ q.part ⊓ N → X' ≤ q.part → On (q.sites ∪ S) X → On q.sites X' →
      q.Stable η 𝒳 (q.sites ∪ S) N A X → q.Stable η 𝒳 q.sites ⊤ ⊥ X' →
      α * q.share N A X + β * q.share ⊤ ⊥ X' - c ≤ exc (X ⊓ Y ⊔ X' ⊓ P) (q.value (N ⊓ M) (A ⊔ B) ⊔ K) / (q.mass * m))
    (j : Disjoint p.sites U) (l : X ≤ p.part ⊓ N) (l' : X' ≤ p.part) (oX : On (p.sites ∪ S) X) (oX' : On p.sites X') :
    α * p.share N A X + β * p.share ⊤ ⊥ X' - c - 16 * η ≤ exc (X ⊓ Y ⊔ X' ⊓ P) (p.value (N ⊓ M) (A ⊔ B) ⊔ K) / (p.mass * m) := by
  obtain ⟨_, _, _, _, _, _, _, _⟩ := o
  have e1 : ε ≤ 1 := by linarith [pow_le_one₀ (n := 3) η0.le η1]
  have kN := (h.gen iN).source
  have fA := (h.gen iN).kernel
  refine (fun (_ : -c - 16 * η ≤ _) => by linarith) <| tower (Q := fun d f z => ∃ (q : Pt k F) (X X' : _),
    (q.Deep ε 𝒳 d ∧ Disjoint q.sites U ∧ X ≤ q.part ⊓ N ∧ X' ≤ q.part ∧ On (q.sites ∪ S) X ∧ On q.sites X') ∧
    exc (X ⊓ Y ⊔ X' ⊓ P) (q.value (N ⊓ M) (A ⊔ B) ⊔ K) / (q.mass * m) - α * q.share N A X - β * q.share ⊤ ⊥ X' = f ∧ q.share N A X + q.share ⊤ ⊥ X' = z)
    (f := exc (X ⊓ Y ⊔ X' ⊓ P) (p.value (N ⊓ M) (A ⊔ B) ⊔ K) / (p.mass * m) - α * p.share N A X - β * p.share ⊤ ⊥ X')
    c0 η0 η1 small deep ?_ ?_ ⟨p, X, X', ⟨h, j, l, l', oX, oX'⟩, rfl, rfl⟩
  all_goals clear h j l l' oX oX'; rintro d _ _ ⟨p, X, X', ⟨h, j, l, l', oX, oX'⟩, rfl, rfl⟩
  · have ⟨_, _⟩ := (h.gen iN).share_mem e1 l
    have ⟨_, _⟩ := Gen.share_mem (N := ⊤) (A := ⊥) (h.gen h.one_mem) e1 (le_inf l' le_top)
    have := div_nonneg (exc_nonneg (X ⊓ Y ⊔ X' ⊓ P) (p.value (N ⊓ M) (A ⊔ B) ⊔ K)) (mul_pos p.mass_pos m0).le
    exact ⟨by nlinarith [hα.2, hβ.2], by linarith, by linarith⟩
  intro low
  obtain ⟨T, D, E, a, b, ⟨t, _, oD, oE, oa, ob⟩, ⟨i, x, y⟩, moves⟩ : ∃ (T : Set Site) (D E a b : _),
      (T.Countable ∧ Disjoint (p.sites ∪ U) T ∧ On T D ∧ On T E ∧ On T a ∧ On T b) ∧ (sys D E ∈ 𝒳 ∧ Basis k a D E ∧ Basis k b D E) ∧
      (exc D E * (exc X (p.value N A) + η * (p.mass * exc N A)) < exc (X ⊓ a ⊔ X ⊓ b) (p.value (D ⊓ N) (E ⊔ A)) ∨
        exc D E * (exc X' (p.value ⊤ ⊥) + η * (p.mass * exc (⊤ : Ω.Sub Unit) ⊥)) < exc (X' ⊓ a ⊔ X' ⊓ b) (p.value (D ⊓ ⊤) (E ⊔ ⊥))) := by
    obtain n | n := not_and_or.1 fun s => absurd (base p _ X X' h j l l' oX oX' (And.left s) (And.right s)) (by linarith)
    all_goals
      obtain ⟨T, D, E, a, b, s, t, m⟩ := exists_of_not_stable n (fun _ i => (h.gen i).over) (by member p) (by member p) (p.countable.union u)
        (by apart) (by apart) (by apart) (by apart) (by apart)
      exact ⟨T, D, E, a, b, s, t, by first | exact .inl m | exact .inr m⟩
  have g := h.gen i
  have kD := g.source
  have fE := g.kernel
  have far : Disjoint p.sites T := by apart
  have ⟨s₁, t₁, u₁⟩ := (h.gen iN).share_step (h.two iN i) x y l t far oD oE g.over oa ob
  have ⟨s₀, t₀, u₀⟩ := Gen.share_step (N := ⊤) (A := ⊥) (h.gen h.one_mem) (h.two h.one_mem i) x y (le_inf l' le_top) t far oD oE g.over oa ob
  have q := h.mul i t far oD oE g.over
  have la := x.le
  have lb := y.le
  refine ⟨_, _, _, _, ⟨_, X ⊓ a ⊔ X ⊓ b, X' ⊓ a ⊔ X' ⊓ b, ⟨q, ?_⟩, rfl, rfl⟩,
    ⟨_, X ⊓ a ⊓ (p.value (D ⊓ N) (E ⊔ A) ⊔ X ⊓ b), X' ⊓ a ⊓ (p.value (D ⊓ ⊤) (E ⊔ ⊥) ⊔ X' ⊓ b), ⟨q, ?_⟩, rfl, rfl⟩, ?_, by linarith,
    moves.elim (fun m => by linarith [u₁ η m]) fun m => by linarith [u₀ η m]⟩
  iterate 2 simp only [mul_sites, mul_part]; exact ⟨by apart, by order, by order, by apart, by apart⟩
  have le {a} (x : Basis k a D E) (_ : On T a) : exc (X ⊓ a ⊓ Y ⊔ X' ⊓ a ⊓ P) (p.value (D ⊓ (N ⊓ M)) (E ⊔ (A ⊔ B)) ⊔ K) ≤
      exc D E * exc (X ⊓ Y ⊔ X' ⊓ P) (p.value (N ⊓ M) (A ⊔ B) ⊔ K) := by
    rw [← x.rk]
    refine excess_tensor_le (by apart) (by apart) (by order) ?_
    rw [Indep.sup_inf (by apart) (by apart), inf_comm D, sup_comm E]
    exact sup_le_sup (p.value_le (by member p) (by member p) kD fE x.le) inf_le_left
  have sub := (image_step (V₁ := p.value (D ⊓ N) (E ⊔ A)) (V₀ := p.value (D ⊓ ⊤) (E ⊔ ⊥))
    (le_sup_of_le_left (by rw [← inf_assoc, ← sup_assoc]; exact p.value_le (by member p) (by member p) kM fB lY))
    (le_sup_of_le_left (by rw [inf_top_eq, sup_bot_eq]; exact p.value_le kD fE (by member p) (by member p) lP))
    (by apart) (by apart) (by apart) (by apart) (by apart) (by apart)).trans (add_le_add (le x oa) (le y ob))
  have := p.mass_pos
  have := g.pos
  replace sub := div_le_div_of_nonneg_right sub (show 0 ≤ p.mass * exc D E * m by positivity)
  rw [add_div, add_div, show ∀ s, exc D E * s / (p.mass * exc D E * m) = s / (p.mass * m) from fun _ => by field_simp] at sub
  simp only [mul_value, mul_mass]
  linarith [mul_le_mul_of_nonneg_left s₁ hα.1, mul_le_mul_of_nonneg_left s₀ hβ.1, mul_le_of_le_one_left e0 hα.2, mul_le_of_le_one_left e0 hβ.2]

end Pt
end RankTwoForms.Tails
