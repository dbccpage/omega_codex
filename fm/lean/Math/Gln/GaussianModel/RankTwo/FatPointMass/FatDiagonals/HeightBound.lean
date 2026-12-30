import Gln.GaussianModel.RankTwo.FatPointMass.FatDiagonals.KernelQuotient
import Gln.GaussianModel.RankTwo.FatPointMass.FatDiagonals.HeightGrowth
import Gln.GaussianModel.RankTwo.FatPointMass.FatDiagonals.Relations

set_option maxHeartbeats 1000000
noncomputable section
namespace RankTwoForms.Diagonals
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Tails Filter Topology Submod

variable {K : Ground} {O : Origin K} {B : Ball} {u : ℕ → ℕ} {T : MovingFatPoint₂ O B u} {X F : ℕ → Sys (Fun K.k)} {c v C D H H' Λ : ℝ} {R S : ℕ → Set Site}
  {M : Submod O B u} {m : Member} {𝒲 : Filter (MovingFatPoint₂ O B u)}

theorem LowAt.eventually {Z} (h : LowAt T Z S X H) (c : ∀ n, (S n).Countable) (i) (l : 0 ≤ Λ) : ∀ᶠ n in hyperfilter ℕ, letI p := T.pt n; ∀ ⦃N A⦄, sys N A = X n →
    On (p.sites ∪ S n)ᶜ N → On (p.sites ∪ S n)ᶜ A →
      cost (K.S.V.height i) (Λ * (K.scaled u).unit n) (p.value N A ⊔ Z n ⊓ N) ≤ H * (p.mass * exc N A * (K.scaled u).unit n) := by
  obtain ⟨N, A, e, o⟩ := exists_off X fun n => (T.pt n).countable.union (c n)
  have worst {α : Type} {P : α → α → Prop} {a b} (p : P a b) (Q : α → α → Prop) : ∃ a b, P a b ∧ (Q a b → ∀ a b, P a b → Q a b) := by
    by_cases h : ∀ a b, P a b → Q a b <;> grind
  choose N A p w using fun n => worst (P := fun N A => sys N A = X n ∧ On ((T.pt n).sites ∪ S n)ᶜ N ∧ On ((T.pt n).sites ∪ S n)ᶜ A) ⟨e n, o n⟩ fun N A =>
    cost (K.S.V.height i) (Λ * (K.scaled u).unit n) ((T.pt n).value N A ⊔ Z n ⊓ N) ≤ H * ((T.pt n).mass * exc N A * (K.scaled u).unit n)
  exact (h N A (p · |>.1) (p · |>.2) i Λ l).mono fun n h _ _ e a b => w n h _ _ ⟨e, a, b⟩

theorem eventually_unit (t : Tendsto u (hyperfilter ℕ) atTop) : ∀ᶠ n in hyperfilter ℕ, (K.scaled u).unit n = u n ∧ (0 : ℝ) < u n :=
  (t.eventually_ge_atTop 1).mono fun _ h => ⟨by simpa, Nat.cast_pos.2 h⟩

theorem height_formula (O : Origin K) {X : O.Ω.Sub Unit} (x : O.G.Formula X) (i) :
    Bdl ((K.S.V.height i).emb (O.emb X)) ∧ ht ((K.S.V.height i).emb (O.emb X)) = ht ((O.G.height i).emb X) := by
  obtain ⟨e, h⟩ := O.change
  have f : O.G.surf.V.field (O.G.toFun X) := ⟨_, trivial, rfl⟩
  have b := (O.G.toSurf.bdl i trivial).2 (O.G.bdl_height_emb_of_formula x i)
  have := And.intro ((e.bdl i f).2 b) ((e.ht i f b).trans (O.G.toSurf.ht i trivial (O.G.bdl_height_emb_of_formula x i)))
  rwa [h] at this

theorem KernelQuotientStep.exists_copy (e : KernelQuotientStep O u m) (n) : ∃ g, perm g (O.emb (O.G.member (m * .of (u n) (u n)))) = (e.d n).A :=
  (sys_eq_iff.1 (show sys ⊤ _ = sys ⊤ (e.d n).A by simp [e.eq, Origin.prod, Members.sys])).imp fun _ => And.right

variable (𝒲 M) in
def Approx (v H : ℝ) : Prop := ∀ η ∈ Set.Ioc 0 1, ∀ R : ℕ → Set Site, (∀ n, (R n).Countable) → (∀ n, Disjoint (M.S n) (R n)) →
  ∃ N : Submod O B u, (∀ n, Disjoint (N.S n) (R n)) ∧ ∀ᶠ T in 𝒲, Low T (N.Z T) (H / η) ∧
    ∀ᶠ n in hyperfilter ℕ, dist ((T.pt n).value ⊤ ⊥ ⊔ M.Z T n) ((T.pt n).value ⊤ ⊥ ⊔ N.Z T n) ≤ η * v * (T.pt n).mass

theorem Low.mono {Z} (h : Low T Z H) (l : H ≤ H') : Low T Z H' := fun i Λ p => (h i Λ p).mono fun n h =>
  h.trans (mul_le_mul_of_nonneg_right l (mul_pos (T.pt n).mass_pos ((K.scaled u).unit_pos n)).le)

theorem Approx.rescale (h : Approx M 𝒲 v H) (m : c ∈ Set.Ioc 0 1) (l : H ≤ c * H') : Approx M 𝒲 (c * v) H' := fun η e R r d => by
  obtain ⟨N, o, h⟩ := h (η * c) ⟨mul_pos e.1 m.1, (mul_le_of_le_one_left m.1.le e.2).trans m.2⟩ R r d
  refine ⟨N, o, h.mono fun T h => ⟨h.1.mono ?_, by simpa only [mul_assoc] using h.2⟩⟩
  rw [mul_comm, ← div_div]; exact div_le_div_of_nonneg_right ((div_le_iff₀' m.1).2 l) e.1.le

variable (w : 𝒲 ≤ fatPointFilter O B u)
include w

theorem exists_approx_zero (h : O.Small B) : ∃ H, Approx (.zero O B u) 𝒲 2 H := by
  obtain ⟨C, c, le⟩ := exists_deg_le O B h
  refine ⟨C + 1, fun η e R _ d => ⟨_, d, ((fatPointFilter_line .one).filter_mono w).mono fun T x => ⟨.mono (H := C + 1) (fun i Λ l => ?_) (le_div_self (by linarith) e.1 e.2),
    .of_forall fun n => by have := e.1; have := (T.pt n).mass_pos; rw [dist_self]; positivity⟩⟩⟩
  have lt := (x.rational_jets.over.tilt_le_of_nat (x.rational_jets.tilt_le i) l).trans (le x le_rfl (by simp) i)
  filter_upwards [((cost_tendsto_tiltedHeight_jets (φ := T.points) (N := fun _ => ⊤) (A := fun _ => ⊥) x.good.gen T.tight (fun _ => rfl) fun _ => ⟨Class.top _, Class.bot _⟩).2 i l).eventually_le_const
    (lt.trans_lt (show _ < C + 1 by simp))] with n (h : cost (K.S.V.height i) _ ((T.pt n).value ⊤ ⊥) / ((T.pt n).mass * _) / (K.scaled u).unit n ≤ _)
  rw [← div_le_iff₀ (mul_pos (T.pt n).mass_pos ((K.scaled u).unit_pos n))]
  simpa [div_div] using h

theorem Approx.double (h : Approx M 𝒲 v H) (g : Move M.S R) : Approx (M.sup (M.copy g)) 𝒲 v (4 * H) := fun η e S r d => by
  simp only [sup_S, copy_S] at d
  obtain ⟨N, o, h⟩ := h (η / 2) ⟨half_pos e.1, by linarith [e.2]⟩ S r fun n => by sites [d n]
  refine ⟨N.sup (N.copy g), fun n => Set.disjoint_union_left.2 ⟨o n, ?_⟩, ?_⟩
  · rw [← Set.EqOn.image_eq_self fun s m => g.fix n s (Set.disjoint_right.1 (d n) m)]
    exact (Set.disjoint_image_iff (g.g n).injective).2 (o n)
  filter_upwards [h, w g.fixes, w N.holds] with T h f z
  have eq (n Z) : (T.pt n).value ⊤ ⊥ ⊔ (Z ⊔ perm (g.g n) Z) = (T.pt n).value ⊤ ⊥ ⊔ Z ⊔ perm (g.g n) ((T.pt n).value ⊤ ⊥ ⊔ Z) := by
    rw [Hom.map_sup, On.fixed (X := (T.pt n).value ⊤ ⊥) (by apart) (f n), sup_sup_distrib_left]
  simp only [Low, sup_Z, copy_Z, eq]
  refine ⟨fun i Λ l => (h.1 i Λ l).mono fun n h => ?_, h.2.mono fun n h => (dist_sup_sup ..).trans (by rw [Emb.dist_eq]; linarith)⟩
  have m : K.S.V.field ((T.pt n).value ⊤ ⊥ ⊔ N.Z T n) := by have := (z n).mem; member T.pt n
  grw [cost_tiltedHeight_sup_le _ ((K.scaled u).mul_unit_nonneg_for_price l n) m (SubField.perm_mem _ _ m), cost_tiltedHeight_perm _ m, h]
  exact le_of_eq (by ring)

theorem Approx.impose (h : Approx M 𝒲 v H) (grows : Grows O B u F 0 C) (f : (K.scaled u).Box F 1) (c : 0 < C) (v0 : 0 < v) (light : ∀ᶠ T in 𝒲, Light T (M.Z T) v)
    (e : KernelQuotientStep O u m) (off : ∀ n, Disjoint (M.S n) ((e.d n).T ∪ (e.d n).c.new)) (d1 : 1 ≤ D) (le : ∀ i, m.scale i ≤ D)
    (deg : (K.scaled u).Rational (fun n => sys ⊤ (e.d n).A) ∧ ∀ i, (K.scaled u).deg (fun n => sys ⊤ (e.d n).A) i ≤ D) :
    Approx (M.sup (e.part B)) 𝒲 v (12 * H + (260 * C + 3) * (v * D + √D)) := by
  rintro η ⟨η0, η1⟩ R r dR
  simp only [sup_S, KernelQuotientStep.part_S] at dR
  obtain ⟨N, oN, h⟩ := h (η / 2) ⟨half_pos η0, by linarith⟩ (fun n => R n ∪ ((e.d n).T ∪ (e.d n).c.new)) (fun n => (r n).union (e.d n).countable_sites)
    fun n => by sites [dR n, off n]
  have big : 1 ≤ D / η := (one_le_div η0).2 (η1.trans d1)
  obtain ⟨x, lo, hi⟩ : ∃ x : ℕ, 64 * (D / η) ≤ x ∧ x ≤ 65 * (D / η) := ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)⟩
  have x0 : (0 : ℝ) < x := by linarith
  have box : (K.scaled u).Box (F ^ x) fun _ => x := by simpa using Varieties.Stable.box_pow f x
  obtain ⟨E, rel, width⟩ := ((exists_relations box x0 deg.1 deg.2 (by linarith) one_half_pos).and (Varieties.eventually_width_le_of_mem .univ one_half_pos)).exists
  have line := (E.box.mul box).line
  obtain ⟨U, mem, good⟩ := (rel.and line.over).exists_mem
  have (n : ℕ) : ∃ (d : Factor K.S.V.const K.S.V.field) (X : _), Disjoint (R n ∪ N.S n ∪ ((e.d n).T ∪ (e.d n).c.new)) (d.T ∪ d.c.new) ∧ Basis K.S.V.const d.g d.N d.A ∧
      (K.S.V.const X ∧ X ≤ d.N ∧ On (d.T ∪ (e.d n).T) X) ∧
        (n ∈ U → sys d.N d.A = (E.sys * F ^ x) n ∧ exc X (d.A ⊔ (e.d n).A) + exc (d.N ⊓ (e.d n).A) (d.A ⊔ X) ≤ η / 32 * exc d.N d.A) := by
    have c := ((r n).union (N.countable n)).union ((e.d n).countable.union (e.d n).c.countable)
    by_cases i : n ∈ U; swap
    · obtain ⟨d, o, b, -⟩ := exists_basis (K := K) .one c
      exact ⟨d, ⊥, o, b, ⟨Class.bot _, bot_le, Class.bot _⟩, (absurd · i)⟩
    obtain ⟨d, o, b, eq⟩ := exists_basis (good n i).2 c
    have := d.on_N; have := d.on_A; have := (e.d n).on_A
    have half : 1 - rk (e.d n).A = 1 / 2 := by simp [← (e.half n).half, (e.half n).basis.rk, exc]
    obtain ⟨X, k, l, on, near⟩ := (good n i).1 d.T eq rfl half.ge d.on_N d.on_A (by sites)
    refine ⟨d, X, o, b, ⟨k, l, on _ (by sites) (by sites)⟩, fun _ => ⟨eq, near.trans ?_⟩⟩
    have := d.pos
    grw [half, ← lo]; exact le_of_eq (by field_simp; ring)
  choose d X od basis sub near using this
  replace near := eventually_of_mem mem near
  have plain := Plain.line (line.congr (near.mono fun _ h => h.1.symm))
  let P : Submod O B u := (sections X plain (basis · |>.rk) (e.d · |>.countable) fun n => ⟨(sub n).1, (sub n).2.1, (sub n).2.2, by sites [od n]⟩).pull
  let e₀ (n) : Factor K.S.V.const K.S.V.field := { e.d n with A := ⊥, on_A := Class.bot _, mem_A := Class.bot _, pos := by simp [(e.half n).top] }
  let Q := ((P.sup (e.kernel B)).fibre (d := e₀) (by simpa only [e₀, (e.half _).top] using! Plain.one) (fun n => ⟨(e.half n).top, (e.half n).half⟩)
    fun n => show Disjoint ((d n).T ∪ (d n).c.new ∪ (e.d n).T ∪ (e.d n).T) (e.d n).c.new by sites [od n, (e.d n).c.disjoint]).pull
  refine ⟨N.sup Q, fun n => show Disjoint (N.S n ∪ ((e.d n).T ∪ (e.d n).c.new ∪ ((d n).T ∪ (d n).c.new ∪ (e.d n).T ∪ (e.d n).T) \ (e.d n).T)) _ by
    sites [od n, oN n, dR n], ?_⟩
  have step (j : ℕ) : ∀ᶠ y in terms O B u, letI p := y.1.pt y.2; letI A := p.value ⊤ ⊥ ⊔ N.Z y.1 y.2; letI d := d y.2; letI e := e.d y.2; letI ε := 1 / (j + 1 : ℝ)
      dist (A ⊔ e.ideal p) (A ⊔ Q.Z y.1 y.2) ≤ 4 * (η / 32) * exc p.part A + (4 * (η / 32) + 58) * ε * p.mass ∧
      ∀ (H : Height K.S.V.const K.S.V.field) {Λ t}, Bdl (H.emb e.A) → ht (H.emb e.A) ≤ t → t ≤ Λ → cost H Λ (A ⊔ Q.Z y.1 y.2) ≤
        2 * (cost H Λ (p.value d.N d.A ⊔ N.Z y.1 y.2 ⊓ d.N) / exc d.N d.A + Λ * (ε * p.mass) + 2 * cost H Λ A + exc p.part A * t) := by
    have p : 0 < 1 / (j + 1 : ℝ) := by positivity
    have both {X} (x : Plain u X) := (x.gen p).and (N.preserves x p)
    filter_upwards [terms_fst N.holds, both .one, both plain, both e.plain, both (plain.mul e.plain), terms_snd near,
      terms_off fun n => (d n).countable_sites.union (e.d n).countable_sites] with ⟨T, n⟩ z one a b c near o
    have := od n; have := oN n
    dsimp only [Factor.sites] at o ⊢
    rw [show Q.Z T n = (e.d n).c.down ((T.pt n).value (e.d n).N ⊥ ⊔ ((d n).pull (T.pt n) ((T.pt n).part ⊓ X n) ⊔ (T.pt n).part ⊓ (e.d n).A)) from rfl, (e.half n).top]
    exact (e.half n).approximate (T.tight n) (z n) one.1 (by simpa using And.intro a (And.intro b c)) (basis n) (sub n).1 (sub n).2.1 (by sites) (by sites) (sub n).2.2 near.2
  filter_upwards [h, light, w (eventually_countable_forall.2 fun j => eventually_curry_iff.1 (step j)),
    w (grows N .one (by simp) E.box fun i => (width i (by simp)).trans_lt one_half_lt_one), w (fatPointFilter_off fun n => (d n).countable_sites)]
    with T ⟨low, close⟩ light step grows apart'
  clear_value Q
  have light' : Light T (N.Z T) (2 * v) := by
    filter_upwards [light, close] with n a b
    linarith [excess_triangle₄ (T.pt n).part ((T.pt n).value ⊤ ⊥ ⊔ M.Z T n) ((T.pt n).value ⊤ ⊥ ⊔ N.Z T n), (excess_le_dist₂ ..).trans b,
      mul_le_mul_of_nonneg_right η1 (mul_pos v0 (T.pt n).mass_pos).le, mul_pos v0 (T.pt n).mass_pos]
  have small (a) {b : ℝ} (p : 0 < b) : ∃ j : ℕ, a * (1 / (j + 1)) ≤ b :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul a).eventually_le_const (by simpa)).exists
  simp only [Low, sup_Z, KernelQuotientStep.part_Z, ← sup_assoc]
  refine ⟨fun i Λ l => ?_, ?_⟩; swap
  · obtain ⟨j, small⟩ := small (4 * (η / 32) + 58) (show 0 < η * v / 4 by positivity)
    filter_upwards [step j, light', close] with n a b c
    grw [dist_triangle _ ((T.pt n).value ⊤ ⊥ ⊔ N.Z T n ⊔ (e.d n).ideal (T.pt n)), a.1, dist_sup_sup, dist_self, c, b]
    linarith [mul_le_mul_of_nonneg_right small (T.pt n).mass_pos.le]
  obtain ⟨j, small⟩ := small (Λ + D) (show 0 < v * D / 2 by positivity)
  have l' : 0 ≤ Λ + D := by positivity
  filter_upwards [step j, light', low i _ l', (grows (Nat.cast_pos.1 x0) light' low).eventually N.countable i l', near, eventually_unit (K := K) T.top,
    show ∀ᶠ n in hyperfilter ℕ, Disjoint (T.pt n).sites ((d n).T ∪ (d n).c.new) from .of_forall apart'] with n a b low g near ⟨unit, pos⟩ _
  obtain ⟨σ, eq⟩ := e.exists_copy n
  have member := height_formula O (O.G.formula_member (m * .of (u n) (u n))) i
  have copy := (K.S.V.height i).emb.map_perm σ (X := O.emb (O.G.member (m * Member.of (u n) (u n)))) (by simpa [← eq] using (e.d n).mem_A)
  rw [eq] at copy
  have := od n; have := (d n).on_N; have := (d n).on_A; have := (d n).pos; have := (T.pt n).mass_pos
  have root : √x ≤ 9 * (√D / η) := Real.sqrt_le_iff.2 ⟨by positivity, by
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]; grw [hi]; gcongr; norm_num; nlinarith⟩
  rw [unit] at low g ⊢
  grw [cost_tiltedHeight_mono _ (by positivity) (show Λ * u n ≤ (Λ + D) * u n by gcongr; linarith), a.2 _ (t := D * u n / 2) (by simpa [copy] using member.1)
    (by simp [copy, ht_perm σ member.1, member.2, Member.scale_diag pos]; gcongr; exact le i) (by nlinarith), g (by simpa using near.1) (by sites) (by sites), low, b]
  calc _ = (12 * H / η + 4 * C * v * x + 2 * C * √x + 2 * ((Λ + D) * (1 / (j + 1))) + 2 * v * D) * ((T.pt n).mass * u n) := by field_simp; ring
    _ ≤ _ := by
      gcongr ?_ * _
      have : 0 ≤ (242 * C + 3) * (√D / η) := by positivity
      linear_combination 4 * C * v * hi + 2 * C * root + 2 * small + 3 * v * le_div_self (by positivity : 0 ≤ D) η0 η1 + this

end RankTwoForms.Diagonals
